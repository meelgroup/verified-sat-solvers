#include "minisat_internal.h"
#include <limits.h>

/* SPEC: Compare valid heap keys by descending variable activity. */
static bool solver_var_order(void *context, int x, int y)
{
    const MsSolver *solver = context;
    const MsReal *activity = solver->activity.data;
    return ms_real_gt(activity[x], activity[y]);
}

/* SPEC: Compute the source random step on the checked seed domain. */
static bool solver_random(MsSolver *solver, MsReal *out)
{
    /* This loose bound covers all nonnegative seeds for which the source
     * quotient can fit in int, and prevents floating multiplication overflow.
     * In particular, valid initial seeds need not already be residues. */
    if (!(ms_real_ge(solver->random_seed, MS_REAL_ZERO) &&
          ms_real_le(solver->random_seed, MS_REAL_RAND_SEED_MAX)))
        return solver_fail(solver);
    solver->random_seed = ms_real_mul(solver->random_seed, MS_REAL_RAND_MUL);
    MsReal quotient = ms_real_div(solver->random_seed, MS_REAL_RAND_MOD);
    MsRealInt q = ms_real_to_int(quotient);
    if (!(ms_real_ge(quotient, MS_REAL_ZERO) && q.ok))
        return solver_fail(solver);
    /* Source: seed -= q * 2147483647 (one expression). */
    solver->random_seed = ms_real_sub_mul(solver->random_seed, ms_real_from_int(q.value), MS_REAL_RAND_MOD);
    *out = ms_real_div(solver->random_seed, MS_REAL_RAND_MOD);
    if (!(ms_real_ge(*out, MS_REAL_ZERO) && ms_real_lt(*out, MS_REAL_ONE)))
        return solver_fail(solver);
    return true;
}

void ms_solver_init(MsSolver *solver)
{
    solver->ok = true;
    solver->failed = false;
    ms_arena_init(&solver->arena, false);
    ms_vec_init(&solver->assigns);
    ms_vec_init(&solver->polarity);
    ms_vec_init(&solver->decision);
    ms_vec_init(&solver->seen);
    ms_vec_init(&solver->levels);
    ms_vec_init(&solver->trail);
    ms_vec_init(&solver->trail_lim);
    ms_vec_init(&solver->dirties);
    ms_vec_init(&solver->analyze_stack);
    ms_vec_init(&solver->analyze_toclear);
    ms_vec_init(&solver->assumptions);
    ms_vec_init(&solver->conflict);
    ms_vec_init(&solver->model);
    ms_vec_init(&solver->add_tmp);
    ms_cref_vec_init(&solver->reasons);
    ms_real_vec_init(&solver->activity);
    ms_watch_list_vec_init(&solver->watches);
    ms_cref_vec_init(&solver->clauses);
    ms_cref_vec_init(&solver->learnts);
    ms_heap_init(&solver->order_heap, solver_var_order, solver);
    solver->qhead = 0;
    solver->var_inc = MS_REAL_ONE;
    solver->var_decay = MS_REAL_0_95;
    solver->cla_inc = MS_REAL_ONE;
    solver->clause_decay = MS_REAL_0_999;
    solver->garbage_frac = MS_REAL_0_2;
    solver->learntsize_factor = MS_REAL_ONE_THIRD;
    solver->learntsize_inc = MS_REAL_1_1;
    solver->learntsize_adjust_start_confl = 100;
    solver->learntsize_adjust_inc = MS_REAL_1_5;
    /* The source initializes these search controls in solve_, not its
     * constructor. Deterministic defaults make the C ownership state total. */
    solver->max_learnts = MS_REAL_ZERO;
    solver->learntsize_adjust_confl = MS_REAL_HUNDRED;
    solver->learntsize_adjust_cnt = 100;
    solver->progress_estimate = MS_REAL_ZERO;
    solver->restart_first = 100;
    solver->restart_inc = MS_REAL_TWO;
    solver->luby_restart = true;
    solver->random_seed = MS_REAL_SEED_INIT;
    solver->random_var_freq = MS_REAL_ZERO;
    solver->rnd_init_act = false; solver->rnd_pol = false;
    solver->phase_saving = 2;
    solver->ccmin_mode = 2;
    solver->rnd_decisions = 0; solver->decisions = 0; solver->dec_vars = 0;
    solver->learnts_literals = 0; solver->clauses_literals = 0; solver->propagations = 0;
    solver->simpDB_props = 0;
    solver->simpDB_assigns = -1;
    solver->remove_satisfied = true;
    solver->tot_literals = 0; solver->max_literals = 0;
    solver->solves = 0; solver->starts = 0; solver->conflicts = 0;
    solver->propagation_budget = -1; solver->conflict_budget = -1;
    solver->asynch_interrupt = false;
    solver->verbosity = 0;
    solver->interrupt_hook = NULL;
    solver->interrupt_context = NULL;
    solver->collect_hook = NULL;
    solver->collect_context = NULL;
}

void ms_solver_release(MsSolver *solver)
{
    MsWatchList *watches = solver->watches.data;
    for (size_t i = 0; i < solver->watches.size; ++i)
        ms_watcher_vec_clear(&watches[i].entries, true);
    ms_watch_list_vec_clear(&solver->watches, true);
    ms_cref_vec_clear(&solver->reasons, true);
    ms_real_vec_clear(&solver->activity, true);
    ms_cref_vec_clear(&solver->clauses, true);
    ms_cref_vec_clear(&solver->learnts, true);
    ms_vec_clear(&solver->assigns, true);
    ms_vec_clear(&solver->polarity, true);
    ms_vec_clear(&solver->decision, true);
    ms_vec_clear(&solver->seen, true);
    ms_vec_clear(&solver->levels, true);
    ms_vec_clear(&solver->trail, true);
    ms_vec_clear(&solver->trail_lim, true);
    ms_vec_clear(&solver->dirties, true);
    ms_vec_clear(&solver->analyze_stack, true);
    ms_vec_clear(&solver->analyze_toclear, true);
    ms_vec_clear(&solver->assumptions, true);
    ms_vec_clear(&solver->conflict, true);
    ms_vec_clear(&solver->model, true);
    ms_vec_clear(&solver->add_tmp, true);
    ms_heap_release(&solver->order_heap);
    ms_arena_release(&solver->arena);
    solver->failed = true;
}

bool ms_solver_new_var(MsSolver *solver, bool sign, bool eligible, int *out)
{
    if (solver->failed)
        return false;
    size_t n = solver->assigns.size;
    if (n >= ((size_t)INT_MAX - 1) / 2)
        return solver_fail(solver);
    MsIntVec *vectors[] = {&solver->assigns, &solver->polarity, &solver->decision,
                          &solver->seen, &solver->levels};
    for (size_t i = 0; i < sizeof(vectors) / sizeof(vectors[0]); ++i)
        if (!ms_vec_reserve(vectors[i], n + 1))
            return solver_fail(solver);
    if (!ms_vec_reserve(&solver->trail, n + 1) ||
        !ms_vec_reserve(&solver->order_heap.heap, n + 1) ||
        !ms_vec_grow_to(&solver->order_heap.indices, n + 1, -1) ||
        !ms_cref_vec_reserve(&solver->reasons, n + 1) ||
        !ms_real_vec_reserve(&solver->activity, n + 1) ||
        !ms_watch_list_vec_reserve(&solver->watches, 2 * (n + 1)))
        return solver_fail(solver);
    MsReal activity = MS_REAL_ZERO;
    if (solver->rnd_init_act) {
        if (!solver_random(solver, &activity))
            return false;
        activity = ms_real_mul(activity, MS_REAL_1E_5);
    }
    MsWatchList *watches = solver->watches.data;
    for (size_t i = 2 * n; i < 2 * (n + 1); ++i) {
        ms_watcher_vec_init(&watches[i].entries);
        watches[i].dirty = false;
    }
    solver->watches.size = 2 * (n + 1);
    solver->assigns.data[n] = 2;
    solver->polarity.data[n] = sign;
    solver->decision.data[n] = 0;
    solver->levels.data[n] = 0; solver->seen.data[n] = 0;
    solver->reasons.data[n] = MS_CREF_UNDEF;
    solver->activity.data[n] = activity;
    for (size_t i = 0; i < sizeof(vectors) / sizeof(vectors[0]); ++i)
        vectors[i]->size = n + 1;
    solver->activity.size = n + 1; solver->reasons.size = n + 1;
    if (!ms_solver_set_decision_var(solver, (int)n, eligible))
        return false;
    *out = (int)n;
    return true;
}

bool ms_solver_set_polarity(MsSolver *solver, int var, bool sign)
{
    if (solver->failed || var < 0 || (size_t)var >= solver->assigns.size)
        return solver_fail(solver);
    solver->polarity.data[var] = sign;
    return true;
}

bool ms_solver_set_decision_var(MsSolver *solver, int var, bool eligible)
{
    if (solver->failed || var < 0 || (size_t)var >= solver->assigns.size)
        return solver_fail(solver);
    if (eligible && !ms_heap_contains(&solver->order_heap, var) &&
        !ms_heap_insert(&solver->order_heap, var))
        return solver_fail(solver);
    if (eligible && !solver->decision.data[var]) ++solver->dec_vars;
    if (!eligible && solver->decision.data[var]) --solver->dec_vars;
    solver->decision.data[var] = eligible;
    return true;
}

bool ms_solver_value(const MsSolver *solver, MsLit literal, MsLbool *out)
{
    if (solver->failed || literal.x < 0 ||
        (size_t)ms_lit_var(literal) >= solver->assigns.size)
        return false;
    MsLbool assigned = {(uint8_t)solver->assigns.data[ms_lit_var(literal)]};
    *out = ms_lbool_xor(assigned, ms_lit_sign(literal));
    return true;
}

bool ms_solver_new_decision_level(MsSolver *solver)
{
    if (solver->failed || !ms_vec_push(&solver->trail_lim, (int)solver->trail.size))
        return solver_fail(solver);
    return true;
}

bool ms_solver_unchecked_enqueue(MsSolver *solver, MsLit literal, MsCRef reason)
{
    MsLbool value;
    if (!ms_solver_value(solver, literal, &value) || !ms_lbool_equal(value, MS_UNDEF) ||
        solver->trail.size >= solver->trail.capacity ||
        (reason != MS_CREF_UNDEF && ms_arena_get_const(&solver->arena, reason) == NULL))
        return solver_fail(solver);
    int var = ms_lit_var(literal);
    solver->assigns.data[var] = ms_lit_sign(literal);
    solver->reasons.data[var] = reason;
    solver->levels.data[var] = (int)solver->trail_lim.size;
    solver->trail.data[solver->trail.size] = literal.x; ++solver->trail.size;
    return true;
}

bool ms_solver_enqueue(MsSolver *solver, MsLit literal, MsCRef reason)
{
    MsLbool value;
    if (!ms_solver_value(solver, literal, &value))
        return solver_fail(solver);
    return !ms_lbool_equal(value, MS_UNDEF)
        ? !ms_lbool_equal(value, MS_FALSE)
        : ms_solver_unchecked_enqueue(solver, literal, reason);
}

bool ms_solver_cancel_until(MsSolver *solver, int level)
{
    if (solver->failed || level < 0)
        return solver_fail(solver);
    if ((size_t)level >= solver->trail_lim.size)
        return true;
    size_t boundary = (size_t)solver->trail_lim.data[level];
    size_t last = (size_t)solver->trail_lim.data[solver->trail_lim.size - 1];
    for (size_t c = solver->trail.size; c > boundary; --c) {
        MsLit literal = ms_lit_from_int(solver->trail.data[c - 1]);
        int var = ms_lit_var(literal);
        solver->assigns.data[var] = 2;
        if (solver->phase_saving > 1 || (solver->phase_saving == 1 && c - 1 > last))
            solver->polarity.data[var] = ms_lit_sign(literal);
        if (solver->decision.data[var] && !ms_heap_contains(&solver->order_heap, var) &&
            !ms_heap_insert(&solver->order_heap, var))
            return solver_fail(solver);
    }
    solver->qhead = boundary;
    solver->trail.size = boundary;
    solver->trail_lim.size = (size_t)level;
    return true;
}

bool ms_solver_var_bump(MsSolver *solver, int var, MsReal increment)
{
    if (solver->failed || var < 0 || (size_t)var >= solver->assigns.size)
        return solver_fail(solver);
    MsReal *activity = solver->activity.data;
    activity[var] = ms_real_add(activity[var], increment);
    if (ms_real_gt(activity[var], MS_REAL_1E100)) {
        for (size_t i = 0; i < solver->assigns.size; ++i) activity[i] = ms_real_mul(activity[i], MS_REAL_1E_100);
        solver->var_inc = ms_real_mul(solver->var_inc, MS_REAL_1E_100);
    }
    if (ms_heap_contains(&solver->order_heap, var))
        return ms_heap_decrease(&solver->order_heap, var);
    return true;
}

bool ms_solver_var_decay(MsSolver *solver)
{
    if (solver->failed)
        return false;
    solver->var_inc = ms_real_mul(solver->var_inc, ms_real_div(MS_REAL_ONE, solver->var_decay));
    return true;
}

bool ms_solver_pick_branch_lit(MsSolver *solver, MsLit *out)
{
    if (solver->failed)
        return false;
    MsIntSlot next;
    next.value = -1;
    MsReal random;
    if (!solver_random(solver, &random)) return false;
    if (ms_real_lt(random, solver->random_var_freq) && solver->order_heap.heap.size != 0) {
        if (!solver_random(solver, &random)) return false;
        /* random is in [0,1), so the product is a nonnegative in-range index. */
        MsRealSize index = ms_real_to_size(ms_real_mul(random, ms_real_from_size(solver->order_heap.heap.size)));
        if (!index.ok || !ms_heap_get(&solver->order_heap, index.value, &next.value)) return solver_fail(solver);
        if (solver->assigns.data[next.value] == 2 && solver->decision.data[next.value])
            ++solver->rnd_decisions;
    }
    while (next.value == -1 || solver->assigns.data[next.value] != 2 || !solver->decision.data[next.value]) {
        if (solver->order_heap.heap.size == 0) { next.value = -1; break; }
        if (!ms_heap_remove_min(&solver->order_heap, &next.value)) return solver_fail(solver);
    }
    if (next.value == -1) { *out = MS_LIT_UNDEF; return true; }
    bool sign = solver->polarity.data[next.value] != 0;
    if (solver->rnd_pol) {
        if (!solver_random(solver, &random)) return false;
        sign = ms_real_lt(random, MS_REAL_HALF) != false;
    }
    if (!ms_mk_lit(next.value, sign, out)) return solver_fail(solver);
    return true;
}
