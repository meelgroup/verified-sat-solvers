#include "minisat_simp.h"
#include "minisat_internal.h"
#include <limits.h>
#include "minisat_report.h"

/* SPEC: Validate a variable before derived flag access. */
static bool simp_var(MsSimpSolver *solver, int var)
{
    /* One test per if (AutoCorres2 bug 6a, isabelle/PLAN.md item 6). */
    if (solver->base.failed) return solver_fail(&solver->base);
    if (var < 0) return solver_fail(&solver->base);
    if ((size_t)var >= solver->base.assigns.size) return solver_fail(&solver->base);
    if ((size_t)var >= solver->frozen.size) return solver_fail(&solver->base);
    if ((size_t)var >= solver->eliminated.size) return solver_fail(&solver->base);
    return true;
}

/* SPEC: Source elimination cost comparison on nonnegative bounded counts. */
static bool simp_var_elim_order(void *context, int x, int y)
{
    const MsSimpSolver *solver = context;
    size_t px = 2 * (size_t)x, py = 2 * (size_t)y;
    uint64_t cx = (uint64_t)solver->n_occ.data[px] * (uint64_t)solver->n_occ.data[px + 1];
    uint64_t cy = (uint64_t)solver->n_occ.data[py] * (uint64_t)solver->n_occ.data[py + 1];
    return cx < cy;
}

/* SPEC: Dispatch base virtual collection to its containing derived owner. */
static bool simp_collect_hook(MsSolver *base, void *context)
{
    MsSimpSolver *solver = context;
    if (base != &solver->base) return solver_fail(base);
    return ms_simp_garbage_collect(solver);
}

bool ms_simp_init(MsSimpSolver *solver)
{
    ms_solver_init(&solver->base);
    ms_vec_init(&solver->frozen); ms_vec_init(&solver->eliminated);
    ms_vec_init(&solver->touched); ms_vec_init(&solver->n_occ); ms_vec_init(&solver->dirty_occ);
    ms_occurrence_vec_init(&solver->occurs);
    ms_cref_vec_init(&solver->elimclauses);
    ms_heap_init(&solver->elim_heap, simp_var_elim_order, solver);
    solver->bwdsub_tmpunit = MS_CREF_UNDEF;
    solver->elimorder = 1;
    solver->n_touched = 0; solver->bwdsub_assigns = 0;
    solver->grow = 0; solver->clause_lim = 20; solver->subsumption_lim = 1000;
    solver->eliminated_vars = 0; solver->asymm_lits = 0; solver->merges = 0;
    solver->simp_garbage_frac = MS_REAL_HALF;
    solver->use_elim = true; solver->use_simplification = true;
    solver->use_rcheck = false; solver->use_asymm = false;
    solver->base.arena.extra_clause_field = true;
    solver->base.remove_satisfied = false;
    solver->base.collect_hook = simp_collect_hook;
    solver->base.collect_context = solver;
    if (!ms_queue_init(&solver->subsumption)) return solver_fail(&solver->base);
    MsIntVec dummy; ms_vec_init(&dummy);
    bool success = ms_vec_push(&dummy, MS_LIT_UNDEF.x) &&
        ms_arena_alloc(&solver->base.arena, &dummy, false, &solver->bwdsub_tmpunit);
    ms_vec_clear(&dummy, true);
    return success ? true : solver_fail(&solver->base);
}

void ms_simp_release(MsSimpSolver *solver)
{
    MsOccurrence *occurs = solver->occurs.data;
    for (size_t i = 0; i < solver->occurs.size; ++i) ms_cref_vec_clear(&occurs[i].refs, true);
    ms_occurrence_vec_clear(&solver->occurs, true); ms_cref_vec_clear(&solver->elimclauses, true);
    ms_vec_clear(&solver->frozen, true); ms_vec_clear(&solver->eliminated, true);
    ms_vec_clear(&solver->touched, true); ms_vec_clear(&solver->n_occ, true);
    ms_vec_clear(&solver->dirty_occ, true);
    ms_queue_release(&solver->subsumption);
    ms_heap_release(&solver->elim_heap);
    ms_solver_release(&solver->base);
}

bool ms_simp_new_var(MsSimpSolver *solver, bool sign, bool eligible, int *out)
{
    MsIntSlot slot; /* address-taken int: MsIntSlot, isabelle/PLAN.md item 6b */
    if (!ms_solver_new_var(&solver->base, sign, eligible, &slot.value)) return false;
    int var = slot.value;
    if (!ms_vec_push(&solver->frozen, 0) || !ms_vec_push(&solver->eliminated, 0))
        return solver_fail(&solver->base);
    if (solver->use_simplification) {
        if (!ms_vec_push(&solver->n_occ, 0) || !ms_vec_push(&solver->n_occ, 0) ||
            !ms_occurrence_vec_reserve(&solver->occurs, (size_t)var + 1) ||
            !ms_vec_push(&solver->touched, 0)) return solver_fail(&solver->base);
        MsOccurrence *occurs = solver->occurs.data;
        ms_cref_vec_init(&occurs[var].refs); occurs[var].dirty = false;
        solver->occurs.size = (size_t)var + 1;
        if (!ms_heap_insert(&solver->elim_heap, var)) return solver_fail(&solver->base);
    }
    *out = var;
    return true;
}

bool ms_simp_is_eliminated(MsSimpSolver *solver, int var, bool *out)
{
    if (!simp_var(solver, var)) return false;
    *out = solver->eliminated.data[var] != 0;
    return true;
}

bool ms_simp_update_elim_heap(MsSimpSolver *solver, int var)
{
    if (!simp_var(solver, var) || !solver->use_simplification) return solver_fail(&solver->base);
    if (ms_heap_contains(&solver->elim_heap, var) ||
        (!solver->frozen.data[var] && !solver->eliminated.data[var] && solver->base.assigns.data[var] >= 2))
        if (!ms_heap_update(&solver->elim_heap, var)) return solver_fail(&solver->base);
    return true;
}

bool ms_simp_set_frozen(MsSimpSolver *solver, int var, bool frozen)
{
    if (!simp_var(solver, var)) return false;
    solver->frozen.data[var] = frozen;
    return !solver->use_simplification || frozen || ms_simp_update_elim_heap(solver, var);
}

bool ms_simp_smudge(MsSimpSolver *solver, int var)
{
    if (!simp_var(solver, var) || (size_t)var >= solver->occurs.size) return solver_fail(&solver->base);
    MsOccurrence *occurs = solver->occurs.data;
    if (!occurs[var].dirty) {
        occurs[var].dirty = true;
        if (!ms_vec_push(&solver->dirty_occ, var)) return solver_fail(&solver->base);
    }
    return true;
}

bool ms_simp_clean_occ(MsSimpSolver *solver, int var)
{
    if (!simp_var(solver, var) || (size_t)var >= solver->occurs.size) return solver_fail(&solver->base);
    MsOccurrence *occurs = solver->occurs.data;
    MsCRefVec *list = &occurs[var].refs;
    MsCRef *refs = list->data;
    size_t kept = 0;
    for (size_t i = 0; i < list->size; ++i) {
        const MsClause *clause = ms_arena_get_const(&solver->base.arena, refs[i]);
        if (clause == NULL) return solver_fail(&solver->base);
        if (clause->mark != 1) refs[kept++] = refs[i];
    }
    list->size = kept;
    occurs[var].dirty = false;
    return true;
}

bool ms_simp_clean_all_occ(MsSimpSolver *solver)
{
    if (solver->base.failed) return false;
    MsOccurrence *occurs = solver->occurs.data;
    for (size_t i = 0; i < solver->dirty_occ.size; ++i) {
        int var = solver->dirty_occ.data[i];
        if (var < 0 || (size_t)var >= solver->occurs.size) return solver_fail(&solver->base);
        if (occurs[var].dirty && !ms_simp_clean_occ(solver, var)) return false;
    }
    solver->dirty_occ.size = 0;
    return true;
}

bool ms_simp_implied(MsSimpSolver *solver, const MsIntVec *literals, bool *out)
{
    MsSolver *base = &solver->base;
    if (base->failed || base->trail_lim.size != 0) return solver_fail(base);
    if (!ms_solver_new_decision_level(base)) return false;
    for (size_t i = 0; i < literals->size; ++i) {
        MsLit literal = ms_lit_from_int(literals->data[i]);
        MsLbool value;
        if (!ms_solver_value(base, literal, &value)) return solver_fail(base);
        if (ms_lbool_equal(value, MS_TRUE)) {
            if (!ms_solver_cancel_until(base, 0)) return false;
            *out = false; return true;
        } else if (!ms_lbool_equal(value, MS_FALSE)) {
            if (!ms_solver_unchecked_enqueue(base, ms_lit_neg(literal), MS_CREF_UNDEF)) return false;
        }
    }
    MsCRef conflict;
    if (!ms_solver_propagate(base, &conflict) || !ms_solver_cancel_until(base, 0)) return false;
    *out = conflict != MS_CREF_UNDEF;
    return true;
}

bool ms_simp_add_clause(MsSimpSolver *solver, MsIntVec *literals, bool *out)
{
    MsSolver *base = &solver->base;
    if (base->failed) return false;
    for (size_t i = 0; i < literals->size; ++i) {
        int literal = literals->data[i];
        if (literal < 0 || !simp_var(solver, literal / 2) || solver->eliminated.data[literal / 2])
            return solver_fail(base);
    }
    size_t old_size = base->clauses.size;
    /* A14 (SR6, deliberate deviation): the rcheck test propagates over learnt
       clauses too; a clause implied only with their help must not be dropped,
       since a later elimination ignores learnt clauses. Nested ifs instead of
       && over heap fields (StrictC/AutoCorres, cf. A4). */
    if (solver->use_rcheck) {
        if (base->learnts.size == 0) {
            bool implied;
            if (!ms_simp_implied(solver, literals, &implied)) return false;
            if (implied) { *out = true; return true; }
        }
    }
    bool accepted;
    if (!ms_solver_add_clause(base, literals, &accepted)) return false;
    if (!accepted) { *out = false; return true; }
    if (solver->use_simplification && base->clauses.size == old_size + 1) {
        MsCRef reference = base->clauses.data[base->clauses.size - 1];
        const MsClause *clause = ms_arena_get_const(&base->arena, reference);
        if (clause == NULL || !ms_queue_insert(&solver->subsumption, reference)) return solver_fail(base);
        for (size_t i = 0; i < clause->literals.size; ++i) {
            int literal = clause->literals.data[i], var = literal / 2;
            MsOccurrence *occurs = solver->occurs.data;
            if (literal < 0) return solver_fail(base);
            if ((size_t)literal >= solver->n_occ.size) return solver_fail(base);
            if ((size_t)var >= solver->occurs.size) return solver_fail(base);
            if (solver->n_occ.data[literal] == INT_MAX) return solver_fail(base);
            if (solver->n_touched == INT_MAX) return solver_fail(base);
            if (!ms_cref_vec_push(&occurs[var].refs, reference)) return solver_fail(base);
            ++solver->n_occ.data[literal]; solver->touched.data[var] = 1; ++solver->n_touched;
            if (ms_heap_contains(&solver->elim_heap, var) && !ms_heap_increase(&solver->elim_heap, var))
                return solver_fail(base);
        }
    }
    *out = true;
    return true;
}

bool ms_simp_remove_clause(MsSimpSolver *solver, MsCRef reference)
{
    MsSolver *base = &solver->base;
    if (base->failed) return false;
    const MsClause *clause = ms_arena_get_const(&base->arena, reference);
    if (clause == NULL) return solver_fail(base);
    if (solver->use_simplification) {
        for (size_t i = 0; i < clause->literals.size; ++i) {
            int literal = clause->literals.data[i], var = literal / 2;
            if (literal < 0 || (size_t)literal >= solver->n_occ.size || solver->n_occ.data[literal] <= 0)
                return solver_fail(base);
            --solver->n_occ.data[literal];
            if (!ms_simp_update_elim_heap(solver, var) || !ms_simp_smudge(solver, var)) return false;
        }
    }
    return ms_solver_remove_clause(base, reference);
}

/* SPEC: Remove the first reference, retaining occurrence-list order. */
static bool simp_occ_remove(MsSimpSolver *solver, int var, MsCRef reference)
{
    if (!simp_var(solver, var) || (size_t)var >= solver->occurs.size) return solver_fail(&solver->base);
    MsCRefVec *list = &solver->occurs.data[var].refs;
    MsCRef *refs = list->data;
    size_t i = 0;
    while (i < list->size && refs[i] != reference) ++i;
    if (i == list->size) return solver_fail(&solver->base);
    for (; i + 1 < list->size; ++i) refs[i] = refs[i + 1];
    --list->size;
    return true;
}

bool ms_simp_strengthen_clause(MsSimpSolver *solver, MsCRef reference, MsLit literal, bool *out)
{
    MsSolver *base = &solver->base;
    if (base->failed) return solver_fail(base);
    if (base->trail_lim.size != 0) return solver_fail(base);
    if (!solver->use_simplification) return solver_fail(base);
    MsClause *clause = ms_arena_get(&base->arena, reference);
    if (clause == NULL) return solver_fail(base);
    if (clause->literals.size < 2) return solver_fail(base);
    if (literal.x < 0) return solver_fail(base);
    if ((size_t)literal.x >= solver->n_occ.size) return solver_fail(base);
    if (!ms_queue_insert(&solver->subsumption, reference)) return solver_fail(base);
    if (clause->literals.size == 2) {
        if (!ms_simp_remove_clause(solver, reference) || !ms_clause_strengthen(clause, literal))
            return solver_fail(base);
    } else {
        /* SR5 (isabelle/SR3_DESIGN.md section 6; isabelle/SIMP_PLAN.md A12): when the
         * removed literal is the first literal of a locked clause (the reason
         * of its root-level variable), clear that reason first, exactly as
         * ms_solver_remove_clause does for a locked clause. The variable is at
         * level 0, whose reasons are read only by locked (the strengthened
         * clause is not locked either way: its new first literal is false),
         * by the GC reason relocation (undefined instead of a stale
         * reference) and never by analyze/litRedundant/analyzeFinal, so
         * results are unchanged. */
        if (clause->literals.data[0] == literal.x) {
            bool locked;
            if (!ms_solver_locked(base, reference, &locked)) return false;
            if (locked) base->reasons.data[ms_lit_var(literal)] = MS_CREF_UNDEF;
        }
        if (!ms_solver_detach_clause(base, reference, true) || !ms_clause_strengthen(clause, literal) ||
            !ms_solver_attach_clause(base, reference) || !simp_occ_remove(solver, literal.x / 2, reference))
            return solver_fail(base);
        if (solver->n_occ.data[literal.x] <= 0) return solver_fail(base);
        --solver->n_occ.data[literal.x];
        if (!ms_simp_update_elim_heap(solver, literal.x / 2)) return false;
    }
    *out = true;
    if (clause->literals.size == 1) {
        if (!ms_solver_enqueue(base, ms_lit_from_int(clause->literals.data[0]), MS_CREF_UNDEF)) {
            if (base->failed) return false;
            *out = false; return true;
        }
        MsCRef conflict;
        if (!ms_solver_propagate(base, &conflict)) return false;
        *out = conflict == MS_CREF_UNDEF;
    }
    return true;
}

bool ms_simp_gather_touched(MsSimpSolver *solver)
{
    if (solver->base.failed) return false;
    if (solver->n_touched == 0) return true;
    size_t count = ms_queue_size(&solver->subsumption);
    for (size_t i = 0; i < count; ++i) {
        MsCRef reference;
        if (!ms_queue_get(&solver->subsumption, i, &reference)) return solver_fail(&solver->base);
        MsClause *clause = ms_arena_get(&solver->base.arena, reference);
        if (clause == NULL) return solver_fail(&solver->base);
        if (clause->mark == 0) clause->mark = 2;
    }
    for (size_t v = 0; v < solver->touched.size; ++v) if (solver->touched.data[v]) {
        if (!ms_simp_clean_occ(solver, (int)v)) return false;
        const MsCRefVec *list = &solver->occurs.data[v].refs;
        const MsCRef *refs = list->data;
        for (size_t j = 0; j < list->size; ++j) {
            MsClause *clause = ms_arena_get(&solver->base.arena, refs[j]);
            if (clause == NULL) return solver_fail(&solver->base);
            if (clause->mark == 0) {
                if (!ms_queue_insert(&solver->subsumption, refs[j])) return solver_fail(&solver->base);
                clause->mark = 2;
            }
        }
        solver->touched.data[v] = 0;
    }
    count = ms_queue_size(&solver->subsumption);
    for (size_t i = 0; i < count; ++i) {
        MsCRef reference;
        if (!ms_queue_get(&solver->subsumption, i, &reference)) return solver_fail(&solver->base);
        MsClause *clause = ms_arena_get(&solver->base.arena, reference);
        if (clause == NULL) return solver_fail(&solver->base);
        if (clause->mark == 2) clause->mark = 0;
    }
    solver->n_touched = 0;
    return true;
}

bool ms_simp_cleanup_clauses(MsSimpSolver *solver)
{
    if (!ms_simp_clean_all_occ(solver)) return false;
    MsCRefVec *roots = &solver->base.clauses;
    MsCRef *refs = roots->data;
    size_t kept = 0;
    for (size_t i = 0; i < roots->size; ++i) {
        const MsClause *clause = ms_arena_get_const(&solver->base.arena, refs[i]);
        if (clause == NULL) return solver_fail(&solver->base);
        if (clause->mark == 0) refs[kept++] = refs[i];
    }
    roots->size = kept;
    return true;
}

bool ms_simp_reloc_all(MsSimpSolver *solver, MsArena *target)
{
    if (solver->base.failed) return false;
    if (!solver->use_simplification) return true;
    const MsOccurrence *occurs = solver->occurs.data;
    for (size_t i = 0; i < solver->occurs.size; ++i) {
        MsCRef *refs = occurs[i].refs.data;
        for (size_t j = 0; j < occurs[i].refs.size; ++j)
            if (!ms_arena_reloc(&solver->base.arena, &refs[j], target)) return solver_fail(&solver->base);
    }
    size_t count = ms_queue_size(&solver->subsumption);
    for (size_t i = 0; i < count; ++i) {
        MsCRef reference;
        if (!ms_queue_get(&solver->subsumption, i, &reference) ||
            !ms_arena_reloc(&solver->base.arena, &reference, target) ||
            !ms_queue_set(&solver->subsumption, i, reference)) return solver_fail(&solver->base);
    }
    if (!ms_arena_reloc(&solver->base.arena, &solver->bwdsub_tmpunit, target)) return solver_fail(&solver->base);
    return true;
}

bool ms_simp_garbage_collect(MsSimpSolver *solver)
{
    if (solver->base.failed) return false;
    MsArena target;
    ms_arena_init(&target, solver->base.arena.extra_clause_field);
    if (!ms_simp_cleanup_clauses(solver) || !ms_simp_reloc_all(solver, &target) ||
        !ms_solver_reloc_all(&solver->base, &target)) {
        ms_arena_release(&target);
        return false;
    }
    if (solver->base.verbosity >= 2)
        /* ms_wrap_int is the target's (int) conversion of a uint32_t, written
         * without an implementation-defined cast (as in minisat_gc.c). */
        ms_report_garbage_collection(ms_wrap_int(solver->base.arena.words * UINT32_C(4)),
                                     ms_wrap_int(target.words * UINT32_C(4)));
    ms_arena_move(&target, &solver->base.arena);
    return true;
}

bool ms_simp_backward_subsumption_verbose(MsSimpSolver *solver, bool verbose, bool *out)
{
    MsSolver *base = &solver->base;
    int count = 0, subsumed = 0, deleted_literals = 0;
    if (base->failed) return solver_fail(base);
    if (base->trail_lim.size != 0) return solver_fail(base);
    if (!solver->use_simplification) return solver_fail(base);
    if (solver->bwdsub_assigns < 0) return solver_fail(base);
    while (ms_queue_size(&solver->subsumption) > 0 || (size_t)solver->bwdsub_assigns < base->trail.size) {
        if (ms_solver_interrupted(base)) {
            if (!ms_queue_clear(&solver->subsumption, false)) return solver_fail(base);
            /* Deliberate port deviation (isabelle/SR3_DESIGN.md section 3, SR3/SR3b;
             * isabelle/SIMP_PLAN.md A11; verification/TRUST.md). The source
             * clears the queue and sets bwdsub_assigns = trail.size(), which
             * skips the pending dummy-unit passes for trail[bwdsub_assigns..)
             * and can leave both watches of a strengthened clause false at
             * root behind qhead (a later re-solve may then return a model
             * falsifying an entailed clause). Instead:
             * - keep the interrupt (sticky, as the source's asynch_interrupt;
             *   the API hook is not sticky), so the ms_simp_eliminate loop
             *   ends at the next interrupt test;
             * - keep bwdsub_assigns, so the skipped passes stay pending;
             * - re-arm propagation of the root literals whose passes were
             *   skipped, so every watch is valid again.
             * Observable only after an interrupt. */
            base->asynch_interrupt = true;
            if (base->qhead > (size_t)solver->bwdsub_assigns) base->qhead = (size_t)solver->bwdsub_assigns;
            break;
        }
        if (ms_queue_size(&solver->subsumption) == 0 && (size_t)solver->bwdsub_assigns < base->trail.size) {
            MsClause *dummy = ms_arena_get(&base->arena, solver->bwdsub_tmpunit);
            if (dummy == NULL || dummy->literals.size != 1 || solver->bwdsub_assigns == INT_MAX) return solver_fail(base);
            int assigned = solver->bwdsub_assigns;
            ++solver->bwdsub_assigns;
            dummy->literals.data[0] = base->trail.data[assigned];
            if (!ms_clause_calc_abstraction(dummy) || !ms_queue_insert(&solver->subsumption, solver->bwdsub_tmpunit))
                return solver_fail(base);
        }
        MsCRef reference;
        if (!ms_queue_peek(&solver->subsumption, &reference) || !ms_queue_pop(&solver->subsumption)) return solver_fail(base);
        MsClause *clause = ms_arena_get(&base->arena, reference);
        if (clause == NULL) return solver_fail(base);
        if (clause->mark != 0) continue;
        if (verbose && base->verbosity >= 2) {
            if (count == INT_MAX || ms_queue_size(&solver->subsumption) > INT_MAX) return solver_fail(base);
            if (count++ % 1000 == 0)
                ms_report_subsumption_left((int)ms_queue_size(&solver->subsumption), subsumed, deleted_literals);
        }
        if (clause->literals.size == 0) return solver_fail(base);
        if (clause->literals.size == 1) {
            MsLbool value;
            if (!ms_solver_value(base, ms_lit_from_int(clause->literals.data[0]), &value) ||
                !ms_lbool_equal(value, MS_TRUE)) return solver_fail(base);
        }
        int best = -1;
        MsOccurrence *occurs = solver->occurs.data;
        for (size_t i = 0; i < clause->literals.size; ++i) {
            int literal = clause->literals.data[i], var = literal / 2;
            if (literal < 0 || !simp_var(solver, var) || (size_t)var >= solver->occurs.size) return solver_fail(base);
            if (best < 0 || occurs[var].refs.size < occurs[best].refs.size) best = var;
        }
        if (occurs[best].dirty && !ms_simp_clean_occ(solver, best)) return false;
        MsCRefVec *list = &occurs[best].refs;
        MsCRef *refs = list->data;
        for (size_t j = 0; j < list->size;) {
            if (clause->mark != 0) break;
            MsClause *candidate = ms_arena_get(&base->arena, refs[j]);
            if (candidate == NULL) return solver_fail(base);
            bool repeat = false;
            if (candidate->mark == 0 && refs[j] != reference &&
                (solver->subsumption_lim == -1 || (int)candidate->literals.size < solver->subsumption_lim)) {
                MsLit result;
                if (!ms_clause_subsumes(clause, candidate, &result)) return solver_fail(base);
                if (ms_lit_equal(result, MS_LIT_UNDEF)) {
                    if (subsumed == INT_MAX) return solver_fail(base);
                    ++subsumed;
                    if (!ms_simp_remove_clause(solver, refs[j])) return false;
                } else if (!ms_lit_equal(result, MS_LIT_ERROR)) {
                    if (deleted_literals == INT_MAX) return solver_fail(base);
                    ++deleted_literals;
                    bool consistent;
                    if (!ms_simp_strengthen_clause(solver, refs[j], ms_lit_neg(result), &consistent)) return false;
                    if (!consistent) { *out = false; return true; }
                    repeat = result.x / 2 == best;
                }
            }
            if (!repeat) ++j;
        }
    }
    *out = true;
    return true;
}

bool ms_simp_backward_subsumption(MsSimpSolver *solver, bool *out)
{
    return ms_simp_backward_subsumption_verbose(solver, false, out);
}

bool ms_simp_asymm(MsSimpSolver *solver, int var, MsCRef reference, bool *out)
{
    MsSolver *base = &solver->base;
    if (!simp_var(solver, var) || base->trail_lim.size != 0) return solver_fail(base);
    const MsClause *clause = ms_arena_get_const(&base->arena, reference);
    if (clause == NULL) return solver_fail(base);
    bool satisfied;
    if (clause->mark != 0) { *out = true; return true; }
    if (!ms_solver_satisfied(base, reference, &satisfied)) return false;
    if (satisfied) { *out = true; return true; }
    if (!ms_solver_new_decision_level(base)) return false;
    MsLit excluded = MS_LIT_UNDEF;
    for (size_t i = 0; i < clause->literals.size; ++i) {
        MsLit literal = ms_lit_from_int(clause->literals.data[i]);
        MsLbool value;
        if (!ms_solver_value(base, literal, &value)) return solver_fail(base);
        if (literal.x / 2 != var && !ms_lbool_equal(value, MS_FALSE)) {
            if (!ms_solver_unchecked_enqueue(base, ms_lit_neg(literal), MS_CREF_UNDEF)) return false;
        } else excluded = literal;
    }
    MsCRef conflict;
    if (!ms_solver_propagate(base, &conflict) || !ms_solver_cancel_until(base, 0)) return false;
    if (conflict != MS_CREF_UNDEF) {
        if (solver->asymm_lits == INT_MAX) return solver_fail(base);
        ++solver->asymm_lits;
        return ms_simp_strengthen_clause(solver, reference, excluded, out);
    }
    *out = true;
    return true;
}

bool ms_simp_asymm_var(MsSimpSolver *solver, int var, bool *out)
{
    if (!simp_var(solver, var) || !solver->use_simplification || (size_t)var >= solver->occurs.size)
        return solver_fail(&solver->base);
    MsOccurrence *occurs = solver->occurs.data;
    if (occurs[var].dirty && !ms_simp_clean_occ(solver, var)) return false;
    const MsCRefVec *list = &occurs[var].refs;
    if (solver->base.assigns.data[var] < 2 || list->size == 0) { *out = true; return true; }
    for (size_t i = 0; i < list->size; ++i) {
        bool consistent;
        MsCRef reference = list->data[i];
        if (!ms_simp_asymm(solver, var, reference, &consistent)) return false;
        if (!consistent) { *out = false; return true; }
    }
    return ms_simp_backward_subsumption(solver, out);
}

/* SPEC: Validate the looked-up premises ps/qs and count the merge. The
 * caller then chooses the source's long/short scan ordering. (No
 * `const MsClause **` out-parameters, isabelle/SIMP_PLAN.md A7; the arena
 * lookups moved to the callers. ms_arena_get_const only reads, so doing
 * them before the simp_var check does not change any outcome.) */
static bool simp_merge_premises(MsSimpSolver *solver, int var, const MsClause *ps, const MsClause *qs)
{
    if (!simp_var(solver, var)) return false;
    if (ps == NULL) return solver_fail(&solver->base);
    if (qs == NULL) return solver_fail(&solver->base);
    if (ps->literals.size == 0) return solver_fail(&solver->base);
    if (qs->literals.size == 0) return solver_fail(&solver->base);
    if (ps->literals.size > INT_MAX) return solver_fail(&solver->base);
    if (qs->literals.size > INT_MAX) return solver_fail(&solver->base);
    if (solver->merges == INT_MAX) return solver_fail(&solver->base);
    ++solver->merges;
    return true;
}

bool ms_simp_merge(MsSimpSolver *solver, MsCRef left, MsCRef right, int var, MsIntVec *result, bool *out)
{
    const MsClause *ps = ms_arena_get_const(&solver->base.arena, left);
    const MsClause *qs = ms_arena_get_const(&solver->base.arena, right);
    if (!simp_merge_premises(solver, var, ps, qs)) return false;
    const MsClause *large = ps->literals.size < qs->literals.size ? qs : ps;
    const MsClause *small = ps->literals.size < qs->literals.size ? ps : qs;
    result->size = 0;
    for (size_t i = 0; i < small->literals.size; ++i) {
        int literal = small->literals.data[i];
        if (literal < 0) return solver_fail(&solver->base);
        if (literal / 2 == var) continue;
        bool duplicate = false;
        for (size_t j = 0; j < large->literals.size; ++j) {
            int other = large->literals.data[j];
            if (other < 0) return solver_fail(&solver->base);
            if (other / 2 == literal / 2) {
                if (other == (literal ^ 1)) { *out = false; return true; }
                duplicate = true; break;
            }
        }
        if (!duplicate && !ms_vec_push(result, literal)) return solver_fail(&solver->base);
    }
    for (size_t i = 0; i < large->literals.size; ++i) {
        int literal = large->literals.data[i];
        if (literal < 0) return solver_fail(&solver->base);
        if (literal / 2 != var && !ms_vec_push(result, literal)) return solver_fail(&solver->base);
    }
    *out = true;
    return true;
}

bool ms_simp_merge_size(MsSimpSolver *solver, MsCRef left, MsCRef right, int var, int *size, bool *out)
{
    const MsClause *ps = ms_arena_get_const(&solver->base.arena, left);
    const MsClause *qs = ms_arena_get_const(&solver->base.arena, right);
    if (!simp_merge_premises(solver, var, ps, qs)) return false;
    const MsClause *large = ps->literals.size < qs->literals.size ? qs : ps;
    const MsClause *small = ps->literals.size < qs->literals.size ? ps : qs;
    *size = (int)large->literals.size - 1;
    for (size_t i = 0; i < small->literals.size; ++i) {
        int literal = small->literals.data[i];
        if (literal < 0) return solver_fail(&solver->base);
        if (literal / 2 == var) continue;
        bool duplicate = false;
        for (size_t j = 0; j < large->literals.size; ++j) {
            int other = large->literals.data[j];
            if (other < 0) return solver_fail(&solver->base);
            if (other / 2 == literal / 2) {
                if (other == (literal ^ 1)) { *out = false; return true; }
                duplicate = true; break;
            }
        }
        if (!duplicate) {
            if (*size == INT_MAX) return solver_fail(&solver->base);
            *size = *size + 1; /* StrictC: no prefix ++ on a dereference */
        }
    }
    *out = true;
    return true;
}

/* SPEC: Append a default-polarity unit model-extension record. */
static bool simp_record_literal(MsSimpSolver *solver, MsLit literal)
{
    if (literal.x < 0) return solver_fail(&solver->base);
    uint32_t word = (uint32_t)literal.x, length = 1;
    if (!ms_cref_vec_push(&solver->elimclauses, word) || !ms_cref_vec_push(&solver->elimclauses, length))
        return solver_fail(&solver->base);
    return true;
}

/* SPEC: Store a clause with its pivot-variable literal first and trailing length. */
static bool simp_record_clause(MsSimpSolver *solver, int var, MsCRef reference)
{
    const MsClause *clause = ms_arena_get_const(&solver->base.arena, reference);
    if (clause == NULL || clause->literals.size > UINT32_MAX) return solver_fail(&solver->base);
    size_t first = solver->elimclauses.size, pivot = SIZE_MAX;
    for (size_t i = 0; i < clause->literals.size; ++i) {
        int literal = clause->literals.data[i];
        if (literal < 0) return solver_fail(&solver->base);
        uint32_t word = (uint32_t)literal;
        if (!ms_cref_vec_push(&solver->elimclauses, word)) return solver_fail(&solver->base);
        if (literal / 2 == var) pivot = first + i;
    }
    if (pivot == SIZE_MAX) return solver_fail(&solver->base);
    uint32_t *words = solver->elimclauses.data;
    uint32_t temp = words[pivot]; words[pivot] = words[first]; words[first] = temp;
    uint32_t length = (uint32_t)clause->literals.size;
    if (!ms_cref_vec_push(&solver->elimclauses, length)) return solver_fail(&solver->base);
    return true;
}

bool ms_simp_eliminate_var(MsSimpSolver *solver, int var, bool *out)
{
    MsSolver *base = &solver->base;
    if (!simp_var(solver, var)) return solver_fail(base);
    if (!solver->use_simplification) return solver_fail(base);
    if (solver->frozen.data[var]) return solver_fail(base);
    if (solver->eliminated.data[var]) return solver_fail(base);
    if (base->assigns.data[var] < 2) return solver_fail(base);
    if ((size_t)var >= solver->occurs.size) return solver_fail(base);
    MsOccurrence *occurs = solver->occurs.data;
    if (occurs[var].dirty && !ms_simp_clean_occ(solver, var)) return false;
    MsCRefVec *list = &occurs[var].refs;
    MsCRefVec positive, negative;
    ms_cref_vec_init(&positive); ms_cref_vec_init(&negative);
    bool consistent = true;
    for (size_t i = 0; i < list->size; ++i) {
        MsCRef reference = list->data[i];
        const MsClause *clause = ms_arena_get_const(&base->arena, reference);
        if (clause == NULL) goto fail;
        bool pos = false;
        for (size_t j = 0; j < clause->literals.size; ++j) if (clause->literals.data[j] == 2 * var) pos = true;
        if (!ms_cref_vec_push(pos ? &positive : &negative, reference)) goto fail;
    }
    int count = 0;
    for (size_t i = 0; i < positive.size; ++i) for (size_t j = 0; j < negative.size; ++j) {
        bool merged; MsIntSlot size; /* isabelle/PLAN.md item 6b */
        if (!ms_simp_merge_size(solver, positive.data[i], negative.data[j], var, &size.value, &merged)) goto fail;
        if (merged) {
            int length = size.value;
            if (count == INT_MAX || list->size > INT_MAX) goto fail;
            int64_t limit = (int64_t)list->size + solver->grow;
            if (limit < INT_MIN || limit > INT_MAX) goto fail;
            ++count;
            if (count > limit || (solver->clause_lim != -1 && length > solver->clause_lim)) goto done;
        }
    }
    solver->eliminated.data[var] = 1;
    if (!ms_solver_set_decision_var(base, var, false) || solver->eliminated_vars == INT_MAX) goto fail;
    ++solver->eliminated_vars;
    const MsCRefVec *records = positive.size > negative.size ? &negative : &positive;
    for (size_t i = 0; i < records->size; ++i)
        if (!simp_record_clause(solver, var, records->data[i])) goto fail;
    if (!simp_record_literal(solver, ms_lit_from_int(2 * var + (positive.size > negative.size ? 0 : 1)))) goto fail;
    for (size_t i = 0; i < list->size; ++i)
        if (!ms_simp_remove_clause(solver, list->data[i])) goto fail;
    for (size_t i = 0; i < positive.size; ++i) for (size_t j = 0; j < negative.size; ++j) {
        bool merged;
        if (!ms_simp_merge(solver, positive.data[i], negative.data[j], var, &base->add_tmp, &merged)) goto fail;
        if (merged) {
            /* A13 (isabelle/SIMP_PLAN.md): add a stack-local copy of the
             * resolvent instead of add_tmp itself, then copy the (sorted,
             * pruned) clause back, so add_tmp ends as in the source. */
            MsIntVec resolvent; ms_vec_init(&resolvent);
            if (!ms_vec_copy(&base->add_tmp, &resolvent)) { ms_vec_clear(&resolvent, true); goto fail; }
            if (!ms_simp_add_clause(solver, &resolvent, &consistent)) { ms_vec_clear(&resolvent, true); goto fail; }
            if (!ms_vec_copy(&resolvent, &base->add_tmp)) { ms_vec_clear(&resolvent, true); goto fail; }
            ms_vec_clear(&resolvent, true);
            if (!consistent) goto done;
        }
    }
    ms_cref_vec_clear(list, true);
    MsWatchList *watches = base->watches.data;
    for (size_t i = 2 * (size_t)var; i < 2 * (size_t)var + 2; ++i)
        if (watches[i].entries.size == 0) ms_watcher_vec_clear(&watches[i].entries, true);
    if (!ms_simp_backward_subsumption(solver, &consistent)) goto fail;
done:
    ms_cref_vec_clear(&positive, true); ms_cref_vec_clear(&negative, true);
    *out = consistent;
    return true;
fail:
    ms_cref_vec_clear(&positive, true); ms_cref_vec_clear(&negative, true);
    return solver_fail(base);
}

bool ms_simp_substitute(MsSimpSolver *solver, int var, MsLit replacement, bool *out)
{
    MsSolver *base = &solver->base;
    if (!simp_var(solver, var)) return solver_fail(base);
    if (replacement.x < 0) return solver_fail(base);
    if (!simp_var(solver, replacement.x / 2)) return solver_fail(base);
    if (replacement.x / 2 == var) return solver_fail(base);
    if (solver->eliminated.data[replacement.x / 2]) return solver_fail(base);
    if (solver->frozen.data[var]) return solver_fail(base);
    if (solver->eliminated.data[var]) return solver_fail(base);
    if (base->assigns.data[var] < 2) return solver_fail(base);
    if ((size_t)var >= solver->occurs.size) return solver_fail(base);
    if (!base->ok) { *out = false; return true; }
    solver->eliminated.data[var] = 1;
    if (!ms_solver_set_decision_var(base, var, false)) return false;
    MsOccurrence *occurs = solver->occurs.data;
    if (occurs[var].dirty && !ms_simp_clean_occ(solver, var)) return false;
    const MsCRefVec *list = &occurs[var].refs;
    for (size_t i = 0; i < list->size; ++i) {
        MsCRef reference = list->data[i];
        const MsClause *clause = ms_arena_get_const(&base->arena, reference);
        if (clause == NULL) return solver_fail(base);
        base->add_tmp.size = 0;
        for (size_t j = 0; j < clause->literals.size; ++j) {
            int literal = clause->literals.data[j];
            if (literal < 0) return solver_fail(base);
            int target = literal / 2 == var ? replacement.x ^ (literal & 1) : literal;
            if (!ms_vec_push(&base->add_tmp, target)) return solver_fail(base);
        }
        if (!ms_simp_remove_clause(solver, reference)) return false;
        bool accepted;
        /* A13: add a stack-local copy, then copy the result back to add_tmp. */
        MsIntVec substituted; ms_vec_init(&substituted);
        if (!ms_vec_copy(&base->add_tmp, &substituted)) { ms_vec_clear(&substituted, true); return solver_fail(base); }
        if (!ms_simp_add_clause(solver, &substituted, &accepted)) { ms_vec_clear(&substituted, true); return false; }
        if (!ms_vec_copy(&substituted, &base->add_tmp)) { ms_vec_clear(&substituted, true); return solver_fail(base); }
        ms_vec_clear(&substituted, true);
        if (!accepted) { base->ok = false; *out = false; return true; }
    }
    *out = true;
    return true;
}

bool ms_simp_extend_model(MsSimpSolver *solver)
{
    MsSolver *base = &solver->base;
    if (base->failed) return false;
    const uint32_t *words = solver->elimclauses.data;
    size_t cursor = solver->elimclauses.size;
    while (cursor > 0) {
        size_t length = words[--cursor];
        if (length == 0 || length > cursor) return solver_fail(base);
        size_t start = cursor - length;
        bool assign = true;
        for (size_t i = cursor; i > start + 1; --i) {
            uint32_t literal = words[i - 1];
            size_t var = literal / 2;
            if (literal > INT_MAX || var >= base->model.size) return solver_fail(base);
            MsLbool value; value.value = (uint8_t)base->model.data[var];
            if (!ms_lbool_equal(ms_lbool_xor(value, literal & 1), MS_FALSE)) { assign = false; break; }
        }
        if (assign) {
            uint32_t literal = words[start];
            if (literal > INT_MAX || (size_t)(literal / 2) >= base->model.size) return solver_fail(base);
            base->model.data[literal / 2] = (int)(literal & 1);
        }
        cursor = start;
    }
    return true;
}

/* Status codes of the ms_simp_eliminate loop helpers below (AutoCorres2 bug
 * 6d, isabelle/PLAN.md item 6d; isabelle/SIMP_PLAN.md A5). The loop bodies
 * were moved out unchanged; each early exit of the former body is now a
 * status: ERROR = `return false`, FAIL = `return solver_fail(base)`,
 * NEXT = `continue` (or the normal end of the body), BREAK = `break` out of
 * the inner loop, CLEANUP = `goto cleanup`. */
enum { SIMP_STEP_ERROR = 0, SIMP_STEP_FAIL = 1, SIMP_STEP_NEXT = 2, SIMP_STEP_BREAK = 3, SIMP_STEP_CLEANUP = 4 };

/* SPEC: One iteration of the inner elimination-candidate loop of
 * ms_simp_eliminate (source SimpSolver::eliminate) for the candidate counter
 * value iteration. */
static int simp_eliminate_candidate(MsSimpSolver *solver, int iteration)
{
    MsSolver *base = &solver->base;
    bool consistent;
    MsIntSlot slot; /* isabelle/PLAN.md item 6b */
    if (!ms_heap_remove_min(&solver->elim_heap, &slot.value)) return SIMP_STEP_FAIL;
    int var = slot.value;
    if (ms_solver_interrupted(base)) return SIMP_STEP_BREAK;
    if (!simp_var(solver, var)) return SIMP_STEP_ERROR;
    if (solver->eliminated.data[var] || base->assigns.data[var] < 2) return SIMP_STEP_NEXT;
    /* An MsIntVec size is below INT_MAX, so the uint32_t conversion is
     * exact and ms_wrap_int returns the value the (int) cast returned. */
    if (base->verbosity >= 2 && iteration % 100 == 0)
        ms_report_elimination_left(ms_wrap_int((uint32_t)solver->elim_heap.heap.size));
    if (solver->use_asymm) {
        int frozen = solver->frozen.data[var];
        solver->frozen.data[var] = 1;
        if (!ms_simp_asymm_var(solver, var, &consistent)) return SIMP_STEP_ERROR;
        if (!consistent) { base->ok = false; return SIMP_STEP_CLEANUP; }
        solver->frozen.data[var] = frozen;
    }
    if (solver->use_elim && base->assigns.data[var] >= 2 && !solver->frozen.data[var]) {
        if (!ms_simp_eliminate_var(solver, var, &consistent)) return SIMP_STEP_ERROR;
        if (!consistent) { base->ok = false; return SIMP_STEP_CLEANUP; }
    }
    if (!ms_solver_check_garbage(base, solver->simp_garbage_frac)) return SIMP_STEP_ERROR;
    return SIMP_STEP_NEXT;
}

/* SPEC: One iteration of the outer loop of ms_simp_eliminate: gather touched
 * clauses, backward subsumption, then the candidate loop. Never BREAK. */
static int simp_eliminate_round(MsSimpSolver *solver)
{
    MsSolver *base = &solver->base;
    bool consistent;
    if (!ms_simp_gather_touched(solver)) return SIMP_STEP_ERROR;
    if (ms_queue_size(&solver->subsumption) > 0 || (size_t)solver->bwdsub_assigns < base->trail.size) {
        if (!ms_simp_backward_subsumption_verbose(solver, true, &consistent)) return SIMP_STEP_ERROR;
        if (!consistent) { base->ok = false; return SIMP_STEP_CLEANUP; }
    }
    if (ms_solver_interrupted(base)) { ms_heap_clear(&solver->elim_heap, false); return SIMP_STEP_CLEANUP; }
    int count = 0;
    int status = SIMP_STEP_NEXT;
    while (status == SIMP_STEP_NEXT && solver->elim_heap.heap.size > 0) {
        if (count == INT_MAX) {
            status = SIMP_STEP_FAIL;
        } else {
            int iteration = count;
            ++count;
            status = simp_eliminate_candidate(solver, iteration);
        }
    }
    if (status == SIMP_STEP_BREAK) status = SIMP_STEP_NEXT;
    if (status != SIMP_STEP_NEXT) return status;
    if (ms_queue_size(&solver->subsumption) != 0) return SIMP_STEP_FAIL;
    return SIMP_STEP_NEXT;
}

bool ms_simp_eliminate(MsSimpSolver *solver, bool turn_off, bool *out)
{
    MsSolver *base = &solver->base;
    bool consistent;
    if (!ms_solver_simplify(base, &consistent)) return false;
    if (!consistent) { *out = false; return true; }
    if (!solver->use_simplification) { *out = true; return true; }
    int status = SIMP_STEP_NEXT;
    while (status == SIMP_STEP_NEXT &&
           (solver->n_touched > 0 || (size_t)solver->bwdsub_assigns < base->trail.size || solver->elim_heap.heap.size > 0))
        status = simp_eliminate_round(solver);
    if (status == SIMP_STEP_ERROR) return false;
    if (status == SIMP_STEP_FAIL) return solver_fail(base);
    /* status is NEXT (loop condition false) or CLEANUP. */
    /* cleanup (formerly a goto target): */
    if (turn_off) {
        ms_vec_clear(&solver->touched, true);
        MsOccurrence *occurs = solver->occurs.data;
        for (size_t i = 0; i < solver->occurs.size; ++i) ms_cref_vec_clear(&occurs[i].refs, true);
        ms_occurrence_vec_clear(&solver->occurs, true); ms_vec_clear(&solver->dirty_occ, true);
        ms_vec_clear(&solver->n_occ, true); ms_heap_clear(&solver->elim_heap, true);
        if (!ms_queue_clear(&solver->subsumption, true)) return solver_fail(base);
        solver->use_simplification = false;
        base->remove_satisfied = true;
        base->arena.extra_clause_field = false;
        if (!ms_solver_rebuild_order_heap(base) || !ms_solver_garbage_collect(base)) return false;
        /* A8 (isabelle/SIMP_PLAN.md K3): uninstall the simplifier's collect
         * hook after the final simplifier collection, so later collections
         * take the core path of ms_solver_garbage_collect. Behaviour is
         * unchanged: the source keeps calling the SimpSolver::garbageCollect
         * override, but from here on that override equals the core one.
         * - use_simplification is now false and nothing sets it to true again
         *   (only ms_simp_init does), so ms_simp_reloc_all returns at once
         *   (source relocAll: `if (!use_simplification) return;`).
         * - extra_clause_field is false, which is also what the core
         *   collection gives its target arena.
         * - ms_simp_cleanup_clauses only clears the empty dirty_occ list
         *   (dirty_occ/occurs are released above and smudge runs only while
         *   use_simplification holds) and drops clauses with mark != 0 from
         *   the original-clause list. The collection just done left no such
         *   clause, and afterwards none appears there at a collection point:
         *   mark 2 is set and reset within ms_simp_gather_touched (eliminate
         *   with use_simplification only); in core mode every removal of an
         *   original clause (ms_solver_remove_satisfied, remove_satisfied is
         *   now true) also drops it from the list before check_garbage runs,
         *   and the simp removal entry points need use_simplification or a
         *   non-empty occurrence table (strengthen, eliminate_var,
         *   substitute) and fail otherwise.
         * - Both paths report the same verbosity-2 line and move the target.
         * Differential checks: scripts/check_simp_solve.sh (hook NULL after
         * turn-off) and scripts/check_cli.sh (-verb=2 GC lines). */
        base->collect_hook = NULL;
        base->collect_context = NULL;
    } else if (!ms_simp_cleanup_clauses(solver) || !ms_solver_check_garbage(base, base->garbage_frac)) return false;
    if (base->verbosity >= 1 && solver->elimclauses.size > 0)
        ms_report_eliminated_clauses(solver->elimclauses.size * sizeof(uint32_t));
    *out = base->ok;
    return true;
}

bool ms_simp_solve(MsSimpSolver *solver, bool simplify, bool turn_off, MsLbool *out)
{
    MsSolver *base = &solver->base;
    if (base->failed) return false;
    MsIntVec extra_frozen; ms_vec_init(&extra_frozen);
    MsLbool result = MS_TRUE;
    simplify = simplify && solver->use_simplification;
    if (simplify) {
        for (size_t i = 0; i < base->assumptions.size; ++i) {
            int literal = base->assumptions.data[i], var = literal / 2;
            if (literal < 0 || !simp_var(solver, var) || solver->eliminated.data[var]) goto fail;
            if (!solver->frozen.data[var]) {
                if (!ms_simp_set_frozen(solver, var, true) || !ms_vec_push(&extra_frozen, var)) goto fail;
            }
        }
        bool consistent;
        if (!ms_simp_eliminate(solver, turn_off, &consistent)) goto fail;
        result = ms_lbool_from_bool(consistent);
    }
    bool called_core = ms_lbool_equal(result, MS_TRUE);
    if (called_core && !ms_solver_solve(base, &result)) goto fail;
    if (!called_core && base->verbosity >= 1)
        ms_report_rule();
    if (ms_lbool_equal(result, MS_TRUE) && !ms_simp_extend_model(solver)) goto fail;
    if (simplify) for (size_t i = 0; i < extra_frozen.size; ++i)
        if (!ms_simp_set_frozen(solver, extra_frozen.data[i], false)) goto fail;
    ms_vec_clear(&extra_frozen, true);
    *out = result;
    return true;
fail:
    ms_vec_clear(&extra_frozen, true);
    return solver_fail(base);
}

bool ms_simp_solve_limited(MsSimpSolver *solver, const MsIntVec *assumptions, bool simplify, bool turn_off, MsLbool *out)
{
    if (solver->base.failed) return false;
    if (!ms_vec_copy(assumptions, &solver->base.assumptions)) return solver_fail(&solver->base);
    return ms_simp_solve(solver, simplify, turn_off, out);
}
