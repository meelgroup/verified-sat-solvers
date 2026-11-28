#include "minisat_internal.h"
#include "minisat_report.h"
#include <limits.h>

/* SPEC: Decode wrapped budget bits as signed two's-complement, avoiding
 * implementation-defined out-of-range unsigned-to-signed conversion. */
static int64_t budget_at(uint64_t count, int64_t delta)
{
    uint64_t bits = count + (uint64_t)delta;
    return bits <= INT64_MAX ? (int64_t)bits : -1 - (int64_t)(UINT64_MAX - bits);
}

bool ms_solver_within_budget(const MsSolver *solver)
{
    return !solver->failed && !ms_solver_interrupted(solver) &&
        (solver->conflict_budget < 0 || solver->conflicts < (uint64_t)solver->conflict_budget) &&
        (solver->propagation_budget < 0 || solver->propagations < (uint64_t)solver->propagation_budget);
}

bool ms_solver_interrupted(const MsSolver *solver)
{
    if (solver->asynch_interrupt) return true;
    if (solver->interrupt_hook == NULL) return false;
    MS_INTERRUPT_HOOK_CALL return solver->interrupt_hook(solver->interrupt_context);
}

bool ms_solver_set_conf_budget(MsSolver *solver, int64_t delta)
{
    if (solver->failed) return false;
    solver->conflict_budget = budget_at(solver->conflicts, delta);
    return true;
}

bool ms_solver_set_prop_budget(MsSolver *solver, int64_t delta)
{
    if (solver->failed) return false;
    solver->propagation_budget = budget_at(solver->propagations, delta);
    return true;
}

bool ms_solver_budget_off(MsSolver *solver)
{
    if (solver->failed) return false;
    solver->propagation_budget = -1; solver->conflict_budget = -1;
    return true;
}

bool ms_solver_interrupt(MsSolver *solver, bool interrupted)
{
    if (solver->failed) return false;
    solver->asynch_interrupt = interrupted;
    return true;
}

/* SPEC: Preserve libm pow for positive exponents, including its rounding.
 * The zero-exponent identity holds for the source's valid parameter domain. */
static MsReal search_power(MsReal base, int exponent)
{
    return exponent == 0 ? MS_REAL_ONE : ms_real_pow(base, ms_real_from_int(exponent));
}

bool ms_solver_progress_estimate(MsSolver *solver, MsReal *out)
{
    if (solver->failed || solver->trail_lim.size > INT_MAX) return solver_fail(solver);
    MsReal n = ms_real_from_size(solver->assigns.size);
    MsReal factor = ms_real_div(MS_REAL_ONE, n), progress = MS_REAL_ZERO;
    size_t begin = 0;
    for (size_t i = 0; i <= solver->trail_lim.size; ++i) {
        int separator = i == solver->trail_lim.size ? 0 : solver->trail_lim.data[i];
        if (separator < 0) return solver_fail(solver);
        size_t end = i == solver->trail_lim.size ? solver->trail.size : (size_t)separator;
        if (begin > end || end > solver->trail.size) return solver_fail(solver);
        /* Source: progress += pow(F, i) * (end - beg) (one expression). */
        progress = ms_real_add_mul(progress, search_power(factor, (int)i), ms_real_from_size(end - begin));
        begin = end;
    }
    /* Match the source's NaN for zero variables on the selected IEEE target.
     * Floating exception flags are outside the observable-state relation. */
    *out = ms_real_div(progress, n);
    return true;
}

bool ms_solver_luby(MsReal base, int index, MsReal *out)
{
    if (index < 0 || index == INT_MAX) return false;
    uint32_t x = (uint32_t)index, size = 1;
    int sequence = 0;
    while (size < x + 1) { ++sequence; size = 2 * size + 1; }
    while (size - 1 != x) {
        size = (size - 1) >> 1;
        if (size == 0 || sequence == 0) return false;
        --sequence;
        x %= size;
    }
    *out = search_power(base, sequence);
    return true;
}

/* SPEC: Free local learned-clause scratch and report a normal search result. */
static bool search_finish(MsIntVec *scratch, MsLbool result, MsLbool *out)
{
    ms_vec_clear(scratch, true);
    *out = result;
    return true;
}

/* Outcome of one search step (helpers of ms_solver_search). */
enum { SEARCH_FAIL = 0, SEARCH_CONTINUE = 1, SEARCH_FALSE = 2, SEARCH_TRUE = 3, SEARCH_UNDEF = 4 };

/* SPEC: Conflict step of ms_solver_search after conflict counting: learn,
 * backjump, enqueue the asserting literal and adjust learnt-size limits.
 * Split out of ms_solver_search (behavior unchanged): AutoCorres2's L2 phase
 * breaks down on the single large function (isabelle/PLAN.md item 6). */
static int search_conflict(MsSolver *solver, MsCRef conflict, MsIntVec *learned)
{
    if (solver->trail_lim.size == 0) return SEARCH_FALSE;
    learned->size = 0;
    MsIntSlot backjump;
    if (!ms_solver_analyze(solver, conflict, learned, &backjump.value)) return SEARCH_FAIL;
    if (!ms_solver_cancel_until(solver, backjump.value)) return SEARCH_FAIL;
    MsCRef reason = MS_CREF_UNDEF;
    if (learned->size != 1) {
        if (learned->size < 2) return SEARCH_FAIL;
        if (!ms_arena_alloc(&solver->arena, learned, true, &reason)) return SEARCH_FAIL;
        if (!ms_cref_vec_push(&solver->learnts, reason)) return SEARCH_FAIL;
        if (!ms_solver_attach_clause(solver, reason)) return SEARCH_FAIL;
        if (!ms_solver_clause_bump(solver, reason)) return SEARCH_FAIL;
    }
    if (!ms_solver_unchecked_enqueue(solver, ms_lit_from_int(learned->data[0]), reason)) return SEARCH_FAIL;
    if (!ms_solver_var_decay(solver)) return SEARCH_FAIL;
    if (!ms_solver_clause_decay(solver)) return SEARCH_FAIL;
    --solver->learntsize_adjust_cnt;
    if (solver->learntsize_adjust_cnt == 0) {
        solver->learntsize_adjust_confl = ms_real_mul(solver->learntsize_adjust_confl, solver->learntsize_adjust_inc);
        MsRealInt count = ms_real_to_int(solver->learntsize_adjust_confl);
        /* count.value >= 1 follows from the first two tests on IEEE targets;
         * it is checked so that the decrement above never overflows. */
        if (!(ms_real_ge(solver->learntsize_adjust_confl, MS_REAL_ONE) && count.ok && count.value >= 1))
            return SEARCH_FAIL;
        solver->learntsize_adjust_cnt = count.value;
        solver->max_learnts = ms_real_mul(solver->max_learnts, solver->learntsize_inc);
        if (solver->verbosity >= 1) {
            MsRealInt limit = ms_real_to_int(solver->max_learnts);
            if (!limit.ok) return SEARCH_FAIL;
            size_t root = solver->trail_lim.size == 0 ? solver->trail.size : (size_t)solver->trail_lim.data[0];
            MsReal progress;
            if (!ms_solver_progress_estimate(solver, &progress)) return SEARCH_FAIL;
            ms_report_search_progress((int)solver->conflicts, ms_wrap_int((uint32_t)(solver->dec_vars - (uint64_t)root)),
                (int)solver->clauses.size, (int)solver->clauses_literals, limit.value,
                (int)solver->learnts.size, solver->learnts_literals, solver->learnts.size, progress);
        }
    }
    return SEARCH_CONTINUE;
}

/* SPEC: No-conflict step of ms_solver_search after the budget test:
 * simplify at root, reduce the learnt database, then take the next
 * assumption or branching decision. Split out like search_conflict. */
static int search_decide(MsSolver *solver)
{
    if (solver->trail_lim.size == 0) {
        bool consistent;
        if (!ms_solver_simplify(solver, &consistent)) return SEARCH_FAIL;
        if (!consistent) return SEARCH_FALSE;
    }
    if (ms_real_ge(ms_real_sub(ms_real_from_size(solver->learnts.size), ms_real_from_size(solver->trail.size)),
                   solver->max_learnts))
        if (!ms_solver_reduce_db(solver)) return SEARCH_FAIL;
    MsLit next = MS_LIT_UNDEF;
    while (solver->trail_lim.size < solver->assumptions.size) {
        MsLit literal = ms_lit_from_int(solver->assumptions.data[solver->trail_lim.size]);
        MsLbool value;
        if (!ms_solver_value(solver, literal, &value)) return SEARCH_FAIL;
        if (ms_lbool_equal(value, MS_TRUE)) {
            if (!ms_solver_new_decision_level(solver)) return SEARCH_FAIL;
        } else if (ms_lbool_equal(value, MS_FALSE)) {
            if (!ms_solver_analyze_final(solver, ms_lit_neg(literal), &solver->conflict)) return SEARCH_FAIL;
            return SEARCH_FALSE;
        } else { next = literal; break; }
    }
    if (ms_lit_equal(next, MS_LIT_UNDEF)) {
        ++solver->decisions;
        if (!ms_solver_pick_branch_lit(solver, &next)) return SEARCH_FAIL;
        if (ms_lit_equal(next, MS_LIT_UNDEF)) return SEARCH_TRUE;
    }
    if (!ms_solver_new_decision_level(solver)) return SEARCH_FAIL;
    if (!ms_solver_unchecked_enqueue(solver, next, MS_CREF_UNDEF)) return SEARCH_FAIL;
    return SEARCH_CONTINUE;
}

/* SPEC: Budget-exhausted step of ms_solver_search: record the progress
 * estimate and backtrack to level 0. Split out like search_conflict (an
 * early exit inside this branch of the loop makes AutoCorres2's L2 phase
 * break down, isabelle/PLAN.md item 6). */
static int search_stop(MsSolver *solver)
{
    if (!ms_solver_progress_estimate(solver, &solver->progress_estimate)) return SEARCH_FAIL;
    if (!ms_solver_cancel_until(solver, 0)) return SEARCH_FAIL;
    return SEARCH_UNDEF;
}

bool ms_solver_search(MsSolver *solver, int conflict_limit, MsLbool *out)
{
    if (solver->failed || !solver->ok || solver->learntsize_adjust_cnt <= 0)
        return solver_fail(solver);
    MsIntVec learned;
    ms_vec_init(&learned);
    int conflict_count = 0;
    ++solver->starts;
    for (;;) {
        MsCRef conflict;
        if (!ms_solver_propagate(solver, &conflict)) break;
        int status;
        if (conflict != MS_CREF_UNDEF) {
            ++solver->conflicts;
            if (conflict_count == INT_MAX) break;
            ++conflict_count;
            status = search_conflict(solver, conflict, &learned);
        } else if ((conflict_limit >= 0 && conflict_count >= conflict_limit) || !ms_solver_within_budget(solver)) {
            status = search_stop(solver);
        } else {
            status = search_decide(solver);
        }
        if (status == SEARCH_FAIL) break;
        if (status == SEARCH_UNDEF) return search_finish(&learned, MS_UNDEF, out);
        if (status == SEARCH_FALSE) return search_finish(&learned, MS_FALSE, out);
        if (status == SEARCH_TRUE) return search_finish(&learned, MS_TRUE, out);
    }
    ms_vec_clear(&learned, true);
    return solver_fail(solver);
}

bool ms_solver_solve(MsSolver *solver, MsLbool *out)
{
    if (solver->failed) return false;
    solver->conflict.size = 0; solver->model.size = 0;
    if (!solver->ok) { *out = MS_FALSE; return true; }
    ++solver->solves;
    solver->max_learnts = ms_real_mul(ms_real_from_size(solver->clauses.size), solver->learntsize_factor);
    solver->learntsize_adjust_confl = ms_real_from_int(solver->learntsize_adjust_start_confl);
    if (solver->learntsize_adjust_start_confl <= 0) return solver_fail(solver);
    solver->learntsize_adjust_cnt = solver->learntsize_adjust_start_confl;
    MsLbool status = MS_UNDEF;
    if (solver->verbosity >= 1) ms_report_search_header();
    int restart = 0;
    while (ms_lbool_equal(status, MS_UNDEF)) {
        MsReal base;
        if (solver->luby_restart) {
            if (!ms_solver_luby(solver->restart_inc, restart, &base)) return solver_fail(solver);
        } else base = search_power(solver->restart_inc, restart);
        MsRealInt limit = ms_real_to_int(ms_real_mul(base, ms_real_from_int(solver->restart_first)));
        /* With the source's option ranges (rfirst >= 1, rinc > 1) the limit
         * is at least 1, so a negative value never occurs; the check makes
         * every search call conflict-bounded (termination of solve). */
        if (!limit.ok || limit.value < 0) return solver_fail(solver);
        if (!ms_solver_search(solver, limit.value, &status)) return false;
        if (!ms_solver_within_budget(solver)) break;
        if (restart == INT_MAX) return solver_fail(solver);
        ++restart;
    }
    if (solver->verbosity >= 1) ms_report_rule();
    if (ms_lbool_equal(status, MS_TRUE)) {
        if (!ms_vec_copy(&solver->assigns, &solver->model)) return solver_fail(solver);
    } else if (ms_lbool_equal(status, MS_FALSE) && solver->conflict.size == 0) solver->ok = false;
    if (!ms_solver_cancel_until(solver, 0)) return false;
    *out = status;
    return true;
}

bool ms_solver_solve_limited(MsSolver *solver, const MsIntVec *assumptions, MsLbool *out)
{
    if (solver->failed) return false;
    if (!ms_vec_copy(assumptions, &solver->assumptions)) return solver_fail(solver);
    return ms_solver_solve(solver, out);
}
