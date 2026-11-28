#include "minisat_internal.h"
#include <limits.h>

/* SPEC: Source reduceDB_lt on validated learned-clause references. */
static bool reduction_less(const MsSolver *solver, MsCRef x, MsCRef y)
{
    const MsClause *cx = ms_arena_get_const(&solver->arena, x);
    const MsClause *cy = ms_arena_get_const(&solver->arena, y);
    return cx->literals.size > 2 &&
        (cy->literals.size == 2 || ms_realf_lt(cx->extra.activity, cy->extra.activity));
}

/* SPEC: Source selection-sort cutoff and pivot partition, with explicit scan
 * bounds and smaller-side recursion. Comparator reads a fixed arena only. */
static bool reduction_sort(const MsSolver *solver, MsCRef *refs, size_t n)
{
    while (n > 15) {
        MsCRef pivot = refs[n / 2];
        size_t i = 0, j = n;
        for (;;) {
            while (i < n && reduction_less(solver, refs[i], pivot)) ++i;
            do {
                if (j == 0) return false;
                --j;
            } while (reduction_less(solver, pivot, refs[j]));
            if (i >= n) return false;
            if (i >= j) break;
            MsCRef tmp = refs[i]; refs[i] = refs[j]; refs[j] = tmp;
            ++i;
        }
        if (i == 0 || i >= n) return false;
        if (i < n - i) {
            if (!reduction_sort(solver, refs, i)) return false;
            refs += i; n -= i;
        } else {
            if (!reduction_sort(solver, refs + i, n - i)) return false;
            n = i;
        }
    }
    for (size_t i = 0; i + 1 < n; ++i) {
        size_t best = i;
        for (size_t j = i + 1; j < n; ++j)
            if (reduction_less(solver, refs[j], refs[best])) best = j;
        MsCRef tmp = refs[i]; refs[i] = refs[best]; refs[best] = tmp;
    }
    return true;
}

bool ms_solver_remove_satisfied(MsSolver *solver, MsCRefVec *roots)
{
    if (solver->failed || (roots != &solver->clauses && roots != &solver->learnts))
        return solver_fail(solver);
    MsCRef *refs = roots->data;
    size_t kept = 0;
    for (size_t i = 0; i < roots->size; ++i) {
        bool satisfied;
        if (!ms_solver_satisfied(solver, refs[i], &satisfied)) return false;
        if (satisfied) {
            if (!ms_solver_remove_clause(solver, refs[i])) return false;
        } else refs[kept++] = refs[i];
    }
    roots->size = kept;
    return true;
}

bool ms_solver_rebuild_order_heap(MsSolver *solver)
{
    if (solver->failed) return false;
    MsIntVec variables;
    ms_vec_init(&variables);
    bool success = true;
    for (size_t v = 0; v < solver->assigns.size; ++v) {
        MsLbool value;
        value.value = (uint8_t)solver->assigns.data[v];
        if (solver->decision.data[v] && ms_lbool_equal(value, MS_UNDEF)) {
            if (v > INT_MAX || !ms_vec_push(&variables, (int)v)) {
                success = false; break;
            }
        }
    }
    if (success) success = ms_heap_build(&solver->order_heap, &variables);
    ms_vec_clear(&variables, true);
    return success ? true : solver_fail(solver);
}

bool ms_solver_reduce_db(MsSolver *solver)
{
    if (solver->failed) return false;
    size_t n = solver->learnts.size;
    /* No priority is read when empty. Avoid the source's unused floating
     * division by zero; floating exception flags are outside this model. */
    if (n == 0) return ms_solver_check_garbage(solver, solver->garbage_frac);
    MsReal extra_limit = ms_real_div(solver->cla_inc, ms_real_from_size(n));
    MsCRef *refs = solver->learnts.data;
    for (size_t i = 0; i < n; ++i) {
        const MsClause *clause = ms_arena_get_const(&solver->arena, refs[i]);
        if (clause == NULL || !clause->learnt || !clause->has_extra || clause->literals.size < 2)
            return solver_fail(solver);
    }
    if (!reduction_sort(solver, refs, n)) return solver_fail(solver);
    size_t kept = 0;
    for (size_t i = 0; i < n; ++i) {
        const MsClause *clause = ms_arena_get_const(&solver->arena, refs[i]);
        bool locked = false;
        if (clause->literals.size > 2 && !ms_solver_locked(solver, refs[i], &locked)) return false;
        bool unlocked = !locked;
        if (clause->literals.size > 2 && unlocked &&
            (i < n / 2 || ms_real_lt(ms_real_from_realf(clause->extra.activity), extra_limit))) {
            if (!ms_solver_remove_clause(solver, refs[i])) return false;
        } else refs[kept++] = refs[i];
    }
    solver->learnts.size = kept;
    return ms_solver_check_garbage(solver, solver->garbage_frac);
}

bool ms_solver_simplify(MsSolver *solver, bool *out)
{
    if (solver->failed || solver->trail_lim.size != 0) return solver_fail(solver);
    if (!solver->ok) { *out = false; return true; }
    MsCRef conflict;
    if (!ms_solver_propagate(solver, &conflict)) return false;
    if (conflict != MS_CREF_UNDEF) {
        solver->ok = false;
        *out = false;
        return true;
    }
    if ((solver->simpDB_assigns >= 0 && solver->trail.size == (size_t)solver->simpDB_assigns) ||
        solver->simpDB_props > 0) {
        *out = true;
        return true;
    }
    /* Sequential tests instead of `||` chains: see isabelle/PLAN.md item 6. */
    if (!ms_solver_remove_satisfied(solver, &solver->learnts)) return false;
    if (solver->remove_satisfied && !ms_solver_remove_satisfied(solver, &solver->clauses)) return false;
    if (!ms_solver_check_garbage(solver, solver->garbage_frac)) return false;
    if (!ms_solver_rebuild_order_heap(solver)) return false;
    if (solver->trail.size > INT_MAX) return solver_fail(solver);
    if (solver->clauses_literals > INT64_MAX) return solver_fail(solver);
    if (solver->learnts_literals > (uint64_t)INT64_MAX - solver->clauses_literals)
        return solver_fail(solver);
    solver->simpDB_assigns = (int)solver->trail.size;
    solver->simpDB_props = (int64_t)(solver->clauses_literals + solver->learnts_literals);
    *out = true;
    return true;
}
