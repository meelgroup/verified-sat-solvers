#include "minisat_internal.h"
#include "minisat_report.h"

bool ms_solver_reloc_all(MsSolver *solver, MsArena *target)
{
    if (solver->failed || target == &solver->arena) return solver_fail(solver);
    if (!ms_solver_clean_all_watches(solver)) return false;
    MsWatchList *lists = solver->watches.data;
    for (size_t i = 0; i < solver->watches.size; ++i) {
        MsWatcher *watchers = lists[i].entries.data;
        for (size_t j = 0; j < lists[i].entries.size; ++j)
            if (!ms_arena_reloc(&solver->arena, &watchers[j].reference, target))
                return solver_fail(solver);
    }
    MsCRef *reasons = solver->reasons.data;
    for (size_t i = 0; i < solver->trail.size; ++i) {
        int literal = solver->trail.data[i];
        if (literal < 0 || (size_t)(literal / 2) >= solver->assigns.size)
            return solver_fail(solver);
        size_t var = (size_t)(literal / 2);
        MsCRef reason = reasons[var];
        if (reason != MS_CREF_UNDEF) {
            if (ms_arena_get_const(&solver->arena, reason) == NULL)
                return solver_fail(solver);
            bool relocate = ms_arena_relocated(&solver->arena, reason);
            if (!relocate) {
                if (!ms_solver_locked(solver, reason, &relocate)) return false;
            }
            if (relocate) {
                if (!ms_arena_reloc(&solver->arena, &reasons[var], target)) return solver_fail(solver);
            }
        }
    }
    MsCRef *roots = solver->learnts.data;
    for (size_t i = 0; i < solver->learnts.size; ++i)
        if (!ms_arena_reloc(&solver->arena, &roots[i], target)) return solver_fail(solver);
    roots = solver->clauses.data;
    for (size_t i = 0; i < solver->clauses.size; ++i)
        if (!ms_arena_reloc(&solver->arena, &roots[i], target)) return solver_fail(solver);
    return true;
}

bool ms_solver_garbage_collect(MsSolver *solver)
{
    if (solver->failed) return false;
    if (solver->collect_hook != NULL) {
        MS_COLLECT_HOOK_CALL return solver->collect_hook(solver, solver->collect_context);
    }
    MsArena target;
    /* Core Solver constructs a default allocator; SimpSolver overrides this
     * operation to preserve abstraction fields and relocate extra roots. */
    ms_arena_init(&target, false);
    if (!ms_solver_reloc_all(solver, &target)) {
        ms_arena_release(&target);
        return false;
    }
    if (solver->verbosity >= 2)
        ms_report_garbage_collection(ms_wrap_int(solver->arena.words * UINT32_C(4)),
                                     ms_wrap_int(target.words * UINT32_C(4)));
    ms_arena_move(&target, &solver->arena);
    return true;
}

bool ms_solver_check_garbage(MsSolver *solver, MsReal fraction)
{
    if (solver->failed || !ms_real_ge(fraction, MS_REAL_ZERO)) return solver_fail(solver);
    return ms_real_gt(ms_real_from_uint64(solver->arena.wasted),
                      ms_real_mul(ms_real_from_uint64(solver->arena.words), fraction))
        ? ms_solver_garbage_collect(solver) : true;
}
