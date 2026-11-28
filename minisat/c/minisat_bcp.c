#include "minisat_internal.h"

/* SPEC: Find the first watcher equal by reference, ignoring its blocker. */
static size_t watch_index(const MsWatchList *list, MsCRef reference)
{
    const MsWatcher *entries = list->entries.data;
    for (size_t i = 0; i < list->entries.size; ++i)
        if (entries[i].reference == reference) return i;
    return list->entries.size;
}

/* SPEC: Remove one present reference while preserving the order of others. */
static bool watch_remove(MsWatchList *list, MsCRef reference)
{
    size_t i = watch_index(list, reference);
    if (i == list->entries.size) return false;
    MsWatcher *entries = list->entries.data;
    for (; i + 1 < list->entries.size; ++i) entries[i] = entries[i + 1];
    --list->entries.size;
    return true;
}

/* SPEC: Validate the clause's two watch literals against the initialized
 * watch-list domain; return their negations as indices. */
static bool clause_watches(MsSolver *solver, MsCRef reference, size_t *a, size_t *b)
{
    const MsClause *clause = ms_arena_get_const(&solver->arena, reference);
    if (solver->failed || clause == NULL || clause->literals.size < 2)
        return solver_fail(solver);
    int p = clause->literals.data[0], q = clause->literals.data[1];
    if (p < 0 || q < 0 || (size_t)p >= solver->watches.size || (size_t)q >= solver->watches.size)
        return solver_fail(solver);
    *a = (size_t)(p ^ 1);
    *b = (size_t)(q ^ 1);
    if (*a >= solver->watches.size || *b >= solver->watches.size)
        return solver_fail(solver);
    return true;
}

bool ms_solver_attach_clause(MsSolver *solver, MsCRef reference)
{
    size_t a, b;
    if (!clause_watches(solver, reference, &a, &b)) return false;
    const MsClause *clause = ms_arena_get_const(&solver->arena, reference);
    MsWatchList *lists = solver->watches.data;
    /* Through MsWatcherVec pointers, as in ms_watcher_vec_push: AutoCorres2
     * treats ++lists[a].entries.size as a write through a pointer to the
     * non-addressable field size, which is never valid (isabelle/PLAN.md). */
    MsWatcherVec *ea = &lists[a].entries, *eb = &lists[b].entries;
    bool distinct = a != b;
    if (!ms_watcher_vec_reserve(ea, ea->size + (a == b ? 2 : 1)) ||
        (distinct && !ms_watcher_vec_reserve(eb, eb->size + 1)))
        return solver_fail(solver);
    MsWatcher first, second;
    second.reference = reference; first.reference = reference;
    first.blocker = ms_lit_from_int(clause->literals.data[1]);
    second.blocker = ms_lit_from_int(clause->literals.data[0]);
    ea->data[ea->size] = first; ++ea->size;
    eb->data[eb->size] = second; ++eb->size;
    if (clause->learnt) solver->learnts_literals += clause->literals.size;
    else solver->clauses_literals += clause->literals.size;
    return true;
}

bool ms_solver_detach_clause(MsSolver *solver, MsCRef reference, bool strict)
{
    size_t a, b;
    if (!clause_watches(solver, reference, &a, &b)) return false;
    const MsClause *clause = ms_arena_get_const(&solver->arena, reference);
    MsWatchList *lists = solver->watches.data;
    if (strict) {
        if (!watch_remove(&lists[a], reference) || !watch_remove(&lists[b], reference))
            return solver_fail(solver);
    } else {
        size_t needed = (size_t)!lists[a].dirty + (size_t)(a != b && !lists[b].dirty);
        if (!ms_vec_reserve(&solver->dirties, solver->dirties.size + needed))
            return solver_fail(solver);
        if (!lists[a].dirty) {
            lists[a].dirty = true;
            solver->dirties.data[solver->dirties.size] = (int)a; ++solver->dirties.size;
        }
        if (!lists[b].dirty) {
            lists[b].dirty = true;
            solver->dirties.data[solver->dirties.size] = (int)b; ++solver->dirties.size;
        }
    }
    if (clause->learnt) solver->learnts_literals -= clause->literals.size;
    else solver->clauses_literals -= clause->literals.size;
    return true;
}

bool ms_solver_locked(MsSolver *solver, MsCRef reference, bool *out)
{
    const MsClause *clause = ms_arena_get_const(&solver->arena, reference);
    if (solver->failed || clause == NULL || clause->literals.size == 0)
        return solver_fail(solver);
    MsLit first = ms_lit_from_int(clause->literals.data[0]);
    MsLbool value;
    if (!ms_solver_value(solver, first, &value)) return solver_fail(solver);
    MsCRef reason = solver->reasons.data[ms_lit_var(first)];
    *out = ms_lbool_equal(value, MS_TRUE) && reason != MS_CREF_UNDEF && reason == reference;
    return true;
}

bool ms_solver_satisfied(MsSolver *solver, MsCRef reference, bool *out)
{
    const MsClause *clause = ms_arena_get_const(&solver->arena, reference);
    if (solver->failed || clause == NULL) return solver_fail(solver);
    for (size_t i = 0; i < clause->literals.size; ++i) {
        MsLbool value;
        if (!ms_solver_value(solver, ms_lit_from_int(clause->literals.data[i]), &value))
            return solver_fail(solver);
        if (ms_lbool_equal(value, MS_TRUE)) { *out = true; return true; }
    }
    *out = false;
    return true;
}

bool ms_solver_remove_clause(MsSolver *solver, MsCRef reference)
{
    if (!ms_solver_detach_clause(solver, reference, false)) return false;
    bool locked;
    if (!ms_solver_locked(solver, reference, &locked)) return false;
    MsClause *clause = ms_arena_get(&solver->arena, reference);
    if (locked)
        solver->reasons.data[ms_lit_var(ms_lit_from_int(clause->literals.data[0]))] = MS_CREF_UNDEF;
    clause->mark = 1;
    if (!ms_arena_free(&solver->arena, reference)) return solver_fail(solver);
    return true;
}

bool ms_solver_clean_watch(MsSolver *solver, int literal)
{
    if (solver->failed || literal < 0 || (size_t)literal >= solver->watches.size)
        return solver_fail(solver);
    MsWatchList *list = &solver->watches.data[literal];
    MsWatcher *entries = list->entries.data;
    size_t j = 0;
    for (size_t i = 0; i < list->entries.size; ++i) {
        const MsClause *clause = ms_arena_get_const(&solver->arena, entries[i].reference);
        if (clause == NULL) return solver_fail(solver);
        if (clause->mark != 1) entries[j++] = entries[i];
    }
    list->entries.size = j;
    list->dirty = false;
    return true;
}

bool ms_solver_clean_all_watches(MsSolver *solver)
{
    if (solver->failed) return false;
    MsWatchList *lists = solver->watches.data;
    for (size_t i = 0; i < solver->dirties.size; ++i) {
        int literal = solver->dirties.data[i];
        if (literal < 0 || (size_t)literal >= solver->watches.size) return solver_fail(solver);
        if (lists[literal].dirty && !ms_solver_clean_watch(solver, literal)) return false;
    }
    solver->dirties.size = 0;
    return true;
}

bool ms_solver_propagate(MsSolver *solver, MsCRef *conflict)
{
    MsCRef confl = MS_CREF_UNDEF;
    uint64_t num_props = 0;
    if (!ms_solver_clean_all_watches(solver)) return false;
    MsWatchList *lists = solver->watches.data;
    while (solver->qhead < solver->trail.size) {
        MsLit p = ms_lit_from_int(solver->trail.data[solver->qhead]); ++solver->qhead;
        if (p.x < 0 || (size_t)p.x >= solver->watches.size) return solver_fail(solver);
        MsWatchList *list = &lists[p.x];
        MsWatcher *entries = list->entries.data;
        size_t i = 0, j = 0, end = list->entries.size;
        ++num_props;
        while (i < end) {
            MsLit blocker = entries[i].blocker;
            MsLbool value;
            if (!ms_solver_value(solver, blocker, &value)) return solver_fail(solver);
            if (ms_lbool_equal(value, MS_TRUE)) { entries[j++] = entries[i++]; continue; }
            MsCRef cr = entries[i].reference;
            MsClause *clause = ms_arena_get(&solver->arena, cr);
            if (clause == NULL || clause->literals.size < 2) return solver_fail(solver);
            int false_lit = ms_lit_neg(p).x;
            int *literals = clause->literals.data;
            if (literals[0] == false_lit) { literals[0] = literals[1]; literals[1] = false_lit; }
            if (literals[1] != false_lit) return solver_fail(solver);
            ++i;
            MsLit first = ms_lit_from_int(literals[0]);
            MsWatcher watcher;
            watcher.reference = cr;
            watcher.blocker = first;
            if (!ms_solver_value(solver, first, &value)) return solver_fail(solver);
            if (first.x != blocker.x && ms_lbool_equal(value, MS_TRUE)) {
                entries[j++] = watcher;
                continue;
            }
            bool moved = false;
            for (size_t k = 2; k < clause->literals.size; ++k) {
                if (!ms_solver_value(solver, ms_lit_from_int(literals[k]), &value)) return solver_fail(solver);
                if (!ms_lbool_equal(value, MS_FALSE)) {
                    literals[1] = literals[k];
                    literals[k] = false_lit;
                    int index = literals[1] ^ 1;
                    /* On a consistent trail, a nonfalse replacement cannot
                     * watch the current true literal p. This guard also
                     * protects the cached entries pointer from self-realloc. */
                    if (index < 0 || (size_t)index >= solver->watches.size || index == p.x ||
                        !ms_watcher_vec_push(&lists[index].entries, watcher))
                        return solver_fail(solver);
                    moved = true;
                    break;
                }
            }
            if (moved) continue;
            entries[j++] = watcher;
            if (!ms_solver_value(solver, first, &value)) return solver_fail(solver);
            if (ms_lbool_equal(value, MS_FALSE)) {
                confl = cr;
                solver->qhead = solver->trail.size;
                while (i < end) entries[j++] = entries[i++];
            } else if (!ms_solver_unchecked_enqueue(solver, first, cr)) return false;
        }
        list->entries.size = j;
    }
    if (num_props > INT64_MAX || solver->simpDB_props < INT64_MIN + (int64_t)num_props)
        return solver_fail(solver);
    solver->propagations += num_props;
    solver->simpDB_props -= (int64_t)num_props;
    *conflict = confl;
    return true;
}
