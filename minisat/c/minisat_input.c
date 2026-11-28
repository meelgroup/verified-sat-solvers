#include "minisat_internal.h"

/* SPEC: Source selectionSort for integer literal encodings, used at n<=15. */
static void literal_selection_sort(int *array, size_t n)
{
    for (size_t i = 0; i + 1 < n; ++i) {
        size_t best = i;
        for (size_t j = i + 1; j < n; ++j)
            if (array[j] < array[best]) best = j;
        int tmp = array[i]; array[i] = array[best]; array[best] = tmp;
    }
}

/* SPEC: Source middle-pivot partition and selection-sort cutoff. Recurse on
 * the smaller disjoint partition and iterate the larger one, bounding stack
 * depth; pure literal comparison makes this call-order change unobservable.
 * Scan bounds are checked explicitly before every pivot-comparison access. */
static bool literal_sort(int *array, size_t n)
{
    while (n > 15) {
        int pivot = array[n / 2];
        size_t i = 0, j = n;
        for (;;) {
            while (i < n && array[i] < pivot) ++i;
            do {
                if (j == 0) return false;
                --j;
            } while (pivot < array[j]);
            if (i >= n) return false;
            if (i >= j) break;
            int tmp = array[i]; array[i] = array[j]; array[j] = tmp;
            ++i;
        }
        if (i == 0 || i >= n) return false;
        if (i < n - i) {
            if (!literal_sort(array, i)) return false;
            array += i;
            n -= i;
        } else {
            if (!literal_sort(array + i, n - i)) return false;
            n = i;
        }
    }
    literal_selection_sort(array, n);
    return true;
}

bool ms_solver_add_clause(MsSolver *solver, MsIntVec *literals, bool *accepted)
{
    if (solver->failed || solver->trail_lim.size != 0) return solver_fail(solver);
    if (!solver->ok) { *accepted = false; return true; }
    for (size_t i = 0; i < literals->size; ++i)
        if (literals->data[i] < 0 || (size_t)(literals->data[i] / 2) >= solver->assigns.size)
            return solver_fail(solver);
    if (!literal_sort(literals->data, literals->size)) return solver_fail(solver);
    int previous = MS_LIT_UNDEF.x;
    size_t j = 0;
    for (size_t i = 0; i < literals->size; ++i) {
        int literal = literals->data[i];
        MsLbool value;
        if (!ms_solver_value(solver, ms_lit_from_int(literal), &value)) return solver_fail(solver);
        if (ms_lbool_equal(value, MS_TRUE) || literal == (previous ^ 1)) {
            *accepted = true;
            return true;
        } else if (!ms_lbool_equal(value, MS_FALSE) && literal != previous) {
            previous = literal; literals->data[j++] = previous;
        }
    }
    literals->size = j;
    if (j == 0) {
        solver->ok = false;
    } else if (j == 1) {
        if (!ms_solver_unchecked_enqueue(solver, ms_lit_from_int(literals->data[0]), MS_CREF_UNDEF))
            return false;
        MsCRef conflict;
        if (!ms_solver_propagate(solver, &conflict)) return false;
        solver->ok = conflict == MS_CREF_UNDEF;
    } else {
        MsCRef reference;
        if (!ms_arena_alloc(&solver->arena, literals, false, &reference) ||
            !ms_cref_vec_push(&solver->clauses, reference)) return solver_fail(solver);
        if (!ms_solver_attach_clause(solver, reference)) return false;
    }
    *accepted = solver->ok;
    return true;
}
