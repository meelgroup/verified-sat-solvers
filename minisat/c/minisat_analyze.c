#include "minisat_internal.h"

/* SPEC: Validate a literal's metadata index before analysis accesses and
 * return its variable; on an invalid index mark the solver failed (as
 * solver_fail) and return -1. The variable is returned by value rather than
 * through an int out-pointer: AutoCorres2 cannot abstract an address-taken
 * int local in this unit (isabelle/PLAN.md item 6). */
static int analysis_var(MsSolver *solver, int literal)
{
    if (solver->failed || literal < 0 || (size_t)(literal / 2) >= solver->assigns.size) {
        solver->failed = true;
        return -1;
    }
    return literal / 2;
}

/* SPEC: Compute the source's 32-bit decision-level abstraction. */
static uint32_t analysis_abstract_level(const MsSolver *solver, int var)
{
    return UINT32_C(1) << ((unsigned)solver->levels.data[var] & 31);
}

bool ms_solver_clause_bump(MsSolver *solver, MsCRef reference)
{
    MsClause *clause = ms_arena_get(&solver->arena, reference);
    if (solver->failed || clause == NULL || !clause->learnt || !clause->has_extra)
        return solver_fail(solver);
    /* Source float += double: widen, add in double, round to float. */
    clause->extra.activity = ms_realf_from_real(ms_real_add(ms_real_from_realf(clause->extra.activity), solver->cla_inc));
    if (ms_real_gt(ms_real_from_realf(clause->extra.activity), MS_REAL_1E20)) {
        const MsCRef *refs = solver->learnts.data;
        for (size_t i = 0; i < solver->learnts.size; ++i) {
            MsClause *c = ms_arena_get(&solver->arena, refs[i]);
            if (c == NULL || !c->learnt || !c->has_extra) return solver_fail(solver);
            c->extra.activity = ms_realf_from_real(ms_real_mul(ms_real_from_realf(c->extra.activity), MS_REAL_1E_20));
        }
        solver->cla_inc = ms_real_mul(solver->cla_inc, MS_REAL_1E_20);
    }
    return true;
}

bool ms_solver_clause_decay(MsSolver *solver)
{
    if (solver->failed) return false;
    solver->cla_inc = ms_real_mul(solver->cla_inc, ms_real_div(MS_REAL_ONE, solver->clause_decay));
    return true;
}

bool ms_solver_lit_redundant(MsSolver *solver, MsLit literal, uint32_t abstract_levels, bool *out)
{
    int var;
    var = analysis_var(solver, literal.x);
    if (var < 0) return false;
    solver->analyze_stack.size = 0;
    if (!ms_vec_push(&solver->analyze_stack, literal.x)) return solver_fail(solver);
    size_t top = solver->analyze_toclear.size;
    while (solver->analyze_stack.size > 0) {
        int encoded = solver->analyze_stack.data[solver->analyze_stack.size - 1];
        var = analysis_var(solver, encoded);
        if (var < 0) return false;
        MsCRef reason = solver->reasons.data[var];
        const MsClause *clause = ms_arena_get_const(&solver->arena, reason);
        if (reason == MS_CREF_UNDEF || clause == NULL) return solver_fail(solver);
        --solver->analyze_stack.size;
        for (size_t i = 1; i < clause->literals.size; ++i) {
            int p = clause->literals.data[i];
            var = analysis_var(solver, p);
            if (var < 0) return false;
            if (!solver->seen.data[var] && solver->levels.data[var] > 0) {
                reason = solver->reasons.data[var];
                if (reason != MS_CREF_UNDEF && (analysis_abstract_level(solver, var) & abstract_levels) != 0) {
                    solver->seen.data[var] = 1;
                    if (!ms_vec_push(&solver->analyze_stack, p) ||
                        !ms_vec_push(&solver->analyze_toclear, p)) return solver_fail(solver);
                } else {
                    for (size_t j = top; j < solver->analyze_toclear.size; ++j) {
                        var = analysis_var(solver, solver->analyze_toclear.data[j]);
                        if (var < 0) return false;
                        solver->seen.data[var] = 0;
                    }
                    solver->analyze_toclear.size = top;
                    *out = false;
                    return true;
                }
            }
        }
    }
    *out = true;
    return true;
}

bool ms_solver_analyze(MsSolver *solver, MsCRef conflict, MsIntVec *learned, int *backjump)
{
    if (solver->failed || solver->trail_lim.size == 0 || learned->size != 0)
        return solver_fail(solver);
    size_t path_count = 0, index = solver->trail.size;
    int p = MS_LIT_UNDEF.x;
    if (!ms_vec_push(learned, 0)) return solver_fail(solver);
    do {
        const MsClause *clause = ms_arena_get_const(&solver->arena, conflict);
        if (conflict == MS_CREF_UNDEF || clause == NULL) return solver_fail(solver);
        if (clause->learnt && !ms_solver_clause_bump(solver, conflict)) return false;
        for (size_t j = p == MS_LIT_UNDEF.x ? 0 : 1; j < clause->literals.size; ++j) {
            int q = clause->literals.data[j], var;
            var = analysis_var(solver, q);
            if (var < 0) return false;
            if (!solver->seen.data[var] && solver->levels.data[var] > 0) {
                if (!ms_solver_var_bump(solver, var, solver->var_inc)) return false;
                solver->seen.data[var] = 1;
                if ((size_t)solver->levels.data[var] >= solver->trail_lim.size) ++path_count;
                else if (!ms_vec_push(learned, q)) return solver_fail(solver);
            }
        }
        bool found = false;
        int var = 0;
        while (index > 0) {
            --index;
            p = solver->trail.data[index];
            var = analysis_var(solver, p);
            if (var < 0) return false;
            if (solver->seen.data[var]) { found = true; break; }
        }
        if (!found || path_count == 0) return solver_fail(solver);
        conflict = solver->reasons.data[var];
        solver->seen.data[var] = 0;
        --path_count;
    } while (path_count > 0);
    learned->data[0] = p ^ 1;
    if (!ms_vec_copy(learned, &solver->analyze_toclear)) return solver_fail(solver);
    size_t kept = 1;
    if (solver->ccmin_mode == 2) {
        uint32_t abstract_levels = 0;
        for (size_t i = 1; i < learned->size; ++i) {
            int var;
            var = analysis_var(solver, learned->data[i]);
            if (var < 0) return false;
            abstract_levels |= analysis_abstract_level(solver, var);
        }
        for (size_t i = 1; i < learned->size; ++i) {
            int var;
            var = analysis_var(solver, learned->data[i]);
            if (var < 0) return false;
            bool redundant = false;
            if (solver->reasons.data[var] != MS_CREF_UNDEF) {
                if (!ms_solver_lit_redundant(solver, ms_lit_from_int(learned->data[i]), abstract_levels, &redundant))
                    return false;
            }
            if (!redundant) learned->data[kept++] = learned->data[i];
        }
    } else if (solver->ccmin_mode == 1) {
        for (size_t i = 1; i < learned->size; ++i) {
            int var;
            var = analysis_var(solver, learned->data[i]);
            if (var < 0) return false;
            MsCRef reason = solver->reasons.data[var];
            if (reason == MS_CREF_UNDEF) learned->data[kept++] = learned->data[i];
            else {
                const MsClause *clause = ms_arena_get_const(&solver->arena, reason);
                if (clause == NULL) return solver_fail(solver);
                for (size_t k = 1; k < clause->literals.size; ++k) {
                    var = analysis_var(solver, clause->literals.data[k]);
                    if (var < 0) return false;
                    if (!solver->seen.data[var] && solver->levels.data[var] > 0) {
                        learned->data[kept++] = learned->data[i];
                        break;
                    }
                }
            }
        }
    } else kept = learned->size;
    solver->max_literals += learned->size;
    learned->size = kept;
    solver->tot_literals += learned->size;
    if (learned->size == 1) *backjump = 0;
    else {
        size_t max_i = 1;
        for (size_t i = 2; i < learned->size; ++i) {
            int v, max_v;
            v = analysis_var(solver, learned->data[i]);
            if (v < 0) return false;
            max_v = analysis_var(solver, learned->data[max_i]);
            if (max_v < 0) return false;
            if (solver->levels.data[v] > solver->levels.data[max_v]) max_i = i;
        }
        int literal = learned->data[max_i], var;
        var = analysis_var(solver, literal);
        if (var < 0) return false;
        learned->data[max_i] = learned->data[1];
        learned->data[1] = literal;
        *backjump = solver->levels.data[var];
    }
    for (size_t j = 0; j < solver->analyze_toclear.size; ++j) {
        int var;
        var = analysis_var(solver, solver->analyze_toclear.data[j]);
        if (var < 0) return false;
        solver->seen.data[var] = 0;
    }
    return true;
}

bool ms_solver_analyze_final(MsSolver *solver, MsLit literal, MsIntVec *conflict)
{
    int var;
    var = analysis_var(solver, literal.x);
    if (var < 0) return false;
    conflict->size = 0;
    if (!ms_vec_push(conflict, literal.x)) return solver_fail(solver);
    if (solver->trail_lim.size == 0) return true;
    solver->seen.data[var] = 1;
    size_t first = (size_t)solver->trail_lim.data[0];
    for (size_t i = solver->trail.size; i > first; --i) {
        int x;
        x = analysis_var(solver, solver->trail.data[i - 1]);
        if (x < 0) return false;
        if (solver->seen.data[x]) {
            MsCRef reason = solver->reasons.data[x];
            if (reason == MS_CREF_UNDEF) {
                bool root = solver->levels.data[x] <= 0;
                if (root || !ms_vec_push(conflict, solver->trail.data[i - 1] ^ 1)) return solver_fail(solver);
            } else {
                const MsClause *clause = ms_arena_get_const(&solver->arena, reason);
                if (clause == NULL) return solver_fail(solver);
                for (size_t j = 1; j < clause->literals.size; ++j) {
                    int v;
                    v = analysis_var(solver, clause->literals.data[j]);
                    if (v < 0) return false;
                    if (solver->levels.data[v] > 0) solver->seen.data[v] = 1;
                }
            }
            solver->seen.data[x] = 0;
        }
    }
    solver->seen.data[var] = 0;
    return true;
}
