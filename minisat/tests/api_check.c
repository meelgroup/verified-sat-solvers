/* Standalone pure-C test suite for MiniSAT core solver, simplifier, and C API.
 * Checks SAT model soundness and UNSAT completeness against exhaustive truth
 * tables, assumptions, variable elimination + model reconstruction, and
 * regression cases for interrupt-in-subsumption (A11/SR3b) and rcheck (A14/SR6). */
#include "../c/minisat_api.h"
#include "../c/minisat_real_native.h"
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static bool eval_clause(uint32_t mask, const int *lits, size_t len)
{
    for (size_t i = 0; i < len; ++i) {
        int v = lits[i] / 2;
        bool sign = (lits[i] & 1) != 0;
        bool val = ((mask >> v) & 1u) != 0;
        if (val != sign) return true;
    }
    return false;
}

static bool has_satisfying_assignment(int nvars, const int clauses[][4], const size_t *lens,
                                      size_t nclauses, const int *assumps, size_t nassumps)
{
    for (uint32_t mask = 0; mask < (1u << nvars); ++mask) {
        bool ok = true;
        for (size_t i = 0; i < nclauses && ok; ++i)
            ok = eval_clause(mask, clauses[i], lens[i]);
        for (size_t j = 0; j < nassumps && ok; ++j)
            ok = eval_clause(mask, &assumps[j], 1);
        if (ok) return true;
    }
    return false;
}

static uint32_t model_mask(const MsSolver *s, int nvars)
{
    assert(s->model.size >= (size_t)nvars);
    uint32_t mask = 0;
    for (int v = 0; v < nvars; ++v) {
        MsLbool mv;
        assert(ms_solver_model_value_var(s, v, &mv));
        assert(mv.value == 0 || mv.value == 1); /* total {TRUE, FALSE} */
        if (mv.value == 0) mask |= (1u << v);
    }
    return mask;
}

static void check_random_instances(void)
{
    uint32_t rng = 0x9e3779b9u;
    for (int sample = 0; sample < 64; ++sample) {
        const int nvars = 6;
        const size_t nclauses = 12 + (size_t)(sample % 14);
        int clauses[32][4];
        size_t lens[32];
        for (size_t i = 0; i < nclauses; ++i) {
            rng = rng * 1664525u + 1013904223u;
            size_t len = 1 + (rng % 3);
            lens[i] = len;
            for (size_t j = 0; j < len; ++j) {
                rng = rng * 1664525u + 1013904223u;
                int v = (int)(rng % (uint32_t)nvars);
                int sgn = (int)((rng >> 8) & 1u);
                clauses[i][j] = 2 * v + sgn;
            }
        }

        MsSolver core;
        MsSimpSolver simp;
        ms_solver_init(&core);
        assert(ms_simp_init(&simp));
        for (int v = 0; v < nvars; ++v) {
            int cv = -1, sv = -1;
            assert(ms_solver_new_var(&core, true, true, &cv) && cv == v);
            assert(ms_simp_new_var(&simp, true, true, &sv) && sv == v);
        }
        assert(ms_solver_n_vars(&core) == (size_t)nvars);
        assert(ms_solver_n_vars(&simp.base) == (size_t)nvars);

        for (size_t i = 0; i < nclauses; ++i) {
            MsLit lits[4];
            for (size_t j = 0; j < lens[i]; ++j)
                lits[j] = ms_lit_from_int(clauses[i][j]);
            bool cok = false, sok = false;
            if (lens[i] == 1) {
                assert(ms_solver_add_unit(&core, lits[0], &cok));
                assert(ms_simp_add_unit(&simp, lits[0], &sok));
            } else if (lens[i] == 2) {
                assert(ms_solver_add_binary(&core, lits[0], lits[1], &cok));
                assert(ms_simp_add_binary(&simp, lits[0], lits[1], &sok));
            } else {
                assert(ms_solver_add_ternary(&core, lits[0], lits[1], lits[2], &cok));
                assert(ms_simp_add_ternary(&simp, lits[0], lits[1], lits[2], &sok));
            }
        }

        bool truth_sat = has_satisfying_assignment(nvars, clauses, lens, nclauses, NULL, 0);
        bool cres = false, sres = false;
        assert(ms_solver_solve0(&core, &cres));
        assert(ms_simp_solve0(&simp, true, true, &sres));
        assert(cres == truth_sat && sres == truth_sat);
        if (truth_sat) {
            uint32_t cm = model_mask(&core, nvars);
            uint32_t sm = model_mask(&simp.base, nvars);
            for (size_t i = 0; i < nclauses; ++i) {
                assert(eval_clause(cm, clauses[i], lens[i]));
                assert(eval_clause(sm, clauses[i], lens[i]));
            }
        }

        /* Also check solve under a 1-literal assumption on core solver. */
        int assump_code = 2 * (sample % nvars) + (sample & 1);
        MsLit alit = ms_lit_from_int(assump_code);
        bool truth_asat = has_satisfying_assignment(nvars, clauses, lens, nclauses, &assump_code, 1);
        bool ares = false;
        assert(ms_solver_solve1(&core, alit, &ares));
        assert(ares == truth_asat);
        if (truth_asat) {
            uint32_t am = model_mask(&core, nvars);
            for (size_t i = 0; i < nclauses; ++i)
                assert(eval_clause(am, clauses[i], lens[i]));
            assert(eval_clause(am, &assump_code, 1));
        }

        ms_solver_release(&core);
        ms_simp_release(&simp);
    }
}

/* SR6 regression (A14): use_rcheck + learnt clauses + later variable elimination. */
static void check_sr6_regression(void)
{
    const int nv = 4;
    const int clauses[4][4] = {{0, 5, 0, 0}, {7, 1, 0, 0}, {6, 2, 4, 0}, {6, 3, 0, 0}};
    const size_t lens[4] = {2, 2, 3, 3};

    MsSimpSolver s;
    assert(ms_simp_init(&s));
    s.use_rcheck = true;
    s.use_asymm = false;
    s.base.restart_first = 2;
    s.simp_garbage_frac = ms_real_of_double(0);
    s.base.garbage_frac = ms_real_of_double(0);

    for (int i = 0; i < nv; ++i) {
        int v = -1;
        assert(ms_simp_new_var(&s, true, true, &v) && v == i);
    }
    for (size_t i = 0; i < 4; ++i) {
        MsIntVec pl;
        ms_vec_init(&pl);
        for (size_t j = 0; j < lens[i]; ++j)
            assert(ms_vec_push(&pl, clauses[i][j]));
        bool acc = false;
        assert(ms_simp_add_clause(&s, &pl, &acc) && acc);
        ms_vec_clear(&pl, true);
    }
    MsIntVec none;
    ms_vec_init(&none);
    MsLbool r;
    assert(ms_simp_solve_limited(&s, &none, false, false, &r) && r.value == 0);
    assert(ms_simp_solve_limited(&s, &none, true, true, &r) && r.value == 0);
    uint32_t m = model_mask(&s.base, nv);
    for (size_t i = 0; i < 4; ++i)
        assert(eval_clause(m, clauses[i], lens[i]));
    ms_vec_clear(&none, true);
    ms_simp_release(&s);
}

typedef struct OneShotHook {
    int countdown;
} OneShotHook;

bool ms_external_interrupt_hook(void *ctx)
{
    if (!ctx) return false;
    OneShotHook *h = (OneShotHook *)ctx;
    if (h->countdown == 0) {
        h->countdown = -1;
        return true;
    }
    if (h->countdown > 0) --h->countdown;
    return false;
}

/* SR3b / A11 check: one-shot interrupt firing inside simplification never yields
 * an unsound SAT/UNSAT result, and clearing interrupt allows clean re-solve. */
static void check_interrupt_sticky_soundness(void)
{
    const int clauses[4][2] = {{0, 2}, {0, 3}, {1, 2}, {1, 3}};
    for (int fire = 0; fire < 6; ++fire) {
        MsSimpSolver s;
        assert(ms_simp_init(&s));
        OneShotHook hook = {fire};
        s.base.interrupt_hook = ms_external_interrupt_hook;
        s.base.interrupt_context = &hook;
        for (int i = 0; i < 2; ++i) {
            int v = -1;
            assert(ms_simp_new_var(&s, true, true, &v) && v == i);
        }
        for (size_t i = 0; i < 4; ++i) {
            bool acc = false;
            assert(ms_simp_add_binary(&s, ms_lit_from_int(clauses[i][0]),
                                      ms_lit_from_int(clauses[i][1]), &acc));
        }
        MsIntVec none;
        ms_vec_init(&none);
        MsLbool r;
        assert(ms_simp_solve_limited(&s, &none, true, false, &r));
        assert(r.value == 1 || r.value == 2); /* UNSAT or UNDEF, never SAT */
        assert(ms_solver_clear_interrupt(&s.base));
        s.base.interrupt_hook = NULL;
        assert(ms_simp_solve_limited(&s, &none, true, true, &r));
        assert(r.value == 1); /* UNSAT */
        ms_vec_clear(&none, true);
        ms_simp_release(&s);
    }
}

/* Exercise direct references through slot-table growth and deferred frees. */
static void check_arena_lookup(void)
{
    MsArena arena;
    ms_arena_init(&arena, false);
    MsCRef starts[33];
    int data[] = {0, 2, 4, 6};

    assert(ms_arena_get_const(&arena, 0) == NULL);
    for (size_t n = 0; n < sizeof(starts) / sizeof(starts[0]); ++n) {
        size_t size = 2 + n % 3;
        MsIntVec literals = {.data = data, .size = size, .capacity = size};
        assert(ms_arena_alloc(&arena, &literals, n % 2 == 0, &starts[n]));

        assert(starts[n] == n);
        for (MsCRef ref = 0; ref <= n; ++ref) {
            const MsClause *clause = ms_arena_get_const(&arena, ref);
            assert(clause != NULL && clause->literals.size == 2 + ref % 3);
            MsCRef inverse = MS_CREF_UNDEF;
            assert(ms_arena_reference_of(&arena, clause, &inverse) && inverse == ref);
        }
        assert(ms_arena_get_const(&arena, (MsCRef)arena.count) == NULL);
        assert(ms_arena_get_const(&arena, arena.words) == NULL);
        assert(ms_arena_get_const(&arena, MS_CREF_UNDEF) == NULL);
    }
    assert(ms_arena_free(&arena, starts[16]));
    const MsClause *freed = ms_arena_get_const(&arena, starts[16]);
    assert(freed != NULL);
    MsCRef ref = MS_CREF_UNDEF;
    assert(ms_arena_reference_of(&arena, freed, &ref) && ref == starts[16]);

    MsArena target;
    ms_arena_init(&target, false);
    MsIntVec literals = {.data = data, .size = 2, .capacity = 2};
    MsCRef copy;
    assert(ms_arena_alloc(&target, &literals, false, &copy));
    ref = MS_CREF_UNDEF;
    assert(!ms_arena_reference_of(&arena, ms_arena_get_const(&target, copy), &ref));
    assert(!ms_arena_relocation(&arena, starts[0], &ref));
    assert(!ms_arena_mark_relocated(&arena, (MsCRef)arena.count, &target, copy));
    assert(!ms_arena_mark_relocated(&arena, starts[0], &target, copy + 1));
    assert(ref == MS_CREF_UNDEF);
    assert(ms_arena_mark_relocated(&arena, starts[0], &target, copy));
    assert(ms_arena_relocation(&arena, starts[0], &ref) && ref == copy);
    assert(!ms_arena_relocation(&arena, (MsCRef)arena.count, &ref) && ref == copy);

    MsCRef first = starts[10], alias = first;
    assert(ms_arena_reloc(&arena, &first, &target) && first == 1);
    assert(ms_arena_reloc(&arena, &alias, &target) && alias == first);
    assert(target.count == 2);
    const MsClause *moved = ms_arena_get_const(&target, first);
    assert(moved != NULL && moved->literals.size == 3 && moved->learnt);
    ms_arena_release(&target);
    ms_arena_release(&arena);
}

int main(void)
{
    check_arena_lookup();
    check_random_instances();
    check_sr6_regression();
    check_interrupt_sticky_soundness();
    printf("Arena lookup, 64 core/simp random SAT/UNSAT/assumption checks, SR6 and interrupt checks passed.\n");
    return 0;
}
