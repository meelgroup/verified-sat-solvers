/* Incremental port of simp/SimpSolver.h/cc. Original license: ../LICENSE.
 * Computational simplification and solve paths; diagnostic I/O and formal
 * state/refinement proofs remain pending. */
#ifndef MINISAT_C_SIMP_H
#define MINISAT_C_SIMP_H
#include "minisat_solver.h"
#include "minisat_queue.h"

typedef struct MsSimpSolver {
    MsSolver base;
    MsIntVec frozen, eliminated, touched, n_occ, dirty_occ;
    MsOccurrenceVec occurs;
    MsCRefVec elimclauses; /* uint32 words: model-extension records */
    MsRefQueue subsumption;
    MsHeap elim_heap;
    MsCRef bwdsub_tmpunit;
    int elimorder, bwdsub_assigns, n_touched;
    int grow, clause_lim, subsumption_lim;
    int merges, asymm_lits, eliminated_vars;
    MsReal simp_garbage_frac;
    bool use_simplification, use_asymm, use_rcheck, use_elim;
} MsSimpSolver;

/* SPEC: Initialize all derived/base owners and the private dummy unit. State
 * address must remain stable for heap/collection contexts. Failure is terminal. */
bool ms_simp_init(MsSimpSolver *solver);
/* SPEC: Release all nested derived and base allocations; safe after failure
 * and on repeated calls. */
void ms_simp_release(MsSimpSolver *solver);
/* SPEC: Source variable creation with derived flags, counts, occurrence list
 * and elimination-heap entry while simplification is enabled. */
bool ms_simp_new_var(MsSimpSolver *solver, bool sign, bool eligible, int *out);
/* SPEC: Read eliminated flag, update candidate heap and set frozen status. */
bool ms_simp_is_eliminated(MsSimpSolver *solver, int var, bool *out);
bool ms_simp_update_elim_heap(MsSimpSolver *solver, int var);
bool ms_simp_set_frozen(MsSimpSolver *solver, int var, bool frozen);
/* SPEC: Lazy occurrence deletion: mark/list a variable, clean one list or
 * all queued dirty lists, preserving retained reference order. */
bool ms_simp_smudge(MsSimpSolver *solver, int var);
bool ms_simp_clean_occ(MsSimpSolver *solver, int var);
bool ms_simp_clean_all_occ(MsSimpSolver *solver);
/* SPEC: Source optional implication probe at a temporary decision level;
 * restore root level on normal outcomes, out denotes the source Boolean. */
bool ms_simp_implied(MsSimpSolver *solver, const MsIntVec *literals, bool *out);
/* SPEC: Derived root insertion/removal including queue, occurrences, polarity
 * counts and elimination priorities. Input scratch disjoint from active state;
 * no input variable may already be eliminated. */
bool ms_simp_add_clause(MsSimpSolver *solver, MsIntVec *literals, bool *out);
bool ms_simp_remove_clause(MsSimpSolver *solver, MsCRef reference);
/* SPEC: Source root strengthening, retaining removed binary storage for its
 * unit payload and propagating the resulting unit. out is normal consistency. */
bool ms_simp_strengthen_clause(MsSimpSolver *solver, MsCRef reference, MsLit literal, bool *out);
/* SPEC: Source temporary-mark deduplication of touched occurrence work and
 * stable original-root cleanup. */
bool ms_simp_gather_touched(MsSimpSolver *solver);
bool ms_simp_cleanup_clauses(MsSimpSolver *solver);
/* SPEC: Relocate derived roots before base roots; collection preserves the
 * current abstraction-field policy and cleans marked original/occurrence roots. */
bool ms_simp_reloc_all(MsSimpSolver *solver, MsArena *target);
bool ms_simp_garbage_collect(MsSimpSolver *solver);
/* SPEC: Source backward subsumption/self-subsuming resolution and asymmetric
 * branching, including dummy root units and normal contradiction outcomes. */
bool ms_simp_backward_subsumption(MsSimpSolver *solver, bool *out);
bool ms_simp_backward_subsumption_verbose(MsSimpSolver *solver, bool verbose, bool *out);
bool ms_simp_asymm(MsSimpSolver *solver, int var, MsCRef reference, bool *out);
bool ms_simp_asymm_var(MsSimpSolver *solver, int var, bool *out);
/* SPEC: Source normalized opposite-pivot merge, materialized or size-only.
 * out denotes a non-tautological resolvent. Output scratch must be disjoint
 * from premise storage; each premise contains the pivot variable once. */
bool ms_simp_merge(MsSimpSolver *solver, MsCRef left, MsCRef right, int var,
                   MsIntVec *clause, bool *out);
bool ms_simp_merge_size(MsSimpSolver *solver, MsCRef left, MsCRef right, int var,
                        int *size, bool *out);
/* SPEC: Source variable elimination/substitution on an unfrozen, uneliminated
 * undefined variable. Normal false is contradiction; error is terminal.
 * Substitution does not add model-extension records, as in the source API. */
bool ms_simp_eliminate_var(MsSimpSolver *solver, int var, bool *out);
bool ms_simp_substitute(MsSimpSolver *solver, int var, MsLit replacement, bool *out);
/* SPEC: Decode elimination records in reverse and extend the copied SAT model;
 * check record lengths and every interpreted literal/model index before access.
 * A failed check is terminal. */
bool ms_simp_extend_model(MsSimpSolver *solver);
/* SPEC: Source main root simplification loop with interruption and optional
 * one-way disabling/reclamation of simplifier state. out is source consistency. */
bool ms_simp_eliminate(MsSimpSolver *solver, bool turn_off, bool *out);
/* SPEC: Freeze assumptions, optionally eliminate, run core solve, extend SAT
 * model and unfreeze assumptions; preserve three-valued result and budgets. */
bool ms_simp_solve(MsSimpSolver *solver, bool simplify, bool turn_off, MsLbool *out);
bool ms_simp_solve_limited(MsSimpSolver *solver, const MsIntVec *assumptions,
                           bool simplify, bool turn_off, MsLbool *out);
#endif
