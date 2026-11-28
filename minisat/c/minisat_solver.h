/* Incremental C port of core/Solver.h/cc, original license: ../LICENSE.
 * Core solver port. Simplifier and parser/diagnostic I/O remain separate.
 * State address must remain stable.
 */
#ifndef MINISAT_C_SOLVER_H
#define MINISAT_C_SOLVER_H
#include "minisat_arena.h"
#include "minisat_heap.h"
#include "minisat_typed_vec.h"
#include "minisat_real.h"

typedef struct MsSolver {
    bool ok;
    bool failed; /* range/allocation/precondition error: release-only state */
    MsArena arena;
    MsIntVec assigns, polarity, decision, seen, levels;
    MsIntVec trail, trail_lim, dirties;
    MsIntVec analyze_stack, analyze_toclear;
    MsIntVec assumptions, conflict, model, add_tmp;
    MsCRefVec reasons;
    MsRealVec activity;
    MsWatchListVec watches;
    MsCRefVec clauses, learnts;
    MsHeap order_heap;
    size_t qhead;
    /* IEEE binary64 settings/heuristic state; operated on by the float unit. */
    MsReal var_inc, var_decay, random_seed, random_var_freq;
    MsReal cla_inc, clause_decay;
    MsReal garbage_frac;
    MsReal max_learnts, learntsize_factor, learntsize_inc;
    MsReal learntsize_adjust_confl, learntsize_adjust_inc;
    MsReal progress_estimate, restart_inc;
    bool rnd_pol, rnd_init_act;
    int phase_saving;
    int ccmin_mode;
    int simpDB_assigns;
    int learntsize_adjust_cnt, learntsize_adjust_start_confl, restart_first;
    bool luby_restart;
    bool remove_satisfied;
    uint64_t dec_vars, decisions, rnd_decisions;
    uint64_t propagations, clauses_literals, learnts_literals;
    uint64_t max_literals, tot_literals;
    uint64_t conflicts, starts, solves;
    int64_t simpDB_props;
    int64_t conflict_budget, propagation_budget;
    bool asynch_interrupt;
    int verbosity;
    bool (*interrupt_hook)(void *);
    void *interrupt_context;
    /* Virtual collection dispatch for embedded derived solver state. */
    bool (*collect_hook)(struct MsSolver *, void *);
    void *collect_context;
} MsSolver;

/* SPEC: Initialize the empty assignment/decision state and default source
 * settings. Ownership/state invariants require a stable solver address. */
void ms_solver_init(MsSolver *solver);
/* SPEC: Release every owned allocation; safe on initialized failed states
 * and for repeated calls. No operations other than release after failure. */
void ms_solver_release(MsSolver *solver);
/* SPEC: Append one variable, its two watch lists and metadata; return its old
 * variable count. Failure sets failed. out must be disjoint from the state. */
bool ms_solver_new_var(MsSolver *solver, bool sign, bool decision, int *out);
/* SPEC: Set preferred polarity / decision eligibility for a valid variable,
 * maintaining the eligible count and heap membership as the source does. */
bool ms_solver_set_polarity(MsSolver *solver, int var, bool sign);
bool ms_solver_set_decision_var(MsSolver *solver, int var, bool eligible);
/* SPEC: Evaluate a valid literal using its assignment XOR sign. */
bool ms_solver_value(const MsSolver *solver, MsLit literal, MsLbool *out);
/* SPEC: Append a decision-level separator equal to current trail length. */
bool ms_solver_new_decision_level(MsSolver *solver);
/* SPEC: Assign an undefined literal, record reason/level, append the trail.
 * Requires valid literal/reason and unused preallocated trail capacity. */
bool ms_solver_unchecked_enqueue(MsSolver *solver, MsLit literal, MsCRef reason);
/* SPEC: Reject a currently false literal without setting failed; accept a
 * true literal unchanged; otherwise assign it as unchecked_enqueue does. */
bool ms_solver_enqueue(MsSolver *solver, MsLit literal, MsCRef reason);
/* SPEC: Retain the requested trail prefix/decision levels and clear later
 * assignments, saving phases and restoring heap entries per phase_saving. */
bool ms_solver_cancel_until(MsSolver *solver, int level);
/* SPEC: Source VSIDS bump/rescaling and heap repair / increment decay.
 * Callers preserve finite activity/decay settings and ordering assumptions. */
bool ms_solver_var_bump(MsSolver *solver, int var, MsReal increment);
bool ms_solver_var_decay(MsSolver *solver);
/* SPEC: Choose an undefined eligible variable using source random/VSIDS
 * behavior; return MS_LIT_UNDEF iff none remains. Random steps check the
 * multiplication domain, integer conversion and [0,1) result; failure sets
 * failed. Does not increment decisions. */
bool ms_solver_pick_branch_lit(MsSolver *solver, MsLit *out);

/* SPEC: Attach/detach both watches of a valid clause of length >=2 and update
 * literal counters. Lazy detach marks lists dirty; caller subsequently marks
 * the clause deleted. These operations do not update clause root vectors. */
bool ms_solver_attach_clause(MsSolver *solver, MsCRef reference);
bool ms_solver_detach_clause(MsSolver *solver, MsCRef reference, bool strict);
/* SPEC: Test whether a nonempty clause is the reason for its first true
 * literal / whether any literal in a clause is currently true. */
bool ms_solver_locked(MsSolver *solver, MsCRef reference, bool *out);
bool ms_solver_satisfied(MsSolver *solver, MsCRef reference, bool *out);
/* SPEC: Detach, clear a locked reason, mark deleted and account for free.
 * Storage remains retained until collection; caller compacts root vectors. */
bool ms_solver_remove_clause(MsSolver *solver, MsCRef reference);
/* SPEC: Remove marked-deleted watchers from one/all dirty lists and restore
 * clean flags. All retained references must point into the current arena. */
bool ms_solver_clean_watch(MsSolver *solver, int literal);
bool ms_solver_clean_all_watches(MsSolver *solver);
/* SPEC: Drain the trail propagation queue using the two-watched-literal
 * algorithm. Return true with the conflicting clause or MS_CREF_UNDEF.
 * A conflict is a normal result; false denotes a terminal component error.
 * On success qhead==trail.size, including on conflict. */
bool ms_solver_propagate(MsSolver *solver, MsCRef *conflict);
/* SPEC: Source addClause_ at level zero: sort and normalize literals, accept
 * satisfied/tautological clauses, propagate units, allocate/attach longer
 * clauses, or set ok=false for a root contradiction. accepted is the source
 * Boolean result; function false means terminal component error. literals
 * must be disjoint scratch storage, not another active solver-owned array. */
bool ms_solver_add_clause(MsSolver *solver, MsIntVec *literals, bool *accepted);
/* SPEC: Source learned-clause activity bump/rescaling and increment decay. */
bool ms_solver_clause_bump(MsSolver *solver, MsCRef reference);
bool ms_solver_clause_decay(MsSolver *solver);
/* SPEC: Source implication-reason redundancy traversal, including restoring
 * newly set seen marks on a negative result. out is the source Boolean. */
bool ms_solver_lit_redundant(MsSolver *solver, MsLit literal, uint32_t abstract_levels, bool *out);
/* SPEC: Source first-UIP analysis/minimization and asserting-clause ordering.
 * Require a nonroot conflict and initially empty, disjoint output scratch;
 * return the learned literals and backjump level, clearing seen marks. */
bool ms_solver_analyze(MsSolver *solver, MsCRef conflict, MsIntVec *learned, int *backjump);
/* SPEC: Express a final conflict in assumptions by traversing reasons;
 * clear/populate disjoint output scratch and restore seen marks. */
bool ms_solver_analyze_final(MsSolver *solver, MsLit literal, MsIntVec *conflict);

/* SPEC: Relocate clean watchers, live trail reasons, learned and original
 * roots in source order into a distinct, stable target arena. Caller moves
 * target into the solver on success. Failure requires releasing both owners;
 * no other solver operations may follow. Intended for collection only. */
bool ms_solver_reloc_all(MsSolver *solver, MsArena *target);
/* SPEC: Dispatch a derived collection hook when installed; otherwise perform
 * core collection: clean watches, relocate roots and swap owning arenas. */
bool ms_solver_garbage_collect(MsSolver *solver);
/* SPEC: Collect iff wasted words exceed allocated words times fraction.
 * fraction must be nonnegative; NaN/negative settings fail explicitly. */
bool ms_solver_check_garbage(MsSolver *solver, MsReal fraction);

/* SPEC: Remove satisfied clauses from a solver-owned root vector, retaining
 * the remaining order; deletion handles watches, reasons and waste. */
bool ms_solver_remove_satisfied(MsSolver *solver, MsCRefVec *roots);
/* SPEC: Rebuild the decision heap from eligible undefined variables in
 * increasing variable order, retaining source heap/tie behavior. */
bool ms_solver_rebuild_order_heap(MsSolver *solver);
/* SPEC: Sort learned roots by source reduction priority, delete unlocked
 * nonbinary low-priority clauses, and apply core garbage collection. */
bool ms_solver_reduce_db(MsSolver *solver);
/* SPEC: Source root simplify: propagate, detect contradiction, optionally
 * remove satisfied roots, collect, rebuild heap and reset scan counters.
 * out is the source result; false return means terminal execution error. */
bool ms_solver_simplify(MsSolver *solver, bool *out);

/* SPEC: Source budget/interrupt behavior on the selected two's-complement
 * target; relative budget addition wraps as uint64 before signed decoding.
 * Interrupt setting is sequential, not a cross-thread synchronization API. */
bool ms_solver_within_budget(const MsSolver *solver);
/* SPEC: Combine the sequential flag with an optional read-only notification
 * hook. Native CLI hooks read only volatile sig_atomic_t signal state. */
bool ms_solver_interrupted(const MsSolver *solver);
bool ms_solver_set_conf_budget(MsSolver *solver, int64_t delta);
bool ms_solver_set_prop_budget(MsSolver *solver, int64_t delta);
bool ms_solver_budget_off(MsSolver *solver);
bool ms_solver_interrupt(MsSolver *solver, bool interrupted);
/* SPEC: Source progress estimate and Luby multiplier. Native pow is used
 * for nonzero exponents; exponent zero is exactly one. */
bool ms_solver_progress_estimate(MsSolver *solver, MsReal *out);
bool ms_solver_luby(MsReal base, int index, MsReal *out);
/* SPEC: Source CDCL search with assumptions in solver->assumptions, initialized
 * learned-size controls, and an optional per-restart conflict bound. out is
 * true/false/undefined for SAT/UNSAT/incomplete; function false is an error.
 * SAT is a total model guarantee only when decision eligibility covers every
 * relevant unassigned variable, as required by the original source. */
bool ms_solver_search(MsSolver *solver, int conflict_limit, MsLbool *out);
/* SPEC: Source solve_: restart search, copy a SAT model, distinguish assumption
 * conflicts from global inconsistency, and cancel to the root on return. */
bool ms_solver_solve(MsSolver *solver, MsLbool *out);
/* SPEC: Copy assumptions, retain existing budgets and run solve_ (solveLimited).
 * Input may be solver->assumptions; other active solver storage may not alias. */
bool ms_solver_solve_limited(MsSolver *solver, const MsIntVec *assumptions, MsLbool *out);

#endif
