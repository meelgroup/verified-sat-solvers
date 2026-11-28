/* Verbose/diagnostic reporting unit of the C port: the printf calls of
 * core/Solver.cc and simp/SimpSolver.cc behind fixed-arity functions, so the
 * solver translation units contain no variadic calls. Output bytes match the
 * source format strings. Outside the verified boundary (stdout effects only).
 * Original license: ../LICENSE. */
#ifndef MINISAT_C_REPORT_H
#define MINISAT_C_REPORT_H
#include "minisat_real.h"

/* SPEC: Solver::solve_ verbose search-statistics banner (four lines). */
void ms_report_search_header(void);
/* SPEC: Solver::search learnt-size adjustment progress line; prints
 * (double)learnts_literals/learnts_size and progress*100. */
void ms_report_search_progress(int conflicts, int free_vars, int clauses, int clause_literals,
                               int max_learnts, int learnts, uint64_t learnts_literals,
                               size_t learnts_size, MsReal progress);
/* SPEC: The 79-character '=' separator line. */
void ms_report_rule(void);
/* SPEC: Solver/SimpSolver::garbageCollect verbosity-2 line (byte counts).
 * (A parameter named `before` breaks AutoCorres2; isabelle/PLAN.md item 6.) */
void ms_report_garbage_collection(int bytes_before, int bytes_after);
/* SPEC: SimpSolver backward-subsumption / elimination '\r' progress lines. */
void ms_report_subsumption_left(int left, int subsumed, int deleted_literals);
void ms_report_elimination_left(int left);
/* SPEC: SimpSolver::eliminate summary, bytes printed in megabytes. */
void ms_report_eliminated_clauses(size_t bytes);
#endif
