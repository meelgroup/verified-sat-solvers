/* Explicit C adapters for original inline/overloaded MiniSAT interfaces.
 * Checked error returns are separate from source Boolean/three-valued results.
 * Original source: core/Solver.h, SolverTypes.h, simp/SimpSolver.h; ../LICENSE. */
#ifndef MINISAT_C_API_H
#define MINISAT_C_API_H
/* MS_AUTOCORRES (verification translation unit, isabelle/SIMP_PLAN.md A10):
 * only the accessors, the add wrappers and the solve wrappers are visible.
 * Stream export (stdio/FILE), drand/irand and the correspondence helpers
 * (source inline/predicate/order/clause/arena adapters) are hidden, together
 * with the struct types only they use (an unused struct has no clang record
 * layout for the C parser, isabelle/PLAN.md item 6e). Native builds see the
 * whole interface unchanged. */
#ifdef MS_AUTOCORRES
#include "minisat_simp.h"
#else
#include "minisat_io.h"
#endif

#ifndef MS_AUTOCORRES
typedef struct MsVarData { MsCRef reason; int level; } MsVarData;
MsVarData ms_var_data(MsCRef,int);
typedef struct MsClausePredicate { const MsArena *arena; } MsClausePredicate;
typedef struct MsActivityOrder { const MsRealVec *activity; } MsActivityOrder;
typedef struct MsElimOrder { const MsIntVec *counts; } MsElimOrder;
MsClausePredicate ms_clause_predicate(const MsArena*);
MsActivityOrder ms_activity_order(const MsRealVec*);
MsElimOrder ms_elim_order(const MsIntVec*);
bool ms_clause_predicate_apply(const MsClausePredicate*,MsCRef,bool*);
bool ms_watcher_predicate_apply(const MsClausePredicate*,MsWatcher,bool*);
bool ms_activity_order_apply(const MsActivityOrder*,int,int,bool*);
bool ms_elim_order_cost(const MsElimOrder*,int,uint64_t*);
bool ms_elim_order_apply(const MsElimOrder*,int,int,bool*);
MsWatcher ms_watcher(MsCRef,MsLit);
bool ms_watcher_equal(MsWatcher,MsWatcher);
bool ms_watcher_not_equal(MsWatcher,MsWatcher);
bool ms_watcher_deleted(const MsArena*,MsWatcher,bool*);
bool ms_solver_var_order(const MsSolver*,int,int,bool*);
bool ms_solver_reduce_less(const MsSolver*,MsCRef,MsCRef,bool*);
bool ms_simp_elim_cost(const MsSimpSolver*,int,uint64_t*);
bool ms_simp_elim_less(const MsSimpSolver*,int,int,bool*);
bool ms_simp_clause_deleted(const MsArena*,MsCRef,bool*);

bool ms_solver_insert_order(MsSolver*,int);
bool ms_solver_var_bump_default(MsSolver*,int);
bool ms_solver_clause_bump_value(MsSolver*,MsClause*);
#endif /* !MS_AUTOCORRES */

bool ms_solver_value_var(const MsSolver*,int,MsLbool*);
bool ms_solver_model_value_var(const MsSolver*,int,MsLbool*);
bool ms_solver_model_value_lit(const MsSolver*,MsLit,MsLbool*);
bool ms_solver_reason(const MsSolver*,int,MsCRef*);
bool ms_solver_level(const MsSolver*,int,int*);
bool ms_solver_abstract_level(const MsSolver*,int,uint32_t*);
size_t ms_solver_n_assigns(const MsSolver*);
size_t ms_solver_n_clauses(const MsSolver*);
size_t ms_solver_n_learnts(const MsSolver*);
size_t ms_solver_n_vars(const MsSolver*);
bool ms_solver_n_free_vars(const MsSolver*,int*);
size_t ms_solver_decision_level(const MsSolver*);
bool ms_solver_okay(const MsSolver*);
bool ms_solver_add_copy(MsSolver*,const MsIntVec*,bool*);
bool ms_solver_add_literals(MsSolver*,const MsLit*,size_t,bool*);
bool ms_solver_add_empty(MsSolver*,bool*);
bool ms_solver_add_unit(MsSolver*,MsLit,bool*);
bool ms_solver_add_binary(MsSolver*,MsLit,MsLit,bool*);
bool ms_solver_add_ternary(MsSolver*,MsLit,MsLit,MsLit,bool*);
bool ms_simp_add_copy(MsSimpSolver*,const MsIntVec*,bool*);
bool ms_simp_add_literals(MsSimpSolver*,const MsLit*,size_t,bool*);
bool ms_simp_add_empty(MsSimpSolver*,bool*);
bool ms_simp_add_unit(MsSimpSolver*,MsLit,bool*);
bool ms_simp_add_binary(MsSimpSolver*,MsLit,MsLit,bool*);
bool ms_simp_add_ternary(MsSimpSolver*,MsLit,MsLit,MsLit,bool*);
/* These adapters preserve the original Boolean API: interrupted/unknown is
 * false as well as UNSAT. Only the separate three-valued API distinguishes it. */
bool ms_solver_solve_limited_source(MsSolver*,const MsIntVec*,MsLbool*);
bool ms_simp_solve_limited_source(MsSimpSolver*,const MsIntVec*,bool,bool,MsLbool*);
bool ms_solver_solve_bool(MsSolver*,const MsIntVec*,bool*);
bool ms_solver_solve_literals(MsSolver*,const MsLit*,size_t,bool*);
bool ms_simp_solve_bool(MsSimpSolver*,const MsIntVec*,bool,bool,bool*);
bool ms_simp_solve_literals(MsSimpSolver*,const MsLit*,size_t,bool,bool,bool*);

#ifndef MS_AUTOCORRES
bool ms_solver_check_default_garbage(MsSolver*);
bool ms_solver_clear_interrupt(MsSolver*);
bool ms_drand(MsReal*,MsReal*);
bool ms_irand(MsReal*,int,int*);
/* Source file convenience overloads pass temporary assumptions to toDimacs;
 * the underlying source exporter ignores that parameter in favor of members. */
bool ms_solver_to_dimacs_stream(MsSolver*,FILE*,const MsIntVec*);
bool ms_solver_clause_satisfied(const MsSolver*,const MsClause*,bool*);
bool ms_solver_clause_locked(const MsSolver*,const MsClause*,bool*);
bool ms_solver_to_dimacs_literals(MsSolver*,const char*,const MsLit*,size_t);

int ms_clause_size(const MsClause*);
bool ms_clause_shrink(MsClause*,int);
bool ms_clause_pop(MsClause*);
bool ms_clause_learnt(const MsClause*);
bool ms_clause_has_extra(const MsClause*);
uint32_t ms_clause_mark(const MsClause*);
void ms_clause_set_mark(MsClause*,uint32_t);
bool ms_clause_literal(const MsClause*,int,MsLit*);
int *ms_clause_literal_ref(MsClause*,int);
const int *ms_clause_literal_data(const MsClause*);
bool ms_clause_last(const MsClause*,MsLit*);
MsRealF *ms_clause_activity(MsClause*);
bool ms_clause_abstraction(const MsClause*,uint32_t*);
bool ms_clause_word_size(int,bool,int*);
/* Forwarding belongs to MsAllocation in the C representation. */
bool ms_arena_relocation(const MsArena*,MsCRef,MsCRef*);
bool ms_arena_mark_relocated(MsArena*,MsCRef,MsArena*,MsCRef);
bool ms_arena_reference_of(const MsArena*,const MsClause*,MsCRef*);
static inline bool ms_solver_solve0(MsSolver *s,bool *out) { return ms_solver_solve_literals(s,NULL,0,out); }
static inline bool ms_solver_solve1(MsSolver *s,MsLit p,bool *out) { return ms_solver_solve_literals(s,&p,1,out); }
static inline bool ms_solver_solve2(MsSolver *s,MsLit p,MsLit q,bool *out) { MsLit a[]={p,q};return ms_solver_solve_literals(s,a,2,out); }
static inline bool ms_solver_solve3(MsSolver *s,MsLit p,MsLit q,MsLit r,bool *out) { MsLit a[]={p,q,r};return ms_solver_solve_literals(s,a,3,out); }
static inline bool ms_simp_solve0(MsSimpSolver *s,bool simplify,bool off,bool *out) { return ms_simp_solve_literals(s,NULL,0,simplify,off,out); }
static inline bool ms_simp_solve1(MsSimpSolver *s,MsLit p,bool simplify,bool off,bool *out) { return ms_simp_solve_literals(s,&p,1,simplify,off,out); }
static inline bool ms_simp_solve2(MsSimpSolver *s,MsLit p,MsLit q,bool simplify,bool off,bool *out) { MsLit a[]={p,q};return ms_simp_solve_literals(s,a,2,simplify,off,out); }
static inline bool ms_simp_solve3(MsSimpSolver *s,MsLit p,MsLit q,MsLit r,bool simplify,bool off,bool *out) { MsLit a[]={p,q,r};return ms_simp_solve_literals(s,a,3,simplify,off,out); }
#endif /* !MS_AUTOCORRES */
#endif
