#include "minisat_api.h"
#include "minisat_internal.h"
#include <limits.h>

static bool api_var(const MsSolver *s,int v) { return !s->failed&&v>=0&&(size_t)v<s->assigns.size; }
/* Correspondence helpers: hidden from the verification unit (A10). */
#ifndef MS_AUTOCORRES
MsVarData ms_var_data(MsCRef reason,int level) { MsVarData out={reason,level};return out; }
MsWatcher ms_watcher(MsCRef reason,MsLit blocker) { MsWatcher out={reason,blocker};return out; }
bool ms_watcher_equal(MsWatcher a,MsWatcher b) { return a.reference==b.reference; }
bool ms_watcher_not_equal(MsWatcher a,MsWatcher b) { return a.reference!=b.reference; }
bool ms_simp_clause_deleted(const MsArena *a,MsCRef ref,bool *out)
{
    const MsClause *c=ms_arena_get_const(a,ref);if(!c)return false;*out=c->mark==1;return true;
}
bool ms_watcher_deleted(const MsArena *a,MsWatcher w,bool *out) { return ms_simp_clause_deleted(a,w.reference,out); }
bool ms_solver_var_order(const MsSolver *s,int x,int y,bool *out)
{
    if(!api_var(s,x)||!api_var(s,y)||(size_t)x>=s->activity.size||(size_t)y>=s->activity.size)return false;
    *out=ms_real_gt(((const MsReal*)s->activity.data)[x],((const MsReal*)s->activity.data)[y]);return true;
}
bool ms_solver_reduce_less(const MsSolver *s,MsCRef x,MsCRef y,bool *out)
{
    const MsClause *a=ms_arena_get_const(&s->arena,x),*b=ms_arena_get_const(&s->arena,y);
    if(!a||!b)return false;
    if(a->literals.size<=2){*out=false;return true;}
    if(b->literals.size==2){*out=true;return true;}
    if(!a->learnt||!b->learnt||!a->has_extra||!b->has_extra)return false;
    *out=ms_realf_lt(a->extra.activity,b->extra.activity);return true;
}
bool ms_simp_elim_cost(const MsSimpSolver *s,int v,uint64_t *out)
{
    if(!api_var(&s->base,v)||(size_t)v>=(s->n_occ.size/2))return false;
    int a=s->n_occ.data[(size_t)v*2],b=s->n_occ.data[(size_t)v*2+1];
    if(a<0||b<0)return false;*out=(uint64_t)a*(uint64_t)b;return true;
}
bool ms_simp_elim_less(const MsSimpSolver *s,int x,int y,bool *out)
{
    uint64_t a,b;if(!ms_simp_elim_cost(s,x,&a)||!ms_simp_elim_cost(s,y,&b))return false;*out=a<b;return true;
}
#endif /* !MS_AUTOCORRES */
bool ms_solver_value_var(const MsSolver *s,int v,MsLbool *out)
{
    if(!api_var(s,v))return false;out->value=(uint8_t)s->assigns.data[v];return true;
}
bool ms_solver_model_value_var(const MsSolver *s,int v,MsLbool *out)
{
    if(v<0||(size_t)v>=s->model.size||s->failed)return false;out->value=(uint8_t)s->model.data[v];return true;
}
bool ms_solver_model_value_lit(const MsSolver *s,MsLit lit,MsLbool *out)
{
    MsLbool value;if(lit.x<0||!ms_solver_model_value_var(s,ms_lit_var(lit),&value))return false;
    *out=ms_lbool_xor(value,ms_lit_sign(lit));return true;
}
bool ms_solver_reason(const MsSolver *s,int v,MsCRef *out)
{
    if(!api_var(s,v)||(size_t)v>=s->reasons.size)return false;*out=((const MsCRef*)s->reasons.data)[v];return true;
}
bool ms_solver_level(const MsSolver *s,int v,int *out)
{
    if(!api_var(s,v)||(size_t)v>=s->levels.size)return false;*out=s->levels.data[v];return true;
}
bool ms_solver_abstract_level(const MsSolver *s,int v,uint32_t *out)
{
    /* MsIntSlot: address-taken int (AutoCorres2 bug 6b, isabelle/PLAN.md). */
    MsIntSlot level;if(!ms_solver_level(s,v,&level.value))return false;
    if(level.value<0)return false;*out=UINT32_C(1)<<(level.value&31);return true;
}
size_t ms_solver_n_assigns(const MsSolver *s) { return s->trail.size; }
size_t ms_solver_n_clauses(const MsSolver *s) { return s->clauses.size; }
size_t ms_solver_n_learnts(const MsSolver *s) { return s->learnts.size; }
size_t ms_solver_n_vars(const MsSolver *s) { return s->assigns.size; }
size_t ms_solver_decision_level(const MsSolver *s) { return s->trail_lim.size; }
bool ms_solver_okay(const MsSolver *s) { return s->ok; }
bool ms_solver_n_free_vars(const MsSolver *s,int *out)
{
    if(s->failed||s->dec_vars>INT_MAX)return false;
    size_t roots=s->trail_lim.size?(size_t)s->trail_lim.data[0]:s->trail.size;
    if(roots>INT_MAX)return false;*out=(int)s->dec_vars-(int)roots;return true;
}
static bool fill(MsIntVec *scratch,const MsLit *literals,size_t count)
{
    scratch->size=0;
    for(size_t i=0;i<count;++i)if(!ms_vec_push(scratch,literals[i].x))return false;
    return true;
}
/* A13 (isabelle/SIMP_PLAN.md): the add wrappers below add the clause held in
 * add_tmp through a stack-local copy, so ms_solver_add_clause and
 * ms_simp_add_clause never receive a pointer into the solver. The (sorted,
 * pruned) clause is copied back afterwards, so add_tmp ends exactly as in the
 * source (whose addClause runs addClause_ on add_tmp itself); the copy-back
 * stays within add_tmp's capacity. Allocation failure takes the wrappers'
 * failure path. Results are unchanged. */
static bool api_solver_add_tmp(MsSolver *s,bool *out)
{
    MsIntVec clause;ms_vec_init(&clause);
    if(!ms_vec_copy(&s->add_tmp,&clause)){ms_vec_clear(&clause,true);s->failed=true;return false;}
    if(!ms_solver_add_clause(s,&clause,out)){ms_vec_clear(&clause,true);return false;}
    if(!ms_vec_copy(&clause,&s->add_tmp)){ms_vec_clear(&clause,true);s->failed=true;return false;}
    ms_vec_clear(&clause,true);
    return true;
}
static bool api_simp_add_tmp(MsSimpSolver *s,bool *out)
{
    MsIntVec clause;ms_vec_init(&clause);
    if(!ms_vec_copy(&s->base.add_tmp,&clause)){ms_vec_clear(&clause,true);s->base.failed=true;return false;}
    if(!ms_simp_add_clause(s,&clause,out)){ms_vec_clear(&clause,true);return false;}
    if(!ms_vec_copy(&clause,&s->base.add_tmp)){ms_vec_clear(&clause,true);s->base.failed=true;return false;}
    ms_vec_clear(&clause,true);
    return true;
}
bool ms_solver_add_copy(MsSolver *s,const MsIntVec *literals,bool *out)
{
    if(literals==&s->add_tmp)s->add_tmp.size=0;
    if(s->failed||!ms_vec_copy(literals,&s->add_tmp)){s->failed=true;return false;}
    return api_solver_add_tmp(s,out);
}
bool ms_solver_add_literals(MsSolver *s,const MsLit *literals,size_t count,bool *out)
{
    if(s->failed||!fill(&s->add_tmp,literals,count)){s->failed=true;return false;}
    return api_solver_add_tmp(s,out);
}
bool ms_solver_add_empty(MsSolver *s,bool *out) { return ms_solver_add_literals(s,NULL,0,out); }
/* The fixed-arity wrappers push into add_tmp directly instead of passing a
 * local array to ms_solver_add_literals (A10: no local arrays or address-taken
 * parameters in the verification unit); the steps are those of fill(). */
bool ms_solver_add_unit(MsSolver *s,MsLit p,bool *out)
{
    if(s->failed){s->failed=true;return false;}
    s->add_tmp.size=0;
    if(!ms_vec_push(&s->add_tmp,p.x)){s->failed=true;return false;}
    return api_solver_add_tmp(s,out);
}
bool ms_solver_add_binary(MsSolver *s,MsLit p,MsLit q,bool *out)
{
    if(s->failed){s->failed=true;return false;}
    s->add_tmp.size=0;
    if(!ms_vec_push(&s->add_tmp,p.x)){s->failed=true;return false;}
    if(!ms_vec_push(&s->add_tmp,q.x)){s->failed=true;return false;}
    return api_solver_add_tmp(s,out);
}
bool ms_solver_add_ternary(MsSolver *s,MsLit p,MsLit q,MsLit r,bool *out)
{
    if(s->failed){s->failed=true;return false;}
    s->add_tmp.size=0;
    if(!ms_vec_push(&s->add_tmp,p.x)){s->failed=true;return false;}
    if(!ms_vec_push(&s->add_tmp,q.x)){s->failed=true;return false;}
    if(!ms_vec_push(&s->add_tmp,r.x)){s->failed=true;return false;}
    return api_solver_add_tmp(s,out);
}
bool ms_simp_add_copy(MsSimpSolver *s,const MsIntVec *literals,bool *out)
{
    if(literals==&s->base.add_tmp)s->base.add_tmp.size=0;
    if(s->base.failed||!ms_vec_copy(literals,&s->base.add_tmp)){s->base.failed=true;return false;}
    return api_simp_add_tmp(s,out);
}
bool ms_simp_add_literals(MsSimpSolver *s,const MsLit *literals,size_t count,bool *out)
{
    if(s->base.failed||!fill(&s->base.add_tmp,literals,count)){s->base.failed=true;return false;}
    return api_simp_add_tmp(s,out);
}
bool ms_simp_add_empty(MsSimpSolver *s,bool *out) { return ms_simp_add_literals(s,NULL,0,out); }
bool ms_simp_add_unit(MsSimpSolver *s,MsLit p,bool *out)
{
    if(s->base.failed){s->base.failed=true;return false;}
    s->base.add_tmp.size=0;
    if(!ms_vec_push(&s->base.add_tmp,p.x)){s->base.failed=true;return false;}
    return api_simp_add_tmp(s,out);
}
bool ms_simp_add_binary(MsSimpSolver *s,MsLit p,MsLit q,bool *out)
{
    if(s->base.failed){s->base.failed=true;return false;}
    s->base.add_tmp.size=0;
    if(!ms_vec_push(&s->base.add_tmp,p.x)){s->base.failed=true;return false;}
    if(!ms_vec_push(&s->base.add_tmp,q.x)){s->base.failed=true;return false;}
    return api_simp_add_tmp(s,out);
}
bool ms_simp_add_ternary(MsSimpSolver *s,MsLit p,MsLit q,MsLit r,bool *out)
{
    if(s->base.failed){s->base.failed=true;return false;}
    s->base.add_tmp.size=0;
    if(!ms_vec_push(&s->base.add_tmp,p.x)){s->base.failed=true;return false;}
    if(!ms_vec_push(&s->base.add_tmp,q.x)){s->base.failed=true;return false;}
    if(!ms_vec_push(&s->base.add_tmp,r.x)){s->base.failed=true;return false;}
    return api_simp_add_tmp(s,out);
}
bool ms_solver_solve_limited_source(MsSolver *s,const MsIntVec *assumptions,MsLbool *out)
{
    if(assumptions==&s->assumptions)s->assumptions.size=0;
    return ms_solver_solve_limited(s,assumptions,out);
}
bool ms_simp_solve_limited_source(MsSimpSolver *s,const MsIntVec *assumptions,bool simplify,bool turn_off,MsLbool *out)
{
    if(assumptions==&s->base.assumptions)s->base.assumptions.size=0;
    return ms_simp_solve_limited(s,assumptions,simplify,turn_off,out);
}
bool ms_solver_solve_bool(MsSolver *s,const MsIntVec *assumptions,bool *out)
{
    MsLbool result;
    if(!ms_solver_budget_off(s)||!ms_solver_solve_limited_source(s,assumptions,&result))return false;
    *out=ms_lbool_equal(result,MS_TRUE);return true;
}
bool ms_solver_solve_literals(MsSolver *s,const MsLit *literals,size_t count,bool *out)
{
    if(s->failed||!fill(&s->assumptions,literals,count)){s->failed=true;return false;}
    MsLbool result;if(!ms_solver_budget_off(s)||!ms_solver_solve(s,&result))return false;
    *out=ms_lbool_equal(result,MS_TRUE);return true;
}
bool ms_simp_solve_bool(MsSimpSolver *s,const MsIntVec *assumptions,bool simplify,bool turn_off,bool *out)
{
    MsLbool result;
    if(!ms_solver_budget_off(&s->base)||!ms_simp_solve_limited_source(s,assumptions,simplify,turn_off,&result))return false;
    *out=ms_lbool_equal(result,MS_TRUE);return true;
}
bool ms_simp_solve_literals(MsSimpSolver *s,const MsLit *literals,size_t count,bool simplify,bool turn_off,bool *out)
{
    if(s->base.failed||!fill(&s->base.assumptions,literals,count)){s->base.failed=true;return false;}
    MsLbool result;if(!ms_solver_budget_off(&s->base)||!ms_simp_solve(s,simplify,turn_off,&result))return false;
    *out=ms_lbool_equal(result,MS_TRUE);return true;
}
/* Correspondence helpers, random-number helpers (opaque floats) and stdio
 * export: hidden from the verification unit (A10). */
#ifndef MS_AUTOCORRES
bool ms_solver_check_default_garbage(MsSolver *s) { return ms_solver_check_garbage(s,s->garbage_frac); }
bool ms_solver_clear_interrupt(MsSolver *s) { return ms_solver_interrupt(s,false); }
bool ms_drand(MsReal *seed,MsReal *out)
{
    if(!(ms_real_ge(*seed,MS_REAL_ZERO)&&ms_real_le(*seed,MS_REAL_RAND_SEED_MAX)))return false;
    MsReal product=ms_real_mul(*seed,MS_REAL_RAND_MUL),quotient=ms_real_div(product,MS_REAL_RAND_MOD);
    MsRealInt q=ms_real_to_int(quotient);if(!(ms_real_ge(quotient,MS_REAL_ZERO)&&q.ok))return false;
    *seed=ms_real_sub_mul(product,ms_real_from_int(q.value),MS_REAL_RAND_MOD);*out=ms_real_div(*seed,MS_REAL_RAND_MOD);
    return ms_real_ge(*out,MS_REAL_ZERO)&&ms_real_lt(*out,MS_REAL_ONE);
}
bool ms_irand(MsReal *seed,int size,int *out)
{
    MsReal random;if(size<0||!ms_drand(seed,&random))return false;
    MsReal value=ms_real_mul(random,ms_real_from_int(size));MsRealInt v=ms_real_to_int(value);
    if(!(ms_real_ge(value,MS_REAL_ZERO)&&v.ok))return false;*out=v.value;return true;
}
bool ms_solver_to_dimacs_literals(MsSolver *s,const char *path,const MsLit *literals,size_t count)
{
    MsIntVec temporary;ms_vec_init(&temporary);
    if(!fill(&temporary,literals,count)){ms_vec_clear(&temporary,true);s->failed=true;return false;}
    bool ok=ms_solver_to_dimacs_file(s,path,&temporary);ms_vec_clear(&temporary,true);return ok;
}
int ms_clause_size(const MsClause *c) { return (int)c->literals.size; }
bool ms_clause_shrink(MsClause *c,int count)
{
    if(count<0||(size_t)count>c->literals.size)return false;c->literals.size-=(size_t)count;return true;
}
bool ms_clause_pop(MsClause *c) { return ms_clause_shrink(c,1); }
bool ms_clause_learnt(const MsClause *c) { return c->learnt; }
bool ms_clause_has_extra(const MsClause *c) { return c->has_extra; }
uint32_t ms_clause_mark(const MsClause *c) { return c->mark; }
void ms_clause_set_mark(MsClause *c,uint32_t mark) { c->mark=mark&3u; }
bool ms_clause_literal(const MsClause *c,int index,MsLit *out)
{
    if(index<0||(size_t)index>=c->literals.size)return false;*out=ms_lit_from_int(c->literals.data[index]);return true;
}
int *ms_clause_literal_ref(MsClause *c,int index)
{
    return index>=0&&(size_t)index<c->literals.size?&c->literals.data[index]:NULL;
}
const int *ms_clause_literal_data(const MsClause *c) { return c->literals.data; }
bool ms_clause_last(const MsClause *c,MsLit *out)
{
    if(!c->literals.size)return false;*out=ms_lit_from_int(c->literals.data[c->literals.size-1]);return true;
}
MsRealF *ms_clause_activity(MsClause *c) { return c->has_extra&&c->learnt?&c->extra.activity:NULL; }
bool ms_clause_abstraction(const MsClause *c,uint32_t *out)
{
    if(!c->has_extra||c->learnt)return false;*out=c->extra.abstraction;return true;
}
bool ms_clause_word_size(int size,bool extra,int *out)
{
    if(size<0||size>0x7ffffff)return false;*out=1+size+(int)extra;return true;
}
/* Logical arena inverse/forwarding adapters retain the existing C ownership
 * representation; callers must hold a current, noninvalidated clause borrow. */
bool ms_arena_reference_of(const MsArena *a,const MsClause *clause,MsCRef *out)
{
    if (a->count == 0 || a->words == 0)
        return false;
    /* Use byte addresses on the native targets so foreign pointers can be
     * rejected without pointer subtraction across allocation objects. */
    uintptr_t first = (uintptr_t)&a->slots[0].clause;
    uintptr_t address = (uintptr_t)clause;
    if (address < first)
        return false;
    uintptr_t offset = address - first;
    uintptr_t index = offset / sizeof(MsAllocation);
    if (index >= a->count)
        return false;
    const MsAllocation *slot = &a->slots[index];
    if (&slot->clause != clause || (index + 1 == a->count && slot->allocated_words == 1))
        return false;
    *out = slot->reference;
    return true;
}
bool ms_arena_relocation(const MsArena *a,MsCRef reference,MsCRef *out)
{
    /* clause is the first member of MsAllocation. The arena getter returns
     * a pointer to that member of an exact retained allocation. */
    const MsAllocation *slot = (const MsAllocation *)ms_arena_get_const(a, reference);
    if (slot == NULL || !slot->relocated)
        return false;
    *out = slot->relocation;
    return true;
}
bool ms_arena_mark_relocated(MsArena *a,MsCRef reference,MsArena *target,MsCRef relocated)
{
    if (a == target || ms_arena_get_const(target, relocated) == NULL)
        return false;
    MsAllocation *slot = (MsAllocation *)ms_arena_get(a, reference);
    if (slot == NULL)
        return false;
    slot->relocated = true;
    slot->relocation = relocated;
    slot->relocation_owner = target;
    return true;
}

bool ms_solver_to_dimacs_stream(MsSolver *s,FILE *file,const MsIntVec *assumptions)
{
    MsOutput output;if(!ms_output_init(&output,ms_file_write,file))return false;
    return ms_solver_to_dimacs(s,&output,assumptions);
}
bool ms_solver_clause_satisfied(const MsSolver *s,const MsClause *clause,bool *out)
{
    for(size_t i=0;i<clause->literals.size;++i) {
        MsLbool value;if(!ms_solver_value(s,ms_lit_from_int(clause->literals.data[i]),&value))return false;
        if(ms_lbool_equal(value,MS_TRUE)){*out=true;return true;}
    }
    *out=false;return true;
}
bool ms_solver_clause_locked(const MsSolver *s,const MsClause *clause,bool *out)
{
    if(!clause->literals.size)return false;
    MsLit first=ms_lit_from_int(clause->literals.data[0]);MsLbool value;MsCRef reason;
    if(!ms_solver_value(s,first,&value)||!ms_solver_reason(s,ms_lit_var(first),&reason))return false;
    *out=ms_lbool_equal(value,MS_TRUE)&&reason!=MS_CREF_UNDEF&&ms_arena_get_const(&s->arena,reason)==clause;return true;
}

MsClausePredicate ms_clause_predicate(const MsArena *arena) { MsClausePredicate p={arena};return p; }
MsActivityOrder ms_activity_order(const MsRealVec *activity) { MsActivityOrder p={activity};return p; }
MsElimOrder ms_elim_order(const MsIntVec *counts) { MsElimOrder p={counts};return p; }
bool ms_clause_predicate_apply(const MsClausePredicate *p,MsCRef reference,bool *out)
{
    return ms_simp_clause_deleted(p->arena,reference,out);
}
bool ms_watcher_predicate_apply(const MsClausePredicate *p,MsWatcher watcher,bool *out)
{
    return ms_watcher_deleted(p->arena,watcher,out);
}
bool ms_activity_order_apply(const MsActivityOrder *p,int x,int y,bool *out)
{
    if(x<0||y<0||(size_t)x>=p->activity->size||(size_t)y>=p->activity->size)return false;
    *out=ms_real_gt(((const MsReal*)p->activity->data)[x],((const MsReal*)p->activity->data)[y]);return true;
}
bool ms_elim_order_cost(const MsElimOrder *p,int var,uint64_t *out)
{
    if(var<0||(size_t)var>=p->counts->size/2)return false;
    int a=p->counts->data[(size_t)var*2],b=p->counts->data[(size_t)var*2+1];
    if(a<0||b<0)return false;*out=(uint64_t)a*(uint64_t)b;return true;
}
bool ms_elim_order_apply(const MsElimOrder *p,int x,int y,bool *out)
{
    uint64_t a,b;if(!ms_elim_order_cost(p,x,&a)||!ms_elim_order_cost(p,y,&b))return false;*out=a<b;return true;
}

bool ms_solver_insert_order(MsSolver *s,int var)
{
    if(!api_var(s,var))return false;
    if(!ms_heap_contains(&s->order_heap,var)&&s->decision.data[var]&&!ms_heap_insert(&s->order_heap,var)){s->failed=true;return false;}
    return true;
}
bool ms_solver_var_bump_default(MsSolver *s,int var) { return ms_solver_var_bump(s,var,s->var_inc); }
bool ms_solver_clause_bump_value(MsSolver *s,MsClause *clause)
{
    if(s->failed||!clause->learnt||!clause->has_extra)return false;
    clause->extra.activity=ms_realf_from_real(ms_real_add(ms_real_from_realf(clause->extra.activity),s->cla_inc));
    if(ms_real_gt(ms_real_from_realf(clause->extra.activity),MS_REAL_1E20)) {
        for(size_t i=0;i<s->learnts.size;++i) {
            MsClause *current=ms_arena_get(&s->arena,((MsCRef*)s->learnts.data)[i]);
            if(!current||!current->learnt||!current->has_extra){s->failed=true;return false;}
            current->extra.activity=ms_realf_from_real(ms_real_mul(ms_real_from_realf(current->extra.activity),MS_REAL_1E_20));
        }
        s->cla_inc=ms_real_mul(s->cla_inc,MS_REAL_1E_20);
    }
    return true;
}
#endif /* !MS_AUTOCORRES */
