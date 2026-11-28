/* Clause component of the C port. Source: core/SolverTypes.h.
 * The C++ packed flexible storage is represented by an owned integer vector;
 * allocator/reference refinement is still required. Original license: LICENSE.
 */
#ifndef MINISAT_C_CLAUSE_H
#define MINISAT_C_CLAUSE_H
#include "minisat_vec.h"
#include "minisat_types.h"
#include "minisat_real.h"

typedef struct MsClause {
    MsIntVec literals;
    bool learnt;
    bool has_extra;
    unsigned mark;
    /* Keep both fields initialized: the pinned Cerberus concrete model
     * cannot reliably copy nested unions. Only the field selected by
     * learnt/has_extra is semantically active in the source. */
    struct { MsRealF activity; uint32_t abstraction; } extra; /* activity: IEEE binary32 */
} MsClause;

/* SPEC: Construct a clause from real literals, or the simplifier's private
 * extra-field nonlearned unit [lit_Undef]. On allocation/input failure
 * initialize out as an empty releasable clause. out must be uninitialized
 * storage disjoint from literals. */
bool ms_clause_create(const MsIntVec *literals, bool use_extra, bool learnt,
                      MsClause *out);
/* SPEC: Recompute variable-bit abstraction for a nonlearned extra-field
 * clause, using unsigned shifts so the translation remains defined in C.
 * The private dummy unit [lit_Undef] has abstraction bit 31. */
bool ms_clause_calc_abstraction(MsClause *c);
/* SPEC: Match Clause::subsumes: error=-1, subsumes=-2, or a literal whose
 * complement may be removed from other. Return false for invalid metadata.
 * out must be writable and disjoint from both clauses' metadata/storage. */
bool ms_clause_subsumes(const MsClause *c, const MsClause *other, MsLit *out);
/* SPEC: Remove the first occurrence of p and recalculate abstraction;
 * reject absent p or incompatible metadata without changing the clause. */
bool ms_clause_strengthen(MsClause *c, MsLit p);
/* SPEC: Free owned literal storage; repeated releases are safe. */
void ms_clause_release(MsClause *c);

#endif
