/* ClauseAllocator port with deferred reclamation, logical word-offset CRefs,
 * and separately owned clause storage. Source: core/SolverTypes.h, mtl/Alloc.h.
 * Original copyright/license: ../LICENSE.
 */
#ifndef MINISAT_C_ARENA_H
#define MINISAT_C_ARENA_H
#include "minisat_clause.h"

typedef uint32_t MsCRef;
#define MS_CREF_UNDEF UINT32_MAX
#define MS_CLAUSE_MAX_LITERALS UINT32_C(134217727)

struct MsArena;
typedef struct MsAllocation {
    MsClause clause;
    MsCRef reference;
    uint32_t allocated_words;
    bool freed;
    bool relocated;
    MsCRef relocation;
    const struct MsArena *relocation_owner;
} MsAllocation;

typedef struct MsArena {
    MsAllocation *slots;
    size_t count;
    size_t capacity;
    uint32_t words;
    uint32_t wasted;
    bool extra_clause_field;
} MsArena;

/* SPEC: Initialize an empty owning arena. */
void ms_arena_init(MsArena *arena, bool extra_clause_field);
/* SPEC: Allocate a copied clause at the next logical word offset, selecting
 * an extra field iff learned or configured. Reject invalid/range/allocation
 * failure without adding a clause or changing words, wasted, or *reference.
 * reference must not alias arena metadata or its owned allocations. */
bool ms_arena_alloc(MsArena *arena, const MsIntVec *literals, bool learnt,
                    MsCRef *reference);
/* SPEC: Return a retained clause at an exact allocated reference, or NULL.
 * Freed clauses remain readable until arena release, as in the source's
 * deferred reclamation. Returned pointers expire on slot-table growth,
 * release, or move. Post-relocation literal contents must not be used. */
MsClause *ms_arena_get(MsArena *arena, MsCRef reference);
const MsClause *ms_arena_get_const(const MsArena *arena, MsCRef reference);
/* SPEC: Report whether an exact retained allocation has already been copied
 * in the current relocation epoch. Invalid/interior references return false. */
bool ms_arena_relocated(const MsArena *arena, MsCRef reference);
/* SPEC: Account for current clause words once; retain the allocation so
 * existing deferred references are still safe to read. Reject duplicate
 * frees, invalid references, and relocated old copies without mutation.
 * Marking a clause deleted is the solver's separate responsibility. */
bool ms_arena_free(MsArena *arena, MsCRef reference);
/* SPEC: Copy a retained clause to a distinct target arena and rewrite the
 * reference. Repeated aliases reuse the recorded target reference. Preserve
 * mark and learned activity; select/recompute extra fields in the target.
 * Both arenas must remain at stable addresses for the relocation epoch;
 * reference must be writable storage disjoint from either slot table. */
bool ms_arena_reloc(MsArena *source, MsCRef *reference, MsArena *target);
/* SPEC: Release every owned clause exactly once and empty the arena;
 * preserve the extra-field configuration. Repeated releases are safe. */
void ms_arena_release(MsArena *arena);
/* SPEC: Release dst, transfer ownership and counters, empty src while
 * retaining its configuration. Self-move is identity. Distinct arenas must
 * own disjoint storage; no old borrowed clause pointers may be retained. */
void ms_arena_move(MsArena *src, MsArena *dst);

#endif
