#ifndef MINISAT_C_ALLOC_H
#define MINISAT_C_ALLOC_H
#include <stddef.h>
#include <stdbool.h>
#include <stdint.h>
/* Direct exception-as-status translation of mtl/XAlloc.h. In particular,
 * a NULL realloc result with errno != ENOMEM is a normal NULL return, exactly
 * as in the source. Normal owning callers require a positive byte count. */
#ifndef MS_AUTOCORRES
/* Not used by the core translation unit. Hidden from the AutoCorres2 C
 * parser: a struct type that the unit never uses has no clang record layout
 * ("could not retrieve clang record information"). */
typedef struct MsAllocResult { void *memory; bool out_of_memory; } MsAllocResult;
MsAllocResult ms_xrealloc(void *memory, size_t bytes);
#endif

/* Typed allocation interface of the core solver (see isabelle/PLAN.md item 5
 * and isabelle/alloc/README.md). These are the only allocator entry points
 * of the core translation unit: AutoCorres2 sees bodiless prototypes whose
 * behavior is the trusted libc contract (realloc_rel/free_rel instantiated
 * at the element type). The implementation, minisat_alloc.c, wraps plain
 * realloc/free and is compiled into the solver but is not part of the
 * verified translation unit.
 *
 * SPEC (every ms_realloc_T): resize, or for p == NULL allocate, a block of
 * count objects of type T. Requires p == NULL or a live block returned by
 * the same wrapper. count == 0 or count * sizeof(T) > SIZE_MAX returns NULL
 * without calling realloc. NULL means failure: the block at p is untouched
 * and still owned by the caller. Otherwise the result owns count objects
 * whose first min(old, count) entries equal the old contents; p is released.
 * SPEC (every ms_free_T): release a block returned by ms_realloc_T, or do
 * nothing for NULL. */
struct MsAllocation;
struct MsReal;
struct MsWatcher;
struct MsWatchList;
struct MsOccurrence;

int *ms_realloc_ints(int *p, size_t count);
void ms_free_ints(int *p);
uint32_t *ms_realloc_crefs(uint32_t *p, size_t count); /* MsCRef */
void ms_free_crefs(uint32_t *p);
struct MsReal *ms_realloc_reals(struct MsReal *p, size_t count);
void ms_free_reals(struct MsReal *p);
struct MsWatcher *ms_realloc_watchers(struct MsWatcher *p, size_t count);
void ms_free_watchers(struct MsWatcher *p);
struct MsWatchList *ms_realloc_watch_lists(struct MsWatchList *p, size_t count);
void ms_free_watch_lists(struct MsWatchList *p);
struct MsAllocation *ms_realloc_allocations(struct MsAllocation *p, size_t count);
void ms_free_allocations(struct MsAllocation *p);
/* Simplifier occurrence table (minisat_simp.c), not used by the core. */
struct MsOccurrence *ms_realloc_occurrences(struct MsOccurrence *p, size_t count);
void ms_free_occurrences(struct MsOccurrence *p);
#endif
