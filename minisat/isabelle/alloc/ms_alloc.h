/* Typed allocation interface for the verified C port.
 *
 * These two functions are the ONLY allocator entry points used by the
 * verified integer vector.  AutoCorres2 sees them as bodiless prototypes;
 * their behaviour is given by the Isabelle specifications in
 * isabelle/alloc/Vec_Alloc.thy (trusted libc contract, see README.md).
 * The real implementation (ms_alloc.c) is a thin wrapper over realloc/free
 * and is NOT processed by AutoCorres.
 */
#ifndef MS_ALLOC_H
#define MS_ALLOC_H
#include <stddef.h>

/* Resize (or, for p == NULL, allocate) a block to hold `count` ints.
 * Requires count > 0 and p == NULL or p returned by a previous call and not
 * freed since.  Returns NULL on failure (block at p untouched) or a block of
 * `count` ints whose first min(old,count) entries equal the old contents. */
int *ms_realloc_ints(int *p, size_t count);

/* Release a block returned by ms_realloc_ints; p == NULL is a no-op. */
void ms_free_ints(int *p);

#endif
