/* Native implementation of ms_alloc.h.  Not given to AutoCorres: its
 * behaviour is assumed (trusted) to refine the Isabelle specifications in
 * Vec_Alloc.thy.  The multiplication is checked so that every count accepted
 * by the specification (any count > 0) is either served or rejected with
 * NULL; it never wraps to a short block. */
#include <stdint.h>
#include <stdlib.h>
#include "ms_alloc.h"

int *ms_realloc_ints(int *p, size_t count)
{
    if (count == 0 || count > SIZE_MAX / sizeof(int))
        return NULL;
    return (int *)realloc(p, count * sizeof(int));
}

void ms_free_ints(int *p)
{
    free(p);
}
