/* Native implementation of minisat_alloc.h. The typed wrappers are NOT part
 * of the verified core translation unit (isabelle/survey/core_all.c.in): their
 * behavior is the trusted libc contract of isabelle/alloc/README.md. Each
 * multiplication is checked, so a count is either served with a full block
 * or rejected with NULL; it never wraps to a short block. */
#include "minisat_alloc.h"
#include "minisat_solver.h"
#include <stdlib.h>
#include <errno.h>
MsAllocResult ms_xrealloc(void *memory,size_t bytes)
{
    void *result=realloc(memory,bytes);
    MsAllocResult out={result,result==NULL&&errno==ENOMEM};return out;
}

int *ms_realloc_ints(int *p, size_t count)
{
    if (count == 0 || count > SIZE_MAX / sizeof(int))
        return NULL;
    return realloc(p, count * sizeof(int));
}

void ms_free_ints(int *p)
{
    free(p);
}

uint32_t *ms_realloc_crefs(uint32_t *p, size_t count)
{
    if (count == 0 || count > SIZE_MAX / sizeof(uint32_t))
        return NULL;
    return realloc(p, count * sizeof(uint32_t));
}

void ms_free_crefs(uint32_t *p)
{
    free(p);
}

MsReal *ms_realloc_reals(MsReal *p, size_t count)
{
    if (count == 0 || count > SIZE_MAX / sizeof(MsReal))
        return NULL;
    return realloc(p, count * sizeof(MsReal));
}

void ms_free_reals(MsReal *p)
{
    free(p);
}

MsWatcher *ms_realloc_watchers(MsWatcher *p, size_t count)
{
    if (count == 0 || count > SIZE_MAX / sizeof(MsWatcher))
        return NULL;
    return realloc(p, count * sizeof(MsWatcher));
}

void ms_free_watchers(MsWatcher *p)
{
    free(p);
}

MsWatchList *ms_realloc_watch_lists(MsWatchList *p, size_t count)
{
    if (count == 0 || count > SIZE_MAX / sizeof(MsWatchList))
        return NULL;
    return realloc(p, count * sizeof(MsWatchList));
}

void ms_free_watch_lists(MsWatchList *p)
{
    free(p);
}

MsAllocation *ms_realloc_allocations(MsAllocation *p, size_t count)
{
    if (count == 0 || count > SIZE_MAX / sizeof(MsAllocation))
        return NULL;
    return realloc(p, count * sizeof(MsAllocation));
}

void ms_free_allocations(MsAllocation *p)
{
    free(p);
}

MsOccurrence *ms_realloc_occurrences(MsOccurrence *p, size_t count)
{
    if (count == 0 || count > SIZE_MAX / sizeof(MsOccurrence))
        return NULL;
    return realloc(p, count * sizeof(MsOccurrence));
}

void ms_free_occurrences(MsOccurrence *p)
{
    free(p);
}
