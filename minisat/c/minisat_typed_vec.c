/* Typed vectors of the core solver; see minisat_typed_vec.h. Each function
 * is the MsIntVec function of the same name (minisat_vec.c) at element type
 * T, so the growth policy and allocation pattern equal the source vec<T>.
 * Original license: ../LICENSE. */
#include "minisat_typed_vec.h"
#include "minisat_alloc.h"
#include <limits.h>
#include <stdint.h>

void ms_cref_vec_init(MsCRefVec *v)
{
    v->data = NULL;
    v->size = 0;
    v->capacity = 0;
}

bool ms_cref_vec_reserve(MsCRefVec *v, size_t min_capacity)
{
    if (v->capacity >= min_capacity)
        return true;
    size_t limit = (size_t)INT_MAX - 1;
    if (limit > SIZE_MAX / sizeof(MsCRef))
        limit = (SIZE_MAX / sizeof(MsCRef)) & ~(size_t)1;
    if (min_capacity > limit || v->capacity > limit)
        return false;
    size_t needed = (min_capacity - v->capacity + 1) & ~(size_t)1;
    size_t geometric = ((v->capacity >> 1) + 2) & ~(size_t)1;
    size_t add = needed > geometric ? needed : geometric;
    if (add > limit - v->capacity)
        return false;
    size_t capacity = v->capacity + add;
    MsCRef *data = ms_realloc_crefs(v->data, capacity);
    if (data == NULL)
        return false;
    v->data = data;
    v->capacity = capacity;
    return true;
}

bool ms_cref_vec_push(MsCRefVec *v, MsCRef x)
{
    if (v->size >= (size_t)INT_MAX - 1)
        return false;
    if (!ms_cref_vec_reserve(v, v->size + 1))
        return false;
    v->data[v->size] = x; ++v->size;
    return true;
}

void ms_cref_vec_clear(MsCRefVec *v, bool deallocate)
{
    v->size = 0;
    if (deallocate) {
        ms_free_crefs(v->data);
        v->data = NULL;
        v->capacity = 0;
    }
}

void ms_real_vec_init(MsRealVec *v)
{
    v->data = NULL;
    v->size = 0;
    v->capacity = 0;
}

bool ms_real_vec_reserve(MsRealVec *v, size_t min_capacity)
{
    if (v->capacity >= min_capacity)
        return true;
    size_t limit = (size_t)INT_MAX - 1;
    if (limit > SIZE_MAX / sizeof(MsReal))
        limit = (SIZE_MAX / sizeof(MsReal)) & ~(size_t)1;
    if (min_capacity > limit || v->capacity > limit)
        return false;
    size_t needed = (min_capacity - v->capacity + 1) & ~(size_t)1;
    size_t geometric = ((v->capacity >> 1) + 2) & ~(size_t)1;
    size_t add = needed > geometric ? needed : geometric;
    if (add > limit - v->capacity)
        return false;
    size_t capacity = v->capacity + add;
    MsReal *data = ms_realloc_reals(v->data, capacity);
    if (data == NULL)
        return false;
    v->data = data;
    v->capacity = capacity;
    return true;
}

void ms_real_vec_clear(MsRealVec *v, bool deallocate)
{
    v->size = 0;
    if (deallocate) {
        ms_free_reals(v->data);
        v->data = NULL;
        v->capacity = 0;
    }
}

void ms_watcher_vec_init(MsWatcherVec *v)
{
    v->data = NULL;
    v->size = 0;
    v->capacity = 0;
}

bool ms_watcher_vec_reserve(MsWatcherVec *v, size_t min_capacity)
{
    if (v->capacity >= min_capacity)
        return true;
    size_t limit = (size_t)INT_MAX - 1;
    if (limit > SIZE_MAX / sizeof(MsWatcher))
        limit = (SIZE_MAX / sizeof(MsWatcher)) & ~(size_t)1;
    if (min_capacity > limit || v->capacity > limit)
        return false;
    size_t needed = (min_capacity - v->capacity + 1) & ~(size_t)1;
    size_t geometric = ((v->capacity >> 1) + 2) & ~(size_t)1;
    size_t add = needed > geometric ? needed : geometric;
    if (add > limit - v->capacity)
        return false;
    size_t capacity = v->capacity + add;
    MsWatcher *data = ms_realloc_watchers(v->data, capacity);
    if (data == NULL)
        return false;
    v->data = data;
    v->capacity = capacity;
    return true;
}

bool ms_watcher_vec_push(MsWatcherVec *v, MsWatcher x)
{
    if (v->size >= (size_t)INT_MAX - 1)
        return false;
    if (!ms_watcher_vec_reserve(v, v->size + 1))
        return false;
    v->data[v->size] = x; ++v->size;
    return true;
}

void ms_watcher_vec_clear(MsWatcherVec *v, bool deallocate)
{
    v->size = 0;
    if (deallocate) {
        ms_free_watchers(v->data);
        v->data = NULL;
        v->capacity = 0;
    }
}

void ms_watch_list_vec_init(MsWatchListVec *v)
{
    v->data = NULL;
    v->size = 0;
    v->capacity = 0;
}

bool ms_watch_list_vec_reserve(MsWatchListVec *v, size_t min_capacity)
{
    if (v->capacity >= min_capacity)
        return true;
    size_t limit = (size_t)INT_MAX - 1;
    if (limit > SIZE_MAX / sizeof(MsWatchList))
        limit = (SIZE_MAX / sizeof(MsWatchList)) & ~(size_t)1;
    if (min_capacity > limit || v->capacity > limit)
        return false;
    size_t needed = (min_capacity - v->capacity + 1) & ~(size_t)1;
    size_t geometric = ((v->capacity >> 1) + 2) & ~(size_t)1;
    size_t add = needed > geometric ? needed : geometric;
    if (add > limit - v->capacity)
        return false;
    size_t capacity = v->capacity + add;
    MsWatchList *data = ms_realloc_watch_lists(v->data, capacity);
    if (data == NULL)
        return false;
    v->data = data;
    v->capacity = capacity;
    return true;
}

void ms_watch_list_vec_clear(MsWatchListVec *v, bool deallocate)
{
    v->size = 0;
    if (deallocate) {
        ms_free_watch_lists(v->data);
        v->data = NULL;
        v->capacity = 0;
    }
}

void ms_occurrence_vec_init(MsOccurrenceVec *v)
{
    v->data = NULL;
    v->size = 0;
    v->capacity = 0;
}

bool ms_occurrence_vec_reserve(MsOccurrenceVec *v, size_t min_capacity)
{
    if (v->capacity >= min_capacity)
        return true;
    size_t limit = (size_t)INT_MAX - 1;
    if (limit > SIZE_MAX / sizeof(MsOccurrence))
        limit = (SIZE_MAX / sizeof(MsOccurrence)) & ~(size_t)1;
    if (min_capacity > limit || v->capacity > limit)
        return false;
    size_t needed = (min_capacity - v->capacity + 1) & ~(size_t)1;
    size_t geometric = ((v->capacity >> 1) + 2) & ~(size_t)1;
    size_t add = needed > geometric ? needed : geometric;
    if (add > limit - v->capacity)
        return false;
    size_t capacity = v->capacity + add;
    MsOccurrence *data = ms_realloc_occurrences(v->data, capacity);
    if (data == NULL)
        return false;
    v->data = data;
    v->capacity = capacity;
    return true;
}

void ms_occurrence_vec_clear(MsOccurrenceVec *v, bool deallocate)
{
    v->size = 0;
    if (deallocate) {
        ms_free_occurrences(v->data);
        v->data = NULL;
        v->capacity = 0;
    }
}
