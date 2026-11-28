#include "minisat_vec.h"
#include <limits.h>
#include <stdint.h>
#include "ms_alloc.h"

void ms_vec_init(MsIntVec *v)
{
    v->data = NULL;
    v->size = 0;
    v->capacity = 0;
}

bool ms_vec_reserve(MsIntVec *v, size_t min_capacity)
{
    if (v->capacity >= min_capacity)
        return true;
    /* Source capacities are even and bounded by INT_MAX-1. Check before
     * rounding or multiplying; retain the old allocation on realloc failure. */
    size_t limit = (size_t)INT_MAX - 1;
    if (limit > SIZE_MAX / sizeof(int))
        limit = (SIZE_MAX / sizeof(int)) & ~(size_t)1;
    if (min_capacity > limit || v->capacity > limit)
        return false;
    size_t needed = (min_capacity - v->capacity + 1) & ~(size_t)1;
    size_t geometric = ((v->capacity >> 1) + 2) & ~(size_t)1;
    size_t add = needed > geometric ? needed : geometric;
    if (add > limit - v->capacity)
        return false;
    size_t capacity = v->capacity + add;
    int *data = ms_realloc_ints(v->data, capacity);
    if (data == NULL)
        return false;
    v->data = data;
    v->capacity = capacity;
    return true;
}

bool ms_vec_push(MsIntVec *v, int x)
{
    if (v->size >= (size_t)INT_MAX - 1)
        return false;
    if (!ms_vec_reserve(v, v->size + 1))
        return false;
    /* StrictC: heap post-increment split (AutoCorres copy only). */
    v->data[v->size] = x;
    v->size = v->size + 1;
    return true;
}

bool ms_vec_get(const MsIntVec *v, size_t index, int *out)
{
    if (index >= v->size)
        return false;
    *out = v->data[index];
    return true;
}

bool ms_vec_set(MsIntVec *v, size_t index, int x)
{
    if (index >= v->size)
        return false;
    v->data[index] = x;
    return true;
}

bool ms_vec_pop(MsIntVec *v, int *out)
{
    if (v->size == 0)
        return false;
    *out = v->data[v->size - 1];
    --v->size;
    return true;
}

bool ms_vec_shrink(MsIntVec *v, size_t count)
{
    if (count > v->size)
        return false;
    v->size -= count;
    return true;
}

bool ms_vec_grow_to(MsIntVec *v, size_t size, int pad)
{
    if (size <= v->size)
        return true;
    if (!ms_vec_reserve(v, size))
        return false;
    for (size_t i = v->size; i < size; ++i)
        v->data[i] = pad;
    v->size = size;
    return true;
}

bool ms_vec_copy(const MsIntVec *src, MsIntVec *dst)
{
    if (src == dst)
        return true;
    if (!ms_vec_reserve(dst, src->size))
        return false;
    for (size_t i = 0; i < src->size; ++i)
        dst->data[i] = src->data[i];
    dst->size = src->size;
    return true;
}

void ms_vec_clear(MsIntVec *v, bool deallocate)
{
    v->size = 0;
    if (deallocate) {
        ms_free_ints(v->data);
        v->data = NULL;
        v->capacity = 0;
    }
}

void ms_vec_move(MsIntVec *src, MsIntVec *dst)
{
    if (src == dst)
        return;
    ms_vec_clear(dst, true);
    *dst = *src;
    ms_vec_init(src);
}
