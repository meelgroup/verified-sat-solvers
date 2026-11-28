#include "minisat_heap.h"
#include <limits.h>
#include <stddef.h>

/* AutoCorres2 resolves function-pointer calls in a closed world: a
 * verification translation unit names the comparators that may be stored in
 * MsHeap.less by defining MS_HEAP_LESS_CALLEES. No effect otherwise. */
#ifdef MS_HEAP_LESS_CALLEES
#define MS_HEAP_LESS_CALL [[calls(MS_HEAP_LESS_CALLEES)]]
#else
#define MS_HEAP_LESS_CALL
#endif

/* SPEC: Restore order upward; i is present and reverse indices are valid. */
static void heap_percolate_up(MsHeap *heap, size_t i)
{
    int x = heap->heap.data[i];
    while (i != 0) {
        size_t parent = (i - 1) / 2;
        bool lt;
        MS_HEAP_LESS_CALL lt = heap->less(heap->context, x, heap->heap.data[parent]);
        if (!lt)
            break;
        heap->heap.data[i] = heap->heap.data[parent];
        heap->indices.data[heap->heap.data[parent]] = (int)i;
        i = parent;
    }
    heap->heap.data[i] = x;
    heap->indices.data[x] = (int)i;
}

/* SPEC: Restore order downward; i is present and both child subtrees are
 * ordered. Child arithmetic uses size_t under the vector's INT_MAX bound. */
static void heap_percolate_down(MsHeap *heap, size_t i)
{
    int x = heap->heap.data[i];
    while (i * 2 + 1 < heap->heap.size) {
        size_t left = i * 2 + 1, right = (i + 1) * 2;
        size_t child = left;
        bool lt;
        if (right < heap->heap.size) {
            MS_HEAP_LESS_CALL lt = heap->less(heap->context, heap->heap.data[right], heap->heap.data[left]);
            if (lt) child = right;
        }
        MS_HEAP_LESS_CALL lt = heap->less(heap->context, heap->heap.data[child], x);
        if (!lt)
            break;
        heap->heap.data[i] = heap->heap.data[child];
        heap->indices.data[heap->heap.data[i]] = (int)i;
        i = child;
    }
    heap->heap.data[i] = x;
    heap->indices.data[x] = (int)i;
}

bool ms_heap_init(MsHeap *heap, MsHeapLess less, void *context)
{
    ms_vec_init(&heap->heap);
    ms_vec_init(&heap->indices);
    heap->less = less;
    heap->context = context;
    return less != NULL;
}

bool ms_heap_contains(const MsHeap *heap, int key)
{
    return key >= 0 && (size_t)key < heap->indices.size && heap->indices.data[key] >= 0;
}

bool ms_heap_get(const MsHeap *heap, size_t index, int *out)
{
    return ms_vec_get(&heap->heap, index, out);
}

bool ms_heap_insert(MsHeap *heap, int key)
{
    if (key < 0 || key >= INT_MAX - 1 || ms_heap_contains(heap, key) ||
        heap->heap.size >= (size_t)INT_MAX - 1 || heap->less == NULL)
        return false;
    if (!ms_vec_grow_to(&heap->indices, (size_t)key + 1, -1) ||
        !ms_vec_reserve(&heap->heap, heap->heap.size + 1))
        return false;
    heap->indices.data[key] = (int)heap->heap.size;
    heap->heap.data[heap->heap.size] = key; ++heap->heap.size;
    heap_percolate_up(heap, (size_t)heap->indices.data[key]);
    return true;
}

bool ms_heap_decrease(MsHeap *heap, int key)
{
    if (!ms_heap_contains(heap, key))
        return false;
    heap_percolate_up(heap, (size_t)heap->indices.data[key]);
    return true;
}

bool ms_heap_increase(MsHeap *heap, int key)
{
    if (!ms_heap_contains(heap, key))
        return false;
    heap_percolate_down(heap, (size_t)heap->indices.data[key]);
    return true;
}

bool ms_heap_update(MsHeap *heap, int key)
{
    if (!ms_heap_contains(heap, key))
        return ms_heap_insert(heap, key);
    heap_percolate_up(heap, (size_t)heap->indices.data[key]);
    heap_percolate_down(heap, (size_t)heap->indices.data[key]);
    return true;
}

bool ms_heap_remove_min(MsHeap *heap, int *out)
{
    if (heap->heap.size == 0)
        return false;
    int x = heap->heap.data[0];
    heap->heap.data[0] = heap->heap.data[heap->heap.size - 1];
    heap->indices.data[heap->heap.data[0]] = 0;
    heap->indices.data[x] = -1;
    --heap->heap.size;
    if (heap->heap.size > 1)
        heap_percolate_down(heap, 0);
    *out = x;
    return true;
}

bool ms_heap_build(MsHeap *heap, const MsIntVec *ns)
{
    if (heap->less == NULL)
        return false;
    MsIntVec new_heap, new_indices;
    ms_vec_init(&new_heap);
    ms_vec_init(&new_indices);
    if (!ms_vec_copy(ns, &new_heap) || !ms_vec_copy(&heap->indices, &new_indices))
        goto fail;
    for (size_t i = 0; i < heap->heap.size; ++i)
        new_indices.data[heap->heap.data[i]] = -1;
    for (size_t i = 0; i < new_heap.size; ++i) {
        int key = new_heap.data[i];
        if (key < 0 || (size_t)key >= new_indices.size || new_indices.data[key] >= 0)
            goto fail;
        new_indices.data[key] = (int)i;
    }
    ms_vec_move(&new_heap, &heap->heap);
    ms_vec_move(&new_indices, &heap->indices);
    for (size_t i = heap->heap.size / 2; i > 0; --i)
        heap_percolate_down(heap, i - 1);
    return true;
fail:
    ms_vec_clear(&new_heap, true);
    ms_vec_clear(&new_indices, true);
    return false;
}

void ms_heap_clear(MsHeap *heap, bool deallocate)
{
    for (size_t i = 0; i < heap->heap.size; ++i)
        heap->indices.data[heap->heap.data[i]] = -1;
    ms_vec_clear(&heap->heap, deallocate);
}

void ms_heap_release(MsHeap *heap)
{
    ms_vec_clear(&heap->heap, true);
    ms_vec_clear(&heap->indices, true);
}
