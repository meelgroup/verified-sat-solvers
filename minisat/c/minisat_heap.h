/* C port of mtl/Heap.h. Original copyright/license: ../LICENSE. */
#ifndef MINISAT_C_HEAP_H
#define MINISAT_C_HEAP_H
#include "minisat_vec.h"

typedef bool (*MsHeapLess)(void *context, int x, int y);
typedef struct MsHeap {
    MsIntVec heap;
    MsIntVec indices;
    MsHeapLess less;
    void *context;
} MsHeap;

/* SPEC: Initialize empty storage; return false iff comparator is null.
 * Comparator/context must remain valid and comparator must not mutate the
 * heap or its storage. Callers maintain a strict ordering and valid keys. */
bool ms_heap_init(MsHeap *heap, MsHeapLess less, void *context);
/* SPEC: Report membership; negative/out-of-domain keys are absent. */
bool ms_heap_contains(const MsHeap *heap, int key);
/* SPEC: Indexed heap-order read, rejecting out-of-range indices. */
bool ms_heap_get(const MsHeap *heap, size_t index, int *out);
/* SPEC: Insert an absent nonnegative key and restore heap/reverse indices.
 * Failure preserves logical contents; spare capacities/reverse-index domain
 * may grow before a later allocation fails. Key must be valid for context. */
bool ms_heap_insert(MsHeap *heap, int key);
/* SPEC: Restore order after a present key becomes smaller/larger respectively.
 * No other key's relative priority may change without rebuilding/updating. */
bool ms_heap_decrease(MsHeap *heap, int key);
bool ms_heap_increase(MsHeap *heap, int key);
/* SPEC: Insert absent key, or repair both directions for a present key. */
bool ms_heap_update(MsHeap *heap, int key);
/* SPEC: Remove and return the minimum key, or reject an empty heap.
 * out must be writable and disjoint from heap metadata/storage. */
bool ms_heap_remove_min(MsHeap *heap, int *out);
/* SPEC: Rebuild from distinct keys in the initialized reverse-index domain.
 * Failure preserves heap and reverse-index contents. ns may be heap->heap.
 * The temporary storage differs from the source's in-place rebuild. */
bool ms_heap_build(MsHeap *heap, const MsIntVec *ns);
/* SPEC: Empty heap and remove every membership; optionally release the heap
 * array, retaining the reverse-index domain as the source does. */
void ms_heap_clear(MsHeap *heap, bool deallocate);
/* SPEC: Release both owned arrays, preserving comparator/context. */
void ms_heap_release(MsHeap *heap);

#endif
