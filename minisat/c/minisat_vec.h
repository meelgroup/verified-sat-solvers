/* Checked C port of mtl/Vec.h for integer-valued entries.
 * Original source copyright/license: ../LICENSE.
 * Allocation/range failure is explicit; no caller may ignore a false result.
 */
#ifndef MINISAT_C_VEC_H
#define MINISAT_C_VEC_H
#include <stdbool.h>
#include <stddef.h>

typedef struct MsIntVec {
    int *data;
    size_t size;
    size_t capacity;
} MsIntVec;

/* SPEC: Initialize an uninitialized vector to an empty, unallocated state. */
void ms_vec_init(MsIntVec *v);
/* SPEC: Ensure requested capacity, preserve contents/size; on allocation or
 * range failure leave the vector unchanged. Requires exclusive ownership. */
bool ms_vec_reserve(MsIntVec *v, size_t min_capacity);
/* SPEC: Append x, growing when necessary; failure leaves vector unchanged. */
bool ms_vec_push(MsIntVec *v, int x);
/* SPEC: Return the indexed value, or false without touching *out when absent.
 * out must not alias the vector's metadata. */
bool ms_vec_get(const MsIntVec *v, size_t index, int *out);
/* SPEC: Set a present entry, or return false and preserve the vector. */
bool ms_vec_set(MsIntVec *v, size_t index, int x);
/* SPEC: Remove and return the last entry; false leaves empty vector unchanged.
 * out must not alias the vector's metadata. */
bool ms_vec_pop(MsIntVec *v, int *out);
/* SPEC: Remove count suffix entries if count<=size; otherwise do nothing. */
bool ms_vec_shrink(MsIntVec *v, size_t count);
/* SPEC: Grow to requested size using pad; existing entries stay unchanged. */
bool ms_vec_grow_to(MsIntVec *v, size_t size, int pad);
/* SPEC: Copy entries to dst, preserving src; self-copy is identity. Distinct
 * vectors must own disjoint allocations. Failure preserves dst. */
bool ms_vec_copy(const MsIntVec *src, MsIntVec *dst);
/* SPEC: Empty vector, optionally release ownership and reset capacity. */
void ms_vec_clear(MsIntVec *v, bool deallocate);
/* SPEC: Transfer allocation to dst, freeing dst's previous allocation;
 * self-move is identity. Distinct vectors must own disjoint allocations. */
void ms_vec_move(MsIntVec *src, MsIntVec *dst);

#endif
