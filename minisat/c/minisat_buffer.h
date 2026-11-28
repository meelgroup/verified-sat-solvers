/* POD-storage vector for the reference, activity and watcher arrays in the
 * C port. Source behavior: mtl/Vec.h. Original license: ../LICENSE. */
#ifndef MINISAT_C_BUFFER_H
#define MINISAT_C_BUFFER_H
#include <stdbool.h>
#include <stddef.h>

typedef struct MsBuffer {
    void *data;
    size_t size;
    size_t capacity;
    size_t element_size;
} MsBuffer;

/* SPEC: Initialize empty owned storage; reject zero element size. Stored
 * values must be trivially relocatable C objects of that size/alignment. */
bool ms_buffer_init(MsBuffer *buffer, size_t element_size);
/* SPEC: Preserve existing objects/size, reserve sufficient capacity, or
 * preserve the entire buffer on range/allocation failure. */
bool ms_buffer_reserve(MsBuffer *buffer, size_t min_capacity);
/* SPEC: Copy one initialized object and append it. value must be disjoint
 * from this buffer's storage and metadata, including across realloc. */
bool ms_buffer_push(MsBuffer *buffer, const void *value);
/* SPEC: Clear contents; optionally release owned storage. This does not
 * release allocations owned by nested objects, which the caller must do. */
void ms_buffer_clear(MsBuffer *buffer, bool deallocate);

#endif
