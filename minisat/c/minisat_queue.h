/* CRef specialization of mtl/Queue.h. Original license: ../LICENSE. */
#ifndef MINISAT_C_QUEUE_H
#define MINISAT_C_QUEUE_H
#include "minisat_arena.h"
#include "minisat_typed_vec.h"

typedef struct MsRefQueue {
    MsCRefVec buffer;
    size_t first, end;
} MsRefQueue;

/* SPEC: Initialize a one-slot ring with one unused slot; failure leaves
 * initialized empty ownership that may be released. */
bool ms_queue_init(MsRefQueue *queue);
/* SPEC: Return the number of queued references in a well-formed ring. */
size_t ms_queue_size(const MsRefQueue *queue);
/* SPEC: Read/write a bounded FIFO index; out must be disjoint from storage. */
bool ms_queue_get(const MsRefQueue *queue, size_t index, MsCRef *out);
bool ms_queue_set(MsRefQueue *queue, size_t index, MsCRef value);
/* SPEC: Read/remove the oldest reference; false preserves an empty ring. */
bool ms_queue_peek(const MsRefQueue *queue, MsCRef *out);
bool ms_queue_pop(MsRefQueue *queue);
/* SPEC: Append a reference, growing at the source logical ring threshold.
 * Failure preserves all queue contents, cursor and allocation ownership. */
bool ms_queue_insert(MsRefQueue *queue, MsCRef value);
/* SPEC: Empty and reset logical ring size to one; optionally replace storage.
 * Replacement failure preserves the old queue. */
bool ms_queue_clear(MsRefQueue *queue, bool deallocate);
/* SPEC: Release owned ring storage; safe to repeat. */
void ms_queue_release(MsRefQueue *queue);
#endif
