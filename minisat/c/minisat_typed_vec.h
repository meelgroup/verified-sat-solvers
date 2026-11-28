/* Typed instances of mtl/Vec.h used by the core solver state: vec<CRef>,
 * vec<double> (activity), vec<Watcher> and the watch-list table, and by the
 * simplifier: the occurrence table (OccLists<Var, vec<CRef>, ...>). Each has
 * the shape and growth policy of MsIntVec and allocates only through its
 * typed wrapper in minisat_alloc.h, so no generic void* storage is needed.
 * Original license: ../LICENSE. */
#ifndef MINISAT_C_TYPED_VEC_H
#define MINISAT_C_TYPED_VEC_H
#include "minisat_arena.h"
#include "minisat_real.h"

typedef struct MsWatcher { MsCRef reference; MsLit blocker; } MsWatcher;

typedef struct MsCRefVec { MsCRef *data; size_t size; size_t capacity; } MsCRefVec;
typedef struct MsRealVec { MsReal *data; size_t size; size_t capacity; } MsRealVec;
typedef struct MsWatcherVec { MsWatcher *data; size_t size; size_t capacity; } MsWatcherVec;

typedef struct MsWatchList { MsWatcherVec entries; bool dirty; } MsWatchList;
typedef struct MsWatchListVec { MsWatchList *data; size_t size; size_t capacity; } MsWatchListVec;

/* Simplifier occurrence list of one variable (simp/SimpSolver.h `occurs`). */
typedef struct MsOccurrence { MsCRefVec refs; bool dirty; } MsOccurrence;
typedef struct MsOccurrenceVec { MsOccurrence *data; size_t size; size_t capacity; } MsOccurrenceVec;

/* SPEC (each type): as the MsIntVec operations of the same name.
 * init: initialize an uninitialized vector to an empty, unallocated state.
 * reserve: ensure requested capacity using the source vec<T>::capacity
 *   growth, preserving contents/size; on range or allocation failure leave
 *   the vector unchanged.
 * push: append x, growing when necessary; failure leaves vector unchanged.
 * clear: empty the vector, optionally release its storage and reset
 *   capacity. Allocations owned by nested objects (watch-list entries) are
 *   not released; the caller does that first. */
void ms_cref_vec_init(MsCRefVec *v);
bool ms_cref_vec_reserve(MsCRefVec *v, size_t min_capacity);
bool ms_cref_vec_push(MsCRefVec *v, MsCRef x);
void ms_cref_vec_clear(MsCRefVec *v, bool deallocate);

void ms_real_vec_init(MsRealVec *v);
bool ms_real_vec_reserve(MsRealVec *v, size_t min_capacity);
void ms_real_vec_clear(MsRealVec *v, bool deallocate);

void ms_watcher_vec_init(MsWatcherVec *v);
bool ms_watcher_vec_reserve(MsWatcherVec *v, size_t min_capacity);
bool ms_watcher_vec_push(MsWatcherVec *v, MsWatcher x);
void ms_watcher_vec_clear(MsWatcherVec *v, bool deallocate);

void ms_watch_list_vec_init(MsWatchListVec *v);
bool ms_watch_list_vec_reserve(MsWatchListVec *v, size_t min_capacity);
void ms_watch_list_vec_clear(MsWatchListVec *v, bool deallocate);

void ms_occurrence_vec_init(MsOccurrenceVec *v);
bool ms_occurrence_vec_reserve(MsOccurrenceVec *v, size_t min_capacity);
void ms_occurrence_vec_clear(MsOccurrenceVec *v, bool deallocate);

#endif
