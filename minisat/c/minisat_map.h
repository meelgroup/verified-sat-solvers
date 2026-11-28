/* Lifecycle-aware C port of mtl/Map.h and core/SolverTypes.h::CMap.
 * Original source copyright/license: ../LICENSE. No source proof is claimed.
 * POD initialization owns byte copies; object initialization owns values via
 * explicit constructors, assignments and destructors. Alignment must not
 * exceed _Alignof(max_align_t). Borrowed callbacks/contexts remain live,
 * stable and nonmutating; equal keys have equal hashes.
 */
#ifndef MINISAT_C_MAP_H
#define MINISAT_C_MAP_H
#include "minisat_object.h"
#include <stdint.h>
#include <stdio.h>

typedef uint32_t (*MsMapHash)(const void *context, const void *key);
typedef bool (*MsMapEqual)(const void *context, const void *left, const void *right);
typedef struct MsMapBucket { MsBuffer entries; } MsMapBucket;
typedef struct MsMap {
    MsMapBucket *table;
    size_t bucket_count, size;
    size_t key_size, value_size, value_offset, entry_size;
    MsMapHash hash;
    MsMapEqual equal;
    const void *hash_context, *equal_context;
    MsObjectOps key_ops, value_ops;
    bool failed; /* lifecycle failure: release-only state */
} MsMap;

/* SPEC: Initialize an empty map with checked nonzero object sizes and aligned
 * entry layout. On failure leave a releasable, zeroed map. */
bool ms_map_init(MsMap*, size_t key_size, size_t value_size,
                 MsMapHash, const void *hash_context, MsMapEqual, const void *equal_context);
/* Non-POD extension translates Pair default construction, assignment and
 * reverse-member destruction using explicit source-type operations. Contexts
 * and schemas must be compatible with every map that receives a transfer. */
bool ms_map_init_objects(MsMap*, const MsObjectOps *key, const MsObjectOps *value,
                         MsMapHash, const void*, MsMapEqual, const void*);
/* SPEC: Source prime-table growth/order, absent-key insertion. Duplicate keys,
 * range/allocation errors return false. Failure preserves all bindings/counts
 * and table allocation for POD entries. Nontrivial lifecycle errors put the
 * map in a release-only state; successful rehash destroys old objects before
 * constructing the new entry, preserving source lifecycle order. Successful
 * mutation can invalidate all borrowed views.
 * key/value must be disjoint from map metadata/storage, including across growth. */
bool ms_map_insert(MsMap*, const void *key, const void *value);
bool ms_map_rehash(MsMap*);
bool ms_map_index(const MsMap*,const void*,size_t*);
bool ms_map_check_capacity(const MsMap*,int);
const MsMapBucket *ms_map_bucket(const MsMap*,size_t);
/* SPEC: Borrow matching data or NULL. Const/mutable lookups preserve the source
 * existing-key operator[] result on valid callers; missing keys are rejected.
 * Keys are immutable. Returned data may be edited without changing keys/hash. */
void *ms_map_get(MsMap*, const void *key);
const void *ms_map_get_const(const MsMap*, const void *key);
/* SPEC: Copy a matching value into disjoint writable out, or false with out
 * unchanged when absent. Membership alone does not validate a clause reference. */
bool ms_map_peek(const MsMap*, const void *key, void *out);
/* Copy assignment to initialized out, distinguishing absence from a failing
 * nontrivial assignment. found is written only on successful completion. */
bool ms_map_peek_checked(const MsMap*, const void *key, void *out, bool *found);
bool ms_map_has(const MsMap*, const void *key);
/* SPEC: Remove an existing entry using source swap-with-last bucket ordering;
 * return false without mutation for absent key. key must not alias map storage. */
bool ms_map_remove(MsMap*, const void *key);
/* SPEC: Release buckets and empty the map, retaining schema/callbacks. Repeated
 * clear is safe. init/release never construct/destroy caller-owned pointees. */
void ms_map_clear(MsMap*);
/* SPEC: Transfer buckets, release destination and empty source. Both maps must
 * have equal key/value layouts and disjoint owners. Destination callbacks and
 * contexts are retained, as in source Map::moveTo; caller must prove them
 * semantically compatible with the source hash/equality. Self-move is identity. */
bool ms_map_move(MsMap *source, MsMap *destination);
/* Source self-transfer empties its table; use this adapter for that domain. */
bool ms_map_move_source(MsMap*, MsMap*);
size_t ms_map_size(const MsMap*);
size_t ms_map_bucket_count(const MsMap*);
/* SPEC: Borrow key/value views in exact source bucket/entry order, rejecting
 * out-of-range indices without touching either output. Outputs are disjoint
 * from map storage and from each other. Views expire at mutation/clear/move;
 * keys are read-only. */
bool ms_map_bucket_entry(const MsMap*, size_t bucket, size_t entry,
                         const void **key, const void **value);
size_t ms_map_bucket_size(const MsMap*, size_t bucket);
uint32_t ms_hash_apply(MsMapHash,const void*,const void*);
bool ms_equal_apply(MsMapEqual,const void*,const void*,const void*);
uint32_t ms_hash_u32(uint32_t);
uint32_t ms_hash_u64(uint64_t);
uint32_t ms_hash_i32(int32_t);
uint32_t ms_hash_i64(int64_t);

/* Clause-reference specialization; the fixed stateless hash/equality make
 * transfer compatible. Payloads retain the generic POD/lifetime requirements. */
typedef MsMap MsCMap;
bool ms_cmap_init(MsCMap*, size_t value_size);
bool ms_cmap_init_objects(MsCMap*, const MsObjectOps *value);
bool ms_cmap_insert(MsCMap*, uint32_t reference, const void *value);
/* SPEC: Source growTo is an insertion alias, not an update/resize operation. */
bool ms_cmap_grow_to(MsCMap*, uint32_t reference, const void *value);
bool ms_cmap_remove(MsCMap*, uint32_t reference);
bool ms_cmap_has(const MsCMap*, uint32_t reference, void *out);
bool ms_cmap_has_checked(const MsCMap*, uint32_t reference, void *out, bool *found);
void *ms_cmap_get(MsCMap*, uint32_t reference);
const void *ms_cmap_get_const(const MsCMap*, uint32_t reference);
void ms_cmap_clear(MsCMap*);
bool ms_cmap_move(MsCMap*, MsCMap*);
bool ms_cmap_move_source(MsCMap*, MsCMap*);
size_t ms_cmap_size(const MsCMap*);
size_t ms_cmap_bucket_count(const MsCMap*);
/* SPEC: Source debug text on stdout; report output failure explicitly. */
bool ms_cmap_debug(const MsCMap*);
#endif
