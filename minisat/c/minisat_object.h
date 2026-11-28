/* C translation support for the element operations used by MiniSAT templates.
 * Original algorithm sources: mtl/Vec.h, Alg.h, Sort.h and Map.h; ../LICENSE.
 * Objects must be relocatable by realloc, as required by source vec<T>.
 * Callbacks translate a particular source type's operations. Initialization
 * failure must release its partial resources; assignment/copy failure leaves
 * an initialized, destructible target. Contexts are borrowed and remain live.
 */
#ifndef MINISAT_C_OBJECT_H
#define MINISAT_C_OBJECT_H
#include "minisat_buffer.h"

typedef bool (*MsObjectInit)(const void*, void*);
typedef bool (*MsObjectCopy)(const void*, void*, const void*);
typedef void (*MsObjectDestroy)(const void*, void*);
typedef struct MsObjectOps {
    size_t size;
    bool trivial;
    const void *context;
    MsObjectInit init;
    MsObjectCopy clone;   /* copy construction into uninitialized storage */
    MsObjectCopy assign;  /* assignment to an initialized object */
    MsObjectCopy copy;    /* Alg::copy; may recurse for a nested vector */
    MsObjectDestroy destroy;
} MsObjectOps;

MsObjectOps ms_object_pod(size_t size);
bool ms_object_ops_valid(const MsObjectOps*);
bool ms_object_init(const MsObjectOps*, void*);
bool ms_object_clone(const MsObjectOps*, void*, const void*);
bool ms_object_assign(const MsObjectOps*, void*, const void*);
bool ms_object_copy(const MsObjectOps*, void*, const void*);
void ms_object_destroy(const MsObjectOps*, void*);

typedef struct MsObjectVec { MsBuffer storage; MsObjectOps ops; } MsObjectVec;
bool ms_objects_init(MsObjectVec*, const MsObjectOps*);
bool ms_objects_reserve(MsObjectVec*, size_t);
size_t ms_objects_size(const MsObjectVec*);
size_t ms_objects_capacity(const MsObjectVec*);
void *ms_objects_get(MsObjectVec*, size_t);
const void *ms_objects_get_const(const MsObjectVec*, size_t);
void *ms_objects_last(MsObjectVec*);
const void *ms_objects_last_const(const MsObjectVec*);
bool ms_objects_push(MsObjectVec*);
/* Source push(value) has an uninitialized-storage assignment restriction;
 * for nontrivial types this helper is the explicit push();assign() sequence. */
bool ms_objects_push_copy(MsObjectVec*, const void*);
bool ms_objects_push_unchecked(MsObjectVec*, const void*); /* POD source push_ */
bool ms_objects_pop(MsObjectVec*);
bool ms_objects_shrink(MsObjectVec*, size_t);
bool ms_objects_shrink_raw(MsObjectVec*, size_t); /* no destruction, like shrink_ */
bool ms_objects_grow(MsObjectVec*, size_t);
bool ms_objects_grow_pad(MsObjectVec*, size_t, const void*);
void ms_objects_clear(MsObjectVec*, bool deallocate);
/* Distinct owners/context-compatible types. Source self-copy/self-move empty
 * the vector; self-append is rejected because source append is not bounded. */
bool ms_objects_copy_to(const MsObjectVec*, MsObjectVec*);
bool ms_objects_move(MsObjectVec*, MsObjectVec*);
bool ms_objects_copy_recursive(const MsObjectVec*, MsObjectVec*, bool append);
bool ms_objects_append(const MsObjectVec*, MsObjectVec*);
/* Borrowed element schema creates nested vec default/copy/destructor ops.
 * Source private vec assignment is rejected; recursive Alg::copy is supported. */
MsObjectOps ms_objects_nested_ops(const MsObjectOps *elements);

typedef bool (*MsObjectEqual)(const void*, const void*, const void*);
bool ms_objects_find(const MsObjectVec*, const void*, MsObjectEqual, const void*, size_t *index);
bool ms_objects_remove(MsObjectVec*, const void*, MsObjectEqual, const void*);
#endif
