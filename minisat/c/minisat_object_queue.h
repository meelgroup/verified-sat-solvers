/* Generic C translation of mtl/Queue.h, including live unused ring slots. */
#ifndef MINISAT_C_OBJECT_QUEUE_H
#define MINISAT_C_OBJECT_QUEUE_H
#include "minisat_object.h"
typedef struct MsObjectQueue { MsObjectVec buffer; size_t first,end; bool failed; } MsObjectQueue;
bool ms_object_queue_init(MsObjectQueue*,const MsObjectOps*);
void ms_object_queue_release(MsObjectQueue*);
bool ms_object_queue_clear(MsObjectQueue*,bool deallocate);
size_t ms_object_queue_size(const MsObjectQueue*);
void *ms_object_queue_get(MsObjectQueue*,size_t);
const void *ms_object_queue_get_const(const MsObjectQueue*,size_t);
/* Copy-construct result in uninitialized out, matching source peek's value. */
bool ms_object_queue_peek(const MsObjectQueue*,void *out);
bool ms_object_queue_pop(MsObjectQueue*);
bool ms_object_queue_insert(MsObjectQueue*,const void*);
#endif
