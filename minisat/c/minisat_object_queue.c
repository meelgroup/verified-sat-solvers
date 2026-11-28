#include "minisat_object_queue.h"
#include <limits.h>
#include <stdlib.h>
bool ms_object_queue_init(MsObjectQueue *queue,const MsObjectOps *ops)
{
    queue->first=queue->end=0;queue->failed=false;
    bool ok=ms_objects_init(&queue->buffer,ops)&&ms_objects_grow(&queue->buffer,1);queue->failed=!ok;return ok;
}
void ms_object_queue_release(MsObjectQueue *queue)
{
    ms_objects_clear(&queue->buffer,true);queue->first=queue->end=0;queue->failed=false;
}
bool ms_object_queue_clear(MsObjectQueue *queue,bool deallocate)
{
    ms_objects_clear(&queue->buffer,deallocate);
    if(!ms_objects_grow(&queue->buffer,1)){queue->failed=true;return false;}
    queue->first=queue->end=0;queue->failed=false;return true;
}
size_t ms_object_queue_size(const MsObjectQueue *queue)
{
    return queue->end>=queue->first?queue->end-queue->first:queue->end+queue->buffer.storage.size-queue->first;
}
static size_t queue_slot(const MsObjectQueue *queue,size_t index)
{
    size_t tail=queue->buffer.storage.size-queue->first;
    return index<tail?queue->first+index:index-tail;
}
void *ms_object_queue_get(MsObjectQueue *queue,size_t index)
{
    return !queue->failed&&index<ms_object_queue_size(queue)?ms_objects_get(&queue->buffer,queue_slot(queue,index)):NULL;
}
const void *ms_object_queue_get_const(const MsObjectQueue *queue,size_t index)
{
    return !queue->failed&&index<ms_object_queue_size(queue)?ms_objects_get_const(&queue->buffer,queue_slot(queue,index)):NULL;
}
bool ms_object_queue_peek(const MsObjectQueue *queue,void *out)
{
    const void *entry=ms_object_queue_get_const(queue,0);
    return entry&&ms_object_clone(&queue->buffer.ops,out,entry);
}
bool ms_object_queue_pop(MsObjectQueue *queue)
{
    if(queue->failed||queue->first==queue->end)return false;
    ++queue->first;if(queue->first==queue->buffer.storage.size)queue->first=0;return true;
}
static bool queue_insert(MsObjectQueue *queue,const void *value)
{
    if(queue->failed)return false;
    if(!ms_object_assign(&queue->buffer.ops,ms_objects_get(&queue->buffer,queue->end),value)){queue->failed=true;return false;}
    ++queue->end;if(queue->end==queue->buffer.storage.size)queue->end=0;
    if(queue->first!=queue->end)return true;
    size_t old=queue->buffer.storage.size;
    if(old>((size_t)INT_MAX-1)/3){queue->failed=true;return false;}
    MsObjectVec temporary;
    if(!ms_objects_init(&temporary,&queue->buffer.ops)||!ms_objects_grow(&temporary,(old*3+1)/2)) {
        ms_objects_clear(&temporary,true);queue->failed=true;return false;
    }
    size_t target=0;
    for(size_t j=queue->first;j<old;++j)
        if(!ms_object_assign(&temporary.ops,ms_objects_get(&temporary,target++),ms_objects_get(&queue->buffer,j))) {
            ms_objects_clear(&temporary,true);queue->failed=true;return false;
        }
    for(size_t j=0;j<queue->end;++j)
        if(!ms_object_assign(&temporary.ops,ms_objects_get(&temporary,target++),ms_objects_get(&queue->buffer,j))) {
            ms_objects_clear(&temporary,true);queue->failed=true;return false;
        }
    queue->first=0;queue->end=old;
    if(!ms_objects_move(&temporary,&queue->buffer)){ms_objects_clear(&temporary,true);queue->failed=true;return false;}
    ms_objects_clear(&temporary,true);return true;
}

bool ms_object_queue_insert(MsObjectQueue *queue,const void *value)
{
    if(queue->failed)return false;
    /* Source insert takes T by value, so preserve copy construction and
     * parameter destruction even when growth occurs inside the call. */
    void *argument=malloc(queue->buffer.ops.size);
    if(!argument)return false;
    if(!ms_object_clone(&queue->buffer.ops,argument,value)){free(argument);return false;}
    bool ok=queue_insert(queue,argument);
    ms_object_destroy(&queue->buffer.ops,argument);free(argument);return ok;
}
