/* Source inline/private arithmetic and construction adapters. */
#ifndef MINISAT_C_SOURCE_HELPERS_H
#define MINISAT_C_SOURCE_HELPERS_H
#include "minisat_object.h"
#include "minisat_heap.h"
#include "minisat_sort.h"
#include "minisat_types.h"
#include <limits.h>
#include <stdint.h>
/* Source private copying is forbidden. This is an error result, never a
 * successful shallow owner copy; the target object is not constructed. */
static inline bool ms_private_copy_forbidden(void) { return false; }
static inline bool ms_vec_imax(int x,int y,int *out)
{
    int64_t difference=(int64_t)y-(int64_t)x;
    if(difference<INT_MIN||difference>INT_MAX)return false;
    *out=x>y?x:y;return true;
}
static inline bool ms_vec_next_capacity(int *capacity)
{
    if(*capacity<0)return false;
    int add=((*capacity>>1)+2)&~1;
    if(add>INT_MAX-*capacity)return false;*capacity+=add;return true;
}
static inline bool ms_objects_create(MsObjectVec *vec,const MsObjectOps *ops,size_t size,const void *pad)
{
    if(!ms_objects_init(vec,ops))return false;
    return pad?ms_objects_grow_pad(vec,size,pad):ms_objects_grow(vec,size);
}
static inline void *ms_objects_data(MsObjectVec *vec) { return vec->storage.data; }
static inline bool ms_heap_left(int i,int *out)
{
    if(i<0||i>(INT_MAX-1)/2)return false;*out=i*2+1;return true;
}
static inline bool ms_heap_right(int i,int *out)
{
    if(i<0||i>INT_MAX/2-1)return false;*out=(i+1)*2;return true;
}
static inline bool ms_heap_parent(int i,int *out)
{
    if(i<0)return false;*out=i?(i-1)/2:-1;return true;
}
static inline size_t ms_heap_size(const MsHeap *heap) { return heap->heap.size; }
static inline bool ms_heap_empty(const MsHeap *heap) { return heap->heap.size==0; }
static inline bool ms_less_apply(MsObjectLess less,const void *context,const void *a,const void *b)
{
    return less(context,a,b);
}
#endif
