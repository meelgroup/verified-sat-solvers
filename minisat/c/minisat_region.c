#include "minisat_region.h"
#include <stdlib.h>

bool ms_region_init(MsRegion *region, size_t unit_size, uint32_t start_capacity)
{
    region->memory=NULL;region->size=region->capacity=region->wasted=0;region->unit_size=unit_size;
    return unit_size!=0 && ms_region_reserve(region,start_capacity);
}
bool ms_region_reserve(MsRegion *region,uint32_t minimum)
{
    if (!region->unit_size) return false;
    if (region->capacity>=minimum) return true;
    uint32_t capacity=region->capacity;
    while(capacity<minimum) {
        uint32_t delta=((capacity>>1)+(capacity>>3)+2u)&~UINT32_C(1);
        uint32_t next=capacity+delta;
        if(next<=capacity) return false;
        capacity=next;
    }
    if((size_t)capacity>SIZE_MAX/region->unit_size) return false;
    void *memory=realloc(region->memory,(size_t)capacity*region->unit_size);
    if(!memory) return false;
    region->memory=memory;region->capacity=capacity;return true;
}
bool ms_region_alloc(MsRegion *region,int count,uint32_t *reference)
{
    if(count<=0 || (uint32_t)count>UINT32_MAX-region->size) return false;
    uint32_t old=region->size,next=old+(uint32_t)count;
    if(!ms_region_reserve(region,next)) return false;
    region->size=next;*reference=old;return true;
}
bool ms_region_free(MsRegion *region,int count)
{
    if(count<0 || region->wasted>region->size || (uint32_t)count>region->size-region->wasted) return false;
    region->wasted+=(uint32_t)count;return true;
}
void *ms_region_get(MsRegion *region,uint32_t reference)
{
    return reference<region->size ? (unsigned char*)region->memory+(size_t)reference*region->unit_size : NULL;
}
const void *ms_region_get_const(const MsRegion *region,uint32_t reference)
{
    return reference<region->size ? (const unsigned char*)region->memory+(size_t)reference*region->unit_size : NULL;
}
void *ms_region_lea(MsRegion *region,uint32_t reference) { return ms_region_get(region,reference); }
const void *ms_region_lea_const(const MsRegion *region,uint32_t reference) { return ms_region_get_const(region,reference); }
bool ms_region_ael(const MsRegion *region,const void *pointer,uint32_t *reference)
{
    if(region->size<2 || !region->unit_size || !pointer ||
       (size_t)(region->size-1)>(size_t)PTRDIFF_MAX/region->unit_size) return false;
    /* Both pointers must belong to this same allocation; subtraction then
     * operates on the allocation's byte representation, with no forged pointer. */
    ptrdiff_t offset=(const unsigned char*)pointer-(const unsigned char*)region->memory;
    if(offset<0 || (size_t)offset%region->unit_size!=0 ||
       (size_t)offset>=(size_t)(region->size-1)*region->unit_size) return false;
    *reference=(uint32_t)((size_t)offset/region->unit_size);return true;
}
void ms_region_release(MsRegion *region)
{
    free(region->memory);region->memory=NULL;region->size=region->capacity=region->wasted=0;
}
bool ms_region_move(MsRegion *source,MsRegion *destination)
{
    if(source==destination) { ms_region_release(source);return true; }
    if(source->unit_size!=destination->unit_size) return false;
    ms_region_release(destination);*destination=*source;
    source->memory=NULL;source->size=source->capacity=source->wasted=0;return true;
}
uint32_t ms_region_size(const MsRegion *region) { return region->size; }
uint32_t ms_region_wasted(const MsRegion *region) { return region->wasted; }
