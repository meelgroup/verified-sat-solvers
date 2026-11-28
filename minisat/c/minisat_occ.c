#include "minisat_occ.h"
#include <limits.h>
bool ms_occ_create(MsOccLists *lists,const MsObjectOps *elements,MsOccDeleted deleted,const void *context)
{
    lists->elements=*elements;lists->deleted=deleted;lists->context=context;lists->failed=false;
    ms_vec_init(&lists->dirty);ms_vec_init(&lists->dirties);
    MsObjectOps nested=ms_objects_nested_ops(&lists->elements);
    bool ok=ms_objects_init(&lists->lists,&nested)&&ms_object_ops_valid(elements)&&deleted!=NULL;
    lists->failed=!ok;return ok;
}
bool ms_occ_init(MsOccLists *lists,int index)
{
    if(lists->failed||index<0||index==INT_MAX)return false;
    bool ok=ms_objects_grow(&lists->lists,(size_t)index+1)&&ms_vec_grow_to(&lists->dirty,(size_t)index+1,0);
    if(!ok)lists->failed=true;return ok;
}
MsObjectVec *ms_occ_get(MsOccLists *lists,int index)
{
    return !lists->failed&&index>=0?ms_objects_get(&lists->lists,(size_t)index):NULL;
}
MsObjectVec *ms_occ_lookup(MsOccLists *lists,int index)
{
    if(lists->failed||index<0||(size_t)index>=lists->dirty.size)return NULL;
    if(lists->dirty.data[index]&&!ms_occ_clean(lists,index))return NULL;
    return ms_occ_get(lists,index);
}
bool ms_occ_smudge(MsOccLists *lists,int index)
{
    if(!ms_occ_get(lists,index)||(size_t)index>=lists->dirty.size)return false;
    if(!lists->dirty.data[index]) {
        lists->dirty.data[index]=1;
        if(!ms_vec_push(&lists->dirties,index)){lists->failed=true;return false;}
    }
    return true;
}
bool ms_occ_clean(MsOccLists *lists,int index)
{
    MsObjectVec *vec=ms_occ_get(lists,index);
    if(!vec||(size_t)index>=lists->dirty.size)return false;
    size_t kept=0,old=ms_objects_size(vec);
    for(size_t i=0;i<old;++i) {
        bool deleted;
        if(!lists->deleted(lists->context,ms_objects_get(vec,i),&deleted)) {lists->failed=true;return false;}
        if(!deleted) {
            if(!ms_object_assign(&vec->ops,ms_objects_get(vec,kept),ms_objects_get(vec,i))) {lists->failed=true;return false;}
            ++kept;
        }
    }
    if(!ms_objects_shrink(vec,old-kept)){lists->failed=true;return false;}
    lists->dirty.data[index]=0;return true;
}
bool ms_occ_clean_all(MsOccLists *lists)
{
    if(lists->failed)return false;
    for(size_t i=0;i<lists->dirties.size;++i) {
        int index=lists->dirties.data[i];
        if(index<0||(size_t)index>=lists->dirty.size){lists->failed=true;return false;}
        if(lists->dirty.data[index]&&!ms_occ_clean(lists,index))return false;
    }
    lists->dirties.size=0;return true;
}
void ms_occ_clear(MsOccLists *lists,bool deallocate)
{
    ms_objects_clear(&lists->lists,deallocate);ms_vec_clear(&lists->dirty,deallocate);ms_vec_clear(&lists->dirties,deallocate);
    lists->failed=false;
}
void ms_occ_release(MsOccLists *lists)
{
    ms_vec_clear(&lists->dirties,true);ms_vec_clear(&lists->dirty,true);ms_objects_clear(&lists->lists,true);lists->failed=false;
}
