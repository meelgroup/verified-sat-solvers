#include "minisat_sort.h"
#include <limits.h>
#include <stdint.h>
#include <stdlib.h>

static void *sort_at(void *array, size_t index, size_t size) { return (unsigned char*)array + index*size; }
static bool selection(void *array, size_t count, const MsObjectOps *ops, MsObjectLess less, const void *context)
{
    void *temporary = malloc(ops->size);
    if (!temporary) return false;
    if (!ms_object_init(ops, temporary)) { free(temporary); return false; }
    bool ok = true;
    for (size_t i = 0; ok && i+1 < count; ++i) {
        size_t best = i;
        for (size_t j = i+1; j < count; ++j)
            if (less(context, sort_at(array,j,ops->size), sort_at(array,best,ops->size))) best = j;
        ok = ms_object_assign(ops, temporary, sort_at(array,i,ops->size)) &&
             ms_object_assign(ops, sort_at(array,i,ops->size), sort_at(array,best,ops->size)) &&
             ms_object_assign(ops, sort_at(array,best,ops->size), temporary);
    }
    ms_object_destroy(ops, temporary); free(temporary); return ok;
}
static bool partition_sort(void *array, size_t count, const MsObjectOps *ops, MsObjectLess less, const void *context)
{
    if (count <= 15) return selection(array,count,ops,less,context);
    void *pivot = malloc(ops->size), *temporary = malloc(ops->size);
    if (!pivot || !temporary) { free(pivot); free(temporary); return false; }
    if (!ms_object_clone(ops,pivot,sort_at(array,count/2,ops->size))) { free(pivot); free(temporary); return false; }
    if (!ms_object_init(ops,temporary)) { ms_object_destroy(ops,pivot); free(pivot); free(temporary); return false; }
    size_t i = 0, j = count;
    bool ok = true, first = true;
    for (;;) {
        if (!first) ++i;
        first = false;
        while (i < count && less(context,sort_at(array,i,ops->size),pivot)) ++i;
        do {
            if (!j) { ok = false; break; }
            --j;
        } while (less(context,pivot,sort_at(array,j,ops->size)));
        if (!ok || i >= count) { ok = false; break; }
        if (i >= j) break;
        if (!(ms_object_assign(ops,temporary,sort_at(array,i,ops->size)) &&
              ms_object_assign(ops,sort_at(array,i,ops->size),sort_at(array,j,ops->size)) &&
              ms_object_assign(ops,sort_at(array,j,ops->size),temporary))) { ok = false; break; }
    }
    /* Source locals survive both recursive calls, then tmp is destroyed before
     * pivot. Preserve that lifecycle ordering for nontrivial element types. */
    if (ok && (i == 0 || i >= count)) ok = false;
    if (ok) ok = partition_sort(array,i,ops,less,context) &&
                 partition_sort(sort_at(array,i,ops->size),count-i,ops,less,context);
    ms_object_destroy(ops,temporary); ms_object_destroy(ops,pivot);
    free(temporary); free(pivot); return ok;
}
static bool sort_valid(size_t count, const MsObjectOps *ops, MsObjectLess less)
{
    return ms_object_ops_valid(ops) && less && count <= (size_t)INT_MAX && count <= SIZE_MAX/ops->size;
}
bool ms_selection_sort(void *array, size_t count, const MsObjectOps *ops, MsObjectLess less, const void *context)
{
    return sort_valid(count,ops,less) && selection(array,count,ops,less,context);
}
bool ms_sort(void *array, size_t count, const MsObjectOps *ops, MsObjectLess less, const void *context)
{
    return sort_valid(count,ops,less) && partition_sort(array,count,ops,less,context);
}
bool ms_objects_sort(MsObjectVec *vec, MsObjectLess less, const void *context)
{
    return ms_sort(vec->storage.data,vec->storage.size,&vec->ops,less,context);
}
bool ms_objects_selection_sort(MsObjectVec *vec, MsObjectLess less, const void *context)
{
    return ms_selection_sort(vec->storage.data,vec->storage.size,&vec->ops,less,context);
}
static bool int_less(const void *context, const void *a, const void *b)
{
    (void)context; return *(const int*)a < *(const int*)b;
}
bool ms_sort_int(int *array, size_t count)
{
    MsObjectOps ops = ms_object_pod(sizeof(int)); return ms_sort(array,count,&ops,int_less,NULL);
}
