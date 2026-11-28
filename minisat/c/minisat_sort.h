/* C translation of mtl/Sort.h's actual selection/partition algorithms. */
#ifndef MINISAT_C_SORT_H
#define MINISAT_C_SORT_H
#include "minisat_object.h"
typedef bool (*MsObjectLess)(const void*, const void*, const void*);
/* Callbacks represent the actual source comparator, including by-value
 * argument lifecycle if applicable. Input objects are initialized and borrowed.
 * Failure leaves destructible objects in unspecified order; bounds-invalid
 * comparators and allocation/lifecycle errors return false. */
bool ms_selection_sort(void*, size_t count, const MsObjectOps*, MsObjectLess, const void*);
bool ms_sort(void*, size_t count, const MsObjectOps*, MsObjectLess, const void*);
bool ms_objects_sort(MsObjectVec*, MsObjectLess, const void*);
bool ms_objects_selection_sort(MsObjectVec*, MsObjectLess, const void*);
bool ms_sort_int(int*, size_t count);
#endif
