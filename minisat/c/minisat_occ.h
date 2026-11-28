/* Generic lifecycle-aware C translation of core/SolverTypes.h::OccLists. */
#ifndef MINISAT_C_OCC_H
#define MINISAT_C_OCC_H
#include "minisat_object.h"
#include "minisat_vec.h"
typedef bool (*MsOccDeleted)(const void*,const void*,bool*);
typedef struct MsOccLists {
    MsObjectOps elements;
    MsObjectVec lists;
    MsIntVec dirty,dirties;
    MsOccDeleted deleted;
    const void *context;
    bool failed;
} MsOccLists;
/* Address remains stable: nested schemas borrow the elements field. */
bool ms_occ_create(MsOccLists*,const MsObjectOps*,MsOccDeleted,const void*);
bool ms_occ_init(MsOccLists*,int index);
MsObjectVec *ms_occ_get(MsOccLists*,int index);
MsObjectVec *ms_occ_lookup(MsOccLists*,int index);
bool ms_occ_smudge(MsOccLists*,int index);
bool ms_occ_clean(MsOccLists*,int index);
bool ms_occ_clean_all(MsOccLists*);
void ms_occ_clear(MsOccLists*,bool deallocate);
void ms_occ_release(MsOccLists*);
#endif
