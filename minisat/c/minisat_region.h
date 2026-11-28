/* Raw-unit C translation of mtl/Alloc.h::RegionAllocator<T>.
 * This supplements the solver's logical-clause arena representation. */
#ifndef MINISAT_C_REGION_H
#define MINISAT_C_REGION_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
typedef struct MsRegion {
    void *memory;
    uint32_t size, capacity, wasted;
    size_t unit_size;
} MsRegion;
/* Raw relocatable POD units, alignment no greater than malloc alignment.
 * Newly allocated units are uninitialized until written by the caller. */
bool ms_region_init(MsRegion*, size_t unit_size, uint32_t start_capacity);
bool ms_region_reserve(MsRegion*, uint32_t capacity);
bool ms_region_alloc(MsRegion*, int count, uint32_t *reference);
bool ms_region_free(MsRegion*, int count);
void *ms_region_get(MsRegion*, uint32_t reference);
const void *ms_region_get_const(const MsRegion*, uint32_t reference);
void *ms_region_lea(MsRegion*, uint32_t reference);
const void *ms_region_lea_const(const MsRegion*, uint32_t reference);
/* pointer is a properly aligned borrow from this same allocation. Preserve
 * source ael's strict exclusion of the final used unit, not a repaired bound. */
bool ms_region_ael(const MsRegion*, const void *pointer, uint32_t *reference);
void ms_region_release(MsRegion*);
bool ms_region_move(MsRegion*, MsRegion*);
uint32_t ms_region_size(const MsRegion*);
uint32_t ms_region_wasted(const MsRegion*);
#endif
