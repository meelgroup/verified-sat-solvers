#include "minisat_map.h"
#include <limits.h>
#include <stdlib.h>
#include <string.h>

static const size_t map_primes[] = {
    31, 73, 151, 313, 643, 1291, 2593, 5233, 10501, 21013, 42073, 84181,
    168451, 337219, 674701, 1349473, 2699299, 5398891, 10798093, 21596719,
    43193641, 86387383, 172775299, 345550609, 691101253
};

/* SPEC: Round up without overflowing; align is a positive object alignment. */
static bool map_align(size_t size, size_t align, size_t *out)
{
    size_t remainder = size % align;
    size_t extra = remainder == 0 ? 0 : align - remainder;
    if (size > SIZE_MAX - extra) return false;
    *out = size + extra;
    return true;
}

bool ms_map_init(MsMap *map, size_t key_size, size_t value_size,
                 MsMapHash hash, const void *hash_context,
                 MsMapEqual equal, const void *equal_context)
{
    MsMap empty = {0};
    *map = empty;
    size_t offset, stride;
    if (key_size == 0 || value_size == 0 || hash == NULL || equal == NULL ||
        !map_align(key_size, _Alignof(max_align_t), &offset) ||
        value_size > SIZE_MAX - offset ||
        !map_align(offset + value_size, _Alignof(max_align_t), &stride)) return false;
    map->key_size = key_size;
    map->value_size = value_size;
    map->value_offset = offset;
    map->entry_size = stride;
    map->hash = hash;
    map->equal = equal;
    map->hash_context = hash_context;
    map->equal_context = equal_context;
    map->key_ops = ms_object_pod(key_size);
    map->value_ops = ms_object_pod(value_size);
    return true;
}

bool ms_map_init_objects(MsMap *map, const MsObjectOps *key, const MsObjectOps *value,
                         MsMapHash hash, const void *hash_context, MsMapEqual equal, const void *equal_context)
{
    if (!ms_object_ops_valid(key) || !ms_object_ops_valid(value)) { MsMap empty = {0}; *map = empty; return false; }
    if (!ms_map_init(map,key->size,value->size,hash,hash_context,equal,equal_context)) return false;
    map->key_ops = *key; map->value_ops = *value; return true;
}

static unsigned char *map_entry(const MsMap *map, size_t bucket, size_t entry)
{
    return (unsigned char *)map->table[bucket].entries.data + entry * map->entry_size;
}

/* SPEC: Internal insertion into a nonempty table, with counts updated only
 * after a successful reserve. Padding is neither evaluated nor copied. */
static bool map_append(MsMap *map, const void *key, const void *value)
{
    size_t bucket = map->hash(map->hash_context, key) % map->bucket_count;
    MsBuffer *entries = &map->table[bucket].entries;
    if (!ms_buffer_reserve(entries, entries->size + 1)) return false;
    unsigned char *entry = map_entry(map, bucket, entries->size);
    if (!ms_object_init(&map->key_ops,entry)) return false;
    if (!ms_object_init(&map->value_ops,entry+map->value_offset)) {
        ms_object_destroy(&map->key_ops,entry); return false;
    }
    if (!ms_object_assign(&map->key_ops,entry,key) ||
        !ms_object_assign(&map->value_ops,entry+map->value_offset,value)) {
        ms_object_destroy(&map->value_ops,entry+map->value_offset);
        ms_object_destroy(&map->key_ops,entry); return false;
    }
    ++entries->size;
    return true;
}

static size_t map_find(const MsMap *map, const void *key, size_t *bucket)
{
    if (map->failed || map->size == 0) return SIZE_MAX;
    *bucket = map->hash(map->hash_context, key) % map->bucket_count;
    size_t found = SIZE_MAX;
    for (size_t i = 0; i < map->table[*bucket].entries.size; ++i)
        if (map->equal(map->equal_context, map_entry(map, *bucket, i), key)) found = i;
    return found;
}

bool ms_map_insert(MsMap *map, const void *key, const void *value)
{
    if (map->failed || map->entry_size == 0 || map->size >= (size_t)INT_MAX || ms_map_has(map, key)) return false;
    bool nontrivial = !map->key_ops.trivial || !map->value_ops.trivial;
    if (map->size + 1 <= map->bucket_count) {
        bool ok = map_append(map,key,value);
        if (ok) ++map->size;
        if (!ok && nontrivial) map->failed = true;
        return ok;
    }
    size_t capacity = map_primes[0];
    for (size_t i = 1; capacity <= map->bucket_count && i < sizeof(map_primes)/sizeof(map_primes[0]); ++i)
        capacity = map_primes[i];
    if (capacity > SIZE_MAX / sizeof(MsMapBucket)) return false;
    /* Stage rehash and new entry together: failed insertion keeps old buckets,
     * counts and borrowed views valid, even if an intermediate reserve fails. */
    MsMap staged = *map;
    staged.table = calloc(capacity, sizeof(MsMapBucket));
    staged.bucket_count = capacity;
    staged.size = map->size;
    if (staged.table == NULL) return false;
    for (size_t i = 0; i < capacity; ++i)
        (void)ms_buffer_init(&staged.table[i].entries, map->entry_size);
    for (size_t i = 0; i < map->bucket_count; ++i)
        for (size_t j = 0; j < map->table[i].entries.size; ++j) {
            const unsigned char *entry = map_entry(map, i, j);
            if (!map_append(&staged, entry, entry + map->value_offset)) {
                ms_map_clear(&staged);
                return false;
            }
        }
    if (!nontrivial) {
        if (!map_append(&staged,key,value)) { ms_map_clear(&staged);return false; }
        ++staged.size;
    }
    ms_map_clear(map);
    map->table = staged.table;
    map->bucket_count = staged.bucket_count;
    map->size = staged.size;
    if (nontrivial) {
        if (!map_append(map,key,value)) { map->failed = true;return false; }
        ++map->size;
    }
    return true;
}

void *ms_map_get(MsMap *map, const void *key)
{
    size_t bucket = 0;
    size_t entry = map_find(map, key, &bucket);
    return entry == SIZE_MAX ? NULL : map_entry(map, bucket, entry) + map->value_offset;
}

const void *ms_map_get_const(const MsMap *map, const void *key)
{
    size_t bucket = 0;
    size_t entry = map_find(map, key, &bucket);
    return entry == SIZE_MAX ? NULL : map_entry(map, bucket, entry) + map->value_offset;
}

bool ms_map_peek_checked(const MsMap *map, const void *key, void *out, bool *found)
{
    if (map->failed) return false;
    const void *value = ms_map_get_const(map,key);
    if (value && !ms_object_assign(&map->value_ops,out,value)) return false;
    *found = value != NULL; return true;
}
bool ms_map_peek(const MsMap *map, const void *key, void *out)
{
    bool found = false;
    return ms_map_peek_checked(map,key,out,&found) && found;
}

bool ms_map_has(const MsMap *map, const void *key)
{
    size_t bucket = 0;
    return map_find(map, key, &bucket) != SIZE_MAX;
}

bool ms_map_remove(MsMap *map, const void *key)
{
    size_t bucket = 0;
    size_t entry = map_find(map, key, &bucket);
    if (entry == SIZE_MAX) return false;
    MsBuffer *entries = &map->table[bucket].entries;
    unsigned char *target = map_entry(map,bucket,entry);
    unsigned char *last = map_entry(map,bucket,entries->size-1);
    if (!ms_object_assign(&map->key_ops,target,last) ||
        !ms_object_assign(&map->value_ops,target+map->value_offset,last+map->value_offset)) {
        map->failed = true; return false;
    }
    ms_object_destroy(&map->value_ops,last+map->value_offset);
    ms_object_destroy(&map->key_ops,last);
    --entries->size;
    --map->size;
    return true;
}

void ms_map_clear(MsMap *map)
{
    /* delete[] table destroys source bucket vectors in reverse array order. */
    for (size_t i = map->bucket_count; i-- > 0;) {
        for (size_t j = 0; j < map->table[i].entries.size; ++j) {
            unsigned char *entry = map_entry(map,i,j);
            ms_object_destroy(&map->value_ops,entry+map->value_offset);
            ms_object_destroy(&map->key_ops,entry);
        }
        ms_buffer_clear(&map->table[i].entries,true);
    }
    free(map->table);
    map->table = NULL;
    map->bucket_count = map->size = 0;
    map->failed = false;
}

bool ms_map_move(MsMap *source, MsMap *destination)
{
    if (source == destination) return !source->failed;
    if (source->failed || destination->failed ||
        source->key_ops.trivial != destination->key_ops.trivial || source->value_ops.trivial != destination->value_ops.trivial) return false;
    if (source->key_size != destination->key_size || source->value_size != destination->value_size ||
        source->entry_size != destination->entry_size || source->value_offset != destination->value_offset) return false;
    ms_map_clear(destination);
    destination->table = source->table;
    destination->bucket_count = source->bucket_count;
    destination->size = source->size;
    source->table = NULL;
    source->bucket_count = source->size = 0;
    return true;
}

size_t ms_map_size(const MsMap *map) { return map->size; }
size_t ms_map_bucket_count(const MsMap *map) { return map->bucket_count; }
size_t ms_map_bucket_size(const MsMap *map, size_t bucket)
{
    return bucket < map->bucket_count ? map->table[bucket].entries.size : 0;
}
bool ms_map_bucket_entry(const MsMap *map, size_t bucket, size_t entry, const void **key, const void **value)
{
    if (map->failed || bucket >= map->bucket_count || entry >= map->table[bucket].entries.size) return false;
    const unsigned char *data = map_entry(map, bucket, entry);
    *key = data;
    *value = data + map->value_offset;
    return true;
}

uint32_t ms_hash_u32(uint32_t key) { return key; }
uint32_t ms_hash_u64(uint64_t key) { return (uint32_t)key; }
uint32_t ms_hash_i32(int32_t key) { return (uint32_t)key; }
uint32_t ms_hash_i64(int64_t key) { return (uint32_t)key; }
static uint32_t cmap_hash(const void *context, const void *key)
{
    (void)context;
    return *(const uint32_t *)key;
}
static bool cmap_equal(const void *context, const void *left, const void *right)
{
    (void)context;
    return *(const uint32_t *)left == *(const uint32_t *)right;
}
bool ms_cmap_init(MsCMap *map, size_t value_size)
{
    return ms_map_init(map, sizeof(uint32_t), value_size, cmap_hash, NULL, cmap_equal, NULL);
}
bool ms_cmap_init_objects(MsCMap *map, const MsObjectOps *value)
{
    MsObjectOps key = ms_object_pod(sizeof(uint32_t));
    return ms_map_init_objects(map,&key,value,cmap_hash,NULL,cmap_equal,NULL);
}
bool ms_cmap_insert(MsCMap *map, uint32_t key, const void *value) { return ms_map_insert(map, &key, value); }
bool ms_cmap_grow_to(MsCMap *map, uint32_t key, const void *value) { return ms_cmap_insert(map, key, value); }
bool ms_cmap_remove(MsCMap *map, uint32_t key) { return ms_map_remove(map, &key); }
bool ms_cmap_has(const MsCMap *map, uint32_t key, void *out) { return ms_map_peek(map, &key, out); }
bool ms_cmap_has_checked(const MsCMap *map, uint32_t key, void *out, bool *found)
{
    return ms_map_peek_checked(map,&key,out,found);
}
void *ms_cmap_get(MsCMap *map, uint32_t key) { return ms_map_get(map, &key); }
const void *ms_cmap_get_const(const MsCMap *map, uint32_t key) { return ms_map_get_const(map, &key); }
void ms_cmap_clear(MsCMap *map) { ms_map_clear(map); }
bool ms_cmap_move(MsCMap *source, MsCMap *destination) { return ms_map_move(source, destination); }
size_t ms_cmap_size(const MsCMap *map) { return ms_map_size(map); }
size_t ms_cmap_bucket_count(const MsCMap *map) { return ms_map_bucket_count(map); }
bool ms_cmap_debug(const MsCMap *map)
{
    return printf(" --- size = %d, bucket_count = %d\n", (int)map->size, (int)map->bucket_count) >= 0;
}

bool ms_map_move_source(MsMap *source,MsMap *destination)
{
    if(source==destination){ms_map_clear(source);return true;}
    return ms_map_move(source,destination);
}
bool ms_cmap_move_source(MsCMap *source,MsCMap *destination)
{
    return ms_map_move_source(source,destination);
}

uint32_t ms_hash_apply(MsMapHash hash,const void *context,const void *object) { return hash(context,object); }
bool ms_equal_apply(MsMapEqual equal,const void *context,const void *a,const void *b) { return equal(context,a,b); }

bool ms_map_rehash(MsMap *map)
{
    if(map->failed||!map->entry_size)return false;
    size_t capacity=map_primes[0];
    for(size_t i=1;capacity<=map->bucket_count&&i<sizeof(map_primes)/sizeof(map_primes[0]);++i)capacity=map_primes[i];
    if(capacity>SIZE_MAX/sizeof(MsMapBucket))return false;
    MsMap staged=*map;staged.table=calloc(capacity,sizeof(MsMapBucket));staged.bucket_count=capacity;
    if(!staged.table)return false;
    for(size_t i=0;i<capacity;++i)(void)ms_buffer_init(&staged.table[i].entries,map->entry_size);
    for(size_t i=0;i<map->bucket_count;++i)for(size_t j=0;j<map->table[i].entries.size;++j) {
        const unsigned char *entry=map_entry(map,i,j);
        if(!map_append(&staged,entry,entry+map->value_offset)){ms_map_clear(&staged);return false;}
    }
    ms_map_clear(map);map->table=staged.table;map->bucket_count=staged.bucket_count;map->size=staged.size;return true;
}
bool ms_map_index(const MsMap *map,const void *key,size_t *out)
{
    if(map->failed||!map->bucket_count)return false;*out=map->hash(map->hash_context,key)%map->bucket_count;return true;
}
bool ms_map_check_capacity(const MsMap *map,int new_size)
{
    return new_size>0&&(size_t)new_size>map->bucket_count;
}
const MsMapBucket *ms_map_bucket(const MsMap *map,size_t index)
{
    return !map->failed&&index<map->bucket_count?&map->table[index]:NULL;
}
