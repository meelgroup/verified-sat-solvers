#include "minisat_object.h"
#include <string.h>

MsObjectOps ms_object_pod(size_t size)
{
    MsObjectOps ops = {0}; ops.size = size; ops.trivial = true; return ops;
}
bool ms_object_ops_valid(const MsObjectOps *ops)
{
    return ops->size != 0 && (ops->trivial || (ops->init && ops->clone && ops->assign && ops->destroy));
}
bool ms_object_init(const MsObjectOps *ops, void *out)
{
    if (ops->init) return ops->init(ops->context, out);
    if (!ops->trivial) return false;
    memset(out, 0, ops->size); return true;
}
bool ms_object_clone(const MsObjectOps *ops, void *out, const void *from)
{
    if (ops->clone) return ops->clone(ops->context, out, from);
    if (!ops->trivial) return false;
    if (out != from) memcpy(out, from, ops->size);
    return true;
}
bool ms_object_assign(const MsObjectOps *ops, void *out, const void *from)
{
    if (ops->assign) return ops->assign(ops->context, out, from);
    if (!ops->trivial) return false;
    if (out != from) memcpy(out, from, ops->size);
    return true;
}
bool ms_object_copy(const MsObjectOps *ops, void *out, const void *from)
{
    return ops->copy ? ops->copy(ops->context, out, from) : ms_object_assign(ops, out, from);
}
void ms_object_destroy(const MsObjectOps *ops, void *object)
{
    if (ops->destroy) ops->destroy(ops->context, object);
}
bool ms_objects_init(MsObjectVec *vec, const MsObjectOps *ops)
{
    vec->ops = *ops;
    return ms_buffer_init(&vec->storage, ops->size) && ms_object_ops_valid(ops);
}
bool ms_objects_reserve(MsObjectVec *vec, size_t size) { return ms_buffer_reserve(&vec->storage, size); }
size_t ms_objects_size(const MsObjectVec *vec) { return vec->storage.size; }
size_t ms_objects_capacity(const MsObjectVec *vec) { return vec->storage.capacity; }
void *ms_objects_get(MsObjectVec *vec, size_t index)
{
    return index < vec->storage.size ? (unsigned char*)vec->storage.data + index * vec->ops.size : NULL;
}
const void *ms_objects_get_const(const MsObjectVec *vec, size_t index)
{
    return index < vec->storage.size ? (const unsigned char*)vec->storage.data + index * vec->ops.size : NULL;
}
void *ms_objects_last(MsObjectVec *vec)
{
    return vec->storage.size ? ms_objects_get(vec, vec->storage.size-1) : NULL;
}
const void *ms_objects_last_const(const MsObjectVec *vec)
{
    return vec->storage.size ? ms_objects_get_const(vec, vec->storage.size-1) : NULL;
}
bool ms_objects_push(MsObjectVec *vec)
{
    if (!ms_buffer_reserve(&vec->storage, vec->storage.size+1)) return false;
    void *slot = (unsigned char*)vec->storage.data + vec->storage.size * vec->ops.size;
    if (!ms_object_init(&vec->ops, slot)) return false;
    ++vec->storage.size; return true;
}
bool ms_objects_push_copy(MsObjectVec *vec, const void *value)
{
    if (vec->ops.trivial) {
        if (!ms_objects_reserve(vec,vec->storage.size+1)) return false;
        void *slot=(unsigned char*)vec->storage.data+vec->storage.size*vec->ops.size;
        if (!ms_object_assign(&vec->ops,slot,value)) return false;
        ++vec->storage.size;return true;
    }
    if (!ms_objects_push(vec)) return false;
    if (ms_object_assign(&vec->ops, ms_objects_last(vec), value)) return true;
    (void)ms_objects_pop(vec); return false;
}
bool ms_objects_push_unchecked(MsObjectVec *vec, const void *value)
{
    if (!vec->ops.trivial || vec->storage.size == vec->storage.capacity) return false;
    void *slot = (unsigned char*)vec->storage.data + vec->storage.size * vec->ops.size;
    if (!ms_object_assign(&vec->ops, slot, value)) return false;
    ++vec->storage.size; return true;
}
bool ms_objects_pop(MsObjectVec *vec)
{
    if (!vec->storage.size) return false;
    ms_object_destroy(&vec->ops, ms_objects_last(vec)); --vec->storage.size; return true;
}
bool ms_objects_shrink(MsObjectVec *vec, size_t count)
{
    if (count > vec->storage.size) return false;
    while (count--) (void)ms_objects_pop(vec);
    return true;
}
bool ms_objects_shrink_raw(MsObjectVec *vec, size_t count)
{
    if (count > vec->storage.size) return false;
    vec->storage.size -= count; return true;
}
bool ms_objects_grow(MsObjectVec *vec, size_t size)
{
    if (size <= vec->storage.size) return true;
    if (!ms_objects_reserve(vec, size)) return false;
    size_t old = vec->storage.size;
    while (vec->storage.size < size)
        if (!ms_objects_push(vec)) { (void)ms_objects_shrink(vec, vec->storage.size-old); return false; }
    return true;
}
bool ms_objects_grow_pad(MsObjectVec *vec, size_t size, const void *pad)
{
    if (size <= vec->storage.size) return true;
    if (!ms_objects_reserve(vec, size)) return false;
    size_t old = vec->storage.size;
    while (vec->storage.size < size)
        if (!ms_objects_push_copy(vec, pad)) { (void)ms_objects_shrink(vec, vec->storage.size-old); return false; }
    return true;
}
void ms_objects_clear(MsObjectVec *vec, bool deallocate)
{
    for (size_t i = 0; i < vec->storage.size; ++i) ms_object_destroy(&vec->ops, ms_objects_get(vec, i));
    ms_buffer_clear(&vec->storage, deallocate);
}
bool ms_objects_move(MsObjectVec *source, MsObjectVec *destination)
{
    if (source == destination) { ms_objects_clear(source, true); return true; }
    if (source->ops.size != destination->ops.size) return false;
    ms_objects_clear(destination, true);
    destination->storage = source->storage;
    (void)ms_buffer_init(&source->storage, source->ops.size);
    return true;
}
static bool objects_copy(const MsObjectVec *source, MsObjectVec *destination, bool append, bool recursive)
{
    if (source->ops.size != destination->ops.size) return false;
    if (source == destination) {
        if (append) return false;
        ms_objects_clear(destination, false); return true;
    }
    /* Match source clear/default-push/copy order, including element lifecycle
     * effects. Errors leave a releasable partial prefix, not a completed copy. */
    if (!append) ms_objects_clear(destination, false);
    for (size_t i = 0; i < source->storage.size; ++i) {
        if (!ms_objects_push(destination)) return false;
        void *out = ms_objects_last(destination);
        const void *from = ms_objects_get_const(source, i);
        bool ok = recursive ? ms_object_copy(&destination->ops, out, from) : ms_object_assign(&destination->ops, out, from);
        if (!ok) return false;
    }
    return true;
}
bool ms_objects_copy_to(const MsObjectVec *source, MsObjectVec *destination)
{
    /* vec::copyTo grows all default objects before assigning, unlike Alg::copy. */
    if (source == destination) { ms_objects_clear(destination, false); return true; }
    if (source->ops.size != destination->ops.size) return false;
    ms_objects_clear(destination, false);
    if (!ms_objects_grow(destination, source->storage.size)) return false;
    for (size_t i = 0; i < source->storage.size; ++i)
        if (!ms_object_assign(&destination->ops, ms_objects_get(destination, i), ms_objects_get_const(source, i))) return false;
    return true;
}
bool ms_objects_copy_recursive(const MsObjectVec *source, MsObjectVec *destination, bool append)
{
    return objects_copy(source, destination, append, true);
}
bool ms_objects_append(const MsObjectVec *source, MsObjectVec *destination)
{
    return objects_copy(source, destination, true, true);
}
static bool nested_init(const void *context, void *out)
{
    return ms_objects_init(out, context);
}
static bool nested_copy(const void *context, void *out, const void *from)
{
    (void)context; return ms_objects_copy_recursive(from, out, false);
}
static bool nested_clone(const void *context, void *out, const void *from)
{
    (void)context; (void)out; (void)from; return false; /* source private vec copy constructor */
}
static bool nested_assign(const void *context, void *out, const void *from)
{
    (void)context; (void)out; (void)from; return false; /* source private vec assignment */
}
static void nested_destroy(const void *context, void *object)
{
    (void)context; ms_objects_clear(object, true);
}
MsObjectOps ms_objects_nested_ops(const MsObjectOps *elements)
{
    MsObjectOps ops = {sizeof(MsObjectVec), false, elements, nested_init, nested_clone, nested_assign, nested_copy, nested_destroy};
    return ops;
}
bool ms_objects_find(const MsObjectVec *vec, const void *value, MsObjectEqual equal, const void *context, size_t *index)
{
    for (size_t i = 0; i < vec->storage.size; ++i)
        if (equal(context, ms_objects_get_const(vec, i), value)) { *index = i; return true; }
    return false;
}
bool ms_objects_remove(MsObjectVec *vec, const void *value, MsObjectEqual equal, const void *context)
{
    size_t index;
    if (!ms_objects_find(vec, value, equal, context, &index)) return false;
    for (size_t i = index; i+1 < vec->storage.size; ++i)
        if (!ms_object_assign(&vec->ops, ms_objects_get(vec, i), ms_objects_get(vec, i+1))) return false;
    return ms_objects_pop(vec);
}
