typedef unsigned long size_t;
typedef long ptrdiff_t;

typedef struct MsIntVec {
    int *data;
    size_t size;
    size_t capacity;
} MsIntVec;
void ms_vec_init(MsIntVec *v);
_Bool ms_vec_reserve(MsIntVec *v, size_t min_capacity);
_Bool ms_vec_push(MsIntVec *v, int x);
_Bool ms_vec_get(const MsIntVec *v, size_t index, int *out);
_Bool ms_vec_set(MsIntVec *v, size_t index, int x);
_Bool ms_vec_pop(MsIntVec *v, int *out);
_Bool ms_vec_shrink(MsIntVec *v, size_t count);
_Bool ms_vec_grow_to(MsIntVec *v, size_t size, int pad);
_Bool ms_vec_copy(const MsIntVec *src, MsIntVec *dst);
void ms_vec_clear(MsIntVec *v, _Bool deallocate);
void ms_vec_move(MsIntVec *src, MsIntVec *dst);
typedef signed char int8_t;
typedef short int16_t;
typedef int int32_t;
typedef long int64_t;
typedef unsigned char uint8_t;
typedef unsigned short uint16_t;
typedef unsigned int uint32_t;
typedef unsigned long uint64_t;
typedef unsigned long uintptr_t;
int *ms_realloc_ints(int *p, size_t count);
void ms_free_ints(int *p);

void ms_vec_init(MsIntVec *v)
{
    v->data = ((void *)0);
    v->size = 0;
    v->capacity = 0;
}
_Bool ms_vec_reserve(MsIntVec *v, size_t min_capacity)
{
    if (v->capacity >= min_capacity)
        return 1;
    size_t limit = (size_t)2147483647 - 1;
    if (limit > 18446744073709551615UL / sizeof(int))
        limit = (18446744073709551615UL / sizeof(int)) & ~(size_t)1;
    if (min_capacity > limit || v->capacity > limit)
        return 0;
    size_t needed = (min_capacity - v->capacity + 1) & ~(size_t)1;
    size_t geometric = ((v->capacity >> 1) + 2) & ~(size_t)1;
    size_t add = needed > geometric ? needed : geometric;
    if (add > limit - v->capacity)
        return 0;
    size_t capacity = v->capacity + add;
    int *data = ms_realloc_ints(v->data, capacity);
    if (data == ((void *)0))
        return 0;
    v->data = data;
    v->capacity = capacity;
    return 1;
}
_Bool ms_vec_push(MsIntVec *v, int x)
{
    if (v->size >= (size_t)2147483647 - 1)
        return 0;
    if (!ms_vec_reserve(v, v->size + 1))
        return 0;
    v->data[v->size] = x;
    v->size = v->size + 1;
    return 1;
}
_Bool ms_vec_get(const MsIntVec *v, size_t index, int *out)
{
    if (index >= v->size)
        return 0;
    *out = v->data[index];
    return 1;
}
_Bool ms_vec_set(MsIntVec *v, size_t index, int x)
{
    if (index >= v->size)
        return 0;
    v->data[index] = x;
    return 1;
}
_Bool ms_vec_pop(MsIntVec *v, int *out)
{
    if (v->size == 0)
        return 0;
    *out = v->data[v->size - 1];
    --v->size;
    return 1;
}
_Bool ms_vec_shrink(MsIntVec *v, size_t count)
{
    if (count > v->size)
        return 0;
    v->size -= count;
    return 1;
}
_Bool ms_vec_grow_to(MsIntVec *v, size_t size, int pad)
{
    if (size <= v->size)
        return 1;
    if (!ms_vec_reserve(v, size))
        return 0;
    for (size_t i = v->size; i < size; ++i)
        v->data[i] = pad;
    v->size = size;
    return 1;
}
_Bool ms_vec_copy(const MsIntVec *src, MsIntVec *dst)
{
    if (src == dst)
        return 1;
    if (!ms_vec_reserve(dst, src->size))
        return 0;
    for (size_t i = 0; i < src->size; ++i)
        dst->data[i] = src->data[i];
    dst->size = src->size;
    return 1;
}
void ms_vec_clear(MsIntVec *v, _Bool deallocate)
{
    v->size = 0;
    if (deallocate) {
        ms_free_ints(v->data);
        v->data = ((void *)0);
        v->capacity = 0;
    }
}
void ms_vec_move(MsIntVec *src, MsIntVec *dst)
{
    if (src == dst)
        return;
    ms_vec_clear(dst, 1);
    *dst = *src;
    ms_vec_init(src);
}
