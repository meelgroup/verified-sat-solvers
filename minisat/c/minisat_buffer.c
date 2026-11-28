#include "minisat_buffer.h"
#include <limits.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

bool ms_buffer_init(MsBuffer *buffer, size_t element_size)
{
    buffer->data = NULL;
    buffer->capacity = 0; buffer->size = 0;
    buffer->element_size = element_size;
    return element_size != 0;
}

bool ms_buffer_reserve(MsBuffer *buffer, size_t min_capacity)
{
    if (buffer->element_size == 0)
        return false;
    if (buffer->capacity >= min_capacity)
        return true;
    size_t limit = (size_t)INT_MAX - 1;
    if (limit > SIZE_MAX / buffer->element_size)
        limit = (SIZE_MAX / buffer->element_size) & ~(size_t)1;
    if (min_capacity > limit || buffer->capacity > limit)
        return false;
    size_t needed = (min_capacity - buffer->capacity + 1) & ~(size_t)1;
    size_t geometric = ((buffer->capacity >> 1) + 2) & ~(size_t)1;
    size_t add = needed > geometric ? needed : geometric;
    if (add > limit - buffer->capacity)
        return false;
    size_t capacity = buffer->capacity + add;
    void *data = realloc(buffer->data, capacity * buffer->element_size);
    if (data == NULL)
        return false;
    buffer->data = data;
    buffer->capacity = capacity;
    return true;
}

bool ms_buffer_push(MsBuffer *buffer, const void *value)
{
    if (buffer->size >= (size_t)INT_MAX - 1 ||
        !ms_buffer_reserve(buffer, buffer->size + 1))
        return false;
    memcpy((unsigned char *)buffer->data + buffer->size * buffer->element_size,
           value, buffer->element_size);
    ++buffer->size;
    return true;
}

void ms_buffer_clear(MsBuffer *buffer, bool deallocate)
{
    buffer->size = 0;
    if (deallocate) {
        free(buffer->data);
        buffer->data = NULL;
        buffer->capacity = 0;
    }
}
