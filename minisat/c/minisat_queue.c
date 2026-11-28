#include "minisat_queue.h"

/* SPEC: Add a bounded logical offset modulo ring size without overflow. */
static size_t queue_index(const MsRefQueue *queue, size_t offset)
{
    size_t tail = queue->buffer.size - queue->first;
    return offset < tail ? queue->first + offset : offset - tail;
}

bool ms_queue_init(MsRefQueue *queue)
{
    ms_cref_vec_init(&queue->buffer);
    queue->end = 0; queue->first = 0;
    if (!ms_cref_vec_reserve(&queue->buffer, 1)) return false;
    queue->buffer.size = 1;
    return true;
}

size_t ms_queue_size(const MsRefQueue *queue)
{
    return queue->end >= queue->first ? queue->end - queue->first
        : queue->buffer.size - queue->first + queue->end;
}

bool ms_queue_get(const MsRefQueue *queue, size_t index, MsCRef *out)
{
    if (index >= ms_queue_size(queue)) return false;
    *out = queue->buffer.data[queue_index(queue, index)];
    return true;
}

bool ms_queue_set(MsRefQueue *queue, size_t index, MsCRef value)
{
    if (index >= ms_queue_size(queue)) return false;
    queue->buffer.data[queue_index(queue, index)] = value;
    return true;
}

bool ms_queue_peek(const MsRefQueue *queue, MsCRef *out)
{
    return ms_queue_get(queue, 0, out);
}

bool ms_queue_pop(MsRefQueue *queue)
{
    if (ms_queue_size(queue) == 0) return false;
    ++queue->first;
    if (queue->first == queue->buffer.size) queue->first = 0;
    return true;
}

bool ms_queue_insert(MsRefQueue *queue, MsCRef value)
{
    size_t n = queue->buffer.size;
    if (n == 0) return false;
    size_t next = queue->end + 1;
    if (next == n) next = 0;
    if (next != queue->first) {
        queue->buffer.data[queue->end] = value;
        queue->end = next;
        return true;
    }
    size_t extra = n / 2 + n % 2;
    if (extra > SIZE_MAX - n) return false;
    size_t enlarged = n + extra;
    MsCRefVec buffer;
    ms_cref_vec_init(&buffer);
    if (!ms_cref_vec_reserve(&buffer, enlarged)) return false;
    buffer.size = enlarged;
    MsCRef *data = buffer.data;
    size_t count = ms_queue_size(queue);
    for (size_t i = 0; i < count; ++i)
        data[i] = queue->buffer.data[queue_index(queue, i)];
    data[count] = value;
    ms_cref_vec_clear(&queue->buffer, true);
    queue->buffer = buffer;
    queue->first = 0;
    queue->end = n;
    return true;
}

bool ms_queue_clear(MsRefQueue *queue, bool deallocate)
{
    if (!deallocate && queue->buffer.capacity > 0) {
        queue->buffer.size = 1;
        queue->end = 0; queue->first = 0;
        return true;
    }
    MsRefQueue fresh;
    if (!ms_queue_init(&fresh)) return false;
    ms_queue_release(queue);
    *queue = fresh;
    return true;
}

void ms_queue_release(MsRefQueue *queue)
{
    ms_cref_vec_clear(&queue->buffer, true);
    queue->end = 0; queue->first = 0;
}
