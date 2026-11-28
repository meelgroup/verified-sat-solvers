#include "minisat_io.h"
#include <limits.h>
#include <zlib.h>

bool ms_gzip_read(void *context, unsigned char *data, size_t capacity, size_t *count)
{
    gzFile file = context;
    if (file == NULL || capacity > INT_MAX) return false;
    int size = gzread(file, data, (unsigned)capacity);
    int error;
    (void)gzerror(file, &error);
    if (size < 0 || (error != Z_OK && error != Z_STREAM_END)) return false;
    *count = (size_t)size;
    return true;
}

/* Literal StreamBuffer::assureLookahead policy: gzread errors become EOF.
 * This entry point deliberately retains that original source behavior. */
bool ms_gzip_read_source(void *context, unsigned char *data, size_t capacity, size_t *count)
{
    if (context == NULL || capacity > INT_MAX) return false;
    int size = gzread((gzFile)context, data, (unsigned)capacity);
    *count = size > 0 ? (size_t)size : 0;
    return true;
}
