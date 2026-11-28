/* Verification stub: allocator entry points are external functions whose
 * behaviour is specified in Isabelle, not defined here. */
#ifndef MS_STUB_STDLIB_H
#define MS_STUB_STDLIB_H
#include <stddef.h>
void *malloc(size_t size);
void *calloc(size_t count, size_t size);
void *realloc(void *ptr, size_t size);
void free(void *ptr);
#endif
