/* Verification stub: diagnostic output only. */
#ifndef MS_STUB_STDIO_H
#define MS_STUB_STDIO_H
#include <stddef.h>
typedef struct MsStubFILE MsStubFILE;
#define FILE MsStubFILE
extern FILE *stderr;
extern FILE *stdout;
int printf(const char *format, ...);
int fprintf(FILE *stream, const char *format, ...);
#endif
