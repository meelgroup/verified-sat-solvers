/* C counterparts for every conditional function body in utils/System.*.
 * Foreign-platform execution requires that platform's library contracts;
 * compiling these counterparts does not verify those external facilities. */
#ifndef MINISAT_C_SYSTEM_VARIANTS_H
#define MINISAT_C_SYSTEM_VARIANTS_H
#include <stdbool.h>
bool ms_mem_read_stat(int field,int *out);
bool ms_mem_read_peak(int *out);
double ms_memory_used_linux(void);
double ms_memory_peak_linux(void);
double ms_memory_used_rusage(void);
double ms_memory_peak_rusage(void);
double ms_memory_used_unsupported(void);
double ms_cpu_time_clock(void);
#endif
