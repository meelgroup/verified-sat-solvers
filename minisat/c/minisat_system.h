/* Native system boundary port of utils/System.h/cc and Main.cc.
 * Original license: ../LICENSE. */
#ifndef MINISAT_C_SYSTEM_H
#define MINISAT_C_SYSTEM_H
#include <stdbool.h>
double ms_cpu_time(void);
double ms_memory_used(void);
double ms_memory_peak(void);
/* SPEC: Set only soft limits below the existing hard bound, source units.
 * Return false on system/range failure; default INT_MAX means leave unchanged. */
bool ms_limit_cpu(int seconds);
bool ms_limit_memory(int megabytes);
#endif
