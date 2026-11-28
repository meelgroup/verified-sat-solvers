#include "minisat_system.h"
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/resource.h>
#include <unistd.h>
#if defined(__APPLE__)
#include <malloc/malloc.h>
#endif

double ms_cpu_time(void)
{
    struct rusage usage;
    if (getrusage(RUSAGE_SELF, &usage) != 0) return 0;
    return (double)usage.ru_utime.tv_sec + (double)usage.ru_utime.tv_usec / 1000000;
}

#if defined(__linux__)
/* SPEC: Source Linux virtual-memory pages, with explicit read/range fallback. */
static double memory_stat(void)
{
    char path[256];
    int length = snprintf(path,sizeof(path),"/proc/%ld/statm",(long)getpid());
    if (length < 0 || (size_t)length >= sizeof(path)) return 0;
    FILE *file = fopen(path,"rb"); if (file == NULL) return 0;
    unsigned long long pages; int ok = fscanf(file,"%llu",&pages); (void)fclose(file);
    long size = sysconf(_SC_PAGESIZE);
    return ok == 1 && size > 0 ? (double)pages * (double)size / (1024*1024) : 0;
}
#endif

double ms_memory_used(void)
{
#if defined(__APPLE__)
    malloc_statistics_t stats;
    malloc_zone_statistics(NULL,&stats);
    return (double)stats.max_size_in_use / (1024*1024);
#elif defined(__linux__)
    return memory_stat();
#elif defined(__FreeBSD__)
    struct rusage usage;
    return getrusage(RUSAGE_SELF,&usage) == 0 ? (double)usage.ru_maxrss / 1024 : 0;
#else
    return 0;
#endif
}

double ms_memory_peak(void)
{
#if defined(__linux__)
    char path[256], line[512];
    int length = snprintf(path,sizeof(path),"/proc/%ld/status",(long)getpid());
    if (length < 0 || (size_t)length >= sizeof(path)) return ms_memory_used();
    FILE *file = fopen(path,"rb"); if (file == NULL) return ms_memory_used();
    unsigned long long peak = 0;
    while (fgets(line,sizeof(line),file) != NULL) if (sscanf(line,"VmPeak: %llu kB",&peak) == 1) break;
    (void)fclose(file);
    /* The source divides the integer count by 1024 before converting. */
    double megabytes = (double)(peak / 1024);
    return megabytes != 0 ? megabytes : ms_memory_used();
#else
    /* Apple source omits memUsedPeak; use the intended memory metric fallback. */
    return ms_memory_used();
#endif
}

/* SPEC: Source soft-limit selection, checking system errors before reading limits. */
static bool set_limit(int resource, rlim_t requested)
{
    struct rlimit limit;
    if (getrlimit(resource,&limit) != 0) return false;
    if (limit.rlim_max == RLIM_INFINITY || requested < limit.rlim_max) {
        limit.rlim_cur = requested;
        return setrlimit(resource,&limit) == 0;
    }
    return true;
}
bool ms_limit_cpu(int seconds)
{
    return seconds == INT_MAX || (seconds >= 0 && set_limit(RLIMIT_CPU,(rlim_t)seconds));
}
bool ms_limit_memory(int megabytes)
{
    if (megabytes == INT_MAX) return true;
    if (megabytes < 0 || (uint64_t)megabytes > (uint64_t)((rlim_t)-1) / (1024*1024)) return false;
    return set_limit(RLIMIT_AS,(rlim_t)megabytes * 1024*1024);
}
