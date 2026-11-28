#define _DARWIN_C_SOURCE 1
#define _POSIX_C_SOURCE 200809L
#include "minisat_system_variants.h"
#include <sys/resource.h>
#include <unistd.h>
#include <time.h>
#include <stdio.h>
#include <stdlib.h>
#include <limits.h>
#include <errno.h>

static bool system_integer(const char *text,int *out)
{
    char *end;errno=0;long value=strtol(text,&end,10);
    if(end==text||errno==ERANGE||value<INT_MIN||value>INT_MAX)return false;
    *out=(int)value;return true;
}
bool ms_mem_read_stat(int field,int *out)
{
    if(field<0)return false;
    char path[256];int n=snprintf(path,sizeof(path),"/proc/%ld/statm",(long)getpid());
    if(n<0||(size_t)n>=sizeof(path))return false;
    FILE *file=fopen(path,"rb");if(!file){*out=0;return true;}
    int value=0;bool ok=true;char token[64];
    for(int remaining=field;remaining>=0;--remaining)
        if(fscanf(file,"%63s",token)!=1||!system_integer(token,&value)){ok=false;break;}
    if(fclose(file)!=0)ok=false;
    if(ok)*out=value;return ok;
}
bool ms_mem_read_peak(int *out)
{
    char path[256];int n=snprintf(path,sizeof(path),"/proc/%ld/status",(long)getpid());
    if(n<0||(size_t)n>=sizeof(path))return false;
    FILE *file=fopen(path,"rb");if(!file){*out=0;return true;}
    char line[512];int peak=0;bool ok=true;
    while(fgets(line,sizeof(line),file)) {
        if(line[0]=='V'&&line[1]=='m'&&line[2]=='P'&&line[3]=='e'&&line[4]=='a'&&line[5]=='k'&&line[6]==':') {
            if(!system_integer(line+7,&peak))ok=false;
            break;
        }
    }
    bool read_failed=ferror(file)!=0;int close_status=fclose(file);
    if(read_failed||close_status!=0)ok=false;
    if(ok)*out=peak;return ok;
}
double ms_memory_used_linux(void)
{
    int pages;if(!ms_mem_read_stat(0,&pages))return 0;
    long page_size=sysconf(_SC_PAGESIZE);return page_size>0?(double)pages*(double)page_size/(1024*1024):0;
}
double ms_memory_peak_linux(void)
{
    int peak;if(!ms_mem_read_peak(&peak))return ms_memory_used_linux();
    double megabytes=peak/1024;return megabytes==0?ms_memory_used_linux():megabytes;
}
double ms_memory_used_rusage(void)
{
    struct rusage usage;if(getrusage(RUSAGE_SELF,&usage)!=0)return 0;
    return (double)usage.ru_maxrss/1024;
}
double ms_memory_peak_rusage(void) { return ms_memory_used_rusage(); }
double ms_memory_used_unsupported(void) { return 0; }
double ms_cpu_time_clock(void) { return (double)clock()/CLOCKS_PER_SEC; }
