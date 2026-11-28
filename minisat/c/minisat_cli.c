#define _POSIX_C_SOURCE 200809L
#include "minisat_io.h"
#include "minisat_options.h"
#include "minisat_system.h"
#include "minisat_real_native.h"
#include <math.h>
#include <inttypes.h>
#include <limits.h>
#include <signal.h>
#include <stdatomic.h>
#include <unistd.h>
#include <zlib.h>
#if defined(__linux__) && (defined(__i386__) || defined(__x86_64__))
#include <fpu_control.h>
#endif
#ifndef MS_MAIN_SIMP
#define MS_MAIN_SIMP 0
#endif

#ifndef MS_SOURCE_CLI
#define MS_SOURCE_CLI 0
#endif

enum { VAR, CLA, FREQ, SEED, CCMIN, PHASE, RND, LUBY, FIRST, INC, GC,
       ASYMM, RCHECK, ELIM, GROW, CL, SUB, SIMPGC, VERB, PRE, DIMACS, CPU, MEM, OPTION_COUNT };
/* SPEC: Register options in source makefile order (derived, core, then main). */
static bool cli_options(MsOptions *r, MsOption *o)
{
    ms_options_init(r);
    r->usage="USAGE: %s [options] <input-file> <result-output-file>\n\n  where input may be either in plain or gzipped DIMACS.\n";
#define B(i,c,n,d,v) do { if(!ms_option_bool(r,&o[i],c,n,d,v)) return false; } while(0)
#define I(i,c,n,d,v,l,h) do { if(!ms_option_int32(r,&o[i],c,n,d,v,l,h)) return false; } while(0)
#define D(i,c,n,d,v,l,li,h,hi) do { if(!ms_option_double(r,&o[i],c,n,d,v,l,li,h,hi)) return false; } while(0)
    if(MS_MAIN_SIMP) {
        B(ASYMM,"SIMP","asymm","Shrink clauses by asymmetric branching.",false);
        B(RCHECK,"SIMP","rcheck","Check if a clause is already implied. (costly)",false);
        B(ELIM,"SIMP","elim","Perform variable elimination.",true);
        I(GROW,"SIMP","grow","Allow a variable elimination step to grow by a number of clauses.",0,INT32_MIN,INT32_MAX);
        I(CL,"SIMP","cl-lim","Variables are not eliminated if it produces a resolvent with a length above this limit. -1 means no limit",20,-1,INT32_MAX);
        I(SUB,"SIMP","sub-lim","Do not check if subsumption against a clause larger than this. -1 means no limit.",1000,-1,INT32_MAX);
        D(SIMPGC,"SIMP","simp-gc-frac","The fraction of wasted memory allowed before a garbage collection is triggered during simplification.",.5,0,false,HUGE_VAL,false);
    }
    D(VAR,"CORE","var-decay","The variable activity decay factor",.95,0,false,1,false);
    D(CLA,"CORE","cla-decay","The clause activity decay factor",.999,0,false,1,false);
    D(FREQ,"CORE","rnd-freq","The frequency with which the decision heuristic tries to choose a random variable",0,0,true,1,true);
    D(SEED,"CORE","rnd-seed","Used by the random variable selection",91648253,0,false,HUGE_VAL,false);
    I(CCMIN,"CORE","ccmin-mode","Controls conflict clause minimization (0=none, 1=basic, 2=deep)",2,0,2);
    I(PHASE,"CORE","phase-saving","Controls the level of phase saving (0=none, 1=limited, 2=full)",2,0,2);
    B(RND,"CORE","rnd-init","Randomize the initial activity",false);
    B(LUBY,"CORE","luby","Use the Luby restart sequence",true);
    I(FIRST,"CORE","rfirst","The base restart interval",100,1,INT32_MAX);
    D(INC,"CORE","rinc","Restart interval increase factor",2,1,false,HUGE_VAL,false);
    D(GC,"CORE","gc-frac","The fraction of wasted memory allowed before a garbage collection is triggered",.20,0,false,HUGE_VAL,false);
    I(VERB,"MAIN","verb","Verbosity level (0=silent, 1=some, 2=more).",1,0,2);
    if(MS_MAIN_SIMP) {
        B(PRE,"MAIN","pre","Completely turn on/off any preprocessing.",true);
        if(!ms_option_string(r,&o[DIMACS],"MAIN","dimacs","If given, stop after preprocessing and write the result to this file.",NULL)) return false;
    }
    I(CPU,"MAIN","cpu-lim","Limit on CPU time allowed in seconds.\n",INT32_MAX,0,INT32_MAX);
    I(MEM,"MAIN","mem-lim","Limit on memory usage in megabytes.\n",INT32_MAX,0,INT32_MAX);
#undef B
#undef I
#undef D
    return true;
}

/* SPEC: Apply parsed constructor settings before variables or input are added. */
static void apply_options(MsSolver *s, MsSimpSolver *simp, const MsOption *o)
{
    s->var_decay=ms_real_of_double(o[VAR].real); s->clause_decay=ms_real_of_double(o[CLA].real);
    s->random_var_freq=ms_real_of_double(o[FREQ].real);
    s->random_seed=ms_real_of_double(o[SEED].real); s->ccmin_mode=o[CCMIN].integer; s->phase_saving=o[PHASE].integer;
    s->rnd_init_act=o[RND].boolean; s->luby_restart=o[LUBY].boolean; s->restart_first=o[FIRST].integer;
    s->restart_inc=ms_real_of_double(o[INC].real); s->garbage_frac=ms_real_of_double(o[GC].real);
    if(simp != NULL) {
        simp->use_asymm=o[ASYMM].boolean; simp->use_rcheck=o[RCHECK].boolean; simp->use_elim=o[ELIM].boolean;
        simp->grow=o[GROW].integer; simp->clause_lim=o[CL].integer; simp->subsumption_lim=o[SUB].integer;
        simp->simp_garbage_frac=ms_real_of_double(o[SIMPGC].real);
    }
}

/* Source-compatible entry points retain the original handler operations,
 * including its stdio use. They are selected only by MS_SOURCE_CLI. */
static void print_stats(const MsSolver *s);
static MsSolver *source_solver;
static void source_signal_interrupt(int number)
{
    (void)number; source_solver->asynch_interrupt=true;
}
static void source_signal_exit(int number)
{
    (void)number; printf("\n*** INTERRUPTED ***\n");
    if(source_solver->verbosity>0) {
        print_stats(source_solver); printf("\n*** INTERRUPTED ***\n");
    }
    _exit(1);
}

/* Signal handlers touch only sig_atomic_t or POSIX async-signal-safe calls.
 * Forced interruption omits the source's unsafe allocator/stdio statistics. */
#if ATOMIC_INT_LOCK_FREE != 2
#error "CLI signal bridge requires lock-free atomic int on the target"
#endif
static _Atomic int force_exit=1;
static volatile sig_atomic_t interruption=0;
static void cli_signal(int number)
{
    (void)number;
    if(atomic_load_explicit(&force_exit,memory_order_relaxed)) {
        const char text[]="\n*** INTERRUPTED ***\n";
        (void)write(STDOUT_FILENO,text,sizeof(text)-1);
        _exit(1);
    }
    interruption=1;
}
static bool interrupted(void *context) { (void)context; return interruption != 0; }

/* SPEC: Source statistics formulas; operating-system metrics are external. */
static void print_stats(const MsSolver *s)
{
    double cpu=ms_cpu_time(), memory=ms_memory_peak();
    printf("restarts              : %" PRIu64 "\n",s->starts);
    printf("conflicts             : %-12" PRIu64 "   (%.0f /sec)\n",s->conflicts,s->conflicts/cpu);
    printf("decisions             : %-12" PRIu64 "   (%4.2f %% random) (%.0f /sec)\n",s->decisions,(float)s->rnd_decisions*100/(float)s->decisions,s->decisions/cpu);
    printf("propagations          : %-12" PRIu64 "   (%.0f /sec)\n",s->propagations,s->propagations/cpu);
    printf("conflict literals     : %-12" PRIu64 "   (%4.2f %% deleted)\n",s->tot_literals,(s->max_literals-s->tot_literals)*100/(double)s->max_literals);
    if(memory != 0) printf("Memory used           : %.2f MB\n",memory);
    printf("CPU time              : %g s\n",cpu);
}
/* SPEC: Source result-file text/model order; write/close failures are explicit. */
static bool write_result(FILE *file, const MsSolver *s, MsLbool result)
{
    if(file==NULL) return true;
    if(ms_lbool_equal(result,MS_TRUE)) {
        if(fputs("SAT\n",file)==EOF) return false;
        for(size_t i=0;i<s->assigns.size;++i) if(s->model.data[i]<2)
            if(fprintf(file,"%s%s%zu",i==0?"":" ",s->model.data[i]==0?"":"-",i+1)<0) return false;
        return fputs(" 0\n",file)!=EOF;
    }
    return fputs(ms_lbool_equal(result,MS_FALSE)?"UNSAT\n":"INDET\n",file)!=EOF;
}

int main(int argc, char **argv)
{
    MsOptions registry; MsOption options[OPTION_COUNT];
    MsSolver core; MsSimpSolver derived; MsSolver *solver=NULL;
    bool solver_live=false, input_live=false; MsInput input;
    gzFile file=NULL; FILE *result_file=NULL;
    int exit_code=1;
    if(!cli_options(&registry,options)) goto indeterminate;
#if defined(__linux__) && (defined(__i386__) || defined(__x86_64__))
    fpu_control_t oldcw,newcw; _FPU_GETCW(oldcw); newcw=(oldcw & ~_FPU_EXTENDED)|_FPU_DOUBLE; _FPU_SETCW(newcw);
    printf("WARNING: for repeatability, setting FPU to use double precision\n");
#endif
    MsOptionsReport parsed;
    if(!ms_options_parse(&registry,&argc,argv,true,&parsed)) goto cleanup;
    if(parsed.action==MS_OPTIONS_HELP || parsed.action==MS_OPTIONS_HELP_VERBOSE) {
        exit_code=ms_options_help(&registry,stderr,argv[0],parsed.action==MS_OPTIONS_HELP_VERBOSE)?0:1; goto cleanup;
    }
    if(parsed.action==MS_OPTIONS_ERROR) { (void)ms_options_error(&registry,stderr,&parsed); goto cleanup; }
    if(MS_MAIN_SIMP) {
        bool initialized=ms_simp_init(&derived); solver=&derived.base; solver_live=true;
        if(!initialized) goto indeterminate;
    } else { ms_solver_init(&core); solver=&core; solver_live=true; }
    apply_options(solver,MS_MAIN_SIMP?&derived:NULL,options);
    double initial=ms_cpu_time();
    if(MS_MAIN_SIMP && !options[PRE].boolean) { bool consistent; if(!ms_simp_eliminate(&derived,true,&consistent)) goto indeterminate; }
    solver->verbosity=options[VERB].integer;
    source_solver=solver;
    (void)signal(SIGINT,MS_SOURCE_CLI?source_signal_exit:cli_signal);
    (void)signal(SIGXCPU,MS_SOURCE_CLI?source_signal_exit:cli_signal);
    if(!ms_limit_cpu(options[CPU].integer)) printf("WARNING! Could not set resource limit: CPU-time.\n");
    if(!ms_limit_memory(options[MEM].integer)) printf("WARNING! Could not set resource limit: Virtual memory.\n");
    if(argc==1) printf("Reading from standard input... Use '--help' for help.\n");
    file=argc==1?gzdopen(STDIN_FILENO,"rb"):gzopen(argv[1],"rb");
    if(file==NULL) { printf("ERROR! Could not open file: %s\n",argc==1?"<stdin>":argv[1]); goto cleanup; }
    if(solver->verbosity>0) {
        printf("============================[ Problem Statistics ]=============================\n");
        printf("|                                                                             |\n");
    }
    bool ready=ms_input_init(&input,MS_SOURCE_CLI?ms_gzip_read_source:ms_gzip_read,file); input_live=true;
    if(!ready) {
        if(input.storage.data==NULL) goto indeterminate;
        fprintf(stderr,"PARSE ERROR! Input read failed.\n"); exit_code=3; goto cleanup;
    }
    MsParseReport report;
    bool accepted=MS_MAIN_SIMP?ms_simp_parse_dimacs(&input,&derived,&report):ms_parse_dimacs(&input,solver,&report);
    if(!accepted) {
        if(report.error==MS_PARSE_SOLVER) goto indeterminate;
        if(report.error==MS_PARSE_SYNTAX) fprintf(report.header_error?stdout:stderr,"PARSE ERROR! Unexpected char: %c\n",report.unexpected);
        else fprintf(stderr,"PARSE ERROR! %s\n",report.error==MS_PARSE_RANGE?"Integer/literal range exceeded.":"Input read failed.");
        exit_code=3; goto cleanup;
    }
    if(report.variable_mismatch) fprintf(stderr,"WARNING! DIMACS header mismatch: wrong number of variables.\n");
    if(report.clause_mismatch) fprintf(stderr,"WARNING! DIMACS header mismatch: wrong number of clauses.\n");
    ms_input_release(&input); input_live=false;
    int closed=gzclose(file); file=NULL;
    if(!MS_SOURCE_CLI && closed!=Z_OK) { fprintf(stderr,"ERROR! Could not close input.\n"); goto cleanup; }
    if(argc>=3) { result_file=fopen(argv[2],"wb"); if(!MS_SOURCE_CLI && result_file==NULL) { fprintf(stderr,"ERROR! Could not open result file: %s\n",argv[2]); goto cleanup; } }
    if(solver->verbosity>0) {
        printf("|  Number of variables:  %12d                                         |\n",(int)solver->assigns.size);
        printf("|  Number of clauses:    %12d                                         |\n",(int)solver->clauses.size);
    }
    double parsed_time=ms_cpu_time();
    if(solver->verbosity>0) {
        printf("|  Parse time:           %12.2f s                                       |\n",parsed_time-initial);
        if(!MS_MAIN_SIMP) printf("|                                                                             |\n");
    }
    if(MS_SOURCE_CLI) {
        (void)signal(SIGINT,source_signal_interrupt);
        (void)signal(SIGXCPU,source_signal_interrupt);
    } else { solver->interrupt_hook=interrupted; solver->interrupt_context=NULL; }
    atomic_store_explicit(&force_exit,0,memory_order_relaxed);
    bool consistent;
    if(MS_MAIN_SIMP) {
        if(!ms_simp_eliminate(&derived,true,&consistent)) goto indeterminate;
        if(solver->verbosity>0) {
            printf("|  Simplification time:  %12.2f s                                       |\n",ms_cpu_time()-parsed_time);
            printf("|                                                                             |\n");
        }
    } else if(!ms_solver_simplify(solver,&consistent)) goto indeterminate;
    MsLbool status=MS_FALSE;
    if(!consistent) {
        if(solver->verbosity>0) {
            printf("===============================================================================\n");
            printf(MS_MAIN_SIMP?"Solved by simplification\n":"Solved by unit propagation\n");
            print_stats(solver); printf("\n");
        }
    } else {
        if(MS_MAIN_SIMP && options[DIMACS].string!=NULL) {
            if(solver->verbosity>0) printf("==============================[ Writing DIMACS ]===============================\n");
            if(!ms_solver_to_dimacs_file(solver,options[DIMACS].string,NULL)) { fprintf(stderr,"could not write file %s\n",options[DIMACS].string); goto cleanup; }
            if(solver->verbosity>0) print_stats(solver);
            exit_code=0; goto cleanup;
        }
        if(MS_MAIN_SIMP) { if(!ms_simp_solve(&derived,true,false,&status)) goto indeterminate; }
        else if(!ms_solver_solve(solver,&status)) goto indeterminate;
        if(solver->verbosity>0) { print_stats(solver); printf("\n"); }
    }
    printf(ms_lbool_equal(status,MS_TRUE)?"SATISFIABLE\n":ms_lbool_equal(status,MS_FALSE)?"UNSATISFIABLE\n":"INDETERMINATE\n");
    if(!write_result(result_file,solver,status) && !MS_SOURCE_CLI) goto cleanup;
    exit_code=ms_lbool_equal(status,MS_TRUE)?10:ms_lbool_equal(status,MS_FALSE)?20:0;
    goto cleanup;
indeterminate:
    printf("===============================================================================\nINDETERMINATE\n");
    if(result_file!=NULL && fputs("INDET\n",result_file)==EOF) { exit_code=1; goto cleanup; }
    exit_code=0;
cleanup:
    if(input_live) ms_input_release(&input);
    if(file!=NULL) (void)gzclose(file);
    if(result_file!=NULL && fclose(result_file)!=0 && !MS_SOURCE_CLI) exit_code=1;
    if(solver_live) { if(MS_MAIN_SIMP) ms_simp_release(&derived); else ms_solver_release(&core); }
    ms_options_release(&registry);
    if(!MS_SOURCE_CLI && (fflush(stdout)!=0 || ferror(stdout) || fflush(stderr)!=0 || ferror(stderr))) exit_code=1;
    return exit_code;
}
