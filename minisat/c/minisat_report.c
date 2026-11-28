/* Reporting unit implementation; see minisat_report.h. ../LICENSE. */
#include "minisat_report.h"
#include "minisat_real_native.h"
#include <stdio.h>

void ms_report_search_header(void)
{
    printf("============================[ Search Statistics ]==============================\n");
    printf("| Conflicts |          ORIGINAL         |          LEARNT          | Progress |\n");
    printf("|           |    Vars  Clauses Literals |    Limit  Clauses Lit/Cl |          |\n");
    printf("===============================================================================\n");
}

void ms_report_search_progress(int conflicts, int free_vars, int clauses, int clause_literals,
                               int max_learnts, int learnts, uint64_t learnts_literals,
                               size_t learnts_size, MsReal progress)
{
    printf("| %9d | %7d %8d %8d | %8d %8d %6.0f | %6.3f %% |\n",
           conflicts, free_vars, clauses, clause_literals, max_learnts, learnts,
           (double)learnts_literals / learnts_size, ms_real_to_double(progress) * 100);
}

void ms_report_rule(void)
{
    printf("===============================================================================\n");
}

void ms_report_garbage_collection(int bytes_before, int bytes_after)
{
    printf("|  Garbage collection:   %12d bytes => %12d bytes             |\n", bytes_before, bytes_after);
}

void ms_report_subsumption_left(int left, int subsumed, int deleted_literals)
{
    printf("subsumption left: %10d (%10d subsumed, %10d deleted literals)\r", left, subsumed, deleted_literals);
}

void ms_report_elimination_left(int left)
{
    printf("elimination left: %10d\r", left);
}

void ms_report_eliminated_clauses(size_t bytes)
{
    printf("|  Eliminated clauses:     %10.2f Mb                                      |\n",
           (double)bytes / (1024*1024));
}
