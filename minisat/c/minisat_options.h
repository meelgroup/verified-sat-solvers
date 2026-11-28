/* C port of utils/Options.h/cc. Original license: ../LICENSE. */
#ifndef MINISAT_C_OPTIONS_H
#define MINISAT_C_OPTIONS_H
#include "minisat_buffer.h"
#include <stdint.h>
#include <stdio.h>

typedef enum MsOptionType { MS_OPT_BOOL, MS_OPT_INT32, MS_OPT_INT64, MS_OPT_DOUBLE, MS_OPT_STRING } MsOptionType;
typedef struct MsOption {
    const char *category, *name, *description;
    MsOptionType type;
    bool boolean;
    int32_t integer;
    int64_t integer64, minimum, maximum;
    double real, real_minimum, real_maximum;
    bool minimum_inclusive, maximum_inclusive;
    const char *string;
} MsOption;
typedef struct MsOptions {
    MsBuffer entries;
    const char *usage, *help_prefix;
} MsOptions;
typedef enum MsOptionResult { MS_OPTION_NO_MATCH, MS_OPTION_MATCH, MS_OPTION_TOO_SMALL, MS_OPTION_TOO_LARGE } MsOptionResult;
typedef enum MsOptionsAction { MS_OPTIONS_RUN, MS_OPTIONS_HELP, MS_OPTIONS_HELP_VERBOSE, MS_OPTIONS_ERROR } MsOptionsAction;
typedef struct MsOptionsReport {
    MsOptionsAction action;
    MsOptionResult error;
    const char *argument, *value;
    const MsOption *option;
} MsOptionsReport;

/* SPEC: Registry owns only its pointer array; descriptor/strings remain borrowed
 * and stable through parsing/help. Initialized registries may be released twice. */
void ms_options_init(MsOptions *options);
void ms_options_release(MsOptions *options);
bool ms_option_bool(MsOptions*, MsOption*, const char*, const char*, const char*, bool);
bool ms_option_int32(MsOptions*, MsOption*, const char*, const char*, const char*, int32_t, int32_t, int32_t);
bool ms_option_int64(MsOptions*, MsOption*, const char*, const char*, const char*, int64_t, int64_t, int64_t);
bool ms_option_double(MsOptions*, MsOption*, const char*, const char*, const char*, double, double, bool, double, bool);
bool ms_option_string(MsOptions*, MsOption*, const char*, const char*, const char*, const char*);
/* SPEC: Source non-eager NUL-string prefix matcher; advance only on a full match. */
bool ms_match_string(const char **input, const char *pattern);
/* SPEC: Source per-type parsing. Numeric conversion follows native strto*,
 * including trailing text, empty conversions, ignored errno and NaN comparisons.
 * Int32 narrowing explicitly decodes the selected two's-complement target.
 * Only successful matches update the option; string values borrow argv storage. */
MsOptionResult ms_option_parse(MsOption *option, const char *argument, const char **value);
/* SPEC: Compact positional arguments in-place as source parseOptions; return
 * help/error actions instead of exiting, including consumed --help suffix junk.
 * argv remains valid for its reduced count; source does not reset its end NULL. */
bool ms_options_parse(MsOptions*, int *argc, char **argv, bool strict, MsOptionsReport*);
/* SPEC: Source help/error formatting. Help sorts pointer copies using the source
 * selection/pivot order. Trusted usage format accepts one program-name string.
 * Long bool names are bounded instead of source unsigned padding underflow. */
bool ms_option_help(const MsOption*, FILE*, bool verbose);
bool ms_options_help(const MsOptions*, FILE*, const char *program, bool verbose);
bool ms_options_error(const MsOptions*, FILE*, const MsOptionsReport*);
#endif
