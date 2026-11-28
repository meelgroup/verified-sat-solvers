#include "minisat_options.h"
#include <stdlib.h>
#include <string.h>
#include <limits.h>
#include <inttypes.h>

void ms_options_init(MsOptions *options)
{
    ms_buffer_init(&options->entries, sizeof(MsOption *));
    options->usage = NULL; options->help_prefix = "";
}
void ms_options_release(MsOptions *options) { ms_buffer_clear(&options->entries, true); }

/* SPEC: Initialize all descriptor fields, then register the borrowed pointer. */
static bool option_init(MsOptions *options, MsOption *option, const char *category, const char *name,
                         const char *description, MsOptionType type)
{
    MsOption empty = {0}; *option = empty;
    option->category = category; option->name = name; option->description = description; option->type = type;
    return ms_buffer_push(&options->entries, &option);
}
bool ms_option_bool(MsOptions *r, MsOption *o, const char *c, const char *n, const char *d, bool value)
{
    bool ok = option_init(r,o,c,n,d,MS_OPT_BOOL); o->boolean = value; return ok;
}
bool ms_option_int32(MsOptions *r, MsOption *o, const char *c, const char *n, const char *d, int32_t value, int32_t low, int32_t high)
{
    bool ok = option_init(r,o,c,n,d,MS_OPT_INT32); o->integer = value; o->minimum = low; o->maximum = high; return ok;
}
bool ms_option_int64(MsOptions *r, MsOption *o, const char *c, const char *n, const char *d, int64_t value, int64_t low, int64_t high)
{
    bool ok = option_init(r,o,c,n,d,MS_OPT_INT64); o->integer64 = value; o->minimum = low; o->maximum = high; return ok;
}
bool ms_option_double(MsOptions *r, MsOption *o, const char *c, const char *n, const char *d, double value, double low, bool li, double high, bool hi)
{
    bool ok = option_init(r,o,c,n,d,MS_OPT_DOUBLE); o->real = value; o->real_minimum = low; o->real_maximum = high;
    o->minimum_inclusive = li; o->maximum_inclusive = hi; return ok;
}
bool ms_option_string(MsOptions *r, MsOption *o, const char *c, const char *n, const char *d, const char *value)
{
    bool ok = option_init(r,o,c,n,d,MS_OPT_STRING); o->string = value; return ok;
}

bool ms_match_string(const char **input, const char *pattern)
{
    const char *cursor = *input;
    for (size_t i = 0; pattern[i] != '\0'; ++i) {
        if (cursor[i] != pattern[i]) return false;
    }
    *input += strlen(pattern);
    return true;
}

MsOptionResult ms_option_parse(MsOption *option, const char *argument, const char **value)
{
    const char *span = argument;
    if (option->type == MS_OPT_BOOL) {
        if (!ms_match_string(&span, "-")) return MS_OPTION_NO_MATCH;
        bool enabled = !ms_match_string(&span, "no-");
        if (strcmp(span, option->name) != 0) return MS_OPTION_NO_MATCH;
        option->boolean = enabled; return MS_OPTION_MATCH;
    }
    if (!ms_match_string(&span, "-") || !ms_match_string(&span, option->name) || !ms_match_string(&span, "=")) return MS_OPTION_NO_MATCH;
    *value = span;
    if (option->type == MS_OPT_STRING) { option->string = span; return MS_OPTION_MATCH; }
    char *end;
    if (option->type == MS_OPT_DOUBLE) {
        double parsed = strtod(span, &end);
        if (end == NULL) return MS_OPTION_NO_MATCH;
        if (parsed >= option->real_maximum && (!option->maximum_inclusive || parsed != option->real_maximum)) return MS_OPTION_TOO_LARGE;
        if (parsed <= option->real_minimum && (!option->minimum_inclusive || parsed != option->real_minimum)) return MS_OPTION_TOO_SMALL;
        option->real = parsed; return MS_OPTION_MATCH;
    }
    int64_t parsed;
    if (option->type == MS_OPT_INT32) {
        uint32_t bits = (uint32_t)strtol(span, &end, 10);
        parsed = bits <= INT32_MAX ? (int32_t)bits : -1 - (int32_t)(UINT32_MAX - bits);
    } else parsed = (int64_t)strtoll(span, &end, 10);
    if (end == NULL) return MS_OPTION_NO_MATCH;
    if (parsed > option->maximum) return MS_OPTION_TOO_LARGE;
    if (parsed < option->minimum) return MS_OPTION_TOO_SMALL;
    if (option->type == MS_OPT_INT32) option->integer = (int32_t)parsed;
    else option->integer64 = parsed;
    return MS_OPTION_MATCH;
}

bool ms_options_parse(MsOptions *options, int *argc, char **argv, bool strict, MsOptionsReport *report)
{
    report->action = MS_OPTIONS_RUN; report->argument = report->value = NULL; report->option = NULL; report->error = MS_OPTION_NO_MATCH;
    if (*argc < 1 || argv == NULL) { report->action = MS_OPTIONS_ERROR; return false; }
    int count = *argc, kept = 1;
    MsOption **entries = options->entries.data;
    for (int i = 1; i < count; ++i) {
        const char *span = argv[i];
        if (ms_match_string(&span, "--") && ms_match_string(&span, options->help_prefix) && ms_match_string(&span, "help")) {
            if (*span == '\0') { report->action = MS_OPTIONS_HELP; return true; }
            if (ms_match_string(&span, "-verb")) { report->action = MS_OPTIONS_HELP_VERBOSE; return true; }
            continue;
        }
        bool parsed = false;
        for (size_t k = 0; !parsed && k < options->entries.size; ++k) {
            const char *value = NULL;
            MsOptionResult result = ms_option_parse(entries[k], argv[i], &value);
            if (result == MS_OPTION_TOO_SMALL || result == MS_OPTION_TOO_LARGE) {
                report->action = MS_OPTIONS_ERROR; report->error = result; report->argument = argv[i]; report->value = value; report->option = entries[k];
                return true;
            }
            parsed = result == MS_OPTION_MATCH;
        }
        if (!parsed) {
            const char *flag = argv[i];
            if (strict && ms_match_string(&flag, "-")) {
                ++argv[i]; /* source match(argv[i], "-") mutates that pointer */
                report->action = MS_OPTIONS_ERROR; report->argument = argv[i]; return true;
            }
            argv[kept++] = argv[i];
        }
    }
    *argc = kept;
    return true;
}

/* SPEC: Source OptionLt orders category then type name, not option name. */
static const char *option_type(const MsOption *option)
{
    switch (option->type) {
    case MS_OPT_BOOL: return "<bool>";
    case MS_OPT_INT32: return "<int32>";
    case MS_OPT_INT64: return "<int64>";
    case MS_OPT_DOUBLE: return "<double>";
    case MS_OPT_STRING: return "<string>";
    }
    return "";
}
static bool option_less(const MsOption *left, const MsOption *right)
{
    int category = strcmp(left->category, right->category);
    return category < 0 || (category == 0 && strcmp(option_type(left), option_type(right)) < 0);
}
/* SPEC: Source selection/pivot sort with bounded scans/smaller-side recursion. */
static bool option_sort(MsOption **entries, size_t count)
{
    while (count > 15) {
        MsOption *pivot = entries[count/2];
        size_t i = 0, j = count;
        for (;;) {
            while (i < count && option_less(entries[i], pivot)) ++i;
            do { if (j == 0) return false; --j; } while (option_less(pivot, entries[j]));
            if (i >= count) return false;
            if (i >= j) break;
            MsOption *temp = entries[i]; entries[i] = entries[j]; entries[j] = temp; ++i;
        }
        if (i == 0 || i >= count) return false;
        if (i < count - i) { if (!option_sort(entries, i)) return false; entries += i; count -= i; }
        else { if (!option_sort(entries+i, count-i)) return false; count = i; }
    }
    for (size_t i = 0; i + 1 < count; ++i) {
        size_t best = i;
        for (size_t j = i+1; j < count; ++j) if (option_less(entries[j], entries[best])) best = j;
        MsOption *temp = entries[i]; entries[i] = entries[best]; entries[best] = temp;
    }
    return true;
}

bool ms_option_help(const MsOption *option, FILE *file, bool verbose)
{
    const char *name = option->name, *type = option_type(option);
    if (option->type == MS_OPT_BOOL) {
        if (fprintf(file, "  -%s, -no-%s", name, name) < 0) return false;
        size_t length = strlen(name), padding = length <= 16 ? 32 - 2*length : 0;
        for (size_t i = 0; i < padding; ++i) if (fputc(' ', file) == EOF) return false;
        if (fprintf(file, " (default: %s)\n", option->boolean ? "on" : "off") < 0) return false;
    } else if (option->type == MS_OPT_STRING) {
        if (fprintf(file, "  -%-10s = %8s\n", name, type) < 0) return false;
    } else if (option->type == MS_OPT_DOUBLE) {
        if (fprintf(file, "  -%-12s = %-8s %c%4.2g .. %4.2g%c (default: %g)\n", name, type,
                    option->minimum_inclusive ? '[' : '(', option->real_minimum, option->real_maximum,
                    option->maximum_inclusive ? ']' : ')', option->real) < 0) return false;
    } else {
        int64_t minimum = option->type == MS_OPT_INT32 ? INT32_MIN : INT64_MIN;
        int64_t maximum = option->type == MS_OPT_INT32 ? INT32_MAX : INT64_MAX;
        int64_t value = option->type == MS_OPT_INT32 ? option->integer : option->integer64;
        if (fprintf(file, "  -%-12s = %-8s [", name, type) < 0) return false;
        if (option->minimum == minimum) { if (fputs("imin", file) == EOF) return false; }
        else if (fprintf(file, "%4" PRId64, option->minimum) < 0) return false;
        if (fputs(" .. ", file) == EOF) return false;
        if (option->maximum == maximum) { if (fputs("imax", file) == EOF) return false; }
        else if (fprintf(file, "%4" PRId64, option->maximum) < 0) return false;
        if (fprintf(file, "] (default: %" PRId64 ")\n", value) < 0) return false;
    }
    return !verbose || (fprintf(file, "\n        %s\n\n", option->description) >= 0);
}

bool ms_options_help(const MsOptions *options, FILE *file, const char *program, bool verbose)
{
    if (options->usage != NULL && fprintf(file, options->usage, program) < 0) return false;
    MsBuffer sorted; ms_buffer_init(&sorted, sizeof(MsOption *));
    if (!ms_buffer_reserve(&sorted, options->entries.size)) return false;
    sorted.size = options->entries.size;
    if (sorted.size > 0) memcpy(sorted.data, options->entries.data, sorted.size * sizeof(MsOption *));
    MsOption **entries = sorted.data;
    if (!option_sort(entries, sorted.size)) { ms_buffer_clear(&sorted, true); return false; }
    const char *previous_category = NULL, *previous_type = NULL;
    bool success = true;
    for (size_t i = 0; success && i < sorted.size; ++i) {
        const char *category = entries[i]->category, *type = option_type(entries[i]);
        if (category != previous_category) success = fprintf(file, "\n%s OPTIONS:\n\n", category) >= 0;
        else if (type != previous_type) success = fputc('\n', file) != EOF;
        if (success) success = ms_option_help(entries[i], file, verbose);
        previous_category = category; previous_type = type;
    }
    if (success) success = fprintf(file, "\nHELP OPTIONS:\n\n  --%shelp        Print help message.\n  --%shelp-verb   Print verbose help message.\n\n", options->help_prefix, options->help_prefix) >= 0;
    ms_buffer_clear(&sorted, true); return success;
}

bool ms_options_error(const MsOptions *options, FILE *file, const MsOptionsReport *report)
{
    if (report->option != NULL) return fprintf(file, "ERROR! value <%s> is too %s for option \"%s\".\n", report->value,
        report->error == MS_OPTION_TOO_LARGE ? "large" : "small", report->option->name) >= 0;
    return report->argument != NULL && fprintf(file, "ERROR! Unknown flag \"%s\". Use '--%shelp' for help.\n", report->argument, options->help_prefix) >= 0;
}
