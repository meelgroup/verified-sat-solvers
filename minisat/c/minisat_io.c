#include "minisat_io.h"
#include <limits.h>
#include <string.h>

/* SPEC: Fill bounded lookahead; reject invalid reader counts/read failures. */
static bool input_fill(MsInput *input)
{
    input->position = input->filled = 0;
    size_t count = 0;
    if (!input->read(input->context, input->storage.data, MS_INPUT_BUFFER_SIZE, &count) || count > MS_INPUT_BUFFER_SIZE) {
        input->failed = true;
        return false;
    }
    input->filled = count;
    input->eof = count == 0;
    return true;
}

bool ms_input_init(MsInput *input, MsRead read, void *context)
{
    input->read = read; input->context = context;
    ms_buffer_init(&input->storage, 1);
    input->position = input->filled = 0; input->consumed = 0;
    input->eof = false; input->failed = false;
    if (read == NULL || !ms_buffer_reserve(&input->storage, MS_INPUT_BUFFER_SIZE)) {
        input->failed = true; return false;
    }
    input->storage.size = MS_INPUT_BUFFER_SIZE;
    return input_fill(input);
}

void ms_input_release(MsInput *input)
{
    ms_buffer_clear(&input->storage, true);
    input->position = input->filled = 0;
    input->failed = true;
}

int ms_input_peek(const MsInput *input)
{
    return input->failed || input->position >= input->filled ? EOF : ((const unsigned char *)input->storage.data)[input->position];
}

bool ms_input_advance(MsInput *input)
{
    if (input->failed) return false;
    if (input->eof) return true;
    if (input->position >= input->filled || input->consumed == UINT64_MAX) { input->failed = true; return false; }
    ++input->position; ++input->consumed;
    return input->position < input->filled || input_fill(input);
}

bool ms_memory_read(void *context, unsigned char *data, size_t capacity, size_t *count)
{
    MsMemoryInput *source = context;
    if (source == NULL || source->position > source->size || (source->size > 0 && source->data == NULL)) return false;
    size_t remaining = source->size - source->position;
    size_t size = remaining < capacity ? remaining : capacity;
    if (size > 0) memcpy(data, source->data + source->position, size);
    source->position += size; *count = size;
    return true;
}

bool ms_file_read(void *context, unsigned char *data, size_t capacity, size_t *count)
{
    FILE *file = context;
    if (file == NULL) return false;
    *count = fread(data, 1, capacity, file);
    return !ferror(file);
}

bool ms_skip_whitespace(MsInput *input)
{
    for (;;) {
        int c = ms_input_peek(input);
        if (!((c >= 9 && c <= 13) || c == 32)) return !input->failed;
        if (!ms_input_advance(input)) return false;
    }
}

bool ms_skip_line(MsInput *input)
{
    for (;;) {
        int c = ms_input_peek(input);
        if (c == EOF) return !input->failed;
        if (!ms_input_advance(input)) return false;
        if (c == '\n') return true;
    }
}

bool ms_eager_match(MsInput *input, const char *text, bool *matched)
{
    for (; *text != '\0'; ++text) {
        if (ms_input_peek(input) != (unsigned char)*text) { *matched = false; return !input->failed; }
        if (!ms_input_advance(input)) return false;
    }
    *matched = true;
    return !input->failed;
}

bool ms_parse_int(MsInput *input, int *out, MsParseError *error)
{
    *error = MS_PARSE_OK;
    if (!ms_skip_whitespace(input)) { *error = MS_PARSE_IO; return false; }
    bool negative = false;
    int c = ms_input_peek(input);
    if (c == '-' || c == '+') {
        negative = c == '-';
        if (!ms_input_advance(input)) { *error = MS_PARSE_IO; return false; }
    }
    c = ms_input_peek(input);
    if (c < '0' || c > '9') { *error = MS_PARSE_SYNTAX; return false; }
    int value = 0;
    while (c >= '0' && c <= '9') {
        int digit = c - '0';
        if (value > (INT_MAX - digit) / 10) { *error = MS_PARSE_RANGE; return false; }
        value = 10 * value + digit;
        if (!ms_input_advance(input)) { *error = MS_PARSE_IO; return false; }
        c = ms_input_peek(input);
    }
    *out = negative ? -value : value;
    return true;
}

/* SPEC: Source parser target dispatch, preserving derived insertion effects. */
typedef struct ParseTarget { MsSolver *base; MsSimpSolver *simp; } ParseTarget;

/* SPEC: Read a terminated clause, creating variables only as literals require. */
static bool read_clause(MsInput *input, ParseTarget target, MsIntVec *literals, MsParseError *error)
{
    literals->size = 0;
    for (;;) {
        int parsed;
        if (!ms_parse_int(input, &parsed, error)) return false;
        if (parsed == 0) return true;
        int var = (parsed < 0 ? -parsed : parsed) - 1;
        if ((size_t)var >= ((size_t)INT_MAX - 1) / 2) { *error = MS_PARSE_RANGE; return false; }
        while ((size_t)var >= target.base->assigns.size) {
            int created;
            bool success = target.simp != NULL ? ms_simp_new_var(target.simp, true, true, &created)
                : ms_solver_new_var(target.base, true, true, &created);
            if (!success) { *error = MS_PARSE_SOLVER; return false; }
        }
        MsLit literal;
        if (!ms_mk_lit(var, parsed < 0, &literal) || !ms_vec_push(literals, literal.x)) {
            *error = MS_PARSE_SOLVER; return false;
        }
    }
}

/* SPEC: Parse headers/comments/clauses in source order with explicit errors. */
static bool parse_main(MsInput *input, ParseTarget target, MsParseReport *report)
{
    report->error = MS_PARSE_OK; report->unexpected = EOF;
    report->declared_variables = report->declared_clauses = report->clauses_read = 0;
    report->variable_mismatch = report->clause_mismatch = false;
    report->header_error = false;
    MsIntVec literals; ms_vec_init(&literals);
    if (input->failed) { report->error = MS_PARSE_IO; goto fail; }
    if (target.base->failed) { report->error = MS_PARSE_SOLVER; goto fail; }
    for (;;) {
        if (!ms_skip_whitespace(input)) { report->error = MS_PARSE_IO; goto fail; }
        int c = ms_input_peek(input);
        if (c == EOF) break;
        if (c == 'p') {
            bool matched;
            if (!ms_eager_match(input, "p cnf", &matched)) { report->error = MS_PARSE_IO; goto fail; }
            if (!matched) { report->error = MS_PARSE_SYNTAX; report->header_error = true; goto fail; }
            if (!ms_parse_int(input, &report->declared_variables, &report->error) ||
                !ms_parse_int(input, &report->declared_clauses, &report->error)) goto fail;
        } else if (c == 'c') {
            if (!ms_skip_line(input)) { report->error = MS_PARSE_IO; goto fail; }
        } else {
            if (report->clauses_read == INT_MAX) { report->error = MS_PARSE_RANGE; goto fail; }
            ++report->clauses_read;
            if (!read_clause(input, target, &literals, &report->error)) goto fail;
            bool accepted;
            bool success = target.simp != NULL ? ms_simp_add_clause(target.simp, &literals, &accepted)
                : ms_solver_add_clause(target.base, &literals, &accepted);
            if (!success) { report->error = MS_PARSE_SOLVER; goto fail; }
        }
    }
    report->variable_mismatch = report->declared_variables < 0 ||
        (size_t)report->declared_variables != target.base->assigns.size;
    report->clause_mismatch = report->declared_clauses != report->clauses_read;
    ms_vec_clear(&literals, true);
    return true;
fail:
    report->unexpected = ms_input_peek(input);
    target.base->failed = true;
    ms_vec_clear(&literals, true);
    return false;
}

bool ms_parse_dimacs(MsInput *input, MsSolver *solver, MsParseReport *report)
{
    ParseTarget target; target.base = solver; target.simp = NULL;
    return parse_main(input, target, report);
}

bool ms_simp_parse_dimacs(MsInput *input, MsSimpSolver *solver, MsParseReport *report)
{
    ParseTarget target; target.base = &solver->base; target.simp = solver;
    return parse_main(input, target, report);
}

bool ms_stream_assure(MsInput *input)
{
    if(input->failed)return false;
    return input->position<input->filled||input_fill(input);
}
bool ms_stream_increment(MsInput *input)
{
    if(input->failed)return false;
    if(input->position<input->filled) {
        if(input->consumed==UINT64_MAX){input->failed=true;return false;}
        ++input->consumed;
    }
    if(input->position==SIZE_MAX){input->failed=true;return false;}
    ++input->position;return ms_stream_assure(input);
}
