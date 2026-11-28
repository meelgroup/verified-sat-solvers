/* Stream, DIMACS parser and export ports of utils/ParseUtils.h and
 * core/Dimacs.h / Solver.cc. Original license: ../LICENSE. */
#ifndef MINISAT_C_IO_H
#define MINISAT_C_IO_H
#include "minisat_simp.h"
#include "minisat_buffer.h"
#include <stdio.h>

#define MS_INPUT_BUFFER_SIZE ((size_t)1048576)
typedef bool (*MsRead)(void *, unsigned char *, size_t, size_t *);
typedef struct MsInput {
    MsRead read;
    void *context;
    MsBuffer storage;
    size_t position, filled;
    uint64_t consumed;
    bool eof, failed;
} MsInput;
typedef struct MsMemoryInput { const unsigned char *data; size_t size, position; } MsMemoryInput;

/* SPEC: Buffer source chunks of at most 1 MiB, immediately filling lookahead.
 * Reader context/input storage must remain stable and disjoint from solver
 * allocations. Reader must initialize exactly the reported <=capacity bytes. */
bool ms_input_init(MsInput *input, MsRead read, void *context);
void ms_input_release(MsInput *input);
/* SPEC: Peek an unsigned byte or EOF; advance a present byte with checked
 * consumed count and refill. Read errors are explicit, never successful EOF. */
int ms_input_peek(const MsInput *input);
bool ms_input_advance(MsInput *input);
/* Original StreamBuffer lookahead/increment, including another refill at EOF. */
bool ms_stream_assure(MsInput *input);
bool ms_stream_increment(MsInput *input);
/* SPEC: Borrow a stable memory span / FILE as a callback source. */
bool ms_memory_read(void *context, unsigned char *data, size_t capacity, size_t *count);
bool ms_file_read(void *context, unsigned char *data, size_t capacity, size_t *count);
/* SPEC: Native zlib adapter (separate translation unit); context is gzFile.
 * Reports gzip/truncation errors rather than silently accepting a prefix. */
bool ms_gzip_read_source(void *context, unsigned char *data, size_t capacity, size_t *count);
bool ms_gzip_read(void *context, unsigned char *data, size_t capacity, size_t *count);

typedef enum MsParseError {
    MS_PARSE_OK, MS_PARSE_SYNTAX, MS_PARSE_RANGE, MS_PARSE_IO, MS_PARSE_SOLVER
} MsParseError;
typedef struct MsParseReport {
    MsParseError error;
    int unexpected;
    int declared_variables, declared_clauses;
    int clauses_read;
    bool variable_mismatch, clause_mismatch;
    bool header_error; /* source magic-prefix errors print to stdout */
} MsParseReport;

/* SPEC: Source whitespace/line skipping, eager prefix matching and signed
 * integer parsing. Overflow/invalid syntax returns false with an error code;
 * source parseInt's magnitude domain is 0..INT_MAX even for negative values. */
bool ms_skip_whitespace(MsInput *input);
bool ms_skip_line(MsInput *input);
bool ms_eager_match(MsInput *input, const char *text, bool *matched);
bool ms_parse_int(MsInput *input, int *out, MsParseError *error);
/* SPEC: Source advisory headers, comments, on-demand variable creation and
 * normalized root insertion. Normal contradiction does not stop parsing.
 * Any parse/read/allocation/range error marks the solver release-only so a
 * truncated prefix cannot later be solved as the purported complete input.
 * Reports replace source warning/exit side effects; callers present them. */
bool ms_parse_dimacs(MsInput *input, MsSolver *solver, MsParseReport *report);
bool ms_simp_parse_dimacs(MsInput *input, MsSimpSolver *solver, MsParseReport *report);

typedef bool (*MsWrite)(void *, const char *, size_t);
typedef struct MsOutput { MsWrite write; void *context; bool failed; } MsOutput;
/* SPEC: Initialize a borrowed sink; callbacks consume/copy the given bytes
 * during the call. A failed write latches failure and prevents further writes. */
bool ms_output_init(MsOutput *output, MsWrite write, void *context);
bool ms_output_write(MsOutput *output, const char *data, size_t size);
bool ms_file_write(void *context, const char *data, size_t size);
/* SPEC: Append disjoint bytes to a caller-owned byte buffer (element_size==1),
 * without a trailing NUL. data must not alias buffer storage/metadata.
 * Failed growth retains its previous contents/ownership. */
bool ms_buffer_write(void *context, const char *data, size_t size);
/* SPEC: Source toDimacs(FILE*,assumps) export, including its legacy behavior:
 * assumps is ignored in favor of solver->assumptions; assumptions first seen
 * after header emission may introduce labels above its declared maximum.
 * Require each member assumption not false. Output may be a partial prefix on
 * failure. Formatting changes no solver logical state; source verbose export
 * diagnostics are emitted. The file wrapper uses mode "w" and checks close. */
bool ms_solver_output_clause(MsSolver*,MsOutput*,const MsClause*,MsIntVec*,int*);
bool ms_solver_to_dimacs(MsSolver *solver, MsOutput *output, const MsIntVec *assumps);
bool ms_solver_to_dimacs_file(MsSolver *solver, const char *path, const MsIntVec *assumps);
#endif
