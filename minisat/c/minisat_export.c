#include "minisat_io.h"
#include <limits.h>
#include <string.h>

bool ms_output_init(MsOutput *output, MsWrite write, void *context)
{
    output->write = write; output->context = context; output->failed = write == NULL;
    return !output->failed;
}

bool ms_output_write(MsOutput *output, const char *data, size_t size)
{
    if (output->failed) return false;
    if (!output->write(output->context, data, size)) { output->failed = true; return false; }
    return true;
}

bool ms_file_write(void *context, const char *data, size_t size)
{
    FILE *file = context;
    return file != NULL && fwrite(data, 1, size, file) == size && !ferror(file);
}

bool ms_buffer_write(void *context, const char *data, size_t size)
{
    MsBuffer *buffer = context;
    if (buffer == NULL || buffer->element_size != 1 || size > SIZE_MAX - buffer->size ||
        !ms_buffer_reserve(buffer, buffer->size + size)) return false;
    if (size > 0) memcpy((char *)buffer->data + buffer->size, data, size);
    buffer->size += size;
    return true;
}

/* SPEC: Write a constant NUL-terminated fragment, excluding its terminator. */
static bool output_text(MsOutput *output, const char *text)
{
    return ms_output_write(output, text, strlen(text));
}

/* SPEC: Format an unsigned decimal using bounded stack storage. */
static bool output_decimal(MsOutput *output, uint64_t number)
{
    char digits[20];
    size_t position = sizeof(digits);
    do {
        if (position == 0) { output->failed = true; return false; }
        digits[--position] = (char)('0' + number % 10);
        number /= 10;
    } while (number != 0);
    return ms_output_write(output, digits + position, sizeof(digits) - position);
}

/* SPEC: Source mapVar: allocate consecutive labels on their first occurrence. */
static bool output_map_var(MsIntVec *map, int var, int *maximum, int *out)
{
    if (var < 0) return false;
    if ((size_t)var >= map->size || map->data[var] == -1) {
        if (*maximum == INT_MAX || !ms_vec_grow_to(map, (size_t)var + 1, -1)) return false;
        map->data[var] = (*maximum)++;
    }
    *out = map->data[var];
    return true;
}

/* SPEC: Write a signed one-based literal label with its source trailing space. */
static bool output_literal(MsOutput *output, MsIntVec *map, int *maximum, int literal)
{
    int mapped;
    if (literal < 0 || !output_map_var(map, literal / 2, maximum, &mapped)) return false;
    return (!(literal & 1) || output_text(output, "-")) &&
        output_decimal(output, (uint64_t)mapped + 1) && output_text(output, " ");
}

/* SPEC: Source single-clause exporter, skipping satisfied clauses and false literals. */
bool ms_solver_output_clause(MsSolver *solver,MsOutput *output,const MsClause *clause,MsIntVec *map,int *maximum)
{
    for(size_t i=0;i<clause->literals.size;++i) {
        MsLbool value;if(!ms_solver_value(solver,ms_lit_from_int(clause->literals.data[i]),&value))return false;
        if(ms_lbool_equal(value,MS_TRUE))return true;
    }
    for(size_t i=0;i<clause->literals.size;++i) {
        int literal=clause->literals.data[i];MsLbool value;
        if(!ms_solver_value(solver,ms_lit_from_int(literal),&value))return false;
        if(!ms_lbool_equal(value,MS_FALSE)&&!output_literal(output,map,maximum,literal))return false;
    }
    return output_text(output,"0\n");
}
static bool output_clause(MsSolver *solver,MsOutput *output,MsCRef reference,MsIntVec *map,int *maximum)
{
    const MsClause *clause=ms_arena_get_const(&solver->arena,reference);
    return clause&&ms_solver_output_clause(solver,output,clause,map,maximum);
}

bool ms_solver_to_dimacs(MsSolver *solver, MsOutput *output, const MsIntVec *assumps)
{
    (void)assumps; /* The original implementation uses the member instead. */
    if (solver->failed || output->failed) { output->failed = true; return false; }
    if (!solver->ok) return output_text(output, "p cnf 1 2\n1 0\n-1 0\n");
    MsIntVec map; ms_vec_init(&map);
    int maximum = 0, count = 0;
    const MsCRef *roots = solver->clauses.data;
    for (size_t i = 0; i < solver->clauses.size; ++i) {
        bool satisfied;
        if (!ms_solver_satisfied(solver, roots[i], &satisfied)) goto fail;
        if (!satisfied) { if (count == INT_MAX) goto fail; ++count; }
    }
    for (size_t i = 0; i < solver->clauses.size; ++i) {
        bool satisfied;
        if (!ms_solver_satisfied(solver, roots[i], &satisfied)) goto fail;
        if (satisfied) continue;
        const MsClause *clause = ms_arena_get_const(&solver->arena, roots[i]);
        if (clause == NULL) goto fail;
        for (size_t j = 0; j < clause->literals.size; ++j) {
            MsLbool value;
            int literal = clause->literals.data[j], mapped;
            if (!ms_solver_value(solver, ms_lit_from_int(literal), &value)) goto fail;
            if (!ms_lbool_equal(value, MS_FALSE) && !output_map_var(&map, literal / 2, &maximum, &mapped)) goto fail;
        }
    }
    if (solver->assumptions.size > (size_t)(INT_MAX - count)) goto fail;
    count += (int)solver->assumptions.size;
    if (!output_text(output, "p cnf ") || !output_decimal(output, (uint64_t)maximum) ||
        !output_text(output, " ") || !output_decimal(output, (uint64_t)count) || !output_text(output, "\n")) goto fail;
    for (size_t i = 0; i < solver->assumptions.size; ++i) {
        int literal = solver->assumptions.data[i]; MsLbool value;
        if (!ms_solver_value(solver, ms_lit_from_int(literal), &value) || ms_lbool_equal(value, MS_FALSE) ||
            !output_literal(output, &map, &maximum, literal) || !output_text(output, "0\n")) goto fail;
    }
    for (size_t i = 0; i < solver->clauses.size; ++i)
        if (!output_clause(solver, output, roots[i], &map, &maximum)) goto fail;
    if (solver->verbosity > 0) printf("Wrote %d clauses with %d variables.\n",count,maximum);
    ms_vec_clear(&map, true);
    return true;
fail:
    ms_vec_clear(&map, true);
    output->failed = true;
    return false;
}

bool ms_solver_to_dimacs_file(MsSolver *solver, const char *path, const MsIntVec *assumps)
{
    FILE *file = fopen(path, "w");
    if (file == NULL) return false;
    MsOutput output; ms_output_init(&output, ms_file_write, file);
    bool success = ms_solver_to_dimacs(solver, &output, assumps);
    if (fflush(file) != 0) success = false;
    if (fclose(file) != 0) success = false;
    return success;
}
