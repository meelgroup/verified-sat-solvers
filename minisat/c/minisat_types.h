/* C port of the primitive operations in core/SolverTypes.h.
 * Original copyright and license: see LICENSE.
 * This is a port component, not a complete solver.
 */
#ifndef MINISAT_C_TYPES_H
#define MINISAT_C_TYPES_H

#include <stdbool.h>
#include <stdint.h>

typedef struct MsLit { int x; } MsLit;
typedef struct MsLbool { uint8_t value; } MsLbool;

#define MS_LIT_UNDEF ((MsLit){-2})
#define MS_LIT_ERROR ((MsLit){-1})
#define MS_TRUE ((MsLbool){0})
#define MS_FALSE ((MsLbool){1})
#define MS_UNDEF ((MsLbool){2})

/* SPEC: The int whose two's-complement bits are x, i.e. the source's (int)
 * conversion of a 32-bit unsigned value on the selected targets, computed
 * without an implementation-defined conversion. Used for report arguments. */
int ms_wrap_int(uint32_t x);

/* SPEC: On success encode 2*var+sign without signed overflow. On failure
 * leave *out untouched. out must point to a writable MsLit. */
bool ms_mk_lit(int var, bool sign, MsLit *out);
/* SPEC: Flip only the sign bit, including on sentinel literals. */
MsLit ms_lit_neg(MsLit p);
/* SPEC: Flip sign iff b, including on sentinel literals. */
MsLit ms_lit_xor(MsLit p, bool b);
/* SPEC: Return true iff literal encodings agree. */
bool ms_lit_equal(MsLit p, MsLit q);
/* SPEC: Compare literal encodings as signed integers. */
bool ms_lit_less(MsLit p, MsLit q);
/* SPEC: On a real literal (x>=0), extract sign and variable. */
bool ms_lit_sign(MsLit p);
int ms_lit_var(MsLit p);
/* SPEC: Preserve the C++ compact integer representation. */
int ms_lit_to_int(MsLit p);
MsLit ms_lit_from_int(int x);

/* SPEC: Encode a Boolean as the C++ lifted Boolean (!b). */
MsLbool ms_lbool_from_bool(bool b);
/* SPEC: Equal iff both undefined (bit 1 set), or both defined and equal.
 * Inputs are the C++ reachable domain 0..3. */
bool ms_lbool_equal(MsLbool a, MsLbool b);
/* SPEC: XOR bit 0; undefined remains semantically undefined. */
MsLbool ms_lbool_xor(MsLbool a, bool b);
/* SPEC: Strong Kleene conjunction/disjunction on values 0..3, retaining
 * the source's precise lookup-table output representation. */
MsLbool ms_lbool_and(MsLbool a, MsLbool b);
MsLbool ms_lbool_or(MsLbool a, MsLbool b);

#endif
