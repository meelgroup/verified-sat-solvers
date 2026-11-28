/* Float unit interface of the C port. Every double/float operation of the
 * solver (core/Solver.cc heuristics, mtl/Alg random helpers) is a pure value
 * operation declared here; callers see IEEE-754 values only as opaque bit
 * patterns. The implementation (minisat_real.c) is outside the verified
 * boundary: no pointers, no memory accesses, no globals. Each operation is
 * a single C expression over the decoded values, so rounding and the selected
 * compiler's floating contraction match the source expression it replaces.
 * Original license: ../LICENSE. */
#ifndef MINISAT_C_REAL_H
#define MINISAT_C_REAL_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* IEEE-754 binary64 (C double) and binary32 (C float) bit patterns. */
typedef struct MsReal { uint64_t bits; } MsReal;
typedef struct MsRealF { uint32_t bits; } MsRealF;
/* Checked truncating conversion results: value is meaningful iff ok. */
typedef struct MsRealInt { bool ok; int value; } MsRealInt;
typedef struct MsRealSize { bool ok; size_t value; } MsRealSize;

/* Exact bit patterns of the C literals named in each comment
 * (round-to-nearest decimal conversion / constant folding). */
#define MS_REAL_ZERO ((MsReal){UINT64_C(0x0000000000000000)})       /* 0.0 */
#define MS_REAL_ONE ((MsReal){UINT64_C(0x3FF0000000000000)})        /* 1.0 */
#define MS_REAL_TWO ((MsReal){UINT64_C(0x4000000000000000)})        /* 2.0 */
#define MS_REAL_HUNDRED ((MsReal){UINT64_C(0x4059000000000000)})    /* 100.0 */
#define MS_REAL_HALF ((MsReal){UINT64_C(0x3FE0000000000000)})       /* 0.5 */
#define MS_REAL_0_2 ((MsReal){UINT64_C(0x3FC999999999999A)})        /* 0.20 */
#define MS_REAL_0_95 ((MsReal){UINT64_C(0x3FEE666666666666)})       /* 0.95 */
#define MS_REAL_0_999 ((MsReal){UINT64_C(0x3FEFF7CED916872B)})      /* 0.999 */
#define MS_REAL_ONE_THIRD ((MsReal){UINT64_C(0x3FD5555555555555)})  /* 1.0 / 3.0 */
#define MS_REAL_1_1 ((MsReal){UINT64_C(0x3FF199999999999A)})        /* 1.1 */
#define MS_REAL_1_5 ((MsReal){UINT64_C(0x3FF8000000000000)})        /* 1.5 */
#define MS_REAL_1E_5 ((MsReal){UINT64_C(0x3EE4F8B588E368F1)})       /* 0.00001 */
#define MS_REAL_1E20 ((MsReal){UINT64_C(0x4415AF1D78B58C40)})       /* 1e20 */
#define MS_REAL_1E_20 ((MsReal){UINT64_C(0x3BC79CA10C924223)})      /* 1e-20 */
#define MS_REAL_1E100 ((MsReal){UINT64_C(0x54B249AD2594C37D)})      /* 1e100 */
#define MS_REAL_1E_100 ((MsReal){UINT64_C(0x2B2BFF2EE48E0530)})     /* 1e-100 */
#define MS_REAL_SEED_INIT ((MsReal){UINT64_C(0x4195D9C3F4000000)})  /* 91648253 */
#define MS_REAL_RAND_MUL ((MsReal){UINT64_C(0x413534E400000000)})   /* 1389796.0 */
#define MS_REAL_RAND_MOD ((MsReal){UINT64_C(0x41DFFFFFFFC00000)})   /* 2147483647.0 */
#define MS_REAL_RAND_SEED_MAX ((MsReal){UINT64_C(0x43CFFFFFFF800000)}) /* 2147483647.0 * 2147483647.0 */
#define MS_REALF_ZERO ((MsRealF){UINT32_C(0x00000000)})             /* 0.0f */

/* "MODIFIES:" (empty) is the AutoCorres2 C-parser annotation stating that a
 * bodiless function writes no global or heap state (trusted; see the float
 * unit contract above); it lets these calls appear inside expressions.
 * The C compiler ignores it. */
/* SPEC: IEEE double a+b, a-b, a*b, a/b (round to nearest). */
/** MODIFIES: */ MsReal ms_real_add(MsReal a, MsReal b);
/** MODIFIES: */ MsReal ms_real_sub(MsReal a, MsReal b);
/** MODIFIES: */ MsReal ms_real_mul(MsReal a, MsReal b);
/** MODIFIES: */ MsReal ms_real_div(MsReal a, MsReal b);
/* SPEC: The single source expressions a + b * c and a - b * c, compiled
 * like the source (the selected target may contract them to one fused
 * multiply-add); not equivalent to composing add/sub with mul. */
/** MODIFIES: */ MsReal ms_real_add_mul(MsReal a, MsReal b, MsReal c);
/** MODIFIES: */ MsReal ms_real_sub_mul(MsReal a, MsReal b, MsReal c);
/* SPEC: Native libm pow(base, exponent). */
/** MODIFIES: */ MsReal ms_real_pow(MsReal base, MsReal exponent);
/* SPEC: IEEE ordered comparisons a<b, a>b, a<=b, a>=b (false on NaN). */
/** MODIFIES: */ bool ms_real_lt(MsReal a, MsReal b);
/** MODIFIES: */ bool ms_real_gt(MsReal a, MsReal b);
/** MODIFIES: */ bool ms_real_le(MsReal a, MsReal b);
/** MODIFIES: */ bool ms_real_ge(MsReal a, MsReal b);
/* SPEC: C conversions (double)x from int, size_t and uint64_t. */
/** MODIFIES: */ MsReal ms_real_from_int(int x);
/** MODIFIES: */ MsReal ms_real_from_size(size_t x);
/** MODIFIES: */ MsReal ms_real_from_uint64(uint64_t x);
/* SPEC: ok iff INT_MIN <= x < (double)INT_MAX + 1 (false on NaN); then value
 * is the C truncation (int)x. Callers add tighter lower bounds separately. */
/** MODIFIES: */ MsRealInt ms_real_to_int(MsReal x);
/* SPEC: ok iff 0 <= x < (double)SIZE_MAX + 1 (false on NaN); then value is
 * the C truncation (size_t)x. */
/** MODIFIES: */ MsRealSize ms_real_to_size(MsReal x);
/* SPEC: C conversions (double)f (exact) and (float)d (round to nearest). */
/** MODIFIES: */ MsReal ms_real_from_realf(MsRealF x);
/** MODIFIES: */ MsRealF ms_realf_from_real(MsReal x);
/* SPEC: IEEE float comparison a<b (false on NaN). */
/** MODIFIES: */ bool ms_realf_lt(MsRealF a, MsRealF b);
#endif
