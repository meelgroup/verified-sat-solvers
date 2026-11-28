/* Native boundary of the float unit: conversions between opaque bit patterns
 * and C double/float. Only the CLI, reporting unit and tests use these;
 * solver translation units must not include this header. ../LICENSE. */
#ifndef MINISAT_C_REAL_NATIVE_H
#define MINISAT_C_REAL_NATIVE_H
#include "minisat_real.h"

/* SPEC: Reinterpret IEEE bit patterns as/from native double and float. */
double ms_real_to_double(MsReal x);
MsReal ms_real_of_double(double x);
float ms_realf_to_float(MsRealF x);
MsRealF ms_realf_of_float(float x);
#endif
