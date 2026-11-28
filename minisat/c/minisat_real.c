/* Float unit implementation; see minisat_real.h. Outside the verified
 * boundary. Bit patterns are decoded with memcpy (no aliasing assumptions).
 * Original license: ../LICENSE. */
#include "minisat_real_native.h"
#include <limits.h>
#include <math.h>
#include <string.h>

double ms_real_to_double(MsReal x) { double out; memcpy(&out, &x.bits, sizeof out); return out; }
MsReal ms_real_of_double(double x) { MsReal out; memcpy(&out.bits, &x, sizeof x); return out; }
float ms_realf_to_float(MsRealF x) { float out; memcpy(&out, &x.bits, sizeof out); return out; }
MsRealF ms_realf_of_float(float x) { MsRealF out; memcpy(&out.bits, &x, sizeof x); return out; }

#define D(x) ms_real_to_double(x)
#define R(x) ms_real_of_double(x)

MsReal ms_real_add(MsReal a, MsReal b) { return R(D(a) + D(b)); }
MsReal ms_real_sub(MsReal a, MsReal b) { return R(D(a) - D(b)); }
MsReal ms_real_mul(MsReal a, MsReal b) { return R(D(a) * D(b)); }
MsReal ms_real_div(MsReal a, MsReal b) { return R(D(a) / D(b)); }
/* One expression each, as in the source, so contraction is unchanged. */
MsReal ms_real_add_mul(MsReal a, MsReal b, MsReal c)
{
    double x = D(a), y = D(b), z = D(c);
    return R(x + y * z);
}
MsReal ms_real_sub_mul(MsReal a, MsReal b, MsReal c)
{
    double x = D(a), y = D(b), z = D(c);
    return R(x - y * z);
}
MsReal ms_real_pow(MsReal base, MsReal exponent) { return R(pow(D(base), D(exponent))); }
bool ms_real_lt(MsReal a, MsReal b) { return D(a) < D(b); }
bool ms_real_gt(MsReal a, MsReal b) { return D(a) > D(b); }
bool ms_real_le(MsReal a, MsReal b) { return D(a) <= D(b); }
bool ms_real_ge(MsReal a, MsReal b) { return D(a) >= D(b); }
MsReal ms_real_from_int(int x) { return R((double)x); }
MsReal ms_real_from_size(size_t x) { return R((double)x); }
MsReal ms_real_from_uint64(uint64_t x) { return R((double)x); }
MsRealInt ms_real_to_int(MsReal x)
{
    double y = D(x);
    MsRealInt out = { y >= INT_MIN && y < (double)INT_MAX + 1.0, 0 };
    if (out.ok) out.value = (int)y;
    return out;
}
MsRealSize ms_real_to_size(MsReal x)
{
    double y = D(x);
    MsRealSize out = { y >= 0 && y < (double)SIZE_MAX + 1.0, 0 };
    if (out.ok) out.value = (size_t)y;
    return out;
}
MsReal ms_real_from_realf(MsRealF x) { return R((double)ms_realf_to_float(x)); }
MsRealF ms_realf_from_real(MsReal x) { return ms_realf_of_float((float)D(x)); }
bool ms_realf_lt(MsRealF a, MsRealF b) { return ms_realf_to_float(a) < ms_realf_to_float(b); }
#undef D
#undef R
