/* Float-unit checks: every named constant has the exact bit pattern of the C
 * literal it replaces, and each operation agrees bitwise with the native C
 * expression on sampled values (including the contracted a +/- b*c forms). */
#include "../c/minisat_real_native.h"
#include <assert.h>
#include <limits.h>
#include <math.h>
#include <stdint.h>
#include <string.h>

static uint64_t bits(double x) { uint64_t b; memcpy(&b, &x, sizeof b); return b; }
static void same(MsReal a, double b) { assert(a.bits == bits(b) || (isnan(b) && isnan(ms_real_to_double(a)))); }

int main(void)
{
    same(MS_REAL_ZERO, 0.0); same(MS_REAL_ONE, 1.0); same(MS_REAL_TWO, 2.0);
    same(MS_REAL_HUNDRED, 100.0); same(MS_REAL_HALF, 0.5); same(MS_REAL_0_2, 0.20);
    same(MS_REAL_0_95, 0.95); same(MS_REAL_0_999, 0.999); same(MS_REAL_ONE_THIRD, 1.0 / 3.0);
    same(MS_REAL_1_1, 1.1); same(MS_REAL_1_5, 1.5); same(MS_REAL_1E_5, 0.00001);
    same(MS_REAL_1E20, 1e20); same(MS_REAL_1E_20, 1e-20); same(MS_REAL_1E100, 1e100);
    same(MS_REAL_1E_100, 1e-100); same(MS_REAL_SEED_INIT, 91648253);
    same(MS_REAL_RAND_MUL, 1389796.0); same(MS_REAL_RAND_MOD, 2147483647.0);
    same(MS_REAL_RAND_SEED_MAX, 2147483647.0 * 2147483647.0);
    assert(ms_realf_to_float(MS_REALF_ZERO) == 0.0f && !signbit(ms_realf_to_float(MS_REALF_ZERO)));
    const double samples[] = {0.0, -0.0, 1.0, 0.95, 1.0 / 3.0, 1e-100, 1e100, 1e20, 3.5e38,
                              2147483647.0, 2147483648.0, -2147483648.0, -2147483649.0,
                              91648253.0, 1e300, INFINITY, -INFINITY, NAN};
    const size_t n = sizeof samples / sizeof samples[0];
    for (size_t i = 0; i < n; ++i) {
        double x = samples[i];
        MsReal a = ms_real_of_double(x);
        assert(ms_real_to_double(a) == x || isnan(x));
        float f = (float)x;
        assert(ms_realf_from_real(a).bits == ms_realf_of_float(f).bits);
        same(ms_real_from_realf(ms_realf_of_float(f)), (double)f);
        MsRealInt k = ms_real_to_int(a);
        assert(k.ok == (x >= INT_MIN && x < (double)INT_MAX + 1.0));
        if (k.ok) assert(k.value == (int)x);
        MsRealSize z = ms_real_to_size(a);
        assert(z.ok == (x >= 0 && x < (double)SIZE_MAX + 1.0));
        if (z.ok) assert(z.value == (size_t)x);
        for (size_t j = 0; j < n; ++j) {
            double y = samples[j];
            MsReal b = ms_real_of_double(y);
            same(ms_real_add(a, b), x + y); same(ms_real_sub(a, b), x - y);
            same(ms_real_mul(a, b), x * y); same(ms_real_div(a, b), x / y);
            same(ms_real_pow(a, b), pow(x, y));
            assert(ms_real_lt(a, b) == (x < y) && ms_real_gt(a, b) == (x > y));
            assert(ms_real_le(a, b) == (x <= y) && ms_real_ge(a, b) == (x >= y));
            assert(ms_realf_lt(ms_realf_of_float((float)x), ms_realf_of_float((float)y)) == ((float)x < (float)y));
            for (size_t k2 = 0; k2 < n; ++k2) {
                double w = samples[k2], acc = w;
                MsReal c = ms_real_of_double(w);
                acc += x * y; same(ms_real_add_mul(c, a, b), acc);
                acc = w; acc -= x * y; same(ms_real_sub_mul(c, a, b), acc);
            }
        }
    }
    for (int i = 0; i < 6; ++i) { same(ms_real_from_int(INT_MAX - i), (double)(INT_MAX - i)); same(ms_real_from_int(INT_MIN + i), (double)(INT_MIN + i)); }
    same(ms_real_from_size(SIZE_MAX), (double)SIZE_MAX);
    same(ms_real_from_uint64(UINT64_MAX - 1), (double)(UINT64_MAX - 1));
    /* A contracted source expression must be reproduced, not composed. */
    double seed = 1e12 * 1389796.0, q = (double)(int)(seed / 2147483647.0);
    double expected = seed; expected -= q * 2147483647.0;
    same(ms_real_sub_mul(ms_real_of_double(seed), ms_real_of_double(q), MS_REAL_RAND_MOD), expected);
    return 0;
}
