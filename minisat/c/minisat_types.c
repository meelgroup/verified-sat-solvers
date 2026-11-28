/* Mechanical primitive port, with a checked literal-construction boundary.
 * Source: core/SolverTypes.h. Original license: ../LICENSE.
 */
#include "minisat_types.h"
#include <limits.h>

bool ms_mk_lit(int var, bool sign, MsLit *out)
{
    if (var < 0 || var > (INT_MAX - (int)sign) / 2)
        return false;
    out->x = var + var + (int)sign;
    return true;
}

int ms_wrap_int(uint32_t x)
{
    if (x <= (uint32_t)INT_MAX)
        return (int)x;
    return (int)(x - UINT32_C(2147483648)) - INT_MAX - 1;
}

MsLit ms_lit_neg(MsLit p) { MsLit q = {p.x ^ 1}; return q; }
MsLit ms_lit_xor(MsLit p, bool b) { MsLit q = {p.x ^ (int)b}; return q; }
bool ms_lit_equal(MsLit p, MsLit q) { return p.x == q.x; }
bool ms_lit_less(MsLit p, MsLit q) { return p.x < q.x; }
bool ms_lit_sign(MsLit p) { return (p.x & 1) != 0; }
int ms_lit_var(MsLit p) { return p.x >> 1; }
int ms_lit_to_int(MsLit p) { return p.x; }
MsLit ms_lit_from_int(int x) { MsLit p = {x}; return p; }

MsLbool ms_lbool_from_bool(bool b) { MsLbool a = {(uint8_t)!b}; return a; }
bool ms_lbool_equal(MsLbool a, MsLbool b)
{
    return ((b.value & 2) & (a.value & 2)) |
           (!(b.value & 2) & (a.value == b.value));
}
MsLbool ms_lbool_xor(MsLbool a, bool b)
{
    MsLbool c = {(uint8_t)(a.value ^ (uint8_t)b)};
    return c;
}
MsLbool ms_lbool_and(MsLbool a, MsLbool b)
{
    unsigned sel = ((unsigned)a.value << 1) | ((unsigned)b.value << 3);
    MsLbool c = {(uint8_t)((UINT32_C(0xF7F755F4) >> sel) & 3)};
    return c;
}
MsLbool ms_lbool_or(MsLbool a, MsLbool b)
{
    unsigned sel = ((unsigned)a.value << 1) | ((unsigned)b.value << 3);
    MsLbool c = {(uint8_t)((UINT32_C(0xFCFCF400) >> sel) & 3)};
    return c;
}
