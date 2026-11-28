#include "minisat_clause.h"

bool ms_clause_calc_abstraction(MsClause *c)
{
    if (!c->has_extra || c->learnt)
        return false;
    /* SimpSolver's private temporary unit starts with lit_Undef. Its source
     * abstraction is 1 << (var(lit_Undef)&31), namely unsigned bit 31. */
    if (c->literals.size == 1 && c->literals.data[0] == MS_LIT_UNDEF.x) {
        c->extra.abstraction = UINT32_C(1) << 31;
        return true;
    }
    uint32_t abstraction = 0;
    for (size_t i = 0; i < c->literals.size; ++i) {
        if (c->literals.data[i] < 0)
            return false;
        unsigned var = (unsigned)c->literals.data[i] >> 1;
        abstraction |= UINT32_C(1) << (var & 31);
    }
    c->extra.abstraction = abstraction;
    return true;
}

bool ms_clause_create(const MsIntVec *literals, bool use_extra, bool learnt,
                      MsClause *out)
{
    ms_vec_init(&out->literals);
    out->learnt = learnt;
    out->has_extra = use_extra;
    out->mark = 0;
    out->extra.abstraction = 0;
    out->extra.activity = MS_REALF_ZERO;
    for (size_t i = 0; i < literals->size; ++i)
        if (literals->data[i] < 0 && !(use_extra && !learnt && literals->size == 1 &&
                                      literals->data[i] == MS_LIT_UNDEF.x))
            return false;
    if (!ms_vec_copy(literals, &out->literals))
        return false;
    if (use_extra) {
        if (learnt)
            out->extra.activity = MS_REALF_ZERO;
        else
            return ms_clause_calc_abstraction(out);
    }
    return true;
}

bool ms_clause_subsumes(const MsClause *c, const MsClause *other, MsLit *out)
{
    /* Separate tests rather than one `||` chain: AutoCorres2 guard
     * simplification fails on the chain (isabelle/PLAN.md item 6). */
    if (c->learnt)
        return false;
    if (other->learnt)
        return false;
    if (!c->has_extra)
        return false;
    if (!other->has_extra)
        return false;
    if (other->literals.size < c->literals.size ||
        (c->extra.abstraction & ~other->extra.abstraction) != 0) {
        *out = MS_LIT_ERROR;
        return true;
    }
    MsLit result = MS_LIT_UNDEF;
    for (size_t i = 0; i < c->literals.size; ++i) {
        MsLit p = ms_lit_from_int(c->literals.data[i]);
        bool found = false;
        for (size_t j = 0; j < other->literals.size; ++j) {
            MsLit q = ms_lit_from_int(other->literals.data[j]);
            if (ms_lit_equal(p, q)) {
                found = true;
                break;
            } else if (result.x == MS_LIT_UNDEF.x &&
                       ms_lit_equal(p, ms_lit_neg(q))) {
                result = p;
                found = true;
                break;
            }
        }
        if (!found) {
            *out = MS_LIT_ERROR;
            return true;
        }
    }
    *out = result;
    return true;
}

bool ms_clause_strengthen(MsClause *c, MsLit p)
{
    if (!c->has_extra || c->learnt)
        return false;
    size_t j = 0;
    while (j < c->literals.size && c->literals.data[j] != p.x)
        ++j;
    if (j == c->literals.size)
        return false;
    for (; j + 1 < c->literals.size; ++j)
        c->literals.data[j] = c->literals.data[j + 1];
    --c->literals.size;
    return ms_clause_calc_abstraction(c);
}

void ms_clause_release(MsClause *c)
{
    ms_vec_clear(&c->literals, true);
}
