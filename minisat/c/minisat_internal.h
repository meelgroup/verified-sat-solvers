#ifndef MINISAT_C_INTERNAL_H
#define MINISAT_C_INTERNAL_H
#include "minisat_solver.h"

/* AutoCorres2 resolves function-pointer calls in a closed world: a
 * verification translation unit names the possible targets of the solver
 * hooks by defining MS_INTERRUPT_HOOK_CALLEES / MS_COLLECT_HOOK_CALLEES.
 * No effect otherwise. */
#ifdef MS_INTERRUPT_HOOK_CALLEES
#define MS_INTERRUPT_HOOK_CALL [[calls(MS_INTERRUPT_HOOK_CALLEES)]]
#else
#define MS_INTERRUPT_HOOK_CALL
#endif
#ifdef MS_COLLECT_HOOK_CALLEES
#define MS_COLLECT_HOOK_CALL [[calls(MS_COLLECT_HOOK_CALLEES)]]
#else
#define MS_COLLECT_HOOK_CALL
#endif

/* Holder for an int out-parameter of a callee. AutoCorres2 cannot abstract
 * an address-taken int local in the core unit (fresh signed-int stack pointer
 * bug, isabelle/PLAN.md item 6), but handles a struct local whose int field
 * is addressable. */
typedef struct MsIntSlot { int value; } MsIntSlot;

/* SPEC: Record a terminal component error; only release may follow. */
static inline bool solver_fail(MsSolver *solver)
{
    solver->failed = true;
    return false;
}
#endif
