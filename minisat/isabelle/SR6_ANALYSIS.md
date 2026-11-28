# SR6: root cause, reachability and proposed C-port fix

Status: **applied as A14** (see `SIMP_PLAN.md` and `verification/TRUST.md`).
The text below is the original analysis. When it was written, the fix was a
proposal only and `c/` was unchanged. Inputs: `simp/SimpSolver.cc` (sha256 `50b99e20…4df4e5`,
read-only) and `c/minisat_simp.c` at `bcef807` (sha256 `6a0cbe82…5ef4ddd`).
All runs were native clang builds in the session scratchpad. Isabelle was not
run.

## 1. Summary

- **The interrupt does not cause SR6.** It is an upstream MiniSat 2.2 bug in
  the `use_rcheck` path, made visible by incremental use.
- `SimpSolver::addClause_` drops a clause when `implied(ps)` holds
  (`simp/SimpSolver.cc:144`). `implied` runs `propagate()` over all watchers,
  and those include the **learnt clauses**.
- When `addClause_` adds a resolvent inside `eliminateVar`, or a user clause
  after a search, the clause can be dropped although only `cur ∪ learnts`
  implies it, where `cur` is the live original clauses.
- `eliminateVar` later eliminates a variable of the learnt clause that
  justified the drop. Elimination and `extendModel` use `occurs` and
  `elimclauses` only, and both ignore learnts. The dropped clause is then
  missing from both `cur` and `elimclauses`, so the reconstructed model can
  violate the input formula.
- In terms of `SIMP_PLAN.md`, the rcheck drop breaks **I2**
  (`M ⊨ cur ⟶ ext E M ⊨ F`). The drop is justified by `F ⊨ C`, but not by
  `cur ⊨ C`.
- The port reproduces the bug exactly, at old `c/` and at `bcef807`.

## 2. Role of the interrupt in the reported pairs (214,3) and (1438,23)

Both pairs have `use_rcheck = 1`, `use_asymm = 0` and `use_elim = 1`, with
frozen variable 6. The sequence runs as follows.

1. **solve 1 (simp).** The interrupt fires at the k-th loop-head check in
   `backwardSubsumptionCheck`. The queue is dropped, `eliminate` clears
   `elim_heap`, and search returns `l_Undef` at once, with no learnts.
2. **solve 2 (simp).** `n_touched = 0`, the trail is empty and the heap is
   empty, so `eliminate` does nothing. Search returns SAT and the model is
   correct. Search leaves **learnt clauses and new root units** behind.
   - 214: learnt `(¬x6 ∨ ¬x7)`, trail `x0 ¬x2 x3`.
   - 1438: learnt `(¬x1 ∨ ¬x5)`, trail `x0 x2 x3`.
3. **solve 3 (simp, turn-off).** The root units start dummy-unit passes. The
   resulting `removeClause` and `strengthenClause` calls run
   `updateElimHeap`, which puts variables back in the heap. Elimination then
   runs **while learnts exist**.
   - 1438: `ELIM x4` builds the resolvent `(¬x5 ∨ ¬x6 ∨ ¬x1)`.
     `RCHECK DROPPED`, implied by the learnt `(¬x1 ∨ ¬x5)`.
     `ELIM x1` follows with occurrences `{(¬x5 ∨ x1)}` only, so x1 gets the
     default unit `x1`, and then `ELIM x5`. The reconstructed model sets
     x1 = x5 = x6 = T and x4 = F, which violates `(x4 ∨ ¬x5)`,
     `(x4 ∨ ¬x6)` and `(¬x1 ∨ x4 ∨ ¬x5 ∨ ¬x7)`.
   - 214: `ELIM x5` builds `(¬x7 ∨ ¬x6 ∨ ¬x4 ∨ x1)`, dropped by the learnt
     `(¬x6 ∨ ¬x7)`. `x1`, `x4` and `x7` are eliminated after it. The result
     violates `(x5 ∨ ¬x0 ∨ ¬x7)` and `(x5 ∨ ¬x3 ∨ x1)`.

The interrupt's only effect is to postpone elimination until after a search.
With `use_rcheck` forced off, the same (sample, k) pairs are sound. With the
guard from §5 applied to a scratch copy of the source, they are also sound.

## 3. Minimal trace (no interrupt, plain API)

Formula, 4 variables:
`F = (x0 ∨ ¬x2) (¬x3 ∨ ¬x0) (x3 ∨ x1 ∨ x2) (x3 ∨ ¬x1 ∨ x0)`.
F is satisfiable, for example with x0 = T and x3 = F.

Configuration: `use_rcheck = true` and `use_asymm = false`. Everything else
is default, plus `restart_first = 2` and both garbage fractions set to 0,
which do not matter here.

```
addClause (4 clauses); solveLimited([], do_simp=false)          -> SAT; learnts: (x3 ∨ x0)
solveLimited([], do_simp=true, turn_off=true):
  ELIM x1  occ = {(x3 ∨ x1 ∨ x2), (¬x1 ∨ x3 ∨ x0)}  resolvent (x0 ∨ x3 ∨ x2)
           RCHECK DROPPED (x0 ∨ x3 ∨ x2)   -- implied only via learnt (x3 ∨ x0)
  ELIM x2  occ = {(¬x2 ∨ x0)}      (pure: no resolvents)
  ELIM x3  occ = {(¬x0 ∨ ¬x3)}     (pure)
  ELIM x0  occ = {}                (cur is now empty)
  elimclauses = [x1 x3 x2 |3] [¬x1|1] [¬x2|1] [¬x3|1] [¬x0|1]
  extendModel (reverse): x0:=F, x3:=F, x2:=F, x1:=F, then (x1∨x3∨x2) forces x1:=T
  -> SAT, model x0=F x1=T x2=F x3=F, violating (x3 ∨ ¬x1 ∨ x0)
```

If the resolvent is kept, x2 elimination produces `(x0 ∨ x3)`. Together with
`(¬x0 ∨ ¬x3)` this gives a correct reconstruction. That is what the fixed
port does.

## 4. Reachability

**Under the planned theorem shape: unreachable.** That shape is
`init; new_var*; add_clause*; one solve_limited; release`, with the
interrupt hook as in `hook_ok`.

- Learnt clauses are created only by `search` (`analyze`). Neither
  `ms_simp_implied`, `asymm` nor `eliminate` adds learnts.
- In a single call `ms_simp_solve` runs `ms_simp_eliminate` **before**
  `ms_solver_solve` (`c/minisat_simp.c:946-950`), and nothing eliminates after
  search in that call.
- So `base.learnts.size == 0` holds at every `ms_simp_add_clause` before the
  call, and throughout `eliminate` inside it. Every rcheck drop is therefore
  justified by `cur` plus root units derived from `cur`.
- This holds whatever the interrupt hook does, and with A11's sticky
  `asynch_interrupt` after a bwdsub interrupt. An interrupted eliminate is
  followed only by search, `extend_model` and return.
- Independently, the planned theorem assumes the default configuration, and
  `ms_simp_init` sets `use_rcheck = false` (`c/minisat_simp.c:51`). The CLI
  shape (`eliminate(turn_off)`, then one solve) is unaffected for the same
  reason.
- If rcheck is admitted later (item "5i"), the rcheck step lemma needs the
  side condition `learnts = []`. The invariant "no learnts before the first
  search" gives it: it holds after init and is preserved by `add_clause` and
  `eliminate`.

**Reachable in the port through the multi-call API.** Two
`ms_simp_solve_limited` calls with `use_rcheck = 1` are enough: §3 has the
first with `simplify = 0` and the second with `simplify = 1`. Another way is
a solve, then `add_clause` of a clause implied through learnts, then a
simplifying solve. The original (sample, k) pairs are a third way. This
contradicts no planned theorem, but any future incremental (multi-solve)
theorem with rcheck would be false for the unpatched code.

## 5. Proposed C-port fix (one condition)

In `ms_simp_add_clause` (`c/minisat_simp.c:193`):

```diff
-    if (solver->use_rcheck) {
+    /* SR6: the rcheck test propagates over learnt clauses too; a clause
+       implied only with their help must not be dropped, since a later
+       elimination ignores learnt clauses. */
+    if (solver->use_rcheck && base->learnts.size == 0) {
         bool implied;
         if (!ms_simp_implied(solver, literals, &implied)) return false;
```

- **When behaviour changes.** Behaviour is identical to the source whenever
  no learnt clause exists. That covers every single-call trace, every CLI
  trace and every trace with rcheck off. Otherwise, when rcheck is on and
  learnts exist, the port skips the implication test. The clause is then
  added normally, and the `propagations` counter differs because no test
  propagation runs. That is exactly the faulty path.
- **Why it is sound.** With no learnts, `propagate` uses only watchers of
  live original clauses (lazily detached watchers are cleaned on lookup). It
  also uses root units, and those are on non-eliminated variables or occur in
  no `cur` clause. So a dropped `C` satisfies `cur ∧ units ⊨ C`, and I2 is
  preserved.
- **Alternatives rejected.**
  - (a) An `implied` that propagates over original clauses only: this needs a
    second propagation routine, which is a much larger change.
  - (b) Deleting all learnts on entry to `eliminate`: this changes search
    behaviour on many non-buggy paths.
  - (c) Leaving the code as it is and adding a hypothesis: this is
    acceptable for the planned theorem (see §4), but leaves the incremental
    API unsound.
- **Trust bookkeeping.** Record the change as deviation **A14** in
  `SIMP_PLAN.md` and `verification/TRUST.md`, in the same style as A11, and
  close SR6 there. This note does not edit those files.

## 6. Differential regression test

### 6.1 Reference patch for the lockstep test

`tests/simp_solve_differential.cc` does exercise rcheck with learnts present.
With the fixed port and the unmodified source it fails at
`solver_reference.h:83` (`ref.propagations == port.propagations`). The
reference must therefore carry the same one-condition patch. The original
stays read-only: extend `scripts/prepare_reference.py` to write
`build/reference/simp/SimpSolver.cc` with an exact-count replacement:

```python
simp = (root / "simp/SimpSolver.cc").read_text()
old = "    if (use_rcheck && implied(ps))"
assert simp.count(old) == 1
simp = simp.replace(old, "    if (use_rcheck && learnts.size() == 0 && implied(ps))")  # A14 / SR6
(root / "build/reference/simp").mkdir(parents=True, exist_ok=True)
(root / "build/reference/simp/SimpSolver.cc").write_text(simp)
```

In `scripts/check_simp_solve.sh`, compile `build/reference/simp/SimpSolver.cc`
in place of `simp/SimpSolver.cc`. Its `#include "simp/SimpSolver.h"` still
resolves to the original header through `-I.`.

Verified in the scratchpad with a non-sanitizer build:

| Port | Reference | Test | Result |
| --- | --- | --- | --- |
| fixed | patched | `simp_solve_differential` | passes; `A11 sweep: 506 bwdsub interrupts (449 with pending dummy passes), 416 SAT / 549 UNSAT re-solves sound` |
| fixed | original | `simp_solve_differential` | fails at the propagations assertion (expected) |
| fixed | original or patched | `simp_components_differential`, `simp_state_differential` | both pass, so those scripts can keep the original source |

The CI scripts should still be re-run with ASan and UBSan once the fix is
applied.

### 6.2 New regression test (`tests/sr6_regression.cc`)

The test drives the source and the port in lockstep on the §3 instance. It
asserts equal results, and exits nonzero if the port's model violates F. It
also prints whether the unpatched source violates F, which documents that the
test reaches the faulty path. It relies on `assert` side effects, so build it
without `NDEBUG`, as the other tests are built.

```cpp
// SR6 regression: use_rcheck + learnt clauses + later variable elimination.
// Sequence (no interrupt): add 4 clauses, solve without simplification
// (search learns x0|x3), then solve with simplification (turn-off).
#include <cassert>
#include <cstdio>
#include <vector>
#include "simp/SimpSolver.h"
extern "C" {
#include "c/minisat_simp.h"
#include "c/minisat_real_native.h"
}
typedef std::vector<std::vector<int> > CNF;   // literal = 2*var + sign
static bool clause_true(unsigned a, const std::vector<int>& c)
{ for (size_t i = 0; i < c.size(); ++i) if (((a >> (c[i]/2)) & 1) != (unsigned)(c[i]&1)) return true; return false; }
static bool models(unsigned a, const CNF& f)
{ for (size_t i = 0; i < f.size(); ++i) if (!clause_true(a, f[i])) return false; return true; }
int main()
{
    const int nv = 4;
    const CNF f = {{0, 5}, {7, 1}, {6, 2, 4}, {6, 3, 0}};  // (x0|~x2)(~x3|~x0)(x3|x1|x2)(x3|~x1|x0)
    bool satisfiable = false;
    for (unsigned a = 0; a < (1u << nv); ++a) satisfiable = satisfiable || models(a, f);
    assert(satisfiable);
    Minisat::SimpSolver ref; ref.verbosity = 0; ref.use_rcheck = true; ref.use_asymm = false;
    ref.restart_first = 2; ref.simp_garbage_frac = 0; ref.garbage_frac = 0;
    MsSimpSolver port; assert(ms_simp_init(&port));
    port.use_rcheck = true; port.use_asymm = false; port.base.restart_first = 2;
    port.simp_garbage_frac = ms_real_of_double(0); port.base.garbage_frac = ms_real_of_double(0);
    for (int i = 0; i < nv; ++i) { int v; assert(ms_simp_new_var(&port, true, true, &v)); assert(ref.newVar() == v); }
    for (size_t i = 0; i < f.size(); ++i) {
        Minisat::vec<Minisat::Lit> ls; MsIntVec pl; ms_vec_init(&pl);
        for (size_t j = 0; j < f[i].size(); ++j) { ls.push(Minisat::toLit(f[i][j])); assert(ms_vec_push(&pl, f[i][j])); }
        bool acc; assert(ms_simp_add_clause(&port, &pl, &acc) && acc == ref.addClause_(ls));
        ms_vec_clear(&pl, true);
    }
    MsIntVec none; ms_vec_init(&none); MsLbool pr;
    Minisat::lbool r = ref.solveLimited(Minisat::vec<Minisat::Lit>(), false, false);
    assert(ms_simp_solve_limited(&port, &none, false, false, &pr) && pr.value == Minisat::toInt(r));
    std::printf("solve 1 (no simp): %d, learnts: src %d port %zu\n", Minisat::toInt(r), ref.nLearnts(), port.base.learnts.size);
    r = ref.solveLimited(Minisat::vec<Minisat::Lit>(), true, true);
    assert(ms_simp_solve_limited(&port, &none, true, true, &pr));
    std::printf("solve 2 (simp, turn-off): src %d port %d\n", Minisat::toInt(r), pr.value);
    unsigned sa = 0, pa = 0;
    for (int v = 0; v < nv; ++v) {
        if (ref.model[v] == (Minisat::lbool((uint8_t)0))) sa |= 1u << v;   // l_True
        if (port.base.model.data[v] == 0) pa |= 1u << v;                   // port: 0 = true
    }
    bool src_ok = Minisat::toInt(r) != 0 || models(sa, f), port_ok = pr.value != 0 || models(pa, f);
    std::printf("source model %s, port model %s\n", src_ok ? "ok" : "VIOLATES F", port_ok ? "ok" : "VIOLATES F");
    ms_vec_clear(&none, true); ms_simp_release(&port);
    return port_ok ? 0 : 1;
}
```

Build it like `check_simp_solve.sh`, with
`-Ibuild/reference -I. -Wno-reserved-user-defined-literal`, the original
`simp/SimpSolver.cc`, `core/Solver.cc`, `utils/Options.cc` and the `c/`
component objects.

| Port | Output | Exit |
| --- | --- | --- |
| at `bcef807` | `source model VIOLATES F, port model VIOLATES F` | 1 |
| with the §5 fix | `source model VIOLATES F, port model ok` | 0 |

## 7. Supporting evidence

- **Source-level fuzz.** This used a scratch copy of `SimpSolver.cc` with the
  guard switchable at run time. Each run covered 3,000,000 random incremental
  traces: 4 to 8 variables, 1 to 4 rounds of adding clauses and solving,
  random simp/turn-off/asymm/rcheck/elim/grow/limits, optional bwdsub
  interrupts, and every result checked against a truth table.
  - Without the guard: 106 unsound SAT models with interrupts, and 123 with
    interrupts disabled.
  - With the guard: 0 in both runs.
  - UNSAT was always sound, with or without the guard: 115k and 108k UNSAT
    results.
- **Root cause confirmed.** In every failing trace the drop happens with
  `learnts.size() > 0`, as the instrumented `RCHECK DROPPED` lines show.
  Disabling rcheck alone removes the failures.
- **Scratch harnesses.** These are ephemeral, under the session scratchpad
  `sr6/`:
  - `drv.cc`: replays the `prepare()` generator, with mode 0 for the
    interrupt, 1 for none, 2 for adds after a solve, and 3 for a solve without
    simp first;
  - `fuzz.cc` / `fuzz2.cc`;
  - `SimpSolver_tr.cc`: the tracing copy;
  - `fix/minisat_simp.c`;
  - `ref/simp/SimpSolver.cc`.
