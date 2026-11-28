# Source-verification trust inventory

## Isabelle/AutoCorres2 route (authoritative since 2026-11-19)

Status (2026-11-28): **core solver, simplifier (`c/minisat_simp.c`, default
configuration with turn-off) and C API wrappers (`c/minisat_api.c`) verified
end to end in Isabelle/AutoCorres2 (PIDE + batch build `MiniSat_AC2`).** The
overall C++ source verification remains **incomplete** solely on the explicit
boundary obligations listed under "Remaining obligations" below (notably
unproved C++ → C correspondence and CLI/DIMACS I/O; `isabelle/provenance.json`
keeps `source_verification_complete: false`). Plan and per-file proof logs:
`isabelle/PLAN.md`, `isabelle/SIMP_PLAN.md`; function-to-lemma map:
`verification/CATALOGUE.md`.

### Chain

```
upstream MiniSAT 2.2 C++ (removed from repo after C port + differential testing)
  --(behavioural correspondence: NOT proved; native differential tests + sanitizers,
      plus deliberate bugfix deviations A11 and A14 documented below)-->
C port (c/, core + simplifier + API files of isabelle/core/core_all.c.in)
  --(scripts/autocorres_preprocess.sh: clang -x c -E -P -C -nostdinc
      -I isabelle/c-stubs -I c -DMS_AUTOCORRES; trusted stub headers)-->
preprocessed TU isabelle/core/core.c (sha256 29be4908…fa811)
  --(AutoCorres2 C parser, StrictC -> Simpl; trusted frontend)-->
Simpl program (install_C_file in isabelle/core/Core_Abs.thy)
  --(AutoCorres2 abstraction L1/L2/HL/WA/TS; proof-producing, kernel-checked
      refinement from Simpl to the monadic functions <fn>')-->
monadic specs <fn>'
  --(Isabelle/HOL proofs, isabelle/core/*.thy, isabelle/theories/*.thy)-->
Top2.client_safe_and_sound_full
Simp_Top2.simp_client_safe_and_sound_full (in core_global_addresses)
Api_Access / Api_Add / Api_Solve C API wrapper specs
```

Pins: Isabelle2026; local AFP AutoCorres2 checkout `../isabelle/afp/thys`
(tree hash in `isabelle/provenance.json`, re-checked 2026-11-25); heap
`AutoCorres2_Main` built with `L4V_ARCH=ARM64` (clang target
`arm64-apple-darwin`, LP64); Apple clang 21.0.0. Hashes of every C source and
header of the TU, the stub headers and the preprocessing script:
`isabelle/core/README.md`. Session: `MiniSat_AC2` in `isabelle/ROOT`;
reproducible check: `sh scripts/check_isabelle.sh` (regenerates and
hash-checks `core.c`, builds, audits; logs `isabelle/build.log`,
`isabelle/audit.log`).

### Final theorems and their scope

`isabelle/core/Top2.thy` (all proved without `sorry`/`oops`/`axiomatization`;
`scripts/audit_isabelle.sh`):

- `client_safe_and_sound_full`. The *client* is a HOL composition of the
  AutoCorres2 abstractions of the C entry points (it is not parsed C):
  `ms_solver_init'`; `ms_solver_new_var' p 1 1` once per variable (n calls,
  each writing a caller-owned output cell); `ms_solver_add_clause'` once per
  clause (caller-owned `MsIntVec` holding the literal codes and a caller-owned
  `accepted` cell); `ms_solver_solve_limited'` with a caller-owned assumption
  vector holding `A` and a result cell; `ms_solver_release'`. A 0 return of
  any step stops the run with result 0. Under H1–H10 below, the run is a
  total `runs_to`: **no guard of the composed program fails** (memory safety
  and absence of undefined arithmetic in the AutoCorres2/Simpl semantics:
  every pointer access valid and typed, no signed overflow, no invalid
  free/realloc against the allocator contract) **and it terminates**.
  Moreover: only the solver struct, the caller region and blocks that were
  unallocated or free stack at the start are changed (`lframe`, `sfresh`);
  the result is 0 or 1; after release every block the solver owned is
  untyped (freed) and the struct is valid with `failed = 1`; if the result is
  1, the result cell holds a status: TRUE ⇒ `sat_under Cs A`, FALSE ⇒
  `¬ sat_under Cs A`, UNDEF ⇒ no claim; and on the state before release,
  `sound_result Cs A p out t` (TRUE: the solver's `model` vector has one
  entry per solver variable, and **every assignment that agrees with its assigned entries (value ≠ 2)
  satisfies every clause of `Cs` and every literal of `A`**) or, for result
  0, `Dead t p` (allocation/error state, solver marked failed; no SAT/UNSAT
  claim).
- `client_solve_sound_full`: the same run up to (excluding) release, with
  postcondition frame, `solver_rep`, and `(r = 0 ∧ Dead) ∨ (r = 1 ∧
  sound_result Cs A p out t)`.
- `unsat_no_assumptions : ¬ sat_under Cs [] ⟷ ¬ satisfiable Cs` (so with
  `A = []`, FALSE means the clause set is unsatisfiable).

`isabelle/core/Simp_Top2.thy`, `Api_Access.thy`, `Api_Add.thy`, `Api_Solve.thy`
(all proved without `sorry`/`oops`/`axiomatization`):

- `simp_client_safe_and_sound_full` (`in core_global_addresses`, discharging
  all hypotheses of `Simp_Top.shyps` including `elim_hyp_full`,
  `bsubv_hyp_holds`, `elim_fr_hyp_holds`, `solve_nd_hyp_holds`,
  `sfail_hyp_holds`, `elim_fn_distinct`, and `simp_collect_hook_nonnull`): the
  HOL composition `ms_simp_init'`; `n × ms_simp_new_var' q 1 1`;
  `sadd_clauses` (`ms_simp_add_clause'`, stopping early if `ok` becomes 0);
  `ms_simp_solve_limited' q av 1 1 out`; `ms_simp_release'`. Total `runs_to`
  (no guard failure, full termination); after release every block owned by the
  simplifier or base solver is untyped; on `Result 1`, `cres Cs A n (*out)
  (model)`:
  - TRUE (`MsLbool_C 0`): `total_model_ok Cs A n model` — **every** variable
    `0..<n` has a total Boolean value in `{0, 1}` (reconstructed via
    `ms_simp_extend_model'`), satisfying all clauses of `Cs` and all
    assumptions `A`;
  - FALSE (`MsLbool_C 1`): `¬ sat_under Cs A`;
  - UNDEF (`MsLbool_C 2`): no SAT/UNSAT claim;
  - `Result 0`: allocation/input/limit failure, no SAT/UNSAT claim, all live
    allocations still released cleanly by `ms_simp_release'`.
- `simp_client_solve_spec_full`, `sadd_solve_stage_full`, `ssolve_stage_full`:
  stage theorems before `ms_simp_release'`.
- `Api_Access.thy`, `Api_Add.thy`, `Api_Solve.thy`: total `runs_to`
  specifications for all 35 C API functions compiled into `core.c` (14
  accessors, 12 core/simp `add_*` wrappers + 3 helpers, and 6 core/simp
  `solve_*` wrappers with `in core_global_addresses` `_spec_full` corollaries).

Errors (allocation failure, invalid input codes, counter limits), budget
exhaustion/interrupt (UNDEF) and SAT/UNSAT are distinct outcomes; no error
path yields a SAT/UNSAT claim. Budgets are left at their `init` defaults
(off) and the interrupt/collect hooks are NULL (set by `ms_solver_init`, never
changed by the client).

### Hypotheses (comment block in `isabelle/core/Top.thy`)

- H1 `IS_VALID(MsSolver_C) s p`: the caller-allocated solver struct.
- H2 every output cell of `ms_solver_new_var` is a valid root `int` cell
  (one per call; `length qs = n`).
- H3 clause i is a caller-owned `MsIntVec` holding the C literal codes of
  `Cs!i` (code l: variable `l div 2`, negative iff l odd) and its own `bool`
  accepted cell, disjoint from it.
- H4 the assumption vector holds `A`.
- H5 the result cell is a valid root `MsLbool` cell.
- H6 struct, output cells, clause pieces, assumption-vector footprint and
  result cell are pairwise disjoint.
- H7 the caller region is allocated and not free stack.
- H8 `n < (INT_MAX - 1) div 2` (W0 bound; finding E1).
- H9 every literal has `lit_var l < n` (a negative code makes
  `ms_solver_add_clause` fail, giving result 0).
- H10 `|A| < 2^30` (finding S3: decision level stays below `INT_MAX - 1`).
- (H11 `search_hyp`, the search-loop contract of `Solve.thy`, is a
  hypothesis only of the `Top.thy` versions; `Top2.thy` discharges it by
  `search_hyp_full`, from `search_hyp_holds`/`conf_fail_hyp_holds`.)

### Trusted computing base (as itemised in `Top.thy`)

1. **Isabelle/HOL kernel** (Isabelle2026) and the AFP sessions it loads.
   The AutoCorres2 abstraction is proof-producing and therefore not trusted.
2. **C frontend**: the AutoCorres2 C parser (StrictC → Simpl) applied to
   `core.c`; the stub headers in `isabelle/c-stubs` and clang preprocessing
   (`scripts/autocorres_preprocess.sh`, recorded in `isabelle/provenance.json`
   and `isabelle/core/README.md`). Trusted parser annotations in the C port:
   `/** MODIFIES: */` (no targets) on the 19 float-unit prototypes
   (`c/minisat_real.h`), and `[[calls(...)]]` closed-world callee sets for the
   heap comparator (`solver_var_order`) and the interrupt/collect hooks.
3. **Allocator contract**: the 12 typed wrappers `ms_realloc_T`/`ms_free_T`
   (T ∈ ints, crefs, reals, watchers, watch_lists, allocations) get
   definitional bodies through `realloc_rel`/`free_rel` over a ghost
   allocation table (`isabelle/alloc/Alloc_Spec.thy`, `Core_Abs.thy`):
   realloc returns NULL with memory/typing kept, or a fresh block whose bytes
   were not typed (no live object) after releasing the old block, with the
   old contents copied; free untypes a live block; misuse is a guard failure.
   Trusted: `c/minisat_alloc.c` (plain realloc/free with an overflow-checked
   `count * sizeof(T)`) and libc meet this contract.
4. **Float unit**: the 19 functions of `c/minisat_real.h` are opaque: the C
   parser's `MODIFIES:` body has no guard, an **arbitrary result**, and
   leaves all globals/heap unchanged (frame only). No theorem depends on a
   float value, so every heuristic decision that reads one (restart limits,
   `max_learnts`, reduce_db activity test, random decisions/polarity, garbage
   threshold) is universally quantified. Trusted: the implementation
   `c/minisat_real.c` writes no program state (on Darwin libm does not set
   `errno`; FP status flags are not modelled). Outside the verified boundary.
5. **Report functions and hooks**: 7 `ms_report_*` functions with the body
   "state unchanged" (printing writes no program state; `c/minisat_report.c`
   trusted); `ms_external_interrupt_hook` = any bool, state unchanged;
   `ms_external_collect_hook` = guard False (never reached in the theorems:
   both hooks are NULL from `ms_solver_init`).
6. **Memory model / ABI / compiler**: the AutoCorres2 byte heap with heap
   typing for `L4V_ARCH=ARM64` (LP64, 32-bit `int`), and the agreement of the
   compiler (clang, arm64-apple-darwin) and its runtime with that model.
7. **The client** is a HOL composition of the abstracted entry points (the
   AutoCorres2 image of the corresponding C call sequence), not a parsed C
   `main`.

**Changes since the TU was extended with the simplifier and API** (2026-11-25, `isabelle/SIMP_PLAN.md`; the core theorems were re-checked, tag `core-solver-verified-simp-tu`):
- Item 2: the closed-world callee sets are now
  - heap comparator: `solver_var_order`, `simp_var_elim_order`;
  - collect hook: `simp_collect_hook`, and NULL.
- Item 3: there are now 14 allocator wrappers; `occurrences` is added.
- Item 5: `ms_external_collect_hook` is removed. The collect hook is now verified C, and its body is no longer trusted.
- New item 8 (used only by the simplifier proofs, `core/Elim_Heap.thy`): **distinct, non-NULL function addresses**. This is the premise `core.solver_var_order ≠ core.simp_var_elim_order ∧ core.simp_var_elim_order ≠ NULL`.
  - It is a compiler/linker fact.
  - The C parser provides it only inside its locale `core_global_addresses`.
  - It is carried as an explicit named premise (`elim_fn_distinct`, `elim_fn_nonnull`), not as an axiom.
  - The core-solver theorems do not need it: `solver_var_order` sorts first in the length-first dispatch list.

Not trusted and **not covered** (see remaining obligations): C++ → C
correspondence; CLI/DIMACS front end; non-default simplifier flags
(`use_asymm`, `use_rcheck`, `ms_simp_substitute`, or `turn_off = 0`).

### C-port changes made for the verification

All changes are in `c/` (original C++ untouched); each is behaviour-preserving
under the source's option ranges and was differentially tested against the
native build (ASan+UBSan).

- Earlier structural changes (PLAN.md items 1–8): float unit
  `c/minisat_real.*` and reporting unit `c/minisat_report.*` (3ee107d); typed
  vectors and typed allocation wrappers instead of `MsBuffer` (43c056e);
  StrictC rewrites (9fffe7c); workarounds for AutoCorres2 bugs a–e (c9d67b6,
  481e112, a204588, 4eab92f, 8cee63b, 89aa005, e5dc40c); attach writes watch
  lists through `MsWatcherVec` pointers (3658a07). The AutoCorres2 checkout is
  unmodified and no option weakens what is proved.
- **G1** (8a14ee8): the garbage-collection report argument
  `(int)(arena.words * 4U)` is an implementation-defined conversion (guarded
  in Simpl); replaced by `ms_wrap_int(...)`, which computes the
  two's-complement value without an implementation-defined conversion (equal
  to the cast on the selected targets; checked over a stride of `uint32`).
- **S1** (8a14ee8): `search_conflict` also requires `count.value >= 1` after
  the learnt-size reset, so the decrement cannot overflow at `INT_MIN`
  (implied by the existing float tests on IEEE targets).
- **S2** (8a14ee8): progress-report casts of `dec_vars - root` use
  `ms_wrap_int`.
- **S4** (8a14ee8): `pick_branch_lit` normalises the opaque `ms_real_lt`
  result with `!= false`, so random polarity needs no 0/1 contract on the
  float unit.
  Tests: types, assign, gc, search, maintain.
- **S5** (f8ea5d6): `ms_solver_solve` fails on a negative restart conflict
  limit. With the source's option ranges (`rfirst ∈ [1, INT32_MAX]`,
  `rinc > 1`) the limit is ≥ 1, so the check never fires on valid
  configurations; it makes every search call conflict-bounded, which gives the
  termination measure (lexicographic: limit − conflicts, bound − (|trail| +
  dl) for search; INT_MAX − restart for solve) and hence total correctness
  (memory safety) without a general CDCL termination argument. Tests:
  search, simp_solve, api.
- **A11, deliberate port deviation, not behaviour-preserving**
  (`isabelle/SR3_DESIGN.md` §3 and §7; `isabelle/SIMP_PLAN.md` A11). When
  `ms_simp_backward_subsumption_verbose` is interrupted, the port now:
  - sets `asynch_interrupt` (sticky);
  - keeps `bwdsub_assigns`, so the skipped dummy-unit passes stay pending;
  - rewinds `qhead` to `bwdsub_assigns` if it is larger;
  - clears the queue, as before.

  The source sets `bwdsub_assigns = trail.size()` and leaves `qhead` alone.
  That can leave both watches of a strengthened clause false at root behind
  `qhead` (SR3b). In the port, whose API interrupt hook is not sticky, this was
  a real soundness hole: with the former code, `ms_simp_solve` returned SAT
  for unsatisfiable formulas when a one-shot hook fired inside backward
  subsumption (5 of 60,000 swept (formula, firing point) pairs; those five
  are regression cases in `tests/simp_solve_differential.cc`). The change is
  visible only after an interrupt:
  - the solve that was interrupted returns UNDEF, or UNSAT if re-propagation
    finds a root conflict;
  - API hook users must call `ms_solver_clear_interrupt`, as source users do;
  - after the interrupt is cleared, a re-solve runs the pending passes.

  Evidence:
  - an explicit trace with the source comparison;
  - a sweep (96 formulas × 10 firing points, plus the 5 regressions) that
    checks every result against a truth table, and that every bwdsub
    interrupt is sticky with no SAT afterwards;
  - an off-tree sweep of 2000 × 30 pairs: all first and second solves were
    sound.
- **A12 (SR5), behaviour-preserving**: in the long branch of
  `ms_simp_strengthen_clause`, when the removed literal is the first literal
  of a locked clause, its root-level reason is cleared first, as
  `ms_solver_remove_clause` does. Only that level-0 reason field differs from
  the source. Results, clauses, watches, trail and occurrences are equal,
  including after GC and solve (`tests/simp_state_differential.cc`,
  `sr5_locked_first_literal`).
- **A13, behaviour-preserving**: `ms_simp_eliminate_var`,
  `ms_simp_substitute` and the API add wrappers pass a stack-local copy of
  `add_tmp` to the add-clause function, then copy the result back. Results
  and the final contents of `add_tmp` equal the source's
  (`tests/api_differential.cc`, `same_simp`).
- **A14 (SR6), deliberate port deviation fixing an upstream soundness bug**
  (`isabelle/SR6_ANALYSIS.md`; `isabelle/SIMP_PLAN.md` A14). In
  `ms_simp_add_clause` the rcheck implication test (`use_rcheck`) now runs
  only while the solver has no learnt clauses (`base->learnts.size == 0`,
  as a nested `if`). Upstream MiniSat 2.2 (`simp/SimpSolver.cc:144`) drops a
  clause when `implied(ps)` holds, and `implied` propagates over learnt
  clauses too. A later `eliminateVar` ignores learnts, so a clause implied
  only through learnts is lost from both the clause database and
  `elimclauses`, and `extendModel` can return a model that violates the
  input formula. This is reachable through the multi-call API with
  `use_rcheck` on: solve, then a simplifying solve.
  - Behaviour equals the source whenever no learnt clause exists. That
    covers every single-call trace (elimination runs before search), every
    CLI trace, every trace with rcheck off and the default configuration
    (`use_rcheck = false`).
  - Otherwise the clause is added normally, and only the `propagations`
    counter differs, because the test propagation does not run.
  - Differential reference: `scripts/prepare_reference.py` writes
    `build/reference/simp/SimpSolver.cc` with the same guard, through an
    exact-count replacement. The simp differential scripts (simp_state,
    simp_components, simp_solve, api, cli, export, io) compile it in place
    of the original, which stays unchanged.
  - Regression: `tests/sr6_regression.cc`, run by
    `scripts/check_simp_solve.sh` and linked against the **original**
    source. It prints `source model VIOLATES F, port model ok`, and it exits
    1 on the port before A14.

### Findings that shape the statements (no C change)

- **R1**: the float test on clause activity in `reduce_db` is opaque per
  call, so the removed set is not a function of the activities; the proofs
  use a per-position choice (`rdx_eff`), i.e. soundness holds for any removal
  set chosen among the eligible learnt clauses.
- **E1**: invariant W0 (`nv < (INT_MAX-1) div 2`) is stricter than the C
  boundary of `ms_solver_new_var` (which succeeds at one more variable);
  handled by hypothesis H8 rather than weakening the frozen invariant.
- **S3**: `new_decision_level` needs `dl < INT_MAX - 1`; proved from the loop
  invariant `dlinv` (`dl ≤ |A| + |trail|`) together with H8 and H10.

### Remaining obligations

(a) **C++ → C behavioural correspondence** is not proved. Evidence: native
    differential tests of the C port against the C++ reference and sanitizer
    runs (ASan/UBSan) only, plus the two documented soundness-bug deviations
    A11 and A14 above. The float unit's bit-exact agreement
    (`tests/real_check.c`, FMA contraction of `a ± b*c` on arm64) is likewise
    test evidence and matters only for this correspondence.
(b) ~~Simplifier and support containers~~ **done 2026-11-28** for the default
    simplifier configuration (`¬ s_use_asymm ∧ ¬ s_use_rcheck`,
    `simplify ≠ 0 ∧ turn_off ≠ 0`): `Clause_Subsume.thy`, `Queue.thy`,
    `Occ_Vec.thy`, `Elim_Heap.thy`, `SGC`–`SGC4` / `Simp_GCO` (verified
    `simp_collect_hook`), and `Simp_Top2.simp_client_safe_and_sound_full`.
    **Still outside verified scope**: asymmetric branching (`ms_simp_asymm`,
    `ms_simp_asymm_var`), implication rcheck (`ms_simp_implied` when
    `use_rcheck ≠ 0`), standalone `ms_simp_substitute` (see finding F-S1), and
    incremental post-solve simplification with `turn_off = 0` or `simplify = 0`.
(c) ~~API wrappers (`c/minisat_api.c`)~~ **done 2026-11-28** for all 35
    functions in `core.c` (`Api_Access.thy`, `Api_Add.thy` after C change A13,
    `Api_Solve.thy`). **Still outside verified scope**: the `#ifndef
    MS_AUTOCORRES` correspondence/test, float-random (`ms_drand`/`ms_irand`),
    and stdio DIMACS export helpers in `c/minisat_api.c`.
(d) **No C-level `main` / DIMACS front end** is covered (parsing, gz I/O,
    options, signals, printing, exit codes). The theorems are about the HOL
    client compositions (`Top2.thy`, `Simp_Top2.thy`) and individual C API
    entry points.
(e) **SAT model totality on the non-simplifying core client**: in
    `Top2.client_safe_and_sound_full`, TRUE is proved sound for every
    completion of the model's assigned entries (`value ≠ 2`), which handles
    disabled decision variables (`Simp_Top2.simp_client_safe_and_sound_full`
    proves a **total** `{0, 1}` model on `0..<n` when all input variables are
    created with `dvar = 1`).
(f) ~~Reproducible batch build~~ **done 2026-11-28**: `sh
    scripts/check_isabelle.sh` regenerates and hash-checks `core.c`, recodes
    symbols into `build/isabelle-batch`, builds session `MiniSat_AC2` covering
    all 136 core, simplifier and API theories (`isabelle/build.log`), and runs
    the static audit (`isabelle/audit.log`). Isabelle has no separate proof
    checker comparable to `coqchk`; the check is the kernel replay of the batch
    build.
