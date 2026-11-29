# Verified MiniSAT 2.2 (C11 + Isabelle2026 / AutoCorres2)


This directory contains a standalone C11 implementation of **MiniSAT 2.2** —
covering the core CDCL solver, the Bounded Variable Elimination (BVE) and
subsumption preprocessor (`SimpSolver`), and the C API — together with an
end-to-end, machine-checked formal verification in **Isabelle2026** using
**AFP AutoCorres2** (`AutoCorres2_Main`, `L4V_ARCH=ARM64`).

Every solver theorem is proved directly over the AutoCorres2 monadic abstraction
of the parsed C translation unit (`isabelle/core/core_all.c.in` →
`isabelle/core/core.c`), refined from the Simpl C semantics by AutoCorres2's
proof-producing translation, with **zero `sorry`, `oops`, `axiomatization`,
`quick_and_dirty`, `skip_proofs`, or `no_body` prototypes** across all 136
session theories (`isabelle/ROOT`, audited by `scripts/audit_isabelle.sh`).

---

## Verification Pipeline

```text
C11 sources (c/minisat_*.c, 16 implementation files in core_all.c.in)
  ──▶ Deterministic preprocessor (scripts/autocorres_preprocess.sh:
      clang -x c -E -P -C -nostdinc -I isabelle/c-stubs -I c -DMS_AUTOCORRES)
  ──▶ Preprocessed translation unit: isabelle/core/core.c
      (SHA-256: b94895e3c3b5dd1a57cfd5e1e842792145922dbfe66c77ccf89ece19d14557cd)
  ──▶ AutoCorres2 C parser (StrictC → Simpl; install_C_file in Core_Abs.thy)
  ──▶ AutoCorres2 abstraction (L1 → L2 → HL → WA → TS; proof-producing,
      kernel-checked refinement from Simpl to HOL monadic functions <fn>')
  ──▶ Isabelle/HOL functional, memory-safety, termination, and soundness proofs
      (session MiniSat_AC2: 136 theories in isabelle/{alloc,theories,core}/)
```

---

## What Has Been Proven

All C-level specifications in `isabelle/core/*.thy` are **total-correctness**
`runs_to` theorems (`f' args ∙ s ⦃Q⦄`) over AutoCorres2's typed C heap
(`lifted_globals` with addressable-field byte-level typing and a ghost
allocation table `alloc_table`). A `runs_to` theorem simultaneously establishes:

1. **C memory & arithmetic safety (no guard failures):** every pointer
   dereference and struct-field access is properly aligned, live, and typed
   (`PTR_VALID`); every array/arena/vector access is in bounds; every
   `realloc`/`free` call respects live block boundaries (no use-after-free,
   double-free, or interior-pointer free); and no signed integer overflow,
   invalid bit-shift, or division-by-zero occurs on any execution path.
2. **Termination:** every verified C function and top-level client run
   terminates on all inputs satisfying its stated preconditions and across all
   nondeterministic external outcomes (arbitrary allocator failure/placement,
   arbitrary opaque floating-point heuristic values, and arbitrary external
   interrupt-hook returns).
3. **Functional soundness & framing:** postconditions relate concrete C heap
   states to pure HOL CNF/clause/resolution/BVE specifications
   (`isabelle/theories/`), while `lframe` and `sfresh` prove that only the
   solver's owned allocations, caller output cells, and freshly allocated blocks
   are modified.

### 1. Core CDCL Solver (`isabelle/core/Top2.thy`)

- **`Top2.client_safe_and_sound_full`** (and pre-release stage
  **`Top2.client_solve_sound_full`**): verifies the complete core solver client
  lifecycle composing the parsed C entry points:
  1. `ms_solver_init'`
  2. `n` variable allocations via `ms_solver_new_var' p 1 1`
  3. Clause loading via `ms_solver_add_clause'` over an arbitrary input CNF `Cs`
  4. CDCL search under assumptions `A` via `ms_solver_solve_limited'`
  5. Cleanup via `ms_solver_release'`
- **Algorithms verified end-to-end inside CDCL:** input clause sorting,
  tautology/duplicate filtering, unit propagation, 2-watched-literal attachment
  and lazy watch-list traversal (`ms_solver_propagate'`), 1-UIP conflict
  analysis and recursive learnt-clause minimization (`ms_solver_analyze'`,
  `ms_solver_lit_redundant'`), conflict-clause learning and backtracking, VSIDS
  binary-heap variable ordering (`ms_heap_*'`), activity-sorted learnt-clause
  database reduction (`ms_solver_reduce_db'`), compacting clause-arena
  relocation and garbage collection (`ms_solver_reloc_all'`,
  `ms_solver_garbage_collect'`), assumption-level conflict extraction
  (`ms_solver_analyze_final'`), and Luby/conflict-bounded restart loops
  (`ms_solver_search'`, `ms_solver_solve_limited'`).
- **Proved guarantees (under caller-disjointness and size bounds `H1`–`H10`,
  `n < (INT_MAX - 1) div 2`, `|A| < 2^30`):**
  - **SAT soundness (`Result 1`, `*out = MsLbool_C 0`):** `sat_under Cs A`
    holds, and before release `sound_result Cs A p out t` guarantees that the
    solver's `model` vector has `n` entries and **every** Boolean assignment
    agreeing with its assigned entries (`value ≠ 2`) satisfies every clause of
    `Cs` and every assumption literal in `A`.
  - **UNSAT soundness (`Result 1`, `*out = MsLbool_C 1`):** `¬ sat_under Cs A`
    holds — no assignment satisfies `Cs` together with `A`. Corollary
    **`Top2.unsat_no_assumptions`** proves `¬ sat_under Cs [] ⟷ ¬ satisfiable Cs`.
  - **Indeterminate & error separation:** Budget exhaustion or asynchronous
    interruption returns `Result 1` with `*out = MsLbool_C 2` (`UNDEF`);
    allocation failure, invalid literal codes, or counter exhaustion returns
    `Result 0` (`Dead` state). Neither error nor `UNDEF` ever produces a false
    `SAT` or `UNSAT` claim.
  - **Complete memory reclamation:** After `ms_solver_release'`, every dynamic
    block owned by the solver is freed (untyped in the heap typing) and the
    ghost allocation table is restored.

### 2. Simplifying Solver with BVE & Model Reconstruction (`isabelle/core/Simp_Top2.thy`)

- **`Simp_Top2.simp_client_safe_and_sound_full`** (proved in the C parser's
  `core_global_addresses` locale, discharging static function-pointer
  distinctness; with pre-release stages `simp_client_solve_spec_full`,
  `sadd_solve_stage_full`, and `ssolve_stage_full`): verifies the full
  preprocessing + CDCL solver lifecycle:
  1. `ms_simp_init'`
  2. `n` variable allocations via `ms_simp_new_var' q 1 1`
  3. Clause loading with simplifier occurrence tracking via `ms_simp_add_clause'`
  4. Preprocessing (`simplify = 1`, `turn_off = 1`) + CDCL search + model
     reconstruction via `ms_simp_solve_limited' q av 1 1 out`
  5. Full simplifier + base-solver cleanup via `ms_simp_release'`
- **Algorithms verified end-to-end inside the simplifier:** occurrence-list
  maintenance and lazy dirty-list cleaning (`ms_simp_clean_occ'`), bitmask
  abstraction filtering, clause subsumption and self-subsuming literal
  strengthening (`ms_clause_subsumes'`, `ms_clause_strengthen'`,
  `ms_simp_strengthen_clause'`), fixpoint backward subsumption queue processing
  (`ms_simp_backward_subsumption'`), resolvent merging and tautology checking
  (`ms_simp_merge'`, `ms_simp_merge_size'`), Bounded Variable Elimination rounds
  (`ms_simp_eliminate_var'`, `ms_simp_eliminate'`), elimination-clause stack
  encoding (`simp_record_clause'`) and reverse witness replay
  (`ms_simp_extend_model'`), verified simplifier garbage-collection callback
  dispatch (`simp_collect_hook` in `Simp_GCO.thy`), and structure teardown prior
  to core CDCL search.
- **Proved guarantees (default simplifier configuration: `use_asymm = 0`,
  `use_rcheck = 0`, `simplify = 1`, `turn_off = 1`):**
  - **Total SAT model soundness (`Result 1`, `*out = MsLbool_C 0`):**
    `total_model_ok Cs A n model` — `model` has length `n`, **every** variable
    `v < n` has a concrete Boolean value in `{0, 1}` (including variables
    eliminated during BVE and reconstructed by `ms_simp_extend_model'`), and
    this assignment satisfies every original input clause in `Cs` and every
    assumption in `A`.
  - **UNSAT soundness (`Result 1`, `*out = MsLbool_C 1`):** `¬ sat_under Cs A`
    for the original pre-elimination formula `Cs` (equisatisfiability and
    implication invariants preserved across all strengthening, subsumption, and
    BVE steps).
  - **Clean failure & deallocation:** All allocation, arena-overflow, and
    interrupt failures inside BVE/subsumption leave the simplifier in a
    well-typed releasable state (`Simp_Fail.thy`), and `ms_simp_release'` frees
    all simplifier and base-solver heap blocks.

### 3. C API Wrapper Surface (`Api_Access.thy`, `Api_Add.thy`, `Api_Solve.thy`)

- Total `runs_to` specifications for all **35 C API functions** compiled into
  `core.c` (`c/minisat_api.c`):
  - **14 state and model accessors** (`ms_solver_value_var'`,
    `ms_solver_model_value_var'`, `ms_solver_model_value_lit'`,
    `ms_solver_reason'`, `ms_solver_level'`, `ms_solver_abstract_level'`,
    `ms_solver_n_{assigns,clauses,learnts,vars,free_vars}'`,
    `ms_solver_decision_level'`, `ms_solver_okay'`).
  - **12 clause-addition wrappers + 3 internal helpers**
    (`ms_{solver,simp}_add_{copy,literals,empty,unit,binary,ternary}'`).
  - **6 solve wrappers** (`ms_{solver,simp}_solve_limited_source'`,
    `ms_{solver,simp}_solve_bool'`, `ms_{solver,simp}_solve_literals'`, with
    `in core_global_addresses` `_spec_full` corollaries).

### 4. Function & Prototype Coverage Summary

See [`verification/CATALOGUE.md`](verification/CATALOGUE.md) for the complete
table mapping every C function to its Isabelle theorem:

- **218 C functions defined in `isabelle/core/core.c`:**
  - **212** have standalone total `runs_to` spec lemmas (`<fn>'_spec` /
    `el_main` / `ec_spec` / `er_spec`).
  - **2** static helpers/callbacks (`budget_at`, `simp_collect_hook`) are
    verified directly by unfolding inside their callers' proofs (plus standalone
    frame lemmas for `simp_collect_hook`).
  - **4** optional simplifier functions (`ms_simp_implied`, `ms_simp_asymm`,
    `ms_simp_asymm_var`, `ms_simp_substitute`) are unreachable under the
    verified default configuration and documented explicitly as outside verified
    scope.
- **41 external (bodiless) C prototypes:**
  - Every prototype (14 typed `ms_realloc_*`/`ms_free_*` wrappers, 19 opaque
    `ms_real_*` float operations, 7 `ms_report_*` functions, and
    `ms_external_interrupt_hook`) has a **definitional** Simpl/L2 body (never an
    axiom) and a machine-checked **non-vacuity theorem**
    (`¬ (<fn>' args ∙ s ⦃λ_ _. False⦄)`).

---

## Upstream Soundness Bugs Found & Fixed During Verification

Formalizing the simplifier invariants exposed two genuine soundness bugs present
in upstream MiniSAT 2.2 (and preserved in the initial C port before proof):

1. **Non-sticky interrupt inside backward subsumption (`A11` / `SR3b`,
   [`isabelle/SR3_DESIGN.md`](isabelle/SR3_DESIGN.md)):**
   In upstream `SimpSolver::backwardSubsumptionCheck`, an asynchronous interrupt
   advances `bwdsub_assigns = trail.size()` while leaving `qhead` untouched. If
   a clause was strengthened earlier in the loop and a non-sticky interrupt hook
   fires, both watched literals can remain falsified at level 0 behind `qhead`,
   causing a subsequent `solve` to return **SAT on an unsatisfiable formula**.
   Fixed in `c/minisat_simp.c` by latching `asynch_interrupt`, preserving
   `bwdsub_assigns`, and rewinding `qhead` so pending unit passes re-propagate.
2. **`use_rcheck` implication check dropping clauses justified only by learnts
   (`A14` / `SR6`, [`isabelle/SR6_ANALYSIS.md`](isabelle/SR6_ANALYSIS.md)):**
   In upstream `SimpSolver::addClause_`, `implied(ps)` propagates across both
   problem clauses and **learnt** clauses, dropping `ps` without recording it in
   `elimclauses`. In incremental multi-solve usage (`solve` without turn-off
   that learns clauses, followed by a simplifying `solve` running
   `eliminateVar`, which ignores learnts), `extendModel` can reconstruct a model
   that **violates the dropped input clause**. Fixed in `c/minisat_simp.c` by
   restricting the `use_rcheck` implication skip to states with
   `base->learnts.size == 0` (tested in `tests/api_check.c`).

---

## Trusted Computing Base (TCB) & Unverified Boundaries

Full details are documented in [`verification/TRUST.md`](verification/TRUST.md)
and [`isabelle/provenance.json`](isabelle/provenance.json).

### Trusted Base
1. **Isabelle2026 / HOL kernel** and loaded AFP sessions (`AutoCorres2_Main`;
   AutoCorres2's abstraction phases themselves are proof-producing).
2. **C frontend & preprocessing:** AutoCorres2's StrictC → Simpl parser,
   `clang -E -P -C -nostdinc` preprocessing (`scripts/autocorres_preprocess.sh`),
   minimal C11 stub headers (`isabelle/c-stubs/`), `/** MODIFIES: */` on float
   prototypes, and closed-world `[[calls(...)]]` annotations on function
   pointers.
3. **Typed allocator contract (`isabelle/alloc/Alloc_Spec.thy`):** trusts that
   `c/minisat_alloc.c` (overflow-checked `count * sizeof(T)` over `realloc` and
   `free`) and libc satisfy `realloc_rel` / `free_rel`.
4. **Opaque float, reporting, and interrupt-hook contracts:** AutoCorres2's C
   parser does not model IEEE-754 floats. All 19 `ms_real_*` functions
   (`c/minisat_real.c`), 7 `ms_report_*` logging functions (`c/minisat_report.c`),
   and `ms_external_interrupt_hook` are modeled as side-effect-free on solver
   memory with **universally quantified** return values — meaning **no solver
   safety, termination, or SAT/UNSAT soundness proof depends on floating-point
   accuracy**.
5. **Static function-pointer distinctness (`core_global_addresses`):**
   `Simp_Top2` assumes the C parser's locale premise that distinct static C
   functions (`solver_var_order`, `simp_var_elim_order`, `simp_collect_hook`)
   receive distinct non-NULL addresses from the compiler/linker.
6. **Target ABI & C compiler:** `L4V_ARCH=ARM64` (`arm64-apple-darwin`, LP64:
   64-bit pointers/`size_t`, 32-bit `int`) and `clang` compilation fidelity.

### Explicitly Outside Verified Scope
- **CLI & DIMACS I/O front end (`c/minisat_cli.c`, `c/minisat_io.c`,
  `c/minisat_options.c`, `c/minisat_export.c`, `c/minisat_zlib.c`):** tested
  with ASan + UBSan (`scripts/check_c.sh`), not parsed into Isabelle; the
  verified top-level clients (`Top2`, `Simp_Top2`) are HOL compositions of the
  abstracted C solver/simplifier entry points.
- **Non-default simplifier modes:** `use_asymm != 0` (`ms_simp_asymm`,
  `ms_simp_asymm_var`), `use_rcheck != 0` (`ms_simp_implied`), standalone
  `ms_simp_substitute`, and `simplify = 0` or `turn_off = 0`.
- **`#ifndef MS_AUTOCORRES` helpers in `c/minisat_api.c`:** `ms_drand`/`ms_irand`
  and `FILE *` DIMACS export wrappers.
- **Historical C++ → C correspondence:** validated via differential and
  sanitizer test suites during porting rather than formal C++ semantics.

---

## Directory Layout

```text
minisat/
├── c/                         # Standalone C11 port of MiniSAT 2.2
├── isabelle/
│   ├── ROOT                   # MiniSat_AC2 session definition (136 theories)
│   ├── alloc/                 # Ghost-table typed allocator model (Alloc_Spec.thy)
│   ├── c-stubs/               # Minimal C11 stub headers for preprocessing
│   ├── core/                  # core_all.c.in, Core_Abs.thy, Top2.thy, Simp_Top2.thy, Api_*.thy
│   ├── theories/              # Pure HOL CNF, resolution, CDCL, and BVE theories
│   ├── PLAN.md                # Core verification architecture and invariant notes
│   ├── SIMP_PLAN.md           # Simplifier & C API verification plan and adjustments
│   ├── INVARIANTS.md          # Detailed C representation & invariant reference
│   ├── provenance.json        # Exact toolchain pins and SHA-256 hashes
│   ├── build.log              # Reproducible MiniSat_AC2 batch build log
│   └── audit.log              # Static proof-escape and core.c SHA-256 audit log
├── verification/
│   ├── CATALOGUE.md           # All 218 C functions & 41 prototypes mapped to Isabelle specs
│   └── TRUST.md               # Complete TCB, hypotheses, and boundary inventory
├── scripts/
│   ├── build_cli.sh           # Build minisat-c-core and minisat-c-simp binaries
│   ├── check_c.sh             # Run pure-C float, API truth-table, and CLI tests (ASan+UBSan)
│   ├── autocorres_preprocess.sh # Deterministic clang preprocessor for core.c
│   ├── check_isabelle.sh      # Regenerate core.c, build MiniSat_AC2, and run static audit
│   └── audit_isabelle.sh      # Static check for proof escapes and core.c SHA-256
└── tests/
    ├── real_check.c           # IEEE-754 float-unit bitwise check
    ├── api_check.c            # Random CNF truth-table + SR6 + interrupt soundness suite
    └── cli_check.py           # CLI exit-code, gzip, model, GC, and signal suite
```

---

## Building, Testing, and Reproducing the Proofs

### 1. Build & Run the Standalone C Solver

```sh
sh scripts/build_cli.sh
./build/minisat-c-simp <formula.cnf> [output-model.txt]
```

Release binaries use ThinLTO. See the [native performance measurements](isabelle/PLAN.md#native-performance).

### 2. Run the Standalone C + ASan/UBSan Test Suite

```sh
sh scripts/check_c.sh
```

### 3. Reproduce the Isabelle2026 / AutoCorres2 Verification

Prerequisites:
- **Isabelle2026** (`isabelle` on `PATH` or set `ISABELLE=/path/to/isabelle`).
- **AFP checkout** containing `AutoCorres2` (set `AFP_THYS=/path/to/afp/thys`),
  with the `AutoCorres2_Main` heap built once for ARM64:
  ```sh
  L4V_ARCH=ARM64 isabelle build -b -j 4 -d "$AFP_THYS" AutoCorres2_Main
  ```

Then run the full reproducible check (regenerates `isabelle/core/core.c`,
verifies its SHA-256 against `isabelle/core/README.md`, recodes Unicode symbols
into `build/isabelle-batch`, builds `MiniSat_AC2`, and runs the static audit):

```sh
sh scripts/check_isabelle.sh
```
