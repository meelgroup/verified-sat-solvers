# End-to-End Formal Verification of CaDiCaL's C++17 Single-Shot & Incremental Solver Kernels (Rocq + SkyLabs BRiCk)

`make -C verification -j2` checks the single-shot and incremental results in
`theories/TopLevelTheorem.v` against the compiled dependencies for both
extracted C++17 translation units.

## Start Here: Master Top-Level Theorems

[`theories/TopLevelTheorem.v`](theories/TopLevelTheorem.v) states the
specifications for `CaDiCaL::CdclKernel` and `CaDiCaL::IncrementalKernel`
over the extracted C++17 ASTs. The incremental solve specification starts
from a prepared kernel state and covers assumptions, temporary constraints,
clause restoration, and inprocessing. See [TRUST.md](TRUST.md) for the
trusted toolchain and the boundary between the kernel and its host.

1. **`cadical_incremental_solve_return_specification`** *(Stateful Incremental Solve, Heap Model & UNSAT Core)*:
   Looks up `"CaDiCaL::IncrementalKernel::solve()"` directly in the Clang/`cpp2v`-generated C++17 AST [`theories/ast/cadical_inc_cpp.v`](theories/ast/cadical_inc_cpp.v) extracted from [`../src/incremental_kernel.hpp`](../src/incremental_kernel.hpp) and [`../src/incremental_kernel.cpp`](../src/incremental_kernel.cpp), and proves unconditionally from `this |-> cadical_inc_prepared_kernelR 1 F_Added A_cur C_opt frozen_fn M0 failed_fn0 failed_con0`:
   - **Total Termination & Absence of C++ Undefined Behavior**: `IncrementalKernel::solve()` terminates in finite fuel (free of C++17 signed integer overflow, out-of-bounds array accesses, or memory-safety undefined behavior), executes witness-stack restoration & delta clause synchronization (`restore_and_sync()`), runs full preprocessing (`preprocess_full()`), executes the assumption/constraint CDCL + conflict-shrinking + interleaved 16-pass `inprocess_full()` + `walk`/`warmup`/`rephase` loop, clears the one-shot temporary constraint (`C_opt -> None`), and returns **only `10` (SATISFIABLE) or `20` (UNSATISFIABLE)**.
   - **When `ret = 10` (SAT)**:
     - The full incremental query `full_query_cnf F_Added A_cur C_opt` (all cumulatively added clauses `F_Added`, all active assumptions `A_cur`, and temporary constraint `C_opt` if present) is satisfiable;
     - The reconstructed witness valuation `M_ext'` simultaneously satisfies every clause of `F_Added`, evaluates every assumption `a in A_cur` to `true`, and satisfies `C_opt`; and
     - Opening `this |-> inc_solverR` via `cadical_inc_heap_sat_model_sound` exposes CaDiCaL's physical C++ `model_vals_buf[1..max_var]` array holding `z in {-1, 1}` matching `IncrementalKernel::val_lit(v)` for every variable (active or eliminated by BVE, BCE, GBCE, CCE, CLA, BVA `factor`, congruence, sweeping, or `decompose`).
   - **When `ret = 20` (UNSAT)**:
     - `full_query_cnf F_Added A_cur C_opt` is unsatisfiable; and
     - Opening `this |-> inc_solverR` via `cadical_inc_heap_unsat_core_sound` exposes the physical C++ `failed_buf` array and `failed_con_flag` field, certifying that whenever `failed_con' = false`, `F_Added ++ assump_unit_cnf (filter failed_fn' A_cur)` is already unsatisfiable, with every `failed_fn' a = true` belonging to `A_cur` and physically marked nonzero at `failed_buf[model_lit_index(a)]`.

2. **`cadical_incremental_api_specifications`** *(Incremental Kernel Operations, Freeze/Melt & Model Flipping)*:
   - `all_cadical_inc_entities_supported` (`vm_compute; reflexivity` in [`theories/cadical/IncBrickTac.v`](theories/cadical/IncBrickTac.v)): **56 / 56** `IncrementalKernel` C++17 class, constructor, destructor, incremental API, restoration, inprocessing, core-extraction, and search symbols are strictly `"supported"` in BRiCk, plus `sub_module cadical_core_cpp.source cadical_inc_cpp.source`;
   - Unconditional C++17 AST lookups and Layer-1 `inc_solverR` / `inc_idleR` BRiCk `wp_method` specifications for `add_lit`, `assume_lit`, `reset_assumptions`, `constrain_lit`, `failed_constraint`, `reset_constraint`, `val_lit`, `failed_lit`, `freeze_lit`, `melt_lit`, `is_frozen`, `flippable_lit`, `flip_lit`, and `restore_and_sync`.

3. **`cadical_all_21_inprocessing_passes_verified`** *(Complete 21-Pass C++17 Inprocessing & Local-Search Suite)*:
   Machine-checked AST symbol identities and unconditional total-correctness BRiCk `wp_method` specifications (`wp_m_*` / `wp_inc_*`) for **all 21** preprocessing, inprocessing, clause-shrinking, and local-search C++ methods:
   - **7 Foundational Passes (`CdclKernel`)**: `simplify_root_clauses`, `decompose_round` (SCC binary equivalence), `subsume_round` (forward subsumption + SSR), `probe_round` (failed-literal probing), `vivify_round` (clause vivification), `bce_round` (blocked clause elimination), and `bve_round` (Davis–Putnam bounded variable elimination);
   - **14 Advanced Incremental Passes (`IncrementalKernel`)**: `deduplicate_binaries_round`, `transred_round` (binary transitive reduction), `htr_round` (hyper-ternary resolution), `hbr_probe_round` (2-level hyper-binary probing), `backbone_round`, `instantiate_round`, `shrink_learnt_len` (recursive block-level conflict shrinking), `congruence_round` (AND/XOR/ITE gate congruence closure), `sweep_round` (2-level miter SAT sweeping), `condition_round` (globally blocked clause elimination, GBCE), `cover_round` (covered literal addition CLA + covered clause elimination CCE), `factor_round` (bounded variable addition BVA introducing fresh extension variables), `elimfast_round` (low-occurrence fast BVE), and the local-search/phase suite (`lucky_phases`, `warmup_round`, `walk_round` ProbSAT, `rephase_round`), together with `preprocess_full()` and `inprocess_full()`.

4. **`cadical_solve_return_specification`** & **`cadical_preprocess_pipeline_specification`** *(Single-Shot `CdclKernel::solve()` Total Correctness)*:
   Unconditional end-to-end total correctness and physical `model_vals_buf` heap witness soundness for `CaDiCaL::CdclKernel::solve()`, `preprocess()`, `inprocess()`, and `model_lit(int) const` over [`theories/ast/cadical_core_cpp.v`](theories/ast/cadical_core_cpp.v).

5. **`cadical_total_termination_results`**, **`cadical_unconditional_cpp_ast_results`**, **`cadical_unconditional_pre_and_inprocessing_math_results`**, & **`cadical_unconditional_cdcl_math_results`**:
   Lexicographic `solver_fuel` strict decrease across epoch transitions (`restart`, `inprocess`, `inprocess_full`) and intra-epoch CDCL decisions / 1-UIP asserting backtracks (including `analyze_with_shrink`), 80/80 core CaDiCaL C++17 support (`SupportCheck.v`), and pure mathematical soundness of CDCL + witness-stack reconstruction.

---

## Proof Audit & Trust Properties

| Property | Status | How It Is Established |
| :--- | :--- | :--- |
| **`Admitted` / `Abort` / `admit`** | **0** | Every lemma, theorem, and corollary across all 42 `.v` modules ends with `Qed` or `Defined`. |
| **Custom `Axiom` / `Parameter`** | **0** | Zero project axioms or parameters outside standard SkyLabs BRiCk / Iris foundations. |
| **Assumed `*_spec` contracts** | **0** | All 31 `CdclKernel` methods and all 55 `IncrementalKernel` methods are extracted via `vm_compute` from `cadical_core_cpp.source` and `cadical_inc_cpp.source` and linked at every C++ call site via `denoteModule` + `method_at_ok` + `sub_module`. |
| **`iLöb` partial-correctness loops** | **0** | Every `while` and `for` loop in every C++ method — including `CdclKernel::solve()` and `IncrementalKernel::solve()` — is proved via structural `nat` induction (`wp_while_fuel` / `wp_block_while_fuel`). |
| **C++ AST fidelity** | **Exact for both kernel translation units** | Both AST files match fresh `cpp2v --no-templates` output from the current C++17 sources. |

---

## Four-Layer Verification Architecture (42 Rocq Modules)

### Layer 0 — Pure Mathematical Specifications (`theories/spec/`)
Pure Rocq (`Stdlib`) theories independent of C++ pointers or Iris:
- **[`SatModel.v`](theories/spec/SatModel.v)**, **[`BitLayout.v`](theories/spec/BitLayout.v)**, **[`FlagsModel.v`](theories/spec/FlagsModel.v)**, **[`ClauseModel.v`](theories/spec/ClauseModel.v)**, **[`QueueModel.v`](theories/spec/QueueModel.v)**: Propositional SAT semantics, 32-bit bitfields, clause GC flags, and intrusive VMTF queue invariants.
- **[`CdclModel.v`](theories/spec/CdclModel.v)** & **[`InprocessingModel.v`](theories/spec/InprocessingModel.v)**: 2-WL invariant, 1-UIP resolution chains, recursive minimization, equivalence-preserving simplification passes, and LIFO witness-stack equisatisfiability (`PreInprocInv`, `extend_stack`).
- **[`AdvancedInprocModel.v`](theories/spec/AdvancedInprocModel.v)**: `UserStrongPreInprocInv V_user F_orig F_cur stk` (preserving models on all original user variables even when BVA `factor` introduces fresh extension variables!), binary deduplication, transitive reduction, HTR, HBR probing, backbone, instantiation, conflict shrinking, AND/XOR/ITE gate congruence, SAT sweeping, GBCE (`condition`), CLA + CCE (`cover`), BVA (`factor`), fast BVE (`elimfast`), WalkSAT/warmup/lucky/rephase phase updates, and model literal flipping (`flippable`/`flip`).
- **[`IncrementalModel.v`](theories/spec/IncrementalModel.v)**: Fazekas–Biere–Scholl (SAT'19) incremental witness-stack restoration (`restore_clauses`, `incremental_reload_sound`), protected-variable witness avoidance (`WitnessesAvoid`), incremental SAT soundness under assumptions + temporary constraints (`incremental_sat_sound`), and assumption/constraint UNSAT core transfer (`incremental_unsat_core_transfer`, `incremental_unsat_constraint_transfer`).
- **[`TerminationModel.v`](theories/spec/TerminationModel.v)**: Bounded radix CDCL rank `cdcl_rank` and global lexicographic fuel `solver_fuel`.

### Layer 1 — Variant-Parametric Separation-Logic Interfaces (`theories/iface/`)
- **[`CoreIfaces.v`](theories/iface/CoreIfaces.v)**, **[`VariantSoundness.v`](theories/iface/VariantSoundness.v)**, **[`KernelIface.v`](theories/iface/KernelIface.v)**, **[`InprocessingIface.v`](theories/iface/InprocessingIface.v)**: `CdclSolverRep` and `InprocCdclSolverRep`.
- **[`IncrementalIface.v`](theories/iface/IncrementalIface.v)**: `IncrementalCdclSolverRep` (`inc_solverR q F_Added A_cur C_opt frozen_fn M_ext failed_fn failed_con`), `inc_solve_post_state`, and variant-generic incremental SAT/UNSAT-core soundness theorems.

### Layer 2 — Machine-Generated C++17 ASTs (`theories/ast/`)
- **[`cadical_core_cpp.v`](theories/ast/cadical_core_cpp.v)**: Generated via `cpp2v` by [`scripts/gen_ast.sh`](scripts/gen_ast.sh) (`src/cdcl_kernel.{hpp,cpp}` + CaDiCaL headers).
- **[`cadical_inc_cpp.v`](theories/ast/cadical_inc_cpp.v)**: Generated via `cpp2v` by [`scripts/gen_inc_ast.sh`](scripts/gen_inc_ast.sh) (`src/incremental_kernel.{hpp,cpp}` + `src/cdcl_kernel.{hpp,cpp}`).

### Layer 3 — Concrete BRiCk C++17 Proofs (`theories/cadical/`)
1. **Core Support & Single-Shot `CdclKernel` Suite**:
   - [`SupportCheck.v`](theories/cadical/SupportCheck.v), [`VarWatchProof.v`](theories/cadical/VarWatchProof.v), [`UtilProof.v`](theories/cadical/UtilProof.v), [`FlagsProof.v`](theories/cadical/FlagsProof.v), [`ClauseProof.v`](theories/cadical/ClauseProof.v), [`QueueProof.v`](theories/cadical/QueueProof.v)
   - [`BrickTac.v`](theories/cadical/BrickTac.v), [`KernelArena.v`](theories/cadical/KernelArena.v), [`TrailProof.v`](theories/cadical/TrailProof.v), [`ArenaExtendProof.v`](theories/cadical/ArenaExtendProof.v)
   - [`CdclCoreProof.v`](theories/cadical/CdclCoreProof.v), [`InprocBaseProof.v`](theories/cadical/InprocBaseProof.v), [`InprocProof.v`](theories/cadical/InprocProof.v), [`KernelProof.v`](theories/cadical/KernelProof.v)
2. **Full Stateful Incremental & 21-Pass `IncrementalKernel` Suite**:
   - **[`IncBrickTac.v`](theories/cadical/IncBrickTac.v)**: 56/56 BRiCk support check, `sub_module cadical_core_cpp.source inc_tu` cross-TU method linking, `this->k->...` pointer-indirection combinators, and breakable finite-fuel loop combinator `wp_block_while_brk`.
   - **[`IncArenaProof.v`](theories/cadical/IncArenaProof.v)**: 6-bundle `IncData` (`incCtrlR`, `incOrigR`, `incProtR`, `incQueryR`, `incScratchR`, `kernel_rawR`), idle/active invariants (`IncIdleInv`, `IncActiveInv`), `IncrementalCdclSolverRep` instance (`cadical_inc_kernelR`), and BRiCk proofs for `ensure_var`, `freeze_lit`, `melt_lit`, `is_frozen`, `add_lit`, `clear_failed_flags`, `assume_lit`, `reset_assumptions`, `constrain_lit`, `failed_constraint`, `reset_constraint`, `val_lit`, and `failed_lit`.
   - **[`IncRestoreProof.v`](theories/cadical/IncRestoreProof.v)**: BRiCk proofs for `assign_root_unit`, `ingest_clause_slice`, `push_tagged_ext_cid`, `simplify_root`, `build_occ`, `drop_redundant`, `subst_equiv`, and the full Fazekas–Biere–Scholl witness-stack restoration & clause-reload engine `restore_and_sync()` (both incremental in-place reactivation and clean kernel rebuild).
   - **[`AdvBinaryPassesProof.v`](theories/cadical/AdvBinaryPassesProof.v)**: BRiCk proofs for `deduplicate_binaries_round`, `transred_round`, `htr_round`, and `hbr_probe_round`.
   - **[`AdvProbeShrinkProof.v`](theories/cadical/AdvProbeShrinkProof.v)**: BRiCk proofs for `backbone_round`, `instantiate_round`, and `shrink_learnt_len`.
   - **[`AdvEquivPassesProof.v`](theories/cadical/AdvEquivPassesProof.v)**: BRiCk proofs for `congruence_round` (AND/XOR/ITE gate extraction & congruence closure) and `sweep_round` (2-level miter SAT sweeping).
   - **[`AdvElimPassesProof.v`](theories/cadical/AdvElimPassesProof.v)**: BRiCk proofs for `condition_round` (GBCE), `cover_round` (CLA + CCE), `factor_round` (2x3 BVA with fresh extension variables), and `elimfast_round` (low-occurrence fast BVE).
   - **[`SearchLocalProof.v`](theories/cadical/SearchLocalProof.v)**: BRiCk proofs for `check_cand_sat`, `check_orig_sat`, `commit_cand_phases`, `lucky_phases`, `warmup_round`, `walk_round` (ProbSAT local search), `rephase_round`, `flippable_lit`, and `flip_lit`.
   - **[`IncCoreExtractProof.v`](theories/cadical/IncCoreExtractProof.v)**: BRiCk proofs for trail-marking assumption/constraint UNSAT core extraction (`trace_marked_trail_to_failed`, `analyze_final_lit`, `analyze_final_clause`, `analyze_final_constraint`) and incremental CDCL search helpers (`restart_search`, `reduce_search`, `check_assumptions_and_constraint`, `decide_search`).
   - **[`IncrementalSolveProof.v`](theories/cadical/IncrementalSolveProof.v)**: BRiCk proofs for `preprocess_full()`, `inprocess_full()`, `analyze_with_shrink(int)`, `IncrementalKernel::solve()` (`wp_inc_solve`, `wp_inc_solve_end_to_end`), and physical heap witness/core theorems (`cadical_inc_heap_sat_model_sound`, `cadical_inc_heap_unsat_core_sound`).

---

## Reproducing the Build & Verification

Run these commands from the `cadical/` directory:

```sh
./configure
make -j4 test
```

Run `build/cadical --verifiedkernel` to select the incremental kernel for
eligible solves. The default option value is false.

With a built SkyLabs workspace on macOS, set `SKYLABS_WS` to its checkout
directory. Verify the source pins, regenerate both ASTs into a temporary
directory, and compare them with the checked-in files:

```sh
make -C verification check-ast SKYLABS_WS=/path/to/skylabs/workspace
make -C verification -j4 SKYLABS_WS=/path/to/skylabs/workspace
```

The second command verifies the pins and builds all 42 Rocq modules. For a
fresh project build, run `make -C verification clean` first. The
`regen-ast` target updates the checked-in AST files when the source
translation units change.
