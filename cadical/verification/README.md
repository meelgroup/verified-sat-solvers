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
directory. Verify the source pins, regenerate all five ASTs into a temporary
directory, and compare them with the checked-in files:

```sh
make -C verification check-ast SKYLABS_WS=/path/to/skylabs/workspace
make -C verification -j4 SKYLABS_WS=/path/to/skylabs/workspace
```

The second command verifies the pins and builds the default Rocq targets. For a
fresh project build, run `make -C verification clean` first. The
`regen-ast` target updates the checked-in AST files when the source
translation units change.

### Anonymous member initialization in BRiCk

The pinned BRiCk commit `25744de2bbb5945d1f3d35b3b561efae382f66ca`
reports indirect constructor-member initialization as unsupported. The
[local patch](patches/brick-indirect-member-initialization.patch) adds a
rule for one level of initialization through a base-free anonymous
struct and proves that the rule preserves unrelated resources. It
reuses BRiCk's direct initializer semantics in member declaration order.

Apply the patch at the BRiCk checkout root within a separate built
SkyLabs workspace and rebuild
`@fmdeps/BRiCk/rocq-skylabs-brick/install` from that workspace root.
From `cadical/`, run the targeted check against that build.

```sh
make -C verification check-indirect-initializers SKYLABS_WS=/path/to/patched/workspace
```

The check compiles the pinned stock AST in a fresh directory, then
checks selection of the new rule and the four initializer expressions
for the stock split buffer. It also checks rejection of unknown
children and deeper paths. The regular proof build uses the existing
workspace. The positive-capacity constructor and stock vector growth
proofs use the patched library and its matching Rocq build artifacts.

```sh
make -C verification patches/StockSplitConstructorProof.vo SKYLABS_WS=/path/to/patched/workspace
```

The [constructor proof](patches/StockSplitConstructorProof.v) checks
initialization of the buffer pointers, the capacity field, both padding
subobjects, and the allocator reference. It composes those steps with
the stock positive-capacity allocation body and establishes the
allocated bounds and padding resources needed by the slow append.
The same module checks the complete pinned `__emplace_back_slow_path`
on normal return when the old vector is full and a larger capacity fits.
It derives the native capacity recommendation, publishes the new
bounds, returns the new end pointer, and preserves the new entry.
The theorem takes contracts for successful allocation, copying, and
release of the old allocation. The full-capacity `emplace_back` theorem
derives selection of this branch from the equal end and capacity
pointers, checks forwarding of the argument and publication of the
returned end, and returns a reference to the new slot. The stock
`push_back(Level&&)` growth theorem checks the same native delegation
and discards the reference while preserving the new bounds and entry.

## Implementation parity with standard CaDiCaL

The target for `--verifiedkernel=1` is the implementation used by
`--verifiedkernel=0`, including its data structures, heuristic state, and
update order. Reuse the same implementation in both modes and prove the
shared C++ with Rocq against the generated AST. The current verified mode
still uses a separate incremental solver, so its existing correctness
theorems do not establish parity.

| Area | Shared implementation to verify | Current divergence |
| --- | --- | --- |
| Branching | Standard [decision dispatch](../src/decide.cpp), [VMTF queue](../src/queue.hpp), [indexed score heap](../src/heap.hpp), and [conflict bumping](../src/analyze.cpp). This includes cursor and score updates, tie behavior, random decisions, phase choice, and restart trail reuse. | The verified solver scans variable IDs for maximum integer activity and uses its own phase state. |
| Propagation and trail | Standard [byte assignments and trail state](../src/internal.hpp), reason-clause levels for chronological backtracking, and [blocking-literal and binary-watch propagation](../src/propagate.cpp) over contiguous per-literal watch vectors. | The verified solver uses paired integer slots and linked watch indices. |
| Conflict and clause management | Standard [analysis](../src/analyze.cpp), [shrinking](../src/shrink.cpp), [restarts](../src/restart.cpp), [reduction](../src/reduce.cpp), and [clause representation](../src/clause.hpp). | The verified solver uses separate clause metadata arrays and its own learnt-clause, compaction, and restart rules. |
| Preprocessing and inprocessing | Standard [solve loop](../src/internal.cpp), pass scheduling, and the same [occurrence vectors](../src/occs.cpp), [candidate structures](../src/elim.cpp), and [local-search state](../src/walk.cpp). | The verified solver uses separate pass implementations and repeatedly rebuilds linked occurrence lists. |
| Incremental API | Standard assumption and constraint handling, [clause restoration](../src/restore.cpp), and [model extension](../src/extend.cpp), including state across repeated solves. | The verified solver retains an additional original-clause archive and has separate restoration and failed-assumption paths. |

Rocq checks the outer-loop condition `!conflict && propagated != trail.size()`.
A pending conflict skips the trail-size lookup. The loop proof
allows the trail to grow or relocate between iterations and uses an
upper bound on its length to prove termination. It requires a verified
body for each reachable entry.
Rocq checks that `-trail[propagated++]` reads the trail at the old
index, increments `propagated` once, and binds the negated literal.
It checks `watches(lit)` and binds the selected vector from the native
watch table before initializing the cursors.
`Vec<Watch>::end()`
returns the buffer plus its length, and both read and write cursors
start at `Vec<Watch>::begin()`. Before the scan, the native code adds
`1 + (ws.size() * sizeof(Watch) + 127) / 128` to `ticks`. Rocq checks
the calls to `Vec<Watch>::size()` and both `cache_lines` overloads,
then checks the store to the counter. Rocq also checks the watch declaration
`const Watch w = *j++ = *i++`. It checks both cursor increments,
self-assignment when the cursors coincide, and the compiler-generated
copy constructor. The composed fast-path proof checks `val(w.blit)`,
the binding of `b`, and cleanup of both locals before `continue`.
For a negative blocker the composed binary-conflict path reads the
cached size using `Watch::binary()`, records the watch's clause pointer,
and resumes the scan without accessing the clause body. When the
cursors start together and every watch has either a satisfied blocker
or a negative binary blocker, the full pass reaches the end, skips
resizing, and preserves the vector and assignment table. The conflict
field holds the last falsified binary clause in scan order, or its
incoming value if no binary blocker was negative. For a zero binary
blocker, Rocq checks the watch-body iteration through the disabled-LRAT
chain call, concrete `search_assign` call, and tick increment.
The spare-capacity case appends the literal to the trail and returns
the updated assignments. The scan proof can carry these changed resources
between iterations that retain their watches. A pass can also end at the first non-satisfied long watch
after a binary conflict. That watch advances both cursors, then the
pending conflict exits the scan before the clause body is accessed.
The unread suffix keeps its order and the matching cursors skip
resizing. Both composed outer-loop iterations check cleanup of the
literal, watch-list reference, and cursor locals before returning
to the loop condition. With no pending conflict and a clear garbage
bit, Rocq checks the native flag test, the tick increment, and
the call to `Clause::begin()` that binds `lits` to the existing
literal buffer. It then checks the branchless expression
`lits[0] ^ lits[1] ^ lit`. When `lit` matches one of those two entries,
the expression yields the other watched literal and preserves both
entries. Rocq checks the native `val(other)` lookup and the satisfied
case, where `j[-1].blit = other` updates the cached blocking literal
in the existing watch vector. The complete watch-body proof checks the
input copy, both cursor increments, and local cleanup. It keeps the
refreshed watch at the write position and advances the writable gap
without changing its size. For the nonpositive case, Rocq checks the
replacement search's initialization from the saved clause position and
size through the first loop's entry.
Rocq checks each scan with the native candidate test, including
`r = *k`, the assignment-byte lookup, and the update to `v`. The
composed proof checks that the scan starts at the saved position and
wraps to `lits + 2` only after exhausting the first range. It verifies
the first nonnegative result in that order, or exhaustion of both
ranges, and the write of `k - lits` to the clause's saved position.
For a satisfied replacement, Rocq checks the complete native watch
iteration. The wrapped search finds the first nonnegative candidate
in native scan order. When that candidate is true, the code stores
its position and replaces the cached blocker on the existing watch.
It retains the watch and preserves the writable gap size. For an
unassigned replacement, Rocq checks the complete native watch iteration
starting at the blocker lookup. It composes the wrapped search with the
saved position, three clause writes, and destination append. The read
cursor advances by one, the write cursor returns to its starting position,
the source gap grows by one slot, and the iteration charges two ticks.
The proof covers both capacity cases, with allocator premises for the
full-capacity case. The shared scan charges two ticks for the move and
carries the updated clause and destination vector to the next iteration.
The false source literal and unassigned replacement have different
watch-table indices. The append call covers watch-list lookup and
construction and destruction of the temporary. With spare capacity, native
`Vec<Watch>::push_back` copies the clause pointer, blocking literal, and
cached size into `buf[len++]` and preserves the buffer and capacity.
Rocq checks the full native `Vec<Watch>::grow` method under external
allocation and deallocation premises. This covers capacity selection,
array construction, copying in order, releasing a null or non-null old
buffer, and the final stores to `buf` and `cap`. The method preserves
`len` and gives the caller the new array's allocation token and spare
slots. The full-capacity `push_back` proof calls this method with
`len + 1` and appends the watch after the preserved sequence. The
concrete allocator remains open. Rocq checks the complete iteration that
drops a garbage long watch with a nonpositive blocker and no pending
conflict. The pinned `Clause::garbage()` and `Clause::get_flag()`
methods test the flags using the initialized `GARBAGE_BIT` value of 512.
The iteration increments `ticks`, consumes one input watch, and leaves
the write cursor at its original position with a writable slot. This
holds whether the read and write positions coincide or differ.
For final compaction, Rocq checks the `j != i` guard and the in-place
copy of any unread suffix when the write cursor trails the read
cursor. Each assignment preserves watch order, even when the read
and write ranges overlap. The native `ws.resize(j - ws.begin())`
call then sets the length to the final write position and preserves
the buffer and capacity.
Rocq checks a scan containing any mixture of positive blockers and
garbage long watches with nonpositive blockers. It tracks the writable
gap between the cursors, keeps the positive blockers in order, and
charges one tick per discarded watch. The composed pass uses the
native final compaction to set the vector length to the number of
retained watches when the scan starts at the beginning of the vector.
The outer propagation iteration composes this pass with trail selection,
watch-list lookup, cursor initialization, the cache-line charge, and
scope cleanup. A combined scan also allows live long clauses whose
other watch satisfies the clause. It keeps the refreshed cached
blocker in the original watch order, carries the same writable gap
between iterations, and charges one tick for each refresh or discard.
The scan calls native compaction with the updated watch count.
The combined prefix can also record false binary blockers with no
tick charge. A later nonpositive long blocker then ends the scan
before reading its clause. If previous discards left a gap, the
native compaction moves the unread suffix into the gap and shrinks
the vector. When the cursors coincide, it leaves the unread suffix
in place. When the other watched literal and all replacement candidates
are false, Rocq checks the complete native long-watch conflict body.
It verifies both scans, the saved position, the conflict store, and
cleanup. The iteration retains the conflicting watch and carries the
writable gap forward. The shared scan composes this exit with the
verified prefix and native compaction. A separate exhaustion case
keeps the last pending binary conflict when no later watch stops the
scan. The exhaustion proof also covers an ordered mix of satisfied
replacements and moves to destination vectors with either spare capacity
or growth. It threads saved positions, rewritten clauses, and destination
vector ownership through subsequent iterations. Compaction preserves the
order of retained source watches, including their updated blockers.
The same replacement scan composes with both early exits. A pending
binary conflict stops at the next nonpositive long blocker. A live long
clause stops when its other watched literal and all replacement candidates
are false. Both exits keep the retained prefix and unread suffix in
native order. The position-indexed scan includes binary units alongside
watch replacements. A binary unit retains its watch and the pending
conflict, charges one tick, and gives the next read position the updated
assignment state. The scan composes this case with exhaustion and both
conflict exits under the supplied native assignment contract. The same
scan includes long-clause units with and without chronological rewatch.
A long-clause unit charges two ticks and gives later watches the new
assignment state. The source watch stays in place for `chrono <= 1`,
including the default `chrono=1`. For `chrono=2`, the native level
comparison decides whether to retain the source watch or move it.
The native loop stores each candidate before reading its level and stops
at the first match. The move writes the three literals in native order,
calls the destination append under its method contract, decrements the
source cursor, and cleans up the scan locals. The updated destination
and source gap pass to the next scan iteration. The composed proof uses
the supplied native assignment and level observations. Rocq also checks
the append contracts for spare capacity and growth. Growth requires the
allocator and deallocator premises of native vector growth.
The indexed watch pass now composes with trail selection, watch lookup,
the cache-line charge, and cleanup of all iteration locals. Rocq checks
the outer-loop body for exhaustion and both conflict exits. The body
returns the updated trail and watch-table state through the supplied
ownership transition, so assignments can append to or relocate the trail.
The method-level theorem composes the pinned `Internal::propagate()`
body using contracts for entry, the solver-wide iteration invariant,
and post-loop accounting. It checks the initialization and cleanup of
the `before` and `ticks` locals and the exact `!conflict` return value.
[StockPropagationProof.v](theories/cadical/StockPropagationProof.v)

Rocq checks the stock `new_trail_level` with spare control-vector capacity
and an aligned raw slot. The method increments the decision level, calls
the native `push_back`, and destroys the temporary
`Level(lit, trail.size())` at the end of the expression. The appended
entry stores the decision, trail position, `seen.count = 0`, and
`seen.trail = INT_MAX`. The proof covers both argument evaluation orders
and requires that the trail size fit in `int`.
[StockTrailDecisionProof.v](theories/cadical/StockTrailDecisionProof.v)

With full control-vector capacity, the patched BRiCk build checks the same
method through native vector growth, publication of the new bounds, and
cleanup of the temporary. This theorem assumes successful allocation,
copy and release under the contracts for the SDK's allocation and
relocation primitives.
[StockSplitConstructorProof.v](patches/StockSplitConstructorProof.v)

The ordinary decision handoff checks the release `require_mode(SEARCH)`
call, including the read of the stored self-pointer and cleanup of the
enum argument. It checks the call to `new_trail_level` across translation
units and the `notify_decision` call with external propagation disabled.
It checks the `search_assign` call with both C++17 argument evaluation
orders, cleanup of the by-value literal and reason, and the callee's
level-dependent mode branch. The spare-capacity and full-capacity
handoffs use the corresponding native append theorems. Both carry the
new level and initialized vector entry into assignment. The full-capacity
handoff also carries the newly published vector bounds. A further theorem
checks the native `vidx(lit)` call and the pointer comparison that
initializes `from_external`. The next theorem checks `Var &v = var(idx)`
through the native contiguous variable table. For an ordinary decision
with a non-null decision reason and a positive level, Rocq checks the
local level initialization and all three writes through that reference.
It stores the decision level, the trail position returned by native
`get_trail_size()`, and the cleared reason. It increments
`num_assigned` from the trail length and skips root-level unit learning
at a positive decision level. Rocq then checks native `sign(lit)` and
`set_val(idx, tmp)` for a nonzero literal. With live assignment cells at
`idx` and `-idx`, the method writes opposite signed-byte values to those
cells. The same proof checks the native saved-phase branch. It stores the
sign at `phases.saved[idx]` during normal search and preserves that byte
during lucky-phase search. Rocq checks `trail.push_back(lit)` through
const-reference forwarding to `emplace_back` and selection of the
spare-capacity or growth branch. The spare-capacity proof follows
`__emplace_back_assume_capacity` from the transaction constructor
through placement construction of the forwarded integer, the increment
of `__pos_`, publication to the vector by the transaction destructor,
and the outer local cursor increment. It checks all six evaluation
orders for the call to allocator traits. The spare-capacity theorem
composes these steps with the final vector-end store, the returned
reference, and cleanup of the call from `search_assign`. It also checks
the pinned non-sanitized SDK annotation. The wrapper computes its
storage and extent pointers and passes them to the release annotation
function, which discards its arguments.
[StockTrailDecisionProof.v](theories/cadical/StockTrailDecisionProof.v)
[StockTrailConstructProof.v](theories/cadical/StockTrailConstructProof.v)
[StockTrailTransactionProof.v](theories/cadical/StockTrailTransactionProof.v)
[StockTrailAnnotationProof.v](theories/cadical/StockTrailAnnotationProof.v)
[StockSplitConstructorProof.v](patches/StockSplitConstructorProof.v)

For a full trail, Rocq checks the computation of `size() + 1` and the
native `__recommend` call in the split-buffer initializer. It checks
the allocator-traits query and the vector's `max_size()` calculation,
including the native `std::min` and the initialized signed limit.
With 4-byte integers, the resulting bound is `2^62 - 1` elements.
For requests within the bound, `__recommend` reads the current
capacity and returns the limit once capacity reaches `floor(limit / 2)`.
Below that threshold it evaluates the native
`std::max(2 * capacity, requested)`. Rocq also checks the positive-capacity
allocation branch of the native integer split buffer. It checks the
`count * sizeof(int)` calculation, the ordinary allocation call,
initialization of the allocation result, the stores to `__first_` and
`__cap`, and destruction of the allocation result at scope exit. After
member initialization, the positive-capacity constructor body also
sets begin and end to the start offset within the allocation and sets
capacity to the one-past-capacity pointer. The patched BRiCk build
checks the full positive-capacity constructor, including initialization
of the anonymous capacity record, its allocator reference, and both
padding members. It also checks the call from the slow append, including
all six argument evaluation orders and cleanup of the constructor
arguments. Rocq checks the native allocator-traits call that copies the
forwarded integer into the split buffer at the old size, followed by
the post-increment of the split buffer's end pointer. In
`__swap_out_circular_buffer`, Rocq checks the calculation of the
relocation destination, all 24 argument evaluation orders for the
relocation call, and selection of the native bulk-copy branch. That branch
calls the pinned memcpy builtin with `4 * count` bytes. Rocq also checks how
the stock `std::swap<int*>` calls publish the vector's new begin, end, and
capacity. The split buffer receives the old allocation with an empty
element range. The full swap theorem includes both release-build
annotation calls and their endpoint calculations. Rocq also checks the
call from the native slow append, the return of the new end pointer,
and the temporary split buffer's scope cleanup. Cleanup skips destruction
of elements because the old live range is empty. The destructor releases
a non-null allocation through the ordinary delete builtin and skips the
release for null storage.
The patched BRiCk build composes these steps with native split-buffer
construction to check the complete successful slow append for a full
integer trail vector. It also checks the full-capacity `emplace_back`
branch, including forwarding the literal, writing the returned end into
the local cursor, and returning a reference to the inserted literal.
The `push_back` call in `Internal::search_assign` discards that reference
and passes the grown bounds and constructed entry to the next statement.
The append proof covers successful allocation.
[StockTrailGrowthProof.v](theories/cadical/StockTrailGrowthProof.v)
[StockTrailAllocatorProof.v](theories/cadical/StockTrailAllocatorProof.v)
[StockTrailSlowAppendProof.v](theories/cadical/StockTrailSlowAppendProof.v)
[StockTrailRelocationProof.v](theories/cadical/StockTrailRelocationProof.v)
[StockTrailPublishProof.v](theories/cadical/StockTrailPublishProof.v)
[StockTrailDeallocateProof.v](theories/cadical/StockTrailDeallocateProof.v)
[StockSplitConstructorProof.v](patches/StockSplitConstructorProof.v)

After the append, Rocq checks `Internal::watching()` on the native
`std::vector<Vec<Watch>>` endpoints and uses the table length to select
the branch in `search_assign`. Rocq checks `vlit` through the unsigned
index calculation, then follows `watches` through the vector subscript
given a valid watch-list slot. It checks the `watches(-lit)` reference
binding and the `Vec<Watch>::empty()` call in `search_assign`. The empty
branch skips the lookup. The nonempty branch binds `ws[0]` given a valid
first slot, and the prefetch address proof resolves `&w` to that slot.
Under the explicit prefetch contract, Rocq checks the native call with
flags `0` and `1`, then checks argument and local-reference cleanup.
A Rocq lemma shows that BRiCk's builtin reader rejects the native
variadic argument pack. The nonempty watch path retains the prefetch
contract as a premise.
[StockWatchLookupProof.v](theories/cadical/StockWatchLookupProof.v)

Rocq checks the final `lrat_chain.clear()` statement in `search_assign`,
including the size read, the reverse destruction loop, the end-pointer
update, and the release annotation. Each native allocator call ends the
lifetime of one `long long` entry and returns the slot as raw storage.
The annotation uses the saved old size and reads the empty vector's size
and capacity before calling the pinned release helper. On return, the
vector is empty and retains its allocation and capacity.
[StockLratClearProof.v](theories/cadical/StockLratClearProof.v)

Rocq connects the native assignment writes and saved-phase branch
through the append, watch lookup, and LRAT clear in `search_assign`.
The default build checks the spare-capacity case. The patched BRiCk
build checks the full-trail case on successful allocation, relocation,
and release. Both theorems preserve the written assignment cells and
saved-phase result through the append and clear. They return the
appended entry, watch resources, and cleared LRAT storage, and check
the scope cleanup of the temporary sign byte.
[StockLratClearProof.v](theories/cadical/StockLratClearProof.v)
[StockSplitConstructorProof.v](patches/StockSplitConstructorProof.v)

Rocq checks the entire native `Internal::assignment_level` method in
`propagate.cpp`. A null reason short-circuits the guard, and a reason
equal to the external sentinel also returns the current solver level.
For a clause reason, `Clause::begin()` and `Clause::end()` delimit the
native literal array. The scan visits literals in order, skips the
assignment literal, and follows `Internal::var(int)` to read the other
levels. It returns their maximum with zero as the initial value, cleans
up the iterator and accumulator locals, and preserves both arrays.
The call-site proof checks the branch of `search_assign` that invokes
`assignment_level`. It checks both C++17 argument evaluation orders,
destruction of the two argument copies, and the write of the result into
the local `lit_level`. The composed `search_assign` proof checks the
whole reason selection. A null reason sets level zero, the decision
sentinel selects the current level, and other reasons use
`assignment_level`. Before the variable fields are written, the code
clears the local reason for a decision or a level-zero assignment.
The method-entry theorem joins those checks to the mode guard, the
`idx` and `from_external` declarations, and binding `Var &v` from
the native variable table. For a clause reason, the composed theorem
continues through the writes to `Var::level`, `Var::trail`, and
`Var::reason`. It uses the native trail size, updates the selected
level in the existing variable array, and preserves the reason
clause's literal array. The counter theorem continues from there. It
increments `num_assigned` from the trail length and hands off at the
sign declaration. It takes the unit-learning call as a premise at
level zero.
The composed clause-reason proof also checks native `sign` and
`set_val`, the opposite bytes in the two assignment slots, and
the saved-phase update guarded by `searching_lucky_phases`.
With spare trail capacity, it continues through native
`trail.push_back(lit)`, constructs the literal in the existing buffer,
and advances the trail end by one. The theorem
`wp_stock_search_assign_clause_spare_complete` follows this path through
the native watch lookup and LRAT clear, destroys the method's local
variables, and returns the updated solver resources. It uses the
unit-learning contract at level zero and the prefetch contract when
the watch table and selected list are nonempty.
[StockAssignmentLevelProof.v](theories/cadical/StockAssignmentLevelProof.v)

Rocq checks the `search_assign` counter increment and unit-learning
branch. The branch calls `learn_unit_clause` when `lit_level` is zero
and `from_external` is false. Inside `learn_unit_clause`, Rocq checks
the call to the external diagnostic method when its solution pointer
is null, and the signed preincrement of `clause_id` that initializes
`id`. With both logging flags clear and a null proof pointer, Rocq
checks the two logging guards, the handoff to `mark_fixed`, and
cleanup of the local `id` using a contract for the `mark_fixed` call.
A call-site theorem connects the native `search_assign` unit-learning
statement to this method and checks cleanup of the literal argument.
[StockUnitLearningProof.v](theories/cadical/StockUnitLearningProof.v)

Rocq checks the entire release body of the stock VMTF selector in
`decide.cpp`. From the cached cursor and a valid predecessor path, it
returns the first unassigned variable, preserves the assignment, link,
and timestamp tables, and adds the exact number of skipped entries to
`stats.decision_searched`. If it skips any entries, it updates the cached
cursor and timestamp using the existing timestamp vector. The selector
also destroys both local variables on return.
[StockQueueCallerProof.v](theories/cadical/StockQueueCallerProof.v)

After restoring the original loop, 261 paired stock runs matched all
185,412 traced decisions, solver statuses, and printed witnesses.

The stock control-stack vector's C++17 `emplace_back` is proved for spare
capacity. The theorem derives the native branch from the vector offsets and
the buffer's concrete address. It uses the existing allocation, advances
the end by one slot, and returns a reference to the appended `Level`.
[StockControlAppendProof.v](theories/cadical/StockControlAppendProof.v)

Rocq also checks that stock `push_back(Level&&)` evaluates the original
`std::move<Level&>` specialization, invokes that `emplace_back` on the
same vector, and discards the returned reference.
[StockControlPushProof.v](theories/cadical/StockControlPushProof.v)

For the full-capacity path, Rocq checks the native `__recommend` method
for a request within the SDK limit. The proof computes `max_size()`
through the original `std::min` of the allocator and signed difference
limits. It checks the capacity read, length guard, half-limit branch,
and `std::max` call below the threshold. The recommended capacity
accommodates the requested size without exceeding the limit.
[StockControlGrowthProof.v](theories/cadical/StockControlGrowthProof.v)

The slow append path supplies the split-buffer constructor with the
native recommendation for `size() + 1`, the old size as its starting
offset, and the original allocator by reference. Rocq checks all
permitted argument orders, cleanup of the call arguments, and the
scope of `__v`, given a proof of the constructor body.
[StockControlSlowAppendProof.v](theories/cadical/StockControlSlowAppendProof.v)

Given a successful allocation result, Rocq checks copying the returned
pointer and count into the split-buffer state. It also checks scope
cleanup of the result and the constructor's final pointer assignments.
The new live range starts empty at the requested offset, and capacity
points one past the allocated range.
[StockSplitBufferFieldsProof.v](theories/cadical/StockSplitBufferFieldsProof.v)

On C++17, the pinned `__allocate_at_least` wrapper returns the requested
count and the pointer returned by `allocator<Level>::allocate`. Rocq
connects that wrapper to the positive-capacity constructor body, from
the zero-capacity test through cleanup of the result and publication
of the three pointers. The theorem starts after member initialization
and requires the native allocator method's successful-call contract.
[StockSplitAllocateProof.v](theories/cadical/StockSplitAllocateProof.v)

The stock `allocator<Level>::allocate` runtime path checks the request
against the native allocator limit and passes the unchanged element
count and 4-byte alignment to `__libcpp_allocate`. Rocq checks that the
lower function computes `count * 16` without overflow, selects ordinary
allocation, and returns the pointer supplied by the compiler builtin.
The proof checks the SDK constant-evaluation wrapper through its builtin
call. The composed split-buffer body theorem assumes that the runtime
builtin returns false and that ordinary allocation succeeds with valid
pointer offsets. It covers positive capacities after member initialization.
[StockLevelAllocatorProof.v](theories/cadical/StockLevelAllocatorProof.v)

The stock `__uninitialized_allocator_relocate` specialization selects
one `__builtin_memcpy` call at runtime when the three pinned SDK traits
are true. Rocq checks the exact source and destination addresses and
the unsigned byte count `16 * (last - first)` for the supported range.
The call proof covers all six argument evaluation orders and assumes
the builtin's memory effect. An ARM64 release probe preserved all
4,096 `Level` records across 13 vector growths. The generated append
routine contained a call to `memcpy`.
[StockLevelRelocationProof.v](theories/cadical/StockLevelRelocationProof.v)

Rocq checks the full stock `__swap_out_circular_buffer` method on its
normal return path. It evaluates the initial release annotation and the
destination declaration `__new_begin = __v.__begin_ - (__end_ - __begin_)`.
When the split buffer's begin is offset by the old vector's size, that
declaration recovers the new buffer's base. The relocation call checks
the allocator, original range, and destination in all 24 C++17 argument
evaluation orders. Three native `std::swap<Level*>` calls publish the
vector's new bounds. The split buffer's first, begin, and end pointers
all equal the old allocation base, and its capacity pointer retains the
old allocation bound. The method computes the published vector's size
for the final annotation and destroys the local destination pointer. A
release probe checked new-buffer publication on all 13 growths and one
release of each previous allocation.
[StockControlSwapProof.v](theories/cadical/StockControlSwapProof.v)

Rocq checks the two release annotation methods that bracket the stock
vector's relocation and publication. `__annotate_delete()` computes the
old end and capacity endpoints. `__annotate_new(size_type)` computes the
capacity endpoint and the supplied size endpoint. Both proofs check each
permitted argument evaluation order, call the pinned no-op release
annotation, clean up the argument slots, and preserve the vector fields.
[StockControlAnnotationProof.v](theories/cadical/StockControlAnnotationProof.v)

Rocq checks `clear()` on the stock split buffer after relocation. It
preserves the equal begin and end pointers, checks the `false_type`
argument's construction and destruction in both evaluation orders, and
proves that the element-destruction loop takes zero iterations. The
destructor's deallocation arguments are the allocator reference, the
old base, and the capacity in elements. The argument proof covers all
six C++17 evaluation orders.
[StockSplitCleanupProof.v](theories/cadical/StockSplitCleanupProof.v)

The pinned split-buffer destructor composes `clear()` with the release
branch and implicit member teardown. It checks the defaulted destructor
of the capacity record, including its two padding objects, and returns
the split-buffer object's storage. The scope-exit theorem applies to
libc++'s local `__v`. The release branch skips null storage and otherwise
follows `allocator_traits::deallocate` through the allocator and libc++
wrappers to `__builtin_operator_delete(void*)`. The proof checks the
element count calculation and the 4-byte alignment test. The storage
release itself is a builtin contract. The stock extraction pins
`-fno-sized-deallocation` to match the default ARM64 release binary.
A native probe observed 12 unsized releases across 13 growths. With
`-fsized-deallocation`, the same probe observed 12 sized releases with
the matching byte counts.
[StockLevelDeallocateProof.v](theories/cadical/StockLevelDeallocateProof.v)

Rocq checks the stock slow append from the initialized split buffer
through normal return. The native allocator traits construct the new
`Level` in the raw tail slot, with all six C++17 argument evaluation
orders checked. The native post-increment advances the split-buffer end
by one element. The method then binds the buffer by reference, invokes
the pinned swap, reads the published end into the return slot, and
destroys the temporary before returning. The proof preserves ownership
of the newly constructed entry and the published vector bounds.
[StockLevelDeallocateProof.v](theories/cadical/StockLevelDeallocateProof.v)

The native allocator and `allocator_traits` return 1,152,921,504,606,846,975
elements for 16-byte `Level` storage. The signed limit query returns the
initialized SDK constant for `long`, and the native unsigned comparison
used by `std::min` and `std::max` preserves both operands.
[StockControlLimitsProof.v](theories/cadical/StockControlLimitsProof.v)

The unsigned-long `std::min` and `std::max` overloads now have
source-connected contracts for both explicit and default comparators.
They preserve both input values and return the first reference on ties.
The default overloads construct and destroy the native comparator.
[StockControlExtremumProof.v](theories/cadical/StockControlExtremumProof.v)

For stable-mode EVSIDS, Rocq checks `Internal::use_scores`, the heap's
`front()` method, and the libc++ const subscript it calls. The selector
reads the root from the existing contiguous heap array, converts it to
the signed variable index, and checks its assignment byte. Rocq proves
that it breaks on an unassigned root and reaches `pop_front()` on an
assigned root. Rocq also checks the native mutable subscript, the
pointer subtraction used by libc++ and the heap to compute size, and
`heap::index(e)` when `e` already has a slot in the position vector.
That branch returns a mutable reference to the existing slot without
resizing the vector. The native `vector::back()` contract returns a
mutable reference to the last live cell.
[StockScoreHeapProof.v](theories/cadical/StockScoreHeapProof.v)

Rocq checks the complete stock `heap::exchange` method for two distinct
entries. It binds the two existing position slots, swaps the two array
entries, and swaps their inverse-map positions. The proof includes the
exact libc++ unsigned `std::swap` specialization and covers both
permitted orders of argument evaluation. The whole-vector contract
returns the updated heap array and position map, preserves all other
entries, and establishes that the two vectors still agree in both
directions. Rocq also checks the array and map invariant after the
modeled removal of a last entry and the corresponding sentinel write.
[StockScoreExchangeProof.v](theories/cadical/StockScoreExchangeProof.v)

Rocq checks the exact release libc++ `vector::pop_back()` implementation.
It reads the old size, runs one destruction through the vector's
allocator, writes the new end pointer, and returns the last slot's
storage. The proof checks the non-sanitized SDK annotation path,
including the pointer arithmetic and casts. The capacity fields are
preserved.
[StockScoreShrinkProof.v](theories/cadical/StockScoreShrinkProof.v)

Rocq checks the complete stock `heap::pop_front()` method on a nonempty
heap. It returns the old root and computes the resulting array and
position map using the exact sift-down choices. Every repair exchange
moves the replacement to a strictly greater index, which bounds the
loop. The proof preserves the inverse relation between the two vectors
and shows that pruning keeps all entries other than the removed root.
The child accessor proofs relate the guard's unsigned-long offset to
the child's unsigned offset.
[StockScoreRemovalProof.v](theories/cadical/StockScoreRemovalProof.v)

Rocq checks the stock `score_smaller::operator()` body. It reads both
double scores from `Internal::stab`, evaluates the source's ordered
comparisons, and uses the variable ID to break ties when neither
comparison succeeds. The sift-down comparisons call this method on the
comparator embedded in the heap.
[StockScoreOrderProof.v](theories/cadical/StockScoreOrderProof.v)

Rocq checks the complete release body of the stock stable-mode
selector. With an unassigned candidate in the heap, each assigned
root invokes the checked native removal and reduces the live heap
length by one. The method returns the first unassigned root reached by
this process, with the exact resulting heap array and position map.
Pruning keeps every unassigned entry in the heap. The contract also
preserves the assignment and score arrays and returns ownership of
the slots whose element lifetimes ended during pruning.
[StockScoreSelectorProof.v](theories/cadical/StockScoreSelectorProof.v)

Rocq checks the entire release body of `Internal::next_decision_variable()`
against its extracted AST. It returns a nonzero random choice directly.
When the random method returns zero, the checked call to `use_scores()`
selects native EVSIDS or native VMTF. The dispatcher contract composes
the method contracts for the chosen branch. Rocq checks the native random
method's option and conflict-limit gates. It returns zero if `randec` or the
current mode's random option is disabled, or if the conflict count is below
the limit. When those gates pass, the proof reaches the exact `satisfied()`
call.
[StockDecisionDispatchProof.v](theories/cadical/StockDecisionDispatchProof.v)

Rocq checks the full release body of `satisfied()`. It checks the call
to `check_var_stats()` in `var.cpp` and uses the native libc++
`vector<int>::size()` for the assumptions, constraint, and trail.
The proof checks the required decision depth, variable-count lower
bound, pending propagation, and the final equality of assigned plus
unused variables with `max_var`. The checked random selector call site
returns zero when `satisfied()` returns true.
[StockSatisfiedProof.v](theories/cadical/StockSatisfiedProof.v)

Rocq checks the scheduling branch after `satisfied()`. An active
sequence skips the start call. For an inactive sequence, the stock
signed depth test compares `level` with the assumption count plus
one when the constraint vector is nonempty. A deeper level returns
zero. The remaining path calls the pinned `start_random_sequence()`
method. Its checked prefix handles the option guard, increments
`stats.decision_random_phase`, and initializes the const local
`count` from the incremented value.
[StockRandomSequenceProof.v](theories/cadical/StockRandomSequenceProof.v)

Rocq checks the full enabled path of `start_random_sequence()` under
contracts for the two `__builtin_log` results. The proof follows both
native libc++ wrapper bodies, their integer-to-double conversions,
and the argument cleanup. It checks the IEEE multiplications and
addition, truncation, stores to `randomized_deciding` and
`lim.random_decision`, and cleanup of the three locals. The builtin
results remain open.
[StockRandomScheduleMathProof.v](theories/cadical/StockRandomScheduleMathProof.v)

Rocq checks the stock `Random` seed constructor, `next()`, `add()`,
and `operator+=` from `random.hpp`. It checks the actual C++ call sites
that read `internal->opts.seed`, construct the stack object, apply
`random += stats.decisions`, and increment `stats.decision_random`.
The seed adjustment preserves unsigned 64-bit wraparound, the reset
from zero to one, and the subsequent RNG draw.
[StockRandomGeneratorProof.v](theories/cadical/StockRandomGeneratorProof.v)

Rocq checks the release block from entry after scheduling through
the return of the selected variable. With live assignment and flags
tables and at least one unassigned, non-unused variable, the native
generator reaches an eligible index within at most 2^64 draws. The loop
reads assignments through `val(idx)` and tests the packed status bits
through `Flags::unused()`. The proof determines the first accepted index
and the exact final generator state, checks destruction of the stack
generator on return, and preserves both tables. Establishing the table
and eligibility invariants at the solver call site remains open.
[StockRandomCandidateProof.v](theories/cadical/StockRandomCandidateProof.v)

Rocq composes these contracts for the complete release body of
`Internal::next_random_decision()`. The option, conflict-limit,
satisfaction, and depth gates return zero with the original state
when selection is skipped. The selection path returns the first
eligible index and increments `stats.decision_random` once. Starting
a sequence also updates the phase counter, remaining length, and
next conflict limit, under the two `__builtin_log` contracts.

The same module checks the complete release body of
`Internal::next_decision_variable()`. A positive random result returns
directly. A zero result reaches the stock `use_scores()` test, then the
native EVSIDS heap or VMTF queue selector. The proof shares the existing
assignment bytes across the calls and carries the selected branch's
exact heap or queue updates through the return. The caller must establish
the selected branch's table and candidate invariants.
[StockRandomDecisionProof.v](theories/cadical/StockRandomDecisionProof.v)

Rocq checks the full release body of `Internal::decide_phase()`.
It follows the stock override order through saved, forced, configured
initial, and target phases, using the actual signed-byte phase vectors.
The fallback proof includes the guards for the periodic rephase switch,
its cases 1 and 5, the default saved-phase read, and the final configured
sign when the phase is still zero. The method returns the exact signed
literal, destroys both local integers, and preserves the phase tables.
The caller must establish the phase and index invariants.
[StockPhaseChoiceProof.v](theories/cadical/StockPhaseChoiceProof.v)

The proof work also retains the earlier extracted queue-search helper and
its contract. [StockQueueSearchProof.v](theories/cadical/StockQueueSearchProof.v)

[StockQueueCursorProof.v](theories/cadical/StockQueueCursorProof.v)
proves that the cursor invariant gives the walk a finite path to the
highest-priority unassigned variable, and that the modeled timestamp
comparison preserves the invariant when backtracking unassigns a variable.
[StockQueueOrder.v](theories/spec/StockQueueOrder.v) models the stock
dequeue-and-enqueue sequence. Rocq proves that its backward chain moves
the bumped variable to the highest-priority position and preserves the
relative order of the other variables. The cursor proof combines this
with preservation of timestamp order and of the cursor invariant.
The cursor model allows the cached timestamp to lag after a bump. It also
allows the cached timestamp to exceed the retained tail's stamp after
compaction when no retained variable has a newer stamp.
An instrumented stock build checked this invariant at 201,331 VMTF
selections across the CNF corpus and two harder instances. Each selection
also matched an independent scan starting at the queue tail.

Rocq checks the release implementations of the link-vector subscript,
`Queue::enqueue`, and `Queue::dequeue` against the pinned C++ AST.
[StockQueueTableProof.v](theories/cadical/StockQueueTableProof.v) lifts both
mutations to the full link table, including the links outside the updated
positions. A native check matched the model across 108,528 enqueue states.
A second check matched 40,319 dequeue states and 34,406 non-tail
dequeue-and-enqueue sequences, including with ASan and UBSan.
[StockQueueBumpProof.v](theories/cadical/StockQueueBumpProof.v) composes
the dequeue and enqueue contracts on the physical link vector. Rocq
also checks preservation of the predecessor chain, timestamp order,
and cursor invariant for the modeled non-tail move.
[StockQueueCallerProof.v](theories/cadical/StockQueueCallerProof.v) checks
the complete release bodies of `Internal::vidx`,
`Internal::update_queue_unassigned`, and `Internal::bump_queue` against
the AST extracted from `analyze.cpp`. A bump of the tail leaves the
queue, clock, and timestamps intact. A bump elsewhere calls the original
dequeue and enqueue methods, increments `stats.vars_bumped`, and writes
exactly one entry in `btab`. It updates the cached cursor only when the
assignment byte is zero. The proof uses the existing link-vector and
SDK timestamp-vector subscripts. Establishing the invariant across
conflict analysis and the rest of the solver remains open. The link-slot
and distinctness preconditions follow from a well-formed predecessor
chain and a link table that covers its index range.
The same release AST also checks `Internal::val` and `Internal::link`.
The assignment lookup reads the signed literal offset from the biased
`vals` pointer, for either literal polarity. The link lookup returns a
reference directly into the existing link vector at the absolute literal
index. Both accessors preserve the caller's storage.

Across 261 paired stock runs before and after extracting those helpers,
all 192,765 traced decisions, solver statuses, and printed witnesses
matched. The runs used 87 inputs and three configurations covering default,
focused, and shuffled random branching, with a limit of 3,000 conflicts
per run. The current source keeps the original conflict-bump body.
The ARM64 release `analyze.o` matched the object compiled from the
original `analyze.cpp` against the same solver layout.

In a before-and-after check of the stock solver, all 122,449 traced decision
literals matched across 174 paired runs. These runs covered default mode
and focused mode with random decisions disabled, with a limit of 3,000
conflicts per run. Statuses and returned witnesses matched as well.
After isolating the cursor setter, 261 additional before-and-after pairs
matched in status, witnesses, search counters, and reported progress. They
also exercised shuffled and reversed variable ordering. In the ARM64
release build, the setter refactor only reordered existing instructions.

Compare search progress with matching input, options, seed, and conflict
budget. Compare decisions and phases, conflicts, restarts, pass order, and
clause database changes. Check SAT models and incremental assumption
results separately. This matters even when the final status agrees. For
example, a trace on the first branching decision of the 9-pigeon, 8-hole
formula gave literal `72` in standard mode and `-72` in verified mode.
On the latest local ARM64 release benchmark, standard mode returned
UNSAT in a median of 277 ms across three runs. Verified mode exceeded
the 4-second limit on its first run.

With the corpus in a local `benchmarks/` directory, the CNF comparison
script reports wall time, CPU time, peak memory, and timeouts. It also checks
every returned SAT model.
The dispatcher can select the standard path for proof logging, external
propagation, and preprocessing-only calls, so benchmark formulas and
options that exercise the intended solver path.

```sh
python3 cadical/verification/scripts/compare_kernels.py \
  --sample 10 --seed 42 --repeats 1 --timeout 300 \
  cadical/build/cadical benchmarks/*.cnf.xz
```

The script defaults to a 300-second wall-clock limit per run. It sorts the
input paths before drawing the sample, then alternates mode order between
repetitions. It decompresses each input once before timing either mode.
A mode that times out on an input skips its remaining repetitions.

On the local ARM64 release build, seed 42 selected 10 of 400 compressed
inputs. With a 300-second wall limit per run, standard mode solved five
instances and verified mode solved two. Both modes timed out on five
inputs. The harness validated every returned SAT model. The table lists
the five inputs solved by either mode. Each mode ran once per input,
and Rocq builds ran concurrently during part of the benchmark.

| Instance | `verifiedkernel=0` | `verifiedkernel=1` |
| --- | ---: | ---: |
| `mrpp_8x8_20_14` | SAT in 102.63 s | Timeout |
| `scc_9630_26_0.3_0.1_17.af_516` | UNSAT in 58.51 s | Timeout |
| `qwh.60.1728.shuffled-as.sat03-1659` | SAT in 121.73 s | Timeout |
| `crusti_g2io_350_0.5_255_12.af_290` | SAT in 18.76 s | SAT in 151.68 s |
| `crusti_g2io_350_0.5_255_42.af_264` | SAT in 25.90 s | SAT in 232.53 s |

In the earlier 30-second run, standard mode solved two instances and
verified mode timed out on all ten. Both modes timed out on the other
eight inputs. At the initial 8-second limit, both modes timed out on
all ten.

| Instance | Standard mode | Verified mode |
| --- | ---: | ---: |
| `scc_9630_26_0.3_0.1_17.af_516` | UNSAT in 22.48 s | Timeout |
| `crusti_g2io_350_0.5_255_12.af_290` | SAT in 21.61 s | Timeout |
