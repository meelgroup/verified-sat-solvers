# Isabelle/AutoCorres2 verification plan for the MiniSAT C port


Status (2026-11-29): **core solver, simplifier (default turn-off configuration)
and C API wrappers verified end to end in Isabelle/AutoCorres2**: every
reachable function of the unified translation unit
(`isabelle/core/core_all.c.in` → `isabelle/core/core.c`, sha256
`b94895e3c3b5dd1a57cfd5e1e842792145922dbfe66c77ccf89ece19d14557cd`) has a
total C-level spec, composed into `Top2.client_safe_and_sound_full` (core
solver), `Simp_Top2.simp_client_safe_and_sound_full` (simplifying solver, in
`core_global_addresses`), and the 35 C API specs in `Api_Access.thy`,
`Api_Add.thy` and `Api_Solve.thy`. All twelve support functions previously
open in this plan (`ms_clause_subsumes`, `ms_clause_strengthen`, `queue_index`
and the nine `ms_queue_*` functions) now have full C-level specs in
`Clause_Subsume.thy` and `Queue.thy`; simplifier details are in
`isabelle/SIMP_PLAN.md`. Not covered: C++→C behavioural correspondence
(supported by native differential + sanitizer tests), CLI/DIMACS I/O, and
non-default simplifier flags (`use_asymm`, `use_rcheck`, `ms_simp_substitute`,
`turn_off = 0`); see `verification/TRUST.md`. Batch build:
`sh scripts/check_isabelle.sh` builds all 136 theories of session `MiniSat_AC2`
and runs `scripts/audit_isabelle.sh`.

## Native performance

The original C port stores each clause in a slot with a separately owned
literal vector. Upstream C++ stores clauses in a packed region and gets the
clause address directly from its word offset. The initial C port kept the logical
word offset and searched the slot table. In a sampling run on a 240-variable
random 3-SAT instance, the two arena getter functions accounted for 31% of
samples. Literal evaluation alone accounted for another 15%.

The previous arena narrowed a base and span on each probe. The span update was
independent of the probe result. The final equality check recognized exact
allocation starts, including deferred frees, and rejected interior offsets.

Release timings on ARM64 with Apple Clang 21 are medians of three process CPU
times, including parsing and preprocessing. The C builds use `-O2`. The
local upstream C++ build uses its `-O3 -DNDEBUG` release flags with two Darwin
build fixes (the `mkLit` default argument and the peak-memory reporter). Exit
status and decision, conflict and propagation counts matched within each row.

| Workload and CLI | Upstream C++ | Initial C (`8e5eee7`) | Previous C | Updated C |
|---|---:|---:|---:|---:|
| Random 3-SAT, 240 vars / 1,020 clauses, seed 5, core | 0.860 s | 4.138 s | 4.121 s | 2.733 s |
| Same instance, simplifying | 0.039 s | 0.168 s | 0.169 s | 0.111 s |
| Pigeonhole, nine pigeons and eight holes, core | 0.126 s | 0.499 s | 0.510 s | 0.307 s |
| Local corpus `mc2026_track1_019`, simplifying | 0.016 s | 0.077 s | 0.082 s | 0.061 s |
| Local corpus `mc2026_track1_129`, simplifying | 0.027 s | 0.336 s | 0.320 s | 0.205 s |

For the random instance, each clause draws three distinct variables using
Python's `random.Random(5).sample(range(1, 241), 3)`, then draws their signs
with `choice([-1, 1])` from the same generator. For pigeonhole, emit one
at-least-one clause per pigeon, then pairwise exclusion clauses per hole in
ascending pigeon order.

The initial C timing already contains most of the gap to C++. ThinLTO alone
reduced the 240-variable core run from 4.121 s to 3.208 s. The arena change
reduced it further to 2.733 s. A targeted run with 50,000 variable eliminations
and one resolvent each gave 0.073 s with the A13 scratch copy, versus 0.075 s
with a temporary direct call. That benchmark showed no measurable gain from
removing the copy.

An experimental build using slot numbers as clause references isolated the
remaining lookup cost. In one matched core run on the 240-variable case, it
used 1.07 s of CPU time alongside 2.60 s for the updated C build and 0.88 s
for C++. The simplifying run on local instance 129 gave medians of 0.032 s,
0.174 s and 0.021 s, respectively. The experiment changes the numeric
reference representation. Those measurements predate the C change to
direct slot references.

### Runtime parity audit

The largest measured regression was clause lookup. Upstream indexes its
packed region by word offset in constant time. The earlier C port
binary-searched the slot table, then followed a separate literal-vector
pointer. This lookup cost recurred on blocker misses, watch and occurrence cleanup, reason walks,
learned-clause sorting, subsumption, elimination, and GC. Several operations
look up a reference they already resolved. For example, enqueue validates a
reason already found by propagation, clause attach and detach look up the
clause twice, and GC separately checks and resolves forwarding information.
[Upstream clause allocator and occurrence lists](https://github.com/niklasso/minisat/blob/releases/2.2.0/core/SolverTypes.h)

The following process CPU times and peak RSS are medians of five runs on
ARM64 with Apple Clang 21. The order of binaries varied across runs. The C
baseline used the source-policy CLI, `-O2`, and ThinLTO. The slot experiment
changed allocation to return the slot number and lookup to check it against
the slot count. It retained the same clause storage and logical word and
waste accounting. All variants agreed on exit status, restarts, conflicts,
decisions, and propagations for every workload. Those counts measure search
work and do not measure preprocessing work.

| Workload | C++ CPU | Binary-search C CPU | Direct slots CPU | Peak RSS C++ / binary-search C / direct slots |
|---|---:|---:|---:|---:|
| Core, random 3-SAT, 240 variables, seed 5 | 0.624 s | 1.717 s | 0.728 s | 2.8 / 3.8 / 3.6 MiB |
| Core, random 3-SAT, 250 variables, seed 16 | 0.019 s | 0.045 s | 0.022 s | 2.1 / 2.7 / 2.6 MiB |
| Core, nine pigeons and eight holes | 0.094 s | 0.213 s | 0.106 s | 2.0 / 2.5 / 2.3 MiB |
| Simplifying, nine pigeons and eight holes | 0.183 s | 0.417 s | 0.205 s | 2.2 / 2.6 / 2.6 MiB |
| Core, 200,000-variable implication chain starting with a unit | 0.012 s | 0.015 s | 0.016 s | 21.5 / 30.2 / 30.1 MiB |
| Core, 200,000 positive consecutive-variable binary clauses | 0.016 s | 0.046 s | 0.030 s | 27.4 / 70.7 / 66.1 MiB |
| Core, 450,000 positive ternary clauses on 100,000 variables | 0.053 s | 0.160 s | 0.102 s | 34.4 / 66.6 / 65.8 MiB |
| Simplifying, same positive ternary formula | 0.253 s | 2.364 s | 0.549 s | 66.1 / 120.8 / 120.5 MiB |
| Simplifying, local MC2026 instance 019 | 0.010 s | 0.030 s | 0.013 s | 5.1 / 7.2 / 7.2 MiB |
| Simplifying, local MC2026 instance 129 | 0.014 s | 0.105 s | 0.021 s | 5.7 / 11.0 / 10.9 MiB |

The seed-16 formula uses the same generator as seed 5, with 250 variables
and 1,065 clauses. The implication chain consists of `(1)` and
`(-i, i+1)` for `i = 1 .. 199999`. The positive binary case uses
`(i, i+1)` for `i = 1 .. 200000`. The positive ternary case samples each
clause with `random.Random(918).sample(range(1, 100001), 3)`, reusing one
generator. Rebuilding the C baseline at `-O3` and keeping ThinLTO gave
comparable times. Keeping the first watched literal's value across the
replacement scan in the direct-slot build did not give a consistent gain.

The remaining differences, in addition to repeated clause lookup, are:

| Area | C-port cost relative to upstream |
|---|---|
| Clause allocation and locality | Each clause occupies a 64-byte `MsAllocation` on LP64, plus a separately allocated, even-capacity vector of 32-bit literals. Upstream uses a 4-byte header, exact literal words, and at most one extra word, all in the same region. The C port validates literals before copying and initializes both extra fields. This layout remains in the direct-slot build. |
| Garbage collection | Upstream reserves the estimated live region size once. The C target starts empty, grows its slot table geometrically, allocates every copied literal vector separately, and frees each old vector individually. Many roots share a clause, so checking the forwarding field repeatedly also magnifies lookup cost. [Upstream core GC](https://github.com/niklasso/minisat/blob/releases/2.2.0/core/Solver.cc) |
| Assignment and watch state | `assigns`, `polarity`, `decision`, and `seen` use 4-byte elements in C and 1-byte elements upstream. C separates reasons and levels, which upstream stores in one variable record. C watch and occurrence lists each use a 32-byte record on LP64, compared with a 16-byte vector and a byte in a separate dirty array upstream. The watcher itself is 8 bytes in both. [Upstream solver state](https://github.com/niklasso/minisat/blob/releases/2.2.0/core/Solver.h) |
| Propagation and conflict analysis | The watched-literal and conflict algorithms are retained. The C hot path adds literal, vector, reason, and capacity checks that upstream derives from invariants or checks with assertions. C also computes the first watch's value even when its blocker comparison could short-circuit. ThinLTO reduces cross-module calls through literal and numeric wrappers. [Upstream core search](https://github.com/niklasso/minisat/blob/releases/2.2.0/core/Solver.cc) |
| Branch and elimination heaps | C uses an indirect comparator where C++ specializes the heap template. C heap rebuild copies the candidate and reverse-index arrays into fresh buffers before installing them. Upstream reuses the heap's arrays. [Upstream heap](https://github.com/niklasso/minisat/blob/releases/2.2.0/mtl/Heap.h) |
| Simplification and incremental insertion | The C merge and merge-size scans add premise, literal, and counter checks. Their nested scans and the subsumption candidate search also exist upstream. The A13 proof rewrite and the convenience add wrappers allocate a temporary vector and copy the input and the processed result. DIMACS insertion calls the in-place add path, so the wrapper copies do not explain the CLI measurements. [Upstream simplifier](https://github.com/niklasso/minisat/blob/releases/2.2.0/simp/SimpSolver.cc) |
| DIMACS I/O | The C parser adds per-byte position, failure and consumption checks and per-digit overflow checks. Both versions use a 1 MiB input buffer. Export repeats checked clause lookups and emits formatted fragments through the output callback. I/O is included in the end-to-end measurements and was not timed separately here. [Upstream parser](https://github.com/niklasso/minisat/blob/releases/2.2.0/utils/ParseUtils.h) |
| Native arena adapters | `ms_arena_reference_of` now computes the candidate slot from the byte address and confirms pointer identity. `ms_arena_relocation` and `ms_arena_mark_relocated` now use the exact arena getter. These replace three linear scans in compatibility APIs outside the parsed translation unit. They do not run in the solver's normal GC or search paths. |

The C solver now uses direct lookup with arena-local slot indices, which
changes the numeric references exposed by the C API. Its arena invariants
identify each reference by its position in the slot table. The fresh
reference in `aalloc` is the old slot count. The aggregate word and waste
equations are independent of slot numbering, and GC uses one relocation
map for all references to each clause.

The standalone release build reproduced the speedup. The table reports
median process CPU time from seven interleaved runs.

| Workload | C++ | Binary-search C | Direct-slot release C |
|---|---:|---:|---:|
| Core, 240-variable 3-SAT | 0.884 s | 2.839 s | 1.125 s |
| Core, nine pigeons and eight holes | 0.139 s | 0.344 s | 0.174 s |
| Simplifying, 450,000 positive ternary clauses | 0.547 s | 4.505 s | 0.922 s |
| Simplifying, local MC2026 instance 129 | 0.015 s | 0.114 s | 0.024 s |

Exit status and all four search counters matched on each workload.

An experiment pooled literal storage in blocks of 16,384 words while
retaining the existing clause slots. On the large simplifying workload,
pooling reduced median CPU time from 0.676 s to 0.633 s and peak RSS from
120.3 MiB to 114.8 MiB. C++ used 0.349 s and 66.8 MiB in the same run.
The pool removes the individual literal allocation calls, but the slots
still occupy 64 bytes each. Pooling alone recovered a small part of the
remaining gap.

A packed region with explicit word accessors could restore upstream locality
and its numeric word offsets while retaining direct indexing. The ownership
proof must replace the per-clause literal-vector footprints with disjoint slices of one typed
region and connect clause reads and updates to those slices. Use the solver
invariants to prove exact starts for internal accesses, and preserve exact
start checks at the public boundary. Verify relocation of aliased roots,
strengthening without changing neighboring offsets, allocation failure, and
release before repinning the parsed C and rebuilding the full session.

## Route (decided 2026-11-19)

```
original C++  --(behavioral correspondence, separate obligation)-->  C port (c/)
C port  --(scripts/autocorres_preprocess.sh, stub headers)-->  preprocessed TU
preprocessed TU  --(AutoCorres2 C parser: StrictC -> Simpl)-->  Simpl program
Simpl  --(AutoCorres2, proof-producing: L1/L2/HL/WA/TS)-->  monadic spec + corres theorems
monadic spec  --(our invariants/specs, Isabelle/HOL)-->  memory safety, SAT/UNSAT soundness
```

AutoCorres2 produces a kernel-checked refinement theorem from the C parser's
Simpl semantics to the abstracted monadic functions, so proofs about the
abstraction are proofs about the Simpl program. The remaining trusted steps are
the C parser (C text -> Simpl), the stub headers/preprocessing, the specs of
external functions (allocator, memcpy, float unit), and the compiler.

Pinned inputs: Isabelle2026, local AFP checkout
(`../isabelle/afp/thys/AutoCorres2`), `L4V_ARCH=ARM64`
(clang target `arm64-apple-darwin`, LP64). Record exact hashes in
`verification/provenance.json` once the pilot succeeds.

## Required C-port adjustments (behavior-preserving, differentially tested)

1. **Floating point** — the C parser has no float types
   (`c-parser/Absyn-CType.ML:271`). Move every `double`/`float` operation into
   a float unit (`c/minisat_real.c`) behind functions on an opaque
   `MsReal { uint64_t bits; }`. Its specs in Isabelle only frame the heap and
   return *some* value; soundness does not depend on the heuristic. The float
   unit is outside the verified boundary and listed in TRUST.md.
   Release CLIs use ThinLTO to inline hot calls across source files, including
   literal evaluation and calls into the float unit.
   Status: done. `c/minisat_real.{h,c}` (value-level ops, exact literal bit
   patterns, fused `a +/- b*c` kept as single expressions to match the
   target's FP contraction), `c/minisat_real_native.h` (double/float
   boundary for CLI/report/tests) and `c/minisat_report.{h,c}` (all solver
   printf calls behind fixed-arity functions). Solver/simplifier units are
   float-free and contain no variadic calls; `tests/real_check.c` runs in
   `scripts/check_types.sh`.
2. **Generic `void*` containers** — `MsBuffer` (element size at runtime +
   `memcpy`/`realloc`) forces byte-level reasoning (cf. AutoCorres2
   `tests/examples/Memcpy.thy`). Monomorphize the solver's uses into typed
   vectors (CRef, Watcher, WatchList, Real, ...) mirroring C++ `vec<T>`.
   Done for the core TU: `c/minisat_typed_vec.{h,c}` (`MsCRefVec`,
   `MsRealVec`, `MsWatcherVec`, `MsWatchListVec`, each the `MsIntVec` code at
   its element type, same growth policy) replace `MsBuffer` in `MsSolver`,
   `MsWatchList` and `MsRefQueue`. `MsBuffer` remains only outside the core
   (simplifier, options, map, I/O, export).
3. `goto` error exits — supported by AutoCorres2 (`tests/examples/goto.c`);
   no rewrite expected. Confirm per file in the pilot.
4. Function pointers (heap comparator, interrupt/collect hooks, object ops) —
   AutoCorres2 has function-pointer support; confirm, else specialise.
5. Allocation: `realloc(void*, size_t)` cannot assign a heap type in
   AutoCorres2's typed heap. Each typed container calls a typed wrapper
   (e.g. `int *ms_realloc_ints(int *p, size_t count)`, `ms_free_ints`)
   implemented outside the verified TU by plain realloc/free. The wrappers get
   specifications through AutoCorres2's prototype mechanism (overloaded
   `<fn>_body` + `declare_prototype`); these specs are the trusted libc
   contract. `no_body` is only a placeholder: it abstracts a call as a
   read-only `gets_the`, which is not a model of an allocator.
   Done for the core TU: `c/minisat_alloc.{h,c}` declares/implements
   `ms_realloc_T`/`ms_free_T` for `int`, CRef (`uint32_t`), `MsReal`,
   `MsWatcher`, `MsWatchList` and `MsAllocation` (arena slot table), each
   with an overflow-checked `count * sizeof(T)`. The core TU includes the
   header only; it contains no call to realloc/malloc/calloc/free or mem*.
6. StrictC: `install_C_file` accepts the core TU (`isabelle/survey`, files
   types vec buffer alloc arena clause heap queue assign bcp analyze search
   gc maintain input). Rewrites (behavior-preserving, all 22 checks pass):
   chained assignment `a = b = v` -> `b = v; a = v;`; `++`/`--` on
   non-local lvalues inside expressions -> separate statement; reads of
   address-taken locals outside call arguments in an expression that also
   calls a function -> hoisted into a plain local or nested `if`;
   function-pointer calls (heap comparator, solver hooks) in statement form
   with a `[[calls(...)]]` closed-world annotation (macros in
   `minisat_heap.c`/`minisat_internal.h`, targets chosen by the TU).
   Float-unit prototypes carry `/** MODIFIES: */` (trusted: no global/heap
   writes) so they may be nested in expressions; preprocessing keeps
   comments (`-C`). Address-taken locals are supported natively (heap
   allocated). `minisat_sort.c` (generic mtl sort, unused by the core) is
   excluded: its recursive `partition_sort` with a function-pointer
   parameter makes the parser raise `Interrupt_Breakdown`.

   `autocorres` on the whole core TU (`isabelle/survey/Core_Survey.thy`,
   staged by `scope`) hit these AutoCorres2 (AFP, Isabelle2026) bugs; each is
   avoided by a behavior-preserving C rewrite (22 checks pass), AutoCorres2
   is unchanged and no option weakens what is proved:
   a. Guard simplification (`Polish.thy`, TS phase), `exception THM 0 ...
      generalize: variable free in assumptions PRESERVED_FACTS ...`.
      Minimal trigger: `bool f(const S *c, const S *o, unsigned *out)
      { if (c->a || o->a || c->b || o->b) return 0; *out = c->x; return 1; }`
      (four-way `||` over heap fields of two pointers, then a heap write
      reading `c`; three disjuncts or no later read of `c` are fine).
      Hit in `ms_clause_subsumes`; fix: one `if` per test. Long `||` chains
      of calls in `ms_solver_search`/`ms_solver_simplify` were split the
      same way as a precaution.
   b. Address-taken *signed int* local (fresh stack pointer `heap_s32`) in a
      program that also stores `int *` values in memory: `exception Match
      raised (line 53 of Match_Cterm.thy)` (TS phase, or `monad_state_conv:
      unexpected` under an early return). Minimal trigger:
      `int *rd(int **pp) { return *pp; } void w(int *p) { *p = 1; }
      int f(void) { int next = -1; w(&next); return next; }`. Unsigned locals,
      struct locals and programs without an `int *` in memory are fine.
      Hit in `ms_solver_pick_branch_lit` (`next`), `ms_solver_analyze*`
      (`var`, via `analysis_var`) and `ms_solver_search` (`backjump`).
      Fix: `analysis_var` returns the variable (-1 = failure, solver marked
      failed as before); otherwise the int lives in a struct local
      `MsIntSlot { int value; }` (`minisat_internal.h`) whose field is listed
      in `addressable_fields`.
   c. A parameter named `before` breaks L2 (`L2corres` proof failed on
      `clookup 0 (locals s<before := ..>)`); `void rep(int before) {}
      void f(int x) { rep(x); }` suffices (`prev`, `after` are fine).
      Fix: `ms_report_garbage_collection(int bytes_before, int bytes_after)`.
   d. L2 phase raises `Interrupt_Breakdown` on `ms_solver_search`: an early
      exit (`break`/`goto fail`) inside the budget-exhausted branch of the
      main `for (;;)` loop (whose other exits return through a small
      `search_finish`). Repro: `isabelle/survey/bugs/x2.c` (passes once the
      branch is a helper returning a status, `x8.c`). Fix: the loop body is
      split into `search_conflict`, `search_stop` and `search_decide`
      returning a status code; the loop dispatches on it.
   e. The C parser needs a clang record layout for every struct type in the
      TU; an unused struct (`MsAllocResult`, only in a prototype) fails with
      `could not retrieve clang record information`. It is hidden under
      `#ifndef MS_AUTOCORRES` in `minisat_alloc.h`.
   Options: `no_body` options are not remembered across incremental
   `autocorres` calls and must be repeated for every `scope`d call.
7. Out of verified scope initially: CLI, DIMACS/gz I/O, signals, printing,
   options parsing (entry point is the solver API with a clause list).

8. `ms_solver_attach_clause` (`c/minisat_bcp.c`) writes the two watch lists
   through `MsWatcherVec *ea = &lists[a].entries` (`++ea->size`, the
   `ms_watcher_vec_push` idiom) instead of `++lists[a].entries.size`, which
   AutoCorres2 renders as a write through a never-valid pointer to the
   non-addressable field `MsWatcherVec_C.size_C`. Same statements in the same
   order; `scripts/check_{bcp,gc,maintain,analyze,search,api,cli}.sh` pass.
   (Hashes of `c/minisat_bcp.c` recorded elsewhere, e.g. for the Cerberus/Lean
   evidence, predate this change.)

## Theorem targets

Stage A (partial correctness + safety), over the abstracted solver API:
- memory safety: every guard of the Simpl program holds (AutoCorres2 turns
  guards into `guard`/failure; a `no_fail`/`runs_to` proof excludes UB);
- SAT: result SAT => `model` satisfies every input clause and assumption
  (with simplifier model extension when using the simp solver);
- UNSAT: result UNSAT => no total assignment satisfies the input clauses
  under the assumptions;
- allocation failure / budget / interrupt yield the distinct error/UNKNOWN
  results, never SAT/UNSAT.

Stage B (termination / completeness) under explicit conditions: no budgets or
interrupts, no allocation failure, and assumptions on the float unit
(`max_learnts`, restart limits) and counter ranges.

## Top-level result (core solver)

`core/Top.thy`, `core/Top2.thy`. The client program is a HOL composition
of the abstracted C entry points (no solver model): `ms_solver_init'`,
`ms_solver_new_var' p 1 1` per variable, `ms_solver_add_clause'` per clause
(caller-owned vectors), `ms_solver_solve_limited'` with caller assumptions,
then `ms_solver_release'`; a 0 return stops the run with result 0.
`client_safe_and_sound_full` (total `runs_to`: no guard failure, i.e. memory
safety in the AutoCorres2 semantics, and termination), under: valid
separate blocks for the struct, output cells, clause vectors, assumption
vector and status cell (`pdisj`, not free stack), `length qs <
(INT_MAX-1) div 2` variables, literals in range, `length A < 2^30`:
- only the struct, the caller region and initially free blocks change;
  after release every solver-owned block is untyped, struct valid with
  `failed = 1`;
- result 0 (allocation/error): solver `Dead`, no SAT/UNSAT claim;
- result 1 with TRUE: the stored model's assigned entries extend to models
  of `Cs` and `A` (so `sat_under Cs A`); FALSE: `¬ sat_under Cs A`
  (`unsat_no_assumptions`: with `A = []`, `¬ satisfiable Cs`); UNDEF: no claim.
Hypotheses H1–H11 and the trusted base are listed in the comment block of
`Top.thy`: C parser/StrictC and stub headers, preprocessing, allocator
contracts (`realloc_rel`/`free_rel`), the 19 opaque float functions, report
functions and hooks (NULL by `init`), memory model/ABI/compiler, the client
being a HOL composition (not parsed C), and no C++→C proof.

## Proved so far (PIDE, AutoCorres2_Main session, no sorry)

- `theories/CNF.thy`: C literal encoding, clause/formula semantics,
  entailment, resolution soundness, root-conflict and final-conflict lemmas.
- `theories/Solver_Invariants.thy`: abstract solver state
  (`orig`, `learnt`, `root`, `trl`) and invariant `solver_inv F0`:
  models(F0) = models(orig) restricted to extensions of the root trail;
  learned clauses entailed by F0; root is a prefix of a consistent trail.
  Preservation by add_clause, root enqueue, push, backtrack, learn, reduceDB
  and remove_satisfied; `unsat_sound_root_conflict`,
  `unsat_sound_assumptions`, `sat_sound`, `sat_sound_assumptions`.
  Remaining obligations for each C function: refine one of these
  transitions; for analyze: the resolution derivation behind `inv_learn_from_db`;
  for propagate/search: "no clause false and all variables assigned implies
  every original clause has a true trail literal" (two-watched-literal invariant).
- `theories/Solver_State.thy` (frozen definitions, INVARIANTS.md 1.8,
  2.1-2.3): heap-free record `cst` of every `MsSolver` field (arena as an
  abstract slot table `arena_abs`, `arena_wf`), the auxiliary notions,
  the abstraction `α :: cst ⇒ astate`, `AINV F0 cs = ainv F0 (ok cs) (α cs)`,
  the derivation base `G cs = base (α cs)`, and `solver_wf` as `W0`-`W11`;
  `ASM`, `DC`, `locked`, `closed`.
- `theories/Implication_Graph.thy` (INVARIANTS.md 2.4): L-VAL, L-LOCK,
  L-ROOT, L-G, L-RES (reason step and root-literal drop), L-MIN (well-founded
  induction on trail position), L-FINAL (loop invariant `final_inv` of
  `analyze_final` with one lemma per branch, exit, root case, assumptions),
  L-SAT, L-SAT-ALL (under `DC`), L-MODEL; `solver_wf` implies the structural
  conjuncts of `solver_inv`; arena references strictly increasing and
  `< UNDEF`. Corollaries in abstract-to-concrete form: SAT
  (`sat_sound_concrete`, `sat_sound_assumptions_concrete`, `sat_sound_ASM`)
  and UNSAT (`unsat_not_ok`, `unsat_root_conflict_concrete`,
  `unsat_level0_conflict`, `unsat_base_concrete`, `unsat_final_concrete`,
  `unsat_final_frontier`). These are pure-HOL statements over `cst`; their
  connection to the C code is the (unproved) `solver_rep` layer and the
  per-function contracts.
- `pilot/Buffer_Pilot.thy`: `ms_buffer_init'_spec`.
- `core/Core_Abs.thy` (authoritative base theory, replaces the `no_body`
  survey): whole core TU installed with the ghost allocation table; every
  bodiless function has a definitional body (12 allocation wrappers via
  `realloc_rel`/`free_rel`, 7 reports, interrupt hook = any bool, collect hook
  = guard False; the 19 float bodies come from the C parser's `MODIFIES:`
  annotation); outcome sets and abstract functions proved non-vacuous
  (`*_nonempty`, `<fn>'_nonvacuous`, `<fn>'_spec`). Staged `autocorres` as in
  the survey (about 15 min), with `addressable_fields` extended by
  `MsWatchList_C.entries_C` and `MsWatcher_C.reference_C` (field addresses
  taken inside array elements; without them those pointers can never be
  `PTR_VALID`). See `core/README.md`.
- `core/Vectors.thy`: heap-typing frames for programs with addressable fields
  (`typing_frame`, `ptr_valid_frame`, `lframe`, `lift_global_heap_lframe`); a
  generic vector locale `vec_inst` (rep predicate with root cells, frame,
  lifted allocator contract, `realloc_step`, `free_step`, `reserve_success`)
  interpreted for `MsIntVec` (`int`), `MsCRefVec` (`cref`), `MsRealVec`
  (`real`), `MsWatcherVec` (`watcher`) and `MsWatchListVec` (`wlist`). Specs:
  `ms_vec_{init,get,set,pop,shrink,clear,reserve,push,grow_to}'_spec`,
  `ms_{cref,real,watcher,watch_list}_vec_{init,reserve,clear}'_spec`,
  `ms_{cref,watcher}_vec_push'_spec`; preservation of any disjoint vector by
  every reserve/push/clear (`<v>.<fn>'_other`).
- `core/Prims.thy`: `<fn>'_spec` for all 14 literal/lbool functions of
  `minisat_types.c`, related to `CNF.mk_lit/lit_neg/lit_sign/lit_var` and
  Solver_State's `lbool_eq`/`lit_value` (`ms_lbool_xor'_lit_value`);
  `ms_mk_lit` overflow guards discharged by its range check, `ms_lit_var`
  under `0 ≤ x`, `ms_lbool_and/or` (strong Kleene via `lbv`) under `a, b ≤ 3`.
- `core/Vectors_Extra.thy`: `ms_vec_copy'_spec` (loop of Vec_Alloc ported),
  `ms_vec_move'_spec` (from the clear and init specs).
- `core/Heap_Rep.thy`: `heap_rep s h (HS, IX)` (two int vectors, blocks
  disjoint from each other and from the struct, `heap_keys_ok HS IX`,
  `|IX| ≤ INT_MAX - 1`), `heap_fp`, `hfields` (comparator fields);
  `solver_var_order'_spec` (guards hold iff the solver is valid and both keys
  are below `|activity|`, D9); the hypothesis `heap_cmp_ok s h n`
  (`less = solver_var_order`, `context = p`, `var_order_ok s p n`, activity
  disjoint from the heap) and its frame lemma; pure `perc_inv` lemmas.
- `core/Heap.thy`: `heap_percolate_up'_spec`, `heap_percolate_down'_spec`
  (loop invariant `perc_st`, measures `i` resp. `|HS| - i`; result is a
  permutation with a consistent index map, `t = heap_w32_update f s`),
  `ms_heap_init'_spec`, `ms_heap_contains'_spec`, `ms_heap_get'_spec`,
  `ms_heap_decrease'_spec`, `ms_heap_increase'_spec`,
  `ms_heap_release'_spec`; disjoint preservation (`<v>.<fn>'_other`,
  `heap_moved_other_heap`).
- `core/Heap_Ops.thy`: `ms_heap_remove_min'_spec` (state lemma `rm_state`;
  result `HS ! 0`, `mset HS' = mset HS - {#HS ! 0#}`), `ms_heap_clear'_spec`
  (loop invariant `clr_inv`, measure `|HS| - i`; result `([], replicate |IX| (-1))`);
  comparator-field preservation through `ms_vec_reserve`/`ms_vec_grow_to` on the
  heap's own field vectors (partial-correctness lemmas `ms_vec_*'_ded`, fused
  with the total specs: `ms_vec_reserve'_spec_ded`, `ms_vec_grow_to'_spec_ded`);
  insert building blocks `ins_grow_all`, `ins_res`, `ins_state`.
- `core/Heap_Ops2.thy`: `ms_heap_insert'_spec` (early exit `r = 0, t = s`;
  otherwise comparator fields and `heap_cmp_ok` kept, `lframe (heap_fp s h ∪
  heap_fp t h) s t`, new blocks fresh (`fresh_in s (heap_fp s h) (heap_fp t h)`),
  and either `r = 1` with `mset HS' = mset HS + {#key#}`, `|IX'| = max |IX|
  (key + 1)`, or allocation failure `r = 0` with the keys unchanged and
  `|IX| ≤ |IX'| ≤ max |IX| (key + 1)`; needs `key < n`). The two allocation
  steps go through small state predicates `ins_ok`/`ins_rok`
  (`ins_grow_vcg`, `ins_res_vcg`, `ins_tail`, `ins_done`).
  `ms_heap_update'_spec`: present key: `r = 1 ∧ heap_moved s h HS IX t`
  (percolate up then down, index re-read; `heap_moved_trans`,
  `perc_down_moved_vcg`); absent key: the insert postcondition.
  Disjoint preservation for remove_min, clear, insert, update: any vector of
  the five types (`<v>.ms_heap_<fn>'_other`, via `rep_frame_fresh` for the
  allocating ones) and any second heap (`ms_heap_<fn>'_other_heap`);
  remove_min also needs the vector/heap disjoint from `out`.
  Toward `ms_heap_build`: move analogue of the `_ded` lemmas
  (`ms_vec_clear'_ded`, `ms_vec_move'_ded`, fused `ms_vec_move'_spec_ded`).
  (Build: see Heap_Build.thy.)
- `core/Heap_Build.thy`: `ms_heap_build'_spec` (all 13 heap functions now
  specified). `less = NULL`: `r = 0, t = s`. Otherwise comparator fields and
  `heap_cmp_ok` kept, and either `r = 1` with the keys distinct and in
  `[0, |IX|)`, `mset HS' = mset ns`, `|IX'| = |IX|`, or `r = 0` (bad key or
  allocation failure) with the heap unchanged; frames via `sfresh` (two stack
  locals, `runs_to_guard_with_fresh_stack_ptr`). Needs `ns` disjoint from the
  heap footprint. Corollaries `<v>.ms_heap_build'_other`,
  `ms_heap_build'_other_heap`.
- `core/Arena_Rep.thy`, `core/Arena.thy` (WP3): `clause_rep` (clause struct
  plus its literal `MsIntVec`), `arena_rep s a A` (slot table through the
  `ms_realloc_allocations` wrapper, per-slot clause and literal blocks,
  pairwise-disjoint footprints), `arena_fp` and frame lemmas (`lframe`,
  stack-aware `sfresh`). Total-correctness specs `<fn>'_spec` for
  `arena_index`, `arena_reserve_slot`, `ms_arena_{init,alloc,get,get_const,
  relocated,free,reloc,release,move}`, `ms_clause_{calc_abstraction,create,
  release}` (abstract effects `aalloc`, `afree`, `reloc_tgt`/`reloc_src`,
  `empty_arena`; `arena_wf_alloc`, `arena_wf_free`). Open:
  `ms_clause_subsumes`, `ms_clause_strengthen`.
- `core/Solver_Rep.thy`: `solver_rep s p cs` relating the `MsSolver` struct
  to the frozen `cst` record (21 owned components `comp`: 14 int vectors
  (`irep`), 3 cref vectors, activity, watch lists `wl_rep`, arena, order heap;
  pairwise-disjoint component blocks `OWN`; scalars `scalars_rep` read from the
  dedicated heap; comparator self-reference `hfields (shp p) =
  (solver_var_order, p)`; `tcap` from the trail capacity), footprint `sfp`,
  `Dead`, `tbl_exact`. Frame lemmas (`solver_rep_frame{,_sfresh,_fresh}`), field
  access (`solver_rep_ivec/cvec/act/wl/arena/heap/...`),
  `solver_rep_heap_cmp_ok` (from `nv ≤ |act|`), master update lemma
  `solver_rep_upd` and per-kind wrappers, `solver_rep_heap_moved`,
  `solver_rep_upd_wl_entry`, `solver_rep_scalar_write`. Update lemmas take the
  scalar-preservation premise `sded p s t`, which callee specs do not yet
  provide (adapters: `Solver_Field_Ops.thy`).
- `core/Solver_Field_Ops.thy`: adapter layer. Dedicated solver heap preserved
  (`sd_eq`, `realloc_sd`) by vector, watcher-vector and heap operations, fused
  into total specs. Solver-level specs (pre `solver_rep s p cs`, post
  `solver_rep t p cs'` with frame `sstep`): int-vector reserve/push/shrink/clear,
  trail reserve (`tcap`), cref reserve/push, real reserve, order-heap
  contains/decrease/remove_min/insert, watcher reserve/push on list entries;
  struct size writes (`solver_rep_ivec_size_write`, `_size_inc`), element
  writes (`solver_rep_ivec_set`, `_cvec_set`, `_act_set`), `qhead` write,
  `solver_fail'_spec` (gives `Dead`), field validity (`solver_rep_field_valid`).
- `core/Solver_Field_Ops2.thy`: direct watch-list writes (dirty flag, watcher
  cell, entries size: `solver_rep_wl_{dirty,cell,size}_write`), watch-table
  reserve under relocation (`ms_watch_list_vec_reserve'_solver`, `wl_rep_move`)
  and new spare lists for new_var (`ms_watcher_vec_init'_solver_spare`,
  `solver_rep_wl_size_ext`), size writes and spare-cell writes for int, assigns,
  cref and activity vectors, `ms_vec_copy'_solver`, `ms_arena_free'_solver`,
  `solver_wf_heap_premises`.
- `core/Solver_Arena_Ops.thy`: solver-level arena adapters with dedicated-heap
  tracking (`arena_reserve_slot'_sd`, `ms_arena_alloc'_spec_sd`,
  `ms_arena_reloc'_spec2` exposing the `*ref` write, `ms_arena_move'_spec_sd`,
  `solver_rep_upd'` for typed takeover): `ms_arena_alloc'_solver`,
  `ms_arena_reloc'_solver` with `_cvec` (reasons/learnts/clauses cells) and `_wl`
  (watcher reference) corollaries, `ms_arena_move'_solver`,
  `solver_rep_wl_ref_write`. About 1000 lines repeat Arena proofs with the finer
  frames added (the originals are not edited).
- `core/Assign.thy` (C level): `ms_solver_value'_spec`,
  `ms_solver_new_decision_level'_spec`, `ms_solver_set_polarity'_spec`,
  `ms_solver_var_decay'_spec`, `ms_solver_set_decision_var'_spec` (discharges
  `set_dec_heap`), each with a `_wf` corollary (solver_wf, AINV, α via
  Assign_Steps); step composition `sstep_trans`, stack-cell wrapper
  `lbool_stack_wrap`, float-unit VCG rules. (new_var: Assign4.)
- `core/Assign2.thy` (C level): `ms_solver_unchecked_enqueue'_spec` (exact C
  success condition `uenq_ok`, effect `enq`), `ms_solver_enqueue'_spec`,
  `ms_solver_cancel_until'_spec` (loop invariant `cu_inv`; heap-insert failure →
  `Dead`), with `_wf` corollaries (solver_wf, AINV, α) and
  `ms_solver_cancel_until'_wf_CM` (from conflict mode, `cancel_wf_CM`).
- `core/Assign3.thy` (C level): `ms_solver_var_bump'_spec` (`bump`/`bump_ok`),
  `solver_random'_spec`, `ms_solver_pick_branch_lit'_spec` (`pick`/`pick_heap`;
  the returned literal is an unassigned decision variable, or `lit_undef` with an
  empty heap and all decision variables assigned), with `_wf` corollaries;
  stack-cell wrappers `real_stack_wrapY`/`slot_stack_wrapY` with an extra frame
  set. The former condition `¬ rnd_pol` (the opaque `ms_real_lt` returns an
  arbitrary 8-bit `_Bool`) was removed by normalising the result in the C
  port (`!= false`, 8a14ee8): `ms_solver_pick_branch_lit'_spec_any`/`_wf_any`
  (random branch via `solver_random'_spec`).
- `core/Assign4.thy` (C level): `ms_solver_new_var'_spec` (effect `new_var`
  with `new_var_ok`; reservation failure → `Dead`; needs `nv_lens`, all
  per-variable arrays of length `nv`) and `ms_solver_new_var'_wf` (α, AINV, ASM,
  DC; `solver_wf` of the result under `Suc nv < (ms_int_max-1) div 2`, the E1
  boundary, stated as an implication in the post). Per-block specs (`nv_fold`),
  component frames `pfr`, reserve wrappers with frames. The new activity value
  is existential (`rnd_init_act` off ⇒ 0 not exposed). All assign functions of
  `c/minisat_assign.c` now have C-level specs.
- `core/BCP.thy` (C level): `ms_solver_clean_watch'_spec` (`clean_watch_eff`,
  exact C success condition `cw_ok`), `ms_solver_clean_all_watches'_spec`
  (`clean_all_eff`, `clean_ok` along the fold), both with `_wf` corollaries
  (solver_wf, α unchanged, `dirties = []`); `ms_clause_watches'_spec` (exact
  post-state `cwt_post` on two caller stack cells), `watch_index'_spec`
  (`wfind`), `watch_remove'_spec` (`wremove`, shift-loop invariant `wr_inv`).
  Finding: in `ms_solver_attach_clause` the write `++lists[a].entries.size`
  becomes a `heap_w64` update guarded by `IS_VALID` of a field pointer whose
  field `MsWatcherVec_C.size_C` is not in `addressable_fields`, so the guard is
  false in every state where `wl_rep` holds (`watcher_vec_size_not_addressable`).
  Making `size_C` addressable instead turns `MsWatcherVec` into a merged
  dedicated heap and breaks the watcher-vector frame lemmas, so the C port was
  changed (C-port adjustment 8). Rest of the file: BCP2, BCP3.
- `core/BCP2.thy` (C level): `ms_solver_attach_clause'_spec` (`attach_eff`;
  watcher reservation failure → `Dead`) and `_wf` (from `attach_pre`:
  `solver_wf_m7`, α unchanged); building blocks `w64_stack_wrapY`,
  `two_cells_wrap` (two `size_t` stack cells), solver-level watcher reserve
  `wl_reserve` and push `wl_push_write`, counter writes, `watch_remove'_spec_wfr`.
- `core/BCP3.thy` (C level): `ms_solver_detach_clause'_spec` (lazy →
  `detach_eff`; strict → new `detach_strict_eff`, used only by the simplifier,
  always succeeds under W5/W6), `ms_solver_locked'_spec`,
  `ms_solver_satisfied'_spec` (scan `sat_scan`; `_wf`: `sat_root`),
  `ms_solver_remove_clause'_spec` (`rm_eff` with the C's lock flag; equals
  `remove_eff` under the invariants), all with `_wf` corollaries in the
  `solver_wf (drop_refs R cs)` shape used by the removal loops. With BCP/BCP2
  every function of `c/minisat_bcp.c` except propagate has a C-level spec.
- `core/Propagate.thy` (C level, partial): `ms_solver_propagate'` folded into
  named pieces (`pg_fold`: `pg_kloop`, `pg_ctail`, `pg_after`, `pg_body`,
  `pg_iter`, `pg_obody`, `pg_fin`); clause literal write `solver_rep_lit_write`;
  pure relation `prel` (AINV/ASM/DC kept, tlim/asm/confl/nv fixed); physical
  list state `pphys` with read/write/copy/frame/push lemmas; conflict tail
  `pg_ctail_spec`.
- `core/Propagate2.thy`, `core/Propagate3.thy` (C level): inner-loop pieces
  over `pinv` with `prel2` (= `prel` + counters fixed), failures always
  `Exn 0 ∧ Dead`; `pg_inner_spec`, outer loop `pg_obody_spec`/`pg_outer_spec`
  (measure on `nv - qhead`), counters `pg_fin_spec` (exact `int64_t` overflow
  condition `pfin_ok`). `ms_solver_propagate'_spec`: pre `solver_rep`,
  `solver_wf`, `ok`, valid caller conflict cell; post `pg_post` = `prel2`
  then counter update, and either no conflict with `PO` and `qh = |trail|`
  or `CM` with the conflict ref; else `Dead` (only from watcher-push
  allocation, `uenq_ok` failure or counter overflow). `_wf` corollary for
  Search_Steps (`SL` kept or `CM ∧ PF`); `pg_rel_inp_prop_ok` discharges
  Input_Steps' `inp_prop_ok`.
- `core/Analyze.thy` (C level): `analysis_var'_spec`,
  `ms_solver_clause_bump'_spec` (`clause_bump` up to `act_equiv` rescaling;
  `cb_bad` → `Dead`; `_wf`: `wf_cb_ok`), `ms_solver_clause_decay'_spec`
  (+`_wf`), `ms_solver_lit_redundant'_spec` (`red_inv`; success restores the
  stack, failure keeps `seen`/`tocl`), `ms_solver_analyze_final'_spec`
  (root level: `[l]`; otherwise `fin_inv` at exit with `seen` restored; `_wf`
  corollary gives UNSAT under assumptions).
- `core/Analyze2.thy`, `core/Analyze3.thy` (C level): `ms_solver_analyze'`
  folded (`an_fold`); joint frame `astep` over solver + the caller's
  `learned` vector (`afp`, separation `lsep`/`xsep`); combined state `arep`;
  clause/scan/resolution loops to the first UIP (`an_oloop`, `ana_exit`),
  inlined first iteration (`an_first_spec`), minimisation `an_kept_spec`
  (modes 2 via `lit_redundant` with its stack cell, 1, none → `kept_post`),
  backjump `an_bjset_spec` (unit and |K| ≥ 2 swap), clear loop (seen
  restored). `ms_solver_analyze'_spec`: pre `ana_pre`, `learned` empty,
  separation; post `learn_ok cs K bj`, `ana_frame`, `W9`, learned = K,
  `*backjump = bj`, or `Dead`. `ms_solver_analyze'_CM`: from `CM` at
  `dl > 0`, gives what Search_Steps' conflict steps need (`learn_ok`,
  `wf_except_W7`, `wl_inv qc`, G/α/ASM/ok unchanged). Search-level caller must
  discharge `irep s lvp []` and `xsep` for the backjump cell.
- `core/GC.thy`, `core/GC2.thy` (C level): relocation state (`gc_mark`,
  `relinv`, frame `gstep` incl. `tkeep` = typing of the target arena struct
  kept, with `_tk` copies of the arena alloc/reserve/release/reloc specs);
  loops `wl_loop_spec`, `tr_loop_spec` (reasons, relocated/locked),
  `rt_loop_spec`. `ms_solver_reloc_all'_spec`: target empty arena disjoint
  from `sfp`; success → `gc_map_ok cs ρ B`, solver represents
  `garbage_collect_eff cs ρ B` before the move, target holds `B`; failure →
  `gdead`. `ms_solver_garbage_collect'_spec` (stack-local target, move):
  configuration conditions `coll_hook = NULL` (hook call outside the
  boundary; G1 below is resolved); `ms_solver_check_garbage'_spec` (float compare
  opaque: decides only whether to collect); `_wf` corollaries (solver_wf,
  α/ASM/DC unchanged).
  **Finding G1 (resolved 2026-11-25, C-port change 8a14ee8):** the report
  call's guarded `(int)(arena.words * 4U)` is now `ms_wrap_int(...)`
  (`ms_wrap_int'_Some`); premise-free `_nv` specs, old names kept as
  corollaries with the premise unused.
- `core/Maintain.thy`, `core/Maintain2.thy`, `core/Maintain3.thy` (C level):
  `ms_solver_remove_satisfied'_spec` (+`_wf`, needs `dl = 0`) →
  `remove_satisfied_eff`; `ms_solver_simplify'_prefix` (VCG-style, tail after
  the removals is the hypothesis TL on `simp_tail`) and
  `simp_post_inp_simplify` (→ `inp_simplify pg_rel`);
  `ms_heap_build'_sd`, `ms_solver_rebuild_order_heap'_spec` (+`_wf`) →
  `rebuild_ok`; `reduction_less'_spec`, `reduction_sort'_spec` (total, by
  induction over the recursion: 1 with a permutation, or 0),
  `reduction_sort'_solver`; `rd_vloop_spec` and VCG-style
  `ms_solver_reduce_db'_prefix` (removal loop + check_garbage folded into the
  hypothesis on `rd_rm`).
- `core/Maintain4.thy` (C level): removal loop `rd_rm_spec`;
  `ms_solver_reduce_db'_spec` (pre `coll_hook = NULL`; post `rdb_rel`, which
  gives `inp_maint_post`) and `ms_solver_simplify'_spec`/`_inp` (→
  `inp_simplify pg_rel`), with `simp_tail_spec` (check_garbage, rebuild,
  simpDB writes); `maint4 = rdb_rel ∨ inp_simplify pg_rel` with
  `maint4_ok : maint_ok F0 maint4`.
  **Finding R1:** the float test on clause activity in reduce_db is opaque per
  call, so the removal set is not a function of the activity:
  `reduce_removed`/`reduce_eff` generalised to a per-position choice `B`
  (`rdx_eff`, `reduce_eff_rdx`, `rdx_wf`/`AINV`/`ASM_DC`). Input_Steps'
  `inp_reduce`/`inp_maint` (stated with `reduce_eff`) are to be replaced by
  `maint4` at the top level.
  Glue still needed: (1) hypothesis PH of the simplify spec (propagate keeps
  `hooks`/`cfg`): add `hooks c = hooks c0 ∧ cfg c = cfg c0` to `prel`
  (Propagate.thy); (2) Search.thy's `simp_hyp`/`red_hyp` must take
  `coll_hook = NULL` as a precondition and `skeep` must keep `hooks`; then
  discharge them with `maint4_ok` and the two specs.
- `core/Api.thy` (C level): budget setters (`budget_val` = two's-complement
  decoding), `budget_off`, `interrupt`, `interrupted` (configuration
  `hook_ok`: NULL or the trusted external hook; hook result never assumed),
  `within_budget` (iff with the hook NULL), `luby` (integer part exact:
  `luby_exp`; float result opaque), `progress_estimate` (safety + frame).
- `core/Input.thy` (C level, partial): array frame `wupd`,
  `literal_selection_sort'_spec`, `literal_sort'_spec` (recursive quicksort:
  permutation, sorted when 1), `inp_alloc_aalloc`, caller-vector bridge
  (`irep_wupd`).
- `core/Input2.thy` (C level): `ms_solver_add_clause'_spec` (pre `jrep`:
  solver + separate caller vector `lsep`, `solver_wf`, `*accepted` outside
  (`xsep`); post `astep` frame and `inp_add pg_rel cs C cs'` with
  `*accepted ⟷ ok cs'`, or `Dead`), via range loop, joint MsLbool stack
  wrapper `lbool_stack_wrapJ`, normalisation loop vs `inp_norm` (`ninv`),
  unit (propagate) / long (alloc, push, attach) / empty cases.
  `ms_solver_add_clause'_API`: `API (F0 @ [C])`, `¬ ok ⟶ ¬ satisfiable`, and
  the `inp_reach` add rule. Open: the API wrappers in `c/minisat_api.c`
  (outside the verified TU) pass `&solver->add_tmp`, a vector inside the
  solver, which `lsep` excludes; needs a variant spec or a boundary decision.
  **Closed (2026-11-27):** after C change A13 the wrappers copy `add_tmp`
  into a stack-local vector in the helpers `api_solver_add_tmp` /
  `api_simp_add_tmp`; `core/Api_Add.thy` proves all core wrappers (unit,
  binary, ternary, copy, literals, empty → `cpost`) and all simplifier
  wrappers (same six → `spost`) through these helpers.
- `core/Search.thy` (C level, partial): `search_stop'_spec` (→ `srch_undef`),
  `search_decide'_spec` (simplify/reduce_db as VCG hypotheses
  `simp_hyp`/`red_hyp` with `maint_ok`; → `SL`, `srch_false`, `srch_sat`),
  `search_conflict'_root`. Open: learning branch of `search_conflict'`
  (joint `astep` frame for the stack cells), the `ms_solver_search'` loop
  (planned partial correctness; total needs the CDCL termination argument).
  Findings: **S1** (`cnt > INT_MIN` after the learntsize reset) and **S2**
  (guarded report casts of `dec_vars - root`) resolved by the C-port change
  8a14ee8 (`count.value >= 1` check; `ms_wrap_int`). **S3**
  `new_decision_level` needs `dl < INT_MAX - 1` (E2); a loop invariant like
  `dl ≤ |A| + |trail|` is needed (in progress, Search2). **S4** (`¬ rnd_pol`)
  resolved by the same change (`!= false`): `ms_solver_pick_branch_lit'_spec_any`.
- `core/Search2.thy` (C level, partial): `search_conflict'_learn` (total
  spec of the learning branch: analyze with T-copies keeping the backjump
  cell's typing, alloc/push/attach/bump, enqueue, decays, learntsize reset
  with S1 discharged from the C check, progress report with `ms_wrap_int`);
  `dlinv` (S3) kept by conflict, propagate, stop and decide.
  Glue (2026-11-25): `prel` keeps `hooks`/`cfg` and extends the trail
  (`ms_solver_propagate'_srch`); simplify spec without PH (pre
  `coll_hook = NULL`); `search_decide'_spec_any` (no `rnd_pol`);
  `simp_hyp`/`red_hyp` restricted to `coll_hook = NULL`, discharged by
  `simp_hyp_holds`/`red_hyp_holds` (R = `maint4`) → `search_decide'_spec_full`;
  `dlinv` strengthened to `(∀i<dl. i ≤ |A| + tlim!i) ∧ dl ≤ |A| + |trail|`
  (the weaker form is not kept by decide).
- `core/Search3.thy` (C level): `ms_solver_search'_spec` TOTAL for any
  limit (measure INT_MAX − conflict_count, 2^31 − dl; `Dead` on every failure
  path), `search_decide'_spec_dl` (decide raises dl), `search_finish'_spec`,
  `search_hyp_holds: conf_fail_hyp p ⟹ length A < 2^30 ⟹ search_hyp F0 A p`.
  `conf_fail_hyp_holds` (via `astep` keeping the learned struct's typing and
  `lvok`, Analyze2), `search_hyp_full: length A < 2^30 ⟹ search_hyp F0 A p`
  (bound tightened: dl can reach |A| + nv), and hypothesis-free
  `ms_solver_solve'_spec_full`, `ms_solver_solve_limited'_spec_full`
  (post `solveR`). Every core TU function reachable from the solver API now
  has a C-level spec (simplifier-only helpers excepted, see Status).
- `core/Lifecycle.thy` (C level): explicit initial state `cs_init` (C
  defaults), `cs_init_wf`, `cs_init_API`, `cs_init_reach`;
  `ms_solver_init'_spec` (from `IS_VALID(MsSolver_C) s p`: `solver_rep t p
  cs_init`, `sfp t p = ptr_span p`, frame = the struct span) and `_API`.
- `core/Release.thy` (C level): `ms_solver_release'_spec` (total, any `cs`:
  every owned block untyped, `lframe (sfp s p)`, struct valid with
  `failed = 1`; watch-list loop `wli_*`, component-wise `rel_*` framed by
  `OWN`), corollary `ms_solver_init_release`.
- `core/Solve.thy` (C level, relative to the search contract `search_hyp`,
  total, to be discharged by Search3): `ms_solver_solve'_spec` (restart loop
  total with measure INT_MAX − restart; limit < 0 → fail; luby/pow opaque;
  model copy on TRUE, `ok := 0` on FALSE with empty conflict, `cancel_until
  0`; post `solve_post F0 (asm cs) res` with `*out = sres_enc res`, or
  `Dead`), `ms_solver_solve_limited'_spec` (caller assumption vector copied;
  `API_asm`), `solve_finish_sat0`/`_false0` (cancel at level 0).
  **Total correctness plan (S5, C-port change 2026-11-25):** a partial
  spec of the search loop gives no memory safety in AutoCorres2 (partial
  `runs_to` holds trivially on failure). `ms_solver_solve` now fails on a
  negative restart limit (never happens with the source's option ranges
  rfirst ≥ 1, rinc > 1), so every search call has `conflict_limit ≥ 0`.
  Termination measure for search: lexicographic (limit − conflicts,
  bound − (|trail| + dl)); for solve: INT_MAX − restart.
- `theories/Assign_Steps.thy` (pure, no AutoCorres): cst-level effects of the
  assign functions (`enq`, `new_level`, `cancel`, `set_pol`, `set_dec`,
  `new_var`, `bump`, `decay`, `pick`, composed `decide`/`decide_pick`) with
  `solver_wf`, `α` (= `inv_push`/`inv_root_enqueue`/`inv_backtrack` updates),
  `AINV`, `ASM`, `DC` preservation under explicit caller obligations
  (`reason_ok`, `cancel_heap`, `set_dec_heap`, `bump_ok`, `pick_heap`, ...).
  Corrections to INVARIANTS: findings E1–E5 (E1: W0 is too strict at the
  `new_var` boundary; to be weakened).
- `theories/BCP_Steps.thy` (pure): attach/detach/remove/clean effects with
  `solver_wf` and `α` (`inv_add_clause`, `inv_learn`, `inv_reduce`,
  `inv_remove_satisfied`); propagation loop invariants `PO` (outer) and `PI`
  (inner, `wl_invP` with pending suffix), entry/exit lemmas, and one step lemma
  per inner-loop case (blocker true, swap, first true, move, unit, conflict →
  `CM`); root-unit entailment; `α` effects. Reuses `Assign_Steps.enq`.
- `theories/Analyze_Steps.thy` (pure): analysis frame `ana_frame` (only seen,
  stacks, activities, heap order, increments change; preserves wf/α/AINV/ASM/DC);
  clause_bump/decay; analyze_final loop (`fin_inv`, `analyze_final_unsat`);
  analyze resolution loop (`ana_inv` = AI of §3.4.6 strengthened, `ana_cl`,
  `ana_exit` giving `lc_ok`: learned clause entailed by `G`, negated UIP first);
  lit_redundant (`red_inv`, restore on failure); minimisation modes 1/2
  (`min_inv`, `min_exit` via L-MIN); backjump (`learn_ok`); clearing; conflict
  step composition (`learn_unit_step`, `learn_long_step` with the abstract
  effect via `inv_learn` + `inv_push`/`inv_root_enqueue`). Open: composition
  with attach for `|K| ≥ 2` (Search layer).
- `theories/Maintain_Steps.thy` (pure): removal loop `remove_all`,
  remove_satisfied (needs only `dl = 0`), reduce_db (any permutation `P` of the
  learnts, opaque threshold), GC relocation `gc_reloc` with the map conditions
  `gc_map_ok` that the C proof of `reloc_all` must establish (α, ASM, DC
  unchanged), check_garbage, rebuild_order_heap (`rebuild_ok`), simplify.
- `theories/Search_Steps.thy` (pure): loop invariant `SL` (= solver_wf ∧ ok ∧
  AINV ∧ ASM ∧ DC ∧ fixed assumptions ∧ `confl = []`), propagation keeps it,
  search_conflict (root → `srch_false`, unit, long with alloc + attach + bump +
  enqueue including W7 for the new clause), maintenance via hypothesis
  `maint_ok`, search_decide (assumption true/false/decide, pick none → SAT with
  `srch_sat_model`), search_stop, solve entry and result predicate `solve_post`
  (SAT: model satisfies F0 and A; FALSE: `¬ satisfiable F0` or `¬ sat_under F0 A`
  with the final conflict; UNDEF: no claim). Open: connect `maint_ok` to
  Maintain_Steps, `alloc_ok` from the C arena spec, API preservation by add_clause.
- `theories/Input_Steps.thy` (pure): add_clause normalisation `inp_norm`
  (C loop exactly; `inp_normT_props`), step relation `inp_add` (not ok / satisfied
  / empty / unit / unit conflict / long), `inp_add_API` (API F0 ⟹ API (F0 @ [C])
  for the original clause C; needs C's variables to be decision variables),
  `inp_add_unsat`; `inp_maint_ok` (reduce_db and simplify satisfy Search_Steps'
  `maint_ok`, ASM included); end-to-end skeleton `inp_reach` (API calls, search
  loop, exits) with `inp_reach_inv` and `inp_end_to_end` (a reachable `Done A res`
  state satisfies `solve_post`). Hypothesis `inp_prop_ok` (whole-propagate
  result) is discharged by the C-level propagate spec.

## Invariant-first, per-function workflow

For each C function `f` (catalogue: `verification/CATALOGUE.md`):
1. Write the representation predicate for the data it touches
   (e.g. `vec_rep s p xs`, `arena_rep`, `watches_rep`, `trail_rep`).
2. Guess the function invariant/contract: precondition, postcondition
   relating abstract state before/after, frame.
3. Prove `f'_spec : P s ==> f' args \<bullet> s \<lbrace> \<lambda>r t. Q r s t \<rbrace>`
   (AutoCorres2 `runs_to` style) using the specs of callees only.
4. Loop invariants for every loop in `f`.

Layers (each layer may proceed in parallel once the layer below has
**statements** fixed; proofs can proceed concurrently against stated specs):

| Layer | Files | Key invariants |
|---|---|---|
| 0 containers | int/typed vecs, arena, heap, queue | rep predicates, capacity/size bounds, disjointness |
| 1 clause DB | clause, arena, gc (reloc) | clause rep in arena, header/size/flags, CRef validity |
| 2 assignment | assign, trail, levels, reasons | trail consistent with assigns, levels monotone, reasons valid |
| 3 propagation | bcp, watches | 2-watched-literal invariant, propagated clauses implied |
| 4 conflict | analyze, analyze_final, minimisation | learned clause entailed (resolution derivation), asserting |
| 5 search | search, reduce_db, simplify, cancel_until | formula equivalence of DB, trail implied by DB+decisions |
| 6 top level | solve_, api, simp | SAT/UNSAT theorems |

Parallel agents are assigned disjoint theory files within one layer; a shared
`Invariants.thy` per layer is owned by one agent and frozen before fan-out.
