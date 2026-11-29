# Verified SAT Solvers

The goal of this project is to design verified SAT solvers (of course, with a lot of help from LLMs). 
The current workflow is to take a state of the art solver and first run the check to see if it's code 
is supported in the existing theorem provers. If it's not, then to modify the solver so as to not affect
the performance while ensuring the fragment of the language is supported by the existing theorem provers. 

MiniSAT uses Isabelle and AutoCorres2. CaDiCaL uses Rocq and BRiCk.
The goal is to build a library of reusable specifications and proofs, with
tooling that lowers the cost of verifying another CDCL solver variant.

## Solvers

| Directory | Solver | Implementation | Proof Assistant & Frontend | Verified Scope & Top-Level Guarantees |
|---|---|---|---|---|
| [`minisat/`](minisat/) | **MiniSAT 2.2** (core CDCL + BVE simplifier + C API) | Standalone C11 port (`minisat/c/`) | **Isabelle2026** + **AFP AutoCorres2** (`L4V_ARCH=ARM64`, 136 theories, zero `sorry`/`axiomatization`) | Total correctness (`runs_to`): memory safety, absence of signed integer overflow, termination, SAT soundness (including total `{0, 1}` model reconstruction across variable elimination), UNSAT soundness under assumptions, and leak-free deallocation (`Top2.client_safe_and_sound_full`, `Simp_Top2.simp_client_safe_and_sound_full`, and 35 C API specs). |
| [`cadical/`](cadical/) | **CaDiCaL 3.1.0** (single-shot and incremental kernels) | C++17 kernels with optional `--verifiedkernel` dispatch | **Rocq** + **BRiCk** + **cpp2v** (42 modules, including two generated ASTs) | Kernel solve specifications cover SAT models and UNSAT soundness, including assumptions, temporary constraints, and UNSAT core extraction for prepared incremental states. See the [kernel theorems](cadical/verification/README.md) and [trust boundary](cadical/verification/TRUST.md). |

## Verification Cost

| Snapshot | Project proof and specification source | Recorded proof build time |
|---|---:|---|
| MiniSAT 2.2 | 160,802 lines across 136 Isabelle theories | 54m 23s elapsed and 2h 32m 05s CPU for the eight-thread `MiniSat_AC2` session. [Batch log](minisat/isabelle/build.log) |
| CaDiCaL 3.1.0 | 165,997 lines across 40 Rocq modules | 4h 03m summed over the recorded compile times of all 42 modules, including the two generated ASTs. |

Line counts include comments and blank lines and exclude generated files and
external libraries. The two CaDiCaL ASTs add 81,090 generated lines. The CaDiCaL
timing sums `vo_compile_time` from Rocq's per-module `.aux` files and does not
measure elapsed time for a single parallel build. The advanced binary and
elimination pass proofs account for about 55% of that total. Human effort and
LLM usage costs have yet to be measured.

## Repository Structure

```text
verified-sat-solvers/
├── README.md                  # Repository overview
├── cadical/                   # CaDiCaL 3.1.0 source, kernel tests, and Rocq/BRiCk proofs
└── minisat/                   # Verified MiniSAT 2.2 C11 solver + Isabelle/AutoCorres2 proofs
    ├── README.md              # Detailed guide to what is proven, TCB, and reproduction steps
    ├── LICENSE                # MIT license (MiniSAT 2.2)
    ├── c/                     # Standalone C11 implementation (core, simplifier, API, CLI, I/O)
    ├── isabelle/              # Isabelle2026 + AFP AutoCorres2 formalization (MiniSat_AC2)
    ├── verification/          # Function-to-lemma catalogue (CATALOGUE.md) & TCB (TRUST.md)
    ├── scripts/               # Reproducible C build/test and Isabelle batch-check scripts
    └── tests/                 # Standalone pure-C float, API truth-table, and CLI test suites
```

## Quick Start (MiniSAT)

Build the standalone C binaries (`minisat/build/minisat-c-core` and `minisat/build/minisat-c-simp`) and run the C + ASan/UBSan test suite:

```sh
sh minisat/scripts/check_c.sh
```

Reproduce the full Isabelle2026 + AFP AutoCorres2 batch verification and static proof-escape audit:

```sh
sh minisat/scripts/check_isabelle.sh
```

See [`minisat/README.md`](minisat/README.md) for a detailed breakdown of the proved theorems, hypotheses, upstream bugs discovered during verification, and the trusted computing base.

For CaDiCaL build, test, and proof-check commands, see the
[verification guide](cadical/verification/README.md).
