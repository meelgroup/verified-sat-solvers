# Verified SAT Solvers

Source-connected formal verifications of real-world C SAT solvers, proving
implementation-level **memory safety**, **termination**, **SAT model soundness**,
and **UNSAT soundness** directly over parsed C code rather than standalone
handwritten algorithm models.

## Solvers

| Directory | Solver | Implementation | Proof Assistant & Frontend | Verified Scope & Top-Level Guarantees |
|---|---|---|---|---|
| [`minisat/`](minisat/) | **MiniSAT 2.2** (core CDCL + BVE simplifier + C API) | Standalone C11 port (`minisat/c/`) | **Isabelle2026** + **AFP AutoCorres2** (`L4V_ARCH=ARM64`, 136 theories, zero `sorry`/`axiomatization`) | Total correctness (`runs_to`): memory safety, absence of signed integer overflow, termination, SAT soundness (including total `{0, 1}` model reconstruction across variable elimination), UNSAT soundness under assumptions, and leak-free deallocation (`Top2.client_safe_and_sound_full`, `Simp_Top2.simp_client_safe_and_sound_full`, and 35 C API specs). |

## Repository Structure

```text
verified-sat-solvers/
├── README.md                  # Repository overview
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
