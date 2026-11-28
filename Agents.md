# Verified SAT Solvers — Agent Guide

This repository (`meelgroup/verified-sat-solvers`) hosts source-connected
formal verifications of C SAT solvers. Each solver lives in its own top-level
directory.

## Active Solver Directories

### `minisat/` — MiniSAT 2.2 (Isabelle2026 + AFP AutoCorres2)

**Pipeline:** `minisat/c/` → `minisat/scripts/autocorres_preprocess.sh` →
`minisat/isabelle/core/core.c` → AutoCorres2 C parser (Simpl) → AutoCorres2
proof-producing abstraction → Isabelle/HOL proofs (`minisat/isabelle/`, session
`MiniSat_AC2`, 136 theories).

- **Documentation & plans:** `minisat/README.md`, `minisat/verification/TRUST.md`,
  `minisat/verification/CATALOGUE.md`, `minisat/isabelle/PLAN.md`,
  `minisat/isabelle/SIMP_PLAN.md`, `minisat/isabelle/INVARIANTS.md`, and
  `minisat/isabelle/provenance.json`.
- **Interactive theory checking:** Use the **Isabelle PIDE MCP** tools (`L4V_ARCH=ARM64`,
  base session `AutoCorres2_Main`), followed by reproducible batch verification via
  `sh minisat/scripts/check_isabelle.sh`.
- **Standalone C build & tests:** `sh minisat/scripts/build_cli.sh` and
  `sh minisat/scripts/check_c.sh` (runs with ASan + UBSan).

## Core Trust Principles (All Solvers)

1. **Source connection comes first:** All authoritative proofs must apply to the
   exact parsed C implementation (hash-checked against recorded SHA-256 pins),
   never an unverified handwritten model.
2. **Zero proof escapes:** No `sorry`, `oops`, `axiomatization`,
   `quick_and_dirty`, `skip_proofs`, `Admitted`, or `no_body` prototypes.
3. **Non-vacuous external contracts:** Every external C prototype must have a
   definitional specification body and a machine-checked non-vacuity lemma.
4. **Strict outcome separation & honest TCB:** Keep allocation/input/limit
   errors, interruption/`UNDEF`, `SAT`, and `UNSAT` distinct, and document every
   trusted component and unverified boundary explicitly in `TRUST.md`.
