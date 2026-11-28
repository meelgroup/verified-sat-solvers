# Plan: simplifier (SimpSolver port) and API wrappers

Written 2026-11-25 from a read-only planning pass over the sources and
theories. Line numbers refer to the tree at that date.

## Status

- **WP0a done** (b20db17..58dd986): C adjustments A1–A4, A6–A8, A10. All native differential checks pass, including the new A8, F-S2 and zombie tests.
- **WP1 done:** `theories/Simp_Model.thy` and `theories/Simp_Steps.thy`, both pure and checked in PIDE.
  - Simp_Model mirrors the C code:
    - `rec_unit`, `rec_clause`, the cursor loop `ext_cur`/`ext`, and `merge`/`merge_size`;
    - `ext_recs`, `ext_append`, `ext_other`, `ext_total_unit`;
    - the central lemma `ext_elim_sat`, plus `merge_props` and `merge_resolve_true`.
  - Simp_Steps:
    - record `sst` (base `cst` plus every MsSimpSolver field), with views `scur`/`sv`;
    - invariant `simp_inv` = `linv` (I1–I4) + `occ_ok` (I5, zombies allowed) + `queue_ok`;
    - transfer theorems `simp_sat_transfer` (total extended model) and `simp_unsat_transfer`;
    - view steps `linv_add`, `_subsume`, `_strengthen`, `_unit_*`, `_root_unit`, `_same`, `_elim`, `_elim_merge`;
    - occurrence steps `occ_clean`/`remove`/`add`/`strengthen`/`clear`/`rename`;
    - termination measures `bsub_meas`, `elim_meas`.
  - Open for WP5: the step lemmas take each operation's effect on the view as hypotheses, so the C specs must establish them. Other open points:
    - `ms_clause_strengthen` must give `removeAll l` (WP2);
    - `n_occ`, `touched` and the heap appear only in the termination measures;
    - API misuse (`set_frozen`/`set_decision_var` on an eliminated variable) would break I3.
- **WP0b done:** `survey/SIMP_SURVEY.md`. Extra C changes in ef12a2a: the `++*size` parse fix, and A5 for `ms_simp_eliminate` only.
- **WP0c done:** 7c23b25, the WP0c commit, and 3821a0a. The TU is core + simp + API, and `Core_Abs.thy` has 33 stages.
  - The comparator is now `simp_var_elim_order`. AutoCorres2 sorts callees by `fast_string_ord`, length first, so the name must be longer than `solver_var_order`.
  - The external collect hook is no longer trusted.
- **WP0d done:** e215c90, 816d04d, cefe464. All 57 theories up to Top2 check against the new TU, with no top-level statement changed. Fixes made:
  - four heaps added to `heaps_agree`;
  - a dispatch lemma over the dispatch constant;
  - `𝒫1`/`𝒫2` versions of the percolate-down lemmas (two dispatch constants);
  - `MsWatchList_C.dirty_C` qualified, because `MsOccurrence_C` also has a `dirty` field;
  - commuting map writes in BCP3.
  - Load times: Core_Abs ≈ 32 min, whole chain ≈ 1 h 50 min in PIDE.
- **Batch build** against the new TU passes (78 min, tag `core-solver-verified-simp-tu`). The stored `MiniSat_AC2` heap backs PIDE session `MS`. Theories outside the heap must import heap theories by session-qualified name.
- **WP3 done:** `theories/Simp_State.thy` and `core/Simp_Rep.thy`.
  - Simp_State:
    - `swf H R X Z` generalises W5, W10 and W11;
    - `swf_solver_wf` is the bridge to `solver_wf`;
    - `simp_wf_turn_off` (K3).
  - Simp_Rep:
    - layout lemmas, including validity of `&q->base`;
    - `simp_rep`, the footprint `ssfp`, and `SDead`;
    - `simp_rep_frame`;
    - R2: `simp_rep_core_step`, with an explicit premise `ssded` (simp scalars unchanged) that each core call must establish, plus pilot `_ssded` lemmas for the int-vector primitives;
    - R3: write lemmas through the simp struct.
  - Open:
    - `ssded` for every core function used on the base (as for the `_sd` lemmas);
    - interpretation of locale `simp_reps` by Occ_Vec and Queue;
    - a write lemma for the arena `xfield` field;
    - `API` after turn-off (AINV, DC, tlim, qh) is WP5.
- **WP2 Clause_Subsume done:** `core/Clause_Subsume.thy`.
  - `ms_clause_subsumes'_spec`: `subsumes_res` equals `subsumes_spec`, i.e. -2 = subset, l = unique strengthening literal, -1 = none. The abstraction pre-filter is sound.
  - `ms_clause_strengthen'_spec`: `remove1 l`, which equals `removeAll` for distinct literals; the abstraction is recomputed.
  - Arena corollaries.
  - **Finding SR1:** after a successful strengthen the slot keeps its allocated words (`s_aw`) while the clause shrinks, so `arena_wf`'s `s_aw = csize` fails. Source C++ `shrink` behaves the same. The simp invariant (`swf` / WP4) must relax `arena_wf` to `csize ≤ s_aw`, and the wasted-word accounting must follow the C.
- **WP2 Occ_Vec done:** `core/Occ_Vec.thy`.
  - `occv` vec_inst interpretation.
  - `occ_rep`/`occ_fp`, nested like `wl_rep`.
  - The four frame_rep properties (`occ_frame_rep_props`).
  - Entry update, write, relocation and new-entry lemmas.
  - Total cref push/reserve/clear on one entry.
  - Open:
    - interpretation of `simp_reps` (one-liner);
    - simp-level adapters (`ssded`, writes through the simp struct);
    - the clean_occ, occ_remove and release loops (WP4/5).
- **WP2 Queue done:** `core/Queue.thy`.
  - `queue_rep` is a ring list (`qlen`/`qidx`/`qlist` exactly as in the C), with footprint `queue_fp`.
  - Total specs for all 10 functions; insert growth preserves order.
  - `_other` and `_other_queue` frame lemmas.
- **WP2 Elim_Heap done:** `core/Elim_Heap.thy`.
  - `simp_var_elim_order'_spec` (`elim_less` = unsigned 64-bit product cost; no wrap-around).
  - Locale `heap_cmp` generalises the comparator-dependent heap proofs, with instances `solv` and `elim`.
  - `ms_heap_*'_espec` (insert, update, increase, decrease, percolate, clear, remove_min, init) with `ecmp_ok` and the read footprint `ecmp_fp`.
  - Trust item: `elim_fn_distinct`/`elim_fn_nonnull`, explicit premises (TRUST.md item 8).
  - Open:
    - heap order w.r.t. `elim_less` (Stage B; not needed for soundness);
    - a rule for writing an n_occ cell that re-establishes `ecmp_ok`;
    - `simp_rep → ecmp_ok`.
  - **WP2 is complete.**
- **WP4a done.**
  - `core/Simp_Reps_Inst.thy`: concrete `sr.simp_rep` from the Occ_Vec and Queue reps.
  - `isabelle/WP4_AUDIT.md`, over 21 functions:
    - 7 reusable via a bridge;
    - 7 need only a pure `swf` lemma;
    - 7 need re-proof: remove_clause (done), add_clause, propagate, simplify, reloc_all, garbage_collect, check_garbage.
  - `core/SBCP.thy`: attach, remove (lazy → `swf H (insert r R) X Z`), detach lazy/strict, satisfied and locked under `swf`.
  - SR1 (`arena_wf` equality) confirmed as the blocker for strengthening. `ms_arena_free` adds the current size to `wasted`, as the source does, so only the proof-side `arena_wf` must relax to `csize ≤ s_aw`.
- **Resumed 2026-11-26** (all checked in PIDE session `MS`):
  - `core/Simp_Basic.thy` (e0b47f2) and `core/Simp_Ssded.thy` (5cb07d0, 1040 commands): `sk`/ssded composites for every core function run on the base, including float-comparison frame rules.
  - **SR1 resolved** (3cee1fa, 455a282): `core/Arena_Wf2.thy` checks (slow lines were session contention). `SW5` now uses `arena_wf'`; `SW5_W5`/`swf_solver_wf` need `arena_compact`, and `simp_wf_turn_off` takes `arena_compact (ar (sb S))` as a premise (to be discharged by the final GC, SGC). SBCP uses the `_w2` specs.
  - **WP4b SAssign** (d508634): `wfc` (solver_wf without W5/W11) and `swf` preservation for enqueue, new_level, cancel, set_dec, rebuild, set_pol, decay, bump. Open: `new_var_swf`.
  - **WP5f Simp_Extend** (1411d77): `ms_simp_extend_model'_spec`, model := `ext` of the elimclauses; cannot fail on a well-formed stack.
  - **Simp_Occ** (7177b9a..87559c0): clean_occ, clean_all_occ, occ_remove, smudge, release (frees all simp and base blocks), n_occ write keeps `ecmp_ok`, `arena_wf'_cread_ok`; ML `aconv` assertion that the turn_off loop of `ms_simp_eliminate'` is the release loop.
  - **Simp_Wf** (2114cd3, 29d1801): `simp_wf_occ` = `simp_wf` ∧ `occ_ext` (occurrence refs ∉ X ∪ lrn; dirty_occ entries < nv; frozen/elim cover nv). Preservation by the occurrence effects and C specs. `simp_occ_remove` restores `occ_inv` only together with strengthening.
  - **SGC** (d0f43e6..8f237f5): relocation under `arena_wfx` with an xfield target; `gc_reloc_swf` (dummy units/zombies relocated, compact arena); `gc_reloc_turn_off` (K3: `solver_wf` after the final GC, discharging the `arena_compact` premise).
    - **Finding SR2:** `minisat_simp.c:778` (as the source) clears `extra_clause_field` before the final GC, so slots keep `c_xtra` while `a_xfield = False`; proofs use `arena_wfx A ≡ ∃x. arena_wf' (A⦇a_xfield := x⦈)`. No C change needed.
  - **SGC2** (89e95a1..851c460): `ms_simp_cleanup_clauses'_spec`, sskeep through cleanup and the whole simp GC, `ms_simp_garbage_collect'_off` (simp off), `swfx`, `ms_simp_garbage_collect'_turn_off` / `ms_solver_garbage_collect'_turn_off` (turn-off GC through the real base call: swf with R=X=Z={}, compact, `coll_hook = 0 ⟶ solver_wf`), hook dispatch and `ms_solver_check_garbage'_hook`.
  - **SPropagate** (13cf313..5b3ebb9, 5453 commands): `ms_solver_propagate'_swf` with result `spg_post` (pg_post with `sprel2`/`SPO`/`SCM`, since `solver_wf_m7` is false under swf); lazily detached clauses are dropped by the initial clean_all_watches as in the C; `inp_push_attach_spre`; `ms_solver_unchecked_enqueue'_spec_w2` (WP4_AUDIT's class (a) for unchecked_enqueue needed `arena_wf`).
  - **Simp_Merge**: `ms_simp_merge_size'_spec` (87a53a9) against `merge_size`.
  - **SInput**: `new_var_swf`, `simp_wf_occ_new_var`, base new_var lifted into simp_rep, all simp-level steps of ms_simp_new_var.
  - **Simp_Merge** done: `ms_simp_merge'_spec` (8bef78b) against `merge` (result in `add_tmp`).
  - **SPropagate** extended: `cframe` (dec, arefs, alive, per-slot literal multisets and marks unchanged) and `tframe` (old trail prefix, new entries have reasons) in `sprel2`.
  - **SAddClause** (5d50623..6b1c0ea): `ms_solver_add_clause'_swf`, `sinp_add_AINV`, `simp_add_base_step` (base add_clause on the simp state keeps swf and gives `linv (F @ [C])` or `F @ [C]` unsat; premises: learnts entailed and free of eliminated variables).
  - **SGC3/SGC4** (..e936d60): simp-on GC (`ms_simp_reloc_all'_on`, `ms_simp_garbage_collect'_on`), and `ms_solver_check_garbage'_wf`/`ms_solver_garbage_collect'_wf`: simp_wf_occ → simp_wf_occ with R = {}, sv unchanged, simp_step frame.
  - **SInput** (..d8fb408): `ms_simp_new_var'_spec`/`_wf`; `hkeep` machinery for hooks of a dead base.
  - **SInit** (..1d6ad59): `ms_simp_init'_spec`/`_wf` (simp_wf_occ for the empty formula, dummy unit at ref 0). Frame clause in progress.
  - **SMaintain/SMaintain2** (..f1f85f1): `ms_solver_simplify'_simp_wf` (simp-phase simplify: Dead / ¬satisfiable F / simp_wf_occ with the same F). Premises: `lent` (learnts entailed by scur, no eliminated vars; `lent_nil` for lrn = []), `¬ remove_satisfied` (set by ms_simp_init), and `spg_xf` (propagate keeps a_xfield; being discharged in SPropagate).
  - **Simp_Lifecycle** (2d08f07, c86e127): set_frozen (premise: never freeze an eliminated variable, I3), is_eliminated, update_elim_heap under simp_wf_occ. Release was already complete in Simp_Occ.
  - **Simp_Record** (..67a814f): `simp_record_literal'_spec`, `simp_record_clause'_spec` against `rec_unit`/`rec_clause`; `ewf_rec_*`.
  - **Simp_Clause**: `ms_simp_remove_clause'_spec`, `simp_wf_occ_remove` (ffc8d35).
  - **Done since (2026-11-26 evening):** gather_touched (Simp_Gather), init frame (SInit `_fr`), simp-mode add_clause without rcheck (SAddClause4 `ms_simp_add_clause'_spec`, SAddClause_Full/_Full2/SAddClause5 frames), base accessors (Api_Access), qnt invariant (Simp_Inv2 `simp_wf_full2`), propagate under the SR3 exemption (SPropagateE), strengthen (Simp_Strengthen2–6: `ms_simp_strengthen_clause'_specB`, `str_hyp_holds`, `rm_pk_hyp_holds`, `rm_fp_hyp_holds`), turn-off branch and K3 bridge (Simp_Eliminate `eo_off_spec`, `eo_off_API`).
  - **Done (2026-11-27):** backward subsumption (Simp_Subsume/2/3: `ms_simp_backward_subsumption_verbose'_spec`, wrapper; Simp_Subsume_Bridge `bsubv_hyp_holds`, `bsubw_hyp_holds`; failure frames in place, Simp_BsubF `bsubf_hyp_holds`), variable elimination (Simp_Elim0–7: `el_main`, `elim_hyp_full` with ocp/rmf/bsubw/bsubf all discharged — Simp_Elim_Frames `ocp_hyp_holds`, Simp_PFrame `rmf_hyp_holds`), eliminate loop (Simp_Eliminate/2: `ms_simp_eliminate'_spec`, `me_off_API`; `gco_hyp_holds`), F-E1 without a C change (Solve_Intr `ms_solver_solve'_spec0` from API0).
  - **Done (2026-11-27, later):** G-ASM (asm through ekeep/eo_*_post/me_post); simp solve composition (Simp_Solve `ms_simp_solve'_spec`, `ms_simp_solve_limited'_spec`: Result 0 with a dead base, or Result 1 with `resok` of `*out` — TRUE: total model of F and the assumptions, FALSE: unsat under the assumptions; stack cells released). Both are parametric in `elim_hyp`, `bsubv_hyp`, `elim_fn_distinct` and two open frame hypotheses: `elim_fr_hyp` (value frame `nstep` of `ms_simp_eliminate'`, being discharged in Simp_Eliminate) and `solve_nd_hyp` (G-NV). The limited wrapper takes `einv` of the state with the new assumptions (`einv_asm` not proved).
  - Open: G-NV (core solve keeps nv/dec: needs Propagate.prel/conf_res/dec_res/Search3/Solve to carry dec — planned heap-theory edit and heap rebuild), client theorem (WP6), API add/solve wrappers (WP7), final batch build and docs (WP8).
  - **Simp_Inv** (d4d7a62): `simp_wf_full = simp_wf_occ ∧ simp_lens` (use_simp ⟶ |nocc| = 2·nv, |eix| ≤ nv, |touched| = nv) with `_full` corollaries of init, new_var, set_frozen, gather_touched (premise use_simp; `n_touched ≠ 0 ⟶ use_simp` is not preserved by the turn-off branch), remove_clause, clean_occ(s), record (lengths), GC, check_garbage and simplify. Resolves the recurring length premises.
  - **SPropagateE** (4f4a98c): `ms_solver_propagate'_swfE` (exemption-parametric W7) and `ms_solver_propagate'_swfB`.
- **SR4 relaxation and re-check (2026-11-26):** `arena_wf'` (`theories/Simp_State.thy`) now brackets the wasted counter, `Σ csize (freed) ≤ a_wasted ≤ Σ s_aw (freed)`, instead of `a_wasted = Σ csize (freed)` (lead decision, SR3_DESIGN §5/§7: a freed clause may be shrunk by `ms_simp_strengthen_clause`). `arena_wf_compact` is unchanged in statement (under `arena_compact` both bounds coincide, so the equation of `arena_wf` is recovered after the final GC). New/changed lemmas: `sum_filter_compact`, `sum_filter_slack` (Simp_State); `sum_filter_upd_le/_eq`, `arena_wf'_wasted`, `sum_freed_free_w2` (now two bounds), `arena_wf'_strengthen_any` (no `¬ s_freed` premise; `arena_wf'_strengthen` derived) (Arena_Wf2); `arena_wf'_aupd_x` takes the two bounds on the new counter (SBCP); SPropagate `arena_wf'_set_lits` and Simp_Gather `amarks_wf` adapted.
  - **All simp theories re-checked against core.c 29be4908… (A11–A14) with SR4 relaxation** in PIDE session `MS` (heap MiniSat_AC2 of 593343b), all status ok, no sorry/oops. Commands: Simp_Model 902, Simp_Steps 1093, Simp_State 150, Simp_Rep 945, Occ_Vec 1336, Queue 2325, Simp_Reps_Inst 28, Elim_Heap 1326, Clause_Subsume 1302, Simp_Basic 580, Simp_Ssded 1040, Arena_Wf2 2274, SBCP 1266, SAssign 827, Simp_Occ 2379, Simp_Wf 358, Simp_Extend 493, Simp_Merge 1288, SGC 5026, SGC2 1062, SGC3 2023, SGC4 1010, SPropagate 5734, SAddClause 1772, SAddClause2 1118, SAddClause3 521, SInput 2563, SInit 1359, SMaintain 1884, SMaintain2 788, Simp_Lifecycle 285, Simp_Clause 1416, Simp_Record 655, Simp_Gather 1506, Api_Access 620, Simp_Strengthen 409. No breakage from the new C bodies (no committed theory states a spec about the changed functions).
- **Next:** WP4 class (c): SInput (add_clause + the `add_tmp` variant), SPropagate, SMaintain (simplify), SGC (reloc_all with an xfield target and zombies; GC and check_garbage with the hook).
- **`ms_simp_strengthen_clause` done (2026-11-26):** `core/Simp_Strengthen6.thy` proves the top-level spec `ms_simp_strengthen_clause'_specB` (under `simp_wfB`) and the bridge `str_hyp_holds` (Simp_Subsume's `str_hyp`, with the `B ≤ |trail|` hypothesis). With `rm_pk_hyp_holds`/`rm_fp_hyp_holds` (Simp_Strengthen3) every hypothesis of the backward-subsumption loop on the strengthening/removal calls is discharged. Details: SR3_DESIGN §4.

- **Completed (2026-11-28).** All remaining hypotheses of `Simp_Top.shyps`, all WP6 top-level simplifier theorems, all WP7 API solve wrappers, and WP8 batch-build/documentation integration are complete:
  - **G-FR (`elim_fr_hyp`):** `Simp_Eliminate` and `Simp_Eliminate2` merged with `ms_simp_eliminate'_spec_fr` (`ofr` frame in every outcome, `nstep` when not `Dead`, `Dead ⟹ Result 0`), `Simp_BsubW` and `Simp_Subsume_Bridge` updated, and `Simp_Solve.elim_fr_hyp_holds` proved (temporary `*X.thy` dev copies removed).
  - **G-NV (`solve_nd_hyp`, without modifying the `MiniSat_AC2` base theories):** `Simp_SolveNd.thy` proves `solve_nd_hyp_holds` (`nv (sb S) = nv (sb ss) ∧ dec (sb S) = dec (sb ss)` across `ms_solver_solve'`) by fusing a partial `runs_to_partial` postcondition through `ms_solver_propagate'`, `ms_solver_reduce_db'`, `ms_solver_simplify'`, `search_conflict'`, `search_decide'`, `ms_solver_search'`, and `ms_solver_solve'`, plus `einv_asm`.
  - **G-FAIL (`sfail_hyp`):** `Simp_Cks.thy` proves component-pointer preservation `cks q` across all core/simplifier operations (including `simp_collect_hook'`) and `Simp_Fail.thy` proves `ms_simp_eliminate'_fail`, `ms_simp_solve'_fail`, `ms_simp_solve_limited'_fail`, and `sfail_hyp_holds` (reconstructing `∃S. sr.simp_rep t q S` on every `Result 0` exit so `ms_simp_release'` frees all allocations).
  - **WP6 (`Simp_Top2.thy`):** `(in core_global_addresses)` `shyps_open_holds`, `shyps_holds`, `ssolve_stage_full`, `sadd_solve_stage_full`, `simp_client_solve_spec_full`, and `simp_client_safe_and_sound_full` proved unconditionally (zero `sorry`/`oops`/`axiomatization`).
  - **WP7 (`Api_Access.thy`, `Api_Add.thy`, `Api_Solve.thy`):** total `runs_to` specs proved for all 35 C API functions in `core.c`, including all 6 solve wrappers (`ms_solver_solve_limited_source'`, `ms_solver_solve_bool'`, `ms_solver_solve_literals'`, `ms_simp_solve_limited_source'`, `ms_simp_solve_bool'`, `ms_simp_solve_literals'`, with `(in core_global_addresses)` `_spec_full` corollaries).
  - **WP8:** `isabelle/ROOT` and `scripts/check_isabelle.sh` updated to build all 136 core, simplifier and API theories in `MiniSat_AC2`; `verification/CATALOGUE.md`, `verification/TRUST.md`, `isabelle/PLAN.md`, `isabelle/core/README.md`, and `isabelle/provenance.json` updated.

## Key findings

- **F-E1 (2026-11-26, open).** After an interrupted backward subsumption (A11), `qhead` is rewound to `bwdsub_assigns`, so after turn-off the base satisfies `swf` but not API's `ok ⟶ qh = |trail|`. The base solve is then called with the sticky interrupt set. Needs either a core solve spec for the interrupted entry (one propagate, then UNKNOWN) or a behaviour-preserving C change (simp solve returns UNKNOWN when interrupted during simplification). Decide with the simp solve wrapper.
- **F-E2.** API needs DC (non-eliminated variables are decision variables); the simp invariant does not record it. `Simp_Eliminate` carries `sdc`, established by `new_var q 1 1` and kept by elimination (dec cleared only for the eliminated variable).

- **SR3 (2026-11-26). Strengthening breaks W7 transiently.** In the long branch of `ms_simp_strengthen_clause` (detach strict, `remove1 l`, attach), the shifted literal at index 1 can be false at root and already propagated: e.g. `[b, c, ¬x]` with `x` a root unit behind `qh`, strengthened by `b`, gives watches `c`, `¬x`. Source `SimpSolver::strengthenClause` behaves the same (`Clause::strengthen` keeps order).
  - Reachable: `backward_subsumption` empties the queue before the dummy-unit pass for pending root assignments (`bwdsub_assigns < trail.size`).
  - Not unsound: a missed implication; a later falsification of `c` is still caught as a conflict.
  - In a normal run the dummy-unit pass for `x` strengthens every clause containing `¬x`, so W7 holds again when the loop exits with `bwdsub_assigns = trail.size`. W7 is only broken inside `backward_subsumption` (eliminate_var ends with a complete bwdsub; adds happen while W7 holds).
  - **Interrupt path:** on interrupt the loop clears the queue, sets `bwdsub_assigns = trail.size` and exits with W7 possibly broken for good. The C port's interrupt hook is not sticky (an addition over the source, whose `asynch_interrupt` is sticky), so the base search could then run with W7 broken. In the source, a sticky interrupt makes `solve_` return `l_Undef` after one propagate.
  - Planned treatment: a relaxed invariant inside `backward_subsumption` only (W7 exempting watches false at root whose trail index is ≥ `bwdsub_assigns`), restored at normal exit; plus, for the interrupt path, a behaviour-preserving C change (simp solve returns UNKNOWN when simplification was interrupted, matching the source's sticky-interrupt result). Batch that C change with any others (needs a Core_Abs re-run).

- **K1. The simp-phase base solver never satisfies `solver_wf`.**
  - W5 (`theories/Solver_State.thy:316`) is broken in three ways:
    - `ms_simp_init` sets `arena.extra_clause_field = true` (`c/minisat_simp.c:49`).
    - The dummy unit `bwdsub_tmpunit` is alive but is not a root (54-56).
    - Lazily removed clauses stay in `clauses` until `ms_simp_cleanup_clauses` runs.
  - W11 (`coll_hook = 0`) is broken: `ms_simp_init` installs `simp_collect_hook` (51-52).
  - Consequences:
    - The core specs that require `solver_wf` do not apply as stated: add_clause, propagate, simplify, garbage_collect.
    - `ms_solver_reloc_all'_spec` assumes an empty target with `¬ a_xfield` (`GC.thy:23`, `:94`).
- **K2. Zombie clauses.** `ms_simp_reloc_all` relocates every entry of the subsumption queue, including clauses already freed (343-349).
  - `ms_arena_reloc` copies a freed slot and keeps `mark = 1` (`c/minisat_arena.c:113-140`). The source does the same (`simp/SimpSolver.cc:693-699`).
  - So the simp invariant must allow live, non-root slots with `mark = 1`.
- **K3. Turn-off path.** `eliminate(turn_off = true)` (`SimpSolver.cc:637-651`, `minisat_simp.c:764-774`) frees the simp data and clears `xfield`.
  - After that, a simp GC behaves exactly like a core GC.
  - With C change A8 (set `collect_hook = NULL` after the final GC), the base satisfies `API F0' cs`. Then `ms_solver_solve'_spec_full` (`Search3.thy:1688`) applies unchanged.
  - This is the CLI flow: `minisat_cli.c:216` eliminate(true), `:236` solve, as in `simp/Main.cc:154,181`.
  - **Phase 1** covers this flow. **Phase 2** (incremental, with the hook live during search) is deferred.
- **K4. Not on the simp call path:** `minisat_occ.c` and `minisat_object_queue.c`.
  - `minisat_simp.c` uses its own `MsOccurrence` and the core `MsRefQueue`. Leave both files out of the TU.
- **K5. Function-pointer calls** become `map_of_default ⊤ [(core.f, f')]` (`core/Heap_Rep.thy:562-565`).
  - Adding callees changes exactly three bodies: `heap_percolate_up'`, `heap_percolate_down'`, `ms_solver_garbage_collect'`.
- **K6. Source-level findings.**
  - **F-S1.** `ms_simp_substitute` (663-694) records no model extension. Exclude it from the client theorem.
  - **F-S2.** An assumption on an eliminated variable is rejected only when `simplify && use_simplification` (788-800; source `SimpSolver.cc:97-111`). After turn-off, model extension can violate it. Behaviour matches the source. The client theorem avoids it with frozen assumptions or `A = []`.
  - **F-S3.** Eliminating while learnts are present breaks the `AINV` shape. Phase 1 has `lrn = []`.

## Inventory

- **`c/minisat_simp.c`** (821 lines, 36 functions). No float operations and no varargs.
  - Data structures (`minisat_simp.h:10-23`):
    - the frozen, eliminated, touched, `n_occ` and `dirty_occ` vectors;
    - the occurrence lists `occurs` (`MsBuffer` of `MsOccurrence { refs; dirty }`);
    - `elimclauses` (a `uint32` word stack);
    - the subsumption queue (`MsRefQueue`);
    - the elimination heap (comparator `simp_elim_order`);
    - the dummy unit `bwdsub_tmpunit`.
  - Hooks: the interrupt hook via `ms_solver_interrupted`; the collect hook (installed by simp itself); the heap comparator.
- **Specs still missing:** `ms_clause_subsumes'`, `ms_clause_strengthen'`, and all 10 queue functions (`c/minisat_queue.c:4-99`, already translated).
- **`c/minisat_api.c`** (291 lines):
  - Accessors (38-74): read-only specs.
  - Add wrappers (75-110): pass `&s->add_tmp`, so they need the variant spec.
  - Solve wrappers (111-144): compose `budget_off` with the solve specs.
  - Out of scope: `to_dimacs_*` (stdio), `drand`/`irand` (opaque floats), and the correspondence helpers.

## TU strategy: extend `core_all.c.in` (one TU, one Core_Abs re-run)

A second TU would have its own `lifted_globals`, so none of the core proofs could be reused.

**TU changes**
- Add `#include "minisat_simp.c"` and the guarded `minisat_api.c`.
- Forward-declare `simp_elim_order` and `simp_collect_hook`.
- Callee lists:
  - `MS_HEAP_LESS_CALLEES solver_var_order, simp_elim_order`
  - `MS_COLLECT_HOOK_CALLEES simp_collect_hook`
- Drop `ms_external_collect_hook` and its trusted body and lemma (`Core_Abs.thy:227-236`, `:950-954`). This removes one trust item.

**Core_Abs changes**
- `addressable_fields` (generate the list with a script): `MsSimpSolver_C.base_C`, the simp vector, queue and heap fields, `bwdsub_tmpunit_C`, and `MsOccurrence_C.refs_C`.
- New allocator wrappers for occurrences.
- Scopes:
  - `simp_elim_order` before the heap scope;
  - a "simp GC" scope between `ms_solver_reloc_all` and `garbage_collect`;
  - the remaining simp functions after `ms_solver_solve`;
  - then the API scope.

**Risks to check in the survey (WP0b)**
- **R1.** The three changed bodies:
  - `heap_cmp_call` (`Heap_Rep.thy:562`) needs restating;
  - `Solver_Field_Ops.thy:1107-1120` needs a distinctness fact for the two comparators;
  - GC2's NULL branch.
- **R2.** New heaps in `lifted_globals`. `heaps_agree` (`Vectors.thy:173-203`) must list them, or the core frames would say nothing about simp memory.
- **R3.** `MsSolver_C` as an addressable field: check `heap_MsSolver_C_def` and `IS_VALID` of `&q->base`.
- **R4.** Obstacles:
  - `goto` with early exits (bug 6d);
  - local arrays `MsLit a[] = {p, q}` in the API;
  - struct-initialiser returns.
- **R5.** Extra Core_Abs time and memory.

## C-port adjustments (behaviour-preserving, differentially tested)

- **A1.** Monomorphise the simp `MsBuffer` uses:
  - `occurs` becomes a new typed vector `MsOccurrenceVec`, with new alloc wrappers;
  - the occurrence `refs`, the locals `positive`/`negative`, and `elimclauses` become `MsCRefVec`;
  - the growth policy is identical.
- **A2.** StrictC: split the chained assignments (42-48) and the `++` inside an expression (385).
- **A3.** Bug 6b: the address-taken `int var` (76, 742) and `int length` (622) become `MsIntSlot`.
- **A4.** Bug 6a (precautionary): split the `||` chains over heap fields at 9-10, 204-206, 251, 253-254, 374, 504-505, 603-604, 666-668.
- **A5.** Bug 6d (only if the survey's L2 phase fails): status-code helpers for the loop bodies of `eliminate_var` (612-648), `eliminate` (731-762) and `backward_subsumption` (376-439).
- **A6.** Use `ms_wrap_int` at 365 and 747. Prove the bound for the cast at 421.
- **A7.** Remove the `const MsClause **` out-parameters of `simp_merge_premises` (498-511).
- **A8.** Turn-off branch: after the final `ms_solver_garbage_collect(base)` succeeds (774), set `collect_hook = NULL` and `collect_context = NULL`.
- **A9.** Closed-world callee defines in the TU.
- **A10.** `#ifndef MS_AUTOCORRES` guards for the API I/O and the correspondence helpers.
- **A11.** A deliberate deviation, not behaviour-preserving (SR3/SR3b; `SR3_DESIGN.md` §3 and §7; `verification/TRUST.md`). On the interrupt exit of `ms_simp_backward_subsumption_verbose`:
  - set `base->asynch_interrupt = true` (sticky);
  - keep `bwdsub_assigns`;
  - rewind `qhead` to `bwdsub_assigns` if it is larger;
  - clear the queue and `break`, as before.

  The `trail.size > INT_MAX` test and the assignment `bwdsub_assigns = trail.size` are gone. No other interrupt exit changed:
  - `simp_eliminate_candidate` (`BREAK`) is unchanged;
  - in `simp_eliminate_round`, the interrupt test after bwdsub now always fires once bwdsub was interrupted, so the `ms_simp_eliminate` loop ends with `CLEANUP` even while dummy passes are pending.

  Proof obligation: `swfB_rewind` (Simp_Strengthen).
- **A12.** SR5 (`SR3_DESIGN.md` §6). In the long branch of `ms_simp_strengthen_clause`, before the strict detach: if `clause->literals.data[0] == literal.x` and `ms_solver_locked` holds, set `reasons[var literal] := MS_CREF_UNDEF`, as `ms_solver_remove_clause` does. The only state difference from the source is that level-0 reason (the source keeps a stale or relocated reference).
- **A13.** `add_tmp` aliasing. Each call that passed `&base->add_tmp` to `ms_simp_add_clause` / `ms_solver_add_clause` now:
  1. copies `add_tmp` into a stack-local `MsIntVec` (`ms_vec_init` + `ms_vec_copy`);
  2. adds that copy;
  3. copies the sorted, pruned clause back into `add_tmp`;
  4. releases the local on every path.

  The copy-back makes `add_tmp` end as in the source; `same_simp` and the API test compare it. It stays within `add_tmp`'s capacity, and an allocation failure takes the existing failure path.

  The calls are in `ms_simp_eliminate_var` and `ms_simp_substitute`, and in the API wrappers through two new static helpers, `api_solver_add_tmp` and `api_simp_add_tmp` (`c/minisat_api.c`). The final unscoped `autocorres` call covers them, and they are not function-pointer callees.

  `ms_simp_merge` still writes into `add_tmp`.
- **A14.** SR6 (`SR6_ANALYSIS.md` §5). This is a deliberate deviation that fixes an upstream soundness bug. In `ms_simp_add_clause`, the rcheck test runs only when `base->learnts.size == 0`, written as a nested `if` under `if (solver->use_rcheck)` (cf. A4).
  - Behaviour equals the source whenever no learnt clause exists: every single-call trace, the CLI shape, and rcheck off.
  - Otherwise the clause is added, and only `propagations` differs.
  - The differential reference carries the same guard: `scripts/prepare_reference.py` writes `build/reference/simp/SimpSolver.cc`, which the simp differential scripts compile.
  - Proof obligation, only if rcheck is admitted (5i): the rcheck step lemma uses `learnts = []`, which now holds by the guard.

**Tests**
- Existing: `check_simp_state.sh`, `check_simp_components.sh`, `check_simp_solve.sh`, `check_api.sh`, `check_cli.sh`, `check_types.sh`, the Cerberus simp scripts, and `check_all.sh`.
- New:
  - A8: compare `-verb=2` statistics and models against the source on the CLI corpus, and assert the hook is NULL after turn-off.
  - F-S2 case.
  - GC with zombie relocation: arena words equal to the source.
  - A11, in `simp_solve_differential.cc`:
    - an explicit trace against the source, checking the sticky flag, the kept `bwdsub_assigns` and the rewound `qhead`;
    - a sweep where a one-shot hook fires at query k = 1..10, over 96 formulas plus 5 SR3b regression pairs. Every result is checked against a truth table.
  - A12: `sr5_locked_first_literal` in `simp_state_differential.cc`.
  - A13: every add wrapper against the source, comparing results, state and the final `add_tmp`, in `api_differential.cc`.
  - A14: `tests/sr6_regression.cc` (run by `check_simp_solve.sh`, linked against the original source), the §3 trace of `SR6_ANALYSIS.md`. The source model violates F, and the port's model is checked against a truth table.
- **Finding SR6 (closed by A14; see `SR6_ANALYSIS.md`).**
  - Root cause: upstream MiniSat 2.2's rcheck drop (`simp/SimpSolver.cc:144`). `implied` propagates over learnt clauses as well, and a later elimination ignores them. A clause implied only through learnts is therefore lost, which breaks I2.
  - The interrupt only postpones elimination until after a search. The bug is unreachable in the single-call theorem shape and reachable through the multi-call API with rcheck on.
  - Fixed in the port by A14, and the reference was patched to match. `tests/sr6_regression.cc` is the regression test.

## Pure layer (needs no Core_Abs; can start at once)

**`theories/Simp_Model.thy`**
- Encoding of `elimclauses`: `rec_clause` (pivot first, then length) and `rec_unit`.
- `ext :: 32 word list ⇒ int list ⇒ int list`, matching the C loop at 696-722 exactly.
- Lemmas:
  - `ext (E @ R) M = ext E (ext R M)`;
  - `ext` changes only pivot variables;
  - totality on pivots.

**`theories/Simp_Steps.thy`**
- Abstract simp state: `cur` (live original clauses and root units), `E`, the eliminated set, the frozen set, the occurrence abstraction with dirty flags, `n_occ`, touched, the queue, the dummy unit, and the zombies.
- Invariant `simp_inv`:
  - **I1.** Each clause of `cur` is entailed by `F`.
  - **I2.** `M ⊨ cur ⟶ ext E M ⊨ F`.
  - **I3.** Eliminated variables do not occur in `cur`, are non-decision variables, and are disjoint from the frozen set.
  - **I4.** Records are well formed.
  - **I5.** Occurrence completeness. Without I5, elimination is unsound.
- Step lemmas: add, subsumption, self-subsuming strengthening (including to a unit), dummy-unit subsumption, elimination (key lemma: default unit plus reverse scan), occurrence cleaning, and GC renaming.
- Transfer theorems:
  - SAT: `ext E M` satisfies `F` and `A` when `vars A ∩ elim = {}`.
  - UNSAT: `sat_under F A ⟹ sat_under cur A`.
- Termination measures for `backward_subsumption` and `eliminate`.

## Work packages

**WP0 (serial)**
1. 0a: C adjustments A1-A10 and their tests.
2. 0b: scratch survey (`install_C_file` + `init-autocorres`, then scoped autocorres); check R1-R4.
3. 0c: regenerate `core.c` and edit `Core_Abs.thy`.
4. 0d: repair and re-check the existing 56 theories.

**WP1 (parallel from the start):** `Simp_Model.thy`, `Simp_Steps.thy`.

**WP2:** four new theories:
- `core/Queue.thy` (10 specs);
- `core/Occ_Vec.thy`;
- `core/Elim_Heap.thy` (comparator hypothesis `hcmp_ok` = solver ∨ elim; keep the old names as corollaries);
- `core/Clause_Subsume.thy`.

**WP3**
- `theories/Simp_State.thy`: `swf R X Z cs`, i.e. `solver_wf` with W5 generalised (xfield free; alive = db_refs ∪ dummy ∪ zombies, none of them watched or a reason) and W11 hook ∈ {0, `simp_collect_hook`}. Plus the bridge to `solver_wf`.
- `core/Simp_Rep.thy`: `simp_rep`, the footprint `ssfp`, and `SDead`.

**WP4:** core specs under `swf`. Start with an audit of which `solver_wfD` facts each spec actually uses.
- SInput: add_clause, plus the `add_tmp` variant.
- SPropagate.
- SBCP.
- SGC: reloc_all with an `xfield` target, `ms_simp_reloc_all` (zombies), `ms_simp_garbage_collect`, simp-mode garbage_collect/check_garbage.
- SMaintain.

**WP5:** simp C-level specs:
- Simp_Basic, Simp_Merge;
- Simp_Lifecycle;
- Simp_Clause;
- Simp_Subsume (total);
- Simp_Elim;
- Simp_Extend (refines `ext`);
- Simp_Eliminate (turn-off, A8, establishes `API`);
- Simp_Solve (via `ms_solver_solve'_spec_full`);
- optional: Asymm, substitute (safety only).

**WP6:** `Simp_Top.thy`/`Simp_Top2.thy`, the client theorem (shape below).

**WP7:** `core/Api_Wrap.thy`:
- the add_clause `add_tmp` variant spec closes the PLAN open item and covers the add wrappers;
- solve wrappers;
- accessors.

**WP8:** update PLAN, README hashes and TRUST (the collect hook becomes verified; two new allocator contracts).

**Order:** 0a → 0b → 0c → 0d → {WP2, WP3} → WP4 → WP5 → WP6. WP1 runs in parallel throughout; WP7 follows SInput and Simp_Clause.

## Final theorem shape

`simp_client` = `ms_simp_init'`; then `ms_simp_new_var' q 1 1` per variable; then `ms_simp_add_clause'` per clause; then `ms_simp_solve_limited' q av 1 1 out`; then `ms_simp_release'`.

Preconditions: those of `Top2.client_safe_and_sound_full`.

Postcondition: the same, plus `total_model_ok Cs A (model)` on TRUE (every variable 0/1, every clause and assumption true).

CLI-shape corollary: `eliminate' q 1`, then `solve`, with `A = []`.

New hypotheses: default simp configuration (no asymm/rcheck unless 5i), no `ms_simp_substitute`, C change A8, and the interrupt hook as in `hook_ok`.
