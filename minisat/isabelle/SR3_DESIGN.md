# SR3: the watch invariant inside backward subsumption

Written 2026-11-26. Line numbers refer to `c/minisat_simp.c` at HEAD (bb2d6d8).
Finding SR3 is described in `isabelle/SIMP_PLAN.md`. This note adds findings
**SR4** (it blocks the size-2 branch of strengthening), **SR5** (strengthening
a reason clause breaks W4) and **SR3b** (a latent soundness hole on the
interrupt path). Theory: `isabelle/core/Simp_Strengthen.thy`.

## 1. Definitions

`L` is `s_subsumption_lim`. `B` is a ghost bound with `B ≤ s_bwd_assigns`;
§3 explains why it is a parameter.

```
small L cs r  ≡ L = -1 ∨ int |clits cs r| < L

wl_invB L B Q cs ≡                         (wl_inv with an exemption)
  ∀r∈db_refs cs. ∀k<2.
    lit_neg (clits cs r ! k) ∈ set (take Q (trail cs)) ∧
    ¬ (r ∈ set (cls cs) ∧ small L cs r ∧ lit_neg (clits cs r ! k) ∈ set (drop B (trail cs)))
    ⟶ ∃K∈set (clits cs r). K ∈ set (trail cs) ∧ lv cs (lit_var K) ≤ lv cs (lit_var (clits cs r ! k))

W7B L B cs        ≡ ok cs ⟶ wl_invB L B (qh cs) cs
swfB L B H R X Z  ≡ swf_m7 H R X Z cs ∧ W7B L B (SD R cs)     (swf_m7: SBCP.thy:191)

bfree L B R cs ≡ ∀r∈set (cls cs) - R. small L cs r ⟶
                   ∀l∈set (clits cs r). lit_neg l ∉ set (take B (trail cs))
```

A watch is **exempt** when four things hold:

- it belongs to an original clause;
- that clause is small;
- the watch is false at root;
- the negation of the watch sits at trail index ≥ `B`.

`bfree` says the dummy-unit passes for `trail[0..B)` are complete: no small
live original clause still contains a literal falsified by one of those
assignments.

**Proof device (the `ok := False` trick):**
`swf_m7 H R X Z cs ⟷ swf H R X Z (cs⦇ok := False⦈)`. No conjunct of `swf_m7`
reads `ok`, and `W7` is vacuous when `ok` is false. So every pure
`swf`-preservation lemma (`remove_swf`, `attach_swf`, `enq_swf`, ...) yields
`swf_m7` for the same effect function. Only the `W7B` part needs a new proof.

## 2. Obligations

### (a) `ms_simp_strengthen_clause` maps `swfB L B` to `swfB L B` (and keeps `bfree L B R`)

**Long branch (lines 271-276):** strict detach, `remove1 l`, attach.

- The heap specs used are class (a):
  - `ms_solver_detach_clause'_spec_w2`, with side conditions from `swf_m7`;
  - `ms_clause_strengthen'_arena_w2`;
  - `ms_solver_attach_clause'_swf` (precondition `attach_spre`, no W7).
- The new clause `C' = remove1 l C` has new watches `C'[0]` and `C'[1]`. A
  watch whose negation is in `take qh trail` is in one of two places:
  - at index < `B`: impossible, because `bfree` holds and `C' ⊆ C`;
  - at index ≥ `B`: exempt, because `C` is in `cls`, `C'` is small (`|C'| < |C|`),
    and the negation is in `drop B trail`.
- So the shifted-in literal never creates a non-exempt violation. Every
  other clause, the trail and the levels are unchanged (`wl_invB_replace`).
- **Caller hypothesis:** `small L cs r` (the caller tests
  `candidate->literals.size < subsumption_lim`, line 439).
- `bfree` is kept because `C' ⊆ C`.

**Size-2 branch (lines 267-269):** `ms_simp_remove_clause`, then strengthen
the freed slot.

- Removal maps `swfB` to `swfB` with `insert r R`: `swf_m7` comes from
  `remove_swf` via the trick, and `W7B` from `wl_invB_sub` (the view loses
  `r`; other clauses are unchanged).
- **BLOCKED by SR4 (§5):** strengthening the freed slot breaks `arena_wf'`.

**Unit case (lines 279-287).** This needs `C'` of length 1, so it only arises
in the size-2 branch.

- Enqueue at root: `enq_swf` via the trick, plus `wl_invB_enq` (the trail
  grows at the end; `qh` and old levels are unchanged).
- Propagate: see (c).
- `*out = false` arises in two ways:
  - enqueue of a false literal;
  - a propagation conflict.
- In both, `ok` is still true and `linv` no longer holds: `vcur` lost `C`
  but did not gain `[u]`. The spec's post for this case is therefore
  `¬ satisfiable F` plus the memory invariants. The caller sets
  `base->ok = false` at lines 789, 794 and 809 (`simp_eliminate_candidate`,
  `simp_eliminate_round`). After `ok := False`, `simp_wf` holds again,
  because `simp_inv` needs only `¬ satisfiable F` when `ok` is false and `W7B`
  is vacuous.

**Logical steps** (from Simp_Steps):

- Long branch: `linv_strengthen`. Its hypothesis is a current `D` with
  `l ∈ D` and `D - {l} ⊆ C`; the caller knows `D` (the `clause` at line 409).
  For the dummy unit, `D = [trail!B]`, a root unit of `vcur`.
- Occurrences: `occ_strengthen` with `simp_occ_remove'_wf`.
- Unit: `linv_unit_strengthen`, or `linv_strengthen` followed by `linv_root_unit`.

### (b) What runs under `swfB` inside `ms_simp_backward_subsumption_verbose`

**Loop invariant:**

```
simp_wf_occB L B ... ∧ bfree L B R ∧ B ≤ s_bwd_assigns ≤ |trail|
∧ (B < s_bwd_assigns ⟶ B + 1 = s_bwd_assigns ∧ processing the dummy for trail!B)
```

The ghost `B` exists because line 402 increments `bwdsub_assigns` before the
dummy for `trail[assigned]` is processed (the pass is lines 433-456).

- **Between iterations** (loop head): `B = s_bwd_assigns`.
- **While the dummy for `x = trail!B` is processed:**
  - `B = s_bwd_assigns - 1`;
  - strengthen and remove run with this ghost `B`.
- **Steps:**
  - strengthen: (a);
  - `ms_simp_remove_clause`: `swfB` via `remove_swf` plus `wl_invB_sub`;
  - queue ops and `clean_occ`: simp-only footprint, base unchanged;
  - `calc_abstraction` on the dummy and writes of its literal: the dummy is
    in `X`, not watched and not in `db_refs`, so `W7B` is untouched.
- **End of the dummy pass** (`j = list->size`, or `break` at line 434, which
  is impossible since the dummy's mark stays 0):
  - every live original clause of size < `L` containing `¬x` was in
    `occs[var x]` (`occ_inv` after `clean_occ` at line 430);
  - each was strengthened by `¬x` (`subsumes([x], C) = x`, line 450) or
    removed (`C ∋ x`, line 445);
  - so no small live original clause contains `¬x`;
  - `wl_invB_dummy` and `bfree_dummy` then give `swfB L (B+1)` and `bfree L (B+1)`.
  - Watches with negation `x` in large clauses were never exempt.
  - Learnt clauses: `lrn = []` in Phase 1 (`lent_nil`), and they are never
    exempt.
- **Exit:**
  - Normal: queue empty and `B = s_bwd_assigns = |trail|`.
  - `*out = false` returned at line 451: handled as in (a).

### (c) Propagation in the unit case under exemptions

**Not reusable:** `ms_solver_propagate'_swf` needs `W7` on the actual state.
`spg_post` together with `cframe`/`tframe` cannot rebuild `W7B` either: the
watch order of every visited clause may change, and only the loop invariant
knows which watches were fixed. A post-hoc frame argument is therefore
**infeasible**.

**Feasible route: a parametrised copy, `core/SPropagateE.thy`, of
`core/SPropagate.thy` lines 1-3970.**

- Wrap the whole copy in `context fixes ex :: "32 word ⇒ lit ⇒ bool" begin ... end`.
- Replace `wl_inv` and `wl_invP` by `wl_invE`/`wl_invPE`, each with an extra
  hypothesis `¬ ex r (clits cs r ! k)`.
- Because `ex` is a context parameter, `POv`/`PIv`/`CMv`/`SPO`/`SPI`/`SCM`
  keep their text, and so do all heap proofs (lines 2464-3970).
- Only these need edits:
  - the about 15 pure lemmas that unfold `wl_inv`/`wl_invP` (lines 402-1070,
    2320-2340, 3693-3731);
  - E-copies of 7 BCP_Steps lemmas: `wl_invP_Nil`, `_frame`, `_drop`,
    `enq_wl_invP`, `wl_inv_cong`, `attach_wl_inv`, `pctr_wl_inv`.
- Every use of the old invariant concerns the same clause and literal as the
  goal, so the extra hypothesis is simply carried along.
- The exemption needs no property. The step lemmas only use the invariant
  for the watcher being visited. An exempt watch has its negation behind
  `qh₀` and is never visited, since propagate starts at `qh₀`.
- **Instantiation:**
  `ex r ℓ ≡ r ∈ set (cls cs₀) ∧ small L cs₀ r ∧ lit_neg ℓ ∈ set (drop B (take qh₀ (trail cs₀)))`.
  - Pre: `wl_invB L B qh₀ ⟹ wl_invE ex qh₀`, because the trail is distinct
    (`W1`).
  - Post: `wl_invE ex qh' ⟹ wl_invB L B qh'`. `cframe` keeps literal
    multisets (so `small` is unchanged), and `cls` is unchanged; `tframe`
    makes the old trail a prefix.
- **Cost:** SPropagate took 688 s and 5730 commands in session `MS`. Peak ML
  heap with the current load is already 23.7 GiB, so loading the copy needs
  other nodes unloaded first. It only matters once SR4 is fixed, because the
  unit case lives in the size-2 branch.

### (d) Exit

`|trail| ≤ B` gives `drop B trail = []`, so `wl_invB L B Q = wl_inv Q` and
`swfB L B = swf` (`swfB_exit`). Conversely `swf ⟹ swfB L B` for every `B`
(`swf_swfB`), so callers outside bwdsub keep plain `swf`.

`bfree L B R` must become part of the simp invariant outside bwdsub, with
`B = s_bwd_assigns`:

- `simp_init`: `B = 0`.
- `add_clause`: the base add_clause drops root-false literals at level 0.
- `remove` and `strengthen`: preserve it.
- Propagation: appends to the trail, and `B ≤ |trail|`.
- GC: renaming.
- `eliminate_var`: removes clauses and adds resolvents through add_clause.

## 3. Interrupt path (SR3, plus SR3b)

**C facts:**

- `ms_solver_interrupted` (`minisat_search.c:20-25`) returns true if
  `asynch_interrupt` is set (sticky, as in the source). Otherwise it returns
  the current value of `interrupt_hook` (C-port addition, **not sticky**).
- bwdsub on interrupt (lines 393-397): clears the queue, sets
  `bwdsub_assigns = |trail|`, then `break`s. Pending dummy passes for
  `trail[B..)` are skipped, so exempt watches remain and `bfree L |trail|`
  is false.
- After the interrupt:
  - `simp_eliminate_round` line 811 re-queries the interrupt. If it now
    returns false, elimination continues (more strengthening and
    add_clause).
  - `ms_simp_eliminate` cleanup (lines 844-882): GC (turn_off) or
    `cleanup_clauses` plus `check_garbage`.
  - `*out = ok` = true.
  - `ms_simp_solve` line 909: the core `ms_solver_solve` runs with W7 broken.

**SR3b (latent soundness hole, also in the source after `clearInterrupt` and
re-solve):**

- Example: `[a,b,¬x,¬y,c]` strengthened by `a`, then by `b`, gives
  `[¬x,¬y,c]` watched by `¬x`, `¬y`, both false at root and behind `qh`.
- `c` is never implied.
- If search decides `¬c`, it reports SAT with a model that falsifies a
  current clause entailed by `F`, so the answer is unsound.
- **Source:** with a sticky interrupt, `solve_` does one propagate, which is
  a no-op because `qh = |trail|`, and returns `l_Undef`. The hole needs a
  resolve after `clearInterrupt` with simplification still on.
- **C port:** the non-sticky hook reaches it within one call.

**Proposed minimal C change** (not made; for the lead). Lines 393-397
become:

```c
        if (ms_solver_interrupted(base)) {
            if (!ms_queue_clear(&solver->subsumption, false)) return solver_fail(base);
            /* SR3: keep the interrupt (as the source's asynch_interrupt), keep the
             * skipped dummy-unit passes pending, and re-arm propagation of the
             * root literals whose passes were skipped, so that every watch is
             * valid again. */
            base->asynch_interrupt = true;
            if (base->qhead > (size_t)solver->bwdsub_assigns) base->qhead = (size_t)solver->bwdsub_assigns;
            break;
        }
```

The line `solver->bwdsub_assigns = (int)base->trail.size;` and the
`trail.size > INT_MAX` test go away; `bwdsub_assigns` is not changed.

| Change | Restores | Visible behaviour |
|---|---|---|
| sticky flag | termination of the `ms_simp_eliminate` loop (the condition at line 838 stays true while dummies are pending; line 811 then returns `CLEANUP` deterministically) | Same as the source's `asynch_interrupt`. The CLI hook (`minisat_cli.c:116`) is already sticky. API hook users must call `ms_solver_clear_interrupt`, as source users do. |
| `qhead := min(qhead, B)` | `swf` exactly: `wl_invB L B qh = wl_inv (min B qh)` under a distinct trail. GC, `cleanup` and the core solve then run under the existing `swf`/`solver_wf` specs, with no new proofs. | The next propagate re-visits `trail[B..)`. It may find a root conflict the source misses (UNSAT instead of INDET; both sound), and the propagation count differs. Only after an interrupt. |
| keep `bwdsub_assigns` | `bfree L B` for later bwdsub calls | After `clear_interrupt` and re-solve with simplification still on, the pending dummy passes run (the source skips them, leaving SR3b open). |

Proof obligation at the interrupt break with this change:

```
swfB L B ∧ bfree L B
  ⟹ swf (state with qh := min qh B) ∧ bfree L B
```

(Lemma `swfB_rewind` to be added; `W3` holds because `tlast = 0` at root.)

**Cheaper-in-C alternatives and their cost:**

- Return UNKNOWN from `ms_simp_solve` when interrupted:
  - needs a flag;
  - still runs GC/cleanup under `swfB`, which needs `swfB` versions of the
    SGC specs;
  - skips the source's search header output.
- Sticky flag only:
  - needs a spec of `ms_solver_solve` under `swfB` with a sticky interrupt
    (first propagate through SPropagateE, then the budget check);
  - needs `swfB` versions of the SGC specs.

Both cost more proof than the proposed change.

## 4. Status of the implementation (`core/Simp_Strengthen.thy`)

**Checked** (commits 308c9de, 7cfd9c8, 483d8a2, 1f62dbe, 0c10cbc; session `MS`,
1714 commands, no errors; the theory now imports `Simp_Clause`):

- Definitions: `small`, `wl_invB`, `W7B`, `swfB`, `bfree`.
- The `ok := False` device:
  - `okF_sel`, `okF_W`;
  - `swf_m7_okF`;
  - `remove_eff_okF`, `enq_okF`.
- Entry and exit: `swf_swfB`, `swfB_exit`, `swfB_W7`.
- Frame lemmas:
  - `wl_invB_mono`, `wl_invB_sub`;
  - `wl_invB_replace` (2(a), the strengthened clause);
  - `wl_invB_trail_ext`.
- Dummy step (2(b)): `wl_invB_dummy`, `bfree_dummy`, `bfree_mono`.
- Steps: `swfB_remove`, `swfB_enq`.
- Interrupt path (§3): `swfB_rewind`.
- **Long branch, pure (item 2, done):**
  - effects `sr5_eff` (A12 reason clear: `rsn[var l] := undef` if
    `C!0 = l ∧ locked`), `str_eff` (the `aupd … str_cl` of
    `ms_clause_strengthen'_arena_w2`), `strl_eff cs r l =
    attach_eff (str_eff (detach_strict_eff (sr5_eff cs r l) r) r l) r`;
  - `wremove_map`, `count_remove1`, `wl_rm_nth`; `str_cl_eff` (clauses,
    `arefs`, `alive` after `str_eff`); `W4_sr5_str` (W4 after the SR5 clear
    and the strengthening, needs `tlim = []`); `SW5_str`;
  - `swfB_strengthen_long`: from `swfB L B H R X Z cs`, `r ∈ cls`, `r ∉ R`,
    `3 ≤ |C|` (C: size ≠ 2), `tlim cs = []` (C checks `trail_lim.size`),
    `small L cs r`, `bfree L B R cs`: `attach_spre` of the middle state,
    `swfB L B H R X Z (strl_eff cs r l)` and `bfree L B R (strl_eff cs r l)`.
    (`l ∈ C` is not needed for these; it is needed for the logical part.)
- **Size-2 branch, pure and removal heap spec (item 4, done):**
  - `swfBD`, `swfB_okF`, `ms_solver_remove_clause'_swfB`;
  - `srm_tailB`, `ms_simp_remove_clause'_specB`, `ms_simp_remove_clause'_spec_kB`
    (mechanical copies of the Simp_Clause proofs; `swfB L B H (insert r R)`
    after the removal);
  - `swfB_str_freed`: strengthening the freed slot (`r ∈ R`) keeps
    `swfB L B H R X Z` and `bfree`; hypothesis `∀x∈C. 0 ≤ x` (the freed
    slot keeps its original, valid literals: discharge from `SW5_clause`
    before the removal and `remove_eff` not touching `c_lits`).

**Remaining, in order:**

1. ~~Lead decisions~~ (made, §7; C changes A11–A14 in).
2. ~~`swfB_strengthen_long`~~ (done, above).
3. **Heap spec of the long branch — BLOCKER: the clause pointer.**
   - `clause` is computed once (before the queue insert) and then used after
     `ms_solver_detach_clause` (by `ms_clause_strengthen`) and after
     `ms_solver_attach_clause` (the `lsize = 1` test, and the literal read in
     the unit case). Its value `cpt s (sar p) A r` depends only on
     `slots_C (heap_MsArena_C s (sar p))` (`aslots`, `cpt_heap_eq`).
   - The published specs `ms_solver_detach_clause'_spec_w2`,
     `ms_solver_attach_clause'_spec_w2`, `ms_solver_locked'_spec_w2` and
     `ms_simp_remove_clause'_spec(_kB)` only give `sstep … {}` and
     `solver_rep`; `sstep` allows writes inside `sfp`, which contains
     `ptr_span (sar p)`. So the pointer's stability is **not derivable** from
     them.
   - Fix (proof side, no C change): variants of the detach/attach/locked w2
     specs with the extra conjunct
     `heap_MsArena_C t (sar p) = heap_MsArena_C s (sar p)`. The internal
     proofs already track it (BCP2.thy:637/713 and Arena_Wf2.thy:1083/1159
     `ar4`/`ar5` for attach; `wfr` in `clause_watches'`/`watch_remove'` for
     detach); the conjunct is frame-stable under the `two_cells_wrap` /
     `w64_stack_wrapY` wrappers because `ptr_span (sar p) ⊆ sfp`. Simplest
     route: re-run those proofs with `R := λres t. att_post … ∧
     heap_MsArena_C t (sar p) = c` (resp. `det_post`, `lk_post`).
   - The other steps are fine: the SR5 reason write is a `heap_w32` update
     (`cpt_w32`); the queue insert frames a set disjoint from `sfp`
     (`simp_queue_insert`, Simp_Gather); `simp_occ_remove'`, the `n_occ` write
     and `ms_simp_update_elim_heap'` are `sostep`s (frame `sofp`, disjoint
     from `sfp`).
   - For the size-2 branch, `ms_arena_free` writes the `wasted` field of the
     arena struct, so there the needed fact is `slots_C` unchanged (or
     `cpt` unchanged), from a variant of `ms_solver_remove_clause'_spec_x`.
   - Also needed: `simp_occ_remove'_sk` and `ms_simp_strengthen_clause'_sk`
     (standard `sk` proofs, as in Simp_Clause/Simp_Gather).
   - Proof structure (as Simp_Gather's `qbody`): name the blocks of the
     AutoCorres2 body by definitions (SR5 block, long tail, size-2 block,
     unit block), prove `ms_simp_strengthen_clause'_def` equal to the frame
     by `unfolding … by (rule refl)`, then one spec per block.
   - Steps of the long tail at the simp level: the SR5 block
     (`heap_w8.assume_with_fresh_stack_ptr`, `ms_solver_locked'_spec_w2`
     with `swf_lk_ok`/`swf_lk_val` through `swfB_okF`, then
     `solver_rep_cvec_set` on `CReasons` as in BCP3 `rm_tail_spec`), detach
     (`swf_cwt_ok`/`swf_dstrict_ok` through `swfB_okF`), strengthen
     (`ms_clause_strengthen'_arena_w2`; needs `c_xtra` of the clause: from
     `a_xfield` under `s_use_simp`, and `¬ c_learnt`, and `l ∈ C` so the
     result is not the "no change" branch; `calc_ok` holds since literals are
     `≥ 0`), attach (`ms_solver_attach_clause'_swf` with the `attach_spre` of
     `swfB_strengthen_long`), each lifted by `simp_rep_sstep`; then
     `simp_occ_remove'_wf`, `simp_rep_nocc_write_so`,
     `ms_simp_update_elim_heap'_spec_k`.
   - Logical part (not started): `linv_strengthen` and `occ_strengthen`
     (premise: the caller's current `D` with `l ∈ D`, `D − {l} ⊆ C`).
   - **Progress in `core/Simp_Strengthen2.thy`** (imports SPropagateE and
     Simp_Gather; commits b767325, 01ee3b4, af49b8b, 97bdbb9, aaef849,
     ca2ea0e and later; 1832 commands, no errors):
     - long branch arena frames: `ms_solver_locked'_ar`, `clause_watches'_ar`,
       `detach_strict_ar` (partial, `runs_to_vcg`), `ms_solver_attach_clause'_spec_ar`
       (copy of the w2 attach spec with the arena equation on success);
       `simp_occ_remove'_sk`, `ms_simp_strengthen_clause'_sk`.
     - **akeep** (`sskeep` + slot pointer `bak q s = aslots s (sar (bp q))`):
       scaffolding as SInput's hkeep (`ak_anchor`, `*_L_aka`, `ak_upd`,
       `ak_arena_map`/`ak_solver_map` and the cheap `ak_arena_upd`/`ak_solver_upd`,
       `ak_acq`/`ak_rel`, method `ak` with side conditions solved before the
       recursion, `akv`). `_ak` lemmas: vec reserve/push/grow_to, cref vec
       init/reserve/clear, watcher vec reserve/push, clause_watches', watch_remove',
       detach (via BCP3's mark/lazy/strict/ctr blocks), value, locked,
       arena_free, ms_solver_remove_clause', heap ops, update_elim_heap,
       smudge, **ms_simp_remove_clause'**, clean_watch(es), queue insert,
       calc_abstraction, clause_strengthen, simp_occ_remove', (unchecked_)enqueue.
       **Open:** `ms_solver_attach_clause'_ak` and `ms_solver_propagate'_ak`:
       `runs_to_vcg` alone takes > 150 s on these bodies (needs a block
       decomposition as for detach). Without them `ms_simp_strengthen_clause'_ak`
       is not available; on the long branch use the `_ar` lemmas instead
       (only the success outcome matters for `pk`).
     - **occurrence pointers** `opk q s t` (occurrence vector struct and the
       `refs` data pointers for i < osize unchanged), `spk = opk ∧ bak`:
       `opk_lframe`, `bak_lframe`, `comp_spk` (fresh-block step of a non-occ
       component), `sstep_opk` (base step), `sostep_bak` (simp-only step);
       success-path lemmas `ms_heap_update'_spk`, `ms_simp_update_elim_heap'_spk`,
       `dirty_write_spk`, `smudge_push_spk`, `ms_simp_smudge'_spk`,
       `simp_occ_remove'_spk`, `opk_w32`.
     - **removal, general** (assumes only `swf_m7`, so `swf` and `swfB`
       callers can use it): `ms_simp_remove_clause'_opk` (copy of
       `ms_simp_remove_clause'_spec` with `opk` in the loop invariant; `tyk`
       = typing of foreign typed non-stack cells kept, in every outcome),
       `ms_simp_remove_clause'_spk` (partial: `tyk` always, `spk` on success).
   - **`core/Simp_Strengthen3.thy`** (bridge, imports Simp_Strengthen2 and
     Simp_Subsume): `spk_pk`, **`rm_pk_hyp_holds`** (Simp_Subsume's
     `rm_pk_hyp` is discharged).
   - **Done since d914932** (commits 0c57c0c, 12e80a2, 7ba07b7 and the
     sc_lcore commit; Simp_Strengthen2 2015 commands, Simp_Strengthen3 50,
     no errors):
     - `ms_solver_propagate'_ak` (akeep through propagation, by the blocks
       of Propagate.thy: `pg_kloop/ctail/after/body/iter/obody/fin_ak`,
       each `runs_to_vcg` < 30 s). Only attach still has no `_ak`; use
       `ms_solver_attach_clause'_spec_ar` (arena struct equal on success).
     - block definitions `sc_sr5`, `sc_two`, `sc_long`, `sc_prop`,
       `sc_unit`; `sc_fold` = `ms_simp_strengthen_clause'_def` folded (all
       five blocks appear). Block results are typed `int` (an untyped
       `return 1` gives the constant a hidden `'a itself` argument).
       `sc_long_eq`: `sc_long q r lt c b = do { ret ← sc_lcore b r lt c;
       sc_ltail q r lt b ret }` (base prefix SR5/detach/strengthen/attach,
       then the simplifier tail).
     - `sc_sr5_spec` (solver level, `sr5_post`), `sc_sr5_ar` (arena
       struct kept), `cwt_ok_sr5`, `dstrict_ok_sr5`, `cwt_ok_okF`,
       `attach_spre_cwt`, `lc_post` (the planned post of `sc_lcore`).
     - `tyk` now also says that outside cells stay outside `sfp t (bp q)`;
       `rm_fp_hyp_holds` (Simp_Subsume `rm_fp_hyp`) in Simp_Strengthen3.
   - **Interface issue (for the lead / Simp_Subsume owner):** `str_hyp`
     demands `nstep q (ptr_span outp) s t` also in the `Result 0 ∧ Dead`
     outcome. On the size-2 path the failure comes from
     `ms_simp_remove_clause'`, whose specs (`_spec`, `_specB`, `_spec_kB`)
     carry no step fact in the Dead outcome; only `tyk` (typing and
     footprint of outside cells, `ms_simp_remove_clause'_opk`) is
     available. The loop uses the failure only through `dfr`
     (`dfr_of_nstep`). Proposed: in `str_hyp`, move `nstep` into the
     `Result 1` branch and state the failure as `res = Result 0 ∧ dfr q s t`
     (outp typing kept, as now, follows from `tyk`). Otherwise the removal
     spec must be redone with a step fact in every failure outcome.
   - **Interface decided (Simp_Subsume db222ca):** `str_hyp` failure is
     `Result 0 ∧ dfr q s t` plus typing of typed non-stack cells outside
     `ssfp` (as `tyk`); `nstep` only in the `Result 1` branches; `strk`
     keeps `map s_ref (a_slots …)`. Target these definitions in the bridge.
   - **`core/Simp_Strengthen4.thy`** (imports Simp_Strengthen2 only; 742
     commands, no errors; commits 714d0c1, 80c9d4c, 2e7a319, 31f6efa, 0b13748):
     - `ms_clause_strengthen'_solver`: in-place strengthening at the solver
       level (`str_eff`, `sstep`, arena struct kept: the clause footprint
       avoids `ptr_span (sar p)` and `ptr_span p`, `solver_arena_inner`).
     - `sc_lrest` (detach/strengthen/attach), `sc_lcore_eq`,
       `sc_lrest_spec`, **`sc_lcore_spec`** (`sstep ∧ lc_post`; the word test
       `C!0 = l` comes from `clause_cells_w`, no new word lemma needed).
     - `sc_lcore_sk`, `hooks_strl`, **`sc_lcore_simp`** (simp level:
       `simp_rep (ss⦇sb := strl_eff …⦈)`, `simp_step`, `spk` on `Result 0`;
       `sstep` and `Dead`/rep otherwise).
     - **`sc_ltail_ok`** (simp_occ_remove', n_occ decrement,
       update_elim_heap: `simp_rep` of `(occ_remove_eff ss (lit_var l) x)⦇s_nocc
       := …[nat l := … - 1], s_eheap := HS, s_eix := IX⦈`, `simp_step`, `spk`;
       failures `simp_step ∧ Dead`).
     - `failed_strl`, `nv_strl`, **`sc_long_simp`** (whole long branch at the
       simp level; failure `Exn 0 ∧ tyk ∧ Dead`).
     - `tyk_sstep`, `sref_remove`, `hooks_str`, **`sc_two_simp`** (size-2
       branch: removal via `ms_simp_remove_clause'_spec_kB` + `_spk`, then
       `ms_clause_strengthen'_solver` on the freed slot, pointer via `spk`
       and `aidx_cong`; success: `rml`, `simp_rep (ss1⦇sb := str_eff
       (remove_eff …) …⦈)`, `swfB … (insert x R) … (remove_eff …)`).
   - **Next steps, in order (after Simp_Strengthen4):**
     a. `sc_unit`/`sc_prop` at the simp level: `ms_solver_enqueue'` under
        `swfB` (the `ok := False` device + `swfB_enq`), `ms_solver_propagate'_swfB`
        fused with `_ak`/`sskeep`; the `heap_w8` write of `out` (outside
        `ssfp`: `nstep q (ptr_span outp)`).
     b. top-level assembly of `ms_simp_strengthen_clause'` (`sc_fold`): the
        prefix guards (failed, trail_lim, use_simp, `ms_arena_get`, size,
        literal range), `ms_queue_insert'` (Simp_Gather `simp_queue_insert`),
        branch on size 2 (`sc_two_simp`) / ≥ 3 (`sc_long_simp`, needs
        `small`, `bfree`, `tlim = []` from `simp_wfB`), `*out := 1`, the
        size-1 test (after the long branch the size is ≥ 2 by `strl_eff`).
     c. logical part: `swfB_strengthen_long(2,3)`, `swfB_str_freed`,
        `linv_strengthen`/`linv_unit_strengthen`, `occ_strengthen` +
        `occ_remove_eff_occ_ok`, the n_occ/eheap/simp_lens bookkeeping,
        `strk` (slot order: `sref_remove`, `map_s_ref_aupd`), `slits`.
     d. `str_hyp` bridge in Simp_Strengthen3 (reload Simp_Subsume first; it
        was unloaded from MS) — or move the bridge on top of
        Simp_Strengthen4.
   - **Progress on a–d (2026-11-26, after b1b17c8):**
     - **c (logical part) done:** `core/Simp_StrLogic.thy` (imports SPropagateE and
       Simp_Subsume; 1352 commands, no errors; no heap reasoning):
       `spg_fr_curE`/`spg_linvE` (copies of SMaintain2's `spg_fr_cur`/`spg_linv`
       for `SPropagateE.spg_post`; AINV of the start state as hypothesis, from
       `AINV_scur` on the `qh := 0` copy), selectors of `sr5_eff`/`str_eff`/`strl_eff`,
       `simp_wfB_facts`/`simp_wfB_intro`, **`str_long_logic`** (long branch: from
       `simp_wfB`, queue insert, `strl_eff`, `occ_remove_eff`, the n_occ decrement
       and any heap/`eix` to `simp_wfB ∧ ok ∧ strk`), `sref_eq_wf` (arena refs are
       strictly increasing under `arena_wf'`, so `map s_ref` is determined by
       `arefs`: this gives `strk`'s slot order after propagation, which
       `spg_post` does not record), `rml_fst`, `str_two_parts` (simplifier parts
       after removal for any later base), **`str_unit_c1`** (state after removal
       and freed-slot strengthening: `clits = [u]`, `swfB … (insert x R)`,
       `bfree`), **`str_unit_false`** (`u` false at root: `¬ satisfiable F` and
       `simp_wf_full … (okF …)`), **`str_unit_c2`** (enqueue or already true:
       `swfB`, `bfree`, `enq_pre`), **`str_unit_prop`** (after root propagation:
       fixpoint → `simp_wfB (insert x R) ∧ ok ∧ strk`; conflict → `¬ satisfiable F`
       and `simp_wf_full … (okF …)`).
     - **a (unit case) done at the solver level:** `core/Simp_Strengthen5.thy`
       (imports Simp_Strengthen4 and Simp_StrLogic; 480 commands, no errors):
       `ms_solver_enqueue'_spec_w2` (enqueue under `arena_wf'`),
       `ms_solver_propagate'_swfE_ty`/`_swfB_ty` (conflict-cell typing kept),
       `sc_pbody`/`sc_prop_fold`, `sc_ppost`, **`sc_prop_spec`**, **`sc_unit_spec`**
       (from `swfB`, `ok`, `tlim = []`, the clause rep with `c_lits = [u]`:
       `Exn 1` with `u` false and out = 0, or `sc_ppost` for
       `c2 = (if u ∈ trail then cs else enq cs u undef)`).
     - **GAP in `str_hyp` (for the Simp_Subsume owner):** the unit case needs
       `B ≤ length (trail (sb ss))`. `bfree L B R` reads `take B trail`; when
       `B > |trail|` the enqueued unit (and every propagated literal) lands in
       `take B trail`, and a small live clause containing its negation breaks
       `bfree`. The loop has `B ≤ s_bwd_assigns ≤ |trail|` (2(b)); add the
       hypothesis to `str_hyp` (and pass it in `bs_str_spec`). `str_unit_c2` and
       `str_unit_prop` take it as `Bt`. The long branch does not need it.
     - **b and d done:** `core/Simp_Strengthen6.thy` (imports Simp_Strengthen5 and
       Simp_Strengthen3; 823 commands, no errors; Simp_Strengthen5 now 483 commands:
       `sc_pbody_spec`/`sc_prop_spec`/`sc_unit_spec` also keep `IS_VALID(8 word)` of `out`):
       - out cell: `ptr_valid_stack_free_disj_gen` (a valid pointer of any type other
         than `stack_byte` avoids `stack_free`: the root of a stack-free byte is a
         `stack_byte` footprint, which has no addressable field), `w8_ssloc`
         (`IS_VALID(8 word)` + disjoint from `ssfp` ⟹ `ssloc`);
       - `nstep_smstep`, `nstep_tyk`, `tyk_simp_step_trans`, `tyk_out`, `spk_w8`;
       - unit case at the simp level: `sc_unit_sk`, `sc_unit_ak`, `sc_upost`,
         **`sc_unit_simp`** (`nstep`, `spk`, validity and typing of `out`; `Exn 1` with
         the unit false, `Exn 0 ∧ Dead`, or the propagation outcome);
       - blocks `sc_tail` (`*out := 1`, `lsize = 1` test, `sc_unit`, `throw 1`) and
         `sc_body` (`finally` around the size-2/long branch and `sc_tail`), `sc_fold2`;
         `sb_post`, **`sc_body_spec`**;
       - **`ms_simp_strengthen_clause'_specB`**: from `simp_wfB`, `s_use_simp`, `ok`,
         `slive`, `small`, `lit_of lt = lit_neg y ∈ clits`, a valid out cell outside
         `ssfp`: `Result 0 ∧ tyk ∧ Dead` (every `solver_fail'` of the prefix, the queue
         insert and the branches), or `Result 1 ∧ nstep ∧ IS_VALID out ∧ spk ∧ sb_post`
         on the state after the queue insert;
       - **`str_hyp_holds`** (the bridge, with the `B ≤ length (trail (sb ss))`
         hypothesis of Simp_Subsume's `str_hyp`): long branch by `str_long_logic`,
         unit false by `str_unit_false`, unit propagation by `str_unit_prop`, failure
         `dfr` + typing from `tyk`, `pk` from `spk_pk`.
       - Remaining for the strengthening interface: none. Simp_Subsume's loop can now
         discharge `str_hyp`, `rm_pk_hyp`, `rm_fp_hyp` (Simp_Strengthen3/6).
   - **Earlier next steps (1-2 done in Simp_Strengthen4):**
     1. `sc_lcore_spec` (statement drafted as `lc_post`: from `swfB`,
        `r ∈ cls`, `r ∉ R`, `3 ≤ |C|`, `tlim = []`, `small`, `bfree`,
        `0 ≤ l`, `var l < nv`, clause = `cpt s (sar p) (ar cs) r`): guard on
        cell 0 (`clause_cells`), the word test `C!0 = l` (word_of_int
        injective in range; a first `metis` attempt hit Interrupt_Breakdown
        under memory pressure), `sc_sr5_spec` + `sc_sr5_ar`, detach
        (`ms_solver_detach_clause'_spec_w2` + `detach_strict_ar`, `cwt_ok`/
        `dstrict_ok` via `swfB_okF`, `swf_cwt_ok`, `swf_dstrict_ok`,
        `*_sr5`, `*_okF`), strengthen (`ms_clause_strengthen'_arena_w2`
        with `cpt_heap_eq`; to `solver_rep` by `solver_rep_upd_arena` as in
        `solver_rep_clause_mark_write_w2`; the arena-struct frame of
        `ms_clause_strengthen'` still needs a partial lemma — plain
        `runs_to_vcg` leaves the inner loops, use `ms_clause_strengthen'_ak`
        at the simp level or a `whileLoop` invariant), attach
        (`ms_solver_attach_clause'_spec_ar`, `cwt_ok` by `attach_spre_cwt`
        and `swfB_strengthen_long(1)`).
     2. simp-level lifting of `sc_lcore` (`simp_rep_sstep`, ssded from the
        `_sk` facts, `sstep_opk`), then `sc_ltail` (`simp_occ_remove'_wf`
        + `simp_occ_remove'_spk`, `simp_rep_nocc_write_so` + `spk_w32`,
        `ms_simp_update_elim_heap'_spec_k` + `_spk`).
     3. remaining heap specs of the blocks under `swfB` (long: `swfB_strengthen_long`;
        size-2: `ms_simp_remove_clause'_specB` + `swfB_str_freed`; unit:
        `swfB_enq` with the `ok := False` trick and `ms_solver_propagate'_swfB`).
     4. logical part (`linv_strengthen`/`linv_unit_strengthen`/`occ_strengthen`
        with `occ_remove_eff_occ_ok`), assembly, then `str_hyp` (current
        definition, 3cfe766: assumes `ok (sb ss)`, returns `ok (sb ss')`,
        out-cell typing kept in every outcome) in Simp_Strengthen3.
   - **Review of Simp_Subsume `str_hyp` (0bab7e5):** the shape matches this
     design. One hypothesis is missing: `ok (sb ss)`. The unit case calls
     propagate, and `ms_solver_propagate'_swfB` needs `ok`. The
     backward-subsumption loop must keep `ok` (it returns at the first
     `*out = false`). Everything else looks provable:
     - `strk`: queue append (`simp_queue_insert`), `slits` decreases,
       `mset`/`c_mark` are kept by propagation (`spg_post_frame`), and occ
       `remove1` on `lit_var`;
     - `R ⊆ R'` (`insert r R` in the size-2 branch);
     - the out = 0 branch through `okF`.
4. ~~Size-2 branch~~ (pure part and removal spec done, above; heap assembly
   waits for item 3's pointer lemma).
5. ~~SPropagateE (2(c))~~ **done** (`core/SPropagateE.thy`, 3621 commands,
   55 s in session `MS`): `ms_solver_propagate'_swfE` (from `swf_m7` and
   `wl_invE ex (qh cs) (SD R cs)`, any exemption `ex`) and
   `ms_solver_propagate'_swfB` (from `swfB L B` and `ok`: on a fixpoint
   `swfB L B` again with `qh = |trail|`, on a conflict `swf_m7`; the full
   `spg_post (exB L B R cs) H R X Z cs cs' cr` is returned for
   `spg_post_frame`/`spg_post_tframe`). Remaining: the unit case and the full
   `ms_simp_strengthen_clause'_spec`. A `_ty` variant (typing of the
   conflict cell, as `ms_solver_propagate'_swf_ty0`) is not copied yet.
   **Placement:** SPropagateE imports Simp_Strengthen, so the unit case and
   the full `ms_simp_strengthen_clause'` spec must go in a new theory (e.g.
   `core/Simp_Strengthen2.thy` importing SPropagateE). Unit case steps:
   enqueue at root (`swfB_enq`, heap spec of `ms_solver_enqueue'` under
   `swfB` through the `ok := False` device), then `ms_solver_propagate'_swfB`
   (needs `ok`; the `ok = false` path of the enqueue returns before it).

## 6. SR5 (new): strengthening the first literal of a reason clause breaks W4

**The problem:**

- `W4` (on `SD R cs`) requires, for every trail entry `trail!i` with reason
  `r`:
  - `clits r ! 0 = trail!i`;
  - the other literals are false earlier on the trail.
- In the long branch (lines 271-273), `remove1` of `C[0]` turns a reason
  `C = [p, ...]` (`p` true at root) into `C' = [C[1], ...]`, so `W4` fails
  for `p`.
- Removing a later literal is harmless: `C[0]` is kept and the tail shrinks.

**Reachable:** it needs `D ∋ ¬p` with `D - {¬p} ⊆ C - {p}`.

- `D - {¬p}` is all false at root, because `C` is the reason of `p`, and
  `¬p` is false. So `D` is all false at root.
- `D`'s falsification goes unnoticed only when both of its watches are
  exempt (SR3).
- Example: `[a,¬p,¬q]` strengthened by `a` to `[¬p,¬q]`. Then `D = [¬p,¬q]`
  strengthens `C = [p,¬q,¬s]` (the reason of `p`) by `p`.
- The root is already inconsistent, and the later dummy-unit passes set
  `ok := false`. But W4 (unconditional in `swf`) is broken from this point.
- The source behaves the same.

**Proposed C change** (behaviour-preserving):

In `ms_simp_strengthen_clause`, long branch, before
`ms_solver_detach_clause(base, reference, true)` (line 271): if
`clause->literals.data[0] == literal.x` and the clause is locked
(`ms_solver_locked`), set the reason of that variable to `MS_CREF_UNDEF`,
exactly as `ms_solver_remove_clause` does for a locked clause.

**Why it is not observable:**

- The variable is at level 0. Level-0 reasons are read only in three
  places:
  - `locked`: the strengthened clause is not locked either way, because its
    new first literal is false;
  - the reason relocation of GC (undef instead of a stale reference);
  - `analyze`/`litRedundant`/`analyzeFinal`: these read reasons only of
    level > 0 variables.
- Proof side: W4 then holds, because its second conjunct applies only at
  level > 0.

Alternative without a C change: weaken W4 for level-0 reasons in `swf`
(committed theories; GC/search proofs depend on the current W4). Not
recommended.

## 5. SR4 (new, blocking): strengthening a freed slot breaks `arena_wf'`

**The problem:**

- In the size-2 branch, `ms_simp_remove_clause` frees `C` first.
  `ms_arena_free` (`minisat_arena.c:99-111`) adds the current
  `1 + 2 + has_extra` words to `wasted`.
- `ms_clause_strengthen` then shrinks the freed clause to 1 literal.
- `arena_wf'` (`theories/Simp_State.thy:46`) requires
  `a_wasted = Σ csize` over freed slots. That sum drops by 1 while `wasted`
  stays the same, so the equation fails and `SW5`/`swf` fail.
- The source behaves the same: `free` adds `c.size()`, and `shrink` leaves
  `wasted_` alone.
- A C-side fix would change `wasted`, and with it the GC timing and the
  verbosity-2 output. Reordering or avoiding the shrink would change the
  zombie relocation sizes (K2), which a differential check pins. So this is
  a proof-side relaxation.

**Proposed relaxation** (Simp_State, committed theory; lead decision):

```
Σ (csize ∘ s_cl) (filter s_freed slots) ≤ a_wasted A ≤ Σ s_aw (filter s_freed slots)
```

This replaces the equation in `arena_wf'`.

- **Preserved by:**
  - free: adds `csize ≤ s_aw`;
  - shrinking a freed or live clause;
  - reloc: the target is fresh, with `wasted = 0`.
- **The `ms_arena_free` overflow test** (`words > arena->words - wasted`)
  still never fires, since `words - wasted ≥ Σ s_aw (live) ≥ csize`.
- **`arena_wf_compact`** needs, besides `arena_compact`, the equation
  `a_wasted = Σ` (true after the final GC: no freed slots, `wasted = 0`).
- **Affected:** about 40 uses of `arena_wf'_def` (Arena_Wf2, SBCP,
  SPropagate, GC*, SInit, ...), and the heap rebuild.

## 7. Lead decisions (2026-11-26)

- **Interrupt path (SR3/SR3b): accepted** as proposed in §3. On interrupt in
  backward subsumption the C port sets `asynch_interrupt` (sticky, as the
  source), rewinds `qhead` to `bwdsub_assigns`, and keeps the skipped dummy
  passes pending. This is a deliberate deviation from the source, made to close
  the latent soundness hole SR3b; it is observable only after an interrupt.
  Record it in `verification/TRUST.md`/CATALOGUE as a port deviation with its
  justification and differential evidence.
- **SR5: accepted** (C change: before the strict detach in the long branch,
  clear the reason of the first literal's variable when the clause is locked).
- **SR4: proof-side relaxation accepted**: `Σ csize(freed) ≤ a_wasted ≤ Σ s_aw(freed)`
  in `arena_wf'`, with the equality re-established where `arena_compact` is
  needed. No C change (it would change GC statistics in verbose output).
- **add_tmp aliasing:** every caller that passes `&base->add_tmp` (or
  `&s->add_tmp`) to an add-clause function copies into a stack-local vector
  instead (`ms_simp_eliminate_var`, `ms_simp_substitute`, the API add
  wrappers). Results unchanged.
- All C changes go in one batch, followed by one Core_Abs re-run and heap rebuild.
