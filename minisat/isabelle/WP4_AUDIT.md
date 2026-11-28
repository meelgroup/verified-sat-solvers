# WP4 audit: core specs under `swf`

Written 2026-11-25 for SIMP_PLAN WP4. For each core function that
`c/minisat_simp.c` calls on the base solver, this file records:

- the precondition of the heap-level spec;
- which `solver_wf` conjuncts its proof actually uses (W-names as in
  `theories/Solver_State.thy`);
- whether that use carries over to `swf H R X Z` (`theories/Simp_State.thy`).

## Classes

- **(a)** The heap spec has only local preconditions (`solver_rep`,
  `arena_wf`, lengths, bounds). Its side conditions follow from `swf`. Reuse
  it directly through a corollary.
- **(b)** The heap spec is reusable, but the pure preservation lemma
  (`*_wf` in `*_Steps.thy`) is stated over `solver_wf`. It needs an `swf`
  version: W5 becomes SW5 (xfield, dummy `X`, zombies `Z`, lazily removed
  `R`) and W11 becomes SW11. "easy" means W5/W11 are used only through
  `*_cong` or `W5_alive`/`W5_clause` of a database clause.
- **(c)** The heap spec itself assumes `solver_wf`, `¬ a_xfield` or
  `coll_hook = 0`. The heap proof must be redone or generalised.

## Table

| function | heap spec (file) | precondition | W-use in proof | class |
|---|---|---|---|---|
| `attach_clause` | `ms_solver_attach_clause'_spec` (BCP2) | rep, `arena_wf` | `attach_wf`: W0 (lengths), W5 (`r` alive, 2 valid lits, `cls`/`lrn` partition), W6/W10 on `drop {r}` | (a) heap, (b) pure: **done** (`attach_swf`, `ms_solver_attach_clause'_swf`) |
| `detach_clause` lazy | `ms_solver_detach_clause'_spec` (BCP3) | rep, `arena_wf` | `cwt_ok`: W0, W5 clause facts | (a): **done** (`ms_solver_detach_clause'_lazy_swf`) |
| `detach_clause` strict | same | same | `dstrict_ok`: W5 (`l0 ≠ l1`), W6 (count = 1) | (a): **done** (`ms_solver_detach_clause'_strict_swf`); post has no invariant (see open items) |
| `remove_clause` | `ms_solver_remove_clause'_spec` (BCP3) | rep, `arena_wf`, **`¬ a_xfield`**, `|rsn| = nv` | `¬ a_xfield` only in `arena_wf_mark1`/`arena_wf_aupd`; `remove_wf0`: W0, W1, W4, W5 (clause facts, alive set, partition, freed↔mark, `¬ xfield` for `arena_wf_aupd`), W6, W7, W10 | (c) small: **done** (`ms_solver_remove_clause'_spec_x`, without `¬ a_xfield`). (b) pure: **done** (`remove_core`, `remove_swf`; R grows) |
| `satisfied` | `ms_solver_satisfied'_spec` (BCP3) | rep, `arena_wf`, `out` | W0, W1 (`L_VAL`), W5 clause facts | (a): **done** (`ms_solver_satisfied'_swf`) |
| `locked` | `ms_solver_locked'_spec` (BCP3) | rep, `arena_wf`, `|rsn| = nv`, `out` | W0, W1, W5 (`r ≠ cref_undef`) | (a): **done** (`ms_solver_locked'_swf`) |
| `value` | `ms_solver_value'_spec` (Assign) | rep, `out` | none | (a) |
| `unchecked_enqueue` | `ms_solver_unchecked_enqueue'_spec` (Assign2) | rep, lengths, `arena_wf`, `dl < 2^31` | `enq_wf`: W5 by cong, `W5_alive` for the reason, W11 by cong | (a) heap, (b) easy |
| `new_decision_level` | `ms_solver_new_decision_level'_spec` (Assign) | rep, `|trail| < 2^31` | `new_level_wf`: W5/W11 by cong | (a) heap, (b) easy |
| `cancel_until` | `ms_solver_cancel_until'_spec` (Assign2) | rep, bounds, lengths | `cancel_wf_gen`: W5/W11 by cong (W8 heap part is local) | (a) heap, (b) easy |
| `set_decision_var` | `ms_solver_set_decision_var'_spec` (Assign) | rep, bounds, lengths | `set_dec_wf`: W11 by cong; W10 `dec_vars` | (a) heap, (b) easy |
| `new_var` | `ms_solver_new_var'_spec` (Assign4) | rep, `nv_lens`, `out` | `new_var_wf`: W5 (`nv` grows: valid lits; SW5's `X` clause has no validity conjunct, so this is fine), W6 (two empty lists), W11 | (a) heap, (b) |
| `rebuild_order_heap` | `ms_solver_rebuild_order_heap'_spec` (Maintain3) | rep, lengths, domains (W0) | `rebuild_wf`: W8 only; rest by cong | (a) heap, (b) easy |
| `interrupted` | `ms_solver_interrupted'_spec` (Api) | rep, `hook_ok` (`int_hook`) | SW11 keeps the `int_hook` part | (a) |
| `init` | `ms_solver_init'_spec` (Lifecycle) | valid pointer | none | (a). `ms_simp_init` must then establish `swf` (xfield, `X = {tmpunit}`, hook): WP5 |
| `release` | `ms_solver_release'_spec` (Release) | rep | none | (a) |
| `add_clause` | `ms_solver_add_clause'_spec` (Input2) | `jrep`, **`solver_wf`** | `inp_push_attach_pre`: W5 incl. **`¬ a_xfield`** (W5 of the pushed state); unit case: `enq_wf` plus `propagate` (`solver_wf`); W11 by cong | (c): the heap proof passes `solver_wf` to `ac_*_spec`. The `xtra` and abstraction of the new clause are already general (`alloc_x`, Arena.thy:2526). Needs an `swf` variant of `inp_push_attach_pre`, then `attach_swf`, plus SPropagate |
| `propagate` | `ms_solver_propagate'_spec` (Propagate3) | rep, **`solver_wf`**, `ok` | `PO_entry`, `pg_prel2_clean_all`, `PO`/`PI` loop: W5 via `W5_alive`/`W5_clause` of watched alive clauses (alive ⟹ db), W6, W7, W11 by cong | (c), large. Under `swf`, a watched alive clause is in `db_refs (SD R)` because SWX excludes `X ∪ Z`. Clauses in `R` are dead with dirty lists, so `clean_all` drops them. So the generalisation is uniform but touches the whole `PO`/`PI` layer |
| `simplify` | `ms_solver_simplify'_spec` (Maintain4) | rep, **`solver_wf`**, `tlim = []`, **`coll_hook = 0`** | `propagate`, `remove_satisfied` (`remove_wf`, compaction), `check_garbage` (`coll_hook = 0`), `rebuild` | (c). Needs SPropagate, a `remove_swf`-based `remove_satisfied` (learnts plus originals; R must be empty at entry or handled), and simp-mode `check_garbage` (hook) |
| `reloc_all` | `ms_solver_reloc_all'_spec` (GC2) | rep, **`solver_wf`**, target **`empty_arena False`** | `relinv`: `¬ a_xfield T`; W5 alive = db (dead slots skipped); W4/W6 | (c). The target must have xfield (K1); zombies in `Z` are relocated by `ms_simp_reloc_all` (K2, not by core) |
| `garbage_collect` | `ms_solver_garbage_collect'_spec[_nv]` (GC2) | rep, **`solver_wf`**, **`coll_hook = 0`** | `reloc_all`, `garbage_collect_wf` (W5 alive set = db, W11) | (c). Hook branch (`simp_collect_hook`) and xfield target. `ms_simp_garbage_collect` runs `cleanup_clauses` first, so `R = {}` at GC, but `X`, `Z` and xfield remain |
| `check_garbage` | `ms_solver_check_garbage'_spec[_nv]` (GC2) | same | via `garbage_collect` | (c), same as GC |

## Counts

| class | count | functions |
|---|---|---|
| (a) | 7 | `value`, `interrupted`, `init`, `release`, `satisfied`, `locked`, `detach_clause` (lazy and strict) |
| (a) heap + (b) pure | 7 | `attach_clause`, `unchecked_enqueue`, `new_decision_level`, `cancel_until`, `set_decision_var`, `new_var`, `rebuild_order_heap` (5 of these are "easy") |
| (c) | 7 | `remove_clause` (small: `¬ a_xfield` only; **done**), `add_clause`, `propagate`, `simplify`, `reloc_all`, `garbage_collect`, `check_garbage` |

That makes 21 functions: the 20 requested plus `locked`, which
`remove_clause` calls. Lazy and strict `detach_clause` count once.

Done in this round (`core/SBCP.thy`):

- attach, detach lazy and strict, `remove_clause`, satisfied, locked;
- the shared side-condition lemmas `swf_cwt_ok`, `swf_dstrict_ok`,
  `swf_lk_ok`, `swf_lk_val`.

## Cross-cutting findings

- **SR1 (strengthen keeps `s_aw`). Resolved (2026-11-26).**
  - `SW5` now contains `arena_wf'` (`csize ≤ s_aw`; offsets and words are
    sums of `s_aw`; wasted is the sum of the freed slots' current `csize`).
  - `core/Arena_Wf2.thy` has the `arena_wf'` copies (`<name>_w2`) of the
    arena-access lemmas and of the attach/detach/locked/satisfied heap specs,
    `arena_wf'_strengthen` and `ms_clause_strengthen'_arena_w2`.
  - `core/SBCP.thy` uses these copies; `swf_arena` gives `arena_wf'`.
  - Bridge back to `solver_wf` needs `arena_compact` (no slack):
    `swf_solver_wf`, `swf_turn_off` and `simp_wf_turn_off` have this extra
    premise. It is restored by the compacting final GC of the turn-off path
    (relocation allocates exactly `csize` words); proving that is part of SGC.
- **K2 (zombies).** `SW5` lets `Z` slots be alive with mark 1. No BCP spec
  needs "alive ⟹ mark 0", only for database clauses, and SWX keeps zombies
  out of the watch lists.
  - `remove_swf` preserves the zombie conjunct: the freed slot has mark 1
    and is freed, and the other slots are unchanged.
  - Zombies matter only for GC (`reloc_all` copies them, so `relinv` must
    allow mark-1 live slots in the target).
- **`¬ a_xfield` in pure lemmas.** It appears in BCP_Steps
  `arena_wf_aupd`, `arena_wf_set_lits`, `perm_wf`, Input_Steps/Search_Steps
  `inp_push_attach_pre`/`srch_push_attach_pre`, and GC/Maintain_Steps
  `relinv`.
  - The aupd case is solved generally by `SBCP.arena_wf_aupd_x`: the slot
    keeps its literals and abstraction.
  - `arena_wf_set_lits` and `perm_wf` (used by propagate's watch swap) need
    the same treatment, because permuting literals changes the
    `clause_abstraction` input. The abstraction is order-independent (it is
    an OR fold), but this needs a lemma.
- **Two `drop_refs`.** `BCP_Steps.drop_refs` filters `cls` and `lrn`;
  `Simp_State.drop_refs` filters `cls` only. They agree under SW5
  (`SBCP.SW5_SD_BD`, because R ⊆ cls). Unqualified `drop_refs` in a theory
  that imports both resolves without error, but SBCP uses the abbreviations
  `SD`/`BD` to stay unambiguous.

## Open items (WP4)

- **Detach strict:** a pure post that gives back an `attach_spre`-shaped
  state (`r` unwatched; W6/W10 over `BD (insert r R)`) is not yet proved.
  The strengthen path needs it (detach strict → strengthen → attach).
- **Easy (b) lemmas:** done in `core/SAssign.thy` for `enq`, `new_level`,
  `cancel`, `set_dec`, `rebuild` (and `set_pol`, `decay`, `bump`):
  `<name>_swf`, through `wfc` (`solver_wf` without W5/W11) on the view
  `SD R cs` and `swf_transfer`. Open: `new_var` (changes `nv`, so SW5/SWX
  must be re-proved, not transferred).
- **(c):** `add_clause` (SInput), `propagate` (SPropagate), `simplify`, and
  GC/`reloc_all`/`check_garbage` with the hook and an xfield target (SGC).
- **SR1:** done (see above); open: `arena_compact` after the turn-off GC (SGC).
- **`ssded`:** the `ssded` side condition for each core call on the base is
  the Simp_Ssded agent's work (`*_sk`/`*_skv` lemmas exist there for most
  functions).
