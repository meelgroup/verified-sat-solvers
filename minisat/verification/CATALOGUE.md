# MiniSAT C Function and Proof Catalogue


## Isabelle/AutoCorres2 unified translation unit (authoritative since 2026-11-19)

Scope: every function *defined* in the generated unified TU
`isabelle/core/core.c` (sha256
`b94895e3c3b5dd1a57cfd5e1e842792145922dbfe66c77ccf89ece19d14557cd`, from
`isabelle/core/core_all.c.in`; per-file hashes in `isabelle/core/README.md`),
listed from the top-level definitions of `core.c` grouped by C source file
(`solver_fail` is a `static inline` of `c/minisat_internal.h`). The spec lemmas
are about the AutoCorres2 abstraction `<fn>'` of the parsed C (Simpl), in
`isabelle/core/*.thy` (session `MiniSat_AC2`, `isabelle/ROOT`); they are
total-correctness `runs_to` statements (no guard failure, termination) unless
noted. Trust base and open obligations: `verification/TRUST.md`.

Counts: **218** defined functions in `core.c`. **212** have their own C-level
spec lemma; **2** (`budget_at`, `simp_collect_hook`) are static helpers /
callbacks proved by unfolding inside their callers' specs (with frame lemmas
`simp_collect_hook'_sk`/`_ck`); **4** (`ms_simp_implied`, `ms_simp_asymm`,
`ms_simp_asymm_var`, `ms_simp_substitute`) have **no total spec** — they are
not called under the verified default simplifier configuration
(`¬ s_use_asymm ∧ ¬ s_use_rcheck`, no standalone `ms_simp_substitute`;
`ms_simp_implied` has partial frame `ms_simp_implied'_ok`). Correspondence,
random-float and stdio/DIMACS helpers in `c/minisat_api.c` guarded by
`#ifndef MS_AUTOCORRES` (lines 7–41 and 223–371) are outside `core.c` and
unverified. Functions whose bodies are large are proved via named folds of the
abstracted body (`pg_*` for propagate, `an_*` for analyze, `sv_*` for solve,
`sr_*` for search, `rd_*` for reduce_db, `wl_/tr_/rt_loop` for reloc_all,
`ev_*`/`el_*` for eliminate_var, `ec_*`/`er_*` for eliminate); these folds are
internal to the listed spec's proof. Columns: main lemma; file in
`isabelle/core/`; selected companion lemmas (`_wf`: invariant/abstraction
corollary; `_solver`/`_simp`: lifted to `solver_rep`/`simp_rep`; `_other`:
preservation of disjoint structures).

| C function | Main spec lemma | Theory | Notes / companions |
|---|---|---|---|
| **`c/minisat_types.c`** | | | |
| `ms_mk_lit` | `ms_mk_lit'_spec` | `Prims.thy` |  |
| `ms_wrap_int` | `ms_wrap_int'_Some` | `GC2.thy` | total, value `sint x` (functional, used by GC2/Search2) |
| `ms_lit_neg` | `ms_lit_neg'_spec` | `Prims.thy` |  |
| `ms_lit_xor` | `ms_lit_xor'_spec` | `Prims.thy` |  |
| `ms_lit_equal` | `ms_lit_equal'_spec` | `Prims.thy` |  |
| `ms_lit_less` | `ms_lit_less'_spec` | `Prims.thy` |  |
| `ms_lit_sign` | `ms_lit_sign'_spec` | `Prims.thy` |  |
| `ms_lit_var` | `ms_lit_var'_spec` | `Prims.thy` |  |
| `ms_lit_to_int` | `ms_lit_to_int'_spec` | `Prims.thy` |  |
| `ms_lit_from_int` | `ms_lit_from_int'_spec` | `Prims.thy` |  |
| `ms_lbool_from_bool` | `ms_lbool_from_bool'_spec` | `Prims.thy` |  |
| `ms_lbool_equal` | `ms_lbool_equal'_spec` | `Prims.thy` |  |
| `ms_lbool_xor` | `ms_lbool_xor'_spec` | `Prims.thy` |  |
| `ms_lbool_and` | `ms_lbool_and'_spec` | `Prims.thy` |  |
| `ms_lbool_or` | `ms_lbool_or'_spec` | `Prims.thy` |  |
| **`c/minisat_vec.c`** | | | |
| `ms_vec_init` | `ms_vec_init'_spec` | `Vectors.thy` |  |
| `ms_vec_reserve` | `ms_vec_reserve'_spec` | `Vectors.thy` | `ms_vec_reserve'_solver`, `ms_vec_reserve'_other` |
| `ms_vec_push` | `ms_vec_push'_spec` | `Vectors.thy` | `ms_vec_push'_solver`, `ms_vec_push'_other` |
| `ms_vec_get` | `ms_vec_get'_spec` | `Vectors.thy` |  |
| `ms_vec_set` | `ms_vec_set'_spec` | `Vectors.thy` |  |
| `ms_vec_pop` | `ms_vec_pop'_spec` | `Vectors.thy` |  |
| `ms_vec_shrink` | `ms_vec_shrink'_spec` | `Vectors.thy` | `ms_vec_shrink'_solver` |
| `ms_vec_grow_to` | `ms_vec_grow_to'_spec` | `Vectors.thy` |  |
| `ms_vec_copy` | `ms_vec_copy'_spec` | `Vectors_Extra.thy` | `ms_vec_copy'_solver` |
| `ms_vec_clear` | `ms_vec_clear'_spec` | `Vectors.thy` | `ms_vec_clear'_solver`, `ms_vec_clear'_other` |
| `ms_vec_move` | `ms_vec_move'_spec` | `Vectors_Extra.thy` |  |
| **`c/minisat_typed_vec.c`** | | | |
| `ms_cref_vec_init` | `ms_cref_vec_init'_spec` | `Vectors.thy` |  |
| `ms_cref_vec_reserve` | `ms_cref_vec_reserve'_spec` | `Vectors.thy` | `ms_cref_vec_reserve'_solver`, `ms_cref_vec_reserve'_other` |
| `ms_cref_vec_push` | `ms_cref_vec_push'_spec` | `Vectors.thy` | `ms_cref_vec_push'_solver`, `ms_cref_vec_push'_other` |
| `ms_cref_vec_clear` | `ms_cref_vec_clear'_spec` | `Vectors.thy` | `ms_cref_vec_clear'_other` |
| `ms_real_vec_init` | `ms_real_vec_init'_spec` | `Vectors.thy` |  |
| `ms_real_vec_reserve` | `ms_real_vec_reserve'_spec` | `Vectors.thy` | `ms_real_vec_reserve'_solver`, `ms_real_vec_reserve'_other` |
| `ms_real_vec_clear` | `ms_real_vec_clear'_spec` | `Vectors.thy` | `ms_real_vec_clear'_other` |
| `ms_watcher_vec_init` | `ms_watcher_vec_init'_spec` | `Vectors.thy` |  |
| `ms_watcher_vec_reserve` | `ms_watcher_vec_reserve'_spec` | `Vectors.thy` | `ms_watcher_vec_reserve'_other`, `ms_watcher_vec_reserve'_solver` |
| `ms_watcher_vec_push` | `ms_watcher_vec_push'_spec` | `Vectors.thy` | `ms_watcher_vec_push'_solver`, `ms_watcher_vec_push'_other` |
| `ms_watcher_vec_clear` | `ms_watcher_vec_clear'_spec` | `Vectors.thy` | `ms_watcher_vec_clear'_solver`, `ms_watcher_vec_clear'_other` |
| `ms_watch_list_vec_init` | `ms_watch_list_vec_init'_spec` | `Vectors.thy` |  |
| `ms_watch_list_vec_reserve` | `ms_watch_list_vec_reserve'_spec` | `Vectors.thy` | `ms_watch_list_vec_reserve'_solver`, `ms_watch_list_vec_reserve'_other` |
| `ms_watch_list_vec_clear` | `ms_watch_list_vec_clear'_spec` | `Vectors.thy` | `ms_watch_list_vec_clear'_other` |
| `ms_occurrence_vec_init` | `ms_occurrence_vec_init'_spec` | `Occ_Vec.thy` |  |
| `ms_occurrence_vec_reserve` | `ms_occurrence_vec_reserve'_spec` | `Occ_Vec.thy` | `ms_occurrence_vec_reserve'_occ` |
| `ms_occurrence_vec_clear` | `ms_occurrence_vec_clear'_spec` | `Occ_Vec.thy` | `ms_occurrence_vec_clear'_occ` |
| **`c/minisat_arena.c`** | | | |
| `arena_index (static)` | `arena_index'_spec` | `Arena.thy` | `arena_index'_spec_w2` (`Arena_Wf2.thy`) |
| `arena_reserve_slot (static)` | `arena_reserve_slot'_spec` | `Arena.thy` |  |
| `ms_arena_init` | `ms_arena_init'_spec` | `Arena.thy` |  |
| `ms_arena_alloc` | `ms_arena_alloc'_spec` | `Arena.thy` | `ms_arena_alloc'_solver` |
| `ms_arena_get` | `ms_arena_get'_spec` | `Arena.thy` | `ms_arena_get'_spec_w2` (`Arena_Wf2.thy`) |
| `ms_arena_get_const` | `ms_arena_get_const'_spec` | `Arena.thy` | `ms_arena_get_const'_spec_w2` (`Arena_Wf2.thy`) |
| `ms_arena_relocated` | `ms_arena_relocated'_spec` | `Arena.thy` |  |
| `ms_arena_free` | `ms_arena_free'_spec` | `Arena.thy` | `ms_arena_free'_solver`, `ms_arena_free'_solver_w2` |
| `ms_arena_reloc` | `ms_arena_reloc'_spec` | `Arena.thy` | `ms_arena_reloc'_solver` |
| `ms_arena_release` | `ms_arena_release'_spec` | `Arena.thy` |  |
| `ms_arena_move` | `ms_arena_move'_spec` | `Arena.thy` | `ms_arena_move'_solver` |
| **`c/minisat_clause.c`** | | | |
| `ms_clause_calc_abstraction` | `ms_clause_calc_abstraction'_spec` | `Arena.thy` |  |
| `ms_clause_create` | `ms_clause_create'_spec` | `Arena.thy` |  |
| `ms_clause_subsumes` | `ms_clause_subsumes'_spec` | `Clause_Subsume.thy` | `ms_clause_subsumes'_arena` |
| `ms_clause_strengthen` | `ms_clause_strengthen'_spec` | `Clause_Subsume.thy` | `ms_clause_strengthen'_arena_w2` (`Arena_Wf2.thy`), `ms_clause_strengthen'_solver` (`Simp_Strengthen4.thy`) |
| `ms_clause_release` | `ms_clause_release'_spec` | `Arena.thy` |  |
| **`c/minisat_heap.c`** | | | |
| `heap_percolate_up (static)` | `heap_percolate_up'_spec` | `Heap.thy` | `heap_percolate_up'_spec_c` (`Elim_Heap.thy`) |
| `heap_percolate_down (static)` | `heap_percolate_down'_spec` | `Heap.thy` | `heap_percolate_down'_spec_c` (`Elim_Heap.thy`) |
| `ms_heap_init` | `ms_heap_init'_spec` | `Heap.thy` | `ms_heap_init'_ecmp` (`Elim_Heap.thy`) |
| `ms_heap_contains` | `ms_heap_contains'_spec` | `Heap.thy` | `ms_heap_contains'_solver` |
| `ms_heap_get` | `ms_heap_get'_spec` | `Heap.thy` |  |
| `ms_heap_insert` | `ms_heap_insert'_spec` | `Heap_Ops2.thy` | `ms_heap_insert'_other`, `ms_heap_insert'_solver`, `ms_heap_insert'_other_elim` |
| `ms_heap_decrease` | `ms_heap_decrease'_spec` | `Heap.thy` | `ms_heap_decrease'_other`, `ms_heap_decrease'_solver`, `ms_heap_decrease'_other_elim` |
| `ms_heap_increase` | `ms_heap_increase'_spec` | `Heap.thy` | `ms_heap_increase'_spec_c` (`Elim_Heap.thy`) |
| `ms_heap_update` | `ms_heap_update'_spec` | `Heap_Ops2.thy` | `ms_heap_update'_simp` (`Simp_Basic.thy`) |
| `ms_heap_remove_min` | `ms_heap_remove_min'_spec` | `Heap_Ops.thy` | `ms_heap_remove_min'_espec` (`Elim_Heap.thy`) |
| `ms_heap_build` | `ms_heap_build'_spec` | `Heap_Build.thy` | `ms_heap_build'_other` |
| `ms_heap_clear` | `ms_heap_clear'_spec` | `Heap_Ops.thy` | `ms_heap_clear'_espec` (`Elim_Heap.thy`) |
| `ms_heap_release` | `ms_heap_release'_spec` | `Heap.thy` | `ms_heap_release'_other` |
| **`c/minisat_queue.c`** | | | |
| `queue_index (static)` | `queue_index'_spec` | `Queue.thy` |  |
| `ms_queue_init` | `ms_queue_init'_spec` | `Queue.thy` | `ms_queue_init'_other_queue` |
| `ms_queue_size` | `ms_queue_size'_spec` | `Queue.thy` |  |
| `ms_queue_get` | `ms_queue_get'_spec` | `Queue.thy` | `ms_queue_get'_other_queue` |
| `ms_queue_set` | `ms_queue_set'_spec` | `Queue.thy` | `ms_queue_set'_other_queue` |
| `ms_queue_peek` | `ms_queue_peek'_spec` | `Queue.thy` | `ms_queue_peek'_other_queue` |
| `ms_queue_pop` | `ms_queue_pop'_spec` | `Queue.thy` | `ms_queue_pop'_other_queue` |
| `ms_queue_insert` | `ms_queue_insert'_spec` | `Queue.thy` | `ms_queue_insert'_other_queue` |
| `ms_queue_clear` | `ms_queue_clear'_spec` | `Queue.thy` | `ms_queue_clear'_other_queue` |
| `ms_queue_release` | `ms_queue_release'_spec` | `Queue.thy` | `ms_queue_release'_other_queue` |
| **`c/minisat_internal.h`** | | | |
| `solver_fail (static)` | `solver_fail'_spec` | `Solver_Field_Ops.thy` | `solver_fail'_solver` |
| **`c/minisat_assign.c`** | | | |
| `solver_var_order (static)` | `solver_var_order'_spec` | `Heap_Rep.thy` |  |
| `solver_random (static)` | `solver_random'_spec` | `Assign3.thy` |  |
| `ms_solver_init` | `ms_solver_init'_spec` | `Lifecycle.thy` | `ms_solver_init'_API` |
| `ms_solver_release` | `ms_solver_release'_spec` | `Release.thy` |  |
| `ms_solver_new_var` | `ms_solver_new_var'_spec` | `Assign4.thy` | `ms_solver_new_var'_wf` |
| `ms_solver_set_polarity` | `ms_solver_set_polarity'_spec` | `Assign.thy` | `ms_solver_set_polarity'_wf` |
| `ms_solver_set_decision_var` | `ms_solver_set_decision_var'_spec` | `Assign.thy` | `ms_solver_set_decision_var'_wf` |
| `ms_solver_value` | `ms_solver_value'_spec` | `Assign.thy` |  |
| `ms_solver_new_decision_level` | `ms_solver_new_decision_level'_spec` | `Assign.thy` | `ms_solver_new_decision_level'_wf` |
| `ms_solver_unchecked_enqueue` | `ms_solver_unchecked_enqueue'_spec` | `Assign2.thy` | `ms_solver_unchecked_enqueue'_wf` |
| `ms_solver_enqueue` | `ms_solver_enqueue'_spec` | `Assign2.thy` | `ms_solver_enqueue'_wf` |
| `ms_solver_cancel_until` | `ms_solver_cancel_until'_spec` | `Assign2.thy` | `ms_solver_cancel_until'_wf` |
| `ms_solver_var_bump` | `ms_solver_var_bump'_spec` | `Assign3.thy` | `ms_solver_var_bump'_wf` |
| `ms_solver_var_decay` | `ms_solver_var_decay'_spec` | `Assign.thy` | `ms_solver_var_decay'_wf` |
| `ms_solver_pick_branch_lit` | `ms_solver_pick_branch_lit'_spec_any` | `Assign3.thy` | `_spec`/`_wf` are corollaries |
| **`c/minisat_bcp.c`** | | | |
| `watch_index (static)` | `watch_index'_spec` | `BCP.thy` |  |
| `watch_remove (static)` | `watch_remove'_spec` | `BCP.thy` |  |
| `clause_watches (static)` | `ms_clause_watches'_spec` | `BCP.thy` | plus `clause_watches'_typing` (BCP2) |
| `ms_solver_attach_clause` | `ms_solver_attach_clause'_spec` | `BCP2.thy` | `ms_solver_attach_clause'_wf` |
| `ms_solver_detach_clause` | `ms_solver_detach_clause'_spec` | `BCP3.thy` |  |
| `ms_solver_locked` | `ms_solver_locked'_spec` | `BCP3.thy` | `ms_solver_locked'_wf` |
| `ms_solver_satisfied` | `ms_solver_satisfied'_spec` | `BCP3.thy` | `ms_solver_satisfied'_wf` |
| `ms_solver_remove_clause` | `ms_solver_remove_clause'_spec` | `BCP3.thy` | `ms_solver_remove_clause'_wf` |
| `ms_solver_clean_watch` | `ms_solver_clean_watch'_spec` | `BCP.thy` | `ms_solver_clean_watch'_wf` |
| `ms_solver_clean_all_watches` | `ms_solver_clean_all_watches'_spec` | `BCP.thy` | `ms_solver_clean_all_watches'_wf` |
| `ms_solver_propagate` | `ms_solver_propagate'_spec` | `Propagate3.thy` | folded pieces `pg_*_spec` (Propagate, Propagate2, Propagate3) |
| **`c/minisat_analyze.c`** | | | |
| `analysis_var (static)` | `analysis_var'_spec` | `Analyze.thy` |  |
| `analysis_abstract_level (static)` | `abs_level_vcg` | `Analyze.thy` | VCG rule for the inlined `gets_the` call (no separate `'_spec` name) |
| `ms_solver_clause_bump` | `ms_solver_clause_bump'_spec` | `Analyze.thy` | `ms_solver_clause_bump'_wf` |
| `ms_solver_clause_decay` | `ms_solver_clause_decay'_spec` | `Analyze.thy` | `ms_solver_clause_decay'_wf` |
| `ms_solver_lit_redundant` | `ms_solver_lit_redundant'_spec` | `Analyze.thy` |  |
| `ms_solver_analyze` | `ms_solver_analyze'_spec` | `Analyze3.thy` | `ms_solver_analyze'_CM`; T-variants in Search2 |
| `ms_solver_analyze_final` | `ms_solver_analyze_final'_spec` | `Analyze.thy` | `ms_solver_analyze_final'_wf` |
| **`c/minisat_search.c`** | | | |
| `budget_at (static)` | (inside `ms_solver_set_conf_budget'_spec`, `ms_solver_set_prop_budget'_spec`) | `Api.thy` | fold: unfolded in the callers' proofs (`budget_val`) |
| `ms_solver_within_budget` | `ms_solver_within_budget'_spec` | `Api.thy` |  |
| `ms_solver_interrupted` | `ms_solver_interrupted'_spec` | `Api.thy` |  |
| `ms_solver_set_conf_budget` | `ms_solver_set_conf_budget'_spec` | `Api.thy` |  |
| `ms_solver_set_prop_budget` | `ms_solver_set_prop_budget'_spec` | `Api.thy` |  |
| `ms_solver_budget_off` | `ms_solver_budget_off'_spec` | `Api.thy` |  |
| `ms_solver_interrupt` | `ms_solver_interrupt'_spec` | `Api.thy` |  |
| `search_power (static)` | `search_power'_spec` | `Search.thy` |  |
| `ms_solver_progress_estimate` | `ms_solver_progress_estimate'_spec` | `Api.thy` |  |
| `ms_solver_luby` | `ms_solver_luby'_spec` | `Api.thy` |  |
| `search_finish (static)` | `search_finish'_spec` | `Search3.thy` |  |
| `search_conflict (static)` | `search_conflict'_full` | `Search3.thy` | branches: `search_conflict'_root` (Search), `search_conflict'_learn` (Search2) |
| `search_decide (static)` | `search_decide'_spec_full` | `Search2.thy` | also `search_decide'_spec_any` (Search), `search_decide'_spec_dl` (Search3) |
| `search_stop (static)` | `search_stop'_spec` | `Search.thy` |  |
| `ms_solver_search` | `ms_solver_search'_spec` | `Search3.thy` |  |
| `ms_solver_solve` | `ms_solver_solve'_spec_full` | `Search3.thy` | relative version `ms_solver_solve'_spec` (Solve, under `search_hyp`) |
| `ms_solver_solve_limited` | `ms_solver_solve_limited'_spec_full` | `Search3.thy` | relative version `ms_solver_solve_limited'_spec` (Solve) |
| **`c/minisat_gc.c`** | | | |
| `ms_solver_reloc_all` | `ms_solver_reloc_all'_spec` | `GC2.thy` |  |
| `ms_solver_garbage_collect` | `ms_solver_garbage_collect'_spec_nv` | `GC2.thy` | `ms_solver_garbage_collect'_wf` |
| `ms_solver_check_garbage` | `ms_solver_check_garbage'_spec_nv` | `GC2.thy` | `ms_solver_check_garbage'_wf` |
| **`c/minisat_maintain.c`** | | | |
| `reduction_less (static)` | `reduction_less'_spec` | `Maintain3.thy` |  |
| `reduction_sort (static)` | `reduction_sort'_spec` | `Maintain3.thy` | `reduction_sort'_solver` |
| `ms_solver_remove_satisfied` | `ms_solver_remove_satisfied'_spec` | `Maintain.thy` | `ms_solver_remove_satisfied'_wf` |
| `ms_solver_rebuild_order_heap` | `ms_solver_rebuild_order_heap'_spec` | `Maintain3.thy` | `ms_solver_rebuild_order_heap'_wf` |
| `ms_solver_reduce_db` | `ms_solver_reduce_db'_spec` | `Maintain4.thy` |  |
| `ms_solver_simplify` | `ms_solver_simplify'_spec` | `Maintain4.thy` |  |
| **`c/minisat_input.c`** | | | |
| `literal_selection_sort (static)` | `literal_selection_sort'_spec` | `Input.thy` |  |
| `literal_sort (static)` | `literal_sort'_spec` | `Input.thy` |  |
| `ms_solver_add_clause` | `ms_solver_add_clause'_spec` | `Input2.thy` | `ms_solver_add_clause'_API`; `ms_solver_add_clause'_swf` (`SAddClause.thy`) |
| **`c/minisat_simp.c`** | | | |
| `simp_var (static)` | `simp_var'_spec` | `Simp_Basic.thy` | `simp_var'_vcg` |
| `simp_var_elim_order (static)` | `simp_var_elim_order'_spec` | `Elim_Heap.thy` |  |
| `simp_collect_hook (static)` | (inside `ms_solver_garbage_collect'_hook`, `ms_solver_check_garbage'_hook`) | `SGC2.thy` | unfolded in hook dispatch (`Simp_GCO.thy` `gco_hyp_holds`); frames `simp_collect_hook'_sk` (`Simp_SolveSk.thy`), `simp_collect_hook'_ck` (`Simp_Cks.thy`) |
| `ms_simp_init` | `ms_simp_init'_spec` | `SInit.thy` | `ms_simp_init'_spec_fr`, `ms_simp_init'_full2` (`Simp_Inv2.thy`) |
| `ms_simp_release` | `ms_simp_release'_spec` | `Simp_Occ.thy` | frees all simplifier and base blocks |
| `ms_simp_new_var` | `ms_simp_new_var'_spec` | `SInput.thy` | `ms_simp_new_var'_wf`, `ms_simp_new_var'_full2` (`Simp_Inv2.thy`) |
| `ms_simp_is_eliminated` | `ms_simp_is_eliminated'_spec` | `Simp_Basic.thy` | `ms_simp_is_eliminated'_wf` (`Simp_Lifecycle.thy`) |
| `ms_simp_update_elim_heap` | `ms_simp_update_elim_heap'_spec` | `Simp_Clause.thy` | `ms_simp_update_elim_heap'_wf` (`Simp_Lifecycle.thy`) |
| `ms_simp_set_frozen` | `ms_simp_set_frozen'_spec` | `Simp_Lifecycle.thy` | `ms_simp_set_frozen'_wf`, `ms_simp_set_frozen'_full2` (`Simp_Inv2.thy`) |
| `ms_simp_smudge` | `ms_simp_smudge'_spec` | `Simp_Occ.thy` | `ms_simp_smudge'_wf` (`Simp_Wf.thy`) |
| `ms_simp_clean_occ` | `ms_simp_clean_occ'_spec` | `Simp_Occ.thy` | `ms_simp_clean_occ'_full2` (`Simp_Inv2.thy`) |
| `ms_simp_clean_all_occ` | `ms_simp_clean_all_occ'_spec` | `Simp_Occ.thy` | `ms_simp_clean_all_occ'_full2` (`Simp_Inv2.thy`) |
| `ms_simp_implied` | **none** (partial frame `ms_simp_implied'_ok`) | `Simp_Elim_Frames.thy` | called only when `use_rcheck` or `use_asymm` is enabled; outside verified default config |
| `ms_simp_add_clause` | `ms_simp_add_clause'_spec` | `SAddClause4.thy` | `ms_simp_add_clause'_full` (`SAddClause_Full.thy`), `ms_simp_add_clause'_full2` (`SAddClause_Full2.thy`) |
| `ms_simp_remove_clause` | `ms_simp_remove_clause'_spec` | `Simp_Clause.thy` | `ms_simp_remove_clause'_full2` (`Simp_Inv2.thy`) |
| `simp_occ_remove (static)` | `simp_occ_remove'_spec` | `Simp_Occ.thy` | `simp_occ_remove'_wf` (`Simp_Wf.thy`) |
| `ms_simp_strengthen_clause` | `ms_simp_strengthen_clause'_specB` | `Simp_Strengthen6.thy` | `str_hyp_holds` |
| `ms_simp_gather_touched` | `ms_simp_gather_touched'_spec` | `Simp_Gather.thy` | `ms_simp_gather_touched'_full2` (`Simp_Inv2.thy`) |
| `ms_simp_cleanup_clauses` | `ms_simp_cleanup_clauses'_spec` | `SGC2.thy` |  |
| `ms_simp_reloc_all` | `ms_simp_reloc_all'_on` / `ms_simp_reloc_all'_off` | `SGC3.thy` / `SGC2.thy` |  |
| `ms_simp_garbage_collect` | `ms_simp_garbage_collect'_on` / `ms_simp_garbage_collect'_off` | `SGC3.thy` / `SGC2.thy` | `_on_fr` (`SGC4.thy`), `_turn_off` (`SGC2.thy`) |
| `ms_simp_backward_subsumption_verbose` | `ms_simp_backward_subsumption_verbose'_spec` | `Simp_Subsume3.thy` | `bsubv_hyp_holds` (`Simp_Subsume_Bridge.thy`) |
| `ms_simp_backward_subsumption` | `ms_simp_backward_subsumption'_spec` | `Simp_Subsume3.thy` | `bsubw_hyp_holds` (`Simp_Subsume_Bridge.thy`), `bsubf_hyp_holds` (`Simp_BsubF.thy`) |
| `ms_simp_asymm` | **none** | — | called only when `s_use_asymm ≠ 0`; outside verified default config |
| `ms_simp_asymm_var` | **none** | — | called only when `s_use_asymm ≠ 0`; outside verified default config |
| `simp_merge_premises (static)` | `simp_merge_premises'_spec` | `Simp_Merge.thy` |  |
| `ms_simp_merge` | `ms_simp_merge'_spec` | `Simp_Merge.thy` | `ms_simp_merge'_spec_ty` (`Simp_Merge2.thy`) |
| `ms_simp_merge_size` | `ms_simp_merge_size'_spec` | `Simp_Merge.thy` |  |
| `simp_record_literal (static)` | `simp_record_literal'_spec` | `Simp_Record.thy` |  |
| `simp_record_clause (static)` | `simp_record_clause'_spec` | `Simp_Record.thy` |  |
| `ms_simp_eliminate_var` | `el_main` | `Simp_Elim6.thy` | `elim_hyp_full` (`Simp_Elim7.thy`), failure frame in `Simp_Fail.thy` |
| `ms_simp_substitute` | **none** | — | not called by `ms_simp_eliminate` / `ms_simp_solve`; outside verified client surface |
| `ms_simp_extend_model` | `ms_simp_extend_model'_spec` | `Simp_Extend.thy` |  |
| `simp_eliminate_candidate (static)` | `ec_spec` | `Simp_Eliminate.thy` | failure frame in `Simp_Fail.thy` |
| `simp_eliminate_round (static)` | `er_spec` | `Simp_Eliminate.thy` | failure frame in `Simp_Fail.thy` |
| `ms_simp_eliminate` | `ms_simp_eliminate'_spec` | `Simp_Eliminate2.thy` | `ms_simp_eliminate'_spec_fr`, `ms_simp_eliminate'_fail` (`Simp_Fail.thy`) |
| `ms_simp_solve` | `ms_simp_solve'_full_einv` | `Api_Solve.thy` | `ms_simp_solve'_spec` (`Simp_Solve.thy`) + `ms_simp_solve'_fail` (`Simp_Fail.thy`) |
| `ms_simp_solve_limited` | `ms_simp_solve_limited'_full_einv` | `Api_Solve.thy` | `ssolve_stage_full` (`Simp_Top2.thy`), `ms_simp_solve_limited'_spec` (`Simp_Solve.thy`) + `ms_simp_solve_limited'_fail` (`Simp_Fail.thy`) |
| **`c/minisat_api.c` (in TU; `#ifndef MS_AUTOCORRES` helpers excluded)** | | | |
| `api_var (static)` | `api_var'_spec` | `Api_Access.thy` | `api_var'_simp` |
| `ms_solver_value_var` | `ms_solver_value_var'_spec` | `Api_Access.thy` | `ms_solver_value_var'_simp` |
| `ms_solver_model_value_var` | `ms_solver_model_value_var'_spec` | `Api_Access.thy` | `ms_solver_model_value_var'_simp` |
| `ms_solver_model_value_lit` | `ms_solver_model_value_lit'_spec` | `Api_Access.thy` | `ms_solver_model_value_lit'_simp` |
| `ms_solver_reason` | `ms_solver_reason'_spec` | `Api_Access.thy` | `ms_solver_reason'_simp` |
| `ms_solver_level` | `ms_solver_level'_spec` | `Api_Access.thy` | `ms_solver_level'_simp` |
| `ms_solver_abstract_level` | `ms_solver_abstract_level'_spec` | `Api_Access.thy` | `ms_solver_abstract_level'_simp` |
| `ms_solver_n_assigns` | `ms_solver_n_assigns'_spec` | `Api_Access.thy` | `ms_solver_n_assigns'_simp` |
| `ms_solver_n_clauses` | `ms_solver_n_clauses'_spec` | `Api_Access.thy` | `ms_solver_n_clauses'_simp` |
| `ms_solver_n_learnts` | `ms_solver_n_learnts'_spec` | `Api_Access.thy` | `ms_solver_n_learnts'_simp` |
| `ms_solver_n_vars` | `ms_solver_n_vars'_spec` | `Api_Access.thy` | `ms_solver_n_vars'_simp` |
| `ms_solver_decision_level` | `ms_solver_decision_level'_spec` | `Api_Access.thy` | `ms_solver_decision_level'_simp` |
| `ms_solver_okay` | `ms_solver_okay'_spec` | `Api_Access.thy` | `ms_solver_okay'_simp` |
| `ms_solver_n_free_vars` | `ms_solver_n_free_vars'_spec` | `Api_Access.thy` | `ms_solver_n_free_vars'_simp` |
| `fill (static)` | `fill_spec` / `sfill_spec` | `Api_Add.thy` | `fill_asm_spec` / `sfill_asm_spec` (`Api_Solve.thy`) |
| `api_solver_add_tmp (static)` | `api_solver_add_tmp'_spec` | `Api_Add.thy` | C adjustment A13 stack-local copy |
| `api_simp_add_tmp (static)` | `api_simp_add_tmp'_spec` | `Api_Add.thy` | C adjustment A13 stack-local copy |
| `ms_solver_add_copy` | `ms_solver_add_copy'_spec` | `Api_Add.thy` |  |
| `ms_solver_add_literals` | `ms_solver_add_literals'_spec` | `Api_Add.thy` |  |
| `ms_solver_add_empty` | `ms_solver_add_empty'_spec` | `Api_Add.thy` |  |
| `ms_solver_add_unit` | `ms_solver_add_unit'_spec` | `Api_Add.thy` |  |
| `ms_solver_add_binary` | `ms_solver_add_binary'_spec` | `Api_Add.thy` |  |
| `ms_solver_add_ternary` | `ms_solver_add_ternary'_spec` | `Api_Add.thy` |  |
| `ms_simp_add_copy` | `ms_simp_add_copy'_spec` | `Api_Add.thy` |  |
| `ms_simp_add_literals` | `ms_simp_add_literals'_spec` | `Api_Add.thy` |  |
| `ms_simp_add_empty` | `ms_simp_add_empty'_spec` | `Api_Add.thy` |  |
| `ms_simp_add_unit` | `ms_simp_add_unit'_spec` | `Api_Add.thy` |  |
| `ms_simp_add_binary` | `ms_simp_add_binary'_spec` | `Api_Add.thy` |  |
| `ms_simp_add_ternary` | `ms_simp_add_ternary'_spec` | `Api_Add.thy` |  |
| `ms_solver_solve_limited_source` | `ms_solver_solve_limited_source'_spec` | `Api_Solve.thy` | `ms_solver_solve_limited_source'_spec_ty` |
| `ms_simp_solve_limited_source` | `ms_simp_solve_limited_source'_spec` | `Api_Solve.thy` | `ms_simp_solve_limited_source'_spec_full` (`in core_global_addresses`) |
| `ms_solver_solve_bool` | `ms_solver_solve_bool'_spec` | `Api_Solve.thy` |  |
| `ms_solver_solve_literals` | `ms_solver_solve_literals'_spec` | `Api_Solve.thy` |  |
| `ms_simp_solve_bool` | `ms_simp_solve_bool'_spec` | `Api_Solve.thy` | `ms_simp_solve_bool'_spec_full` (`in core_global_addresses`) |
| `ms_simp_solve_literals` | `ms_simp_solve_literals'_spec` | `Api_Solve.thy` | `ms_simp_solve_literals'_spec_full` (`in core_global_addresses`) |

### Bodiless (external) prototypes of the TU and their trusted bodies

All **41** are declared in the TU without a body. Their bodies are trusted
contracts, defined (not axiomatised) in `isabelle/core/Core_Abs.thy`; the
outcome sets are proved non-empty and the abstracted functions non-vacuous.
(`ms_external_collect_hook` was removed when `simp_collect_hook` became
verified C in the unified TU; `occurrences` alloc/free were added.)
The C implementations (`c/minisat_alloc.c`, `c/minisat_real.c`,
`c/minisat_report.c`, the user's hook) are outside the TU and unverified.

| Prototypes | Trusted body in `Core_Abs.thy` | Caller rules |
|---|---|---|
| `ms_realloc_{ints,crefs,reals,watchers,watch_lists,allocations,occurrences}` (7) | overloaded `<fn>_body` = `exec_spec_monad` over `realloc_spec` = `L2_guarded realloc_pre (L2_assume realloc_rel)` at the element type (`isabelle/alloc/Alloc_Spec.thy`): NULL with state kept, or a fresh block disjoint from every live block in the ghost allocation table; `declare_prototype`; `no_heap_abs` | `<fn>'_nonvacuous` (under `realloc_pre`); lifted in `Vectors.thy` / `Occ_Vec.thy` (`realloc_step`, `realloc_lifted`) |
| `ms_free_{ints,crefs,reals,watchers,watch_lists,allocations,occurrences}` (7) | `free_spec` = `L2_guarded free_pre (L2_assume free_rel)`: releases a live block (untyped afterwards); misuse is a guard failure | `<fn>'_nonvacuous` (under `free_pre`); `free_step`, `free_lifted` |
| 19 float-unit functions `ms_real_{add,sub,mul,div,add_mul,sub_mul,pow,lt,gt,le,ge,from_int,from_size,from_uint64,to_int,to_size,from_realf}`, `ms_realf_from_real`, `ms_realf_lt` | body generated by the C parser from the trusted annotation `/** MODIFIES: */` in `c/minisat_real.h`: `Spec {(s,t). t may_not_modify_globals s}` (no guard, any result, globals unchanged); `float_unit_bodies` | `<fn>'_spec`: `f' x ∙ s ⦃Q⦄ ⟷ (∀v. Q (Result v) s)`; `<fn>'_nonvacuous` |
| 7 reports `ms_report_{search_header,search_progress,rule,garbage_collection,subsumption_left,elimination_left,eliminated_clauses}` | `report_spec` = `L2_assume (λs. {((), s)})` (state unchanged) | `<fn>'_spec`, `<fn>'_nonvacuous` |
| `ms_external_interrupt_hook` | `any_result_spec` = `L2_assume (λs. {(r,t). t = s})` (any bool, state unchanged) | `ms_external_interrupt_hook'_spec`, `_nonvacuous` |

### Top-level client theorems

| Theorem | Theory | Statement (summary; full text and hypotheses in `Top.thy` / `Simp_Top.thy`) |
|---|---|---|
| `client_safe_and_sound_full` | `Top2.thy` | core client: `ms_solver_init'`; `n × ms_solver_new_var'`; `m × ms_solver_add_clause'`; `ms_solver_solve_limited'`; `ms_solver_release'` terminates without guard failure; frame; result 0 or 1; result 1 with TRUE ⇒ `sat_under Cs A` and the model's assigned entries extend to models; FALSE ⇒ `¬ sat_under Cs A`; all solver blocks freed after release |
| `client_solve_sound_full` | `Top2.thy` | same up to (excluding) release, with `sound_result` and `Dead` on result 0 |
| `unsat_no_assumptions` | `Top2.thy` | `¬ sat_under Cs [] ⟷ ¬ satisfiable Cs` |
| `simp_client_safe_and_sound_full` | `Simp_Top2.thy` | `(in core_global_addresses)` simplifier client: `ms_simp_init'`; `n × ms_simp_new_var' q 1 1`; `sadd_clauses` (`ms_simp_add_clause'`, stopping early on `¬ ok`); `ms_simp_solve_limited' q av 1 1 out`; `ms_simp_release'` terminates without guard failure; result 0 or 1; all simplifier/base blocks freed after release; result 1 ⇒ `cres Cs A n (*out) (model)`: TRUE (`0`) gives a **total** model (`total_model_ok Cs A n model`, every entry in `{0,1}` satisfying all clauses of `Cs` and assumptions `A`), FALSE (`1`) gives `¬ sat_under Cs A`, UNDEF (`2`) makes no claim |
| `simp_client_solve_spec_full` | `Simp_Top2.thy` | `(in core_global_addresses)` same simplifier client up to (excluding) release, with `scpost Cs A n q out` |
| `ssolve_stage_full` / `sadd_solve_stage_full` | `Simp_Top2.thy` | `(in core_global_addresses)` standalone solve and add+solve stages over `Simp_Top.cinv` |
