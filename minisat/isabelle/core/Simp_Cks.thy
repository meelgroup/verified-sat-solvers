(*
  Hook-context preservation (cks) across core and simplifier operations,
  and the dead-base representation bridge (G-FAIL Part A).

  When a base-solver or simplifier operation fails with Result 0 leaving
  Dead t (bp q) and a frame avoiding sr.sofp, sr.simp_rep is still inhabited
  at t provided:
    (1) the simplifier scalar fields are updated to match dedicated_heap_MsSimpSolver_C t q
        (upd_scalars, simp_rep_keep_any), and
    (2) collect_hook_C / collect_context_C on bp q still satisfy the hook
        invariant (cks q t).
*)
theory Simp_Cks
  imports Simp_Top Simp_Elim7 Simp_Subsume_Bridge Simp_SolveNd
begin

section ‹Hook-context preservation (‹cks›)›

definition cks :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ bool" where
  "cks q s ⟷ sdisj q s ∧
     (MsSolver_C.collect_hook_C (dedicated_heap_MsSolver_C s (bp q)) ≠ NULL ⟶
      ptr_val (MsSolver_C.collect_context_C (dedicated_heap_MsSolver_C s (bp q))) = ptr_val q)"

lemma cks_sdisj: "cks q s ⟹ sdisj q s"
  by (simp add: cks_def)

lemma cks_bhk:
  "cks q s ⟹ sdisj q t ⟹ bhk q t = bhk q s ⟹ cks q t"
  by (simp add: cks_def bhk_def)

lemma cks_hkeep:
  "cks q s ⟹ hkeep q s t ⟹ cks q t"
  using hkeep_sskeep sskeep_sdisj hkeep_bhk by (blast intro: cks_bhk)

lemma cks_from_rep:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s"
  shows "cks q s"
proof -
  have sc: "scalars_fields (heap_MsSolver_C s (bp q)) (heap_MsReal_C s (spe (bp q))) (sb ss)"
    by (rule solver_rep_scalars_heap[OF sr.simp_rep_base[OF r]])
  have h: "ptr_val (MsSolver_C.collect_hook_C (dedicated_heap_MsSolver_C s (bp q))) = coll_hook (hooks (sb ss))"
    "ptr_val (MsSolver_C.collect_context_C (dedicated_heap_MsSolver_C s (bp q))) = coll_ctx (hooks (sb ss))"
    using sc by (simp_all add: scalars_fields_def)
  have n0: "(MsSolver_C.collect_hook_C (dedicated_heap_MsSolver_C s (bp q)) = NULL) =
            (ptr_val (MsSolver_C.collect_hook_C (dedicated_heap_MsSolver_C s (bp q))) = 0)"
    using ptr_val_inj[of "MsSolver_C.collect_hook_C (dedicated_heap_MsSolver_C s (bp q))" NULL] by simp
  show ?thesis
    using sd sr.simp_rep_ctx[OF r] h n0 by (auto simp: cks_def)
qed

lemma cks_hooks:
  assumes b: "solver_rep t (bp q) cs'" and ck: "cks q t"
  shows "coll_hook (hooks cs') ≠ 0 ⟶ coll_ctx (hooks cs') = ptr_val q"
proof -
  have sc: "scalars_fields (heap_MsSolver_C t (bp q)) (heap_MsReal_C t (spe (bp q))) cs'"
    by (rule solver_rep_scalars_heap[OF b])
  have h: "coll_hook (hooks cs') = ptr_val (MsSolver_C.collect_hook_C (dedicated_heap_MsSolver_C t (bp q)))"
    "coll_ctx (hooks cs') = ptr_val (MsSolver_C.collect_context_C (dedicated_heap_MsSolver_C t (bp q)))"
    using sc by (simp_all add: scalars_fields_def)
  have n0: "(MsSolver_C.collect_hook_C (dedicated_heap_MsSolver_C t (bp q)) = NULL) =
            (ptr_val (MsSolver_C.collect_hook_C (dedicated_heap_MsSolver_C t (bp q))) = 0)"
    using ptr_val_inj[of "MsSolver_C.collect_hook_C (dedicated_heap_MsSolver_C t (bp q))" NULL] by simp
  show ?thesis using ck h n0 by (auto simp: cks_def)
qed

subsection ‹Allocator calls›

lemma realloc_ints_L_cka:
  "cks q s ⟹ (⋀r t. cks q t ⟹ Q (Result r) t) ⟹ realloc_ints_L p n ∙ s ?⦃Q⦄"
  unfolding realloc_ints_L_def ms_realloc_ints'_def
  by (rule exec_realloc_hk[OF cks_sdisj]) (auto intro: cks_hkeep)

lemma free_ints_L_cka:
  "cks q s ⟹ (⋀t. cks q t ⟹ Q (Result ()) t) ⟹ free_ints_L p ∙ s ?⦃Q⦄"
  unfolding free_ints_L_def ms_free_ints'_def
  by (rule exec_free_hk[OF cks_sdisj]) (auto intro: cks_hkeep)

lemma realloc_crefs_L_cka:
  "cks q s ⟹ (⋀r t. cks q t ⟹ Q (Result r) t) ⟹ realloc_crefs_L p n ∙ s ?⦃Q⦄"
  unfolding realloc_crefs_L_def ms_realloc_crefs'_def
  by (rule exec_realloc_hk[OF cks_sdisj]) (auto intro: cks_hkeep)

lemma free_crefs_L_cka:
  "cks q s ⟹ (⋀t. cks q t ⟹ Q (Result ()) t) ⟹ free_crefs_L p ∙ s ?⦃Q⦄"
  unfolding free_crefs_L_def ms_free_crefs'_def
  by (rule exec_free_hk[OF cks_sdisj]) (auto intro: cks_hkeep)

lemma realloc_reals_L_cka:
  "cks q s ⟹ (⋀r t. cks q t ⟹ Q (Result r) t) ⟹ realloc_reals_L p n ∙ s ?⦃Q⦄"
  unfolding realloc_reals_L_def ms_realloc_reals'_def
  by (rule exec_realloc_hk[OF cks_sdisj]) (auto intro: cks_hkeep)

lemma free_reals_L_cka:
  "cks q s ⟹ (⋀t. cks q t ⟹ Q (Result ()) t) ⟹ free_reals_L p ∙ s ?⦃Q⦄"
  unfolding free_reals_L_def ms_free_reals'_def
  by (rule exec_free_hk[OF cks_sdisj]) (auto intro: cks_hkeep)

lemma realloc_watchers_L_cka:
  "cks q s ⟹ (⋀r t. cks q t ⟹ Q (Result r) t) ⟹ realloc_watchers_L p n ∙ s ?⦃Q⦄"
  unfolding realloc_watchers_L_def ms_realloc_watchers'_def
  by (rule exec_realloc_hk[OF cks_sdisj]) (auto intro: cks_hkeep)

lemma free_watchers_L_cka:
  "cks q s ⟹ (⋀t. cks q t ⟹ Q (Result ()) t) ⟹ free_watchers_L p ∙ s ?⦃Q⦄"
  unfolding free_watchers_L_def ms_free_watchers'_def
  by (rule exec_free_hk[OF cks_sdisj]) (auto intro: cks_hkeep)

lemma realloc_watch_lists_L_cka:
  "cks q s ⟹ (⋀r t. cks q t ⟹ Q (Result r) t) ⟹ realloc_watch_lists_L p n ∙ s ?⦃Q⦄"
  unfolding realloc_watch_lists_L_def ms_realloc_watch_lists'_def
  by (rule exec_realloc_hk[OF cks_sdisj]) (auto intro: cks_hkeep)

lemma free_watch_lists_L_cka:
  "cks q s ⟹ (⋀t. cks q t ⟹ Q (Result ()) t) ⟹ free_watch_lists_L p ∙ s ?⦃Q⦄"
  unfolding free_watch_lists_L_def ms_free_watch_lists'_def
  by (rule exec_free_hk[OF cks_sdisj]) (auto intro: cks_hkeep)

lemma realloc_allocations_L_cka:
  "cks q s ⟹ (⋀r t. cks q t ⟹ Q (Result r) t) ⟹ realloc_allocations_L p n ∙ s ?⦃Q⦄"
  unfolding realloc_allocations_L_def ms_realloc_allocations'_def
  by (rule exec_realloc_hk[OF cks_sdisj]) (auto intro: cks_hkeep)

lemma free_allocations_L_cka:
  "cks q s ⟹ (⋀t. cks q t ⟹ Q (Result ()) t) ⟹ free_allocations_L p ∙ s ?⦃Q⦄"
  unfolding free_allocations_L_def ms_free_allocations'_def
  by (rule exec_free_hk[OF cks_sdisj]) (auto intro: cks_hkeep)

lemma realloc_occurrences_L_cka:
  "cks q s ⟹ (⋀r t. cks q t ⟹ Q (Result r) t) ⟹ realloc_occurrences_L p n ∙ s ?⦃Q⦄"
  unfolding realloc_occurrences_L_def ms_realloc_occurrences'_def
  by (rule exec_realloc_hk[OF cks_sdisj]) (auto intro: cks_hkeep)

lemma free_occurrences_L_cka:
  "cks q s ⟹ (⋀t. cks q t ⟹ Q (Result ()) t) ⟹ free_occurrences_L p ∙ s ?⦃Q⦄"
  unfolding free_occurrences_L_def ms_free_occurrences'_def
  by (rule exec_free_hk[OF cks_sdisj]) (auto intro: cks_hkeep)

lemmas ck_alloc =
  realloc_ints_L_cka free_ints_L_cka
  realloc_crefs_L_cka free_crefs_L_cka
  realloc_reals_L_cka free_reals_L_cka
  realloc_watchers_L_cka free_watchers_L_cka
  realloc_watch_lists_L_cka free_watch_lists_L_cka
  realloc_allocations_L_cka free_allocations_L_cka
  realloc_occurrences_L_cka free_occurrences_L_cka

subsection ‹Stack-allocated locals and state updates›

lemma ck_acquire:
  fixes p :: "'a::mem_type ptr"
  assumes k: "cks q s" and al: "(p, d) ∈ stack_allocs n S TYPE('a) (heap_typing s)"
    and e: "dedicated_heap_MsSolver_C u = dedicated_heap_MsSolver_C s"
       "ghost'state_'' u = ghost'state_'' s" "heap_typing u = d"
  shows "cks q u"
proof -
  have "root_ptr_valid (heap_typing s) q" using k by (simp add: cks_def sdisj_def)
  then have "root_ptr_valid d q"
    by (rule stack_allocs_preserves_root_ptr_valid[OF al, rotated]) simp
  then show ?thesis using k e by (simp add: cks_def sdisj_def)
qed

lemma ck_release:
  fixes p :: "'a::mem_type ptr"
  assumes k: "cks q t" and k0: "cks q s" and al: "(p, d) ∈ stack_allocs n S TYPE('a) (heap_typing s)"
    and e: "dedicated_heap_MsSolver_C u = dedicated_heap_MsSolver_C t"
       "ghost'state_'' u = ghost'state_'' t" "heap_typing u = stack_releases n p (heap_typing t)"
  shows "cks q u"
proof -
  have dj: "{ptr_val p ..+ n * size_of TYPE('a)} ∩ ptr_span q = {}"
    by (rule stack_alloc_sdisj[OF cks_sdisj[OF k0] al])
  have "root_ptr_valid (heap_typing t) q" using k by (simp add: cks_def sdisj_def)
  then have "root_ptr_valid (stack_releases n p (heap_typing t)) q"
    using root_ptr_valid_frame[of q "stack_releases n p (heap_typing t)" "heap_typing t"]
          stack_releases_other[of _ p n "heap_typing t"] dj by blast
  then show ?thesis using k e by (simp add: cks_def sdisj_def)
qed

lemma ck_acq_MsHeap_C: "cks q s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsHeap_C) (heap_typing s) ⟹ cks q (heap_MsHeap_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) ck_acquire) (simp_all add: heap_MsHeap_C.stack_ptr_acquire_def heap_MsHeap_C_map_def fold_keep)
lemma ck_rel_MsHeap_C: "(p, d) ∈ stack_allocs n S TYPE(MsHeap_C) (heap_typing s) ⟹ cks q t ⟹ cks q s ⟹ cks q (heap_MsHeap_C.stack_ptr_release n p t)"
  by (rule ck_release[of q t s p d n S]) (simp_all add: heap_MsHeap_C.stack_ptr_release_def heap_MsHeap_C_map_def fold_keep)

lemma ck_acq_MsArena_C: "cks q s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsArena_C) (heap_typing s) ⟹ cks q (heap_MsArena_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) ck_acquire) (simp_all add: heap_MsArena_C.stack_ptr_acquire_def heap_MsArena_C_map_def fold_keep)
lemma ck_rel_MsArena_C: "(p, d) ∈ stack_allocs n S TYPE(MsArena_C) (heap_typing s) ⟹ cks q t ⟹ cks q s ⟹ cks q (heap_MsArena_C.stack_ptr_release n p t)"
  by (rule ck_release[of q t s p d n S]) (simp_all add: heap_MsArena_C.stack_ptr_release_def heap_MsArena_C_map_def fold_keep)

lemma ck_acq_MsClause_C: "cks q s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsClause_C) (heap_typing s) ⟹ cks q (heap_MsClause_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) ck_acquire) (simp_all add: heap_MsClause_C.stack_ptr_acquire_def heap_MsClause_C_map_def fold_keep)
lemma ck_rel_MsClause_C: "(p, d) ∈ stack_allocs n S TYPE(MsClause_C) (heap_typing s) ⟹ cks q t ⟹ cks q s ⟹ cks q (heap_MsClause_C.stack_ptr_release n p t)"
  by (rule ck_release[of q t s p d n S]) (simp_all add: heap_MsClause_C.stack_ptr_release_def heap_MsClause_C_map_def fold_keep)

lemma ck_acq_MsIntSlot_C: "cks q s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsIntSlot_C) (heap_typing s) ⟹ cks q (heap_MsIntSlot_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) ck_acquire) (simp_all add: heap_MsIntSlot_C.stack_ptr_acquire_def heap_MsIntSlot_C_map_def fold_keep)
lemma ck_rel_MsIntSlot_C: "(p, d) ∈ stack_allocs n S TYPE(MsIntSlot_C) (heap_typing s) ⟹ cks q t ⟹ cks q s ⟹ cks q (heap_MsIntSlot_C.stack_ptr_release n p t)"
  by (rule ck_release[of q t s p d n S]) (simp_all add: heap_MsIntSlot_C.stack_ptr_release_def heap_MsIntSlot_C_map_def fold_keep)

lemma ck_acq_MsWatcher_C: "cks q s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsWatcher_C) (heap_typing s) ⟹ cks q (heap_MsWatcher_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) ck_acquire) (simp_all add: heap_MsWatcher_C.stack_ptr_acquire_def heap_MsWatcher_C_map_def fold_keep)
lemma ck_rel_MsWatcher_C: "(p, d) ∈ stack_allocs n S TYPE(MsWatcher_C) (heap_typing s) ⟹ cks q t ⟹ cks q s ⟹ cks q (heap_MsWatcher_C.stack_ptr_release n p t)"
  by (rule ck_release[of q t s p d n S]) (simp_all add: heap_MsWatcher_C.stack_ptr_release_def heap_MsWatcher_C_map_def fold_keep)

lemma ck_acq_MsRefQueue_C: "cks q s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsRefQueue_C) (heap_typing s) ⟹ cks q (heap_MsRefQueue_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) ck_acquire) (simp_all add: heap_MsRefQueue_C.stack_ptr_acquire_def heap_MsRefQueue_C_map_def fold_keep)
lemma ck_rel_MsRefQueue_C: "(p, d) ∈ stack_allocs n S TYPE(MsRefQueue_C) (heap_typing s) ⟹ cks q t ⟹ cks q s ⟹ cks q (heap_MsRefQueue_C.stack_ptr_release n p t)"
  by (rule ck_release[of q t s p d n S]) (simp_all add: heap_MsRefQueue_C.stack_ptr_release_def heap_MsRefQueue_C_map_def fold_keep)

lemma ck_acq_MsWatchList_C: "cks q s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsWatchList_C) (heap_typing s) ⟹ cks q (heap_MsWatchList_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) ck_acquire) (simp_all add: heap_MsWatchList_C.stack_ptr_acquire_def heap_MsWatchList_C_map_def fold_keep)
lemma ck_rel_MsWatchList_C: "(p, d) ∈ stack_allocs n S TYPE(MsWatchList_C) (heap_typing s) ⟹ cks q t ⟹ cks q s ⟹ cks q (heap_MsWatchList_C.stack_ptr_release n p t)"
  by (rule ck_release[of q t s p d n S]) (simp_all add: heap_MsWatchList_C.stack_ptr_release_def heap_MsWatchList_C_map_def fold_keep)

lemma ck_acq_MsAllocation_C: "cks q s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsAllocation_C) (heap_typing s) ⟹ cks q (heap_MsAllocation_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) ck_acquire) (simp_all add: heap_MsAllocation_C.stack_ptr_acquire_def heap_MsAllocation_C_map_def heap_MsClause_C_map_def heap_MsIntSlot_C_map_def fold_keep)
lemma ck_rel_MsAllocation_C: "(p, d) ∈ stack_allocs n S TYPE(MsAllocation_C) (heap_typing s) ⟹ cks q t ⟹ cks q s ⟹ cks q (heap_MsAllocation_C.stack_ptr_release n p t)"
  by (rule ck_release[of q t s p d n S]) (simp_all add: heap_MsAllocation_C.stack_ptr_release_def heap_MsAllocation_C_map_def heap_MsClause_C_map_def heap_MsIntSlot_C_map_def fold_keep)

lemma ck_acq_MsOccurrence_C: "cks q s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsOccurrence_C) (heap_typing s) ⟹ cks q (heap_MsOccurrence_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) ck_acquire) (simp_all add: heap_MsOccurrence_C.stack_ptr_acquire_def heap_MsOccurrence_C_map_def fold_keep)
lemma ck_rel_MsOccurrence_C: "(p, d) ∈ stack_allocs n S TYPE(MsOccurrence_C) (heap_typing s) ⟹ cks q t ⟹ cks q s ⟹ cks q (heap_MsOccurrence_C.stack_ptr_release n p t)"
  by (rule ck_release[of q t s p d n S]) (simp_all add: heap_MsOccurrence_C.stack_ptr_release_def heap_MsOccurrence_C_map_def fold_keep)

lemma ck_acq_MsWatchListVec_C: "cks q s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsWatchListVec_C) (heap_typing s) ⟹ cks q (heap_MsWatchListVec_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) ck_acquire) (simp_all add: heap_MsWatchListVec_C.stack_ptr_acquire_def heap_MsWatchListVec_C_map_def fold_keep)
lemma ck_rel_MsWatchListVec_C: "(p, d) ∈ stack_allocs n S TYPE(MsWatchListVec_C) (heap_typing s) ⟹ cks q t ⟹ cks q s ⟹ cks q (heap_MsWatchListVec_C.stack_ptr_release n p t)"
  by (rule ck_release[of q t s p d n S]) (simp_all add: heap_MsWatchListVec_C.stack_ptr_release_def heap_MsWatchListVec_C_map_def fold_keep)

lemma ck_acq_MsOccurrenceVec_C: "cks q s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsOccurrenceVec_C) (heap_typing s) ⟹ cks q (heap_MsOccurrenceVec_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) ck_acquire) (simp_all add: heap_MsOccurrenceVec_C.stack_ptr_acquire_def heap_MsOccurrenceVec_C_map_def fold_keep)
lemma ck_rel_MsOccurrenceVec_C: "(p, d) ∈ stack_allocs n S TYPE(MsOccurrenceVec_C) (heap_typing s) ⟹ cks q t ⟹ cks q s ⟹ cks q (heap_MsOccurrenceVec_C.stack_ptr_release n p t)"
  by (rule ck_release[of q t s p d n S]) (simp_all add: heap_MsOccurrenceVec_C.stack_ptr_release_def heap_MsOccurrenceVec_C_map_def fold_keep)

lemma ck_acq_w64: "cks q s ⟹ (p, d) ∈ stack_allocs n S TYPE(64 word) (heap_typing s) ⟹ cks q (heap_w64.stack_ptr_acquire n vs p d s)"
  by (erule (1) ck_acquire) (simp_all add: heap_w64.stack_ptr_acquire_def fold_keep)
lemma ck_rel_w64: "(p, d) ∈ stack_allocs n S TYPE(64 word) (heap_typing s) ⟹ cks q t ⟹ cks q s ⟹ cks q (heap_w64.stack_ptr_release n p t)"
  by (rule ck_release[of q t s p d n S]) (simp_all add: heap_w64.stack_ptr_release_def fold_keep)

lemma ck_acq_w32: "cks q s ⟹ (p, d) ∈ stack_allocs n S TYPE(32 word) (heap_typing s) ⟹ cks q (heap_w32.stack_ptr_acquire n vs p d s)"
  by (erule (1) ck_acquire) (simp_all add: heap_w32.stack_ptr_acquire_def fold_keep)
lemma ck_rel_w32: "(p, d) ∈ stack_allocs n S TYPE(32 word) (heap_typing s) ⟹ cks q t ⟹ cks q s ⟹ cks q (heap_w32.stack_ptr_release n p t)"
  by (rule ck_release[of q t s p d n S]) (simp_all add: heap_w32.stack_ptr_release_def fold_keep)

lemma ck_acq_w8: "cks q s ⟹ (p, d) ∈ stack_allocs n S TYPE(8 word) (heap_typing s) ⟹ cks q (heap_w8.stack_ptr_acquire n vs p d s)"
  by (erule (1) ck_acquire) (simp_all add: heap_w8.stack_ptr_acquire_def fold_keep)
lemma ck_rel_w8: "(p, d) ∈ stack_allocs n S TYPE(8 word) (heap_typing s) ⟹ cks q t ⟹ cks q s ⟹ cks q (heap_w8.stack_ptr_release n p t)"
  by (rule ck_release[of q t s p d n S]) (simp_all add: heap_w8.stack_ptr_release_def fold_keep)

lemma ck_acq_w32_ptr: "cks q s ⟹ (p, d) ∈ stack_allocs n S TYPE(32 word ptr) (heap_typing s) ⟹ cks q (heap_w32'ptr.stack_ptr_acquire n vs p d s)"
  by (erule (1) ck_acquire) (simp_all add: heap_w32'ptr.stack_ptr_acquire_def fold_keep)
lemma ck_rel_w32_ptr: "(p, d) ∈ stack_allocs n S TYPE(32 word ptr) (heap_typing s) ⟹ cks q t ⟹ cks q s ⟹ cks q (heap_w32'ptr.stack_ptr_release n p t)"
  by (rule ck_release[of q t s p d n S]) (simp_all add: heap_w32'ptr.stack_ptr_release_def fold_keep)

lemma ck_acq_MsReal_C_ptr: "cks q s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsReal_C ptr) (heap_typing s) ⟹ cks q (heap_MsReal_C'ptr.stack_ptr_acquire n vs p d s)"
  by (erule (1) ck_acquire) (simp_all add: heap_MsReal_C'ptr.stack_ptr_acquire_def fold_keep)
lemma ck_rel_MsReal_C_ptr: "(p, d) ∈ stack_allocs n S TYPE(MsReal_C ptr) (heap_typing s) ⟹ cks q t ⟹ cks q s ⟹ cks q (heap_MsReal_C'ptr.stack_ptr_release n p t)"
  by (rule ck_release[of q t s p d n S]) (simp_all add: heap_MsReal_C'ptr.stack_ptr_release_def fold_keep)

lemma ck_acq_unit_ptr: "cks q s ⟹ (p, d) ∈ stack_allocs n S TYPE(unit ptr) (heap_typing s) ⟹ cks q (heap_unit'ptr.stack_ptr_acquire n vs p d s)"
  by (erule (1) ck_acquire) (simp_all add: heap_unit'ptr.stack_ptr_acquire_def fold_keep)
lemma ck_rel_unit_ptr: "(p, d) ∈ stack_allocs n S TYPE(unit ptr) (heap_typing s) ⟹ cks q t ⟹ cks q s ⟹ cks q (heap_unit'ptr.stack_ptr_release n p t)"
  by (rule ck_release[of q t s p d n S]) (simp_all add: heap_unit'ptr.stack_ptr_release_def fold_keep)

lemma ck_acq_MsArena_C_ptr: "cks q s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsArena_C ptr) (heap_typing s) ⟹ cks q (heap_MsArena_C'ptr.stack_ptr_acquire n vs p d s)"
  by (erule (1) ck_acquire) (simp_all add: heap_MsArena_C'ptr.stack_ptr_acquire_def fold_keep)
lemma ck_rel_MsArena_C_ptr: "(p, d) ∈ stack_allocs n S TYPE(MsArena_C ptr) (heap_typing s) ⟹ cks q t ⟹ cks q s ⟹ cks q (heap_MsArena_C'ptr.stack_ptr_release n p t)"
  by (rule ck_release[of q t s p d n S]) (simp_all add: heap_MsArena_C'ptr.stack_ptr_release_def fold_keep)

lemma ck_acq_MsWatcher_C_ptr: "cks q s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsWatcher_C ptr) (heap_typing s) ⟹ cks q (heap_MsWatcher_C'ptr.stack_ptr_acquire n vs p d s)"
  by (erule (1) ck_acquire) (simp_all add: heap_MsWatcher_C'ptr.stack_ptr_acquire_def fold_keep)
lemma ck_rel_MsWatcher_C_ptr: "(p, d) ∈ stack_allocs n S TYPE(MsWatcher_C ptr) (heap_typing s) ⟹ cks q t ⟹ cks q s ⟹ cks q (heap_MsWatcher_C'ptr.stack_ptr_release n p t)"
  by (rule ck_release[of q t s p d n S]) (simp_all add: heap_MsWatcher_C'ptr.stack_ptr_release_def fold_keep)

lemma ck_acq_MsWatchList_C_ptr: "cks q s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsWatchList_C ptr) (heap_typing s) ⟹ cks q (heap_MsWatchList_C'ptr.stack_ptr_acquire n vs p d s)"
  by (erule (1) ck_acquire) (simp_all add: heap_MsWatchList_C'ptr.stack_ptr_acquire_def fold_keep)
lemma ck_rel_MsWatchList_C_ptr: "(p, d) ∈ stack_allocs n S TYPE(MsWatchList_C ptr) (heap_typing s) ⟹ cks q t ⟹ cks q s ⟹ cks q (heap_MsWatchList_C'ptr.stack_ptr_release n p t)"
  by (rule ck_release[of q t s p d n S]) (simp_all add: heap_MsWatchList_C'ptr.stack_ptr_release_def fold_keep)

lemma ck_acq_MsAllocation_C_ptr: "cks q s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsAllocation_C ptr) (heap_typing s) ⟹ cks q (heap_MsAllocation_C'ptr.stack_ptr_acquire n vs p d s)"
  by (erule (1) ck_acquire) (simp_all add: heap_MsAllocation_C'ptr.stack_ptr_acquire_def fold_keep)
lemma ck_rel_MsAllocation_C_ptr: "(p, d) ∈ stack_allocs n S TYPE(MsAllocation_C ptr) (heap_typing s) ⟹ cks q t ⟹ cks q s ⟹ cks q (heap_MsAllocation_C'ptr.stack_ptr_release n p t)"
  by (rule ck_release[of q t s p d n S]) (simp_all add: heap_MsAllocation_C'ptr.stack_ptr_release_def fold_keep)

lemma ck_acq_MsOccurrence_C_ptr: "cks q s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsOccurrence_C ptr) (heap_typing s) ⟹ cks q (heap_MsOccurrence_C'ptr.stack_ptr_acquire n vs p d s)"
  by (erule (1) ck_acquire) (simp_all add: heap_MsOccurrence_C'ptr.stack_ptr_acquire_def fold_keep)
lemma ck_rel_MsOccurrence_C_ptr: "(p, d) ∈ stack_allocs n S TYPE(MsOccurrence_C ptr) (heap_typing s) ⟹ cks q t ⟹ cks q s ⟹ cks q (heap_MsOccurrence_C'ptr.stack_ptr_release n p t)"
  by (rule ck_release[of q t s p d n S]) (simp_all add: heap_MsOccurrence_C'ptr.stack_ptr_release_def fold_keep)

lemma ck_acq_MsLit_C: "cks q s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsLit_C) (heap_typing s) ⟹ cks q (heap_MsLit_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) ck_acquire) (simp_all add: heap_MsLit_C.stack_ptr_acquire_def fold_keep)
lemma ck_rel_MsLit_C: "(p, d) ∈ stack_allocs n S TYPE(MsLit_C) (heap_typing s) ⟹ cks q t ⟹ cks q s ⟹ cks q (heap_MsLit_C.stack_ptr_release n p t)"
  by (rule ck_release[of q t s p d n S]) (simp_all add: heap_MsLit_C.stack_ptr_release_def fold_keep)

lemma ck_acq_MsReal_C: "cks q s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsReal_C) (heap_typing s) ⟹ cks q (heap_MsReal_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) ck_acquire) (simp_all add: heap_MsReal_C.stack_ptr_acquire_def fold_keep)
lemma ck_rel_MsReal_C: "(p, d) ∈ stack_allocs n S TYPE(MsReal_C) (heap_typing s) ⟹ cks q t ⟹ cks q s ⟹ cks q (heap_MsReal_C.stack_ptr_release n p t)"
  by (rule ck_release[of q t s p d n S]) (simp_all add: heap_MsReal_C.stack_ptr_release_def fold_keep)

lemma ck_acq_MsLbool_C: "cks q s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsLbool_C) (heap_typing s) ⟹ cks q (heap_MsLbool_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) ck_acquire) (simp_all add: heap_MsLbool_C.stack_ptr_acquire_def fold_keep)
lemma ck_rel_MsLbool_C: "(p, d) ∈ stack_allocs n S TYPE(MsLbool_C) (heap_typing s) ⟹ cks q t ⟹ cks q s ⟹ cks q (heap_MsLbool_C.stack_ptr_release n p t)"
  by (rule ck_release[of q t s p d n S]) (simp_all add: heap_MsLbool_C.stack_ptr_release_def fold_keep)

lemma ck_acq_MsRealF_C: "cks q s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsRealF_C) (heap_typing s) ⟹ cks q (heap_MsRealF_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) ck_acquire) (simp_all add: heap_MsRealF_C.stack_ptr_acquire_def fold_keep)
lemma ck_rel_MsRealF_C: "(p, d) ∈ stack_allocs n S TYPE(MsRealF_C) (heap_typing s) ⟹ cks q t ⟹ cks q s ⟹ cks q (heap_MsRealF_C.stack_ptr_release n p t)"
  by (rule ck_release[of q t s p d n S]) (simp_all add: heap_MsRealF_C.stack_ptr_release_def fold_keep)

lemma ck_acq_MsIntVec_C: "cks q s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsIntVec_C) (heap_typing s) ⟹ cks q (heap_MsIntVec_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) ck_acquire) (simp_all add: heap_MsIntVec_C.stack_ptr_acquire_def fold_keep)
lemma ck_rel_MsIntVec_C: "(p, d) ∈ stack_allocs n S TYPE(MsIntVec_C) (heap_typing s) ⟹ cks q t ⟹ cks q s ⟹ cks q (heap_MsIntVec_C.stack_ptr_release n p t)"
  by (rule ck_release[of q t s p d n S]) (simp_all add: heap_MsIntVec_C.stack_ptr_release_def fold_keep)

lemma ck_acq_MsCRefVec_C: "cks q s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsCRefVec_C) (heap_typing s) ⟹ cks q (heap_MsCRefVec_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) ck_acquire) (simp_all add: heap_MsCRefVec_C.stack_ptr_acquire_def fold_keep)
lemma ck_rel_MsCRefVec_C: "(p, d) ∈ stack_allocs n S TYPE(MsCRefVec_C) (heap_typing s) ⟹ cks q t ⟹ cks q s ⟹ cks q (heap_MsCRefVec_C.stack_ptr_release n p t)"
  by (rule ck_release[of q t s p d n S]) (simp_all add: heap_MsCRefVec_C.stack_ptr_release_def fold_keep)

lemma ck_acq_MsRealVec_C: "cks q s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsRealVec_C) (heap_typing s) ⟹ cks q (heap_MsRealVec_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) ck_acquire) (simp_all add: heap_MsRealVec_C.stack_ptr_acquire_def fold_keep)
lemma ck_rel_MsRealVec_C: "(p, d) ∈ stack_allocs n S TYPE(MsRealVec_C) (heap_typing s) ⟹ cks q t ⟹ cks q s ⟹ cks q (heap_MsRealVec_C.stack_ptr_release n p t)"
  by (rule ck_release[of q t s p d n S]) (simp_all add: heap_MsRealVec_C.stack_ptr_release_def fold_keep)

lemma ck_acq_MsWatcherVec_C: "cks q s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsWatcherVec_C) (heap_typing s) ⟹ cks q (heap_MsWatcherVec_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) ck_acquire) (simp_all add: heap_MsWatcherVec_C.stack_ptr_acquire_def fold_keep)
lemma ck_rel_MsWatcherVec_C: "(p, d) ∈ stack_allocs n S TYPE(MsWatcherVec_C) (heap_typing s) ⟹ cks q t ⟹ cks q s ⟹ cks q (heap_MsWatcherVec_C.stack_ptr_release n p t)"
  by (rule ck_release[of q t s p d n S]) (simp_all add: heap_MsWatcherVec_C.stack_ptr_release_def fold_keep)

lemma ck_acq_MsClause_C_extra_C_struct: "cks q s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsClause_C'extra_C'struct) (heap_typing s) ⟹ cks q (heap_MsClause_C'extra_C'struct.stack_ptr_acquire n vs p d s)"
  by (erule (1) ck_acquire) (simp_all add: heap_MsClause_C'extra_C'struct.stack_ptr_acquire_def fold_keep)
lemma ck_rel_MsClause_C_extra_C_struct: "(p, d) ∈ stack_allocs n S TYPE(MsClause_C'extra_C'struct) (heap_typing s) ⟹ cks q t ⟹ cks q s ⟹ cks q (heap_MsClause_C'extra_C'struct.stack_ptr_release n p t)"
  by (rule ck_release[of q t s p d n S]) (simp_all add: heap_MsClause_C'extra_C'struct.stack_ptr_release_def fold_keep)

lemma ck_acq_s64: "cks q s ⟹ (p, d) ∈ stack_allocs n S TYPE(64 signed word) (heap_typing s) ⟹ cks q (heap_s64.stack_ptr_acquire n vs p d s)"
  by (erule (1) ck_acquire) (simp_all add: heap_s64.stack_ptr_acquire_def fold_keep)
lemma ck_rel_s64: "(p, d) ∈ stack_allocs n S TYPE(64 signed word) (heap_typing s) ⟹ cks q t ⟹ cks q s ⟹ cks q (heap_s64.stack_ptr_release n p t)"
  by (rule ck_release[of q t s p d n S]) (simp_all add: heap_s64.stack_ptr_release_def fold_keep)

lemma ck_acq_s32: "cks q s ⟹ (p, d) ∈ stack_allocs n S TYPE(32 signed word) (heap_typing s) ⟹ cks q (heap_s32.stack_ptr_acquire n vs p d s)"
  by (erule (1) ck_acquire) (simp_all add: heap_s32.stack_ptr_acquire_def fold_keep)
lemma ck_rel_s32: "(p, d) ∈ stack_allocs n S TYPE(32 signed word) (heap_typing s) ⟹ cks q t ⟹ cks q s ⟹ cks q (heap_s32.stack_ptr_release n p t)"
  by (rule ck_release[of q t s p d n S]) (simp_all add: heap_s32.stack_ptr_release_def fold_keep)

lemma ck_acq_s32_ptr: "cks q s ⟹ (p, d) ∈ stack_allocs n S TYPE(32 signed word ptr) (heap_typing s) ⟹ cks q (heap_s32'ptr.stack_ptr_acquire n vs p d s)"
  by (erule (1) ck_acquire) (simp_all add: heap_s32'ptr.stack_ptr_acquire_def fold_keep)
lemma ck_rel_s32_ptr: "(p, d) ∈ stack_allocs n S TYPE(32 signed word ptr) (heap_typing s) ⟹ cks q t ⟹ cks q s ⟹ cks q (heap_s32'ptr.stack_ptr_release n p t)"
  by (rule ck_release[of q t s p d n S]) (simp_all add: heap_s32'ptr.stack_ptr_release_def fold_keep)

lemmas ck_acq = ck_acq_MsHeap_C ck_acq_MsArena_C ck_acq_MsClause_C ck_acq_MsIntSlot_C ck_acq_MsWatcher_C ck_acq_MsRefQueue_C ck_acq_MsWatchList_C ck_acq_MsAllocation_C ck_acq_MsOccurrence_C ck_acq_MsWatchListVec_C ck_acq_MsOccurrenceVec_C ck_acq_w64 ck_acq_w32 ck_acq_w8 ck_acq_w32_ptr ck_acq_MsReal_C_ptr ck_acq_unit_ptr ck_acq_MsArena_C_ptr ck_acq_MsWatcher_C_ptr ck_acq_MsWatchList_C_ptr ck_acq_MsAllocation_C_ptr ck_acq_MsOccurrence_C_ptr ck_acq_MsLit_C ck_acq_MsReal_C ck_acq_MsLbool_C ck_acq_MsRealF_C ck_acq_MsIntVec_C ck_acq_MsCRefVec_C ck_acq_MsRealVec_C ck_acq_MsWatcherVec_C ck_acq_MsClause_C_extra_C_struct ck_acq_s64 ck_acq_s32 ck_acq_s32_ptr
lemmas ck_rel = ck_rel_MsHeap_C ck_rel_MsArena_C ck_rel_MsClause_C ck_rel_MsIntSlot_C ck_rel_MsWatcher_C ck_rel_MsRefQueue_C ck_rel_MsWatchList_C ck_rel_MsAllocation_C ck_rel_MsOccurrence_C ck_rel_MsWatchListVec_C ck_rel_MsOccurrenceVec_C ck_rel_w64 ck_rel_w32 ck_rel_w8 ck_rel_w32_ptr ck_rel_MsReal_C_ptr ck_rel_unit_ptr ck_rel_MsArena_C_ptr ck_rel_MsWatcher_C_ptr ck_rel_MsWatchList_C_ptr ck_rel_MsAllocation_C_ptr ck_rel_MsOccurrence_C_ptr ck_rel_MsLit_C ck_rel_MsReal_C ck_rel_MsLbool_C ck_rel_MsRealF_C ck_rel_MsIntVec_C ck_rel_MsCRefVec_C ck_rel_MsRealVec_C ck_rel_MsWatcherVec_C ck_rel_MsClause_C_extra_C_struct ck_rel_s64 ck_rel_s32 ck_rel_s32_ptr

lemma ck_upd:
  "cks q (heap_w64_update g0 t) = cks q t"
  "cks q (heap_w32_update g1 t) = cks q t"
  "cks q (heap_w8_update g2 t) = cks q t"
  "cks q (heap_w32'ptr_update g3 t) = cks q t"
  "cks q (heap_MsReal_C'ptr_update g4 t) = cks q t"
  "cks q (heap_unit'ptr_update g5 t) = cks q t"
  "cks q (heap_MsArena_C'ptr_update g6 t) = cks q t"
  "cks q (heap_MsWatcher_C'ptr_update g7 t) = cks q t"
  "cks q (heap_MsWatchList_C'ptr_update g8 t) = cks q t"
  "cks q (heap_MsAllocation_C'ptr_update g9 t) = cks q t"
  "cks q (heap_MsLit_C_update g10 t) = cks q t"
  "cks q (heap_MsReal_C_update g11 t) = cks q t"
  "cks q (heap_MsLbool_C_update g12 t) = cks q t"
  "cks q (heap_MsRealF_C_update g13 t) = cks q t"
  "cks q (heap_MsIntVec_C_update g14 t) = cks q t"
  "cks q (heap_MsCRefVec_C_update g15 t) = cks q t"
  "cks q (heap_MsRealVec_C_update g16 t) = cks q t"
  "cks q (heap_MsWatcherVec_C_update g17 t) = cks q t"
  "cks q (heap_MsClause_C'extra_C'struct_update g18 t) = cks q t"
  "cks q (heap_MsOccurrence_C'ptr_update g19 t) = cks q t"
  "cks q (dedicated_heap_MsClause_C_update g20 t) = cks q t"
  "cks q (dedicated_heap_MsAllocation_C_update g21 t) = cks q t"
  "cks q (dedicated_heap_MsWatchList_C_update g22 t) = cks q t"
  "cks q (dedicated_heap_MsRefQueue_C_update g23 t) = cks q t"
  "cks q (dedicated_heap_MsWatcher_C_update g24 t) = cks q t"
  "cks q (dedicated_heap_MsWatchListVec_C_update g25 t) = cks q t"
  "cks q (dedicated_heap_MsArena_C_update g26 t) = cks q t"
  "cks q (dedicated_heap_MsHeap_C_update g27 t) = cks q t"
  "cks q (dedicated_heap_MsOccurrenceVec_C_update g29 t) = cks q t"
  "cks q (dedicated_heap_MsOccurrence_C_update g30 t) = cks q t"
  "cks q (dedicated_heap_MsSimpSolver_C_update g31 t) = cks q t"
  "cks q (heap_MsIntSlot_C_map p0 h0 t) = cks q t"
  "cks q (heap_MsOccurrenceVec_C_map p1 h1 t) = cks q t"
  "cks q (heap_MsOccurrence_C_map p2 h2 t) = cks q t"
  "cks q (heap_MsWatchListVec_C_map p3 h3 t) = cks q t"
  "cks q (heap_MsArena_C_map p4 h4 t) = cks q t"
  "cks q (heap_MsClause_C_map p5 h5 t) = cks q t"
  "cks q (heap_MsAllocation_C_map p6 h6 t) = cks q t"
  "cks q (heap_MsRefQueue_C_map p7 h7 t) = cks q t"
  "cks q (heap_MsWatchList_C_map p8 h8 t) = cks q t"
  "cks q (heap_MsWatcher_C_map p9 h9 t) = cks q t"
  "cks q (heap_MsHeap_C_map p10 h10 t) = cks q t"
  by (simp_all add: cks_def sdisj_def heap_MsIntSlot_C_map_def heap_MsOccurrenceVec_C_map_def
      heap_MsOccurrence_C_map_def heap_MsWatchListVec_C_map_def heap_MsArena_C_map_def
      heap_MsClause_C_map_def heap_MsAllocation_C_map_def heap_MsRefQueue_C_map_def
      heap_MsWatchList_C_map_def heap_MsWatcher_C_map_def heap_MsHeap_C_map_def)

lemma ck_solver_map:
  assumes k: "cks q t"
    and h1: "MsSolver_C.collect_hook_C (f (heap_MsSolver_C t p)) = MsSolver_C.collect_hook_C (heap_MsSolver_C t p)"
    and h2: "MsSolver_C.collect_context_C (f (heap_MsSolver_C t p)) = MsSolver_C.collect_context_C (heap_MsSolver_C t p)"
  shows "cks q (heap_MsSolver_C_map p f t)"
proof -
  have sd: "sdisj q (heap_MsSolver_C_map p f t)"
    using cks_sdisj[OF k] by (simp add: sdisj_def heap_MsSolver_C_map_def)
  show ?thesis
  proof (cases "p = bp q")
    case True
    have "bhk q (heap_MsSolver_C_map p f t) = bhk q t"
      using True h1 h2 by simp
    then show ?thesis by (rule cks_bhk[OF k sd])
  next
    case False
    have "bhk q (heap_MsSolver_C_map p f t) = bhk q t"
      using False unfolding bhk_def heap_MsSolver_C_map_def
      by (simp add: upd_fun_def heap_MsHeap_C_map_def heap_MsWatchListVec_C_map_def heap_MsArena_C_map_def)
    then show ?thesis by (rule cks_bhk[OF k sd])
  qed
qed

lemma ck_simp_map:
  assumes k: "cks q t"
    and h1: "MsSolver_C.collect_hook_C (base_C (f (heap_MsSimpSolver_C t r))) = MsSolver_C.collect_hook_C (base_C (heap_MsSimpSolver_C t r))"
    and h2: "MsSolver_C.collect_context_C (base_C (f (heap_MsSimpSolver_C t r))) = MsSolver_C.collect_context_C (base_C (heap_MsSimpSolver_C t r))"
  shows "cks q (heap_MsSimpSolver_C_map r f t)"
  unfolding heap_MsSimpSolver_C_map_def ck_upd
  by (rule ck_solver_map) (use k h1 h2 in ‹simp_all add: ck_upd simp_heap_base›)

lemma cks_cong:
  "cks q t ⟹ dedicated_heap_MsSolver_C u = dedicated_heap_MsSolver_C t ⟹
   heap_typing u = heap_typing t ⟹ ghost'state_'' u = ghost'state_'' t ⟹ cks q u"
  by (simp add: cks_def sdisj_def)

lemma ck_field_simps:
  "MsSolver_C.collect_hook_C (MsSolver_C.ok_C_update f01 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.ok_C_update f01 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.failed_C_update f02 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.failed_C_update f02 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.arena_C_update f03 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.arena_C_update f03 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.assigns_C_update f04 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.assigns_C_update f04 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.polarity_C_update f05 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.polarity_C_update f05 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.decision_C_update f06 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.decision_C_update f06 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.seen_C_update f07 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.seen_C_update f07 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.levels_C_update f08 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.levels_C_update f08 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.trail_C_update f09 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.trail_C_update f09 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.trail_lim_C_update f10 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.trail_lim_C_update f10 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.dirties_C_update f11 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.dirties_C_update f11 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.analyze_stack_C_update f12 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.analyze_stack_C_update f12 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.analyze_toclear_C_update f13 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.analyze_toclear_C_update f13 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.assumptions_C_update f14 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.assumptions_C_update f14 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.conflict_C_update f15 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.conflict_C_update f15 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.model_C_update f16 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.model_C_update f16 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.add_tmp_C_update f17 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.add_tmp_C_update f17 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.reasons_C_update f18 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.reasons_C_update f18 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.activity_C_update f19 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.activity_C_update f19 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.watches_C_update f20 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.watches_C_update f20 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.clauses_C_update f21 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.clauses_C_update f21 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.learnts_C_update f22 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.learnts_C_update f22 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.order_heap_C_update f23 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.order_heap_C_update f23 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.qhead_C_update f24 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.qhead_C_update f24 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.var_inc_C_update f25 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.var_inc_C_update f25 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.var_decay_C_update f26 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.var_decay_C_update f26 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.random_seed_C_update f27 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.random_seed_C_update f27 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.random_var_freq_C_update f28 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.random_var_freq_C_update f28 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.cla_inc_C_update f29 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.cla_inc_C_update f29 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.clause_decay_C_update f30 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.clause_decay_C_update f30 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.garbage_frac_C_update f31 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.garbage_frac_C_update f31 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.max_learnts_C_update f32 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.max_learnts_C_update f32 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.learntsize_factor_C_update f33 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.learntsize_factor_C_update f33 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.learntsize_inc_C_update f34 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.learntsize_inc_C_update f34 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.learntsize_adjust_confl_C_update f35 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.learntsize_adjust_confl_C_update f35 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.learntsize_adjust_inc_C_update f36 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.learntsize_adjust_inc_C_update f36 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.progress_estimate_C_update f37 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.progress_estimate_C_update f37 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.restart_inc_C_update f38 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.restart_inc_C_update f38 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.rnd_pol_C_update f39 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.rnd_pol_C_update f39 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.rnd_init_act_C_update f40 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.rnd_init_act_C_update f40 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.phase_saving_C_update f41 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.phase_saving_C_update f41 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.ccmin_mode_C_update f42 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.ccmin_mode_C_update f42 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.simpDB_assigns_C_update f43 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.simpDB_assigns_C_update f43 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.learntsize_adjust_cnt_C_update f44 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.learntsize_adjust_cnt_C_update f44 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.learntsize_adjust_start_confl_C_update f45 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.learntsize_adjust_start_confl_C_update f45 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.restart_first_C_update f46 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.restart_first_C_update f46 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.luby_restart_C_update f47 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.luby_restart_C_update f47 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.remove_satisfied_C_update f48 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.remove_satisfied_C_update f48 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.dec_vars_C_update f49 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.dec_vars_C_update f49 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.decisions_C_update f50 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.decisions_C_update f50 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.rnd_decisions_C_update f51 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.rnd_decisions_C_update f51 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.propagations_C_update f52 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.propagations_C_update f52 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.clauses_literals_C_update f53 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.clauses_literals_C_update f53 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.learnts_literals_C_update f54 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.learnts_literals_C_update f54 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.max_literals_C_update f55 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.max_literals_C_update f55 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.tot_literals_C_update f56 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.tot_literals_C_update f56 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.conflicts_C_update f57 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.conflicts_C_update f57 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.starts_C_update f58 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.starts_C_update f58 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.solves_C_update f59 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.solves_C_update f59 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.simpDB_props_C_update f60 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.simpDB_props_C_update f60 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.conflict_budget_C_update f61 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.conflict_budget_C_update f61 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.propagation_budget_C_update f62 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.propagation_budget_C_update f62 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.asynch_interrupt_C_update f63 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.asynch_interrupt_C_update f63 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.verbosity_C_update f64 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.verbosity_C_update f64 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.interrupt_hook_C_update f65 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.interrupt_hook_C_update f65 r) = MsSolver_C.collect_context_C r"
  "MsSolver_C.collect_hook_C (MsSolver_C.interrupt_context_C_update f66 r) = MsSolver_C.collect_hook_C r"
  "MsSolver_C.collect_context_C (MsSolver_C.interrupt_context_C_update f66 r) = MsSolver_C.collect_context_C r"
  "base_C (MsSimpSolver_C.frozen_C_update g01 x) = base_C x"
  "base_C (MsSimpSolver_C.eliminated_C_update g02 x) = base_C x"
  "base_C (MsSimpSolver_C.touched_C_update g03 x) = base_C x"
  "base_C (MsSimpSolver_C.n_occ_C_update g04 x) = base_C x"
  "base_C (MsSimpSolver_C.dirty_occ_C_update g05 x) = base_C x"
  "base_C (MsSimpSolver_C.occurs_C_update g06 x) = base_C x"
  "base_C (MsSimpSolver_C.elimclauses_C_update g07 x) = base_C x"
  "base_C (MsSimpSolver_C.subsumption_C_update g08 x) = base_C x"
  "base_C (MsSimpSolver_C.elim_heap_C_update g09 x) = base_C x"
  "base_C (MsSimpSolver_C.bwdsub_tmpunit_C_update g10 x) = base_C x"
  "base_C (MsSimpSolver_C.elimorder_C_update g11 x) = base_C x"
  "base_C (MsSimpSolver_C.bwdsub_assigns_C_update g12 x) = base_C x"
  "base_C (MsSimpSolver_C.n_touched_C_update g13 x) = base_C x"
  "base_C (MsSimpSolver_C.grow_C_update g14 x) = base_C x"
  "base_C (MsSimpSolver_C.clause_lim_C_update g15 x) = base_C x"
  "base_C (MsSimpSolver_C.subsumption_lim_C_update g16 x) = base_C x"
  "base_C (MsSimpSolver_C.merges_C_update g17 x) = base_C x"
  "base_C (MsSimpSolver_C.asymm_lits_C_update g18 x) = base_C x"
  "base_C (MsSimpSolver_C.eliminated_vars_C_update g19 x) = base_C x"
  "base_C (MsSimpSolver_C.simp_garbage_frac_C_update g20 x) = base_C x"
  "base_C (MsSimpSolver_C.use_simplification_C_update g21 x) = base_C x"
  "base_C (MsSimpSolver_C.use_asymm_C_update g22 x) = base_C x"
  "base_C (MsSimpSolver_C.use_rcheck_C_update g23 x) = base_C x"
  "base_C (MsSimpSolver_C.use_elim_C_update g24 x) = base_C x"
  by simp_all

lemma collect_hook_comp:
  "MsSolver_C.collect_hook_C (heap_MsSolver_C s p) = MsSolver_C.collect_hook_C (dedicated_heap_MsSolver_C s p)"
  "MsSolver_C.collect_context_C (heap_MsSolver_C s p) = MsSolver_C.collect_context_C (dedicated_heap_MsSolver_C s p)"
  "base_C (heap_MsSimpSolver_C s r) = heap_MsSolver_C s (bp r)"
  by (simp_all add: heap_MsSolver_C_def simp_heap_base)

lemma ded_solver_upd:
  "dedicated_heap_MsSolver_C (heap_w64_update g0 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (heap_w32_update g1 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (heap_w8_update g2 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (heap_w32'ptr_update g3 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (heap_MsReal_C'ptr_update g4 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (heap_unit'ptr_update g5 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (heap_MsArena_C'ptr_update g6 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (heap_MsWatcher_C'ptr_update g7 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (heap_MsWatchList_C'ptr_update g8 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (heap_MsAllocation_C'ptr_update g9 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (heap_MsLit_C_update g10 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (heap_MsReal_C_update g11 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (heap_MsLbool_C_update g12 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (heap_MsRealF_C_update g13 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (heap_MsIntVec_C_update g14 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (heap_MsCRefVec_C_update g15 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (heap_MsRealVec_C_update g16 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (heap_MsWatcherVec_C_update g17 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (heap_MsClause_C'extra_C'struct_update g18 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (heap_MsOccurrence_C'ptr_update g19 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (dedicated_heap_MsClause_C_update g20 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (dedicated_heap_MsAllocation_C_update g21 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (dedicated_heap_MsWatchList_C_update g22 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (dedicated_heap_MsRefQueue_C_update g23 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (dedicated_heap_MsWatcher_C_update g24 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (dedicated_heap_MsWatchListVec_C_update g25 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (dedicated_heap_MsArena_C_update g26 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (dedicated_heap_MsHeap_C_update g27 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (dedicated_heap_MsOccurrenceVec_C_update g29 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (dedicated_heap_MsOccurrence_C_update g30 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (dedicated_heap_MsSimpSolver_C_update g31 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (heap_MsIntSlot_C_map p0 h0 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (heap_MsOccurrenceVec_C_map p1 h1 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (heap_MsOccurrence_C_map p2 h2 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (heap_MsWatchListVec_C_map p3 h3 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (heap_MsArena_C_map p4 h4 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (heap_MsClause_C_map p5 h5 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (heap_MsAllocation_C_map p6 h6 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (heap_MsRefQueue_C_map p7 h7 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (heap_MsWatchList_C_map p8 h8 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (heap_MsWatcher_C_map p9 h9 t) = dedicated_heap_MsSolver_C t"
  "dedicated_heap_MsSolver_C (heap_MsHeap_C_map p10 h10 t) = dedicated_heap_MsSolver_C t"
  by (simp_all add: heap_MsIntSlot_C_map_def heap_MsOccurrenceVec_C_map_def
      heap_MsOccurrence_C_map_def heap_MsWatchListVec_C_map_def heap_MsArena_C_map_def
      heap_MsClause_C_map_def heap_MsAllocation_C_map_def heap_MsRefQueue_C_map_def
      heap_MsWatchList_C_map_def heap_MsWatcher_C_map_def heap_MsHeap_C_map_def)

lemma ded_solver_map_sel1:
  "MsSolver_C.collect_hook_C (dedicated_heap_MsSolver_C (heap_MsSolver_C_map p' g t) p) =
   (if p = p' then MsSolver_C.collect_hook_C (g (heap_MsSolver_C t p')) else MsSolver_C.collect_hook_C (dedicated_heap_MsSolver_C t p))"
  "MsSolver_C.collect_context_C (dedicated_heap_MsSolver_C (heap_MsSolver_C_map p' g t) p) =
   (if p = p' then MsSolver_C.collect_context_C (g (heap_MsSolver_C t p')) else MsSolver_C.collect_context_C (dedicated_heap_MsSolver_C t p))"
  subgoal
    apply (cases "p = p'")
     apply (simp only: if_True, subst collect_hook_comp(1)[symmetric], simp)
    apply (simp add: heap_MsSolver_C_map_def ded_solver_upd upd_fun_def)
    done
  subgoal
    apply (cases "p = p'")
     apply (simp only: if_True, subst collect_hook_comp(2)[symmetric], simp)
    apply (simp add: heap_MsSolver_C_map_def ded_solver_upd upd_fun_def)
    done
  done

lemma ded_solver_map_sel2:
  "MsSolver_C.collect_hook_C (dedicated_heap_MsSolver_C (heap_MsSimpSolver_C_map r' h t) p) =
   (if p = bp r' then MsSolver_C.collect_hook_C (base_C (h (heap_MsSimpSolver_C t r'))) else MsSolver_C.collect_hook_C (dedicated_heap_MsSolver_C t p))"
  "MsSolver_C.collect_context_C (dedicated_heap_MsSolver_C (heap_MsSimpSolver_C_map r' h t) p) =
   (if p = bp r' then MsSolver_C.collect_context_C (base_C (h (heap_MsSimpSolver_C t r'))) else MsSolver_C.collect_context_C (dedicated_heap_MsSolver_C t p))"
  unfolding heap_MsSimpSolver_C_map_def ded_solver_upd simp_heap_base
  by (simp_all add: ded_solver_map_sel1)

lemmas ck_updI = ck_upd[THEN iffD2]
lemmas ck_sel_simps = ck_field_simps collect_hook_comp ded_solver_upd ded_solver_map_sel1 ded_solver_map_sel2
  o_apply id_apply Let_def if_True if_False
  if_distrib[of MsSolver_C.collect_hook_C] if_distrib[of MsSolver_C.collect_context_C]
  if_distrib[of base_C] if_cancel simp_thms

method ck_eq = (simp (no_asm) only: ck_sel_simps; fail)

method ck = (assumption |
  (rule ck_updI, (ck)[1]) |
  (rule ck_acq, (ck)[1], (assumption | (simp; fail))) |
  (rule ck_rel, (assumption | (simp; fail)), (ck)[1], (ck)[1]) |
  (rule ck_solver_map, (ck)[1], ck_eq, ck_eq) |
  (rule ck_simp_map, (ck)[1], ck_eq, ck_eq) |
  (erule cks_cong; simp (no_asm); fail))

named_theorems ckv "runs_to_vcg rules keeping cks (instantiate q)"

lemma whileLoop_ckv[ckv]:
  "cks q s ⟹ (⋀a u. C a u ⟹ cks q u ⟹ B a ∙ u ?⦃λ_ u'. cks q u'⦄) ⟹
   (⋀r u. cks q u ⟹ P r u) ⟹ whileLoop C B a ∙ s ?⦃P⦄"
  by (rule runs_to_partial_whileLoop[where I="λ_ u. cks q u"]) auto

section ‹Float unit, report functions and interrupt hook›

lemma ext_ckv[ckv]:
  "cks q s ⟹ (⋀r t. cks q t ⟹ Q1 r t) ⟹ ms_real_add' z_x z_y ∙ s ?⦃Q1⦄"
  "cks q s ⟹ (⋀r t. cks q t ⟹ Q1 r t) ⟹ ms_real_sub' z_x z_y ∙ s ?⦃Q1⦄"
  "cks q s ⟹ (⋀r t. cks q t ⟹ Q1 r t) ⟹ ms_real_mul' z_x z_y ∙ s ?⦃Q1⦄"
  "cks q s ⟹ (⋀r t. cks q t ⟹ Q1 r t) ⟹ ms_real_div' z_x z_y ∙ s ?⦃Q1⦄"
  "cks q s ⟹ (⋀r t. cks q t ⟹ Q1 r t) ⟹ ms_real_add_mul' z_x z_y z_z ∙ s ?⦃Q1⦄"
  "cks q s ⟹ (⋀r t. cks q t ⟹ Q1 r t) ⟹ ms_real_sub_mul' z_x z_y z_z ∙ s ?⦃Q1⦄"
  "cks q s ⟹ (⋀r t. cks q t ⟹ Q1 r t) ⟹ ms_real_pow' z_x z_y ∙ s ?⦃Q1⦄"
  "cks q s ⟹ (⋀r t. cks q t ⟹ Q1 r t) ⟹ ms_real_from_int' z_i ∙ s ?⦃Q1⦄"
  "cks q s ⟹ (⋀r t. cks q t ⟹ Q1 r t) ⟹ ms_real_from_size' z_n ∙ s ?⦃Q1⦄"
  "cks q s ⟹ (⋀r t. cks q t ⟹ Q1 r t) ⟹ ms_real_from_uint64' z_w ∙ s ?⦃Q1⦄"
  "cks q s ⟹ (⋀r t. cks q t ⟹ Q2 r t) ⟹ ms_real_to_int' z_x ∙ s ?⦃Q2⦄"
  "cks q s ⟹ (⋀r t. cks q t ⟹ Q3 r t) ⟹ ms_real_to_size' z_x ∙ s ?⦃Q3⦄"
  "cks q s ⟹ (⋀r t. cks q t ⟹ Q1 r t) ⟹ ms_real_from_realf' z_rf0 ∙ s ?⦃Q1⦄"
  "cks q s ⟹ (⋀r t. cks q t ⟹ Q4 r t) ⟹ ms_realf_from_real' z_x ∙ s ?⦃Q4⦄"
  "cks q s ⟹ (⋀r t. cks q t ⟹ Q5 r t) ⟹ ms_realf_lt' z_rf1 z_rf2 ∙ s ?⦃Q5⦄"
  "cks q s ⟹ (⋀r t. cks q t ⟹ Q5 r t) ⟹ ms_real_gt' z_x z_y ∙ s ?⦃Q5⦄"
  "cks q s ⟹ (⋀r t. cks q t ⟹ Q5 r t) ⟹ ms_real_lt' z_x z_y ∙ s ?⦃Q5⦄"
  "cks q s ⟹ (⋀r t. cks q t ⟹ Q5 r t) ⟹ ms_real_le' z_x z_y ∙ s ?⦃Q5⦄"
  "cks q s ⟹ (⋀r t. cks q t ⟹ Q5 r t) ⟹ ms_real_ge' z_x z_y ∙ s ?⦃Q5⦄"
  "cks q s ⟹ (⋀r t. cks q t ⟹ Q6 r t) ⟹ ms_report_search_header' ∙ s ?⦃Q6⦄"
  "cks q s ⟹ (⋀r t. cks q t ⟹ Q6 r t) ⟹ ms_report_search_progress' z_a0 z_a1 z_a2 z_a3 z_a4 z_a5 z_a6 z_a7 z_a8 ∙ s ?⦃Q6⦄"
  "cks q s ⟹ (⋀r t. cks q t ⟹ Q6 r t) ⟹ ms_report_rule' ∙ s ?⦃Q6⦄"
  "cks q s ⟹ (⋀r t. cks q t ⟹ Q6 r t) ⟹ ms_report_garbage_collection' z_b0 z_b1 ∙ s ?⦃Q6⦄"
  "cks q s ⟹ (⋀r t. cks q t ⟹ Q6 r t) ⟹ ms_report_subsumption_left' z_c0 z_c1 z_c2 ∙ s ?⦃Q6⦄"
  "cks q s ⟹ (⋀r t. cks q t ⟹ Q5 r t) ⟹ ms_external_interrupt_hook' z_ctx ∙ s ?⦃Q5⦄"
  by (all ‹rule runs_to_partial_of_runs_to,
      simp add: ms_real_add'_spec ms_real_sub'_spec ms_real_mul'_spec ms_real_div'_spec
        ms_real_add_mul'_spec ms_real_sub_mul'_spec ms_real_pow'_spec ms_real_from_int'_spec
        ms_real_from_size'_spec ms_real_from_uint64'_spec ms_real_to_int'_spec ms_real_to_size'_spec
        ms_real_from_realf'_spec ms_realf_from_real'_spec ms_realf_lt'_spec
        ms_real_gt'_spec ms_real_lt'_spec ms_real_le'_spec ms_real_ge'_spec
        ms_report_search_header'_spec ms_report_search_progress'_spec ms_report_rule'_spec
        ms_report_garbage_collection'_spec ms_report_subsumption_left'_spec
        ms_external_interrupt_hook'_spec›)

section ‹Container, arena, clause, heap and queue primitives›

lemma ms_vec_reserve'_ck: "cks q s ⟹ ms_vec_reserve' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_vec_reserve'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_vec_reserve'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_vec_reserve' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_reserve'_ck]) auto

lemma ms_vec_init'_ck: "cks q s ⟹ ms_vec_init' x1 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_vec_init'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_vec_init'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_vec_init' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_init'_ck]) auto

lemma ms_vec_push'_ck: "cks q s ⟹ ms_vec_push' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_vec_push'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_vec_push'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_vec_push' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_push'_ck]) auto

lemma ms_vec_get'_ck: "cks q s ⟹ ms_vec_get' x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_vec_get'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_vec_get'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_vec_get' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_get'_ck]) auto

lemma ms_vec_set'_ck: "cks q s ⟹ ms_vec_set' x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_vec_set'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_vec_set'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_vec_set' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_set'_ck]) auto

lemma ms_vec_pop'_ck: "cks q s ⟹ ms_vec_pop' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_vec_pop'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_vec_pop'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_vec_pop' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_pop'_ck]) auto

lemma ms_vec_shrink'_ck: "cks q s ⟹ ms_vec_shrink' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_vec_shrink'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_vec_shrink'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_vec_shrink' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_shrink'_ck]) auto

lemma ms_vec_grow_to'_ck: "cks q s ⟹ ms_vec_grow_to' x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_vec_grow_to'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_vec_grow_to'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_vec_grow_to' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_grow_to'_ck]) auto

lemma ms_vec_copy'_ck: "cks q s ⟹ ms_vec_copy' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_vec_copy'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_vec_copy'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_vec_copy' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_copy'_ck]) auto

lemma ms_vec_clear'_ck: "cks q s ⟹ ms_vec_clear' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_vec_clear'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_vec_clear'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_vec_clear' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_clear'_ck]) auto

lemma ms_vec_move'_ck: "cks q s ⟹ ms_vec_move' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_vec_move'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_vec_move'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_vec_move' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_move'_ck]) auto

lemma ms_cref_vec_init'_ck: "cks q s ⟹ ms_cref_vec_init' x1 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_cref_vec_init'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_cref_vec_init'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_cref_vec_init' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_cref_vec_init'_ck]) auto

lemma ms_cref_vec_reserve'_ck: "cks q s ⟹ ms_cref_vec_reserve' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_cref_vec_reserve'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_cref_vec_reserve'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_cref_vec_reserve' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_cref_vec_reserve'_ck]) auto

lemma ms_cref_vec_push'_ck: "cks q s ⟹ ms_cref_vec_push' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_cref_vec_push'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_cref_vec_push'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_cref_vec_push' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_cref_vec_push'_ck]) auto

lemma ms_cref_vec_clear'_ck: "cks q s ⟹ ms_cref_vec_clear' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_cref_vec_clear'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_cref_vec_clear'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_cref_vec_clear' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_cref_vec_clear'_ck]) auto

lemma ms_real_vec_init'_ck: "cks q s ⟹ ms_real_vec_init' x1 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_real_vec_init'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_real_vec_init'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_real_vec_init' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_real_vec_init'_ck]) auto

lemma ms_real_vec_reserve'_ck: "cks q s ⟹ ms_real_vec_reserve' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_real_vec_reserve'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_real_vec_reserve'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_real_vec_reserve' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_real_vec_reserve'_ck]) auto

lemma ms_real_vec_clear'_ck: "cks q s ⟹ ms_real_vec_clear' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_real_vec_clear'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_real_vec_clear'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_real_vec_clear' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_real_vec_clear'_ck]) auto

lemma ms_watcher_vec_init'_ck: "cks q s ⟹ ms_watcher_vec_init' x1 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_watcher_vec_init'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_watcher_vec_init'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_watcher_vec_init' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_watcher_vec_init'_ck]) auto

lemma ms_watcher_vec_reserve'_ck: "cks q s ⟹ ms_watcher_vec_reserve' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_watcher_vec_reserve'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_watcher_vec_reserve'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_watcher_vec_reserve' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_watcher_vec_reserve'_ck]) auto

lemma ms_watcher_vec_push'_ck: "cks q s ⟹ ms_watcher_vec_push' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_watcher_vec_push'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_watcher_vec_push'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_watcher_vec_push' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_watcher_vec_push'_ck]) auto

lemma ms_watcher_vec_clear'_ck: "cks q s ⟹ ms_watcher_vec_clear' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_watcher_vec_clear'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_watcher_vec_clear'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_watcher_vec_clear' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_watcher_vec_clear'_ck]) auto

lemma ms_watch_list_vec_init'_ck: "cks q s ⟹ ms_watch_list_vec_init' x1 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_watch_list_vec_init'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_watch_list_vec_init'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_watch_list_vec_init' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_watch_list_vec_init'_ck]) auto

lemma ms_watch_list_vec_reserve'_ck: "cks q s ⟹ ms_watch_list_vec_reserve' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_watch_list_vec_reserve'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_watch_list_vec_reserve'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_watch_list_vec_reserve' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_watch_list_vec_reserve'_ck]) auto

lemma ms_watch_list_vec_clear'_ck: "cks q s ⟹ ms_watch_list_vec_clear' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_watch_list_vec_clear'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_watch_list_vec_clear'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_watch_list_vec_clear' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_watch_list_vec_clear'_ck]) auto

lemma ms_occurrence_vec_init'_ck: "cks q s ⟹ ms_occurrence_vec_init' x1 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_occurrence_vec_init'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_occurrence_vec_init'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_occurrence_vec_init' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_occurrence_vec_init'_ck]) auto

lemma ms_occurrence_vec_reserve'_ck: "cks q s ⟹ ms_occurrence_vec_reserve' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_occurrence_vec_reserve'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_occurrence_vec_reserve'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_occurrence_vec_reserve' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_occurrence_vec_reserve'_ck]) auto

lemma ms_occurrence_vec_clear'_ck: "cks q s ⟹ ms_occurrence_vec_clear' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_occurrence_vec_clear'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_occurrence_vec_clear'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_occurrence_vec_clear' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_occurrence_vec_clear'_ck]) auto

lemma ms_queue_init'_ck: "cks q s ⟹ ms_queue_init' x1 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_queue_init'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_queue_init'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_queue_init' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_queue_init'_ck]) auto

lemma ms_queue_release'_ck: "cks q s ⟹ ms_queue_release' x1 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_queue_release'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_queue_release'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_queue_release' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_queue_release'_ck]) auto

lemma ms_queue_clear'_ck: "cks q s ⟹ ms_queue_clear' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_queue_clear'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_queue_clear'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_queue_clear' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_queue_clear'_ck]) auto

lemma ms_queue_insert'_ck: "cks q s ⟹ ms_queue_insert' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_queue_insert'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_queue_insert'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_queue_insert' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_queue_insert'_ck]) auto

lemma ms_queue_get'_ck: "cks q s ⟹ ms_queue_get' x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_queue_get'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_queue_get'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_queue_get' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_queue_get'_ck]) auto

lemma ms_queue_set'_ck: "cks q s ⟹ ms_queue_set' x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_queue_set'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_queue_set'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_queue_set' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_queue_set'_ck]) auto

lemma ms_queue_peek'_ck: "cks q s ⟹ ms_queue_peek' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_queue_peek'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_queue_peek'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_queue_peek' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_queue_peek'_ck]) auto

lemma ms_queue_pop'_ck: "cks q s ⟹ ms_queue_pop' x1 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_queue_pop'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_queue_pop'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_queue_pop' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_queue_pop'_ck]) auto

lemma literal_selection_sort'_ck: "cks q s ⟹ literal_selection_sort' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding literal_selection_sort'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma literal_selection_sort'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ literal_selection_sort' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF literal_selection_sort'_ck]) auto

lemma literal_sort'_ck: "cks q s ⟹ literal_sort' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
proof -
  have "∀a n s. cks q s ⟶ literal_sort' a n ∙ s ?⦃λ_ t. cks q t⦄"
    apply (rule literal_sort'.induct)
      apply (rule adm2_partial)
     apply simp
    apply (intro allI impI)
    subgoal premises p for f a n s
    proof -
      have IHv: "⋀s a n Q. cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ f a n ∙ s ?⦃Q⦄"
        using p(1) by (blast intro: runs_to_partial_weaken)
      show ?thesis
        using p(2)
        supply IHv[runs_to_vcg] ckv[where q=q, runs_to_vcg]
        apply runs_to_vcg apply (all ‹ck?›) done
    qed
    done
  then show "cks q s ⟹ literal_sort' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄" by blast
qed
lemma literal_sort'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ literal_sort' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF literal_sort'_ck]) auto

lemma arena_reserve_slot'_ck: "cks q s ⟹ arena_reserve_slot' x1 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding arena_reserve_slot'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma arena_reserve_slot'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ arena_reserve_slot' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF arena_reserve_slot'_ck]) auto

lemma ms_clause_calc_abstraction'_ck: "cks q s ⟹ ms_clause_calc_abstraction' x1 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_clause_calc_abstraction'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_clause_calc_abstraction'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_clause_calc_abstraction' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_clause_calc_abstraction'_ck]) auto

lemma ms_clause_create'_ck: "cks q s ⟹ ms_clause_create' x1 x2 x3 x4 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_clause_create'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_clause_create'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_clause_create' x1 x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_clause_create'_ck]) auto

lemma ms_clause_release'_ck: "cks q s ⟹ ms_clause_release' x1 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_clause_release'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_clause_release'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_clause_release' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_clause_release'_ck]) auto

lemma ms_clause_strengthen'_ck: "cks q s ⟹ ms_clause_strengthen' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_clause_strengthen'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_clause_strengthen'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_clause_strengthen' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_clause_strengthen'_ck]) auto

lemma ms_clause_subsumes'_ck: "cks q s ⟹ ms_clause_subsumes' x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_clause_subsumes'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_clause_subsumes'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_clause_subsumes' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_clause_subsumes'_ck]) auto

lemma ms_arena_alloc'_ck: "cks q s ⟹ ms_arena_alloc' x1 x2 x3 x4 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_arena_alloc'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_arena_alloc'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_arena_alloc' x1 x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_arena_alloc'_ck]) auto

lemma ms_arena_free'_ck: "cks q s ⟹ ms_arena_free' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_arena_free'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_arena_free'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_arena_free' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_arena_free'_ck]) auto

lemma ms_arena_reloc'_ck: "cks q s ⟹ ms_arena_reloc' x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_arena_reloc'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_arena_reloc'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_arena_reloc' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_arena_reloc'_ck]) auto

lemma ms_arena_init'_ck: "cks q s ⟹ ms_arena_init' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_arena_init'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_arena_init'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_arena_init' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_arena_init'_ck]) auto

lemma ms_arena_release'_ck: "cks q s ⟹ ms_arena_release' x1 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_arena_release'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_arena_release'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_arena_release' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_arena_release'_ck]) auto

lemma ms_arena_move'_ck: "cks q s ⟹ ms_arena_move' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_arena_move'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_arena_move'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_arena_move' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_arena_move'_ck]) auto

lemma solver_fail'_ck: "cks q s ⟹ solver_fail' x1 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding solver_fail'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma solver_fail'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ solver_fail' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF solver_fail'_ck]) auto

lemma ms_mk_lit'_ck: "cks q s ⟹ ms_mk_lit' x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_mk_lit'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_mk_lit'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_mk_lit' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_mk_lit'_ck]) auto

lemma solver_var_order'_ck: "cks q s ⟹ solver_var_order' x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding solver_var_order'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma solver_var_order'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ solver_var_order' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF solver_var_order'_ck]) auto

lemma simp_var'_ck: "cks q s ⟹ simp_var' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding simp_var'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma simp_var'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ simp_var' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF simp_var'_ck]) auto

lemma heap_percolate_up'_ck: "cks q s ⟹ heap_percolate_up' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding heap_percolate_up'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma heap_percolate_up'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ heap_percolate_up' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF heap_percolate_up'_ck]) auto

lemma heap_percolate_down'_ck: "cks q s ⟹ heap_percolate_down' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding heap_percolate_down'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma heap_percolate_down'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ heap_percolate_down' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF heap_percolate_down'_ck]) auto

lemma ms_heap_get'_ck: "cks q s ⟹ ms_heap_get' x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_heap_get'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_heap_get'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_heap_get' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_heap_get'_ck]) auto

lemma ms_heap_decrease'_ck: "cks q s ⟹ ms_heap_decrease' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_heap_decrease'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_heap_decrease'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_heap_decrease' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_heap_decrease'_ck]) auto

lemma ms_heap_increase'_ck: "cks q s ⟹ ms_heap_increase' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_heap_increase'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_heap_increase'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_heap_increase' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_heap_increase'_ck]) auto

lemma ms_heap_insert'_ck: "cks q s ⟹ ms_heap_insert' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_heap_insert'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_heap_insert'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_heap_insert' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_heap_insert'_ck]) auto

lemma ms_heap_update'_ck: "cks q s ⟹ ms_heap_update' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_heap_update'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_heap_update'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_heap_update' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_heap_update'_ck]) auto

lemma ms_heap_remove_min'_ck: "cks q s ⟹ ms_heap_remove_min' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_heap_remove_min'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_heap_remove_min'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_heap_remove_min' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_heap_remove_min'_ck]) auto

lemma ms_heap_clear'_ck: "cks q s ⟹ ms_heap_clear' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_heap_clear'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_heap_clear'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_heap_clear' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_heap_clear'_ck]) auto

lemma ms_heap_build'_ck: "cks q s ⟹ ms_heap_build' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_heap_build'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_heap_build'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_heap_build' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_heap_build'_ck]) auto

section ‹Core solver operations›

lemma clause_watches'_ck: "cks q s ⟹ clause_watches' x1 x2 x3 x4 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding clause_watches'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma clause_watches'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ clause_watches' x1 x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF clause_watches'_ck]) auto

lemma ms_solver_attach_clause'_ck: "cks q s ⟹ ms_solver_attach_clause' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_solver_attach_clause'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_solver_attach_clause'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_solver_attach_clause' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_attach_clause'_ck]) auto

lemma ms_solver_clean_watch'_ck: "cks q s ⟹ ms_solver_clean_watch' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_solver_clean_watch'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_solver_clean_watch'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_solver_clean_watch' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_clean_watch'_ck]) auto

lemma ms_solver_clean_all_watches'_ck: "cks q s ⟹ ms_solver_clean_all_watches' x1 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_solver_clean_all_watches'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_solver_clean_all_watches'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_solver_clean_all_watches' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_clean_all_watches'_ck]) auto

lemma ms_solver_value'_ck: "cks q s ⟹ ms_solver_value' x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_solver_value'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_solver_value'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_solver_value' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_value'_ck]) auto

lemma ms_solver_unchecked_enqueue'_ck: "cks q s ⟹ ms_solver_unchecked_enqueue' x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_solver_unchecked_enqueue'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_solver_unchecked_enqueue'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_solver_unchecked_enqueue' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_unchecked_enqueue'_ck]) auto

lemma pg_kloop_ck: "cks q s ⟹ pg_kloop p l lp lt c fl w vp ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding pg_kloop_def supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma pg_kloop_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ pg_kloop p l lp lt c fl w vp ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pg_kloop_ck]) auto

lemma pg_ctail_ck: "cks q s ⟹ pg_ctail p e en cr i j ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding pg_ctail_def supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma pg_ctail_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ pg_ctail p e en cr i j ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pg_ctail_ck]) auto

lemma pg_after_ck: "cks q s ⟹ pg_after p l e en lp cfl i j cr lt c fl fi w vp ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding pg_after_def supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma pg_after_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ pg_after p l e en lp cfl i j cr lt c fl fi w vp ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pg_after_ck]) auto

lemma pg_body_ck: "cks q s ⟹ pg_body p l e en lp cfl i j b vp ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding pg_body_def supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma pg_body_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ pg_body p l e en lp cfl i j b vp ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pg_body_ck]) auto

lemma pg_iter_ck: "cks q s ⟹ pg_iter p l e en lp x ∙ s ?⦃λ_ t. cks q t⦄"
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply (cases x) apply (simp only: pg_iter_def prod.case) apply runs_to_vcg apply (all ‹ck?›) done
lemma pg_iter_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ pg_iter p l e en lp x ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pg_iter_ck]) auto

lemma pg_obody_ck: "cks q s ⟹ pg_obody p l x ∙ s ?⦃λ_ t. cks q t⦄"
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply (cases x) apply (simp only: pg_obody_def prod.case) apply runs_to_vcg apply (all ‹ck?›) done
lemma pg_obody_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ pg_obody p l x ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pg_obody_ck]) auto

lemma pg_fin_ck: "cks q s ⟹ pg_fin p cf cfl np ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding pg_fin_def supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma pg_fin_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ pg_fin p cf cfl np ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pg_fin_ck]) auto

lemma ms_solver_propagate'_ck: "cks q s ⟹ ms_solver_propagate' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding pg_fold supply ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_solver_propagate'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_solver_propagate' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_propagate'_ck]) auto

lemma ms_solver_add_clause'_ck: "cks q s ⟹ ms_solver_add_clause' x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_solver_add_clause'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_solver_add_clause'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_solver_add_clause' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_add_clause'_ck]) auto

lemma watch_index'_ck: "cks q s ⟹ watch_index' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding watch_index'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma watch_index'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ watch_index' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF watch_index'_ck]) auto

lemma watch_remove'_ck: "cks q s ⟹ watch_remove' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding watch_remove'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma watch_remove'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ watch_remove' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF watch_remove'_ck]) auto

lemma ms_solver_detach_clause'_ck: "cks q s ⟹ ms_solver_detach_clause' x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_solver_detach_clause'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_solver_detach_clause'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_solver_detach_clause' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_detach_clause'_ck]) auto

lemma ms_solver_locked'_ck: "cks q s ⟹ ms_solver_locked' x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_solver_locked'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_solver_locked'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_solver_locked' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_locked'_ck]) auto

lemma ms_solver_remove_clause'_ck: "cks q s ⟹ ms_solver_remove_clause' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_solver_remove_clause'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_solver_remove_clause'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_solver_remove_clause' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_remove_clause'_ck]) auto

lemma ms_solver_satisfied'_ck: "cks q s ⟹ ms_solver_satisfied' x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_solver_satisfied'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_solver_satisfied'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_solver_satisfied' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_satisfied'_ck]) auto

lemma ms_solver_remove_satisfied'_ck: "cks q s ⟹ ms_solver_remove_satisfied' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_solver_remove_satisfied'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_solver_remove_satisfied'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_solver_remove_satisfied' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_remove_satisfied'_ck]) auto

lemma ms_solver_rebuild_order_heap'_ck: "cks q s ⟹ ms_solver_rebuild_order_heap' x1 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_solver_rebuild_order_heap'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_solver_rebuild_order_heap'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_solver_rebuild_order_heap' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_rebuild_order_heap'_ck]) auto

lemma ms_solver_enqueue'_ck: "cks q s ⟹ ms_solver_enqueue' x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_solver_enqueue'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_solver_enqueue'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_solver_enqueue' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_enqueue'_ck]) auto

lemma ms_solver_new_decision_level'_ck: "cks q s ⟹ ms_solver_new_decision_level' x1 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_solver_new_decision_level'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_solver_new_decision_level'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_solver_new_decision_level' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_new_decision_level'_ck]) auto

lemma ms_solver_cancel_until'_ck: "cks q s ⟹ ms_solver_cancel_until' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_solver_cancel_until'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_solver_cancel_until'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_solver_cancel_until' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_cancel_until'_ck]) auto

lemma ms_solver_reloc_all'_ck: "cks q s ⟹ ms_solver_reloc_all' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_solver_reloc_all'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_solver_reloc_all'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_solver_reloc_all' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_reloc_all'_ck]) auto

section ‹Simplifier clause removal, strengthening and backward subsumption›

lemma ms_simp_update_elim_heap'_ck: "cks q s ⟹ ms_simp_update_elim_heap' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_simp_update_elim_heap'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_simp_update_elim_heap'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_simp_update_elim_heap' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_simp_update_elim_heap'_ck]) auto

lemma ms_simp_smudge'_ck: "cks q s ⟹ ms_simp_smudge' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_simp_smudge'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_simp_smudge'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_simp_smudge' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_simp_smudge'_ck]) auto

lemma ms_simp_remove_clause'_ck: "cks q s ⟹ ms_simp_remove_clause' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_simp_remove_clause'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_simp_remove_clause'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_simp_remove_clause' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_simp_remove_clause'_ck]) auto

lemma ms_simp_clean_occ'_ck: "cks q s ⟹ ms_simp_clean_occ' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_simp_clean_occ'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_simp_clean_occ'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_simp_clean_occ' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_simp_clean_occ'_ck]) auto

lemma simp_occ_remove'_ck: "cks q s ⟹ simp_occ_remove' x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding simp_occ_remove'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma simp_occ_remove'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ simp_occ_remove' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF simp_occ_remove'_ck]) auto

lemma ms_simp_strengthen_clause'_ck: "cks q s ⟹ ms_simp_strengthen_clause' x1 x2 x3 x4 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_simp_strengthen_clause'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_simp_strengthen_clause'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_simp_strengthen_clause' x1 x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_simp_strengthen_clause'_ck]) auto

lemma ms_solver_interrupted'_ck: "cks q s ⟹ ms_solver_interrupted' x1 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_solver_interrupted'_def interrupt_hook.𝒫_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_solver_interrupted'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_solver_interrupted' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_interrupted'_ck]) auto

lemma bs_bbody_ck: "cks q s ⟹ bs_bbody x1 x2 x3 x4 x5 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding bs_bbody_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma bs_bbody_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ bs_bbody x1 x2 x3 x4 x5 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF bs_bbody_ck]) auto

lemma bs_str_ck: "cks q s ⟹ bs_str x1 x2 x3 x4 x5 x6 x7 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding bs_str_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma bs_str_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ bs_str x1 x2 x3 x4 x5 x6 x7 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF bs_str_ck]) auto

lemma bs_try_ck: "cks q s ⟹ bs_try x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding bs_try_eq split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma bs_try_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ bs_try x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF bs_try_ck]) auto

lemma bs_tryc_ck: "cks q s ⟹ bs_tryc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding bs_tryc_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma bs_tryc_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ bs_tryc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF bs_tryc_ck]) auto

lemma bs_jbody_ck: "cks q s ⟹ bs_jbody x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding bs_jbody_eq split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma bs_jbody_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ bs_jbody x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF bs_jbody_ck]) auto

lemma bs_unit_ck: "cks q s ⟹ bs_unit x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding bs_unit_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma bs_unit_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ bs_unit x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF bs_unit_ck]) auto

lemma bs_verb_ck: "cks q s ⟹ bs_verb x1 x2 x3 x4 x5 x6 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding bs_verb_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma bs_verb_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ bs_verb x1 x2 x3 x4 x5 x6 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF bs_verb_ck]) auto

lemma bs_main_ck: "cks q s ⟹ bs_main x1 x2 x3 x4 x5 x6 x7 x8 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding bs_main_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma bs_main_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ bs_main x1 x2 x3 x4 x5 x6 x7 x8 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF bs_main_ck]) auto

lemma bs_iter_ck: "cks q s ⟹ bs_iter x1 x2 x3 x4 x5 x6 x7 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding bs_iter_fold split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma bs_iter_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ bs_iter x1 x2 x3 x4 x5 x6 x7 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF bs_iter_ck]) auto

lemma bs_dtail_ck: "cks q s ⟹ bs_dtail x1 x2 x3 x4 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding bs_dtail_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma bs_dtail_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ bs_dtail x1 x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF bs_dtail_ck]) auto

lemma bs_dummy_ck: "cks q s ⟹ bs_dummy x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding bs_dummy_fold fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma bs_dummy_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ bs_dummy x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF bs_dummy_ck]) auto

lemma bs_intr_ck: "cks q s ⟹ bs_intr x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding bs_intr_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma bs_intr_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ bs_intr x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF bs_intr_ck]) auto

lemma bs_tail_ck: "cks q s ⟹ bs_tail x1 x2 x3 x4 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding bs_tail_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma bs_tail_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ bs_tail x1 x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF bs_tail_ck]) auto

lemma bs_rest_ck: "cks q s ⟹ bs_rest x1 x2 x3 x4 x5 x6 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding bs_rest_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma bs_rest_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ bs_rest x1 x2 x3 x4 x5 x6 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF bs_rest_ck]) auto

lemma bs_mid_ck: "cks q s ⟹ bs_mid x1 x2 x3 x4 x5 x6 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding bs_mid_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma bs_mid_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ bs_mid x1 x2 x3 x4 x5 x6 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF bs_mid_ck]) auto

lemma bs_body_ck: "cks q s ⟹ bs_body x1 x2 x3 x4 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding bs_body_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma bs_body_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ bs_body x1 x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF bs_body_ck]) auto

lemma ms_simp_backward_subsumption_verbose'_ck:
  "cks q s ⟹ ms_simp_backward_subsumption_verbose' x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding bs_fold3 split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_simp_backward_subsumption_verbose'_ckv[ckv]:
  "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_simp_backward_subsumption_verbose' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_simp_backward_subsumption_verbose'_ck]) auto

lemma ms_simp_backward_subsumption'_ck:
  "cks q s ⟹ ms_simp_backward_subsumption' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_simp_backward_subsumption'_def by (rule ms_simp_backward_subsumption_verbose'_ck)
lemma ms_simp_backward_subsumption'_ckv[ckv]:
  "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_simp_backward_subsumption' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_simp_backward_subsumption'_ck]) auto

section ‹Callees of ‹ms_solver_solve'››

lemma ms_solver_within_budget'_ck: "cks q s ⟹ ms_solver_within_budget' x1 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_solver_within_budget'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_solver_within_budget'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_solver_within_budget' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_within_budget'_ck]) auto

lemma solver_random'_ck: "cks q s ⟹ solver_random' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding solver_random'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma solver_random'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ solver_random' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF solver_random'_ck]) auto

lemma pk_test_ck: "cks q s ⟹ pk_test x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding pk_test_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma pk_test_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ pk_test x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pk_test_ck]) auto

lemma pk_rnd2_ck: "cks q s ⟹ pk_rnd2 x1 x2 x3 x4 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding pk_rnd2_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma pk_rnd2_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ pk_rnd2 x1 x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pk_rnd2_ck]) auto

lemma pk_rnd_ck: "cks q s ⟹ pk_rnd x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding pk_rnd_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma pk_rnd_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ pk_rnd x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pk_rnd_ck]) auto

lemma pk_pre_ck: "cks q s ⟹ pk_pre x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding pk_pre_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma pk_pre_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ pk_pre x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pk_pre_ck]) auto

lemma pk_loop_ck: "cks q s ⟹ pk_loop x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding pk_loop_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma pk_loop_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ pk_loop x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pk_loop_ck]) auto

lemma pk_fin_ck: "cks q s ⟹ pk_fin x1 x2 x3 x4 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding pk_fin_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma pk_fin_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ pk_fin x1 x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pk_fin_ck]) auto

lemma pk_try_ck: "cks q s ⟹ pk_try x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding pk_try_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma pk_try_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ pk_try x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pk_try_ck]) auto

lemma pk_tail_ck: "cks q s ⟹ pk_tail x1 x2 x3 x4 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding pk_tail_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma pk_tail_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ pk_tail x1 x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pk_tail_ck]) auto

lemma pk_main_ck: "cks q s ⟹ pk_main x1 x2 x3 x4 x5 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding pk_main_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma pk_main_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ pk_main x1 x2 x3 x4 x5 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pk_main_ck]) auto

lemma pk_body2_ck: "cks q s ⟹ pk_body2 x1 x2 x3 x4 x5 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding pk_body2_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma pk_body2_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ pk_body2 x1 x2 x3 x4 x5 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pk_body2_ck]) auto

lemma pk_body_ck: "cks q s ⟹ pk_body x1 x2 x3 x4 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding pk_body_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma pk_body_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ pk_body x1 x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pk_body_ck]) auto

lemma pk_inner_ck: "cks q s ⟹ pk_inner x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding pk_inner_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma pk_inner_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ pk_inner x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pk_inner_ck]) auto

lemma pk_cells_ck: "cks q s ⟹ pk_cells x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding pk_cells_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma pk_cells_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ pk_cells x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pk_cells_ck]) auto

lemma ms_solver_pick_branch_lit'_ck: "cks q s ⟹ ms_solver_pick_branch_lit' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding pk_fold fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_solver_pick_branch_lit'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_solver_pick_branch_lit' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_pick_branch_lit'_ck]) auto

lemma ms_solver_var_bump'_ck: "cks q s ⟹ ms_solver_var_bump' x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_solver_var_bump'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_solver_var_bump'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_solver_var_bump' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_var_bump'_ck]) auto

lemma ms_solver_var_decay'_ck: "cks q s ⟹ ms_solver_var_decay' x1 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_solver_var_decay'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_solver_var_decay'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_solver_var_decay' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_var_decay'_ck]) auto

lemma ms_solver_clause_bump'_ck: "cks q s ⟹ ms_solver_clause_bump' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_solver_clause_bump'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_solver_clause_bump'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_solver_clause_bump' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_clause_bump'_ck]) auto

lemma ms_solver_clause_decay'_ck: "cks q s ⟹ ms_solver_clause_decay' x1 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_solver_clause_decay'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_solver_clause_decay'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_solver_clause_decay' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_clause_decay'_ck]) auto

lemma analysis_var'_ck: "cks q s ⟹ analysis_var' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding analysis_var'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma analysis_var'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ analysis_var' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF analysis_var'_ck]) auto

lemma ms_solver_lit_redundant'_ck: "cks q s ⟹ ms_solver_lit_redundant' x1 x2 x3 x4 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_solver_lit_redundant'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_solver_lit_redundant'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_solver_lit_redundant' x1 x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_lit_redundant'_ck]) auto

lemma lr_rbody_ck: "cks q s ⟹ lr_rbody x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding lr_rbody_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma lr_rbody_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ lr_rbody x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF lr_rbody_ck]) auto

lemma an_cbody_ck: "cks q s ⟹ an_cbody x1 x2 x3 x4 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding an_cbody_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma an_cbody_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ an_cbody x1 x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF an_cbody_ck]) auto

lemma an_sbody_ck: "cks q s ⟹ an_sbody x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding an_sbody_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma an_sbody_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ an_sbody x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF an_sbody_ck]) auto

lemma an_obody_ck: "cks q s ⟹ an_obody x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding an_obody_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma an_obody_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ an_obody x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF an_obody_ck]) auto

lemma an_albody_ck: "cks q s ⟹ an_albody x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding an_albody_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma an_albody_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ an_albody x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF an_albody_ck]) auto

lemma an_m2in_ck: "cks q s ⟹ an_m2in x1 x2 x3 x4 x5 x6 x7 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding an_m2in_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma an_m2in_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ an_m2in x1 x2 x3 x4 x5 x6 x7 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF an_m2in_ck]) auto

lemma an_m2body_ck: "cks q s ⟹ an_m2body x1 x2 x3 x4 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding an_m2body_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma an_m2body_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ an_m2body x1 x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF an_m2body_ck]) auto

lemma an_m1k_ck: "cks q s ⟹ an_m1k x1 x2 x3 x4 x5 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding an_m1k_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma an_m1k_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ an_m1k x1 x2 x3 x4 x5 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF an_m1k_ck]) auto

lemma an_m1body_ck: "cks q s ⟹ an_m1body x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding an_m1body_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma an_m1body_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ an_m1body x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF an_m1body_ck]) auto

lemma an_bjbody_ck: "cks q s ⟹ an_bjbody x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding an_bjbody_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma an_bjbody_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ an_bjbody x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF an_bjbody_ck]) auto

lemma an_kept_ck: "cks q s ⟹ an_kept x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding an_kept_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma an_kept_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ an_kept x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF an_kept_ck]) auto

lemma an_bjset_ck: "cks q s ⟹ an_bjset x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding an_bjset_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma an_bjset_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ an_bjset x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF an_bjset_ck]) auto

lemma ms_solver_analyze'_ck: "cks q s ⟹ ms_solver_analyze' x1 x2 x3 x4 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding an_fold fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_solver_analyze'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_solver_analyze' x1 x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_analyze'_ck]) auto

lemma ms_solver_analyze_final'_ck: "cks q s ⟹ ms_solver_analyze_final' x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_solver_analyze_final'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_solver_analyze_final'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_solver_analyze_final' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_analyze_final'_ck]) auto

lemma search_power'_ck: "cks q s ⟹ search_power' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding search_power'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma search_power'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ search_power' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF search_power'_ck]) auto

lemma ms_solver_progress_estimate'_ck: "cks q s ⟹ ms_solver_progress_estimate' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_solver_progress_estimate'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_solver_progress_estimate'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_solver_progress_estimate' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_progress_estimate'_ck]) auto

lemma ms_solver_luby'_ck: "cks q s ⟹ ms_solver_luby' x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_solver_luby'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_solver_luby'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_solver_luby' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_luby'_ck]) auto

lemma ms_simp_clean_all_occ'_ck: "cks q s ⟹ ms_simp_clean_all_occ' q' ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_simp_clean_all_occ'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_simp_clean_all_occ'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_simp_clean_all_occ' q' ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_simp_clean_all_occ'_ck]) auto

lemma ms_simp_cleanup_clauses'_ck: "cks q s ⟹ ms_simp_cleanup_clauses' q' ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_simp_cleanup_clauses'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_simp_cleanup_clauses'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_simp_cleanup_clauses' q' ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_simp_cleanup_clauses'_ck]) auto

lemma ms_simp_reloc_all'_ck: "cks q s ⟹ ms_simp_reloc_all' q' x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_simp_reloc_all'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_simp_reloc_all'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_simp_reloc_all' q' x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_simp_reloc_all'_ck]) auto

lemma ms_simp_garbage_collect'_ck: "cks q s ⟹ ms_simp_garbage_collect' q' ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_simp_garbage_collect'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_simp_garbage_collect'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_simp_garbage_collect' q' ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_simp_garbage_collect'_ck]) auto

lemma simp_collect_hook'_ck: "cks q s ⟹ simp_collect_hook' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding simp_collect_hook'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma simp_collect_hook'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ simp_collect_hook' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF simp_collect_hook'_ck]) auto

lemma ms_solver_garbage_collect'_ck: "cks q s ⟹ ms_solver_garbage_collect' x1 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_solver_garbage_collect'_def ms_solver_garbage_collect.solver.collect_hook.𝒫_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_solver_garbage_collect'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_solver_garbage_collect' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_garbage_collect'_ck]) auto

lemma ms_solver_check_garbage'_ck: "cks q s ⟹ ms_solver_check_garbage' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_solver_check_garbage'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_solver_check_garbage'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_solver_check_garbage' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_check_garbage'_ck]) auto

lemma reduction_less'_ck: "cks q s ⟹ reduction_less' x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding reduction_less'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma reduction_less'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ reduction_less' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF reduction_less'_ck]) auto

lemma reduction_sort'_ck: "cks q s ⟹ reduction_sort' x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
proof -
  have "∀a b c s. cks q s ⟶ reduction_sort' a b c ∙ s ?⦃λ_ t. cks q t⦄"
    apply (rule reduction_sort'.induct)
      apply (rule adm3_partial)
     apply simp
    apply (intro allI impI)
    subgoal premises p for f a b c s
    proof -
      have IHv: "⋀s a b c Q. cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ f a b c ∙ s ?⦃Q⦄"
        using p(1) by (blast intro: runs_to_partial_weaken)
      show ?thesis
        using p(2)
        unfolding fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
        supply IHv[runs_to_vcg] ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
        apply runs_to_vcg apply (all ‹ck?›) done
    qed
    done
  then show "cks q s ⟹ reduction_sort' x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄" by blast
qed
lemma reduction_sort'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ reduction_sort' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF reduction_sort'_ck]) auto

lemma ms_solver_reduce_db'_ck: "cks q s ⟹ ms_solver_reduce_db' x1 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_solver_reduce_db'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_solver_reduce_db'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_solver_reduce_db' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_reduce_db'_ck]) auto

lemma ms_solver_simplify'_ck: "cks q s ⟹ ms_solver_simplify' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_solver_simplify'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_solver_simplify'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_solver_simplify' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_simplify'_ck]) auto

lemma search_finish'_ck: "cks q s ⟹ search_finish' x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding search_finish'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma search_finish'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ search_finish' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF search_finish'_ck]) auto

lemma sc_reset_ck: "cks q s ⟹ sc_reset x1 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding sc_reset_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma sc_reset_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ sc_reset x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF sc_reset_ck]) auto

lemma sc_tl_ck: "cks q s ⟹ sc_tl x1 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding sc_tl_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma sc_tl_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ sc_tl x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF sc_tl_ck]) auto

lemma sc_enq_ck: "cks q s ⟹ sc_enq x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding sc_enq_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma sc_enq_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ sc_enq x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF sc_enq_ck]) auto

lemma sc_long_ck: "cks q s ⟹ Search2.sc_long x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding Search2.sc_long_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma sc_long_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ Search2.sc_long x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF sc_long_ck]) auto

lemma sc_rs_ck: "cks q s ⟹ sc_rs x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding sc_rs_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma sc_rs_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ sc_rs x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF sc_rs_ck]) auto

lemma sc_bj_ck: "cks q s ⟹ sc_bj x1 x2 x3 x4 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding sc_bj_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma sc_bj_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ sc_bj x1 x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF sc_bj_ck]) auto

lemma search_conflict'_ck: "cks q s ⟹ search_conflict' x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding Search2.sc_fold fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma search_conflict'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ search_conflict' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF search_conflict'_ck]) auto

lemma dd_vbody_ck: "cks q s ⟹ dd_vbody x1 x2 x3 x4 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding dd_vbody_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma dd_vbody_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ dd_vbody x1 x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF dd_vbody_ck]) auto

lemma dd_lbody_ck: "cks q s ⟹ dd_lbody x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding dd_lbody_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma dd_lbody_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ dd_lbody x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF dd_lbody_ck]) auto

lemma dd_tail_ck: "cks q s ⟹ dd_tail x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding dd_tail_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma dd_tail_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ dd_tail x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF dd_tail_ck]) auto

lemma dd_loop_ck: "cks q s ⟹ dd_loop x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding dd_loop_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma dd_loop_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ dd_loop x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF dd_loop_ck]) auto

lemma dd_simp_ck: "cks q s ⟹ dd_simp x1 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding dd_simp_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma dd_simp_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ dd_simp x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF dd_simp_ck]) auto

lemma dd_lit_ck: "cks q s ⟹ dd_lit x1 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding dd_lit_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma dd_lit_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ dd_lit x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF dd_lit_ck]) auto

lemma dd_rest_ck: "cks q s ⟹ dd_rest x1 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding dd_rest_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma dd_rest_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ dd_rest x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF dd_rest_ck]) auto

lemma search_decide'_ck: "cks q s ⟹ search_decide' x1 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding dd_fold fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma search_decide'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ search_decide' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF search_decide'_ck]) auto

lemma search_stop'_ck: "cks q s ⟹ search_stop' x1 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding search_stop'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma search_stop'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ search_stop' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF search_stop'_ck]) auto

lemma ms_solver_search'_ck: "cks q s ⟹ ms_solver_search' x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding ms_solver_search'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_solver_search'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_solver_search' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_search'_ck]) auto

lemma sv_iter_ck: "cks q s ⟹ sv_iter x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding sv_iter_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma sv_iter_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ sv_iter x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF sv_iter_ck]) auto

lemma sv_fin_ck: "cks q s ⟹ sv_fin x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding sv_fin_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma sv_fin_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ sv_fin x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF sv_fin_ck]) auto

lemma sv_body_ck: "cks q s ⟹ sv_body x1 x2 x3 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding sv_body_def split_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma sv_body_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ sv_body x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF sv_body_ck]) auto

lemma ms_solver_solve'_ck: "cks q s ⟹ ms_solver_solve' x1 x2 ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding sv_fold fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ck_alloc[where q=q, runs_to_vcg] ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done
lemma ms_solver_solve'_ckv[ckv]: "cks q s ⟹ (⋀r t. cks q t ⟹ Q r t) ⟹ ms_solver_solve' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_solve'_ck]) auto

section ‹Dead-base representation bridge›

definition upd_scalars :: "MsSimpSolver_C ⇒ sst ⇒ sst" where
  "upd_scalars x ss = ss⦇
     s_elimorder := sint (MsSimpSolver_C.elimorder_C x),
     s_bwd_assigns := sint (MsSimpSolver_C.bwdsub_assigns_C x),
     s_ntouched := sint (MsSimpSolver_C.n_touched_C x),
     s_grow := sint (MsSimpSolver_C.grow_C x),
     s_clause_lim := sint (MsSimpSolver_C.clause_lim_C x),
     s_subsumption_lim := sint (MsSimpSolver_C.subsumption_lim_C x),
     s_merges := sint (MsSimpSolver_C.merges_C x),
     s_asymm_lits := sint (MsSimpSolver_C.asymm_lits_C x),
     s_elim_vars := sint (MsSimpSolver_C.eliminated_vars_C x),
     s_garbage_frac := MsReal_C.bits_C (MsSimpSolver_C.simp_garbage_frac_C x),
     s_use_simp := (MsSimpSolver_C.use_simplification_C x ≠ 0),
     s_use_asymm := (MsSimpSolver_C.use_asymm_C x ≠ 0),
     s_use_rcheck := (MsSimpSolver_C.use_rcheck_C x ≠ 0),
     s_use_elim := (MsSimpSolver_C.use_elim_C x ≠ 0)⦈"

lemma simp_scalars_upd_scalars[simp]:
  "simp_scalars x (upd_scalars x ss)"
  by (simp add: simp_scalars_def upd_scalars_def)

lemma siget_upd_scalars[simp]:
  "siget f (upd_scalars x ss) = siget f ss"
  by (cases f) (simp_all add: upd_scalars_def)

lemma upd_scalars_sel[simp]:
  "sb (upd_scalars x ss) = sb ss"
  "s_occ (upd_scalars x ss) = s_occ ss"
  "s_ecl (upd_scalars x ss) = s_ecl ss"
  "s_queue (upd_scalars x ss) = s_queue ss"
  "s_eheap (upd_scalars x ss) = s_eheap ss"
  "s_eix (upd_scalars x ss) = s_eix ss"
  "s_tmpunit (upd_scalars x ss) = s_tmpunit ss"
  by (simp_all add: upd_scalars_def)

lemma simp_rep_keep_any:
  assumes r: "sr.simp_rep s q ss" and fr: "lframe A s t" and dA: "A ∩ sr.sofp s q = {}"
    and b: "solver_rep t (bp q) cs'" and bd: "sfp t (bp q) ∩ sr.sofp s q = {}"
    and hk: "coll_hook (hooks cs') ≠ 0 ⟶ coll_ctx (hooks cs') = ptr_val q"
  shows "sr.simp_rep t q (upd_scalars (dedicated_heap_MsSimpSolver_C t q) (ss⦇sb := cs'⦈)) ∧
         sr.sofp t q = sr.sofp s q"
proof -
  let ?S = "upd_scalars (dedicated_heap_MsSimpSolver_C t q) (ss⦇sb := cs'⦈)"
  have dc: "A ∩ sr.scfp s q c = {}" for c using dA sr.scfp_sofp[OF r, of c] by blast
  note cf = sr.screp_frame[OF sr.simp_rep_screp[OF r] fr dc]
  have scb: "sr.scblk t q c = sr.scblk s q c" for c using cf[of c] by (simp add: sr.scblk_def)
  have so: "sr.sofp t q = sr.sofp s q" by (simp add: sr.sofp_def scb)
  have stu_d: "ptr_span (stu q) ∩ A = {}" using dA sr.stu_sofp[of q s] by blast
  have seh_d: "ptr_span (seh q) ∩ A = {}" using dA sr.sfspan_sofp[of q SEh s] by auto
  have nsub: "¬ ptr_span q ⊆ A"
  proof
    assume "ptr_span q ⊆ A"
    then have "ptr_span (stu q) ⊆ A" using stu_span_sub[of q] by blast
    moreover have "ptr_span (stu q) ≠ {}" using ptr_span_self[of "stu q"] by blast
    ultimately show False using stu_d by blast
  qed
  have v: "IS_VALID(MsSimpSolver_C) t q"
    by (rule ptr_valid_frame_notin[OF lframe_typing[OF fr] nsub sr.simp_rep_valid[OF r]])
  have own_b: "cblk t (bp q) c ∩ ptr_span q = {}" for c
  proof -
    have "cblk t (bp q) c ∩ ptr_span (bp q) = {}" by (rule OWN_cblk_span[OF solver_rep_OWN[OF b]])
    moreover have "cblk t (bp q) c ∩ (ptr_span q - ptr_span (bp q)) = {}"
      using bd cblk_sfp[of t "bp q" c] by (auto simp: sr.sofp_def)
    ultimately show ?thesis by blast
  qed
  have "sr.simp_rep t q ?S"
    unfolding sr.simp_rep_def
  proof (intro conjI allI)
    show "IS_VALID(MsSimpSolver_C) t q" by (rule v)
    show "solver_rep t (bp q) (sb ?S)" using b by simp
    show "sr.screp t q c ?S" for c using cf[of c] by (cases c) simp_all
    show "sr.SOWN t q"
      unfolding sr.SOWN_def
    proof (intro conjI allI impI)
      show "sr.scblk t q c ∩ ptr_span q = {}" for c
        using sr.simp_rep_SOWN[OF r] by (simp add: sr.SOWN_def scb)
      show "sr.scblk t q c ∩ sr.scblk t q c' = {}" if "c ≠ c'" for c c'
        using sr.simp_rep_SOWN[OF r] that by (simp add: sr.SOWN_def scb)
      show "sr.scblk t q c ∩ sfp t (bp q) = {}" for c
        using bd sr.scblk_sofp[of s q c] by (auto simp: scb)
      show "cblk t (bp q) c ∩ ptr_span q = {}" for c by (rule own_b)
    qed
    show "heap_w32 t (stu q) = s_tmpunit ?S"
      using sr.simp_rep_tmpunit[OF r] sr.heap_w32_frame[OF fr stu_d] by simp
    show "simp_scalars (dedicated_heap_MsSimpSolver_C t q) ?S" by simp
    show "hfields t (seh q) = (core.simp_var_elim_order, PTR_COERCE(MsSimpSolver_C → unit) q)"
      using sr.simp_rep_hfields[OF r] sr.hfields_frame[OF fr seh_d] by simp
    show "coll_hook (hooks (sb ?S)) ≠ 0 ⟶ coll_ctx (hooks (sb ?S)) = ptr_val q"
      using hk by simp
  qed
  then show ?thesis using so by simp
qed

lemma sstep_dead_rep:
  assumes r0: "sr.simp_rep s0 q ss0" and st: "sstep s0 (bp q) Y t" and dY: "Y ∩ sr.sofp s0 q = {}"
    and dd: "Dead t (bp q)" and ck: "cks q t"
  shows "sr.SDead t q ∧ (∃S. sr.simp_rep t q S) ∧ sr.sofp t q = sr.sofp s0 q"
proof -
  obtain cs' where b: "solver_rep t (bp q) cs'" and fl: "failed cs'"
    using dd by (auto simp: Dead_def)
  obtain B2 where f2: "sfresh s0 (sfp s0 (bp q)) B2" and fr2: "lframe (sfp s0 (bp q) ∪ B2 ∪ Y) s0 t"
    and sub2: "sfp t (bp q) ⊆ sfp s0 (bp q) ∪ B2"
    using st by (auto simp: sstep_def)
  have dB: "(sfp s0 (bp q) ∪ B2) ∩ sr.sofp s0 q = {}"
    by (rule frame_sfresh_disj[OF f2])
       (use sr.simp_rep_sofp_sfp[OF r0] sr.simp_rep_typed[OF r0] sr.simp_rep_stack_disj[OF r0]
            sr.sofp_ssfp[of s0 q] in auto)
  have dA: "(sfp s0 (bp q) ∪ B2 ∪ Y) ∩ sr.sofp s0 q = {}" using dB dY by blast
  have bd: "sfp t (bp q) ∩ sr.sofp s0 q = {}" using sub2 dB by blast
  note K = simp_rep_keep_any[OF r0 fr2 dA b bd cks_hooks[OF b ck]]
  have "sr.SDead t q"
    by (rule sr.SDeadI[OF conjunct1[OF K]]) (simp add: fl)
  then show ?thesis using K by blast
qed

lemma nstep_otykD_otyk:
  assumes n: "nstep q X s t" and od: "otykD q s t"
  shows "otyk q s t"
  unfolding otyk_def
proof (intro allI impI)
  fix a assume a: "a ∉ sr.ssfp s q ∧ fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s)"
  obtain B where fB: "sfresh s (sr.ssfp s q) B" and sub: "sr.ssfp t q ⊆ sr.ssfp s q ∪ B"
    using n by (auto simp: nstep_def)
  have aB: "a ∉ B" using fB a by (auto simp: sfresh_def)
  have "heap_typing t a = heap_typing s a" using od a by (simp add: otykD_def)
  then show "heap_typing t a = heap_typing s a ∧ a ∉ sr.ssfp t q" using sub a aB by blast
qed

lemma nstep_dfr_otyk:
  assumes n: "nstep q X s t" and d: "Simp_Subsume.dfr q s t"
  shows "otyk q s t"
  by (rule nstep_otykD_otyk[OF n]) (use d in ‹simp add: otykD_def Simp_Subsume.dfr_def›)

lemma fstepG_dead_rep:
  assumes f: "fstepG q X s t" and d: "Simp_Subsume.dfr q s t" and ck: "cks q t"
  shows "sr.SDead t q ∧ (∃S. sr.simp_rep t q S) ∧ otyk q s t"
proof -
  obtain s0 ss0 Y where r0: "sr.simp_rep s0 q ss0" and st: "sstep s0 (bp q) Y t" and dY: "Y ∩ sr.sofp s0 q = {}"
    using f unfolding fstepG_def by blast
  have dd: "Dead t (bp q)" using d by (simp add: Simp_Subsume.dfr_def)
  note R = sstep_dead_rep[OF r0 st dY dd ck]
  have o: "otyk q s t" by (rule nstep_dfr_otyk[OF fstepG_nstep[OF f] d])
  show ?thesis using R o by blast
qed

end
