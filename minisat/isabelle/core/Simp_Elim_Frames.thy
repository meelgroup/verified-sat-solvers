theory Simp_Elim_Frames
  imports Simp_Strengthen2 Simp_Elim0
begin

section ‹The ‹okeep› invariant as a ‹runs_to_vcg› frame›

abbreviation odfld :: "MsSimpSolver_C ptr ⇒ MsOccurrence_C ptr ptr" where
  "odfld q ≡ PTR(MsOccurrence_C ptr) &(socc q→[''data_C''])"

lemma odata_heap: "odata s (socc q) = heap_MsOccurrence_C'ptr s (odfld q)"
  by (simp add: heap_MsOccurrenceVec_C_def)

lemma odfld_span: "ptr_span (odfld q) ⊆ ptr_span q"
proof -
  have "ptr_span (socc q) ⊆ ptr_span q"
    using field_tag_sub[where p=q and f="[''occurs_C'']"] by (simp add: size_of_def)
  then show ?thesis using occvec_data_span[of "socc q"] by blast
qed

lemma odfld_valid: "IS_VALID(MsSimpSolver_C) s q ⟹ IS_VALID(MsOccurrence_C ptr) s (odfld q)"
  apply (rule core.ptr_valid_addressable_field_field_lvalue)
   apply (rule core.ptr_valid_addressable_field_field_lvalue)
  apply (simp_all add: addressable_field_exec)
  done

lemma okeep_refl: "sdisj q s ⟹ okeep q s s"
  by (simp add: okeep_def)

lemma okeep_trans: "okeep q s t ⟹ okeep q t u ⟹ okeep q s u"
  by (simp add: okeep_def)

lemma ok_sdisj: "okeep q s t ⟹ sdisj q t"
  by (simp add: okeep_def)

lemma ok_anchor:
  "(sdisj q s ⟹ (⋀r t. okeep q s t ⟹ Q r t) ⟹ P) ⟹ okeep q inz s ⟹
   (⋀r t. okeep q inz t ⟹ Q r t) ⟹ P"
  by (meson ok_sdisj okeep_trans)

lemma lift_odata:
  assumes sd: "sdisj q (lift_global_heap g)"
  assumes ty: "∀a ∈ ptr_span q. hrs_htd h' a = hrs_htd (t_hrs_' g) a"
  assumes mem: "∀a ∈ ptr_span q. hrs_mem h' a = hrs_mem (t_hrs_' g) a"
  shows "odata (lift_global_heap (g⦇t_hrs_' := h', ghost'state_' := tbl'⦈)) (socc q) = odata (lift_global_heap g) (socc q)"
proof -
  let ?g' = "g⦇t_hrs_' := h', ghost'state_' := tbl'⦈"
  have rv: "root_ptr_valid (hrs_htd (t_hrs_' g)) q"
    using sd by (simp add: sdisj_def lift_global_heap_def)
  have rv': "root_ptr_valid (hrs_htd h') q"
    using rv root_ptr_valid_frame[of q "hrs_htd h'" "hrs_htd (t_hrs_' g)"] ty by simp
  have vx: "IS_VALID(MsOccurrence_C ptr) (lift_global_heap g) (odfld q)"
    by (rule odfld_valid) (use core.root_ptr_valid_ptr_valid[OF rv] in ‹simp add: lift_global_heap_def›)
  have vx': "IS_VALID(MsOccurrence_C ptr) (lift_global_heap ?g') (odfld q)"
    by (rule odfld_valid) (use core.root_ptr_valid_ptr_valid[OF rv'] in ‹simp add: lift_global_heap_def›)
  have mem': "∀a ∈ ptr_span (odfld q). hrs_mem h' a = hrs_mem (t_hrs_' g) a"
    using mem odfld_span[of q] by blast
  have "read_dedicated_heap h' (odfld q) = read_dedicated_heap (t_hrs_' g) (odfld q)"
    by (rule read_ded_eq[OF _ _ mem']) (use vx vx' in ‹simp_all add: lift_global_heap_def›)
  then show ?thesis by (simp add: odata_heap lift_global_heap_def)
qed


lemma realloc_rel_okeep:
  fixes p :: "'e::mem_type ptr"
  assumes rel: "(v, h', tbl') ∈ realloc_rel p n (t_hrs_' g, ghost'state_' g)"
    and pre: "realloc_pre (ghost'state_' g) p" and k: "okeep q inz (lift_global_heap g)"
  shows "okeep q inz (lift_global_heap (g⦇t_hrs_' := h', ghost'state_' := tbl'⦈))"
proof -
  have sd: "sdisj q (lift_global_heap g)" using k by (rule ok_sdisj)
  show ?thesis
    using realloc_rel_sskeep[OF rel pre sd] realloc_rel_qmem[OF rel pre sd] lift_odata[OF sd] k
    by (simp add: okeep_def sskeep_def)
qed

lemma free_rel_okeep:
  fixes p :: "'e::c_type ptr"
  assumes rel: "((), h', tbl') ∈ free_rel p (t_hrs_' g, ghost'state_' g)"
    and pre: "free_pre (ghost'state_' g) p" and k: "okeep q inz (lift_global_heap g)"
  shows "okeep q inz (lift_global_heap (g⦇t_hrs_' := h', ghost'state_' := tbl'⦈))"
proof -
  have sd: "sdisj q (lift_global_heap g)" using k by (rule ok_sdisj)
  show ?thesis
    using free_rel_sskeep[OF rel pre sd] free_rel_qmem[OF rel pre sd] lift_odata[OF sd] k
    by (simp add: okeep_def sskeep_def)
qed

lemma exec_realloc_ok:
  fixes p :: "'e::mem_type ptr"
  assumes k: "okeep q inz s" and Q: "⋀r t. okeep q inz t ⟹ Q (Result r) t"
  shows "exec_concrete lift_global_heap (do { guard (λs. realloc_pre (ghost'state_' s) p);
           assume_result_and_state
            (λsa. {(ra, ta). ∃a b tbl'.
                     (ra, (a, b), tbl') ∈ realloc_rel p (unat n) (t_hrs_' sa, ghost'state_' sa) ∧
                     ta = sa⦇t_hrs_' := (a, b), ghost'state_' := tbl'⦈}) }) ∙ s ?⦃Q⦄"
  apply (rule runs_to_partial_exec_concrete)
  apply runs_to_vcg
  subgoal for g v a b tbl' using Q realloc_rel_okeep[of v "(a, b)" tbl' p "unat n" g q inz] k by simp
  done

lemma exec_free_ok:
  fixes p :: "'e::c_type ptr"
  assumes k: "okeep q inz s" and Q: "⋀t. okeep q inz t ⟹ Q (Result ()) t"
  shows "exec_concrete lift_global_heap (do { guard (λs. free_pre (ghost'state_' s) p);
           assume_result_and_state
            (λsa. {(ra, ta). ∃a b tbl'.
                     ((), (a, b), tbl') ∈ free_rel p (t_hrs_' sa, ghost'state_' sa) ∧
                     ta = sa⦇t_hrs_' := (a, b), ghost'state_' := tbl'⦈}) }) ∙ s ?⦃Q⦄"
  apply (rule runs_to_partial_exec_concrete)
  apply runs_to_vcg
  subgoal for g a b tbl' using Q free_rel_okeep[of "(a, b)" tbl' p g q inz] k by simp
  done

lemma realloc_ints_L_ok:
  "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q (Result r) t) ⟹ realloc_ints_L p n ∙ s ?⦃Q⦄"
  unfolding realloc_ints_L_def ms_realloc_ints'_def by (rule exec_realloc_ok)

lemma free_ints_L_ok:
  "okeep q inz s ⟹ (⋀t. okeep q inz t ⟹ Q (Result ()) t) ⟹ free_ints_L p ∙ s ?⦃Q⦄"
  unfolding free_ints_L_def ms_free_ints'_def by (rule exec_free_ok)

lemma realloc_crefs_L_ok:
  "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q (Result r) t) ⟹ realloc_crefs_L p n ∙ s ?⦃Q⦄"
  unfolding realloc_crefs_L_def ms_realloc_crefs'_def by (rule exec_realloc_ok)

lemma free_crefs_L_ok:
  "okeep q inz s ⟹ (⋀t. okeep q inz t ⟹ Q (Result ()) t) ⟹ free_crefs_L p ∙ s ?⦃Q⦄"
  unfolding free_crefs_L_def ms_free_crefs'_def by (rule exec_free_ok)

lemma realloc_reals_L_ok:
  "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q (Result r) t) ⟹ realloc_reals_L p n ∙ s ?⦃Q⦄"
  unfolding realloc_reals_L_def ms_realloc_reals'_def by (rule exec_realloc_ok)

lemma free_reals_L_ok:
  "okeep q inz s ⟹ (⋀t. okeep q inz t ⟹ Q (Result ()) t) ⟹ free_reals_L p ∙ s ?⦃Q⦄"
  unfolding free_reals_L_def ms_free_reals'_def by (rule exec_free_ok)

lemma realloc_watchers_L_ok:
  "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q (Result r) t) ⟹ realloc_watchers_L p n ∙ s ?⦃Q⦄"
  unfolding realloc_watchers_L_def ms_realloc_watchers'_def by (rule exec_realloc_ok)

lemma free_watchers_L_ok:
  "okeep q inz s ⟹ (⋀t. okeep q inz t ⟹ Q (Result ()) t) ⟹ free_watchers_L p ∙ s ?⦃Q⦄"
  unfolding free_watchers_L_def ms_free_watchers'_def by (rule exec_free_ok)

lemma realloc_watch_lists_L_ok:
  "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q (Result r) t) ⟹ realloc_watch_lists_L p n ∙ s ?⦃Q⦄"
  unfolding realloc_watch_lists_L_def ms_realloc_watch_lists'_def by (rule exec_realloc_ok)

lemma free_watch_lists_L_ok:
  "okeep q inz s ⟹ (⋀t. okeep q inz t ⟹ Q (Result ()) t) ⟹ free_watch_lists_L p ∙ s ?⦃Q⦄"
  unfolding free_watch_lists_L_def ms_free_watch_lists'_def by (rule exec_free_ok)

lemma realloc_allocations_L_ok:
  "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q (Result r) t) ⟹ realloc_allocations_L p n ∙ s ?⦃Q⦄"
  unfolding realloc_allocations_L_def ms_realloc_allocations'_def by (rule exec_realloc_ok)

lemma free_allocations_L_ok:
  "okeep q inz s ⟹ (⋀t. okeep q inz t ⟹ Q (Result ()) t) ⟹ free_allocations_L p ∙ s ?⦃Q⦄"
  unfolding free_allocations_L_def ms_free_allocations'_def by (rule exec_free_ok)

lemma realloc_occurrences_L_ok:
  "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q (Result r) t) ⟹ realloc_occurrences_L p n ∙ s ?⦃Q⦄"
  unfolding realloc_occurrences_L_def ms_realloc_occurrences'_def by (rule exec_realloc_ok)

lemma free_occurrences_L_ok:
  "okeep q inz s ⟹ (⋀t. okeep q inz t ⟹ Q (Result ()) t) ⟹ free_occurrences_L p ∙ s ?⦃Q⦄"
  unfolding free_occurrences_L_def ms_free_occurrences'_def by (rule exec_free_ok)

lemmas ok_alloc = realloc_ints_L_ok free_ints_L_ok realloc_crefs_L_ok free_crefs_L_ok realloc_reals_L_ok free_reals_L_ok realloc_watchers_L_ok free_watchers_L_ok realloc_watch_lists_L_ok free_watch_lists_L_ok realloc_allocations_L_ok free_allocations_L_ok realloc_occurrences_L_ok free_occurrences_L_ok

subsection ‹Stack-allocated locals›

lemma ok_acquire:
  fixes p :: "'a::mem_type ptr"
  assumes k: "okeep q inz s" and al: "(p, d) ∈ stack_allocs n S TYPE('a) (heap_typing s)"
    and e: "heap_MsOccurrence_C'ptr u = heap_MsOccurrence_C'ptr s"
       "ghost'state_'' u = ghost'state_'' s" "heap_typing u = d"
  shows "okeep q inz u"
proof -
  have "root_ptr_valid (heap_typing s) q" using k by (simp add: okeep_def sdisj_def)
  then have "root_ptr_valid d q"
    by (rule stack_allocs_preserves_root_ptr_valid[OF al, rotated]) simp
  then show ?thesis using k e by (simp add: okeep_def sdisj_def odata_heap)
qed

lemma ok_release:
  fixes p :: "'a::mem_type ptr"
  assumes k: "okeep q inz t" and k0: "okeep q inz s" and al: "(p, d) ∈ stack_allocs n S TYPE('a) (heap_typing s)"
    and e: "heap_MsOccurrence_C'ptr u = heap_MsOccurrence_C'ptr t"
       "ghost'state_'' u = ghost'state_'' t" "heap_typing u = stack_releases n p (heap_typing t)"
  shows "okeep q inz u"
proof -
  have dj: "{ptr_val p ..+ n * size_of TYPE('a)} ∩ ptr_span q = {}"
    by (rule stack_alloc_sdisj[OF ok_sdisj[OF k0] al])
  have "root_ptr_valid (heap_typing t) q" using k by (simp add: okeep_def sdisj_def)
  then have "root_ptr_valid (stack_releases n p (heap_typing t)) q"
    using root_ptr_valid_frame[of q "stack_releases n p (heap_typing t)" "heap_typing t"]
          stack_releases_other[of _ p n "heap_typing t"] dj by blast
  then show ?thesis using k e by (simp add: okeep_def sdisj_def odata_heap)
qed

lemma ok_acq_MsHeap_C:
  "okeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsHeap_C) (heap_typing s) ⟹ okeep q inz (heap_MsHeap_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) ok_acquire) (simp_all add: heap_MsHeap_C.stack_ptr_acquire_def fold_keep)

lemma ok_rel_MsHeap_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsHeap_C) (heap_typing s)" "okeep q inz t" "okeep q inz s"
  shows "okeep q inz (heap_MsHeap_C.stack_ptr_release n p t)"
  by (rule ok_release[OF assms(2,3,1)]) (simp_all add: heap_MsHeap_C.stack_ptr_release_def fold_keep)

lemma ok_acq_MsArena_C:
  "okeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsArena_C) (heap_typing s) ⟹ okeep q inz (heap_MsArena_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) ok_acquire) (simp_all add: heap_MsArena_C.stack_ptr_acquire_def fold_keep)

lemma ok_rel_MsArena_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsArena_C) (heap_typing s)" "okeep q inz t" "okeep q inz s"
  shows "okeep q inz (heap_MsArena_C.stack_ptr_release n p t)"
  by (rule ok_release[OF assms(2,3,1)]) (simp_all add: heap_MsArena_C.stack_ptr_release_def fold_keep)

lemma ok_acq_MsClause_C:
  "okeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsClause_C) (heap_typing s) ⟹ okeep q inz (heap_MsClause_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) ok_acquire) (simp_all add: heap_MsClause_C.stack_ptr_acquire_def fold_keep)

lemma ok_rel_MsClause_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsClause_C) (heap_typing s)" "okeep q inz t" "okeep q inz s"
  shows "okeep q inz (heap_MsClause_C.stack_ptr_release n p t)"
  by (rule ok_release[OF assms(2,3,1)]) (simp_all add: heap_MsClause_C.stack_ptr_release_def fold_keep)

lemma ok_acq_MsSolver_C:
  "okeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsSolver_C) (heap_typing s) ⟹ okeep q inz (heap_MsSolver_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) ok_acquire) (simp_all add: heap_MsSolver_C.stack_ptr_acquire_def fold_keep)

lemma ok_rel_MsSolver_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsSolver_C) (heap_typing s)" "okeep q inz t" "okeep q inz s"
  shows "okeep q inz (heap_MsSolver_C.stack_ptr_release n p t)"
  by (rule ok_release[OF assms(2,3,1)]) (simp_all add: heap_MsSolver_C.stack_ptr_release_def fold_keep)

lemma ok_acq_MsIntSlot_C:
  "okeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsIntSlot_C) (heap_typing s) ⟹ okeep q inz (heap_MsIntSlot_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) ok_acquire) (simp_all add: heap_MsIntSlot_C.stack_ptr_acquire_def fold_keep)

lemma ok_rel_MsIntSlot_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsIntSlot_C) (heap_typing s)" "okeep q inz t" "okeep q inz s"
  shows "okeep q inz (heap_MsIntSlot_C.stack_ptr_release n p t)"
  by (rule ok_release[OF assms(2,3,1)]) (simp_all add: heap_MsIntSlot_C.stack_ptr_release_def fold_keep)

lemma ok_acq_MsWatcher_C:
  "okeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsWatcher_C) (heap_typing s) ⟹ okeep q inz (heap_MsWatcher_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) ok_acquire) (simp_all add: heap_MsWatcher_C.stack_ptr_acquire_def fold_keep)

lemma ok_rel_MsWatcher_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsWatcher_C) (heap_typing s)" "okeep q inz t" "okeep q inz s"
  shows "okeep q inz (heap_MsWatcher_C.stack_ptr_release n p t)"
  by (rule ok_release[OF assms(2,3,1)]) (simp_all add: heap_MsWatcher_C.stack_ptr_release_def fold_keep)

lemma ok_acq_MsRefQueue_C:
  "okeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsRefQueue_C) (heap_typing s) ⟹ okeep q inz (heap_MsRefQueue_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) ok_acquire) (simp_all add: heap_MsRefQueue_C.stack_ptr_acquire_def fold_keep)

lemma ok_rel_MsRefQueue_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsRefQueue_C) (heap_typing s)" "okeep q inz t" "okeep q inz s"
  shows "okeep q inz (heap_MsRefQueue_C.stack_ptr_release n p t)"
  by (rule ok_release[OF assms(2,3,1)]) (simp_all add: heap_MsRefQueue_C.stack_ptr_release_def fold_keep)

lemma ok_acq_MsWatchList_C:
  "okeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsWatchList_C) (heap_typing s) ⟹ okeep q inz (heap_MsWatchList_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) ok_acquire) (simp_all add: heap_MsWatchList_C.stack_ptr_acquire_def fold_keep)

lemma ok_rel_MsWatchList_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsWatchList_C) (heap_typing s)" "okeep q inz t" "okeep q inz s"
  shows "okeep q inz (heap_MsWatchList_C.stack_ptr_release n p t)"
  by (rule ok_release[OF assms(2,3,1)]) (simp_all add: heap_MsWatchList_C.stack_ptr_release_def fold_keep)

lemma ok_acq_MsAllocation_C:
  "okeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsAllocation_C) (heap_typing s) ⟹ okeep q inz (heap_MsAllocation_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) ok_acquire) (simp_all add: heap_MsAllocation_C.stack_ptr_acquire_def fold_keep)

lemma ok_rel_MsAllocation_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsAllocation_C) (heap_typing s)" "okeep q inz t" "okeep q inz s"
  shows "okeep q inz (heap_MsAllocation_C.stack_ptr_release n p t)"
  by (rule ok_release[OF assms(2,3,1)]) (simp_all add: heap_MsAllocation_C.stack_ptr_release_def fold_keep)

lemma ok_acq_MsOccurrence_C:
  "okeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsOccurrence_C) (heap_typing s) ⟹ okeep q inz (heap_MsOccurrence_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) ok_acquire) (simp_all add: heap_MsOccurrence_C.stack_ptr_acquire_def fold_keep)

lemma ok_rel_MsOccurrence_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsOccurrence_C) (heap_typing s)" "okeep q inz t" "okeep q inz s"
  shows "okeep q inz (heap_MsOccurrence_C.stack_ptr_release n p t)"
  by (rule ok_release[OF assms(2,3,1)]) (simp_all add: heap_MsOccurrence_C.stack_ptr_release_def fold_keep)

lemma ok_acq_MsWatchListVec_C:
  "okeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsWatchListVec_C) (heap_typing s) ⟹ okeep q inz (heap_MsWatchListVec_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) ok_acquire) (simp_all add: heap_MsWatchListVec_C.stack_ptr_acquire_def fold_keep)

lemma ok_rel_MsWatchListVec_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsWatchListVec_C) (heap_typing s)" "okeep q inz t" "okeep q inz s"
  shows "okeep q inz (heap_MsWatchListVec_C.stack_ptr_release n p t)"
  by (rule ok_release[OF assms(2,3,1)]) (simp_all add: heap_MsWatchListVec_C.stack_ptr_release_def fold_keep)

lemma ok_acq_w64:
  "okeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(64 word) (heap_typing s) ⟹ okeep q inz (heap_w64.stack_ptr_acquire n vs p d s)"
  by (erule (1) ok_acquire) (simp_all add: heap_w64.stack_ptr_acquire_def fold_keep)

lemma ok_rel_w64:
  assumes "(p, d) ∈ stack_allocs n S TYPE(64 word) (heap_typing s)" "okeep q inz t" "okeep q inz s"
  shows "okeep q inz (heap_w64.stack_ptr_release n p t)"
  by (rule ok_release[OF assms(2,3,1)]) (simp_all add: heap_w64.stack_ptr_release_def fold_keep)

lemma ok_acq_w32:
  "okeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(32 word) (heap_typing s) ⟹ okeep q inz (heap_w32.stack_ptr_acquire n vs p d s)"
  by (erule (1) ok_acquire) (simp_all add: heap_w32.stack_ptr_acquire_def fold_keep)

lemma ok_rel_w32:
  assumes "(p, d) ∈ stack_allocs n S TYPE(32 word) (heap_typing s)" "okeep q inz t" "okeep q inz s"
  shows "okeep q inz (heap_w32.stack_ptr_release n p t)"
  by (rule ok_release[OF assms(2,3,1)]) (simp_all add: heap_w32.stack_ptr_release_def fold_keep)

lemma ok_acq_w8:
  "okeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(8 word) (heap_typing s) ⟹ okeep q inz (heap_w8.stack_ptr_acquire n vs p d s)"
  by (erule (1) ok_acquire) (simp_all add: heap_w8.stack_ptr_acquire_def fold_keep)

lemma ok_rel_w8:
  assumes "(p, d) ∈ stack_allocs n S TYPE(8 word) (heap_typing s)" "okeep q inz t" "okeep q inz s"
  shows "okeep q inz (heap_w8.stack_ptr_release n p t)"
  by (rule ok_release[OF assms(2,3,1)]) (simp_all add: heap_w8.stack_ptr_release_def fold_keep)

lemma ok_acq_w32_ptr:
  "okeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(32 word ptr) (heap_typing s) ⟹ okeep q inz (heap_w32'ptr.stack_ptr_acquire n vs p d s)"
  by (erule (1) ok_acquire) (simp_all add: heap_w32'ptr.stack_ptr_acquire_def fold_keep)

lemma ok_rel_w32_ptr:
  assumes "(p, d) ∈ stack_allocs n S TYPE(32 word ptr) (heap_typing s)" "okeep q inz t" "okeep q inz s"
  shows "okeep q inz (heap_w32'ptr.stack_ptr_release n p t)"
  by (rule ok_release[OF assms(2,3,1)]) (simp_all add: heap_w32'ptr.stack_ptr_release_def fold_keep)

lemma ok_acq_MsReal_C_ptr:
  "okeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsReal_C ptr) (heap_typing s) ⟹ okeep q inz (heap_MsReal_C'ptr.stack_ptr_acquire n vs p d s)"
  by (erule (1) ok_acquire) (simp_all add: heap_MsReal_C'ptr.stack_ptr_acquire_def fold_keep)

lemma ok_rel_MsReal_C_ptr:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsReal_C ptr) (heap_typing s)" "okeep q inz t" "okeep q inz s"
  shows "okeep q inz (heap_MsReal_C'ptr.stack_ptr_release n p t)"
  by (rule ok_release[OF assms(2,3,1)]) (simp_all add: heap_MsReal_C'ptr.stack_ptr_release_def fold_keep)

lemma ok_acq_unit_ptr:
  "okeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(unit ptr) (heap_typing s) ⟹ okeep q inz (heap_unit'ptr.stack_ptr_acquire n vs p d s)"
  by (erule (1) ok_acquire) (simp_all add: heap_unit'ptr.stack_ptr_acquire_def fold_keep)

lemma ok_rel_unit_ptr:
  assumes "(p, d) ∈ stack_allocs n S TYPE(unit ptr) (heap_typing s)" "okeep q inz t" "okeep q inz s"
  shows "okeep q inz (heap_unit'ptr.stack_ptr_release n p t)"
  by (rule ok_release[OF assms(2,3,1)]) (simp_all add: heap_unit'ptr.stack_ptr_release_def fold_keep)

lemma ok_acq_MsArena_C_ptr:
  "okeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsArena_C ptr) (heap_typing s) ⟹ okeep q inz (heap_MsArena_C'ptr.stack_ptr_acquire n vs p d s)"
  by (erule (1) ok_acquire) (simp_all add: heap_MsArena_C'ptr.stack_ptr_acquire_def fold_keep)

lemma ok_rel_MsArena_C_ptr:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsArena_C ptr) (heap_typing s)" "okeep q inz t" "okeep q inz s"
  shows "okeep q inz (heap_MsArena_C'ptr.stack_ptr_release n p t)"
  by (rule ok_release[OF assms(2,3,1)]) (simp_all add: heap_MsArena_C'ptr.stack_ptr_release_def fold_keep)

lemma ok_acq_MsWatcher_C_ptr:
  "okeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsWatcher_C ptr) (heap_typing s) ⟹ okeep q inz (heap_MsWatcher_C'ptr.stack_ptr_acquire n vs p d s)"
  by (erule (1) ok_acquire) (simp_all add: heap_MsWatcher_C'ptr.stack_ptr_acquire_def fold_keep)

lemma ok_rel_MsWatcher_C_ptr:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsWatcher_C ptr) (heap_typing s)" "okeep q inz t" "okeep q inz s"
  shows "okeep q inz (heap_MsWatcher_C'ptr.stack_ptr_release n p t)"
  by (rule ok_release[OF assms(2,3,1)]) (simp_all add: heap_MsWatcher_C'ptr.stack_ptr_release_def fold_keep)

lemma ok_acq_MsWatchList_C_ptr:
  "okeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsWatchList_C ptr) (heap_typing s) ⟹ okeep q inz (heap_MsWatchList_C'ptr.stack_ptr_acquire n vs p d s)"
  by (erule (1) ok_acquire) (simp_all add: heap_MsWatchList_C'ptr.stack_ptr_acquire_def fold_keep)

lemma ok_rel_MsWatchList_C_ptr:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsWatchList_C ptr) (heap_typing s)" "okeep q inz t" "okeep q inz s"
  shows "okeep q inz (heap_MsWatchList_C'ptr.stack_ptr_release n p t)"
  by (rule ok_release[OF assms(2,3,1)]) (simp_all add: heap_MsWatchList_C'ptr.stack_ptr_release_def fold_keep)

lemma ok_acq_MsAllocation_C_ptr:
  "okeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsAllocation_C ptr) (heap_typing s) ⟹ okeep q inz (heap_MsAllocation_C'ptr.stack_ptr_acquire n vs p d s)"
  by (erule (1) ok_acquire) (simp_all add: heap_MsAllocation_C'ptr.stack_ptr_acquire_def fold_keep)

lemma ok_rel_MsAllocation_C_ptr:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsAllocation_C ptr) (heap_typing s)" "okeep q inz t" "okeep q inz s"
  shows "okeep q inz (heap_MsAllocation_C'ptr.stack_ptr_release n p t)"
  by (rule ok_release[OF assms(2,3,1)]) (simp_all add: heap_MsAllocation_C'ptr.stack_ptr_release_def fold_keep)

lemma ok_acq_MsLit_C:
  "okeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsLit_C) (heap_typing s) ⟹ okeep q inz (heap_MsLit_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) ok_acquire) (simp_all add: heap_MsLit_C.stack_ptr_acquire_def fold_keep)

lemma ok_rel_MsLit_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsLit_C) (heap_typing s)" "okeep q inz t" "okeep q inz s"
  shows "okeep q inz (heap_MsLit_C.stack_ptr_release n p t)"
  by (rule ok_release[OF assms(2,3,1)]) (simp_all add: heap_MsLit_C.stack_ptr_release_def fold_keep)

lemma ok_acq_MsReal_C:
  "okeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsReal_C) (heap_typing s) ⟹ okeep q inz (heap_MsReal_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) ok_acquire) (simp_all add: heap_MsReal_C.stack_ptr_acquire_def fold_keep)

lemma ok_rel_MsReal_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsReal_C) (heap_typing s)" "okeep q inz t" "okeep q inz s"
  shows "okeep q inz (heap_MsReal_C.stack_ptr_release n p t)"
  by (rule ok_release[OF assms(2,3,1)]) (simp_all add: heap_MsReal_C.stack_ptr_release_def fold_keep)

lemma ok_acq_MsLbool_C:
  "okeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsLbool_C) (heap_typing s) ⟹ okeep q inz (heap_MsLbool_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) ok_acquire) (simp_all add: heap_MsLbool_C.stack_ptr_acquire_def fold_keep)

lemma ok_rel_MsLbool_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsLbool_C) (heap_typing s)" "okeep q inz t" "okeep q inz s"
  shows "okeep q inz (heap_MsLbool_C.stack_ptr_release n p t)"
  by (rule ok_release[OF assms(2,3,1)]) (simp_all add: heap_MsLbool_C.stack_ptr_release_def fold_keep)

lemma ok_acq_MsRealF_C:
  "okeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsRealF_C) (heap_typing s) ⟹ okeep q inz (heap_MsRealF_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) ok_acquire) (simp_all add: heap_MsRealF_C.stack_ptr_acquire_def fold_keep)

lemma ok_rel_MsRealF_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsRealF_C) (heap_typing s)" "okeep q inz t" "okeep q inz s"
  shows "okeep q inz (heap_MsRealF_C.stack_ptr_release n p t)"
  by (rule ok_release[OF assms(2,3,1)]) (simp_all add: heap_MsRealF_C.stack_ptr_release_def fold_keep)

lemma ok_acq_MsIntVec_C:
  "okeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsIntVec_C) (heap_typing s) ⟹ okeep q inz (heap_MsIntVec_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) ok_acquire) (simp_all add: heap_MsIntVec_C.stack_ptr_acquire_def fold_keep)

lemma ok_rel_MsIntVec_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsIntVec_C) (heap_typing s)" "okeep q inz t" "okeep q inz s"
  shows "okeep q inz (heap_MsIntVec_C.stack_ptr_release n p t)"
  by (rule ok_release[OF assms(2,3,1)]) (simp_all add: heap_MsIntVec_C.stack_ptr_release_def fold_keep)

lemma ok_acq_MsCRefVec_C:
  "okeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsCRefVec_C) (heap_typing s) ⟹ okeep q inz (heap_MsCRefVec_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) ok_acquire) (simp_all add: heap_MsCRefVec_C.stack_ptr_acquire_def fold_keep)

lemma ok_rel_MsCRefVec_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsCRefVec_C) (heap_typing s)" "okeep q inz t" "okeep q inz s"
  shows "okeep q inz (heap_MsCRefVec_C.stack_ptr_release n p t)"
  by (rule ok_release[OF assms(2,3,1)]) (simp_all add: heap_MsCRefVec_C.stack_ptr_release_def fold_keep)

lemma ok_acq_MsRealVec_C:
  "okeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsRealVec_C) (heap_typing s) ⟹ okeep q inz (heap_MsRealVec_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) ok_acquire) (simp_all add: heap_MsRealVec_C.stack_ptr_acquire_def fold_keep)

lemma ok_rel_MsRealVec_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsRealVec_C) (heap_typing s)" "okeep q inz t" "okeep q inz s"
  shows "okeep q inz (heap_MsRealVec_C.stack_ptr_release n p t)"
  by (rule ok_release[OF assms(2,3,1)]) (simp_all add: heap_MsRealVec_C.stack_ptr_release_def fold_keep)

lemma ok_acq_MsWatcherVec_C:
  "okeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsWatcherVec_C) (heap_typing s) ⟹ okeep q inz (heap_MsWatcherVec_C.stack_ptr_acquire n vs p d s)"
  by (erule (1) ok_acquire) (simp_all add: heap_MsWatcherVec_C.stack_ptr_acquire_def fold_keep)

lemma ok_rel_MsWatcherVec_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsWatcherVec_C) (heap_typing s)" "okeep q inz t" "okeep q inz s"
  shows "okeep q inz (heap_MsWatcherVec_C.stack_ptr_release n p t)"
  by (rule ok_release[OF assms(2,3,1)]) (simp_all add: heap_MsWatcherVec_C.stack_ptr_release_def fold_keep)

lemma ok_acq_MsClause_C_extra_C_struct:
  "okeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsClause_C'extra_C'struct) (heap_typing s) ⟹ okeep q inz (heap_MsClause_C'extra_C'struct.stack_ptr_acquire n vs p d s)"
  by (erule (1) ok_acquire) (simp_all add: heap_MsClause_C'extra_C'struct.stack_ptr_acquire_def fold_keep)

lemma ok_rel_MsClause_C_extra_C_struct:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsClause_C'extra_C'struct) (heap_typing s)" "okeep q inz t" "okeep q inz s"
  shows "okeep q inz (heap_MsClause_C'extra_C'struct.stack_ptr_release n p t)"
  by (rule ok_release[OF assms(2,3,1)]) (simp_all add: heap_MsClause_C'extra_C'struct.stack_ptr_release_def fold_keep)

lemma ok_acq_s64:
  "okeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(64 signed word) (heap_typing s) ⟹ okeep q inz (heap_s64.stack_ptr_acquire n vs p d s)"
  by (erule (1) ok_acquire) (simp_all add: heap_s64.stack_ptr_acquire_def fold_keep)

lemma ok_rel_s64:
  assumes "(p, d) ∈ stack_allocs n S TYPE(64 signed word) (heap_typing s)" "okeep q inz t" "okeep q inz s"
  shows "okeep q inz (heap_s64.stack_ptr_release n p t)"
  by (rule ok_release[OF assms(2,3,1)]) (simp_all add: heap_s64.stack_ptr_release_def fold_keep)

lemma ok_acq_s32:
  "okeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(32 signed word) (heap_typing s) ⟹ okeep q inz (heap_s32.stack_ptr_acquire n vs p d s)"
  by (erule (1) ok_acquire) (simp_all add: heap_s32.stack_ptr_acquire_def fold_keep)

lemma ok_rel_s32:
  assumes "(p, d) ∈ stack_allocs n S TYPE(32 signed word) (heap_typing s)" "okeep q inz t" "okeep q inz s"
  shows "okeep q inz (heap_s32.stack_ptr_release n p t)"
  by (rule ok_release[OF assms(2,3,1)]) (simp_all add: heap_s32.stack_ptr_release_def fold_keep)

lemma ok_acq_s32_ptr:
  "okeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(32 signed word ptr) (heap_typing s) ⟹ okeep q inz (heap_s32'ptr.stack_ptr_acquire n vs p d s)"
  by (erule (1) ok_acquire) (simp_all add: heap_s32'ptr.stack_ptr_acquire_def fold_keep)

lemma ok_rel_s32_ptr:
  assumes "(p, d) ∈ stack_allocs n S TYPE(32 signed word ptr) (heap_typing s)" "okeep q inz t" "okeep q inz s"
  shows "okeep q inz (heap_s32'ptr.stack_ptr_release n p t)"
  by (rule ok_release[OF assms(2,3,1)]) (simp_all add: heap_s32'ptr.stack_ptr_release_def fold_keep)

lemmas ok_acq = ok_acq_MsHeap_C ok_acq_MsArena_C ok_acq_MsClause_C ok_acq_MsSolver_C ok_acq_MsIntSlot_C ok_acq_MsWatcher_C ok_acq_MsRefQueue_C ok_acq_MsWatchList_C ok_acq_MsAllocation_C ok_acq_MsOccurrence_C ok_acq_MsWatchListVec_C ok_acq_w64 ok_acq_w32 ok_acq_w8 ok_acq_w32_ptr ok_acq_MsReal_C_ptr ok_acq_unit_ptr ok_acq_MsArena_C_ptr ok_acq_MsWatcher_C_ptr ok_acq_MsWatchList_C_ptr ok_acq_MsAllocation_C_ptr ok_acq_MsLit_C ok_acq_MsReal_C ok_acq_MsLbool_C ok_acq_MsRealF_C ok_acq_MsIntVec_C ok_acq_MsCRefVec_C ok_acq_MsRealVec_C ok_acq_MsWatcherVec_C ok_acq_MsClause_C_extra_C_struct ok_acq_s64 ok_acq_s32 ok_acq_s32_ptr
lemmas ok_rel = ok_rel_MsHeap_C ok_rel_MsArena_C ok_rel_MsClause_C ok_rel_MsSolver_C ok_rel_MsIntSlot_C ok_rel_MsWatcher_C ok_rel_MsRefQueue_C ok_rel_MsWatchList_C ok_rel_MsAllocation_C ok_rel_MsOccurrence_C ok_rel_MsWatchListVec_C ok_rel_w64 ok_rel_w32 ok_rel_w8 ok_rel_w32_ptr ok_rel_MsReal_C_ptr ok_rel_unit_ptr ok_rel_MsArena_C_ptr ok_rel_MsWatcher_C_ptr ok_rel_MsWatchList_C_ptr ok_rel_MsAllocation_C_ptr ok_rel_MsLit_C ok_rel_MsReal_C ok_rel_MsLbool_C ok_rel_MsRealF_C ok_rel_MsIntVec_C ok_rel_MsCRefVec_C ok_rel_MsRealVec_C ok_rel_MsWatcherVec_C ok_rel_MsClause_C_extra_C_struct ok_rel_s64 ok_rel_s32 ok_rel_s32_ptr

text ‹Every state update other than a write of an occurrence-table data pointer.›
lemma ok_upd:
  "okeep q inz (heap_w64_update g0 t) = okeep q inz t"
  "okeep q inz (heap_w32_update g1 t) = okeep q inz t"
  "okeep q inz (heap_w8_update g2 t) = okeep q inz t"
  "okeep q inz (heap_w32'ptr_update g3 t) = okeep q inz t"
  "okeep q inz (heap_MsReal_C'ptr_update g4 t) = okeep q inz t"
  "okeep q inz (heap_unit'ptr_update g5 t) = okeep q inz t"
  "okeep q inz (heap_MsArena_C'ptr_update g6 t) = okeep q inz t"
  "okeep q inz (heap_MsWatcher_C'ptr_update g7 t) = okeep q inz t"
  "okeep q inz (heap_MsWatchList_C'ptr_update g8 t) = okeep q inz t"
  "okeep q inz (heap_MsAllocation_C'ptr_update g9 t) = okeep q inz t"
  "okeep q inz (heap_MsLit_C_update g10 t) = okeep q inz t"
  "okeep q inz (heap_MsReal_C_update g11 t) = okeep q inz t"
  "okeep q inz (heap_MsLbool_C_update g12 t) = okeep q inz t"
  "okeep q inz (heap_MsRealF_C_update g13 t) = okeep q inz t"
  "okeep q inz (heap_MsIntVec_C_update g14 t) = okeep q inz t"
  "okeep q inz (heap_MsCRefVec_C_update g15 t) = okeep q inz t"
  "okeep q inz (heap_MsRealVec_C_update g16 t) = okeep q inz t"
  "okeep q inz (heap_MsWatcherVec_C_update g17 t) = okeep q inz t"
  "okeep q inz (heap_MsClause_C'extra_C'struct_update g18 t) = okeep q inz t"
  "okeep q inz (dedicated_heap_MsClause_C_update g19 t) = okeep q inz t"
  "okeep q inz (dedicated_heap_MsAllocation_C_update g20 t) = okeep q inz t"
  "okeep q inz (dedicated_heap_MsWatchList_C_update g21 t) = okeep q inz t"
  "okeep q inz (dedicated_heap_MsRefQueue_C_update g22 t) = okeep q inz t"
  "okeep q inz (dedicated_heap_MsWatcher_C_update g23 t) = okeep q inz t"
  "okeep q inz (dedicated_heap_MsWatchListVec_C_update g24 t) = okeep q inz t"
  "okeep q inz (dedicated_heap_MsArena_C_update g25 t) = okeep q inz t"
  "okeep q inz (dedicated_heap_MsHeap_C_update g26 t) = okeep q inz t"
  "okeep q inz (dedicated_heap_MsSolver_C_update g27 t) = okeep q inz t"
  "okeep q inz (dedicated_heap_MsOccurrenceVec_C_update g28 t) = okeep q inz t"
  "okeep q inz (dedicated_heap_MsOccurrence_C_update g29 t) = okeep q inz t"
  "okeep q inz (dedicated_heap_MsSimpSolver_C_update g30 t) = okeep q inz t"
  "okeep q inz (heap_MsIntSlot_C_map p0 h0 t) = okeep q inz t"
  "okeep q inz (heap_MsOccurrence_C_map p1 h1 t) = okeep q inz t"
  "okeep q inz (heap_MsWatchListVec_C_map p2 h2 t) = okeep q inz t"
  "okeep q inz (heap_MsArena_C_map p3 h3 t) = okeep q inz t"
  "okeep q inz (heap_MsClause_C_map p4 h4 t) = okeep q inz t"
  "okeep q inz (heap_MsAllocation_C_map p5 h5 t) = okeep q inz t"
  "okeep q inz (heap_MsRefQueue_C_map p6 h6 t) = okeep q inz t"
  "okeep q inz (heap_MsWatchList_C_map p7 h7 t) = okeep q inz t"
  "okeep q inz (heap_MsWatcher_C_map p8 h8 t) = okeep q inz t"
  "okeep q inz (heap_MsHeap_C_map p9 h9 t) = okeep q inz t"
  "okeep q inz (heap_MsSolver_C_map p10 h10 t) = okeep q inz t"
  by (simp_all add: okeep_def sdisj_def odata_heap heap_MsIntSlot_C_map_def heap_MsOccurrence_C_map_def heap_MsWatchListVec_C_map_def heap_MsArena_C_map_def heap_MsClause_C_map_def heap_MsAllocation_C_map_def heap_MsRefQueue_C_map_def heap_MsWatchList_C_map_def heap_MsWatcher_C_map_def heap_MsHeap_C_map_def heap_MsSolver_C_map_def)

lemma ok_occv_map:
  "okeep q inz t ⟹ MsOccurrenceVec_C.data_C (f (heap_MsOccurrenceVec_C t (socc q))) = odata t (socc q) ⟹
   okeep q inz (heap_MsOccurrenceVec_C_map (socc q) f t)"
  unfolding okeep_def by (simp add: sdisj_def odata_heap heap_MsOccurrenceVec_C_map_def)

lemma oc_maps:
  "heap_MsOccurrence_C'ptr (heap_MsHeap_C_map p1 g1 h) = heap_MsOccurrence_C'ptr h"
  "heap_MsOccurrence_C'ptr (heap_MsRefQueue_C_map p2 g2 h) = heap_MsOccurrence_C'ptr h"
  "heap_MsOccurrence_C'ptr (heap_MsSolver_C_map p3 g3 h) = heap_MsOccurrence_C'ptr h"
  by (simp_all add: heap_MsHeap_C_map_def heap_MsRefQueue_C_map_def heap_MsSolver_C_map_def heap_MsArena_C_map_def
    heap_MsWatchListVec_C_map_def)

lemma oc_simp_occ: "occurs_C (heap_MsSimpSolver_C t q) = heap_MsOccurrenceVec_C t (socc q)"
  by (simp add: heap_MsSimpSolver_C_def)

lemma ok_simp_map:
  assumes k: "okeep q inz t" and e: "MsOccurrenceVec_C.data_C (occurs_C (f (heap_MsSimpSolver_C t q))) = odata t (socc q)"
  shows "okeep q inz (heap_MsSimpSolver_C_map q f t)"
proof -
  have o: "heap_MsOccurrence_C'ptr (heap_MsSimpSolver_C_map q f t) (odfld q) = MsOccurrenceVec_C.data_C (occurs_C (f (heap_MsSimpSolver_C t q)))"
    unfolding heap_MsSimpSolver_C_map_def by (simp add: oc_maps heap_MsOccurrenceVec_C_map_def)
  have ty: "heap_typing (heap_MsSimpSolver_C_map q f t) = heap_typing t"
    "ghost'state_'' (heap_MsSimpSolver_C_map q f t) = ghost'state_'' t"
    unfolding heap_MsSimpSolver_C_map_def by simp_all
  show ?thesis using k e o ty by (simp add: okeep_def sdisj_def odata_heap)
qed

lemma okeep_cong:
  "okeep q inz t ⟹ heap_MsOccurrence_C'ptr u = heap_MsOccurrence_C'ptr t ⟹
   heap_typing u = heap_typing t ⟹ ghost'state_'' u = ghost'state_'' t ⟹ okeep q inz u"
  unfolding okeep_def by (simp add: sdisj_def odata_heap)

method ok = (assumption | (rule ok_acq, (ok)[1], (assumption | (simp; fail))) | (rule ok_rel, assumption, (ok)[1], (ok)[1]) |
  (simp (no_asm) only: ok_upd, ((ok)[1])?) | (rule ok_simp_map[rotated], (simp add: oc_simp_occ; fail), (ok)[1]) |
  (erule okeep_cong; simp (no_asm); fail))

named_theorems okv "runs_to_vcg rules keeping okeep (instantiate q and inz)"

lemma whileLoop_okv[okv]:
  "okeep q inz s ⟹ (⋀a u. C a u ⟹ okeep q inz u ⟹ B a ∙ u ?⦃λ_ u'. okeep q inz u'⦄) ⟹
   (⋀r u. okeep q inz u ⟹ P r u) ⟹ whileLoop C B a ∙ s ?⦃P⦄"
  by (rule runs_to_partial_whileLoop[where I="λ_ u. okeep q inz u"]) auto

section ‹Callees›

lemma ms_vec_reserve'_ok: "okeep q inz s ⟹ ms_vec_reserve' x1 x2 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_vec_reserve'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_vec_reserve'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_vec_reserve' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_reserve'_ok]) auto

lemma ms_vec_init'_ok: "okeep q inz s ⟹ ms_vec_init' x1 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_vec_init'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_vec_init'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_vec_init' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_init'_ok]) auto

lemma ms_vec_push'_ok: "okeep q inz s ⟹ ms_vec_push' x1 x2 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_vec_push'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_vec_push'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_vec_push' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_push'_ok]) auto

lemma ms_vec_get'_ok: "okeep q inz s ⟹ ms_vec_get' x1 x2 x3 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_vec_get'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_vec_get'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_vec_get' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_get'_ok]) auto

lemma ms_vec_set'_ok: "okeep q inz s ⟹ ms_vec_set' x1 x2 x3 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_vec_set'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_vec_set'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_vec_set' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_set'_ok]) auto

lemma ms_vec_pop'_ok: "okeep q inz s ⟹ ms_vec_pop' x1 x2 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_vec_pop'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_vec_pop'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_vec_pop' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_pop'_ok]) auto

lemma ms_vec_shrink'_ok: "okeep q inz s ⟹ ms_vec_shrink' x1 x2 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_vec_shrink'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_vec_shrink'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_vec_shrink' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_shrink'_ok]) auto

lemma ms_vec_grow_to'_ok: "okeep q inz s ⟹ ms_vec_grow_to' x1 x2 x3 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_vec_grow_to'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_vec_grow_to'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_vec_grow_to' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_grow_to'_ok]) auto

lemma ms_vec_copy'_ok: "okeep q inz s ⟹ ms_vec_copy' x1 x2 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_vec_copy'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_vec_copy'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_vec_copy' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_copy'_ok]) auto

lemma ms_vec_clear'_ok: "okeep q inz s ⟹ ms_vec_clear' x1 x2 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_vec_clear'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_vec_clear'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_vec_clear' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_clear'_ok]) auto

lemma ms_vec_move'_ok: "okeep q inz s ⟹ ms_vec_move' x1 x2 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_vec_move'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_vec_move'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_vec_move' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_move'_ok]) auto

lemma ms_cref_vec_init'_ok: "okeep q inz s ⟹ ms_cref_vec_init' x1 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_cref_vec_init'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_cref_vec_init'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_cref_vec_init' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_cref_vec_init'_ok]) auto

lemma ms_cref_vec_reserve'_ok: "okeep q inz s ⟹ ms_cref_vec_reserve' x1 x2 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_cref_vec_reserve'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_cref_vec_reserve'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_cref_vec_reserve' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_cref_vec_reserve'_ok]) auto

lemma ms_cref_vec_push'_ok: "okeep q inz s ⟹ ms_cref_vec_push' x1 x2 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_cref_vec_push'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_cref_vec_push'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_cref_vec_push' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_cref_vec_push'_ok]) auto

lemma ms_cref_vec_clear'_ok: "okeep q inz s ⟹ ms_cref_vec_clear' x1 x2 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_cref_vec_clear'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_cref_vec_clear'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_cref_vec_clear' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_cref_vec_clear'_ok]) auto

lemma ms_watcher_vec_reserve'_ok: "okeep q inz s ⟹ ms_watcher_vec_reserve' x1 x2 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_watcher_vec_reserve'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_watcher_vec_reserve'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_watcher_vec_reserve' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_watcher_vec_reserve'_ok]) auto

lemma ms_watcher_vec_push'_ok: "okeep q inz s ⟹ ms_watcher_vec_push' x1 x2 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_watcher_vec_push'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_watcher_vec_push'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_watcher_vec_push' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_watcher_vec_push'_ok]) auto

lemma literal_selection_sort'_ok: "okeep q inz s ⟹ literal_selection_sort' x1 x2 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding literal_selection_sort'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma literal_selection_sort'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ literal_selection_sort' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF literal_selection_sort'_ok]) auto

lemma literal_sort'_ok: "okeep q inz s ⟹ literal_sort' x1 x2 ∙ s ?⦃λ_ t. okeep q inz t⦄"
proof -
  have "∀a n s. okeep q inz s ⟶ literal_sort' a n ∙ s ?⦃λ_ t. okeep q inz t⦄"
    apply (rule literal_sort'.induct)
      apply (rule adm2_partial)
     apply simp
    apply (intro allI impI)
    subgoal premises p for f a n s
    proof -
      have IHv: "⋀s a n Q. okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ f a n ∙ s ?⦃Q⦄"
        using p(1) by (blast intro: runs_to_partial_weaken)
      show ?thesis
        using p(2)
        supply IHv[runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
        apply runs_to_vcg
        apply (all ok)
        done
    qed
    done
  then show "okeep q inz s ⟹ literal_sort' x1 x2 ∙ s ?⦃λ_ t. okeep q inz t⦄" by blast
qed

lemma literal_sort'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ literal_sort' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF literal_sort'_ok]) auto

lemma arena_reserve_slot'_ok: "okeep q inz s ⟹ arena_reserve_slot' x1 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding arena_reserve_slot'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma arena_reserve_slot'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ arena_reserve_slot' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF arena_reserve_slot'_ok]) auto

lemma ms_clause_calc_abstraction'_ok: "okeep q inz s ⟹ ms_clause_calc_abstraction' x1 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_clause_calc_abstraction'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_clause_calc_abstraction'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_clause_calc_abstraction' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_clause_calc_abstraction'_ok]) auto

lemma ms_clause_create'_ok: "okeep q inz s ⟹ ms_clause_create' x1 x2 x3 x4 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_clause_create'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_clause_create'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_clause_create' x1 x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_clause_create'_ok]) auto

lemma ms_clause_release'_ok: "okeep q inz s ⟹ ms_clause_release' x1 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_clause_release'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_clause_release'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_clause_release' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_clause_release'_ok]) auto

lemma ms_arena_alloc'_ok: "okeep q inz s ⟹ ms_arena_alloc' x1 x2 x3 x4 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_arena_alloc'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_arena_alloc'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_arena_alloc' x1 x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_arena_alloc'_ok]) auto

lemma solver_fail'_ok: "okeep q inz s ⟹ solver_fail' x1 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding solver_fail'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma solver_fail'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ solver_fail' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF solver_fail'_ok]) auto

lemma clause_watches'_ok: "okeep q inz s ⟹ clause_watches' x1 x2 x3 x4 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding clause_watches'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma clause_watches'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ clause_watches' x1 x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF clause_watches'_ok]) auto

lemma ms_solver_clean_watch'_ok: "okeep q inz s ⟹ ms_solver_clean_watch' x1 x2 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_solver_clean_watch'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_solver_clean_watch'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_solver_clean_watch' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_clean_watch'_ok]) auto

lemma ms_solver_clean_all_watches'_ok: "okeep q inz s ⟹ ms_solver_clean_all_watches' x1 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_solver_clean_all_watches'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_solver_clean_all_watches'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_solver_clean_all_watches' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_clean_all_watches'_ok]) auto

lemma ms_solver_value'_ok: "okeep q inz s ⟹ ms_solver_value' x1 x2 x3 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_solver_value'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_solver_value'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_solver_value' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_value'_ok]) auto

lemma ms_solver_unchecked_enqueue'_ok: "okeep q inz s ⟹ ms_solver_unchecked_enqueue' x1 x2 x3 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_solver_unchecked_enqueue'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_solver_unchecked_enqueue'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_solver_unchecked_enqueue' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_unchecked_enqueue'_ok]) auto

lemma pg_kloop_ok: "okeep q inz s ⟹ pg_kloop p l lp lt c fl w vp ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding pg_kloop_def
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma pg_kloop_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ pg_kloop p l lp lt c fl w vp ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pg_kloop_ok]) auto

lemma pg_ctail_ok: "okeep q inz s ⟹ pg_ctail p e en cr i j ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding pg_ctail_def
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma pg_ctail_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ pg_ctail p e en cr i j ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pg_ctail_ok]) auto

lemma pg_after_ok: "okeep q inz s ⟹ pg_after p l e en lp cfl i j cr lt c fl fi w vp ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding pg_after_def
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma pg_after_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ pg_after p l e en lp cfl i j cr lt c fl fi w vp ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pg_after_ok]) auto

lemma pg_body_ok: "okeep q inz s ⟹ pg_body p l e en lp cfl i j b vp ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding pg_body_def
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma pg_body_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ pg_body p l e en lp cfl i j b vp ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pg_body_ok]) auto

lemma pg_iter_ok: "okeep q inz s ⟹ pg_iter p l e en lp x ∙ s ?⦃λ_ t. okeep q inz t⦄"
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply (cases x)
  apply (simp only: pg_iter_def prod.case)
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma pg_iter_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ pg_iter p l e en lp x ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pg_iter_ok]) auto

lemma pg_obody_ok: "okeep q inz s ⟹ pg_obody p l x ∙ s ?⦃λ_ t. okeep q inz t⦄"
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply (cases x)
  apply (simp only: pg_obody_def prod.case)
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma pg_obody_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ pg_obody p l x ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pg_obody_ok]) auto

lemma pg_fin_ok: "okeep q inz s ⟹ pg_fin p cf cfl np ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding pg_fin_def
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma pg_fin_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ pg_fin p cf cfl np ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF pg_fin_ok]) auto

lemma ms_solver_propagate'_ok: "okeep q inz s ⟹ ms_solver_propagate' x1 x2 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding pg_fold
  supply okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_solver_propagate'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_solver_propagate' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_propagate'_ok]) auto

lemma ms_solver_attach_clause'_ok: "okeep q inz s ⟹ ms_solver_attach_clause' x1 x2 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_solver_attach_clause'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_solver_attach_clause'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_solver_attach_clause' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_attach_clause'_ok]) auto

lemma ms_solver_add_clause'_ok: "okeep q inz s ⟹ ms_solver_add_clause' x1 x2 x3 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_solver_add_clause'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_solver_add_clause'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_solver_add_clause' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_add_clause'_ok]) auto

lemma ms_arena_free'_ok: "okeep q inz s ⟹ ms_arena_free' x1 x2 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_arena_free'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_arena_free'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_arena_free' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_arena_free'_ok]) auto

lemma watch_index'_ok: "okeep q inz s ⟹ watch_index' x1 x2 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding watch_index'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma watch_index'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ watch_index' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF watch_index'_ok]) auto

lemma watch_remove'_ok: "okeep q inz s ⟹ watch_remove' x1 x2 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding watch_remove'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma watch_remove'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ watch_remove' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF watch_remove'_ok]) auto

lemma ms_solver_detach_clause'_ok: "okeep q inz s ⟹ ms_solver_detach_clause' x1 x2 x3 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_solver_detach_clause'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_solver_detach_clause'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_solver_detach_clause' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_detach_clause'_ok]) auto

lemma ms_solver_locked'_ok: "okeep q inz s ⟹ ms_solver_locked' x1 x2 x3 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_solver_locked'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_solver_locked'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_solver_locked' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_locked'_ok]) auto

lemma ms_solver_remove_clause'_ok: "okeep q inz s ⟹ ms_solver_remove_clause' x1 x2 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_solver_remove_clause'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_solver_remove_clause'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_solver_remove_clause' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_remove_clause'_ok]) auto

lemma ms_solver_satisfied'_ok: "okeep q inz s ⟹ ms_solver_satisfied' x1 x2 x3 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_solver_satisfied'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_solver_satisfied'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_solver_satisfied' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_satisfied'_ok]) auto

lemma ms_solver_enqueue'_ok: "okeep q inz s ⟹ ms_solver_enqueue' x1 x2 x3 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_solver_enqueue'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_solver_enqueue'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_solver_enqueue' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_enqueue'_ok]) auto

lemma ms_solver_new_decision_level'_ok: "okeep q inz s ⟹ ms_solver_new_decision_level' x1 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_solver_new_decision_level'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_solver_new_decision_level'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_solver_new_decision_level' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_new_decision_level'_ok]) auto

text ‹The float unit only frames memory.›
lemma float_okv[okv]:
  "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_real_gt' x y ∙ s ?⦃Q⦄"
  "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_real_lt' x y ∙ s ?⦃Q⦄"
  "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_real_le' x y ∙ s ?⦃Q⦄"
  "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_real_ge' x y ∙ s ?⦃Q⦄"
  by (all ‹rule runs_to_partial_of_runs_to,
      simp add: ms_real_gt'_spec ms_real_lt'_spec ms_real_le'_spec ms_real_ge'_spec›)

lemma solver_var_order'_ok: "okeep q inz s ⟹ solver_var_order' x1 x2 x3 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding solver_var_order'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma solver_var_order'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ solver_var_order' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF solver_var_order'_ok]) auto

lemma heap_percolate_up'_ok: "okeep q inz s ⟹ heap_percolate_up' x1 x2 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding heap_percolate_up'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma heap_percolate_up'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ heap_percolate_up' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF heap_percolate_up'_ok]) auto

lemma ms_heap_insert'_ok: "okeep q inz s ⟹ ms_heap_insert' x1 x2 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_heap_insert'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_heap_insert'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_heap_insert' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_heap_insert'_ok]) auto

lemma ms_solver_cancel_until'_ok: "okeep q inz s ⟹ ms_solver_cancel_until' x1 x2 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_solver_cancel_until'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_solver_cancel_until'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_solver_cancel_until' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_cancel_until'_ok]) auto

lemma simp_var'_ok:
  fixes inz :: lifted_globals
  shows "okeep q inz s ⟹ simp_var' x1 x2 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding simp_var'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma simp_var'_okv[okv]:
  fixes inz :: lifted_globals
  shows "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ simp_var' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF simp_var'_ok]) auto

lemma heap_percolate_down'_ok:
  fixes inz :: lifted_globals
  shows "okeep q inz s ⟹ heap_percolate_down' x1 x2 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding heap_percolate_down'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma heap_percolate_down'_okv[okv]:
  fixes inz :: lifted_globals
  shows "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ heap_percolate_down' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF heap_percolate_down'_ok]) auto

lemma ms_heap_update'_ok:
  fixes inz :: lifted_globals
  shows "okeep q inz s ⟹ ms_heap_update' x1 x2 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_heap_update'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_heap_update'_okv[okv]:
  fixes inz :: lifted_globals
  shows "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_heap_update' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_heap_update'_ok]) auto

lemma ms_simp_update_elim_heap'_ok:
  fixes inz :: lifted_globals
  shows "okeep q inz s ⟹ ms_simp_update_elim_heap' x1 x2 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_simp_update_elim_heap'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_simp_update_elim_heap'_okv[okv]:
  fixes inz :: lifted_globals
  shows "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_simp_update_elim_heap' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_simp_update_elim_heap'_ok]) auto

lemma ms_simp_smudge'_ok:
  fixes inz :: lifted_globals
  shows "okeep q inz s ⟹ ms_simp_smudge' x1 x2 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_simp_smudge'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_simp_smudge'_okv[okv]:
  fixes inz :: lifted_globals
  shows "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_simp_smudge' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_simp_smudge'_ok]) auto

lemma ms_simp_remove_clause'_ok:
  fixes inz :: lifted_globals
  shows "okeep q inz s ⟹ ms_simp_remove_clause' x1 x2 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_simp_remove_clause'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_simp_remove_clause'_okv[okv]:
  fixes inz :: lifted_globals
  shows "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_simp_remove_clause' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_simp_remove_clause'_ok]) auto


lemma ms_simp_clean_occ'_ok:
  fixes inz :: lifted_globals
  shows "okeep q inz s ⟹ ms_simp_clean_occ' x1 x2 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_simp_clean_occ'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_simp_clean_occ'_okv[okv]:
  fixes inz :: lifted_globals
  shows "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_simp_clean_occ' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_simp_clean_occ'_ok]) auto

lemma ms_heap_increase'_ok:
  fixes inz :: lifted_globals
  shows "okeep q inz s ⟹ ms_heap_increase' x1 x2 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_heap_increase'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_heap_increase'_okv[okv]:
  fixes inz :: lifted_globals
  shows "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_heap_increase' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_heap_increase'_ok]) auto

lemma ms_queue_insert'_ok:
  fixes inz :: lifted_globals
  shows "okeep q inz s ⟹ ms_queue_insert' x1 x2 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_queue_insert'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
    report_partial[runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_queue_insert'_okv[okv]:
  fixes inz :: lifted_globals
  shows "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_queue_insert' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_queue_insert'_ok]) auto

section ‹The elimination's simplifier callees›

lemma simp_merge_premises'_ok: "okeep q inz s ⟹ simp_merge_premises' q x2 x3 x4 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding simp_merge_premises'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma simp_merge_premises'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ simp_merge_premises' q x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF simp_merge_premises'_ok]) auto

lemma ms_simp_merge_size'_ok: "okeep q inz s ⟹ ms_simp_merge_size' q x2 x3 x4 x5 x6 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_simp_merge_size'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_simp_merge_size'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_simp_merge_size' q x2 x3 x4 x5 x6 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_simp_merge_size'_ok]) auto

lemma ms_simp_merge'_ok: "okeep q inz s ⟹ ms_simp_merge' q x2 x3 x4 x5 x6 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_simp_merge'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_simp_merge'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_simp_merge' q x2 x3 x4 x5 x6 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_simp_merge'_ok]) auto

lemma simp_record_literal'_ok: "okeep q inz s ⟹ simp_record_literal' q x2 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding simp_record_literal'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma simp_record_literal'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ simp_record_literal' q x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF simp_record_literal'_ok]) auto

lemma simp_record_clause'_ok: "okeep q inz s ⟹ simp_record_clause' q x2 x3 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding simp_record_clause'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma simp_record_clause'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ simp_record_clause' q x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF simp_record_clause'_ok]) auto

lemma ms_simp_implied'_ok: "okeep q inz s ⟹ ms_simp_implied' q x2 x3 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_simp_implied'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_simp_implied'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_simp_implied' q x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_simp_implied'_ok]) auto

lemma ms_simp_add_clause'_ok: "okeep q inz s ⟹ ms_simp_add_clause' q x2 x3 ∙ s ?⦃λ_ t. okeep q inz t⦄"
  unfolding ms_simp_add_clause'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ok_alloc[where q=q and inz=inz, runs_to_vcg] okv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ok?›)
  done

lemma ms_simp_add_clause'_okv[okv]: "okeep q inz s ⟹ (⋀r t. okeep q inz t ⟹ Q r t) ⟹ ms_simp_add_clause' q x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_simp_add_clause'_ok]) auto

section ‹The hypothesis ‹ocp_hyp››

text ‹The caller-cell disjointness premises of ‹ocp_hyp› are not needed: the
  writes to the caller cells are ‹heap_w8›/‹heap_w32› writes, which never
  change the occurrence-table data pointer.›
theorem ocp_hyp_holds: "ocp_hyp q"
  unfolding ocp_hyp_def
  by (intro conjI allI impI; (rule ms_simp_clean_occ'_ok ms_simp_merge_size'_ok ms_simp_merge'_ok simp_record_clause'_ok
        simp_record_literal'_ok ms_simp_remove_clause'_ok ms_simp_add_clause'_ok; assumption))

end
