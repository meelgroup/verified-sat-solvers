(* SIMP_PLAN WP4 class (c), SAddClause2: the simp-mode ms_simp_add_clause on
   the simplifier state (sr.simp_rep), built on SAddClause (the base
   ms_solver_add_clause under swf) and SInput (hkeep: the base hooks are kept
   by the code, needed for the release-only outcome). *)
theory SAddClause2
  imports SAddClause SInput
begin

section ‹The base hooks survive ‹ms_solver_add_clause› and the calls of ‹ms_simp_implied››

text ‹As in SInput (‹ms_solver_new_var'_hk›): partial-correctness lemmas keeping ‹hkeep›; the
  solver argument is the embedded base ‹bp q›.  First the stack slots of every type.›

lemma bhk_fold: "(⋀i x. bhk q (f i x) = bhk q x) ⟹ bhk q (fold f xs x) = bhk q x"
  by (induct xs arbitrary: x) simp_all

lemma bhk_ht[simp]: "bhk q (heap_typing_update f t) = bhk q t"
  by (simp add: bhk_def)

lemma hk_acq_MsHeap_C:
  "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsHeap_C) (heap_typing s) ⟹
   hkeep q inz (heap_MsHeap_C.stack_ptr_acquire n vs p d s)"
proof -
  have "bhk q (heap_MsHeap_C.stack_ptr_acquire n vs p d s) = bhk q s"
    unfolding heap_MsHeap_C.stack_ptr_acquire_def by (simp add: bhk_fold)
  then show "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsHeap_C) (heap_typing s) ⟹
   hkeep q inz (heap_MsHeap_C.stack_ptr_acquire n vs p d s)"
    unfolding hkeep_def using sk_acq_MsHeap_C[of q inz s p d n S vs] by simp
qed

lemma hk_rel_MsHeap_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsHeap_C) (heap_typing s)" "hkeep q inz t" "hkeep q inz s"
  shows "hkeep q inz (heap_MsHeap_C.stack_ptr_release n p t)"
proof -
  have "bhk q (heap_MsHeap_C.stack_ptr_release n p t) = bhk q t"
    unfolding heap_MsHeap_C.stack_ptr_release_def by (simp add: bhk_fold)
  then show ?thesis
    using sk_rel_MsHeap_C[OF assms(1) hkeep_sskeep[OF assms(2)] hkeep_sskeep[OF assms(3)]] hkeep_bhk[OF assms(2)]
    unfolding hkeep_def by simp
qed

lemma hk_acq_MsArena_C:
  "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsArena_C) (heap_typing s) ⟹
   hkeep q inz (heap_MsArena_C.stack_ptr_acquire n vs p d s)"
proof -
  have "bhk q (heap_MsArena_C.stack_ptr_acquire n vs p d s) = bhk q s"
    unfolding heap_MsArena_C.stack_ptr_acquire_def by (simp add: bhk_fold)
  then show "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsArena_C) (heap_typing s) ⟹
   hkeep q inz (heap_MsArena_C.stack_ptr_acquire n vs p d s)"
    unfolding hkeep_def using sk_acq_MsArena_C[of q inz s p d n S vs] by simp
qed

lemma hk_rel_MsArena_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsArena_C) (heap_typing s)" "hkeep q inz t" "hkeep q inz s"
  shows "hkeep q inz (heap_MsArena_C.stack_ptr_release n p t)"
proof -
  have "bhk q (heap_MsArena_C.stack_ptr_release n p t) = bhk q t"
    unfolding heap_MsArena_C.stack_ptr_release_def by (simp add: bhk_fold)
  then show ?thesis
    using sk_rel_MsArena_C[OF assms(1) hkeep_sskeep[OF assms(2)] hkeep_sskeep[OF assms(3)]] hkeep_bhk[OF assms(2)]
    unfolding hkeep_def by simp
qed

lemma hk_acq_MsClause_C:
  "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsClause_C) (heap_typing s) ⟹
   hkeep q inz (heap_MsClause_C.stack_ptr_acquire n vs p d s)"
proof -
  have "bhk q (heap_MsClause_C.stack_ptr_acquire n vs p d s) = bhk q s"
    unfolding heap_MsClause_C.stack_ptr_acquire_def by (simp add: bhk_fold)
  then show "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsClause_C) (heap_typing s) ⟹
   hkeep q inz (heap_MsClause_C.stack_ptr_acquire n vs p d s)"
    unfolding hkeep_def using sk_acq_MsClause_C[of q inz s p d n S vs] by simp
qed

lemma hk_rel_MsClause_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsClause_C) (heap_typing s)" "hkeep q inz t" "hkeep q inz s"
  shows "hkeep q inz (heap_MsClause_C.stack_ptr_release n p t)"
proof -
  have "bhk q (heap_MsClause_C.stack_ptr_release n p t) = bhk q t"
    unfolding heap_MsClause_C.stack_ptr_release_def by (simp add: bhk_fold)
  then show ?thesis
    using sk_rel_MsClause_C[OF assms(1) hkeep_sskeep[OF assms(2)] hkeep_sskeep[OF assms(3)]] hkeep_bhk[OF assms(2)]
    unfolding hkeep_def by simp
qed

lemma hk_acq_MsIntSlot_C:
  "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsIntSlot_C) (heap_typing s) ⟹
   hkeep q inz (heap_MsIntSlot_C.stack_ptr_acquire n vs p d s)"
proof -
  have "bhk q (heap_MsIntSlot_C.stack_ptr_acquire n vs p d s) = bhk q s"
    unfolding heap_MsIntSlot_C.stack_ptr_acquire_def by (simp add: bhk_fold)
  then show "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsIntSlot_C) (heap_typing s) ⟹
   hkeep q inz (heap_MsIntSlot_C.stack_ptr_acquire n vs p d s)"
    unfolding hkeep_def using sk_acq_MsIntSlot_C[of q inz s p d n S vs] by simp
qed

lemma hk_rel_MsIntSlot_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsIntSlot_C) (heap_typing s)" "hkeep q inz t" "hkeep q inz s"
  shows "hkeep q inz (heap_MsIntSlot_C.stack_ptr_release n p t)"
proof -
  have "bhk q (heap_MsIntSlot_C.stack_ptr_release n p t) = bhk q t"
    unfolding heap_MsIntSlot_C.stack_ptr_release_def by (simp add: bhk_fold)
  then show ?thesis
    using sk_rel_MsIntSlot_C[OF assms(1) hkeep_sskeep[OF assms(2)] hkeep_sskeep[OF assms(3)]] hkeep_bhk[OF assms(2)]
    unfolding hkeep_def by simp
qed

lemma hk_acq_MsWatcher_C:
  "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsWatcher_C) (heap_typing s) ⟹
   hkeep q inz (heap_MsWatcher_C.stack_ptr_acquire n vs p d s)"
proof -
  have "bhk q (heap_MsWatcher_C.stack_ptr_acquire n vs p d s) = bhk q s"
    unfolding heap_MsWatcher_C.stack_ptr_acquire_def by (simp add: bhk_fold)
  then show "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsWatcher_C) (heap_typing s) ⟹
   hkeep q inz (heap_MsWatcher_C.stack_ptr_acquire n vs p d s)"
    unfolding hkeep_def using sk_acq_MsWatcher_C[of q inz s p d n S vs] by simp
qed

lemma hk_rel_MsWatcher_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsWatcher_C) (heap_typing s)" "hkeep q inz t" "hkeep q inz s"
  shows "hkeep q inz (heap_MsWatcher_C.stack_ptr_release n p t)"
proof -
  have "bhk q (heap_MsWatcher_C.stack_ptr_release n p t) = bhk q t"
    unfolding heap_MsWatcher_C.stack_ptr_release_def by (simp add: bhk_fold)
  then show ?thesis
    using sk_rel_MsWatcher_C[OF assms(1) hkeep_sskeep[OF assms(2)] hkeep_sskeep[OF assms(3)]] hkeep_bhk[OF assms(2)]
    unfolding hkeep_def by simp
qed

lemma hk_acq_MsRefQueue_C:
  "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsRefQueue_C) (heap_typing s) ⟹
   hkeep q inz (heap_MsRefQueue_C.stack_ptr_acquire n vs p d s)"
proof -
  have "bhk q (heap_MsRefQueue_C.stack_ptr_acquire n vs p d s) = bhk q s"
    unfolding heap_MsRefQueue_C.stack_ptr_acquire_def by (simp add: bhk_fold)
  then show "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsRefQueue_C) (heap_typing s) ⟹
   hkeep q inz (heap_MsRefQueue_C.stack_ptr_acquire n vs p d s)"
    unfolding hkeep_def using sk_acq_MsRefQueue_C[of q inz s p d n S vs] by simp
qed

lemma hk_rel_MsRefQueue_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsRefQueue_C) (heap_typing s)" "hkeep q inz t" "hkeep q inz s"
  shows "hkeep q inz (heap_MsRefQueue_C.stack_ptr_release n p t)"
proof -
  have "bhk q (heap_MsRefQueue_C.stack_ptr_release n p t) = bhk q t"
    unfolding heap_MsRefQueue_C.stack_ptr_release_def by (simp add: bhk_fold)
  then show ?thesis
    using sk_rel_MsRefQueue_C[OF assms(1) hkeep_sskeep[OF assms(2)] hkeep_sskeep[OF assms(3)]] hkeep_bhk[OF assms(2)]
    unfolding hkeep_def by simp
qed

lemma hk_acq_MsWatchList_C:
  "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsWatchList_C) (heap_typing s) ⟹
   hkeep q inz (heap_MsWatchList_C.stack_ptr_acquire n vs p d s)"
proof -
  have "bhk q (heap_MsWatchList_C.stack_ptr_acquire n vs p d s) = bhk q s"
    unfolding heap_MsWatchList_C.stack_ptr_acquire_def by (simp add: bhk_fold)
  then show "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsWatchList_C) (heap_typing s) ⟹
   hkeep q inz (heap_MsWatchList_C.stack_ptr_acquire n vs p d s)"
    unfolding hkeep_def using sk_acq_MsWatchList_C[of q inz s p d n S vs] by simp
qed

lemma hk_rel_MsWatchList_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsWatchList_C) (heap_typing s)" "hkeep q inz t" "hkeep q inz s"
  shows "hkeep q inz (heap_MsWatchList_C.stack_ptr_release n p t)"
proof -
  have "bhk q (heap_MsWatchList_C.stack_ptr_release n p t) = bhk q t"
    unfolding heap_MsWatchList_C.stack_ptr_release_def by (simp add: bhk_fold)
  then show ?thesis
    using sk_rel_MsWatchList_C[OF assms(1) hkeep_sskeep[OF assms(2)] hkeep_sskeep[OF assms(3)]] hkeep_bhk[OF assms(2)]
    unfolding hkeep_def by simp
qed

lemma hk_acq_MsAllocation_C:
  "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsAllocation_C) (heap_typing s) ⟹
   hkeep q inz (heap_MsAllocation_C.stack_ptr_acquire n vs p d s)"
proof -
  have "bhk q (heap_MsAllocation_C.stack_ptr_acquire n vs p d s) = bhk q s"
    unfolding heap_MsAllocation_C.stack_ptr_acquire_def by (simp add: bhk_fold)
  then show "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsAllocation_C) (heap_typing s) ⟹
   hkeep q inz (heap_MsAllocation_C.stack_ptr_acquire n vs p d s)"
    unfolding hkeep_def using sk_acq_MsAllocation_C[of q inz s p d n S vs] by simp
qed

lemma hk_rel_MsAllocation_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsAllocation_C) (heap_typing s)" "hkeep q inz t" "hkeep q inz s"
  shows "hkeep q inz (heap_MsAllocation_C.stack_ptr_release n p t)"
proof -
  have "bhk q (heap_MsAllocation_C.stack_ptr_release n p t) = bhk q t"
    unfolding heap_MsAllocation_C.stack_ptr_release_def by (simp add: bhk_fold)
  then show ?thesis
    using sk_rel_MsAllocation_C[OF assms(1) hkeep_sskeep[OF assms(2)] hkeep_sskeep[OF assms(3)]] hkeep_bhk[OF assms(2)]
    unfolding hkeep_def by simp
qed

lemma hk_acq_MsOccurrence_C:
  "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsOccurrence_C) (heap_typing s) ⟹
   hkeep q inz (heap_MsOccurrence_C.stack_ptr_acquire n vs p d s)"
proof -
  have "bhk q (heap_MsOccurrence_C.stack_ptr_acquire n vs p d s) = bhk q s"
    unfolding heap_MsOccurrence_C.stack_ptr_acquire_def by (simp add: bhk_fold)
  then show "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsOccurrence_C) (heap_typing s) ⟹
   hkeep q inz (heap_MsOccurrence_C.stack_ptr_acquire n vs p d s)"
    unfolding hkeep_def using sk_acq_MsOccurrence_C[of q inz s p d n S vs] by simp
qed

lemma hk_rel_MsOccurrence_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsOccurrence_C) (heap_typing s)" "hkeep q inz t" "hkeep q inz s"
  shows "hkeep q inz (heap_MsOccurrence_C.stack_ptr_release n p t)"
proof -
  have "bhk q (heap_MsOccurrence_C.stack_ptr_release n p t) = bhk q t"
    unfolding heap_MsOccurrence_C.stack_ptr_release_def by (simp add: bhk_fold)
  then show ?thesis
    using sk_rel_MsOccurrence_C[OF assms(1) hkeep_sskeep[OF assms(2)] hkeep_sskeep[OF assms(3)]] hkeep_bhk[OF assms(2)]
    unfolding hkeep_def by simp
qed

lemma hk_acq_MsWatchListVec_C:
  "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsWatchListVec_C) (heap_typing s) ⟹
   hkeep q inz (heap_MsWatchListVec_C.stack_ptr_acquire n vs p d s)"
proof -
  have "bhk q (heap_MsWatchListVec_C.stack_ptr_acquire n vs p d s) = bhk q s"
    unfolding heap_MsWatchListVec_C.stack_ptr_acquire_def by (simp add: bhk_fold)
  then show "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsWatchListVec_C) (heap_typing s) ⟹
   hkeep q inz (heap_MsWatchListVec_C.stack_ptr_acquire n vs p d s)"
    unfolding hkeep_def using sk_acq_MsWatchListVec_C[of q inz s p d n S vs] by simp
qed

lemma hk_rel_MsWatchListVec_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsWatchListVec_C) (heap_typing s)" "hkeep q inz t" "hkeep q inz s"
  shows "hkeep q inz (heap_MsWatchListVec_C.stack_ptr_release n p t)"
proof -
  have "bhk q (heap_MsWatchListVec_C.stack_ptr_release n p t) = bhk q t"
    unfolding heap_MsWatchListVec_C.stack_ptr_release_def by (simp add: bhk_fold)
  then show ?thesis
    using sk_rel_MsWatchListVec_C[OF assms(1) hkeep_sskeep[OF assms(2)] hkeep_sskeep[OF assms(3)]] hkeep_bhk[OF assms(2)]
    unfolding hkeep_def by simp
qed

lemma hk_acq_MsOccurrenceVec_C:
  "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsOccurrenceVec_C) (heap_typing s) ⟹
   hkeep q inz (heap_MsOccurrenceVec_C.stack_ptr_acquire n vs p d s)"
proof -
  have "bhk q (heap_MsOccurrenceVec_C.stack_ptr_acquire n vs p d s) = bhk q s"
    unfolding heap_MsOccurrenceVec_C.stack_ptr_acquire_def by (simp add: bhk_fold)
  then show "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsOccurrenceVec_C) (heap_typing s) ⟹
   hkeep q inz (heap_MsOccurrenceVec_C.stack_ptr_acquire n vs p d s)"
    unfolding hkeep_def using sk_acq_MsOccurrenceVec_C[of q inz s p d n S vs] by simp
qed

lemma hk_rel_MsOccurrenceVec_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsOccurrenceVec_C) (heap_typing s)" "hkeep q inz t" "hkeep q inz s"
  shows "hkeep q inz (heap_MsOccurrenceVec_C.stack_ptr_release n p t)"
proof -
  have "bhk q (heap_MsOccurrenceVec_C.stack_ptr_release n p t) = bhk q t"
    unfolding heap_MsOccurrenceVec_C.stack_ptr_release_def by (simp add: bhk_fold)
  then show ?thesis
    using sk_rel_MsOccurrenceVec_C[OF assms(1) hkeep_sskeep[OF assms(2)] hkeep_sskeep[OF assms(3)]] hkeep_bhk[OF assms(2)]
    unfolding hkeep_def by simp
qed

lemma hk_acq_w64:
  "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(64 word) (heap_typing s) ⟹
   hkeep q inz (heap_w64.stack_ptr_acquire n vs p d s)"
proof -
  have "bhk q (heap_w64.stack_ptr_acquire n vs p d s) = bhk q s"
    unfolding heap_w64.stack_ptr_acquire_def by (simp add: bhk_fold)
  then show "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(64 word) (heap_typing s) ⟹
   hkeep q inz (heap_w64.stack_ptr_acquire n vs p d s)"
    unfolding hkeep_def using sk_acq_w64[of q inz s p d n S vs] by simp
qed

lemma hk_rel_w64:
  assumes "(p, d) ∈ stack_allocs n S TYPE(64 word) (heap_typing s)" "hkeep q inz t" "hkeep q inz s"
  shows "hkeep q inz (heap_w64.stack_ptr_release n p t)"
proof -
  have "bhk q (heap_w64.stack_ptr_release n p t) = bhk q t"
    unfolding heap_w64.stack_ptr_release_def by (simp add: bhk_fold)
  then show ?thesis
    using sk_rel_w64[OF assms(1) hkeep_sskeep[OF assms(2)] hkeep_sskeep[OF assms(3)]] hkeep_bhk[OF assms(2)]
    unfolding hkeep_def by simp
qed

lemma hk_acq_w32:
  "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(32 word) (heap_typing s) ⟹
   hkeep q inz (heap_w32.stack_ptr_acquire n vs p d s)"
proof -
  have "bhk q (heap_w32.stack_ptr_acquire n vs p d s) = bhk q s"
    unfolding heap_w32.stack_ptr_acquire_def by (simp add: bhk_fold)
  then show "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(32 word) (heap_typing s) ⟹
   hkeep q inz (heap_w32.stack_ptr_acquire n vs p d s)"
    unfolding hkeep_def using sk_acq_w32[of q inz s p d n S vs] by simp
qed

lemma hk_rel_w32:
  assumes "(p, d) ∈ stack_allocs n S TYPE(32 word) (heap_typing s)" "hkeep q inz t" "hkeep q inz s"
  shows "hkeep q inz (heap_w32.stack_ptr_release n p t)"
proof -
  have "bhk q (heap_w32.stack_ptr_release n p t) = bhk q t"
    unfolding heap_w32.stack_ptr_release_def by (simp add: bhk_fold)
  then show ?thesis
    using sk_rel_w32[OF assms(1) hkeep_sskeep[OF assms(2)] hkeep_sskeep[OF assms(3)]] hkeep_bhk[OF assms(2)]
    unfolding hkeep_def by simp
qed

lemma hk_acq_w8:
  "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(8 word) (heap_typing s) ⟹
   hkeep q inz (heap_w8.stack_ptr_acquire n vs p d s)"
proof -
  have "bhk q (heap_w8.stack_ptr_acquire n vs p d s) = bhk q s"
    unfolding heap_w8.stack_ptr_acquire_def by (simp add: bhk_fold)
  then show "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(8 word) (heap_typing s) ⟹
   hkeep q inz (heap_w8.stack_ptr_acquire n vs p d s)"
    unfolding hkeep_def using sk_acq_w8[of q inz s p d n S vs] by simp
qed

lemma hk_rel_w8:
  assumes "(p, d) ∈ stack_allocs n S TYPE(8 word) (heap_typing s)" "hkeep q inz t" "hkeep q inz s"
  shows "hkeep q inz (heap_w8.stack_ptr_release n p t)"
proof -
  have "bhk q (heap_w8.stack_ptr_release n p t) = bhk q t"
    unfolding heap_w8.stack_ptr_release_def by (simp add: bhk_fold)
  then show ?thesis
    using sk_rel_w8[OF assms(1) hkeep_sskeep[OF assms(2)] hkeep_sskeep[OF assms(3)]] hkeep_bhk[OF assms(2)]
    unfolding hkeep_def by simp
qed

lemma hk_acq_w32_ptr:
  "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(32 word ptr) (heap_typing s) ⟹
   hkeep q inz (heap_w32'ptr.stack_ptr_acquire n vs p d s)"
proof -
  have "bhk q (heap_w32'ptr.stack_ptr_acquire n vs p d s) = bhk q s"
    unfolding heap_w32'ptr.stack_ptr_acquire_def by (simp add: bhk_fold)
  then show "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(32 word ptr) (heap_typing s) ⟹
   hkeep q inz (heap_w32'ptr.stack_ptr_acquire n vs p d s)"
    unfolding hkeep_def using sk_acq_w32_ptr[of q inz s p d n S vs] by simp
qed

lemma hk_rel_w32_ptr:
  assumes "(p, d) ∈ stack_allocs n S TYPE(32 word ptr) (heap_typing s)" "hkeep q inz t" "hkeep q inz s"
  shows "hkeep q inz (heap_w32'ptr.stack_ptr_release n p t)"
proof -
  have "bhk q (heap_w32'ptr.stack_ptr_release n p t) = bhk q t"
    unfolding heap_w32'ptr.stack_ptr_release_def by (simp add: bhk_fold)
  then show ?thesis
    using sk_rel_w32_ptr[OF assms(1) hkeep_sskeep[OF assms(2)] hkeep_sskeep[OF assms(3)]] hkeep_bhk[OF assms(2)]
    unfolding hkeep_def by simp
qed

lemma hk_acq_MsReal_C_ptr:
  "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsReal_C ptr) (heap_typing s) ⟹
   hkeep q inz (heap_MsReal_C'ptr.stack_ptr_acquire n vs p d s)"
proof -
  have "bhk q (heap_MsReal_C'ptr.stack_ptr_acquire n vs p d s) = bhk q s"
    unfolding heap_MsReal_C'ptr.stack_ptr_acquire_def by (simp add: bhk_fold)
  then show "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsReal_C ptr) (heap_typing s) ⟹
   hkeep q inz (heap_MsReal_C'ptr.stack_ptr_acquire n vs p d s)"
    unfolding hkeep_def using sk_acq_MsReal_C_ptr[of q inz s p d n S vs] by simp
qed

lemma hk_rel_MsReal_C_ptr:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsReal_C ptr) (heap_typing s)" "hkeep q inz t" "hkeep q inz s"
  shows "hkeep q inz (heap_MsReal_C'ptr.stack_ptr_release n p t)"
proof -
  have "bhk q (heap_MsReal_C'ptr.stack_ptr_release n p t) = bhk q t"
    unfolding heap_MsReal_C'ptr.stack_ptr_release_def by (simp add: bhk_fold)
  then show ?thesis
    using sk_rel_MsReal_C_ptr[OF assms(1) hkeep_sskeep[OF assms(2)] hkeep_sskeep[OF assms(3)]] hkeep_bhk[OF assms(2)]
    unfolding hkeep_def by simp
qed

lemma hk_acq_unit_ptr:
  "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(unit ptr) (heap_typing s) ⟹
   hkeep q inz (heap_unit'ptr.stack_ptr_acquire n vs p d s)"
proof -
  have "bhk q (heap_unit'ptr.stack_ptr_acquire n vs p d s) = bhk q s"
    unfolding heap_unit'ptr.stack_ptr_acquire_def by (simp add: bhk_fold)
  then show "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(unit ptr) (heap_typing s) ⟹
   hkeep q inz (heap_unit'ptr.stack_ptr_acquire n vs p d s)"
    unfolding hkeep_def using sk_acq_unit_ptr[of q inz s p d n S vs] by simp
qed

lemma hk_rel_unit_ptr:
  assumes "(p, d) ∈ stack_allocs n S TYPE(unit ptr) (heap_typing s)" "hkeep q inz t" "hkeep q inz s"
  shows "hkeep q inz (heap_unit'ptr.stack_ptr_release n p t)"
proof -
  have "bhk q (heap_unit'ptr.stack_ptr_release n p t) = bhk q t"
    unfolding heap_unit'ptr.stack_ptr_release_def by (simp add: bhk_fold)
  then show ?thesis
    using sk_rel_unit_ptr[OF assms(1) hkeep_sskeep[OF assms(2)] hkeep_sskeep[OF assms(3)]] hkeep_bhk[OF assms(2)]
    unfolding hkeep_def by simp
qed

lemma hk_acq_MsArena_C_ptr:
  "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsArena_C ptr) (heap_typing s) ⟹
   hkeep q inz (heap_MsArena_C'ptr.stack_ptr_acquire n vs p d s)"
proof -
  have "bhk q (heap_MsArena_C'ptr.stack_ptr_acquire n vs p d s) = bhk q s"
    unfolding heap_MsArena_C'ptr.stack_ptr_acquire_def by (simp add: bhk_fold)
  then show "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsArena_C ptr) (heap_typing s) ⟹
   hkeep q inz (heap_MsArena_C'ptr.stack_ptr_acquire n vs p d s)"
    unfolding hkeep_def using sk_acq_MsArena_C_ptr[of q inz s p d n S vs] by simp
qed

lemma hk_rel_MsArena_C_ptr:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsArena_C ptr) (heap_typing s)" "hkeep q inz t" "hkeep q inz s"
  shows "hkeep q inz (heap_MsArena_C'ptr.stack_ptr_release n p t)"
proof -
  have "bhk q (heap_MsArena_C'ptr.stack_ptr_release n p t) = bhk q t"
    unfolding heap_MsArena_C'ptr.stack_ptr_release_def by (simp add: bhk_fold)
  then show ?thesis
    using sk_rel_MsArena_C_ptr[OF assms(1) hkeep_sskeep[OF assms(2)] hkeep_sskeep[OF assms(3)]] hkeep_bhk[OF assms(2)]
    unfolding hkeep_def by simp
qed

lemma hk_acq_MsWatcher_C_ptr:
  "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsWatcher_C ptr) (heap_typing s) ⟹
   hkeep q inz (heap_MsWatcher_C'ptr.stack_ptr_acquire n vs p d s)"
proof -
  have "bhk q (heap_MsWatcher_C'ptr.stack_ptr_acquire n vs p d s) = bhk q s"
    unfolding heap_MsWatcher_C'ptr.stack_ptr_acquire_def by (simp add: bhk_fold)
  then show "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsWatcher_C ptr) (heap_typing s) ⟹
   hkeep q inz (heap_MsWatcher_C'ptr.stack_ptr_acquire n vs p d s)"
    unfolding hkeep_def using sk_acq_MsWatcher_C_ptr[of q inz s p d n S vs] by simp
qed

lemma hk_rel_MsWatcher_C_ptr:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsWatcher_C ptr) (heap_typing s)" "hkeep q inz t" "hkeep q inz s"
  shows "hkeep q inz (heap_MsWatcher_C'ptr.stack_ptr_release n p t)"
proof -
  have "bhk q (heap_MsWatcher_C'ptr.stack_ptr_release n p t) = bhk q t"
    unfolding heap_MsWatcher_C'ptr.stack_ptr_release_def by (simp add: bhk_fold)
  then show ?thesis
    using sk_rel_MsWatcher_C_ptr[OF assms(1) hkeep_sskeep[OF assms(2)] hkeep_sskeep[OF assms(3)]] hkeep_bhk[OF assms(2)]
    unfolding hkeep_def by simp
qed

lemma hk_acq_MsWatchList_C_ptr:
  "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsWatchList_C ptr) (heap_typing s) ⟹
   hkeep q inz (heap_MsWatchList_C'ptr.stack_ptr_acquire n vs p d s)"
proof -
  have "bhk q (heap_MsWatchList_C'ptr.stack_ptr_acquire n vs p d s) = bhk q s"
    unfolding heap_MsWatchList_C'ptr.stack_ptr_acquire_def by (simp add: bhk_fold)
  then show "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsWatchList_C ptr) (heap_typing s) ⟹
   hkeep q inz (heap_MsWatchList_C'ptr.stack_ptr_acquire n vs p d s)"
    unfolding hkeep_def using sk_acq_MsWatchList_C_ptr[of q inz s p d n S vs] by simp
qed

lemma hk_rel_MsWatchList_C_ptr:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsWatchList_C ptr) (heap_typing s)" "hkeep q inz t" "hkeep q inz s"
  shows "hkeep q inz (heap_MsWatchList_C'ptr.stack_ptr_release n p t)"
proof -
  have "bhk q (heap_MsWatchList_C'ptr.stack_ptr_release n p t) = bhk q t"
    unfolding heap_MsWatchList_C'ptr.stack_ptr_release_def by (simp add: bhk_fold)
  then show ?thesis
    using sk_rel_MsWatchList_C_ptr[OF assms(1) hkeep_sskeep[OF assms(2)] hkeep_sskeep[OF assms(3)]] hkeep_bhk[OF assms(2)]
    unfolding hkeep_def by simp
qed

lemma hk_acq_MsAllocation_C_ptr:
  "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsAllocation_C ptr) (heap_typing s) ⟹
   hkeep q inz (heap_MsAllocation_C'ptr.stack_ptr_acquire n vs p d s)"
proof -
  have "bhk q (heap_MsAllocation_C'ptr.stack_ptr_acquire n vs p d s) = bhk q s"
    unfolding heap_MsAllocation_C'ptr.stack_ptr_acquire_def by (simp add: bhk_fold)
  then show "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsAllocation_C ptr) (heap_typing s) ⟹
   hkeep q inz (heap_MsAllocation_C'ptr.stack_ptr_acquire n vs p d s)"
    unfolding hkeep_def using sk_acq_MsAllocation_C_ptr[of q inz s p d n S vs] by simp
qed

lemma hk_rel_MsAllocation_C_ptr:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsAllocation_C ptr) (heap_typing s)" "hkeep q inz t" "hkeep q inz s"
  shows "hkeep q inz (heap_MsAllocation_C'ptr.stack_ptr_release n p t)"
proof -
  have "bhk q (heap_MsAllocation_C'ptr.stack_ptr_release n p t) = bhk q t"
    unfolding heap_MsAllocation_C'ptr.stack_ptr_release_def by (simp add: bhk_fold)
  then show ?thesis
    using sk_rel_MsAllocation_C_ptr[OF assms(1) hkeep_sskeep[OF assms(2)] hkeep_sskeep[OF assms(3)]] hkeep_bhk[OF assms(2)]
    unfolding hkeep_def by simp
qed

lemma hk_acq_MsOccurrence_C_ptr:
  "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsOccurrence_C ptr) (heap_typing s) ⟹
   hkeep q inz (heap_MsOccurrence_C'ptr.stack_ptr_acquire n vs p d s)"
proof -
  have "bhk q (heap_MsOccurrence_C'ptr.stack_ptr_acquire n vs p d s) = bhk q s"
    unfolding heap_MsOccurrence_C'ptr.stack_ptr_acquire_def by (simp add: bhk_fold)
  then show "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsOccurrence_C ptr) (heap_typing s) ⟹
   hkeep q inz (heap_MsOccurrence_C'ptr.stack_ptr_acquire n vs p d s)"
    unfolding hkeep_def using sk_acq_MsOccurrence_C_ptr[of q inz s p d n S vs] by simp
qed

lemma hk_rel_MsOccurrence_C_ptr:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsOccurrence_C ptr) (heap_typing s)" "hkeep q inz t" "hkeep q inz s"
  shows "hkeep q inz (heap_MsOccurrence_C'ptr.stack_ptr_release n p t)"
proof -
  have "bhk q (heap_MsOccurrence_C'ptr.stack_ptr_release n p t) = bhk q t"
    unfolding heap_MsOccurrence_C'ptr.stack_ptr_release_def by (simp add: bhk_fold)
  then show ?thesis
    using sk_rel_MsOccurrence_C_ptr[OF assms(1) hkeep_sskeep[OF assms(2)] hkeep_sskeep[OF assms(3)]] hkeep_bhk[OF assms(2)]
    unfolding hkeep_def by simp
qed

lemma hk_acq_MsLit_C:
  "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsLit_C) (heap_typing s) ⟹
   hkeep q inz (heap_MsLit_C.stack_ptr_acquire n vs p d s)"
proof -
  have "bhk q (heap_MsLit_C.stack_ptr_acquire n vs p d s) = bhk q s"
    unfolding heap_MsLit_C.stack_ptr_acquire_def by (simp add: bhk_fold)
  then show "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsLit_C) (heap_typing s) ⟹
   hkeep q inz (heap_MsLit_C.stack_ptr_acquire n vs p d s)"
    unfolding hkeep_def using sk_acq_MsLit_C[of q inz s p d n S vs] by simp
qed

lemma hk_rel_MsLit_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsLit_C) (heap_typing s)" "hkeep q inz t" "hkeep q inz s"
  shows "hkeep q inz (heap_MsLit_C.stack_ptr_release n p t)"
proof -
  have "bhk q (heap_MsLit_C.stack_ptr_release n p t) = bhk q t"
    unfolding heap_MsLit_C.stack_ptr_release_def by (simp add: bhk_fold)
  then show ?thesis
    using sk_rel_MsLit_C[OF assms(1) hkeep_sskeep[OF assms(2)] hkeep_sskeep[OF assms(3)]] hkeep_bhk[OF assms(2)]
    unfolding hkeep_def by simp
qed

lemma hk_acq_MsLbool_C:
  "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsLbool_C) (heap_typing s) ⟹
   hkeep q inz (heap_MsLbool_C.stack_ptr_acquire n vs p d s)"
proof -
  have "bhk q (heap_MsLbool_C.stack_ptr_acquire n vs p d s) = bhk q s"
    unfolding heap_MsLbool_C.stack_ptr_acquire_def by (simp add: bhk_fold)
  then show "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsLbool_C) (heap_typing s) ⟹
   hkeep q inz (heap_MsLbool_C.stack_ptr_acquire n vs p d s)"
    unfolding hkeep_def using sk_acq_MsLbool_C[of q inz s p d n S vs] by simp
qed

lemma hk_rel_MsLbool_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsLbool_C) (heap_typing s)" "hkeep q inz t" "hkeep q inz s"
  shows "hkeep q inz (heap_MsLbool_C.stack_ptr_release n p t)"
proof -
  have "bhk q (heap_MsLbool_C.stack_ptr_release n p t) = bhk q t"
    unfolding heap_MsLbool_C.stack_ptr_release_def by (simp add: bhk_fold)
  then show ?thesis
    using sk_rel_MsLbool_C[OF assms(1) hkeep_sskeep[OF assms(2)] hkeep_sskeep[OF assms(3)]] hkeep_bhk[OF assms(2)]
    unfolding hkeep_def by simp
qed

lemma hk_acq_MsRealF_C:
  "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsRealF_C) (heap_typing s) ⟹
   hkeep q inz (heap_MsRealF_C.stack_ptr_acquire n vs p d s)"
proof -
  have "bhk q (heap_MsRealF_C.stack_ptr_acquire n vs p d s) = bhk q s"
    unfolding heap_MsRealF_C.stack_ptr_acquire_def by (simp add: bhk_fold)
  then show "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsRealF_C) (heap_typing s) ⟹
   hkeep q inz (heap_MsRealF_C.stack_ptr_acquire n vs p d s)"
    unfolding hkeep_def using sk_acq_MsRealF_C[of q inz s p d n S vs] by simp
qed

lemma hk_rel_MsRealF_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsRealF_C) (heap_typing s)" "hkeep q inz t" "hkeep q inz s"
  shows "hkeep q inz (heap_MsRealF_C.stack_ptr_release n p t)"
proof -
  have "bhk q (heap_MsRealF_C.stack_ptr_release n p t) = bhk q t"
    unfolding heap_MsRealF_C.stack_ptr_release_def by (simp add: bhk_fold)
  then show ?thesis
    using sk_rel_MsRealF_C[OF assms(1) hkeep_sskeep[OF assms(2)] hkeep_sskeep[OF assms(3)]] hkeep_bhk[OF assms(2)]
    unfolding hkeep_def by simp
qed

lemma hk_acq_MsIntVec_C:
  "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsIntVec_C) (heap_typing s) ⟹
   hkeep q inz (heap_MsIntVec_C.stack_ptr_acquire n vs p d s)"
proof -
  have "bhk q (heap_MsIntVec_C.stack_ptr_acquire n vs p d s) = bhk q s"
    unfolding heap_MsIntVec_C.stack_ptr_acquire_def by (simp add: bhk_fold)
  then show "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsIntVec_C) (heap_typing s) ⟹
   hkeep q inz (heap_MsIntVec_C.stack_ptr_acquire n vs p d s)"
    unfolding hkeep_def using sk_acq_MsIntVec_C[of q inz s p d n S vs] by simp
qed

lemma hk_rel_MsIntVec_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsIntVec_C) (heap_typing s)" "hkeep q inz t" "hkeep q inz s"
  shows "hkeep q inz (heap_MsIntVec_C.stack_ptr_release n p t)"
proof -
  have "bhk q (heap_MsIntVec_C.stack_ptr_release n p t) = bhk q t"
    unfolding heap_MsIntVec_C.stack_ptr_release_def by (simp add: bhk_fold)
  then show ?thesis
    using sk_rel_MsIntVec_C[OF assms(1) hkeep_sskeep[OF assms(2)] hkeep_sskeep[OF assms(3)]] hkeep_bhk[OF assms(2)]
    unfolding hkeep_def by simp
qed

lemma hk_acq_MsCRefVec_C:
  "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsCRefVec_C) (heap_typing s) ⟹
   hkeep q inz (heap_MsCRefVec_C.stack_ptr_acquire n vs p d s)"
proof -
  have "bhk q (heap_MsCRefVec_C.stack_ptr_acquire n vs p d s) = bhk q s"
    unfolding heap_MsCRefVec_C.stack_ptr_acquire_def by (simp add: bhk_fold)
  then show "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsCRefVec_C) (heap_typing s) ⟹
   hkeep q inz (heap_MsCRefVec_C.stack_ptr_acquire n vs p d s)"
    unfolding hkeep_def using sk_acq_MsCRefVec_C[of q inz s p d n S vs] by simp
qed

lemma hk_rel_MsCRefVec_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsCRefVec_C) (heap_typing s)" "hkeep q inz t" "hkeep q inz s"
  shows "hkeep q inz (heap_MsCRefVec_C.stack_ptr_release n p t)"
proof -
  have "bhk q (heap_MsCRefVec_C.stack_ptr_release n p t) = bhk q t"
    unfolding heap_MsCRefVec_C.stack_ptr_release_def by (simp add: bhk_fold)
  then show ?thesis
    using sk_rel_MsCRefVec_C[OF assms(1) hkeep_sskeep[OF assms(2)] hkeep_sskeep[OF assms(3)]] hkeep_bhk[OF assms(2)]
    unfolding hkeep_def by simp
qed

lemma hk_acq_MsRealVec_C:
  "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsRealVec_C) (heap_typing s) ⟹
   hkeep q inz (heap_MsRealVec_C.stack_ptr_acquire n vs p d s)"
proof -
  have "bhk q (heap_MsRealVec_C.stack_ptr_acquire n vs p d s) = bhk q s"
    unfolding heap_MsRealVec_C.stack_ptr_acquire_def by (simp add: bhk_fold)
  then show "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsRealVec_C) (heap_typing s) ⟹
   hkeep q inz (heap_MsRealVec_C.stack_ptr_acquire n vs p d s)"
    unfolding hkeep_def using sk_acq_MsRealVec_C[of q inz s p d n S vs] by simp
qed

lemma hk_rel_MsRealVec_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsRealVec_C) (heap_typing s)" "hkeep q inz t" "hkeep q inz s"
  shows "hkeep q inz (heap_MsRealVec_C.stack_ptr_release n p t)"
proof -
  have "bhk q (heap_MsRealVec_C.stack_ptr_release n p t) = bhk q t"
    unfolding heap_MsRealVec_C.stack_ptr_release_def by (simp add: bhk_fold)
  then show ?thesis
    using sk_rel_MsRealVec_C[OF assms(1) hkeep_sskeep[OF assms(2)] hkeep_sskeep[OF assms(3)]] hkeep_bhk[OF assms(2)]
    unfolding hkeep_def by simp
qed

lemma hk_acq_MsWatcherVec_C:
  "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsWatcherVec_C) (heap_typing s) ⟹
   hkeep q inz (heap_MsWatcherVec_C.stack_ptr_acquire n vs p d s)"
proof -
  have "bhk q (heap_MsWatcherVec_C.stack_ptr_acquire n vs p d s) = bhk q s"
    unfolding heap_MsWatcherVec_C.stack_ptr_acquire_def by (simp add: bhk_fold)
  then show "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsWatcherVec_C) (heap_typing s) ⟹
   hkeep q inz (heap_MsWatcherVec_C.stack_ptr_acquire n vs p d s)"
    unfolding hkeep_def using sk_acq_MsWatcherVec_C[of q inz s p d n S vs] by simp
qed

lemma hk_rel_MsWatcherVec_C:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsWatcherVec_C) (heap_typing s)" "hkeep q inz t" "hkeep q inz s"
  shows "hkeep q inz (heap_MsWatcherVec_C.stack_ptr_release n p t)"
proof -
  have "bhk q (heap_MsWatcherVec_C.stack_ptr_release n p t) = bhk q t"
    unfolding heap_MsWatcherVec_C.stack_ptr_release_def by (simp add: bhk_fold)
  then show ?thesis
    using sk_rel_MsWatcherVec_C[OF assms(1) hkeep_sskeep[OF assms(2)] hkeep_sskeep[OF assms(3)]] hkeep_bhk[OF assms(2)]
    unfolding hkeep_def by simp
qed

lemma hk_acq_MsClause_C_extra_C_struct:
  "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsClause_C'extra_C'struct) (heap_typing s) ⟹
   hkeep q inz (heap_MsClause_C'extra_C'struct.stack_ptr_acquire n vs p d s)"
proof -
  have "bhk q (heap_MsClause_C'extra_C'struct.stack_ptr_acquire n vs p d s) = bhk q s"
    unfolding heap_MsClause_C'extra_C'struct.stack_ptr_acquire_def by (simp add: bhk_fold)
  then show "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(MsClause_C'extra_C'struct) (heap_typing s) ⟹
   hkeep q inz (heap_MsClause_C'extra_C'struct.stack_ptr_acquire n vs p d s)"
    unfolding hkeep_def using sk_acq_MsClause_C_extra_C_struct[of q inz s p d n S vs] by simp
qed

lemma hk_rel_MsClause_C_extra_C_struct:
  assumes "(p, d) ∈ stack_allocs n S TYPE(MsClause_C'extra_C'struct) (heap_typing s)" "hkeep q inz t" "hkeep q inz s"
  shows "hkeep q inz (heap_MsClause_C'extra_C'struct.stack_ptr_release n p t)"
proof -
  have "bhk q (heap_MsClause_C'extra_C'struct.stack_ptr_release n p t) = bhk q t"
    unfolding heap_MsClause_C'extra_C'struct.stack_ptr_release_def by (simp add: bhk_fold)
  then show ?thesis
    using sk_rel_MsClause_C_extra_C_struct[OF assms(1) hkeep_sskeep[OF assms(2)] hkeep_sskeep[OF assms(3)]] hkeep_bhk[OF assms(2)]
    unfolding hkeep_def by simp
qed

lemma hk_acq_s64:
  "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(64 signed word) (heap_typing s) ⟹
   hkeep q inz (heap_s64.stack_ptr_acquire n vs p d s)"
proof -
  have "bhk q (heap_s64.stack_ptr_acquire n vs p d s) = bhk q s"
    unfolding heap_s64.stack_ptr_acquire_def by (simp add: bhk_fold)
  then show "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(64 signed word) (heap_typing s) ⟹
   hkeep q inz (heap_s64.stack_ptr_acquire n vs p d s)"
    unfolding hkeep_def using sk_acq_s64[of q inz s p d n S vs] by simp
qed

lemma hk_rel_s64:
  assumes "(p, d) ∈ stack_allocs n S TYPE(64 signed word) (heap_typing s)" "hkeep q inz t" "hkeep q inz s"
  shows "hkeep q inz (heap_s64.stack_ptr_release n p t)"
proof -
  have "bhk q (heap_s64.stack_ptr_release n p t) = bhk q t"
    unfolding heap_s64.stack_ptr_release_def by (simp add: bhk_fold)
  then show ?thesis
    using sk_rel_s64[OF assms(1) hkeep_sskeep[OF assms(2)] hkeep_sskeep[OF assms(3)]] hkeep_bhk[OF assms(2)]
    unfolding hkeep_def by simp
qed

lemma hk_acq_s32:
  "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(32 signed word) (heap_typing s) ⟹
   hkeep q inz (heap_s32.stack_ptr_acquire n vs p d s)"
proof -
  have "bhk q (heap_s32.stack_ptr_acquire n vs p d s) = bhk q s"
    unfolding heap_s32.stack_ptr_acquire_def by (simp add: bhk_fold)
  then show "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(32 signed word) (heap_typing s) ⟹
   hkeep q inz (heap_s32.stack_ptr_acquire n vs p d s)"
    unfolding hkeep_def using sk_acq_s32[of q inz s p d n S vs] by simp
qed

lemma hk_rel_s32:
  assumes "(p, d) ∈ stack_allocs n S TYPE(32 signed word) (heap_typing s)" "hkeep q inz t" "hkeep q inz s"
  shows "hkeep q inz (heap_s32.stack_ptr_release n p t)"
proof -
  have "bhk q (heap_s32.stack_ptr_release n p t) = bhk q t"
    unfolding heap_s32.stack_ptr_release_def by (simp add: bhk_fold)
  then show ?thesis
    using sk_rel_s32[OF assms(1) hkeep_sskeep[OF assms(2)] hkeep_sskeep[OF assms(3)]] hkeep_bhk[OF assms(2)]
    unfolding hkeep_def by simp
qed

lemma hk_acq_s32_ptr:
  "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(32 signed word ptr) (heap_typing s) ⟹
   hkeep q inz (heap_s32'ptr.stack_ptr_acquire n vs p d s)"
proof -
  have "bhk q (heap_s32'ptr.stack_ptr_acquire n vs p d s) = bhk q s"
    unfolding heap_s32'ptr.stack_ptr_acquire_def by (simp add: bhk_fold)
  then show "hkeep q inz s ⟹ (p, d) ∈ stack_allocs n S TYPE(32 signed word ptr) (heap_typing s) ⟹
   hkeep q inz (heap_s32'ptr.stack_ptr_acquire n vs p d s)"
    unfolding hkeep_def using sk_acq_s32_ptr[of q inz s p d n S vs] by simp
qed

lemma hk_rel_s32_ptr:
  assumes "(p, d) ∈ stack_allocs n S TYPE(32 signed word ptr) (heap_typing s)" "hkeep q inz t" "hkeep q inz s"
  shows "hkeep q inz (heap_s32'ptr.stack_ptr_release n p t)"
proof -
  have "bhk q (heap_s32'ptr.stack_ptr_release n p t) = bhk q t"
    unfolding heap_s32'ptr.stack_ptr_release_def by (simp add: bhk_fold)
  then show ?thesis
    using sk_rel_s32_ptr[OF assms(1) hkeep_sskeep[OF assms(2)] hkeep_sskeep[OF assms(3)]] hkeep_bhk[OF assms(2)]
    unfolding hkeep_def by simp
qed

lemmas hk_acq2 = hk_acq_MsHeap_C hk_acq_MsArena_C hk_acq_MsClause_C hk_acq_MsIntSlot_C hk_acq_MsWatcher_C hk_acq_MsRefQueue_C hk_acq_MsWatchList_C hk_acq_MsAllocation_C hk_acq_MsOccurrence_C hk_acq_MsWatchListVec_C hk_acq_MsOccurrenceVec_C hk_acq_w64 hk_acq_w32 hk_acq_w8 hk_acq_w32_ptr hk_acq_MsReal_C_ptr hk_acq_unit_ptr hk_acq_MsArena_C_ptr hk_acq_MsWatcher_C_ptr hk_acq_MsWatchList_C_ptr hk_acq_MsAllocation_C_ptr hk_acq_MsOccurrence_C_ptr hk_acq_MsLit_C hk_acq_MsLbool_C hk_acq_MsRealF_C hk_acq_MsIntVec_C hk_acq_MsCRefVec_C hk_acq_MsRealVec_C hk_acq_MsWatcherVec_C hk_acq_MsClause_C_extra_C_struct hk_acq_s64 hk_acq_s32 hk_acq_s32_ptr
lemmas hk_rel2 = hk_rel_MsHeap_C hk_rel_MsArena_C hk_rel_MsClause_C hk_rel_MsIntSlot_C hk_rel_MsWatcher_C hk_rel_MsRefQueue_C hk_rel_MsWatchList_C hk_rel_MsAllocation_C hk_rel_MsOccurrence_C hk_rel_MsWatchListVec_C hk_rel_MsOccurrenceVec_C hk_rel_w64 hk_rel_w32 hk_rel_w8 hk_rel_w32_ptr hk_rel_MsReal_C_ptr hk_rel_unit_ptr hk_rel_MsArena_C_ptr hk_rel_MsWatcher_C_ptr hk_rel_MsWatchList_C_ptr hk_rel_MsAllocation_C_ptr hk_rel_MsOccurrence_C_ptr hk_rel_MsLit_C hk_rel_MsLbool_C hk_rel_MsRealF_C hk_rel_MsIntVec_C hk_rel_MsCRefVec_C hk_rel_MsRealVec_C hk_rel_MsWatcherVec_C hk_rel_MsClause_C_extra_C_struct hk_rel_s64 hk_rel_s32 hk_rel_s32_ptr

text ‹A write of any solver struct keeps the base hooks if it keeps the hook fields.›
lemma hk_solver_map2:
  assumes k: "hkeep q inz t"
    and h1: "MsSolver_C.collect_hook_C (f (heap_MsSolver_C t p)) = MsSolver_C.collect_hook_C (heap_MsSolver_C t p)"
    and h2: "MsSolver_C.collect_context_C (f (heap_MsSolver_C t p)) = MsSolver_C.collect_context_C (heap_MsSolver_C t p)"
  shows "hkeep q inz (heap_MsSolver_C_map p f t)"
proof (cases "p = bp q")
  case True then show ?thesis using hk_solver_map[OF k] h1 h2 by simp
next
  case False
  have e: "bhk q (dedicated_heap_MsSolver_C_update (upd_fun p g) u) = bhk q u" for g u
    using False by (simp add: bhk_def upd_fun_def)
  have "bhk q (heap_MsSolver_C_map p f t) = bhk q t"
    unfolding heap_MsSolver_C_map_def by (simp add: e)
  then show ?thesis using k by (simp add: hkeep_def sk_upd)
qed

method hk2 = (assumption | (rule hk_acq hk_acq2, (hk2)[1], (assumption | (simp; fail))) |
  (rule hk_rel hk_rel2, assumption, (hk2)[1], (hk2)[1]) |
  (simp (no_asm) only: hk_upd, ((hk2)[1])?) | (rule hk_solver_map2, (hk2)[1], (simp (no_asm); fail), (simp (no_asm); fail)) |
  (erule hkeep_cong; simp (no_asm); fail))


lemma solver_fail'_hk2: "hkeep q inz s ⟹ solver_fail' x1 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding solver_fail'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk2?›)
  done

lemma solver_fail'_hkv2[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ solver_fail' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF solver_fail'_hk2]) auto

lemma ms_vec_init'_hk: "hkeep q inz s ⟹ ms_vec_init' x1 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding ms_vec_init'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk2?›)
  done

lemma ms_vec_init'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_vec_init' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_init'_hk]) auto

lemma ms_vec_get'_hk: "hkeep q inz s ⟹ ms_vec_get' x1 x2 x3 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding ms_vec_get'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk2?›)
  done

lemma ms_vec_get'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_vec_get' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_get'_hk]) auto

lemma ms_vec_set'_hk: "hkeep q inz s ⟹ ms_vec_set' x1 x2 x3 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding ms_vec_set'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk2?›)
  done

lemma ms_vec_set'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_vec_set' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_set'_hk]) auto

lemma ms_vec_pop'_hk: "hkeep q inz s ⟹ ms_vec_pop' x1 x2 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding ms_vec_pop'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk2?›)
  done

lemma ms_vec_pop'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_vec_pop' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_pop'_hk]) auto

lemma ms_vec_shrink'_hk: "hkeep q inz s ⟹ ms_vec_shrink' x1 x2 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding ms_vec_shrink'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk2?›)
  done

lemma ms_vec_shrink'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_vec_shrink' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_shrink'_hk]) auto

lemma ms_vec_copy'_hk: "hkeep q inz s ⟹ ms_vec_copy' x1 x2 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding ms_vec_copy'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk2?›)
  done

lemma ms_vec_copy'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_vec_copy' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_copy'_hk]) auto

lemma ms_vec_clear'_hk: "hkeep q inz s ⟹ ms_vec_clear' x1 x2 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding ms_vec_clear'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk2?›)
  done

lemma ms_vec_clear'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_vec_clear' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_clear'_hk]) auto

lemma ms_cref_vec_init'_hk: "hkeep q inz s ⟹ ms_cref_vec_init' x1 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding ms_cref_vec_init'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk2?›)
  done

lemma ms_cref_vec_init'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_cref_vec_init' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_cref_vec_init'_hk]) auto

lemma ms_cref_vec_clear'_hk: "hkeep q inz s ⟹ ms_cref_vec_clear' x1 x2 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding ms_cref_vec_clear'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk2?›)
  done

lemma ms_cref_vec_clear'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_cref_vec_clear' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_cref_vec_clear'_hk]) auto

lemma ms_watcher_vec_clear'_hk: "hkeep q inz s ⟹ ms_watcher_vec_clear' x1 x2 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding ms_watcher_vec_clear'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk2?›)
  done

lemma ms_watcher_vec_clear'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_watcher_vec_clear' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_watcher_vec_clear'_hk]) auto

lemma ms_vec_move'_hk: "hkeep q inz s ⟹ ms_vec_move' x1 x2 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding ms_vec_move'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk2?›)
  done

lemma ms_vec_move'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_vec_move' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_move'_hk]) auto

lemma ms_cref_vec_push'_hk: "hkeep q inz s ⟹ ms_cref_vec_push' x1 x2 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding ms_cref_vec_push'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk2?›)
  done

lemma ms_cref_vec_push'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_cref_vec_push' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_cref_vec_push'_hk]) auto

lemma ms_watcher_vec_reserve'_hk: "hkeep q inz s ⟹ ms_watcher_vec_reserve' x1 x2 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding ms_watcher_vec_reserve'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk2?›)
  done

lemma ms_watcher_vec_reserve'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_watcher_vec_reserve' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_watcher_vec_reserve'_hk]) auto

lemma ms_watcher_vec_push'_hk: "hkeep q inz s ⟹ ms_watcher_vec_push' x1 x2 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding ms_watcher_vec_push'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk2?›)
  done

lemma ms_watcher_vec_push'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_watcher_vec_push' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_watcher_vec_push'_hk]) auto

lemma literal_selection_sort'_hk: "hkeep q inz s ⟹ literal_selection_sort' x1 x2 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding literal_selection_sort'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk2?›)
  done

lemma literal_selection_sort'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ literal_selection_sort' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF literal_selection_sort'_hk]) auto

lemma literal_sort'_hk: "hkeep q inz s ⟹ literal_sort' x1 x2 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
proof -
  have "∀a n s. hkeep q inz s ⟶ literal_sort' a n ∙ s ?⦃λ_ t. hkeep q inz t⦄"
    apply (rule literal_sort'.induct)
      apply (rule adm2_partial)
     apply simp
    apply (intro allI impI)
    subgoal premises p for f a n s
    proof -
      have IHv: "⋀s a n Q. hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ f a n ∙ s ?⦃Q⦄"
        using p(1) by (blast intro: runs_to_partial_weaken)
      show ?thesis
        using p(2)
        supply IHv[runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg] hk_alloc[where q=q and inz=inz, runs_to_vcg]
        apply runs_to_vcg
        apply (all ‹hk2?›)
        done
    qed
    done
  then show "hkeep q inz s ⟹ literal_sort' x1 x2 ∙ s ?⦃λ_ t. hkeep q inz t⦄" by blast
qed

lemma literal_sort'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ literal_sort' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF literal_sort'_hk]) auto

lemma arena_reserve_slot'_hk: "hkeep q inz s ⟹ arena_reserve_slot' x1 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding arena_reserve_slot'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk2?›)
  done

lemma arena_reserve_slot'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ arena_reserve_slot' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF arena_reserve_slot'_hk]) auto

lemma ms_clause_calc_abstraction'_hk: "hkeep q inz s ⟹ ms_clause_calc_abstraction' x1 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding ms_clause_calc_abstraction'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk2?›)
  done

lemma ms_clause_calc_abstraction'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_clause_calc_abstraction' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_clause_calc_abstraction'_hk]) auto

lemma ms_clause_release'_hk: "hkeep q inz s ⟹ ms_clause_release' x1 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding ms_clause_release'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk2?›)
  done

lemma ms_clause_release'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_clause_release' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_clause_release'_hk]) auto

lemma ms_clause_create'_hk: "hkeep q inz s ⟹ ms_clause_create' x1 x2 x3 x4 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding ms_clause_create'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk2?›)
  done

lemma ms_clause_create'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_clause_create' x1 x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_clause_create'_hk]) auto

lemma ms_arena_alloc'_hk: "hkeep q inz s ⟹ ms_arena_alloc' x1 x2 x3 x4 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding ms_arena_alloc'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk2?›)
  done

lemma ms_arena_alloc'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_arena_alloc' x1 x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_arena_alloc'_hk]) auto

lemma clause_watches'_hk: "hkeep q inz s ⟹ clause_watches' x1 x2 x3 x4 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding clause_watches'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk2?›)
  done

lemma clause_watches'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ clause_watches' x1 x2 x3 x4 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF clause_watches'_hk]) auto


lemma ms_solver_clean_watch'_hk: "hkeep q inz s ⟹ ms_solver_clean_watch' x1 x2 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding ms_solver_clean_watch'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk2?›)
  done

lemma ms_solver_clean_watch'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_solver_clean_watch' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_clean_watch'_hk]) auto

lemma ms_solver_clean_all_watches'_hk: "hkeep q inz s ⟹ ms_solver_clean_all_watches' x1 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding ms_solver_clean_all_watches'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk2?›)
  done

lemma ms_solver_clean_all_watches'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_solver_clean_all_watches' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_clean_all_watches'_hk]) auto

lemma ms_solver_value'_hk: "hkeep q inz s ⟹ ms_solver_value' x1 x2 x3 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding ms_solver_value'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk2?›)
  done

lemma ms_solver_value'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_solver_value' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_value'_hk]) auto

lemma ms_solver_unchecked_enqueue'_hk: "hkeep q inz s ⟹ ms_solver_unchecked_enqueue' x1 x2 x3 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding ms_solver_unchecked_enqueue'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk2?›)
  done

lemma ms_solver_unchecked_enqueue'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_solver_unchecked_enqueue' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_unchecked_enqueue'_hk]) auto



lemma ms_solver_new_decision_level'_hk: "hkeep q inz s ⟹ ms_solver_new_decision_level' x1 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding ms_solver_new_decision_level'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply hk_alloc[where q=q and inz=inz, runs_to_vcg] hkv[where q=q and inz=inz, runs_to_vcg]
    float_hkv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk2?›)
  done

lemma ms_solver_new_decision_level'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_solver_new_decision_level' x1 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_new_decision_level'_hk]) auto


lemma ms_solver_attach_clause'_hk: "hkeep q inz s ⟹ ms_solver_attach_clause' x1 x2 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding ms_solver_attach_clause'_def
  supply clause_watches'_hkv[where q=q and inz=inz, runs_to_vcg] ms_watcher_vec_reserve'_hkv[where q=q and inz=inz, runs_to_vcg]
    ms_watcher_vec_push'_hkv[where q=q and inz=inz, runs_to_vcg] solver_fail'_hkv2[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk2?›)
  done

lemma ms_solver_attach_clause'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_solver_attach_clause' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_attach_clause'_hk]) auto

lemma ms_solver_propagate'_hk: "hkeep q inz s ⟹ ms_solver_propagate' x1 x2 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding ms_solver_propagate'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ms_solver_clean_all_watches'_hkv[where q=q and inz=inz, runs_to_vcg]
    ms_solver_unchecked_enqueue'_hkv[where q=q and inz=inz, runs_to_vcg]
    ms_solver_value'_hkv[where q=q and inz=inz, runs_to_vcg]
    ms_watcher_vec_push'_hkv[where q=q and inz=inz, runs_to_vcg]
    solver_fail'_hkv2[where q=q and inz=inz, runs_to_vcg]
    whileLoop_hkv[where q=q and inz=inz, runs_to_vcg]
    hk_alloc[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk2?›)
  done

lemma ms_solver_propagate'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_solver_propagate' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_propagate'_hk]) auto

lemma ms_solver_add_clause'_hk: "hkeep q inz s ⟹ ms_solver_add_clause' x1 x2 x3 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding ms_solver_add_clause'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply literal_sort'_hkv[where q=q and inz=inz, runs_to_vcg]
    ms_arena_alloc'_hkv[where q=q and inz=inz, runs_to_vcg]
    ms_cref_vec_push'_hkv[where q=q and inz=inz, runs_to_vcg]
    ms_solver_attach_clause'_hkv[where q=q and inz=inz, runs_to_vcg]
    ms_solver_propagate'_hkv[where q=q and inz=inz, runs_to_vcg]
    ms_solver_unchecked_enqueue'_hkv[where q=q and inz=inz, runs_to_vcg]
    ms_solver_value'_hkv[where q=q and inz=inz, runs_to_vcg]
    solver_fail'_hkv2[where q=q and inz=inz, runs_to_vcg]
    whileLoop_hkv[where q=q and inz=inz, runs_to_vcg]
    hk_alloc[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk2?›)
  done

lemma ms_solver_add_clause'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_solver_add_clause' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_add_clause'_hk]) auto

lemma ms_solver_cancel_until'_hk: "hkeep q inz s ⟹ ms_solver_cancel_until' x1 x2 ∙ s ?⦃λ_ t. hkeep q inz t⦄"
  unfolding ms_solver_cancel_until'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ms_heap_insert'_hkv[where q=q and inz=inz, runs_to_vcg]
    solver_fail'_hkv2[where q=q and inz=inz, runs_to_vcg]
    whileLoop_hkv[where q=q and inz=inz, runs_to_vcg]
    hk_alloc[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹hk2?›)
  done

lemma ms_solver_cancel_until'_hkv[hkv]: "hkeep q inz s ⟹ (⋀r t. hkeep q inz t ⟹ Q r t) ⟹ ms_solver_cancel_until' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_solver_cancel_until'_hk]) auto

section ‹The base ‹add_clause› on the embedded solver›

text ‹The joint step of the simplifier and a caller literal vector (the
  simplifier analogue of ‹astep›): the joint footprint changes only by fresh
  blocks, plus caller cells ‹X›.›
definition sastep :: "MsSimpSolver_C ptr ⇒ MsIntVec_C ptr ⇒ addr set ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "sastep q lp X s t ≡ ∃B. sfresh s (sr.ssfp s q ∪ int.fp s lp) B ∧ lframe (sr.ssfp s q ∪ int.fp s lp ∪ B ∪ X) s t ∧
     sr.ssfp t q ∪ int.fp t lp ⊆ sr.ssfp s q ∪ int.fp s lp ∪ B"

text ‹‹simp_rep_core_step› for a joint step of the base and a literal
  vector outside the simplifier-only footprint.›
lemma simp_rep_astep:
  assumes r: "sr.simp_rep s q ss" and st: "astep s (bp q) lp X t" and b: "solver_rep t (bp q) cs'"
    and dl: "int.fp s lp ∩ sr.sofp s q = {}" and dX: "X ∩ sr.sofp s q = {}" and sd: "ssded q s t"
    and hk: "coll_hook (hooks cs') = coll_hook (hooks (sb ss)) ∧ coll_ctx (hooks cs') = coll_ctx (hooks (sb ss))"
  shows "sr.simp_rep t q (ss⦇sb := cs'⦈) ∧ sastep q lp X s t"
proof -
  obtain B where fresh: "sfresh s (afp s (bp q) lp) B" and fr: "lframe (afp s (bp q) lp ∪ B ∪ X) s t"
    and sub: "afp t (bp q) lp ⊆ afp s (bp q) lp ∪ B" using st by (auto simp: astep_def)
  have hk': "coll_hook (hooks cs') ≠ 0 ⟶ coll_ctx (hooks cs') = ptr_val q" using sr.simp_rep_ctx[OF r] hk by simp
  have dsf: "sr.sofp s q ∩ sfp s (bp q) = {}" by (rule sr.simp_rep_sofp_sfp[OF r])
  have dB: "(afp s (bp q) lp ∪ B) ∩ sr.sofp s q = {}"
    by (rule frame_sfresh_disj[OF fresh])
       (use dsf dl sr.simp_rep_typed[OF r] sr.simp_rep_stack_disj[OF r] sr.sofp_ssfp[of s q] in ‹auto simp: afp_def›)
  have dA: "(afp s (bp q) lp ∪ B ∪ X) ∩ sr.sofp s q = {}" using dB dX by blast
  have bd: "sfp t (bp q) ∩ sr.sofp s q = {}" using sub dB by (auto simp: afp_def)
  note k = sr.simp_rep_keep[OF r fr dA b bd sd hk']
  have "sastep q lp X s t"
    unfolding sastep_def
  proof (intro exI conjI)
    show "sfresh s (sr.ssfp s q ∪ int.fp s lp) B"
      by (rule sfresh_mono[OF fresh _ order_refl]) (use sr.sfp_ssfp[of s q] in ‹auto simp: afp_def›)
    show "lframe (sr.ssfp s q ∪ int.fp s lp ∪ B ∪ X) s t"
      by (rule lframe_mono[OF fr]) (use sr.sfp_ssfp[of s q] in ‹auto simp: afp_def›)
    show "sr.ssfp t q ∪ int.fp t lp ⊆ sr.ssfp s q ∪ int.fp s lp ∪ B"
      using k sub sr.sfp_ssfp[of s q] by (auto simp: sr.ssfp_def afp_def)
  qed
  then show ?thesis using k by blast
qed

text ‹‹ms_solver_add_clause'_swf› lifted to the simplifier state: a normal
  return is a step ‹sinp_add› of the base inside ‹simp_rep›; every failure is
  the simplifier's release-only state (the base hooks are kept, ‹hkeep›).›
lemma simp_base_add_clause:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and wf: "swf H R X Z (sb ss)"
    and ir: "irep s lp C" and ls: "lsep s (bp q) lp" and dl: "int.fp s lp ∩ sr.sofp s q = {}"
    and xa: "xsep s (bp q) lp (ptr_span acc)" and va: "IS_VALID(8 word) s acc" and da: "ptr_span acc ∩ sr.sofp s q = {}"
  shows "ms_solver_add_clause' (bp q) lp acc ∙ s ⦃λr t. hkeep q s t ∧ sastep q lp (ptr_span acc) s t ∧
     astep s (bp q) lp (ptr_span acc) t ∧
     ((r = Result 1 ∧ (∃cs' W. sinp_add H R X Z (sb ss) C cs' ∧ sr.simp_rep t q (ss⦇sb := cs'⦈) ∧
         jrep t (bp q) lp cs' W ∧ (heap_w8 t acc ≠ 0 ⟷ ok cs'))) ∨
      (r = Result 0 ∧ sr.SDead t q))⦄"
proof -
  note rb = sr.simp_rep_base[OF r]
  have jr: "jrep s (bp q) lp (sb ss) C" using rb ir ls by (simp add: jrep_def)
  show ?thesis
    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_solver_add_clause'_hk[OF hkeep_refl[OF sd]]
                                                                 ms_solver_add_clause'_swf[OF jr wf xa va]]])
    subgoal premises P for res t
    proof -
      have hk: "hkeep q s t" and st: "astep s (bp q) lp (ptr_span acc) t"
        and D: "(res = Result 1 ∧ (∃cs' W. jrep t (bp q) lp cs' W ∧ sinp_add H R X Z (sb ss) C cs' ∧
                   (heap_w8 t acc ≠ 0 ⟷ ok cs'))) ∨ (res = Result 0 ∧ Dead t (bp q))"
        using P by simp_all
      have sdt: "ssded q s t" using hkeep_sskeep[OF hk] by (rule sskeep_ssded)
      have hkeq: "coll_hook (hooks c') = coll_hook (hooks (sb ss)) ∧ coll_ctx (hooks c') = coll_ctx (hooks (sb ss))"
        if "solver_rep t (bp q) c'" for c'
        by (rule bhk_hooks[OF rb that hkeep_bhk[OF hk]])
      from D show ?thesis
      proof (elim disjE conjE exE)
        fix cs' W
        assume r1: "res = Result 1" and jt: "jrep t (bp q) lp cs' W" and ia: "sinp_add H R X Z (sb ss) C cs'"
          and ac: "(heap_w8 t acc ≠ 0) = ok cs'"
        have rt: "solver_rep t (bp q) cs'" using jt by (simp add: jrep_def)
        note K = simp_rep_astep[OF r st rt dl da sdt hkeq[OF rt]]
        show ?thesis using K hk st r1 jt ia ac by blast
      next
        assume r0: "res = Result 0" and d: "Dead t (bp q)"
        obtain c' where rt: "solver_rep t (bp q) c'" and fc: "failed c'" using d by (auto simp: Dead_def)
        note K = simp_rep_astep[OF r st rt dl da sdt hkeq[OF rt]]
        have "sr.SDead t q" by (rule sr.SDeadI[OF conjunct1[OF K]]) (simp add: fc)
        then show ?thesis using K hk st r0 by simp
      qed
    qed
    done
qed

end
