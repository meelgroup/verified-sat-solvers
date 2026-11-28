theory Vectors
  imports Core_Abs
begin

section ‹Heap-typing frames in the presence of addressable fields›

text ‹With addressable fields, ‹PTR_VALID› of a field pointer such as
  ‹&solver→trail› depends on the typing of the whole root object (‹MsSolver›),
  not only on the bytes of the pointer's own span.  A typing change is
  harmless for a pointer whose span avoids the changed region ‹A› if every
  root object that contains a changed byte lies entirely inside ‹A›.
  ‹typing_frame A d d'› states exactly this (in both directions).›

definition typing_frame :: "addr set ⇒ heap_typ_desc ⇒ heap_typ_desc ⇒ bool" where
  "typing_frame A d d' ≡ (∀x. x ∉ A ⟶ d' x = d x) ∧
     (∀r a. (valid_root_footprint d a r ∨ valid_root_footprint d' a r) ⟶
            (∃x ∈ {a ..+ size_td r}. d' x ≠ d x) ⟶ {a ..+ size_td r} ⊆ A)"

lemma typing_frame_refl[simp]: "typing_frame A d d"
  by (simp add: typing_frame_def)

lemma typing_frame_sym: "typing_frame A d d' ⟹ typing_frame A d' d"
  unfolding typing_frame_def by metis

lemma typing_frame_mono: "typing_frame A d d' ⟹ A ⊆ B ⟹ typing_frame B d d'"
  unfolding typing_frame_def by blast

lemma valid_root_footprint_cong:
  "valid_root_footprint d a r ⟹ (∀x ∈ {a ..+ size_td r}. d' x = d x) ⟹ valid_root_footprint d' a r"
  by (auto simp: valid_root_footprint_def Let_def intvl_def)

lemma typing_frame_trans:
  assumes f1: "typing_frame A d1 d2" and f2: "typing_frame B d2 d3"
  shows "typing_frame (A ∪ B) d1 d3"
  unfolding typing_frame_def
proof (intro conjI allI impI)
  fix x assume "x ∉ A ∪ B" then show "d3 x = d1 x"
    using f1 f2 by (simp add: typing_frame_def)
next
  fix r a
  assume v: "valid_root_footprint d1 a r ∨ valid_root_footprint d3 a r"
     and c: "∃x ∈ {a ..+ size_td r}. d3 x ≠ d1 x"
  let ?F = "{a ..+ size_td r}"
  from c obtain x where x: "x ∈ ?F" "d3 x ≠ d1 x" by blast
  from v show "?F ⊆ A ∪ B"
  proof
    assume v1: "valid_root_footprint d1 a r"
    show ?thesis
    proof (cases "∃y ∈ ?F. d2 y ≠ d1 y")
      case True then show ?thesis using f1 v1 by (auto simp: typing_frame_def)
    next
      case False
      then have "valid_root_footprint d2 a r" using v1 valid_root_footprint_cong by blast
      moreover have "d3 x ≠ d2 x" using False x by auto
      ultimately show ?thesis using f2 x(1) by (auto simp: typing_frame_def)
    qed
  next
    assume v3: "valid_root_footprint d3 a r"
    show ?thesis
    proof (cases "∃y ∈ ?F. d3 y ≠ d2 y")
      case True then show ?thesis using f2 v3 by (auto simp: typing_frame_def)
    next
      case False
      then have "valid_root_footprint d2 a r" using v3 valid_root_footprint_cong[of d3 a r d2] by auto
      moreover have "d2 x ≠ d1 x" using False x by auto
      ultimately show ?thesis using f1 x(1) by (auto simp: typing_frame_def)
    qed
  qed
qed

lemma valid_root_footprint_typed:
  "valid_root_footprint d a r ⟹ x ∈ {a ..+ size_td r} ⟹ fst (d x)"
  by (auto simp: valid_root_footprint_def Let_def intvl_def)

lemma ptr_valid_witness:
  fixes p :: "'a::mem_type ptr"
  assumes "PTR_VALID('a) d p"
  obtains r a where "valid_root_footprint d a r" "c_guard_u r a"
    "ptr_span p ⊆ {a ..+ size_td r}"
proof -
  from assms obtain r path a where r: "root_ptr_valid_u r d a"
    "core.addressable_field r path (typ_uinfo_t TYPE('a))"
    "ptr_val p = a + of_nat (field_offset_untyped r path)"
    unfolding core.ptr_valid_def by (auto elim: core.ptr_valid_u.cases)
  have "ptr_span p ⊆ {a ..+ size_td r}"
    using core.intvl_subset_of_addressable_field[OF r(2), of a] r(3)
    by (simp add: size_of_def typ_uinfo_t_def)
  then show ?thesis using r(1) by (intro that) (auto simp: root_ptr_valid_u_def)
qed

lemma ptr_valid_typed:
  fixes p :: "'a::mem_type ptr"
  shows "PTR_VALID('a) d p ⟹ x ∈ ptr_span p ⟹ fst (d x)"
  by (erule ptr_valid_witness) (auto intro: valid_root_footprint_typed)

lemma ptr_valid_frame_imp:
  fixes p :: "'a::mem_type ptr"
  assumes tf: "typing_frame A d d'" and sp: "ptr_span p ∩ A = {}" and v: "PTR_VALID('a) d p"
  shows "PTR_VALID('a) d' p"
proof -
  from v obtain r path a where r: "root_ptr_valid_u r d a"
    "core.addressable_field r path (typ_uinfo_t TYPE('a))"
    "ptr_val p = a + of_nat (field_offset_untyped r path)"
    unfolding core.ptr_valid_def by (auto elim: core.ptr_valid_u.cases)
  let ?F = "{a ..+ size_td r}"
  have sub: "ptr_span p ⊆ ?F"
    using core.intvl_subset_of_addressable_field[OF r(2), of a] r(3)
    by (simp add: size_of_def typ_uinfo_t_def)
  have pin: "ptr_val p ∈ ptr_span p" by (simp add: intvl_self)
  have vr: "valid_root_footprint d a r" using r(1) by (simp add: root_ptr_valid_u_def)
  have "∀x ∈ ?F. d' x = d x"
  proof (rule ccontr)
    assume "¬ (∀x ∈ ?F. d' x = d x)"
    then have "?F ⊆ A" using tf vr by (auto simp: typing_frame_def)
    then show False using sub pin sp by blast
  qed
  then have "root_ptr_valid_u r d' a"
    using r(1) valid_root_footprint_cong by (auto simp: root_ptr_valid_u_def)
  then show ?thesis
    unfolding core.ptr_valid_def using r(2,3) core.ptr_valid_u.intros by metis
qed

lemma ptr_valid_frame:
  fixes p :: "'a::mem_type ptr"
  shows "typing_frame A d d' ⟹ ptr_span p ∩ A = {} ⟹ PTR_VALID('a) d' p ⟷ PTR_VALID('a) d p"
  using ptr_valid_frame_imp[of A d d' p] ptr_valid_frame_imp[of A d' d p] typing_frame_sym by blast

lemma root_ptr_valid_frame:
  fixes p :: "'a::mem_type ptr"
  assumes "∀a ∈ ptr_span p. d' a = d a"
  shows "root_ptr_valid d' p ⟷ root_ptr_valid d p"
  using valid_root_footprint_cong_state[of "typ_uinfo_t TYPE('a)" "ptr_val p" d d'] assms
  by (simp add: root_ptr_valid_def size_of_tag)

lemma root_ptr_valid_typed:
  fixes p :: "'a::mem_type ptr"
  assumes "root_ptr_valid d p" "a ∈ ptr_span p"
  shows "fst (d a)"
  using assms
  by (auto simp add: root_ptr_valid_def valid_root_footprint_def intvl_def size_of_tag Let_def)

lemma read_dedicated_heap_frame:
  fixes p :: "'a::mem_type ptr"
  assumes ty: "typing_frame A (hrs_htd h) (hrs_htd h')" and sp: "ptr_span p ∩ A = {}"
  assumes mem: "∀a ∈ ptr_span p. fst (hrs_htd h a) ⟶ hrs_mem h' a = hrs_mem h a"
  shows "read_dedicated_heap h' p = read_dedicated_heap h p"
proof (cases "PTR_VALID('a) (hrs_htd h) p")
  case True
  then have v': "PTR_VALID('a) (hrs_htd h') p" using ptr_valid_frame[OF ty sp] by simp
  have "h_val (hrs_mem h') p = h_val (hrs_mem h) p"
    unfolding h_val_def
    using mem True ptr_valid_typed[of "hrs_htd h" p]
    by (auto intro!: arg_cong[where f=from_bytes] heap_list_h_eq2)
  then show ?thesis
    using True v' by (simp add: core.read_dedicated_heap_def core.ptr_valid.ptr_valid_plift_Some_hval)
next
  case False
  then have "¬ PTR_VALID('a) (hrs_htd h') p" using ptr_valid_frame[OF ty sp] by simp
  then show ?thesis
    using False core.ptr_valid.plift_Some_iff[of h p] core.ptr_valid.plift_Some_iff[of h' p]
    by (auto simp add: core.read_dedicated_heap_def)
qed

section ‹Frames on the lifted state›

text ‹‹lframe A s t›: ‹t› differs from ‹s› only inside the address set ‹A›:
  the ghost allocator table agrees outside ‹A›, the typing changes only inside
  ‹A› and only on whole root objects inside ‹A› (‹typing_frame›), and every heap
  of ‹lifted_globals› (the per-type heaps and the dedicated heaps of structs
  with addressable fields) agrees on every pointer whose span avoids ‹A›.  The
  derived heaps (‹heap_MsSolver_C›, ‹heap_MsWatchList_C›, ...) are functions
  of these.›
definition heaps_agree :: "addr set ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "heaps_agree A s t ≡
     (∀p. ptr_span p ∩ A = {} ⟶ heap_w64 t p = heap_w64 s p) ∧
     (∀p. ptr_span p ∩ A = {} ⟶ heap_w32 t p = heap_w32 s p) ∧
     (∀p. ptr_span p ∩ A = {} ⟶ heap_w8 t p = heap_w8 s p) ∧
     (∀p. ptr_span p ∩ A = {} ⟶ heap_w32'ptr t p = heap_w32'ptr s p) ∧
     (∀p. ptr_span p ∩ A = {} ⟶ heap_MsReal_C'ptr t p = heap_MsReal_C'ptr s p) ∧
     (∀p. ptr_span p ∩ A = {} ⟶ heap_unit'ptr t p = heap_unit'ptr s p) ∧
     (∀p. ptr_span p ∩ A = {} ⟶ heap_MsArena_C'ptr t p = heap_MsArena_C'ptr s p) ∧
     (∀p. ptr_span p ∩ A = {} ⟶ heap_MsWatcher_C'ptr t p = heap_MsWatcher_C'ptr s p) ∧
     (∀p. ptr_span p ∩ A = {} ⟶ heap_MsWatchList_C'ptr t p = heap_MsWatchList_C'ptr s p) ∧
     (∀p. ptr_span p ∩ A = {} ⟶ heap_MsAllocation_C'ptr t p = heap_MsAllocation_C'ptr s p) ∧
     (∀p. ptr_span p ∩ A = {} ⟶ heap_MsLit_C t p = heap_MsLit_C s p) ∧
     (∀p. ptr_span p ∩ A = {} ⟶ heap_MsReal_C t p = heap_MsReal_C s p) ∧
     (∀p. ptr_span p ∩ A = {} ⟶ heap_MsLbool_C t p = heap_MsLbool_C s p) ∧
     (∀p. ptr_span p ∩ A = {} ⟶ heap_MsRealF_C t p = heap_MsRealF_C s p) ∧
     (∀p. ptr_span p ∩ A = {} ⟶ heap_MsIntVec_C t p = heap_MsIntVec_C s p) ∧
     (∀p. ptr_span p ∩ A = {} ⟶ heap_MsCRefVec_C t p = heap_MsCRefVec_C s p) ∧
     (∀p. ptr_span p ∩ A = {} ⟶ heap_MsRealVec_C t p = heap_MsRealVec_C s p) ∧
     (∀p. ptr_span p ∩ A = {} ⟶ heap_MsWatcherVec_C t p = heap_MsWatcherVec_C s p) ∧
     (∀p. ptr_span p ∩ A = {} ⟶ heap_MsClause_C'extra_C'struct t p = heap_MsClause_C'extra_C'struct s p) ∧
     (∀p. ptr_span p ∩ A = {} ⟶ heap_MsOccurrence_C'ptr t p = heap_MsOccurrence_C'ptr s p) ∧
     (∀p. ptr_span p ∩ A = {} ⟶ dedicated_heap_MsClause_C t p = dedicated_heap_MsClause_C s p) ∧
     (∀p. ptr_span p ∩ A = {} ⟶ dedicated_heap_MsAllocation_C t p = dedicated_heap_MsAllocation_C s p) ∧
     (∀p. ptr_span p ∩ A = {} ⟶ dedicated_heap_MsWatchList_C t p = dedicated_heap_MsWatchList_C s p) ∧
     (∀p. ptr_span p ∩ A = {} ⟶ dedicated_heap_MsRefQueue_C t p = dedicated_heap_MsRefQueue_C s p) ∧
     (∀p. ptr_span p ∩ A = {} ⟶ dedicated_heap_MsWatcher_C t p = dedicated_heap_MsWatcher_C s p) ∧
     (∀p. ptr_span p ∩ A = {} ⟶ dedicated_heap_MsWatchListVec_C t p = dedicated_heap_MsWatchListVec_C s p) ∧
     (∀p. ptr_span p ∩ A = {} ⟶ dedicated_heap_MsArena_C t p = dedicated_heap_MsArena_C s p) ∧
     (∀p. ptr_span p ∩ A = {} ⟶ dedicated_heap_MsHeap_C t p = dedicated_heap_MsHeap_C s p) ∧
     (∀p. ptr_span p ∩ A = {} ⟶ dedicated_heap_MsSolver_C t p = dedicated_heap_MsSolver_C s p) ∧
     (∀p. ptr_span p ∩ A = {} ⟶ dedicated_heap_MsOccurrenceVec_C t p = dedicated_heap_MsOccurrenceVec_C s p) ∧
     (∀p. ptr_span p ∩ A = {} ⟶ dedicated_heap_MsOccurrence_C t p = dedicated_heap_MsOccurrence_C s p) ∧
     (∀p. ptr_span p ∩ A = {} ⟶ dedicated_heap_MsSimpSolver_C t p = dedicated_heap_MsSimpSolver_C s p)"

definition lframe :: "addr set ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "lframe A s t ≡
     phantom_machine_state_'' t = phantom_machine_state_'' s ∧
     (∀a. a ∉ A ⟶ ghost'state_'' t a = ghost'state_'' s a) ∧
     typing_frame A (heap_typing s) (heap_typing t) ∧ heaps_agree A s t"

lemma heaps_agree_refl[simp]: "heaps_agree A s s"
  by (simp add: heaps_agree_def)

lemma heaps_agree_trans: "heaps_agree A s t ⟹ heaps_agree B t u ⟹ heaps_agree (A ∪ B) s u"
  unfolding heaps_agree_def by (simp add: Int_Un_distrib)

lemma all_span_mono: "(∀p. ptr_span p ∩ A = {} ⟶ P p) ⟹ A ⊆ B ⟹ (∀p. ptr_span p ∩ B = {} ⟶ P p)"
  by blast

lemma heaps_agree_mono: "heaps_agree A s t ⟹ A ⊆ B ⟹ heaps_agree B s t"
  unfolding heaps_agree_def
  apply (elim conjE)
  apply (intro conjI)
  apply (all ‹erule (1) all_span_mono›)
  done

lemma lframe_refl[simp]: "lframe A s s"
  by (simp add: lframe_def)

lemma lframe_trans: "lframe A s t ⟹ lframe B t u ⟹ lframe (A ∪ B) s u"
  unfolding lframe_def by (auto intro: typing_frame_trans heaps_agree_trans)

lemma lframe_mono: "lframe A s t ⟹ A ⊆ B ⟹ lframe B s t"
  unfolding lframe_def by (auto intro: typing_frame_mono heaps_agree_mono)

lemma lframe_typing: "lframe A s t ⟹ typing_frame A (heap_typing s) (heap_typing t)"
  by (simp add: lframe_def)

lemma lframe_typing_out: "lframe A s t ⟹ a ∉ A ⟹ heap_typing t a = heap_typing s a"
  by (simp add: lframe_def typing_frame_def)

lemma lframe_valid:
  fixes p :: "'a::mem_type ptr"
  shows "lframe A s t ⟹ ptr_span p ∩ A = {} ⟹ IS_VALID('a) t p ⟷ IS_VALID('a) s p"
  by (rule ptr_valid_frame[OF lframe_typing])

lemma lift_global_heap_lframe:
  assumes ty: "typing_frame A (hrs_htd (t_hrs_' g)) (hrs_htd (t_hrs_' g'))"
  assumes mem: "⋀a. a ∉ A ⟹ fst (hrs_htd (t_hrs_' g) a) ⟹ hrs_mem (t_hrs_' g') a = hrs_mem (t_hrs_' g) a"
  assumes gh: "⋀a. a ∉ A ⟹ ghost'state_' g' a = ghost'state_' g a"
  assumes ph: "phantom_machine_state_' g' = phantom_machine_state_' g"
  shows "lframe A (lift_global_heap g) (lift_global_heap g')"
  unfolding lframe_def heaps_agree_def lift_global_heap_def
  using ty mem gh ph
  by (auto intro!: read_dedicated_heap_frame simp: disjoint_iff)

lemma lframe_empty: "lframe {} s t ⟹ t = s"
  by (cases s; cases t) (auto simp: lframe_def heaps_agree_def typing_frame_def fun_eq_iff)

lemma ptr_span_self: "ptr_val (p::'a::mem_type ptr) ∈ ptr_span p"
  by (simp add: intvl_self)

lemma ptr_span_disj_neq: "ptr_span (p::'a::mem_type ptr) ∩ ptr_span q = {} ⟹ p ≠ q"
  by (metis Int_absorb empty_iff ptr_span_self)

text ‹Updates of a per-type heap at one pointer.›
lemma lframe_heap_w32_upd0:
  "(⋀p. p ≠ v ⟹ f (heap_w32 s) p = heap_w32 s p) ⟹ lframe (ptr_span v) s (heap_w32_update f s)"
  unfolding lframe_def heaps_agree_def using ptr_span_disj_neq[of _ v] by auto

lemma lframe_heap_w32_upd:
  "(⋀p. p ≠ v ⟹ f (heap_w32 s) p = heap_w32 s p) ⟹ ptr_span v ⊆ A ⟹ lframe A s (heap_w32_update f s)"
  by (rule lframe_mono[OF lframe_heap_w32_upd0])

lemma lframe_heap_MsReal_C_upd0:
  "(⋀p. p ≠ v ⟹ f (heap_MsReal_C s) p = heap_MsReal_C s p) ⟹ lframe (ptr_span v) s (heap_MsReal_C_update f s)"
  unfolding lframe_def heaps_agree_def using ptr_span_disj_neq[of _ v] by auto

lemma lframe_heap_MsReal_C_upd:
  "(⋀p. p ≠ v ⟹ f (heap_MsReal_C s) p = heap_MsReal_C s p) ⟹ ptr_span v ⊆ A ⟹ lframe A s (heap_MsReal_C_update f s)"
  by (rule lframe_mono[OF lframe_heap_MsReal_C_upd0])

lemma lframe_heap_MsIntVec_C_upd0:
  "(⋀p. p ≠ v ⟹ f (heap_MsIntVec_C s) p = heap_MsIntVec_C s p) ⟹ lframe (ptr_span v) s (heap_MsIntVec_C_update f s)"
  unfolding lframe_def heaps_agree_def using ptr_span_disj_neq[of _ v] by auto

lemma lframe_heap_MsIntVec_C_upd:
  "(⋀p. p ≠ v ⟹ f (heap_MsIntVec_C s) p = heap_MsIntVec_C s p) ⟹ ptr_span v ⊆ A ⟹ lframe A s (heap_MsIntVec_C_update f s)"
  by (rule lframe_mono[OF lframe_heap_MsIntVec_C_upd0])

lemma lframe_heap_MsCRefVec_C_upd0:
  "(⋀p. p ≠ v ⟹ f (heap_MsCRefVec_C s) p = heap_MsCRefVec_C s p) ⟹ lframe (ptr_span v) s (heap_MsCRefVec_C_update f s)"
  unfolding lframe_def heaps_agree_def using ptr_span_disj_neq[of _ v] by auto

lemma lframe_heap_MsCRefVec_C_upd:
  "(⋀p. p ≠ v ⟹ f (heap_MsCRefVec_C s) p = heap_MsCRefVec_C s p) ⟹ ptr_span v ⊆ A ⟹ lframe A s (heap_MsCRefVec_C_update f s)"
  by (rule lframe_mono[OF lframe_heap_MsCRefVec_C_upd0])

lemma lframe_heap_MsRealVec_C_upd0:
  "(⋀p. p ≠ v ⟹ f (heap_MsRealVec_C s) p = heap_MsRealVec_C s p) ⟹ lframe (ptr_span v) s (heap_MsRealVec_C_update f s)"
  unfolding lframe_def heaps_agree_def using ptr_span_disj_neq[of _ v] by auto

lemma lframe_heap_MsRealVec_C_upd:
  "(⋀p. p ≠ v ⟹ f (heap_MsRealVec_C s) p = heap_MsRealVec_C s p) ⟹ ptr_span v ⊆ A ⟹ lframe A s (heap_MsRealVec_C_update f s)"
  by (rule lframe_mono[OF lframe_heap_MsRealVec_C_upd0])

lemma lframe_heap_MsWatcherVec_C_upd0:
  "(⋀p. p ≠ v ⟹ f (heap_MsWatcherVec_C s) p = heap_MsWatcherVec_C s p) ⟹ lframe (ptr_span v) s (heap_MsWatcherVec_C_update f s)"
  unfolding lframe_def heaps_agree_def using ptr_span_disj_neq[of _ v] by auto

lemma lframe_heap_MsWatcherVec_C_upd:
  "(⋀p. p ≠ v ⟹ f (heap_MsWatcherVec_C s) p = heap_MsWatcherVec_C s p) ⟹ ptr_span v ⊆ A ⟹ lframe A s (heap_MsWatcherVec_C_update f s)"
  by (rule lframe_mono[OF lframe_heap_MsWatcherVec_C_upd0])

subsection ‹Updates of the derived heaps›

lemma span_sub_neq:
  "ptr_span (q::'b::mem_type ptr) ⊆ ptr_span (p::'a::mem_type ptr) ⟹
   ptr_span (p'::'b ptr) ∩ ptr_span p = {} ⟹ p' ≠ q"
  using ptr_span_self[of q] by blast

lemma watcher_ref_span: "ptr_span (PTR(32 word) &(p→[''reference_C''])) ⊆ ptr_span (p::MsWatcher_C ptr)"
  using field_lvalue_ptr_span_root_contained[where 'b="32 word" and p=p and f="[''reference_C'']"]
  by simp

lemma wlvec_data_span:
  "ptr_span (PTR(MsWatchList_C ptr) &(p→[''data_C''])) ⊆ ptr_span (p::MsWatchListVec_C ptr)"
  using field_lvalue_ptr_span_root_contained[where 'b="MsWatchList_C ptr" and p=p and f="[''data_C'']"]
  by simp

lemma wlist_entries_span:
  "ptr_span (PTR(MsWatcherVec_C) &(p→[''entries_C''])) ⊆ ptr_span (p::MsWatchList_C ptr)"
  using field_lvalue_ptr_span_root_contained[where 'b="MsWatcherVec_C" and p=p and f="[''entries_C'']"]
  by simp

lemma lframe_heap_MsWatcher_C_map0: "lframe (ptr_span p) s (heap_MsWatcher_C_map p f s)"
  unfolding heap_MsWatcher_C_map_def lframe_def heaps_agree_def
  using span_sub_neq[OF watcher_ref_span[of p]] ptr_span_disj_neq[of _ p]
  by (auto simp: upd_fun_def fun_upd_apply)

lemma lframe_heap_MsWatcher_C_map: "ptr_span p ⊆ A ⟹ lframe A s (heap_MsWatcher_C_map p f s)"
  by (rule lframe_mono[OF lframe_heap_MsWatcher_C_map0])

lemma lframe_heap_MsWatchListVec_C_map0: "lframe (ptr_span p) s (heap_MsWatchListVec_C_map p f s)"
  unfolding heap_MsWatchListVec_C_map_def lframe_def heaps_agree_def
  using span_sub_neq[OF wlvec_data_span[of p]] ptr_span_disj_neq[of _ p]
  by (auto simp: upd_fun_def fun_upd_apply)

lemma lframe_heap_MsWatchListVec_C_map: "ptr_span p ⊆ A ⟹ lframe A s (heap_MsWatchListVec_C_map p f s)"
  by (rule lframe_mono[OF lframe_heap_MsWatchListVec_C_map0])

lemma heap_MsWatcher_C_lframe:
  assumes "lframe A s t" "ptr_span p ∩ A = {}"
  shows "heap_MsWatcher_C t p = heap_MsWatcher_C s p"
proof -
  have "ptr_span (PTR(32 word) &(p→[''reference_C''])) ∩ A = {}"
    using watcher_ref_span[of p] assms(2) by blast
  then show ?thesis using assms by (simp add: heap_MsWatcher_C_def lframe_def heaps_agree_def)
qed

lemma heap_MsWatchListVec_C_lframe:
  assumes "lframe A s t" "ptr_span p ∩ A = {}"
  shows "heap_MsWatchListVec_C t p = heap_MsWatchListVec_C s p"
proof -
  have "ptr_span (PTR(MsWatchList_C ptr) &(p→[''data_C''])) ∩ A = {}"
    using wlvec_data_span[of p] assms(2) by blast
  then show ?thesis using assms by (simp add: heap_MsWatchListVec_C_def lframe_def heaps_agree_def)
qed

lemma heap_MsWatchList_C_lframe:
  assumes "lframe A s t" "ptr_span p ∩ A = {}"
  shows "heap_MsWatchList_C t p = heap_MsWatchList_C s p"
proof -
  have "ptr_span (PTR(MsWatcherVec_C) &(p→[''entries_C''])) ∩ A = {}"
    using wlist_entries_span[of p] assms(2) by blast
  then show ?thesis using assms by (simp add: heap_MsWatchList_C_def lframe_def heaps_agree_def)
qed

section ‹Arrays of root cells›

lemma ptr_val_add_nat:
  "ptr_val ((q::'e::mem_type ptr) +⇩p int i) = ptr_val q + of_nat (i * size_of TYPE('e))"
  by (simp add: ptr_add_def)

lemma cell_span_sub:
  fixes q :: "'e::mem_type ptr"
  assumes "i < c"
  shows "ptr_span (q +⇩p int i) ⊆ {ptr_val q ..+ c * size_of TYPE('e)}"
proof
  fix x assume "x ∈ ptr_span (q +⇩p int i)"
  then have "x ∈ {ptr_val q + of_nat (i * size_of TYPE('e)) ..+ size_of TYPE('e)}"
    by (simp only: ptr_span_ptr_add_nat)
  then obtain k where k: "k < size_of TYPE('e)" "x = ptr_val q + of_nat (i * size_of TYPE('e)) + of_nat k"
    by (auto simp: intvl_def simp del: of_nat_mult)
  then have x: "x = ptr_val q + of_nat (i * size_of TYPE('e) + k)" by (simp only: of_nat_add add.assoc)
  have "Suc i ≤ c" using assms by simp
  then have "Suc i * size_of TYPE('e) ≤ c * size_of TYPE('e)" by (rule mult_le_mono1)
  then have "i * size_of TYPE('e) + k < c * size_of TYPE('e)" using k(1) by simp
  then show "x ∈ {ptr_val q ..+ c * size_of TYPE('e)}" unfolding intvl_def fst_conv snd_conv using x by blast
qed

lemma blk_in_cell:
  fixes q :: "'e::mem_type ptr"
  assumes "x ∈ {ptr_val q ..+ c * size_of TYPE('e)}"
  shows "∃i < c. x ∈ ptr_span (q +⇩p int i)"
proof -
  let ?z = "size_of TYPE('e)"
  from assms obtain k where k: "k < c * ?z" "x = ptr_val q + of_nat k" by (auto simp: intvl_def)
  have z: "0 < ?z" by simp
  have "k = k div ?z * ?z + k mod ?z" by simp
  then have x: "x = ptr_val q + of_nat (k div ?z * ?z) + of_nat (k mod ?z)"
    using k(2) by (metis add.assoc of_nat_add)
  have m: "k mod ?z < ?z" using z by simp
  have d: "k div ?z < c" using k(1) z by (simp add: less_mult_imp_div_less)
  have "x ∈ ptr_span (q +⇩p int (k div ?z))"
    unfolding intvl_def fst_conv snd_conv ptr_val_add_nat using x m by blast
  then show ?thesis using d by blast
qed

lemma cell_val_inj:
  fixes q :: "'e::mem_type ptr"
  assumes "i < c" "j < c" "c * size_of TYPE('e) ≤ addr_card" "ptr_val (q +⇩p int i) = ptr_val (q +⇩p int j)"
  shows "i = j"
proof -
  let ?z = "size_of TYPE('e)"
  have eq: "(of_nat (i * ?z) :: addr) = of_nat (j * ?z)"
    using assms(4) by (simp only: ptr_val_add_nat add_left_cancel)
  have i: "i * ?z < c * ?z" using assms(1) by simp
  have j: "j * ?z < c * ?z" using assms(2) by simp
  have b: "i * ?z < 2 ^ LENGTH(addr_bitsize)" "j * ?z < 2 ^ LENGTH(addr_bitsize)"
    using less_le_trans[OF i assms(3)] less_le_trans[OF j assms(3)] by (simp_all add: addr_card)
  have "i * ?z = j * ?z" using of_nat_inj[OF b] eq by blast
  then show ?thesis by simp
qed

lemma root_cells_disj:
  fixes q :: "'e::mem_type ptr"
  assumes "∀i < c. root_ptr_valid d (q +⇩p int i)" "c * size_of TYPE('e) ≤ addr_card"
          "i < c" "j < c" "i ≠ j"
  shows "ptr_span (q +⇩p int i) ∩ ptr_span (q +⇩p int j) = {}"
proof -
  have "q +⇩p int i ≠ q +⇩p int j" using cell_val_inj[of i c j q] assms(2-5) by auto
  then show ?thesis using assms(1,3,4) root_ptr_valid_same_type_neq_disjoint by blast
qed

text ‹A root object that shares a byte with an array of root cells of type
  ‹'e› is one of the cells.›
lemma root_in_cells:
  fixes q :: "'e::mem_type ptr"
  assumes r: "valid_root_footprint d a r" and x: "x ∈ {a ..+ size_td r}"
  assumes xb: "x ∈ {ptr_val q ..+ k * size_of TYPE('e)}"
  assumes cells: "∀i<k. root_ptr_valid d (q +⇩p int i)"
  shows "{a ..+ size_td r} ⊆ {ptr_val q ..+ k * size_of TYPE('e)}"
proof -
  obtain i where i: "i < k" "x ∈ ptr_span (q +⇩p int i)" using blk_in_cell[OF xb] by blast
  have c: "valid_root_footprint d (ptr_val (q +⇩p int i)) (typ_uinfo_t TYPE('e))"
    using cells i(1) by (simp add: root_ptr_valid_def)
  have "¬ disjnt {a ..+ size_td r} (ptr_span (q +⇩p int i))"
    using x i(2) by (auto simp: disjnt_def size_of_tag)
  then have "a = ptr_val (q +⇩p int i) ∧ r = typ_uinfo_t TYPE('e)"
    using valid_root_footprint_disjnt_or_eq[OF r c] by (simp add: size_of_tag)
  then have "{a ..+ size_td r} = ptr_span (q +⇩p int i)" by (simp add: size_of_tag)
  then show ?thesis using cell_span_sub[OF i(1)] by simp
qed

text ‹Every byte of ‹B› lies in ‹F› or was untyped (unowned) in ‹s›.›
definition fresh_in :: "lifted_globals ⇒ addr set ⇒ addr set ⇒ bool" where
  "fresh_in s F B ≡ ∀x ∈ B. x ∈ F ∨ ¬ fst (heap_typing s x)"

lemma old_size_NULL[simp]: "old_size tbl NULL = 0"
  by (simp add: old_size_def)

lemma h_val_bytes_eq:
  fixes x y :: "'a::mem_type ptr"
  assumes "⋀k. k < size_of TYPE('a) ⟹ m' (ptr_val x + of_nat k) = m (ptr_val y + of_nat k)"
  shows "h_val m' x = h_val m y"
  unfolding h_val_def using assms
  by (auto intro!: arg_cong[where f=from_bytes] nth_equalityI simp: heap_list_nth)


text ‹The old block of a ‹realloc›/‹free› argument is an array of root cells.›
definition old_cells :: "heap_typ_desc ⇒ 'e::mem_type ptr ⇒ nat ⇒ bool" where
  "old_cells d p osz ≡
     p = NULL ∨ (∃k. osz = k * size_of TYPE('e) ∧ (∀i<k. root_ptr_valid d (p +⇩p int i)))"

section ‹Generic vector representation›

text ‹A vector struct of type ‹'v› with fields ‹data›, ‹size›, ‹capacity›
  (read through ‹vdata›, ‹vsize›, ‹vcap›), whose ‹data› block holds root
  cells of type ‹'e›.  The cell values are read through the heap ‹cval› at
  pointer type ‹'c›, which has the same layout as ‹'e› (for ‹int› the cells
  are read as ‹32 word›, ‹cc› is the pointer coercion).  The struct itself may
  be a field of a larger object (‹&solver→trail›); only its validity is
  required.›
locale vec_inst =
  fixes vdata :: "lifted_globals ⇒ 'v::mem_type ptr ⇒ 'e::mem_type ptr"
    and vsize :: "lifted_globals ⇒ 'v ptr ⇒ 64 word"
    and vcap :: "lifted_globals ⇒ 'v ptr ⇒ 64 word"
    and cval :: "lifted_globals ⇒ 'c::mem_type ptr ⇒ 'c"
    and cc :: "'e ptr ⇒ 'c ptr"
  assumes view_frame: "⋀A s t v. lframe A s t ⟹ ptr_span v ∩ A = {} ⟹
             vdata t v = vdata s v ∧ vsize t v = vsize s v ∧ vcap t v = vcap s v"
    and cval_frame: "⋀A s t c. lframe A s t ⟹ ptr_span c ∩ A = {} ⟹ cval t c = cval s c"
    and cval_lift: "⋀g q. IS_VALID('c) (lift_global_heap g) q ⟹
             cval (lift_global_heap g) q = h_val (hrs_mem (t_hrs_' g)) q"
    and cc_val: "⋀q. ptr_val (cc q) = ptr_val q"
    and c_typ: "typ_uinfo_t TYPE('c) = typ_uinfo_t TYPE('e)"
    and c_align: "align_of TYPE('c) = align_of TYPE('e)"
begin

lemma c_size: "size_of TYPE('c) = size_of TYPE('e)"
  by (metis c_typ export_uinfo_size size_of_def typ_uinfo_t_def)

lemma span_cc: "ptr_span (cc q) = ptr_span q"
  by (simp add: cc_val c_size)

lemma root_cc: "root_ptr_valid d (cc q) ⟷ root_ptr_valid d q"
  by (simp add: root_ptr_valid_def c_guard_def ptr_aligned_def c_null_guard_def cc_val c_typ c_size c_align)

lemma root_valid_cc: "root_ptr_valid d q ⟹ PTR_VALID('c) d (cc q)"
  by (simp add: root_cc core.root_ptr_valid_ptr_valid)

definition blk :: "lifted_globals ⇒ 'v ptr ⇒ addr set" where
  "blk s v ≡ {ptr_val (vdata s v) ..+ unat (vcap s v) * size_of TYPE('e)}"

definition fp :: "lifted_globals ⇒ 'v ptr ⇒ addr set" where
  "fp s v ≡ ptr_span v ∪ blk s v"

text ‹‹rep s v xs›: the struct at ‹v› is valid; ‹data› is NULL with capacity 0,
  or the base of a live allocator block of exactly ‹capacity› cells (ghost
  table), all of which are valid root objects; the first ‹size = length xs›
  cells hold ‹xs›; the struct does not overlap its block.›
definition rep :: "lifted_globals ⇒ 'v ptr ⇒ 'c list ⇒ bool" where
  "rep s v xs ≡
     IS_VALID('v) s v ∧
     length xs = unat (vsize s v) ∧ length xs ≤ unat (vcap s v) ∧
     unat (vcap s v) * size_of TYPE('e) ≤ addr_card ∧
     (if vdata s v = NULL then vcap s v = 0
      else 0 < unat (vcap s v) ∧
           ghost'state_'' s (ptr_val (vdata s v)) = Some (unat (vcap s v) * size_of TYPE('e)) ∧
           (∀i < unat (vcap s v). root_ptr_valid (heap_typing s) (vdata s v +⇩p int i))) ∧
     (∀i < length xs. cval s (cc (vdata s v +⇩p int i)) = xs ! i) ∧
     ptr_span v ∩ blk s v = {}"

lemma rep_valid: "rep s v xs ⟹ IS_VALID('v) s v"
  by (simp add: rep_def)

lemma rep_len: "rep s v xs ⟹ length xs = unat (vsize s v)"
  by (simp add: rep_def)

lemma rep_cap: "rep s v xs ⟹ length xs ≤ unat (vcap s v)"
  by (simp add: rep_def)

lemma rep_bound: "rep s v xs ⟹ unat (vcap s v) * size_of TYPE('e) ≤ addr_card"
  by (simp add: rep_def)

lemma rep_cells: "rep s v xs ⟹ ∀i < unat (vcap s v). root_ptr_valid (heap_typing s) (vdata s v +⇩p int i)"
  by (auto simp: rep_def split: if_splits)

lemma rep_cell_valid: "rep s v xs ⟹ i < unat (vcap s v) ⟹ IS_VALID('c) s (cc (vdata s v +⇩p int i))"
  using rep_cells root_valid_cc by blast

lemma rep_cell_val: "rep s v xs ⟹ i < length xs ⟹ cval s (cc (vdata s v +⇩p int i)) = xs ! i"
  by (simp add: rep_def)

lemma rep_disj: "rep s v xs ⟹ ptr_span v ∩ blk s v = {}"
  by (simp add: rep_def)

lemma rep_cell_span: "i < unat (vcap s v) ⟹ ptr_span (vdata s v +⇩p int i) ⊆ blk s v"
  unfolding blk_def by (rule cell_span_sub)

lemma rep_data_in_blk: "rep s v xs ⟹ vdata s v ≠ NULL ⟹ ptr_val (vdata s v) ∈ blk s v"
  by (auto simp: rep_def blk_def intvl_def intro!: exI[of _ 0])

lemma rep_free_pre: "rep s v xs ⟹ free_pre (ghost'state_'' s) (vdata s v)"
  by (auto simp: rep_def free_pre_def split: if_splits)

lemma rep_realloc_pre: "rep s v xs ⟹ realloc_pre (ghost'state_'' s) (vdata s v)"
  by (auto simp: rep_def realloc_pre_def split: if_splits)

lemma rep_old_size: "rep s v xs ⟹ old_size (ghost'state_'' s) (vdata s v) = unat (vcap s v) * size_of TYPE('e)"
  by (auto simp: rep_def old_size_def split: if_splits)

lemma rep_old_cells: "rep s v xs ⟹ old_cells (heap_typing s) (vdata s v) (old_size (ghost'state_'' s) (vdata s v))"
  unfolding old_cells_def using rep_old_size[of s v xs] rep_cells[of s v xs] by blast

lemma rep_typed:
  assumes rep: "rep s v xs" and x: "x ∈ fp s v"
  shows "fst (heap_typing s x)"
proof (cases "x ∈ ptr_span v")
  case True then show ?thesis using rep_valid[OF rep] ptr_valid_typed by blast
next
  case False
  then have "x ∈ {ptr_val (vdata s v) ..+ unat (vcap s v) * size_of TYPE('e)}"
    using x by (simp add: fp_def blk_def)
  then obtain i where i: "i < unat (vcap s v)" "x ∈ ptr_span (vdata s v +⇩p int i)"
    using blk_in_cell by blast
  then show ?thesis using rep_cells[OF rep] root_ptr_valid_typed by blast
qed

lemma rep_frame:
  assumes rep: "rep s w ys" and fr: "lframe A s t" and dis: "A ∩ fp s w = {}"
  shows "rep t w ys ∧ fp t w = fp s w ∧ blk t w = blk s w ∧
         vdata t w = vdata s w ∧ vsize t w = vsize s w ∧ vcap t w = vcap s w"
proof -
  have sv: "ptr_span w ∩ A = {}" using dis by (auto simp: fp_def)
  note vw = view_frame[OF fr sv]
  have blk: "blk t w = blk s w" by (simp add: blk_def vw)
  have cells: "⋀i. i < unat (vcap s w) ⟹ ptr_span (vdata s w +⇩p int i) ∩ A = {}"
    using dis rep_cell_span by (fastforce simp: fp_def)
  have valid: "IS_VALID('v) t w" using lframe_valid[OF fr sv] rep_valid[OF rep] by simp
  have root: "⋀i. i < unat (vcap s w) ⟹ root_ptr_valid (heap_typing t) (vdata s w +⇩p int i)"
  proof -
    fix i assume i: "i < unat (vcap s w)"
    have "∀a ∈ ptr_span (vdata s w +⇩p int i). heap_typing t a = heap_typing s a"
      using cells[OF i] lframe_typing_out[OF fr] by blast
    then show "root_ptr_valid (heap_typing t) (vdata s w +⇩p int i)"
      using root_ptr_valid_frame rep_cells[OF rep] i by blast
  qed
  have vals: "⋀i. i < length ys ⟹ cval t (cc (vdata s w +⇩p int i)) = ys ! i"
  proof -
    fix i assume i: "i < length ys"
    then have "i < unat (vcap s w)" using rep_cap[OF rep] by simp
    then have "ptr_span (cc (vdata s w +⇩p int i)) ∩ A = {}" using cells by (simp add: span_cc)
    then show "cval t (cc (vdata s w +⇩p int i)) = ys ! i"
      using cval_frame[OF fr] rep_cell_val[OF rep i] by simp
  qed
  have gh: "vdata s w ≠ NULL ⟹ ghost'state_'' t (ptr_val (vdata s w)) = ghost'state_'' s (ptr_val (vdata s w))"
  proof -
    assume "vdata s w ≠ NULL"
    then have "ptr_val (vdata s w) ∉ A" using rep_data_in_blk[OF rep] dis by (auto simp: fp_def)
    then show ?thesis using fr by (simp add: lframe_def)
  qed
  have eqs: "vdata t w = vdata s w" "vsize t w = vsize s w" "vcap t w = vcap s w" using vw by auto
  have B: "if vdata t w = NULL then vcap t w = 0
           else 0 < unat (vcap t w) ∧
                ghost'state_'' t (ptr_val (vdata t w)) = Some (unat (vcap t w) * size_of TYPE('e)) ∧
                (∀i < unat (vcap t w). root_ptr_valid (heap_typing t) (vdata t w +⇩p int i))"
  proof (cases "vdata s w = NULL")
    case True then show ?thesis using rep unfolding eqs by (simp add: rep_def)
  next
    case False then show ?thesis using rep root gh unfolding eqs by (simp add: rep_def)
  qed
  have "rep t w ys"
    unfolding rep_def
    using valid B rep_len[OF rep] rep_cap[OF rep] rep_bound[OF rep] vals rep_disj[OF rep]
    unfolding eqs blk by blast
  then show ?thesis using blk eqs by (simp add: fp_def)
qed

lemma rep_update:
  assumes rep: "rep s v xs"
  assumes ty: "heap_typing t = heap_typing s" and gh: "ghost'state_'' t = ghost'state_'' s"
  assumes d: "vdata t v = vdata s v" and c: "vcap t v = vcap s v"
  assumes len: "unat (vsize t v) = length ys" "length ys ≤ unat (vcap s v)"
  assumes vals: "∀i < length ys. cval t (cc (vdata s v +⇩p int i)) = ys ! i"
  shows "rep t v ys ∧ blk t v = blk s v ∧ fp t v = fp s v"
proof -
  have blk: "blk t v = blk s v" by (simp add: blk_def d c)
  have "rep t v ys"
    using rep ty gh d c len vals unfolding rep_def blk by (simp split: if_splits)
  then show ?thesis using blk by (simp add: fp_def)
qed

lemma rep_empty:
  "IS_VALID('v) s v ⟹ vdata s v = NULL ⟹ vsize s v = 0 ⟹ vcap s v = 0 ⟹ rep s v [] ∧ blk s v = {}"
  by (simp add: rep_def blk_def)

text ‹Any operation whose effect is ‹lframe (F ∪ B)› with ‹B› fresh relative to
  ‹F› preserves every vector whose footprint is disjoint from ‹F›, and the
  newly acquired block ‹B› stays disjoint from it.›
lemma rep_frame_fresh:
  assumes rep: "rep s w ys" and fr: "lframe (F ∪ B) s t" and fresh: "fresh_in s F B"
  assumes dis: "F ∩ fp s w = {}"
  shows "rep t w ys ∧ fp t w = fp s w ∧ B ∩ fp t w = {}"
proof -
  have A: "(F ∪ B) ∩ fp s w = {}"
    using dis fresh rep_typed[OF rep] by (auto simp: fresh_in_def)
  show ?thesis using rep_frame[OF rep fr A] A by auto
qed

subsection ‹Allocator wrappers seen from the lifted world›

text ‹What a caller may assume after ‹q = ms_realloc_T(p, n)›.  Derived from the
  trusted contract.›
definition realloc_post :: "'e ptr ⇒ nat ⇒ lifted_globals ⇒ 'e ptr ⇒ lifted_globals ⇒ bool" where
  "realloc_post p n s q t ≡
   (q = NULL ∧ t = s) ∨
   (q ≠ NULL ∧
     (let tbl = ghost'state_'' s; osz = old_size tbl p;
          OB = {ptr_val p ..+ osz}; NB = {ptr_val q ..+ n * size_of TYPE('e)} in
     lframe (OB ∪ NB ∪ (if p = NULL then {} else {ptr_val p}) ∪ {ptr_val q}) s t ∧
     ghost'state_'' t = (if p = NULL then tbl else tbl(ptr_val p := None))(ptr_val q ↦ n * size_of TYPE('e)) ∧
     (∀x ∈ NB. x ∈ OB ∨ ¬ fst (heap_typing s x)) ∧
     (∀b bsz. b ≠ ptr_val p ⟶ tbl b = Some bsz ⟶ NB ∩ {b ..+ bsz} = {}) ∧
     (∀x ∈ OB - NB. ¬ fst (heap_typing t x)) ∧
     (∀i < n. root_ptr_valid (heap_typing t) (q +⇩p int i)) ∧ n * size_of TYPE('e) ≤ addr_card ∧
     (∀i < n. (i + 1) * size_of TYPE('e) ≤ osz ⟶ IS_VALID('c) s (cc (p +⇩p int i)) ⟶
         cval t (cc (q +⇩p int i)) = cval s (cc (p +⇩p int i)))))"

lemma realloc_rel_post:
  assumes rel: "(v, h', tbl') ∈ realloc_rel p n (t_hrs_' g, ghost'state_' g)"
  assumes oc: "old_cells (hrs_htd (t_hrs_' g)) p (old_size (ghost'state_' g) p)"
  shows "realloc_post p n (lift_global_heap g) v (lift_global_heap (g⦇t_hrs_' := h', ghost'state_' := tbl'⦈))"
proof -
  let ?h = "t_hrs_' g" let ?d = "hrs_htd ?h" let ?m = "hrs_mem ?h" let ?tbl = "ghost'state_' g"
  let ?g' = "g⦇t_hrs_' := h', ghost'state_' := tbl'⦈"
  let ?z = "size_of TYPE('e)"
  from rel consider
      (fail) "v = NULL" "hrs_htd h' = ?d" "tbl' = ?tbl" "mem_agree ?d ?m (hrs_mem h')"
    | (ok) "v ≠ NULL"
        "fresh_block TYPE('e) (if p = NULL then ?tbl else ?tbl(ptr_val p := None))
             (release {ptr_val p ..+ old_size ?tbl p} ?d) (ptr_val v) (n * ?z)"
        "hrs_htd h' = alloc_typing v n (release {ptr_val p ..+ old_size ?tbl p} ?d)"
        "tbl' = (if p = NULL then ?tbl else ?tbl(ptr_val p := None))(ptr_val v ↦ n * ?z)"
        "mem_agree (release {ptr_val p ..+ old_size ?tbl p} ?d) ?m (hrs_mem h')"
        "∀j < min (old_size ?tbl p) (n * ?z). hrs_mem h' (ptr_val v + of_nat j) = ?m (ptr_val p + of_nat j)"
    by (auto simp: realloc_rel_def Let_def)
  then show ?thesis
  proof cases
    case fail
    have "lframe {} (lift_global_heap g) (lift_global_heap ?g')"
      by (rule lift_global_heap_lframe) (use fail in ‹auto simp: mem_agree_def›)
    then show ?thesis using fail by (simp add: realloc_post_def lframe_empty)
  next
    case ok
    let ?osz = "old_size ?tbl p"
    let ?OB = "{ptr_val p ..+ ?osz}" let ?NB = "{ptr_val v ..+ n * ?z}"
    let ?dr = "release ?OB ?d"
    let ?tblr = "if p = NULL then ?tbl else ?tbl(ptr_val p := None)"
    have fresh: "0 ∉ {ptr_val v ..+ max (n * ?z) 1}" "align_of TYPE('e) dvd unat (ptr_val v)"
      "unat (ptr_val v) + n * ?z ≤ addr_card"
      "∀x ∈ ?NB. ¬ fst (?dr x)"
      "∀b bsz. ?tblr b = Some bsz ⟶ ?NB ∩ {b ..+ bsz} = {}"
      using ok(2) by (auto simp: fresh_block_def)
    have nz: "0 ∉ ?NB"
    proof
      assume "0 ∈ ?NB"
      then obtain k where "k < n * ?z" "0 = ptr_val v + of_nat k" by (auto simp: intvl_def)
      then have "0 ∈ {ptr_val v ..+ max (n * ?z) 1}" by (auto simp: intvl_def intro!: exI[of _ k])
      with fresh(1) show False by simp
    qed
    have d0_out: "⋀x. x ∉ ?OB ⟹ ?dr x = ?d x" by (simp add: release_def)
    have d0_in: "⋀x. x ∈ ?OB ⟹ ?dr x = (False, Map.empty)" by (simp add: release_def)
    have htd_out: "⋀x. x ∉ ?NB ⟹ hrs_htd h' x = ?dr x"
      using ok(3) alloc_typing_other[where q=v and n=n] by simp
    have valid_new: "∀i < n. root_ptr_valid (hrs_htd h') (v +⇩p int i)"
    proof (intro allI impI)
      fix i assume "i < n"
      have "root_ptr_valid (alloc_typing v n ?dr) (v +⇩p int i)"
        by (rule alloc_typing_root_ptr_valid) (use nz fresh(2) ‹i < n› in ‹simp_all add: ptr_aligned_def›)
      then show "root_ptr_valid (hrs_htd h') (v +⇩p int i)" by (simp add: ok(3))
    qed
    have tf: "typing_frame (?OB ∪ ?NB) ?d (hrs_htd h')"
      unfolding typing_frame_def
    proof (intro conjI allI impI)
      fix x assume "x ∉ ?OB ∪ ?NB" then show "hrs_htd h' x = ?d x" using htd_out d0_out by simp
    next
      fix r a
      assume vr: "valid_root_footprint ?d a r ∨ valid_root_footprint (hrs_htd h') a r"
         and c: "∃x ∈ {a ..+ size_td r}. hrs_htd h' x ≠ ?d x"
      then obtain x where x: "x ∈ {a ..+ size_td r}" "hrs_htd h' x ≠ ?d x" by blast
      have xin: "x ∈ ?OB ∪ ?NB"
      proof (rule ccontr)
        assume "x ∉ ?OB ∪ ?NB"
        then have "hrs_htd h' x = ?d x" using htd_out d0_out by simp
        with x(2) show False by simp
      qed
      from vr show "{a ..+ size_td r} ⊆ ?OB ∪ ?NB"
      proof
        assume v1: "valid_root_footprint ?d a r"
        have ty: "fst (?d x)" by (rule valid_root_footprint_typed[OF v1 x(1)])
        have xo: "x ∈ ?OB"
        proof (rule ccontr)
          assume "x ∉ ?OB"
          then have "x ∈ ?NB" using xin by blast
          then show False using fresh(4) d0_out[OF ‹x ∉ ?OB›] ty by auto
        qed
        then have pn: "p ≠ NULL" by (auto simp: intvl_def)
        from oc pn obtain k where k: "?osz = k * ?z" "∀i<k. root_ptr_valid ?d (p +⇩p int i)"
          by (auto simp: old_cells_def)
        have "{a ..+ size_td r} ⊆ ?OB"
          using root_in_cells[OF v1 x(1) _ k(2)] xo k(1) by simp
        then show ?thesis by blast
      next
        assume v2: "valid_root_footprint (hrs_htd h') a r"
        have ty: "fst (hrs_htd h' x)" by (rule valid_root_footprint_typed[OF v2 x(1)])
        have xn: "x ∈ ?NB"
        proof (rule ccontr)
          assume "x ∉ ?NB"
          then have "x ∈ ?OB" using xin by blast
          then show False using htd_out[OF ‹x ∉ ?NB›] d0_in ty by simp
        qed
        have "{a ..+ size_td r} ⊆ ?NB" by (rule root_in_cells[OF v2 x(1) xn valid_new])
        then show ?thesis by blast
      qed
    qed
    have frame: "lframe (?OB ∪ ?NB ∪ (if p = NULL then {} else {ptr_val p}) ∪ {ptr_val v}) (lift_global_heap g) (lift_global_heap ?g')"
    proof (rule lift_global_heap_lframe)
      show "typing_frame (?OB ∪ ?NB ∪ (if p = NULL then {} else {ptr_val p}) ∪ {ptr_val v})
              (hrs_htd (t_hrs_' g)) (hrs_htd (t_hrs_' ?g'))"
      proof -
        have "typing_frame (?OB ∪ ?NB ∪ (if p = NULL then {} else {ptr_val p}) ∪ {ptr_val v}) ?d (hrs_htd h')"
          by (rule typing_frame_mono[OF tf]) blast
        then show ?thesis by simp
      qed
    next
      fix a assume "a ∉ ?OB ∪ ?NB ∪ (if p = NULL then {} else {ptr_val p}) ∪ {ptr_val v}"
      then have a: "a ∉ ?OB" "a ∉ ?NB" "p ≠ NULL ⟹ a ≠ ptr_val p" "a ≠ ptr_val v"
        by (auto split: if_splits)
      show "fst (hrs_htd (t_hrs_' g) a) ⟹ hrs_mem (t_hrs_' ?g') a = hrs_mem (t_hrs_' g) a"
        using ok(5) a d0_out by (simp add: mem_agree_def)
      show "ghost'state_' ?g' a = ghost'state_' g a"
        using ok(4) a by (simp add: fun_upd_apply)
    qed simp
    have content: "∀i < n. (i + 1) * ?z ≤ ?osz ⟶ IS_VALID('c) (lift_global_heap g) (cc (p +⇩p int i)) ⟶
         cval (lift_global_heap ?g') (cc (v +⇩p int i)) = cval (lift_global_heap g) (cc (p +⇩p int i))"
    proof (intro allI impI)
      fix i assume i: "i < n" "(i + 1) * ?z ≤ ?osz"
        and vp: "IS_VALID('c) (lift_global_heap g) (cc (p +⇩p int i))"
      have vq: "IS_VALID('c) (lift_global_heap ?g') (cc (v +⇩p int i))"
        using valid_new i(1) root_valid_cc by (simp add: lift_global_heap_def)
      have "h_val (hrs_mem h') (cc (v +⇩p int i)) = h_val ?m (cc (p +⇩p int i))"
      proof (rule h_val_bytes_eq)
        fix k assume "k < size_of TYPE('c)"
        then have k: "k < ?z" by (simp add: c_size)
        have "i * ?z + k < (i + 1) * ?z" using k by simp
        moreover have "(i + 1) * ?z ≤ n * ?z" using i(1) by (intro mult_le_mono1) simp
        ultimately have "i * ?z + k < min ?osz (n * ?z)" using i(2) by simp
        then have "hrs_mem h' (ptr_val v + of_nat (i * ?z + k)) = ?m (ptr_val p + of_nat (i * ?z + k))"
          using ok(6) by blast
        then show "hrs_mem h' (ptr_val (cc (v +⇩p int i)) + of_nat k) = ?m (ptr_val (cc (p +⇩p int i)) + of_nat k)"
          by (simp add: cc_val ptr_val_add_nat add.assoc del: of_nat_mult)
      qed
      then show "cval (lift_global_heap ?g') (cc (v +⇩p int i)) = cval (lift_global_heap g) (cc (p +⇩p int i))"
        using cval_lift[OF vq] cval_lift[OF vp] by simp
    qed
    have nb_typed: "∀x ∈ ?NB. x ∈ ?OB ∨ ¬ fst (?d x)"
      using fresh(4) d0_out by force
    have tbl_disj: "∀b bsz. b ≠ ptr_val p ⟶ ?tbl b = Some bsz ⟶ ?NB ∩ {b ..+ bsz} = {}"
    proof (intro allI impI)
      fix b bsz assume "b ≠ ptr_val p" "?tbl b = Some bsz"
      then have "?tblr b = Some bsz" by (auto simp: fun_upd_apply)
      then show "?NB ∩ {b ..+ bsz} = {}" by (rule fresh(5)[rule_format])
    qed
    have ob_free: "∀x ∈ ?OB - ?NB. ¬ fst (hrs_htd h' x)"
      using htd_out d0_in by simp
    show ?thesis
      unfolding realloc_post_def Let_def
      using ok(1,4) frame valid_new content nb_typed tbl_disj ob_free fresh(3)
      by (simp add: lift_global_heap_def)
  qed
qed

text ‹What a caller may assume after ‹ms_free_T(p)›.›
definition free_post :: "'e ptr ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "free_post p s t ≡
     let tbl = ghost'state_'' s; OB = {ptr_val p ..+ old_size tbl p} in
     lframe (OB ∪ (if p = NULL then {} else {ptr_val p})) s t ∧
     ghost'state_'' t = (if p = NULL then tbl else tbl(ptr_val p := None)) ∧
     (∀x ∈ OB. ¬ fst (heap_typing t x))"

lemma free_rel_post:
  assumes rel: "(v, h', tbl') ∈ free_rel p (t_hrs_' g, ghost'state_' g)"
  assumes oc: "old_cells (hrs_htd (t_hrs_' g)) p (old_size (ghost'state_' g) p)"
  shows "free_post p (lift_global_heap g) (lift_global_heap (g⦇t_hrs_' := h', ghost'state_' := tbl'⦈))"
proof -
  let ?h = "t_hrs_' g" let ?d = "hrs_htd ?h" let ?tbl = "ghost'state_' g"
  let ?OB = "{ptr_val p ..+ old_size ?tbl p}"
  let ?g' = "g⦇t_hrs_' := h', ghost'state_' := tbl'⦈"
  from rel have r: "hrs_htd h' = release ?OB ?d" "tbl' = (if p = NULL then ?tbl else ?tbl(ptr_val p := None))"
    "mem_agree (release ?OB ?d) (hrs_mem ?h) (hrs_mem h')"
    by (auto simp: free_rel_def Let_def)
  have tf: "typing_frame ?OB ?d (hrs_htd h')"
    unfolding typing_frame_def
  proof (intro conjI allI impI)
    fix x assume "x ∉ ?OB" then show "hrs_htd h' x = ?d x" using r(1) by (simp add: release_def)
  next
    fix r a
    assume vr: "valid_root_footprint ?d a r ∨ valid_root_footprint (hrs_htd h') a r"
       and c: "∃x ∈ {a ..+ size_td r}. hrs_htd h' x ≠ ?d x"
    then obtain x where x: "x ∈ {a ..+ size_td r}" "hrs_htd h' x ≠ ?d x" by blast
    have xo: "x ∈ ?OB" using x(2) r(1) by (auto simp: release_def override_on_def split: if_splits)
    from vr show "{a ..+ size_td r} ⊆ ?OB"
    proof
      assume v1: "valid_root_footprint ?d a r"
      have pn: "p ≠ NULL" using xo by (auto simp: intvl_def)
      from oc pn obtain k where k: "old_size ?tbl p = k * size_of TYPE('e)"
          "∀i<k. root_ptr_valid ?d (p +⇩p int i)"
        by (auto simp: old_cells_def)
      show ?thesis using root_in_cells[OF v1 x(1) _ k(2)] xo k(1) by simp
    next
      assume v2: "valid_root_footprint (hrs_htd h') a r"
      have "fst (hrs_htd h' x)" by (rule valid_root_footprint_typed[OF v2 x(1)])
      then show ?thesis using xo r(1) by (simp add: release_def)
    qed
  qed
  have frame: "lframe (?OB ∪ (if p = NULL then {} else {ptr_val p})) (lift_global_heap g) (lift_global_heap ?g')"
  proof (rule lift_global_heap_lframe)
    show "typing_frame (?OB ∪ (if p = NULL then {} else {ptr_val p})) (hrs_htd (t_hrs_' g)) (hrs_htd (t_hrs_' ?g'))"
    proof -
      have "typing_frame (?OB ∪ (if p = NULL then {} else {ptr_val p})) ?d (hrs_htd h')"
        by (rule typing_frame_mono[OF tf]) blast
      then show ?thesis by simp
    qed
  next
    fix a assume "a ∉ ?OB ∪ (if p = NULL then {} else {ptr_val p})"
    then have a: "a ∉ ?OB" "p ≠ NULL ⟹ a ≠ ptr_val p" by (auto split: if_splits)
    show "fst (hrs_htd (t_hrs_' g) a) ⟹ hrs_mem (t_hrs_' ?g') a = hrs_mem (t_hrs_' g) a"
      using r(3) a by (simp add: mem_agree_def release_def)
    show "ghost'state_' ?g' a = ghost'state_' g a"
      using r(2) a by (simp add: fun_upd_apply)
  qed simp
  show ?thesis
    unfolding free_post_def Let_def
    using frame r by (simp add: lift_global_heap_def release_def)
qed

end


lemma heap_typing_lift_global_heap[simp]: "heap_typing (lift_global_heap g) = hrs_htd (t_hrs_' g)"
  by (simp add: lift_global_heap_def)

lemma ghost_lift_global_heap[simp]: "ghost'state_'' (lift_global_heap g) = ghost'state_' g"
  by (simp add: lift_global_heap_def)

context vec_inst
begin

text ‹The abstracted allocator wrappers all have this shape (at their element
  type); \<open>no_heap_abs\<close> callers see them through \<open>exec_concrete\<close>.›
lemma realloc_lifted:
  assumes pre: "realloc_pre (ghost'state_'' s) p"
  assumes oc: "old_cells (heap_typing s) p (old_size (ghost'state_'' s) p)"
  assumes post: "⋀q t. realloc_post p (unat n) s q t ⟹ Q (Result q) t"
  shows "exec_concrete lift_global_heap
     (do { guard (λs. realloc_pre (ghost'state_' s) p);
           assume_result_and_state
            (λsa. {(ra, ta). ∃a b tbl'.
                     (ra, (a, b), tbl') ∈ realloc_rel p (unat n) (t_hrs_' sa, ghost'state_' sa) ∧
                     ta = sa⦇t_hrs_' := (a, b), ghost'state_' := tbl'⦈}) }) ∙ s ⦃Q⦄"
  apply (rule runs_to_exec_concrete)
  apply runs_to_vcg
  subgoal for g using pre by simp
  subgoal for g v a b tbl' using post realloc_rel_post[of v "(a, b)" tbl' p "unat n" g] oc by simp
  done

lemma free_lifted:
  assumes pre: "free_pre (ghost'state_'' s) p"
  assumes oc: "old_cells (heap_typing s) p (old_size (ghost'state_'' s) p)"
  assumes post: "⋀t. free_post p s t ⟹ Q (Result ()) t"
  shows "exec_concrete lift_global_heap
     (do { guard (λs. free_pre (ghost'state_' s) p);
           assume_result_and_state
            (λsa. {(ra, ta). ∃a b tbl'.
                     ((), (a, b), tbl') ∈ free_rel p (t_hrs_' sa, ghost'state_' sa) ∧
                     ta = sa⦇t_hrs_' := (a, b), ghost'state_' := tbl'⦈}) }) ∙ s ⦃Q⦄"
  apply (rule runs_to_exec_concrete)
  apply runs_to_vcg
  subgoal for g using pre by simp
  subgoal for g a b tbl' using post free_rel_post[of "()" "(a, b)" tbl' p g] oc by simp
  done

text ‹The heart of ‹reserve›: after a successful reallocation of the vector's
  block to ‹c ≥ length xs› cells and storing the new pointer and capacity, the
  vector represents the same list.›
lemma realloc_step:
  assumes rep: "rep s v xs"
  assumes post: "realloc_post (vdata s v) (unat c) s q t" and q: "q ≠ NULL"
  assumes c: "length xs ≤ unat c" "0 < unat c"
  assumes u: "lframe (ptr_span v) t t'" "heap_typing t' = heap_typing t" "ghost'state_'' t' = ghost'state_'' t"
             "vdata t' v = q" "vcap t' v = c" "vsize t' v = vsize t v"
  shows "IS_VALID('v) t v ∧ rep t' v xs ∧ blk t' v = {ptr_val q ..+ unat c * size_of TYPE('e)} ∧
         lframe (fp s v ∪ {ptr_val q ..+ unat c * size_of TYPE('e)}) s t' ∧
         fresh_in s (fp s v) {ptr_val q ..+ unat c * size_of TYPE('e)}"
proof -
  let ?p = "vdata s v" let ?n = "unat c" let ?z = "size_of TYPE('e)"
  let ?OB = "blk s v" let ?NB = "{ptr_val q ..+ ?n * ?z}"
  have osz: "old_size (ghost'state_'' s) ?p = unat (vcap s v) * ?z" by (rule rep_old_size[OF rep])
  have ob: "{ptr_val ?p ..+ unat (vcap s v) * ?z} = ?OB" by (simp add: blk_def)
  have P: "lframe (?OB ∪ ?NB ∪ (if ?p = NULL then {} else {ptr_val ?p}) ∪ {ptr_val q}) s t"
          "ghost'state_'' t = (if ?p = NULL then ghost'state_'' s else (ghost'state_'' s)(ptr_val ?p := None))(ptr_val q ↦ ?n * ?z)"
          "∀x ∈ ?NB. x ∈ ?OB ∨ ¬ fst (heap_typing s x)"
          "∀i < ?n. root_ptr_valid (heap_typing t) (q +⇩p int i)"
          "?n * ?z ≤ addr_card"
          "∀i < ?n. (i + 1) * ?z ≤ unat (vcap s v) * ?z ⟶ IS_VALID('c) s (cc (?p +⇩p int i)) ⟶
              cval t (cc (q +⇩p int i)) = cval s (cc (?p +⇩p int i))"
    using post q unfolding realloc_post_def Let_def osz ob by blast+
  have q_in: "ptr_val q ∈ ?NB" using c(2) by (auto simp: intvl_def intro!: exI[of _ 0])
  have p_in: "?p ≠ NULL ⟹ ptr_val ?p ∈ ?OB" by (rule rep_data_in_blk[OF rep])
  have fr: "lframe (?OB ∪ ?NB) s t"
    using P(1) by (rule lframe_mono) (use q_in p_in in auto)
  have sv_ob: "ptr_span v ∩ ?OB = {}" by (rule rep_disj[OF rep])
  have sv_nb: "ptr_span v ∩ ?NB = {}"
  proof -
    { fix x assume x: "x ∈ ptr_span v" "x ∈ ?NB"
      have "fst (heap_typing s x)" using rep_typed[OF rep] x by (auto simp: fp_def)
      then have False using P(3) x sv_ob by blast }
    then show ?thesis by blast
  qed
  have sv: "ptr_span v ∩ (?OB ∪ ?NB) = {}" using sv_ob sv_nb by blast
  note vw = view_frame[OF fr sv]
  have valid: "IS_VALID('v) t v" using lframe_valid[OF fr sv] rep_valid[OF rep] by simp
  have len: "length xs = unat (vsize s v)" "length xs ≤ unat (vcap s v)"
    using rep_len[OF rep] rep_cap[OF rep] by auto
  have vals: "∀i < length xs. cval t (cc (q +⇩p int i)) = xs ! i"
  proof (intro allI impI)
    fix i assume i: "i < length xs"
    have "(i + 1) * ?z ≤ unat (vcap s v) * ?z" using i len(2) by (intro mult_le_mono1) simp
    moreover have "IS_VALID('c) s (cc (?p +⇩p int i))" using rep_cell_valid[OF rep] i len(2) by simp
    ultimately show "cval t (cc (q +⇩p int i)) = xs ! i"
      using P(6) i c(1) rep_cell_val[OF rep i] by auto
  qed
  have cells_nb: "⋀i. i < ?n ⟹ ptr_span (cc (q +⇩p int i)) ∩ ptr_span v = {}"
    using cell_span_sub[of _ ?n q] sv_nb by (fastforce simp: span_cc)
  have vals': "∀i < length xs. cval t' (cc (q +⇩p int i)) = xs ! i"
    using vals cval_frame[OF u(1)] cells_nb c(1) by (auto simp: Int_commute)
  have rep': "rep t' v xs"
    unfolding rep_def blk_def
    using valid u(2-6) P(2,4,5) c q len vals' sv_nb vw by (simp add: fun_upd_apply)
  have blk': "blk t' v = ?NB" by (simp add: blk_def u(4,5))
  have frame: "lframe (fp s v ∪ ?NB) s t'"
    by (rule lframe_mono[OF lframe_trans[OF fr u(1)]]) (auto simp: fp_def)
  have fresh: "fresh_in s (fp s v) ?NB"
    using P(3) by (auto simp: fresh_in_def fp_def)
  show ?thesis using valid rep' blk' frame fresh by simp
qed

lemma free_step:
  assumes rep: "rep s v xs" and fp: "free_post (vdata s v) s t"
  shows "lframe (blk s v) s t ∧ vdata t v = vdata s v ∧ vsize t v = vsize s v ∧ vcap t v = vcap s v ∧
         IS_VALID('v) t v ∧ (∀x∈blk s v. ¬ fst (heap_typing t x)) ∧
         ghost'state_'' t = (if vdata s v = NULL then ghost'state_'' s
                             else (ghost'state_'' s)(ptr_val (vdata s v) := None))"
proof -
  have ob: "{ptr_val (vdata s v) ..+ old_size (ghost'state_'' s) (vdata s v)} = blk s v"
    using rep_old_size[OF rep] by (simp add: blk_def)
  have fr: "lframe (blk s v) s t"
    using fp rep_data_in_blk[OF rep]
    unfolding free_post_def Let_def ob
    by (auto elim!: lframe_mono split: if_splits)
  have sv: "ptr_span v ∩ blk s v = {}" by (rule rep_disj[OF rep])
  note vw = view_frame[OF fr sv]
  have "IS_VALID('v) t v"
    using lframe_valid[OF fr sv] rep_valid[OF rep] by simp
  then show ?thesis
    using fr fp vw unfolding free_post_def Let_def ob by simp
qed

end


context vec_inst
begin

lemma cell_cc_neq:
  assumes "rep s v xs" "j < unat (vcap s v)" "k < unat (vcap s v)" "j ≠ k"
  shows "cc (vdata s v +⇩p int j) ≠ cc (vdata s v +⇩p int k)"
proof
  assume "cc (vdata s v +⇩p int j) = cc (vdata s v +⇩p int k)"
  then have "ptr_val (vdata s v +⇩p int j) = ptr_val (vdata s v +⇩p int k)"
    by (metis cc_val)
  then show False using cell_val_inj[of j "unat (vcap s v)" k "vdata s v"] assms rep_bound by blast
qed

lemma cell_cc_disj:
  assumes "rep s v xs" "j < unat (vcap s v)" "ptr_span (q::'c ptr) ∩ fp s v = {}"
  shows "q ≠ cc (vdata s v +⇩p int j)"
proof -
  have "ptr_span (cc (vdata s v +⇩p int j)) ⊆ fp s v"
    using rep_cell_span[OF assms(2)] by (auto simp: span_cc fp_def)
  then show ?thesis using assms(3) ptr_span_self[of q] by blast
qed

text ‹Writing one cell of the vector's own block.›
lemma rep_set_cell:
  assumes rep: "rep s v xs" and k: "k < length xs"
  assumes ty: "heap_typing t = heap_typing s" "ghost'state_'' t = ghost'state_'' s"
  assumes vw: "vdata t v = vdata s v" "vsize t v = vsize s v" "vcap t v = vcap s v"
  assumes cell: "cval t (cc (vdata s v +⇩p int k)) = y"
  assumes other: "⋀j. j < length xs ⟹ j ≠ k ⟹ cval t (cc (vdata s v +⇩p int j)) = cval s (cc (vdata s v +⇩p int j))"
  shows "rep t v (xs[k := y]) ∧ blk t v = blk s v ∧ fp t v = fp s v"
proof -
  have "∀i < length (xs[k := y]). cval t (cc (vdata s v +⇩p int i)) = xs[k := y] ! i"
  proof (intro allI impI)
    fix i assume "i < length (xs[k := y])"
    then show "cval t (cc (vdata s v +⇩p int i)) = xs[k := y] ! i"
      using cell other rep_cell_val[OF rep] k by (cases "i = k") auto
  qed
  then show ?thesis
    by (intro rep_update[OF rep ty vw(1,3)]) (use rep_len[OF rep] rep_cap[OF rep] vw(2) in auto)
qed

text ‹Changing the struct (size) and possibly cells beyond the new size.›
lemma rep_truncate:
  assumes rep: "rep s v xs"
  assumes ty: "heap_typing t = heap_typing s" "ghost'state_'' t = ghost'state_'' s"
  assumes vw: "vdata t v = vdata s v" "vcap t v = vcap s v" "unat (vsize t v) = k" "k ≤ length xs"
  assumes cells: "⋀j. j < k ⟹ cval t (cc (vdata s v +⇩p int j)) = cval s (cc (vdata s v +⇩p int j))"
  shows "rep t v (take k xs) ∧ blk t v = blk s v ∧ fp t v = fp s v"
  by (rule rep_update[OF rep ty vw(1,2)])
     (use rep_cap[OF rep] vw(3,4) cells rep_cell_val[OF rep] in ‹auto›)

text ‹Appending one cell.›
lemma rep_append:
  assumes rep: "rep s v xs" and lt: "length xs < unat (vcap s v)"
  assumes ty: "heap_typing t = heap_typing s" "ghost'state_'' t = ghost'state_'' s"
  assumes vw: "vdata t v = vdata s v" "vcap t v = vcap s v" "unat (vsize t v) = Suc (length xs)"
  assumes cell: "cval t (cc (vdata s v +⇩p int (length xs))) = y"
  assumes cells: "⋀j. j < length xs ⟹ cval t (cc (vdata s v +⇩p int j)) = cval s (cc (vdata s v +⇩p int j))"
  shows "rep t v (xs @ [y]) ∧ blk t v = blk s v ∧ fp t v = fp s v"
  by (rule rep_update[OF rep ty vw(1,2)])
     (use lt vw(3) cell cells rep_cell_val[OF rep] in ‹auto simp: nth_append less_Suc_eq›)

end

subsection ‹Reserve arithmetic›

lemma and_not_one_unat: "unat ((y::64 word) AND 0xFFFFFFFFFFFFFFFE) = unat y - unat y mod 2"
proof -
  have e: "(0xFFFFFFFFFFFFFFFE :: 64 word) = NOT (mask 1)" by (simp add: mask_def)
  have a: "y AND 0xFFFFFFFFFFFFFFFE = (y >> 1) << 1" unfolding e by (rule and_not_mask)
  have b: "unat (y >> 1) = unat y div 2" by (simp add: shiftr_div_2n')
  have c: "unat y div 2 * 2 < 2 ^ 64" using unat_lt2p[of y] by simp
  have "unat ((y >> 1) << 1) = unat y div 2 * 2"
    using b c by (simp add: shiftl_t2n unat_mult_lem[THEN iffD1] mult.commute)
  then show ?thesis using a by (simp add: minus_mod_eq_div_mult)
qed

lemma even_round_up_ge:
  fixes x :: "64 word"
  assumes "unat x < 2 ^ 63"
  shows "unat x ≤ unat ((x + 1) AND 0xFFFFFFFFFFFFFFFE)"
proof -
  have "unat (x + 1) = unat x + 1" using assms by (simp add: unatSuc2 unat_add_lem')
  then show ?thesis by (simp add: and_not_one_unat)
qed

lemma if_less_max: "(if (a::'a::linorder) < b then b else a) = max a b"
  by (auto simp add: max_def)

lemma reserve_arith:
  fixes mc cap add :: "64 word"
  assumes "¬ mc ≤ cap" "¬ 0x7FFFFFFE < mc" "¬ 0x7FFFFFFE < cap"
     "(mc - cap + 1 AND 0xFFFFFFFFFFFFFFFE) ≤ add" "¬ 0x7FFFFFFE - cap < add"
  shows "unat (cap + add) = unat cap + unat add" "unat mc ≤ unat (cap + add)" "unat cap < unat mc"
proof -
  have cm: "unat cap < unat mc" using assms(1) by (simp add: word_le_nat_alt)
  have mL: "unat mc ≤ 0x7FFFFFFE" using assms(2) by (simp add: word_less_nat_alt)
  have cL: "unat cap ≤ 0x7FFFFFFE" using assms(3) by (simp add: word_less_nat_alt)
  have "cap ≤ mc" using assms(1) by simp
  then have d: "unat (mc - cap) = unat mc - unat cap" by (rule unat_sub)
  have "unat (mc - cap) ≤ unat (mc - cap + 1 AND 0xFFFFFFFFFFFFFFFE)"
    by (rule even_round_up_ge) (use d mL in simp)
  also have "… ≤ unat add" using assms(4) by (simp add: word_le_nat_alt)
  finally have na: "unat mc - unat cap ≤ unat add" using d by simp
  have "unat (0x7FFFFFFE - cap) = 0x7FFFFFFE - unat cap" using cL by (simp add: unat_sub word_le_nat_alt)
  then have aL: "unat add ≤ 0x7FFFFFFE - unat cap" using assms(5) by (simp add: word_less_nat_alt)
  show s: "unat (cap + add) = unat cap + unat add"
    using aL cL by (intro unat_add_lem[THEN iffD1]) simp
  show "unat mc ≤ unat (cap + add)" using s na cm by simp
  show "unat cap < unat mc" by (rule cm)
qed

lemma unat_plus1_small: "unat (x::64 word) < 2147483646 ⟹ unat (x + 1) = Suc (unat x)"
  by (subst unat_add_lem[THEN iffD1]) simp_all

context vec_inst
begin

lemma reserve_success:
  assumes rep: "rep s v xs"
  assumes a: "¬ mc ≤ vcap s v" "¬ 0x7FFFFFFE < mc" "¬ 0x7FFFFFFE < vcap s v"
             "¬ 0x7FFFFFFE - vcap s v < max geo (mc - vcap s v + 1 AND 0xFFFFFFFFFFFFFFFE)"
  assumes q: "q ≠ NULL"
  assumes post: "realloc_post (vdata s v) (unat (vcap s v + max geo (mc - vcap s v + 1 AND 0xFFFFFFFFFFFFFFFE))) s q t"
  assumes u: "lframe (ptr_span v) t t'" "heap_typing t' = heap_typing t" "ghost'state_'' t' = ghost'state_'' t"
             "vdata t' v = q" "vcap t' v = vcap s v + max geo (mc - vcap s v + 1 AND 0xFFFFFFFFFFFFFFFE)"
             "vsize t' v = vsize t v"
  shows "IS_VALID('v) t v ∧ rep t' v xs ∧ unat mc ≤ unat (vcap t' v) ∧
         lframe (fp s v ∪ blk t' v) s t' ∧ fresh_in s (fp s v) (blk t' v) ∧ ¬ unat mc ≤ unat (vcap s v)"
proof -
  let ?c = "vcap s v + max geo (mc - vcap s v + 1 AND 0xFFFFFFFFFFFFFFFE)"
  note ar = reserve_arith[OF a(1-3) max.cobounded2 a(4)]
  have c: "length xs ≤ unat ?c" "0 < unat ?c" "unat mc ≤ unat ?c" "¬ unat mc ≤ unat (vcap s v)"
    using ar rep_cap[OF rep] by auto
  note step = realloc_step[OF rep post q c(1,2) u]
  then show ?thesis using c u(5) by simp
qed

end

section ‹‹MsIntVec››

text ‹Cells are ‹int› objects, read through the ‹32 word› heap (AutoCorres2
  stores signed words as unsigned); the list holds the stored words.›
interpretation int: vec_inst
  "λs v. MsIntVec_C.data_C (heap_MsIntVec_C s v)" "λs v. MsIntVec_C.size_C (heap_MsIntVec_C s v)"
  "λs v. MsIntVec_C.capacity_C (heap_MsIntVec_C s v)" heap_w32 "PTR_COERCE(32 signed word → 32 word)"
  by unfold_locales (auto simp: lframe_def heaps_agree_def intro: heap_w32.read_commutes)

definition realloc_ints_L :: "32 signed word ptr ⇒ 64 word ⇒ (unit, 32 signed word ptr, lifted_globals) spec_monad" where
  "realloc_ints_L p n ≡ exec_concrete lift_global_heap (ms_realloc_ints' p n)"
definition free_ints_L :: "32 signed word ptr ⇒ (unit, unit, lifted_globals) spec_monad" where
  "free_ints_L p ≡ exec_concrete lift_global_heap (ms_free_ints' p)"

lemmas fold_ints_L = realloc_ints_L_def[symmetric] free_ints_L_def[symmetric]

lemma realloc_ints_L_vcg[runs_to_vcg]:
  "realloc_pre (ghost'state_'' s) p ⟹ old_cells (heap_typing s) p (old_size (ghost'state_'' s) p) ⟹
   Q (Result NULL) s ⟹ (⋀q t. q ≠ NULL ⟹ int.realloc_post p (unat n) s q t ⟹ Q (Result q) t) ⟹
   realloc_ints_L p n ∙ s ⦃Q⦄"
  unfolding realloc_ints_L_def ms_realloc_ints'_def
  by (rule int.realloc_lifted) (auto simp: int.realloc_post_def)

lemma free_ints_L_vcg[runs_to_vcg]:
  "free_pre (ghost'state_'' s) p ⟹ old_cells (heap_typing s) p (old_size (ghost'state_'' s) p) ⟹
   (⋀t. int.free_post p s t ⟹ Q (Result ()) t) ⟹ free_ints_L p ∙ s ⦃Q⦄"
  unfolding free_ints_L_def ms_free_ints'_def by (rule int.free_lifted)

abbreviation (input) icell :: "32 signed word ptr ⇒ nat ⇒ 32 word ptr" where
  "icell q i ≡ PTR_COERCE(32 signed word → 32 word) (q +⇩p int i)"

lemma int_cell_valid_w:
  "int.rep s v xs ⟹ unat w < unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s v)) ⟹
   IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s v) +⇩p uint w))"
  using int.rep_cell_valid[of s v xs "unat w"] by simp

lemma int_cell_val_w:
  "int.rep s v xs ⟹ unat w < length xs ⟹
   heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s v) +⇩p uint w)) = xs ! unat w"
  using int.rep_cell_val[of s v xs "unat w"] by simp

lemma ms_vec_init'_spec:
  "IS_VALID(MsIntVec_C) s v ⟹
   ms_vec_init' v ∙ s ⦃λr t. int.rep t v [] ∧ int.blk t v = {} ∧ lframe (ptr_span v) s t⦄"
  unfolding ms_vec_init'_def
  apply runs_to_vcg
    apply (simp add: int.rep_def int.blk_def)
   apply (simp add: int.blk_def)
  apply (rule lframe_heap_MsIntVec_C_upd[where v=v])
   apply (simp add: fun_upd_apply)
  apply simp
  done

lemma ms_vec_get'_spec:
  assumes rep: "int.rep s v xs"
  assumes out: "unat i < length xs ⟹ IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) out) ∧
             ptr_span out ∩ int.fp s v = {}"
  shows "ms_vec_get' v i out ∙ s
   ⦃λr t. if unat i < length xs
          then r = Result 1 ∧ heap_w32 t (PTR_COERCE(32 signed word → 32 word) out) = xs ! unat i ∧
               int.rep t v xs ∧ lframe (ptr_span out) s t
          else r = Result 0 ∧ t = s⦄"
proof -
  have len: "length xs = unat (MsIntVec_C.size_C (heap_MsIntVec_C s v))" by (rule int.rep_len[OF rep])
  show ?thesis
  unfolding ms_vec_get'_def
  apply runs_to_vcg
  subgoal by (rule int.rep_valid[OF rep])
  subgoal using len by (simp add: word_le_nat_alt)
  subgoal using out len by (simp add: word_le_nat_alt)
  subgoal using int_cell_valid_w[OF rep, of i] int.rep_cap[OF rep] len
    by (simp add: word_le_nat_alt)
  subgoal using int_cell_val_w[OF rep, of i] len by (simp add: word_le_nat_alt)
  subgoal
    apply (rule int.rep_frame[OF rep, THEN conjunct1])
     apply (rule lframe_heap_w32_upd[where v="PTR_COERCE(32 signed word → 32 word) out"])
      apply (simp add: fun_upd_apply)
     apply (rule order_refl)
    using out len by (auto simp: Int_commute word_le_nat_alt)
  subgoal by (rule lframe_heap_w32_upd) (auto simp: fun_upd_apply)
  subgoal using len by (simp add: word_le_nat_alt)
  done
qed


lemma ms_vec_set'_spec:
  assumes rep: "int.rep s v xs"
  shows "ms_vec_set' v i x ∙ s
   ⦃λr t. if unat i < length xs
          then r = Result 1 ∧ int.rep t v (xs[unat i := UCAST(32 signed → 32) (word_of_int x)]) ∧
               lframe (int.blk s v) s t
          else r = Result 0 ∧ t = s⦄"
proof -
  have len: "length xs = unat (MsIntVec_C.size_C (heap_MsIntVec_C s v))" by (rule int.rep_len[OF rep])
  have cap: "length xs ≤ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s v))" by (rule int.rep_cap[OF rep])
  show ?thesis
  unfolding ms_vec_set'_def
  apply runs_to_vcg
  subgoal by (rule int.rep_valid[OF rep])
  subgoal using len by (simp add: word_le_nat_alt)
  subgoal using int_cell_valid_w[OF rep, of i] cap len by (simp add: word_le_nat_alt)
  subgoal
    apply (rule int.rep_set_cell[OF rep, THEN conjunct1])
    using len cap int.cell_cc_neq[OF rep, of _ "unat i"]
    by (auto simp: word_le_nat_alt fun_upd_apply)
  subgoal
    apply (rule lframe_heap_w32_upd[where v="PTR_COERCE(32 signed word → 32 word)
                                         (MsIntVec_C.data_C (heap_MsIntVec_C s v) +⇩p uint i)"])
     apply (simp add: fun_upd_apply)
    using int.rep_cell_span[of "unat i" s v] cap len by (simp add: word_le_nat_alt)
  subgoal using len by (simp add: word_le_nat_alt)
  done
qed

lemma ms_vec_pop'_spec:
  assumes rep: "int.rep s v xs"
  assumes out: "xs ≠ [] ⟹ IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) out) ∧
             ptr_span out ∩ int.fp s v = {}"
  shows "ms_vec_pop' v out ∙ s
   ⦃λr t. if xs ≠ []
          then r = Result 1 ∧ heap_w32 t (PTR_COERCE(32 signed word → 32 word) out) = last xs ∧
               int.rep t v (butlast xs) ∧ lframe (ptr_span out ∪ ptr_span v) s t
          else r = Result 0 ∧ t = s⦄"
proof -
  have len: "length xs = unat (MsIntVec_C.size_C (heap_MsIntVec_C s v))" by (rule int.rep_len[OF rep])
  have cap: "length xs ≤ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s v))" by (rule int.rep_cap[OF rep])
  have ne: "xs ≠ [] ⟷ MsIntVec_C.size_C (heap_MsIntVec_C s v) ≠ 0"
    using len by (metis length_0_conv unat_eq_zero)
  have last: "xs ≠ [] ⟹ unat (MsIntVec_C.size_C (heap_MsIntVec_C s v) - 1) = length xs - 1"
    using len ne by (simp add: unat_minus_one)
  have nz: "xs ≠ [] ⟹ 0 < length xs" by simp
  have od: "PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s v) +⇩p int j) ≠
             PTR_COERCE(32 signed word → 32 word) out"
    if a: "xs ≠ []" "j < length xs" for j
  proof -
    have "ptr_span (PTR_COERCE(32 signed word → 32 word) out) ∩ int.fp s v = {}" using out[OF a(1)] by simp
    then show ?thesis using int.cell_cc_disj[OF rep, where j=j and q="PTR_COERCE(32 signed word → 32 word) out"] a(2) cap by auto
  qed
  have lt: "xs ≠ [] ⟹ length xs - 1 < unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s v))"
    using cap by (cases xs) auto
  show ?thesis
  unfolding ms_vec_pop'_def
  apply runs_to_vcg
  subgoal by (rule int.rep_valid[OF rep])
  subgoal using ne by simp
  subgoal using out ne by auto
  subgoal using int_cell_valid_w[OF rep, of "MsIntVec_C.size_C (heap_MsIntVec_C s v) - 1"] lt last ne
    by simp
  subgoal using int_cell_val_w[OF rep, of "MsIntVec_C.size_C (heap_MsIntVec_C s v) - 1"] last ne
    by (simp add: last_conv_nth)
  subgoal
    apply (simp only: butlast_conv_take)
    apply (rule int.rep_truncate[OF rep, THEN conjunct1])
    using last ne by (auto simp: fun_upd_apply od)
  subgoal
    apply (rule lframe_mono[OF lframe_trans[OF lframe_heap_w32_upd0[where v="PTR_COERCE(32 signed word → 32 word) out"]
                                                lframe_heap_MsIntVec_C_upd0[where v=v]]])
    by (auto simp: fun_upd_apply)
  subgoal using ne by simp
  done
qed

lemma ms_vec_shrink'_spec:
  assumes rep: "int.rep s v xs"
  shows "ms_vec_shrink' v n ∙ s
   ⦃λr t. if unat n ≤ length xs
          then r = Result 1 ∧ int.rep t v (take (length xs - unat n) xs) ∧
               int.blk t v = int.blk s v ∧ lframe (ptr_span v) s t
          else r = Result 0 ∧ t = s⦄"
proof -
  have len: "length xs = unat (MsIntVec_C.size_C (heap_MsIntVec_C s v))" by (rule int.rep_len[OF rep])
  show ?thesis
  unfolding ms_vec_shrink'_def
  apply runs_to_vcg
  subgoal by (rule int.rep_valid[OF rep])
  subgoal using len by (simp add: word_less_nat_alt)
  subgoal
    apply (rule int.rep_truncate[OF rep, THEN conjunct1])
    using len by (auto simp: word_less_nat_alt unat_sub word_le_nat_alt)
  subgoal by (simp add: int.blk_def)
  subgoal by (rule lframe_heap_MsIntVec_C_upd[where v=v]) (auto simp: fun_upd_apply)
  subgoal using len by (simp add: word_less_nat_alt)
  done
qed

lemma ms_vec_clear'_spec:
  assumes rep: "int.rep s v xs"
  shows "ms_vec_clear' v d ∙ s ⦃λr t.
     if d = 0 then int.rep t v [] ∧ int.blk t v = int.blk s v ∧ lframe (ptr_span v) s t
     else int.rep t v [] ∧ int.blk t v = {} ∧ lframe (int.fp s v) s t ∧
          (∀x ∈ int.blk s v. ¬ fst (heap_typing t x)) ∧
          (MsIntVec_C.data_C (heap_MsIntVec_C s v) ≠ NULL ⟶
             ghost'state_'' t (ptr_val (MsIntVec_C.data_C (heap_MsIntVec_C s v))) = None)⦄"
proof -
  let ?s1 = "heap_MsIntVec_C_update (λh. h(v := MsIntVec_C.size_C_update (λ_. 0) (h v))) s"
  have r1: "int.rep ?s1 v [] ∧ int.blk ?s1 v = int.blk s v ∧ int.fp ?s1 v = int.fp s v"
    using int.rep_truncate[OF rep, of ?s1 0] by simp
  have fr1: "lframe (ptr_span v) s ?s1"
    by (rule lframe_heap_MsIntVec_C_upd[where v=v]) (auto simp: fun_upd_apply)
  have fs: "⋀t. int.free_post (MsIntVec_C.data_C (heap_MsIntVec_C s v)) ?s1 t ⟹
     lframe (int.blk s v) ?s1 t ∧ heap_MsIntVec_C t v = heap_MsIntVec_C ?s1 v ∧
     IS_VALID(MsIntVec_C) t v ∧ (∀x∈int.blk s v. ¬ fst (heap_typing t x)) ∧
     (MsIntVec_C.data_C (heap_MsIntVec_C s v) ≠ NULL ⟶
        ghost'state_'' t (ptr_val (MsIntVec_C.data_C (heap_MsIntVec_C s v))) = None)"
  proof -
    fix t assume "int.free_post (MsIntVec_C.data_C (heap_MsIntVec_C s v)) ?s1 t"
    then have "int.free_post (MsIntVec_C.data_C (heap_MsIntVec_C ?s1 v)) ?s1 t" by simp
    note f = int.free_step[OF r1[THEN conjunct1] this]
    have "heap_MsIntVec_C t v = heap_MsIntVec_C ?s1 v"
      using f int.rep_disj[OF r1[THEN conjunct1]] r1 by (simp add: lframe_def heaps_agree_def Int_commute)
    then show "?thesis t" using f r1 by simp
  qed
  show ?thesis
  unfolding ms_vec_clear'_def fold_ints_L
  apply (runs_to_vcg (no_unsafe_hyp_subst))
  subgoal by (rule int.rep_valid[OF rep])
  subgoal using int.rep_free_pre[of ?s1 v "[]"] r1 by simp
  subgoal using int.rep_old_cells[of ?s1 v "[]"] r1 by simp
  subgoal by (auto dest!: fs)
  subgoal by (auto dest!: fs intro!: int.rep_empty[THEN conjunct1])
  subgoal by (simp add: int.blk_def)
  subgoal premises prems for p s' t
  proof -
    have fr2: "lframe (int.blk s v) ?s1 t" using fs prems by blast
    have fr3: "lframe (ptr_span v) t (heap_MsIntVec_C_update
           ((λh. h(v := MsIntVec_C.capacity_C_update (λ_. 0) (h v))) ∘ (λh. h(v := MsIntVec_C.data_C_update (λ_. NULL) (h v)))) t)"
      by (rule lframe_heap_MsIntVec_C_upd[where v=v]) (auto simp: fun_upd_apply)
    show ?thesis
      by (rule lframe_mono[OF lframe_trans[OF lframe_trans[OF fr1 fr2] fr3]]) (auto simp: int.fp_def)
  qed
  subgoal by (auto dest!: fs)
  subgoal by (auto dest!: fs)
  subgoal using r1 by simp
  subgoal using r1 by simp
  subgoal using fr1 by simp
  done
qed


lemma limit_int: "(if 0xFFFFFFFFFFFFFFFF div word_of_nat (size_of TYPE(32 signed word)) < (0x7FFFFFFE :: 64 word)
     then 0xFFFFFFFFFFFFFFFF div word_of_nat (size_of TYPE(32 signed word)) AND 0xFFFFFFFFFFFFFFFE
     else 0x7FFFFFFE) = 0x7FFFFFFE"
  by simp

lemma int_reserve_ok:
  assumes rep: "int.rep s v xs"
  assumes a: "¬ mc ≤ MsIntVec_C.capacity_C (heap_MsIntVec_C s v)" "¬ 0x7FFFFFFE < mc"
             "¬ 0x7FFFFFFE < MsIntVec_C.capacity_C (heap_MsIntVec_C s v)"
             "¬ 0x7FFFFFFE - MsIntVec_C.capacity_C (heap_MsIntVec_C s v) <
                max geo (mc - MsIntVec_C.capacity_C (heap_MsIntVec_C s v) + 1 AND 0xFFFFFFFFFFFFFFFE)"
  assumes q: "q ≠ NULL"
  assumes post: "int.realloc_post (MsIntVec_C.data_C (heap_MsIntVec_C s v))
     (unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s v) +
            max geo (mc - MsIntVec_C.capacity_C (heap_MsIntVec_C s v) + 1 AND 0xFFFFFFFFFFFFFFFE))) s q t"
  defines "t' ≡ heap_MsIntVec_C_update
     ((λh. h(v := MsIntVec_C.capacity_C_update (λ_. MsIntVec_C.capacity_C (heap_MsIntVec_C s v) +
            max geo (mc - MsIntVec_C.capacity_C (heap_MsIntVec_C s v) + 1 AND 0xFFFFFFFFFFFFFFFE)) (h v))) ∘
      (λh. h(v := MsIntVec_C.data_C_update (λ_. q) (h v)))) t"
  shows "IS_VALID(MsIntVec_C) t v ∧ int.rep t' v xs ∧ unat mc ≤ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t' v)) ∧
         lframe (int.fp s v ∪ int.blk t' v) s t' ∧ fresh_in s (int.fp s v) (int.blk t' v) ∧
         ¬ unat mc ≤ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s v))"
proof (rule int.reserve_success[OF rep a q post])
  show "lframe (ptr_span v) t t'"
    unfolding t'_def by (rule lframe_heap_MsIntVec_C_upd[where v=v]) (auto simp: fun_upd_apply)
qed (simp_all add: t'_def)

lemma ms_vec_reserve'_spec:
  assumes rep: "int.rep s v xs"
  shows "ms_vec_reserve' v mc ∙ s ⦃λr t.
    (r = Result 1 ∧ int.rep t v xs ∧ unat mc ≤ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t v)) ∧
       lframe (int.fp s v ∪ int.blk t v) s t ∧ fresh_in s (int.fp s v) (int.blk t v) ∧
       (unat mc ≤ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s v)) ⟶ t = s)) ∨
    (r = Result 0 ∧ t = s)⦄"
  unfolding ms_vec_reserve'_def fold_ints_L if_less_max limit_int
  apply (runs_to_vcg (no_unsafe_hyp_subst))
  subgoal by (rule int.rep_valid[OF rep])
  subgoal by (rule rep)
  subgoal by (simp add: word_le_nat_alt)
  subgoal by (auto simp: fresh_in_def int.fp_def)
  subgoal by (rule int.rep_realloc_pre[OF rep])
  subgoal by (rule int.rep_old_cells[OF rep])
  subgoal premises p using int_reserve_ok[OF rep p(1-3,8) p(13,14)] by simp
  subgoal premises p using int_reserve_ok[OF rep p(1-3,8) p(13,14)] by simp
  subgoal premises p using int_reserve_ok[OF rep p(1-3,8) p(13,14)] by simp
  subgoal premises p using int_reserve_ok[OF rep p(1-3,8) p(13,14)] by simp
  subgoal premises p using int_reserve_ok[OF rep p(1-3,8) p(13,14)] by simp
  subgoal premises p using int_reserve_ok[OF rep p(1-3,8) p(13,14)] p(15) by simp
  done

text ‹‹runs_to_vcg›-style form of the reserve specification, for callers.›
lemma ms_vec_reserve'_vcg:
  assumes rep: "int.rep s v xs"
  assumes ok: "⋀t. int.rep t v xs ⟹ unat mc ≤ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t v)) ⟹
                  lframe (int.fp s v ∪ int.blk t v) s t ⟹ fresh_in s (int.fp s v) (int.blk t v) ⟹
                  (unat mc ≤ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s v)) ⟶ t = s) ⟹ Q (Result 1) t"
  assumes fail: "Q (Result 0) s"
  shows "ms_vec_reserve' v mc ∙ s ⦃Q⦄"
  by (rule runs_to_weaken[OF ms_vec_reserve'_spec[OF rep]]) (use ok fail in auto)


lemma int_push_ok:
  fixes y :: "32 word"
  assumes rep: "int.rep t v xs" and lt: "Suc (length xs) ≤ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t v))"
  assumes fr0: "lframe (int.fp s v ∪ int.blk t v) s t" and fresh0: "fresh_in s (int.fp s v) (int.blk t v)"
  defines "c ≡ PTR_COERCE(32 signed word → 32 word)
                 (MsIntVec_C.data_C (heap_MsIntVec_C t v) +⇩p uint (MsIntVec_C.size_C (heap_MsIntVec_C t v)))"
  defines "t2 ≡ heap_MsIntVec_C_update (λa. a(v := MsIntVec_C.size_C_update (λa. a + 1) (a v)))
                  (heap_w32_update (λh. h(c := y)) t)"
  shows "IS_VALID(32 word) t c ∧ int.rep t2 v (xs @ [y]) ∧
         lframe (int.fp s v ∪ int.blk t2 v) s t2 ∧ fresh_in s (int.fp s v) (int.blk t2 v)"
proof -
  have len: "length xs = unat (MsIntVec_C.size_C (heap_MsIntVec_C t v))" by (rule int.rep_len[OF rep])
  have c: "c = PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C t v) +⇩p int (length xs))"
    by (simp add: c_def len)
  have su: "unat (MsIntVec_C.size_C (heap_MsIntVec_C t v) + 1) = Suc (length xs)"
    using lt len int.rep_bound[OF rep] unat_lt2p[of "MsIntVec_C.capacity_C (heap_MsIntVec_C t v)"]
    by (subst unat_add_lem[THEN iffD1]) simp_all
  have valid: "IS_VALID(32 word) t c" using int.rep_cell_valid[OF rep, of "length xs"] lt c by simp
  have r: "int.rep t2 v (xs @ [y]) ∧ int.blk t2 v = int.blk t v ∧ int.fp t2 v = int.fp t v"
    by (rule int.rep_append[OF rep])
       (use lt su int.cell_cc_neq[OF rep, of _ "length xs"] in ‹auto simp: t2_def c fun_upd_apply›)
  have f1: "lframe (int.blk t v) t (heap_w32_update (λh. h(c := y)) t)"
    by (rule lframe_heap_w32_upd[where v=c]) (use int.rep_cell_span[of "length xs" t v] lt c in ‹auto simp: fun_upd_apply›)
  have f2: "lframe (ptr_span v) (heap_w32_update (λh. h(c := y)) t) t2"
    unfolding t2_def by (rule lframe_heap_MsIntVec_C_upd[where v=v]) (auto simp: fun_upd_apply)
  have "lframe (int.fp s v ∪ int.blk t2 v) s t2"
    by (rule lframe_mono[OF lframe_trans[OF fr0 lframe_trans[OF f1 f2]]]) (use r in ‹auto simp: int.fp_def›)
  then show ?thesis using valid r fresh0 by simp
qed

lemma ms_vec_push'_spec:
  assumes rep: "int.rep s v xs"
  shows "ms_vec_push' v x ∙ s ⦃λr t.
     (r = Result 1 ∧ int.rep t v (xs @ [UCAST(32 signed → 32) (word_of_int x)]) ∧
        lframe (int.fp s v ∪ int.blk t v) s t ∧ fresh_in s (int.fp s v) (int.blk t v)) ∨
     (r = Result 0 ∧ t = s)⦄"
proof -
  have su: "¬ 0x7FFFFFFE ≤ MsIntVec_C.size_C (heap_MsIntVec_C s v) ⟹
            unat (MsIntVec_C.size_C (heap_MsIntVec_C s v) + 1) = Suc (length xs)"
    using int.rep_len[OF rep] unat_plus1_small[of "MsIntVec_C.size_C (heap_MsIntVec_C s v)"]
    by (simp add: word_le_nat_alt)
  show ?thesis
  unfolding ms_vec_push'_def
  supply ms_vec_reserve'_vcg[where xs=xs, runs_to_vcg]
  apply (runs_to_vcg (no_unsafe_hyp_subst))
  subgoal by (rule int.rep_valid[OF rep])
  subgoal by (rule rep)
  subgoal for _ _ ta by (rule int.rep_valid)
  subgoal premises p for _ _ ta using int_push_ok[OF p(4) _ p(6) p(7)] p(5) su[OF p(1)] by simp
  subgoal premises p for _ _ ta using int_push_ok[OF p(4) _ p(6) p(7)] p(5) su[OF p(1)] by simp
  subgoal premises p for _ _ ta using int_push_ok[OF p(4) _ p(6) p(7)] p(5) su[OF p(1)] by simp
  subgoal premises p for _ _ ta using int_push_ok[OF p(4) _ p(6) p(7)] p(5) su[OF p(1)] by simp
  done
qed


subsection ‹‹MsIntVec›: grow_to, copy›

text ‹Loop invariant of ‹grow_to›: cells ‹[0, i)› hold the old list padded with
  ‹y›; only the int heap changed, and only inside the vector's block.›
definition grow_inv ::
  "lifted_globals ⇒ MsIntVec_C ptr ⇒ 32 word list ⇒ 32 word ⇒ 64 word ⇒ 64 word ⇒ lifted_globals ⇒ bool" where
  "grow_inv t v xs y n i u ≡
     length xs ≤ unat i ∧ unat i ≤ unat n ∧ (∃h. u = heap_w32_update (λ_. h) t) ∧
     (∀j < unat i. heap_w32 u (icell (MsIntVec_C.data_C (heap_MsIntVec_C t v)) j) = (if j < length xs then xs ! j else y)) ∧
     lframe (int.blk t v) t u"

lemma grow_loop:
  assumes rep: "int.rep t v xs" and cap: "unat n ≤ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t v))"
      and lt: "length xs < unat n"
  shows "(whileLoop (λi s. i < n)
          (λi. do {
                guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s v) +⇩p uint i)));
                modify (λs. heap_w32_update
                      (λh. h(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s v) +⇩p uint i) := y)) s);
                return (i + 1)
              }) (MsIntVec_C.size_C (heap_MsIntVec_C t v)) :: (unit, 64 word, lifted_globals) spec_monad) ∙ t
         ⦃λr u. ∃i. r = Result i ∧ grow_inv t v xs y n n u⦄"
proof (rule runs_to_whileLoop_res'[where I="grow_inv t v xs y n" and R="measure (λ(i, s). unat n - unat i)"])
  show "wf (measure (λ(i, s). unat n - unat i))" by simp
next
  show "grow_inv t v xs y n (MsIntVec_C.size_C (heap_MsIntVec_C t v)) t"
    using lt int.rep_len[OF rep] int.rep_cell_val[OF rep]
    by (auto simp: grow_inv_def intro!: exI[of _ "heap_w32 t"])
next
  fix i u assume "¬ i < n" "grow_inv t v xs y n i u"
  then have "i = n" by (auto simp: grow_inv_def word_less_nat_alt)
  then show "∃j. Result i = Result j ∧ grow_inv t v xs y n n u" using ‹grow_inv t v xs y n i u› by simp
next
  fix i u assume c: "i < n" and inv: "grow_inv t v xs y n i u"
  obtain h where u: "u = heap_w32_update (λ_. h) t" using inv by (auto simp: grow_inv_def)
  have iu: "unat i < unat n" using c by (simp add: word_less_nat_alt)
  have ic: "unat i < unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t v))" using iu cap by simp
  have valid: "IS_VALID(32 word) u (icell (MsIntVec_C.data_C (heap_MsIntVec_C t v)) (unat i))"
    using int.rep_cell_valid[OF rep ic] u by simp
  have i1: "unat (i + 1) = Suc (unat i)"
    using iu unat_lt2p[of n] by (subst unat_add_lem[THEN iffD1]) simp_all
  let ?c = "icell (MsIntVec_C.data_C (heap_MsIntVec_C t v)) (unat i)"
  let ?u' = "heap_w32_update (λh. h(?c := y)) u"
  have fr: "lframe (int.blk t v) u ?u'"
    by (rule lframe_heap_w32_upd[where v="?c"]) (use int.rep_cell_span[OF ic] in ‹auto simp: fun_upd_apply›)
  have inv': "grow_inv t v xs y n (i + 1) ?u'"
    unfolding grow_inv_def
  proof (intro conjI)
    show "length xs ≤ unat (i + 1)" using inv i1 by (simp add: grow_inv_def)
    show "unat (i + 1) ≤ unat n" using i1 iu by simp
    show "∃h. ?u' = heap_w32_update (λ_. h) t"
      by (rule exI[of _ "(heap_w32 u)(?c := y)"]) (simp add: u)
    have "lframe (int.blk t v) t u" using inv by (simp add: grow_inv_def)
    from lframe_trans[OF this fr] show "lframe (int.blk t v) t ?u'" by simp
    show "∀j < unat (i + 1). heap_w32 ?u' (icell (MsIntVec_C.data_C (heap_MsIntVec_C t v)) j) =
             (if j < length xs then xs ! j else y)"
    proof (intro allI impI)
      fix j assume j: "j < unat (i + 1)"
      show "heap_w32 ?u' (icell (MsIntVec_C.data_C (heap_MsIntVec_C t v)) j) = (if j < length xs then xs ! j else y)"
      proof (cases "j = unat i")
        case True then show ?thesis using inv by (simp add: grow_inv_def)
      next
        case False
        then have "icell (MsIntVec_C.data_C (heap_MsIntVec_C t v)) j ≠ ?c"
          using int.cell_cc_neq[OF rep, of j "unat i"] j i1 ic by auto
        then show ?thesis using inv j i1 False by (auto simp: grow_inv_def fun_upd_apply u)
      qed
    qed
  qed
  show "(do {
          guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s v) +⇩p uint i)));
          modify (λs. heap_w32_update
                (λh. h(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s v) +⇩p uint i) := y)) s);
          return (i + 1)
        }) ∙ u ⦃λr s'. ∀b. r = Result b ⟶ grow_inv t v xs y n b s' ∧
                ((b, s'), (i, u)) ∈ measure (λ(i, s). unat n - unat i)⦄"
    apply runs_to_vcg
    subgoal using valid u by simp
    subgoal using inv' u by simp
    subgoal using i1 iu by simp
    done
qed

lemma grow_done:
  assumes rep: "int.rep t v xs" and inv: "grow_inv t v xs y n n u"
  assumes cap: "unat n ≤ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t v))"
  assumes fr0: "lframe (int.fp s v ∪ int.blk t v) s t" and fresh0: "fresh_in s (int.fp s v) (int.blk t v)"
  defines "u' ≡ heap_MsIntVec_C_update (λh. h(v := MsIntVec_C.size_C_update (λ_. n) (h v))) u"
  shows "int.rep u' v (xs @ replicate (unat n - length xs) y) ∧
         lframe (int.fp s v ∪ int.blk u' v) s u' ∧ fresh_in s (int.fp s v) (int.blk u' v)"
proof -
  obtain h where u: "u = heap_w32_update (λ_. h) t" using inv by (auto simp: grow_inv_def)
  have le: "length xs ≤ unat n" using inv by (simp add: grow_inv_def)
  have r: "int.rep u' v (xs @ replicate (unat n - length xs) y) ∧ int.blk u' v = int.blk t v ∧ int.fp u' v = int.fp t v"
    by (rule int.rep_update[OF rep]) (use inv le cap in ‹auto simp: u'_def u grow_inv_def nth_append›)
  have f1: "lframe (int.blk t v) t u" using inv by (simp add: grow_inv_def)
  have f2: "lframe (ptr_span v) u u'"
    unfolding u'_def by (rule lframe_heap_MsIntVec_C_upd[where v=v]) (auto simp: fun_upd_apply)
  have "lframe (int.fp s v ∪ int.blk u' v) s u'"
    by (rule lframe_mono[OF lframe_trans[OF fr0 lframe_trans[OF f1 f2]]]) (use r in ‹auto simp: int.fp_def›)
  then show ?thesis using r fresh0 by simp
qed

lemma ms_vec_grow_to'_spec:
  assumes rep: "int.rep s v xs"
  shows "ms_vec_grow_to' v n pad ∙ s ⦃λr t.
     if unat n ≤ length xs then r = Result 1 ∧ t = s
     else (r = Result 1 ∧ int.rep t v (xs @ replicate (unat n - length xs) (UCAST(32 signed → 32) (word_of_int pad))) ∧
             lframe (int.fp s v ∪ int.blk t v) s t ∧ fresh_in s (int.fp s v) (int.blk t v)) ∨
          (r = Result 0 ∧ t = s)⦄"
  unfolding ms_vec_grow_to'_def
  supply ms_vec_reserve'_vcg[where xs=xs, runs_to_vcg]
  apply (runs_to_vcg (no_unsafe_hyp_subst))
  subgoal by (rule int.rep_valid[OF rep])
  subgoal using int.rep_len[OF rep] by (simp add: word_le_nat_alt)
  subgoal using int.rep_len[OF rep] by (simp add: word_le_nat_alt)
  subgoal by (rule rep)
  subgoal for t by (rule int.rep_valid)
  subgoal premises p for t va ta
  proof -
    have lt: "length xs < unat n" using p(1) int.rep_len[OF rep] by (simp add: word_le_nat_alt)
    show ?thesis
      apply (rule runs_to_weaken[OF grow_loop[OF p(2) p(3) lt, where y="UCAST(32 signed → 32) (word_of_int pad)"]])
      apply clarsimp
      apply runs_to_vcg
      apply (all ‹(drule grow_done[OF p(2) _ p(3) p(4) p(5)])›)
      using lt by auto
  qed
  subgoal using int.rep_len[OF rep] by (simp add: word_le_nat_alt)
  done

section ‹‹MsCRefVec››

interpretation cref: vec_inst
  "λs v. MsCRefVec_C.data_C (heap_MsCRefVec_C s v)" "λs v. MsCRefVec_C.size_C (heap_MsCRefVec_C s v)"
  "λs v. MsCRefVec_C.capacity_C (heap_MsCRefVec_C s v)" heap_w32 "λq. q"
  by unfold_locales (auto simp: lframe_def heaps_agree_def intro: heap_w32.read_commutes)

definition realloc_crefs_L :: "32 word ptr ⇒ 64 word ⇒ (unit, 32 word ptr, lifted_globals) spec_monad" where
  "realloc_crefs_L p n ≡ exec_concrete lift_global_heap (ms_realloc_crefs' p n)"
definition free_crefs_L :: "32 word ptr ⇒ (unit, unit, lifted_globals) spec_monad" where
  "free_crefs_L p ≡ exec_concrete lift_global_heap (ms_free_crefs' p)"

lemmas fold_crefs_L = realloc_crefs_L_def[symmetric] free_crefs_L_def[symmetric]

lemma realloc_crefs_L_vcg[runs_to_vcg]:
  "realloc_pre (ghost'state_'' s) p ⟹ old_cells (heap_typing s) p (old_size (ghost'state_'' s) p) ⟹
   Q (Result NULL) s ⟹ (⋀q t. q ≠ NULL ⟹ cref.realloc_post p (unat n) s q t ⟹ Q (Result q) t) ⟹
   realloc_crefs_L p n ∙ s ⦃Q⦄"
  unfolding realloc_crefs_L_def ms_realloc_crefs'_def
  by (rule cref.realloc_lifted) (auto simp: cref.realloc_post_def)

lemma free_crefs_L_vcg[runs_to_vcg]:
  "free_pre (ghost'state_'' s) p ⟹ old_cells (heap_typing s) p (old_size (ghost'state_'' s) p) ⟹
   (⋀t. cref.free_post p s t ⟹ Q (Result ()) t) ⟹ free_crefs_L p ∙ s ⦃Q⦄"
  unfolding free_crefs_L_def ms_free_crefs'_def by (rule cref.free_lifted)

lemma ms_cref_vec_init'_spec:
  "IS_VALID(MsCRefVec_C) s v ⟹
   ms_cref_vec_init' v ∙ s ⦃λr t. cref.rep t v [] ∧ cref.blk t v = {} ∧ lframe (ptr_span v) s t⦄"
  unfolding ms_cref_vec_init'_def
  apply runs_to_vcg
    apply (simp add: cref.rep_def cref.blk_def)
   apply (simp add: cref.blk_def)
  apply (rule lframe_heap_MsCRefVec_C_upd[where v=v])
   apply (simp add: fun_upd_apply)
  apply simp
  done

lemma limit_cref: "(if 0xFFFFFFFFFFFFFFFF div word_of_nat (size_of TYPE(32 word)) < (0x7FFFFFFE :: 64 word)
     then 0xFFFFFFFFFFFFFFFF div word_of_nat (size_of TYPE(32 word)) AND 0xFFFFFFFFFFFFFFFE
     else 0x7FFFFFFE) = 0x7FFFFFFE"
  by simp

lemma cref_reserve_ok:
  assumes rep: "cref.rep s v xs"
  assumes a: "¬ mc ≤ MsCRefVec_C.capacity_C (heap_MsCRefVec_C s v)" "¬ 0x7FFFFFFE < mc"
             "¬ 0x7FFFFFFE < MsCRefVec_C.capacity_C (heap_MsCRefVec_C s v)"
             "¬ 0x7FFFFFFE - MsCRefVec_C.capacity_C (heap_MsCRefVec_C s v) <
                max geo (mc - MsCRefVec_C.capacity_C (heap_MsCRefVec_C s v) + 1 AND 0xFFFFFFFFFFFFFFFE)"
  assumes q: "q ≠ NULL"
  assumes post: "cref.realloc_post (MsCRefVec_C.data_C (heap_MsCRefVec_C s v))
     (unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C s v) +
            max geo (mc - MsCRefVec_C.capacity_C (heap_MsCRefVec_C s v) + 1 AND 0xFFFFFFFFFFFFFFFE))) s q t"
  defines "t' ≡ heap_MsCRefVec_C_update
     ((λh. h(v := MsCRefVec_C.capacity_C_update (λ_. MsCRefVec_C.capacity_C (heap_MsCRefVec_C s v) +
            max geo (mc - MsCRefVec_C.capacity_C (heap_MsCRefVec_C s v) + 1 AND 0xFFFFFFFFFFFFFFFE)) (h v))) ∘
      (λh. h(v := MsCRefVec_C.data_C_update (λ_. q) (h v)))) t"
  shows "IS_VALID(MsCRefVec_C) t v ∧ cref.rep t' v xs ∧ unat mc ≤ unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C t' v)) ∧
         lframe (cref.fp s v ∪ cref.blk t' v) s t' ∧ fresh_in s (cref.fp s v) (cref.blk t' v) ∧
         ¬ unat mc ≤ unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C s v))"
proof (rule cref.reserve_success[OF rep a q post])
  show "lframe (ptr_span v) t t'"
    unfolding t'_def by (rule lframe_heap_MsCRefVec_C_upd[where v=v]) (auto simp: fun_upd_apply)
qed (simp_all add: t'_def)

lemma ms_cref_vec_reserve'_spec:
  assumes rep: "cref.rep s v xs"
  shows "ms_cref_vec_reserve' v mc ∙ s ⦃λr t.
    (r = Result 1 ∧ cref.rep t v xs ∧ unat mc ≤ unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C t v)) ∧
       lframe (cref.fp s v ∪ cref.blk t v) s t ∧ fresh_in s (cref.fp s v) (cref.blk t v) ∧
       (unat mc ≤ unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C s v)) ⟶ t = s)) ∨
    (r = Result 0 ∧ t = s)⦄"
  unfolding ms_cref_vec_reserve'_def fold_crefs_L if_less_max limit_cref
  apply (runs_to_vcg (no_unsafe_hyp_subst))
  subgoal by (rule cref.rep_valid[OF rep])
  subgoal by (rule rep)
  subgoal by (simp add: word_le_nat_alt)
  subgoal by (auto simp: fresh_in_def cref.fp_def)
  subgoal by (rule cref.rep_realloc_pre[OF rep])
  subgoal by (rule cref.rep_old_cells[OF rep])
  subgoal premises p using cref_reserve_ok[OF rep p(1-3,8) p(13,14)] by simp
  subgoal premises p using cref_reserve_ok[OF rep p(1-3,8) p(13,14)] by simp
  subgoal premises p using cref_reserve_ok[OF rep p(1-3,8) p(13,14)] by simp
  subgoal premises p using cref_reserve_ok[OF rep p(1-3,8) p(13,14)] by simp
  subgoal premises p using cref_reserve_ok[OF rep p(1-3,8) p(13,14)] by simp
  subgoal premises p using cref_reserve_ok[OF rep p(1-3,8) p(13,14)] p(15) by simp
  done

text ‹‹runs_to_vcg›-style form of the reserve specification, for callers.›
lemma ms_cref_vec_reserve'_vcg:
  assumes rep: "cref.rep s v xs"
  assumes ok: "⋀t. cref.rep t v xs ⟹ unat mc ≤ unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C t v)) ⟹
                  lframe (cref.fp s v ∪ cref.blk t v) s t ⟹ fresh_in s (cref.fp s v) (cref.blk t v) ⟹
                  (unat mc ≤ unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C s v)) ⟶ t = s) ⟹ Q (Result 1) t"
  assumes fail: "Q (Result 0) s"
  shows "ms_cref_vec_reserve' v mc ∙ s ⦃Q⦄"
  by (rule runs_to_weaken[OF ms_cref_vec_reserve'_spec[OF rep]]) (use ok fail in auto)

lemma cref_push_ok:
  fixes y :: "32 word"
  assumes rep: "cref.rep t v xs" and lt: "Suc (length xs) ≤ unat (MsCRefVec_C.capacity_C (heap_MsCRefVec_C t v))"
  assumes fr0: "lframe (cref.fp s v ∪ cref.blk t v) s t" and fresh0: "fresh_in s (cref.fp s v) (cref.blk t v)"
  defines "c ≡ 
                 (MsCRefVec_C.data_C (heap_MsCRefVec_C t v) +⇩p uint (MsCRefVec_C.size_C (heap_MsCRefVec_C t v)))"
  defines "t2 ≡ heap_MsCRefVec_C_update (λa. a(v := MsCRefVec_C.size_C_update (λa. a + 1) (a v)))
                  (heap_w32_update (λh. h(c := y)) t)"
  shows "IS_VALID(32 word) t c ∧ cref.rep t2 v (xs @ [y]) ∧
         lframe (cref.fp s v ∪ cref.blk t2 v) s t2 ∧ fresh_in s (cref.fp s v) (cref.blk t2 v)"
proof -
  have len: "length xs = unat (MsCRefVec_C.size_C (heap_MsCRefVec_C t v))" by (rule cref.rep_len[OF rep])
  have c: "c = (MsCRefVec_C.data_C (heap_MsCRefVec_C t v) +⇩p int (length xs))"
    by (simp add: c_def len)
  have su: "unat (MsCRefVec_C.size_C (heap_MsCRefVec_C t v) + 1) = Suc (length xs)"
    using lt len cref.rep_bound[OF rep] unat_lt2p[of "MsCRefVec_C.capacity_C (heap_MsCRefVec_C t v)"]
    by (subst unat_add_lem[THEN iffD1]) simp_all
  have valid: "IS_VALID(32 word) t c" using cref.rep_cell_valid[OF rep, of "length xs"] lt c by simp
  have r: "cref.rep t2 v (xs @ [y]) ∧ cref.blk t2 v = cref.blk t v ∧ cref.fp t2 v = cref.fp t v"
    by (rule cref.rep_append[OF rep])
       (use lt su cref.cell_cc_neq[OF rep, of _ "length xs"] in ‹auto simp: t2_def c fun_upd_apply›)
  have f1: "lframe (cref.blk t v) t (heap_w32_update (λh. h(c := y)) t)"
    by (rule lframe_heap_w32_upd[where v=c]) (use cref.rep_cell_span[of "length xs" t v] lt c in ‹auto simp: fun_upd_apply›)
  have f2: "lframe (ptr_span v) (heap_w32_update (λh. h(c := y)) t) t2"
    unfolding t2_def by (rule lframe_heap_MsCRefVec_C_upd[where v=v]) (auto simp: fun_upd_apply)
  have "lframe (cref.fp s v ∪ cref.blk t2 v) s t2"
    by (rule lframe_mono[OF lframe_trans[OF fr0 lframe_trans[OF f1 f2]]]) (use r in ‹auto simp: cref.fp_def›)
  then show ?thesis using valid r fresh0 by simp
qed

lemma ms_cref_vec_push'_spec:
  assumes rep: "cref.rep s v xs"
  shows "ms_cref_vec_push' v x ∙ s ⦃λr t.
     (r = Result 1 ∧ cref.rep t v (xs @ [x]) ∧
        lframe (cref.fp s v ∪ cref.blk t v) s t ∧ fresh_in s (cref.fp s v) (cref.blk t v)) ∨
     (r = Result 0 ∧ t = s)⦄"
proof -
  have su: "¬ 0x7FFFFFFE ≤ MsCRefVec_C.size_C (heap_MsCRefVec_C s v) ⟹
            unat (MsCRefVec_C.size_C (heap_MsCRefVec_C s v) + 1) = Suc (length xs)"
    using cref.rep_len[OF rep] unat_plus1_small[of "MsCRefVec_C.size_C (heap_MsCRefVec_C s v)"]
    by (simp add: word_le_nat_alt)
  show ?thesis
  unfolding ms_cref_vec_push'_def
  supply ms_cref_vec_reserve'_vcg[where xs=xs, runs_to_vcg]
  apply (runs_to_vcg (no_unsafe_hyp_subst))
  subgoal by (rule cref.rep_valid[OF rep])
  subgoal by (rule rep)
  subgoal for _ _ ta by (rule cref.rep_valid)
  subgoal premises p for _ _ ta using cref_push_ok[OF p(4) _ p(6) p(7)] p(5) su[OF p(1)] by simp
  subgoal premises p for _ _ ta using cref_push_ok[OF p(4) _ p(6) p(7)] p(5) su[OF p(1)] by simp
  subgoal premises p for _ _ ta using cref_push_ok[OF p(4) _ p(6) p(7)] p(5) su[OF p(1)] by simp
  subgoal premises p for _ _ ta using cref_push_ok[OF p(4) _ p(6) p(7)] p(5) su[OF p(1)] by simp
  done
qed

lemma ms_cref_vec_clear'_spec:
  assumes rep: "cref.rep s v xs"
  shows "ms_cref_vec_clear' v d ∙ s ⦃λr t.
     if d = 0 then cref.rep t v [] ∧ cref.blk t v = cref.blk s v ∧ lframe (ptr_span v) s t
     else cref.rep t v [] ∧ cref.blk t v = {} ∧ lframe (cref.fp s v) s t ∧
          (∀x ∈ cref.blk s v. ¬ fst (heap_typing t x)) ∧
          (MsCRefVec_C.data_C (heap_MsCRefVec_C s v) ≠ NULL ⟶
             ghost'state_'' t (ptr_val (MsCRefVec_C.data_C (heap_MsCRefVec_C s v))) = None)⦄"
proof -
  let ?s1 = "heap_MsCRefVec_C_update (λh. h(v := MsCRefVec_C.size_C_update (λ_. 0) (h v))) s"
  have r1: "cref.rep ?s1 v [] ∧ cref.blk ?s1 v = cref.blk s v ∧ cref.fp ?s1 v = cref.fp s v"
    using cref.rep_truncate[OF rep, of ?s1 0] by simp
  have fr1: "lframe (ptr_span v) s ?s1"
    by (rule lframe_heap_MsCRefVec_C_upd[where v=v]) (auto simp: fun_upd_apply)
  have fs: "⋀t. cref.free_post (MsCRefVec_C.data_C (heap_MsCRefVec_C s v)) ?s1 t ⟹
     lframe (cref.blk s v) ?s1 t ∧ heap_MsCRefVec_C t v = heap_MsCRefVec_C ?s1 v ∧
     IS_VALID(MsCRefVec_C) t v ∧ (∀x∈cref.blk s v. ¬ fst (heap_typing t x)) ∧
     (MsCRefVec_C.data_C (heap_MsCRefVec_C s v) ≠ NULL ⟶
        ghost'state_'' t (ptr_val (MsCRefVec_C.data_C (heap_MsCRefVec_C s v))) = None)"
  proof -
    fix t assume "cref.free_post (MsCRefVec_C.data_C (heap_MsCRefVec_C s v)) ?s1 t"
    then have "cref.free_post (MsCRefVec_C.data_C (heap_MsCRefVec_C ?s1 v)) ?s1 t" by simp
    note f = cref.free_step[OF r1[THEN conjunct1] this]
    have "heap_MsCRefVec_C t v = heap_MsCRefVec_C ?s1 v"
      using f cref.rep_disj[OF r1[THEN conjunct1]] r1 by (simp add: lframe_def heaps_agree_def Int_commute)
    then show "?thesis t" using f r1 by simp
  qed
  show ?thesis
  unfolding ms_cref_vec_clear'_def fold_crefs_L
  apply (runs_to_vcg (no_unsafe_hyp_subst))
  subgoal by (rule cref.rep_valid[OF rep])
  subgoal using cref.rep_free_pre[of ?s1 v "[]"] r1 by simp
  subgoal using cref.rep_old_cells[of ?s1 v "[]"] r1 by simp
  subgoal by (auto dest!: fs)
  subgoal by (auto dest!: fs intro!: cref.rep_empty[THEN conjunct1])
  subgoal by (simp add: cref.blk_def)
  subgoal premises prems for p s' t
  proof -
    have fr2: "lframe (cref.blk s v) ?s1 t" using fs prems by blast
    have fr3: "lframe (ptr_span v) t (heap_MsCRefVec_C_update
           ((λh. h(v := MsCRefVec_C.capacity_C_update (λ_. 0) (h v))) ∘ (λh. h(v := MsCRefVec_C.data_C_update (λ_. NULL) (h v)))) t)"
      by (rule lframe_heap_MsCRefVec_C_upd[where v=v]) (auto simp: fun_upd_apply)
    show ?thesis
      by (rule lframe_mono[OF lframe_trans[OF lframe_trans[OF fr1 fr2] fr3]]) (auto simp: cref.fp_def)
  qed
  subgoal by (auto dest!: fs)
  subgoal by (auto dest!: fs)
  subgoal using r1 by simp
  subgoal using r1 by simp
  subgoal using fr1 by simp
  done
qed


section ‹‹MsRealVec››

interpretation real: vec_inst
  "λs v. MsRealVec_C.data_C (heap_MsRealVec_C s v)" "λs v. MsRealVec_C.size_C (heap_MsRealVec_C s v)"
  "λs v. MsRealVec_C.capacity_C (heap_MsRealVec_C s v)" heap_MsReal_C "λq. q"
  by unfold_locales (auto simp: lframe_def heaps_agree_def intro: heap_MsReal_C.read_commutes)

definition realloc_reals_L :: "MsReal_C ptr ⇒ 64 word ⇒ (unit, MsReal_C ptr, lifted_globals) spec_monad" where
  "realloc_reals_L p n ≡ exec_concrete lift_global_heap (ms_realloc_reals' p n)"
definition free_reals_L :: "MsReal_C ptr ⇒ (unit, unit, lifted_globals) spec_monad" where
  "free_reals_L p ≡ exec_concrete lift_global_heap (ms_free_reals' p)"

lemmas fold_reals_L = realloc_reals_L_def[symmetric] free_reals_L_def[symmetric]

lemma realloc_reals_L_vcg[runs_to_vcg]:
  "realloc_pre (ghost'state_'' s) p ⟹ old_cells (heap_typing s) p (old_size (ghost'state_'' s) p) ⟹
   Q (Result NULL) s ⟹ (⋀q t. q ≠ NULL ⟹ real.realloc_post p (unat n) s q t ⟹ Q (Result q) t) ⟹
   realloc_reals_L p n ∙ s ⦃Q⦄"
  unfolding realloc_reals_L_def ms_realloc_reals'_def
  by (rule real.realloc_lifted) (auto simp: real.realloc_post_def)

lemma free_reals_L_vcg[runs_to_vcg]:
  "free_pre (ghost'state_'' s) p ⟹ old_cells (heap_typing s) p (old_size (ghost'state_'' s) p) ⟹
   (⋀t. real.free_post p s t ⟹ Q (Result ()) t) ⟹ free_reals_L p ∙ s ⦃Q⦄"
  unfolding free_reals_L_def ms_free_reals'_def by (rule real.free_lifted)

lemma ms_real_vec_init'_spec:
  "IS_VALID(MsRealVec_C) s v ⟹
   ms_real_vec_init' v ∙ s ⦃λr t. real.rep t v [] ∧ real.blk t v = {} ∧ lframe (ptr_span v) s t⦄"
  unfolding ms_real_vec_init'_def
  apply runs_to_vcg
    apply (simp add: real.rep_def real.blk_def)
   apply (simp add: real.blk_def)
  apply (rule lframe_heap_MsRealVec_C_upd[where v=v])
   apply (simp add: fun_upd_apply)
  apply simp
  done

lemma limit_real: "(if 0xFFFFFFFFFFFFFFFF div word_of_nat (size_of TYPE(MsReal_C)) < (0x7FFFFFFE :: 64 word)
     then 0xFFFFFFFFFFFFFFFF div word_of_nat (size_of TYPE(MsReal_C)) AND 0xFFFFFFFFFFFFFFFE
     else 0x7FFFFFFE) = 0x7FFFFFFE"
  by simp

lemma real_reserve_ok:
  assumes rep: "real.rep s v xs"
  assumes a: "¬ mc ≤ MsRealVec_C.capacity_C (heap_MsRealVec_C s v)" "¬ 0x7FFFFFFE < mc"
             "¬ 0x7FFFFFFE < MsRealVec_C.capacity_C (heap_MsRealVec_C s v)"
             "¬ 0x7FFFFFFE - MsRealVec_C.capacity_C (heap_MsRealVec_C s v) <
                max geo (mc - MsRealVec_C.capacity_C (heap_MsRealVec_C s v) + 1 AND 0xFFFFFFFFFFFFFFFE)"
  assumes q: "q ≠ NULL"
  assumes post: "real.realloc_post (MsRealVec_C.data_C (heap_MsRealVec_C s v))
     (unat (MsRealVec_C.capacity_C (heap_MsRealVec_C s v) +
            max geo (mc - MsRealVec_C.capacity_C (heap_MsRealVec_C s v) + 1 AND 0xFFFFFFFFFFFFFFFE))) s q t"
  defines "t' ≡ heap_MsRealVec_C_update
     ((λh. h(v := MsRealVec_C.capacity_C_update (λ_. MsRealVec_C.capacity_C (heap_MsRealVec_C s v) +
            max geo (mc - MsRealVec_C.capacity_C (heap_MsRealVec_C s v) + 1 AND 0xFFFFFFFFFFFFFFFE)) (h v))) ∘
      (λh. h(v := MsRealVec_C.data_C_update (λ_. q) (h v)))) t"
  shows "IS_VALID(MsRealVec_C) t v ∧ real.rep t' v xs ∧ unat mc ≤ unat (MsRealVec_C.capacity_C (heap_MsRealVec_C t' v)) ∧
         lframe (real.fp s v ∪ real.blk t' v) s t' ∧ fresh_in s (real.fp s v) (real.blk t' v) ∧
         ¬ unat mc ≤ unat (MsRealVec_C.capacity_C (heap_MsRealVec_C s v))"
proof (rule real.reserve_success[OF rep a q post])
  show "lframe (ptr_span v) t t'"
    unfolding t'_def by (rule lframe_heap_MsRealVec_C_upd[where v=v]) (auto simp: fun_upd_apply)
qed (simp_all add: t'_def)

lemma ms_real_vec_reserve'_spec:
  assumes rep: "real.rep s v xs"
  shows "ms_real_vec_reserve' v mc ∙ s ⦃λr t.
    (r = Result 1 ∧ real.rep t v xs ∧ unat mc ≤ unat (MsRealVec_C.capacity_C (heap_MsRealVec_C t v)) ∧
       lframe (real.fp s v ∪ real.blk t v) s t ∧ fresh_in s (real.fp s v) (real.blk t v) ∧
       (unat mc ≤ unat (MsRealVec_C.capacity_C (heap_MsRealVec_C s v)) ⟶ t = s)) ∨
    (r = Result 0 ∧ t = s)⦄"
  unfolding ms_real_vec_reserve'_def fold_reals_L if_less_max limit_real
  apply (runs_to_vcg (no_unsafe_hyp_subst))
  subgoal by (rule real.rep_valid[OF rep])
  subgoal by (rule rep)
  subgoal by (simp add: word_le_nat_alt)
  subgoal by (auto simp: fresh_in_def real.fp_def)
  subgoal by (rule real.rep_realloc_pre[OF rep])
  subgoal by (rule real.rep_old_cells[OF rep])
  subgoal premises p using real_reserve_ok[OF rep p(1-3,8) p(13,14)] by simp
  subgoal premises p using real_reserve_ok[OF rep p(1-3,8) p(13,14)] by simp
  subgoal premises p using real_reserve_ok[OF rep p(1-3,8) p(13,14)] by simp
  subgoal premises p using real_reserve_ok[OF rep p(1-3,8) p(13,14)] by simp
  subgoal premises p using real_reserve_ok[OF rep p(1-3,8) p(13,14)] by simp
  subgoal premises p using real_reserve_ok[OF rep p(1-3,8) p(13,14)] p(15) by simp
  done

text ‹‹runs_to_vcg›-style form of the reserve specification, for callers.›
lemma ms_real_vec_reserve'_vcg:
  assumes rep: "real.rep s v xs"
  assumes ok: "⋀t. real.rep t v xs ⟹ unat mc ≤ unat (MsRealVec_C.capacity_C (heap_MsRealVec_C t v)) ⟹
                  lframe (real.fp s v ∪ real.blk t v) s t ⟹ fresh_in s (real.fp s v) (real.blk t v) ⟹
                  (unat mc ≤ unat (MsRealVec_C.capacity_C (heap_MsRealVec_C s v)) ⟶ t = s) ⟹ Q (Result 1) t"
  assumes fail: "Q (Result 0) s"
  shows "ms_real_vec_reserve' v mc ∙ s ⦃Q⦄"
  by (rule runs_to_weaken[OF ms_real_vec_reserve'_spec[OF rep]]) (use ok fail in auto)

lemma ms_real_vec_clear'_spec:
  assumes rep: "real.rep s v xs"
  shows "ms_real_vec_clear' v d ∙ s ⦃λr t.
     if d = 0 then real.rep t v [] ∧ real.blk t v = real.blk s v ∧ lframe (ptr_span v) s t
     else real.rep t v [] ∧ real.blk t v = {} ∧ lframe (real.fp s v) s t ∧
          (∀x ∈ real.blk s v. ¬ fst (heap_typing t x)) ∧
          (MsRealVec_C.data_C (heap_MsRealVec_C s v) ≠ NULL ⟶
             ghost'state_'' t (ptr_val (MsRealVec_C.data_C (heap_MsRealVec_C s v))) = None)⦄"
proof -
  let ?s1 = "heap_MsRealVec_C_update (λh. h(v := MsRealVec_C.size_C_update (λ_. 0) (h v))) s"
  have r1: "real.rep ?s1 v [] ∧ real.blk ?s1 v = real.blk s v ∧ real.fp ?s1 v = real.fp s v"
    using real.rep_truncate[OF rep, of ?s1 0] by simp
  have fr1: "lframe (ptr_span v) s ?s1"
    by (rule lframe_heap_MsRealVec_C_upd[where v=v]) (auto simp: fun_upd_apply)
  have fs: "⋀t. real.free_post (MsRealVec_C.data_C (heap_MsRealVec_C s v)) ?s1 t ⟹
     lframe (real.blk s v) ?s1 t ∧ heap_MsRealVec_C t v = heap_MsRealVec_C ?s1 v ∧
     IS_VALID(MsRealVec_C) t v ∧ (∀x∈real.blk s v. ¬ fst (heap_typing t x)) ∧
     (MsRealVec_C.data_C (heap_MsRealVec_C s v) ≠ NULL ⟶
        ghost'state_'' t (ptr_val (MsRealVec_C.data_C (heap_MsRealVec_C s v))) = None)"
  proof -
    fix t assume "real.free_post (MsRealVec_C.data_C (heap_MsRealVec_C s v)) ?s1 t"
    then have "real.free_post (MsRealVec_C.data_C (heap_MsRealVec_C ?s1 v)) ?s1 t" by simp
    note f = real.free_step[OF r1[THEN conjunct1] this]
    have "heap_MsRealVec_C t v = heap_MsRealVec_C ?s1 v"
      using f real.rep_disj[OF r1[THEN conjunct1]] r1 by (simp add: lframe_def heaps_agree_def Int_commute)
    then show "?thesis t" using f r1 by simp
  qed
  show ?thesis
  unfolding ms_real_vec_clear'_def fold_reals_L
  apply (runs_to_vcg (no_unsafe_hyp_subst))
  subgoal by (rule real.rep_valid[OF rep])
  subgoal using real.rep_free_pre[of ?s1 v "[]"] r1 by simp
  subgoal using real.rep_old_cells[of ?s1 v "[]"] r1 by simp
  subgoal by (auto dest!: fs)
  subgoal by (auto dest!: fs intro!: real.rep_empty[THEN conjunct1])
  subgoal by (simp add: real.blk_def)
  subgoal premises prems for p s' t
  proof -
    have fr2: "lframe (real.blk s v) ?s1 t" using fs prems by blast
    have fr3: "lframe (ptr_span v) t (heap_MsRealVec_C_update
           ((λh. h(v := MsRealVec_C.capacity_C_update (λ_. 0) (h v))) ∘ (λh. h(v := MsRealVec_C.data_C_update (λ_. NULL) (h v)))) t)"
      by (rule lframe_heap_MsRealVec_C_upd[where v=v]) (auto simp: fun_upd_apply)
    show ?thesis
      by (rule lframe_mono[OF lframe_trans[OF lframe_trans[OF fr1 fr2] fr3]]) (auto simp: real.fp_def)
  qed
  subgoal by (auto dest!: fs)
  subgoal by (auto dest!: fs)
  subgoal using r1 by simp
  subgoal using r1 by simp
  subgoal using fr1 by simp
  done
qed

section ‹‹MsWatcherVec››

interpretation watcher: vec_inst
  "λs v. MsWatcherVec_C.data_C (heap_MsWatcherVec_C s v)" "λs v. MsWatcherVec_C.size_C (heap_MsWatcherVec_C s v)"
  "λs v. MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C s v)" heap_MsWatcher_C "λq. q"
  apply unfold_locales
  subgoal by (simp add: lframe_def heaps_agree_def)
  subgoal by (erule (1) heap_MsWatcher_C_lframe)
  subgoal by (erule heap_MsWatcher_C.read_commutes)
  by simp_all

definition realloc_watchers_L :: "MsWatcher_C ptr ⇒ 64 word ⇒ (unit, MsWatcher_C ptr, lifted_globals) spec_monad" where
  "realloc_watchers_L p n ≡ exec_concrete lift_global_heap (ms_realloc_watchers' p n)"
definition free_watchers_L :: "MsWatcher_C ptr ⇒ (unit, unit, lifted_globals) spec_monad" where
  "free_watchers_L p ≡ exec_concrete lift_global_heap (ms_free_watchers' p)"

lemmas fold_watchers_L = realloc_watchers_L_def[symmetric] free_watchers_L_def[symmetric]

lemma realloc_watchers_L_vcg[runs_to_vcg]:
  "realloc_pre (ghost'state_'' s) p ⟹ old_cells (heap_typing s) p (old_size (ghost'state_'' s) p) ⟹
   Q (Result NULL) s ⟹ (⋀q t. q ≠ NULL ⟹ watcher.realloc_post p (unat n) s q t ⟹ Q (Result q) t) ⟹
   realloc_watchers_L p n ∙ s ⦃Q⦄"
  unfolding realloc_watchers_L_def ms_realloc_watchers'_def
  by (rule watcher.realloc_lifted) (auto simp: watcher.realloc_post_def)

lemma free_watchers_L_vcg[runs_to_vcg]:
  "free_pre (ghost'state_'' s) p ⟹ old_cells (heap_typing s) p (old_size (ghost'state_'' s) p) ⟹
   (⋀t. watcher.free_post p s t ⟹ Q (Result ()) t) ⟹ free_watchers_L p ∙ s ⦃Q⦄"
  unfolding free_watchers_L_def ms_free_watchers'_def by (rule watcher.free_lifted)

lemma ms_watcher_vec_init'_spec:
  "IS_VALID(MsWatcherVec_C) s v ⟹
   ms_watcher_vec_init' v ∙ s ⦃λr t. watcher.rep t v [] ∧ watcher.blk t v = {} ∧ lframe (ptr_span v) s t⦄"
  unfolding ms_watcher_vec_init'_def
  apply runs_to_vcg
    apply (simp add: watcher.rep_def watcher.blk_def)
   apply (simp add: watcher.blk_def)
  apply (rule lframe_heap_MsWatcherVec_C_upd[where v=v])
   apply (simp add: fun_upd_apply)
  apply simp
  done

lemma limit_watcher: "(if 0xFFFFFFFFFFFFFFFF div word_of_nat (size_of TYPE(MsWatcher_C)) < (0x7FFFFFFE :: 64 word)
     then 0xFFFFFFFFFFFFFFFF div word_of_nat (size_of TYPE(MsWatcher_C)) AND 0xFFFFFFFFFFFFFFFE
     else 0x7FFFFFFE) = 0x7FFFFFFE"
  by simp

lemma watcher_reserve_ok:
  assumes rep: "watcher.rep s v xs"
  assumes a: "¬ mc ≤ MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C s v)" "¬ 0x7FFFFFFE < mc"
             "¬ 0x7FFFFFFE < MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C s v)"
             "¬ 0x7FFFFFFE - MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C s v) <
                max geo (mc - MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C s v) + 1 AND 0xFFFFFFFFFFFFFFFE)"
  assumes q: "q ≠ NULL"
  assumes post: "watcher.realloc_post (MsWatcherVec_C.data_C (heap_MsWatcherVec_C s v))
     (unat (MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C s v) +
            max geo (mc - MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C s v) + 1 AND 0xFFFFFFFFFFFFFFFE))) s q t"
  defines "t' ≡ heap_MsWatcherVec_C_update
     ((λh. h(v := MsWatcherVec_C.capacity_C_update (λ_. MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C s v) +
            max geo (mc - MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C s v) + 1 AND 0xFFFFFFFFFFFFFFFE)) (h v))) ∘
      (λh. h(v := MsWatcherVec_C.data_C_update (λ_. q) (h v)))) t"
  shows "IS_VALID(MsWatcherVec_C) t v ∧ watcher.rep t' v xs ∧ unat mc ≤ unat (MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C t' v)) ∧
         lframe (watcher.fp s v ∪ watcher.blk t' v) s t' ∧ fresh_in s (watcher.fp s v) (watcher.blk t' v) ∧
         ¬ unat mc ≤ unat (MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C s v))"
proof (rule watcher.reserve_success[OF rep a q post])
  show "lframe (ptr_span v) t t'"
    unfolding t'_def by (rule lframe_heap_MsWatcherVec_C_upd[where v=v]) (auto simp: fun_upd_apply)
qed (simp_all add: t'_def)

lemma ms_watcher_vec_reserve'_spec:
  assumes rep: "watcher.rep s v xs"
  shows "ms_watcher_vec_reserve' v mc ∙ s ⦃λr t.
    (r = Result 1 ∧ watcher.rep t v xs ∧ unat mc ≤ unat (MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C t v)) ∧
       lframe (watcher.fp s v ∪ watcher.blk t v) s t ∧ fresh_in s (watcher.fp s v) (watcher.blk t v) ∧
       (unat mc ≤ unat (MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C s v)) ⟶ t = s)) ∨
    (r = Result 0 ∧ t = s)⦄"
  unfolding ms_watcher_vec_reserve'_def fold_watchers_L if_less_max limit_watcher
  apply (runs_to_vcg (no_unsafe_hyp_subst))
  subgoal by (rule watcher.rep_valid[OF rep])
  subgoal by (rule rep)
  subgoal by (simp add: word_le_nat_alt)
  subgoal by (auto simp: fresh_in_def watcher.fp_def)
  subgoal by (rule watcher.rep_realloc_pre[OF rep])
  subgoal by (rule watcher.rep_old_cells[OF rep])
  subgoal premises p using watcher_reserve_ok[OF rep p(1-3,8) p(13,14)] by simp
  subgoal premises p using watcher_reserve_ok[OF rep p(1-3,8) p(13,14)] by simp
  subgoal premises p using watcher_reserve_ok[OF rep p(1-3,8) p(13,14)] by simp
  subgoal premises p using watcher_reserve_ok[OF rep p(1-3,8) p(13,14)] by simp
  subgoal premises p using watcher_reserve_ok[OF rep p(1-3,8) p(13,14)] by simp
  subgoal premises p using watcher_reserve_ok[OF rep p(1-3,8) p(13,14)] p(15) by simp
  done

text ‹‹runs_to_vcg›-style form of the reserve specification, for callers.›
lemma ms_watcher_vec_reserve'_vcg:
  assumes rep: "watcher.rep s v xs"
  assumes ok: "⋀t. watcher.rep t v xs ⟹ unat mc ≤ unat (MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C t v)) ⟹
                  lframe (watcher.fp s v ∪ watcher.blk t v) s t ⟹ fresh_in s (watcher.fp s v) (watcher.blk t v) ⟹
                  (unat mc ≤ unat (MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C s v)) ⟶ t = s) ⟹ Q (Result 1) t"
  assumes fail: "Q (Result 0) s"
  shows "ms_watcher_vec_reserve' v mc ∙ s ⦃Q⦄"
  by (rule runs_to_weaken[OF ms_watcher_vec_reserve'_spec[OF rep]]) (use ok fail in auto)

lemma watcher_push_ok:
  fixes y :: "MsWatcher_C"
  assumes rep: "watcher.rep t v xs" and lt: "Suc (length xs) ≤ unat (MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C t v))"
  assumes fr0: "lframe (watcher.fp s v ∪ watcher.blk t v) s t" and fresh0: "fresh_in s (watcher.fp s v) (watcher.blk t v)"
  defines "c ≡ MsWatcherVec_C.data_C (heap_MsWatcherVec_C t v) +⇩p uint (MsWatcherVec_C.size_C (heap_MsWatcherVec_C t v))"
  defines "t2 ≡ heap_MsWatcherVec_C_update (λa. a(v := MsWatcherVec_C.size_C_update (λa. a + 1) (a v)))
                  (heap_MsWatcher_C_map c (λ_. y) t)"
  shows "IS_VALID(MsWatcher_C) t c ∧ watcher.rep t2 v (xs @ [y]) ∧
         lframe (watcher.fp s v ∪ watcher.blk t2 v) s t2 ∧ fresh_in s (watcher.fp s v) (watcher.blk t2 v)"
proof -
  let ?d = "MsWatcherVec_C.data_C (heap_MsWatcherVec_C t v)"
  let ?cap = "unat (MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C t v))"
  have len: "length xs = unat (MsWatcherVec_C.size_C (heap_MsWatcherVec_C t v))" by (rule watcher.rep_len[OF rep])
  have c: "c = ?d +⇩p int (length xs)" by (simp add: c_def len)
  have su: "unat (MsWatcherVec_C.size_C (heap_MsWatcherVec_C t v) + 1) = Suc (length xs)"
    using lt len watcher.rep_bound[OF rep] unat_lt2p[of "MsWatcherVec_C.capacity_C (heap_MsWatcherVec_C t v)"]
    by (subst unat_add_lem[THEN iffD1]) simp_all
  have valid: "IS_VALID(MsWatcher_C) t c" using watcher.rep_cell_valid[OF rep, of "length xs"] lt c by simp
  have fm: "lframe (ptr_span c) t (heap_MsWatcher_C_map c (λ_. y) t)" by (rule lframe_heap_MsWatcher_C_map0)
  have other: "heap_MsWatcher_C (heap_MsWatcher_C_map c (λ_. y) t) (?d +⇩p int j) = heap_MsWatcher_C t (?d +⇩p int j)"
    if j: "j < length xs" for j
  proof (rule heap_MsWatcher_C_lframe[OF fm])
    show "ptr_span (?d +⇩p int j) ∩ ptr_span c = {}"
      using root_cells_disj[OF watcher.rep_cells[OF rep] watcher.rep_bound[OF rep], of j "length xs"] j lt c
      by simp
  qed
  have r: "watcher.rep t2 v (xs @ [y]) ∧ watcher.blk t2 v = watcher.blk t v ∧ watcher.fp t2 v = watcher.fp t v"
    by (rule watcher.rep_append[OF rep])
       (use lt su other in ‹auto simp: t2_def c heap_MsWatcher_C.read_write_same›)
  have f1: "lframe (watcher.blk t v) t (heap_MsWatcher_C_map c (λ_. y) t)"
    by (rule lframe_heap_MsWatcher_C_map) (use watcher.rep_cell_span[of "length xs" t v] lt c in auto)
  have f2: "lframe (ptr_span v) (heap_MsWatcher_C_map c (λ_. y) t) t2"
    unfolding t2_def by (rule lframe_heap_MsWatcherVec_C_upd[where v=v]) (auto simp: fun_upd_apply)
  have "lframe (watcher.fp s v ∪ watcher.blk t2 v) s t2"
    by (rule lframe_mono[OF lframe_trans[OF fr0 lframe_trans[OF f1 f2]]]) (use r in ‹auto simp: watcher.fp_def›)
  then show ?thesis using valid r fresh0 by simp
qed

lemma ms_watcher_vec_push'_spec:
  assumes rep: "watcher.rep s v xs"
  shows "ms_watcher_vec_push' v x ∙ s ⦃λr t.
     (r = Result 1 ∧ watcher.rep t v (xs @ [x]) ∧
        lframe (watcher.fp s v ∪ watcher.blk t v) s t ∧ fresh_in s (watcher.fp s v) (watcher.blk t v)) ∨
     (r = Result 0 ∧ t = s)⦄"
proof -
  have su: "¬ 0x7FFFFFFE ≤ MsWatcherVec_C.size_C (heap_MsWatcherVec_C s v) ⟹
            unat (MsWatcherVec_C.size_C (heap_MsWatcherVec_C s v) + 1) = Suc (length xs)"
    using watcher.rep_len[OF rep] unat_plus1_small[of "MsWatcherVec_C.size_C (heap_MsWatcherVec_C s v)"]
    by (simp add: word_le_nat_alt)
  show ?thesis
  unfolding ms_watcher_vec_push'_def
  supply ms_watcher_vec_reserve'_vcg[where xs=xs, runs_to_vcg]
  apply (runs_to_vcg (no_unsafe_hyp_subst))
  subgoal by (rule watcher.rep_valid[OF rep])
  subgoal by (rule rep)
  subgoal for _ _ ta by (rule watcher.rep_valid)
  subgoal premises p for _ _ ta using watcher_push_ok[OF p(4) _ p(6) p(7)] p(5) su[OF p(1)] by simp
  subgoal premises p for _ _ ta using watcher_push_ok[OF p(4) _ p(6) p(7)] p(5) su[OF p(1)] by simp
  subgoal premises p for _ _ ta using watcher_push_ok[OF p(4) _ p(6) p(7)] p(5) su[OF p(1)] by simp
  subgoal premises p for _ _ ta using watcher_push_ok[OF p(4) _ p(6) p(7)] p(5) su[OF p(1)] by simp
  done
qed

lemma ms_watcher_vec_clear'_spec:
  assumes rep: "watcher.rep s v xs"
  shows "ms_watcher_vec_clear' v d ∙ s ⦃λr t.
     if d = 0 then watcher.rep t v [] ∧ watcher.blk t v = watcher.blk s v ∧ lframe (ptr_span v) s t
     else watcher.rep t v [] ∧ watcher.blk t v = {} ∧ lframe (watcher.fp s v) s t ∧
          (∀x ∈ watcher.blk s v. ¬ fst (heap_typing t x)) ∧
          (MsWatcherVec_C.data_C (heap_MsWatcherVec_C s v) ≠ NULL ⟶
             ghost'state_'' t (ptr_val (MsWatcherVec_C.data_C (heap_MsWatcherVec_C s v))) = None)⦄"
proof -
  let ?s1 = "heap_MsWatcherVec_C_update (λh. h(v := MsWatcherVec_C.size_C_update (λ_. 0) (h v))) s"
  have r1: "watcher.rep ?s1 v [] ∧ watcher.blk ?s1 v = watcher.blk s v ∧ watcher.fp ?s1 v = watcher.fp s v"
    using watcher.rep_truncate[OF rep, of ?s1 0] by simp
  have fr1: "lframe (ptr_span v) s ?s1"
    by (rule lframe_heap_MsWatcherVec_C_upd[where v=v]) (auto simp: fun_upd_apply)
  have fs: "⋀t. watcher.free_post (MsWatcherVec_C.data_C (heap_MsWatcherVec_C s v)) ?s1 t ⟹
     lframe (watcher.blk s v) ?s1 t ∧ heap_MsWatcherVec_C t v = heap_MsWatcherVec_C ?s1 v ∧
     IS_VALID(MsWatcherVec_C) t v ∧ (∀x∈watcher.blk s v. ¬ fst (heap_typing t x)) ∧
     (MsWatcherVec_C.data_C (heap_MsWatcherVec_C s v) ≠ NULL ⟶
        ghost'state_'' t (ptr_val (MsWatcherVec_C.data_C (heap_MsWatcherVec_C s v))) = None)"
  proof -
    fix t assume "watcher.free_post (MsWatcherVec_C.data_C (heap_MsWatcherVec_C s v)) ?s1 t"
    then have "watcher.free_post (MsWatcherVec_C.data_C (heap_MsWatcherVec_C ?s1 v)) ?s1 t" by simp
    note f = watcher.free_step[OF r1[THEN conjunct1] this]
    have "heap_MsWatcherVec_C t v = heap_MsWatcherVec_C ?s1 v"
      using f watcher.rep_disj[OF r1[THEN conjunct1]] r1 by (simp add: lframe_def heaps_agree_def Int_commute)
    then show "?thesis t" using f r1 by simp
  qed
  show ?thesis
  unfolding ms_watcher_vec_clear'_def fold_watchers_L
  apply (runs_to_vcg (no_unsafe_hyp_subst))
  subgoal by (rule watcher.rep_valid[OF rep])
  subgoal using watcher.rep_free_pre[of ?s1 v "[]"] r1 by simp
  subgoal using watcher.rep_old_cells[of ?s1 v "[]"] r1 by simp
  subgoal by (auto dest!: fs)
  subgoal by (auto dest!: fs intro!: watcher.rep_empty[THEN conjunct1])
  subgoal by (simp add: watcher.blk_def)
  subgoal premises prems for p s' t
  proof -
    have fr2: "lframe (watcher.blk s v) ?s1 t" using fs prems by blast
    have fr3: "lframe (ptr_span v) t (heap_MsWatcherVec_C_update
           ((λh. h(v := MsWatcherVec_C.capacity_C_update (λ_. 0) (h v))) ∘ (λh. h(v := MsWatcherVec_C.data_C_update (λ_. NULL) (h v)))) t)"
      by (rule lframe_heap_MsWatcherVec_C_upd[where v=v]) (auto simp: fun_upd_apply)
    show ?thesis
      by (rule lframe_mono[OF lframe_trans[OF lframe_trans[OF fr1 fr2] fr3]]) (auto simp: watcher.fp_def)
  qed
  subgoal by (auto dest!: fs)
  subgoal by (auto dest!: fs)
  subgoal using r1 by simp
  subgoal using r1 by simp
  subgoal using fr1 by simp
  done
qed


section ‹‹MsWatchListVec››

text ‹The struct heap of ‹MsWatchListVec_C› is derived (its ‹data› field is
  addressable) and updated through ‹heap_MsWatchListVec_C_map›; its cells are
  ‹MsWatchList_C› objects, whose heap is derived as well (‹entries› is
  addressable) and contains an ‹MsWatcherVec›.›
interpretation wlist: vec_inst
  "λs v. MsWatchListVec_C.data_C (heap_MsWatchListVec_C s v)" "λs v. MsWatchListVec_C.size_C (heap_MsWatchListVec_C s v)"
  "λs v. MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C s v)" heap_MsWatchList_C "λq. q"
  apply unfold_locales
  subgoal by (simp add: heap_MsWatchListVec_C_lframe)
  subgoal by (erule (1) heap_MsWatchList_C_lframe)
  subgoal by (erule heap_MsWatchList_C.read_commutes)
  by simp_all

definition realloc_watch_lists_L :: "MsWatchList_C ptr ⇒ 64 word ⇒ (unit, MsWatchList_C ptr, lifted_globals) spec_monad" where
  "realloc_watch_lists_L p n ≡ exec_concrete lift_global_heap (ms_realloc_watch_lists' p n)"
definition free_watch_lists_L :: "MsWatchList_C ptr ⇒ (unit, unit, lifted_globals) spec_monad" where
  "free_watch_lists_L p ≡ exec_concrete lift_global_heap (ms_free_watch_lists' p)"

lemmas fold_watch_lists_L = realloc_watch_lists_L_def[symmetric] free_watch_lists_L_def[symmetric]

lemma realloc_watch_lists_L_vcg[runs_to_vcg]:
  "realloc_pre (ghost'state_'' s) p ⟹ old_cells (heap_typing s) p (old_size (ghost'state_'' s) p) ⟹
   Q (Result NULL) s ⟹ (⋀q t. q ≠ NULL ⟹ wlist.realloc_post p (unat n) s q t ⟹ Q (Result q) t) ⟹
   realloc_watch_lists_L p n ∙ s ⦃Q⦄"
  unfolding realloc_watch_lists_L_def ms_realloc_watch_lists'_def
  by (rule wlist.realloc_lifted) (auto simp: wlist.realloc_post_def)

lemma free_watch_lists_L_vcg[runs_to_vcg]:
  "free_pre (ghost'state_'' s) p ⟹ old_cells (heap_typing s) p (old_size (ghost'state_'' s) p) ⟹
   (⋀t. wlist.free_post p s t ⟹ Q (Result ()) t) ⟹ free_watch_lists_L p ∙ s ⦃Q⦄"
  unfolding free_watch_lists_L_def ms_free_watch_lists'_def by (rule wlist.free_lifted)

lemma lframe_wlvec_map2:
  "lframe (ptr_span v) s (heap_MsWatchListVec_C_map v g (heap_MsWatchListVec_C_map v f s))"
  by (rule lframe_mono[OF lframe_trans[OF lframe_heap_MsWatchListVec_C_map0 lframe_heap_MsWatchListVec_C_map0]]) simp

lemma lframe_wlvec_map3:
  "lframe (ptr_span v) s (heap_MsWatchListVec_C_map v h (heap_MsWatchListVec_C_map v g (heap_MsWatchListVec_C_map v f s)))"
  by (rule lframe_mono[OF lframe_trans[OF lframe_wlvec_map2 lframe_heap_MsWatchListVec_C_map0]]) simp

lemma ms_watch_list_vec_init'_spec:
  "IS_VALID(MsWatchListVec_C) s v ⟹
   ms_watch_list_vec_init' v ∙ s ⦃λr t. wlist.rep t v [] ∧ wlist.blk t v = {} ∧ lframe (ptr_span v) s t⦄"
  unfolding ms_watch_list_vec_init'_def
  apply runs_to_vcg
    apply (simp add: wlist.rep_def wlist.blk_def heap_MsWatchListVec_C.read_write_same)
   apply (simp add: wlist.blk_def heap_MsWatchListVec_C.read_write_same)
  apply (rule lframe_heap_MsWatchListVec_C_map[where p=v])
  apply simp
  done

lemma limit_wlist: "(if 0xFFFFFFFFFFFFFFFF div word_of_nat (size_of TYPE(MsWatchList_C)) < (0x7FFFFFFE :: 64 word)
     then 0xFFFFFFFFFFFFFFFF div word_of_nat (size_of TYPE(MsWatchList_C)) AND 0xFFFFFFFFFFFFFFFE
     else 0x7FFFFFFE) = 0x7FFFFFFE"
  by simp

lemma wlist_reserve_ok:
  assumes rep: "wlist.rep s v xs"
  assumes a: "¬ mc ≤ MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C s v)" "¬ 0x7FFFFFFE < mc"
             "¬ 0x7FFFFFFE < MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C s v)"
             "¬ 0x7FFFFFFE - MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C s v) <
                max geo (mc - MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C s v) + 1 AND 0xFFFFFFFFFFFFFFFE)"
  assumes q: "q ≠ NULL"
  assumes post: "wlist.realloc_post (MsWatchListVec_C.data_C (heap_MsWatchListVec_C s v))
     (unat (MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C s v) +
            max geo (mc - MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C s v) + 1 AND 0xFFFFFFFFFFFFFFFE))) s q t"
  defines "t1 ≡ heap_MsWatchListVec_C_map v (λ_. MsWatchListVec_C.data_C_update (λ_. q) (heap_MsWatchListVec_C t v)) t"
  defines "t' ≡ heap_MsWatchListVec_C_map v (λ_. MsWatchListVec_C.capacity_C_update
     (λ_. MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C s v) +
            max geo (mc - MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C s v) + 1 AND 0xFFFFFFFFFFFFFFFE))
     (heap_MsWatchListVec_C t1 v)) t1"
  shows "IS_VALID(MsWatchListVec_C) t v ∧ wlist.rep t' v xs ∧
         unat mc ≤ unat (MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C t' v)) ∧
         lframe (wlist.fp s v ∪ wlist.blk t' v) s t' ∧ fresh_in s (wlist.fp s v) (wlist.blk t' v) ∧
         ¬ unat mc ≤ unat (MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C s v))"
proof (rule wlist.reserve_success[OF rep a q post])
  show "lframe (ptr_span v) t t'" unfolding t'_def t1_def by (rule lframe_wlvec_map2)
qed (simp_all add: t'_def t1_def heap_MsWatchListVec_C.read_write_same)

lemma ms_watch_list_vec_reserve'_spec:
  assumes rep: "wlist.rep s v xs"
  shows "ms_watch_list_vec_reserve' v mc ∙ s ⦃λr t.
    (r = Result 1 ∧ wlist.rep t v xs ∧ unat mc ≤ unat (MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C t v)) ∧
       lframe (wlist.fp s v ∪ wlist.blk t v) s t ∧ fresh_in s (wlist.fp s v) (wlist.blk t v) ∧
       (unat mc ≤ unat (MsWatchListVec_C.capacity_C (heap_MsWatchListVec_C s v)) ⟶ t = s)) ∨
    (r = Result 0 ∧ t = s)⦄"
  unfolding ms_watch_list_vec_reserve'_def fold_watch_lists_L if_less_max limit_wlist
  apply (runs_to_vcg (no_unsafe_hyp_subst))
  subgoal by (rule wlist.rep_valid[OF rep])
  subgoal by (rule rep)
  subgoal by (simp add: word_le_nat_alt)
  subgoal by (auto simp: fresh_in_def wlist.fp_def)
  subgoal by (rule wlist.rep_realloc_pre[OF rep])
  subgoal by (rule wlist.rep_old_cells[OF rep])
  subgoal premises p using wlist_reserve_ok[OF rep p(1-3,8) p(13,14)] by simp
  subgoal premises p using wlist_reserve_ok[OF rep p(1-3,8) p(13,14)] by simp
  subgoal premises p using wlist_reserve_ok[OF rep p(1-3,8) p(13,14)] by simp
  subgoal premises p using wlist_reserve_ok[OF rep p(1-3,8) p(13,14)] by simp
  subgoal premises p using wlist_reserve_ok[OF rep p(1-3,8) p(13,14)] by simp
  subgoal premises p using wlist_reserve_ok[OF rep p(1-3,8) p(13,14)] p(15) by simp
  done

lemma ms_watch_list_vec_clear'_spec:
  assumes rep: "wlist.rep s v xs"
  shows "ms_watch_list_vec_clear' v d ∙ s ⦃λr t.
     if d = 0 then wlist.rep t v [] ∧ wlist.blk t v = wlist.blk s v ∧ lframe (ptr_span v) s t
     else wlist.rep t v [] ∧ wlist.blk t v = {} ∧ lframe (wlist.fp s v) s t ∧
          (∀x ∈ wlist.blk s v. ¬ fst (heap_typing t x)) ∧
          (MsWatchListVec_C.data_C (heap_MsWatchListVec_C s v) ≠ NULL ⟶
             ghost'state_'' t (ptr_val (MsWatchListVec_C.data_C (heap_MsWatchListVec_C s v))) = None)⦄"
proof -
  let ?s1 = "heap_MsWatchListVec_C_map v (λ_. MsWatchListVec_C.size_C_update (λ_. 0) (heap_MsWatchListVec_C s v)) s"
  have r1: "wlist.rep ?s1 v [] ∧ wlist.blk ?s1 v = wlist.blk s v ∧ wlist.fp ?s1 v = wlist.fp s v"
    using wlist.rep_truncate[OF rep, of ?s1 0] by (simp add: heap_MsWatchListVec_C.read_write_same)
  have fr1: "lframe (ptr_span v) s ?s1" by (rule lframe_heap_MsWatchListVec_C_map0)
  have fs: "⋀t. wlist.free_post (MsWatchListVec_C.data_C (heap_MsWatchListVec_C ?s1 v)) ?s1 t ⟹
     lframe (wlist.blk s v) ?s1 t ∧ heap_MsWatchListVec_C t v = heap_MsWatchListVec_C ?s1 v ∧
     IS_VALID(MsWatchListVec_C) t v ∧ (∀x∈wlist.blk s v. ¬ fst (heap_typing t x)) ∧
     (MsWatchListVec_C.data_C (heap_MsWatchListVec_C s v) ≠ NULL ⟶
        ghost'state_'' t (ptr_val (MsWatchListVec_C.data_C (heap_MsWatchListVec_C s v))) = None)"
  proof -
    fix t assume "wlist.free_post (MsWatchListVec_C.data_C (heap_MsWatchListVec_C ?s1 v)) ?s1 t"
    note f = wlist.free_step[OF r1[THEN conjunct1] this]
    have dj: "ptr_span v ∩ wlist.blk ?s1 v = {}" by (rule wlist.rep_disj[OF r1[THEN conjunct1]])
    have "heap_MsWatchListVec_C t v = heap_MsWatchListVec_C ?s1 v"
      by (rule heap_MsWatchListVec_C_lframe[OF f[THEN conjunct1]]) (use dj in blast)
    then show "?thesis t" using f r1 by (simp add: heap_MsWatchListVec_C.read_write_same)
  qed
  show ?thesis
  unfolding ms_watch_list_vec_clear'_def fold_watch_lists_L
  apply (runs_to_vcg (no_unsafe_hyp_subst))
  subgoal by (rule wlist.rep_valid[OF rep])
  subgoal using wlist.rep_free_pre[of ?s1 v "[]"] r1 by (simp add: heap_MsWatchListVec_C.read_write_same)
  subgoal using wlist.rep_old_cells[of ?s1 v "[]"] r1 by (simp add: heap_MsWatchListVec_C.read_write_same)
  subgoal by (auto dest!: fs)
  subgoal apply (drule fs) by (auto intro!: wlist.rep_empty[THEN conjunct1] simp: heap_MsWatchListVec_C.read_write_same)
  subgoal by (simp add: wlist.blk_def heap_MsWatchListVec_C.read_write_same)
  subgoal premises prems for p s' t
  proof -
    have fr2: "lframe (wlist.blk s v) ?s1 t" using fs prems by blast
    show ?thesis
      by (rule lframe_mono[OF lframe_trans[OF lframe_trans[OF fr1 fr2] lframe_heap_MsWatchListVec_C_map0]]) (auto simp: wlist.fp_def)
  qed
  subgoal by (auto dest!: fs)
  subgoal by (auto dest!: fs)
  subgoal using r1 by simp
  subgoal using r1 by simp
  subgoal using fr1 by simp
  done
qed


section ‹Several vectors: preservation of disjoint vectors›

text ‹Stated inside the locale, so that the preserved vector ‹w› may be of any
  of the five vector types (each interpretation gets its copy, e.g.
  ‹cref.ms_vec_push'_other›: a ‹MsCRefVec› disjoint from an ‹MsIntVec› survives
  ‹ms_vec_push'›).›

context vec_inst
begin
lemma ms_vec_reserve'_other:
  assumes rv: "int.rep s v xs" and rw: "rep s w ys" and dis: "int.fp s v ∩ fp s w = {}"
  shows "ms_vec_reserve' v mc ∙ s ⦃λr t. rep t w ys ∧ fp t w = fp s w ∧ int.fp t v ∩ fp t w = {}⦄"
proof -
  have sv: "ptr_span v ⊆ int.fp s v" by (simp add: int.fp_def)
  show ?thesis
    apply (rule runs_to_weaken[OF ms_vec_reserve'_spec[OF rv, of mc]])
    apply (elim disjE conjE)
     apply (frule (1) rep_frame_fresh[OF rw _ _ dis])
    using sv rw dis by (auto simp: int.fp_def)
qed

lemma ms_vec_clear'_other:
  assumes rv: "int.rep s v xs" and rw: "rep s w ys" and dis: "int.fp s v ∩ fp s w = {}"
  shows "ms_vec_clear' v d ∙ s ⦃λr t. rep t w ys ∧ fp t w = fp s w⦄"
proof -
  have sv: "ptr_span v ⊆ int.fp s v" by (simp add: int.fp_def)
  show ?thesis
    apply (rule runs_to_weaken[OF ms_vec_clear'_spec[OF rv, of d]])
    apply (simp split: if_splits)
     apply (elim conjE)
     apply (drule rep_frame[OF rw]; use sv dis in ‹auto simp: Int_commute›)
    apply (elim conjE)
    apply (drule rep_frame[OF rw]; use dis in ‹auto simp: Int_commute›)
    done
qed

lemma ms_vec_push'_other:
  assumes rv: "int.rep s v xs" and rw: "rep s w ys" and dis: "int.fp s v ∩ fp s w = {}"
  shows "ms_vec_push' v x ∙ s ⦃λr t. rep t w ys ∧ fp t w = fp s w ∧ int.fp t v ∩ fp t w = {}⦄"
proof -
  have sv: "ptr_span v ⊆ int.fp s v" by (simp add: int.fp_def)
  show ?thesis
    apply (rule runs_to_weaken[OF ms_vec_push'_spec[OF rv, of x]])
    apply (elim disjE conjE)
     apply (frule (1) rep_frame_fresh[OF rw _ _ dis])
    using sv rw dis by (auto simp: int.fp_def)
qed

lemma ms_cref_vec_reserve'_other:
  assumes rv: "cref.rep s v xs" and rw: "rep s w ys" and dis: "cref.fp s v ∩ fp s w = {}"
  shows "ms_cref_vec_reserve' v mc ∙ s ⦃λr t. rep t w ys ∧ fp t w = fp s w ∧ cref.fp t v ∩ fp t w = {}⦄"
proof -
  have sv: "ptr_span v ⊆ cref.fp s v" by (simp add: cref.fp_def)
  show ?thesis
    apply (rule runs_to_weaken[OF ms_cref_vec_reserve'_spec[OF rv, of mc]])
    apply (elim disjE conjE)
     apply (frule (1) rep_frame_fresh[OF rw _ _ dis])
    using sv rw dis by (auto simp: cref.fp_def)
qed

lemma ms_cref_vec_clear'_other:
  assumes rv: "cref.rep s v xs" and rw: "rep s w ys" and dis: "cref.fp s v ∩ fp s w = {}"
  shows "ms_cref_vec_clear' v d ∙ s ⦃λr t. rep t w ys ∧ fp t w = fp s w⦄"
proof -
  have sv: "ptr_span v ⊆ cref.fp s v" by (simp add: cref.fp_def)
  show ?thesis
    apply (rule runs_to_weaken[OF ms_cref_vec_clear'_spec[OF rv, of d]])
    apply (simp split: if_splits)
     apply (elim conjE)
     apply (drule rep_frame[OF rw]; use sv dis in ‹auto simp: Int_commute›)
    apply (elim conjE)
    apply (drule rep_frame[OF rw]; use dis in ‹auto simp: Int_commute›)
    done
qed

lemma ms_cref_vec_push'_other:
  assumes rv: "cref.rep s v xs" and rw: "rep s w ys" and dis: "cref.fp s v ∩ fp s w = {}"
  shows "ms_cref_vec_push' v x ∙ s ⦃λr t. rep t w ys ∧ fp t w = fp s w ∧ cref.fp t v ∩ fp t w = {}⦄"
proof -
  have sv: "ptr_span v ⊆ cref.fp s v" by (simp add: cref.fp_def)
  show ?thesis
    apply (rule runs_to_weaken[OF ms_cref_vec_push'_spec[OF rv, of x]])
    apply (elim disjE conjE)
     apply (frule (1) rep_frame_fresh[OF rw _ _ dis])
    using sv rw dis by (auto simp: cref.fp_def)
qed

lemma ms_real_vec_reserve'_other:
  assumes rv: "real.rep s v xs" and rw: "rep s w ys" and dis: "real.fp s v ∩ fp s w = {}"
  shows "ms_real_vec_reserve' v mc ∙ s ⦃λr t. rep t w ys ∧ fp t w = fp s w ∧ real.fp t v ∩ fp t w = {}⦄"
proof -
  have sv: "ptr_span v ⊆ real.fp s v" by (simp add: real.fp_def)
  show ?thesis
    apply (rule runs_to_weaken[OF ms_real_vec_reserve'_spec[OF rv, of mc]])
    apply (elim disjE conjE)
     apply (frule (1) rep_frame_fresh[OF rw _ _ dis])
    using sv rw dis by (auto simp: real.fp_def)
qed

lemma ms_real_vec_clear'_other:
  assumes rv: "real.rep s v xs" and rw: "rep s w ys" and dis: "real.fp s v ∩ fp s w = {}"
  shows "ms_real_vec_clear' v d ∙ s ⦃λr t. rep t w ys ∧ fp t w = fp s w⦄"
proof -
  have sv: "ptr_span v ⊆ real.fp s v" by (simp add: real.fp_def)
  show ?thesis
    apply (rule runs_to_weaken[OF ms_real_vec_clear'_spec[OF rv, of d]])
    apply (simp split: if_splits)
     apply (elim conjE)
     apply (drule rep_frame[OF rw]; use sv dis in ‹auto simp: Int_commute›)
    apply (elim conjE)
    apply (drule rep_frame[OF rw]; use dis in ‹auto simp: Int_commute›)
    done
qed

lemma ms_watcher_vec_reserve'_other:
  assumes rv: "watcher.rep s v xs" and rw: "rep s w ys" and dis: "watcher.fp s v ∩ fp s w = {}"
  shows "ms_watcher_vec_reserve' v mc ∙ s ⦃λr t. rep t w ys ∧ fp t w = fp s w ∧ watcher.fp t v ∩ fp t w = {}⦄"
proof -
  have sv: "ptr_span v ⊆ watcher.fp s v" by (simp add: watcher.fp_def)
  show ?thesis
    apply (rule runs_to_weaken[OF ms_watcher_vec_reserve'_spec[OF rv, of mc]])
    apply (elim disjE conjE)
     apply (frule (1) rep_frame_fresh[OF rw _ _ dis])
    using sv rw dis by (auto simp: watcher.fp_def)
qed

lemma ms_watcher_vec_clear'_other:
  assumes rv: "watcher.rep s v xs" and rw: "rep s w ys" and dis: "watcher.fp s v ∩ fp s w = {}"
  shows "ms_watcher_vec_clear' v d ∙ s ⦃λr t. rep t w ys ∧ fp t w = fp s w⦄"
proof -
  have sv: "ptr_span v ⊆ watcher.fp s v" by (simp add: watcher.fp_def)
  show ?thesis
    apply (rule runs_to_weaken[OF ms_watcher_vec_clear'_spec[OF rv, of d]])
    apply (simp split: if_splits)
     apply (elim conjE)
     apply (drule rep_frame[OF rw]; use sv dis in ‹auto simp: Int_commute›)
    apply (elim conjE)
    apply (drule rep_frame[OF rw]; use dis in ‹auto simp: Int_commute›)
    done
qed

lemma ms_watcher_vec_push'_other:
  assumes rv: "watcher.rep s v xs" and rw: "rep s w ys" and dis: "watcher.fp s v ∩ fp s w = {}"
  shows "ms_watcher_vec_push' v x ∙ s ⦃λr t. rep t w ys ∧ fp t w = fp s w ∧ watcher.fp t v ∩ fp t w = {}⦄"
proof -
  have sv: "ptr_span v ⊆ watcher.fp s v" by (simp add: watcher.fp_def)
  show ?thesis
    apply (rule runs_to_weaken[OF ms_watcher_vec_push'_spec[OF rv, of x]])
    apply (elim disjE conjE)
     apply (frule (1) rep_frame_fresh[OF rw _ _ dis])
    using sv rw dis by (auto simp: watcher.fp_def)
qed

lemma ms_watch_list_vec_reserve'_other:
  assumes rv: "wlist.rep s v xs" and rw: "rep s w ys" and dis: "wlist.fp s v ∩ fp s w = {}"
  shows "ms_watch_list_vec_reserve' v mc ∙ s ⦃λr t. rep t w ys ∧ fp t w = fp s w ∧ wlist.fp t v ∩ fp t w = {}⦄"
proof -
  have sv: "ptr_span v ⊆ wlist.fp s v" by (simp add: wlist.fp_def)
  show ?thesis
    apply (rule runs_to_weaken[OF ms_watch_list_vec_reserve'_spec[OF rv, of mc]])
    apply (elim disjE conjE)
     apply (frule (1) rep_frame_fresh[OF rw _ _ dis])
    using sv rw dis by (auto simp: wlist.fp_def)
qed

lemma ms_watch_list_vec_clear'_other:
  assumes rv: "wlist.rep s v xs" and rw: "rep s w ys" and dis: "wlist.fp s v ∩ fp s w = {}"
  shows "ms_watch_list_vec_clear' v d ∙ s ⦃λr t. rep t w ys ∧ fp t w = fp s w⦄"
proof -
  have sv: "ptr_span v ⊆ wlist.fp s v" by (simp add: wlist.fp_def)
  show ?thesis
    apply (rule runs_to_weaken[OF ms_watch_list_vec_clear'_spec[OF rv, of d]])
    apply (simp split: if_splits)
     apply (elim conjE)
     apply (drule rep_frame[OF rw]; use sv dis in ‹auto simp: Int_commute›)
    apply (elim conjE)
    apply (drule rep_frame[OF rw]; use dis in ‹auto simp: Int_commute›)
    done
qed

end


end
