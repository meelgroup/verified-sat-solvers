(* Order heap representation (isabelle/INVARIANTS.md 1.6, 3.0.4, 3.2.1).
   heap_rep relates an MsHeap struct to the pair (HS, IX) of its heap and
   reverse-index vectors and requires Solver_State.heap_keys_ok; the heap
   ORDER is not part of it (Stage A, INVARIANTS.md 1.6).  The comparator
   call heap->less(context, x, y) resolves (closed world, Core_Abs.thy) to
   solver_var_order'; heap_cmp_ok is the explicit hypothesis linking the
   comparator fields to it (finding D9). *)
theory Heap_Rep
  imports Vectors_Extra "../theories/Solver_State" "HOL-Library.Multiset"
begin

section ‹Pure lemmas on ‹heap_keys_ok››

text ‹Invariant of both percolation loops: ‹H› with ‹x› written into the hole
  at ‹i› is a permutation of ‹HS›; every position except the hole is indexed
  correctly; absent keys stay at ‹-1›.›
definition perc_inv :: "int list ⇒ int list ⇒ int ⇒ int list ⇒ int list ⇒ nat ⇒ bool" where
  "perc_inv HS IX0 x H IXc i ≡
     length H = length HS ∧ length IXc = length IX0 ∧ i < length H ∧
     distinct (H[i := x]) ∧ set (H[i := x]) = set HS ∧
     (∀k∈set HS. 0 ≤ k ∧ nat k < length IX0) ∧
     (∀k<length H. k ≠ i ⟶ IXc ! nat (H ! k) = int k) ∧
     (∀k<length IXc. int k ∉ set HS ⟶ IXc ! k = -1)"

lemma perc_inv_init:
  assumes "heap_keys_ok HS IX" "i < length HS"
  shows "perc_inv HS IX (HS ! i) HS IX i"
proof -
  have "∀k<length HS. k ≠ i ⟶ IX ! nat (HS ! k) = int k"
  proof (intro allI impI)
    fix k assume k: "k < length HS" "k ≠ i"
    have m: "HS ! k ∈ set HS" using k by simp
    then have b: "0 ≤ HS ! k" "nat (HS ! k) < length IX" using assms(1) by (auto simp: heap_keys_ok_def)
    then have "0 ≤ IX ! nat (HS ! k) ∧ nat (IX ! nat (HS ! k)) < length HS ∧ HS ! nat (IX ! nat (HS ! k)) = HS ! k"
      using assms(1) m unfolding heap_keys_ok_def by (metis nat_0_le)
    then show "IX ! nat (HS ! k) = int k"
      using assms(1) k by (metis distinct_conv_nth heap_keys_ok_def int_nat_eq nat_0_le)
  qed
  then show ?thesis using assms by (auto simp: perc_inv_def heap_keys_ok_def)
qed

lemma perc_inv_step:
  assumes inv: "perc_inv HS IX0 x H IXc i" and j: "j < length H" "j ≠ i"
  shows "perc_inv HS IX0 x (H[i := H ! j]) (IXc[nat (H ! j) := int i]) j"
proof -
  let ?G = "H[i := x]"
  have len: "length H = length HS" "length IXc = length IX0" "i < length H" using inv by (auto simp: perc_inv_def)
  have d: "distinct ?G" and st: "set ?G = set HS" using inv by (auto simp: perc_inv_def)
  have Gj: "?G ! j = H ! j" using j by simp
  have Gi: "?G ! i = x" using len by simp
  have sw: "(H[i := H ! j])[j := x] = ?G[i := ?G ! j, j := ?G ! i]"
    using j len by (simp add: list_update_swap)
  have d2: "distinct ((H[i := H ! j])[j := x])" and s2: "set ((H[i := H ! j])[j := x]) = set HS"
    unfolding sw using d st j len by (simp_all only: distinct_swap set_swap length_list_update)
  have hj: "H ! j ∈ set HS" using Gj st j len by (metis length_list_update nth_mem)
  have kb: "∀k∈set HS. 0 ≤ k ∧ nat k < length IX0" using inv by (simp add: perc_inv_def)
  have neq: "⋀k. k < length H ⟹ k ≠ i ⟹ k ≠ j ⟹ H ! k ≠ H ! j"
    using d j len by (metis distinct_conv_nth length_list_update nth_list_update_neq)
  show ?thesis
    unfolding perc_inv_def
  proof (intro conjI)
    show "∀k<length (H[i := H ! j]). k ≠ j ⟶ IXc[nat (H ! j) := int i] ! nat (H[i := H ! j] ! k) = int k"
    proof (intro allI impI)
      fix k assume k: "k < length (H[i := H ! j])" "k ≠ j"
      show "IXc[nat (H ! j) := int i] ! nat (H[i := H ! j] ! k) = int k"
      proof (cases "k = i")
        case True then show ?thesis using hj kb len by auto
      next
        case False
        have m: "H ! k ∈ set HS" using k False st by (metis length_list_update nth_list_update_neq nth_mem)
        have "nat (H ! k) ≠ nat (H ! j)" using neq[of k] k False kb m hj by (metis eq_nat_nat_iff length_list_update)
        then show ?thesis using inv k False by (auto simp: perc_inv_def)
      qed
    qed
    show "∀k<length (IXc[nat (H ! j) := int i]). int k ∉ set HS ⟶ IXc[nat (H ! j) := int i] ! k = -1"
      using inv hj kb by (auto simp: perc_inv_def nth_list_update)
  qed (use inv j d2 s2 in ‹auto simp: perc_inv_def›)
qed

lemma perc_inv_final:
  assumes inv: "perc_inv HS IX0 x H IXc i" and ok: "heap_keys_ok HS IX0"
  shows "heap_keys_ok (H[i := x]) (IXc[nat x := int i]) ∧ mset (H[i := x]) = mset HS ∧
         length (IXc[nat x := int i]) = length IX0"
proof -
  let ?G = "H[i := x]" and ?I = "IXc[nat x := int i]"
  have len: "length H = length HS" "length IXc = length IX0" "i < length H" using inv by (auto simp: perc_inv_def)
  have d: "distinct ?G" and st: "set ?G = set HS" using inv by (auto simp: perc_inv_def)
  have kb: "∀k∈set HS. 0 ≤ k ∧ nat k < length IX0" using inv by (simp add: perc_inv_def)
  have dH: "distinct HS" and lenb: "length HS ≤ ms_int_max - 1" using ok by (auto simp: heap_keys_ok_def)
  have xm: "x ∈ set HS" using st len by (metis length_list_update nth_list_update_eq nth_mem)
  have ms: "mset ?G = mset HS"
    using d dH st by (metis mset_set_set)
  have Gi: "?G ! i = x" using len by simp
  have idx: "⋀k. k < length ?G ⟹ ?I ! nat (?G ! k) = int k"
  proof -
    fix k assume k: "k < length ?G"
    show "?I ! nat (?G ! k) = int k"
    proof (cases "k = i")
      case True then show ?thesis using xm kb len by simp
    next
      case False
      have m: "?G ! k ∈ set HS" using k st by (metis nth_mem)
      have "?G ! k ≠ x" using d k False Gi len by (metis distinct_conv_nth length_list_update)
      then have "nat (?G ! k) ≠ nat x" using kb m xm by (metis eq_nat_nat_iff)
      then show ?thesis using inv k False by (auto simp: perc_inv_def)
    qed
  qed
  have "heap_keys_ok ?G ?I"
    unfolding heap_keys_ok_def
  proof (intro conjI allI impI ballI)
    fix k assume k: "k < length ?I" "int k ∈ set ?G"
    then obtain j where j: "j < length ?G" "?G ! j = int k" by (metis in_set_conv_nth)
    have "?I ! k = int j" using idx[OF j(1)] j(2) by simp
    then show "0 ≤ ?I ! k" "nat (?I ! k) < length ?G" "?G ! nat (?I ! k) = int k" using j by auto
  next
    fix k assume k: "k < length ?I" "int k ∉ set ?G"
    have "int k ≠ x" using k xm st by auto
    then have "k ≠ nat x" using kb xm by auto
    then show "?I ! k = -1" using inv k st by (auto simp: perc_inv_def)
  qed (use d st kb len lenb in auto)
  then show ?thesis using ms len by simp
qed

lemma heap_keys_ok_contains:
  "heap_keys_ok HS IX ⟹ (0 ≤ k ∧ nat k < length IX ∧ 0 ≤ IX ! nat k) ⟷ k ∈ set HS"
  unfolding heap_keys_ok_def by (metis int_nat_eq nat_0_le neg_0_le_iff_le not_one_le_zero)

lemma heap_keys_ok_grow:
  "heap_keys_ok HS IX ⟹ heap_keys_ok HS (IX @ replicate m (-1))"
  unfolding heap_keys_ok_def by (auto simp: nth_append)

lemma heap_keys_ok_snoc:
  assumes ok: "heap_keys_ok HS IX" and k: "0 ≤ key" "nat key < length IX" "key ∉ set HS"
      and l: "length HS < ms_int_max - 1"
  shows "heap_keys_ok (HS @ [key]) (IX[nat key := int (length HS)])"
  unfolding heap_keys_ok_def
proof (intro conjI allI impI ballI)
  fix j assume j: "j < length (IX[nat key := int (length HS)])" "int j ∈ set (HS @ [key])"
  show "0 ≤ IX[nat key := int (length HS)] ! j" 
    using ok j k unfolding heap_keys_ok_def by (cases "j = nat key") auto
  show "nat (IX[nat key := int (length HS)] ! j) < length (HS @ [key])"
    using ok j k unfolding heap_keys_ok_def by (cases "j = nat key") auto
  show "(HS @ [key]) ! nat (IX[nat key := int (length HS)] ! j) = int j"
  proof (cases "j = nat key")
    case True then show ?thesis using k by simp
  next
    case False
    then have "int j ∈ set HS" using j k by auto
    then show ?thesis using ok j False unfolding heap_keys_ok_def by (auto simp: nth_append)
  qed
next
  fix j assume j: "j < length (IX[nat key := int (length HS)])" "int j ∉ set (HS @ [key])"
  then show "IX[nat key := int (length HS)] ! j = -1" using ok k unfolding heap_keys_ok_def by auto
qed (use ok k l in ‹auto simp: heap_keys_ok_def›)

lemma heap_keys_ok_remove0:
  assumes ok: "heap_keys_ok HS IX" and ne: "HS ≠ []"
  defines "HS' ≡ take (length HS - 1) (HS[0 := last HS])"
  defines "IX' ≡ IX[nat (last HS) := 0, nat (HS ! 0) := -1]"
  shows "heap_keys_ok HS' IX' ∧ mset HS' = mset HS - {#HS ! 0#} ∧ length IX' = length IX"
proof -
  obtain x rest where HS: "HS = x # rest" using ne by (cases HS) auto
  have d: "distinct HS" and kb: "∀k∈set HS. 0 ≤ k ∧ nat k < length IX" using ok by (auto simp: heap_keys_ok_def)
  show ?thesis
  proof (cases "rest = []")
    case True
    have "heap_keys_ok [] IX'"
      using ok unfolding heap_keys_ok_def IX'_def HS True by (auto simp: nth_list_update)
    then show ?thesis by (simp add: HS'_def HS IX'_def True)
  next
    case False
    let ?l = "last rest"
    have lHS: "last HS = ?l" using False by (simp add: HS)
    have HS'_eq: "HS' = ?l # butlast rest"
      using False by (cases "length rest") (auto simp: HS'_def HS lHS butlast_conv_take)
    have bl: "butlast rest @ [?l] = rest" using False by simp
    have mr: "mset HS' = mset rest"
      unfolding HS'_eq by (subst (2) bl[symmetric]) simp
    have ms: "mset HS' = mset HS - {#HS ! 0#}" using mr by (simp add: HS)
    have dr: "distinct rest" and xr: "x ∉ set rest" using d HS by auto
    have dH': "distinct HS'" using mset_eq_imp_distinct_iff[OF mr] dr by blast
    have sH': "set HS' = set rest" using mr by (metis set_mset_mset)
    have lr: "?l ∈ set rest" using False by simp
    have lenH': "length HS' = length rest" using mr by (metis size_mset)
    have nth0: "HS' ! 0 = ?l" by (simp add: HS'_eq)
    have nthp: "⋀p. 0 < p ⟹ p < length rest ⟹ HS' ! p = HS ! p"
      using False by (auto simp: HS'_eq HS nth_butlast nth_Cons')
    have lx: "?l ≠ x" using xr lr by auto
    have idxHS: "⋀p. p < length HS ⟹ IX ! nat (HS ! p) = int p"
    proof -
      fix p assume p: "p < length HS"
      have m: "HS ! p ∈ set HS" using p by simp
      then have b: "0 ≤ HS ! p" "nat (HS ! p) < length IX" using kb by auto
      then have "0 ≤ IX ! nat (HS ! p) ∧ nat (IX ! nat (HS ! p)) < length HS ∧ HS ! nat (IX ! nat (HS ! p)) = int (nat (HS ! p))"
        using ok m unfolding heap_keys_ok_def by simp
      then have "HS ! nat (IX ! nat (HS ! p)) = HS ! p" "nat (IX ! nat (HS ! p)) < length HS" using b by auto
      then have "nat (IX ! nat (HS ! p)) = p" using d p nth_eq_iff_index_eq by blast
      then show "IX ! nat (HS ! p) = int p" using ‹0 ≤ IX ! nat (HS ! p) ∧ _› by auto
    qed
    have IX'_eq: "IX' = IX[nat ?l := 0, nat x := -1]" using False by (simp add: IX'_def lHS HS)
    have "heap_keys_ok HS' IX'"
      unfolding heap_keys_ok_def
    proof (intro conjI allI impI ballI)
      fix k assume k: "k < length IX'" "int k ∈ set HS'"
      then obtain p where p: "p < length HS'" "HS' ! p = int k" by (metis in_set_conv_nth)
      have kx: "int k ≠ x" using k sH' xr by auto
      have nk: "k ≠ nat x" using kx kb HS by auto
      have "IX' ! k = int p"
      proof (cases "p = 0")
        case True
        then have "int k = ?l" using p nth0 by simp
        then show ?thesis using True kb lr HS nk by (auto simp: IX'_eq nth_list_update)
      next
        case False
        have hp: "HS ! p = int k" using nthp[of p] False p lenH' by simp
        have pl: "p < length HS" using p lenH' HS by simp
        have "int k ≠ ?l"
          using nth_eq_iff_index_eq[OF dH' p(1), of 0] p False nth0 by (metis gr0I less_trans)
        then have "k ≠ nat ?l" using lr kb HS by auto
        then show ?thesis using idxHS[OF pl] hp nk by (simp add: IX'_eq nth_list_update)
      qed
      then show "0 ≤ IX' ! k" "nat (IX' ! k) < length HS'" "HS' ! nat (IX' ! k) = int k" using p by auto
    next
      fix k assume k: "k < length IX'" "int k ∉ set HS'"
      show "IX' ! k = -1"
      proof (cases "int k = x")
        case True then show ?thesis using k kb HS by (auto simp: IX'_eq nth_list_update)
      next
        case False
        then have "int k ∉ set HS" using k sH' HS by auto
        moreover have "k ≠ nat ?l" using k sH' lr kb HS by auto
        moreover have "k ≠ nat x" using False kb HS by auto
        ultimately show ?thesis using ok k unfolding heap_keys_ok_def IX'_eq by (auto simp: nth_list_update)
      qed
    qed (use dH' sH' kb ok HS lenH' in ‹auto simp: heap_keys_ok_def IX'_def›)
    then show ?thesis using ms by (simp add: IX'_def)
  qed
qed




lemma heap_keys_ok_bounds:
  assumes "heap_keys_ok HS IX"
  shows "∀k∈set HS. 0 ≤ k ∧ k < int (length IX)" "∀k∈set IX. -1 ≤ k ∧ k < int (length HS)"
proof -
  show "∀k∈set HS. 0 ≤ k ∧ k < int (length IX)" using assms by (auto simp: heap_keys_ok_def)
  show "∀k∈set IX. -1 ≤ k ∧ k < int (length HS)"
  proof
    fix k assume "k ∈ set IX"
    then obtain j where j: "j < length IX" "IX ! j = k" by (metis in_set_conv_nth)
    then show "-1 ≤ k ∧ k < int (length HS)"
      using assms unfolding heap_keys_ok_def by (cases "int j ∈ set HS") force+
  qed
qed

lemma heap_keys_ok_empty: "heap_keys_ok [] (replicate L (-1))"
  by (simp add: heap_keys_ok_def)


section ‹The ‹MsHeap› struct›

abbreviation hh :: "MsHeap_C ptr ⇒ MsIntVec_C ptr" where
  "hh h ≡ PTR(MsIntVec_C) &(h→[''heap_C''])"
abbreviation hi :: "MsHeap_C ptr ⇒ MsIntVec_C ptr" where
  "hi h ≡ PTR(MsIntVec_C) &(h→[''indices_C''])"

lemma hh_span: "ptr_span (hh h) ⊆ ptr_span h"
  using field_lvalue_ptr_span_root_contained[where 'b="MsIntVec_C" and p=h and f="[''heap_C'']"] by simp

lemma hi_span: "ptr_span (hi h) ⊆ ptr_span h"
  using field_lvalue_ptr_span_root_contained[where 'b="MsIntVec_C" and p=h and f="[''indices_C'']"] by simp

lemma hh_hi_disj: "ptr_span (hh h) ∩ ptr_span (hi h) = {}"
proof -
  have "{ptr_val h..+24} ∩ {ptr_val h + 24..+24} = {}"
  proof -
    have "{0..+24} ∩ {24..+24} = ({} :: addr set)"
    proof (rule ccontr)
      assume "{0..+24} ∩ {24..+24} ≠ ({} :: addr set)"
      then obtain k l where kl: "k < 24" "l < 24" "(of_nat k :: addr) = 24 + of_nat l"
        by (auto simp: intvl_def)
      have e: "(24 + of_nat l :: addr) = of_nat (24 + l)" by simp
      have u1: "unat (of_nat k :: addr) = k" using kl(1) by (subst unat_of_nat_eq) simp_all
      have u2: "unat (of_nat (24 + l) :: addr) = 24 + l"
        using kl(2) by (subst unat_of_nat_eq) simp_all
      have "(of_nat k :: addr) = of_nat (24 + l)" by (simp only: kl(3) e)
      then have "k = 24 + l" using u1 u2 by metis
      then show False using kl(1) by simp
    qed
    then show ?thesis using intvl_disj_offset[of "ptr_val h" 0 24 24 24] by simp
  qed
  then show ?thesis by (simp add: field_lvalue_def)
qed

lemma heap_MsHeap_C_fields[simp]:
  "heap_C (heap_MsHeap_C s h) = heap_MsIntVec_C s (hh h)"
  "indices_C (heap_MsHeap_C s h) = heap_MsIntVec_C s (hi h)"
  "less_C (heap_MsHeap_C s h) = less_C (dedicated_heap_MsHeap_C s h)"
  "context_C (heap_MsHeap_C s h) = context_C (dedicated_heap_MsHeap_C s h)"
  by (simp_all add: heap_MsHeap_C_def)


section ‹Typing frames: validity survives if the span is not swallowed›

text ‹A sharper form of ‹ptr_valid_frame›: if ‹p›'s span is not contained in
  the changed region, the root object witnessing its validity cannot have
  changed (a changed root lies entirely inside the region).›
lemma ptr_valid_frame_notin:
  fixes p :: "'a::mem_type ptr"
  assumes tf: "typing_frame A d d'" and sp: "¬ ptr_span p ⊆ A" and v: "PTR_VALID('a) d p"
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
  have vr: "valid_root_footprint d a r" using r(1) by (simp add: root_ptr_valid_u_def)
  have "∀x ∈ ?F. d' x = d x"
  proof (rule ccontr)
    assume "¬ (∀x ∈ ?F. d' x = d x)"
    then have "?F ⊆ A" using tf vr by (auto simp: typing_frame_def)
    then show False using sub sp by blast
  qed
  then have "root_ptr_valid_u r d' a"
    using r(1) valid_root_footprint_cong by (auto simp: root_ptr_valid_u_def)
  then show ?thesis
    unfolding core.ptr_valid_def using r(2,3) core.ptr_valid_u.intros by metis
qed

lemma lframe_valid_notin:
  fixes p :: "'a::mem_type ptr"
  shows "lframe A s t ⟹ ¬ ptr_span p ⊆ A ⟹ IS_VALID('a) s p ⟹ IS_VALID('a) t p"
  by (rule ptr_valid_frame_notin[OF lframe_typing])

section ‹Representation›

abbreviation (input) wl :: "int list ⇒ 32 word list" where
  "wl xs ≡ map word_of_int xs"

text ‹Raw part: the struct, its two vectors (contents as ‹int›s, stored as
  words), their blocks disjoint from each other and from the struct.›
definition hraw :: "lifted_globals ⇒ MsHeap_C ptr ⇒ int list ⇒ int list ⇒ bool" where
  "hraw s h H I ≡
     IS_VALID(MsHeap_C) s h ∧ int.rep s (hh h) (wl H) ∧ int.rep s (hi h) (wl I) ∧
     int.blk s (hh h) ∩ int.blk s (hi h) = {} ∧
     ptr_span h ∩ int.blk s (hh h) = {} ∧ ptr_span h ∩ int.blk s (hi h) = {} ∧
     (∀k ∈ set H ∪ set I. - (2^31) ≤ k ∧ k < 2^31)"

text ‹‹heap_rep s h (HS, IX)› (INVARIANTS.md 1.6): Solver_State's
  ‹heap_keys_ok HS IX› plus the bound ‹|IX| ≤ INT_MAX - 1› (keys pass
  ‹key < INT_MAX - 1› in ‹ms_heap_insert›).›
definition heap_rep :: "lifted_globals ⇒ MsHeap_C ptr ⇒ int list × int list ⇒ bool" where
  "heap_rep s h X ≡ hraw s h (fst X) (snd X) ∧ heap_keys_ok (fst X) (snd X) ∧
                    length (snd X) ≤ ms_int_max - 1"

lemma heap_rep_pair: "heap_rep s h (HS, IX) ⟷ hraw s h HS IX ∧ heap_keys_ok HS IX ∧ length IX ≤ ms_int_max - 1"
  by (simp add: heap_rep_def)

definition heap_fp :: "lifted_globals ⇒ MsHeap_C ptr ⇒ addr set" where
  "heap_fp s h ≡ ptr_span h ∪ int.blk s (hh h) ∪ int.blk s (hi h)"

text ‹The comparator fields (the dedicated part of the struct).›
definition hfields :: "lifted_globals ⇒ MsHeap_C ptr ⇒ unit ptr × unit ptr" where
  "hfields s h ≡ (less_C (dedicated_heap_MsHeap_C s h), context_C (dedicated_heap_MsHeap_C s h))"

lemma heap_keys_range:
  assumes "heap_keys_ok HS IX" "length IX ≤ ms_int_max - 1"
  shows "∀k ∈ set HS ∪ set IX. - (2^31) ≤ k ∧ k < 2^31"
  using heap_keys_ok_bounds[OF assms(1)] assms(2) heap_keys_ok_def[of HS IX] assms(1)
  by (fastforce simp: ms_int_max_def)

lemma hraw_fp:
  assumes "hraw s h H I"
  shows "int.fp s (hh h) ⊆ heap_fp s h" "int.fp s (hi h) ⊆ heap_fp s h"
  using hh_span[of h] hi_span[of h] by (auto simp: heap_fp_def int.fp_def)

lemma hraw_typed:
  assumes r: "hraw s h H I" and x: "x ∈ heap_fp s h"
  shows "fst (heap_typing s x)"
proof -
  have v: "IS_VALID(MsHeap_C) s h" using r by (simp add: hraw_def)
  show ?thesis
  proof (cases "x ∈ ptr_span h")
    case True then show ?thesis using v ptr_valid_typed by blast
  next
    case False
    then have "x ∈ int.fp s (hh h) ∨ x ∈ int.fp s (hi h)" using x by (auto simp: heap_fp_def int.fp_def)
    then show ?thesis using r int.rep_typed by (auto simp: hraw_def)
  qed
qed

text ‹Frame: an effect outside the footprint preserves the representation.›
lemma hraw_frame:
  assumes r: "hraw s h H I" and fr: "lframe A s t" and dis: "A ∩ heap_fp s h = {}"
  shows "hraw t h H I ∧ heap_fp t h = heap_fp s h ∧ hfields t h = hfields s h"
proof -
  have d1: "A ∩ int.fp s (hh h) = {}" "A ∩ int.fp s (hi h) = {}" using dis hraw_fp[OF r] by auto
  note f1 = int.rep_frame[OF _ fr d1(1)] and f2 = int.rep_frame[OF _ fr d1(2)]
  have r1: "int.rep s (hh h) (wl H)" "int.rep s (hi h) (wl I)" using r by (auto simp: hraw_def)
  have sp: "ptr_span h ∩ A = {}" using dis by (auto simp: heap_fp_def)
  have v: "IS_VALID(MsHeap_C) t h" using lframe_valid[OF fr sp] r by (simp add: hraw_def)
  have ded: "dedicated_heap_MsHeap_C t h = dedicated_heap_MsHeap_C s h"
    using fr sp by (simp add: lframe_def heaps_agree_def)
  show ?thesis
    using f1[OF r1(1)] f2[OF r1(2)] r v ded by (auto simp: hraw_def heap_fp_def hfields_def)
qed

lemma heap_rep_frame:
  "heap_rep s h X ⟹ lframe A s t ⟹ A ∩ heap_fp s h = {} ⟹
   heap_rep t h X ∧ heap_fp t h = heap_fp s h ∧ hfields t h = hfields s h"
  unfolding heap_rep_def using hraw_frame by blast

lemma heap_rep_frame_fresh:
  assumes r: "heap_rep s h X" and fr: "lframe (F ∪ B) s t" and fresh: "fresh_in s F B"
  assumes dis: "F ∩ heap_fp s h = {}"
  shows "heap_rep t h X ∧ heap_fp t h = heap_fp s h ∧ hfields t h = hfields s h ∧ B ∩ heap_fp t h = {}"
proof -
  have "(F ∪ B) ∩ heap_fp s h = {}"
    using dis fresh hraw_typed[of s h "fst X" "snd X"] r by (auto simp: fresh_in_def heap_rep_def)
  then show ?thesis using heap_rep_frame[OF r fr] by auto
qed

subsection ‹Reading and writing cells›

lemma sint_wi: "- (2^31) ≤ k ⟹ k < 2^31 ⟹ sint (word_of_int k :: 32 word) = k"
  by (rule sint_of_int_eq) simp_all

lemma hraw_heap_cell:
  assumes r: "hraw s h H I" and k: "0 ≤ k" "nat k < length H"
  shows "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (idata s (hh h) +⇩p k)) ∧
         sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (idata s (hh h) +⇩p k))) = H ! nat k"
proof -
  have rep: "int.rep s (hh h) (wl H)" using r by (simp add: hraw_def)
  have c: "nat k < unat (icap s (hh h))" using int.rep_cap[OF rep] k by simp
  have e: "k = int (nat k)" using k by simp
  have rg: "- (2^31) ≤ H ! nat k ∧ H ! nat k < 2^31" using r k by (auto simp: hraw_def)
  show ?thesis
    using int.rep_cell_valid[OF rep c] int.rep_cell_val[OF rep, of "nat k"] k rg
    by (subst (1 2) e) (simp add: sint_wi)
qed

lemma hraw_idx_cell:
  assumes r: "hraw s h H I" and k: "0 ≤ k" "nat k < length I"
  shows "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (idata s (hi h) +⇩p k)) ∧
         sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (idata s (hi h) +⇩p k))) = I ! nat k"
proof -
  have rep: "int.rep s (hi h) (wl I)" using r by (simp add: hraw_def)
  have c: "nat k < unat (icap s (hi h))" using int.rep_cap[OF rep] k by simp
  have e: "k = int (nat k)" using k by simp
  have rg: "- (2^31) ≤ I ! nat k ∧ I ! nat k < 2^31" using r k by (auto simp: hraw_def)
  show ?thesis
    using int.rep_cell_valid[OF rep c] int.rep_cell_val[OF rep, of "nat k"] k rg
    by (subst (1 2) e) (simp add: sint_wi)
qed

lemma hraw_set_heap:
  assumes r: "hraw s h H I" and k: "0 ≤ k" "nat k < length H" and v: "- (2^31) ≤ v" "v < 2^31"
  defines "t ≡ heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word) (idata s (hh h) +⇩p k) := word_of_int v)) s"
  shows "hraw t h (H[nat k := v]) I ∧ heap_fp t h = heap_fp s h ∧ lframe (int.blk s (hh h)) s t"
proof -
  have rep: "int.rep s (hh h) (wl H)" and repi: "int.rep s (hi h) (wl I)" using r by (auto simp: hraw_def)
  have c: "nat k < unat (icap s (hh h))" using int.rep_cap[OF rep] k by simp
  have e: "k = int (nat k)" using k by simp
  let ?c = "PTR_COERCE(32 signed word → 32 word) (idata s (hh h) +⇩p int (nat k))"
  have tt: "t = heap_w32_update (λa. a(?c := word_of_int v)) s" unfolding t_def by (subst e) (rule refl)
  have fr: "lframe (int.blk s (hh h)) s t"
    unfolding tt by (rule lframe_heap_w32_upd[where v="?c"]) (use int.rep_cell_span[OF c] in ‹auto simp: fun_upd_apply›)
  have r1: "int.rep t (hh h) ((wl H)[nat k := word_of_int v]) ∧ int.blk t (hh h) = int.blk s (hh h)"
    by (rule int.rep_set_cell[OF rep, THEN conjunct1, THEN conjI])
       (use k int.cell_cc_neq[OF rep, of _ "nat k"] int.rep_cap[OF rep] in ‹auto simp: tt fun_upd_apply int.blk_def›)
  have dj: "int.blk s (hh h) ∩ int.fp s (hi h) = {}"
    using r hh_span[of h] hi_span[of h] int.rep_disj[OF rep] by (auto simp: hraw_def int.fp_def)
  have r2: "int.rep t (hi h) (wl I) ∧ int.fp t (hi h) = int.fp s (hi h)"
    using int.rep_frame[OF repi fr dj] by simp
  have v2: "IS_VALID(MsHeap_C) t h" using r by (simp add: tt hraw_def)
  have bi: "int.blk t (hi h) = int.blk s (hi h)" by (simp add: tt int.blk_def)
  have "hraw t h (H[nat k := v]) I"
    using r r1 r2 v2 bi v by (auto simp: hraw_def map_update dest: set_update_subset_insert[THEN subsetD])
  then show ?thesis using r1 bi fr by (simp add: heap_fp_def)
qed

lemma hraw_set_idx:
  assumes r: "hraw s h H I" and k: "0 ≤ k" "nat k < length I" and v: "- (2^31) ≤ v" "v < 2^31"
  defines "t ≡ heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word) (idata s (hi h) +⇩p k) := word_of_int v)) s"
  shows "hraw t h H (I[nat k := v]) ∧ heap_fp t h = heap_fp s h ∧ lframe (int.blk s (hi h)) s t"
proof -
  have rep: "int.rep s (hi h) (wl I)" and reph: "int.rep s (hh h) (wl H)" using r by (auto simp: hraw_def)
  have c: "nat k < unat (icap s (hi h))" using int.rep_cap[OF rep] k by simp
  have e: "k = int (nat k)" using k by simp
  let ?c = "PTR_COERCE(32 signed word → 32 word) (idata s (hi h) +⇩p int (nat k))"
  have tt: "t = heap_w32_update (λa. a(?c := word_of_int v)) s" unfolding t_def by (subst e) (rule refl)
  have fr: "lframe (int.blk s (hi h)) s t"
    unfolding tt by (rule lframe_heap_w32_upd[where v="?c"]) (use int.rep_cell_span[OF c] in ‹auto simp: fun_upd_apply›)
  have r1: "int.rep t (hi h) ((wl I)[nat k := word_of_int v]) ∧ int.blk t (hi h) = int.blk s (hi h)"
    by (rule int.rep_set_cell[OF rep, THEN conjunct1, THEN conjI])
       (use k int.cell_cc_neq[OF rep, of _ "nat k"] int.rep_cap[OF rep] in ‹auto simp: tt fun_upd_apply int.blk_def›)
  have dj: "int.blk s (hi h) ∩ int.fp s (hh h) = {}"
    using r hh_span[of h] hi_span[of h] int.rep_disj[OF rep] by (auto simp: hraw_def int.fp_def)
  have r2: "int.rep t (hh h) (wl H) ∧ int.fp t (hh h) = int.fp s (hh h)"
    using int.rep_frame[OF reph fr dj] by simp
  have v2: "IS_VALID(MsHeap_C) t h" using r by (simp add: tt hraw_def)
  have bh: "int.blk t (hh h) = int.blk s (hh h)" by (simp add: tt int.blk_def)
  have "hraw t h H (I[nat k := v])"
    using r r1 r2 v2 bh v by (auto simp: hraw_def map_update dest: set_update_subset_insert[THEN subsetD])
  then show ?thesis using r1 bh fr by (simp add: heap_fp_def)
qed

section ‹The comparator ‹solver_var_order››

abbreviation sact :: "MsSolver_C ptr ⇒ MsRealVec_C ptr" where
  "sact p ≡ PTR(MsRealVec_C) &(p→[''activity_C''])"

lemma sact_span: "ptr_span (sact p) ⊆ ptr_span p"
  using field_lvalue_ptr_span_root_contained[where 'b="MsRealVec_C" and p=p and f="[''activity_C'']"] by simp

lemma heap_MsSolver_C_activity[simp]:
  "MsSolver_C.activity_C (heap_MsSolver_C s p) = heap_MsRealVec_C s (sact p)"
  by (simp add: heap_MsSolver_C_def)

text ‹‹solver_var_order(ctx, x, y)› (‹minisat_assign.c:5-10›) indexes
  ‹activity› without a bounds check (D9): its guards hold exactly when the
  solver struct is valid and both keys are below the activity length.›
definition var_order_ok :: "lifted_globals ⇒ MsSolver_C ptr ⇒ nat ⇒ bool" where
  "var_order_ok s p n ≡ IS_VALID(MsSolver_C) s p ∧ (∃acts. real.rep s (sact p) acts ∧ n ≤ length acts)"

lemma solver_var_order'_spec:
  assumes ok: "var_order_ok s p n" and x: "0 ≤ x" "x < int n" and y: "0 ≤ y" "y < int n"
  shows "solver_var_order' (PTR_COERCE(MsSolver_C → unit) p) x y ∙ s ⦃λr t. t = s ∧ (∃b. r = Result b)⦄"
proof -
  obtain acts where v: "IS_VALID(MsSolver_C) s p" and rep: "real.rep s (sact p) acts" and n: "n ≤ length acts"
    using ok by (auto simp: var_order_ok_def)
  have cx: "nat x < unat (MsRealVec_C.capacity_C (heap_MsRealVec_C s (sact p)))"
    using real.rep_cap[OF rep] n x by simp
  have cy: "nat y < unat (MsRealVec_C.capacity_C (heap_MsRealVec_C s (sact p)))"
    using real.rep_cap[OF rep] n y by simp
  have ex: "x = int (nat x)" "y = int (nat y)" using x y by simp_all
  show ?thesis
    unfolding solver_var_order'_def
    apply (simp add: ptr_coerce_id)
    apply runs_to_vcg
    subgoal using v by simp
    subgoal using real.rep_cell_valid[OF rep cx] by (subst ex(1)) simp
    subgoal using real.rep_cell_valid[OF rep cy] by (subst ex(2)) simp
    subgoal by (simp add: ms_real_gt'_spec)
    done
qed

text ‹The comparator hypothesis: ‹heap->less = solver_var_order› and
  ‹heap->context = p›, with the activity vector of ‹p› long enough and
  disjoint from the heap.  ‹solver_rep› (W8/W11) will supply it, with
  ‹n = nv = |activity|›.›
definition heap_cmp_ok :: "lifted_globals ⇒ MsHeap_C ptr ⇒ nat ⇒ bool" where
  "heap_cmp_ok s h n ≡ ∃p.
     hfields s h = (core.solver_var_order, PTR_COERCE(MsSolver_C → unit) p) ∧
     var_order_ok s p n ∧ real.fp s (sact p) ∩ heap_fp s h = {}"

lemma heap_cmp_call:
  assumes c: "heap_cmp_ok s h n" and x: "0 ≤ x" "x < int n" and y: "0 ≤ y" "y < int n"
  shows "heap_percolate_up.heap.less.𝒫
           (less_C (heap_MsHeap_C s h)) (context_C (heap_MsHeap_C s h)) x y ∙ s
         ⦃λr t. t = s ∧ (∃b. r = Result b)⦄"
proof -
  obtain p where f: "less_C (dedicated_heap_MsHeap_C s h) = core.solver_var_order"
      "context_C (dedicated_heap_MsHeap_C s h) = PTR_COERCE(MsSolver_C → unit) p"
      and ok: "var_order_ok s p n"
    using c by (auto simp: heap_cmp_ok_def hfields_def)
  show ?thesis
    unfolding heap_percolate_up.heap.less.𝒫_def
    using solver_var_order'_spec[OF ok x y] f by simp
qed

text ‹Preservation of the comparator hypothesis by any heap operation whose
  effect is confined to the heap's old and new footprint (new blocks fresh)
  and which leaves the comparator fields alone.›
lemma heap_cmp_ok_frame:
  assumes c: "heap_cmp_ok s h n" and fr: "lframe (heap_fp s h ∪ B) s t" and fresh: "fresh_in s (heap_fp s h) B"
  assumes hf: "hfields t h = hfields s h" and hv: "IS_VALID(MsHeap_C) s h"
  assumes fp: "heap_fp t h ⊆ heap_fp s h ∪ B"
  shows "heap_cmp_ok t h n"
proof -
  obtain p acts where f: "hfields s h = (core.solver_var_order, PTR_COERCE(MsSolver_C → unit) p)"
      and v: "IS_VALID(MsSolver_C) s p" and rep: "real.rep s (sact p) acts" and n: "n ≤ length acts"
      and dis: "real.fp s (sact p) ∩ heap_fp s h = {}"
    using c by (auto simp: heap_cmp_ok_def var_order_ok_def)
  have A: "(heap_fp s h ∪ B) ∩ real.fp s (sact p) = {}"
    using dis fresh real.rep_typed[OF rep] by (auto simp: fresh_in_def)
  note rf = real.rep_frame[OF rep fr A]
  have ne: "ptr_val (sact p) ∈ ptr_span (sact p)" by (rule ptr_span_self)
  have "¬ ptr_span p ⊆ heap_fp s h ∪ B"
    using A sact_span[of p] ne by (auto simp: real.fp_def)
  then have v': "IS_VALID(MsSolver_C) t p" using lframe_valid_notin[OF fr _ v] by blast
  have "real.fp t (sact p) ∩ heap_fp t h = {}" using rf A fp by auto
  then show ?thesis using rf v' n f hf by (auto simp: heap_cmp_ok_def var_order_ok_def)
qed

end
