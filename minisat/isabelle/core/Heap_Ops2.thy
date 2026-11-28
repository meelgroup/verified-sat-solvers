(* Order-heap operations, continued (c/minisat_heap.c): insert, update,
   disjoint preservation, build.  Continuation of Heap_Ops.thy. *)
theory Heap_Ops2
  imports Heap_Ops
begin

section ‹‹ms_heap_insert››

text ‹Small named state predicates for the two allocation steps of
  ‹ms_heap_insert›, so that the verification conditions stay small.›

definition ins_ix :: "int list ⇒ int ⇒ int list" where
  "ins_ix IX key = IX @ replicate (nat key + 1 - length IX) (-1)"

text ‹After a successful ‹ms_vec_grow_to(&heap->indices, key + 1, -1)›.›
definition ins_ok :: "lifted_globals ⇒ MsHeap_C ptr ⇒ int list ⇒ int list ⇒ int ⇒ nat ⇒ lifted_globals ⇒ bool" where
  "ins_ok s h HS IX key n t ≡ hraw t h HS (ins_ix IX key) ∧ hfields t h = hfields s h ∧
     lframe (heap_fp s h ∪ heap_fp t h) s t ∧ fresh_in s (heap_fp s h) (heap_fp t h) ∧ heap_cmp_ok t h n ∧
     heap_fp t h ⊆ heap_fp s h ∪ int.blk t (hi h)"

text ‹After a successful ‹ms_vec_reserve(&heap->heap, size + 1)›.›
definition ins_rok :: "lifted_globals ⇒ MsHeap_C ptr ⇒ int list ⇒ int list ⇒ int ⇒ nat ⇒ lifted_globals ⇒ bool" where
  "ins_rok s h HS IX key n u ≡ hraw u h HS (ins_ix IX key) ∧ hfields u h = hfields s h ∧
     lframe (heap_fp s h ∪ heap_fp u h) s u ∧ fresh_in s (heap_fp s h) (heap_fp u h) ∧ heap_cmp_ok u h n ∧
     length HS < unat (icap u (hh h))"

lemma ins_ix_facts:
  assumes hr: "heap_rep s h (HS, IX)" and k: "0 ≤ key" "key < 2147483646"
  shows "heap_keys_ok HS (ins_ix IX key) ∧ length (ins_ix IX key) = max (length IX) (nat key + 1) ∧
         length (ins_ix IX key) ≤ ms_int_max - 1 ∧ nat key < length (ins_ix IX key)"
proof -
  have ok: "heap_keys_ok HS IX" and lb: "length IX ≤ ms_int_max - 1" using hr by (auto simp: heap_rep_pair)
  have nk: "nat key ≤ 2147483645" using k by (simp add: nat_le_iff)
  show ?thesis using heap_keys_ok_grow[OF ok] lb k nk by (simp add: ins_ix_def ms_int_max_def max_def)
qed

lemma fresh_refl: "fresh_in s A A"
  by (simp add: fresh_in_def)

lemma ins_grow_vcg:
  fixes key :: int and Q :: "(unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool"
  assumes hr: "heap_rep s h (HS, IX)" and k: "0 ≤ key" "key < 2147483646" and cmp: "heap_cmp_ok s h n"
      and Q1: "⋀(v :: 8 word) t. v ≠ 0 ⟹ ins_ok s h HS IX key n t ⟹ Q (Result v) t"
      and Q0: "Q (Result 0) s"
  shows "ms_vec_grow_to' (hi h) (SCAST(32 signed → 64) (word_of_int key) + 1) (- 1) ∙ s ⦃Q⦄"
proof -
  have raw: "hraw s h HS IX" using hr by (simp add: heap_rep_pair)
  show ?thesis
  proof (rule ms_vec_grow_to'_vcg_ded[where xs="wl IX" and h=h])
    show "int.rep s (hi h) (wl IX)" "IS_VALID(MsHeap_C) s h" "ptr_span h ∩ int.blk s (hi h) = {}"
      using raw by (simp_all add: hraw_def)
    fix r :: "(unit, 8 word) exception_or_result" and t
    assume de: "ded_eq h s t"
       and post: "if unat (SCAST(32 signed → 64) (word_of_int key) + 1) ≤ length (wl IX) then r = Result 1 ∧ t = s
                  else (r = Result 1 ∧ int.rep t (hi h) (wl IX @ replicate (unat (SCAST(32 signed → 64) (word_of_int key) + 1) - length (wl IX)) (UCAST(32 signed → 32) (word_of_int (- 1)))) ∧
                        lframe (int.fp s (hi h) ∪ int.blk t (hi h)) s t ∧ fresh_in s (int.fp s (hi h)) (int.blk t (hi h))) ∨
                       (r = Result 0 ∧ t = s)"
    obtain v :: "8 word" where rv: "r = Result v" using post by (auto split: if_splits)
    have post': "if unat (SCAST(32 signed → 64) (word_of_int key) + 1) ≤ length IX then Result v = (Result 1 :: (unit, 8 word) exception_or_result) ∧ t = s
                 else Result v = (Result 1 :: (unit, 8 word) exception_or_result) ∧ int.rep t (hi h) (map word_of_int IX @ replicate (unat (SCAST(32 signed → 64) (word_of_int key) + 1) - length (map word_of_int IX))
                                          (UCAST(32 signed → 32) (word_of_int (-1)))) ∧
                      lframe (int.fp s (hi h) ∪ int.blk t (hi h)) s t ∧ fresh_in s (int.fp s (hi h)) (int.blk t (hi h)) ∨
                      Result v = (Result 0 :: (unit, 8 word) exception_or_result) ∧ t = s"
      using post[unfolded rv] by (simp only: length_map)
    obtain I where g: "hraw t h HS I" "hfields t h = hfields s h" "lframe (heap_fp s h ∪ heap_fp t h) s t"
        "heap_cmp_ok t h n" "heap_fp t h = ptr_span h ∪ int.blk s (hh h) ∪ int.blk t (hi h)"
        "v ≠ 0 ⟶ I = ins_ix IX key"
      using ins_grow_all[OF post' hr k de cmp] unfolding ins_ix_def by blast
    have t0: "v = 0 ⟶ t = s" using post[unfolded rv] by (auto split: if_splits)
    have fresh: "fresh_in s (heap_fp s h) (heap_fp t h)"
    proof (cases "t = s")
      case True then show ?thesis by (simp add: fresh_refl)
    next
      case False
      then have fr: "fresh_in s (int.fp s (hi h)) (int.blk t (hi h))" using post by (auto split: if_splits)
      have sub: "int.fp s (hi h) ⊆ heap_fp s h" by (rule hraw_fp(2)[OF raw])
      show ?thesis unfolding g(5) using fr sub by (auto simp: fresh_in_def heap_fp_def)
    qed
    have sub2: "heap_fp t h ⊆ heap_fp s h ∪ int.blk t (hi h)" unfolding g(5) by (auto simp: heap_fp_def)
    show "Q r t"
    proof (cases "v = 0")
      case True then show ?thesis using t0 Q0 rv by simp
    next
      case False
      have "ins_ok s h HS IX key n t" using g False fresh sub2 by (simp add: ins_ok_def)
      then show ?thesis using Q1[OF False] rv by simp
    qed
  qed
qed

lemma ins_post0:
  "heap_rep s h (HS, IX) ⟹ ∃IX'. heap_rep s h (HS, IX') ∧ length IX ≤ length IX' ∧ length IX' ≤ max (length IX) (Suc (nat key))"
  by (intro exI[of _ IX]) simp

lemma ins_ok_facts:
  assumes hr: "heap_rep s h (HS, IX)" and k: "0 ≤ key" "key < 2147483646" and g: "ins_ok s h HS IX key n t"
  shows "hfields t h = hfields s h ∧ heap_cmp_ok t h n ∧ lframe (heap_fp s h ∪ heap_fp t h) s t ∧
         fresh_in s (heap_fp s h) (heap_fp t h) ∧ IS_VALID(MsHeap_C) t h ∧
         (∃IX'. heap_rep t h (HS, IX') ∧ length IX ≤ length IX' ∧ length IX' ≤ max (length IX) (Suc (nat key)))"
proof -
  note ix = ins_ix_facts[OF hr k]
  have r: "hraw t h HS (ins_ix IX key)" using g by (simp add: ins_ok_def)
  have "heap_rep t h (HS, ins_ix IX key)" unfolding heap_rep_pair using r ix by blast
  then show ?thesis using g ix r by (auto simp: ins_ok_def hraw_def intro!: exI[of _ "ins_ix IX key"])
qed

lemma fresh_chain:
  assumes f1: "fresh_in s A B" and fr: "lframe (A ∪ B) s t" and f2: "fresh_in t B C"
  shows "fresh_in s A C"
  unfolding fresh_in_def
proof
  fix x assume x: "x ∈ C"
  show "x ∈ A ∨ ¬ fst (heap_typing s x)"
  proof (cases "x ∈ B")
    case True then show ?thesis using f1 by (auto simp: fresh_in_def)
  next
    case False
    then have "¬ fst (heap_typing t x)" using f2 x by (auto simp: fresh_in_def)
    moreover have "x ∉ A ⟹ heap_typing t x = heap_typing s x" using lframe_typing_out[OF fr] False by blast
    ultimately show ?thesis by auto
  qed
qed

lemma ins_res_vcg:
  fixes Q :: "(unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool"
  assumes hr: "heap_rep s h (HS, IX)" and k: "0 ≤ key" "key < 2147483646" and l: "length HS < 2147483646"
      and g: "ins_ok s h HS IX key n t"
      and Q1: "⋀(w :: 8 word) u. w ≠ 0 ⟹ ins_rok s h HS IX key n u ⟹ Q (Result w) u"
      and Q0: "Q (Result 0) t"
  shows "ms_vec_reserve' (hh h) (MsIntVec_C.size_C (heap_MsIntVec_C t (hh h)) + 1) ∙ t ⦃Q⦄"
proof -
  note ix = ins_ix_facts[OF hr k]
  have r: "hraw t h HS (ins_ix IX key)" and hf: "hfields t h = hfields s h"
     and fr1: "lframe (heap_fp s h ∪ heap_fp t h) s t" and fs1: "fresh_in s (heap_fp s h) (heap_fp t h)"
     and cmp: "heap_cmp_ok t h n" and sb1: "heap_fp t h ⊆ heap_fp s h ∪ int.blk t (hi h)"
    using g by (simp_all add: ins_ok_def)
  have rh: "int.rep t (hh h) (wl HS)" and v: "IS_VALID(MsHeap_C) t h" and dj: "ptr_span h ∩ int.blk t (hh h) = {}"
    using r by (simp_all add: hraw_def)
  have len: "unat (isize t (hh h)) = length HS" using int.rep_len[OF rh] by simp
  have su: "unat (isize t (hh h) + 1) = Suc (length HS)"
    using len l by (subst unat_plus1_small) simp_all
  show ?thesis
  proof (rule ms_vec_reserve'_vcg_ded[where xs="wl HS" and h=h, OF rh v dj])
    fix r :: "(unit, 8 word) exception_or_result" and u
    assume de: "ded_eq h t u"
       and post: "(r = Result 1 ∧ int.rep u (hh h) (wl HS) ∧
                    unat (MsIntVec_C.size_C (heap_MsIntVec_C t (hh h)) + 1) ≤ unat (icap u (hh h)) ∧
                    lframe (int.fp t (hh h) ∪ int.blk u (hh h)) t u ∧ fresh_in t (int.fp t (hh h)) (int.blk u (hh h)) ∧
                    (unat (MsIntVec_C.size_C (heap_MsIntVec_C t (hh h)) + 1) ≤ unat (icap t (hh h)) ⟶ u = t)) ∨
                  (r = Result 0 ∧ u = t)"
    show "Q r u"
    proof (cases "r = Result 0")
      case True
      then have "u = t" using post by auto
      then show ?thesis using True Q0 by simp
    next
      case False
      then have r1: "r = Result 1" and rt: "int.rep u (hh h) (wl HS)"
          and cp: "unat (isize t (hh h) + 1) ≤ unat (icap u (hh h))"
          and fr: "lframe (int.fp t (hh h) ∪ int.blk u (hh h)) t u"
          and fs: "fresh_in t (int.fp t (hh h)) (int.blk u (hh h))"
        using post by auto
      note o = ins_res[OF r ix[THEN conjunct1] ix[THEN conjunct2, THEN conjunct2, THEN conjunct1] de cmp rt fr fs]
      have fpu: "heap_fp u h = ptr_span h ∪ int.blk u (hh h) ∪ int.blk t (hi h)" using o by simp
      have fs2: "fresh_in t (heap_fp t h) (heap_fp u h)"
        using fs hraw_fp(1)[OF r] unfolding fpu by (auto simp: fresh_in_def heap_fp_def)
      have frs: "lframe (heap_fp s h ∪ heap_fp u h) s u"
        by (rule lframe_mono[OF lframe_trans[OF fr1 o[THEN conjunct2, THEN conjunct2, THEN conjunct1]]])
           (use sb1 fpu in auto)
      have fss: "fresh_in s (heap_fp s h) (heap_fp u h)" by (rule fresh_chain[OF fs1 fr1 fs2])
      have "ins_rok s h HS IX key n u"
        unfolding ins_rok_def using o hf frs fss cp su by simp
      then show ?thesis using r1 Q1[of 1 u] by simp
    qed
  qed
qed

text ‹The writes of ‹ms_heap_insert› after both allocations succeeded.›
lemma ins_tail:
  assumes hr: "heap_rep s h (HS, IX)" and k: "0 ≤ key" "key < 2147483646" "key ∉ set HS"
      and l: "length HS < 2147483646" and g: "ins_rok s h HS IX key n u"
  defines "S3 ≡ heap_w32_update
     ((λa. a(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (hh h)) +⇩p
              uint (MsIntVec_C.size_C (heap_MsIntVec_C u (hh h)))) := UCAST(32 signed → 32) (word_of_int key))) ∘
      (λa. a(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (hi h)) +⇩p key) :=
              UCAST(64 → 32) (MsIntVec_C.size_C (heap_MsIntVec_C u (hh h))))))
     (heap_MsHeap_C_map h (λ_. heap_C_update (MsIntVec_C.size_C_update (λa. a + 1)) (heap_MsHeap_C u h)) u)"
  shows "heap_rep S3 h (HS @ [key], (ins_ix IX key)[nat key := int (length HS)]) ∧ hfields S3 h = hfields s h ∧
         lframe (heap_fp s h ∪ heap_fp S3 h) s S3 ∧ fresh_in s (heap_fp s h) (heap_fp S3 h) ∧ heap_cmp_ok S3 h n ∧
         IS_VALID(MsHeap_C) u h ∧
         IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (hi h)) +⇩p key)) ∧
         IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (hh h)) +⇩p
              uint (MsIntVec_C.size_C (heap_MsIntVec_C u (hh h)))))"
proof -
  note ix = ins_ix_facts[OF hr k(1,2)]
  have r: "hraw u h HS (ins_ix IX key)" and hf: "hfields u h = hfields s h"
     and fr1: "lframe (heap_fp s h ∪ heap_fp u h) s u" and fs1: "fresh_in s (heap_fp s h) (heap_fp u h)"
     and cmp: "heap_cmp_ok u h n" and cap: "length HS < unat (icap u (hh h))"
    using g by (simp_all add: ins_rok_def)
  have l': "length HS < ms_int_max - 1" using l by (simp add: ms_int_max_def)
  note st = ins_state[OF r ix[THEN conjunct1] ix[THEN conjunct2, THEN conjunct2, THEN conjunct1]
                       k(1) ix[THEN conjunct2, THEN conjunct2, THEN conjunct2] k(3) l' cap]
  have v: "IS_VALID(MsHeap_C) u h" and rh: "int.rep u (hh h) (wl HS)" using r by (simp_all add: hraw_def)
  have len: "unat (isize u (hh h)) = length HS" using int.rep_len[OF rh] by simp
  have ci: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (idata u (hi h) +⇩p key))"
    using hraw_idx_cell[OF r, of key] k(1) ix by simp
  have ch: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (idata u (hh h) +⇩p uint (isize u (hh h))))"
  proof -
    have "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (idata u (hh h) +⇩p int (length HS)))"
      using int.rep_cell_valid[OF rh, of "length HS"] cap by simp
    then show ?thesis using len by (simp add: uint_nat)
  qed
  have e: "S3 = heap_w32_update
     ((λa. a(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (hh h)) +⇩p
              uint (MsIntVec_C.size_C (heap_MsIntVec_C u (hh h)))) := UCAST(32 signed → 32) (word_of_int key))) ∘
      (λa. a(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (hi h)) +⇩p key) :=
              UCAST(64 → 32) (MsIntVec_C.size_C (heap_MsIntVec_C u (hh h))))))
     (heap_MsHeap_C_map h (λ_. heap_C_update (MsIntVec_C.size_C_update (λa. a + 1)) (heap_MsHeap_C u h)) u)"
    by (simp add: S3_def)
  have st': "heap_rep S3 h (HS @ [key], (ins_ix IX key)[nat key := int (length HS)]) ∧ hfields S3 h = hfields u h ∧
             heap_fp S3 h = heap_fp u h ∧ lframe (heap_fp u h) u S3"
    unfolding e by (rule st)
  have frs: "lframe (heap_fp s h ∪ heap_fp S3 h) s S3"
    using lframe_trans[OF fr1 st'[THEN conjunct2, THEN conjunct2, THEN conjunct2]] st' by (simp add: sup_assoc)
  have cmp3: "heap_cmp_ok S3 h n"
    apply (rule heap_cmp_ok_frame[OF cmp _ _ _ v, where B="{}"])
    using st' by (simp_all add: fresh_in_def)
  show ?thesis using st' hf frs fs1 cmp3 v ci ch by simp
qed

text ‹After ‹heap_percolate_up› at the end of ‹ms_heap_insert›.›
lemma ins_fin:
  assumes m: "heap_moved S h H I t" and hr: "heap_rep S h (H, I)" and hf: "hfields S h = hfields s h"
      and fr: "lframe (heap_fp s h ∪ heap_fp S h) s S" and fs: "fresh_in s (heap_fp s h) (heap_fp S h)"
      and cmp: "heap_cmp_ok S h n"
  shows "(∃HS' IX'. heap_rep t h (HS', IX') ∧ mset HS' = mset H ∧ length IX' = length I) ∧
         hfields t h = hfields s h ∧ heap_cmp_ok t h n ∧ lframe (heap_fp s h ∪ heap_fp t h) s t ∧
         fresh_in s (heap_fp s h) (heap_fp t h)"
proof -
  obtain f where tf: "t = heap_w32_update f S" and f1: "lframe (int.blk S (hh h) ∪ int.blk S (hi h)) S t"
    using m by (auto simp: heap_moved_def)
  have raw: "hraw S h H I" using hr by (simp add: heap_rep_pair)
  have hft: "hfields t h = hfields S h" by (simp add: tf hfields_def)
  have fpt: "heap_fp t h = heap_fp S h" by (simp add: tf heap_fp_def int.blk_def)
  have f2: "lframe (heap_fp S h) S t" by (rule lframe_mono[OF f1]) (auto simp: heap_fp_def)
  have cmpt: "heap_cmp_ok t h n" unfolding tf by (rule heap_cmp_ok_w32[OF cmp raw]) (use f2 tf in simp)
  have frt: "lframe (heap_fp s h ∪ heap_fp t h) s t"
    using lframe_trans[OF fr f2] fpt by (simp add: sup_assoc)
  show ?thesis using m hft hf cmpt frt fs fpt by (auto simp: heap_moved_def)
qed


lemma ins_done:
  assumes hr: "heap_rep s h (HS, IX)" and k: "0 ≤ key" "key < 2147483646" "key ∉ set HS"
      and l: "length HS < 2147483646" and g: "ins_rok s h HS IX key n u"
  defines "S3 ≡ heap_w32_update
     ((λa. a(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (hh h)) +⇩p
              uint (MsIntVec_C.size_C (heap_MsIntVec_C u (hh h)))) := UCAST(32 signed → 32) (word_of_int key))) ∘
      (λa. a(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (hi h)) +⇩p key) :=
              UCAST(64 → 32) (MsIntVec_C.size_C (heap_MsIntVec_C u (hh h))))))
     (heap_MsHeap_C_map h (λ_. heap_C_update (MsIntVec_C.size_C_update (λa. a + 1)) (heap_MsHeap_C u h)) u)"
  assumes m: "heap_moved S3 h (HS @ [key]) ((ins_ix IX key)[nat key := int (length HS)]) t"
  shows "hfields t h = hfields s h ∧ heap_cmp_ok t h n ∧ lframe (heap_fp s h ∪ heap_fp t h) s t ∧
         fresh_in s (heap_fp s h) (heap_fp t h) ∧
         (∃HS' IX'. heap_rep t h (HS', IX') ∧ mset HS' = add_mset key (mset HS) ∧ length IX' = max (length IX) (Suc (nat key)))"
proof -
  note T = ins_tail[OF hr k l g, folded S3_def]
  note F = ins_fin[OF m T[THEN conjunct1] T[THEN conjunct2, THEN conjunct1] T[THEN conjunct2, THEN conjunct2, THEN conjunct1]
                      T[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
                      T[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]]
  note ix = ins_ix_facts[OF hr k(1,2)]
  show ?thesis using F ix by auto
qed

lemma ucast_64_s32_wi: "UCAST(64 → 32 signed) j = (word_of_int (int (unat j)) :: 32 signed word)"
  by (rule word_eqI) (simp add: bit_simps)

lemma scast_ucast_small:
  fixes x :: "64 word"
  assumes a: "unat x < 2147483646"
  shows "unat (SCAST(32 signed → 64) (UCAST(64 → 32 signed) x)) = unat x"
proof -
  have b1: "- (2^31) ≤ int (unat x)" by (rule order_trans[of _ 0]) simp_all
  have b0: "int (unat x) < int 2147483648" unfolding of_nat_less_iff using a by simp
  have b2: "int (unat x) < 2^31" using b0 by simp
  note b = b1 b2
  have "SCAST(32 signed → 64) (word_of_int (int (unat x)) :: 32 signed word) = (word_of_int (int (unat x)) :: 64 word)"
    by (rule scast_wi[OF b])
  moreover have "unat (word_of_int (int (unat x)) :: 64 word) = unat x" by simp
  ultimately show ?thesis by (simp only: ucast_64_s32_wi)
qed

lemma ins_ptr_facts:
  assumes hr: "heap_rep s h (HS, IX)" and k: "0 ≤ key" "key < 2147483646"
      and l: "length HS < 2147483646" and g: "ins_rok s h HS IX key n u"
  shows "PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (hi h)) +⇩p key) ≠
         PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (hh h)) +⇩p uint (MsIntVec_C.size_C (heap_MsIntVec_C u (hh h))))"
    "unat (MsIntVec_C.size_C (heap_MsIntVec_C u (hh h))) = length HS"
proof -
  note ix = ins_ix_facts[OF hr k]
  have r: "hraw u h HS (ins_ix IX key)" and cap: "length HS < unat (icap u (hh h))"
    using g by (simp_all add: ins_rok_def)
  have rh: "int.rep u (hh h) (wl HS)" and ri: "int.rep u (hi h) (wl (ins_ix IX key))"
    using r by (simp_all add: hraw_def)
  show len: "unat (MsIntVec_C.size_C (heap_MsIntVec_C u (hh h))) = length HS" using int.rep_len[OF rh] by simp
  have s1: "ptr_span (PTR_COERCE(32 signed word → 32 word) (idata u (hh h) +⇩p int (length HS))) ⊆ int.blk u (hh h)"
    using int.rep_cell_span[of "length HS" u "hh h"] cap by simp
  have s2: "ptr_span (PTR_COERCE(32 signed word → 32 word) (idata u (hi h) +⇩p int (nat key))) ⊆ int.blk u (hi h)"
    using int.rep_cell_span[of "nat key" u "hi h"] int.rep_cap[OF ri] ix by simp
  have dj: "int.blk u (hh h) ∩ int.blk u (hi h) = {}" using r by (simp add: hraw_def)
  have ne: "PTR_COERCE(32 signed word → 32 word) (idata u (hi h) +⇩p int (nat key)) ≠
            PTR_COERCE(32 signed word → 32 word) (idata u (hh h) +⇩p int (length HS))"
    using s1 s2 dj ptr_span_self by fastforce
  show "PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (hi h)) +⇩p key) ≠
         PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (hh h)) +⇩p uint (MsIntVec_C.size_C (heap_MsIntVec_C u (hh h))))"
    using ne k len by (simp add: uint_nat)
qed

lemma ms_heap_insert'_spec:
  assumes hr: "heap_rep s h (HS, IX)" and kr: "key < 2^31" and cmp: "heap_cmp_ok s h n"
      and n: "length IX ≤ n" and kn: "key < int n"
  shows "ms_heap_insert' h key ∙ s ⦃λr t.
     if key < 0 ∨ 2147483646 ≤ key ∨ key ∈ set HS ∨ 2147483646 ≤ length HS ∨ fst (hfields s h) = NULL
     then r = Result 0 ∧ t = s
     else hfields t h = hfields s h ∧ heap_cmp_ok t h n ∧ lframe (heap_fp s h ∪ heap_fp t h) s t ∧
          fresh_in s (heap_fp s h) (heap_fp t h) ∧
          ((r = Result 1 ∧ (∃HS' IX'. heap_rep t h (HS', IX') ∧ mset HS' = mset HS + {#key#} ∧
                                      length IX' = max (length IX) (nat key + 1))) ∨
           (r = Result 0 ∧ (∃IX'. heap_rep t h (HS, IX') ∧ length IX ≤ length IX' ∧
                                  length IX' ≤ max (length IX) (nat key + 1))))⦄"
proof -
  have raw: "hraw s h HS IX" and ok: "heap_keys_ok HS IX" and lb: "length IX ≤ ms_int_max - 1"
    using hr by (auto simp: heap_rep_pair)
  have v: "IS_VALID(MsHeap_C) s h" using raw by (simp add: hraw_def)
  have len: "unat (isize s (hh h)) = length HS" using raw int.rep_len[of s "hh h" "wl HS"] by (simp add: hraw_def)
  show ?thesis
  proof (cases "key < 0 ∨ 2147483646 ≤ key ∨ key ∈ set HS ∨ 2147483646 ≤ length HS ∨ fst (hfields s h) = NULL")
    case True
    show ?thesis
      unfolding ms_heap_insert'_def if_P[OF True]
      supply ms_heap_contains'_vcg[where HS=HS and IX=IX, runs_to_vcg]
      apply runs_to_vcg
      apply (all ‹(rule hr kr[simplified] v)?›)
      apply (rule FalseE)
      using True len by (simp add: INT_MAX_def hfields_def word_le_nat_alt split: if_splits)
  next
    case False
    then have k: "0 ≤ key" "key < 2147483646" "key ∉ set HS" "length HS < 2147483646" "fst (hfields s h) ≠ NULL"
      by auto
    show ?thesis
      unfolding ms_heap_insert'_def if_not_P[OF False]
      supply ms_heap_contains'_vcg[where HS=HS and IX=IX, runs_to_vcg]
             ins_grow_vcg[OF hr k(1,2) cmp, runs_to_vcg]
             ins_res_vcg[OF hr k(1,2,4), where n=n, runs_to_vcg]
             heap_percolate_up'_vcg[where HS="HS @ [key]" and IX="(ins_ix IX key)[nat key := int (length HS)]" and n=n, runs_to_vcg]
      apply runs_to_vcg
      apply (all ‹(rule hr kr[simplified] v cmp fresh_refl ins_post0[OF hr]; fail)?›)
      apply (all ‹(drule ins_ok_facts[OF hr k(1,2)], simp; fail)?›)
      apply (all ‹(drule (1) ins_done[OF hr k(1,2,3,4)], blast)?›)
      apply (all ‹(drule ins_tail[OF hr k(1,2,3,4)], elim conjE, assumption)?›)
      apply (all ‹(use ins_ix_facts[OF hr k(1,2)] n kn in simp; fail)?›)
      apply (all ‹(simp (no_asm) add: hmap_vec, drule ins_tail[OF hr k(1,2,3,4)], elim conjE, assumption)?›)
      apply (all ‹(frule ins_ptr_facts(1)[OF hr k(1,2,4)], simp add: hmap_vec; fail)?›)
      apply (all ‹(frule ins_ptr_facts(2)[OF hr k(1,2,4)], use k(4) in ‹simp add: scast_ucast_small›; fail)?›)
      apply (all ‹(simp add: hmap_vec; fail)?›)
      done
  qed
qed


section ‹‹ms_heap_update››

lemma heap_moved_trans:
  assumes m1: "heap_moved s h HS IX t" and m2: "heap_moved t h HS1 IX1 u"
      and e: "mset HS1 = mset HS" "length IX1 = length IX"
  shows "heap_moved s h HS IX u"
proof -
  obtain f where tf: "t = heap_w32_update f s" and f1: "lframe (int.blk s (hh h) ∪ int.blk s (hi h)) s t"
    using m1 by (auto simp: heap_moved_def)
  obtain g HS' IX' where uf: "u = heap_w32_update g t" and f2: "lframe (int.blk t (hh h) ∪ int.blk t (hi h)) t u"
      and r: "heap_rep u h (HS', IX')" "mset HS' = mset HS1" "length IX' = length IX1"
    using m2 by (auto simp: heap_moved_def)
  have b: "int.blk t (hh h) = int.blk s (hh h)" "int.blk t (hi h) = int.blk s (hi h)"
    by (simp_all add: tf int.blk_def)
  have u2: "u = heap_w32_update (g ∘ f) s" by (simp add: uf tf)
  show ?thesis
    unfolding heap_moved_def
    using r e u2 lframe_trans[OF f1 f2] b by auto
qed

lemma idx_read_moved:
  assumes m: "heap_moved s h HS IX t" and km: "key ∈ set HS"
  defines "c ≡ PTR_COERCE(32 signed word → 32 word) (idata t (hi h) +⇩p key)"
  shows "IS_VALID(MsHeap_C) t h ∧ IS_VALID(32 word) t c ∧
         (∃HS1 IX1. heap_rep t h (HS1, IX1) ∧ mset HS1 = mset HS ∧ length IX1 = length IX ∧
                    unat (SCAST(32 signed → 64) (UCAST(32 → 32 signed) (heap_w32 t c))) < length HS1)"
proof -
  obtain HS1 IX1 where r: "heap_rep t h (HS1, IX1)" "mset HS1 = mset HS" "length IX1 = length IX"
    using m by (auto simp: heap_moved_def)
  have km1: "key ∈ set HS1" using km r(2) by (metis set_mset_mset)
  note ir = idx_read[OF r(1) km1]
  have v: "IS_VALID(MsHeap_C) t h" using r(1) by (simp add: heap_rep_pair hraw_def)
  show ?thesis using ir r v unfolding c_def by blast
qed

lemma perc_down_moved_vcg:
  assumes m: "heap_moved s h HS IX t" and hr: "heap_rep s h (HS, IX)" and cmp: "heap_cmp_ok s h n"
      and n: "length IX ≤ n"
      and i: "∃HS1 IX1. heap_rep t h (HS1, IX1) ∧ mset HS1 = mset HS ∧ length IX1 = length IX ∧ unat i < length HS1"
      and Q: "⋀r u. heap_moved s h HS IX u ⟹ Q r u"
  shows "heap_percolate_down' h i ∙ t ⦃Q⦄"
proof -
  obtain HS1 IX1 where r: "heap_rep t h (HS1, IX1)" "mset HS1 = mset HS" "length IX1 = length IX" "unat i < length HS1"
    using i by blast
  obtain f where tf: "t = heap_w32_update f s" and f1: "lframe (int.blk s (hh h) ∪ int.blk s (hi h)) s t"
    using m by (auto simp: heap_moved_def)
  have raw: "hraw s h HS IX" using hr by (simp add: heap_rep_pair)
  have cmpt: "heap_cmp_ok t h n"
    unfolding tf by (rule heap_cmp_ok_w32[OF cmp raw]) (use f1 tf in ‹auto simp: heap_fp_def elim!: lframe_mono›)
  show ?thesis
    apply (rule heap_percolate_down'_vcg[OF r(1) r(4) cmpt])
    subgoal using n r(3) by simp
    subgoal for r' u by (rule Q, rule heap_moved_trans[OF m _ r(2,3)])
    done
qed

lemma ms_heap_update'_spec:
  assumes hr: "heap_rep s h (HS, IX)" and kr: "key < 2^31" and cmp: "heap_cmp_ok s h n"
      and n: "length IX ≤ n" and kn: "key < int n"
  shows "ms_heap_update' h key ∙ s ⦃λr t.
     if key ∈ set HS then r = Result 1 ∧ heap_moved s h HS IX t
     else if key < 0 ∨ 2147483646 ≤ key ∨ 2147483646 ≤ length HS ∨ fst (hfields s h) = NULL
     then r = Result 0 ∧ t = s
     else hfields t h = hfields s h ∧ heap_cmp_ok t h n ∧ lframe (heap_fp s h ∪ heap_fp t h) s t ∧
          fresh_in s (heap_fp s h) (heap_fp t h) ∧
          ((r = Result 1 ∧ (∃HS' IX'. heap_rep t h (HS', IX') ∧ mset HS' = mset HS + {#key#} ∧
                                      length IX' = max (length IX) (nat key + 1))) ∨
           (r = Result 0 ∧ (∃IX'. heap_rep t h (HS, IX') ∧ length IX ≤ length IX' ∧
                                  length IX' ≤ max (length IX) (nat key + 1))))⦄"
proof (cases "key ∈ set HS")
  case False
  show ?thesis
    unfolding ms_heap_update'_def if_not_P[OF False]
    supply ms_heap_contains'_vcg[where HS=HS and IX=IX, runs_to_vcg]
    apply runs_to_vcg
    apply (all ‹(rule hr kr[simplified])?›)
    apply (all ‹(erule notE[OF False])?›)
    apply (rule runs_to_weaken[OF ms_heap_insert'_spec[OF hr kr cmp n kn]])
    using False by (auto split: if_splits)
next
  case True
  have v: "IS_VALID(MsHeap_C) s h" using hr by (simp add: heap_rep_pair hraw_def)
  note ir = idx_read[OF hr True]
  show ?thesis
    unfolding ms_heap_update'_def if_P[OF True]
    supply ms_heap_contains'_vcg[where HS=HS and IX=IX, runs_to_vcg]
           heap_percolate_up'_vcg[where HS=HS and IX=IX and n=n, runs_to_vcg]
           perc_down_moved_vcg[where s=s and HS=HS and IX=IX and n=n, runs_to_vcg]
    apply runs_to_vcg
    apply (all ‹(rule hr kr[simplified] cmp n)?›)
    apply (all ‹(erule notE, rule True)?›)
    apply (all ‹(use True v ir in simp; fail)?›)
    apply (all ‹(drule idx_read_moved[OF _ True], simp; fail)?›)
    done
qed



section ‹Moves onto the field vectors keep the comparator fields›

lemma lframe_ded: "lframe A s t ⟹ ptr_span h ∩ A = {} ⟹ ded_eq h s t"
  by (simp add: lframe_def heaps_agree_def ded_eq_def Int_commute)

lemma ded_eq_trans: "ded_eq h s t ⟹ ded_eq h t u ⟹ ded_eq h s u"
  by (simp add: ded_eq_def)

lemma free_ints_L_partial:
  "free_pre (ghost'state_'' s) p ⟹ old_cells (heap_typing s) p (old_size (ghost'state_'' s) p) ⟹
   (⋀t. int.free_post p s t ⟹ Q (Result ()) t) ⟹ free_ints_L p ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_of_runs_to) (rule free_ints_L_vcg)

lemma ms_vec_clear'_ded:
  assumes rep: "int.rep s v xs" and dj: "ptr_span h ∩ int.blk s v = {}"
  shows "ms_vec_clear' v d ∙ s ?⦃λr t. ded_eq h s t⦄"
  unfolding ms_vec_clear'_def fold_ints_L
  supply free_ints_L_partial[runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp add: ded_eq_def; fail)?›)
  subgoal by (rule int.rep_free_pre[OF rep])
  subgoal by (rule int.rep_old_cells[OF rep])
  subgoal premises p for t
  proof -
    let ?p = "MsIntVec_C.data_C (heap_MsIntVec_C s v)"
    have ob: "{ptr_val ?p ..+ old_size (ghost'state_'' s) ?p} = int.blk s v"
      by (simp add: int.rep_old_size[OF rep] int.blk_def)
    have fr: "lframe (int.blk s v ∪ (if ?p = NULL then {} else {ptr_val ?p}))
                (heap_MsIntVec_C_update (λh. h(v := MsIntVec_C.size_C_update (λ_. 0) (h v))) s) t"
      using p(3) ob unfolding int.free_post_def Let_def by simp
    have "ptr_span h ∩ (int.blk s v ∪ (if ?p = NULL then {} else {ptr_val ?p})) = {}"
      using dj int.rep_data_in_blk[OF rep] by auto
    then have "ded_eq h (heap_MsIntVec_C_update (λh. h(v := MsIntVec_C.size_C_update (λ_. 0) (h v))) s) t"
      by (rule lframe_ded[OF fr])
    then show ?thesis by (simp add: ded_eq_def)
  qed
  done

lemma ms_vec_clear'_ded_vcg:
  "int.rep s v xs ⟹ ptr_span h ∩ int.blk s v = {} ⟹ (⋀r t. ded_eq h s t ⟹ Q r t) ⟹ ms_vec_clear' v d ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_clear'_ded]) auto

lemma ms_vec_move'_ded:
  assumes rd: "int.rep s dst ys" and dj: "ptr_span h ∩ int.blk s dst = {}"
  shows "ms_vec_move' src dst ∙ s ?⦃λr t. ded_eq h s t⦄"
  unfolding ms_vec_move'_def ms_vec_init'_def
  supply ms_vec_clear'_ded_vcg[OF rd dj, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp add: ded_eq_def)?›)
  done

text ‹Fused: ‹ms_vec_move'_spec› plus preservation of the comparator fields
  of a heap whose field is the destination (or any heap whose struct is
  disjoint from the destination's old block).›
lemma ms_vec_move'_spec_ded:
  assumes rs: "int.rep s src xs" and rd: "int.rep s dst ys"
      and dis: "src ≠ dst ⟹ int.fp s src ∩ int.fp s dst = {}" and dj: "ptr_span h ∩ int.blk s dst = {}"
  shows "ms_vec_move' src dst ∙ s ⦃λr t. ded_eq h s t ∧
     (if src = dst then t = s
      else int.rep t dst xs ∧ int.rep t src [] ∧ int.blk t src = {} ∧ int.blk t dst = int.blk s src ∧
           lframe (int.fp s src ∪ int.fp s dst) s t ∧
           (∀x ∈ int.blk s dst. ¬ fst (heap_typing t x)) ∧
           (idata s dst ≠ NULL ⟶ ghost'state_'' t (ptr_val (idata s dst)) = None))⦄"
  by (rule runs_to_partial_runs_to_fuse[OF ms_vec_move'_ded[OF rd dj] ms_vec_move'_spec[OF rs rd dis]])


section ‹Preservation of disjoint vectors and heaps›

text ‹A frame over the old and new footprint with fresh new blocks (insert,
  update) or over the old footprint (remove_min, clear, moves) preserves any
  vector or heap disjoint from the old footprint.›

lemma ins_post_frame:
  assumes "if C then r = Result 0 ∧ t = s
     else hfields t h = hfields s h ∧ heap_cmp_ok t h n ∧ lframe (heap_fp s h ∪ heap_fp t h) s t ∧
          fresh_in s (heap_fp s h) (heap_fp t h) ∧ P"
  shows "lframe (heap_fp s h ∪ heap_fp t h) s t ∧ fresh_in s (heap_fp s h) (heap_fp t h)"
  using assms by (cases C) (auto simp: fresh_in_def)

lemma upd_post_frame:
  assumes "if key ∈ set HS then r = Result 1 ∧ heap_moved s h HS IX t
     else if C then r = Result 0 ∧ t = s
     else hfields t h = hfields s h ∧ heap_cmp_ok t h n ∧ lframe (heap_fp s h ∪ heap_fp t h) s t ∧
          fresh_in s (heap_fp s h) (heap_fp t h) ∧ P"
  shows "lframe (heap_fp s h ∪ heap_fp t h) s t ∧ fresh_in s (heap_fp s h) (heap_fp t h)"
proof (cases "key ∈ set HS")
  case True
  then have m: "heap_moved s h HS IX t" using assms by simp
  have fr: "lframe (heap_fp s h) s t" by (rule heap_moved_frame[OF m])
  obtain f where tf: "t = heap_w32_update f s" using m by (auto simp: heap_moved_def)
  have fp: "heap_fp t h = heap_fp s h" by (simp add: tf heap_fp_def int.blk_def)
  show ?thesis using fr fp by (simp add: fresh_refl)
next
  case False
  then show ?thesis using ins_post_frame[of C r t s h n P] assms by simp
qed

context vec_inst
begin

lemma heap_op_other_fresh:
  assumes "rep s w ys" "lframe (heap_fp s h ∪ heap_fp t h) s t" "fresh_in s (heap_fp s h) (heap_fp t h)"
          "fp s w ∩ heap_fp s h = {}"
  shows "rep t w ys ∧ fp t w = fp s w"
  using rep_frame_fresh[OF assms(1-3)] assms(4) by (simp add: Int_commute)

lemma ms_heap_remove_min'_other:
  assumes a: "heap_rep s h (HS, IX)" "heap_cmp_ok s h n" "length IX ≤ n"
      and out: "HS ≠ [] ⟹ IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) out) ∧
                  ptr_span out ∩ heap_fp s h = {}"
      and w: "rep s w ys" "fp s w ∩ heap_fp s h = {}" "fp s w ∩ ptr_span out = {}"
  shows "ms_heap_remove_min' h out ∙ s ⦃λr t. rep t w ys ∧ fp t w = fp s w⦄"
  apply (rule runs_to_weaken[OF ms_heap_remove_min'_spec[OF a out]])
   apply assumption
  subgoal premises p for r t
  proof (cases "HS = []")
    case True then show ?thesis using w(1) p by simp
  next
    case False
    have fr: "lframe (heap_fp s h ∪ ptr_span out) s t" using p False by simp
    show ?thesis using rep_frame[OF w(1) fr] w(2,3) by (auto simp: Int_commute)
  qed
  done

lemma ms_heap_clear'_other:
  assumes a: "heap_rep s h (HS, IX)" and w: "rep s w ys" "fp s w ∩ heap_fp s h = {}"
  shows "ms_heap_clear' h d ∙ s ⦃λr t. rep t w ys ∧ fp t w = fp s w⦄"
  apply (rule runs_to_weaken[OF ms_heap_clear'_spec[OF a]])
  subgoal for r t using heap_op_other[OF w(1) _ w(2), of t] by blast
  done

lemma ms_heap_insert'_other:
  assumes a: "heap_rep s h (HS, IX)" "key < 2^31" "heap_cmp_ok s h n" "length IX ≤ n" "key < int n"
      and w: "rep s w ys" "fp s w ∩ heap_fp s h = {}"
  shows "ms_heap_insert' h key ∙ s ⦃λr t. rep t w ys ∧ fp t w = fp s w⦄"
  apply (rule runs_to_weaken[OF ms_heap_insert'_spec[OF a]])
  subgoal for r t
    using heap_op_other_fresh[OF w(1) ins_post_frame[THEN conjunct1] ins_post_frame[THEN conjunct2] w(2)] by blast
  done

lemma ms_heap_update'_other:
  assumes a: "heap_rep s h (HS, IX)" "key < 2^31" "heap_cmp_ok s h n" "length IX ≤ n" "key < int n"
      and w: "rep s w ys" "fp s w ∩ heap_fp s h = {}"
  shows "ms_heap_update' h key ∙ s ⦃λr t. rep t w ys ∧ fp t w = fp s w⦄"
  apply (rule runs_to_weaken[OF ms_heap_update'_spec[OF a]])
  subgoal for r t
    using heap_op_other_fresh[OF w(1) upd_post_frame[THEN conjunct1] upd_post_frame[THEN conjunct2] w(2)] by blast
  done

end

text ‹A second heap disjoint from the first survives too.›

lemma heap_frame_fresh_other_heap:
  assumes "heap_rep s h' X" "lframe (heap_fp s h ∪ heap_fp t h) s t" "fresh_in s (heap_fp s h) (heap_fp t h)"
          "heap_fp s h ∩ heap_fp s h' = {}"
  shows "heap_rep t h' X ∧ heap_fp t h' = heap_fp s h' ∧ hfields t h' = hfields s h'"
  using heap_rep_frame_fresh[OF assms(1-4)] by simp

lemma ms_heap_remove_min'_other_heap:
  assumes a: "heap_rep s h (HS, IX)" "heap_cmp_ok s h n" "length IX ≤ n"
      and out: "HS ≠ [] ⟹ IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) out) ∧
                  ptr_span out ∩ heap_fp s h = {}"
      and o: "heap_rep s h' X" "heap_fp s h ∩ heap_fp s h' = {}" "ptr_span out ∩ heap_fp s h' = {}"
  shows "ms_heap_remove_min' h out ∙ s ⦃λr t. heap_rep t h' X ∧ heap_fp t h' = heap_fp s h' ∧ hfields t h' = hfields s h'⦄"
  apply (rule runs_to_weaken[OF ms_heap_remove_min'_spec[OF a out]])
   apply assumption
  subgoal premises p for r t
  proof (cases "HS = []")
    case True then show ?thesis using o(1) p by simp
  next
    case False
    have fr: "lframe (heap_fp s h ∪ ptr_span out) s t" using p False by simp
    show ?thesis by (rule heap_rep_frame[OF o(1) fr]) (use o(2,3) in auto)
  qed
  done

lemma ms_heap_clear'_other_heap:
  assumes a: "heap_rep s h (HS, IX)" and o: "heap_rep s h' X" "heap_fp s h ∩ heap_fp s h' = {}"
  shows "ms_heap_clear' h d ∙ s ⦃λr t. heap_rep t h' X ∧ heap_fp t h' = heap_fp s h' ∧ hfields t h' = hfields s h'⦄"
  apply (rule runs_to_weaken[OF ms_heap_clear'_spec[OF a]])
  subgoal for r t using heap_rep_frame[OF o(1) _ o(2), of t] by blast
  done

lemma ms_heap_insert'_other_heap:
  assumes a: "heap_rep s h (HS, IX)" "key < 2^31" "heap_cmp_ok s h n" "length IX ≤ n" "key < int n"
      and o: "heap_rep s h' X" "heap_fp s h ∩ heap_fp s h' = {}"
  shows "ms_heap_insert' h key ∙ s ⦃λr t. heap_rep t h' X ∧ heap_fp t h' = heap_fp s h' ∧ hfields t h' = hfields s h'⦄"
  apply (rule runs_to_weaken[OF ms_heap_insert'_spec[OF a]])
  subgoal for r t
    using heap_frame_fresh_other_heap[OF o(1) ins_post_frame[THEN conjunct1] ins_post_frame[THEN conjunct2] o(2)] by blast
  done

lemma ms_heap_update'_other_heap:
  assumes a: "heap_rep s h (HS, IX)" "key < 2^31" "heap_cmp_ok s h n" "length IX ≤ n" "key < int n"
      and o: "heap_rep s h' X" "heap_fp s h ∩ heap_fp s h' = {}"
  shows "ms_heap_update' h key ∙ s ⦃λr t. heap_rep t h' X ∧ heap_fp t h' = heap_fp s h' ∧ hfields t h' = hfields s h'⦄"
  apply (rule runs_to_weaken[OF ms_heap_update'_spec[OF a]])
  subgoal for r t
    using heap_frame_fresh_other_heap[OF o(1) upd_post_frame[THEN conjunct1] upd_post_frame[THEN conjunct2] o(2)] by blast
  done

end
