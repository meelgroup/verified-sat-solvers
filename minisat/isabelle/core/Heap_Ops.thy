(* Remaining order-heap operations (c/minisat_heap.c): remove_min, clear,
   insert, update, build.  Continuation of Heap.thy. *)
theory Heap_Ops
  imports Heap
begin

text ‹A ‹modify› rule that names the new state instead of substituting it,
  keeping the verification conditions small.›
lemma modify_gen:
  assumes "⋀t. t = f s ⟹ Q (Result ()) t" shows "modify f ∙ s ⦃Q⦄"
  using assms[OF refl] by runs_to_vcg

section ‹‹ms_heap_remove_min››

lemma w32_hmap_comm:
  "heap_w32_update g (heap_MsHeap_C_map h F s) = heap_MsHeap_C_map h F (heap_w32_update g s)"
  by (cases s) (simp add: heap_MsHeap_C_map_def heap_MsHeap_C_def)

text ‹The state reached by ‹ms_heap_remove_min› before percolating (written as
  the verification-condition generator produces it).›
lemma rm_state:
  assumes hr: "heap_rep s h (HS, IX)" and ne: "HS ≠ []"
  defines "S4 ≡ heap_w32_update
              ((λa. a(PTR_COERCE(32 signed word → 32 word)
                       (MsIntVec_C.data_C (heap_MsIntVec_C s (hi h)) +⇩p
                        sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word)
                             (MsIntVec_C.data_C (heap_MsIntVec_C s (hh h)))))) := - 1)) ∘
               ((λa. a(PTR_COERCE(32 signed word → 32 word)
                        (MsIntVec_C.data_C (heap_MsIntVec_C s (hi h)) +⇩p
                         sint (a (PTR_COERCE(32 signed word → 32 word)
                               (MsIntVec_C.data_C (heap_MsIntVec_C s (hh h)))))) := 0)) ∘
                (λa. a(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (hh h))) :=
                         a (PTR_COERCE(32 signed word → 32 word)
                             (MsIntVec_C.data_C (heap_MsIntVec_C s (hh h)) +⇩p
                              uint (MsIntVec_C.size_C (heap_MsIntVec_C s (hh h)) - 1)))))))
              (heap_MsHeap_C_map h (λ_. heap_C_update (MsIntVec_C.size_C_update (λa. a - 1)) (heap_MsHeap_C s h)) s)"
  shows "heap_rep S4 h (take (length HS - 1) (HS[0 := last HS]), IX[nat (last HS) := 0, nat (HS ! 0) := -1]) ∧
         hfields S4 h = hfields s h ∧ heap_fp S4 h = heap_fp s h ∧ lframe (heap_fp s h) s S4 ∧
         unat (MsIntVec_C.size_C (heap_MsIntVec_C S4 (hh h))) = length HS - 1 ∧
         sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (hh h))))) = HS ! 0"
proof -
  have raw: "hraw s h HS IX" and ok: "heap_keys_ok HS IX" and lb: "length IX ≤ ms_int_max - 1"
    using hr by (auto simp: heap_rep_pair)
  let ?n = "length HS"
  have len: "unat (isize s (hh h)) = ?n" using raw int.rep_len[of s "hh h" "wl HS"] by (simp add: hraw_def)
  have sz0: "isize s (hh h) ≠ 0" using len ne by auto
  have ul: "uint (isize s (hh h) - 1) = int (?n - 1)"
    using len sz0 by (simp add: uint_nat unat_minus_one)
  have rg: "∀k∈set HS ∪ set IX. - (2^31) ≤ k ∧ k < 2^31" by (rule heap_keys_range[OF ok lb])
  have lm: "last HS ∈ set HS" "HS ! 0 ∈ set HS" using ne by auto
  have kb: "⋀k. k ∈ set HS ⟹ 0 ≤ k ∧ nat k < length IX" using ok by (auto simp: heap_keys_ok_def)
  let ?c0 = "PTR_COERCE(32 signed word → 32 word) (idata s (hh h))"
  let ?cl = "PTR_COERCE(32 signed word → 32 word) (idata s (hh h) +⇩p uint (isize s (hh h) - 1))"
  have c0: "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (idata s (hh h) +⇩p 0)) ∧
            sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (idata s (hh h) +⇩p 0))) = HS ! 0"
    using hraw_heap_cell[OF raw, of 0] ne by simp
  have x0: "sint (heap_w32 s ?c0) = HS ! 0" using c0 by simp
  have wl: "heap_w32 s ?cl = word_of_int (last HS)"
    using hraw_heap_w[OF raw, of "int (?n - 1)"] ne by (simp add: ul last_conv_nth)
  define s1 where "s1 = heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word) (idata s (hh h) +⇩p 0) := word_of_int (last HS))) s"
  have h1: "hraw s1 h (HS[0 := last HS]) IX ∧ heap_fp s1 h = heap_fp s h ∧ lframe (int.blk s (hh h)) s s1"
    using hraw_set_heap[OF raw, of 0 "last HS"] ne rg lm unfolding s1_def by auto
  define s2 where "s2 = heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word) (idata s1 (hi h) +⇩p last HS) := word_of_int 0)) s1"
  have h2: "hraw s2 h (HS[0 := last HS]) (IX[nat (last HS) := 0]) ∧ heap_fp s2 h = heap_fp s1 h ∧ lframe (int.blk s1 (hi h)) s1 s2"
    using hraw_set_idx[OF h1[THEN conjunct1], of "last HS" 0] kb[OF lm(1)] unfolding s2_def by simp
  define s3 where "s3 = heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word) (idata s2 (hi h) +⇩p HS ! 0) := word_of_int (-1))) s2"
  have h3: "hraw s3 h (HS[0 := last HS]) (IX[nat (last HS) := 0, nat (HS ! 0) := -1]) ∧ heap_fp s3 h = heap_fp s2 h ∧ lframe (int.blk s2 (hi h)) s2 s3"
    using hraw_set_idx[OF h2[THEN conjunct1], of "HS ! 0" "-1"] kb[OF lm(2)] unfolding s3_def by simp
  define s4 where "s4 = heap_MsHeap_C_map h (λ_. heap_C_update (MsIntVec_C.size_C_update (λa. a - 1)) (heap_MsHeap_C s3 h)) s3"
  have eq: "S4 = s4"
    unfolding S4_def s4_def s3_def s2_def s1_def w32_hmap_comm
    using wl x0 rg lm by (simp add: comp_def fun_upd_apply sint_wi heap_MsHeap_C_def)
  let ?H1 = "HS[0 := last HS]" and ?I3 = "IX[nat (last HS) := 0, nat (HS ! 0) := -1]"
  have r3: "int.rep s3 (hh h) (wl ?H1)" "int.rep s3 (hi h) (wl ?I3)" "IS_VALID(MsHeap_C) s3 h"
    using h3 by (auto simp: hraw_def)
  have hv4: "heap_MsIntVec_C s4 (hh h) = MsIntVec_C.size_C_update (λa. a - 1) (heap_MsIntVec_C s3 (hh h))"
            "heap_MsIntVec_C s4 (hi h) = heap_MsIntVec_C s3 (hi h)"
    using hmap_vec[of h _ s3] by (simp_all add: s4_def)
  have ot: "heap_typing s4 = heap_typing s3" "ghost'state_'' s4 = ghost'state_'' s3" "heap_w32 s4 = heap_w32 s3"
    by (simp_all add: s4_def hmap_other)
  have sz3: "unat (isize s3 (hh h)) = ?n" using int.rep_len[OF r3(1)] by simp
  have nz3: "isize s3 (hh h) ≠ 0" using sz3 ne by (metis length_0_conv unat_0)
  have sz4: "unat (isize s4 (hh h)) = ?n - 1" using sz3 nz3 hv4(1) by (simp add: unat_minus_one)
  have rh4: "int.rep s4 (hh h) (take (?n - 1) (wl ?H1)) ∧ int.blk s4 (hh h) = int.blk s3 (hh h)"
    using int.rep_truncate[OF r3(1) ot(1,2), of "?n - 1"] hv4(1) sz4 ot(3) by simp
  have ri4: "int.rep s4 (hi h) (wl ?I3) ∧ int.blk s4 (hi h) = int.blk s3 (hi h)"
    using int.rep_update[OF r3(2) ot(1,2), of "wl ?I3"] hv4(2) ot(3) int.rep_len[OF r3(2)] int.rep_cap[OF r3(2)]
          int.rep_cell_val[OF r3(2)] by simp
  note ko = heap_keys_ok_remove0[OF ok ne]
  have hraw4: "hraw s4 h (take (?n - 1) ?H1) ?I3"
    using h3 rh4 ri4 ot by (auto simp: hraw_def take_map dest: in_set_takeD)
  have rep4: "heap_rep s4 h (take (?n - 1) ?H1, ?I3)" using hraw4 ko lb by (simp add: heap_rep_pair)
  have hf: "hfields s4 h = hfields s h"
    using hfields_map[of h _ s3] by (simp add: s4_def hfields_def s3_def s2_def s1_def)
  have fp4: "heap_fp s4 h = heap_fp s h" using h1 h2 h3 rh4 ri4 by (simp add: heap_fp_def)
  have b1: "int.blk s1 (hi h) = int.blk s (hi h)" "int.blk s2 (hi h) = int.blk s (hi h)"
    by (simp_all add: s1_def s2_def int.blk_def)
  have f4: "lframe (ptr_span h) s3 s4" unfolding s4_def by (rule lframe_heap_MsHeap_C_map0)
  have fr: "lframe (heap_fp s h) s s4"
    by (rule lframe_mono[OF lframe_trans[OF lframe_trans[OF lframe_trans[OF h1[THEN conjunct2, THEN conjunct2]
              h2[THEN conjunct2, THEN conjunct2]] h3[THEN conjunct2, THEN conjunct2]] f4]])
       (use b1 in ‹auto simp: heap_fp_def›)
  show ?thesis using eq rep4 hf fp4 fr sz4 hv4 x0 by simp
qed


lemma split_w32 : "heap_w32_update (f ∘ g) s = heap_w32_update f (heap_w32_update g s)"
  by simp

lemma rm_out:
  fixes q :: "32 word ptr" and v :: "32 word"
  assumes r: "heap_rep T h X" and hf: "hfields T h = hfields s h" and fp: "heap_fp T h = heap_fp s h"
      and fr: "lframe (heap_fp s h) s T" and ov: "IS_VALID(32 word) s q" and od: "ptr_span q ∩ heap_fp s h = {}"
  defines "T' ≡ heap_w32_update (λa. a(q := v)) T"
  shows "heap_rep T' h X ∧ hfields T' h = hfields s h ∧ heap_fp T' h = heap_fp s h ∧
         lframe (heap_fp s h ∪ ptr_span q) s T' ∧ heap_w32 T' q = v ∧ IS_VALID(32 word) T q"
proof -
  have f1: "lframe (ptr_span q) T T'" unfolding T'_def by (rule lframe_heap_w32_upd0) (simp add: fun_upd_apply)
  have "heap_rep T' h X ∧ heap_fp T' h = heap_fp T h ∧ hfields T' h = hfields T h"
    by (rule heap_rep_frame[OF r f1]) (use od fp in ‹auto simp: Int_commute›)
  moreover have "IS_VALID(32 word) T q" using lframe_valid[OF fr, of q] ov od by (simp add: Int_commute)
  ultimately show ?thesis using hf fp lframe_trans[OF fr f1] by (simp add: T'_def)
qed

lemma rm_after:
  fixes q :: "32 word ptr" and v :: "32 word"
  assumes m: "heap_moved S h HS4 IX4 t" and hf: "hfields S h = hfields s h" and fp: "heap_fp S h = heap_fp s h"
      and fr: "lframe (heap_fp s h) s S" and ov: "IS_VALID(32 word) s q" and od: "ptr_span q ∩ heap_fp s h = {}"
  shows "IS_VALID(32 word) t q ∧
         (∃HS' IX'. heap_rep (heap_w32_update (λa. a(q := v)) t) h (HS', IX') ∧ mset HS' = mset HS4 ∧ length IX' = length IX4) ∧
         hfields (heap_w32_update (λa. a(q := v)) t) h = hfields s h ∧
         heap_fp (heap_w32_update (λa. a(q := v)) t) h = heap_fp s h ∧
         lframe (heap_fp s h ∪ ptr_span q) s (heap_w32_update (λa. a(q := v)) t) ∧
         heap_w32 (heap_w32_update (λa. a(q := v)) t) q = v"
proof -
  obtain HS' IX' f where r: "heap_rep t h (HS', IX')" "mset HS' = mset HS4" "length IX' = length IX4"
      and tf: "t = heap_w32_update f S" and f1: "lframe (int.blk S (hh h) ∪ int.blk S (hi h)) S t"
    using m by (auto simp: heap_moved_def)
  have hft: "hfields t h = hfields s h" using hf by (simp add: tf hfields_def)
  have fpt: "heap_fp t h = heap_fp s h" using fp by (simp add: tf heap_fp_def int.blk_def)
  have frt: "lframe (heap_fp s h) s t"
    by (rule lframe_mono[OF lframe_trans[OF fr f1]]) (use fp in ‹auto simp: heap_fp_def›)
  note o = rm_out[OF r(1) hft fpt frt ov od, of v]
  show ?thesis using o r(2,3) by blast
qed

lemma ms_heap_remove_min'_spec:
  assumes hr: "heap_rep s h (HS, IX)" and cmp: "heap_cmp_ok s h n" and n: "length IX ≤ n"
  assumes out: "HS ≠ [] ⟹ IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) out) ∧
                  ptr_span out ∩ heap_fp s h = {}"
  shows "ms_heap_remove_min' h out ∙ s ⦃λr t.
     if HS = [] then r = Result 0 ∧ t = s
     else r = Result 1 ∧ sint (heap_w32 t (PTR_COERCE(32 signed word → 32 word) out)) = HS ! 0 ∧
          (∃HS' IX'. heap_rep t h (HS', IX') ∧ mset HS' = mset HS - {#HS ! 0#} ∧ length IX' = length IX) ∧
          hfields t h = hfields s h ∧ heap_fp t h = heap_fp s h ∧ lframe (heap_fp s h ∪ ptr_span out) s t⦄"
proof -
  have raw: "hraw s h HS IX" and ok: "heap_keys_ok HS IX" and lb: "length IX ≤ ms_int_max - 1"
    using hr by (auto simp: heap_rep_pair)
  have v: "IS_VALID(MsHeap_C) s h" using raw by (simp add: hraw_def)
  have len: "unat (isize s (hh h)) = length HS" using raw int.rep_len[of s "hh h" "wl HS"] by (simp add: hraw_def)
  show ?thesis
  proof (cases "HS = []")
    case True
    then have "isize s (hh h) = 0" using len by (simp add: unat_eq_zero)
    then show ?thesis unfolding ms_heap_remove_min'_def using v True by runs_to_vcg simp_all
  next
    case ne: False
    note rm = rm_state[OF hr ne]
    note rr = conjunct1[OF rm] conjunct1[OF conjunct2[OF rm]] conjunct1[OF conjunct2[OF conjunct2[OF rm]]]
              conjunct1[OF conjunct2[OF conjunct2[OF conjunct2[OF rm]]]]
    let ?HS4 = "take (length HS - 1) (HS[0 := last HS])" and ?IX4 = "IX[nat (last HS) := 0, nat (HS ! 0) := -1]"
    have nz: "isize s (hh h) ≠ 0" using len ne by (metis length_0_conv unat_0)
    have ul: "uint (isize s (hh h) - 1) = int (length HS - 1)"
      using len nz by (simp add: uint_nat unat_minus_one)
    have rg: "∀k∈set HS ∪ set IX. - (2^31) ≤ k ∧ k < 2^31" by (rule heap_keys_range[OF ok lb])
    have kb: "⋀k. k ∈ set HS ⟹ 0 ≤ k ∧ nat k < length IX" using ok by (auto simp: heap_keys_ok_def)
    have lm: "last HS ∈ set HS" "HS ! 0 ∈ set HS" using ne by auto
    have c0: "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (idata s (hh h) +⇩p 0))"
      using hraw_heap_cell[OF raw, of 0] ne by simp
    have cl: "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (idata s (hh h) +⇩p int (length HS - 1))) ∧
              sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (idata s (hh h) +⇩p int (length HS - 1)))) = last HS"
      using hraw_heap_cell[OF raw, of "int (length HS - 1)"] ne by (simp add: last_conv_nth)
    have il: "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (idata s (hi h) +⇩p last HS))"
      using hraw_idx_cell[OF raw, of "last HS"] kb[OF lm(1)] by simp
    have i0: "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (idata s (hi h) +⇩p HS ! 0))"
      using hraw_idx_cell[OF raw, of "HS ! 0"] kb[OF lm(2)] by simp
    have cmp4: "heap_cmp_ok (heap_w32_update
              ((λa. a(PTR_COERCE(32 signed word → 32 word)
                       (MsIntVec_C.data_C (heap_MsIntVec_C s (hi h)) +⇩p
                        sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word)
                             (MsIntVec_C.data_C (heap_MsIntVec_C s (hh h)))))) := - 1)) ∘
               ((λa. a(PTR_COERCE(32 signed word → 32 word)
                        (MsIntVec_C.data_C (heap_MsIntVec_C s (hi h)) +⇩p
                         sint (a (PTR_COERCE(32 signed word → 32 word)
                               (MsIntVec_C.data_C (heap_MsIntVec_C s (hh h)))))) := 0)) ∘
                (λa. a(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (hh h))) :=
                         a (PTR_COERCE(32 signed word → 32 word)
                             (MsIntVec_C.data_C (heap_MsIntVec_C s (hh h)) +⇩p
                              uint (MsIntVec_C.size_C (heap_MsIntVec_C s (hh h)) - 1)))))))
              (heap_MsHeap_C_map h (λ_. heap_C_update (MsIntVec_C.size_C_update (λa. a - 1)) (heap_MsHeap_C s h)) s)) h n"
      apply (rule heap_cmp_ok_frame[OF cmp _ _ rr(2) v, where B="{}"])
        apply (simp only: Un_empty_right, rule rr(4))
       apply (simp only: fresh_in_def ball_empty)
      apply (subst rr(3), rule Un_upper1)
      done
    have od: "ptr_span (PTR_COERCE(32 signed word → 32 word) out) ∩ heap_fp s h = {}"
      using out[OF ne] by simp
    note ko = heap_keys_ok_remove0[OF ok ne]
    note B2 = rm_out[OF rr(1) rr(2) rr(3) rr(4) out[OF ne, THEN conjunct1] od,
       of "heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (hh h))))"]
    show ?thesis
      unfolding ms_heap_remove_min'_def
      supply heap_percolate_down'_vcg[where HS="?HS4" and IX="?IX4" and n=n, runs_to_vcg]
      apply runs_to_vcg
      apply (all ‹(insert rm cmp4 c0 cl il i0 len nz ul n ne, simp; fail)?›)
      apply (all ‹(rule v rr(1))?›)
      apply (all ‹(drule rm_after[OF _ rr(2,3,4) out[OF ne, THEN conjunct1] od,
                     where v="heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (hh h))))"])?›)
      apply (all ‹(insert B2 ko rm len nz ne out, simp; fail)?›)
      apply (all ‹(rule rr(1)[simplified])?›)
      apply (all ‹(insert rm, simp add: word_less_nat_alt; fail)?›)
      apply (subst split_w32)
      apply (rule exI[of _ "take (length HS - Suc 0) (HS[0 := last HS])"], rule exI[of _ "IX[nat (last HS) := 0, nat (HS ! 0) := - 1]"])
      apply (intro conjI)
        apply (rule B2[THEN conjunct1, unfolded One_nat_def])
       apply (rule ko[THEN conjunct2, THEN conjunct1, unfolded One_nat_def])
      apply (rule ko[THEN conjunct2, THEN conjunct2])
      done
  qed
qed


section ‹‹ms_heap_clear››

definition clr :: "int list ⇒ int list ⇒ nat ⇒ int list" where
  "clr HS IX j = map (λk. if int k ∈ set (take j HS) then -1 else IX ! k) [0..<length IX]"

lemma clr_0: "clr HS IX 0 = IX"
  by (simp add: clr_def map_nth)

lemma clr_step:
  assumes "j < length HS" "0 ≤ HS ! j" "nat (HS ! j) < length IX"
  shows "clr HS IX (Suc j) = (clr HS IX j)[nat (HS ! j) := -1]"
  using assms by (auto simp: clr_def take_Suc_conv_app_nth nth_list_update intro!: nth_equalityI)

lemma clr_all:
  assumes "heap_keys_ok HS IX"
  shows "clr HS IX (length HS) = replicate (length IX) (-1)"
  using assms by (auto simp: clr_def heap_keys_ok_def intro!: nth_equalityI)

lemma clr_range: "∀k∈set IX. P k ⟹ P (-1) ⟹ ∀k∈set (clr HS IX j). P k"
  by (auto simp: clr_def)

definition clr_inv :: "lifted_globals ⇒ MsHeap_C ptr ⇒ int list ⇒ int list ⇒ 64 word ⇒ lifted_globals ⇒ bool" where
  "clr_inv s h HS IX j u ≡ unat j ≤ length HS ∧ (∃f. u = heap_w32_update f s) ∧
     hraw u h HS (clr HS IX (unat j)) ∧ lframe (int.blk s (hi h)) s u"

lemma clr_loop:
  assumes hr: "heap_rep s h (HS, IX)"
  shows "(whileLoop (λi s. i < MsIntVec_C.size_C (heap_C (heap_MsHeap_C s h)))
          (λi. do {
                guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
                         (MsIntVec_C.data_C (heap_C (heap_MsHeap_C s h)) +⇩p uint i)));
                guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
                         (MsIntVec_C.data_C (indices_C (heap_MsHeap_C s h)) +⇩p
                          sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word)
                              (MsIntVec_C.data_C (heap_C (heap_MsHeap_C s h)) +⇩p uint i))))));
                modify (λs. heap_w32_update
                       (λa. a(PTR_COERCE(32 signed word → 32 word)
                               (MsIntVec_C.data_C (indices_C (heap_MsHeap_C s h)) +⇩p
                                sint (a (PTR_COERCE(32 signed word → 32 word)
                                    (MsIntVec_C.data_C (heap_C (heap_MsHeap_C s h)) +⇩p uint i)))) := - 1)) s);
                return (i + 1)
              }) 0 :: (unit, 64 word, lifted_globals) spec_monad) ∙ s
         ⦃λr u. ∃j. r = Result j ∧ unat j = length HS ∧ clr_inv s h HS IX j u⦄"
proof (rule runs_to_whileLoop_res'[where I="clr_inv s h HS IX" and R="measure (λ(j, s). length HS - unat j)"])
  have raw: "hraw s h HS IX" and ok: "heap_keys_ok HS IX" and lb: "length IX ≤ ms_int_max - 1"
    using hr by (auto simp: heap_rep_pair)
  show "wf (measure (λ(j, s). length HS - unat j))" by simp
  show "clr_inv s h HS IX 0 s"
    unfolding clr_inv_def clr_0
    by (intro conjI exI[of _ "λ_. heap_w32 s"]) (simp_all add: raw lg_w32_self[symmetric] clr_0)
  fix j u
  assume inv: "clr_inv s h HS IX j u"
  obtain f where uf: "u = heap_w32_update f s" and r: "hraw u h HS (clr HS IX (unat j))"
      and jl: "unat j ≤ length HS" and fr: "lframe (int.blk s (hi h)) s u"
    using inv by (auto simp: clr_inv_def)
  have len: "unat (isize u (hh h)) = length HS" using r int.rep_len[of u "hh h" "wl HS"] by (simp add: hraw_def)
  have lc: "length (clr HS IX (unat j)) = length IX" by (simp add: clr_def)
  { assume "¬ j < MsIntVec_C.size_C (heap_C (heap_MsHeap_C u h))"
    then show "∃j'. Result j = Result j' ∧ unat j' = length HS ∧ clr_inv s h HS IX j' u"
      using inv len jl by (auto simp: word_less_nat_alt) }
  assume c: "j < MsIntVec_C.size_C (heap_C (heap_MsHeap_C u h))"
  have jl': "unat j < length HS" using c len by (simp add: word_less_nat_alt)
  have km: "HS ! unat j ∈ set HS" using jl' by simp
  have kb: "0 ≤ HS ! unat j" "nat (HS ! unat j) < length IX" using ok km by (auto simp: heap_keys_ok_def)
  have cj: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (idata u (hh h) +⇩p uint j)) ∧
            sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (idata u (hh h) +⇩p uint j))) = HS ! unat j"
    using hraw_heap_cell[OF r, of "uint j"] jl' by (simp only: nat_uint_eq uint_ge_0 simp_thms)
  have hv: "heap_w32 u (PTR_COERCE(32 signed word → 32 word) (idata u (hh h) +⇩p uint j)) = word_of_int (HS ! unat j)"
    using hraw_heap_w[OF r, of "uint j"] jl' by (simp only: nat_uint_eq uint_ge_0 simp_thms)
  have ci: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (idata u (hi h) +⇩p HS ! unat j))"
    using hraw_idx_cell[OF r, of "HS ! unat j"] kb lc by simp
  define u1 where "u1 = heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word) (idata u (hi h) +⇩p HS ! unat j) := word_of_int (-1))) u"
  have s1: "hraw u1 h HS ((clr HS IX (unat j))[nat (HS ! unat j) := -1]) ∧ heap_fp u1 h = heap_fp u h ∧ lframe (int.blk u (hi h)) u u1"
    using hraw_set_idx[OF r, of "HS ! unat j" "-1"] kb lc unfolding u1_def by simp
  have j1: "unat (j + 1) = Suc (unat j)"
    using jl' lb heap_keys_ok_def[of HS IX] ok by (intro unat_plus1_small) (auto simp: ms_int_max_def)
  have bl: "int.blk u (hi h) = int.blk s (hi h)" by (simp add: uf int.blk_def)
  have inv': "clr_inv s h HS IX (j + 1) u1"
    unfolding clr_inv_def
    using s1 j1 jl' clr_step[OF jl' kb] lframe_trans[OF fr s1[THEN conjunct2, THEN conjunct2]] bl
    by (auto simp: u1_def uf intro!: exI[of _ "λ_. heap_w32 u1"])
  have eq: "heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word) (idata u (hi h) +⇩p
                 sint (a (PTR_COERCE(32 signed word → 32 word) (idata u (hh h) +⇩p uint j)))) := - 1)) u = u1"
    using hv kb km heap_keys_range[OF ok lb] by (simp add: u1_def sint_wi)
  show "(do {
                guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
                         (MsIntVec_C.data_C (heap_C (heap_MsHeap_C s h)) +⇩p uint j)));
                guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
                         (MsIntVec_C.data_C (indices_C (heap_MsHeap_C s h)) +⇩p
                          sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word)
                              (MsIntVec_C.data_C (heap_C (heap_MsHeap_C s h)) +⇩p uint j))))));
                modify (λs. heap_w32_update
                       (λa. a(PTR_COERCE(32 signed word → 32 word)
                               (MsIntVec_C.data_C (indices_C (heap_MsHeap_C s h)) +⇩p
                                sint (a (PTR_COERCE(32 signed word → 32 word)
                                    (MsIntVec_C.data_C (heap_C (heap_MsHeap_C s h)) +⇩p uint j)))) := - 1)) s);
                return (j + 1)
              }) ∙ u ⦃λr t. ∀b. r = Result b ⟶ clr_inv s h HS IX b t ∧ ((b, t), (j, u)) ∈ measure (λ(j, s). length HS - unat j)⦄"
    apply runs_to_vcg
    subgoal using cj by simp
    subgoal using cj ci by simp
    subgoal using inv' eq by simp
    subgoal using j1 jl' by simp
    done
qed


lemma ms_heap_clear'_spec:
  assumes hr: "heap_rep s h (HS, IX)"
  shows "ms_heap_clear' h d ∙ s ⦃λr t. heap_rep t h ([], replicate (length IX) (-1)) ∧
           lframe (heap_fp s h) s t ∧ heap_fp t h ⊆ heap_fp s h ∧
           (d ≠ 0 ⟶ (∀x∈int.blk s (hh h). ¬ fst (heap_typing t x)))⦄"
proof -
  have raw: "hraw s h HS IX" and ok: "heap_keys_ok HS IX" and lb: "length IX ≤ ms_int_max - 1"
    using hr by (auto simp: heap_rep_pair)
  have v: "IS_VALID(MsHeap_C) s h" using raw by (simp add: hraw_def)
  show ?thesis
    unfolding ms_heap_clear'_def
    apply runs_to_vcg
    subgoal by (rule v)
    apply (rule runs_to_weaken[OF clr_loop[OF hr]])
    apply (elim exE conjE)
    subgoal premises p for r u j
    proof -
      obtain f where uf: "u = heap_w32_update f s" and ru: "hraw u h HS (clr HS IX (unat j))"
          and fr: "lframe (int.blk s (hi h)) s u"
        using p(3) by (auto simp: clr_inv_def)
      have cl: "clr HS IX (unat j) = replicate (length IX) (-1)" using p(2) clr_all[OF ok] by simp
      have rh: "int.rep u (hh h) (wl HS)" and ri: "int.rep u (hi h) (wl (replicate (length IX) (-1)))"
        using ru cl by (auto simp: hraw_def)
      have dj: "int.fp u (hh h) ∩ int.fp u (hi h) = {}"
        using ru hh_hi_disj[of h] hh_span[of h] hi_span[of h] by (auto simp: hraw_def int.fp_def)
      have vu: "IS_VALID(MsHeap_C) u h" using ru by (simp add: hraw_def)
      have bu: "int.blk u (hh h) = int.blk s (hh h)" "int.blk u (hi h) = int.blk s (hi h)"
        by (simp_all add: uf int.blk_def)
      show ?thesis
        unfolding p(1)
        apply simp
        apply (rule runs_to_weaken[OF ms_vec_clear'_spec[OF rh, of d]])
        subgoal for r' t
        proof -
          assume post: "if d = 0 then int.rep t (hh h) [] ∧ int.blk t (hh h) = int.blk u (hh h) ∧ lframe (ptr_span (hh h)) u t
             else int.rep t (hh h) [] ∧ int.blk t (hh h) = {} ∧ lframe (int.fp u (hh h)) u t ∧
                  (∀x∈int.blk u (hh h). ¬ fst (heap_typing t x)) ∧
                  (MsIntVec_C.data_C (heap_MsIntVec_C u (hh h)) ≠ NULL ⟶
                     ghost'state_'' t (ptr_val (MsIntVec_C.data_C (heap_MsIntVec_C u (hh h)))) = None)"
          have c: "int.rep t (hh h) [] ∧ int.blk t (hh h) ⊆ int.blk u (hh h) ∧ lframe (int.fp u (hh h)) u t"
            using post by (cases "d = 0") (auto simp: int.fp_def elim: lframe_mono)
          have ri': "int.rep t (hi h) (wl (replicate (length IX) (-1))) ∧ int.fp t (hi h) = int.fp u (hi h) ∧
                     int.blk t (hi h) = int.blk u (hi h)"
            using int.rep_frame[OF ri c[THEN conjunct2, THEN conjunct2]] dj by (auto simp: Int_commute)
          have vt: "IS_VALID(MsHeap_C) t h"
            using lframe_valid_notin[OF c[THEN conjunct2, THEN conjunct2] hraw_notin_fp(1)[OF ru] vu] .
          have hrt: "heap_rep t h ([], replicate (length IX) (-1))"
            using vt c ri' ru lb by (auto simp: heap_rep_pair hraw_def heap_keys_ok_def)
          have frt: "lframe (heap_fp s h) s t"
            by (rule lframe_mono[OF lframe_trans[OF fr c[THEN conjunct2, THEN conjunct2]]])
               (use bu hh_span[of h] in ‹auto simp: heap_fp_def int.fp_def›)
          have fpt: "heap_fp t h ⊆ heap_fp s h" using c ri' bu by (auto simp: heap_fp_def)
          have ty: "d ≠ 0 ⟶ (∀x∈int.blk s (hh h). ¬ fst (heap_typing t x))" using post bu by auto
          show ?thesis using hrt frt fpt ty by simp
        qed
        done
    qed
    done
qed


section ‹The comparator fields survive vector operations on the field vectors›

text ‹The ‹lframe› specifications of ‹Vectors.thy› say nothing about the
  dedicated ‹MsHeap› heap at ‹h› when the vector is a field of ‹h›.  Partial
  correctness lemmas show that reallocation (which only touches blocks
  disjoint from ‹h›) and the struct and cell updates preserve it; they are
  fused with the total specifications.›

definition ded_eq :: "MsHeap_C ptr ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "ded_eq h s t ≡ dedicated_heap_MsHeap_C t h = dedicated_heap_MsHeap_C s h"

lemma ded_eq_hfields: "ded_eq h s t ⟹ hfields t h = hfields s h"
  by (simp add: ded_eq_def hfields_def)

lemma ded_realloc:
  assumes rep: "int.rep s v xs" and hv: "IS_VALID(MsHeap_C) s h" and dj: "ptr_span h ∩ int.blk s v = {}"
      and post: "int.realloc_post (MsIntVec_C.data_C (heap_MsIntVec_C s v)) n s q t" and q: "q ≠ NULL" and n: "0 < n"
  shows "ded_eq h s t"
proof -
  let ?p = "MsIntVec_C.data_C (heap_MsIntVec_C s v)"
  let ?NB = "{ptr_val q ..+ n * size_of TYPE(32 signed word)}"
  have osz: "old_size (ghost'state_'' s) ?p = unat (icap s v) * size_of TYPE(32 signed word)"
    by (rule int.rep_old_size[OF rep])
  have ob: "{ptr_val ?p ..+ old_size (ghost'state_'' s) ?p} = int.blk s v" by (simp add: osz int.blk_def)
  have P: "lframe (int.blk s v ∪ ?NB ∪ (if ?p = NULL then {} else {ptr_val ?p}) ∪ {ptr_val q}) s t"
          "∀x ∈ ?NB. x ∈ int.blk s v ∨ ¬ fst (heap_typing s x)"
    using post q unfolding int.realloc_post_def Let_def ob by blast+
  have qin: "ptr_val q ∈ ?NB" using n by (auto simp: intvl_def intro!: exI[of _ 0])
  have pin: "?p ≠ NULL ⟹ ptr_val ?p ∈ int.blk s v" by (rule int.rep_data_in_blk[OF rep])
  have ty: "⋀x. x ∈ ptr_span h ⟹ fst (heap_typing s x)" using hv ptr_valid_typed by blast
  have "ptr_span h ∩ (int.blk s v ∪ ?NB ∪ (if ?p = NULL then {} else {ptr_val ?p}) ∪ {ptr_val q}) = {}"
  proof -
    { fix x assume x: "x ∈ ptr_span h"
      have "x ∉ int.blk s v" using x dj by blast
      moreover have "x ∉ ?NB" using x ty P(2) ‹x ∉ int.blk s v› by blast
      moreover have "x ≠ ptr_val q" using qin ‹x ∉ ?NB› by blast
      moreover have "?p ≠ NULL ⟹ x ≠ ptr_val ?p" using pin ‹x ∉ int.blk s v› by blast
      ultimately have "x ∉ int.blk s v ∪ ?NB ∪ (if ?p = NULL then {} else {ptr_val ?p}) ∪ {ptr_val q}" by auto }
    then show ?thesis by blast
  qed
  then show ?thesis using P(1) by (simp add: lframe_def heaps_agree_def ded_eq_def Int_commute)
qed

lemma realloc_ints_L_partial:
  "realloc_pre (ghost'state_'' s) p ⟹ old_cells (heap_typing s) p (old_size (ghost'state_'' s) p) ⟹
   Q (Result NULL) s ⟹ (⋀q t. q ≠ NULL ⟹ int.realloc_post p (unat n) s q t ⟹ Q (Result q) t) ⟹
   realloc_ints_L p n ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_of_runs_to) (rule realloc_ints_L_vcg)

lemma ms_vec_reserve'_ded:
  assumes rep: "int.rep s v xs" and hv: "IS_VALID(MsHeap_C) s h" and dj: "ptr_span h ∩ int.blk s v = {}"
  shows "ms_vec_reserve' v mc ∙ s ?⦃λr t. ded_eq h s t⦄"
  unfolding ms_vec_reserve'_def fold_ints_L if_less_max limit_int
  supply realloc_ints_L_partial[runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp add: ded_eq_def; fail)?›)
  subgoal by (rule int.rep_realloc_pre[OF rep])
  subgoal by (rule int.rep_old_cells[OF rep])
  subgoal premises p
    by (rule ded_realloc[OF rep hv dj p(7) p(6)]) (use reserve_arith[OF p(2,3,4) max.cobounded2 p(5)] in simp)
  subgoal premises p for q t
  proof -
    have "ded_eq h s t"
      apply (rule ded_realloc[OF rep hv dj])
        apply (rule p)
       apply (rule p)
      using reserve_arith[OF p(2,3,4) max.cobounded2 p(5)] by simp
    then show ?thesis by (simp add: ded_eq_def)
  qed
  done


lemma ms_vec_reserve'_ded_vcg:
  "int.rep s v xs ⟹ IS_VALID(MsHeap_C) s h ⟹ ptr_span h ∩ int.blk s v = {} ⟹
   (⋀r t. ded_eq h s t ⟹ Q r t) ⟹ ms_vec_reserve' v mc ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_reserve'_ded]) auto

lemma ms_vec_grow_to'_ded:
  assumes rep: "int.rep s v xs" and hv: "IS_VALID(MsHeap_C) s h" and dj: "ptr_span h ∩ int.blk s v = {}"
  shows "ms_vec_grow_to' v n pad ∙ s ?⦃λr t. ded_eq h s t⦄"
  unfolding ms_vec_grow_to'_def
  supply ms_vec_reserve'_ded_vcg[OF rep hv dj, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp add: ded_eq_def; fail)?›)
  apply (rule runs_to_partial_whileLoop[where I="λ_ u. ded_eq h s u"])
     apply (simp_all add: ded_eq_def)
  apply (all ‹(runs_to_vcg)?›)
  apply (all ‹(simp add: ded_eq_def)?›)
  done

text ‹Fused specifications: the total specification plus preservation of
  the comparator fields of the enclosing heap.›
lemma ms_vec_reserve'_spec_ded:
  assumes rep: "int.rep s v xs" and hv: "IS_VALID(MsHeap_C) s h" and dj: "ptr_span h ∩ int.blk s v = {}"
  shows "ms_vec_reserve' v mc ∙ s ⦃λr t. ded_eq h s t ∧
    ((r = Result 1 ∧ int.rep t v xs ∧ unat mc ≤ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t v)) ∧
       lframe (int.fp s v ∪ int.blk t v) s t ∧ fresh_in s (int.fp s v) (int.blk t v) ∧
       (unat mc ≤ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s v)) ⟶ t = s)) ∨
     (r = Result 0 ∧ t = s))⦄"
  by (rule runs_to_partial_runs_to_fuse[OF ms_vec_reserve'_ded[OF rep hv dj] ms_vec_reserve'_spec[OF rep]])

lemma ms_vec_grow_to'_spec_ded:
  assumes rep: "int.rep s v xs" and hv: "IS_VALID(MsHeap_C) s h" and dj: "ptr_span h ∩ int.blk s v = {}"
  shows "ms_vec_grow_to' v n pad ∙ s ⦃λr t. ded_eq h s t ∧
     (if unat n ≤ length xs then r = Result 1 ∧ t = s
      else (r = Result 1 ∧ int.rep t v (xs @ replicate (unat n - length xs) (UCAST(32 signed → 32) (word_of_int pad))) ∧
              lframe (int.fp s v ∪ int.blk t v) s t ∧ fresh_in s (int.fp s v) (int.blk t v)) ∨
           (r = Result 0 ∧ t = s))⦄"
  by (rule runs_to_partial_runs_to_fuse[OF ms_vec_grow_to'_ded[OF rep hv dj] ms_vec_grow_to'_spec[OF rep]])


section ‹‹ms_heap_insert››

lemma ms_vec_grow_to'_vcg_ded:
  "int.rep s v xs ⟹ IS_VALID(MsHeap_C) s h ⟹ ptr_span h ∩ int.blk s v = {} ⟹
   (⋀r t. ded_eq h s t ⟹
     (if unat n ≤ length xs then r = Result 1 ∧ t = s
      else (r = Result 1 ∧ int.rep t v (xs @ replicate (unat n - length xs) (UCAST(32 signed → 32) (word_of_int pad))) ∧
              lframe (int.fp s v ∪ int.blk t v) s t ∧ fresh_in s (int.fp s v) (int.blk t v)) ∨
           (r = Result 0 ∧ t = s)) ⟹ Q r t) ⟹
   ms_vec_grow_to' v n pad ∙ s ⦃Q⦄"
  by (rule runs_to_weaken[OF ms_vec_grow_to'_spec_ded]) auto

lemma ms_vec_reserve'_vcg_ded:
  "int.rep s v xs ⟹ IS_VALID(MsHeap_C) s h ⟹ ptr_span h ∩ int.blk s v = {} ⟹
   (⋀r t. ded_eq h s t ⟹
    ((r = Result 1 ∧ int.rep t v xs ∧ unat mc ≤ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C t v)) ∧
       lframe (int.fp s v ∪ int.blk t v) s t ∧ fresh_in s (int.fp s v) (int.blk t v) ∧
       (unat mc ≤ unat (MsIntVec_C.capacity_C (heap_MsIntVec_C s v)) ⟶ t = s)) ∨
     (r = Result 0 ∧ t = s)) ⟹ Q r t) ⟹
   ms_vec_reserve' v mc ∙ s ⦃Q⦄"
  by (rule runs_to_weaken[OF ms_vec_reserve'_spec_ded]) auto

text ‹An allocating operation on one field vector keeps the raw representation.›
lemma hraw_hi_op:
  assumes r: "hraw s h H I" and rt: "int.rep t (hi h) (wl I')"
      and fr: "lframe (int.fp s (hi h) ∪ int.blk t (hi h)) s t" and fresh: "fresh_in s (int.fp s (hi h)) (int.blk t (hi h))"
      and rg: "∀k∈set I'. - (2^31) ≤ k ∧ k < 2^31"
  shows "hraw t h H I' ∧ int.blk t (hh h) = int.blk s (hh h) ∧ heap_fp t h = ptr_span h ∪ int.blk s (hh h) ∪ int.blk t (hi h)"
proof -
  have rh: "int.rep s (hh h) (wl H)" and v: "IS_VALID(MsHeap_C) s h" using r by (auto simp: hraw_def)
  have dj: "int.fp s (hi h) ∩ int.fp s (hh h) = {}"
    using r hh_hi_disj[of h] hh_span[of h] hi_span[of h] by (auto simp: hraw_def int.fp_def)
  note f = int.rep_frame_fresh[OF rh fr fresh dj]
  have tyh: "⋀x. x ∈ ptr_span h ⟹ fst (heap_typing s x)" using v ptr_valid_typed by blast
  have nb: "ptr_span h ∩ int.blk t (hi h) = {}"
  proof -
    { fix x assume x: "x ∈ ptr_span h" "x ∈ int.blk t (hi h)"
      have "x ∈ int.fp s (hi h)" using fresh x tyh by (auto simp: fresh_in_def)
      moreover have "x ∉ int.blk s (hi h)" using r x(1) by (auto simp: hraw_def)
      moreover have "x ∉ ptr_span (hi h)" using int.rep_disj[OF rt] x(2) by blast
      ultimately have False by (simp add: int.fp_def) }
    then show ?thesis by blast
  qed
  have nin: "¬ ptr_span h ⊆ int.fp s (hi h) ∪ int.blk t (hi h)"
  proof -
    have "ptr_val (hh h) ∈ ptr_span h" using hh_span[of h] ptr_span_self[of "hh h"] by blast
    moreover have "ptr_val (hh h) ∉ int.fp s (hi h) ∪ int.blk t (hi h)"
      using hh_hi_disj[of h] ptr_span_self[of "hh h"] r hh_span[of h] nb by (auto simp: hraw_def int.fp_def)
    ultimately show ?thesis by blast
  qed
  have vt: "IS_VALID(MsHeap_C) t h" using lframe_valid_notin[OF fr nin v] .
  have bh: "int.blk t (hh h) = int.blk s (hh h)"
  proof -
    have "int.blk t (hh h) = int.fp t (hh h) - ptr_span (hh h)"
      using int.rep_disj[OF f[THEN conjunct1]] by (auto simp: int.fp_def)
    moreover have "int.blk s (hh h) = int.fp s (hh h) - ptr_span (hh h)"
      using int.rep_disj[OF rh] by (auto simp: int.fp_def)
    ultimately show ?thesis using f by simp
  qed
  have "hraw t h H I'"
    using f vt rt rg r nb bh by (auto simp: hraw_def int.fp_def)
  then show ?thesis using bh by (simp add: heap_fp_def)
qed

lemma hraw_hh_op:
  assumes r: "hraw s h H I" and rt: "int.rep t (hh h) (wl H')"
      and fr: "lframe (int.fp s (hh h) ∪ int.blk t (hh h)) s t" and fresh: "fresh_in s (int.fp s (hh h)) (int.blk t (hh h))"
      and rg: "∀k∈set H'. - (2^31) ≤ k ∧ k < 2^31"
  shows "hraw t h H' I ∧ int.blk t (hi h) = int.blk s (hi h) ∧ heap_fp t h = ptr_span h ∪ int.blk t (hh h) ∪ int.blk s (hi h)"
proof -
  have ri: "int.rep s (hi h) (wl I)" and v: "IS_VALID(MsHeap_C) s h" using r by (auto simp: hraw_def)
  have dj: "int.fp s (hh h) ∩ int.fp s (hi h) = {}"
    using r hh_hi_disj[of h] hh_span[of h] hi_span[of h] by (auto simp: hraw_def int.fp_def)
  note f = int.rep_frame_fresh[OF ri fr fresh dj]
  have tyh: "⋀x. x ∈ ptr_span h ⟹ fst (heap_typing s x)" using v ptr_valid_typed by blast
  have nb: "ptr_span h ∩ int.blk t (hh h) = {}"
  proof -
    { fix x assume x: "x ∈ ptr_span h" "x ∈ int.blk t (hh h)"
      have "x ∈ int.fp s (hh h)" using fresh x tyh by (auto simp: fresh_in_def)
      moreover have "x ∉ int.blk s (hh h)" using r x(1) by (auto simp: hraw_def)
      moreover have "x ∉ ptr_span (hh h)" using int.rep_disj[OF rt] x(2) by blast
      ultimately have False by (simp add: int.fp_def) }
    then show ?thesis by blast
  qed
  have nin: "¬ ptr_span h ⊆ int.fp s (hh h) ∪ int.blk t (hh h)"
  proof -
    have "ptr_val (hi h) ∈ ptr_span h" using hi_span[of h] ptr_span_self[of "hi h"] by blast
    moreover have "ptr_val (hi h) ∉ int.fp s (hh h) ∪ int.blk t (hh h)"
      using hh_hi_disj[of h] ptr_span_self[of "hi h"] r hi_span[of h] nb by (auto simp: hraw_def int.fp_def)
    ultimately show ?thesis by blast
  qed
  have vt: "IS_VALID(MsHeap_C) t h" using lframe_valid_notin[OF fr nin v] .
  have bi: "int.blk t (hi h) = int.blk s (hi h)"
  proof -
    have "int.blk t (hi h) = int.fp t (hi h) - ptr_span (hi h)"
      using int.rep_disj[OF f[THEN conjunct1]] by (auto simp: int.fp_def)
    moreover have "int.blk s (hi h) = int.fp s (hi h) - ptr_span (hi h)"
      using int.rep_disj[OF ri] by (auto simp: int.fp_def)
    ultimately show ?thesis using f by simp
  qed
  have "hraw t h H' I"
    using f vt rt rg r nb bi by (auto simp: hraw_def int.fp_def)
  then show ?thesis using bi by (simp add: heap_fp_def)
qed

lemma ins_state:
  assumes r: "hraw t h HS I" and ok: "heap_keys_ok HS I" and lb: "length I ≤ ms_int_max - 1"
      and k: "0 ≤ key" "nat key < length I" "key ∉ set HS" and l: "length HS < ms_int_max - 1"
      and cap: "length HS < unat (icap t (hh h))"
  defines "S3 ≡ heap_w32_update
     ((λa. a(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C t (hh h)) +⇩p
              uint (MsIntVec_C.size_C (heap_MsIntVec_C t (hh h)))) := UCAST(32 signed → 32) (word_of_int key))) ∘
      (λa. a(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C t (hi h)) +⇩p key) :=
              UCAST(64 → 32) (MsIntVec_C.size_C (heap_MsIntVec_C t (hh h))))))
     (heap_MsHeap_C_map h (λ_. heap_C_update (MsIntVec_C.size_C_update (λa. a + 1)) (heap_MsHeap_C t h)) t)"
  shows "heap_rep S3 h (HS @ [key], I[nat key := int (length HS)]) ∧ hfields S3 h = hfields t h ∧
         heap_fp S3 h = heap_fp t h ∧ lframe (heap_fp t h) t S3"
proof -
  have rh: "int.rep t (hh h) (wl HS)" and ri: "int.rep t (hi h) (wl I)" and v: "IS_VALID(MsHeap_C) t h"
    using r by (auto simp: hraw_def)
  have len: "unat (isize t (hh h)) = length HS" using int.rep_len[OF rh] by simp
  have lr: "int (length HS) < 2^31" using l by (simp add: ms_int_max_def)
  have kr: "key < 2^31" using k(2) lb by (simp add: ms_int_max_def)
  define s1 where "s1 = heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word) (idata t (hi h) +⇩p key) :=
                                               word_of_int (int (length HS)))) t"
  have h1: "hraw s1 h HS (I[nat key := int (length HS)]) ∧ heap_fp s1 h = heap_fp t h ∧ lframe (int.blk t (hi h)) t s1"
    using hraw_set_idx[OF r, of key "int (length HS)"] k lr unfolding s1_def by simp
  let ?c = "PTR_COERCE(32 signed word → 32 word) (idata t (hh h) +⇩p int (length HS))"
  define s2 where "s2 = heap_w32_update (λa. a(?c := word_of_int key)) s1"
  define s3 where "s3 = heap_MsHeap_C_map h (λ_. heap_C_update (MsIntVec_C.size_C_update (λa. a + 1)) (heap_MsHeap_C s2 h)) s2"
  have rh1: "int.rep s1 (hh h) (wl HS)" and ri1: "int.rep s1 (hi h) (wl (I[nat key := int (length HS)]))"
    using h1 by (auto simp: hraw_def)
  have d1: "idata s1 (hh h) = idata t (hh h)" "icap s1 (hh h) = icap t (hh h)" "isize s1 (hh h) = isize t (hh h)"
    by (simp_all add: s1_def)
  have hv3: "heap_MsIntVec_C s3 (hh h) = MsIntVec_C.size_C_update (λa. a + 1) (heap_MsIntVec_C s2 (hh h))"
            "heap_MsIntVec_C s3 (hi h) = heap_MsIntVec_C s2 (hi h)"
    using hmap_vec[of h _ s2] by (simp_all add: s3_def)
  have ot: "heap_typing s3 = heap_typing s1" "ghost'state_'' s3 = ghost'state_'' s1" "heap_w32 s3 = heap_w32 s2"
    by (simp_all add: s3_def s2_def hmap_other)
  have su: "unat (isize t (hh h) + 1) = Suc (length HS)"
    using len l by (subst unat_plus1_small) (simp_all add: ms_int_max_def)
  have rh3: "int.rep s3 (hh h) (wl HS @ [word_of_int key]) ∧ int.blk s3 (hh h) = int.blk s1 (hh h)"
    by (rule int.rep_append[OF rh1, THEN conjunct1, THEN conjI])
       (use cap d1 hv3 ot su int.cell_cc_neq[OF rh1, of _ "length HS"] int.rep_cap[OF rh1] in
          ‹auto simp: s2_def fun_upd_apply int.blk_def›)
  have cb: "ptr_span ?c ⊆ int.blk t (hh h)" using int.rep_cell_span[of "length HS" t "hh h"] cap by simp
  have djc: "int.blk t (hh h) ∩ int.fp s1 (hi h) = {}"
    using r hh_span[of h] hi_span[of h] int.rep_disj[OF ri] by (auto simp: hraw_def int.fp_def s1_def int.blk_def)
  have f2: "lframe (ptr_span ?c) s1 s2" unfolding s2_def by (rule lframe_heap_w32_upd0) (simp add: fun_upd_apply)
  have ri2: "int.rep s2 (hi h) (wl (I[nat key := int (length HS)]))"
    using int.rep_frame[OF ri1 f2] djc cb by blast
  have ri3: "int.rep s3 (hi h) (wl (I[nat key := int (length HS)])) ∧ int.blk s3 (hi h) = int.blk s1 (hi h)"
  proof -
    have ty: "heap_typing s3 = heap_typing s2" "ghost'state_'' s3 = ghost'state_'' s2"
      by (simp_all add: s3_def hmap_other)
    have "int.rep s3 (hi h) (wl (I[nat key := int (length HS)])) ∧ int.blk s3 (hi h) = int.blk s2 (hi h)"
      by (rule int.rep_update[OF ri2 ty, THEN conjunct1, THEN conjI])
         (use hv3(2) ot int.rep_len[OF ri2] int.rep_cap[OF ri2] int.rep_cell_val[OF ri2] in ‹simp_all add: int.blk_def›)
    then show ?thesis by (simp add: s2_def int.blk_def)
  qed
  have v3: "IS_VALID(MsHeap_C) s3 h" using v ot(1) by (simp add: s1_def)
  have bl: "int.blk s1 (hh h) = int.blk t (hh h)" "int.blk s1 (hi h) = int.blk t (hi h)" by (simp_all add: s1_def int.blk_def)
  have rg: "∀k∈set (HS @ [key]) ∪ set (I[nat key := int (length HS)]). - (2^31) ≤ k ∧ k < 2^31"
    using r k kr lr by (auto simp: hraw_def dest: set_update_subset_insert[THEN subsetD])
  have hraw3: "hraw s3 h (HS @ [key]) (I[nat key := int (length HS)])"
    using rh3 ri3 v3 r bl rg by (auto simp: hraw_def)
  have ko: "heap_keys_ok (HS @ [key]) (I[nat key := int (length HS)])" by (rule heap_keys_ok_snoc[OF ok k l])
  have rep3: "heap_rep s3 h (HS @ [key], I[nat key := int (length HS)])" using hraw3 ko lb by (simp add: heap_rep_pair)
  have hf: "hfields s3 h = hfields t h"
    using hfields_map[of h _ s2] by (simp add: s3_def hfields_def s2_def s1_def)
  have fp3: "heap_fp s3 h = heap_fp t h" using rh3 ri3 bl by (simp add: heap_fp_def)
  have fr: "lframe (heap_fp t h) t s3"
  proof -
    have f3: "lframe (ptr_span h) s2 s3" unfolding s3_def by (rule lframe_heap_MsHeap_C_map0)
    show ?thesis
      by (rule lframe_mono[OF lframe_trans[OF lframe_trans[OF h1[THEN conjunct2, THEN conjunct2] f2] f3]])
         (use cb in ‹auto simp: heap_fp_def›)
  qed
  have eq: "S3 = s3"
    unfolding S3_def s3_def s2_def s1_def w32_hmap_comm
    using len k by (simp add: comp_def ucast_s32_wi ucast_64_wi uint_nat heap_MsHeap_C_def)
  show ?thesis using eq rep3 hf fp3 fr by simp
qed

lemma fresh_mono2: "fresh_in s F B ⟹ F ⊆ F2 ⟹ fresh_in s F2 B"
  by (auto simp: fresh_in_def)

text ‹After ‹ms_vec_grow_to(&heap->indices, key + 1, -1)›.›
lemma ins_grow:
  assumes hr: "heap_rep s h (HS, IX)" and k: "0 ≤ key" "key < 2147483646" and de: "ded_eq h s t"
      and cmp: "heap_cmp_ok s h n"
      and post: "if unat (SCAST(32 signed → 64) (word_of_int key) + 1) ≤ length (wl IX) then t = s
                 else int.rep t (hi h) (wl IX @ replicate (unat (SCAST(32 signed → 64) (word_of_int key) + 1) - length (wl IX))
                                          (UCAST(32 signed → 32) (word_of_int (-1)))) ∧
                      lframe (int.fp s (hi h) ∪ int.blk t (hi h)) s t ∧ fresh_in s (int.fp s (hi h)) (int.blk t (hi h))"
  defines "IX1 ≡ IX @ replicate (nat key + 1 - length IX) (-1)"
  shows "hraw t h HS IX1 ∧ heap_keys_ok HS IX1 ∧ length IX1 = max (length IX) (nat key + 1) ∧
         length IX1 ≤ ms_int_max - 1 ∧ hfields t h = hfields s h ∧ lframe (heap_fp s h ∪ heap_fp t h) s t ∧
         heap_cmp_ok t h n ∧ heap_fp t h = ptr_span h ∪ int.blk s (hh h) ∪ int.blk t (hi h)"
proof -
  have raw: "hraw s h HS IX" and ok: "heap_keys_ok HS IX" and lb: "length IX ≤ ms_int_max - 1"
    using hr by (auto simp: heap_rep_pair)
  have un: "unat (SCAST(32 signed → 64) (word_of_int key) + 1) = nat key + 1"
  proof -
    have "unat (word_of_int key :: 64 word) = nat key" using k by (intro wi64_unat) simp_all
    then show ?thesis using k by (simp add: scast_wi unat_plus1_small)
  qed
  have ok1: "heap_keys_ok HS IX1" unfolding IX1_def by (rule heap_keys_ok_grow[OF ok])
  have l1: "length IX1 = max (length IX) (nat key + 1)" by (simp add: IX1_def)
  have lb1: "length IX1 ≤ ms_int_max - 1" using l1 lb k by (simp add: ms_int_max_def)
  have hf: "hfields t h = hfields s h" by (rule ded_eq_hfields[OF de])
  show ?thesis
  proof (cases "nat key + 1 ≤ length IX")
    case True
    then have ts: "t = s" using post un by simp
    have "IX1 = IX" using True by (simp add: IX1_def)
    then show ?thesis using ts raw ok lb l1 cmp by (simp add: heap_fp_def)
  next
    case False
    have rt: "int.rep t (hi h) (wl IX1)" and fr: "lframe (int.fp s (hi h) ∪ int.blk t (hi h)) s t"
         and fresh: "fresh_in s (int.fp s (hi h)) (int.blk t (hi h))"
      using post un False by (auto simp: IX1_def ucast_s32_wi)
    have rg: "∀k∈set IX1. - (2^31) ≤ k ∧ k < 2^31" using heap_keys_range[OF ok1 lb1] by simp
    note op = hraw_hi_op[OF raw rt fr fresh rg]
    have fsub: "int.fp s (hi h) ⊆ heap_fp s h" using hraw_fp(2)[OF raw] .
    have fr': "lframe (heap_fp s h ∪ int.blk t (hi h)) s t" by (rule lframe_mono[OF fr]) (use fsub in auto)
    have fr2: "lframe (heap_fp s h ∪ heap_fp t h) s t" by (rule lframe_mono[OF fr]) (use fsub op in ‹auto simp: heap_fp_def›)
    have cmpt: "heap_cmp_ok t h n"
      apply (rule heap_cmp_ok_frame[OF cmp fr' fresh_mono2[OF fresh fsub] hf])
      subgoal using raw by (simp add: hraw_def)
      subgoal using op[THEN conjunct2, THEN conjunct2] by (auto simp: heap_fp_def)
      done
    show ?thesis using op ok1 l1 lb1 hf fr2 cmpt by simp
  qed
qed

text ‹After ‹ms_vec_reserve(&heap->heap, size + 1)›.›
lemma ins_res:
  assumes r: "hraw t h HS I" and ok: "heap_keys_ok HS I" and lb: "length I ≤ ms_int_max - 1"
      and de: "ded_eq h t u" and cmp: "heap_cmp_ok t h n"
      and rt: "int.rep u (hh h) (wl HS)" and fr: "lframe (int.fp t (hh h) ∪ int.blk u (hh h)) t u"
      and fresh: "fresh_in t (int.fp t (hh h)) (int.blk u (hh h))"
  shows "hraw u h HS I ∧ hfields u h = hfields t h ∧ lframe (heap_fp t h ∪ heap_fp u h) t u ∧
         heap_cmp_ok u h n ∧ heap_fp u h = ptr_span h ∪ int.blk u (hh h) ∪ int.blk t (hi h)"
proof -
  have rg: "∀k∈set HS. - (2^31) ≤ k ∧ k < 2^31" using heap_keys_range[OF ok lb] by simp
  note op = hraw_hh_op[OF r rt fr fresh rg]
  have hf: "hfields u h = hfields t h" by (rule ded_eq_hfields[OF de])
  have fsub: "int.fp t (hh h) ⊆ heap_fp t h" using hraw_fp(1)[OF r] .
  have fr': "lframe (heap_fp t h ∪ int.blk u (hh h)) t u" by (rule lframe_mono[OF fr]) (use fsub in auto)
  have fr2: "lframe (heap_fp t h ∪ heap_fp u h) t u" by (rule lframe_mono[OF fr]) (use fsub op in ‹auto simp: heap_fp_def›)
  have cmpu: "heap_cmp_ok u h n"
    apply (rule heap_cmp_ok_frame[OF cmp fr' fresh_mono2[OF fresh fsub] hf])
    subgoal using r by (simp add: hraw_def)
    subgoal using op[THEN conjunct2, THEN conjunct2] by (auto simp: heap_fp_def)
    done
  show ?thesis using op hf fr2 cmpu by simp
qed

lemma ins_grow_all:
  fixes v :: "8 word"
  assumes post: "if unat (SCAST(32 signed → 64) (word_of_int key) + 1) ≤ length IX then Result v = Result 1 ∧ t = s
                 else Result v = Result 1 ∧ int.rep t (hi h) (map word_of_int IX @ replicate (unat (SCAST(32 signed → 64) (word_of_int key) + 1) - length (map word_of_int IX))
                                          (UCAST(32 signed → 32) (word_of_int (-1)))) ∧
                      lframe (int.fp s (hi h) ∪ int.blk t (hi h)) s t ∧ fresh_in s (int.fp s (hi h)) (int.blk t (hi h)) ∨
                      Result v = Result 0 ∧ t = s"
      and hr: "heap_rep s h (HS, IX)" and k: "0 ≤ key" "key < 2147483646" and de: "ded_eq h s t"
      and cmp: "heap_cmp_ok s h n"
  shows "∃I. hraw t h HS I ∧ heap_keys_ok HS I ∧ length IX ≤ length I ∧ length I ≤ max (length IX) (nat key + 1) ∧
             length I ≤ ms_int_max - 1 ∧ hfields t h = hfields s h ∧ lframe (heap_fp s h ∪ heap_fp t h) s t ∧
             heap_cmp_ok t h n ∧ heap_fp t h = ptr_span h ∪ int.blk s (hh h) ∪ int.blk t (hi h) ∧
             (v ≠ 0 ⟶ I = IX @ replicate (nat key + 1 - length IX) (-1))"
proof -
  have raw: "hraw s h HS IX" and ok: "heap_keys_ok HS IX" and lb: "length IX ≤ ms_int_max - 1"
    using hr by (auto simp: heap_rep_pair)
  show ?thesis
  proof (cases "v ≠ 0")
    case True
    have post': "if unat (SCAST(32 signed → 64) (word_of_int key) + 1) ≤ length (wl IX) then t = s
                 else int.rep t (hi h) (wl IX @ replicate (unat (SCAST(32 signed → 64) (word_of_int key) + 1) - length (wl IX))
                                          (UCAST(32 signed → 32) (word_of_int (-1)))) ∧
                      lframe (int.fp s (hi h) ∪ int.blk t (hi h)) s t ∧ fresh_in s (int.fp s (hi h)) (int.blk t (hi h))"
      using post True by (auto split: if_splits)
    note g = ins_grow[OF hr k de cmp post']
    show ?thesis using g by (intro exI[of _ "IX @ replicate (nat key + 1 - length IX) (-1)"]) auto
  next
    case False
    then have v0: "v = 0" by simp
    have "t = s"
    proof (cases "unat (SCAST(32 signed → 64) (word_of_int key) + 1) ≤ length IX")
      case True then show ?thesis using post v0 by simp
    next
      case False
      have z: "(0::8 word) ≠ 1" by simp
      show ?thesis using post v0 False z by auto
    qed
    then show ?thesis
      using raw ok lb cmp v0 by (intro exI[of _ IX]) (auto simp: heap_fp_def)
  qed
qed




end
