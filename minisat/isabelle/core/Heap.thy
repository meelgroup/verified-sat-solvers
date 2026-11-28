(* Order heap operations (c/minisat_heap.c; isabelle/INVARIANTS.md 3.0.4):
   specifications over Heap_Rep.heap_rep.  Functional content: the key
   multiset and the index map (heap_keys_ok); the heap order is not claimed
   (Stage A).  Comparator calls are discharged by heap_cmp_ok. *)
theory Heap
  imports Heap_Rep
begin

section ‹Auxiliary word facts›

lemma ucast_s32_wi: "UCAST(32 signed → 32) (word_of_int x) = (word_of_int x :: 32 word)"
  by (rule word_eqI) (simp add: bit_simps)

lemma ucast_64_wi: "UCAST(64 → 32) j = (word_of_int (int (unat j)) :: 32 word)"
  by (rule word_eqI) (simp add: bit_simps)

lemma heap_w32_upd_read_addr:
  "heap_w32_update (λa. a(F (a q) := v)) s = heap_w32_update (λa. a(F (heap_w32 s q) := v)) s"
  by simp

lemma heap_cmp_ok_w32:
  assumes c: "heap_cmp_ok s h n" and r: "hraw s h H I" and fr: "lframe (heap_fp s h) s (heap_w32_update f s)"
  shows "heap_cmp_ok (heap_w32_update f s) h n"
proof (rule heap_cmp_ok_frame[OF c, where B="{}"])
  show "lframe (heap_fp s h ∪ {}) s (heap_w32_update f s)" using fr by simp
  show "IS_VALID(MsHeap_C) s h" using r by (simp add: hraw_def)
  show "heap_fp (heap_w32_update f s) h ⊆ heap_fp s h ∪ {}" by (simp add: heap_fp_def int.blk_def)
qed (simp_all add: fresh_in_def hfields_def)

lemma hraw_heap_w:
  assumes r: "hraw s h H I" and k: "0 ≤ k" "nat k < length H"
  shows "heap_w32 s (PTR_COERCE(32 signed word → 32 word) (idata s (hh h) +⇩p k)) = word_of_int (H ! nat k)"
proof -
  have rep: "int.rep s (hh h) (wl H)" using r by (simp add: hraw_def)
  have e: "k = int (nat k)" using k by simp
  show ?thesis using int.rep_cell_val[OF rep, of "nat k"] k by (subst e) simp
qed

lemma hraw_w32_upd:
  "hraw (heap_w32_update f s) h H I ⟹ heap_MsIntVec_C (heap_w32_update f s) = heap_MsIntVec_C s"
  by simp

section ‹The percolation loops: common invariant and final writes›

text ‹Loop state: the hole is at ‹j›, the contents satisfy ‹perc_inv›, and
  only int cells in the two blocks changed.›
definition perc_st ::
  "lifted_globals ⇒ MsHeap_C ptr ⇒ int list ⇒ int list ⇒ int ⇒ 64 word ⇒ lifted_globals ⇒ bool" where
  "perc_st s h HS IX x j u ≡ ∃H I. hraw u h H I ∧ perc_inv HS IX x H I (unat j) ∧
     (∃f. u = heap_w32_update f s) ∧ lframe (int.blk s (hh h) ∪ int.blk s (hi h)) s u"

lemma perc_bounds:
  assumes ok: "heap_keys_ok HS IX" "length IX ≤ ms_int_max - 1" and p: "perc_inv HS IX x H I j"
  shows "length H = length HS" "length I = length IX" "j < length HS" "x ∈ set HS"
        "⋀k. k < length H ⟹ k ≠ j ⟹ H ! k ∈ set HS"
        "⋀k. k ∈ set HS ⟹ 0 ≤ k ∧ nat k < length IX ∧ k < 2^31"
        "int (length HS) < 2^31"
proof -
  show l: "length H = length HS" "length I = length IX" "j < length HS" using p by (auto simp: perc_inv_def)
  have st: "set (H[j := x]) = set HS" using p by (simp add: perc_inv_def)
  show "x ∈ set HS" using st l by (metis length_list_update nth_list_update_eq nth_mem)
  show "⋀k. k < length H ⟹ k ≠ j ⟹ H ! k ∈ set HS" using st by (metis length_list_update nth_list_update_neq nth_mem)
  have lh: "length HS ≤ length IX"
  proof -
    have sub: "set HS ⊆ int ` {0..<length IX}"
    proof
      fix k assume "k ∈ set HS"
      then have "0 ≤ k" "nat k < length IX" using ok(1) by (auto simp: heap_keys_ok_def)
      then show "k ∈ int ` {0..<length IX}" by (intro image_eqI[of _ _ "nat k"]) auto
    qed
    have "card (set HS) ≤ card (int ` {0..<length IX})" by (rule card_mono[OF _ sub]) simp
    also have "… ≤ length IX" using card_image_le[of "{0..<length IX}" int] by simp
    finally have "card (set HS) ≤ length IX" .
    then show ?thesis using ok(1) by (simp add: heap_keys_ok_def distinct_card)
  qed
  show "int (length HS) < 2^31" using lh ok(2) by (simp add: ms_int_max_def)
  show "⋀k. k ∈ set HS ⟹ 0 ≤ k ∧ nat k < length IX ∧ k < 2^31"
    using ok by (fastforce simp: heap_keys_ok_def ms_int_max_def)
qed

lemma perc_final:
  assumes st: "perc_st s h HS IX x j u" and ok: "heap_keys_ok HS IX" "length IX ≤ ms_int_max - 1"
  shows "(do {
      guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (hh h)) +⇩p uint j)));
      modify (λs. heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (hh h)) +⇩p uint j) :=
                     UCAST(32 signed → 32) (word_of_int x))) s);
      guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (hi h)) +⇩p x)));
      modify (λs. heap_w32_update (λha. ha(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (hi h)) +⇩p x) :=
                     UCAST(64 → 32) j)) s)
    } :: (unit, unit, lifted_globals) spec_monad) ∙ u
    ⦃λr t. ∃HS' IX'. heap_rep t h (HS', IX') ∧ mset HS' = mset HS ∧ length IX' = length IX ∧
           (∃f. t = heap_w32_update f s) ∧ lframe (int.blk s (hh h) ∪ int.blk s (hi h)) s t⦄"
proof -
  obtain H I f where r: "hraw u h H I" and p: "perc_inv HS IX x H I (unat j)"
      and u: "u = heap_w32_update f s" and fr: "lframe (int.blk s (hh h) ∪ int.blk s (hi h)) s u"
    using st by (auto simp: perc_st_def)
  note b = perc_bounds[OF ok p]
  have jl: "unat j < length H" using b by simp
  have xr: "0 ≤ x" "nat x < length I" "x < 2^31" using b(4) b(6)[of x] b(2) by auto
  have hc: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (idata u (hh h) +⇩p uint j))"
    using hraw_heap_cell[OF r, of "uint j"] jl by (simp only: nat_uint_eq uint_ge_0 simp_thms)
  define u1 where "u1 = heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word) (idata u (hh h) +⇩p uint j) :=
                                                  UCAST(32 signed → 32) (word_of_int x))) u"
  have s1: "hraw u1 h (H[unat j := x]) I ∧ heap_fp u1 h = heap_fp u h ∧ lframe (int.blk u (hh h)) u u1"
    using hraw_set_heap[OF r, of "uint j" x] jl xr unfolding u1_def ucast_s32_wi
    by (simp only: nat_uint_eq uint_ge_0 simp_thms)
  have ic: "IS_VALID(32 word) u1 (PTR_COERCE(32 signed word → 32 word) (idata u1 (hi h) +⇩p x))"
    using hraw_idx_cell[OF s1[THEN conjunct1], of x] xr by simp
  have jr0: "int (unat j) < int (length HS)" using b(3) by (simp only: of_nat_less_iff)
  have jr: "- (2^31) ≤ int (unat j)" "int (unat j) < 2^31" using jr0 b(7) by linarith+
  define u2 where "u2 = heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word) (idata u1 (hi h) +⇩p x) := UCAST(64 → 32) j)) u1"
  have s2: "hraw u2 h (H[unat j := x]) (I[nat x := int (unat j)]) ∧ heap_fp u2 h = heap_fp u1 h ∧ lframe (int.blk u1 (hi h)) u1 u2"
    using hraw_set_idx[OF s1[THEN conjunct1], of x "int (unat j)"] xr jr unfolding u2_def ucast_64_wi by simp
  note fin = perc_inv_final[OF p ok(1)]
  have keys: "heap_rep u2 h (H[unat j := x], I[nat x := int (unat j)])"
    using s2 fin ok(2) b(2) by (simp add: heap_rep_pair)
  have blks: "int.blk u (hh h) = int.blk s (hh h)" "int.blk u1 (hi h) = int.blk s (hi h)"
    by (simp_all add: u u1_def int.blk_def)
  have fr2: "lframe (int.blk s (hh h) ∪ int.blk s (hi h)) s u2"
    by (rule lframe_mono[OF lframe_trans[OF lframe_trans[OF fr s1[THEN conjunct2, THEN conjunct2]] s2[THEN conjunct2, THEN conjunct2]]])
       (use blks in auto)
  have w: "∃f. u2 = heap_w32_update f s"
    by (rule exI[of _ "λ_. heap_w32 u2"]) (simp add: u2_def u1_def u)
  have eq: "heap_w32_update
          ((λha. ha (PTR_COERCE(32 signed word → 32 word) (idata u (hi h) +⇩p x) := UCAST(64 → 32) j)) ∘
           (λa. a(PTR_COERCE(32 signed word → 32 word) (idata u (hh h) +⇩p uint j) :=
                  UCAST(32 signed → 32) (word_of_int x)))) u = u2"
    by (simp add: u2_def u1_def comp_def)
  have ic': "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (idata u (hi h) +⇩p x))"
    using ic by (simp add: u1_def)
  show ?thesis
    apply runs_to_vcg
    subgoal by (rule hc)
    subgoal by (rule ic')
    apply (simp only: eq)
    using keys fin b(2) w fr2 by blast
qed

section ‹Comparator calls›

lemma heap_less_up_vcg:
  assumes "heap_cmp_ok s h n" "0 ≤ x" "x < int n" "0 ≤ y" "y < int n" "⋀b. Q (Result b) s"
  shows "heap_percolate_up.heap.less.𝒫 (less_C (dedicated_heap_MsHeap_C s h)) (context_C (dedicated_heap_MsHeap_C s h)) x y ∙ s ⦃Q⦄"
proof -
  obtain p where f: "less_C (dedicated_heap_MsHeap_C s h) = core.solver_var_order"
      "context_C (dedicated_heap_MsHeap_C s h) = PTR_COERCE(MsSolver_C → unit) p"
      and ok: "var_order_ok s p n"
    using assms(1) by (auto simp: heap_cmp_ok_def hfields_def)
  show ?thesis
    unfolding heap_percolate_up.heap.less.𝒫_def f
    by simp (rule runs_to_weaken[OF solver_var_order'_spec[OF ok assms(2-5)]], use assms(6) in auto)
qed

text ‹The two comparator calls of ‹heap_percolate_down› get separate (alpha-equal)
  dispatch constants ‹𝒫1› and ‹𝒫2›.›
lemma heap_less_down_vcg:
  assumes "heap_cmp_ok s h n" "0 ≤ x" "x < int n" "0 ≤ y" "y < int n" "⋀b. Q (Result b) s"
  shows "heap_percolate_down.heap.less.𝒫1 (less_C (dedicated_heap_MsHeap_C s h)) (context_C (dedicated_heap_MsHeap_C s h)) x y ∙ s ⦃Q⦄"
proof -
  obtain p where f: "less_C (dedicated_heap_MsHeap_C s h) = core.solver_var_order"
      "context_C (dedicated_heap_MsHeap_C s h) = PTR_COERCE(MsSolver_C → unit) p"
      and ok: "var_order_ok s p n"
    using assms(1) by (auto simp: heap_cmp_ok_def hfields_def)
  show ?thesis
    unfolding heap_percolate_down.heap.less.𝒫1_def f
    by simp (rule runs_to_weaken[OF solver_var_order'_spec[OF ok assms(2-5)]], use assms(6) in auto)
qed

lemma heap_less_down2_vcg:
  assumes "heap_cmp_ok s h n" "0 ≤ x" "x < int n" "0 ≤ y" "y < int n" "⋀b. Q (Result b) s"
  shows "heap_percolate_down.heap.less.𝒫2 (less_C (dedicated_heap_MsHeap_C s h)) (context_C (dedicated_heap_MsHeap_C s h)) x y ∙ s ⦃Q⦄"
proof -
  obtain p where f: "less_C (dedicated_heap_MsHeap_C s h) = core.solver_var_order"
      "context_C (dedicated_heap_MsHeap_C s h) = PTR_COERCE(MsSolver_C → unit) p"
      and ok: "var_order_ok s p n"
    using assms(1) by (auto simp: heap_cmp_ok_def hfields_def)
  show ?thesis
    unfolding heap_percolate_down.heap.less.𝒫2_def f
    by simp (rule runs_to_weaken[OF solver_var_order'_spec[OF ok assms(2-5)]], use assms(6) in auto)
qed

lemma lg_w32_self: "s = heap_w32_update (λ_. heap_w32 s) s"
  by (cases s) simp

lemma perc_exit:
  assumes st: "∃j. (r = Result j ∨ r = Exn j) ∧ perc_st s h HS IX x j u"
      and ok: "heap_keys_ok HS IX" "length IX ≤ ms_int_max - 1"
  shows "(∀v va. Result v = Result va ⟶ r = Result v ⟶
           (do {
      guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (hh h)) +⇩p uint va)));
      modify (λs. heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (hh h)) +⇩p uint va) :=
                     UCAST(32 signed → 32) (word_of_int x))) s);
      guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (hi h)) +⇩p x)));
      modify (λs. heap_w32_update (λha. ha(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (hi h)) +⇩p x) :=
                     UCAST(64 → 32) va)) s)
    } :: (unit, unit, lifted_globals) spec_monad) ∙ u
    ⦃λr t. ∃HS' IX'. heap_rep t h (HS', IX') ∧ mset HS' = mset HS ∧ length IX' = length IX ∧
           (∃f. t = heap_w32_update f s) ∧ lframe (int.blk s (hh h) ∪ int.blk s (hi h)) s t⦄) ∧
         (∀v va. Result v = Result va ⟶ r = Exn v ⟶
           (do {
      guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (hh h)) +⇩p uint va)));
      modify (λs. heap_w32_update (λa. a(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (hh h)) +⇩p uint va) :=
                     UCAST(32 signed → 32) (word_of_int x))) s);
      guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (hi h)) +⇩p x)));
      modify (λs. heap_w32_update (λha. ha(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (hi h)) +⇩p x) :=
                     UCAST(64 → 32) va)) s)
    } :: (unit, unit, lifted_globals) spec_monad) ∙ u
    ⦃λr t. ∃HS' IX'. heap_rep t h (HS', IX') ∧ mset HS' = mset HS ∧ length IX' = length IX ∧
           (∃f. t = heap_w32_update f s) ∧ lframe (int.blk s (hh h) ∪ int.blk s (hi h)) s t⦄)"
  using st by (auto simp: Exn_def intro: perc_final[OF _ ok])

section ‹‹heap_percolate_up››


lemma heap_percolate_up'_spec:
  assumes hr: "heap_rep s h (HS, IX)" and i: "unat i < length HS"
      and cmp: "heap_cmp_ok s h n" and n: "length IX ≤ n"
  shows "heap_percolate_up' h i ∙ s ⦃λr t. ∃HS' IX'. heap_rep t h (HS', IX') ∧ mset HS' = mset HS ∧
           length IX' = length IX ∧ (∃f. t = heap_w32_update f s) ∧
           lframe (int.blk s (hh h) ∪ int.blk s (hi h)) s t⦄"
proof -
  have raw: "hraw s h HS IX" and ok: "heap_keys_ok HS IX" and lb: "length IX ≤ ms_int_max - 1"
    using hr by (auto simp: heap_rep_pair)
  have xv: "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (idata s (hh h) +⇩p uint i)) ∧
            sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (idata s (hh h) +⇩p uint i))) = HS ! unat i"
    using hraw_heap_cell[OF raw, of "uint i"] i by (simp only: nat_uint_eq uint_ge_0 simp_thms)
  show ?thesis
    unfolding heap_percolate_up'_def
    apply (simp only: heap_MsHeap_C_fields)
    apply runs_to_vcg
    subgoal using raw by (simp add: hraw_def)
    subgoal using xv by simp
    apply (simp only: xv[THEN conjunct2])
    apply (rule runs_to_whileLoop_exn[where I="λr u. ∃j. (r = Result j ∨ r = Exn j) ∧ perc_st s h HS IX (HS ! unat i) j u"
                                        and R="measure (λ(j, s). unat j)"])
    subgoal by simp
    subgoal
      apply (rule exI[of _ i], simp add: perc_st_def)
      apply (rule exI[of _ HS], rule exI[of _ IX])
      using perc_inv_init[OF ok i] raw lg_w32_self[of s] by blast
    subgoal premises p for a u by (rule perc_exit[OF p(2) ok lb])
    subgoal premises p for a u by (rule perc_exit[OF p(1) ok lb])
    subgoal premises p for a u
    proof -
      have sta: "perc_st s h HS IX (HS ! unat i) a u" using p(2) by (auto simp: Exn_def)
      obtain H I f where r: "hraw u h H I" and pi: "perc_inv HS IX (HS ! unat i) H I (unat a)"
          and uf: "u = heap_w32_update f s" and fr: "lframe (int.blk s (hh h) ∪ int.blk s (hi h)) s u"
        using sta by (auto simp: perc_st_def)
      note b = perc_bounds[OF ok lb pi]
      let ?q = "(a - 1) div 2"
      have a0: "unat a ≠ 0" using p(1) by (simp add: unat_eq_zero)
      have qa: "unat ?q < unat a"
        using a0 by (simp add: unat_div unat_minus_one p(1))
      have al: "unat a < length H" using b by simp
      have ql: "unat ?q < length H" using qa al by simp
      have cq: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (idata u (hh h) +⇩p uint ?q)) ∧
                sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (idata u (hh h) +⇩p uint ?q))) = H ! unat ?q"
        using hraw_heap_cell[OF r, of "uint ?q"] ql by (simp only: nat_uint_eq uint_ge_0 simp_thms)
      have ca: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (idata u (hh h) +⇩p uint a))"
        using hraw_heap_cell[OF r, of "uint a"] al by (simp only: nat_uint_eq uint_ge_0 simp_thms)
      have hqm: "H ! unat ?q ∈ set HS" using b(5)[OF ql] qa by (metis less_irrefl)
      have xm: "HS ! unat i ∈ set HS" using i by simp
      have kq: "0 ≤ H ! unat ?q" "nat (H ! unat ?q) < length IX" "H ! unat ?q < 2^31" using b(6)[OF hqm] by auto
      have kx: "0 ≤ HS ! unat i" "nat (HS ! unat i) < length IX" using b(6)[OF xm] by auto
      have ciq: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (idata u (hi h) +⇩p (H ! unat ?q)))"
        using hraw_idx_cell[OF r, of "H ! unat ?q"] kq b(2) by simp
      have cmpu: "heap_cmp_ok u h n"
        unfolding uf by (rule heap_cmp_ok_w32[OF cmp raw]) (use fr uf in ‹auto simp: heap_fp_def elim!: lframe_mono›)
      show ?thesis
        supply heap_less_up_vcg[where n=n, runs_to_vcg]
        apply runs_to_vcg
        subgoal using cq by simp
        subgoal by (rule cmpu)
        subgoal using kx by simp
        subgoal using kx n by linarith
        subgoal using cq kq by simp
        subgoal using cq kq n by simp
        subgoal by (rule sta)
        subgoal using ca by simp
        subgoal using cq by simp
        subgoal using cq ciq by simp
        subgoal
        proof -
          let ?ca = "PTR_COERCE(32 signed word → 32 word) (idata u (hh h) +⇩p uint a)"
          let ?cq = "PTR_COERCE(32 signed word → 32 word) (idata u (hh h) +⇩p uint ?q)"
          let ?ci = "PTR_COERCE(32 signed word → 32 word) (idata u (hi h) +⇩p (H ! unat ?q))"
          have hv: "heap_w32 u ?cq = word_of_int (H ! unat ?q)"
            using hraw_heap_w[OF r, of "uint ?q"] ql by (simp only: nat_uint_eq uint_ge_0 simp_thms)
          define u1 where "u1 = heap_w32_update (λb. b(?ca := word_of_int (H ! unat ?q))) u"
          define u2 where "u2 = heap_w32_update (λb. b(PTR_COERCE(32 signed word → 32 word) (idata u1 (hi h) +⇩p (H ! unat ?q)) :=
                                                       UCAST(64 → 32) a)) u1"
          have s1: "hraw u1 h (H[unat a := H ! unat ?q]) I ∧ heap_fp u1 h = heap_fp u h ∧ lframe (int.blk u (hh h)) u u1"
            using hraw_set_heap[OF r, of "uint a" "H ! unat ?q"] al kq unfolding u1_def
            by (simp only: nat_uint_eq uint_ge_0 simp_thms)
          have ar: "- (2^31) ≤ int (unat a)" "int (unat a) < 2^31"
          proof -
            have "int (unat a) < int (length HS)" using b(3) by (simp only: of_nat_less_iff)
            then show "- (2^31) ≤ int (unat a)" "int (unat a) < 2^31" using b(7) by linarith+
          qed
          have s2: "hraw u2 h (H[unat a := H ! unat ?q]) (I[nat (H ! unat ?q) := int (unat a)]) ∧
                    heap_fp u2 h = heap_fp u1 h ∧ lframe (int.blk u1 (hi h)) u1 u2"
            using hraw_set_idx[OF s1[THEN conjunct1], of "H ! unat ?q" "int (unat a)"] kq b(2) ar
            unfolding u2_def ucast_64_wi by simp
          have pi2: "perc_inv HS IX (HS ! unat i) (H[unat a := H ! unat ?q]) (I[nat (H ! unat ?q) := int (unat a)]) (unat ?q)"
            by (rule perc_inv_step[OF pi ql]) (use qa in ‹metis less_irrefl›)
          have eq: "heap_w32_update
             ((λb. b(PTR_COERCE(32 signed word → 32 word) (idata u (hi h) +⇩p sint (b ?cq)) := UCAST(64 → 32) a)) ∘
              (λb. b(?ca := b ?cq))) u = u2"
            using hv kq by (simp add: u2_def u1_def comp_def fun_upd_apply sint_wi)
          have blks: "int.blk u (hh h) = int.blk s (hh h)" "int.blk u1 (hi h) = int.blk s (hi h)"
            by (simp_all add: uf u1_def int.blk_def)
          have fr2: "lframe (int.blk s (hh h) ∪ int.blk s (hi h)) s u2"
            by (rule lframe_mono[OF lframe_trans[OF lframe_trans[OF fr s1[THEN conjunct2, THEN conjunct2]] s2[THEN conjunct2, THEN conjunct2]]])
               (use blks in auto)
          have w: "∃f. u2 = heap_w32_update f s"
            by (rule exI[of _ "λ_. heap_w32 u2"]) (simp add: u2_def u1_def uf)
          show ?thesis
            unfolding eq perc_st_def using s2 pi2 w fr2 by blast
        qed
        subgoal using qa by simp
        done
    qed
    done
qed

section ‹‹heap_percolate_down››

lemma unat_child:
  assumes "unat (j::64 word) < 2^31"
  shows "unat (j * 2 + 1) = 2 * unat j + 1" "unat (j * 2 + 2) = 2 * unat j + 2"
proof -
  have e1: "(word_of_nat (2 * unat j + 1) :: 64 word) = j * 2 + 1" by (simp add: mult.commute)
  have e2: "(word_of_nat (2 * unat j + 2) :: 64 word) = j * 2 + 2" by (simp add: mult.commute)
  have "unat (word_of_nat (2 * unat j + 1) :: 64 word) = 2 * unat j + 1"
    by (subst unat_of_nat_eq) (use assms in simp_all)
  moreover have "unat (word_of_nat (2 * unat j + 2) :: 64 word) = 2 * unat j + 2"
    by (subst unat_of_nat_eq) (use assms in simp_all)
  ultimately show "unat (j * 2 + 1) = 2 * unat j + 1" "unat (j * 2 + 2) = 2 * unat j + 2"
    by (simp_all only: e1 e2)
qed

text ‹One step of ‹heap_percolate_down›: the child ‹c› moves into the hole at
  ‹a›, the hole moves to ‹c›.›
lemma down_step:
  assumes st: "perc_st s h HS IX x a u" and ok: "heap_keys_ok HS IX" "length IX ≤ ms_int_max - 1"
      and c: "unat c < length HS" "unat a < unat c"
  shows "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (idata u (hh h) +⇩p uint c)) ∧
         IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (idata u (hh h) +⇩p uint a)) ∧
         sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (idata u (hh h) +⇩p uint c))) ∈ set HS ∧
         IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (idata u (hi h) +⇩p
            sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (idata u (hh h) +⇩p uint c))))) ∧
         perc_st s h HS IX x c (heap_w32_update
           ((λb. b(PTR_COERCE(32 signed word → 32 word) (idata u (hi h) +⇩p
                     sint (b (PTR_COERCE(32 signed word → 32 word) (idata u (hh h) +⇩p uint a)))) := UCAST(64 → 32) a)) ∘
            (λb. b(PTR_COERCE(32 signed word → 32 word) (idata u (hh h) +⇩p uint a) :=
                     b (PTR_COERCE(32 signed word → 32 word) (idata u (hh h) +⇩p uint c))))) u)"
proof -
  obtain H I f where r: "hraw u h H I" and pi: "perc_inv HS IX x H I (unat a)"
      and uf: "u = heap_w32_update f s" and fr: "lframe (int.blk s (hh h) ∪ int.blk s (hi h)) s u"
    using st by (auto simp: perc_st_def)
  note b = perc_bounds[OF ok pi]
  have al: "unat a < length H" and cl: "unat c < length H" using b c by auto
  have cc: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (idata u (hh h) +⇩p uint c)) ∧
            sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (idata u (hh h) +⇩p uint c))) = H ! unat c"
    using hraw_heap_cell[OF r, of "uint c"] cl by (simp only: nat_uint_eq uint_ge_0 simp_thms)
  have ca: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (idata u (hh h) +⇩p uint a))"
    using hraw_heap_cell[OF r, of "uint a"] al by (simp only: nat_uint_eq uint_ge_0 simp_thms)
  have hcm: "H ! unat c ∈ set HS" using b(5)[OF cl] c(2) by (metis less_irrefl)
  have kc: "0 ≤ H ! unat c" "nat (H ! unat c) < length IX" "H ! unat c < 2^31" using b(6)[OF hcm] by auto
  have cic: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (idata u (hi h) +⇩p (H ! unat c)))"
    using hraw_idx_cell[OF r, of "H ! unat c"] kc b(2) by simp
  let ?ca = "PTR_COERCE(32 signed word → 32 word) (idata u (hh h) +⇩p uint a)"
  let ?cc = "PTR_COERCE(32 signed word → 32 word) (idata u (hh h) +⇩p uint c)"
  have hv: "heap_w32 u ?cc = word_of_int (H ! unat c)"
    using hraw_heap_w[OF r, of "uint c"] cl by (simp only: nat_uint_eq uint_ge_0 simp_thms)
  define u1 where "u1 = heap_w32_update (λb. b(?ca := word_of_int (H ! unat c))) u"
  define u2 where "u2 = heap_w32_update (λb. b(PTR_COERCE(32 signed word → 32 word) (idata u1 (hi h) +⇩p (H ! unat c)) :=
                                               UCAST(64 → 32) a)) u1"
  have s1: "hraw u1 h (H[unat a := H ! unat c]) I ∧ heap_fp u1 h = heap_fp u h ∧ lframe (int.blk u (hh h)) u u1"
    using hraw_set_heap[OF r, of "uint a" "H ! unat c"] al kc unfolding u1_def
    by (simp only: nat_uint_eq uint_ge_0 simp_thms)
  have ar: "- (2^31) ≤ int (unat a)" "int (unat a) < 2^31"
  proof -
    have "int (unat a) < int (length HS)" using b(3) by (simp only: of_nat_less_iff)
    then show "- (2^31) ≤ int (unat a)" "int (unat a) < 2^31" using b(7) by linarith+
  qed
  have s2: "hraw u2 h (H[unat a := H ! unat c]) (I[nat (H ! unat c) := int (unat a)]) ∧
            heap_fp u2 h = heap_fp u1 h ∧ lframe (int.blk u1 (hi h)) u1 u2"
    using hraw_set_idx[OF s1[THEN conjunct1], of "H ! unat c" "int (unat a)"] kc b(2) ar
    unfolding u2_def ucast_64_wi by simp
  have pi2: "perc_inv HS IX x (H[unat a := H ! unat c]) (I[nat (H ! unat c) := int (unat a)]) (unat c)"
    by (rule perc_inv_step[OF pi cl]) (use c(2) in ‹metis less_irrefl›)
  have ne: "?ca ≠ ?cc ∨ True" by simp
  have eq: "heap_w32_update
     ((λb. b(PTR_COERCE(32 signed word → 32 word) (idata u (hi h) +⇩p sint (b ?ca)) := UCAST(64 → 32) a)) ∘
      (λb. b(?ca := b ?cc))) u = u2"
    using hv kc by (simp add: u2_def u1_def comp_def fun_upd_apply sint_wi)
  have blks: "int.blk u (hh h) = int.blk s (hh h)" "int.blk u1 (hi h) = int.blk s (hi h)"
    by (simp_all add: uf u1_def int.blk_def)
  have fr2: "lframe (int.blk s (hh h) ∪ int.blk s (hi h)) s u2"
    by (rule lframe_mono[OF lframe_trans[OF lframe_trans[OF fr s1[THEN conjunct2, THEN conjunct2]] s2[THEN conjunct2, THEN conjunct2]]])
       (use blks in auto)
  have w: "∃f. u2 = heap_w32_update f s"
    by (rule exI[of _ "λ_. heap_w32 u2"]) (simp add: u2_def u1_def uf)
  have "perc_st s h HS IX x c u2" unfolding perc_st_def using s2 pi2 w fr2 by blast
  then show ?thesis using cc ca hcm cic eq by simp
qed

lemma heap_percolate_down'_spec:
  assumes hr: "heap_rep s h (HS, IX)" and i: "unat i < length HS"
      and cmp: "heap_cmp_ok s h n" and n: "length IX ≤ n"
  shows "heap_percolate_down' h i ∙ s ⦃λr t. ∃HS' IX'. heap_rep t h (HS', IX') ∧ mset HS' = mset HS ∧
           length IX' = length IX ∧ (∃f. t = heap_w32_update f s) ∧
           lframe (int.blk s (hh h) ∪ int.blk s (hi h)) s t⦄"
proof -
  have raw: "hraw s h HS IX" and ok: "heap_keys_ok HS IX" and lb: "length IX ≤ ms_int_max - 1"
    using hr by (auto simp: heap_rep_pair)
  have xv: "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (idata s (hh h) +⇩p uint i)) ∧
            sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (idata s (hh h) +⇩p uint i))) = HS ! unat i"
    using hraw_heap_cell[OF raw, of "uint i"] i by (simp only: nat_uint_eq uint_ge_0 simp_thms)
  show ?thesis
    unfolding heap_percolate_down'_def
    apply (simp only: heap_MsHeap_C_fields)
    apply runs_to_vcg
    subgoal using raw by (simp add: hraw_def)
    subgoal using xv by simp
    apply (simp only: xv[THEN conjunct2])
    apply (rule runs_to_whileLoop_exn[where I="λr u. ∃j. (r = Result j ∨ r = Exn j) ∧ perc_st s h HS IX (HS ! unat i) j u"
                                        and R="measure (λ(j, s). length HS - unat j)"])
    subgoal by simp
    subgoal
      apply (rule exI[of _ i], simp add: perc_st_def)
      apply (rule exI[of _ HS], rule exI[of _ IX])
      using perc_inv_init[OF ok i] raw lg_w32_self[of s] by blast
    subgoal premises p for a u by (rule perc_exit[OF p(2) ok lb])
    subgoal premises p for a u by (rule perc_exit[OF p(1) ok lb])
    subgoal premises p for a u
    proof -
      have sta: "perc_st s h HS IX (HS ! unat i) a u" using p(2) by (auto simp: Exn_def)
      obtain H I f where r: "hraw u h H I" and pi: "perc_inv HS IX (HS ! unat i) H I (unat a)"
          and uf: "u = heap_w32_update f s" and fr: "lframe (int.blk s (hh h) ∪ int.blk s (hi h)) s u"
        using sta by (auto simp: perc_st_def)
      note b = perc_bounds[OF ok lb pi]
      have sz: "unat (MsIntVec_C.size_C (heap_MsIntVec_C u (hh h))) = length HS"
        using int.rep_len[of u "hh h" "wl H"] r b(1) by (simp add: hraw_def)
      have a31: "unat a < 2^31"
      proof -
        have "length HS < 2^31" using b(7) by simp
        then show ?thesis using b(3) by simp
      qed
      note uc = unat_child[OF a31]
      have l1: "unat (a * 2 + 1) < length HS" using p(1) sz by (simp add: word_less_nat_alt)
      have xm: "HS ! unat i ∈ set HS" using i by simp
      have kb: "⋀k. k ∈ set HS ⟹ 0 ≤ k ∧ k < int n" using b(6) n by force
      have cmpu: "heap_cmp_ok u h n"
        unfolding uf by (rule heap_cmp_ok_w32[OF cmp raw]) (use fr uf in ‹auto simp: heap_fp_def elim!: lframe_mono›)
      have alc: "unat a < unat (a * 2 + 1)" "unat a < unat (a * 2 + 2)" using uc by simp_all
      note stL = down_step[OF sta ok lb l1 alc(1)]
      have stR: "a * 2 + 2 < MsIntVec_C.size_C (heap_MsIntVec_C u (hh h)) ⟹ unat (a * 2 + 2) < length HS"
        using sz by (simp add: word_less_nat_alt)
      note stR' = down_step[OF sta ok lb _ alc(2)]
      have hvu: "IS_VALID(MsHeap_C) u h" using r by (simp add: hraw_def)
      show ?thesis
        supply heap_less_down_vcg[where n=n, runs_to_vcg] heap_less_down2_vcg[where n=n, runs_to_vcg]
        apply runs_to_vcg
        apply (all ‹(insert stL stR stR' cmpu sta kb xm uc sz hvu; simp add: word_less_nat_alt; fail)?›)
        using l1 alc(1) by linarith
    qed
    done
qed

section ‹Struct-level facts›

lemma hh_valid: "IS_VALID(MsHeap_C) s h ⟹ IS_VALID(MsIntVec_C) s (hh h)"
  by (rule core.ptr_valid_addressable_field_field_lvalue) (simp_all add: addressable_field_exec)

lemma hi_valid: "IS_VALID(MsHeap_C) s h ⟹ IS_VALID(MsIntVec_C) s (hi h)"
  by (rule core.ptr_valid_addressable_field_field_lvalue) (simp_all add: addressable_field_exec)

lemma hh_neq_hi: "hh h ≠ hi h"
  using ptr_span_disj_neq[OF hh_hi_disj] .

lemma lframe_heap_MsHeap_C_map0: "lframe (ptr_span p) s (heap_MsHeap_C_map p f s)"
  unfolding heap_MsHeap_C_map_def lframe_def heaps_agree_def
  using span_sub_neq[OF hh_span[of p]] span_sub_neq[OF hi_span[of p]] ptr_span_disj_neq[of _ p]
  by (auto simp: upd_fun_def fun_upd_apply)

lemma hmap_vec:
  "heap_MsIntVec_C (heap_MsHeap_C_map h f s) (hh h) = heap_C (f (heap_MsHeap_C s h))"
  "heap_MsIntVec_C (heap_MsHeap_C_map h f s) (hi h) = indices_C (f (heap_MsHeap_C s h))"
  using hh_neq_hi[of h] by (simp_all add: heap_MsHeap_C_map_def fun_upd_apply del: heap_MsHeap_C_fields)

lemma hmap_other:
  "heap_typing (heap_MsHeap_C_map h f s) = heap_typing s"
  "ghost'state_'' (heap_MsHeap_C_map h f s) = ghost'state_'' s"
  "heap_w32 (heap_MsHeap_C_map h f s) = heap_w32 s"
  by (simp_all add: heap_MsHeap_C_map_def)

lemma hfields_map:
  "hfields (heap_MsHeap_C_map h f s) h = (less_C (f (heap_MsHeap_C s h)), context_C (f (heap_MsHeap_C s h)))"
proof -
  have "heap_MsHeap_C (heap_MsHeap_C_map h f s) h = f (heap_MsHeap_C s h)" by (rule heap_MsHeap_C.read_write_same)
  then show ?thesis unfolding hfields_def
    by (metis heap_MsHeap_C_fields(3,4))
qed

lemma ded_map[simp]:
  "less_C (dedicated_heap_MsHeap_C (heap_MsHeap_C_map h f s) h) = less_C (f (heap_MsHeap_C s h))"
  "context_C (dedicated_heap_MsHeap_C (heap_MsHeap_C_map h f s) h) = context_C (f (heap_MsHeap_C s h))"
  using hfields_map[of h f s] by (simp_all add: hfields_def)

lemma heap_rep_empty_fields:
  assumes v: "IS_VALID(MsHeap_C) s h"
      and e: "MsIntVec_C.data_C (heap_MsIntVec_C s (hh h)) = NULL" "isize s (hh h) = 0" "icap s (hh h) = 0"
             "MsIntVec_C.data_C (heap_MsIntVec_C s (hi h)) = NULL" "isize s (hi h) = 0" "icap s (hi h) = 0"
  shows "heap_rep s h ([], []) ∧ heap_fp s h = ptr_span h"
proof -
  have "int.rep s (hh h) [] ∧ int.blk s (hh h) = {}" "int.rep s (hi h) [] ∧ int.blk s (hi h) = {}"
    using int.rep_empty[OF hh_valid[OF v]] int.rep_empty[OF hi_valid[OF v]] e by simp_all
  then show ?thesis using v by (simp add: heap_rep_pair hraw_def heap_keys_ok_def ms_int_max_def heap_fp_def)
qed

lemma lframe_vec_fields:
  assumes "⋀a p. p ≠ hh h ⟹ p ≠ hi h ⟹ g a p = a p"
  shows "lframe (ptr_span h) s (heap_MsIntVec_C_update g s)"
  unfolding lframe_def heaps_agree_def
  using assms span_sub_neq[OF hh_span[of h]] span_sub_neq[OF hi_span[of h]] by auto

lemma lframe_hmap: "lframe (ptr_span h) s s' ⟹ lframe (ptr_span h) s (heap_MsHeap_C_map h f s')"
  by (drule lframe_trans[OF _ lframe_heap_MsHeap_C_map0[of h s' f]]) simp

lemma ms_vec_init'_vcg:
  "IS_VALID(MsIntVec_C) s v ⟹
   (⋀t. int.rep t v [] ⟹ int.blk t v = {} ⟹ lframe (ptr_span v) s t ⟹ Q (Result ()) t) ⟹
   ms_vec_init' v ∙ s ⦃Q⦄"
  by (rule runs_to_weaken[OF ms_vec_init'_spec]) auto

lemma hmap_field_vec:
  "heap_MsIntVec_C (heap_MsHeap_C_map h (λ_. less_C_update g (heap_MsHeap_C s h)) s) = heap_MsIntVec_C s"
  "heap_MsIntVec_C (heap_MsHeap_C_map h (λ_. context_C_update g (heap_MsHeap_C s h)) s) = heap_MsIntVec_C s"
  by (auto simp: heap_MsHeap_C_map_def fun_upd_apply fun_eq_iff)

lemma int_rep_heap_cong:
  "heap_MsIntVec_C t = heap_MsIntVec_C s ⟹ heap_typing t = heap_typing s ⟹ ghost'state_'' t = ghost'state_'' s ⟹
   heap_w32 t = heap_w32 s ⟹ int.rep t v xs = int.rep s v xs ∧ int.blk t v = int.blk s v"
  by (simp add: int.rep_def int.blk_def)

lemma hh_notin: "¬ ptr_span h ⊆ ptr_span (hh h)" "¬ ptr_span h ⊆ ptr_span (hi h)"
  using hh_hi_disj[of h] hh_span[of h] hi_span[of h] ptr_span_self[of "hi h"] ptr_span_self[of "hh h"] by blast+

section ‹‹ms_heap_init››

lemma init_mid:
  assumes v: "IS_VALID(MsHeap_C) s h" and f: "lframe (ptr_span (hh h)) s t"
  shows "IS_VALID(MsIntVec_C) t (hi h)"
  using hi_valid[OF lframe_valid_notin[OF f hh_notin(1) v]] .

lemma init_final:
  fixes lf ctx :: "unit ptr"
  assumes v: "IS_VALID(MsHeap_C) s h"
      and p1: "int.rep t (hh h) []" "int.blk t (hh h) = {}" "lframe (ptr_span (hh h)) s t"
      and p2: "int.rep ta (hi h) []" "int.blk ta (hi h) = {}" "lframe (ptr_span (hi h)) t ta"
  defines "T ≡ heap_MsHeap_C_map h (λ_. context_C_update (λ_. ctx)
                 (heap_MsHeap_C (heap_MsHeap_C_map h (λ_. less_C_update (λ_. lf) (heap_MsHeap_C ta h)) ta) h)) ta"
  shows "heap_rep T h ([], []) ∧ hfields T h = (lf, ctx) ∧ heap_fp T h = ptr_span h ∧ lframe (ptr_span h) s T"
proof -
  have v1: "IS_VALID(MsHeap_C) t h" using lframe_valid_notin[OF p1(3) hh_notin(1) v] .
  have v2: "IS_VALID(MsHeap_C) ta h" using lframe_valid_notin[OF p2(3) hh_notin(2) v1] .
  have A: "ptr_span (hi h) ∩ int.fp t (hh h) = {}" using hh_hi_disj[of h] p1(2) by (auto simp: int.fp_def)
  note r1 = int.rep_frame[OF p1(1) p2(3) A]
  have hv: "heap_MsIntVec_C T = heap_MsIntVec_C ta"
    by (auto simp: T_def heap_MsHeap_C_map_def fun_upd_apply fun_eq_iff)
  have ht: "heap_typing T = heap_typing ta" "ghost'state_'' T = ghost'state_'' ta" "heap_w32 T = heap_w32 ta"
    by (simp_all add: T_def hmap_other)
  have c: "int.rep T v xs = int.rep ta v xs ∧ int.blk T v = int.blk ta v" for v xs
    by (rule int_rep_heap_cong[OF hv ht])
  have vT: "IS_VALID(MsHeap_C) T h" using v2 by (simp add: T_def hmap_other)
  have e: "int.rep T (hh h) []" "int.blk T (hh h) = {}" "int.rep T (hi h) []" "int.blk T (hi h) = {}"
    using c[of "hh h" "[]"] c[of "hi h" "[]"] r1 p2(1,2) p1(2) by auto
  have rep: "heap_rep T h ([], [])" "heap_fp T h = ptr_span h"
    using e vT by (simp_all add: heap_rep_pair hraw_def heap_keys_ok_def ms_int_max_def heap_fp_def)
  have hf: "hfields T h = (lf, ctx)"
    unfolding T_def hfields_map using hfields_map[of h _ ta] by (simp add: hfields_def)
  have fr: "lframe (ptr_span h) s T"
    unfolding T_def
    by (rule lframe_hmap, rule lframe_mono[OF lframe_trans[OF p1(3) p2(3)]]) (use hh_span hi_span in auto)
  show ?thesis using rep hf fr by simp
qed

lemma ms_heap_init'_spec:
  assumes v: "IS_VALID(MsHeap_C) s h"
  shows "ms_heap_init' h lf ctx ∙ s ⦃λr t. r = Result (if lf ≠ NULL then 1 else 0) ∧
           heap_rep t h ([], []) ∧ hfields t h = (lf, ctx) ∧ heap_fp t h = ptr_span h ∧
           lframe (ptr_span h) s t⦄"
  unfolding ms_heap_init'_def
  supply ms_vec_init'_vcg[runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(rule v hh_valid[OF v])?›)
  apply (all ‹(erule init_mid[OF v, simplified])?›)
  apply (all ‹(insert init_final[OF v, simplified], blast)›)
  done


section ‹‹ms_heap_contains››

lemma scast_wi:
  assumes "- (2^31) ≤ key" "key < 2^31"
  shows "SCAST(32 signed → 64) (word_of_int key) = (word_of_int key :: 64 word)"
proof -
  have "sint (word_of_int key :: 32 signed word) = key" by (rule sint_of_int_eq) (use assms in simp_all)
  then show ?thesis by (metis Word.of_int_sint)
qed

lemma wi64_unat: "0 ≤ k ⟹ k < 2^63 ⟹ unat (word_of_int k :: 64 word) = nat k"
  by (simp add: unat_def uint_word_of_int)

lemma wi64_less:
  assumes "0 ≤ key" "key < 2^31"
  shows "((word_of_int key :: 64 word) < m) ⟷ nat key < unat m"
  using assms wi64_unat[of key] by (simp add: word_less_nat_alt)

lemma uint_wi_le:
  assumes "-1 ≤ k" "k < 2^31"
  shows "(uint (word_of_int k :: 32 word) ≤ 2147483647) ⟷ 0 ≤ k"
proof (cases "0 ≤ k")
  case True then show ?thesis using assms by (simp add: uint_word_of_int)
next
  case False then have k: "k = -1" using assms by simp
  have "uint (word_of_int k :: 32 word) = k mod 2^32" by (simp only: uint_word_of_int) simp
  then show ?thesis using k by simp
qed

lemma hraw_idx_w:
  assumes r: "hraw s h H I" and k: "0 ≤ k" "nat k < length I"
  shows "heap_w32 s (PTR_COERCE(32 signed word → 32 word) (idata s (hi h) +⇩p k)) = word_of_int (I ! nat k)"
proof -
  have rep: "int.rep s (hi h) (wl I)" using r by (simp add: hraw_def)
  have e: "k = int (nat k)" using k by simp
  show ?thesis using int.rep_cell_val[OF rep, of "nat k"] k by (subst e) simp
qed

lemma ms_heap_contains'_spec:
  assumes hr: "heap_rep s h (HS, IX)" and k: "key < 2^31"
  shows "ms_heap_contains' h key s = Some (if key ∈ set HS then 1 else 0)"
proof -
  have raw: "hraw s h HS IX" and ok: "heap_keys_ok HS IX" and lb: "length IX ≤ ms_int_max - 1"
    using hr by (auto simp: heap_rep_pair)
  have v: "IS_VALID(MsHeap_C) s h" using raw by (simp add: hraw_def)
  have len: "unat (isize s (hi h)) = length IX" using raw int.rep_len[of s "hi h" "wl IX"] by (simp add: hraw_def)
  show ?thesis
  proof (cases "0 ≤ key ∧ nat key < length IX")
    case False
    then have "key ∉ set HS" using ok by (auto simp: heap_keys_ok_def)
    moreover have "¬ (0 ≤ key ∧ (word_of_int key :: 64 word) < isize s (hi h))"
      using False k wi64_less[of key "isize s (hi h)"] len by auto
    ultimately show ?thesis using k v
      by (auto simp: ms_heap_contains'_def ocondition_def oguard_def ogets_def obind_def oreturn_def scast_wi K_def)
  next
    case True
    have ic: "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (idata s (hi h) +⇩p key))"
      using hraw_idx_cell[OF raw, of key] True by simp
    have iv: "heap_w32 s (PTR_COERCE(32 signed word → 32 word) (idata s (hi h) +⇩p key)) = word_of_int (IX ! nat key)"
      using hraw_idx_w[OF raw, of key] True by simp
    have rg: "-1 ≤ IX ! nat key" "IX ! nat key < 2^31"
      using heap_keys_ok_bounds(2)[OF ok] heap_keys_range[OF ok lb] True by auto
    have lt: "(word_of_int key :: 64 word) < isize s (hi h)" using True k wi64_less[of key "isize s (hi h)"] len by simp
    have "(key ∈ set HS) ⟷ 0 ≤ IX ! nat key" using heap_keys_ok_contains[OF ok, of key] True by simp
    then show ?thesis using k v ic iv lt uint_wi_le[OF rg] True
      by (auto simp: ms_heap_contains'_def ocondition_def oguard_def ogets_def obind_def oreturn_def scast_wi INT_MAX_def K_def)
  qed
qed


lemma ms_heap_contains'_vcg:
  "heap_rep s h (HS, IX) ⟹ key < 2^31 ⟹ Q (Result (if key ∈ set HS then 1 else 0)) s ⟹
   gets_the (ms_heap_contains' h key) ∙ s ⦃Q⦄"
  by (runs_to_vcg; simp add: ms_heap_contains'_spec)

section ‹Reading the index of a present key›

lemma ucast_wi_s32: "UCAST(32 → 32 signed) (word_of_int x) = (word_of_int x :: 32 signed word)"
  by (rule word_eqI) (simp add: bit_simps)

lemma idx_read:
  assumes hr: "heap_rep s h (HS, IX)" and km: "key ∈ set HS"
  defines "c ≡ PTR_COERCE(32 signed word → 32 word) (idata s (hi h) +⇩p key)"
  shows "IS_VALID(32 word) s c ∧ unat (SCAST(32 signed → 64) (UCAST(32 → 32 signed) (heap_w32 s c))) < length HS ∧
         HS ! unat (SCAST(32 signed → 64) (UCAST(32 → 32 signed) (heap_w32 s c))) = key"
proof -
  have raw: "hraw s h HS IX" and ok: "heap_keys_ok HS IX" and lb: "length IX ≤ ms_int_max - 1"
    using hr by (auto simp: heap_rep_pair)
  have k: "0 ≤ key" "nat key < length IX" using ok km by (auto simp: heap_keys_ok_def)
  have p: "0 ≤ IX ! nat key" "nat (IX ! nat key) < length HS" "HS ! nat (IX ! nat key) = key"
    using ok km k unfolding heap_keys_ok_def by auto
  have rg: "IX ! nat key < 2^31" using heap_keys_range[OF ok lb] k by auto
  have w: "heap_w32 s c = word_of_int (IX ! nat key)" using hraw_idx_w[OF raw, of key] k by (simp add: c_def)
  have e: "unat (SCAST(32 signed → 64) (UCAST(32 → 32 signed) (heap_w32 s c))) = nat (IX ! nat key)"
    using p(1) rg by (simp add: w ucast_wi_s32 scast_wi wi64_unat)
  show ?thesis using hraw_idx_cell[OF raw, of key] k e p by (simp add: c_def)
qed

section ‹‹ms_heap_decrease›, ‹ms_heap_increase››

definition heap_moved :: "lifted_globals ⇒ MsHeap_C ptr ⇒ int list ⇒ int list ⇒ lifted_globals ⇒ bool" where
  "heap_moved s h HS IX t ≡ ∃HS' IX'. heap_rep t h (HS', IX') ∧ mset HS' = mset HS ∧ length IX' = length IX ∧
     (∃f. t = heap_w32_update f s) ∧ lframe (int.blk s (hh h) ∪ int.blk s (hi h)) s t"

lemma heap_percolate_up'_vcg:
  "heap_rep s h (HS, IX) ⟹ unat i < length HS ⟹ heap_cmp_ok s h n ⟹ length IX ≤ n ⟹
   (⋀r t. heap_moved s h HS IX t ⟹ Q r t) ⟹ heap_percolate_up' h i ∙ s ⦃Q⦄"
  by (rule runs_to_weaken[OF heap_percolate_up'_spec]) (auto simp: heap_moved_def)

lemma heap_percolate_down'_vcg:
  "heap_rep s h (HS, IX) ⟹ unat i < length HS ⟹ heap_cmp_ok s h n ⟹ length IX ≤ n ⟹
   (⋀r t. heap_moved s h HS IX t ⟹ Q r t) ⟹ heap_percolate_down' h i ∙ s ⦃Q⦄"
  by (rule runs_to_weaken[OF heap_percolate_down'_spec]) (auto simp: heap_moved_def)

lemma ms_heap_decrease'_spec:
  assumes hr: "heap_rep s h (HS, IX)" and k: "key < 2^31" and cmp: "heap_cmp_ok s h n" and n: "length IX ≤ n"
  shows "ms_heap_decrease' h key ∙ s ⦃λr t. if key ∈ set HS then r = Result 1 ∧ heap_moved s h HS IX t
                                          else r = Result 0 ∧ t = s⦄"
  unfolding ms_heap_decrease'_def
  supply ms_heap_contains'_vcg[where HS=HS and IX=IX, runs_to_vcg]
         heap_percolate_up'_vcg[where HS=HS and IX=IX and n=n, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(insert hr k cmp n idx_read[OF hr], (auto simp: heap_rep_pair hraw_def)[1])›)
  done

lemma ms_heap_increase'_spec:
  assumes hr: "heap_rep s h (HS, IX)" and k: "key < 2^31" and cmp: "heap_cmp_ok s h n" and n: "length IX ≤ n"
  shows "ms_heap_increase' h key ∙ s ⦃λr t. if key ∈ set HS then r = Result 1 ∧ heap_moved s h HS IX t
                                          else r = Result 0 ∧ t = s⦄"
  unfolding ms_heap_increase'_def
  supply ms_heap_contains'_vcg[where HS=HS and IX=IX, runs_to_vcg]
         heap_percolate_down'_vcg[where HS=HS and IX=IX and n=n, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(insert hr k cmp n idx_read[OF hr], (auto simp: heap_rep_pair hraw_def)[1])›)
  done


section ‹‹ms_heap_get››

lemma ms_heap_get'_spec:
  assumes hr: "heap_rep s h (HS, IX)"
  assumes out: "unat i < length HS ⟹ IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) out) ∧
                  ptr_span out ∩ heap_fp s h = {}"
  shows "ms_heap_get' h i out ∙ s ⦃λr t.
     if unat i < length HS
     then r = Result 1 ∧ sint (heap_w32 t (PTR_COERCE(32 signed word → 32 word) out)) = HS ! unat i ∧
          heap_rep t h (HS, IX) ∧ heap_fp t h = heap_fp s h ∧ hfields t h = hfields s h ∧ lframe (ptr_span out) s t
     else r = Result 0 ∧ t = s⦄"
proof -
  have raw: "hraw s h HS IX" and ok: "heap_keys_ok HS IX" and lb: "length IX ≤ ms_int_max - 1"
    using hr by (auto simp: heap_rep_pair)
  have rep: "int.rep s (hh h) (wl HS)" and v: "IS_VALID(MsHeap_C) s h" using raw by (auto simp: hraw_def)
  have rg: "unat i < length HS ⟹ - (2^31) ≤ HS ! unat i ∧ HS ! unat i < 2^31"
    using heap_keys_range[OF ok lb] by auto
  have dj: "unat i < length HS ⟹ ptr_span out ∩ int.fp s (hh h) = {}"
    using out hraw_fp(1)[OF raw] by blast
  show ?thesis
    unfolding ms_heap_get'_def
    apply runs_to_vcg
    subgoal by (rule v)
    apply (rule runs_to_weaken[OF ms_vec_get'_spec[OF rep]])
    subgoal using out dj by (simp add: Int_commute)
    subgoal for r t
      apply (cases "unat i < length HS")
      subgoal
        using heap_rep_frame[OF hr, of "ptr_span out" t] out rg sint_wi
        by (auto simp: Int_commute)
      subgoal by simp
      done
    done
qed

section ‹‹ms_heap_release››

lemma hraw_notin_fp:
  assumes r: "hraw s h H I"
  shows "¬ ptr_span h ⊆ int.fp s (hh h)" "¬ ptr_span h ⊆ int.fp s (hi h)"
proof -
  have "ptr_val (hi h) ∈ ptr_span h" "ptr_val (hi h) ∉ int.fp s (hh h)"
    using hi_span[of h] ptr_span_self[of "hi h"] hh_hi_disj[of h] r by (auto simp: hraw_def int.fp_def)
  moreover have "ptr_val (hh h) ∈ ptr_span h" "ptr_val (hh h) ∉ int.fp s (hi h)"
    using hh_span[of h] ptr_span_self[of "hh h"] hh_hi_disj[of h] r by (auto simp: hraw_def int.fp_def)
  ultimately show "¬ ptr_span h ⊆ int.fp s (hh h)" "¬ ptr_span h ⊆ int.fp s (hi h)" by blast+
qed

lemma ms_heap_release'_spec:
  assumes hr: "heap_rep s h (HS, IX)"
  shows "ms_heap_release' h ∙ s ⦃λr t. int.rep t (hh h) [] ∧ int.rep t (hi h) [] ∧ heap_fp t h = ptr_span h ∧
           IS_VALID(MsHeap_C) t h ∧ lframe (heap_fp s h) s t ∧
           (∀x ∈ int.blk s (hh h) ∪ int.blk s (hi h). ¬ fst (heap_typing t x))⦄"
proof -
  have raw: "hraw s h HS IX" using hr by (simp add: heap_rep_pair)
  have v: "IS_VALID(MsHeap_C) s h" and rh: "int.rep s (hh h) (wl HS)" and ri: "int.rep s (hi h) (wl IX)"
    using raw by (auto simp: hraw_def)
  have dj: "int.fp s (hh h) ∩ int.fp s (hi h) = {}"
    using raw hh_hi_disj[of h] hh_span[of h] hi_span[of h] by (auto simp: hraw_def int.fp_def)
  show ?thesis
    unfolding ms_heap_release'_def
    apply runs_to_vcg
    subgoal by (rule v)
    apply (rule runs_to_weaken[OF ms_vec_clear'_spec[OF rh, of 1]])
    apply (simp only: simp_thms one_neq_zero if_False)
    apply (elim conjE)
    subgoal premises c for r1 t1
    proof -
      have r1: "int.rep t1 (hi h) (wl IX) ∧ int.fp t1 (hi h) = int.fp s (hi h) ∧ int.blk t1 (hi h) = int.blk s (hi h)"
        using int.rep_frame[OF ri c(3)] dj by (auto simp: Int_commute)
      have v1: "IS_VALID(MsHeap_C) t1 h" using lframe_valid_notin[OF c(3) hraw_notin_fp(1)[OF raw] v] .
      show ?thesis
        apply (cases r1)
         subgoal by (simp add: default_unit_def)
        apply simp
        apply (rule runs_to_weaken[OF ms_vec_clear'_spec[OF r1[THEN conjunct1], of 1]])
        apply (simp only: simp_thms one_neq_zero if_False)
        apply (elim conjE)
        subgoal premises d for r2 t2
        proof -
          have A: "int.fp t1 (hi h) ∩ int.fp t1 (hh h) = {}"
            using dj r1 c(2) by (auto simp: int.fp_def int.blk_def)
          have rh2: "int.rep t2 (hh h) [] ∧ int.blk t2 (hh h) = {}"
            using int.rep_frame[OF c(1) d(3) A] c(2) by simp
          have nf: "¬ ptr_span h ⊆ int.fp t1 (hi h)"
          proof -
            have "ptr_val (hh h) ∈ ptr_span h" "ptr_val (hh h) ∉ int.fp t1 (hi h)"
              using hh_span[of h] ptr_span_self[of "hh h"] hh_hi_disj[of h] raw r1
              by (auto simp: hraw_def int.fp_def)
            then show ?thesis by blast
          qed
          have v2: "IS_VALID(MsHeap_C) t2 h" using lframe_valid_notin[OF d(3) nf v1] .
          have fr: "lframe (heap_fp s h) s t2"
            by (rule lframe_mono[OF lframe_trans[OF c(3) d(3)]])
               (use r1 hh_span[of h] hi_span[of h] in ‹auto simp: heap_fp_def int.fp_def›)
          have ty: "∀x ∈ int.blk s (hh h) ∪ int.blk s (hi h). ¬ fst (heap_typing t2 x)"
          proof
            fix x assume x: "x ∈ int.blk s (hh h) ∪ int.blk s (hi h)"
            show "¬ fst (heap_typing t2 x)"
            proof (cases "x ∈ int.blk s (hh h)")
              case True
              then have "x ∉ int.fp t1 (hi h)" using raw r1 dj by (auto simp: hraw_def int.fp_def)
              then show ?thesis using c(4) True lframe_typing_out[OF d(3)] by auto
            next
              case False then have "x ∈ int.blk t1 (hi h)" using x r1 by auto
              then show ?thesis using d(4) by (simp add: int.blk_def)
            qed
          qed
          show ?thesis using rh2 d(1,2) v2 fr ty by (simp add: heap_fp_def)
        qed
        done
    qed
    done
qed


section ‹Preservation of disjoint vectors and heaps›

text ‹Every heap operation above changes memory only inside the heap's
  footprint (blocks freed by ‹release› are no longer typed).  Hence any vector
  of the five vector types, and any other heap, whose footprint is disjoint
  from ‹heap_fp› survives.›

lemma heap_moved_frame: "heap_moved s h HS IX t ⟹ lframe (heap_fp s h) s t"
  unfolding heap_moved_def by (auto simp: heap_fp_def elim!: lframe_mono)

context vec_inst
begin

lemma heap_op_other:
  assumes "rep s w ys" "lframe (heap_fp s h) s t" "fp s w ∩ heap_fp s h = {}"
  shows "rep t w ys ∧ fp t w = fp s w"
  using rep_frame[OF assms(1,2)] assms(3) by (auto simp: Int_commute)

lemma heap_percolate_up'_other:
  assumes a: "heap_rep s h (HS, IX)" "unat i < length HS" "heap_cmp_ok s h n" "length IX ≤ n"
      and w: "rep s w ys" "fp s w ∩ heap_fp s h = {}"
  shows "heap_percolate_up' h i ∙ s ⦃λr t. rep t w ys ∧ fp t w = fp s w⦄"
  by (rule heap_percolate_up'_vcg[OF a]) (rule heap_op_other[OF w(1) heap_moved_frame w(2)])

lemma heap_percolate_down'_other:
  assumes a: "heap_rep s h (HS, IX)" "unat i < length HS" "heap_cmp_ok s h n" "length IX ≤ n"
      and w: "rep s w ys" "fp s w ∩ heap_fp s h = {}"
  shows "heap_percolate_down' h i ∙ s ⦃λr t. rep t w ys ∧ fp t w = fp s w⦄"
  by (rule heap_percolate_down'_vcg[OF a]) (rule heap_op_other[OF w(1) heap_moved_frame w(2)])

lemma ms_heap_decrease'_other:
  assumes a: "heap_rep s h (HS, IX)" "key < 2^31" "heap_cmp_ok s h n" "length IX ≤ n"
      and w: "rep s w ys" "fp s w ∩ heap_fp s h = {}"
  shows "ms_heap_decrease' h key ∙ s ⦃λr t. rep t w ys ∧ fp t w = fp s w⦄"
  apply (rule runs_to_weaken[OF ms_heap_decrease'_spec[OF a]])
  subgoal for r t
    using heap_op_other[OF w(1) heap_moved_frame[of s h HS IX t] w(2)] w(1) by (cases "key ∈ set HS") auto
  done

lemma ms_heap_increase'_other:
  assumes a: "heap_rep s h (HS, IX)" "key < 2^31" "heap_cmp_ok s h n" "length IX ≤ n"
      and w: "rep s w ys" "fp s w ∩ heap_fp s h = {}"
  shows "ms_heap_increase' h key ∙ s ⦃λr t. rep t w ys ∧ fp t w = fp s w⦄"
  apply (rule runs_to_weaken[OF ms_heap_increase'_spec[OF a]])
  subgoal for r t
    using heap_op_other[OF w(1) heap_moved_frame[of s h HS IX t] w(2)] w(1) by (cases "key ∈ set HS") auto
  done

lemma ms_heap_release'_other:
  assumes a: "heap_rep s h (HS, IX)" and w: "rep s w ys" "fp s w ∩ heap_fp s h = {}"
  shows "ms_heap_release' h ∙ s ⦃λr t. rep t w ys ∧ fp t w = fp s w⦄"
  apply (rule runs_to_weaken[OF ms_heap_release'_spec[OF a]])
  subgoal for r t using heap_op_other[OF w(1) _ w(2), of t] by blast
  done

end

text ‹A second heap disjoint from the first survives too.›
lemma heap_moved_other_heap:
  "heap_moved s h HS IX t ⟹ heap_rep s h' X ⟹ heap_fp s h ∩ heap_fp s h' = {} ⟹
   heap_rep t h' X ∧ heap_fp t h' = heap_fp s h' ∧ hfields t h' = hfields s h'"
  by (rule heap_rep_frame) (auto dest: heap_moved_frame)

end
