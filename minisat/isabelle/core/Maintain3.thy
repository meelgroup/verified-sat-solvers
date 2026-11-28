(* Layer 5: ms_heap_build keeps the solver's own scalar fields (sd_eq), the
   C-level specification of ms_solver_rebuild_order_heap, reduction_sort and
   the prefix of ms_solver_reduce_db (c/minisat_maintain.c), over the
   AutoCorres2 abstraction. *)
theory Maintain3
  imports Maintain2 Heap_Build Analyze2
begin

section ‹‹ms_heap_build› keeps the dedicated solver heap›

text ‹The solver struct ‹sp› is typed and not stack-free in the caller's
  state, and meets the heap's footprint only inside the heap struct.  So
  every region of ‹build_ok› meets it only inside the heap struct, whose
  bytes are written only through the ‹MsIntVec_C› heap.›

lemma sp_region:
  assumes vsp: "IS_VALID(MsSolver_C) s sp" and dsp: "ptr_span sp ∩ F ⊆ ptr_span h"
      and S: "sfresh s F B"
  shows "ptr_span sp ∩ (F ∪ B) ⊆ ptr_span h"
proof -
  have ty: "⋀x. x ∈ ptr_span sp ⟹ fst (heap_typing s x)" using vsp ptr_valid_typed by blast
  have ns: "ptr_span sp ∩ stack_free (heap_typing s) = {}"
    by (rule ptr_valid_stack_free_disj[OF vsp]) simp
  show ?thesis using ty ns dsp S by (auto simp: sfresh_def)
qed

lemma sp_B:
  assumes vsp: "IS_VALID(MsSolver_C) s sp" and S: "sfresh s {} B"
  shows "ptr_span sp ∩ B = {}"
proof -
  have ty: "⋀x. x ∈ ptr_span sp ⟹ fst (heap_typing s x)" using vsp ptr_valid_typed by blast
  have ns: "ptr_span sp ∩ stack_free (heap_typing s) = {}"
    by (rule ptr_valid_stack_free_disj[OF vsp]) simp
  show ?thesis using ty ns S by (auto simp: sfresh_def)
qed

lemma ms_vec_clear'_sd_vcg:
  "int.rep s v xs ⟹ ptr_span p ∩ int.blk s v = {} ⟹ (⋀r t. sd_eq p s t ⟹ Q r t) ⟹ ms_vec_clear' v d ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_vec_clear'_sd]) auto

lemma ms_vec_move'_sd:
  assumes rd: "int.rep s dst ys" and dj: "ptr_span p ∩ int.blk s dst = {}"
  shows "ms_vec_move' src dst ∙ s ?⦃λr t. sd_eq p s t⦄"
  unfolding ms_vec_move'_def ms_vec_init'_def
  supply ms_vec_clear'_sd_vcg[OF rd dj, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp add: sd_eq_def)?›)
  done

lemma move1_sd_vcg:
  assumes pre: "bpre s h ns ws HS IX" and vsp: "IS_VALID(MsSolver_C) s sp"
      and dsp: "ptr_span sp ∩ heap_fp s h ⊆ ptr_span h" and b: "bl2 s h ns ws HS IX p1 p2 u"
      and Q: "⋀t. bm1 s h ws IX p1 p2 t ⟹ sd_eq sp s t ⟹ Q (Result ()) t"
  shows "ms_vec_move' p1 (hh h) ∙ u ⦃Q⦄"
proof -
  obtain J where w: "bw s h ns ws HS IX p1 p2 ws (wl J) u" using b by (auto simp: bl2_def)
  note f = bw_facts[OF pre w]
  obtain B where B: "lframe B s u" "sfresh s {} B" using w unfolding bw_def by blast
  have sd0: "sd_eq sp s u" by (rule lframe_sd_eq[OF B(1) sp_B[OF vsp B(2)]])
  have raw: "hraw u h HS IX" using f(5) by (simp add: heap_rep_pair)
  have rh: "int.rep u (hh h) (wl HS)" using raw by (simp add: hraw_def)
  have hfp: "heap_fp u h = heap_fp s h" using w by (simp add: bw_def)
  have dj: "ptr_span sp ∩ int.blk u (hh h) = {}"
    using dsp hfp raw unfolding heap_fp_def hraw_def by blast
  have "ms_vec_move' p1 (hh h) ∙ u ⦃λr t. sd_eq sp u t ∧ (r = Result () ∧ bm1 s h ws IX p1 p2 t)⦄"
    by (rule runs_to_partial_runs_to_fuse[OF ms_vec_move'_sd[OF rh dj] move1_vcg[OF pre b]]) simp
  then show ?thesis by (rule runs_to_weaken) (use Q sd_eq_trans[OF sd0] in auto)
qed

lemma move2_sd_vcg:
  assumes pre: "bpre s h ns ws HS IX" and vsp: "IS_VALID(MsSolver_C) s sp"
      and dsp: "ptr_span sp ∩ heap_fp s h ⊆ ptr_span h" and b: "bm1 s h ws IX p1 p2 u" and sd0: "sd_eq sp s u"
      and Q: "⋀t. bm2 s h ws IX p1 p2 t ⟹ sd_eq sp s t ⟹ Q (Result ()) t"
  shows "ms_vec_move' p2 (hi h) ∙ u ⦃Q⦄"
proof -
  obtain J B where raw: "hraw u h (map sint ws) IX" and S: "sfresh s (heap_fp s h) B"
      and sub: "heap_fp u h ⊆ heap_fp s h ∪ B"
    using b unfolding bm1_def by blast
  have ri: "int.rep u (hi h) (wl IX)" using raw by (simp add: hraw_def)
  have R: "ptr_span sp ∩ (heap_fp s h ∪ B) ⊆ ptr_span h" by (rule sp_region[OF vsp dsp S])
  have dj: "ptr_span sp ∩ int.blk u (hi h) = {}"
    using R sub raw unfolding heap_fp_def hraw_def by blast
  have "ms_vec_move' p2 (hi h) ∙ u ⦃λr t. sd_eq sp u t ∧ (r = Result () ∧ bm2 s h ws IX p1 p2 t)⦄"
    by (rule runs_to_partial_runs_to_fuse[OF ms_vec_move'_sd[OF ri dj] move2_vcg[OF pre b]]) simp
  then show ?thesis by (rule runs_to_weaken) (use Q sd_eq_trans[OF sd0] in auto)
qed

lemma perc_loop_sd:
  "(whileLoop (λi s. 0 < i) (λi. do { ret ← heap_percolate_down' h (i - 1); return (i - 1) }) i0
     :: (unit, 64 word, lifted_globals) spec_monad) ∙ s ?⦃λr t. sd_eq p s t⦄"
  supply heap_percolate_down'_sd_vcg[where p=p, runs_to_vcg]
  apply (rule runs_to_partial_whileLoop[where I="λ_ u. sd_eq p s u"])
     apply (simp_all add: sd_eq_def)
  apply (all ‹(runs_to_vcg)?›)
  apply (all ‹(simp add: sd_eq_def)?›)
  done

lemma perc_sd_vcg:
  assumes cmp: "heap_cmp_ok s h n" and nIX: "length IX ≤ n" and b: "bm2 s h ws IX p1 p2 u" and sd0: "sd_eq sp s u"
      and i0: "i0 = MsIntVec_C.size_C (heap_C (heap_MsHeap_C u h)) div 2"
      and Q: "⋀j t. bfin s h ws IX p1 p2 t ⟹ sd_eq sp s t ⟹ Q (Result j) t"
  shows "(whileLoop (λi s. 0 < i) (λi. do { ret ← heap_percolate_down' h (i - 1); return (i - 1) }) i0
          :: (unit, 64 word, lifted_globals) spec_monad) ∙ u ⦃Q⦄"
proof -
  have "(whileLoop (λi s. 0 < i) (λi. do { ret ← heap_percolate_down' h (i - 1); return (i - 1) }) i0
          :: (unit, 64 word, lifted_globals) spec_monad) ∙ u
        ⦃λr t. sd_eq sp u t ∧ ((∃j. r = Result j) ∧ bfin s h ws IX p1 p2 t)⦄"
    by (rule runs_to_partial_runs_to_fuse[OF perc_loop_sd perc_loop_vcg[OF cmp nIX b i0]]) blast
  then show ?thesis by (rule runs_to_weaken) (use Q sd_eq_trans[OF sd0] in auto)
qed

lemma stk_sp: "stk s q ⟹ IS_VALID(MsSolver_C) s sp ⟹ ptr_span sp ∩ ptr_span q = {}"
  using ptr_valid_stack_free_disj[of "heap_typing s" sp] by (auto simp: stk_def)

lemma succ_leaf_sd:
  assumes cmp: "heap_cmp_ok s h n" and st1: "stk s p1" and st2: "stk s p2" and dj: "ptr_span p1 ∩ ptr_span p2 = {}"
      and b: "bfin s h ws IX p1 p2 u" and ok: "bok ws IX" and sd0: "sd_eq sp s u" and vsp: "IS_VALID(MsSolver_C) s sp"
  shows "root_ptr_valid (heap_typing u) p2 ∧ root_ptr_valid (heap_typing (heap_MsIntVec_C.stack_ptr_release 1 p2 u)) p1 ∧
         (build_ok s h ws HS IX n (Result 1)
           (heap_MsIntVec_C.stack_ptr_release 1 p1 (heap_MsIntVec_C.stack_ptr_release 1 p2 u)) ∧
          sd_eq sp s (heap_MsIntVec_C.stack_ptr_release 1 p1 (heap_MsIntVec_C.stack_ptr_release 1 p2 u)))"
proof -
  obtain B where v1: "root_ptr_valid (heap_typing u) p1" and v2: "root_ptr_valid (heap_typing u) p2"
      and L: "lframe (heap_fp s h ∪ B) s u"
      and sub: "ptr_span p1 ∪ ptr_span p2 ⊆ heap_fp s h ∪ B"
    using b unfolding bfin_def by blast
  note lf = leaf_frame[OF st1 st2 dj v1 v2 L sub]
  have "ptr_span sp ∩ (ptr_span p1 ∪ ptr_span p2) = {}" using stk_sp[OF st1 vsp] stk_sp[OF st2 vsp] by blast
  then have "sd_eq sp u (heap_MsIntVec_C.stack_ptr_release 1 p1 (heap_MsIntVec_C.stack_ptr_release 1 p2 u))"
    by (rule lframe_sd_eq[OF lf(3)])
  then show ?thesis using succ_leaf[OF cmp st1 st2 dj b ok, of HS] sd_eq_trans[OF sd0] by blast
qed

lemma build_ok0_sd:
  assumes "build_ok s h ws HS IX n (Result 0) t" and vsp: "IS_VALID(MsSolver_C) s sp"
  shows "sd_eq sp s t"
proof -
  obtain B where "lframe B s t" "sfresh s {} B" using assms(1) by (auto simp: build_ok_def)
  then show ?thesis using lframe_sd_eq sp_B[OF vsp] by blast
qed

lemma fail_leaf_sd:
  assumes pre: "bpre s h ns ws HS IX" and cmp: "heap_cmp_ok s h n"
      and st1: "stk s p1" and st2: "stk s p2" and dj: "ptr_span p1 ∩ ptr_span p2 = {}"
      and vsp: "IS_VALID(MsSolver_C) s sp"
      and b: "bwe s h ns ws HS IX p1 p2 u"
  shows "root_ptr_valid (heap_typing u) p2 ∧ root_ptr_valid (heap_typing (heap_MsIntVec_C.stack_ptr_release 1 p2 u)) p1 ∧
         (build_ok s h ws HS IX n (Result 0)
           (heap_MsIntVec_C.stack_ptr_release 1 p1 (heap_MsIntVec_C.stack_ptr_release 1 p2 u)) ∧
          sd_eq sp s (heap_MsIntVec_C.stack_ptr_release 1 p1 (heap_MsIntVec_C.stack_ptr_release 1 p2 u)))"
  using fail_leaf[OF pre cmp st1 st2 dj b] build_ok0_sd[OF _ vsp] by blast


theorem ms_heap_build'_sd:
  assumes hr: "heap_rep s h (HS, IX)" and rn: "int.rep s ns ws" and dn: "int.fp s ns ∩ heap_fp s h = {}"
      and cmp: "heap_cmp_ok s h n" and nIX: "length IX ≤ n"
      and vsp: "IS_VALID(MsSolver_C) s sp" and dsp: "ptr_span sp ∩ heap_fp s h ⊆ ptr_span h"
  shows "ms_heap_build' h ns ∙ s ⦃λr t. sd_eq sp s t ∧
                                         (if fst (hfields s h) = NULL then r = Result 0 ∧ t = s
                                          else build_ok s h ws HS IX n r t)⦄"
proof -
  have pre: "bpre s h ns ws HS IX" using hr rn dn by (simp add: bpre_def)
  have vh: "IS_VALID(MsHeap_C) s h" using hr by (simp add: heap_rep_pair hraw_def)
  show ?thesis
    unfolding ms_heap_build'_def
    apply (rule hb_guard_bind)
     apply (rule vh)
    apply (rule runs_to_condition)
     apply (simp add: hfields_def)
    apply (rule runs_to_weaken[where Q="λr t. build_ok s h ws HS IX n r t ∧ sd_eq sp s t"])
     prefer 2 apply (simp add: hfields_def)
    apply (rule MsIntVec_C.runs_to_guard_with_fresh_stack_ptr)
    apply (rule MsIntVec_C.runs_to_guard_with_fresh_stack_ptr)
    subgoal premises a for d1 p1 vs1 d2 p2 vs2
    proof -
      note ss = stack_setup[OF pre a(2) a(7)]
      note SL = succ_leaf_sd[OF cmp ss(2) ss(3) ss(4), unfolded One_nat_def]
      note FL = fail_leaf_sd[OF pre cmp ss(2) ss(3) ss(4) vsp, unfolded One_nat_def]
      show ?thesis
        supply init1_vcg[OF pre, where ?p1.0=p1 and ?p2.0=p2, runs_to_vcg]
               init2_vcg[OF pre, where ?p1.0=p1 and ?p2.0=p2, runs_to_vcg]
               copy1_vcg[OF pre, where ?p1.0=p1 and ?p2.0=p2 and ?X1.0="[]" and ?X2.0="[]", runs_to_vcg]
               copy2_vcg[OF pre, where ?p1.0=p1 and ?p2.0=p2 and ?X1.0=ws and ?X2.0="[]", runs_to_vcg]
               loop1_vcg[OF pre, where ?p1.0=p1 and ?p2.0=p2 and ?X1.0=ws, runs_to_vcg]
               loop2_vcg[OF pre, where ?p1.0=p1 and ?p2.0=p2, runs_to_vcg]
               move1_sd_vcg[OF pre vsp dsp, where ?p1.0=p1 and ?p2.0=p2, runs_to_vcg]
               move2_sd_vcg[OF pre vsp dsp, where ?p1.0=p1 and ?p2.0=p2, runs_to_vcg]
               perc_sd_vcg[OF cmp nIX, where ?p1.0=p1 and ?p2.0=p2 and ws=ws and sp=sp, runs_to_vcg]
               clear1_vcg[OF pre, where ?p1.0=p1 and ?p2.0=p2, runs_to_vcg]
               clear2_vcg[OF pre, where ?p1.0=p1 and ?p2.0=p2, runs_to_vcg]
        apply runs_to_vcg
        apply (all ‹(rule ss(1)[unfolded One_nat_def])?›)
        apply (all ‹(rule bwe_intro, assumption)?›)
        apply (all ‹(erule bw_valid_h[OF pre] bm2_valid_h bw_facts(7)[OF pre])?›)
        apply (all ‹(erule SL[THEN conjunct1] SL[THEN conjunct2, THEN conjunct1]
                           SL[THEN conjunct2, THEN conjunct2, THEN conjunct1] SL[THEN conjunct2, THEN conjunct2, THEN conjunct2],
                     assumption, assumption, rule vsp)?›)
        apply (all ‹(erule FL[THEN conjunct1] FL[THEN conjunct2, THEN conjunct1]
                           FL[THEN conjunct2, THEN conjunct2, THEN conjunct1] FL[THEN conjunct2, THEN conjunct2, THEN conjunct2])?›)
        done
    qed
    done
qed

section ‹‹ms_solver_rebuild_order_heap››

definition rb_body :: "MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ 8 word × 64 word ⇒
                       (8 word option, 8 word × 64 word, lifted_globals) spec_monad" where
  "rb_body solver vp ≡ λ(success, v).
     do {
       liftE (do {
         guard (λs. IS_VALID(MsSolver_C) s solver);
         guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
                      (MsIntVec_C.data_C (assigns_C (heap_MsSolver_C s solver)) +⇩p uint v)));
         guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
                      (MsIntVec_C.data_C (decision_C (heap_MsSolver_C s solver)) +⇩p uint v)))
       });
       value ← gets (λs. MsLbool_C (UCAST(32 → 8) (heap_w32 s (PTR_COERCE(32 signed word → 32 word)
                      (MsIntVec_C.data_C (assigns_C (heap_MsSolver_C s solver)) +⇩p uint v)))));
       ret ← gets (λs. heap_w32 s (PTR_COERCE(32 signed word → 32 word)
                      (MsIntVec_C.data_C (decision_C (heap_MsSolver_C s solver)) +⇩p uint v)) ≠ 0);
       ret ← liftE (condition (λs. ret)
                      (do { ret'_Bool'1 ← return (ms_lbool_equal' value (MsLbool_C 2));
                            return (if ret'_Bool'1 ≠ 0 then 1 else 0 :: int) })
                      (return 0));
       success ← condition (λs. ret ≠ 0)
                   (do {
                      ret ← liftE (condition (λs. 0x7FFFFFFF < v)
                               (return 1)
                               (do { ret'_Bool'1 ← ms_vec_push' vp (sint (UCAST(64 → 32 signed) v));
                                     return (if ret'_Bool'1 = 0 then 1 else 0 :: int) }));
                      condition (λs. ret ≠ 0) (throw 0) (return success)
                    })
                   (return success);
       liftE (do {
         (success, v) ← return (success, v + 1);
         guard (λs. IS_VALID(MsSolver_C) s solver);
         return (success, v)
       })
     }"

definition rb_loop :: "MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ (8 word option, 8 word × 64 word, lifted_globals) spec_monad" where
  "rb_loop solver vp ≡ whileLoop (λ(success, v) s. v < MsIntVec_C.size_C (assigns_C (heap_MsSolver_C s solver)))
                         (rb_body solver vp) (1, 0)"

lemmas rb_unf = ms_solver_rebuild_order_heap'_def[folded rb_body_def, folded rb_loop_def]

subsection ‹Pushes onto the local vector›

lemma ms_vec_push'_ty:
  assumes rep: "int.rep s v xs" and X: "∀x∈X. fst (heap_typing s x)" and dj: "X ∩ int.blk s v = {}"
  shows "ms_vec_push' v x ∙ s ?⦃λr t. tyeq X s t⦄"
  unfolding ms_vec_push'_def
  supply ms_vec_reserve'_ty_vcg[OF rep X dj, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(simp add: tyeq_def)?›)
  done

definition rb_inv :: "lifted_globals ⇒ MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ cst ⇒ lifted_globals ⇒ int list ⇒ bool" where
  "rb_inv s0 p vp cs u L ≡ solver_rep u p cs ∧ irep u vp L ∧ lsep u p vp ∧ astep s0 p vp {} u ∧
                          tyeq (ptr_span vp) s0 u"

lemma rb_push_vcg:
  assumes I: "rb_inv s0 p vp cs u L" and x: "- (2^31) ≤ x" "x < 2^31"
      and Q1: "⋀t. rb_inv s0 p vp cs t (L @ [x]) ⟹ Q (Result 1) t" and Q0: "Q (Result 0) u"
  shows "ms_vec_push' vp x ∙ u ⦃Q⦄"
proof -
  have rep: "solver_rep u p cs" and ir: "irep u vp L" and ls: "lsep u p vp" and st: "astep s0 p vp {} u"
      and ty: "tyeq (ptr_span vp) s0 u"
    using I by (simp_all add: rb_inv_def)
  have rv: "int.rep u vp (map word_of_int L)" by (rule irep_rep[OF ir])
  have X: "∀x∈ptr_span vp. fst (heap_typing u x)" using ptr_valid_typed[OF int.rep_valid[OF rv]] by blast
  have dj: "ptr_span vp ∩ int.blk u vp = {}" by (rule int.rep_disj[OF rv])
  have "ms_vec_push' vp x ∙ u ⦃λr t. tyeq (ptr_span vp) u t ∧
          ((r = Result 1 ∧ solver_rep t p cs ∧ irep t vp (L @ [x]) ∧ lsep t p vp ∧ astep u p vp {} t ∧
            heap_MsArena_C t (sar p) = heap_MsArena_C u (sar p)) ∨ (r = Result 0 ∧ t = u))⦄"
    by (rule runs_to_partial_runs_to_fuse[OF ms_vec_push'_ty[OF rv X dj] push_learned[OF rep ls ir x]])
  then show ?thesis
  proof (rule runs_to_weaken, elim conjE disjE)
    fix r :: "(unit, 8 word) exception_or_result" and t
    assume "tyeq (ptr_span vp) u t" "r = Result 1" "solver_rep t p cs" "irep t vp (L @ [x])"
      "lsep t p vp" "astep u p vp {} t"
    then show "Q r t" using Q1 astep_trans[OF st] tyeq_trans[OF ty] by (simp add: rb_inv_def)
  qed (use Q0 in simp)
qed

subsection ‹The collection loop›

definition rb_vars :: "cst ⇒ nat ⇒ int list" where
  "rb_vars cs k = map int (filter (λv. dec cs ! v = 1 ∧ ass cs ! v = 2) [0..<k])"

lemma rb_vars_Suc:
  "rb_vars cs (Suc k) = rb_vars cs k @ (if dec cs ! k = 1 ∧ ass cs ! k = 2 then [int k] else [])"
  by (simp add: rb_vars_def)

lemma lbool_eq_2: "a ∈ {0, 1, 2} ⟹ lbool_eq (UCAST(32 → 8) (word_of_int a :: 32 word)) 2 ⟷ a = 2"
  by (auto simp: lbool_eq_def)

lemma w32_of_sint: "sint (w :: 32 word) = a ⟹ w = word_of_int a"
  by auto

lemma sint_u64_s32: "unat (v :: 64 word) ≤ 2147483647 ⟹ sint (UCAST(64 → 32 signed) v) = int (unat v)"
proof -
  assume a: "unat v ≤ 2147483647"
  have "sint (word_of_int (int (unat v)) :: 32 signed word) = int (unat v)"
  proof (rule sint_of_int_eq)
    have h1: "0 ≤ int (unat v)" and h2: "int (unat v) ≤ 2147483647" using a by linarith+
    show "- (2 ^ (LENGTH(32 signed) - 1)) ≤ int (unat v)" by (rule order_trans[OF _ h1]) simp
    show "int (unat v) < 2 ^ (LENGTH(32 signed) - 1)" using h2 by simp
  qed
  then show ?thesis by (simp only: ucast_64_s32_wi)
qed

definition rb_I :: "lifted_globals ⇒ MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ cst ⇒
                    (8 word option, 8 word × 64 word) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "rb_I s0 p vp cs r u ≡
     (∃v. r = Result (1, v) ∧ unat v ≤ nv cs ∧ rb_inv s0 p vp cs u (rb_vars cs (unat v))) ∨
     (r = Exn 0 ∧ (∃L. rb_inv s0 p vp cs u L))"

lemma rb_body_spec:
  assumes I: "rb_I s0 p vp cs (Result a) u" and C: "snd a < MsIntVec_C.size_C (assigns_C (heap_MsSolver_C u p))"
      and ld: "length (dec cs) = nv cs" and hd: "∀v<nv cs. dec cs ! v ∈ {0, 1}" and ha: "∀v<nv cs. ass cs ! v ∈ {0, 1, 2}"
  shows "rb_body p vp a ∙ u ⦃λr t. rb_I s0 p vp cs r t ∧
           (∀b. r = Result b ⟶ ((b, t), a, u) ∈ measure (λ((sc, v), u). nv cs - unat v))⦄"
proof -
  obtain v where a: "a = (1, v)" and vn: "unat v ≤ nv cs" and ri: "rb_inv s0 p vp cs u (rb_vars cs (unat v))"
    using I by (auto simp: rb_I_def)
  have rep: "solver_rep u p cs" using ri by (simp add: rb_inv_def)
  have vp: "IS_VALID(MsSolver_C) u p" by (rule solver_rep_valid[OF rep])
  have sz: "unat (MsIntVec_C.size_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''assigns_C''])))) = nv cs"
    using int.rep_len[OF solver_rep_ivec_rep[OF rep, of IAssigns, THEN conjunct1]] solver_rep_nv[OF rep] by simp
  have vl: "unat v < nv cs" using C sz a by (simp add: word_less_nat_alt)
  have ka: "unat v < length (iget IAssigns cs)" using vl solver_rep_nv[OF rep] by simp
  have kd: "unat v < length (iget IDecision cs)" using vl ld by simp
  note RA0 = bcp_ivec_read[OF rep ka] and RD0 = bcp_ivec_read[OF rep kd]
  have RA: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word)
              (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''assigns_C'']))) +⇩p uint v))"
           "heap_w32 u (PTR_COERCE(32 signed word → 32 word)
              (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''assigns_C'']))) +⇩p uint v)) =
            word_of_int (ass cs ! unat v)"
    unfolding uint_nat using RA0[THEN conjunct1] RA0[THEN conjunct2, THEN conjunct1, THEN w32_of_sint] by simp_all
  have RD: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word)
              (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''decision_C'']))) +⇩p uint v))"
           "heap_w32 u (PTR_COERCE(32 signed word → 32 word)
              (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''decision_C'']))) +⇩p uint v)) =
            word_of_int (dec cs ! unat v)"
    unfolding uint_nat using RD0[THEN conjunct1] RD0[THEN conjunct2, THEN conjunct1, THEN w32_of_sint] by simp_all
  have dv: "(word_of_int (dec cs ! unat v) :: 32 word) ≠ 0 ⟷ dec cs ! unat v = 1"
    using hd vl by auto
  have av: "ms_lbool_equal' (MsLbool_C (UCAST(32 → 8) (word_of_int (ass cs ! unat v) :: 32 word))) (MsLbool_C 2) ≠ 0
            ⟷ ass cs ! unat v = 2"
    using lbool_eq_2[of "ass cs ! unat v"] ha vl by (simp add: ms_lbool_equal'_spec)
  have dv': "(word_of_int (dec cs ! unat v) :: 32 word) = 0 ⟷ dec cs ! unat v ≠ 1" using dv by blast
  have av': "ms_lbool_equal' (MsLbool_C (UCAST(32 → 8) (word_of_int (ass cs ! unat v) :: 32 word))) (MsLbool_C 2) = 0
            ⟷ ass cs ! unat v ≠ 2" using av by blast
  have i1: "unat (v + 1) = Suc (unat v)" by (rule unat_suc_64[OF vl, of "MsIntVec_C.size_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''assigns_C''])))"]) (simp add: sz)
  have meas: "nv cs - unat (v + 1) < nv cs - unat v" using i1 vl by simp
  have skip: "¬ (dec cs ! unat v = 1 ∧ ass cs ! unat v = 2) ⟹ rb_I s0 p vp cs (Result (1, v + 1)) u"
    using ri i1 vl by (auto simp: rb_I_def rb_vars_Suc)
  have exn: "rb_I s0 p vp cs (Exn 0) u" using ri by (auto simp: rb_I_def)
  have push: "rb_inv s0 p vp cs t (rb_vars cs (unat v) @ [int (unat v)]) ⟹ dec cs ! unat v = 1 ⟹ ass cs ! unat v = 2 ⟹
              rb_I s0 p vp cs (Result (1, v + 1)) t" for t
    using i1 vl by (auto simp: rb_I_def rb_vars_Suc)
  show ?thesis
    unfolding a rb_body_def prod.case
    apply runs_to_vcg
    apply (simp_all only: RA RD dv av dv' av' vp simp_thms)
    apply (all ‹(rule exn meas; fail)?›)
    apply (all ‹(rule skip; simp; fail)?›)
    subgoal premises P
    proof -
      have vb: "unat v ≤ 2147483647" using P(3) by (simp add: word_less_nat_alt not_less)
      have x1: "- (2^31) ≤ int (unat v)" by (rule order_trans[OF _ of_nat_0_le_iff]) simp
      have h2: "int (unat v) ≤ 2147483647" using vb by linarith
      have x2: "int (unat v) < 2^31" using h2 by simp
      show ?thesis
        unfolding sint_u64_s32[OF vb]
        apply (rule rb_push_vcg[OF ri x1 x2])
         subgoal premises Q for t
         proof -
           have i: "rb_I s0 p vp cs (Result (1, v + 1)) t" by (rule push[OF Q P(1) P(2)])
           have vt: "IS_VALID(MsSolver_C) t p" using Q by (auto simp: rb_inv_def dest: solver_rep_valid)
           show ?thesis
             apply simp
             apply runs_to_vcg
             using i vt meas by simp_all
         qed
        apply simp
        apply runs_to_vcg
        using exn by simp
    qed
    done
qed

lemma rb_loop_spec:
  assumes I0: "rb_inv s0 p vp cs s0 []"
      and ld: "length (dec cs) = nv cs" and hd: "∀v<nv cs. dec cs ! v ∈ {0, 1}" and ha: "∀v<nv cs. ass cs ! v ∈ {0, 1, 2}"
  shows "rb_loop p vp ∙ s0 ⦃λr u. (∃v. r = Result (1, v) ∧ rb_inv s0 p vp cs u (rb_vars cs (nv cs))) ∨
                                   (r = Exn 0 ∧ (∃L. rb_inv s0 p vp cs u L))⦄"
  unfolding rb_loop_def
proof (rule runs_to_whileLoop_exn'[where I="rb_I s0 p vp cs" and R="measure (λ((sc, v), u). nv cs - unat v)"])
  fix a u
  assume I: "rb_I s0 p vp cs (Result a) u"
    and C: "(λ(success, v) s. v < MsIntVec_C.size_C (assigns_C (heap_MsSolver_C s p))) a u"
  have C': "snd a < MsIntVec_C.size_C (assigns_C (heap_MsSolver_C u p))" using C by (cases a) simp
  show "rb_body p vp a ∙ u ⦃λr t. rb_I s0 p vp cs r t ∧
          (∀b. r = Result b ⟶ ((b, t), a, u) ∈ measure (λ((sc, v), u). nv cs - unat v))⦄"
    by (rule rb_body_spec[OF I C' ld hd ha])
next
  fix a u
  assume I: "rb_I s0 p vp cs (Result a) u"
    and C: "¬ (λ(success, v) s. v < MsIntVec_C.size_C (assigns_C (heap_MsSolver_C s p))) a u"
  obtain v where a: "a = (1, v)" and vn: "unat v ≤ nv cs" and ri: "rb_inv s0 p vp cs u (rb_vars cs (unat v))"
    using I by (auto simp: rb_I_def)
  have rep: "solver_rep u p cs" using ri by (simp add: rb_inv_def)
  have sz: "unat (MsIntVec_C.size_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''assigns_C''])))) = nv cs"
    using int.rep_len[OF solver_rep_ivec_rep[OF rep, of IAssigns, THEN conjunct1]] solver_rep_nv[OF rep] by simp
  have "unat v = nv cs" using C sz vn a by (simp add: word_less_nat_alt)
  then show "(∃v. Result a = Result (1, v) ∧ rb_inv s0 p vp cs u (rb_vars cs (nv cs))) ∨
             (Result a = Exn 0 ∧ (∃L. rb_inv s0 p vp cs u L))" using ri a by auto
next
  fix a u
  assume "rb_I s0 p vp cs (Exn a) u"
  then show "(∃v. Exn a = Result (1, v) ∧ rb_inv s0 p vp cs u (rb_vars cs (nv cs))) ∨
             (Exn a = Exn 0 ∧ (∃L. rb_inv s0 p vp cs u L))" by (auto simp: rb_I_def)
next
  show "wf (measure (λ((sc, v), u). nv cs - unat (v :: 64 word)))" by simp
  show "rb_I s0 p vp cs (Result (1, 0)) s0" using I0 by (simp add: rb_I_def rb_vars_def)
qed

lemma rb_collect_spec:
  assumes I0: "rb_inv s0 p vp cs s0 []"
      and ld: "length (dec cs) = nv cs" and hd: "∀v<nv cs. dec cs ! v ∈ {0, 1}" and ha: "∀v<nv cs. ass cs ! v ∈ {0, 1, 2}"
  shows "finally (do { (success, v) ← rb_loop p vp; return success }) ∙ s0
         ⦃λr u. (r = Result 1 ∧ rb_inv s0 p vp cs u (rb_vars cs (nv cs))) ∨
                (r = Result 0 ∧ (∃L. rb_inv s0 p vp cs u L))⦄"
  supply runs_to_weaken[OF rb_loop_spec[OF I0 ld hd ha], runs_to_vcg]
  apply (rule runs_to_finally)
  apply runs_to_vcg
  apply auto
  done

subsection ‹The call of ‹ms_heap_build››

lemma irange_sint_map: "irange L ⟹ map sint (map word_of_int L :: 32 word list) = L"
  by (induct L) (auto simp: irange_def sint_woi)

lemma rb_heap_step:
  assumes I: "rb_inv s0 p vp cs u L"
      and fr: "lframe (heap_fp u (shp p) ∪ B) u t" and sf: "sfresh u (heap_fp u (shp p)) B"
      and new: "heap_rep t (shp p) (HS, IX)" and nb: "heap_fp t (shp p) ⊆ heap_fp u (shp p) ∪ B"
      and sd: "sd_eq p u t" and hf: "hfields t (shp p) = hfields u (shp p)"
  shows "rb_inv s0 p vp (cs⦇hp := HS, hix := IX⦈) t L"
proof -
  have rep: "solver_rep u p cs" and ir: "irep u vp L" and ls: "lsep u p vp" and st: "astep s0 p vp {} u"
      and ty: "tyeq (ptr_span vp) s0 u"
    using I by (simp_all add: rb_inv_def)
  have fps: "heap_fp u (shp p) ⊆ sfp u p" using cfp_sfp[of u p CHp] by simp
  note R = solver_rep_upd_heap[OF rep fr _ sf _ new nb sd_eq_sded[OF sd] hf, where X="{}"]
  have rep': "solver_rep t p (cs⦇hp := HS, hix := IX⦈)" and sfp': "sfp t p ⊆ sfp u p ∪ B" using R by simp_all
  have sst: "sstep u p {} t"
    by (rule sstepI[OF fr _ sfresh_mono[OF sf fps subset_refl] sfp']) (use fps in blast)
  note A = sstep_astep[OF rep ir ls sst]
  have ir': "irep t vp L" and ls': "lsep t p vp" and st': "astep u p vp {} t" using A by simp_all
  have ns: "int.fp u vp ∩ stack_free (heap_typing u) = {}" and dj: "int.fp u vp ∩ sfp u p = {}"
    using ls by (simp_all add: lsep_def)
  have "ptr_span vp ∩ (heap_fp u (shp p) ∪ B) = {}"
  proof -
    have "ptr_span vp ⊆ int.fp u vp" by (simp add: int.fp_def)
    moreover have "x ∉ B" if "x ∈ int.fp u vp" for x
      using that sf ns dj fps irep_typed[OF ir that] by (auto simp: sfresh_def)
    ultimately show ?thesis using dj fps by blast
  qed
  then have "tyeq (ptr_span vp) u t" by (rule tyeq_lframe[OF fr])
  then show ?thesis using rep' ir' ls' astep_trans[OF st st'] tyeq_trans[OF ty] by (simp add: rb_inv_def)
qed


lemma rb_build_spec:
  assumes I: "rb_inv s0 p vp cs u L" and na: "nv cs ≤ length (act cs)" and ni: "length (hix cs) ≤ nv cs"
  shows "ms_heap_build' (shp p) vp ∙ u ⦃λr t.
     (r = Result 1 ∧ (∃H IX. rb_inv s0 p vp (cs⦇hp := H, hix := IX⦈) t L ∧ mset H = mset L ∧
                             length IX = length (hix cs) ∧ heap_keys_ok H IX)) ∨
     (r = Result 0 ∧ rb_inv s0 p vp cs t L)⦄"
proof -
  have rep: "solver_rep u p cs" and ir: "irep u vp L" and ls: "lsep u p vp"
    using I by (simp_all add: rb_inv_def)
  have hr: "heap_rep u (shp p) (hp cs, hix cs)" by (rule solver_rep_heap[OF rep])
  have rn: "int.rep u vp (map word_of_int L)" by (rule irep_rep[OF ir])
  have rg: "irange L" using ir by (simp add: irep_def)
  have fps: "heap_fp u (shp p) ⊆ sfp u p" using cfp_sfp[of u p CHp] by simp
  have dn: "int.fp u vp ∩ heap_fp u (shp p) = {}" using ls fps by (auto simp: lsep_def)
  have cmp: "heap_cmp_ok u (shp p) (nv cs)" by (rule solver_rep_heap_cmp_ok[OF rep na])
  have vsp: "IS_VALID(MsSolver_C) u p" by (rule solver_rep_valid[OF rep])
  have F: "heap_fp u (shp p) ∩ ptr_span p = ptr_span (shp p)"
    using OWN_cfp_span[OF solver_rep_OWN[OF rep], of CHp] by simp
  have dsp: "ptr_span p ∩ heap_fp u (shp p) ⊆ ptr_span (shp p)" using F by blast
  show ?thesis
  proof (rule runs_to_weaken[OF ms_heap_build'_sd[OF hr rn dn cmp ni vsp dsp]], elim conjE)
    fix r t
    assume sd: "sd_eq p u t"
      and P: "if fst (hfields u (shp p)) = NULL then r = Result 0 ∧ t = u
              else build_ok u (shp p) (map word_of_int L) (hp cs) (hix cs) (nv cs) r t"
    show "(r = Result 1 ∧ (∃H IX. rb_inv s0 p vp (cs⦇hp := H, hix := IX⦈) t L ∧ mset H = mset L ∧
                                  length IX = length (hix cs) ∧ heap_keys_ok H IX)) ∨
          (r = Result 0 ∧ rb_inv s0 p vp cs t L)"
    proof (cases "fst (hfields u (shp p)) = NULL")
      case True then show ?thesis using P I by simp
    next
      case False
      then have b: "build_ok u (shp p) (map word_of_int L) (hp cs) (hix cs) (nv cs) r t" using P by simp
      have hf: "hfields t (shp p) = hfields u (shp p)" using b by (simp add: build_ok_def)
      show ?thesis
      proof (cases "r = Result 1")
        case True
        then obtain HS' IX' B where h: "heap_rep t (shp p) (HS', IX')" "mset HS' = mset (map sint (map word_of_int L :: 32 word list))"
            "length IX' = length (hix cs)"
          and fr: "lframe (heap_fp u (shp p) ∪ B) u t" and sf: "sfresh u (heap_fp u (shp p)) B"
          and nb: "heap_fp t (shp p) ⊆ heap_fp u (shp p) ∪ B"
          using b unfolding build_ok_def by auto
        have "rb_inv s0 p vp (cs⦇hp := HS', hix := IX'⦈) t L" by (rule rb_heap_step[OF I fr sf h(1) nb sd hf])
        moreover have "heap_keys_ok HS' IX'" using h(1) by (simp add: heap_rep_pair)
        moreover have "mset HS' = mset L" using h(2) irange_sint_map[OF rg] by (simp only:)
        ultimately show ?thesis using True h(3) by blast
      next
        case False
        then obtain B where r0: "r = Result 0" and h: "heap_rep t (shp p) (hp cs, hix cs)"
            "heap_fp t (shp p) = heap_fp u (shp p)" and fr: "lframe B u t" and sf: "sfresh u {} B"
          using b unfolding build_ok_def by auto
        have "rb_inv s0 p vp (cs⦇hp := hp cs, hix := hix cs⦈) t L"
          by (rule rb_heap_step[OF I lframe_mono[OF fr] sfresh_mono[OF sf] h(1) _ sd hf]) (use h(2) in auto)
        then show ?thesis using r0 by simp
      qed
    qed
  qed
qed


subsection ‹The steps after the call›

lemma rb_sstep:
  assumes I: "rb_inv s0 p vp cs u L" and rep': "solver_rep t p cs'" and sst: "sstep u p {} t"
  shows "rb_inv s0 p vp cs' t L"
proof -
  have rep: "solver_rep u p cs" and ir: "irep u vp L" and ls: "lsep u p vp" and st: "astep s0 p vp {} u"
      and ty: "tyeq (ptr_span vp) s0 u"
    using I by (simp_all add: rb_inv_def)
  note A = sstep_astep[OF rep ir ls sst]
  obtain B where sf: "sfresh u (sfp u p) B" and fr: "lframe (sfp u p ∪ B ∪ {}) u t"
    using sst by (auto simp: sstep_def)
  have ns: "int.fp u vp ∩ stack_free (heap_typing u) = {}" and dj: "int.fp u vp ∩ sfp u p = {}"
    using ls by (simp_all add: lsep_def)
  have "ptr_span vp ∩ (sfp u p ∪ B ∪ {}) = {}"
  proof -
    have "ptr_span vp ⊆ int.fp u vp" by (simp add: int.fp_def)
    moreover have "x ∉ B" if "x ∈ int.fp u vp" for x
      using that sf ns dj irep_typed[OF ir that] by (auto simp: sfresh_def)
    ultimately show ?thesis using dj by blast
  qed
  then have "tyeq (ptr_span vp) u t" by (rule tyeq_lframe[OF fr])
  then show ?thesis using rep' A astep_trans[OF st] tyeq_trans[OF ty] by (simp add: rb_inv_def)
qed

lemma rb_fail_spec:
  assumes I: "rb_inv s0 p vp cs u L"
  shows "solver_fail' p ∙ u ⦃λr t. r = Result 0 ∧ rb_inv s0 p vp (cs⦇failed := True⦈) t L ∧ int.fp t vp = int.fp u vp⦄"
proof -
  have rep: "solver_rep u p cs" and ir: "irep u vp L" and ls: "lsep u p vp" using I by (simp_all add: rb_inv_def)
  show ?thesis
  proof (rule runs_to_weaken[OF solver_fail'_spec[OF rep]], elim conjE)
    fix r t assume r: "r = Result (0 :: 8 word)" and rep': "solver_rep t p (cs⦇failed := True⦈)"
      and sfp': "sfp t p = sfp u p" and fr: "lframe (ptr_span p) u t"
    have "sstep u p {} t"
      by (rule sstepI[OF fr _ _ _, where B="{}"]) (use sfp' span_sfp[of p u] in ‹auto simp: sfresh_def›)
    moreover have "int.fp t vp = int.fp u vp"
      using irep_frame[OF ir fr] ls span_sfp[of p u] by (auto simp: lsep_def)
    ultimately show "r = Result 0 ∧ rb_inv s0 p vp (cs⦇failed := True⦈) t L ∧ int.fp t vp = int.fp u vp"
      using r rb_sstep[OF I rep'] by simp
  qed
qed

lemma rb_clear_spec:
  assumes I: "rb_inv s0 p vp cs u L"
  shows "ms_vec_clear' vp 1 ∙ u ⦃λr t. rb_inv s0 p vp cs t [] ∧ int.blk t vp = {}⦄"
proof -
  have rep: "solver_rep u p cs" and ir: "irep u vp L" and ls: "lsep u p vp" and st: "astep s0 p vp {} u"
      and ty: "tyeq (ptr_span vp) s0 u"
    using I by (simp_all add: rb_inv_def)
  have rv: "int.rep u vp (map word_of_int L)" by (rule irep_rep[OF ir])
  have dj: "ptr_span vp ∩ int.blk u vp = {}" by (rule int.rep_disj[OF rv])
  show ?thesis
  proof (rule runs_to_weaken[OF ms_vec_clear'_spec_ty[OF rv dj]], elim conjE)
    fix r t assume ty': "tyeq (ptr_span vp) u t"
      and P: "if (1 :: 8 word) = 0 then int.rep t vp [] ∧ int.blk t vp = int.blk u vp ∧ lframe (ptr_span vp) u t
              else int.rep t vp [] ∧ int.blk t vp = {} ∧ lframe (int.fp u vp) u t ∧
                   (∀x ∈ int.blk u vp. ¬ fst (heap_typing t x)) ∧
                   (MsIntVec_C.data_C (heap_MsIntVec_C u vp) ≠ NULL ⟶
                      ghost'state_'' t (ptr_val (MsIntVec_C.data_C (heap_MsIntVec_C u vp))) = None)"
    have r0: "int.rep t vp []" and b0: "int.blk t vp = {}" and fr: "lframe (int.fp u vp) u t" using P by simp_all
    have ir': "irep t vp []" using r0 by (simp add: irep_def irange_def)
    have fp': "int.fp t vp ⊆ int.fp u vp ∪ {}" using b0 by (auto simp: int.fp_def)
    note L = lstep_solver[OF rep ls ir _ _ ir' fp' int_blk_not_stack[OF r0]]
    have "solver_rep t p cs ∧ sfp t p = sfp u p ∧ lsep t p vp ∧ astep u p vp {} t"
      by (rule L) (use fr ty' in ‹simp_all add: fresh_in_def tyeq_def›)
    then show "rb_inv s0 p vp cs t [] ∧ int.blk t vp = {}"
      using ir' b0 astep_trans[OF st] tyeq_trans[OF ty ty'] by (simp add: rb_inv_def)
  qed
qed

definition rb_tail :: "MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ 8 word ⇒ (unit, 8 word, lifted_globals) spec_monad" where
  "rb_tail p vp sc ≡ do {
     ret ← ms_vec_clear' vp 1;
     ret ← condition (λs. sc ≠ 0) (return 1) (do { ret'_Bool'1 ← solver_fail' p; return (uint ret'_Bool'1) });
     return (if ret ≠ 0 then 1 else 0)
   }"

lemma rb_tail1:
  assumes I: "rb_inv s0 p vp cs u L" and sc: "sc ≠ 0"
  shows "rb_tail p vp sc ∙ u ⦃λr t. r = Result 1 ∧ rb_inv s0 p vp cs t [] ∧ int.fp t vp = ptr_span vp⦄"
  unfolding rb_tail_def
  supply runs_to_weaken[OF rb_clear_spec[OF I], runs_to_vcg]
  apply runs_to_vcg
  using sc by (simp_all add: int.fp_def)

lemma rb_tail0:
  assumes I: "rb_inv s0 p vp cs u L"
  shows "rb_tail p vp 0 ∙ u ⦃λr t. r = Result 0 ∧ rb_inv s0 p vp (cs⦇failed := True⦈) t [] ∧ int.fp t vp = ptr_span vp⦄"
  unfolding rb_tail_def
  apply (rule runs_to_bind)
  apply (rule runs_to_weaken[OF rb_clear_spec[OF I]])
  subgoal premises c for r t
    apply (intro conjI allI impI)
     apply simp
     apply (rule runs_to_bind)
     apply (rule runs_to_weaken[OF rb_fail_spec[OF c[THEN conjunct1]]])
    using c by (auto simp: default_unit_def int.fp_def)
  done

lemmas rb_unf2 = rb_unf[folded rb_tail_def]

lemma rb_vars_set: "set (rb_vars cs n) = {int v | v. v < n ∧ dec cs ! v = 1 ∧ ass cs ! v = 2}"
  by (auto simp: rb_vars_def)

definition rb_post :: "lifted_globals ⇒ MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ cst ⇒
                       (unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "rb_post s0 p vp cs r t ≡ int.fp t vp = ptr_span vp ∧
     ((r = Result 1 ∧ (∃H IX. rb_inv s0 p vp (cs⦇hp := H, hix := IX⦈) t [] ∧ rebuild_ok cs H IX)) ∨
      (r = Result 0 ∧ rb_inv s0 p vp (cs⦇failed := True⦈) t []))"

lemma rb_after_ok:
  assumes I: "rb_inv s0 p vp cs u (rb_vars cs (nv cs))" and na: "nv cs ≤ length (act cs)" and ni: "length (hix cs) ≤ nv cs"
  shows "(condition (λs. (1 :: 8 word) ≠ 0) (ms_heap_build' (shp p) vp) (return 0) >>= rb_tail p vp) ∙ u ⦃rb_post s0 p vp cs⦄"
  apply (rule runs_to_bind)
  apply (rule runs_to_condition)
   prefer 2 apply simp
  apply (rule runs_to_weaken[OF rb_build_spec[OF I na ni]])
  apply (elim disjE conjE exE)
   subgoal premises P for r t H IX
   proof -
     have r: "r = Result 1" and I': "rb_inv s0 p vp (cs⦇hp := H, hix := IX⦈) t (rb_vars cs (nv cs))"
       and m: "mset H = mset (rb_vars cs (nv cs))" and l: "length IX = length (hix cs)" and k: "heap_keys_ok H IX"
       using P by auto
     have ro: "rebuild_ok cs H IX" using mset_eq_setD[OF m] l k by (simp add: rebuild_ok_def rb_vars_set)
     show ?thesis
       apply (simp add: r)
       apply (rule runs_to_weaken[OF rb_tail1[OF I']])
        apply simp
       using ro by (auto simp: rb_post_def)
   qed
  subgoal premises P for r t
  proof -
    have r: "r = Result 0" and I': "rb_inv s0 p vp cs t (rb_vars cs (nv cs))" using P by auto
    show ?thesis
      apply (simp add: r)
      apply (rule runs_to_weaken[OF rb_tail0[OF I']])
      by (auto simp: rb_post_def)
  qed
  done

lemma rb_after_fail:
  assumes I: "rb_inv s0 p vp cs u L"
  shows "(condition (λs. (0 :: 8 word) ≠ 0) (ms_heap_build' (shp p) vp) (return 0) >>= rb_tail p vp) ∙ u ⦃rb_post s0 p vp cs⦄"
  apply (rule runs_to_bind)
  apply (rule runs_to_condition)
   apply simp
  apply runs_to_vcg
  apply (rule runs_to_weaken[OF rb_tail0[OF I]])
  by (auto simp: rb_post_def)


lemma rb_rest_spec:
  assumes I0: "rb_inv s0 p vp cs s0 []" and na: "nv cs ≤ length (act cs)" and ni: "length (hix cs) ≤ nv cs"
      and ld: "length (dec cs) = nv cs" and hd: "∀v<nv cs. dec cs ! v ∈ {0, 1}" and ha: "∀v<nv cs. ass cs ! v ∈ {0, 1, 2}"
  shows "(do { success ← finally (do { (success, v) ← rb_loop p vp; return success });
               condition (λs. success ≠ 0) (ms_heap_build' (shp p) vp) (return 0) >>= rb_tail p vp }) ∙ s0
         ⦃rb_post s0 p vp cs⦄"
  apply (rule runs_to_bind)
  apply (rule runs_to_weaken[OF rb_collect_spec[OF I0 ld hd ha]])
  apply (elim disjE conjE exE)
   subgoal premises P for r t
     using P(1) rb_after_ok[OF P(2) na ni] by (simp add: default_unit_def)
  subgoal premises P for r t L
    using P(1) rb_after_fail[OF P(2)] by (simp add: default_unit_def)
  done

lemma rb_init_spec:
  assumes rep: "solver_rep s p cs" and al: "(vp, d) ∈ stack_allocs 1 S TYPE(MsIntVec_C) (heap_typing s)"
  shows "ms_vec_init' vp ∙ (heap_MsIntVec_C.stack_ptr_acquire 1 vs vp d s)
           ⦃λr s0. rb_inv s0 p vp cs s0 [] ∧ lframe (ptr_span vp) s s0 ∧ root_ptr_valid (heap_typing s0) vp ∧
                   sfp s0 p = sfp s p ∧ int.fp s0 vp = ptr_span vp⦄"
proof -
  let ?s1 = "heap_MsIntVec_C.stack_ptr_acquire 1 vs vp d s"
  note f = hb_stack_alloc_facts[OF al] and a = ivec_stack_acquire[OF al, of vs]
  have v1: "IS_VALID(MsIntVec_C) ?s1 vp" using core.root_ptr_valid_ptr_valid[OF f(3)] a by simp
  have dj: "ptr_span vp ∩ sfp s p = {}" using f(2) solver_rep_stack_disj[OF rep] by blast
  show ?thesis
  proof (rule runs_to_weaken[OF ms_vec_init'_spec_ty[OF v1]], elim conjE)
    fix r t assume ty: "heap_typing t = heap_typing ?s1" and r0: "int.rep t vp []" and b0: "int.blk t vp = {}"
      and fr: "lframe (ptr_span vp) ?s1 t"
    have L: "lframe (ptr_span vp) s t" using lframe_trans[OF a[THEN conjunct1] fr] by simp
    note R = solver_rep_frame[OF rep L dj]
    have fp: "int.fp t vp = ptr_span vp" using b0 by (simp add: int.fp_def)
    have rv: "root_ptr_valid (heap_typing t) vp" using f(3) ty a by simp
    have ns: "ptr_span vp ∩ stack_free (heap_typing t) = {}" by (rule root_valid_not_stack_free[OF rv]) simp
    have ls: "lsep t p vp" using fp ns R dj by (simp add: lsep_def)
    have ir: "irep t vp []" using r0 by (simp add: irep_def irange_def)
    show "rb_inv t p vp cs t [] ∧ lframe (ptr_span vp) s t ∧ root_ptr_valid (heap_typing t) vp ∧
          sfp t p = sfp s p ∧ int.fp t vp = ptr_span vp"
      using R ir ls L rv fp by (simp add: rb_inv_def)
  qed
qed

lemma rb_final:
  assumes sf0: "ptr_span vp ⊆ stack_free (heap_typing s)" and s0fr: "lframe (ptr_span vp) s s0"
      and sfp0: "sfp s0 p = sfp s p" and fp0: "int.fp s0 vp = ptr_span vp"
      and I: "rb_inv s0 p vp cs' u L" and rel: "lframe (ptr_span vp) u t"
  shows "solver_rep t p cs' ∧ sstep s p {} t"
proof -
  have rep: "solver_rep u p cs'" and ls: "lsep u p vp" and st: "astep s0 p vp {} u"
    using I by (simp_all add: rb_inv_def)
  obtain B where b: "sfresh s0 (afp s0 p vp) B" "lframe (afp s0 p vp ∪ B ∪ {}) s0 u" "afp u p vp ⊆ afp s0 p vp ∪ B"
    using st by (auto simp: astep_def)
  have a0: "afp s0 p vp = sfp s p ∪ ptr_span vp" using sfp0 fp0 by (simp add: afp_def)
  have dj: "ptr_span vp ∩ sfp u p = {}" using ls by (auto simp: lsep_def int.fp_def)
  note R = solver_rep_frame[OF rep rel dj]
  have Lall: "lframe (ptr_span vp ∪ (afp s0 p vp ∪ B ∪ {}) ∪ ptr_span vp) s t"
    by (rule lframe_trans[OF lframe_trans[OF s0fr b(2)] rel])
  have sfA: "sfresh s (sfp s p ∪ ptr_span vp) (ptr_span vp)" by (auto simp: sfresh_def)
  have sfB: "sfresh s0 (sfp s p ∪ ptr_span vp) B" using b(1) a0 by simp
  have "sfresh s (sfp s p ∪ ptr_span vp) (ptr_span vp ∪ B)" by (rule sfresh_back[OF s0fr sfB sfA])
  then have sf: "sfresh s (sfp s p) (ptr_span vp ∪ B)" using sf0 by (auto simp: sfresh_def)
  have "sstep s p {} t"
  proof (rule sstepI[OF Lall _ sf])
    show "ptr_span vp ∪ (afp s0 p vp ∪ B ∪ {}) ∪ ptr_span vp ⊆ sfp s p ∪ (ptr_span vp ∪ B) ∪ {}" using a0 by blast
    show "sfp t p ⊆ sfp s p ∪ (ptr_span vp ∪ B)" using R b(3) a0 by (auto simp: afp_def)
  qed
  then show ?thesis using R by simp
qed


definition rebuild_post :: "lifted_globals ⇒ MsSolver_C ptr ⇒ cst ⇒ (unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "rebuild_post s p cs r t ≡
     (failed cs ∧ r = Result 0 ∧ t = s) ∨
     (¬ failed cs ∧ sstep s p {} t ∧
       ((r = Result 1 ∧ (∃H IX. solver_rep t p (cs⦇hp := H, hix := IX⦈) ∧ rebuild_ok cs H IX)) ∨
        (r = Result 0 ∧ solver_rep t p (cs⦇failed := True⦈) ∧ Dead t p)))"

lemma rb_leaf:
  assumes al: "(vp, d) ∈ stack_allocs 1 S TYPE(MsIntVec_C) (heap_typing s)" and nf: "¬ failed cs"
      and s0fr: "lframe (ptr_span vp) s s0" and rv0: "root_ptr_valid (heap_typing s0) vp"
      and sfp0: "sfp s0 p = sfp s p" and fp0: "int.fp s0 vp = ptr_span vp"
      and P: "rb_post s0 p vp cs r u"
  shows "(∀i<1. root_ptr_valid (heap_typing u) (vp +⇩p int i)) ∧
         rebuild_post s p cs r (heap_MsIntVec_C.stack_ptr_release 1 vp u)"
proof -
  note f = hb_stack_alloc_facts[OF al]
  have stk: "stk s vp" using f(2,4) by (simp add: stk_def)
  obtain cs' where I: "rb_inv s0 p vp cs' u []" using P by (auto simp: rb_post_def)
  have ty: "tyeq (ptr_span vp) s0 u" using I by (simp add: rb_inv_def)
  have rv: "root_ptr_valid (heap_typing u) vp"
    by (rule hb_root_ptr_valid_cong[OF rv0]) (use ty in ‹simp add: tyeq_def›)
  have rel: "lframe (ptr_span vp) u (heap_MsIntVec_C.stack_ptr_release 1 vp u)"
    by (rule ivec_stack_release_local[OF stk rv])
  have fin: "⋀c L. rb_inv s0 p vp c u L ⟹ solver_rep (heap_MsIntVec_C.stack_ptr_release 1 vp u) p c ∧
                                         sstep s p {} (heap_MsIntVec_C.stack_ptr_release 1 vp u)"
    by (rule rb_final[OF f(2) s0fr sfp0 fp0 _ rel])
  let ?t = "heap_MsIntVec_C.stack_ptr_release 1 vp u"
  have "rebuild_post s p cs r ?t"
  proof (cases "r = Result 1")
    case True
    then obtain H IX where I1: "rb_inv s0 p vp (cs⦇hp := H, hix := IX⦈) u []" and ro: "rebuild_ok cs H IX"
      using P by (auto simp: rb_post_def)
    note F = fin[OF I1]
    show ?thesis unfolding rebuild_post_def using True nf F ro by blast
  next
    case False
    then have r0: "r = Result 0" and I0: "rb_inv s0 p vp (cs⦇failed := True⦈) u []"
      using P by (auto simp: rb_post_def)
    note F = fin[OF I0]
    have "Dead ?t p" by (rule DeadI[OF F[THEN conjunct1]]) simp
    then show ?thesis unfolding rebuild_post_def using r0 nf F by blast
  qed
  then show ?thesis using rv by simp
qed

theorem ms_solver_rebuild_order_heap'_spec:
  assumes rep: "solver_rep s p cs" and na: "nv cs ≤ length (act cs)" and ni: "length (hix cs) ≤ nv cs"
      and ld: "length (dec cs) = nv cs" and hd: "∀v<nv cs. dec cs ! v ∈ {0, 1}" and ha: "∀v<nv cs. ass cs ! v ∈ {0, 1, 2}"
  shows "ms_solver_rebuild_order_heap' p ∙ s ⦃rebuild_post s p cs⦄"
proof -
  have fl: "(failed_C (heap_MsSolver_C s p) ≠ 0) = failed cs"
    using solver_rep_scalars_heap[OF rep] by (simp add: scalars_fields_def)
  show ?thesis
    unfolding rb_unf2
    apply (rule hb_guard_bind)
     apply (rule solver_rep_valid[OF rep])
    apply (rule runs_to_condition)
     apply runs_to_vcg
     using fl apply (simp add: rebuild_post_def)
    apply (rule MsIntVec_C.runs_to_guard_with_fresh_stack_ptr)
    subgoal premises a for d vp vs
    proof -
      have nf: "¬ failed cs" using a(1) fl by simp
      show ?thesis
        apply (rule runs_to_bind)
        apply (rule runs_to_weaken[OF rb_init_spec[OF rep a(2), of vs]])
        apply (elim conjE)
        subgoal premises b for r s0
          apply (intro conjI allI impI)
           apply (rule runs_to_weaken[OF rb_rest_spec[OF b(1) na ni ld hd ha]])
           apply (rule rb_leaf[OF a(2) nf b(2) b(3) b(4) b(5)], assumption)
          using b(3) by (auto simp: default_unit_def)
        done
    qed
    done
qed


corollary ms_solver_rebuild_order_heap'_wf:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs"
  shows "ms_solver_rebuild_order_heap' p ∙ s ⦃λr t. sstep s p {} t ∧
           ((r = Result 1 ∧ (∃H IX. solver_rep t p (rebuild_eff cs H IX) ∧ rebuild_ok cs H IX ∧
                                    solver_wf (rebuild_eff cs H IX) ∧ α (rebuild_eff cs H IX) = α cs)) ∨
            (r = Result 0 ∧ Dead t p))⦄"
proof -
  have w0: "W0 cs" by (rule solver_wfD(1)[OF wf])
  have nf: "¬ failed cs" and na: "nv cs ≤ length (act cs)" and ni: "length (hix cs) ≤ nv cs"
    and ld: "length (dec cs) = nv cs" and hd: "∀v<nv cs. dec cs ! v ∈ {0, 1}" and ha: "∀v<nv cs. ass cs ! v ∈ {0, 1, 2}"
    using w0 by (simp_all add: W0_def)
  show ?thesis
  proof (rule runs_to_weaken[OF ms_solver_rebuild_order_heap'_spec[OF rep na ni ld hd ha]])
    fix r t assume P: "rebuild_post s p cs r t"
    show "sstep s p {} t ∧
           ((r = Result 1 ∧ (∃H IX. solver_rep t p (rebuild_eff cs H IX) ∧ rebuild_ok cs H IX ∧
                                    solver_wf (rebuild_eff cs H IX) ∧ α (rebuild_eff cs H IX) = α cs)) ∨
            (r = Result 0 ∧ Dead t p))"
      using P nf rebuild_wf[OF wf] unfolding rebuild_post_def rebuild_eff_def by blast
  qed
qed


section ‹‹reduction_sort››

subsection ‹The comparator›

lemma reduction_less'_spec:
  assumes rep: "solver_rep u p c" and aw: "arena_wf (ar c)" and x: "x ∈ arefs (ar c)" and y: "y ∈ arefs (ar c)"
  shows "reduction_less' p x y ∙ u ⦃λr t. t = u ∧ (∃b. r = Result b)⦄"
proof -
  note ag = ms_arena_get_const'_spec[OF solver_rep_arena[OF rep] aw]
  have cx: "IS_VALID(MsClause_C) u (cpt u (sar p) (ar c) x)"
    by (rule clause_rep_valid[OF arena_rep_cpt(1)[OF solver_rep_arena[OF rep] aw x]])
  have cy: "IS_VALID(MsClause_C) u (cpt u (sar p) (ar c) y)"
    by (rule clause_rep_valid[OF arena_rep_cpt(1)[OF solver_rep_arena[OF rep] aw y]])
  show ?thesis
    unfolding reduction_less'_def
    apply runs_to_vcg
     apply (simp_all add: ag x y cx cy solver_rep_valid[OF rep])
    apply runs_to_vcg
     apply (simp_all add: ag x y cx cy solver_rep_valid[OF rep])
    apply runs_to_vcg
    apply (simp_all add: ag x y cx cy solver_rep_valid[OF rep] ms_realf_lt'_spec)
    done
qed

lemma reduction_less'_vcg:
  "solver_rep u p c ⟹ arena_wf (ar c) ⟹ x ∈ arefs (ar c) ⟹ y ∈ arefs (ar c) ⟹ (⋀b. Q (Result b) u) ⟹
   reduction_less' p x y ∙ u ⦃Q⦄"
  by (rule runs_to_weaken[OF reduction_less'_spec]) auto


subsection ‹The learnt array›

abbreviation ldata :: "lifted_globals ⇒ MsSolver_C ptr ⇒ 32 word ptr" where
  "ldata u p ≡ MsCRefVec_C.data_C (heap_MsCRefVec_C u (cvp p CLearnts))"

definition rarr :: "lifted_globals ⇒ 32 word ptr ⇒ nat ⇒ 32 word list" where
  "rarr s a n = map (λk. heap_w32 s (a +⇩p int k)) [0..<n]"

lemma rarr_len [simp]: "length (rarr s a n) = n"
  by (simp add: rarr_def)

lemma rarr_nth: "k < n ⟹ rarr s a n ! k = heap_w32 s (a +⇩p int k)"
  by (simp add: rarr_def)

lemma rarr_write:
  assumes c: "n * 4 ≤ addr_card" and i: "i < n"
  shows "rarr (heap_w32_update (λh. h(a +⇩p int i := w)) s) a n = (rarr s a n)[i := w]"
proof (rule nth_equalityI)
  fix k assume "k < length (rarr (heap_w32_update (λh. h(a +⇩p int i := w)) s) a n)"
  then have k: "k < n" by simp
  have "a +⇩p int k = a +⇩p int i ⟹ k = i"
    using cell_val_inj[of k n i a] k i c by simp
  then show "rarr (heap_w32_update (λh. h(a +⇩p int i := w)) s) a n ! k = (rarr s a n)[i := w] ! k"
    using k i by (auto simp: rarr_nth nth_list_update)
qed simp

lemma solver_lrn_rarr:
  assumes rep: "solver_rep u p c"
  shows "rarr u (ldata u p) (length (lrn c)) = lrn c" "length (lrn c) * 4 ≤ addr_card"
proof -
  have cr: "cref.rep u (cvp p CLearnts) (lrn c)" using solver_rep_cvec[OF rep, of CLearnts] by simp
  show "rarr u (ldata u p) (length (lrn c)) = lrn c"
    by (rule nth_equalityI) (use cref.rep_cell_val[OF cr] in ‹simp_all add: rarr_nth›)
  show "length (lrn c) * 4 ≤ addr_card"
    using cr unfolding cref.rep_def by (auto intro: order_trans[rotated])
qed

text ‹The sort state: the solver represents ‹cs› with the learnt vector
  replaced by the current array, a permutation of ‹lrn cs›.›
definition rs_inv :: "MsSolver_C ptr ⇒ cst ⇒ lifted_globals ⇒ bool" where
  "rs_inv p cs u ≡ solver_rep u p (cs⦇lrn := rarr u (ldata u p) (length (lrn cs))⦈) ∧
                   mset (rarr u (ldata u p) (length (lrn cs))) = mset (lrn cs)"

lemma rs_inv_init: "solver_rep u p cs ⟹ rs_inv p cs u"
  using solver_lrn_rarr[of u p cs] by (simp add: rs_inv_def)

lemma rs_inv_set: "rs_inv p cs u ⟹ set (rarr u (ldata u p) (length (lrn cs))) = set (lrn cs)"
  unfolding rs_inv_def by (metis set_mset_mset)

lemma rs_inv_cell:
  assumes I: "rs_inv p cs u" and k: "k < length (lrn cs)"
  shows "IS_VALID(32 word) u (ldata u p +⇩p int k) ∧ heap_w32 u (ldata u p +⇩p int k) ∈ set (lrn cs)"
proof -
  have rep: "solver_rep u p (cs⦇lrn := rarr u (ldata u p) (length (lrn cs))⦈)" using I by (simp add: rs_inv_def)
  note R = mcvec_read[OF rep, of k CLearnts]
  have v: "heap_w32 u (ldata u p +⇩p int k) = rarr u (ldata u p) (length (lrn cs)) ! k" using k by (simp add: rarr_nth)
  have "rarr u (ldata u p) (length (lrn cs)) ! k ∈ set (lrn cs)"
    using k rs_inv_set[OF I] by (metis nth_mem rarr_len)
  then show ?thesis using R k v by simp
qed

lemma rs_inv_write1:
  assumes rep: "solver_rep u p (cs⦇lrn := X⦈)" and X: "length X = length (lrn cs)" and k: "k < length X"
  shows "solver_rep (heap_w32_update (λh. h(ldata u p +⇩p int k := y)) u) p (cs⦇lrn := X[k := y]⦈) ∧
         sstep u p {} (heap_w32_update (λh. h(ldata u p +⇩p int k := y)) u)"
  using solver_rep_cvec_set[OF rep, of "int k" CLearnts y] k by (simp add: comp_def)

lemma rs_inv_swap:
  assumes I: "rs_inv p cs u" and a: "a < length (lrn cs)" and b: "b < length (lrn cs)"
  defines "u1 ≡ heap_w32_update (λh. h(ldata u p +⇩p int a := heap_w32 u (ldata u p +⇩p int b))) u"
  defines "u2 ≡ heap_w32_update (λh. h(ldata u p +⇩p int b := heap_w32 u (ldata u p +⇩p int a))) u1"
  shows "rs_inv p cs u2 ∧ sstep u p {} u2"
proof -
  let ?N = "length (lrn cs)" and ?D = "ldata u p"
  let ?X = "rarr u ?D ?N"
  have rep: "solver_rep u p (cs⦇lrn := ?X⦈)" and ms: "mset ?X = mset (lrn cs)" using I by (simp_all add: rs_inv_def)
  have c: "?N * 4 ≤ addr_card" using solver_lrn_rarr(2)[OF rep] by simp
  have xa: "heap_w32 u (?D +⇩p int a) = ?X ! a" "heap_w32 u (?D +⇩p int b) = ?X ! b" using a b by (simp_all add: rarr_nth)
  note W1 = rs_inv_write1[OF rep _ , of a "?X ! b"]
  have r1: "solver_rep u1 p (cs⦇lrn := ?X[a := ?X ! b]⦈)" and s1: "sstep u p {} u1"
    using W1 a xa by (simp_all add: u1_def)
  have d1: "ldata u1 p = ?D" by (simp add: u1_def)
  have rep1: "solver_rep u1 p (cs⦇lrn := ?X[a := ?X ! b]⦈)" by (rule r1)
  note W2 = rs_inv_write1[OF rep1, of b "?X ! a"]
  have r2: "solver_rep u2 p (cs⦇lrn := ?X[a := ?X ! b, b := ?X ! a]⦈)" and s2: "sstep u1 p {} u2"
    using W2 b xa d1 by (simp_all add: u2_def)
  have arr2: "rarr u2 ?D ?N = ?X[a := ?X ! b, b := ?X ! a]"
    using rarr_write[OF c a, of ?D "?X ! b" u] rarr_write[OF c b, of ?D "?X ! a" u1] xa
    by (simp add: u1_def u2_def)
  have d2: "ldata u2 p = ?D" by (simp add: u2_def u1_def)
  have ms2: "mset (?X[a := ?X ! b, b := ?X ! a]) = mset (lrn cs)" using mset_swap[of b ?X a] a b ms by simp
  show ?thesis using r2 arr2 d2 ms2 sstep_trans[OF s1 s2] by (simp add: rs_inv_def)
qed


subsection ‹The scans›

definition rcells :: "lifted_globals ⇒ cst ⇒ 32 word ptr ⇒ nat ⇒ bool" where
  "rcells t c b M ≡ ∀k<M. IS_VALID(32 word) t (b +⇩p int k) ∧ heap_w32 t (b +⇩p int k) ∈ arefs (ar c)"

lemma rcells_read:
  "rcells t c b M ⟹ unat (k :: 64 word) < M ⟹
   IS_VALID(32 word) t (b +⇩p uint k) ∧ heap_w32 t (b +⇩p uint k) ∈ arefs (ar c)"
  unfolding rcells_def uint_nat by blast

lemma rcells_valid: "rcells t c b M ⟹ unat (k :: 64 word) < M ⟹ IS_VALID(32 word) t (b +⇩p uint k)"
  using rcells_read by blast

lemma rcells_aref: "rcells t c b M ⟹ unat (k :: 64 word) < M ⟹ heap_w32 t (b +⇩p uint k) ∈ arefs (ar c)"
  using rcells_read by blast

lemma iscan_rs:
  fixes i n :: "64 word" and ret :: int
  assumes rep: "solver_rep t p c" and aw: "arena_wf (ar c)" and pv: "pv ∈ arefs (ar c)"
    and cells: "rcells t c b (unat n)" and i: "unat i ≤ unat n" and r: "ret ≠ 0 ⟶ i < n"
  shows "(whileLoop (λ(i, ret) s. ret ≠ 0)
     (λ(i, ret). do {
         i ← return (i + 1);
         ret ← condition (λs. i < n)
                 (do {
                    guard (λs. IS_VALID(32 word) s (b +⇩p uint i));
                    x ← gets (λs. heap_w32 s (b +⇩p uint i));
                    ret'_Bool'1 ← reduction_less' p x pv;
                    return (if ret'_Bool'1 ≠ 0 then 1 else 0)
                  })
                 (return 0);
         return (i, ret)
       }) (i, ret) :: (unit, 64 word × int, lifted_globals) spec_monad) ∙ t
   ⦃λres t'. ∃i'. res = Result (i', 0) ∧ t' = t ∧ unat i' ≤ unat n⦄"
  apply (rule runs_to_whileLoop_res'[where
      I="λ(i', r') t'. t' = t ∧ unat i' ≤ unat n ∧ (r' ≠ 0 ⟶ i' < n)" and
      R="measure (λ((i', r'), t'). unat n - unat i')"])
     apply simp
    subgoal using i r by simp
   subgoal for ir t' by (cases ir) auto
  subgoal premises P for ir t'
  proof -
    obtain i' r' where ir: "ir = (i', r')" by (cases ir)
    have J: "t' = t" "unat i' ≤ unat n" "i' < n" using P ir by auto
    have il: "unat i' < unat n" using J(3) by (simp add: word_less_nat_alt)
    have i1: "unat (i' + 1) = Suc (unat i')" by (rule unat_suc_64[OF il order_refl])
    show ?thesis
      unfolding ir J(1)
      supply reduction_less'_vcg[OF rep aw _ pv, runs_to_vcg]
      apply simp
      apply runs_to_vcg
      using rcells_read[OF cells, of "i' + 1"] i1 il by (auto simp: word_less_nat_alt)
  qed
  done

lemma jscan_rs:
  fixes j n :: "64 word"
  assumes rep: "solver_rep t p c" and aw: "arena_wf (ar c)" and pv: "pv ∈ arefs (ar c)"
    and cells: "rcells t c b (unat n)" and j: "unat j < unat n"
  shows "(whileLoop (λ(j, ret) s. ret ≠ 0)
     (λ(j, ret). do {
         when (j = 0) (throw (Inl 0));
         liftE (do {
                  j ← return (j - 1);
                  guard (λs. IS_VALID(32 word) s (b +⇩p uint j));
                  y ← gets (λs. heap_w32 s (b +⇩p uint j));
                  ret'_Bool'1 ← reduction_less' p pv y;
                  return (j, ret'_Bool'1)
                })
       }) (j, ret) :: ((8 word + 64 word) option, 64 word × 8 word, lifted_globals) spec_monad) ∙ t
   ⦃λres t'. t' = t ∧ ((∃j'. res = Result (j', 0) ∧ unat j' ≤ unat j) ∨ res = Exn (Inl 0))⦄"
  apply (rule runs_to_whileLoop_exn[where
      I="λr t'. t' = t ∧ (∀j' r'. r = Result (j', r') ⟶ unat j' ≤ unat j) ∧ (∀e. r = Exn e ⟶ e = Inl 0)" and
      R="measure (λ((j', r'), t'). unat j')"])
      apply simp
     subgoal by simp
    subgoal for jr t' by (cases jr) auto
   subgoal by auto
  subgoal premises P for jr t'
  proof -
    obtain j' r' where jr: "jr = (j', r')" by (cases jr)
    have J: "t' = t" "unat j' ≤ unat j" using P jr by auto
    show ?thesis
    proof (cases "j' = 0")
      case True then show ?thesis unfolding jr J(1) by runs_to_vcg simp_all
    next
      case False
      have j1: "unat (j' - 1) = unat j' - 1" using False by (simp add: unat_minus_one)
      have j0: "0 < unat j'" using False by (simp add: unat_gt_0)
      have jl: "unat (j' - 1) < unat n" using j1 J(2) j by simp
      show ?thesis
        unfolding jr J(1)
        supply reduction_less'_vcg[OF rep aw pv, runs_to_vcg]
        apply (simp add: False)
        apply runs_to_vcg
        using False rcells_read[OF cells jl] j1 j0 J(2) by auto
    qed
  qed
  done


subsection ‹The selection sort›

lemma rp_add: "(a +⇩p int x) +⇩p uint w = (a :: 32 word ptr) +⇩p int (x + unat w)"
  unfolding uint_nat by (simp add: ptr_add_def algebra_simps)

lemma rs_w32_upd_self: "heap_w32_update (λb. b(x := b y)) t = heap_w32_update (λh. h(x := heap_w32 t y)) t"
  by simp

lemma rs_rcells:
  assumes I: "rs_inv p cs t" and sr: "set (lrn cs) ⊆ arefs (ar cs)" and b: "off + M ≤ length (lrn cs)"
  shows "rcells t (cs⦇lrn := X⦈) (ldata t p +⇩p int off) M"
  unfolding rcells_def
proof (intro allI impI)
  fix k assume k: "k < M"
  have "(ldata t p +⇩p int off) +⇩p int k = ldata t p +⇩p int (off + k)" by (simp add: ptr_add_def algebra_simps)
  then show "IS_VALID(32 word) t ((ldata t p +⇩p int off) +⇩p int k) ∧
             heap_w32 t ((ldata t p +⇩p int off) +⇩p int k) ∈ arefs (ar (cs⦇lrn := X⦈))"
    using rs_inv_cell[OF I, of "off + k"] k b sr by auto
qed

definition rs_G :: "MsSolver_C ptr ⇒ cst ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "rs_G p cs t0 t ≡ rs_inv p cs t ∧ sstep t0 p {} t ∧ ldata t p = ldata t0 p"

lemma rs_G_refl: "rs_inv p cs t ⟹ rs_G p cs t t"
  by (simp add: rs_G_def)

lemma rs_G_trans: "rs_G p cs t0 t ⟹ rs_G p cs t t' ⟹ rs_G p cs t0 t'"
  unfolding rs_G_def using sstep_trans by auto

lemma rs_G_rep:
  "rs_G p cs t0 t ⟹ solver_rep t p (cs⦇lrn := rarr t (ldata t p) (length (lrn cs))⦈)"
  unfolding rs_G_def rs_inv_def by blast

lemma rs_swap_code0:
  assumes G: "rs_G p cs t0 t" and b: "b = ldata t0 p +⇩p int off"
    and a1: "off + unat x < length (lrn cs)" and a2: "off + unat y < length (lrn cs)"
  shows "rs_G p cs t0 (heap_w32_update (λh. h(b +⇩p uint y := heap_w32 t (b +⇩p uint x)))
                        (heap_w32_update (λh. h(b +⇩p uint x := heap_w32 t (b +⇩p uint y))) t))"
proof -
  have I: "rs_inv p cs t" and d: "ldata t p = ldata t0 p" using G by (simp_all add: rs_G_def)
  have px: "b +⇩p uint x = ldata t p +⇩p int (off + unat x)" "b +⇩p uint y = ldata t p +⇩p int (off + unat y)"
    using b d by (simp_all add: rp_add)
  note S = rs_inv_swap[OF I a1 a2]
  have "rs_G p cs t (heap_w32_update (λh. h(b +⇩p uint y := heap_w32 t (b +⇩p uint x)))
                        (heap_w32_update (λh. h(b +⇩p uint x := heap_w32 t (b +⇩p uint y))) t))"
    using S unfolding px by (simp add: rs_G_def)
  then show ?thesis by (rule rs_G_trans[OF G])
qed

lemma rs_swap_code:
  assumes G: "rs_G p cs t0 t" and b: "b = ldata t0 p +⇩p int off"
    and a1: "off + unat x < length (lrn cs)" and a2: "off + unat y < length (lrn cs)"
  shows "rs_G p cs t0 (heap_w32_update ((λh. h(b +⇩p uint y := heap_w32 t (b +⇩p uint x))) ∘
                                        (λa. a(b +⇩p uint x := a (b +⇩p uint y)))) t)"
proof -
  have e: "heap_w32_update ((λh. h(b +⇩p uint y := heap_w32 t (b +⇩p uint x))) ∘
                            (λa. a(b +⇩p uint x := a (b +⇩p uint y)))) t =
           heap_w32_update (λh. h(b +⇩p uint y := heap_w32 t (b +⇩p uint x)))
             (heap_w32_update (λh. h(b +⇩p uint x := heap_w32 t (b +⇩p uint y))) t)"
    by simp
  show ?thesis unfolding e by (rule rs_swap_code0[OF G b a1 a2])
qed

lemma sel_inner:
  fixes i n :: "64 word"
  assumes rep: "solver_rep t p c" and aw: "arena_wf (ar c)" and cells: "rcells t c b (unat n)" and i: "i < n"
  shows "(whileLoop (λ(best, j) s. j < n)
     (λ(best, j). do {
         guard (λs. IS_VALID(32 word) s (b +⇩p uint j));
         guard (λs. IS_VALID(32 word) s (b +⇩p uint best));
         x ← gets (λs. heap_w32 s (b +⇩p uint j));
         y ← gets (λs. heap_w32 s (b +⇩p uint best));
         ret'_Bool'1 ← reduction_less' p x y;
         best ← return (if ret'_Bool'1 ≠ 0 then j else best);
         return (best, j + 1)
       }) (i, i + 1) :: (unit, 64 word × 64 word, lifted_globals) spec_monad) ∙ t
   ⦃λres t'. ∃best j. res = Result (best, j) ∧ t' = t ∧ unat best < unat n⦄"
proof -
  have il: "unat i < unat n" using i by (simp add: word_less_nat_alt)
  have i1: "unat (i + 1) = Suc (unat i)" by (rule unat_suc_64[OF il order_refl])
  show ?thesis
  apply (rule runs_to_whileLoop_res'[where
      I="λ(bst, j') t'. t' = t ∧ unat bst < unat n ∧ unat j' ≤ unat n" and
      R="measure (λ((bst, j'), t'). unat n - unat j')"])
     apply simp
    subgoal using il i1 by simp
   subgoal for bj t' by (cases bj) auto
  subgoal premises P for bj t'
  proof -
    obtain bst j' where bj: "bj = (bst, j')" by (cases bj)
    have J: "t' = t" "unat bst < unat n" "j' < n" using P bj by auto
    have jl: "unat j' < unat n" using J(3) by (simp add: word_less_nat_alt)
    have j1: "unat (j' + 1) = Suc (unat j')" by (rule unat_suc_64[OF jl order_refl])
    note cj = rcells_read[OF cells jl] and cb = rcells_read[OF cells J(2)]
    show ?thesis
      unfolding bj J(1)
      supply reduction_less'_vcg[OF rep aw, runs_to_vcg]
      apply simp
      apply runs_to_vcg
      using cj cb j1 jl J(2) by auto
  qed
  done
qed


lemma rs_G_bound: "rs_G p cs t0 t ⟹ length (lrn cs) * 4 ≤ addr_card"
  using solver_lrn_rarr(2)[OF rs_G_rep] by fastforce

lemma rs_G_cells:
  assumes G: "rs_G p cs t0 t" and sr: "set (lrn cs) ⊆ arefs (ar cs)" and b: "b = ldata t0 p +⇩p int off"
    and bnd: "off + M ≤ length (lrn cs)"
  shows "rcells t (cs⦇lrn := rarr t (ldata t p) (length (lrn cs))⦈) b M"
proof -
  have I: "rs_inv p cs t" and d: "ldata t p = ldata t0 p" using G by (simp_all add: rs_G_def)
  show ?thesis using rs_rcells[OF I sr bnd] b d by simp
qed

lemma sel_outer:
  fixes n :: "64 word"
  assumes G: "rs_G p cs t0 t" and aw: "arena_wf (ar cs)" and sr: "set (lrn cs) ⊆ arefs (ar cs)"
    and b: "b = ldata t0 p +⇩p int off" and bnd: "off + unat n ≤ length (lrn cs)"
  shows "(whileLoop (λi s. i + 1 < n)
     (λi. do {
         (best, j) ← whileLoop (λ(best, j) s. j < n)
            (λ(best, j). do {
                guard (λs. IS_VALID(32 word) s (b +⇩p uint j));
                guard (λs. IS_VALID(32 word) s (b +⇩p uint best));
                x ← gets (λs. heap_w32 s (b +⇩p uint j));
                y ← gets (λs. heap_w32 s (b +⇩p uint best));
                ret'_Bool'1 ← reduction_less' p x y;
                best ← return (if ret'_Bool'1 ≠ 0 then j else best);
                return (best, j + 1)
              }) (i, i + 1);
         guard (λs. IS_VALID(32 word) s (b +⇩p uint i));
         guard (λs. IS_VALID(32 word) s (b +⇩p uint best));
         tmp ← gets (λs. heap_w32 s (b +⇩p uint i));
         modify (heap_w32_update (λa. a(b +⇩p uint i := a (b +⇩p uint best))));
         modify (heap_w32_update (λh. h(b +⇩p uint best := tmp)));
         return (i + 1)
       }) 0 :: (unit, 64 word, lifted_globals) spec_monad) ∙ t
   ⦃λr t'. (∃v. r = Result v) ∧ rs_G p cs t0 t'⦄"
proof -
  have nb: "unat n ≤ 2^62" using bnd rs_G_bound[OF G] by (simp add: addr_card)
  show ?thesis
  apply (rule runs_to_whileLoop_res'[where I="λi t'. rs_G p cs t0 t' ∧ unat i ≤ unat n" and
      R="measure (λ(i, t'). unat n - unat i)"])
     apply simp
    subgoal using G by simp
   subgoal by simp
  subgoal premises P for i t'
  proof -
    have G': "rs_G p cs t0 t'" and il0: "unat i ≤ unat n" and c: "i + 1 < n" using P by simp_all
    have i1: "unat (i + 1) = Suc (unat i)" by (subst unat_add_lem[THEN iffD1]) (use il0 nb in simp_all)
    have il: "unat i < unat n" using c i1 by (simp add: word_less_nat_alt)
    have iw: "i < n" using il by (simp add: word_less_nat_alt)
    note rep = rs_G_rep[OF G'] and cells = rs_G_cells[OF G' sr b bnd]
    have aw': "arena_wf (ar (cs⦇lrn := rarr t' (ldata t' p) (length (lrn cs))⦈))" using aw by simp
    note SI = sel_inner[OF rep aw' cells iw]
    show ?thesis
      supply runs_to_weaken[OF SI, runs_to_vcg]
      apply runs_to_vcg
          apply (rule rcells_read[OF cells il, THEN conjunct1])
         apply (erule rcells_read[OF cells, THEN conjunct1])
        apply (rule rs_swap_code[OF G' b]) using il bnd apply simp_all
      using i1 il by simp_all
  qed
  done
qed


subsection ‹The recursive sort›

lemma rs_res_intro: "ff x ⟹ (∀va. Result x = Result va ⟶ ff va) ∧ (∀e. Result x = Exn e ⟶ gg e)"
  by simp

definition rs_OI :: "MsSolver_C ptr ⇒ cst ⇒ lifted_globals ⇒ nat ⇒
                     (8 word option, 64 word × 32 word ptr) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "rs_OI p cs t0 mm r v ≡
     (∀n b. r = Result (n, b) ⟶ (∃off'. b = ldata t0 p +⇩p int off' ∧ off' + unat n ≤ length (lrn cs)) ∧
                                 unat n ≤ mm ∧ rs_G p cs t0 v) ∧
     (∀e. r = Exn e ⟶ e = 0 ∧ rs_G p cs t0 v)"

lemma reduction_sort'_spec:
  assumes aw: "arena_wf (ar cs)" and sr: "set (lrn cs) ⊆ arefs (ar cs)"
  shows "rs_G p cs t0 u ⟹ off + unat m ≤ length (lrn cs) ⟹
         reduction_sort' p (ldata t0 p +⇩p int off) m ∙ u ⦃λr t. rs_G p cs t0 t ∧ (r = Result 0 ∨ r = Result 1)⦄"
proof (induction "unat m" arbitrary: off m u rule: less_induct)
  case less
  show ?case
    apply (subst reduction_sort'.simps)
    apply runs_to_vcg
    apply (rule runs_to_whileLoop_exn[where I="rs_OI p cs t0 (unat m)" and R="measure (λ((n, b), v). unat n)"])
        apply simp
       subgoal using less(2,3) by (auto simp: rs_OI_def)
      subgoal premises P for nb v
      proof -
        obtain n b where nb: "nb = (n, b)" by (cases nb)
        obtain off' where b: "b = ldata t0 p +⇩p int off'" and bnd: "off' + unat n ≤ length (lrn cs)"
          and G: "rs_G p cs t0 v" using P(2) nb by (auto simp: rs_OI_def)
        note SO = sel_outer[OF G aw sr b bnd]
        show ?thesis
          supply runs_to_weaken[OF SO, runs_to_vcg]
          apply (rule rs_res_intro)
          unfolding nb prod.case
          apply runs_to_vcg
          done
      qed
     subgoal for e v by (auto simp: rs_OI_def)
    subgoal premises P for nb v
    proof -
      obtain n b where nb: "nb = (n, b)" by (cases nb)
      obtain off' where b: "b = ldata t0 p +⇩p int off'" and bnd: "off' + unat n ≤ length (lrn cs)"
        and G: "rs_G p cs t0 v" and nm: "unat n ≤ unat m" using P(2) nb by (auto simp: rs_OI_def)
      have c: "15 < n" using P(1) nb by simp
      let ?M = "unat n" and ?c = "cs⦇lrn := rarr v (ldata v p) (length (lrn cs))⦈"
      note rep = rs_G_rep[OF G] and cells = rs_G_cells[OF G sr b bnd]
      have aw': "arena_wf (ar ?c)" using aw by simp
      have md: "unat (n div 2) < ?M" using c by (simp add: unat_div word_less_nat_alt)
      note pv = rcells_read[OF cells md]
      show ?thesis
        unfolding nb prod.case
        apply runs_to_vcg
        using pv apply simp
        apply (rule runs_to_whileLoop_exn[where
            I="λr t. rs_G p cs t0 t ∧ (∀i j. r = Result (i, j) ⟶ unat i ≤ unat j ∧ unat j ≤ unat n) ∧
                     (∀e. r = Exn e ⟶ e = Inl 0 ∨ (∃i. e = Inr i))" and
            R="measure (λ((i, j), t). unat j)"])
            apply simp
           subgoal using G by simp
          subgoal by simp
         subgoal premises Q for e t
         proof -
           have Gt: "rs_G p cs t0 t" and e: "e = Inl 0 ∨ (∃i. e = Inr i)" using Q by auto
           show ?thesis
           proof (cases "e = Inl 0")
             case True then show ?thesis using Gt by (simp add: rs_OI_def)
           next
             case False
             then obtain i where ei: "e = Inr i" using e by blast
             show ?thesis
             proof (cases "i = 0 ∨ n ≤ i")
               case True then show ?thesis unfolding ei using Gt by (simp add: rs_OI_def)
             next
               case False
               then have i0: "0 < unat i" "unat i < unat n" by (auto simp: unat_gt_0 word_less_nat_alt not_le)
               have ims: "unat (n - i) = unat n - unat i"
                 by (subst unat_sub) (use i0 in ‹simp_all add: word_le_nat_alt›)
               have ex: "∃oo. ldata t0 p +⇩p (int off' + uint i) = ldata t0 p +⇩p int oo ∧
                              oo + unat n - unat i ≤ length (lrn cs)"
                 by (intro exI[of _ "off' + unat i"]) (use i0 bnd in simp)
               have bi: "b +⇩p uint i = ldata t0 p +⇩p int (off' + unat i)" using b by (simp add: rp_add)
               have IH1: "reduction_sort' p b i ∙ t ⦃λr t'. rs_G p cs t0 t' ∧ (r = Result 0 ∨ r = Result 1)⦄"
                 unfolding b by (rule less(1)) (use i0 nm Gt bnd in simp_all)
               have IH2: "reduction_sort' p (b +⇩p uint i) (n - i) ∙ t ⦃λr t'. rs_G p cs t0 t' ∧ (r = Result 0 ∨ r = Result 1)⦄"
                 unfolding bi by (rule less(1)) (use i0 nm Gt bnd ims in simp_all)
               show ?thesis
                 unfolding ei
                 supply runs_to_weaken[OF IH1, runs_to_vcg] runs_to_weaken[OF IH2, runs_to_vcg]
                 apply (simp add: False)
                 apply runs_to_vcg
                 using i0 ims nm bnd b bi ex by (auto simp: rs_OI_def word_less_nat_alt)
             qed
           qed
         qed
        subgoal premises Q for ij t
        proof -
          obtain i j where ij: "ij = (i, j)" by (cases ij)
          have Gt: "rs_G p cs t0 t" and ij0: "unat i ≤ unat j" "unat j ≤ unat n" using Q ij by auto
          let ?ct = "cs⦇lrn := rarr t (ldata t p) (length (lrn cs))⦈"
          note rept = rs_G_rep[OF Gt] and cellst = rs_G_cells[OF Gt sr b bnd]
          have awt: "arena_wf (ar ?ct)" using aw by simp
          have pvt: "heap_w32 v (b +⇩p uint (n div 2)) ∈ arefs (ar ?ct)" using pv by simp
          have asuc: "⋀a j'. ¬ unat (j' :: 64 word) ≤ unat (a :: 64 word) ⟹ unat (a + 1) = Suc (unat a)"
            by (metis order_refl not_le unat_suc_64)
          have jm: "j ≠ 0 ⟹ unat (j - 1) < unat n ∧ unat j - Suc 0 < unat n ∧ 0 < unat j"
            using ij0 unat_gt_0[of j] by (auto simp: unat_minus_one)
          show ?thesis
            unfolding ij prod.case
            supply reduction_less'_vcg[OF rept awt, runs_to_vcg]
                   runs_to_weaken[OF iscan_rs[OF rept awt pvt cellst], runs_to_vcg]
                   runs_to_weaken[OF jscan_rs[OF rept awt pvt cellst], runs_to_vcg]
            apply runs_to_vcg
            using rcells_valid[OF cellst] rcells_aref[OF cellst] pvt Gt ij0
            apply (simp_all add: word_less_nat_alt word_le_nat_alt unat_minus_one)
            apply (all ‹(rule rs_swap_code[OF Gt b])?›)
            using bnd ij0 asuc jm by (simp_all add: unat_minus_one unat_gt_0)
        qed
        done
    qed
    done
qed


corollary reduction_sort'_solver:
  assumes rep: "solver_rep s p cs" and aw: "arena_wf (ar cs)" and sr: "set (lrn cs) ⊆ arefs (ar cs)"
      and n: "unat n ≤ length (lrn cs)"
  shows "reduction_sort' p (ldata s p) n ∙ s ⦃λr t. (r = Result 0 ∨ r = Result 1) ∧ sstep s p {} t ∧
           ldata t p = ldata s p ∧ (∃P. solver_rep t p (cs⦇lrn := P⦈) ∧ mset P = mset (lrn cs))⦄"
proof -
  have G0: "rs_G p cs s s" by (rule rs_G_refl[OF rs_inv_init[OF rep]])
  have "reduction_sort' p (ldata s p +⇩p int 0) n ∙ s ⦃λr t. rs_G p cs s t ∧ (r = Result 0 ∨ r = Result 1)⦄"
    by (rule reduction_sort'_spec[OF aw sr G0]) (use n in simp)
  then have "reduction_sort' p (ldata s p) n ∙ s ⦃λr t. rs_G p cs s t ∧ (r = Result 0 ∨ r = Result 1)⦄" by simp
  then show ?thesis
    by (rule runs_to_weaken) (auto simp: rs_G_def rs_inv_def)
qed


section ‹The prefix of ‹ms_solver_reduce_db››

text ‹The removal loop (lines 102-111), the size update and the final
  ‹check_garbage› call form the opaque continuation ‹rd_rm›.›
definition rd_rm :: "MsSolver_C ptr ⇒ 32 word ptr ⇒ 64 word ⇒ MsReal_C ⇒
                     (8 word option, 8 word, lifted_globals) spec_monad" where
  "rd_rm solver refs n extra_limit ≡ do {
     (i, kept) ← whileLoop (λ(i, kept) s. i < n)
        (λ(i, kept). do {
           guard (λs. IS_VALID(32 word) s (refs +⇩p uint i));
           reference ← gets (λs. heap_w32 s (refs +⇩p uint i));
           clause ← gets_the (ms_arena_get_const' (sar solver) reference);
           kept ← heap_w8.guard_with_fresh_stack_ptr 1 (λta. {[0]})
             (λlocked⇩p. do {
                guard (λs. IS_VALID(MsClause_C) s clause);
                ret ← gets (λs. 2 < MsIntVec_C.size_C (literals_C (heap_MsClause_C s clause)));
                ret ← liftE (condition (λs. ret)
                   (do { reference ← gets (λs. heap_w32 s (refs +⇩p uint i));
                         ret'_Bool'1 ← ms_solver_locked' solver reference locked⇩p;
                         return (if ret'_Bool'1 = 0 then 1 else 0 :: int) })
                   (return 0));
                unless (ret = 0) (throw 0);
                unlocked ← gets (λs. heap_w8 s locked⇩p = 0);
                ret ← gets (λs. 2 < MsIntVec_C.size_C (literals_C (heap_MsClause_C s clause)));
                ret ← return (ret ∧ unlocked);
                ret ← liftE (condition (λs. ret)
                   (condition (λs. i < n div 2) (return 1)
                      (do { x ← gets (λs. MsClause_C'extra_C'struct.activity_C (extra_C (heap_MsClause_C s clause)));
                            ret'struct_MsReal_C'1 ← ms_real_from_realf' x;
                            ret'_Bool'1 ← ms_real_lt' ret'struct_MsReal_C'1 extra_limit;
                            return (if ret'_Bool'1 ≠ 0 then 1 else 0 :: int) }))
                   (return 0));
                condition (λs. ret ≠ 0)
                  (do { reference ← gets (λs. heap_w32 s (refs +⇩p uint i));
                        ret'_Bool'1 ← liftE (ms_solver_remove_clause' solver reference);
                        when (ret'_Bool'1 = 0) (throw 0);
                        return kept })
                  (liftE (do { guard (λs. IS_VALID(32 word) s (refs +⇩p uint kept));
                               modify (heap_w32_update (λa. a(refs +⇩p uint kept := a (refs +⇩p uint i))));
                               return (kept + 1) }))
             });
           return (i + 1, kept) }) (0, 0);
     guard (λs. IS_VALID(MsSolver_C) s solver);
     modify (λs. heap_MsSolver_C_map solver
                   (λ_. learnts_C_update (MsCRefVec_C.size_C_update (λa. kept)) (heap_MsSolver_C s solver)) s);
     fraction ← gets (λs. garbage_frac_C (heap_MsSolver_C s solver));
     liftE (ms_solver_check_garbage' solver fraction) >>= throw
   }"

definition rd_vloop :: "MsSolver_C ptr ⇒ 32 word ptr ⇒ 64 word ⇒ (8 word option, 64 word, lifted_globals) spec_monad" where
  "rd_vloop solver refs n ≡ whileLoop (λi s. i < n)
     (λi. do {
         guard (λs. IS_VALID(32 word) s (refs +⇩p uint i));
         reference ← gets (λs. heap_w32 s (refs +⇩p uint i));
         clause ← gets_the (ms_arena_get_const' (sar solver) reference);
         ret ← liftE (do {
             guard (λs. clause ≠ NULL ⟶ IS_VALID(MsClause_C) s clause);
             gets (λs. if clause = NULL ∨ learnt_C (heap_MsClause_C s clause) = 0 then 1 else 0 :: int)
           });
         ret ← liftE (condition (λs. ret ≠ 0) (return ret)
             (do { guard (λs. IS_VALID(MsClause_C) s clause);
                   gets (λs. if has_extra_C (heap_MsClause_C s clause) = 0 then 1 else 0) }));
         ret ← liftE (condition (λs. ret ≠ 0) (return ret)
             (do { guard (λs. IS_VALID(MsClause_C) s clause);
                   gets (λs. if MsIntVec_C.size_C (literals_C (heap_MsClause_C s clause)) < 2 then 1 else 0) }));
         unless (ret = 0) (liftE (solver_fail' solver) >>= throw);
         return (i + 1)
       }) 0"

lemmas rd_unf = ms_solver_reduce_db'_def[folded rd_rm_def rd_vloop_def]


subsection ‹The validation loop›

definition rd_good :: "cst ⇒ 32 word ⇒ bool" where
  "rd_good cs r ≡ r ∈ arefs (ar cs) ∧ c_learnt (cl cs r) ∧ c_xtra (cl cs r) ∧ 2 ≤ length (clits cs r)"

lemma rd_fail:
  assumes rep: "solver_rep s p cs"
  shows "(liftE (solver_fail' p) >>= throw) ∙ s ⦃λr t'. r = Exn 0 ∧ solver_rep t' p (cs⦇failed := True⦈) ∧
                 Dead t' p ∧ sstep s p {} t'⦄"
proof -
  have "solver_fail' p ∙ s ⦃λr t'. r = Result 0 ∧ solver_rep t' p (cs⦇failed := True⦈) ∧ Dead t' p ∧ sstep s p {} t'⦄"
  proof (rule runs_to_weaken[OF solver_fail'_spec[OF rep]], elim conjE)
    fix r t' assume "r = Result (0 :: 8 word)" "solver_rep t' p (cs⦇failed := True⦈)" "sfp t' p = sfp s p"
      "Dead t' p" "lframe (ptr_span p) s t'"
    moreover have "sstep s p {} t'"
      by (rule sstepI[OF ‹lframe (ptr_span p) s t'›, where B="{}"])
         (use ‹sfp t' p = sfp s p› span_sfp[of p s] in ‹auto simp: sfresh_def›)
    ultimately show "r = Result 0 ∧ solver_rep t' p (cs⦇failed := True⦈) ∧ Dead t' p ∧ sstep s p {} t'" by simp
  qed
  note F = this
  show ?thesis
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF F])
    by auto
qed

lemma rd_vloop_spec:
  assumes rep: "solver_rep s p cs" and aw: "arena_wf (ar cs)" and n: "unat n = length (lrn cs)"
  shows "rd_vloop p (ldata s p) n ∙ s ⦃λr t. (∃i. r = Result i ∧ t = s ∧ (∀x∈set (lrn cs). rd_good cs x)) ∨
            (r = Exn 0 ∧ solver_rep t p (cs⦇failed := True⦈) ∧ Dead t p ∧ sstep s p {} t)⦄"
  unfolding rd_vloop_def
  apply (rule runs_to_whileLoop_exn[where
    I="λr t. (∀i. r = Result i ⟶ t = s ∧ unat i ≤ length (lrn cs) ∧ (∀k<unat i. rd_good cs (lrn cs ! k))) ∧
             (∀e. r = Exn e ⟶ e = 0 ∧ solver_rep t p (cs⦇failed := True⦈) ∧ Dead t p ∧ sstep s p {} t)" and
    R="measure (λ(i, t). length (lrn cs) - unat i)"])
      apply simp
     apply simp
    subgoal for i t
    proof -
      assume I: "(∀i'. Result i = Result i' ⟶ t = s ∧ unat i' ≤ length (lrn cs) ∧ (∀k<unat i'. rd_good cs (lrn cs ! k))) ∧
                 (∀e. Result i = Exn e ⟶ e = 0 ∧ solver_rep t p (cs⦇failed := True⦈) ∧ Dead t p ∧ sstep s p {} t)"
        and C: "¬ i < n"
      have "unat i = length (lrn cs)" using I C n by (auto simp: word_less_nat_alt)
      then have "∀x∈set (lrn cs). rd_good cs x" using I by (auto simp: in_set_conv_nth)
      then show ?thesis using I by simp
    qed
   subgoal by simp
  subgoal premises P for i t
  proof -
    have ts: "t = s" and lo: "∀k<unat i. rd_good cs (lrn cs ! k)" using P by auto
    have il: "unat i < length (lrn cs)" using P n by (simp add: word_less_nat_alt)
    have i1: "unat (i + 1) = Suc (unat i)" by (rule unat_suc_64[OF _ order_refl, of i n]) (use P in ‹simp add: word_less_nat_alt›)
    let ?r = "lrn cs ! unat i"
    have RC: "IS_VALID(32 word) s (ldata s p +⇩p uint i)" "heap_w32 s (ldata s p +⇩p uint i) = ?r"
      using mcvec_read[OF rep, of "unat i" CLearnts] il unfolding uint_nat by simp_all
    note ag = ms_arena_get_const'_spec[OF solver_rep_arena[OF rep] aw]
    have lo': "∀k<Suc (unat i). rd_good cs (lrn cs ! k)" if "rd_good cs ?r" using lo that by (auto simp: less_Suc_eq)
    show ?thesis
    proof (cases "?r ∈ arefs (ar cs)")
      case False
      have g: "¬ rd_good cs ?r" using False by (simp add: rd_good_def)
      show ?thesis
        unfolding ts
        supply runs_to_weaken[OF rd_fail[OF rep], runs_to_vcg]
        apply runs_to_vcg
        apply (simp_all add: RC[unfolded cvname.simps] ag False)
        apply runs_to_vcg
        done
    next
      case True
      note cr = arena_rep_cpt(1)[OF solver_rep_arena[OF rep] aw True]
      let ?c = "cpt s (sar p) (ar cs) ?r"
      have cv: "IS_VALID(MsClause_C) s ?c" by (rule clause_rep_valid[OF cr])
      have cn: "?c ≠ NULL" by (rule solver_cpt_nn[OF rep aw True])
      have fl: "(learnt_C (heap_MsClause_C s ?c) = 0) = (¬ c_learnt (cl cs ?r))"
        "(has_extra_C (heap_MsClause_C s ?c) = 0) = (¬ c_xtra (cl cs ?r))"
        using cr by (auto simp: clause_rep_def clause_fields_def cl_def)
      have sz: "(MsIntVec_C.size_C (literals_C (heap_MsClause_C s ?c)) < 2) = (length (clits cs ?r) < 2)"
        using clause_size_read[OF cr] by (simp add: word_less_nat_alt clits_def cl_def)
      have gk: "c_learnt (cl cs ?r) ⟹ c_xtra (cl cs ?r) ⟹ ¬ length (clits cs ?r) < 2 ⟹
                ∀k<Suc (unat i). rd_good cs (lrn cs ! k)"
        using lo' True by (simp add: rd_good_def)
      show ?thesis
        unfolding ts
        supply runs_to_weaken[OF rd_fail[OF rep], runs_to_vcg]
        apply runs_to_vcg
        apply (simp_all add: RC[unfolded cvname.simps] ag True cv cn fl sz)
        apply runs_to_vcg
        apply (simp_all add: cv fl sz i1 il)
          using il apply linarith
         apply (rule gk[rule_format]; assumption)
        using il by linarith
    qed
  qed
  done


subsection ‹The prefix up to the removal loop›

text ‹VCG-style: the empty-database branch (a direct ‹check_garbage› call)
  and the continuation ‹rd_rm› after a successful sort are hypotheses.
  The sort leaves a permutation ‹P› of ‹lrn cs› (Maintain_Steps:
  ‹reduce_eff cs P thr›); validation and sort failures end in ‹Dead›.›
theorem ms_solver_reduce_db'_prefix:
  assumes rep: "solver_rep s p cs" and aw: "arena_wf (ar cs)"
    and Qf: "failed cs ⟹ Q (Result 0) s"
    and Tg: "¬ failed cs ⟹ lrn cs = [] ⟹ ms_solver_check_garbage' p (garbage_frac_C (heap_MsSolver_C s p)) ∙ s ⦃Q⦄"
    and Qd: "⋀t P. Dead t p ⟹ solver_rep t p (cs⦇lrn := P, failed := True⦈) ⟹ mset P = mset (lrn cs) ⟹
                   sstep s p {} t ⟹ Q (Result 0) t"
    and Tr: "⋀n el t P. ¬ failed cs ⟹ unat n = length (lrn cs) ⟹ lrn cs ≠ [] ⟹ (∀x∈set (lrn cs). rd_good cs x) ⟹
             solver_rep t p (cs⦇lrn := P⦈) ⟹ mset P = mset (lrn cs) ⟹ sstep s p {} t ⟹ ldata t p = ldata s p ⟹
             rd_rm p (ldata s p) n el ∙ t ⦃λr u. (∀v. r = Result v ⟶ Q (Result v) u) ∧ (∀v. r = Exn v ⟶ Q (Result v) u)⦄"
  shows "ms_solver_reduce_db' p ∙ s ⦃Q⦄"
proof -
  have vp: "IS_VALID(MsSolver_C) s p" by (rule solver_rep_valid[OF rep])
  have fl: "(failed_C (heap_MsSolver_C s p) ≠ 0) = failed cs"
    using solver_rep_scalars_heap[OF rep] by (simp add: scalars_fields_def)
  have sz: "unat (MsCRefVec_C.size_C (heap_MsCRefVec_C s (cvp p CLearnts))) = length (lrn cs)"
    using cref.rep_len[OF solver_rep_cvec[OF rep, of CLearnts]] by simp
  let ?n = "MsCRefVec_C.size_C (heap_MsCRefVec_C s (cvp p CLearnts))"
  have n0: "(?n = 0) = (lrn cs = [])" using sz by (metis length_0_conv unat_eq_zero)
  have body: "¬ failed cs ⟹ lrn cs ≠ [] ⟹
     finally (do { i ← rd_vloop p (ldata s p) ?n;
                   ret'_Bool'1 ← liftE (reduction_sort' p (ldata s p) ?n);
                   when (ret'_Bool'1 = 0) (liftE (solver_fail' p) >>= throw);
                   rd_rm p (ldata s p) ?n el }) ∙ s ⦃Q⦄" for el
  proof -
    assume nf: "¬ failed cs" and ne: "lrn cs ≠ []"
    show ?thesis
      apply (rule runs_to_finally)
      apply (rule runs_to_bind)
      apply (rule runs_to_weaken[OF rd_vloop_spec[OF rep aw sz]])
      apply (elim disjE conjE exE)
       subgoal premises V for r t i
       proof -
         have t: "t = s" and g: "∀x∈set (lrn cs). rd_good cs x" and r: "r = Result i" using V by auto
         have sr: "set (lrn cs) ⊆ arefs (ar cs)" using g by (auto simp: rd_good_def)
         note RS = reduction_sort'_solver[OF rep aw sr, of ?n, simplified sz, simplified]
         show ?thesis
           unfolding r t
           supply runs_to_weaken[OF RS, runs_to_vcg]
           apply simp
           apply runs_to_vcg
            subgoal premises W for t P
              apply (rule runs_to_weaken[OF solver_fail'_spec[OF W(3)]])
              apply (elim conjE)
              subgoal premises X for r t'
              proof -
                have "sstep t p {} t'"
                  by (rule sstepI[OF X(5), where B="{}"]) (use X(3) span_sfp[of p t] in ‹auto simp: sfresh_def›)
                then have st: "sstep s p {} t'" by (rule sstep_trans[OF W(1)])
                have q: "Q (Result 0) t'" by (rule Qd[OF X(4) _ W(4) st]) (use X(2) in simp)
                show ?thesis
                  unfolding X(1)
                  apply simp
                  apply runs_to_vcg
                  using q by simp
              qed
              done
           subgoal premises W for t P
             by (rule Tr[unfolded cvname.simps, OF nf _ ne g W(3) W(4) W(1) W(2)]) (use sz in simp)
           done
       qed
      subgoal premises V for r t
        using V Qd[of t "lrn cs"] by (auto simp: default_unit_def)
      done
  qed
  show ?thesis
    unfolding rd_unf
    apply (rule hb_guard_bind)
     apply (rule vp)
    apply (rule runs_to_condition)
     apply runs_to_vcg
     using fl Qf apply simp
    apply runs_to_vcg
     subgoal using fl n0 Tg by simp
    subgoal for v el
      using body[of el] fl n0 apply (simp add: runs_to_finally_iff runs_to_bind_iff Exn_def default_option_def)
      apply (erule runs_to_weaken)
      apply (elim conjE)
      apply (intro conjI)
       apply assumption
      apply (intro allI impI)
      apply (erule allE, erule impE, assumption)
      by simp
    done
qed

end
