(* WP5: the C-level composition of ms_simp_eliminate_var' (c/minisat_simp.c)
   from the step specifications of Simp_Elim..Simp_Elim4 and the abstract
   bridge Simp_Elim_Bridge, giving Simp_Eliminate's elim_hyp under the
   parametric hypotheses ocp_hyp, rmf_hyp (Simp_Elim0), bsubw_hyp (Simp_BsubW)
   and bsubf_hyp (the frame of backward subsumption, below). *)
theory Simp_Elim5
  imports Simp_Elim_Bridge
begin

section ‹The frame of the elimination body›

text ‹Inside the three stack cells ‹positive› (‹pp›), ‹negative› (‹nn›) and
  ‹consistent› (‹cv›), relative to the state ‹u› right after their acquisition:
  ‹elb› holds at ‹u›, ‹efr› relates ‹u› to a later state.›
abbreviation elX :: "MsCRefVec_C ptr ⇒ MsCRefVec_C ptr ⇒ 8 word ptr ⇒ addr set" where
  "elX pp nn cv ≡ ptr_span pp ∪ ptr_span nn ∪ ptr_span cv"

definition elb :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ MsCRefVec_C ptr ⇒ MsCRefVec_C ptr ⇒ 8 word ptr ⇒ bool" where
  "elb q u pp nn cv ⟷ (∀x∈elX pp nn cv. x ∉ sr.ssfp u q ∧ fst (heap_typing u x) ∧ x ∉ stack_free (heap_typing u))"

definition efr :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ MsCRefVec_C ptr ⇒ MsCRefVec_C ptr ⇒ 8 word ptr ⇒
    lifted_globals ⇒ bool" where
  "efr q u pp nn cv t ⟷ ev_gen q u pp nn (elX pp nn cv) t ∧ tyeq (elX pp nn cv) u t ∧
     cref.fp t pp ∩ cref.fp t nn = {}"

lemma efr_otyk:
  assumes f: "efr q u pp nn cv t"
  shows "otyk q u t"
  unfolding otyk_def
proof (intro allI impI)
  fix a assume a: "a ∉ sr.ssfp u q ∧ fst (heap_typing u a) ∧ a ∉ stack_free (heap_typing u)"
  obtain B where B: "sfresh u (sr.ssfp u q) B" "lframe (sr.ssfp u q ∪ B ∪ elX pp nn cv) u t"
      "sr.ssfp t q ⊆ sr.ssfp u q ∪ B"
    using f by (auto simp: efr_def ev_gen_def)
  have aB: "a ∉ B" using B(1) a by (auto simp: sfresh_def)
  have "heap_typing t a = heap_typing u a"
  proof (cases "a ∈ elX pp nn cv")
    case True then show ?thesis using f by (simp add: efr_def tyeq_def)
  next
    case False then show ?thesis using lframe_typing_out[OF B(2)] a aB by blast
  qed
  then show "heap_typing t a = heap_typing u a ∧ a ∉ sr.ssfp t q" using B(3) a aB by blast
qed

lemma otyk_keep:
  assumes o: "otyk q u t" and a: "a ∉ sr.ssfp u q" "fst (heap_typing u a)" "a ∉ stack_free (heap_typing u)"
  shows "a ∉ sr.ssfp t q ∧ fst (heap_typing t a) ∧ a ∉ stack_free (heap_typing t) ∧ heap_typing t a = heap_typing u a"
proof -
  have "heap_typing t a = heap_typing u a ∧ a ∉ sr.ssfp t q" using o a by (simp add: otyk_def)
  then show ?thesis using a ec_nsf_keep[of a u t] by simp
qed

lemma efr_xl:
  assumes b: "elb q u pp nn cv" and f: "efr q u pp nn cv t"
  shows "∀x∈elX pp nn cv. x ∉ sr.ssfp t q ∧ fst (heap_typing t x) ∧ x ∉ stack_free (heap_typing t)"
  using b otyk_keep[OF efr_otyk[OF f]] unfolding elb_def by blast

lemma efr_blk:
  assumes b: "elb q u pp nn cv" and f: "efr q u pp nn cv t"
  shows "∃B. sfresh u (sr.ssfp u q) B ∧ cref.blk t pp ∪ cref.blk t nn ⊆ B ∧ elX pp nn cv ∩ B = {}"
proof -
  obtain B where B: "sfresh u (sr.ssfp u q) B" "cref.blk t pp ∪ cref.blk t nn ⊆ B"
    using f by (auto simp: efr_def ev_gen_def)
  have "elX pp nn cv ∩ B = {}" using b B(1) by (fastforce simp: elb_def sfresh_def)
  then show ?thesis using B by blast
qed

text ‹G-FR: the value frame ‹ofr› of the body, and the vector blocks lie in
  the cells or in fresh blocks.›
lemma efr_ofr: "efr q u pp nn cv t ⟹ ofr q (elX pp nn cv) u t"
  unfolding efr_def using ev_gen_nstep nstep_ofr by blast

lemma efr_fc:
  assumes b: "elb q u pp nn cv" and f: "efr q u pp nn cv t"
  shows "∀x∈cref.fp t pp ∪ cref.fp t nn. x ∈ sr.ssfp u q ∨ x ∈ elX pp nn cv ∨
           ¬ fst (heap_typing u x) ∨ x ∈ stack_free (heap_typing u)"
proof -
  obtain B where B: "sfresh u (sr.ssfp u q) B" "cref.blk t pp ∪ cref.blk t nn ⊆ B"
    using efr_blk[OF b f] by blast
  show ?thesis using B by (auto simp: cref.fp_def sfresh_def)
qed

lemma efr_step:
  assumes b: "elb q u pp nn cv" and f: "efr q u pp nn cv t"
    and st: "nstep q (ptr_span cv) t t'" and tc: "∀y∈ptr_span cv. heap_typing t' y = heap_typing t y"
    and cp: "cref.rep t pp P" and cn: "cref.rep t nn N"
    and dp: "cref.fp t pp ∩ (sr.ssfp t q ∪ ptr_span cv) = {}" and dn: "cref.fp t nn ∩ (sr.ssfp t q ∪ ptr_span cv) = {}"
  shows "efr q u pp nn cv t' ∧ cref.rep t' pp P ∧ cref.rep t' nn N ∧ cref.fp t' pp = cref.fp t pp ∧
         cref.fp t' nn = cref.fp t nn ∧ cref.fp t' pp ∩ sr.ssfp t' q = {} ∧ cref.fp t' nn ∩ sr.ssfp t' q = {}"
proof -
  note KP = cref_fr.keep_nstep[OF cp st dp] and KN = cref_fr.keep_nstep[OF cn st dn]
  note xl = efr_xl[OF b f]
  have bl: "cref.blk t' pp ∪ cref.blk t' nn ⊆ cref.blk t pp ∪ cref.blk t nn"
    using KP KN cref.rep_disj[OF KP[THEN conjunct1]] cref.rep_disj[OF KN[THEN conjunct1]]
    by (auto simp: cref.fp_def)
  have g: "ev_gen q u pp nn (elX pp nn cv) t'"
    by (rule ev_gen_step[OF _ st _ xl bl]) (use f in ‹auto simp: efr_def›)
  obtain B2 where b2: "sfresh t (sr.ssfp t q) B2" "lframe (sr.ssfp t q ∪ B2 ∪ ptr_span cv) t t'"
    using st by (auto simp: nstep_def)
  have ty: "tyeq (elX pp nn cv) t t'"
    unfolding tyeq_def
  proof
    fix x assume x: "x ∈ elX pp nn cv"
    show "heap_typing t' x = heap_typing t x"
    proof (cases "x ∈ ptr_span cv")
      case True then show ?thesis using tc by blast
    next
      case False
      have xs: "x ∉ sr.ssfp t q" "x ∉ B2" using xl x b2(1) by (auto simp: sfresh_def)
      show ?thesis using lframe_typing_out[OF b2(2)] False xs by blast
    qed
  qed
  have "tyeq (elX pp nn cv) u t'" using ty f by (simp add: efr_def tyeq_def)
  moreover have "cref.fp t' pp ∩ cref.fp t' nn = {}" using KP KN f by (simp add: efr_def)
  ultimately show ?thesis using g KP KN unfolding efr_def by blast
qed

lemma efr_simp_step:
  assumes b: "elb q u pp nn cv" and f: "efr q u pp nn cv t" and st: "simp_step q t t'"
    and cp: "cref.rep t pp P" and cn: "cref.rep t nn N"
    and dp: "cref.fp t pp ∩ sr.ssfp t q = {}" and dn: "cref.fp t nn ∩ sr.ssfp t q = {}"
    and dc: "cref.fp t pp ∩ ptr_span cv = {}" "cref.fp t nn ∩ ptr_span cv = {}"
  shows "efr q u pp nn cv t' ∧ cref.rep t' pp P ∧ cref.rep t' nn N ∧ cref.fp t' pp = cref.fp t pp ∧
         cref.fp t' nn = cref.fp t nn ∧ cref.fp t' pp ∩ sr.ssfp t' q = {} ∧ cref.fp t' nn ∩ sr.ssfp t' q = {} ∧
         heap_w8 t' cv = heap_w8 t cv"
proof -
  note xl = efr_xl[OF b f]
  obtain B where B: "sfresh t (sr.ssfp t q) B" "lframe (sr.ssfp t q ∪ B) t t'"
    using st by (auto simp: simp_step_def)
  have cB: "ptr_span cv ∩ (sr.ssfp t q ∪ B) = {}" using xl B(1) by (fastforce simp: sfresh_def)
  have tc: "∀y∈ptr_span cv. heap_typing t' y = heap_typing t y" using lframe_typing_out[OF B(2)] cB by blast
  have "efr q u pp nn cv t' ∧ cref.rep t' pp P ∧ cref.rep t' nn N ∧ cref.fp t' pp = cref.fp t pp ∧
         cref.fp t' nn = cref.fp t nn ∧ cref.fp t' pp ∩ sr.ssfp t' q = {} ∧ cref.fp t' nn ∩ sr.ssfp t' q = {}"
    by (rule efr_step[OF b f nstep_simp[OF st] tc cp cn]) (use dp dn dc in blast)+
  moreover have "heap_w8 t' cv = heap_w8 t cv" by (rule ev_lframe_w8[OF B(2) cB])
  ultimately show ?thesis by blast
qed

text ‹A local step on the vectors themselves (the final clears).›
lemma efr_lframe:
  assumes b: "elb q u pp nn cv" and f: "efr q u pp nn cv t" and fr: "lframe A t t'"
    and A: "A ⊆ elX pp nn cv ∪ cref.blk t pp ∪ cref.blk t nn" and e: "sr.ssfp t' q = sr.ssfp t q"
    and ty: "tyeq (elX pp nn cv) t t'" and bl: "cref.blk t' pp ∪ cref.blk t' nn ⊆ cref.blk t pp ∪ cref.blk t nn"
    and fd: "cref.fp t' pp ∩ cref.fp t' nn = {}"
  shows "efr q u pp nn cv t'"
proof -
  obtain B where B: "sfresh u (sr.ssfp u q) B" "lframe (sr.ssfp u q ∪ B ∪ elX pp nn cv) u t"
      "sr.ssfp t q ⊆ sr.ssfp u q ∪ B" "cref.blk t pp ∪ cref.blk t nn ⊆ B"
    using f by (auto simp: efr_def ev_gen_def)
  have l: "lframe (sr.ssfp u q ∪ B ∪ elX pp nn cv) u t'"
    by (rule lframe_mono[OF lframe_trans[OF B(2) fr]]) (use A B(4) in blast)
  have "ev_gen q u pp nn (elX pp nn cv) t'" unfolding ev_gen_def using B l e bl by blast
  moreover have "tyeq (elX pp nn cv) u t'" using f ty by (simp add: efr_def tyeq_def)
  ultimately show ?thesis using fd by (simp add: efr_def)
qed

section ‹The failure path›

text ‹Fail data relative to ‹u›: outside typing kept, outside cells not in
  the base footprint nor in the vector blocks, the two vectors releasable, a
  base representation (live or dead).›
definition efd :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ MsCRefVec_C ptr ⇒ MsCRefVec_C ptr ⇒ lifted_globals ⇒ bool" where
  "efd q u pp nn t ⟷ (∀a. a ∉ sr.ssfp u q ∧ fst (heap_typing u a) ∧ a ∉ stack_free (heap_typing u) ⟶
       heap_typing t a = heap_typing u a ∧ a ∉ sfp t (bp q) ∧ a ∉ cref.blk t pp ∪ cref.blk t nn) ∧
     (∃P. cref.rep t pp P) ∧ (∃N. cref.rep t nn N) ∧ cref.fp t pp ∩ cref.fp t nn = {} ∧
     (cref.fp t pp ∪ cref.fp t nn) ∩ sfp t (bp q) = {} ∧ (∃cs. solver_rep t (bp q) cs)"

lemma efd_sym: "efd q u pp nn t = efd q u nn pp t"
  unfolding efd_def by blast

lemma efr_efd:
  assumes b: "elb q u pp nn cv" and f: "efr q u pp nn cv t"
    and cp: "cref.rep t pp P" and cn: "cref.rep t nn N"
    and dp: "cref.fp t pp ∩ sr.ssfp t q = {}" and dn: "cref.fp t nn ∩ sr.ssfp t q = {}"
    and rs: "solver_rep t (bp q) cs"
  shows "efd q u pp nn t"
proof -
  obtain B where B: "sfresh u (sr.ssfp u q) B" "cref.blk t pp ∪ cref.blk t nn ⊆ B"
    using efr_blk[OF b f] by blast
  note o = efr_otyk[OF f]
  have D: "heap_typing t a = heap_typing u a ∧ a ∉ sfp t (bp q) ∧ a ∉ cref.blk t pp ∪ cref.blk t nn"
    if a: "a ∉ sr.ssfp u q" "fst (heap_typing u a)" "a ∉ stack_free (heap_typing u)" for a
  proof -
    have "heap_typing t a = heap_typing u a ∧ a ∉ sr.ssfp t q" using o a by (simp add: otyk_def)
    moreover have "a ∉ B" using B(1) a by (auto simp: sfresh_def)
    ultimately show ?thesis using B(2) sr.sfp_ssfp[of t q] by blast
  qed
  show ?thesis unfolding efd_def
    using D cp cn f dp dn rs sr.sfp_ssfp[of t q] by (auto simp: efr_def)
qed

lemma efd_clear:
  fixes ini :: lifted_globals
  assumes E: "efd q u pp nn t" and k: "sskeep q ini t"
  shows "ms_cref_vec_clear' pp 1 ∙ t ⦃λ_ t'. efd q u pp nn t' ∧ sskeep q ini t' ∧ lframe (cref.fp t pp) t t' ∧
           cref.fp t' nn = cref.fp t nn⦄"
proof -
  obtain P where cp: "cref.rep t pp P" using E by (auto simp: efd_def)
  obtain N where cn: "cref.rep t nn N" using E by (auto simp: efd_def)
  obtain cs where rs: "solver_rep t (bp q) cs" using E by (auto simp: efd_def)
  have fd: "cref.fp t pp ∩ cref.fp t nn = {}" and fs: "(cref.fp t pp ∪ cref.fp t nn) ∩ sfp t (bp q) = {}"
    using E by (simp_all add: efd_def)
  note F = runs_to_partial_runs_to_fuse[OF runs_to_partial_conj[OF ms_cref_vec_clear'_sk[OF k]
             ms_cref_vec_clear'_ty[OF cp, of "- cref.blk t pp"]] ms_cref_vec_clear'_spec[OF cp, of 1]]
  show ?thesis
    apply (rule runs_to_weaken[OF F])
    subgoal by blast
    subgoal premises PR for r t'
  proof -
    have kt: "sskeep q ini t'" and te: "tyeq (- cref.blk t pp) t t'" and c': "cref.rep t' pp []"
      and b': "cref.blk t' pp = {}" and fr: "lframe (cref.fp t pp) t t'" using PR by auto
    have N': "cref.rep t' nn N ∧ cref.fp t' nn = cref.fp t nn" by (rule cref_fr.frame[OF cn fr]) (use fd in blast)
    have R': "solver_rep t' (bp q) cs ∧ sfp t' (bp q) = sfp t (bp q)" by (rule solver_rep_frame[OF rs fr]) (use fs in blast)
    have bn: "cref.blk t' nn ⊆ cref.blk t nn"
      using N' cref.rep_disj[OF N'[THEN conjunct1]] by (auto simp: cref.fp_def)
    have fp': "cref.fp t' pp ⊆ cref.fp t pp" using b' by (auto simp: cref.fp_def)
    have D: "heap_typing t' a = heap_typing u a ∧ a ∉ sfp t' (bp q) ∧ a ∉ cref.blk t' pp ∪ cref.blk t' nn"
      if a: "a ∉ sr.ssfp u q ∧ fst (heap_typing u a) ∧ a ∉ stack_free (heap_typing u)" for a
    proof -
      have o: "heap_typing t a = heap_typing u a ∧ a ∉ sfp t (bp q) ∧ a ∉ cref.blk t pp ∪ cref.blk t nn"
        using E a by (simp add: efd_def)
      show ?thesis using o te R' b' bn by (auto simp: tyeq_def)
    qed
    have f1: "cref.fp t' pp ∩ cref.fp t' nn = {}" using fd fp' N' by blast
    have f2: "(cref.fp t' pp ∪ cref.fp t' nn) ∩ sfp t' (bp q) = {}" using fs fp' N' R' by blast
    have "efd q u pp nn t'"
      unfolding efd_def using D c' N' f1 f2 R' by blast
    then show ?thesis using kt fr N' by blast
  qed
  done
qed

lemma efd_fail:
  fixes ini :: lifted_globals
  assumes E: "efd q u pp nn t" and k: "sskeep q ini t"
  shows "solver_fail' (bp q) ∙ t ⦃λr t'. r = Result 0 ∧ otykD q u t' ∧ Dead t' (bp q) ∧ sskeep q ini t' ∧
           lframe (ptr_span (bp q)) t t'⦄"
proof -
  obtain cs where rs: "solver_rep t (bp q) cs" using E by (auto simp: efd_def)
  note F = runs_to_partial_runs_to_fuse[OF solver_fail'_sk[OF k] solver_fail'_spec[OF rs]]
  show ?thesis
    apply (rule runs_to_weaken[OF F])
    subgoal premises PR for r t'
  proof -
    have kt: "sskeep q ini t'" and r0: "r = Result 0" and sf: "sfp t' (bp q) = sfp t (bp q)"
      and d: "Dead t' (bp q)" and fr: "lframe (ptr_span (bp q)) t t'" using PR by auto
    have "otykD q u t'"
      unfolding otykD_def
    proof (intro allI impI)
      fix a assume a: "a ∉ sr.ssfp u q ∧ fst (heap_typing u a) ∧ a ∉ stack_free (heap_typing u)"
      have o: "heap_typing t a = heap_typing u a ∧ a ∉ sfp t (bp q)" using E a by (simp add: efd_def)
      then have "a ∉ ptr_span (bp q)" using span_sfp[of "bp q" t] by blast
      then show "heap_typing t' a = heap_typing u a ∧ a ∉ sfp t' (bp q)"
        using o sf lframe_typing_out[OF fr] by simp
    qed
    then show ?thesis using kt r0 d fr by blast
  qed
  done
qed


section ‹The body of the elimination, folded›

text ‹The inner ‹try› block (counting loop to backward subsumption).›
definition el_rest where
  "el_rest q bs var list pp nn cv ≡ do {
  whileLoop (λ(cnt, i) s. i < MsCRefVec_C.size_C (heap_MsCRefVec_C s pp))
  (λ(cnt, i). do {
  guard (λs. IS_VALID(MsCRefVec_C) s nn);
(cnt, j) ← whileLoop (λ(cnt, j) s. j < MsCRefVec_C.size_C (heap_MsCRefVec_C s nn))
  (ev_mbody TYPE(int) TYPE(int) q list pp nn var i) (cnt, 0);
return (cnt, i + 1)
}) (0, 0);
liftE (do {
  guard (λs. IS_VALID(MsSimpSolver_C) s q);
guard (λs. IS_VALID(32 word) s (cell (MsIntVec_C.data_C (eliminated_C (heap_MsSimpSolver_C s q))) var))
});
modify (λs. heap_w32_update (λa. a(cell (MsIntVec_C.data_C (eliminated_C (heap_MsSimpSolver_C s q))) var := 1)) s);
ret'_Bool'1 ← liftE (ms_solver_set_decision_var' bs var 0);
ret ← liftE (do {
  guard (λs. ret'_Bool'1 ≠ 0 ⟶ IS_VALID(MsSimpSolver_C) s q);
gets (λs. if ret'_Bool'1 = 0 ∨ sint (eliminated_vars_C (heap_MsSimpSolver_C s q)) = INT_MAX then 1 else 0)
});
unless (ret = 0) (throw (Inl (Inr ())));
liftE (do {
  guard (λs. IS_VALID(MsSimpSolver_C) s q);
guard (λs. 0 ≤ 2147483649 + sint (eliminated_vars_C (heap_MsSimpSolver_C s q)));
guard (λs. sint (eliminated_vars_C (heap_MsSimpSolver_C s q)) < INT_MAX)
});
modify (λs. heap_MsSimpSolver_C_map q (λ_. eliminated_vars_C_update (λa. a + 1) (heap_MsSimpSolver_C s q)) s);
liftE (do {
  guard (λs. IS_VALID(MsCRefVec_C) s nn);
guard (λs. IS_VALID(MsCRefVec_C) s pp)
});
records ← gets (λs. if MsCRefVec_C.size_C (heap_MsCRefVec_C s nn) < MsCRefVec_C.size_C (heap_MsCRefVec_C s pp) then nn else pp);
guard (λs. IS_VALID(MsCRefVec_C) s records);
i ← whileLoop (λi s. i < MsCRefVec_C.size_C (heap_MsCRefVec_C s records))
  (ev_rbody q var records) 0;
liftE (do {
  guard (λs. IS_VALID(MsCRefVec_C) s nn);
guard (λs. IS_VALID(MsCRefVec_C) s pp);
guard (λs. - INT_MAX - 1 ≤ 2 * var + (if MsCRefVec_C.size_C (heap_MsCRefVec_C s nn) < MsCRefVec_C.size_C (heap_MsCRefVec_C s pp) then 0 else 1));
guard (λs. 2 * var + (if MsCRefVec_C.size_C (heap_MsCRefVec_C s nn) < MsCRefVec_C.size_C (heap_MsCRefVec_C s pp) then 0 else 1) ≤ INT_MAX);
guard (λs. - 1073741824 ≤ var);
guard (λs. 2 * var ≤ INT_MAX)
});
x ← gets (λs. 2 * var + (if MsCRefVec_C.size_C (heap_MsCRefVec_C s nn) < MsCRefVec_C.size_C (heap_MsCRefVec_C s pp) then 0 else 1));
ret'struct_MsLit_C'1 ← return (ms_lit_from_int' x);
ret'_Bool'1 ← liftE (simp_record_literal' q ret'struct_MsLit_C'1);
when (ret'_Bool'1 = 0) (throw (Inl (Inr ())));
guard (λs. IS_VALID(MsCRefVec_C) s list);
i ← whileLoop (λi s. i < MsCRefVec_C.size_C (heap_MsCRefVec_C s list))
  (ev_dbody q list) 0;
guard (λs. IS_VALID(MsCRefVec_C) s pp);
i ← whileLoop (λi s. i < MsCRefVec_C.size_C (heap_MsCRefVec_C s pp))
  (λi. do {
  guard (λs. IS_VALID(MsCRefVec_C) s nn);
j ← whileLoop (λj s. j < MsCRefVec_C.size_C (heap_MsCRefVec_C s nn))
  (ev_abody q bs pp nn var cv i) 0;
liftE (do {
  guard (λs. IS_VALID(MsCRefVec_C) s pp);
return (i + 1)
})
}) 0;
ret ← liftE (ms_cref_vec_clear' list 1);
guard (λs. IS_VALID(MsSolver_C) s bs);
watches ← gets (λs. MsWatchListVec_C.data_C (watches_C (heap_MsSolver_C s bs)));
i ← liftE (whileLoop (λi s. i < 2 * SCAST(32 signed → 64) (word_of_int var) + 2)
  (ev_wbody watches) (2 * SCAST(32 signed → 64) (word_of_int var)));
guard (λs. IS_VALID(8 word) s cv);
ret'_Bool'1 ← liftE (ms_simp_backward_subsumption' q cv);
when (ret'_Bool'1 = 0) (throw (Inl (Inr ())))
  }"

lemmas el_fold = ev_fold[folded el_rest_def]

section ‹Hypotheses and outcomes›

text ‹The frame of backward subsumption in every outcome (‹bsubw_hyp› gives
  only the outside typing; the caller's stack vectors ‹positive›/‹negative›
  must survive it, also on failure, to be released).›
definition bsubf_hyp :: "MsSimpSolver_C ptr ⇒ 64 word ⇒ formula ⇒ bool" where
  "bsubf_hyp q H F ⟷ (∀s ss (inz::lifted_globals) outp.
     sr.simp_rep s q ss ⟶ sskeep q inz s ⟶ elim_fn_distinct ⟶ einv H F ss ⟶ ok (sb ss) ⟶
     root_ptr_valid (heap_typing s) outp ⟶ ptr_span outp ∩ sr.ssfp s q = {} ⟶
     ms_simp_backward_subsumption' q outp ∙ s ?⦃λ_ t. nstep q (ptr_span outp) s t⦄)"

text ‹The abstract outcome of ‹elim_hyp› for the value ‹c› of the reported cell.›
definition elo :: "64 word ⇒ formula ⇒ nat ⇒ sst ⇒ sst ⇒ 8 word ⇒ bool" where
  "elo H F v ss ss' c ⟷ ekeep ss ss' ∧
     ((c = 0 ∧ ebase H F (ss'⦇sb := (sb ss')⦇ok := False⦈⦈) ∧ ¬ satisfiable F) ∨
      (c ≠ 0 ∧ einv H F ss' ∧ ok (sb ss') ∧
       ((selim ss' = selim ss ∧ estay ss ss' ∧ s_eheap ss' = s_eheap ss) ∨ selim ss' = insert v (selim ss))))"

text ‹Outcomes of the inner block ‹el_rest›.›
definition erp :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ MsCRefVec_C ptr ⇒ MsCRefVec_C ptr ⇒ 8 word ptr ⇒
    64 word ⇒ formula ⇒ nat ⇒ sst ⇒ ((('w + unit) + unit) option, unit) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "erp q u pp nn cv H F v ss r t ⟷ efr q u pp nn cv t ∧ sdisj q t ∧
     (∃P N. cref.rep t pp P ∧ cref.rep t nn N ∧ cref.fp t pp ∩ sr.ssfp t q = {} ∧ cref.fp t nn ∩ sr.ssfp t q = {}) ∧
     ((r = Exn (Inl (Inr ())) ∧ (∃cs. solver_rep t (bp q) cs)) ∨
      ((r = Result () ∨ r = Exn (Inr ())) ∧ (∃ss'. sr.simp_rep t q ss' ∧ elo H F v ss ss' (heap_w8 t cv))))"

lemma runs_to_bind_k:
  "f ∙ s ⦃P⦄ ⟹ (⋀v t. P (Result v) t ⟹ g v ∙ t ⦃Q⦄) ⟹
   (⋀e t. P (Exception e) t ⟹ e ≠ default ⟹ Q (Exception e) t) ⟹ (f >>= g) ∙ s ⦃Q⦄"
  by (rule runs_to_bind, rule runs_to_weaken, assumption) auto

lemma cref_size_lt:
  "cref.rep t a xs ⟹ cref.rep t b ys ⟹
   (MsCRefVec_C.size_C (heap_MsCRefVec_C t a) < MsCRefVec_C.size_C (heap_MsCRefVec_C t b)) = (length xs < length ys)"
  using cref.rep_len[of t a xs] cref.rep_len[of t b ys] by (simp add: word_less_nat_alt)

section ‹Stages of the inner block›

lemma el_recs_k:
  fixes inz :: lifted_globals
  assumes OH: "ocp_hyp q" and G0: "ev_cg q inz u0 pp nn P N t" and R0: "sr.simp_rep t q ss"
    and aw: "arena_wf' (ar (sb ss))"
    and K: "⋀t' i. ev_cg q inz u0 pp nn P N t' ⟹ sr.simp_rep t' q (ss⦇s_ecl := s_ecl ss @
           concat (map (λx. rec_clause (nat var) (c_lits (cl (sb ss) x))) (if length N < length P then N else P))⦈) ⟹
           C ∙ t' ⦃Q⦄"
    and E: "⋀t' ss'. ev_cg q inz u0 pp nn P N t' ⟹ sr.simp_rep t' q ss' ⟹ Q (Exn (Inl (Inr ()))) t'"
  shows "do {
     liftE (do { guard (λs. IS_VALID(MsCRefVec_C) s nn); guard (λs. IS_VALID(MsCRefVec_C) s pp) });
     records ← gets (λs. if MsCRefVec_C.size_C (heap_MsCRefVec_C s nn) < MsCRefVec_C.size_C (heap_MsCRefVec_C s pp) then nn else pp);
     guard (λs. IS_VALID(MsCRefVec_C) s records);
     i ← whileLoop (λi s. i < MsCRefVec_C.size_C (heap_MsCRefVec_C s records)) (ev_rbody q var records) 0;
     C } ∙ t ⦃Q⦄"
proof -
  have cp: "cref.rep t pp P" and cn: "cref.rep t nn N" using G0 by (simp_all add: ev_cg_def)
  define rr where "rr = (if length N < length P then nn else pp)"
  define R where "R = (if length N < length P then N else P)"
  have rre: "(if MsCRefVec_C.size_C (heap_MsCRefVec_C t nn) < MsCRefVec_C.size_C (heap_MsCRefVec_C t pp) then nn else pp) = rr"
    using cref_size_lt[OF cn cp] by (simp add: rr_def)
  have RK: "⋀t. ev_cg q inz u0 pp nn P N t ⟹ cref.rep t rr R" by (auto simp: ev_cg_def rr_def R_def)
  have vr: "IS_VALID(MsCRefVec_C) t rr" using cref.rep_valid[OF RK[OF G0]] .
  note L = ev_records[OF OH G0 R0 aw RK, of var]
  show ?thesis
    apply runs_to_vcg
    using cref.rep_valid[OF cp] cref.rep_valid[OF cn] apply simp_all
    subgoal premises p
    proof -
      have ln: "length N < length P" using p(1) cref_size_lt[OF cn cp] by simp
      have e: "rr = nn" "R = N" using ln by (simp_all add: rr_def R_def)
      show ?thesis by (rule runs_to_weaken[OF L[unfolded e]]) (use K E ln in auto)
    qed
    subgoal premises p
    proof -
      have ln: "¬ length N < length P" using p(1) cref_size_lt[OF cn cp] by simp
      have e: "rr = pp" "R = P" using ln by (simp_all add: rr_def R_def)
      show ?thesis by (rule runs_to_weaken[OF L[unfolded e]]) (use K E ln in auto)
    qed
    done
qed

lemma el_rm_k:
  fixes inz :: lifted_globals
  assumes OH: "ocp_hyp q" and RF: "rmf_hyp q" and ed: "elim_fn_distinct"
    and G0: "ev_cg q inz u0 pp nn P N t" and R0: "sr.simp_rep t q ss"
    and w: "swf H R X Z (sb ss)" and us: "s_use_simp ss" and sl: "simp_lens ss" and tl: "tlim (sb ss) = []"
    and O: "length (s_occ ss) = nv (sb ss)" "nv (sb ss) ≤ length (s_frozen ss)" "nv (sb ss) ≤ length (s_elim ss)"
    and Ld: "distinct L" "set L ⊆ set (cls (sb ss))" "set L ∩ R = {}"
    and LR: "⋀t ss'. sr.simp_rep t q ss' ⟹ okeep q inz t ⟹ map fst (s_occ ss') = map fst (s_occ ss) ⟹
               cref.rep t list L"
    and K: "⋀t' ss'. ev_cg q inz u0 pp nn P N t' ⟹ rmls L ss ss' ⟹ sr.simp_rep t' q ss' ⟹
              swf H (R ∪ set L) X Z (sb ss') ⟹ simp_lens ss' ⟹ C ∙ t' ⦃Q⦄"
    and E: "⋀t'. ev_cg q inz u0 pp nn P N t' ⟹ Dead t' (bp q) ⟹ Q (Exn (Inl (Inr ()))) t'"
  shows "do {
     guard (λs. IS_VALID(MsCRefVec_C) s list);
     i ← whileLoop (λi s. i < MsCRefVec_C.size_C (heap_MsCRefVec_C s list)) (ev_dbody q list) 0;
     C } ∙ t ⦃Q⦄"
proof -
  have kt: "okeep q inz t" using G0 by (simp add: ev_cg_def)
  have vl: "IS_VALID(MsCRefVec_C) t list" using cref.rep_valid[OF LR[OF R0 kt refl]] .
  note L = ev_removals[OF OH RF ed G0 R0 w us sl tl O Ld LR]
  show ?thesis
    apply runs_to_vcg
    using vl apply simp
    apply (rule runs_to_weaken[OF L])
       apply assumption+
    using K E by auto
qed

lemma el_rl_k:
  fixes inz :: lifted_globals and cv :: "8 word ptr"
  assumes OH: "ocp_hyp q" and ed: "elim_fn_distinct"
    and CK: "∀x∈set P ∪ set N. x ∈ arefs (ar (sb ss0)) ∧ distinct (map lit_var (clits (sb ss0) x)) ∧
                (∀l∈set (clits (sb ss0) x). lit_ok l ∧ 0 ≤ l)"
    and l00: "lrn (sb ss0) = []" and nrc0: "¬ s_use_rcheck ss0"
    and v: "0 ≤ var" "var < 2^31"
    and F0: "rfr q inz u0 pp nn P N cv u" and r0: "sr.simp_rep u q ss"
    and A0: "rok H R X Z G0 (nat var) ss0 {} ss" and ok0: "ok (sb ss)" and h0: "heap_w8 u cv ≠ 0"
    and K: "⋀t' ss'. rfr q inz u0 pp nn P N cv t' ⟹ sr.simp_rep t' q ss' ⟹
              rok H R X Z G0 (nat var) ss0 (set P × set N) ss' ⟹ ok (sb ss') ⟹ heap_w8 t' cv ≠ 0 ⟹ C ∙ t' ⦃Q⦄"
    and E1: "⋀t' ss' D. rfr q inz u0 pp nn P N cv t' ⟹ sr.simp_rep t' q ss' ⟹ D ⊆ set P × set N ⟹
              rok H R X Z G0 (nat var) ss0 D ss' ⟹ ¬ ok (sb ss') ⟹ heap_w8 t' cv = 0 ⟹ Q (Exn (Inr ())) t'"
    and E2: "⋀t' ss'. rfr q inz u0 pp nn P N cv t' ⟹ sr.simp_rep t' q ss' ⟹ Q (Exn (Inl (Inr ()))) t'"
  shows "do {
     guard (λs. IS_VALID(MsCRefVec_C) s pp);
     i ← whileLoop (λi s. i < MsCRefVec_C.size_C (heap_MsCRefVec_C s pp))
       (λi. do {
          guard (λs. IS_VALID(MsCRefVec_C) s nn);
          j ← whileLoop (λj s. j < MsCRefVec_C.size_C (heap_MsCRefVec_C s nn)) (ev_abody q (bp q) pp nn var cv i) 0;
          liftE (do { guard (λs. IS_VALID(MsCRefVec_C) s pp); return (i + 1) })
        }) 0;
     C } ∙ u ⦃Q⦄"
proof -
  have vp: "IS_VALID(MsCRefVec_C) u pp" using F0 cref.rep_valid by (auto simp: rfr_def)
  note L = ev_rloop[OF OH ed CK l00 nrc0 v F0 r0 A0 ok0 h0]
  show ?thesis
    apply runs_to_vcg
    using vp apply simp
    by (rule runs_to_weaken[OF L]) (use K E1 E2 in auto)
qed

lemma el_tail:
  fixes inz :: lifted_globals and cv :: "8 word ptr"
  assumes BH: "bsubw_hyp q H F" and BF: "bsubf_hyp q H F" and ed: "elim_fn_distinct"
    and r3: "sr.simp_rep t q ss3" and k3: "okeep q inz t" and lst: "list = oref inz (socc q) v"
    and vl: "v < length (s_occ ss3)" and lw: "length (cst.wl (sb ss3)) = 2 * nv (sb ss3)"
    and v: "v < nv (sb ss3)" "v < 2^31"
    and ss4: "ss4 = ss3⦇s_occ := (s_occ ss3)[v := ([], snd (s_occ ss3 ! v))]⦈"
    and E4: "einv H F ss4" and ok4: "ok (sb ss4)"
    and rv: "root_ptr_valid (heap_typing t) cv" and dcv: "ptr_span cv ∩ sr.ssfp t q = {}"
    and K: "⋀tw t' ss'. simp_step q t tw ⟹ nstep q (ptr_span cv) tw t' ⟹ otyk q tw t' ⟹ sdisj q t' ⟹
              IS_VALID(8 word) t' cv ⟹ sr.simp_rep t' q ss' ⟹ ekeep ss4 ss' ⟹ selim ss' = selim ss4 ⟹
              ((heap_w8 t' cv = 0 ∧ ebase H F (ss'⦇sb := (sb ss')⦇ok := False⦈⦈) ∧ ¬ satisfiable F) ∨
               (heap_w8 t' cv ≠ 0 ∧ einv H F ss' ∧ ok (sb ss'))) ⟹ Q (Result ()) t'"
    and E: "⋀tw t'. simp_step q t tw ⟹ nstep q (ptr_span cv) tw t' ⟹ otykD q tw t' ⟹ sdisj q t' ⟹
              Dead t' (bp q) ⟹ Q (Exn (Inl (Inr ()))) t'"
  shows "do {
     ret ← liftE (ms_cref_vec_clear' list 1);
     guard (λs. IS_VALID(MsSolver_C) s (bp q));
     watches ← gets (λs. MsWatchListVec_C.data_C (watches_C (heap_MsSolver_C s (bp q))));
     i ← liftE (whileLoop (λi s. i < 2 * SCAST(32 signed → 64) (word_of_int (int v)) + 2)
       (ev_wbody watches) (2 * SCAST(32 signed → 64) (word_of_int (int v))));
     guard (λs. IS_VALID(8 word) s cv);
     ret'_Bool'1 ← liftE (ms_simp_backward_subsumption' q cv);
     when (ret'_Bool'1 = 0) (throw (Inl (Inr ())))
   } ∙ t ⦃Q⦄"
proof -
  have sd: "sdisj q t" by (rule okeep_sdisj[OF k3])
  have le: "list = oref t (socc q) v" using k3 lst by (simp add: okeep_def)
  note LC0 = runs_to_partial_runs_to_fuse[OF ms_cref_vec_clear'_sk[OF sskeep_refl[OF sd], of list 1]
               ev_lclear[OF r3 vl, folded le]]
  have LC: "ms_cref_vec_clear' list 1 ∙ t ⦃λ_ t1. sr.simp_rep t1 q ss4 ∧ simp_step q t t1 ∧ okeep q inz t1⦄"
    by (rule runs_to_weaken[OF LC0]) (use k3 in ‹auto simp: ss4 okeep_def dest: sskeep_sdisj›)
  have lw4: "length (cst.wl (sb ss4)) = 2 * nv (sb ss4)" "nat (int v) < nv (sb ss4)" using lw v by (simp_all add: ss4)
  have WL: "whileLoop (λi s. i < 2 * SCAST(32 signed → 64) (word_of_int (int v)) + 2)
       (ev_wbody (wdata t1 (PTR(MsWatchListVec_C) &(q→[''base_C'', ''watches_C''])))) (2 * SCAST(32 signed → 64) (word_of_int (int v))) ∙ t1
       ⦃Q'⦄"
    if "sr.simp_rep t1 q ss4" "okeep q inz t1"
       "⋀r t2. (∃i. r = Result i) ⟹ sr.simp_rep t2 q ss4 ⟹ simp_step q t1 t2 ⟹ okeep q inz t2 ⟹ Q' r t2" for t1 Q'
  proof -
    have e: "swl (bp q) = PTR(MsWatchListVec_C) &(q→[''base_C'', ''watches_C''])" by simp
    show ?thesis
      by (rule runs_to_weaken[OF ev_wloop[OF that(1,2) lw4(1) _ lw4(2), unfolded e]]) (use that(3) v in auto)
  qed
  have CV: "root_ptr_valid (heap_typing t2) cv ∧ ptr_span cv ∩ sr.ssfp t2 q = {}" if "simp_step q t t2" for t2
  proof -
    have nsb: "typ_uinfo_t TYPE(8 word) ≠ typ_uinfo_t TYPE(stack_byte)" by simp
    note c = ec_cell_ok[OF rv nsb]
    have "∀a∈ptr_span cv. heap_typing t2 a = heap_typing t a ∧ a ∉ sr.ssfp t2 q"
      using simp_step_otyk[OF that] c dcv by (auto simp: otyk_def)
    then show ?thesis using root_ptr_valid_cong[OF rv, of "heap_typing t2"] by auto
  qed
  have BS: "ms_simp_backward_subsumption' q cv ∙ t2 ⦃Q'⦄"
    if "sr.simp_rep t2 q ss4" "okeep q inz t2" "simp_step q t t2"
       "⋀r t'. nstep q (ptr_span cv) t2 t' ⟹ sdisj q t' ⟹
          ((r = Result 1 ∧ otyk q t2 t' ∧ IS_VALID(8 word) t' cv ∧
            (∃ss'. sr.simp_rep t' q ss' ∧ ekeep ss4 ss' ∧ selim ss' = selim ss4 ∧
              ((heap_w8 t' cv = 0 ∧ ebase H F (ss'⦇sb := (sb ss')⦇ok := False⦈⦈) ∧ ¬ satisfiable F) ∨
               (heap_w8 t' cv ≠ 0 ∧ einv H F ss' ∧ ok (sb ss'))))) ∨
           (r = Result 0 ∧ otykD q t2 t' ∧ Dead t' (bp q))) ⟹ Q' r t'" for t2 Q'
  proof -
    have s2: "sdisj q t2" by (rule okeep_sdisj[OF that(2)])
    note c = CV[OF that(3)]
    note W = BH[unfolded bsubw_hyp_def, rule_format, OF that(1) sskeep_refl[OF s2] ed E4 ok4 c[THEN conjunct1] c[THEN conjunct2]]
    note N = BF[unfolded bsubf_hyp_def, rule_format, OF that(1) sskeep_refl[OF s2] ed E4 ok4 c[THEN conjunct1] c[THEN conjunct2]]
    show ?thesis by (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF N W]]) (use that(4) in blast)
  qed
  have vb: "IS_VALID(MsSolver_C) t1 (bp q)" if "sr.simp_rep t1 q ss4" for t1
    using solver_rep_valid[OF sr.simp_rep_base[OF that]] .
  show ?thesis
    supply LC[THEN runs_to_weaken, runs_to_vcg] WL[runs_to_vcg] BS[runs_to_vcg]
    apply runs_to_vcg
    subgoal by (rule vb)
    subgoal by (rule core.root_ptr_valid_ptr_valid[OF CV[OF simp_step_trans, THEN conjunct1]])
    subgoal by (rule simp_step_trans)
    subgoal for ta t2 t' ss' by (rule K[OF simp_step_trans]) auto
    subgoal for ta t2 t' ss' by (rule K[OF simp_step_trans]) auto
    subgoal for ta t2 t' by (rule E[OF simp_step_trans]) auto
    done
qed

lemma foldl_remove_arefs:
  "distinct (map s_ref (a_slots (ar cs))) ⟹ set xs ⊆ arefs (ar cs) ⟹ arefs (ar (foldl remove_eff cs xs)) = arefs (ar cs)"
proof (induct xs arbitrary: cs)
  case (Cons x xs)
  have x: "x ∈ arefs (ar cs)" using Cons.prems(2) by simp
  note R = remove_alive_d[OF Cons.prems(1) x]
  have "arefs (ar (foldl remove_eff (remove_eff cs x) xs)) = arefs (ar (remove_eff cs x))"
    by (rule Cons.hyps) (use R Cons.prems(2) in auto)
  then show ?case using R by simp
qed simp

section ‹The inner block›

text ‹Facts on the occurrence list of ‹v› in the state ‹ssx› after its clean.›
lemma el_list_facts:
  assumes wx: "simp_wf_full H F R X Z ssx" and us: "s_use_simp ssx" and okk: "ok (sb ssx)"
    and v: "v < nv (sb ssx)" "ass (sb ssx) ! v = 2" and nd: "¬ snd (s_occ ssx ! v)"
    and L_def: "L = fst (s_occ ssx ! v)" and r: "r ∈ set L"
  shows "slive ssx r" "r ∈ arefs (ar (sb ssx))" "r ∈ set (cls (sb ssx))" "r ∉ R"
    "distinct (map lit_var (clits (sb ssx) r))" "∀l∈set (clits (sb ssx) r). lit_ok l ∧ 0 ≤ l"
proof -
  note D = simp_wf_fullD[OF wx]
  note PN = ev_pn[OF wx us okk v nd, folded L_def]
  show sl: "slive ssx r" using PN(1) r by blast
  then show "r ∈ arefs (ar (sb ssx))" "r ∈ set (cls (sb ssx))" by (auto simp: slive_def alive_def)
  have w5: "SW5 R X Z (sb ssx)" by (rule swfD(6)[OF D(3)])
  show "r ∉ R" using sl SW5_R[OF w5] by (auto simp: slive_def)
  have li: "linv F (sv ssx)" using simp_wfD(2)[OF simp_wf_occD(1)[OF D(1)]] okk by (simp add: simp_inv_def)
  have sc: "clits (sb ssx) r ∈ set (scur ssx)" using sl by (auto simp: scur_def slive_def)
  have "clause_ok (vn (sv ssx)) (clits (sb ssx) r)" using linvD(3)[OF li] sc by (auto simp: sv_def)
  then show "distinct (map lit_var (clits (sb ssx) r))" "∀l∈set (clits (sb ssx) r). lit_ok l ∧ 0 ≤ l"
    by (auto simp: clause_ok_def valid_lit_def lit_ok_def)
qed

text ‹The frame along the tail (after the resolvent loop).›
lemma efr_tail:
  assumes b: "elb q u pp nn cv" and f: "efr q u pp nn cv t3"
    and cp: "cref.rep t3 pp P" and cn: "cref.rep t3 nn N"
    and dp: "cref.fp t3 pp ∩ (sr.ssfp t3 q ∪ ptr_span cv) = {}" and dn: "cref.fp t3 nn ∩ (sr.ssfp t3 q ∪ ptr_span cv) = {}"
    and st: "simp_step q t3 tw" and ns: "nstep q (ptr_span cv) tw t'" and oy: "otykD q tw t'"
  shows "efr q u pp nn cv t' ∧ cref.rep t' pp P ∧ cref.rep t' nn N ∧
         cref.fp t' pp ∩ sr.ssfp t' q = {} ∧ cref.fp t' nn ∩ sr.ssfp t' q = {}"
proof -
  have dc: "cref.fp t3 pp ∩ ptr_span cv = {}" "cref.fp t3 nn ∩ ptr_span cv = {}" using dp dn by blast+
  note W = efr_simp_step[OF b f st cp cn _ _ dc]
  have W': "efr q u pp nn cv tw ∧ cref.rep tw pp P ∧ cref.rep tw nn N ∧ cref.fp tw pp = cref.fp t3 pp ∧
         cref.fp tw nn = cref.fp t3 nn ∧ cref.fp tw pp ∩ sr.ssfp tw q = {} ∧ cref.fp tw nn ∩ sr.ssfp tw q = {}"
    using W dp dn by blast
  note xl = efr_xl[OF b W'[THEN conjunct1]]
  have tc: "∀y∈ptr_span cv. heap_typing t' y = heap_typing tw y" using oy xl by (auto simp: otykD_def)
  have rw: "cref.rep tw pp P" "cref.rep tw nn N" using W' by blast+
  have dw: "cref.fp tw pp ∩ (sr.ssfp tw q ∪ ptr_span cv) = {}" "cref.fp tw nn ∩ (sr.ssfp tw q ∪ ptr_span cv) = {}"
    using W' dc by auto
  note S = efr_step[OF b W'[THEN conjunct1] ns tc rw dw]
  show ?thesis using S by blast
qed

section ‹The inner block, specified›

theorem el_rest_spec:
  fixes s0 :: lifted_globals and cv :: "8 word ptr"
  assumes OH: "ocp_hyp q" and RF: "rmf_hyp q" and BH: "bsubw_hyp q H F" and BF: "bsubf_hyp q H F"
    and ed: "elim_fn_distinct"
    and E: "einv H F ss" and okk: "ok (sb ss)"
    and v: "v < nv (sb ss)" "v ∉ selim ss" "v ∉ sfroz ss" "ass (sb ss) ! v = 2"
    and wx: "simp_wf_full H F R X Z ssx" and xx: "ssx = ss ∨ ssx = clean_occ_eff ss v"
    and nd: "¬ snd (s_occ ssx ! v)"
    and L_def: "L = fst (s_occ ssx ! v)"
    and P_def: "P = filter (λr. 2 * int v ∈ set (clits (sb ssx) r)) L"
    and N_def: "N = filter (λr. 2 * int v ∉ set (clits (sb ssx) r)) L"
    and b: "elb q u pp nn cv" and rvu: "root_ptr_valid (heap_typing u) cv" and f1: "efr q u pp nn cv u1"
    and r1: "sr.simp_rep u1 q ssx" and k1: "okeep q s0 u1" and lst: "list = oref s0 (socc q) v"
    and cp1: "cref.rep u1 pp P" and cn1: "cref.rep u1 nn N"
    and dp1: "cref.fp u1 pp ∩ sr.ssfp u1 q = {}" and dn1: "cref.fp u1 nn ∩ sr.ssfp u1 q = {}"
    and dc1: "cref.fp u1 pp ∩ ptr_span cv = {}" "cref.fp u1 nn ∩ ptr_span cv = {}"
    and cv1: "heap_w8 u1 cv = 1"
  shows "el_rest TYPE(int) q (bp q) (int v) list pp nn cv ∙ u1 ⦃erp q u pp nn cv H F v ss⦄"
proof -
  have eb: "ebase H F ss" using E by (simp add: einv_def)
  have us: "s_use_simp ss" and tl0: "tlim (sb ss) = []" and l0: "lrn (sb ss) = []" and nrc: "¬ s_use_rcheck ss"
    using eb by (simp_all add: ebase_def)
  have sbx: "sb ssx = sb ss" and usx: "s_use_simp ssx" and rcx: "s_use_rcheck ssx = s_use_rcheck ss"
    using xx us by (auto simp: clean_occ_eff_def)
  note Dx = simp_wf_fullD[OF wx]
  have okx: "ok (sb ssx)" using sbx okk by simp
  have vx: "v < nv (sb ssx)" "ass (sb ssx) ! v = 2" using v sbx by simp_all
  have lx: "length (s_occ ssx) = nv (sb ssx)"
    by (rule occ_ext_lenD[OF simp_wf_occD(3)[OF Dx(1) usx] simp_wf_occD(4)[OF Dx(1) usx]])
  have W0x: "W0 (sb ssx)" by (rule swfD(1)[OF Dx(3)])
  have v30: "int v < 2^30" using W0x vx(1) by (simp add: W0_def ms_int_max_def)
  have v31: "int v < 2^31" using v30 by simp
  note LF = el_list_facts[OF wx usx okx vx nd L_def]
  have aw: "arena_wf' (ar (sb ssx))" by (rule simp_wf_occ_arena_wf[OF Dx(1)])
  have PL: "set P ⊆ set L" "set N ⊆ set L" by (auto simp: P_def N_def)
  have Pok: "∀x∈set P ∪ set N. x ∈ arefs (ar (sb ssx)) ∧ (∀l∈set (clits (sb ssx) x). 0 ≤ l)"
    using PL LF(2,6) by blast
  have LR0: "cref.rep t list L" if "sr.simp_rep t q S" "okeep q s0 t" "map fst (s_occ S) = map fst (s_occ ssx)" for t S
  proof -
    have od: "odata t (socc q) = odata s0 (socc q)" using that(2) by (simp add: okeep_def)
    have l: "length (s_occ S) = length (s_occ ssx)" using arg_cong[OF that(3), of length] by simp
    have i: "v < length (s_occ S)" using l lx vx by simp
    have "map fst (s_occ S) ! v = map fst (s_occ ssx) ! v" using that(3) by simp
    then have "fst (s_occ S ! v) = L" using i l L_def by simp
    then show ?thesis using oref_entry[OF that(1) od i] lst by simp
  qed
  have LRc: "cref.rep t list L" if "sr.simp_rep t q (ssx⦇s_merges := m⦈)" "okeep q s0 t" for t m
    by (rule LR0[OF that]) simp
  have CG: "efr q u pp nn cv t ∧ cref.rep t pp P ∧ cref.rep t nn N ∧ cref.fp t pp = cref.fp u1 pp ∧
         cref.fp t nn = cref.fp u1 nn ∧ cref.fp t pp ∩ sr.ssfp t q = {} ∧ cref.fp t nn ∩ sr.ssfp t q = {} ∧
         heap_w8 t cv = 1 ∧ sdisj q t" if G: "ev_cg q s0 u1 pp nn P N t" for t
  proof -
    have st: "simp_step q u1 t" and kt: "okeep q s0 t" using G by (simp_all add: ev_cg_def)
    show ?thesis using efr_simp_step[OF b f1 st cp1 cn1 dp1 dn1 dc1] cv1 okeep_sdisj[OF kt] by auto
  qed
  have CGF: "erp q u pp nn cv H F v ss (Exn (Inl (Inr ()))) t" if "ev_cg q s0 u1 pp nn P N t" "solver_rep t (bp q) cs" for t cs
    using CG[OF that(1)] that(2) unfolding erp_def by blast
  have CGFs: "erp q u pp nn cv H F v ss (Exn (Inl (Inr ()))) t" if "ev_cg q s0 u1 pp nn P N t" "sr.simp_rep t q S" for t S
    by (rule CGF[OF that(1) sr.simp_rep_base[OF that(2)]])
  have CGFd: "erp q u pp nn cv H F v ss (Exn (Inl (Inr ()))) t" if "ev_cg q s0 u1 pp nn P N t" "Dead t (bp q)" for t
    using CGF[OF that(1)] that(2) by (auto simp: Dead_def)
  have CGS: "erp q u pp nn cv H F v ss (Exn (Inr ())) t" if "ev_cg q s0 u1 pp nn P N t" "sr.simp_rep t q (ssx⦇s_merges := m⦈)" for t m
  proof -
    note S = ev_einv_stay[OF E wx xx refl, of m]
    have "elo H F v ss (ssx⦇s_merges := m⦈) 1" using S okk by (simp add: elo_def)
    then show ?thesis using CG[OF that(1)] that(2) unfolding erp_def by fastforce
  qed
  note COUNT = ev_count[OF OH LRc aw Pok _ v31 r1 k1 cp1 cn1 dp1 dn1, simplified]
  show ?thesis
    unfolding el_rest_def
    apply (rule runs_to_bind_k[OF COUNT])
     apply assumption
    prefer 2
    subgoal by (auto intro: CGS[unfolded Exn_def] CGFs[unfolded Exn_def])
    subgoal premises p for c t
    proof -
      have G: "ev_cg q s0 u1 pp nn P N t" using p by blast
      obtain m where ra: "sr.simp_rep t q (ssx⦇s_merges := m⦈)" using p by auto
      define ssa where "ssa = ssx⦇s_merges := m⦈"
      have ra': "sr.simp_rep t q ssa" using ra by (simp add: ssa_def)
      have sba: "sb ssa = sb ssx" by (simp add: ssa_def)
      have le: "nat (int v) < length (s_elim ssa)" using Dx(7) vx by (simp add: ssa_def)
      have W0l: "length (dec (sb ssx)) = nv (sb ssx) ∧ length (act (sb ssx)) = nv (sb ssx) ∧
          length (hix (sb ssx)) = nv (sb ssx)" using W0x unfolding W0_def by blast
      have ld: "length (dec (sb ssa)) = nv (sb ssa)" "nv (sb ssa) ≤ length (act (sb ssa))"
        "length (hix (sb ssa)) = nv (sb ssa)" using W0l unfolding sba by simp_all
      have vn: "0 ≤ int v" "nat (int v) < nv (sb ssa)" using vx by (simp_all add: sba)
      show ?thesis
        apply (rule runs_to_bind_k[OF ev_entry[OF G ra' vn v31 le ld], unfolded bind_assoc])
        prefer 3
        subgoal by (auto intro: CGFs[unfolded Exn_def])
         apply simp
        subgoal premises p2 for x t2
        proof -
          have G2: "ev_cg q s0 u1 pp nn P N t2" using p2 by blast
          obtain Hh IXh where hh: "set_dec_heap (sb ssa) v False Hh IXh"
            and r2: "sr.simp_rep t2 q (ssa⦇s_elim := (s_elim ssa)[v := 1], sb := set_dec (sb ssa) v False Hh IXh,
                        s_elim_vars := s_elim_vars ssa + 1⦈)"
            using p2 by auto
          define ssb where "ssb = ssa⦇s_elim := (s_elim ssa)[v := 1], sb := set_dec (sb ssa) v False Hh IXh,
                        s_elim_vars := s_elim_vars ssa + 1⦈"
          have r2': "sr.simp_rep t2 q ssb" using r2 by (simp add: ssb_def)
          have aw2: "arena_wf' (ar (sb ssb))" using aw by (simp add: ssb_def sba)
          define S0 where "S0 = (if length N < length P then N else P)"
          show ?thesis
            apply (rule el_recs_k[OF OH G2 r2' aw2])
             prefer 2 subgoal by (rule CGFs)
            subgoal premises p3 for t3 i
            proof -
              have G3: "ev_cg q s0 u1 pp nn P N t3" using p3 by blast
              have r3: "sr.simp_rep t3 q (ssb⦇s_ecl := s_ecl ssb @ concat (map (λx. rec_clause (nat (int v)) (c_lits (cl (sb ssb) x))) S0)⦈)"
                using p3 by (simp add: S0_def)
              show ?thesis
                apply (rule runs_to_bind_k[OF ev_reclit[OF OH G3 r3 vn(1) v30], unfolded bind_assoc])
                 prefer 2 subgoal by (auto intro: CGFs[unfolded Exn_def])
                subgoal premises p4 for y t4
                proof -
                  have G4: "ev_cg q s0 u1 pp nn P N t4" using p4 by blast
                  define ssc where "ssc = ssa⦇s_elim := (s_elim ssa)[v := 1], sb := set_dec (sb ssa) v False Hh IXh,
                     s_elim_vars := s_elim_vars ssa + 1,
                     s_ecl := s_ecl ssa @ concat (map (λx. rec_clause v (c_lits (cl (sb ssa) x))) S0) @
                          rec_unit (2 * int v + (if length N < length P then 0 else 1))⦈"
                  have r4: "sr.simp_rep t4 q ssc" using p4 by (simp add: ssc_def ssb_def)
                  have hx: "set_dec_heap (sb ssx) v False Hh IXh" using hh sba by simp
                  have sbc: "sb ssc = set_dec (sb ssx) v False Hh IXh" by (simp add: ssc_def sba)
                  have w4: "swf H R X Z (sb ssc)" unfolding sbc by (rule set_dec_swf[OF Dx(3) vx(1) hx])
                  have us4: "s_use_simp ssc" using usx by (simp add: ssc_def ssa_def)
                  have sl4: "simp_lens ssc" using Dx(2) by (simp add: ssc_def ssa_def simp_lens_def set_dec_def)
                  have tl4: "tlim (sb ssc) = []" using tl0 sbx by (simp add: sbc set_dec_def)
                  have O4: "length (s_occ ssc) = nv (sb ssc)" "nv (sb ssc) ≤ length (s_frozen ssc)"
                    "nv (sb ssc) ≤ length (s_elim ssc)"
                    using lx Dx(6,7) by (simp_all add: ssc_def ssa_def set_dec_def)
                  have Ld: "distinct L" "set L ⊆ set (cls (sb ssc))" "set L ∩ R = {}"
                    using ev_pn(2)[OF wx usx okx vx nd] LF(3,4) by (auto simp: L_def sbc set_dec_def)
                  have LR4: "cref.rep t list L"
                    if "sr.simp_rep t q S" "okeep q s0 t" "map fst (s_occ S) = map fst (s_occ ssc)" for t S
                    by (rule LR0[OF that(1,2)]) (use that(3) in ‹simp add: ssc_def ssa_def›)
                  show ?thesis
                    apply (rule el_rm_k[OF OH RF ed G4 r4 w4 us4 sl4 tl4 O4 Ld])
                      subgoal by (rule LR4)
                     prefer 2 subgoal by (rule CGFd)
                    subgoal premises p5 for t5 ss2
                    proof -
                      have G5: "ev_cg q s0 u1 pp nn P N t5" and rm: "rmls L ssc ss2" and r5: "sr.simp_rep t5 q ss2"
                        and w5: "swf H (R ∪ set L) X Z (sb ss2)" and sl5: "simp_lens ss2" using p5 by auto
                      have nd': "¬ snd (s_occ ssa ! v)" using nd by (simp add: ssa_def)
                      have L_def': "L = fst (s_occ ssa ! v)" using L_def by (simp add: ssa_def)
                      have P_def': "P = filter (λr. 2 * int v ∈ set (clits (sb ssa) r)) L" using P_def by (simp add: sba)
                      have N_def': "N = filter (λr. 2 * int v ∉ set (clits (sb ssa) r)) L" using N_def by (simp add: sba)
                      have wa: "simp_wf_full H F R X Z ssa" using wx by (simp add: ssa_def)
                      note ST = ev_einv_stay[OF E wx xx ssa_def]
                      have sfa: "sfroz ssa = sfroz ss" using xx by (auto simp: ssa_def clean_occ_eff_def sfroz_def)
                      have okA: "ok (sb ssa)" "s_use_simp ssa" using okx usx by (simp_all add: sba ssa_def)
                      have vA: "v < nv (sb ssa)" "v ∉ selim ssa" "v ∉ sfroz ssa" "ass (sb ssa) ! v = 2"
                        using v ST sfa by simp_all
                      note M = ev_mid[OF wa okA(2) okA(1) vA nd' ssc_def rm w5 sl5 L_def' P_def' N_def' S0_def]
                      obtain N2 OC D2 HS IX2 where e2: "ss2 = ssc⦇sb := foldl remove_eff (sb ssc) L, s_nocc := N2,
                          s_occ := OC, s_dirty_occ := D2, s_eheap := HS, s_eix := IX2⦈"
                        using rmls_shape[OF rm] by blast
                      have f2: "tlim (sb ss2) = []" "lrn (sb ss2) = []" "¬ s_use_rcheck ss2" "ok (sb ss2)"
                        using tl0 l0 nrc okk sbx rcx by (simp_all add: e2 ssc_def ssa_def)
                      have cl2: "clits (sb ss2) = clits (sb ssx)" by (simp add: e2 sbc)
                      have ar2: "arefs (ar (sb ss2)) = arefs (ar (sb ssx))"
                      proof -
                        have "arefs (ar (foldl remove_eff (sb ssc) L)) = arefs (ar (sb ssc))"
                          by (rule foldl_remove_arefs) (use arena_refs_distinct_w2[OF aw] LF(2) in ‹auto simp: sbc›)
                        then show ?thesis by (simp add: e2 sbc)
                      qed
                      have CK: "∀x∈set P ∪ set N. x ∈ arefs (ar (sb ss2)) ∧ distinct (map lit_var (clits (sb ss2) x)) ∧
                          (∀l∈set (clits (sb ss2) x). lit_ok l ∧ 0 ≤ l)"
                        unfolding cl2 ar2 using PL LF(2,5,6) by blast
                      have A0: "rok H (R ∪ set L) X Z (scur ss2) (nat (int v)) ss2 {} ss2"
                        unfolding nat_int by (rule rok_0[OF M(1) f2(1)])
                      note C5 = CG[OF G5]
                      have rv5: "root_ptr_valid (heap_typing t5) cv"
                        by (rule root_ptr_valid_cong[OF rvu]) (use C5 in ‹auto simp: efr_def tyeq_def›)
                      have dcv5: "ptr_span cv ∩ sr.ssfp t5 q = {}" using efr_xl[OF b C5[THEN conjunct1]] by blast
                      have dp5: "cref.fp t5 pp ∩ (sr.ssfp t5 q ∪ ptr_span cv) = {}"
                        "cref.fp t5 nn ∩ (sr.ssfp t5 q ∪ ptr_span cv) = {}"
                        using C5 dc1 by auto
                      have k5: "okeep q s0 t5" using G5 by (simp add: ev_cg_def)
                      have F0: "rfr q s0 t5 pp nn P N cv t5" unfolding rfr_def using k5 rv5 dcv5 C5 dp5 by auto
                      have h5: "heap_w8 t5 cv ≠ 0" using C5 by simp
                      have EF: "efr q u pp nn cv t' ∧ sdisj q t' ∧ cref.rep t' pp P ∧ cref.rep t' nn N ∧
                          cref.fp t' pp ∩ sr.ssfp t' q = {} ∧ cref.fp t' nn ∩ sr.ssfp t' q = {}"
                        if "rfr q s0 t5 pp nn P N cv t'" for t'
                      proof -
                        have ns: "nstep q (ptr_span cv) t5 t'" and tc: "∀y∈ptr_span cv. heap_typing t' y = heap_typing t5 y"
                          and k: "okeep q s0 t'" using that by (simp_all add: rfr_def)
                        have "efr q u pp nn cv t'"
                          using efr_step[OF b C5[THEN conjunct1] ns tc _ _ dp5] C5 by blast
                        then show ?thesis using that okeep_sdisj[OF k] by (auto simp: rfr_def)
                      qed
                      show ?thesis
                        apply (rule el_rl_k[OF OH ed CK f2(2) f2(3) vn(1) v31 F0 r5 A0 f2(4) h5])
                        subgoal premises p6 for t3 ss3
                        proof -
                          have F3: "rfr q s0 t5 pp nn P N cv t3" and r3: "sr.simp_rep t3 q ss3"
                            and A: "rok H (R ∪ set L) X Z (scur ss2) v ss2 (set P × set N) ss3" and o3: "ok (sb ss3)"
                            using p6 by simp_all
                          note EI = ev_einv[OF E wx xx ssa_def okk v nd' ssc_def rm w5 sl5 L_def' P_def' N_def' S0_def A o3 refl]
                          define ss4 where "ss4 = ss3⦇s_occ := (s_occ ss3)[v := ([], snd (s_occ ss3 ! v))]⦈"
                          have E4: "einv H F ss4" and ok4: "ok (sb ss4)" and ek4: "ekeep ss ss4"
                            and se4: "selim ss4 = insert v (selim ss)"
                            using EI unfolding ss4_def by blast+
                          obtain Cs where w3: "simp_wf_full H (scur ss2 @ Cs) (R ∪ set L) X Z ss3"
                            using A unfolding rok_def by blast
                          have us3: "s_use_simp ss3" using E4 by (simp add: ss4_def einv_def ebase_def)
                          have nv3: "nv (sb ss3) = nv (sb ss)" using ek4 by (simp add: ss4_def ekeep_def)
                          have vl: "v < length (s_occ ss3)" using simp_wf_fullD(12)[OF w3 us3] nv3 v(1) by simp
                          have lw: "length (cst.wl (sb ss3)) = 2 * nv (sb ss3)"
                            using swfD(1)[OF simp_wf_fullD(3)[OF w3]] unfolding W0_def by blast
                          have v3: "v < nv (sb ss3)" "v < 2^31" using nv3 v(1) simp_wf_fullD(5)[OF w3] by simp_all
                          have k3: "okeep q s0 t3" and rv3: "root_ptr_valid (heap_typing t3) cv"
                            and dcv3: "ptr_span cv ∩ sr.ssfp t3 q = {}"
                            and dp3: "cref.fp t3 pp ∩ (sr.ssfp t3 q ∪ ptr_span cv) = {}"
                              "cref.fp t3 nn ∩ (sr.ssfp t3 q ∪ ptr_span cv) = {}"
                            using F3 unfolding rfr_def by blast+
                          note EF3 = EF[OF F3]
                          show ?thesis
                            apply (rule el_tail[OF BH BF ed r3 k3 lst vl lw v3 refl E4[unfolded ss4_def]
                                    ok4[unfolded ss4_def] rv3 dcv3])
                            subgoal premises p8 for tw t' ss'
                            proof -
                              have T: "efr q u pp nn cv t' ∧ cref.rep t' pp P ∧ cref.rep t' nn N ∧
                                  cref.fp t' pp ∩ sr.ssfp t' q = {} ∧ cref.fp t' nn ∩ sr.ssfp t' q = {}"
                                by (rule efr_tail[OF b EF3[THEN conjunct1] _ _ dp3 p8(1) p8(2) otyk_otykD[OF p8(3)]])
                                   (use EF3 in blast)+
                              have ek: "ekeep ss ss'" by (rule ekeep_trans[OF ek4]) (use p8(7) in ‹simp add: ss4_def›)
                              have se: "selim ss' = insert v (selim ss)" using p8(8) se4 by (simp add: ss4_def)
                              have "elo H F v ss ss' (heap_w8 t' cv)" using p8(9) ek se unfolding elo_def by blast
                              then show ?thesis using T p8(4) p8(6) unfolding erp_def by blast
                            qed
                            subgoal premises p9 for tw t'
                            proof -
                              have T: "efr q u pp nn cv t' ∧ cref.rep t' pp P ∧ cref.rep t' nn N ∧
                                  cref.fp t' pp ∩ sr.ssfp t' q = {} ∧ cref.fp t' nn ∩ sr.ssfp t' q = {}"
                                by (rule efr_tail[OF b EF3[THEN conjunct1] _ _ dp3 p9(1) p9(2) p9(3)]) (use EF3 in blast)+
                              then show ?thesis using p9(4) p9(5) unfolding erp_def by (auto simp: Dead_def)
                            qed
                            done
                        qed
                        subgoal premises p7 for t' ss' D
                        proof -
                          have D: "D ⊆ set P × set N" and A: "rok H (R ∪ set L) X Z (scur ss2) v ss2 D ss'"
                            and o3: "¬ ok (sb ss')" and h: "heap_w8 t' cv = 0" and rr: "sr.simp_rep t' q ss'"
                            using p7 by simp_all
                          note U = ev_einv_unsat[OF E wx xx ssa_def okk v nd' ssc_def rm w5 sl5 L_def' P_def' N_def' S0_def D A o3]
                          have "elo H F v ss ss' 0" using U by (simp add: elo_def)
                          then show ?thesis using EF[OF p7(1)] rr h unfolding erp_def by fastforce
                        qed
                        subgoal for t' ss' using EF[of t'] sr.simp_rep_base[of t' q ss'] unfolding erp_def by blast
                        done
                    qed
                    done
                qed
                done
            qed
            done
        qed
        done
    qed
    done
qed



section ‹The block inside the three cells›

definition el_body where
  "el_body q bs var out list pp nn cv ≡ do {
  guard (λs. IS_VALID(MsCRefVec_C) s list);
  finally (do {
    try (do {
      x ← whileLoop (λi s. i < MsCRefVec_C.size_C (heap_MsCRefVec_C s list))
        (ev_cbody TYPE(8 word) list bs pp nn var) 0;
      guard (λs. IS_VALID(MsCRefVec_C) s pp);
      try (el_rest TYPE(int) q bs var list pp nn cv);
      ret ← liftE (ms_cref_vec_clear' pp 1);
      ret ← liftE (ms_cref_vec_clear' nn 1);
      liftE (do { guard (λs. IS_VALID(8 word) s out); guard (λs. IS_VALID(8 word) s cv) });
      modify (heap_w8_update (λa. a(out := a cv)));
      throw (Inl 1) });
    ret ← liftE (ms_cref_vec_clear' pp 1);
    ret ← liftE (ms_cref_vec_clear' nn 1);
    liftE (solver_fail' bs) >>= throw })
  }"

lemmas el_fold2 = el_fold[folded el_body_def]


definition el_ok where
  "el_ok pp nn cv out ≡ do {
      ret ← liftE (ms_cref_vec_clear' pp 1);
      ret ← liftE (ms_cref_vec_clear' nn 1);
      liftE (do { guard (λs. IS_VALID(8 word) s out); guard (λs. IS_VALID(8 word) s cv) });
      modify (heap_w8_update (λa. a(out := a cv)));
      throw (Inl 1) }"

definition el_fail where
  "el_fail bs pp nn ≡ do {
      ret ← liftE (ms_cref_vec_clear' pp 1);
      ret ← liftE (ms_cref_vec_clear' nn 1);
      liftE (solver_fail' bs) >>= throw }"

lemma el_body_eq: "el_body q bs var out list pp nn cv = do {
  guard (λs. IS_VALID(MsCRefVec_C) s list);
  finally (do {
    try (do {
      x ← whileLoop (λi s. i < MsCRefVec_C.size_C (heap_MsCRefVec_C s list))
        (ev_cbody TYPE(8 word) list bs pp nn var) 0;
      guard (λs. IS_VALID(MsCRefVec_C) s pp);
      try (el_rest TYPE(int) q bs var list pp nn cv);
      el_ok pp nn cv out });
    el_fail bs pp nn })
  }"
  unfolding el_body_def el_ok_def el_fail_def by (rule refl)

lemma elb_sym: "elb q u pp nn cv = elb q u nn pp cv"
  unfolding elb_def by blast

lemma efr_sym: "efr q u pp nn cv t = efr q u nn pp cv t"
  unfolding efr_def ev_gen_def tyeq_def by (auto simp: Un_ac Int_commute)

lemma efr_clear1:
  assumes b: "elb q u pp nn cv" and f: "efr q u pp nn cv t"
    and cp: "cref.rep t pp P" and cn: "cref.rep t nn N"
    and dp: "cref.fp t pp ∩ sr.ssfp t q = {}" and dn: "cref.fp t nn ∩ sr.ssfp t q = {}"
    and r: "sr.simp_rep t q S" and sd: "sdisj q t"
    and dc: "ptr_span pp ∩ ptr_span cv = {}"
  shows "ms_cref_vec_clear' pp 1 ∙ t ⦃λ_ t'. efr q u pp nn cv t' ∧ cref.rep t' pp [] ∧ cref.rep t' nn N ∧
     cref.fp t' pp ∩ sr.ssfp t' q = {} ∧ cref.fp t' nn ∩ sr.ssfp t' q = {} ∧ sr.simp_rep t' q S ∧ sdisj q t' ∧
     heap_w8 t' cv = heap_w8 t cv⦄"
proof -
  obtain B where B: "sfresh u (sr.ssfp u q) B" "cref.blk t pp ∪ cref.blk t nn ⊆ B" "elX pp nn cv ∩ B = {}"
    using efr_blk[OF b f] by blast
  have xb: "elX pp nn cv ∩ cref.blk t pp = {}" using B by blast
  note F = runs_to_partial_runs_to_fuse[OF runs_to_partial_conj[OF ms_cref_vec_clear'_sk[OF sskeep_refl[OF sd]]
             ms_cref_vec_clear'_ty[OF cp xb]] ev_cv_clear[OF r cp dp]]
  have fd: "cref.fp t pp ∩ cref.fp t nn = {}" using f by (simp add: efr_def)
  show ?thesis
    apply (rule runs_to_weaken[OF F])
    subgoal premises PR for r' t'
  proof -
    have kt: "sskeep q t t'" and te: "tyeq (elX pp nn cv) t t'" and c': "cref.rep t' pp []"
      and b': "cref.blk t' pp = {}" and fr: "lframe (cref.fp t pp) t t'" and r': "sr.simp_rep t' q S"
      and e: "sr.ssfp t' q = sr.ssfp t q" using PR by auto
    have N': "cref.rep t' nn N ∧ cref.fp t' nn = cref.fp t nn" by (rule cref_fr.frame[OF cn fr]) (use fd in blast)
    have bn: "cref.blk t' nn ⊆ cref.blk t nn"
      using N' cref.rep_disj[OF N'[THEN conjunct1]] by (auto simp: cref.fp_def)
    have fp': "cref.fp t' pp = ptr_span pp" using b' by (simp add: cref.fp_def)
    have fd': "cref.fp t' pp ∩ cref.fp t' nn = {}" using fd N' fp' by (auto simp: cref.fp_def)
    have ef: "efr q u pp nn cv t'"
      by (rule efr_lframe[OF b f fr _ e te _ fd']) (use b' bn in ‹auto simp: cref.fp_def›)
    have cB: "ptr_span cv ∩ cref.fp t pp = {}" using dc B by (auto simp: cref.fp_def)
    have w: "heap_w8 t' cv = heap_w8 t cv" by (rule ev_lframe_w8[OF fr cB])
    show ?thesis using ef c' N' dp dn e fp' r' w sskeep_sdisj[OF kt] by (auto simp: cref.fp_def)
  qed
  done
qed


lemma el_fail_spec:
  assumes E: "efd q u pp nn t" and sd: "sdisj q t" and of: "ofr q X u t"
    and fc: "∀x∈cref.fp t pp ∪ cref.fp t nn. x ∈ sr.ssfp u q ∨ x ∈ X ∨
               ¬ fst (heap_typing u x) ∨ x ∈ stack_free (heap_typing u)"
  shows "el_fail (bp q) pp nn ∙ t ⦃λr t'. r = Exn 0 ∧ otykD q u t' ∧ Dead t' (bp q) ∧ sdisj q t' ∧ ofr q X u t'⦄"
proof -
  have C1: "ms_cref_vec_clear' pp 1 ∙ t ⦃λ_ t1. efd q u pp nn t1 ∧ sskeep q t t1 ∧ ofr q X u t1 ∧
              cref.fp t1 nn = cref.fp t nn⦄"
    apply (rule runs_to_weaken[OF efd_clear[OF E sskeep_refl[OF sd]]])
    subgoal premises P for r t1
    proof -
      have lf: "lframe (cref.fp t pp) t t1" using P by blast
      have "ofr q X u t1" by (rule ofr_lframe[OF of lf]) (use fc in auto)
      then show ?thesis using P by blast
    qed
    done
  have C2: "ms_cref_vec_clear' nn 1 ∙ t1 ⦃Q'⦄"
    if "efd q u pp nn t1 ∧ sskeep q t t1 ∧ ofr q X u t1 ∧ cref.fp t1 nn = cref.fp t nn"
       "⋀r t2. efd q u pp nn t2 ⟹ sskeep q t t2 ⟹ ofr q X u t2 ⟹ Q' r t2" for t1 Q'
  proof -
    have e1: "efd q u nn pp t1" and k1: "sskeep q t t1" and o1: "ofr q X u t1"
      using that(1) efd_sym by blast+
    show ?thesis
      apply (rule runs_to_weaken[OF efd_clear[OF e1 k1]])
      subgoal premises P for r t2
      proof (rule that(2))
        show "efd q u pp nn t2" using P efd_sym by blast
        show "sskeep q t t2" using P by blast
        have lf: "lframe (cref.fp t1 nn) t1 t2" using P by blast
        show "ofr q X u t2" by (rule ofr_lframe[OF o1 lf]) (use that(1) fc in auto)
      qed
      done
  qed
  have FL: "solver_fail' (bp q) ∙ t2 ⦃Q'⦄"
    if "efd q u pp nn t2" "sskeep q t t2" "ofr q X u t2"
       "⋀r t3. r = Result 0 ⟹ otykD q u t3 ⟹ Dead t3 (bp q) ⟹ sskeep q t t3 ⟹ ofr q X u t3 ⟹ Q' r t3" for t2 Q'
  proof -
    have bs: "ptr_span (bp q) ⊆ sr.ssfp u q" using bp_span_sub[of q] sr.span_ssfp[of q u] by blast
    show ?thesis
      apply (rule runs_to_weaken[OF efd_fail[OF that(1,2)]])
      subgoal premises P for r t3
      proof -
        have lf: "lframe (ptr_span (bp q)) t2 t3" using P by blast
        have "ofr q X u t3" by (rule ofr_lframe[OF that(3) lf]) (use bs in blast)
        then show ?thesis using P that(4) by blast
      qed
      done
  qed
  show ?thesis
    unfolding el_fail_def
    supply C1[THEN runs_to_weaken, runs_to_vcg] C2[runs_to_vcg] FL[runs_to_vcg]
    by runs_to_vcg (blast dest: sskeep_sdisj)
qed


lemma el_ok_spec:
  fixes out cv :: "8 word ptr"
  assumes b: "elb q u pp nn cv" and f: "efr q u pp nn cv t"
    and cp: "cref.rep t pp P" and cn: "cref.rep t nn N"
    and dp: "cref.fp t pp ∩ sr.ssfp t q = {}" and dn: "cref.fp t nn ∩ sr.ssfp t q = {}"
    and r: "sr.simp_rep t q S" and sd: "sdisj q t"
    and dc: "ptr_span pp ∩ ptr_span cv = {}" "ptr_span nn ∩ ptr_span cv = {}"
    and rvu: "root_ptr_valid (heap_typing u) cv"
    and rvo: "root_ptr_valid (heap_typing u) out" and dout: "ptr_span out ∩ sr.ssfp u q = {}"
  shows "el_ok pp nn cv out ∙ t ⦃λr t'. r = Exn (Inl 1) ∧ sdisj q t' ∧ otyk q u t' ∧ IS_VALID(8 word) t' out ∧
     sr.simp_rep t' q S ∧ heap_w8 t' out = heap_w8 t cv ∧ ofr q (elX pp nn cv ∪ ptr_span out) u t'⦄"
proof -
  note C1 = efr_clear1[OF b f cp cn dp dn r sd dc(1)]
  have C2: "ms_cref_vec_clear' nn 1 ∙ t1 ⦃Q'⦄"
    if "efr q u pp nn cv t1 ∧ cref.rep t1 pp [] ∧ cref.rep t1 nn N ∧
     cref.fp t1 pp ∩ sr.ssfp t1 q = {} ∧ cref.fp t1 nn ∩ sr.ssfp t1 q = {} ∧ sr.simp_rep t1 q S ∧ sdisj q t1 ∧
     heap_w8 t1 cv = heap_w8 t cv"
       "⋀r t2. efr q u pp nn cv t2 ⟹ sr.simp_rep t2 q S ⟹ sdisj q t2 ⟹ heap_w8 t2 cv = heap_w8 t cv ⟹ Q' r t2"
    for t1 Q'
  proof -
    have b': "elb q u nn pp cv" using b elb_sym by blast
    have f': "efr q u nn pp cv t1" using that(1) efr_sym by blast
    show ?thesis
      by (rule runs_to_weaken[OF efr_clear1[OF b' f', of N "[]" S]]) (use that efr_sym dc(2) in auto)
  qed
  have nsb: "typ_uinfo_t TYPE(8 word) ≠ typ_uinfo_t TYPE(stack_byte)" by simp
  have V: "root_ptr_valid (heap_typing t2) out ∧ root_ptr_valid (heap_typing t2) cv ∧ ptr_span out ∩ sr.ssfp t2 q = {}"
    if "efr q u pp nn cv t2" for t2
  proof -
    note o = efr_otyk[OF that]
    have "∀a∈ptr_span out. heap_typing t2 a = heap_typing u a ∧ a ∉ sr.ssfp t2 q"
      using o ec_cell_ok[OF rvo nsb] dout by (auto simp: otyk_def)
    moreover have "∀a∈ptr_span cv. heap_typing t2 a = heap_typing u a" using that by (auto simp: efr_def tyeq_def)
    ultimately show ?thesis using root_ptr_valid_cong[OF rvo, of "heap_typing t2"]
        root_ptr_valid_cong[OF rvu, of "heap_typing t2"] by auto
  qed
  have W: "sdisj q (heap_w8_update (λa. a(out := a cv)) t2) ∧ otyk q u (heap_w8_update (λa. a(out := a cv)) t2) ∧
      IS_VALID(8 word) (heap_w8_update (λa. a(out := a cv)) t2) out ∧
      sr.simp_rep (heap_w8_update (λa. a(out := a cv)) t2) q S ∧
      heap_w8 (heap_w8_update (λa. a(out := a cv)) t2) out = heap_w8 t cv ∧
      ofr q (elX pp nn cv ∪ ptr_span out) u (heap_w8_update (λa. a(out := a cv)) t2)"
    if "efr q u pp nn cv t2" "sr.simp_rep t2 q S" "sdisj q t2" "heap_w8 t2 cv = heap_w8 t cv" for t2
  proof -
    let ?t = "heap_w8_update (λa. a(out := a cv)) t2"
    note v = V[OF that(1)]
    have fr: "lframe (ptr_span out) t2 ?t" by (rule lframe_heap_w8_upd0) simp
    have R: "sr.simp_rep ?t q S ∧ sr.ssfp ?t q = sr.ssfp t2 q" by (rule sr.simp_rep_frame[OF that(2) fr]) (use v in blast)
    have "otyk q u ?t" using efr_otyk[OF that(1)] R by (simp add: otyk_def)
    moreover have "sdisj q ?t" using that(3) by (simp add: sdisj_def)
    moreover have "IS_VALID(8 word) ?t out" using core.root_ptr_valid_ptr_valid[OF v[THEN conjunct1]] by simp
    moreover have "ofr q (elX pp nn cv ∪ ptr_span out) u ?t"
    proof -
      have o2: "ofr q (elX pp nn cv ∪ ptr_span out) u t2" by (rule ofr_mono[OF efr_ofr[OF that(1)]]) blast
      show ?thesis by (rule ofr_lframe[OF o2 fr]) blast
    qed
    ultimately show ?thesis using R that(4) by simp
  qed
  show ?thesis
    unfolding el_ok_def
    supply C1[THEN runs_to_weaken, runs_to_vcg] C2[runs_to_vcg]
    apply runs_to_vcg
         apply (all ‹(rule core.root_ptr_valid_ptr_valid, use V in blast)?›)
         apply (all ‹(drule (3) W, simp; fail)›)
    done
qed


lemma ev_cloop_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ whileLoop C (ev_cbody TYPE(8 word) list bs pp nn var) i ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ev_cbody_def
  supply skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma el_cs_facts:
  fixes cv :: "8 word ptr"
  assumes b: "elb q u pp nn cv" and ru: "sr.simp_rep u q ssx" and ku: "okeep q s0 u"
    and dj: "ptr_span pp ∩ ptr_span cv = {}" "ptr_span nn ∩ ptr_span cv = {}" and cvu: "heap_w8 u cv = 1"
    and C: "ev_cs q ssx u list L pp nn (elX pp nn cv) P N t" and sk: "sskeep q u t"
  shows "efr q u pp nn cv t ∧ okeep q s0 t ∧ cref.fp t pp ∩ ptr_span cv = {} ∧ cref.fp t nn ∩ ptr_span cv = {} ∧
         heap_w8 t cv = 1"
proof -
  have cp: "cref.rep t pp P" and cn: "cref.rep t nn N" and e: "sr.ssfp t q = sr.ssfp u q"
    and L: "ev_loc u pp nn (elX pp nn cv) t" using C unfolding ev_cs_def by blast+
  obtain B where B: "fresh_in u (ptr_span pp ∪ ptr_span nn) B" "lframe (ptr_span pp ∪ ptr_span nn ∪ B) u t"
      "cref.blk t pp ∪ cref.blk t nn ⊆ B"
    using L unfolding ev_loc_def by blast
  have fd: "cref.fp t pp ∩ cref.fp t nn = {}" and ty: "tyeq (elX pp nn cv) u t" using L by (simp_all add: ev_loc_def)
  have g: "ev_gen q u pp nn (elX pp nn cv) t" by (rule ev_loc_gen[OF L cp cn e]) blast
  have f: "efr q u pp nn cv t" using g ty fd by (simp add: efr_def)
  have cB: "ptr_span cv ∩ (ptr_span pp ∪ ptr_span nn ∪ B) = {}"
    using dj B(1) b by (fastforce simp: fresh_in_def elb_def)
  have w: "heap_w8 t cv = 1" using ev_lframe_w8[OF B(2) cB] cvu by simp
  have dc: "cref.fp t pp ∩ ptr_span cv = {}" "cref.fp t nn ∩ ptr_span cv = {}"
    using dj B(3) cB by (auto simp: cref.fp_def)
  have so: "(ptr_span pp ∪ ptr_span nn ∪ B) ∩ ptr_span (socc q) = {}"
    using socc_ssfp[OF ru] sr.simp_rep_typed[OF ru] B(1) b by (fastforce simp: fresh_in_def elb_def)
  have k: "okeep q s0 t" by (rule okeep_frame[OF ku sskeep_sdisj[OF sk] B(2) so])
  show ?thesis using f k dc w by blast
qed

theorem el_body_spec:
  fixes s0 :: lifted_globals and cv out :: "8 word ptr"
  assumes OH: "ocp_hyp q" and RF: "rmf_hyp q" and BH: "bsubw_hyp q H F" and BF: "bsubf_hyp q H F"
    and ed: "elim_fn_distinct"
    and E: "einv H F ss" and okk: "ok (sb ss)"
    and v: "v < nv (sb ss)" "v ∉ selim ss" "v ∉ sfroz ss" "ass (sb ss) ! v = 2"
    and wx: "simp_wf_full H F R X Z ssx" and xx: "ssx = ss ∨ ssx = clean_occ_eff ss v"
    and nd: "¬ snd (s_occ ssx ! v)"
    and L_def: "L = fst (s_occ ssx ! v)"
    and b: "elb q u pp nn cv" and rvu: "root_ptr_valid (heap_typing u) cv"
    and ru: "sr.simp_rep u q ssx" and ku: "okeep q s0 u" and lst: "list = oref s0 (socc q) v"
    and cpu: "cref.rep u pp []" "cref.rep u nn []" and bu: "cref.blk u pp = {}" "cref.blk u nn = {}"
    and dj: "ptr_span pp ∩ ptr_span nn = {}" "ptr_span pp ∩ ptr_span cv = {}" "ptr_span nn ∩ ptr_span cv = {}"
    and cvu: "heap_w8 u cv = 1"
    and rvo: "root_ptr_valid (heap_typing u) out" and dout: "ptr_span out ∩ sr.ssfp u q = {}"
  shows "el_body q (bp q) (int v) out list pp nn cv ∙ u ⦃λr t. (sdisj q t ∧
     ((r = Result (1::8 word) ∧ otyk q u t ∧ IS_VALID(8 word) t out ∧
       (∃ss'. sr.simp_rep t q ss' ∧ elo H F v ss ss' (heap_w8 t out))) ∨
      (r = Result 0 ∧ otykD q u t ∧ Dead t (bp q)))) ∧ ofr q (elX pp nn cv ∪ ptr_span out) u t⦄"
proof -
  have eb: "ebase H F ss" using E by (simp add: einv_def)
  have us: "s_use_simp ss" using eb by (simp_all add: ebase_def)
  have sbx: "sb ssx = sb ss" and usx: "s_use_simp ssx"
    using xx us by (auto simp: clean_occ_eff_def)
  note Dx = simp_wf_fullD[OF wx]
  have okx: "ok (sb ssx)" using sbx okk by simp
  have vx: "v < nv (sb ssx)" "ass (sb ssx) ! v = 2" using v sbx by simp_all
  have lx: "length (s_occ ssx) = nv (sb ssx)"
    by (rule occ_ext_lenD[OF simp_wf_occD(3)[OF Dx(1) usx] simp_wf_occD(4)[OF Dx(1) usx]])
  have W0x: "W0 (sb ssx)" by (rule swfD(1)[OF Dx(3)])
  have v30: "int v < 2^30" using W0x vx(1) by (simp add: W0_def ms_int_max_def)
  note LF = el_list_facts[OF wx usx okx vx nd L_def]
  have aw: "arena_wf' (ar (sb ssx))" by (rule simp_wf_occ_arena_wf[OF Dx(1)])
  have Lok: "∀r∈set L. r ∈ arefs (ar (sb ssx)) ∧ (∀l∈set (clits (sb ssx) r). 0 ≤ l)" using LF(2,6) by blast
  have v2: "0 ≤ int v" "2 * int v ≤ INT_MAX" using v30 by (simp_all add: INT_MAX_def)
  have vl: "v < length (s_occ ssx)" using lx vx by simp
  have od: "odata u (socc q) = odata s0 (socc q)" using ku by (simp add: okeep_def)
  have lu: "list = oref u (socc q) v" using lst od by simp
  have Lr: "cref.rep u list L" using oref_entry[OF ru od vl] lst L_def by simp
  have Lf: "cref.fp u list ⊆ sr.ssfp u q" using oref_ssfp[OF ru vl] lu by simp
  have ty: "∀x∈elX pp nn cv. fst (heap_typing u x)" using b by (simp add: elb_def)
  have C0: "ev_cs q ssx u list L pp nn (elX pp nn cv) [] [] u"
    unfolding ev_cs_def using ru Lr Lf cpu ev_loc_init[OF bu dj(1) ty] b bu
    by (auto simp: elb_def cref.fp_def)
  note CL = runs_to_partial_runs_to_fuse[OF ev_cloop_sk[OF sskeep_refl[OF okeep_sdisj[OF ku]]]
              ev_classify[OF C0 aw Lok v2]]
  define P where "P = filter (λr. 2 * int v ∈ set (clits (sb ssx) r)) L"
  define N where "N = filter (λr. 2 * int v ∉ set (clits (sb ssx) r)) L"
  show ?thesis
    unfolding el_body_eq
    supply CL[THEN runs_to_weaken, runs_to_vcg]
    apply runs_to_vcg
    subgoal by (rule cref.rep_valid[OF Lr])
    subgoal for t using cref.rep_valid unfolding ev_cs_def by blast
    subgoal premises p0 for t
    proof -
      have C1: "ev_cs q ssx u list L pp nn (elX pp nn cv) P N t" using p0(2) by (simp add: P_def N_def)
      note CF = el_cs_facts[OF b ru ku dj(2,3) cvu C1 p0(1)]
      have r1: "sr.simp_rep t q ssx" and cp1: "cref.rep t pp P" and cn1: "cref.rep t nn N"
        and dp1: "cref.fp t pp ∩ sr.ssfp t q = {}" and dn1: "cref.fp t nn ∩ sr.ssfp t q = {}"
        using C1 unfolding ev_cs_def by blast+
      show ?thesis
      apply (rule runs_to_weaken[OF el_rest_spec[OF OH RF BH BF ed E okk v wx xx nd L_def P_def N_def b rvu
            CF[THEN conjunct1] r1 CF[THEN conjunct2, THEN conjunct1] lst cp1 cn1 dp1 dn1
            CF[THEN conjunct2, THEN conjunct2, THEN conjunct1] CF[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
            CF[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]]])
      subgoal premises p for r t'
      proof -
        have f: "efr q u pp nn cv t'" and sd: "sdisj q t'" using p(1) unfolding erp_def by blast+
        have ofe: "ofr q (elX pp nn cv ∪ ptr_span out) u t'" by (rule ofr_mono[OF efr_ofr[OF f]]) blast
        have fce: "∀x∈cref.fp t' pp ∪ cref.fp t' nn. x ∈ sr.ssfp u q ∨ x ∈ elX pp nn cv ∪ ptr_span out ∨
               ¬ fst (heap_typing u x) ∨ x ∈ stack_free (heap_typing u)" using efr_fc[OF b f] by blast
        obtain P' N' where cp: "cref.rep t' pp P'" and cn: "cref.rep t' nn N'"
          and dp: "cref.fp t' pp ∩ sr.ssfp t' q = {}" and dn: "cref.fp t' nn ∩ sr.ssfp t' q = {}"
          using p(1) unfolding erp_def by blast
        show ?thesis
        proof (cases "r = Exn (Inl (Inr ()))")
          case True
          obtain cs where rs: "solver_rep t' (bp q) cs" using p(1) True unfolding erp_def by auto
          note FL = el_fail_spec[OF efr_efd[OF b f cp cn dp dn rs] sd ofe fce]
          show ?thesis unfolding True by simp (rule runs_to_weaken[OF FL]; auto)
        next
          case False
          have rr: "r = Result () ∨ r = Exn (Inr ())" and
            ex: "∃ss'. sr.simp_rep t' q ss' ∧ elo H F v ss ss' (heap_w8 t' cv)"
            using p(1) False unfolding erp_def by blast+
          obtain S where rS: "sr.simp_rep t' q S" and eS: "elo H F v ss S (heap_w8 t' cv)" using ex by blast
          have U: "unnest_exn r = Result ()" using rr by auto
          note K = el_ok_spec[OF b f cp cn dp dn rS sd dj(2,3) rvu rvo dout]
          show ?thesis unfolding U by simp (rule runs_to_weaken[OF K]; use eS in auto)
        qed
      qed
      done
    qed
    subgoal premises p for t P' N'
    proof -
      have C1: "ev_cs q ssx u list L pp nn (elX pp nn cv) P' N' t" using p(2) by simp
      note CF = el_cs_facts[OF b ru ku dj(2,3) cvu C1 p(1)]
      have cp: "cref.rep t pp P'" and cn: "cref.rep t nn N'" and r: "sr.simp_rep t q ssx"
        and dp: "cref.fp t pp ∩ sr.ssfp t q = {}" and dn: "cref.fp t nn ∩ sr.ssfp t q = {}"
        using C1 unfolding ev_cs_def by blast+
      have ofe: "ofr q (elX pp nn cv ∪ ptr_span out) u t" by (rule ofr_mono[OF efr_ofr[OF CF[THEN conjunct1]]]) blast
      have fce: "∀x∈cref.fp t pp ∪ cref.fp t nn. x ∈ sr.ssfp u q ∨ x ∈ elX pp nn cv ∪ ptr_span out ∨
               ¬ fst (heap_typing u x) ∨ x ∈ stack_free (heap_typing u)" using efr_fc[OF b CF[THEN conjunct1]] by blast
      note FL = el_fail_spec[OF efr_efd[OF b CF[THEN conjunct1] cp cn dp dn sr.simp_rep_base[OF r]] sskeep_sdisj[OF p(1)] ofe fce]
      show ?thesis by (rule runs_to_weaken[OF FL]) auto
    qed
    done
qed

end
