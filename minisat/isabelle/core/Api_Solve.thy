(* SIMP_PLAN WP7 (solve wrappers): total C-level specifications of all six solve
   wrappers of c/minisat_api.c (lines 187-220):
     - ms_solver_solve_limited_source
     - ms_solver_solve_bool
     - ms_solver_solve_literals
     - ms_simp_solve_limited_source  (einv + core_global_addresses cinv _full)
     - ms_simp_solve_bool            (einv + core_global_addresses cinv _full)
     - ms_simp_solve_literals        (einv + core_global_addresses cinv _full)

   Every specification is a total runs_to statement (no guard failure, full
   termination) keeping error exits (Result 0, Dead / sr.simp_rep), UNKNOWN
   (SR_Undef / MsLbool_C 2), SAT (SR_True / MsLbool_C 0), and UNSAT
   (SR_False / MsLbool_C 1) distinct. *)
theory Api_Solve
  imports Simp_Top2 Api_Add
begin

section ‹Budgets, invariants and lifted-Boolean equality›

abbreviation b_off :: "cst ⇒ cst" where
  "b_off cs ≡ cs⦇ctr := (ctr cs)⦇propagation_budget := -1, conflict_budget := -1⦈⦈"

lemma API_ctr: "API F0 cs ⟹ API F0 (cs⦇ctr := (ctr cs)⦇propagation_budget := a, conflict_budget := b⦈⦈)"
proof -
  assume a: "API F0 cs"
  let ?c = "cs⦇ctr := (ctr cs)⦇propagation_budget := a, conflict_budget := b⦈⦈"
  have wf: "solver_wf cs" using a by (simp add: API_def)
  have "solver_wf ?c"
    by (rule wf_frame[OF wf]) (use solver_wfD(9)[OF wf] in ‹simp_all add: W8_def›)
  moreover have "AINV F0 ?c" using a AINV_cong[OF alpha_cong, of ?c cs] by (simp add: API_def)
  moreover have "DC ?c" using a by (simp add: API_def DC_def clits_def cl_def)
  ultimately show ?thesis using a by (simp add: API_def)
qed

lemma swf_ctr:
  assumes w: "swf H R X Z cs"
  shows "swf H R X Z (cs⦇ctr := (ctr cs)⦇propagation_budget := a, conflict_budget := b⦈⦈)"
  by (rule swf_frame[OF w]) (use swfD(10)[OF w] in ‹simp_all add: W8_def›)

lemma einv_ctr:
  assumes "einv H F ss"
  shows "einv H F (ss⦇sb := (sb ss)⦇ctr := (ctr (sb ss))⦇propagation_budget := a, conflict_budget := b⦈⦈⦈)"
proof -
  let ?b = "(sb ss)⦇ctr := (ctr (sb ss))⦇propagation_budget := a, conflict_budget := b⦈⦈"
  let ?s = "ss⦇sb := ?b⦈"
  obtain R X Z where w2: "simp_wf_full2 H F R X Z ss" using assms unfolding einv_def ebase_def by blast
  have w1: "simp_wf_full H F R X Z ss" and qn: "qnt ss" using w2 by (simp_all add: simp_wf_full2_def)
  have w0: "simp_wf_occ H F R X Z ss" and ls: "simp_lens ss" using w1 by (simp_all add: simp_wf_full_def)
  have sw: "swf H R X Z ?b" by (rule swf_ctr[OF simp_wf_occD(2)[OF w0]])
  have al: "α ?b = α (sb ss)" by (rule alpha_cong) simp_all
  have si: "simp_inv F ?s"
    using simp_wfD(2)[OF simp_wf_occD(1)[OF w0]]
    by (simp add: simp_inv_def scur_def slive_def[abs_def] clits_def[abs_def] cl_def[abs_def]
          al sv_def selim_def sfroz_def sdec_def occ_inv_def queue_ok_def)
  have swf_s: "simp_wf H F R X Z ?s"
    using simp_wf_occD(1)[OF w0] sw si by (simp add: simp_wf_def)
  have ox: "s_use_simp ?s ⟶ occ_ext X ?s"
    using simp_wf_occD(3)[OF w0] by (simp add: occ_ext_def)
  have slk: "slen_ok ?s" using simp_wf_occD(5)[OF w0] by (simp add: slen_ok_def)
  have w0': "simp_wf_occ H F R X Z ?s"
    using swf_s slk ox by (simp add: simp_wf_occ_def)
  have w2': "simp_wf_full2 H F R X Z ?s"
    using w0' ls qn by (simp add: simp_wf_full2_def simp_wf_full_def simp_lens_def qnt_def)
  have eb: "ebfree (s_subsumption_lim ?s) (nat (s_bwd_assigns ?s)) ?s"
    using assms by (simp add: einv_def ebfree_def slcl_def slive_def[abs_def] clits_def cl_def)
  show ?thesis
    using assms w2' eb by (auto simp: einv_def ebase_def sdc_def selim_def)
qed

lemma budget_off_sstep:
  assumes "sfp t p = sfp s p" "lframe (ptr_span p) s t"
  shows "sstep s p {} t"
  unfolding sstep_def
  by (rule exI[of _ "{}"]) (use assms span_sfp[of p s] lframe_mono in ‹auto simp: sfresh_def›)

lemma lbool_eq_sres_enc:
  "ms_lbool_equal' (sres_enc res) (MsLbool_C 0) = (if res = SR_True then 1 else 0)"
  by (cases res) (simp_all add: ms_lbool_equal'_spec lbool_eq_def)

lemma lbool_eq_true_val:
  assumes "MsLbool_C.value_C v ∈ {0, 1, 2}"
  shows "ms_lbool_equal' v (MsLbool_C 0) = (if MsLbool_C.value_C v = 0 then 1 else 0)"
  using assms by (cases v; auto simp: ms_lbool_equal'_spec lbool_eq_def)

section ‹Core solver wrappers›

lemma runs_to_post_imp:
  assumes "f ∙ s ⦃P⦄" and "⋀r t. P r t ⟹ Q r t"
  shows "f ∙ s ⦃Q⦄"
  using assms by (rule runs_to_weaken)

lemma xloc_sloc: "xloc s p X ⟹ sloc s p X"
  by (simp add: xloc_def sloc_def)

theorem ms_solver_solve_limited_source'_spec:
  assumes rep: "solver_rep s p cs" and api: "API F0 cs" and al: "length A < 2^30"
    and av: "int.rep s av (map word_of_int A)" "irange A"
    and dis: "int.fp s av ∩ int.fp s (ivp p IAssumptions) = {}"
    and xo: "xloc s p (ptr_span out)" and rvo: "root_ptr_valid (heap_typing s) out"
  shows "ms_solver_solve_limited_source' p av out ∙ s ⦃λr t. sstep s p (ptr_span out) t ∧ solveR F0 A p out r t⦄"
proof -
  have ne: "av ≠ PTR(MsIntVec_C) &(p→[''assumptions_C''])"
    using dis mem_type_self[of av] by (auto simp: int.fp_def)
  show ?thesis
    unfolding ms_solver_solve_limited_source'_def
    apply runs_to_vcg
    subgoal by (rule solver_rep_valid[OF rep])
    using ne apply simp
    by (rule ms_solver_solve_limited'_spec_full[OF rep api al av dis xo rvo])
qed

lemma ms_solver_solve_limited'_spec_ty:
  assumes rep: "solver_rep s p cs" and api: "API F0 cs" and al: "length A < 2^30"
    and av: "int.rep s av (map word_of_int A)" "irange A"
    and dis: "int.fp s av ∩ int.fp s (ivp p IAssumptions) = {}"
    and xo: "xloc s p (ptr_span out)" and rvo: "root_ptr_valid (heap_typing s) out"
  shows "ms_solver_solve_limited' p av out ∙ s ⦃λr t. sstep s p (ptr_span out) t ∧
            (∀x∈ptr_span out. heap_typing t x = heap_typing s x) ∧ solveR F0 A p out r t⦄"
proof -
  have nf: "¬ failed cs" using api by (simp add: API_def solver_wf_def W0_def)
  have eq: "iupd IAssumptions (λ_. map sint (map word_of_int A :: 32 word list)) cs = cs⦇asm := A⦈"
    using map_sint_woi[OF av(2)] by (simp add: comp_def)
  have SOLVE: "ms_solver_solve' p out ∙ t ⦃λr t'. sstep s p (ptr_span out) t' ∧
      (∀x∈ptr_span out. heap_typing t' x = heap_typing s x) ∧ solveR F0 A p out r t'⦄"
    if r1: "solver_rep t p (cs⦇asm := A⦈)" and s1: "sstep s p {} t" for t
  proof -
    have ty: "∀x∈ptr_span out. heap_typing t x = heap_typing s x" by (rule sstep_xloc_ty[OF s1 xo])
    have xo1: "xloc t p (ptr_span out)" by (rule xloc_step[OF s1 xo ty])
    have rvo1: "root_ptr_valid (heap_typing t) out" by (rule root_ptr_valid_ty[OF rvo]) (use ty in simp)
    have al': "length (asm (cs⦇asm := A⦈)) < 2^30" using al by simp
    show ?thesis
      apply (rule runs_to_weaken[OF ms_solver_solve'_spec0[OF r1 API_API0[OF API_asm[OF api]] al' xo1 rvo1]])
      using ty sstep_trans[OF s1] by simp_all
  qed
  define G where "G = (λ(r :: (unit, 8 word) exception_or_result) t.
    sstep s p (ptr_span out) t ∧ (∀x∈ptr_span out. heap_typing t x = heap_typing s x) ∧ solveR F0 A p out r t)"
  show ?thesis
    apply (rule runs_to_post_imp[where P="G"])
     apply (unfold ms_solver_solve_limited'_def)
     supply runs_to_weaken[OF ms_vec_copy'_solver[OF rep _ _ av(1) dis, simplified], runs_to_vcg]
       runs_to_weaken[OF solver_fail'_solver[OF rep, where X="{}"], runs_to_vcg]
     apply runs_to_vcg
        apply (rule solver_rep_valid[OF rep])
       subgoal using solver_failed_read[OF rep] nf by simp
      subgoal premises P for t unfolding G_def by (rule SOLVE) (use P eq in simp_all)
     subgoal premises P for t
     proof -
       have st: "sstep s p {} t" and dd: "Dead t p" using P by simp_all
       have st': "sstep s p (ptr_span out) t" by (rule sstep_mono[OF st]) simp
       have ty: "∀x∈ptr_span out. heap_typing t x = heap_typing s x" by (rule sstep_xloc_ty[OF st xo])
       show ?thesis using st' ty dd by (simp add: G_def solveR_def)
     qed
    subgoal by (simp add: G_def)
    done
qed

lemma ms_solver_solve_limited_source'_spec_ty:
  assumes rep: "solver_rep s p cs" and api: "API F0 cs" and al: "length A < 2^30"
    and av: "int.rep s av (map word_of_int A)" "irange A"
    and dis: "int.fp s av ∩ int.fp s (ivp p IAssumptions) = {}"
    and xo: "xloc s p (ptr_span out)" and rvo: "root_ptr_valid (heap_typing s) out"
  shows "ms_solver_solve_limited_source' p av out ∙ s ⦃λr t. sstep s p (ptr_span out) t ∧
            (∀x∈ptr_span out. heap_typing t x = heap_typing s x) ∧ solveR F0 A p out r t⦄"
proof -
  have ne: "av ≠ PTR(MsIntVec_C) &(p→[''assumptions_C''])"
    using dis mem_type_self[of av] by (auto simp: int.fp_def)
  show ?thesis
    unfolding ms_solver_solve_limited_source'_def
    apply runs_to_vcg
    subgoal by (rule solver_rep_valid[OF rep])
    using ne apply simp
    by (rule ms_solver_solve_limited'_spec_ty[OF rep api al av dis xo rvo])
qed

definition solve_boolR :: "formula ⇒ lit list ⇒ MsSolver_C ptr ⇒ 8 word ptr ⇒
    (unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "solve_boolR F0 A p out r t ≡
     (r = Result 0 ∧ Dead t p) ∨
     (r = Result 1 ∧ (∃c' res. solver_rep t p c' ∧ solve_post F0 A res c' ∧
        heap_w8 t out = (if res = SR_True then 1 else 0)))"

lemma sstep_out_keep:
  fixes out :: "8 word ptr"
  assumes st: "sstep s p Y t" and xo: "xloc s p (ptr_span out)" and ro: "root_ptr_valid (heap_typing s) out"
    and dj: "ptr_span out ∩ Y = {}"
  shows "xloc t p (ptr_span out) ∧ root_ptr_valid (heap_typing t) out ∧ IS_VALID(8 word) t out"
proof -
  obtain B where b: "sfresh s (sfp s p) B" "lframe (sfp s p ∪ B ∪ Y) s t" "sfp t p ⊆ sfp s p ∪ B"
    using st by (auto simp: sstep_def)
  have ok: "∀x∈ptr_span out. x ∉ sfp s p ∧ fst (heap_typing s x) ∧ x ∉ stack_free (heap_typing s)"
    using xo by (auto simp: xloc_def)
  have dB: "ptr_span out ∩ B = {}" using b(1) ok by (auto simp: sfresh_def)
  have dA: "ptr_span out ∩ (sfp s p ∪ B ∪ Y) = {}" using ok dB dj by blast
  have ty: "∀x∈ptr_span out. heap_typing t x = heap_typing s x"
    using lframe_typing_out[OF b(2)] dA by blast
  have rt: "root_ptr_valid (heap_typing t) out" by (rule root_ptr_valid_cong[OF ro]) (use ty in simp)
  have xt: "xloc t p (ptr_span out)"
    using ok ty b(3) dB stack_free_pt[of _ "heap_typing t" "heap_typing s"] by (auto simp: xloc_def)
  show ?thesis using xt rt core.root_ptr_valid_ptr_valid[OF rt] by blast
qed

lemma core_sstep_stack_release:
  fixes rp :: "MsLbool_C ptr"
  assumes al1: "(rp, d) ∈ stack_allocs 1 𝒮 TYPE(MsLbool_C) (heap_typing u)"
    and ru: "solver_rep u p csu"
    and st: "sstep (heap_MsLbool_C.stack_ptr_acquire 1 vs rp d u) p (ptr_span rp ∪ Y) t"
    and tyr: "∀x∈ptr_span rp. heap_typing t x = d x"
    and exd: "Dead t p ∨ (∃c. solver_rep t p c)"
    and dy: "Y ∩ ptr_span rp = {}"
  shows "root_ptr_valid (heap_typing t) rp ∧
         lframe (ptr_span rp) t (heap_MsLbool_C.stack_ptr_release 1 rp t) ∧
         ptr_span rp ∩ sfp t p = {} ∧
         sstep u p Y (heap_MsLbool_C.stack_ptr_release 1 rp t)"
proof -
  let ?s1 = "heap_MsLbool_C.stack_ptr_acquire 1 vs rp d u"
  let ?T = "heap_MsLbool_C.stack_ptr_release 1 rp t"
  note sfa = stack_alloc_facts[OF al1]
  have A1: "lframe (ptr_span rp) u ?s1" "heap_typing ?s1 = d"
    using lbool_stack_acquire[OF al1, of vs] by simp_all
  have d0: "ptr_span rp ∩ sfp u p = {}" using solver_rep_stack_disj[OF ru] sfa(2) by blast
  have r1: "solver_rep ?s1 p csu ∧ sfp ?s1 p = sfp u p" by (rule solver_rep_frame[OF ru A1(1) d0])
  have rvt: "root_ptr_valid (heap_typing t) rp"
    by (rule root_ptr_valid_cong[OF sfa(3)]) (use tyr in simp)
  have frT: "lframe (ptr_span rp) t ?T" by (rule lbool_stack_release_local[OF al1 tyr])
  obtain ct where rct: "solver_rep t p ct" using exd by (auto simp: Dead_def)
  have nsb: "typ_uinfo_t TYPE(MsLbool_C) ≠ typ_uinfo_t TYPE(stack_byte)" by simp
  have rv1: "root_ptr_valid (heap_typing ?s1) rp" using sfa(3) A1(2) by simp
  have ok1: "∀x∈ptr_span rp. fst (heap_typing ?s1 x) ∧ x ∉ stack_free (heap_typing ?s1)"
    using ec_cell_ok[OF rv1 nsb] by blast
  obtain B where b: "sfresh ?s1 (sfp ?s1 p) B" "lframe (sfp ?s1 p ∪ B ∪ (ptr_span rp ∪ Y)) ?s1 t"
      "sfp t p ⊆ sfp ?s1 p ∪ B"
    using st by (auto simp: sstep_def)
  have drB: "ptr_span rp ∩ B = {}" using b(1) ok1 d0 r1 by (auto simp: sfresh_def)
  have dt: "ptr_span rp ∩ sfp t p = {}" using b(3) r1 d0 drB by blast
  have sfpT: "sfp ?T p = sfp t p" using solver_rep_frame[OF rct frT dt] by simp
  have stT: "sstep u p Y ?T"
    unfolding sstep_def
  proof (intro exI[of _ "B ∪ ptr_span rp"] conjI)
    have sf_u: "sfresh u (sfp u p) B"
      unfolding sfresh_def
    proof (intro ballI)
      fix a assume aB: "a ∈ B"
      show "a ∈ sfp u p ∨ ¬ fst (heap_typing u a) ∨ a ∈ stack_free (heap_typing u)"
      proof (cases "a ∈ sfp u p")
        case True then show ?thesis by simp
      next
        case False
        have ar: "a ∉ ptr_span rp" using aB drB by blast
        have ty: "heap_typing ?s1 a = heap_typing u a" using lframe_typing_out[OF A1(1)] ar by blast
        have "¬ fst (heap_typing ?s1 a) ∨ a ∈ stack_free (heap_typing ?s1)"
          using b(1) aB False r1 by (auto simp: sfresh_def)
        then show ?thesis
        proof (elim disjE)
          assume "¬ fst (heap_typing ?s1 a)" then show ?thesis using ty by simp
        next
          assume "a ∈ stack_free (heap_typing ?s1)"
          then show ?thesis using stack_free_pt[of a "heap_typing ?s1" "heap_typing u"] ty by simp
        qed
      qed
    qed
    show "sfresh u (sfp u p) (B ∪ ptr_span rp)"
      using sf_u sfa(2) d0 by (auto simp: sfresh_def)
    have f1: "lframe (sfp u p ∪ (B ∪ ptr_span rp) ∪ Y) u ?s1"
      by (rule lframe_mono[OF A1(1)]) blast
    have f2: "lframe (sfp u p ∪ (B ∪ ptr_span rp) ∪ Y) ?s1 t"
      by (rule lframe_mono[OF b(2)]) (use r1 in blast)
    have f3: "lframe (sfp u p ∪ (B ∪ ptr_span rp) ∪ Y) t ?T"
      by (rule lframe_mono[OF frT]) blast
    show "lframe (sfp u p ∪ (B ∪ ptr_span rp) ∪ Y) u ?T"
      by (rule lframe_mono[OF lframe_trans[OF lframe_trans[OF f1 f2] f3]]) blast
    show "sfp ?T p ⊆ sfp u p ∪ (B ∪ ptr_span rp)" using sfpT b(3) r1 by blast
  qed
  show ?thesis using rvt frT dt stT by simp
qed

lemma sstep_lframe_ext:
  assumes "sstep s p X t" "lframe Y t u" "sfp u p ⊆ sfp t p"
  shows "sstep s p (X ∪ Y) u"
proof -
  obtain B where b: "sfresh s (sfp s p) B" "lframe (sfp s p ∪ B ∪ X) s t" "sfp t p ⊆ sfp s p ∪ B"
    using assms(1) by (auto simp: sstep_def)
  have "lframe (sfp s p ∪ B ∪ (X ∪ Y)) s u"
    by (rule lframe_mono[OF lframe_trans[OF b(2) assms(2)]]) blast
  then show ?thesis unfolding sstep_def using b(1,3) assms(3) by blast
qed

theorem ms_solver_solve_bool'_spec:
  assumes rep: "solver_rep s p cs" and api: "API F0 cs" and al: "length A < 2^30"
    and av: "int.rep s av (map word_of_int A)" "irange A"
    and xa: "xloc s p (int.fp s av)"
    and xo: "xloc s p (ptr_span out)" and rvo: "root_ptr_valid (heap_typing s) out"
  shows "ms_solver_solve_bool' p av out ∙ s ⦃λr t. sstep s p (ptr_span out) t ∧ solve_boolR F0 A p out r t⦄"
  unfolding ms_solver_solve_bool'_def
  apply (rule MsLbool_C.runs_to_guard_with_fresh_stack_ptr)
  subgoal premises PA for d rp vs
  proof -
    let ?s1 = "heap_MsLbool_C.stack_ptr_acquire 1 vs rp d s"
    let ?rel = "heap_MsLbool_C.stack_ptr_release 1 rp"
    have al1: "(rp, d) ∈ stack_allocs 1 𝒮 TYPE(MsLbool_C) (heap_typing s)" using PA by simp
    note sfa = stack_alloc_facts[OF al1]
    have nf: "¬ failed cs" using api by (simp add: API_def solver_wf_def W0_def)
    have A1: "lframe (ptr_span rp) s ?s1" "heap_typing ?s1 = d"
      using lbool_stack_acquire[OF al1, of vs] by simp_all
    have d0: "ptr_span rp ∩ sfp s p = {}" using solver_rep_stack_disj[OF rep] sfa(2) by blast
    have r1: "solver_rep ?s1 p cs ∧ sfp ?s1 p = sfp s p" by (rule solver_rep_frame[OF rep A1(1) d0])
    have rv1: "root_ptr_valid (heap_typing ?s1) rp" using sfa(3) A1(2) by simp
    have nsb: "typ_uinfo_t TYPE(MsLbool_C) ≠ typ_uinfo_t TYPE(stack_byte)" by simp
    have xrp1: "xloc ?s1 p (ptr_span rp)"
      using ec_cell_ok[OF rv1 nsb] d0 r1 by (auto simp: xloc_def)
    have dor: "ptr_span out ∩ ptr_span rp = {}"
      by (rule disj_stack_free[OF xloc_not_sf[OF xo]]) (use sfa(2) in simp)
    have dar: "ptr_span rp ∩ int.fp s av = {}"
      using disj_stack_free[OF xloc_not_sf[OF xa]] sfa(2) by blast
    have dap: "ptr_span p ∩ int.fp s av = {}"
      using xa span_sfp[of p s] by (auto simp: xloc_def)
    have av1: "int.rep ?s1 av (map word_of_int A) ∧ int.fp ?s1 av = int.fp s av"
      using int.rep_frame[OF av(1) A1(1)] dar by blast
    have xo1: "xloc ?s1 p (ptr_span out) ∧ (∀x∈ptr_span out. heap_typing ?s1 x = heap_typing s x)"
      by (rule xloc_frame[OF xo A1(1) dor conjunct2[OF r1]])
    have rvo1: "root_ptr_valid (heap_typing ?s1) out"
      by (rule root_ptr_valid_ty[OF rvo]) (use xo1 in simp)
    have BO: "ms_solver_budget_off' p ∙ ?s1 ⦃Q⦄"
      if "⋀s2. sfp s2 p = sfp ?s1 p ⟹ lframe (ptr_span p) ?s1 s2 ⟹ solver_rep s2 p (b_off cs) ⟹ Q (Result 1) s2"
      for Q :: "(unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool"
      by (rule runs_to_weaken[OF ms_solver_budget_off'_spec[OF conjunct1[OF r1]]]) (use nf that in auto)
    have SLS: "ms_solver_solve_limited_source' p av rp ∙ s2 ⦃Q⦄"
      if b2: "sfp s2 p = sfp ?s1 p" "lframe (ptr_span p) ?s1 s2" "solver_rep s2 p (b_off cs)"
        and D: "⋀s3. sstep ?s1 p (ptr_span rp ∪ ptr_span out) s3 ⟹ (∀x∈ptr_span rp. heap_typing s3 x = d x) ⟹
                  Dead s3 p ⟹ Q (Result 0) s3"
        and O: "⋀s3 c' res. sstep ?s1 p (ptr_span rp) s3 ⟹ (∀x∈ptr_span rp. heap_typing s3 x = d x) ⟹
                  IS_VALID(MsLbool_C) s3 rp ⟹ IS_VALID(8 word) s3 out ⟹ xloc s3 p (ptr_span out) ⟹
                  solver_rep s3 p c' ⟹ solve_post F0 A res c' ⟹ heap_MsLbool_C s3 rp = sres_enc res ⟹ Q (Result 1) s3"
      for s2 and Q :: "(unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool"
    proof -
      have st12: "sstep ?s1 p {} s2" by (rule budget_off_sstep[OF b2(1,2)])
      have dpr: "ptr_span p ∩ ptr_span rp = {}" using xrp1 span_sfp[of p ?s1] by (auto simp: xloc_def)
      have tyr2: "∀x∈ptr_span rp. heap_typing s2 x = heap_typing ?s1 x"
        using lframe_typing_out[OF b2(2)] dpr by blast
      have rv2: "root_ptr_valid (heap_typing s2) rp" by (rule root_ptr_valid_cong[OF rv1]) (use tyr2 in simp)
      have xrp2: "xloc s2 p (ptr_span rp)" by (rule xloc_step[OF st12 xrp1 tyr2])
      have O2: "xloc s2 p (ptr_span out) ∧ root_ptr_valid (heap_typing s2) out ∧ IS_VALID(8 word) s2 out"
        by (rule sstep_out_keep[OF st12 conjunct1[OF xo1] rvo1]) simp
      have av2: "int.rep s2 av (map word_of_int A) ∧ int.fp s2 av = int.fp ?s1 av"
        using int.rep_frame[OF conjunct1[OF av1] b2(2)] av1 dap by blast
      have dis2: "int.fp s2 av ∩ int.fp s2 (ivp p IAssumptions) = {}"
        using xa av1 av2 r1 b2(1) cfp_sfp[of s2 p "CI IAssumptions"] by (auto simp: xloc_def)
      note M = ms_solver_solve_limited_source'_spec_ty[OF b2(3) API_ctr[OF api] al conjunct1[OF av2] av(2) dis2 xrp2 rv2]
      show ?thesis
      proof (rule runs_to_weaken[OF M])
        fix r3 :: "(unit, 8 word) exception_or_result" and s3
        assume PS: "sstep s2 p (ptr_span rp) s3 ∧ (∀x∈ptr_span rp. heap_typing s3 x = heap_typing s2 x) ∧
                    solveR F0 A p rp r3 s3"
        have ty3: "∀x∈ptr_span rp. heap_typing s3 x = d x" using PS tyr2 A1(2) by simp
        have st13: "sstep ?s1 p (ptr_span rp) s3" using sstep_trans[OF st12 conjunct1[OF PS]] by simp
        show "Q r3 s3"
        proof (cases "r3 = Result 0")
          case True
          then have "Dead s3 p" using PS by (auto simp: solveR_def)
          then show ?thesis using True D[OF sstep_mono[OF st13] ty3] by simp
        next
          case False
          then obtain c' res where r3: "r3 = Result 1" and rc': "solver_rep s3 p c'"
            and sp': "solve_post F0 A res c'" and hrp: "heap_MsLbool_C s3 rp = sres_enc res"
            using PS by (auto simp: solveR_def)
          have rv3: "IS_VALID(MsLbool_C) s3 rp"
            using core.root_ptr_valid_ptr_valid[OF root_ptr_valid_cong[OF sfa(3)]] ty3 by blast
          have O3: "xloc s3 p (ptr_span out) ∧ root_ptr_valid (heap_typing s3) out ∧ IS_VALID(8 word) s3 out"
            by (rule sstep_out_keep[OF conjunct1[OF PS] conjunct1[OF O2] conjunct1[OF conjunct2[OF O2]] dor])
          show ?thesis using r3 O[OF st13 ty3 rv3 conjunct2[OF conjunct2[OF O3]] conjunct1[OF O3] rc' sp' hrp] by simp
        qed
      qed
    qed
    define G where "G = (λ(r :: (unit, 8 word) exception_or_result) u.
      root_ptr_valid (heap_typing u) rp ∧ sstep s p (ptr_span out) (?rel u) ∧ solve_boolR F0 A p out r (?rel u))"
    show ?thesis
      apply (rule runs_to_post_imp[where P="G"])
       supply BO[unfolded One_nat_def, runs_to_vcg] SLS[unfolded One_nat_def, runs_to_vcg]
       apply runs_to_vcg
       apply (all ‹(solves ‹simp›)?›)
       subgoal premises P for s2 s3
       proof -
         have st3: "sstep ?s1 p (ptr_span rp ∪ ptr_span out) s3"
           and ty3: "∀x∈ptr_span rp. heap_typing s3 x = d x" and dd3: "Dead s3 p"
           using P by simp_all
         note R = core_sstep_stack_release[OF al1 rep st3 ty3 _ dor]
         have R': "root_ptr_valid (heap_typing s3) rp ∧ lframe (ptr_span rp) s3 (?rel s3) ∧
                   ptr_span rp ∩ sfp s3 p = {} ∧ sstep s p (ptr_span out) (?rel s3)"
           using R dd3 by blast
         have dd: "Dead (?rel s3) p" using Dead_frame[OF dd3] R' by blast
         show ?thesis using R' dd by (auto simp: G_def solve_boolR_def)
       qed
       subgoal premises P for s2 s3 c' res
       proof -
         have st3: "sstep ?s1 p (ptr_span rp) s3" and ty3: "∀x∈ptr_span rp. heap_typing s3 x = d x"
           and xo3: "xloc s3 p (ptr_span out)" and rc3: "solver_rep s3 p c'"
           and sp3: "solve_post F0 A res c'" and hrp: "heap_MsLbool_C s3 rp = sres_enc res"
           using P by simp_all
         let ?b = "ms_lbool_equal' (heap_MsLbool_C s3 rp) (MsLbool_C 0)"
         let ?s4 = "heap_w8_update (λh. h(out := ?b)) s3"
         have fw4: "lframe (ptr_span out) s3 ?s4" by (rule lframe_heap_w8_upd0) simp
         have rs4: "solver_rep ?s4 p c' ∧ sfp ?s4 p = sfp s3 p"
           using solver_rep_frame[OF rc3 fw4] xo3 by (auto simp: xloc_def)
         have st14: "sstep ?s1 p (ptr_span rp ∪ ptr_span out) ?s4"
           by (rule sstep_lframe_ext[OF st3 fw4]) (use rs4 in simp)
         have ty4: "∀x∈ptr_span rp. heap_typing ?s4 x = d x" using ty3 by simp
         note R = core_sstep_stack_release[OF al1 rep st14 ty4 _ dor]
         have R': "root_ptr_valid (heap_typing ?s4) rp ∧ lframe (ptr_span rp) ?s4 (?rel ?s4) ∧
                   ptr_span rp ∩ sfp ?s4 p = {} ∧ sstep s p (ptr_span out) (?rel ?s4)"
           using R rs4 by blast
         have rcT: "solver_rep (?rel ?s4) p c'" using solver_rep_frame[OF conjunct1[OF rs4]] R' by blast
         have hv: "heap_w8 (?rel ?s4) out = ?b" using lframe_w8_out[OF conjunct1[OF conjunct2[OF R']]] dor by simp
         have beq: "?b = (if res = SR_True then 1 else 0)" using hrp lbool_eq_sres_enc[of res] by simp
         have sbR: "solve_boolR F0 A p out (Result 1) (?rel ?s4)"
           unfolding solve_boolR_def by (rule disjI2, intro conjI refl exI[of _ c'] exI[of _ res])
             (use rcT sp3 hv beq in simp_all)
         show ?thesis using R' sbR by (auto simp: G_def)
       qed
      subgoal by (auto simp: G_def)
      done
  qed
  done

subsection ‹‹ms_solver_solve_literals››

lemma asm_size0u:
  assumes rep: "solver_rep s p cs"
  shows "solver_rep (heap_MsIntVec_C_update (λh. h(PTR(MsIntVec_C) &(p→[''assumptions_C'']) :=
            MsIntVec_C.size_C_update (λ_. 0) (h (PTR(MsIntVec_C) &(p→[''assumptions_C'']))))) s) p (cs⦇asm := []⦈) ∧
         sstep s p {} (heap_MsIntVec_C_update (λh. h(PTR(MsIntVec_C) &(p→[''assumptions_C'']) :=
            MsIntVec_C.size_C_update (λ_. 0) (h (PTR(MsIntVec_C) &(p→[''assumptions_C'']))))) s)"
proof -
  have e0: "heap_MsIntVec_C_update (λh. h(PTR(MsIntVec_C) &(p→[''assumptions_C'']) :=
            MsIntVec_C.size_C_update (λ_. 0) (h (PTR(MsIntVec_C) &(p→[''assumptions_C'']))))) s =
            heap_MsSolver_C_map p (λ_. isfld IAssumptions (MsIntVec_C.size_C_update (λ_. 0)) (heap_MsSolver_C s p)) s"
    unfolding solver_map_ivec by simp
  show ?thesis unfolding e0 using solver_rep_ivec_size_write[OF rep, of IAssumptions 0] by simp
qed

lemma asm_snoc: "asm_update (λxs. xs @ [x]) cs = cs⦇asm := asm cs @ [x]⦈"
  by (cases cs) simp

lemma asm_push:
  assumes rep: "solver_rep s p cs"
  shows "ms_vec_push' (PTR(MsIntVec_C) &(p→[''assumptions_C''])) (lit_of l) ∙ s ⦃λr t.
     (r = Result 1 ∧ solver_rep t p (cs⦇asm := asm cs @ [lit_of l]⦈) ∧ sstep s p {} t) ∨ (r = Result 0 ∧ t = s)⦄"
proof -
  have b: "- (2 ^ 31) ≤ lit_of l" "lit_of l < 2 ^ 31" using sint_ge[of "x_C l"] sint_lt[of "x_C l"] by simp_all
  have f: "IAssumptions ≠ IAssigns" "IAssumptions ≠ ITrail" by simp_all
  have eq: "ivp p IAssumptions = PTR(MsIntVec_C) &(p→[''assumptions_C''])" by simp
  show ?thesis
    by (rule runs_to_weaken[OF ms_vec_push'_solver[OF rep f b, unfolded eq]]) (auto simp: asm_snoc)
qed

lemma asm_push_vcg:
  "solver_rep s p cs ⟹ sstep s0 p {} s ⟹
   (⋀t. solver_rep t p (cs⦇asm := asm cs @ [lit_of l]⦈) ⟹ sstep s0 p {} t ⟹ Q (Result 1) t) ⟹ Q (Result 0) s ⟹
   ms_vec_push' (PTR(MsIntVec_C) &(p→[''assumptions_C''])) (lit_of l) ∙ s ⦃Q⦄"
  by (rule runs_to_weaken[OF asm_push]) (auto intro: sstep_trans)

lemma fill_asm_spec:
  assumes rep: "solver_rep s p cs" and lo: "alits_ok s p a (unat n)"
  shows "fill' (PTR(MsIntVec_C) &(p→[''assumptions_C''])) a n ∙ s ⦃λr t. sstep s p {} t ∧
     ((r = Result 1 ∧ solver_rep t p (cs⦇asm := alits_val s a (unat n)⦈)) ∨ (r = Result 0 ∧ (∃c. solver_rep t p c)))⦄"
proof -
  note Z = asm_size0u[OF rep]
  have eqv: "IS_VALID(MsIntVec_C) s (PTR(MsIntVec_C) &(p→[''assumptions_C'']))"
    using solver_ivp_valid[OF solver_rep_valid[OF rep], of IAssumptions] by simp
  show ?thesis
    unfolding fill'_def
    apply runs_to_vcg
     apply (rule eqv)
    apply (rule runs_to_whileLoop_exn'[where
          I="λr u. (∀i. r = Result i ⟶ unat i ≤ unat n ∧ sstep s p {} u ∧ solver_rep u p (cs⦇asm := alits_val s a (unat i)⦈)) ∧
                   (∀e. r = Exn e ⟶ e = 0 ∧ sstep s p {} u ∧ (∃c. solver_rep u p c))" and
          R="measure (λ(i, u). unat n - unat i)"])
    subgoal premises P for i u
    proof -
      have le: "unat i ≤ unat n" and st: "sstep s p {} u" and ru: "solver_rep u p (cs⦇asm := alits_val s a (unat i)⦈)"
        using P(1) by simp_all
      have lt: "unat i < unat n" using P(2) by (simp add: word_less_nat_alt)
      note C = lits_cell[OF lo sstep_cstep[OF st] lt]
      have ui: "uint i = int (unat i)" by (rule uint_nat)
      have C': "IS_VALID(MsLit_C) u (a +⇩p uint i)" "heap_MsLit_C u (a +⇩p uint i) = heap_MsLit_C s (a +⇩p int (unat i))"
        using C by (simp_all only: ui)
      have i1: "unat (i + 1) = Suc (unat i)" by (rule unatSuc2[OF less_is_non_zero_p1[OF P(2)]])
      have E: "alits_val s a (unat i) @ [lit_of (heap_MsLit_C u (a +⇩p uint i))] = alits_val s a (unat (i + 1))"
        by (simp only: i1 alits_val_Suc C'(2))
      have M: "unat n - unat (i + 1) < unat n - unat i" using i1 lt by simp
      have L: "unat (i + 1) ≤ unat n" using i1 lt by simp
      show ?thesis
        supply asm_push_vcg[runs_to_vcg]
        apply runs_to_vcg
             apply (rule C'(1))
            apply (rule ru)
           apply (rule st)
        using L M E st ru by auto
    qed
    subgoal premises P for i u
    proof -
      have le: "unat i ≤ unat n" and st: "sstep s p {} u" and ru: "solver_rep u p (cs⦇asm := alits_val s a (unat i)⦈)"
        using P(1) by simp_all
      have "unat n ≤ unat i" using P(2) by (simp add: word_less_nat_alt not_less)
      then have "i = n" using le by (metis le_antisym word_unat.Rep_inject)
      then show ?thesis using st ru by runs_to_vcg simp
    qed
    subgoal premises P for e u using P by runs_to_vcg auto
     apply simp
    using Z by (simp add: alits_val_def)
qed

lemma wfail_sstep:
  assumes rep: "solver_rep u p c" and st: "sstep s p {} u"
  shows "sstep s p (ptr_span out)
           (heap_MsSolver_C_map p (λ_. failed_C_update (λ_. 1) (heap_MsSolver_C u p)) u) ∧
         Dead (heap_MsSolver_C_map p (λ_. failed_C_update (λ_. 1) (heap_MsSolver_C u p)) u) p"
proof -
  let ?t = "heap_MsSolver_C_map p (λ_. failed_C_update (λ_. 1) (heap_MsSolver_C u p)) u"
  have eq: "?t = dedicated_heap_MsSolver_C_update
                   (upd_fun p (λold. merge_addressable_fields old (failed_C_update (λ_. 1) (heap_MsSolver_C u p)))) u"
    by (rule heap_MsSolver_C_map_keep) (simp add: addr_eq_def)
  have fr: "lframe (ptr_span p) u ?t"
    unfolding eq by (rule lframe_mono[OF lframe_ded_solver0]) (use ptr_span_self[of p] in blast)
  note w = solver_rep_failed_write[OF rep]
  have ps: "ptr_span p ⊆ sfp u p" by (simp add: sfp_def)
  have st1: "sstep u p {} ?t"
    unfolding sstep_def by (rule exI[of _ "{}"]) (use fr ps w in ‹auto simp: sfresh_def elim: lframe_mono›)
  show ?thesis
    using sstep_mono[OF sstep_trans[OF st st1]] DeadI[OF conjunct1[OF w]] by auto
qed

theorem ms_solver_solve_literals'_spec:
  assumes rep: "solver_rep s p cs" and api: "API F0 cs" and nb: "unat n < 2^30"
    and lo: "alits_ok s p a (unat n)"
    and xo: "xloc s p (ptr_span out)" and rvo: "root_ptr_valid (heap_typing s) out"
  shows "ms_solver_solve_literals' p a n out ∙ s
           ⦃λr t. sstep s p (ptr_span out) t ∧ solve_boolR F0 (alits_val s a (unat n)) p out r t⦄"
proof -
  let ?A = "alits_val s a (unat n)"
  have nf: "¬ failed cs" using api by (simp add: API_def solver_wf_def W0_def)
  have FL: "fill' (PTR(MsIntVec_C) &(p→[''assumptions_C''])) a n ∙ s ⦃Q⦄"
    if "⋀t. sstep s p {} t ⟹ solver_rep t p (cs⦇asm := ?A⦈) ⟹ Q (Result 1) t"
       "⋀t. sstep s p {} t ⟹ (∃c. solver_rep t p c) ⟹ Q (Result 0) t" for Q
    by (rule runs_to_weaken[OF fill_asm_spec[OF rep lo]]) (use that in auto)
  define G0 where "G0 = (λ(r :: (unit, 8 word) exception_or_result) t.
    sstep s p (ptr_span out) t ∧ solve_boolR F0 ?A p out r t)"
  show ?thesis
    apply (rule runs_to_post_imp[where P="G0"])
     apply (unfold ms_solver_solve_literals'_def)
     supply FL[runs_to_vcg] MsLbool_C.runs_to_guard_with_fresh_stack_ptr[runs_to_vcg del]
     apply runs_to_vcg
     apply (all ‹(solves ‹use solver_rep_valid[OF rep] solver_failed_read[OF rep] nf in simp›)?›)
     subgoal premises P0 for t
       apply (rule MsLbool_C.runs_to_guard_with_fresh_stack_ptr)
       subgoal premises P for d rp vs
       proof -
         have st1: "sstep s p {} t" and rt: "solver_rep t p (cs⦇asm := ?A⦈)" using P0 by simp_all
         let ?s1 = "heap_MsLbool_C.stack_ptr_acquire 1 vs rp d t"
         let ?rel = "heap_MsLbool_C.stack_ptr_release 1 rp"
         have al1: "(rp, d) ∈ stack_allocs 1 𝒮 TYPE(MsLbool_C) (heap_typing t)" using P by simp
         note sfa = stack_alloc_facts[OF al1]
         have A1: "lframe (ptr_span rp) t ?s1" "heap_typing ?s1 = d"
           using lbool_stack_acquire[OF al1, of vs] by simp_all
         have d0: "ptr_span rp ∩ sfp t p = {}" using solver_rep_stack_disj[OF rt] sfa(2) by blast
         have r1: "solver_rep ?s1 p (cs⦇asm := ?A⦈) ∧ sfp ?s1 p = sfp t p"
           by (rule solver_rep_frame[OF rt A1(1) d0])
         have rv1: "root_ptr_valid (heap_typing ?s1) rp" using sfa(3) A1(2) by simp
         have nsb: "typ_uinfo_t TYPE(MsLbool_C) ≠ typ_uinfo_t TYPE(stack_byte)" by simp
         have xrp1: "xloc ?s1 p (ptr_span rp)"
           using ec_cell_ok[OF rv1 nsb] d0 r1 by (auto simp: xloc_def)
         have Ot: "xloc t p (ptr_span out) ∧ root_ptr_valid (heap_typing t) out ∧ IS_VALID(8 word) t out"
           by (rule sstep_out_keep[OF st1 xo rvo]) simp
         have dor: "ptr_span out ∩ ptr_span rp = {}"
           by (rule disj_stack_free[OF xloc_not_sf[OF conjunct1[OF Ot]]]) (use sfa(2) in simp)
         have xo1: "xloc ?s1 p (ptr_span out) ∧ (∀x∈ptr_span out. heap_typing ?s1 x = heap_typing t x)"
           by (rule xloc_frame[OF conjunct1[OF Ot] A1(1) dor conjunct2[OF r1]])
         have rvo1: "root_ptr_valid (heap_typing ?s1) out"
           by (rule root_ptr_valid_ty[OF conjunct1[OF conjunct2[OF Ot]]]) (use xo1 in simp)
         have BO: "ms_solver_budget_off' p ∙ ?s1 ⦃Q⦄"
           if "⋀s2. sfp s2 p = sfp ?s1 p ⟹ lframe (ptr_span p) ?s1 s2 ⟹
                   solver_rep s2 p (b_off (cs⦇asm := ?A⦈)) ⟹ Q (Result 1) s2"
           for Q :: "(unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool"
           by (rule runs_to_weaken[OF ms_solver_budget_off'_spec[OF conjunct1[OF r1]]]) (use nf that in auto)
         have SLV: "ms_solver_solve' p rp ∙ s2 ⦃Q⦄"
           if b2: "sfp s2 p = sfp ?s1 p" "lframe (ptr_span p) ?s1 s2" "solver_rep s2 p (b_off (cs⦇asm := ?A⦈))"
             and D: "⋀s3. sstep ?s1 p (ptr_span rp ∪ ptr_span out) s3 ⟹ (∀x∈ptr_span rp. heap_typing s3 x = d x) ⟹
                       Dead s3 p ⟹ Q (Result 0) s3"
             and O: "⋀s3 c' res. sstep ?s1 p (ptr_span rp) s3 ⟹ (∀x∈ptr_span rp. heap_typing s3 x = d x) ⟹
                       IS_VALID(MsLbool_C) s3 rp ⟹ IS_VALID(8 word) s3 out ⟹ xloc s3 p (ptr_span out) ⟹
                       solver_rep s3 p c' ⟹ solve_post F0 ?A res c' ⟹ heap_MsLbool_C s3 rp = sres_enc res ⟹ Q (Result 1) s3"
           for s2 and Q :: "(unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool"
         proof -
           have st12: "sstep ?s1 p {} s2" by (rule budget_off_sstep[OF b2(1,2)])
           have dpr: "ptr_span p ∩ ptr_span rp = {}" using xrp1 span_sfp[of p ?s1] by (auto simp: xloc_def)
           have tyr2: "∀x∈ptr_span rp. heap_typing s2 x = heap_typing ?s1 x"
             using lframe_typing_out[OF b2(2)] dpr by blast
           have rv2: "root_ptr_valid (heap_typing s2) rp" by (rule root_ptr_valid_cong[OF rv1]) (use tyr2 in simp)
           have xrp2: "xloc s2 p (ptr_span rp)" by (rule xloc_step[OF st12 xrp1 tyr2])
           have O2: "xloc s2 p (ptr_span out) ∧ root_ptr_valid (heap_typing s2) out ∧ IS_VALID(8 word) s2 out"
             by (rule sstep_out_keep[OF st12 conjunct1[OF xo1] rvo1]) simp
           have al2: "length (asm (b_off (cs⦇asm := ?A⦈))) < 2^30" using nb by (simp add: alits_val_def)
           note M = ms_solver_solve'_spec0[OF b2(3) API_API0[OF API_ctr[OF API_asm[OF api]]] al2 xrp2 rv2]
           show ?thesis
           proof (rule runs_to_weaken[OF M])
             fix r3 :: "(unit, 8 word) exception_or_result" and s3
             assume PS: "sstep s2 p (ptr_span rp) s3 ∧ (∀x∈ptr_span rp. heap_typing s3 x = heap_typing s2 x) ∧
                         solveR F0 (asm (b_off (cs⦇asm := ?A⦈))) p rp r3 s3"
             have ty3: "∀x∈ptr_span rp. heap_typing s3 x = d x" using PS tyr2 A1(2) by simp
             have st13: "sstep ?s1 p (ptr_span rp) s3" using sstep_trans[OF st12 conjunct1[OF PS]] by simp
             show "Q r3 s3"
             proof (cases "r3 = Result 0")
               case True
               then have "Dead s3 p" using PS by (auto simp: solveR_def)
               then show ?thesis using True D[OF sstep_mono[OF st13] ty3] by simp
             next
               case False
               then obtain c' res where r3: "r3 = Result 1" and rc': "solver_rep s3 p c'"
                 and sp': "solve_post F0 ?A res c'" and hrp: "heap_MsLbool_C s3 rp = sres_enc res"
                 using PS by (auto simp: solveR_def)
               have rv3: "IS_VALID(MsLbool_C) s3 rp"
                 using core.root_ptr_valid_ptr_valid[OF root_ptr_valid_cong[OF sfa(3)]] ty3 by blast
               have O3: "xloc s3 p (ptr_span out) ∧ root_ptr_valid (heap_typing s3) out ∧ IS_VALID(8 word) s3 out"
                 by (rule sstep_out_keep[OF conjunct1[OF PS] conjunct1[OF O2] conjunct1[OF conjunct2[OF O2]] dor])
               show ?thesis using r3 O[OF st13 ty3 rv3 conjunct2[OF conjunct2[OF O3]] conjunct1[OF O3] rc' sp' hrp] by simp
             qed
           qed
         qed
         define G where "G = (λ(r :: (unit, 8 word) exception_or_result) u.
           root_ptr_valid (heap_typing u) rp ∧ G0 r (?rel u))"
         show ?thesis
           apply (rule runs_to_post_imp[where P="G"])
            supply BO[unfolded One_nat_def, runs_to_vcg] SLV[unfolded One_nat_def, runs_to_vcg]
            apply runs_to_vcg
            apply (all ‹(solves ‹simp›)?›)
            subgoal premises Q for s2 s3
            proof -
              have st3: "sstep ?s1 p (ptr_span rp ∪ ptr_span out) s3"
                and ty3: "∀x∈ptr_span rp. heap_typing s3 x = d x" and dd3: "Dead s3 p"
                using Q by simp_all
              note R = core_sstep_stack_release[OF al1 rt st3 ty3 _ dor]
              have R': "root_ptr_valid (heap_typing s3) rp ∧ lframe (ptr_span rp) s3 (?rel s3) ∧
                        ptr_span rp ∩ sfp s3 p = {} ∧ sstep t p (ptr_span out) (?rel s3)"
                using R dd3 by blast
              have dd: "Dead (?rel s3) p" using Dead_frame[OF dd3] R' by blast
              show ?thesis using R' sstep_trans[OF st1] dd by (auto simp: G_def G0_def solve_boolR_def)
            qed
            subgoal premises Q for s2 s3 c' res
            proof -
              have st3: "sstep ?s1 p (ptr_span rp) s3" and ty3: "∀x∈ptr_span rp. heap_typing s3 x = d x"
                and xo3: "xloc s3 p (ptr_span out)" and rc3: "solver_rep s3 p c'"
                and sp3: "solve_post F0 ?A res c'" and hrp: "heap_MsLbool_C s3 rp = sres_enc res"
                using Q by simp_all
              let ?b = "ms_lbool_equal' (heap_MsLbool_C s3 rp) (MsLbool_C 0)"
              let ?s4 = "heap_w8_update (λh. h(out := ?b)) s3"
              have fw4: "lframe (ptr_span out) s3 ?s4" by (rule lframe_heap_w8_upd0) simp
              have rs4: "solver_rep ?s4 p c' ∧ sfp ?s4 p = sfp s3 p"
                using solver_rep_frame[OF rc3 fw4] xo3 by (auto simp: xloc_def)
              have st14: "sstep ?s1 p (ptr_span rp ∪ ptr_span out) ?s4"
                by (rule sstep_lframe_ext[OF st3 fw4]) (use rs4 in simp)
              have ty4: "∀x∈ptr_span rp. heap_typing ?s4 x = d x" using ty3 by simp
              note R = core_sstep_stack_release[OF al1 rt st14 ty4 _ dor]
              have R': "root_ptr_valid (heap_typing ?s4) rp ∧ lframe (ptr_span rp) ?s4 (?rel ?s4) ∧
                        ptr_span rp ∩ sfp ?s4 p = {} ∧ sstep t p (ptr_span out) (?rel ?s4)"
                using R rs4 by blast
              have rcT: "solver_rep (?rel ?s4) p c'" using solver_rep_frame[OF conjunct1[OF rs4]] R' by blast
              have hv: "heap_w8 (?rel ?s4) out = ?b" using lframe_w8_out[OF conjunct1[OF conjunct2[OF R']]] dor by simp
              have beq: "?b = (if res = SR_True then 1 else 0)" using hrp lbool_eq_sres_enc[of res] by simp
              have sbR: "solve_boolR F0 ?A p out (Result 1) (?rel ?s4)"
                unfolding solve_boolR_def by (rule disjI2, intro conjI refl exI[of _ c'] exI[of _ res])
                  (use rcT sp3 hv beq in simp_all)
              show ?thesis using R' sstep_trans[OF st1] sbR by (auto simp: G_def G0_def)
            qed
           subgoal by (auto simp: G_def)
           done
       qed
       done
     subgoal premises P for t
       using P solver_rep_valid by blast
     subgoal premises P for t
       using P wfail_sstep[of t p _ s out] by (auto simp: G0_def solve_boolR_def)
    subgoal by (simp add: G0_def)
    done
qed

section ‹Simplifying solver wrappers›

lemma ms_simp_solve'_full_einv:
  fixes out :: "MsLbool_C ptr"
  assumes ed: "elim_fn_distinct"
    and r: "sr.simp_rep s q ss" and sd: "sdisj q s" and I: "einv H F ss"
    and sp: "simplify ≠ 0" and to: "turn_off ≠ 0" and al: "length (asm (sb ss)) < 2^30"
    and rvo: "root_ptr_valid (heap_typing s) out" and ol: "ssloc q s (ptr_span out)"
  shows "ms_simp_solve' q simplify turn_off out ∙ s ⦃λr t. sdisj q t ∧ otyk q s t ∧
     ((r = Result 0 ∧ Dead t (bp q) ∧ (∃S. sr.simp_rep t q S)) ∨
      (r = Result 1 ∧ (∃S. sr.simp_rep t q S ∧ resok F ss (heap_MsLbool_C t out) S)))⦄"
proof -
  note T = ms_simp_solve'_spec[OF elim_hyp_full bsubv_hyp_holds ed
             elim_fr_hyp_holds[OF elim_hyp_full bsubv_hyp_holds ed] solve_nd_hyp_holds
             r sd I sp to al rvo ol]
  note F = ms_simp_solve'_fail[OF ed r sd I sp to al rvo ol]
  show ?thesis
    by (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF F T]]) auto
qed

lemma ms_simp_solve_limited'_full_einv:
  fixes out :: "MsLbool_C ptr"
  assumes ed: "elim_fn_distinct"
    and r: "sr.simp_rep s q ss" and sd: "sdisj q s" and I: "einv H F (ss⦇sb := (sb ss)⦇asm := A⦈⦈)"
    and sp: "simplify ≠ 0" and to: "turn_off ≠ 0" and al: "length A < 2^30"
    and av: "int.rep s av (map word_of_int A)" "irange A"
    and dis: "int.fp s av ∩ int.fp s (ivp (bp q) IAssumptions) = {}"
    and rvo: "root_ptr_valid (heap_typing s) out" and ol: "ssloc q s (ptr_span out)"
  shows "ms_simp_solve_limited' q av simplify turn_off out ∙ s ⦃λr t. sdisj q t ∧ otyk q s t ∧
     ((r = Result 0 ∧ Dead t (bp q) ∧ (∃S. sr.simp_rep t q S)) ∨
      (r = Result 1 ∧ (∃S. sr.simp_rep t q S ∧ resok F (ss⦇sb := (sb ss)⦇asm := A⦈⦈) (heap_MsLbool_C t out) S)))⦄"
proof -
  note T = ms_simp_solve_limited'_spec[OF elim_hyp_full bsubv_hyp_holds ed
             elim_fr_hyp_holds[OF elim_hyp_full bsubv_hyp_holds ed] solve_nd_hyp_holds
             r sd I sp to al av dis rvo ol]
  note F = ms_simp_solve_limited'_fail[OF ed r sd I sp to al av dis rvo ol]
  show ?thesis
    by (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF F T]]) auto
qed

theorem ms_simp_solve_limited_source'_spec:
  fixes out :: "MsLbool_C ptr"
  assumes ed: "elim_fn_distinct"
    and r: "sr.simp_rep s q ss" and sd: "sdisj q s" and I: "einv H F (ss⦇sb := (sb ss)⦇asm := A⦈⦈)"
    and sp: "simplify ≠ 0" and to: "turn_off ≠ 0" and al: "length A < 2^30"
    and av: "int.rep s av (map word_of_int A)" "irange A"
    and dis: "int.fp s av ∩ int.fp s (ivp (bp q) IAssumptions) = {}"
    and rvo: "root_ptr_valid (heap_typing s) out" and ol: "ssloc q s (ptr_span out)"
  shows "ms_simp_solve_limited_source' q av simplify turn_off out ∙ s ⦃λr t. sdisj q t ∧ otyk q s t ∧
     ((r = Result 0 ∧ Dead t (bp q) ∧ (∃S. sr.simp_rep t q S)) ∨
      (r = Result 1 ∧ (∃S. sr.simp_rep t q S ∧ resok F (ss⦇sb := (sb ss)⦇asm := A⦈⦈) (heap_MsLbool_C t out) S)))⦄"
proof -
  have ne: "av ≠ PTR(MsIntVec_C) &(q→[''base_C'', ''assumptions_C''])"
    using dis mem_type_self[of av] by (auto simp: int.fp_def)
  show ?thesis
    unfolding ms_simp_solve_limited_source'_def
    apply runs_to_vcg
    subgoal by (rule sr.simp_rep_valid[OF r])
    using ne apply simp
    by (rule ms_simp_solve_limited'_full_einv[OF ed r sd I sp to al av dis rvo ol])
qed

theorem (in core_global_addresses) ms_simp_solve_limited_source'_spec_full:
  fixes out :: "MsLbool_C ptr"
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and I: "Simp_Top.cinv F ss"
    and sub: "set F ⊆ set Cs" and e: "F = Cs ∨ ¬ satisfiable F"
    and sp: "simplify ≠ 0" and to: "turn_off ≠ 0"
    and av: "irep s av A" and la: "length A < 2^30"
    and xl: "ssloc q s (int.fp s av ∪ ptr_span out)" and rvo: "root_ptr_valid (heap_typing s) out"
  shows "ms_simp_solve_limited_source' q av simplify turn_off out ∙ s ⦃λr t. sdisj q t ∧ ssloc q t (ptr_span out) ∧
     (r = Result 0 ∨ r = Result 1) ∧
     (∃S. sr.simp_rep t q S ∧ (r = Result 0 ⟶ Dead t (bp q)) ∧
          (r = Result 1 ⟶ cres Cs A (nv (sb ss)) (heap_MsLbool_C t out) (model (sb S))))⦄"
proof -
  have I2: "einv (ptr_val core.simp_collect_hook) F (ss⦇sb := (sb ss)⦇asm := A⦈⦈)"
    by (rule einv_asm[OF cinv_einv[OF I simp_collect_hook_nonnull]])
  have sub2: "int.fp s (ivp (bp q) IAssumptions) ⊆ sr.ssfp s q"
    using cfp_sfp[of s "bp q" "CI IAssumptions"] sr.sfp_ssfp[of s q] by simp
  have dis: "int.fp s av ∩ int.fp s (ivp (bp q) IAssumptions) = {}" using xl sub2 by (auto simp: ssloc_def)
  have ol: "ssloc q s (ptr_span out)" using xl by (auto simp: ssloc_def)
  have av2: "int.rep s av (map word_of_int A)" "irange A" using av by (simp_all add: irep_def)
  note M = ms_simp_solve_limited_source'_spec[OF elim_fn_distinct r sd I2 sp to la av2 dis rvo ol]
  show ?thesis
  proof (rule runs_to_weaken[OF M])
    fix res :: "(unit, 8 word) exception_or_result" and t
    assume P: "sdisj q t ∧ otyk q s t ∧
      ((res = Result 0 ∧ Dead t (bp q) ∧ (∃S. sr.simp_rep t q S)) ∨
       (res = Result 1 ∧ (∃S. sr.simp_rep t q S ∧ resok F (ss⦇sb := (sb ss)⦇asm := A⦈⦈) (heap_MsLbool_C t out) S)))"
    have ok1: "ssloc q t (ptr_span out)"
      using ol P ec_nsf_keep by (fastforce simp: ssloc_def otyk_def)
    show "sdisj q t ∧ ssloc q t (ptr_span out) ∧ (res = Result 0 ∨ res = Result 1) ∧
          (∃S. sr.simp_rep t q S ∧ (res = Result 0 ⟶ Dead t (bp q)) ∧
               (res = Result 1 ⟶ cres Cs A (nv (sb ss)) (heap_MsLbool_C t out) (model (sb S))))"
    proof (cases "res = Result 0")
      case True
      then obtain S where rS: "sr.simp_rep t q S" and dd: "Dead t (bp q)" and sdt: "sdisj q t"
        using P by auto
      show ?thesis
        by (intro conjI disjI1 exI[of _ S]) (use True sdt ok1 rS dd in simp_all)
    next
      case False
      then obtain S where r1: "res = Result 1" and rS: "sr.simp_rep t q S"
          and rok: "resok F (ss⦇sb := (sb ss)⦇asm := A⦈⦈) (heap_MsLbool_C t out) S" and sdt: "sdisj q t"
        using P by auto
      have cr: "cres Cs A (nv (sb ss)) (heap_MsLbool_C t out) (model (sb S))"
        by (rule resok_cres[OF rok sub e])
      show ?thesis
        by (intro conjI disjI2 exI[of _ S]) (use r1 sdt ok1 rS cr in simp_all)
    qed
  qed
qed

subsection ‹Budget-off on a simplifier›

lemma budget_off_sk:
  assumes sd: "sdisj q s"
  shows "ms_solver_budget_off' (bp q) ∙ s ?⦃λ_ t. sskeep q s t⦄"
  unfolding ms_solver_budget_off'_def
  apply runs_to_vcg
  by (auto intro!: sskeep_smap sskeep_refl[OF sd])

lemma ms_solver_budget_off'_simp:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and nf: "¬ failed (sb ss)"
  shows "ms_solver_budget_off' (bp q) ∙ s ⦃λres t. res = Result 1 ∧ sdisj q t ∧ simp_step q s t ∧
     lframe (ptr_span (bp q)) s t ∧ sr.simp_rep t q (ss⦇sb := b_off (sb ss)⦈) ∧ sr.ssfp t q ⊆ sr.ssfp s q⦄"
proof -
  note F = runs_to_partial_runs_to_fuse[OF budget_off_sk[OF sd] ms_solver_budget_off'_spec[OF sr.simp_rep_base[OF r]]]
  show ?thesis
    apply (rule runs_to_weaken[OF F])
    subgoal premises P for res t
    proof -
      have r1: "res = Result 1" and sf: "sfp t (bp q) = sfp s (bp q)"
        and fr: "lframe (ptr_span (bp q)) s t" and rb: "solver_rep t (bp q) (b_off (sb ss))"
        and sk: "sskeep q s t"
        using P nf by simp_all
      have st_b: "sstep s (bp q) {} t" by (rule budget_off_sstep[OF sf fr])
      have hk: "coll_hook (hooks (b_off (sb ss))) ≠ 0 ⟶ coll_ctx (hooks (b_off (sb ss))) = ptr_val q"
        using sr.simp_rep_ctx[OF r] by simp
      note CS = sr.simp_rep_core_step[OF r st_b rb _ sskeep_ssded[OF sk] hk]
      have fs: "sfp s (bp q) ⊆ sr.ssfp s q" by (rule sr.sfp_ssfp)
      have ps: "ptr_span (bp q) ⊆ sr.ssfp s q" using span_sfp[of "bp q" s] fs by blast
      have st: "simp_step q s t"
        unfolding simp_step_def
      proof (intro exI[of _ "{}"] conjI)
        show "sfresh s (sr.ssfp s q) {}" by (simp add: sfresh_def)
        show "lframe (sr.ssfp s q ∪ {}) s t" by (rule lframe_mono[OF fr]) (use ps in blast)
        show "sr.ssfp t q ⊆ sr.ssfp s q ∪ {}" using CS sf by auto
      qed
      show ?thesis using r1 sskeep_sdisj[OF sk] st fr CS sf by auto
    qed
    done
qed

definition ssolve_boolR :: "formula ⇒ sst ⇒ MsSimpSolver_C ptr ⇒ 8 word ptr ⇒
    (unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "ssolve_boolR F Sb q out r t ≡
     (r = Result 0 ∧ Dead t (bp q) ∧ (∃S. sr.simp_rep t q S)) ∨
     (r = Result 1 ∧ (∃S v. sr.simp_rep t q S ∧ resok F Sb v S ∧
        heap_w8 t out = (if MsLbool_C.value_C v = 0 then 1 else 0)))"

lemma resok_b_off[simp]:
  "resok F (ss⦇sb := (b_off (sb ss))⦇asm := A⦈⦈) v S ⟷ resok F (ss⦇sb := (sb ss)⦇asm := A⦈⦈) v S"
  by (simp add: resok_def)

lemma resok_b_off0[simp]:
  "resok F (ss⦇sb := b_off (sb ss)⦈) v S ⟷ resok F ss v S"
  by (simp add: resok_def)

lemma ssloc_otyk_keep:
  fixes out :: "8 word ptr"
  assumes ol: "ssloc q s X" and rvo: "root_ptr_valid (heap_typing s) out" and eq: "X = ptr_span out"
    and oy: "otyk q s t"
  shows "ssloc q t (ptr_span out) ∧ root_ptr_valid (heap_typing t) out ∧
         IS_VALID(8 word) t out ∧ ptr_span out ∩ sr.ssfp t q = {}"
proof -
  have tyo: "∀a∈ptr_span out. heap_typing t a = heap_typing s a ∧ a ∉ sr.ssfp t q"
    using oy ol eq by (auto simp: otyk_def ssloc_def)
  have rvt: "root_ptr_valid (heap_typing t) out" by (rule root_ptr_valid_cong[OF rvo]) (use tyo in simp)
  have olt: "ssloc q t (ptr_span out)" using ol eq tyo ec_nsf_keep by (fastforce simp: ssloc_def)
  show ?thesis using olt rvt core.root_ptr_valid_ptr_valid[OF rvt] tyo by blast
qed

lemma sbool_write_release:
  fixes out :: "8 word ptr" and rp :: "MsLbool_C ptr"
  assumes al1: "(rp, d) ∈ stack_allocs 1 𝒮 TYPE(MsLbool_C) (heap_typing u)"
    and ru: "sr.simp_rep u q ssu" and sdu: "sdisj q u"
    and olu: "ssloc q u (ptr_span out)" and rvou: "root_ptr_valid (heap_typing u) out"
    and s3: "sdisj q s3" and oy3: "otyk q (heap_MsLbool_C.stack_ptr_acquire 1 vs rp d u) s3"
    and rS: "sr.simp_rep s3 q S" and rok: "resok F Sb (heap_MsLbool_C s3 rp) S"
  shows "let b = ms_lbool_equal' (heap_MsLbool_C s3 rp) (MsLbool_C 0);
             s4 = heap_w8_update (λh. h(out := b)) s3;
             T = heap_MsLbool_C.stack_ptr_release 1 rp s4
         in IS_VALID(MsLbool_C) s3 rp ∧ IS_VALID(8 word) s3 out ∧
            root_ptr_valid (heap_typing s4) rp ∧
            sdisj q T ∧ otyk q u T ∧ ssolve_boolR F Sb q out (Result 1) T"
proof -
  let ?S1 = "heap_MsLbool_C.stack_ptr_acquire 1 vs rp d u"
  let ?v = "heap_MsLbool_C s3 rp"
  let ?b = "ms_lbool_equal' ?v (MsLbool_C 0)"
  let ?s4 = "heap_w8_update (λh. h(out := ?b)) s3"
  let ?T = "heap_MsLbool_C.stack_ptr_release 1 rp ?s4"
  note C = er_cellL[where ?vs1.0=vs, OF al1 ru sdu]
  note sfa = stack_alloc_facts[OF al1]
  have dor: "ptr_span out ∩ ptr_span rp = {}"
    using olu sfa(2) by (auto simp: ssloc_def)
  have oy_u3: "otyk q u s3" by (rule otyk_trans[OF C(7) oy3])
  note O3 = ssloc_otyk_keep[OF olu rvou refl oy_u3]
  have rvrp3: "root_ptr_valid (heap_typing s3) rp" by (rule C(2)[OF otyk_otykD[OF oy3]])
  have vrp3: "IS_VALID(MsLbool_C) s3 rp" by (rule core.root_ptr_valid_ptr_valid[OF rvrp3])
  have fw: "lframe (ptr_span out) s3 ?s4" by (rule lframe_heap_w8_upd0) simp
  have rS4: "sr.simp_rep ?s4 q S ∧ sr.ssfp ?s4 q = sr.ssfp s3 q"
    by (rule sr.simp_rep_frame[OF rS fw]) (use O3 in simp)
  have sd4: "sdisj q ?s4" using s3 by (simp add: sdisj_def)
  have oy4: "otyk q ?S1 ?s4" using oy3 rS4 by (simp add: otyk_def)
  have rvrp4: "root_ptr_valid (heap_typing ?s4) rp" using rvrp3 by simp
  note RT = C(4)[OF sd4 oy4 conjunct1[OF rS4]]
  have sdT: "sdisj q ?T" by (rule C(3)[OF sd4 otyk_otykD[OF oy4]])
  have frT: "lframe (ptr_span rp) ?s4 ?T" by (rule C(6)[OF sd4 otyk_otykD[OF oy4]])
  have hT: "heap_w8 ?T out = ?b" using lframe_w8_out[OF frT] dor by simp
  have vc: "MsLbool_C.value_C ?v ∈ {0, 1, 2}" using rok by (simp add: resok_def)
  have beq: "?b = (if MsLbool_C.value_C ?v = 0 then 1 else 0)" by (rule lbool_eq_true_val[OF vc])
  have sbR: "ssolve_boolR F Sb q out (Result 1) ?T"
    unfolding ssolve_boolR_def
    by (rule disjI2, intro conjI refl exI[of _ S] exI[of _ ?v]) (use RT rok hT beq in simp_all)
  show ?thesis unfolding Let_def using vrp3 O3 rvrp4 sdT RT sbR by blast
qed

theorem ms_simp_solve_bool'_spec:
  fixes out :: "8 word ptr"
  assumes ed: "elim_fn_distinct"
    and r: "sr.simp_rep s q ss" and sd: "sdisj q s" and I: "einv H F (ss⦇sb := (sb ss)⦇asm := A⦈⦈)"
    and sp: "simplify ≠ 0" and to: "turn_off ≠ 0" and al: "length A < 2^30"
    and av: "int.rep s av (map word_of_int A)" "irange A"
    and xa: "ssloc q s (int.fp s av)"
    and rvo: "root_ptr_valid (heap_typing s) out" and ol: "ssloc q s (ptr_span out)"
  shows "ms_simp_solve_bool' q av simplify turn_off out ∙ s ⦃λr t. sdisj q t ∧ otyk q s t ∧
     ssolve_boolR F (ss⦇sb := (sb ss)⦇asm := A⦈⦈) q out r t⦄"
  unfolding ms_simp_solve_bool'_def
  apply (rule MsLbool_C.runs_to_guard_with_fresh_stack_ptr)
  subgoal premises PA for d rp vs
  proof -
    let ?S1 = "heap_MsLbool_C.stack_ptr_acquire 1 vs rp d s"
    let ?Sb = "ss⦇sb := (sb ss)⦇asm := A⦈⦈"
    let ?rel = "heap_MsLbool_C.stack_ptr_release 1 rp"
    have al1: "(rp, d) ∈ stack_allocs 1 𝒮 TYPE(MsLbool_C) (heap_typing s)" using PA by simp
    note C = er_cellL[where ?vs1.0=vs, OF al1 r sd]
    note sfa = stack_alloc_facts[OF al1]
    have fr1: "lframe (ptr_span rp) s ?S1" using lbool_stack_acquire[OF al1, of vs] by simp
    have r1: "sr.simp_rep ?S1 q ss" and e1: "sr.ssfp ?S1 q = sr.ssfp s q" and sd1: "sdisj q ?S1"
      and rv1: "root_ptr_valid (heap_typing ?S1) rp"
      and cm: "∀a∈ptr_span rp. a ∉ sr.ssfp ?S1 q ∧ fst (heap_typing ?S1 a) ∧ a ∉ stack_free (heap_typing ?S1)"
      using C(1) by blast+
    obtain R X Z where w2: "simp_wf_full2 H F R X Z ?Sb" using I unfolding einv_def ebase_def by blast
    have nf: "¬ failed (sb ss)"
      using simp_wf_fullD(4)[OF simp_wf_full2D(1)[OF w2]] by simp
    have dar: "ptr_span rp ∩ int.fp s av = {}" using xa sfa(2) by (auto simp: ssloc_def)
    have av1: "int.rep ?S1 av (map word_of_int A) ∧ int.fp ?S1 av = int.fp s av"
      using int.rep_frame[OF av(1) fr1] dar by blast
    have BO: "ms_solver_budget_off' (bp q) ∙ ?S1 ⦃Q⦄"
      if "⋀s2. sdisj q s2 ⟹ simp_step q ?S1 s2 ⟹ lframe (ptr_span (bp q)) ?S1 s2 ⟹
                sr.simp_rep s2 q (ss⦇sb := b_off (sb ss)⦈) ⟹ Q (Result 1) s2"
      for Q :: "(unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool"
      by (rule runs_to_weaken[OF ms_solver_budget_off'_simp[OF r1 sd1 nf]]) (use that in auto)
    have SLS: "ms_simp_solve_limited_source' q av simplify turn_off rp ∙ s2 ⦃Q⦄"
      if b2: "sdisj q s2" "simp_step q ?S1 s2" "lframe (ptr_span (bp q)) ?S1 s2"
             "sr.simp_rep s2 q (ss⦇sb := b_off (sb ss)⦈)"
        and D: "⋀s3 S. sdisj q s3 ⟹ otyk q ?S1 s3 ⟹ Dead s3 (bp q) ⟹ sr.simp_rep s3 q S ⟹ Q (Result 0) s3"
        and O: "⋀s3 S. sdisj q s3 ⟹ otyk q ?S1 s3 ⟹ sr.simp_rep s3 q S ⟹
                  IS_VALID(MsLbool_C) s3 rp ⟹ IS_VALID(8 word) s3 out ⟹
                  resok F ?Sb (heap_MsLbool_C s3 rp) S ⟹ Q (Result 1) s3"
      for s2 and Q :: "(unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool"
    proof -
      have oy12: "otyk q ?S1 s2" by (rule simp_step_otyk[OF b2(2)])
      have dap: "ptr_span (bp q) ∩ int.fp ?S1 av = {}"
        using xa av1 e1 span_sfp[of "bp q" ?S1] sr.sfp_ssfp[of ?S1 q] by (auto simp: ssloc_def)
      have av2: "int.rep s2 av (map word_of_int A) ∧ int.fp s2 av = int.fp ?S1 av"
        using int.rep_frame[OF conjunct1[OF av1] b2(3)] dap by blast
      have sub2: "int.fp s2 (ivp (bp q) IAssumptions) ⊆ sr.ssfp s2 q"
        using cfp_sfp[of s2 "bp q" "CI IAssumptions"] sr.sfp_ssfp[of s2 q] by simp
      have av_out: "∀a∈int.fp s av. heap_typing s2 a = heap_typing s a ∧ a ∉ sr.ssfp s2 q"
        using otyk_trans[OF C(7) oy12] xa by (auto simp: otyk_def ssloc_def)
      have dis2: "int.fp s2 av ∩ int.fp s2 (ivp (bp q) IAssumptions) = {}"
        using av1 av2 av_out sub2 by blast
      have tyo_rp: "∀a∈ptr_span rp. heap_typing s2 a = heap_typing ?S1 a ∧ a ∉ sr.ssfp s2 q"
        using oy12 cm by (auto simp: otyk_def)
      have rvrp2: "root_ptr_valid (heap_typing s2) rp"
        by (rule root_ptr_valid_cong[OF rv1]) (use tyo_rp in simp)
      have olrp2: "ssloc q s2 (ptr_span rp)"
        using cm tyo_rp ec_nsf_keep by (fastforce simp: ssloc_def)
      have be: "(b_off (sb ss))⦇asm := A⦈ = b_off ((sb ss)⦇asm := A⦈)" by simp
      have I2: "einv H F ((ss⦇sb := b_off (sb ss)⦈)⦇sb := (sb (ss⦇sb := b_off (sb ss)⦈))⦇asm := A⦈⦈)"
        using einv_ctr[OF I, of "-1" "-1"] by (simp add: be)
      note M = ms_simp_solve_limited_source'_spec[OF ed b2(4) b2(1) I2 sp to al conjunct1[OF av2] av(2) dis2 rvrp2 olrp2]
      show ?thesis
        apply (rule runs_to_weaken[OF M])
        subgoal premises PS for r3 s3
        proof -
          have oy13: "otyk q ?S1 s3" using PS otyk_trans[OF oy12] by blast
          show ?thesis
          proof (cases "r3 = Result 0")
            case True
            then obtain S where "sdisj q s3" "Dead s3 (bp q)" "sr.simp_rep s3 q S" using PS by auto
            then show ?thesis using True D[OF _ oy13] by blast
          next
            case False
            have rok_eq: "⋀v S. resok F ((ss⦇sb := b_off (sb ss)⦈)⦇sb := (sb (ss⦇sb := b_off (sb ss)⦈))⦇asm := A⦈⦈) v S ⟷
                                resok F ?Sb v S" by (simp add: resok_def)
            from False obtain S where r3: "r3 = Result 1" and sd3: "sdisj q s3" and rS3: "sr.simp_rep s3 q S"
              and rok: "resok F ?Sb (heap_MsLbool_C s3 rp) S"
              using PS rok_eq by auto
            note WR = sbool_write_release[OF al1 r sd ol rvo sd3 oy13 rS3 rok, unfolded Let_def]
            show ?thesis using r3 O[OF sd3 oy13 rS3 _ _ rok] WR by simp
          qed
        qed
        done
    qed
    define G where "G = (λ(res :: (unit, 8 word) exception_or_result) u.
      root_ptr_valid (heap_typing u) rp ∧ sdisj q (?rel u) ∧ otyk q s (?rel u) ∧ ssolve_boolR F ?Sb q out res (?rel u))"
    show ?thesis
      apply (rule runs_to_post_imp[where P="G"])
       supply BO[unfolded One_nat_def, runs_to_vcg] SLS[unfolded One_nat_def, runs_to_vcg]
       apply runs_to_vcg
       apply (all ‹(solves ‹use sr.simp_rep_valid[OF r1] in simp›)?›)
       subgoal premises P for s2 s3 S
       proof -
         have sd3: "sdisj q s3" and oy3: "otyk q ?S1 s3"
           and dd3: "Dead s3 (bp q)" and rS3: "sr.simp_rep s3 q S"
           using P by simp_all
         note rvrp3 = C(2)[OF otyk_otykD[OF oy3]]
         note sdT = C(3)[OF sd3 otyk_otykD[OF oy3]]
         note RT = C(4)[OF sd3 oy3 rS3]
         note DT = C(5)[OF sd3 otyk_otykD[OF oy3] dd3]
         show ?thesis using rvrp3 sdT RT DT by (auto simp: G_def ssolve_boolR_def)
       qed
       subgoal premises P for s2 s3 S
       proof -
         have sd3: "sdisj q s3" and oy3: "otyk q ?S1 s3" and rS3: "sr.simp_rep s3 q S"
           and rok: "resok F ?Sb (heap_MsLbool_C s3 rp) S"
           using P by simp_all
         note WR = sbool_write_release[OF al1 r sd ol rvo sd3 oy3 rS3 rok, unfolded Let_def]
         show ?thesis using WR by (auto simp: G_def)
       qed
      subgoal by (auto simp: G_def)
      done
  qed
  done

theorem (in core_global_addresses) ms_simp_solve_bool'_spec_full:
  fixes out :: "8 word ptr"
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and I: "Simp_Top.cinv F ss"
    and sub: "set F ⊆ set Cs" and e: "F = Cs ∨ ¬ satisfiable F"
    and sp: "simplify ≠ 0" and to: "turn_off ≠ 0"
    and av: "irep s av A" and la: "length A < 2^30"
    and xl: "ssloc q s (int.fp s av ∪ ptr_span out)" and rvo: "root_ptr_valid (heap_typing s) out"
  shows "ms_simp_solve_bool' q av simplify turn_off out ∙ s ⦃λr t. sdisj q t ∧ ssloc q t (ptr_span out) ∧
     (r = Result 0 ∨ r = Result 1) ∧
     (∃S. sr.simp_rep t q S ∧ (r = Result 0 ⟶ Dead t (bp q)) ∧
          (r = Result 1 ⟶ (∃v. cres Cs A (nv (sb ss)) v (model (sb S)) ∧
                                 heap_w8 t out = (if MsLbool_C.value_C v = 0 then 1 else 0))))⦄"
proof -
  have I2: "einv (ptr_val core.simp_collect_hook) F (ss⦇sb := (sb ss)⦇asm := A⦈⦈)"
    by (rule einv_asm[OF cinv_einv[OF I simp_collect_hook_nonnull]])
  have xa: "ssloc q s (int.fp s av)" and ol: "ssloc q s (ptr_span out)"
    using xl by (auto simp: ssloc_def)
  have av2: "int.rep s av (map word_of_int A)" "irange A" using av by (simp_all add: irep_def)
  note M = ms_simp_solve_bool'_spec[OF elim_fn_distinct r sd I2 sp to la av2 xa rvo ol]
  show ?thesis
  proof (rule runs_to_weaken[OF M])
    fix res :: "(unit, 8 word) exception_or_result" and t
    assume P: "sdisj q t ∧ otyk q s t ∧ ssolve_boolR F (ss⦇sb := (sb ss)⦇asm := A⦈⦈) q out res t"
    have ok1: "ssloc q t (ptr_span out)"
      using ol P ec_nsf_keep by (fastforce simp: ssloc_def otyk_def)
    show "sdisj q t ∧ ssloc q t (ptr_span out) ∧ (res = Result 0 ∨ res = Result 1) ∧
          (∃S. sr.simp_rep t q S ∧ (res = Result 0 ⟶ Dead t (bp q)) ∧
               (res = Result 1 ⟶ (∃v. cres Cs A (nv (sb ss)) v (model (sb S)) ∧
                                       heap_w8 t out = (if MsLbool_C.value_C v = 0 then 1 else 0))))"
    proof (cases "res = Result 0")
      case True
      then obtain S where rS: "sr.simp_rep t q S" and dd: "Dead t (bp q)" and sdt: "sdisj q t"
        using P unfolding ssolve_boolR_def by auto
      show ?thesis
        by (intro conjI disjI1 exI[of _ S]) (use True sdt ok1 rS dd in simp_all)
    next
      case False
      then obtain S v where r1: "res = Result 1" and rS: "sr.simp_rep t q S"
          and rok: "resok F (ss⦇sb := (sb ss)⦇asm := A⦈⦈) v S" and sdt: "sdisj q t"
          and hv: "heap_w8 t out = (if MsLbool_C.value_C v = 0 then 1 else 0)"
        using P unfolding ssolve_boolR_def by auto
      have cr: "cres Cs A (nv (sb ss)) v (model (sb S))" by (rule resok_cres[OF rok sub e])
      show ?thesis
        by (intro conjI disjI2 exI[of _ S]) (use r1 sdt ok1 rS cr hv in auto)
    qed
  qed
qed

subsection ‹‹ms_simp_solve_literals››

definition aspre :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ sst ⇒ int list ⇒ lifted_globals ⇒ bool" where
  "aspre q s ss xs u ≡ sr.simp_rep u q (ss⦇sb := (sb ss)⦇asm := xs⦈⦈) ∧ sdisj q u ∧ simp_step q s u"

lemma aspre_init:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s"
  shows "aspre q s ss (asm (sb ss)) s"
proof -
  have "ss⦇sb := (sb ss)⦇asm := asm (sb ss)⦈⦈ = ss" by simp
  then show ?thesis using r sd simp_step_refl[of q s] by (simp add: aspre_def)
qed

lemma aspre_core_step:
  assumes S: "aspre q s ss xs u" and st: "sstep u (bp q) {} t" and sk: "sskeep q u t"
    and rb: "solver_rep t (bp q) ((sb ss)⦇asm := ys⦈)"
  shows "aspre q s ss ys t"
proof -
  have ru: "sr.simp_rep u q (ss⦇sb := (sb ss)⦇asm := xs⦈⦈)" and su: "simp_step q s u"
    using S by (simp_all add: aspre_def)
  have hk: "coll_hook (hooks ((sb ss)⦇asm := ys⦈)) ≠ 0 ⟶ coll_ctx (hooks ((sb ss)⦇asm := ys⦈)) = ptr_val q"
    using sr.simp_rep_ctx[OF ru] by simp
  have eqs: "(ss⦇sb := (sb ss)⦇asm := xs⦈⦈)⦇sb := (sb ss)⦇asm := ys⦈⦈ = ss⦇sb := (sb ss)⦇asm := ys⦈⦈" by simp
  note CS = sr.simp_rep_core_step[OF ru st rb _ sskeep_ssded[OF sk] hk]
  obtain B where b: "sfresh u (sfp u (bp q)) B" "lframe (sfp u (bp q) ∪ B ∪ {}) u t" "sfp t (bp q) ⊆ sfp u (bp q) ∪ B"
    using st by (auto simp: sstep_def)
  have fs: "sfp u (bp q) ⊆ sr.ssfp u q" by (rule sr.sfp_ssfp)
  have st1: "simp_step q u t"
    unfolding simp_step_def
  proof (intro exI[of _ B] conjI)
    show "sfresh u (sr.ssfp u q) B" using b(1) fs by (auto simp: sfresh_def)
    show "lframe (sr.ssfp u q ∪ B) u t" by (rule lframe_mono[OF b(2)]) (use fs in blast)
    show "sr.ssfp t q ⊆ sr.ssfp u q ∪ B" using CS b(3) by blast
  qed
  show ?thesis
    unfolding aspre_def using CS[unfolded eqs] sskeep_sdisj[OF sk] simp_step_trans[OF su st1] by simp
qed

lemma aspre_size0:
  assumes S: "aspre q s ss xs u"
  shows "aspre q s ss [] (heap_MsIntVec_C_update (λh. h(PTR(MsIntVec_C) &(q→[''base_C'', ''assumptions_C'']) :=
            MsIntVec_C.size_C_update (λ_. 0) (h (PTR(MsIntVec_C) &(q→[''base_C'', ''assumptions_C'']))))) u)"
proof -
  let ?t = "heap_MsIntVec_C_update (λh. h(PTR(MsIntVec_C) &(q→[''base_C'', ''assumptions_C'']) :=
            MsIntVec_C.size_C_update (λ_. 0) (h (PTR(MsIntVec_C) &(q→[''base_C'', ''assumptions_C'']))))) u"
  have ru: "sr.simp_rep u q (ss⦇sb := (sb ss)⦇asm := xs⦈⦈)" and sdu: "sdisj q u"
    using S by (simp_all add: aspre_def)
  have bp_eq: "PTR(MsIntVec_C) &(bp q→[''assumptions_C'']) = PTR(MsIntVec_C) &(q→[''base_C'', ''assumptions_C''])"
    by simp
  note Z = asm_size0u[OF sr.simp_rep_base[OF ru], unfolded bp_eq]
  have e0: "?t = heap_MsSolver_C_map (bp q) (λ_. isfld IAssumptions (MsIntVec_C.size_C_update (λ_. 0)) (heap_MsSolver_C u (bp q))) u"
    unfolding solver_map_ivec[of "bp q" IAssumptions, unfolded bp_eq] by simp
  have sk: "sskeep q u ?t" unfolding e0 by (rule sskeep_smap[OF sskeep_refl[OF sdu]])
  show ?thesis
    by (rule aspre_core_step[OF S conjunct2[OF Z] sk]) (use conjunct1[OF Z] in simp)
qed

lemma aspre_push:
  assumes S: "aspre q s ss xs u"
  shows "ms_vec_push' (PTR(MsIntVec_C) &(q→[''base_C'', ''assumptions_C''])) (lit_of l) ∙ u ⦃λr t.
     (r = Result 1 ∧ aspre q s ss (xs @ [lit_of l]) t) ∨ (r = Result 0 ∧ t = u)⦄"
proof -
  have ru: "sr.simp_rep u q (ss⦇sb := (sb ss)⦇asm := xs⦈⦈)" and sdu: "sdisj q u"
    using S by (simp_all add: aspre_def)
  have bp_eq: "PTR(MsIntVec_C) &(bp q→[''assumptions_C'']) = PTR(MsIntVec_C) &(q→[''base_C'', ''assumptions_C''])"
    by simp
  have iv_eq: "ivp (bp q) IAssumptions = PTR(MsIntVec_C) &(q→[''base_C'', ''assumptions_C''])" by simp
  note F = runs_to_partial_runs_to_fuse[OF ms_vec_push'_sk[OF sskeep_refl[OF sdu], of "ivp (bp q) IAssumptions" "lit_of l", unfolded iv_eq]
             asm_push[OF sr.simp_rep_base[OF ru], of l, unfolded bp_eq]]
  show ?thesis
    apply (rule runs_to_weaken[OF F])
    subgoal premises P for res t
      using P aspre_core_step[OF S, of t "xs @ [lit_of l]"] by auto
    done
qed

lemma sfill_asm_spec:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and lo: "salits_ok s q a (unat n)"
  shows "fill' (PTR(MsIntVec_C) &(q→[''base_C'', ''assumptions_C''])) a n ∙ s ⦃λr t.
     (r = Result 1 ∧ aspre q s ss (alits_val s a (unat n)) t) ∨ (r = Result 0 ∧ (∃xs. aspre q s ss xs t))⦄"
proof -
  note S0 = aspre_init[OF r sd]
  note Z = aspre_size0[OF S0]
  have eqv: "IS_VALID(MsIntVec_C) s (PTR(MsIntVec_C) &(q→[''base_C'', ''assumptions_C'']))"
    using solver_ivp_valid[OF solver_rep_valid[OF sr.simp_rep_base[OF r]], of IAssumptions] by simp
  have PU: "ms_vec_push' (PTR(MsIntVec_C) &(q→[''base_C'', ''assumptions_C''])) (lit_of l) ∙ u ⦃Q⦄"
    if "aspre q s ss xs u" "⋀t. aspre q s ss (xs @ [lit_of l]) t ⟹ Q (Result 1) t" "Q (Result 0) u" for u xs l Q
    by (rule runs_to_weaken[OF aspre_push[OF that(1)]]) (use that(2,3) in auto)
  show ?thesis
    unfolding fill'_def
    apply runs_to_vcg
     apply (rule eqv)
    apply (rule runs_to_whileLoop_exn'[where
          I="λr u. (∀i. r = Result i ⟶ unat i ≤ unat n ∧ aspre q s ss (alits_val s a (unat i)) u) ∧
                   (∀e. r = Exn e ⟶ e = 0 ∧ (∃xs. aspre q s ss xs u))" and
          R="measure (λ(i, u). unat n - unat i)"])
    subgoal premises P for i u
    proof -
      have le: "unat i ≤ unat n" and S: "aspre q s ss (alits_val s a (unat i)) u" using P(1) by simp_all
      have st: "simp_step q s u" using S by (simp add: aspre_def)
      have lt: "unat i < unat n" using P(2) by (simp add: word_less_nat_alt)
      note C = slits_cell[OF lo st lt]
      have ui: "uint i = int (unat i)" by (rule uint_nat)
      have C': "IS_VALID(MsLit_C) u (a +⇩p uint i)" "heap_MsLit_C u (a +⇩p uint i) = heap_MsLit_C s (a +⇩p int (unat i))"
        using C by (simp_all only: ui)
      have i1: "unat (i + 1) = Suc (unat i)" by (rule unatSuc2[OF less_is_non_zero_p1[OF P(2)]])
      have E: "alits_val s a (unat i) @ [lit_of (heap_MsLit_C u (a +⇩p uint i))] = alits_val s a (unat (i + 1))"
        by (simp only: i1 alits_val_Suc C'(2))
      have M: "unat n - unat (i + 1) < unat n - unat i" using i1 lt by simp
      have L: "unat (i + 1) ≤ unat n" using i1 lt by simp
      show ?thesis
        supply PU[runs_to_vcg]
        apply runs_to_vcg
          apply (rule C'(1))
         apply (rule S)
        using L M E S by auto
    qed
    subgoal premises P for i u
    proof -
      have le: "unat i ≤ unat n" and S: "aspre q s ss (alits_val s a (unat i)) u" using P(1) by simp_all
      have "unat n ≤ unat i" using P(2) by (simp add: word_less_nat_alt not_less)
      then have "i = n" using le by (metis le_antisym word_unat.Rep_inject)
      then show ?thesis using S by runs_to_vcg simp
    qed
    subgoal premises P for e u using P by runs_to_vcg auto
     apply simp
    using Z by (simp add: alits_val_def)
qed

lemma aspre_failw:
  assumes S: "aspre q s ss xs u"
  shows "sdisj q (sfailw q u) ∧ otyk q s (sfailw q u) ∧ ssolve_boolR F Sb q out (Result 0) (sfailw q u)"
proof -
  have ru: "sr.simp_rep u q (ss⦇sb := (sb ss)⦇asm := xs⦈⦈)" and sdu: "sdisj q u" and st: "simp_step q s u"
    using S by (simp_all add: aspre_def)
  note W = sfailw_rep[OF ru]
  have st1: "simp_step q u (sfailw q u)"
    by (rule simp_stepI[OF conjunct1[OF conjunct2[OF conjunct2[OF W]]] q_span_ssfp]) (use W in simp)
  have oy: "otyk q s (sfailw q u)" by (rule simp_step_otyk[OF simp_step_trans[OF st st1]])
  have sd': "sdisj q (sfailw q u)" using sdu W by (simp add: sdisj_def)
  have dd: "Dead (sfailw q u) (bp q)" by (rule DeadI[OF sr.simp_rep_base[OF conjunct1[OF W]]]) simp
  show ?thesis
    using sd' oy dd conjunct1[OF W] unfolding ssolve_boolR_def by blast
qed

theorem ms_simp_solve_literals'_spec:
  fixes out :: "8 word ptr"
  assumes ed: "elim_fn_distinct"
    and r: "sr.simp_rep s q ss" and sd: "sdisj q s"
    and I: "einv H F (ss⦇sb := (sb ss)⦇asm := alits_val s a (unat n)⦈⦈)"
    and sp: "simplify ≠ 0" and to: "turn_off ≠ 0" and nb: "unat n < 2^30"
    and lo: "salits_ok s q a (unat n)"
    and rvo: "root_ptr_valid (heap_typing s) out" and ol: "ssloc q s (ptr_span out)"
  shows "ms_simp_solve_literals' q a n simplify turn_off out ∙ s ⦃λr t. sdisj q t ∧ otyk q s t ∧
     ssolve_boolR F (ss⦇sb := (sb ss)⦇asm := alits_val s a (unat n)⦈⦈) q out r t⦄"
proof -
  let ?A = "alits_val s a (unat n)"
  let ?Sb = "ss⦇sb := (sb ss)⦇asm := ?A⦈⦈"
  obtain R X Z where w2: "simp_wf_full2 H F R X Z ?Sb" using I unfolding einv_def ebase_def by blast
  have nf: "¬ failed (sb ss)"
    using simp_wf_fullD(4)[OF simp_wf_full2D(1)[OF w2]] by simp
  have FL: "fill' (PTR(MsIntVec_C) &(q→[''base_C'', ''assumptions_C''])) a n ∙ s ⦃Q⦄"
    if "⋀u. aspre q s ss ?A u ⟹ Q (Result 1) u"
       "⋀u. (∃xs. aspre q s ss xs u) ⟹ Q (Result 0) u" for Q
    by (rule runs_to_weaken[OF sfill_asm_spec[OF r sd lo]]) (use that in auto)
  define G0 where "G0 = (λ(res :: (unit, 8 word) exception_or_result) t.
    sdisj q t ∧ otyk q s t ∧ ssolve_boolR F ?Sb q out res t)"
  show ?thesis
    apply (rule runs_to_post_imp[where P="G0"])
     apply (unfold ms_simp_solve_literals'_def)
     supply FL[runs_to_vcg] MsLbool_C.runs_to_guard_with_fresh_stack_ptr[runs_to_vcg del]
     apply runs_to_vcg
     apply (all ‹(solves ‹use sr.simp_rep_valid[OF r] simp_rep_failed[OF r] nf in simp›)?›)
     subgoal premises P0 for u
       apply (rule MsLbool_C.runs_to_guard_with_fresh_stack_ptr)
       subgoal premises P for d rp vs
       proof -
         let ?rel = "heap_MsLbool_C.stack_ptr_release 1 rp"
         have S: "aspre q s ss ?A u" using P0 by simp
         have ru: "sr.simp_rep u q ?Sb" and sdu: "sdisj q u" and stu: "simp_step q s u"
           using S by (simp_all add: aspre_def)
         have oyu: "otyk q s u" by (rule simp_step_otyk[OF stu])
         note Ou = ssloc_otyk_keep[OF ol rvo refl oyu]
         have al1: "(rp, d) ∈ stack_allocs 1 𝒮 TYPE(MsLbool_C) (heap_typing u)" using P by simp
         let ?S1 = "heap_MsLbool_C.stack_ptr_acquire 1 vs rp d u"
         note C = er_cellL[where ?vs1.0=vs, OF al1 ru sdu]
         have r1: "sr.simp_rep ?S1 q ?Sb" and sd1: "sdisj q ?S1" and rv1: "root_ptr_valid (heap_typing ?S1) rp"
           and cm: "∀a∈ptr_span rp. a ∉ sr.ssfp ?S1 q ∧ fst (heap_typing ?S1 a) ∧ a ∉ stack_free (heap_typing ?S1)"
           using C(1) by blast+
         have nfSb: "¬ failed (sb ?Sb)" using nf by simp
         have BO: "ms_solver_budget_off' (bp q) ∙ ?S1 ⦃Q⦄"
           if "⋀s2. sdisj q s2 ⟹ simp_step q ?S1 s2 ⟹
                     sr.simp_rep s2 q (?Sb⦇sb := b_off (sb ?Sb)⦈) ⟹ Q (Result 1) s2"
           for Q :: "(unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool"
           by (rule runs_to_weaken[OF ms_solver_budget_off'_simp[OF r1 sd1 nfSb]]) (use that in auto)
         have SLV: "ms_simp_solve' q simplify turn_off rp ∙ s2 ⦃Q⦄"
           if b2: "sdisj q s2" "simp_step q ?S1 s2" "sr.simp_rep s2 q (?Sb⦇sb := b_off (sb ?Sb)⦈)"
             and D: "⋀s3 S'. sdisj q s3 ⟹ otyk q ?S1 s3 ⟹ Dead s3 (bp q) ⟹ sr.simp_rep s3 q S' ⟹ Q (Result 0) s3"
             and O: "⋀s3 S'. sdisj q s3 ⟹ otyk q ?S1 s3 ⟹ sr.simp_rep s3 q S' ⟹
                       IS_VALID(MsLbool_C) s3 rp ⟹ IS_VALID(8 word) s3 out ⟹
                       resok F ?Sb (heap_MsLbool_C s3 rp) S' ⟹ Q (Result 1) s3"
           for s2 and Q :: "(unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool"
         proof -
           have oy12: "otyk q ?S1 s2" by (rule simp_step_otyk[OF b2(2)])
           have tyo_rp: "∀a∈ptr_span rp. heap_typing s2 a = heap_typing ?S1 a ∧ a ∉ sr.ssfp s2 q"
             using oy12 cm by (auto simp: otyk_def)
           have rvrp2: "root_ptr_valid (heap_typing s2) rp"
             by (rule root_ptr_valid_cong[OF rv1]) (use tyo_rp in simp)
           have olrp2: "ssloc q s2 (ptr_span rp)"
             using cm tyo_rp ec_nsf_keep by (fastforce simp: ssloc_def)
           have I2: "einv H F (?Sb⦇sb := b_off (sb ?Sb)⦈)" by (rule einv_ctr[OF I])
           have al2: "length (asm (sb (?Sb⦇sb := b_off (sb ?Sb)⦈))) < 2^30" using nb by (simp add: alits_val_def)
           note M = ms_simp_solve'_full_einv[OF ed b2(3) b2(1) I2 sp to al2 rvrp2 olrp2]
           show ?thesis
             apply (rule runs_to_weaken[OF M])
             subgoal premises PS for r3 s3
             proof -
               have oy13: "otyk q ?S1 s3" using PS otyk_trans[OF oy12] by blast
               show ?thesis
               proof (cases "r3 = Result 0")
                 case True
                 then obtain S' where "sdisj q s3" "Dead s3 (bp q)" "sr.simp_rep s3 q S'" using PS by auto
                 then show ?thesis using True D[OF _ oy13] by blast
               next
                 case False
                 have rok_eq: "⋀v S'. resok F (?Sb⦇sb := b_off (sb ?Sb)⦈) v S' ⟷ resok F ?Sb v S'"
                   by (simp add: resok_def)
                 from False obtain S' where r3: "r3 = Result 1" and sd3: "sdisj q s3" and rS3: "sr.simp_rep s3 q S'"
                   and rok: "resok F ?Sb (heap_MsLbool_C s3 rp) S'"
                   using PS rok_eq by auto
                 note WR = sbool_write_release[OF al1 ru sdu conjunct1[OF Ou] conjunct1[OF conjunct2[OF Ou]] sd3 oy13 rS3 rok, unfolded Let_def]
                 show ?thesis using r3 O[OF sd3 oy13 rS3 _ _ rok] WR by simp
               qed
             qed
             done
         qed
         define G where "G = (λ(res :: (unit, 8 word) exception_or_result) w.
           root_ptr_valid (heap_typing w) rp ∧ G0 res (?rel w))"
         show ?thesis
           apply (rule runs_to_post_imp[where P="G"])
            supply BO[unfolded One_nat_def, runs_to_vcg] SLV[unfolded One_nat_def, runs_to_vcg]
            apply runs_to_vcg
            apply (all ‹(solves ‹use sr.simp_rep_valid[OF r1] in simp›)?›)
            subgoal premises Q for s2 s3 S'
            proof -
              have sd3: "sdisj q s3" and oy3: "otyk q ?S1 s3"
                and dd3: "Dead s3 (bp q)" and rS3: "sr.simp_rep s3 q S'"
                using Q by simp_all
              note rvrp3 = C(2)[OF otyk_otykD[OF oy3]]
              note sdT = C(3)[OF sd3 otyk_otykD[OF oy3]]
              note RT = C(4)[OF sd3 oy3 rS3]
              note DT = C(5)[OF sd3 otyk_otykD[OF oy3] dd3]
              show ?thesis using rvrp3 sdT RT DT otyk_trans[OF oyu] by (auto simp: G_def G0_def ssolve_boolR_def)
            qed
            subgoal premises Q for s2 s3 S'
            proof -
              have sd3: "sdisj q s3" and oy3: "otyk q ?S1 s3" and rS3: "sr.simp_rep s3 q S'"
                and rok: "resok F ?Sb (heap_MsLbool_C s3 rp) S'"
                using Q by simp_all
              note WR = sbool_write_release[OF al1 ru sdu conjunct1[OF Ou] conjunct1[OF conjunct2[OF Ou]] sd3 oy3 rS3 rok, unfolded Let_def]
              show ?thesis using WR otyk_trans[OF oyu] by (auto simp: G_def G0_def)
            qed
           subgoal by (auto simp: G_def)
           done
       qed
       done
     subgoal premises P for u
       using P sr.simp_rep_valid by (auto simp: aspre_def)
     subgoal premises P for u
       using P aspre_failw[of q s ss _ u F ?Sb out] by (auto simp: G0_def)
    subgoal by (simp add: G0_def)
    done
qed

theorem (in core_global_addresses) ms_simp_solve_literals'_spec_full:
  fixes out :: "8 word ptr"
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and I: "Simp_Top.cinv F ss"
    and sub: "set F ⊆ set Cs" and e: "F = Cs ∨ ¬ satisfiable F"
    and sp: "simplify ≠ 0" and to: "turn_off ≠ 0" and nb: "unat n < 2^30"
    and lo: "salits_ok s q a (unat n)"
    and rvo: "root_ptr_valid (heap_typing s) out" and ol: "ssloc q s (ptr_span out)"
  shows "ms_simp_solve_literals' q a n simplify turn_off out ∙ s ⦃λr t. sdisj q t ∧ ssloc q t (ptr_span out) ∧
     (r = Result 0 ∨ r = Result 1) ∧
     (∃S. sr.simp_rep t q S ∧ (r = Result 0 ⟶ Dead t (bp q)) ∧
          (r = Result 1 ⟶ (∃v. cres Cs (alits_val s a (unat n)) (nv (sb ss)) v (model (sb S)) ∧
                                 heap_w8 t out = (if MsLbool_C.value_C v = 0 then 1 else 0))))⦄"
proof -
  let ?A = "alits_val s a (unat n)"
  have I2: "einv (ptr_val core.simp_collect_hook) F (ss⦇sb := (sb ss)⦇asm := ?A⦈⦈)"
    by (rule einv_asm[OF cinv_einv[OF I simp_collect_hook_nonnull]])
  note M = ms_simp_solve_literals'_spec[OF elim_fn_distinct r sd I2 sp to nb lo rvo ol]
  show ?thesis
  proof (rule runs_to_weaken[OF M])
    fix res :: "(unit, 8 word) exception_or_result" and t
    assume P: "sdisj q t ∧ otyk q s t ∧ ssolve_boolR F (ss⦇sb := (sb ss)⦇asm := ?A⦈⦈) q out res t"
    have ok1: "ssloc q t (ptr_span out)"
      using ol P ec_nsf_keep by (fastforce simp: ssloc_def otyk_def)
    show "sdisj q t ∧ ssloc q t (ptr_span out) ∧ (res = Result 0 ∨ res = Result 1) ∧
          (∃S. sr.simp_rep t q S ∧ (res = Result 0 ⟶ Dead t (bp q)) ∧
               (res = Result 1 ⟶ (∃v. cres Cs ?A (nv (sb ss)) v (model (sb S)) ∧
                                       heap_w8 t out = (if MsLbool_C.value_C v = 0 then 1 else 0))))"
    proof (cases "res = Result 0")
      case True
      then obtain S where rS: "sr.simp_rep t q S" and dd: "Dead t (bp q)" and sdt: "sdisj q t"
        using P unfolding ssolve_boolR_def by auto
      show ?thesis
        by (intro conjI disjI1 exI[of _ S]) (use True sdt ok1 rS dd in simp_all)
    next
      case False
      then obtain S v where r1: "res = Result 1" and rS: "sr.simp_rep t q S"
          and rok: "resok F (ss⦇sb := (sb ss)⦇asm := ?A⦈⦈) v S" and sdt: "sdisj q t"
          and hv: "heap_w8 t out = (if MsLbool_C.value_C v = 0 then 1 else 0)"
        using P unfolding ssolve_boolR_def by auto
      have cr: "cres Cs ?A (nv (sb ss)) v (model (sb S))" by (rule resok_cres[OF rok sub e])
      show ?thesis
        by (intro conjI disjI2 exI[of _ S]) (use r1 sdt ok1 rS cr hv in auto)
    qed
  qed
qed

end