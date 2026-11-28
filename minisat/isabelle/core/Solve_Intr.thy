(* Finding F-E1 (isabelle/SIMP_PLAN.md): ms_solver_solve' from a state that
   satisfies API except the empty propagation queue (qh = |trail|).  After an
   interrupted backward subsumption (A11) the turned-off simplifier leaves
   qh rewound; solver_wf (W7 at qh) still holds.  The first search call then
   propagates from qh (the search spec Search2.ms_solver_search'_spec needs
   only SL, not qh = |trail|), and every later restart starts from the full
   srch_undef state the search returns.  So the full result of
   Solve.ms_solver_solve'_spec holds from API0 = API without the qh conjunct.
   The proofs below are those of Solve/Search3 with the relaxed entry. *)
theory Solve_Intr
  imports "MiniSat_AC2.Search3"
begin

section ‹The relaxed entry state›

definition API0 :: "formula ⇒ cst ⇒ bool" where
  "API0 F0 cs ⟷ solver_wf cs ∧ tlim cs = [] ∧ AINV F0 cs ∧ DC cs"

lemma API_API0: "API F0 cs ⟹ API0 F0 cs"
  by (simp add: API_def API0_def)

lemma API0_not_ok: "API0 F0 cs ⟹ ¬ ok cs ⟹ API F0 cs"
  by (simp add: API_def API0_def)

definition srch_undef0 :: "formula ⇒ lit list ⇒ cst ⇒ bool" where
  "srch_undef0 F0 A cs ⟷ SL F0 A cs ∧ tlim cs = []"

lemma srch_undef_0: "srch_undef F0 A cs ⟹ srch_undef0 F0 A cs"
  by (simp add: srch_undef_def srch_undef0_def)

lemma srch_undef0_scal:
  "srch_undef0 F0 A cs ⟹ srch_scal cs cs' ⟹ confl cs' = confl cs ⟹ srch_undef0 F0 A cs'"
  using srch_scal_SL[of cs cs' F0 A] srch_scalD[of cs cs'] by (simp add: srch_undef0_def)

theorem solve_start0:
  assumes api: "API0 F0 cs" and okc: "ok cs"
  shows "srch_undef0 F0 A (solve_init cs A)"
proof -
  let ?c = "solve_init cs A"
  have wf0: "solver_wf cs" and t: "tlim cs = []"
    and ai: "AINV F0 cs" and dc: "DC cs" using api by (simp_all add: API0_def)
  have wf: "solver_wf ?c"
    by (rule wf_frame[OF wf0]) (use solver_wfD(9)[OF wf0] in ‹simp_all add: solve_init_def W8_def›)
  have "ASM ?c" by (rule ASM_level0) (use solver_wfD(3)[OF wf] t in ‹simp_all add: solve_init_def›)
  moreover have "AINV F0 ?c" using ai AINV_cong[OF alpha_cong, of ?c cs] by (simp add: solve_init_def)
  moreover have "DC ?c" using dc by (simp add: DC_def solve_init_def clits_def cl_def)
  ultimately show ?thesis using wf okc t by (simp add: srch_undef0_def SL_def PF_def solve_init_def)
qed

section ‹The search contract from the relaxed entry›

definition search_hyp0 :: "formula ⇒ lit list ⇒ MsSolver_C ptr ⇒ bool" where
  "search_hyp0 F0 A p ⟷ (∀u c lim st. solver_rep u p c ⟶ srch_undef0 F0 A c ⟶ length A < 2^30 ⟶
       0 ≤ lim ⟶ lim ≤ INT_MAX ⟶ sloc u p (ptr_span st) ⟶ IS_VALID(MsLbool_C) u st ⟶
       ms_solver_search' p lim st ∙ u ⦃λr t. sstep u p (ptr_span st) t ∧
          (∀x∈ptr_span st. heap_typing t x = heap_typing u x) ∧ (∃c'. solver_rep t p c') ∧
          ((r = Result 0 ∧ Dead t p) ∨
           (r = Result 1 ∧ (∃c'. solver_rep t p c' ∧ sres_ok F0 A (heap_MsLbool_C t st) c')))⦄)"

lemma search_hyp0_D:
  assumes "search_hyp0 F0 A p" "solver_rep u p c" "srch_undef0 F0 A c" "length A < 2^30"
    "sloc u p (ptr_span st)" "IS_VALID(MsLbool_C) u st" "0 ≤ lim" "lim ≤ INT_MAX"
  shows "ms_solver_search' p lim st ∙ u ⦃λr t. sstep u p (ptr_span st) t ∧
          (∀x∈ptr_span st. heap_typing t x = heap_typing u x) ∧ (∃c'. solver_rep t p c') ∧
          ((r = Result 0 ∧ Dead t p) ∨ (r = Result 1 ∧ svQ F0 A p st t))⦄"
  using assms unfolding search_hyp0_def svQ_def by blast

theorem search_hyp0_holds:
  assumes CH: "conf_fail_hyp p" and alb: "length A < 2^30"
  shows "search_hyp0 F0 A p"
  unfolding search_hyp0_def
proof (intro allI impI)
  fix u c lim st
  assume rep: "solver_rep u p c" and su: "srch_undef0 F0 A c" and lo: "sloc u p (ptr_span st)"
    and vo: "IS_VALID(MsLbool_C) u st"
  have sl: "SL F0 A c" and t0: "tlim c = []" using su by (simp_all add: srch_undef0_def)
  have di: "dlinv A c" by (rule dlinv_nil[OF t0])
  have E: "fin_ok F0 A p st t ⟹ ∃c'. solver_rep t p c' ∧ sres_ok F0 A (heap_MsLbool_C t st) c'" for t
    unfolding fin_ok_def sres_ok_def by blast
  show "ms_solver_search' p lim st ∙ u ⦃λr t. sstep u p (ptr_span st) t ∧
          (∀x∈ptr_span st. heap_typing t x = heap_typing u x) ∧ (∃c'. solver_rep t p c') ∧
          ((r = Result 0 ∧ Dead t p) ∨
           (r = Result 1 ∧ (∃c'. solver_rep t p c' ∧ sres_ok F0 A (heap_MsLbool_C t st) c')))⦄"
    by (rule runs_to_weaken[OF ms_solver_search'_spec[OF CH rep sl di alb lo vo]]) (use E in ‹auto simp: srch_post_def›)
qed


theorem search_hyp0_full: "length A < 2^30 ⟹ search_hyp0 F0 A p"
  by (rule search_hyp0_holds[OF conf_fail_hyp_holds])

section ‹One restart from the relaxed entry›

lemma sv_tl_spec0:
  assumes rep: "solver_rep u p c" and su: "srch_undef0 F0 A c" and al: "length A < 2^30"
    and H: "search_hyp0 F0 A p" and st: "sloc u p (ptr_span st)" "IS_VALID(MsLbool_C) u st"
    and r0: "0 ≤ restart" "restart ≤ INT_MAX"
  shows "sv_tl p st restart b ∙ u ⦃λr t. sstep u p (ptr_span st) t ∧
           (∀x∈ptr_span st. heap_typing t x = heap_typing u x) ∧ (∃c'. solver_rep t p c') ∧
           svR F0 A p st restart r t⦄"
proof -
  have fail: "sstep u p (ptr_span st) t ∧ (∀x∈ptr_span st. heap_typing t x = heap_typing u x)"
    if "sstep u p {} t" for t
    using sstep_mono[OF that] sstep0_typing[OF that st(1)] by simp
  have bt: "sv_bt p restart ∙ t0 ⦃λr t. sstep u p (ptr_span st) t ∧
           (∀x∈ptr_span st. heap_typing t x = heap_typing u x) ∧ (∃c'. solver_rep t p c') ∧
           svR F0 A p st restart r t⦄"
    if s0: "sstep u p (ptr_span st) t0" "∀x∈ptr_span st. heap_typing t0 x = heap_typing u x"
       "svQ F0 A p st t0" for t0
  proof (rule runs_to_weaken[OF sv_bt_spec[OF s0(3) r0(1) r0(2)]])
    fix r t
    assume P: "sstep t0 p {} t ∧ (∃c'. solver_rep t p c') ∧
           (∀rs'. r = Result rs' ⟶ rs' = restart + 1 ∧ restart < INT_MAX ∧ t = t0) ∧
           (∀e. r = Exn (Inl e) ⟶ e = 0 ∧ Dead t p) ∧ (∀e. r = Exn (Inr e) ⟶ t = t0)"
    have xl: "xloc t0 p (ptr_span st)" by (rule xloc_step[OF s0(1) st(1)[unfolded sloc_xloc] s0(2)])
    have L: "sstep u p (ptr_span st) t ∧ (∀x∈ptr_span st. heap_typing t x = heap_typing t0 x)"
      by (rule sstep_trans_local[OF s0(1)]) (use P xl in ‹auto simp: xloc_def›)
    show "sstep u p (ptr_span st) t ∧ (∀x∈ptr_span st. heap_typing t x = heap_typing u x) ∧
          (∃c'. solver_rep t p c') ∧ svR F0 A p st restart r t"
      using L P s0 by (auto simp: svR_def)
  qed
  show ?thesis
    unfolding sv_tl_fold
    supply ms_real_from_int'_spec[THEN iffD2, OF allI, runs_to_vcg]
      ms_real_mul'_spec[THEN iffD2, OF allI, runs_to_vcg]
      ms_real_to_int'_spec[THEN iffD2, OF allI, runs_to_vcg]
      runs_to_weaken[OF search_hyp0_D[OF H rep su al st], runs_to_vcg]
      runs_to_weaken[OF solver_fail'_solver[OF rep, where X="{}"], runs_to_vcg]
    apply runs_to_vcg
    apply (all ‹(fastforce simp: svR_def dest: fail)?›)
    apply (rule bt; simp)
    done
qed

lemma sv_stk_spec0:
  assumes rep: "solver_rep u p c" and su: "srch_undef0 F0 A c" and al: "length A < 2^30"
    and H: "search_hyp0 F0 A p" and st: "sloc u p (ptr_span st)" "IS_VALID(MsLbool_C) u st"
    and r0: "0 ≤ restart" "restart ≤ INT_MAX"
  shows "sv_stk p st restart ∙ u ⦃λr t. sstep u p (ptr_span st) t ∧
           (∀x∈ptr_span st. heap_typing t x = heap_typing u x) ∧ (∃c'. solver_rep t p c') ∧
           svR F0 A p st restart r t⦄"
  unfolding sv_stk_def
  apply (rule MsReal_C.runs_to_guard_with_fresh_stack_ptr)
  subgoal premises PA for d ptr vs
  proof -
    have al': "(ptr, d) ∈ stack_allocs 1 𝒮 TYPE(MsReal_C) (heap_typing u)" using PA by (simp add: One_nat_def)
    let ?R = "λr t. (∀x∈ptr_span st. heap_typing t x = heap_typing u x) ∧ svR F0 A p st restart r t"
    have xst: "xloc u p (ptr_span st)" using st(1) by (simp add: sloc_xloc)
    have ds: "ptr_span st ∩ ptr_span ptr = {}"
      by (rule disj_stack_free[OF xloc_not_sf[OF xst]]) (use stack_alloc_facts(2)[OF al'] in simp)
    show ?thesis
      apply (rule runs_to_weaken[OF real_stack_wrapV_s[OF rep al', where Y="ptr_span st" and R="?R"]])
        defer
      subgoal premises P for r t
      proof -
        have "ptr_span st ∩ ptr_span ptr = {}" "ptr_span ptr ∩ ptr_span st = {}" using ds by blast+
        then show ?thesis
          using svR_frame[OF P(1)[THEN conjunct2] P(3) P(2)] typing_keep[OF P(1)[THEN conjunct1] P(3)] by simp
      qed
      subgoal for r t using svR_rep by auto
      subgoal premises P for s1
      proof -
        have r1: "solver_rep s1 p c" and sf1: "sfp s1 p = sfp u p" and vb: "IS_VALID(MsReal_C) s1 ptr"
          and xb: "xloc s1 p (ptr_span ptr)" and fr1: "lframe (ptr_span ptr) u s1"
          using P by simp_all
        have xs1: "xloc s1 p (ptr_span st) ∧ (∀x∈ptr_span st. heap_typing s1 x = heap_typing u x)"
          by (rule xloc_frame[OF xst fr1 ds sf1])
        have xX: "xloc s1 p (ptr_span ptr ∪ ptr_span st)" using xb xs1 by (auto simp: xloc_def)
        have K: "sv_tl p st restart ptr ∙ s2 ⦃λr t. sstep s1 p (ptr_span ptr ∪ ptr_span st) t ∧
                   (∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧ (∃c'. solver_rep t p c') ∧ ?R r t⦄"
          if f2: "lframe (ptr_span ptr) s1 s2" and t2: "heap_typing s2 = heap_typing s1" for s2
        proof -
          note CW = cell_write_step[OF r1 f2 t2 xX Un_upper1]
          have xs2: "xloc s2 p (ptr_span st)" using xs1 CW t2 by (auto simp: xloc_def)
          have vs2: "IS_VALID(MsLbool_C) s2 st"
            using st(2) t2 lframe_valid[OF fr1, of st] ds by (simp add: Int_commute)
          show ?thesis
          proof (rule runs_to_weaken[OF sv_tl_spec0[OF CW[THEN conjunct1] su al H xs2[folded sloc_xloc] vs2 r0]])
            fix r t
            assume Q: "sstep s2 p (ptr_span st) t ∧ (∀x∈ptr_span st. heap_typing t x = heap_typing s2 x) ∧
                       (∃c'. solver_rep t p c') ∧ svR F0 A p st restart r t"
            have xX2: "xloc s2 p (ptr_span ptr ∪ ptr_span st)" using xX CW t2 by (auto simp: xloc_def)
            have "sstep s1 p (ptr_span ptr ∪ ptr_span st) t"
              by (rule sstep_trans_xloc[OF CW[THEN conjunct2, THEN conjunct2, THEN conjunct1]]) (use Q xX2 in auto)
            moreover have "∀x∈ptr_span ptr. heap_typing t x = heap_typing s2 x"
              by (rule sstep_typing_out[OF Q[THEN conjunct1]]) (use xb t2 CW ds in ‹auto simp: xloc_def›)
            ultimately show "sstep s1 p (ptr_span ptr ∪ ptr_span st) t ∧
                   (∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧ (∃c'. solver_rep t p c') ∧ ?R r t"
              using Q xs1 t2 by auto
          qed
        qed
        show ?thesis
          supply runs_to_weaken[OF ms_solver_luby'_spec[OF vb r0(2)], runs_to_vcg]
            runs_to_weaken[OF search_power'_spec, runs_to_vcg]
            runs_to_weaken[OF solver_fail'_solver[OF r1, where X="{}"], runs_to_vcg]
          apply runs_to_vcg
             apply (rule solver_rep_valid[OF r1])
          subgoal premises Pf for v t
          proof -
            have ex: "lframe (ptr_span ptr) s1 t ∧ heap_typing t = heap_typing s1"
              using Pf(2) by (auto split: if_splits simp: real_cell_lframe')
            note CW = cell_write_step[OF r1 ex[THEN conjunct1] ex[THEN conjunct2] xX Un_upper1]
            have xXt: "xloc t p (ptr_span ptr ∪ ptr_span st)" by (rule xloc_step[OF CW[THEN conjunct2, THEN conjunct2, THEN conjunct1] xX]) (use CW in blast)
            have FP: "sstep s1 p (ptr_span ptr ∪ ptr_span st) t' ∧ (∀x∈ptr_span ptr. heap_typing t' x = heap_typing s1 x) ∧
                      (∀x∈ptr_span st. heap_typing t' x = heap_typing u x)" if "sstep t p {} t'" for t'
            proof -
              have "sstep s1 p (ptr_span ptr ∪ ptr_span st) t'"
                by (rule sstep_trans_xloc[OF CW[THEN conjunct2, THEN conjunct2, THEN conjunct1] sstep_mono[OF that] _ xXt]) auto
              moreover have "∀x∈ptr_span ptr ∪ ptr_span st. heap_typing t' x = heap_typing t x"
                by (rule sstep_xloc_ty[OF that xXt])
              ultimately show ?thesis using CW xs1 by auto
            qed
            show ?thesis
              apply (rule runs_to_weaken[OF solver_fail'_solver[OF CW[THEN conjunct1], where X="{}"]])
              using FP by (auto simp: svR_def)
          qed
          subgoal premises Pg for v t
          proof -
            obtain w where tw: "t = heap_MsReal_C_update (λh. h(ptr := w)) s1" using Pg(2,3) by (auto split: if_splits)
            show ?thesis unfolding tw by (rule runs_to_weaken[OF K[OF real_cell_lframe]]) simp_all
          qed
          subgoal premises Ph for v
            by (rule runs_to_weaken[OF K[OF real_cell_lframe]]) simp_all
          done
      qed
      done
  qed
  done

lemma sv_iter_spec0:
  assumes rep: "solver_rep u p c" and su: "srch_undef0 F0 A c" and al: "length A < 2^30"
    and H: "search_hyp0 F0 A p" and st: "sloc u p (ptr_span st)" "root_ptr_valid (heap_typing u) st"
    and r0: "0 ≤ restart" "restart ≤ INT_MAX"
  shows "sv_iter p st (restart, b) ∙ u ⦃λr t. sstep u p (ptr_span st) t ∧
           (∀x∈ptr_span st. heap_typing t x = heap_typing u x) ∧ (∃c'. solver_rep t p c') ∧
           (∀rs' b'. r = Result (rs', b') ⟶ rs' = restart + 1 ∧ svI F0 A p st rs' b' t) ∧
           (∀e. r = Exn (Inl e) ⟶ e = 0 ∧ Dead t p) ∧ (∀e. r = Exn (Inr e) ⟶ svQ F0 A p st t)⦄"
proof -
  have vs: "IS_VALID(MsLbool_C) u st" by (rule core.root_ptr_valid_ptr_valid[OF st(2)])
  have vt: "IS_VALID(MsLbool_C) t st" if "∀x∈ptr_span st. heap_typing t x = heap_typing u x" for t
    by (rule core.root_ptr_valid_ptr_valid[OF root_ptr_valid_ty[OF st(2)]]) (use that in simp)
  show ?thesis
    unfolding sv_iter_fold
    apply (simp only: prod.case)
    supply runs_to_weaken[OF sv_stk_spec0[OF rep su al H st(1) vs r0], runs_to_vcg]
    apply runs_to_vcg
    using vt svR_rep lb_eqs(1)[OF svQ_lb] r0 by (auto simp: svR_def svI_def ms_lbool_equal'_spec lbool_eq_def)
qed

section ‹The restart loop›

definition svI0 where
  "svI0 F0 A p st (rs :: int) (b :: 8 word) t ⟷ svI F0 A p st rs b t ∨
     (0 ≤ rs ∧ rs ≤ INT_MAX ∧ b ≠ 0 ∧ heap_MsLbool_C t st = MsLbool_C 2 ∧
      (∃c. solver_rep t p c ∧ srch_undef0 F0 A c))"

lemma sv_loop_spec0:
  assumes rep: "solver_rep u p c" and al: "length A < 2^30"
    and st: "sloc u p (ptr_span st)" "root_ptr_valid (heap_typing u) st"
    and hu: "heap_MsLbool_C u st = MsLbool_C 2" "srch_undef0 F0 A c" and bb0: "bb0 ≠ 0"
  shows "whileLoop (λ(restart, ret) s. ret ≠ 0) (sv_iter p st) (0, bb0) ∙ u ⦃λr t.
           sstep u p (ptr_span st) t ∧ (∀x∈ptr_span st. heap_typing t x = heap_typing u x) ∧
           (∃c'. solver_rep t p c') ∧ svL F0 A p st r t⦄"
proof -
  note H = search_hyp_full[OF al, of F0 p] and H0 = search_hyp0_full[OF al, of F0 p]
  let ?I = "λr t. sstep u p (ptr_span st) t ∧ (∀x∈ptr_span st. heap_typing t x = heap_typing u x) ∧
           (∃c'. solver_rep t p c') ∧ (∀rs b. r = Result (rs, b) ⟶ svI0 F0 A p st rs b t) ∧
           (∀e. r = Exn (Inl e) ⟶ e = 0 ∧ Dead t p) ∧ (∀e. r = Exn (Inr e) ⟶ svQ F0 A p st t)"
  have xs: "xloc u p (ptr_span st)" using st(1) by (simp add: sloc_xloc)
  show ?thesis
  proof (rule runs_to_whileLoop_exn[where I="?I" and R="measure (λ((rs, b), t). nat (INT_MAX - rs))"])
    show "wf (measure (λ((rs, b), t). nat (INT_MAX - rs)))" by simp
    show "?I (Result (0, bb0)) u"
      using rep hu bb0 by (auto simp: svI0_def INT_MAX_def)
  next
    fix a t assume "¬ (case a of (restart, ret) ⇒ λs. ret ≠ 0) t" "?I (Result a) t"
    then show "sstep u p (ptr_span st) t ∧ (∀x∈ptr_span st. heap_typing t x = heap_typing u x) ∧
           (∃c'. solver_rep t p c') ∧ svL F0 A p st (Result a) t"
      by (cases a) (auto simp: svL_def svI_def svI0_def)
  next
    fix a t assume "?I (Exn a) t"
    then show "sstep u p (ptr_span st) t ∧ (∀x∈ptr_span st. heap_typing t x = heap_typing u x) ∧
           (∃c'. solver_rep t p c') ∧ svL F0 A p st (Exn a) t"
      by (auto simp: svL_def)
  next
    fix a t assume C: "(case a of (restart, ret) ⇒ λs. ret ≠ 0) t" and I: "?I (Result a) t"
    obtain rs b where a: "a = (rs, b)" by (cases a)
    have s1: "sstep u p (ptr_span st) t" and ty1: "∀x∈ptr_span st. heap_typing t x = heap_typing u x"
      and sv: "svI0 F0 A p st rs b t" using I a by auto
    have bn: "b ≠ 0" using C a by simp
    have rr: "0 ≤ rs" "rs ≤ INT_MAX" using sv by (auto simp: svI0_def svI_def)
    have xt: "xloc t p (ptr_span st)" by (rule xloc_step[OF s1 xs ty1])
    have rvt: "root_ptr_valid (heap_typing t) st" by (rule root_ptr_valid_ty[OF st(2)]) (use ty1 in simp)
    have W: "?I r t' ∧ (∀b'. r = Result b' ⟶ ((b', t'), (rs, b), t) ∈ measure (λ((rs, b), t). nat (INT_MAX - rs)))"
      if Q: "sstep t p (ptr_span st) t' ∧ (∀x∈ptr_span st. heap_typing t' x = heap_typing t x) ∧
           (∃c'. solver_rep t' p c') ∧
           (∀rs' b'. r = Result (rs', b') ⟶ rs' = rs + 1 ∧ svI F0 A p st rs' b' t') ∧
           (∀e. r = Exn (Inl e) ⟶ e = 0 ∧ Dead t' p) ∧ (∀e. r = Exn (Inr e) ⟶ svQ F0 A p st t')" for r t'
    proof -
      have "sstep u p (ptr_span st) t'"
        by (rule sstep_trans_xloc[OF s1 Q[THEN conjunct1] subset_refl xt])
      moreover have "∀x∈ptr_span st. heap_typing t' x = heap_typing u x" using Q ty1 by simp
      moreover have "∀b'. r = Result b' ⟶ ((b', t'), (rs, b), t) ∈ measure (λ((rs, b), t). nat (INT_MAX - rs))"
        using Q rr by (auto simp: svI_def)
      ultimately show ?thesis using Q by (auto simp: svI0_def)
    qed
    show "sv_iter p st a ∙ t ⦃λr t'. ?I r t' ∧ (∀b. r = Result b ⟶ ((b, t'), a, t) ∈ measure (λ((rs, b), t). nat (INT_MAX - rs)))⦄"
      unfolding a
    proof (cases "svI F0 A p st rs b t")
      case True
      obtain c1 where r1: "solver_rep t p c1" and su1: "srch_undef F0 A c1"
        using True bn by (auto simp: svI_def svQ_def sres_ok_def)
      show "sv_iter p st (rs, b) ∙ t ⦃λr t'. ?I r t' ∧ (∀b'. r = Result b' ⟶ ((b', t'), (rs, b), t) ∈ measure (λ((rs, b), t). nat (INT_MAX - rs)))⦄"
        by (rule runs_to_weaken[OF sv_iter_spec[OF r1 su1 al H xt[folded sloc_xloc] rvt rr]]) (rule W)
    next
      case False
      obtain c1 where r1: "solver_rep t p c1" and su1: "srch_undef0 F0 A c1"
        using False sv by (auto simp: svI0_def)
      show "sv_iter p st (rs, b) ∙ t ⦃λr t'. ?I r t' ∧ (∀b'. r = Result b' ⟶ ((b', t'), (rs, b), t) ∈ measure (λ((rs, b), t). nat (INT_MAX - rs)))⦄"
        by (rule runs_to_weaken[OF sv_iter_spec0[OF r1 su1 al H0 xt[folded sloc_xloc] rvt rr]]) (rule W)
    qed
  qed
qed

section ‹The body and ‹ms_solver_solve'››

lemma sv_body_spec0:
  assumes rep: "solver_rep s1 p c" and su: "srch_undef0 F0 A c" and al: "length A < 2^30"
    and xl: "xloc s1 p (ptr_span st ∪ ptr_span out)"
    and rvs: "root_ptr_valid (heap_typing s1) st" and rvo: "root_ptr_valid (heap_typing s1) out"
    and h2: "heap_MsLbool_C s1 st = MsLbool_C 2" and ds: "ptr_span out ∩ ptr_span st = {}"
  shows "sv_body p out st ∙ s1 ⦃λr t. sstep s1 p (ptr_span st ∪ ptr_span out) t ∧
           (∀x∈ptr_span st ∪ ptr_span out. heap_typing t x = heap_typing s1 x) ∧
           (∃c'. solver_rep t p c') ∧ bodyR F0 A p out r t⦄"
proof -
  have sl: "sloc s1 p (ptr_span st)" using xl by (auto simp: xloc_def sloc_def)
  have b0: "ms_lbool_equal' (heap_MsLbool_C s1 st) (MsLbool_C 2) ≠ 0"
    using h2 by (simp add: ms_lbool_equal'_spec lbool_eq_def)
  have FIN: "sv_fin p out st ∙ t ⦃λr t'. (∀v. r ≠ Result v) ∧ (∀e. r = Exn e ⟶
               sstep s1 p (ptr_span st ∪ ptr_span out) t' ∧
               (∀x∈ptr_span st ∪ ptr_span out. heap_typing t' x = heap_typing s1 x) ∧
               (∃c'. solver_rep t' p c') ∧ bodyR F0 A p out (Result e) t')⦄"
    if s0: "sstep s1 p (ptr_span st) t" and ty0: "∀x∈ptr_span st. heap_typing t x = heap_typing s1 x"
      and q: "svQ F0 A p st t" for t
  proof -
    have xo: "xloc s1 p (ptr_span out)" using xl by (auto simp: xloc_def)
    have tyo: "∀x∈ptr_span out. heap_typing t x = heap_typing s1 x"
      by (rule sstep_typing_out[OF s0 xo ds])
    have xlt: "xloc t p (ptr_span st ∪ ptr_span out)" by (rule xloc_step[OF s0 xl]) (use ty0 tyo in auto)
    have rv: "root_ptr_valid (heap_typing t) st" "root_ptr_valid (heap_typing t) out"
      using root_ptr_valid_ty[OF rvs, of "heap_typing t"] root_ptr_valid_ty[OF rvo, of "heap_typing t"] ty0 tyo by auto
    show ?thesis
    proof (rule runs_to_weaken[OF sv_fin_spec[OF q xlt rv]])
      fix r t'
      assume F: "sstep t p (ptr_span out) t' ∧ (∀x∈ptr_span st ∪ ptr_span out. heap_typing t' x = heap_typing t x) ∧
           (∃c'. solver_rep t' p c') ∧ finR F0 A p out r t'"
      have "sstep s1 p (ptr_span st ∪ ptr_span out) t'"
        by (rule sstep_trans_xloc[OF sstep_mono[OF s0] sstep_mono[OF F[THEN conjunct1]] _ xlt]) auto
      then show "(∀v. r ≠ Result v) ∧ (∀e. r = Exn e ⟶
               sstep s1 p (ptr_span st ∪ ptr_span out) t' ∧
               (∀x∈ptr_span st ∪ ptr_span out. heap_typing t' x = heap_typing s1 x) ∧
               (∃c'. solver_rep t' p c') ∧ bodyR F0 A p out (Result e) t')"
        using F ty0 tyo by (auto simp: finR_def bodyR_def)
    qed
  qed
  have INL: "∀x∈ptr_span st ∪ ptr_span out. heap_typing t x = heap_typing s1 x"
    if s0: "sstep s1 p (ptr_span st) t" and ty0: "∀x∈ptr_span st. heap_typing t x = heap_typing s1 x" for t
    using sstep_typing_out[OF s0, of "ptr_span out"] xl ds ty0 by (auto simp: xloc_def)
  have INLF: "sstep s1 p (ptr_span st ∪ ptr_span out) t ∧ (∀x∈ptr_span st ∪ ptr_span out. heap_typing t x = heap_typing s1 x) ∧
              (∃c'. solver_rep t p c') ∧ bodyR F0 A p out (Result e) t"
    if s0: "sstep s1 p (ptr_span st) t" and ty0: "∀x∈ptr_span st. heap_typing t x = heap_typing s1 x"
      and L: "svL F0 A p st (Exn (Inl e)) t" for t e
  proof -
    have d: "e = 0" "Dead t p" using L by (simp_all add: svL_def)
    show ?thesis using sstep_mono[OF s0, of "ptr_span st ∪ ptr_span out"] INL[OF s0 ty0] d
      by (simp add: bodyR_def Dead_def) blast
  qed
  note INLF' = INLF[simplified]
  show ?thesis
  unfolding sv_body_def
  supply ms_report_search_header'_spec[THEN iffD2, runs_to_vcg]
    runs_to_weaken[OF sv_loop_spec0[OF rep al sl rvs h2 su b0], runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹(rule runs_to_weaken[OF FIN])?›)
  apply (all ‹(assumption | (simp add: svL_def; fail) | (simp; blast))?›)
  apply (all ‹(drule (2) INLF'; blast)?›)
  done
qed

theorem ms_solver_solve'_spec0:
  assumes rep: "solver_rep s p cs" and api: "API0 F0 cs" and al: "length (asm cs) < 2^30"
    and xo: "xloc s p (ptr_span out)"
    and rvo: "root_ptr_valid (heap_typing s) out"
  shows "ms_solver_solve' p out ∙ s ⦃λr t. sstep s p (ptr_span out) t ∧
            (∀x∈ptr_span out. heap_typing t x = heap_typing s x) ∧ solveR F0 (asm cs) p out r t⦄"
proof -
  let ?A = "asm cs"
  let ?s0 = "heap_MsSolver_C_map p (λ_. sz0 (heap_MsSolver_C s p)) s"
  let ?c0 = "cs⦇confl := [], model := []⦈"
  note S0 = solve_sizes[OF rep]
  have r0: "solver_rep ?s0 p ?c0" and st0: "sstep s p {} ?s0" using S0 by simp_all
  have c0: "solve_init cs ?A = ?c0" by (simp add: solve_init_def)
  have wf: "solver_wf cs" using api by (simp add: API0_def)
  have nf: "¬ failed cs" using solver_wfD(1)[OF wf] by (simp add: W0_def)
  have ty0: "heap_typing ?s0 = heap_typing s" by (simp add: heap_MsSolver_C_map_def heap_MsHeap_C_map_def
       heap_MsWatchListVec_C_map_def heap_MsArena_C_map_def)
  have xo0: "xloc ?s0 p (ptr_span out)" by (rule xloc_step[OF st0 xo]) (simp add: ty0)
  have rvo0: "root_ptr_valid (heap_typing ?s0) out" using rvo ty0 by simp
  have sc0: "scalars_fields (heap_MsSolver_C ?s0 p) (heap_MsReal_C ?s0 (spe p)) ?c0"
    by (rule solver_rep_scalars_heap[OF r0])
  have okr: "(MsSolver_C.ok_C (heap_MsSolver_C ?s0 p) = 0) = (¬ ok cs)"
    using sc0[unfolded scalars_fields_def, THEN conjunct1] by (cases "ok cs") simp_all
  have scr: "sint (learntsize_adjust_start_confl_C (heap_MsSolver_C ?s0 p)) = learntsize_adjust_start_confl (cfg cs)"
    using sc0[unfolded scalars_fields_def] by (elim conjE) simp
  have okr0: "(MsSolver_C.ok_C (heap_MsSolver_C s p) = 0) = (¬ ok cs)"
    using solver_rep_scalars_heap[OF rep, unfolded scalars_fields_def, THEN conjunct1] by (cases "ok cs") simp_all
  have NOK: "sstep s p (ptr_span out) (heap_MsLbool_C_update (λh. h(out := MsLbool_C 1)) ?s0) ∧
             (∀x∈ptr_span out. heap_typing (heap_MsLbool_C_update (λh. h(out := MsLbool_C 1)) ?s0) x = heap_typing s x) ∧
             solveR F0 ?A p out (Result 1) (heap_MsLbool_C_update (λh. h(out := MsLbool_C 1)) ?s0)"
    if nok: "¬ ok cs"
  proof -
    let ?t = "heap_MsLbool_C_update (λh. h(out := MsLbool_C 1)) ?s0"
    note CW = cell_write_step[OF r0 lbool_cell_lframe[of out ?s0 "MsLbool_C 1"] _ xo0 subset_refl]
    have CW': "solver_rep ?t p ?c0 ∧ sfp ?t p = sfp ?s0 p ∧ sstep ?s0 p (ptr_span out) ?t ∧
               (∀x∈ptr_span out. heap_typing ?t x = heap_typing ?s0 x)" by (rule CW) simp
    have sp: "solve_post F0 ?A SR_False ?c0" using Search_Steps.solve_not_ok[OF API0_not_ok[OF api nok] nok, of ?A] c0 by simp
    show ?thesis using sstep_trans[OF st0 CW'[THEN conjunct2, THEN conjunct2, THEN conjunct1]] CW' sp ty0
      by (auto simp: solveR_def intro!: exI[of _ ?c0] exI[of _ SR_False])
  qed
  let ?G6 = "λa b x. learntsize_adjust_confl_C_update (λ_. a) (max_learnts_C_update (λ_. b) (solves_C_update (λa. a + 1) x))"
  let ?c6 = "λa b. ?c0⦇ctr := (ctr cs)⦇solves := solves (ctr cs) + 1⦈,
                      cfg := (cfg cs)⦇max_learnts := MsReal_C.bits_C b, learntsize_adjust_confl := MsReal_C.bits_C a⦈⦈"
  have SC6: "solver_rep (heap_MsSolver_C_map p (λ_. ?G6 a b (sz0 (heap_MsSolver_C s p))) s) p (?c6 a b) ∧
             sstep s p {} (heap_MsSolver_C_map p (λ_. ?G6 a b (sz0 (heap_MsSolver_C s p))) s)" for a b
  proof -
    have SW: "solver_rep (heap_MsSolver_C_map p (λ_. ?G6 a b (heap_MsSolver_C ?s0 p)) ?s0) p (?c6 a b) ∧
              sfp (heap_MsSolver_C_map p (λ_. ?G6 a b (heap_MsSolver_C ?s0 p)) ?s0) p = sfp ?s0 p ∧
              lframe (ptr_span p) ?s0 (heap_MsSolver_C_map p (λ_. ?G6 a b (heap_MsSolver_C ?s0 p)) ?s0)"
      by (rule solver_scalar_write[OF r0 _ _ crep_scal])
         (use sc0 solver_rep_nv[OF r0] in ‹simp_all add: addr_eq_def scalars_fields_def›)
    show ?thesis
      unfolding solve_scalars_map[where g="?G6 a b"]
      using SW sstep_trans[OF st0 scalar_sstep[OF r0 SW[THEN conjunct2, THEN conjunct2] SW[THEN conjunct2, THEN conjunct1]]]
      by simp
  qed
  let ?G7 = "λa b x. learntsize_adjust_cnt_C_update (λr. learntsize_adjust_start_confl_C (?G6 a b x)) (?G6 a b x)"
  let ?c7 = "λa b. ?c0⦇ctr := (ctr cs)⦇solves := solves (ctr cs) + 1,
                                     learntsize_adjust_cnt := learntsize_adjust_start_confl (cfg cs)⦈,
                      cfg := (cfg cs)⦇max_learnts := MsReal_C.bits_C b, learntsize_adjust_confl := MsReal_C.bits_C a⦈⦈"
  have SC7: "solver_rep (heap_MsSolver_C_map p (λ_. ?G7 a b (sz0 (heap_MsSolver_C s p))) s) p (?c7 a b) ∧
             sstep s p {} (heap_MsSolver_C_map p (λ_. ?G7 a b (sz0 (heap_MsSolver_C s p))) s)" for a b
  proof -
    have SW: "solver_rep (heap_MsSolver_C_map p (λ_. ?G7 a b (heap_MsSolver_C ?s0 p)) ?s0) p (?c7 a b) ∧
              sfp (heap_MsSolver_C_map p (λ_. ?G7 a b (heap_MsSolver_C ?s0 p)) ?s0) p = sfp ?s0 p ∧
              lframe (ptr_span p) ?s0 (heap_MsSolver_C_map p (λ_. ?G7 a b (heap_MsSolver_C ?s0 p)) ?s0)"
      by (rule solver_scalar_write[OF r0 _ _ crep_scal])
         (use sc0 solver_rep_nv[OF r0] in ‹simp_all add: addr_eq_def scalars_fields_def›)
    show ?thesis
      unfolding solve_scalars_map[where g="?G7 a b"]
      using SW sstep_trans[OF st0 scalar_sstep[OF r0 SW[THEN conjunct2, THEN conjunct2] SW[THEN conjunct2, THEN conjunct1]]]
      by simp
  qed
  have su0: "srch_undef0 F0 ?A ?c0" if okc: "ok cs" using solve_start0[OF api okc, of ?A] c0 by simp
  have su7: "srch_undef0 F0 ?A (?c7 a b)" if okc: "ok cs" for a b
    by (rule srch_undef0_scal[OF su0[OF okc] srch_scal_upd]) simp_all
  show ?thesis
    unfolding sv_fold
    supply ms_real_from_size'_spec[THEN iffD2, OF allI, runs_to_vcg]
      ms_real_from_int'_spec[THEN iffD2, OF allI, runs_to_vcg]
      ms_real_mul'_spec[THEN iffD2, OF allI, runs_to_vcg]
    apply runs_to_vcg
    apply (all ‹(simp only: heap_MsSolver_C.read_write_same heap_MsSolver_C.write_comp o_def)?›)
    subgoal by (rule solver_rep_valid[OF rep])
    subgoal using solver_failed_read[OF rep] nf by simp
    subgoal using core.root_ptr_valid_ptr_valid[OF rvo0] by simp
    subgoal premises P
    proof -
      have "¬ ok cs" using P(2) okr0 by simp
      moreover have sz: "size_of TYPE(MsLbool_C) = Suc 0" by simp
      ultimately show ?thesis using NOK unfolding sz by blast
    qed
    subgoal premises P
    proof -
      have "¬ ok cs" using P(2) okr0 by simp
      from NOK[OF this] show ?thesis by blast
    qed
    subgoal
      apply (rule runs_to_weaken[OF solver_fail'_solver[OF SC6[THEN conjunct1], where X="{}"]])
      apply (elim conjE)
      apply (rule conjI)
       apply (rule sstep_mono[OF sstep_trans[OF SC6[THEN conjunct2]]], assumption, simp)
      apply (rule conjI)
       apply (rule Solve.sstep_typing_out[OF sstep_trans[OF SC6[THEN conjunct2]] xo], assumption, simp)
      by (simp add: solveR_def)
    subgoal premises P for x1 x2 x3 x4 x5
    proof -
      let ?s7 = "heap_MsSolver_C_map p (λ_. ?G7 x3 x2 (sz0 (heap_MsSolver_C s p))) s"
      have okc: "ok cs" using P(2) okr0 by simp
      note R7 = SC7[of x3 x2]
      have r7: "solver_rep ?s7 p (?c7 x3 x2)" and st7: "sstep s p {} ?s7" using R7 by simp_all
      have ty7: "heap_typing ?s7 = heap_typing s"
        by (simp add: heap_MsSolver_C_map_def heap_MsHeap_C_map_def heap_MsWatchListVec_C_map_def heap_MsArena_C_map_def)
      have al7: "(x5, x4) ∈ stack_allocs 1 𝒮 TYPE(MsLbool_C) (heap_typing ?s7)" using P(4) ty7 by simp
      note sfa = stack_alloc_facts[OF al7]
      have xo7: "xloc ?s7 p (ptr_span out)" by (rule xloc_step[OF st7 xo]) (simp add: ty7)
      have ds: "ptr_span out ∩ ptr_span x5 = {}"
        by (rule disj_stack_free[OF xloc_not_sf[OF xo7]]) (use sfa(2) in simp)
      let ?R = "λr t. solveR F0 ?A p out r t ∧ (∀x∈ptr_span out. heap_typing t x = heap_typing s x)"
      have W: "sv_body p out x5 ∙ (heap_MsLbool_C.stack_ptr_acquire 1 [MsLbool_C 2] x5 x4 ?s7) ⦃λr t.
                 (∀i<1. root_ptr_valid (heap_typing t) (x5 +⇩p int i)) ∧
                 sstep ?s7 p (ptr_span out) (heap_MsLbool_C.stack_ptr_release 1 x5 t) ∧
                 ?R r (heap_MsLbool_C.stack_ptr_release 1 x5 t)⦄"
      proof (rule lbool_stack_wrapV_s[OF r7 al7, where Y="ptr_span out" and R="?R"])
        fix s1
        assume r1: "solver_rep s1 p (?c7 x3 x2)" and sf1: "sfp s1 p = sfp ?s7 p" and v1: "IS_VALID(MsLbool_C) s1 x5"
          and rv1: "root_ptr_valid (heap_typing s1) x5" and h1: "heap_MsLbool_C s1 x5 = [MsLbool_C 2] ! 0"
          and sl1: "sloc s1 p (ptr_span x5)" and fr1: "lframe (ptr_span x5) ?s7 s1"
          and sfs: "ptr_span x5 ⊆ stack_free (heap_typing ?s7)"
        have xo1: "xloc s1 p (ptr_span out) ∧ (∀x∈ptr_span out. heap_typing s1 x = heap_typing ?s7 x)"
          by (rule xloc_frame[OF xo7 fr1 ds sf1])
        have xl1: "xloc s1 p (ptr_span x5 ∪ ptr_span out)" using xo1 sl1 by (auto simp: xloc_def sloc_def)
        have rvo1: "root_ptr_valid (heap_typing s1) out"
          by (rule root_ptr_valid_ty[OF rvo]) (use xo1 ty7 in simp)
        show "sv_body p out x5 ∙ s1 ⦃λr t. sstep s1 p (ptr_span x5 ∪ ptr_span out) t ∧
                (∀x∈ptr_span x5. heap_typing t x = heap_typing s1 x) ∧ (∃cs'. solver_rep t p cs') ∧ ?R r t⦄"
          apply (rule runs_to_weaken[OF sv_body_spec0[OF r1 su7[OF okc] al xl1 rv1 rvo1 _ ds]])
          using h1 apply simp
          using xo1 ty7 by (auto simp: bodyR_def solveR_def)
      next
        fix r t
        assume RR: "?R r t" and d: "ptr_span x5 ∩ sfp t p = {}"
          and fr: "lframe (ptr_span x5) t (heap_MsLbool_C.stack_ptr_release 1 x5 t)"
        have R: "solveR F0 ?A p out r t" using RR by simp
        have hv: "heap_MsLbool_C (heap_MsLbool_C.stack_ptr_release 1 x5 t) out = heap_MsLbool_C t out"
          using fr ds by (simp add: lframe_def heaps_agree_def Int_commute)
        have tyr: "∀x∈ptr_span out. heap_typing (heap_MsLbool_C.stack_ptr_release 1 x5 t) x = heap_typing s x"
        proof
          fix x assume x: "x ∈ ptr_span out"
          have "x ∉ ptr_span x5" using ds x by blast
          then have "heap_typing (heap_MsLbool_C.stack_ptr_release 1 x5 t) x = heap_typing t x"
            using lframe_typing_out[OF fr] by blast
          then show "heap_typing (heap_MsLbool_C.stack_ptr_release 1 x5 t) x = heap_typing s x" using RR x by simp
        qed
        have "solveR F0 ?A p out r (heap_MsLbool_C.stack_ptr_release 1 x5 t)"
          using R unfolding solveR_def
        proof (elim disjE conjE exE)
          assume "r = Result 0" "Dead t p"
          then show "r = Result 0 ∧ Dead (heap_MsLbool_C.stack_ptr_release 1 x5 t) p ∨
              r = Result 1 ∧ (∃c' res. solver_rep (heap_MsLbool_C.stack_ptr_release 1 x5 t) p c' ∧
                solve_post F0 ?A res c' ∧ heap_MsLbool_C (heap_MsLbool_C.stack_ptr_release 1 x5 t) out = sres_enc res)"
            using Dead_frame[OF _ fr d] by blast
        next
          fix c' res assume a: "r = Result 1" "solver_rep t p c'" "solve_post F0 ?A res c'"
            "heap_MsLbool_C t out = sres_enc res"
          have rr: "solver_rep (heap_MsLbool_C.stack_ptr_release 1 x5 t) p c'"
            using solver_rep_frame[OF a(2) fr d] by blast
          show "r = Result 0 ∧ Dead (heap_MsLbool_C.stack_ptr_release 1 x5 t) p ∨
              r = Result 1 ∧ (∃c' res. solver_rep (heap_MsLbool_C.stack_ptr_release 1 x5 t) p c' ∧
                solve_post F0 ?A res c' ∧ heap_MsLbool_C (heap_MsLbool_C.stack_ptr_release 1 x5 t) out = sres_enc res)"
            apply (rule disjI2)
            apply (intro conjI exI[of _ c'] exI[of _ res])
            using rr a hv by simp_all
        qed
        then show "?R r (heap_MsLbool_C.stack_ptr_release 1 x5 t)" using tyr by simp
      qed
      show ?thesis
        apply (simp only: One_nat_def[symmetric])
        apply (rule runs_to_weaken[OF W])
        using sstep_trans[OF st7] by simp
    qed
    done
qed

end
