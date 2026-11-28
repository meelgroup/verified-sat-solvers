(* Total-correctness C-level specification of the search loop
   ms_solver_search (core.c) for the MiniSAT C port, connected to
   Search_Steps (SL, srch_undef, srch_false, srch_sat). *)
theory Search3
  imports Search2 Api Solve
begin

section ‹‹search_decide› with progress in the decision level›

text ‹The termination measure of the search loop needs that a
  ‹SEARCH_CONTINUE› step of ‹search_decide› strictly increases the
  decision level (simplify and reduce_db keep the trail limits, every
  assumption step and the final decision push a level).  Search's
  ‹dec_res› does not record it; the proofs of Search (‹dd_*›) are repeated
  here with ‹skeep› strengthened by ‹dl cs ≤ dl c› (‹sk2›).›
definition sk2 :: "cst ⇒ cst ⇒ bool" where
  "sk2 cs c ⟷ skeep cs c ∧ dl cs ≤ dl c"

lemma sk2D: "sk2 cs c ⟹ skeep cs c" "sk2 cs c ⟹ dl cs ≤ dl c"
  by (simp_all add: sk2_def)

lemma sk2_refl [simp]: "sk2 cs cs" by (simp add: sk2_def)

lemma sk2_step: "sk2 a b ⟹ skeep b c ⟹ d = dl c ⟹ dl b ≤ d ⟹ sk2 a c"
  by (auto simp: sk2_def intro: skeep_trans)

lemma sk2_tl: "sk2 a b ⟹ skeep b c ⟹ tlim c = tlim b ⟹ sk2 a c"
  by (auto simp: sk2_def dl_def intro: skeep_trans)

definition dec_res2 :: "formula ⇒ lit list ⇒ cst ⇒ int ⇒ cst ⇒ bool" where
  "dec_res2 F0 A cs v c ⟷ dec_res F0 A cs v c ∧ (v = 1 ⟶ dl cs < dl c)"

definition dec_out2 :: "formula ⇒ lit list ⇒ cst ⇒ MsSolver_C ptr ⇒ (int option, 'a) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "dec_out2 F0 A cs p r t ⟷ (∃c'. solver_rep t p c') ∧
     (r = Exn 0 ∨ (∃v c'. r = Exn v ∧ solver_rep t p c' ∧ dec_res2 F0 A cs v c'))"

lemma dd_tail_spec2:
  assumes rep: "solver_rep u p c" and sl: "SL F0 A c" and q: "qh c = length (trail c)"
    and dlb: "dl c < ms_int_max - 1" and sk: "sk2 cs c"
    and vn: "IS_VALID(MsLit_C) u nx" and rn: "root_ptr_valid (heap_typing u) nx" and xl: "xloc u p (ptr_span nx)"
    and nxt: "(heap_MsLit_C u nx = MsLit_C 0xFFFFFFFE ∧ length A ≤ dl c) ∨
              (dl c < length A ∧ lit_of (heap_MsLit_C u nx) = A ! dl c ∧ enq_pre c (A ! dl c))"
  shows "dd_tail p nx ∙ u ⦃λr t. sstep u p (ptr_span nx) t ∧ (∀x∈ptr_span nx. heap_typing t x = heap_typing u x) ∧
     dec_out2 F0 A cs p r t⦄"
proof -
  note S = SLD[OF sl] and W = solver_wfD[OF SLD(1)[OF sl]]
  have nf: "¬ failed c" by (rule wf_not_failed[OF S(1)])
  from nxt show ?thesis
  proof (elim disjE conjE)
    assume n2: "heap_MsLit_C u nx = MsLit_C 0xFFFFFFFE" and al: "length A ≤ dl c"
    let ?c1 = "c⦇ctr := (ctr c)⦇decisions := decisions (ctr c) + 1⦈⦈"
    have sl1: "SL F0 A ?c1" by (rule srch_scal_SL[OF _ _ sl]) (simp_all add: srch_scal_ctr)
    have q1: "qh ?c1 = length (trail ?c1)" and al1: "length A ≤ dl ?c1" and d1: "dl ?c1 < ms_int_max - 1"
      using q al dlb by (simp_all add: dl_def)
    have W0: "W0 c" "W1 c" "W5 c" using W by simp_all
    show ?thesis
      unfolding dd_tail_fold
      apply runs_to_vcg
      subgoal by (rule vn)
      apply (rule runs_to_weaken[OF dd_pick_spec[OF rep sl q al rn xl]])
      subgoal premises P for r t2
      proof -
        have L2: "sstep u p (ptr_span nx) t2" "∀x∈ptr_span nx. heap_typing t2 x = heap_typing u x"
          and rr: "∃c'. solver_rep t2 p c'" using P by simp_all
        from P(2)[THEN conjunct2, THEN conjunct2, THEN conjunct2] show ?thesis
        proof (elim disjE conjE exE)
        assume r: "r = Exn 0"
        then show ?thesis using L2 rr by (simp add: dec_out2_def)
      next
        fix c' assume r: "r = Exn 3" and rc: "solver_rep t2 p c'" and ss: "srch_sat F0 A c'"
        then show ?thesis using L2 by (auto simp: dec_out2_def dec_res2_def dec_res_def)
      next
        fix H IX rd sd x sg
        assume r: "r = Result ()" and r2: "solver_rep t2 p (pick ?c1 H IX rd sd)"
          and lx: "lit_of (heap_MsLit_C t2 nx) = mk_lit x sg" and x: "x < nv c" "ass c ! x = 2" "dec c ! x ≠ 0"
          and ph: "pick_heap ?c1 (Some x) H IX"
        let ?l = "mk_lit x sg" and ?c2 = "pick ?c1 H IX rd sd"
        have xl2: "xloc t2 p (ptr_span nx)" by (rule xloc_step[OF L2(1) xl L2(2)])
        have rn2: "root_ptr_valid (heap_typing t2) nx" by (rule root_ptr_valid_cong[OF rn]) (use L2 in simp)
        have vl: "valid_lit (nv c) ?l" using x(1) lit_ok_mk[of x sg] by (simp add: valid_lit_def lit_ok_def)
        have pre: "enq_pre c ?l" using vl x(2) by (simp add: enq_pre_def assigned_def)
        have pre1: "enq_pre ?c1 ?l" using pre by (simp add: enq_pre_def assigned_def)
        have uo: "uenq_ok (new_level ?c2) (heap_MsLit_C t2 nx) cref_undef"
          using wf_not_failed[OF S(1)] vl lx L_VAL(3)[OF W0(1,2) vl] x(2) enq_trail_room[OF W0(1,2) pre]
          by (simp add: uenq_ok_def new_level_def pick_def valid_lit_def assigned_def)
        have tl: "length (trail ?c2) < 2^31" using wf_trail_small[OF S(1)] by (simp add: pick_def)
        have lr: "length (rsn ?c2) = nv ?c2" "length (lvl ?c2) = nv ?c2" using W0(1) by (simp_all add: pick_def W0_def)
        have aw: "arena_wf (ar ?c2)" using W0(3) by (simp add: pick_def W5_def)
        have dd: "dl ?c2 < 2^31 - 1" using dlb by (simp add: pick_def dl_def ms_int_max_def)
        have ph': "pick_heap ?c1 (Some (lit_var ?l)) H IX" using ph by simp
        have SLf: "SL F0 A (enq (new_level ?c2) ?l cref_undef)" by (rule srch_pick_some[OF sl1 q1 d1 al1 ph' pre1])
        have skf: "skeep cs (enq (new_level ?c2) ?l cref_undef) ∧ dl cs < dl (enq (new_level ?c2) ?l cref_undef)"
          using skeep_trans[OF sk2D(1)[OF sk] skeep_push, of "enq (new_level ?c2) ?l cref_undef"] sk2D(2)[OF sk]
          by (simp add: enq_def new_level_def pick_def dl_def)
        show ?thesis
          unfolding r apply simp
          apply (rule runs_to_weaken[OF dd_tail2_spec[OF r2 rn2 xl2 tl lr aw dd uo,
                where Q="λr t. dec_out2 F0 A cs p r t"]])
          subgoal for t3 using SLf skf lx by (auto simp: dec_out2_def dec_res2_def dec_res_def)
          subgoal for t3 by (auto simp: dec_out2_def Dead_def)
          subgoal for r3 t3 using lst_transX[OF L2 xl, of t3] by auto
          done
      qed
      qed
      subgoal using n2 by (simp add: ms_lit_equal'_spec)
      done
  next
    assume lt: "dl c < length A" and la: "lit_of (heap_MsLit_C u nx) = A ! dl c" and pre: "enq_pre c (A ! dl c)"
    have vl: "valid_lit (nv c) (A ! dl c)" using pre by (simp add: enq_pre_def)
    have ne: "lit_of (heap_MsLit_C u nx) ≠ lit_of (MsLit_C 0xFFFFFFFE)" using vl la by (simp add: valid_lit_def)
    have wfn: "solver_wf (new_level c)" by (rule new_level_wf[OF S(1) q dlb])
    have ro: "reason_ok (new_level c) (lit_of (heap_MsLit_C u nx)) cref_undef"
      by (simp add: reason_ok_def new_level_def dl_def)
    have uo: "uenq_ok (new_level c) (heap_MsLit_C u nx) cref_undef"
      by (rule wf_uenq_ok[OF wfn _ ro]) (use pre la in ‹simp add: new_level_enq_pre›)
    have tl: "length (trail c) < 2^31" by (rule wf_trail_small[OF S(1)])
    have lr: "length (rsn c) = nv c" "length (lvl c) = nv c" using W(1) by (simp_all add: W0_def)
    have aw: "arena_wf (ar c)" using W(6) by (simp add: W5_def)
    have dd: "dl c < 2^31 - 1" using dlb by (simp add: ms_int_max_def)
    have SLf: "SL F0 A (enq (new_level c) (A ! dl c) cref_undef)" by (rule srch_assume_decide[OF sl q dlb lt pre])
    have skf: "skeep cs (enq (new_level c) (A ! dl c) cref_undef) ∧ dl cs < dl (enq (new_level c) (A ! dl c) cref_undef)"
      using skeep_trans[OF sk2D(1)[OF sk] skeep_push, of "enq (new_level c) (A ! dl c) cref_undef"] sk2D(2)[OF sk]
      by (simp add: enq_def new_level_def dl_def)
    show ?thesis
      unfolding dd_tail_fold
      apply runs_to_vcg
      subgoal by (rule vn)
      subgoal using ne by (simp add: ms_lit_equal'_spec)
      apply (rule runs_to_weaken[OF dd_tail2_spec[OF rep rn xl tl lr aw dd uo, where Q="λr t. dec_out2 F0 A cs p r t"]])
      subgoal for t3 using SLf skf la by (auto simp: dec_out2_def dec_res2_def dec_res_def)
      subgoal for t3 by (auto simp: dec_out2_def Dead_def)
      subgoal for r3 t3 by blast
      done
  qed
qed

definition lp_inv2 :: "formula ⇒ lit list ⇒ cst ⇒ MsSolver_C ptr ⇒ MsLit_C ptr ⇒ lifted_globals ⇒ bool ⇒
    ((int + unit) option, unit) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "lp_inv2 F0 A cs p nx u0 ex r t ⟷ sstep u0 p (ptr_span nx) t ∧ (∀x∈ptr_span nx. heap_typing t x = heap_typing u0 x) ∧
     (∃c'. solver_rep t p c') ∧
     ((r = Result () ∧ (∃c'. solver_rep t p c' ∧ SL F0 A c' ∧ qh c' = length (trail c') ∧ sk2 cs c' ∧
                            dl c' < ms_int_max - 1 ∧ heap_MsLit_C t nx = MsLit_C 0xFFFFFFFE ∧ (ex ⟶ length A ≤ dl c'))) ∨
      r = Exn (Inl 0) ∨ (r = Exn (Inl 2) ∧ (∃c'. solver_rep t p c' ∧ srch_false F0 A c')) ∨
      (r = Exn (Inr ()) ∧ (∃c'. solver_rep t p c' ∧ SL F0 A c' ∧ qh c' = length (trail c') ∧ sk2 cs c' ∧
                               dl c' < ms_int_max - 1 ∧ dl c' < length A ∧ lit_of (heap_MsLit_C t nx) = A ! dl c' ∧
                               enq_pre c' (A ! dl c'))))"

lemma dd_loop_spec2:
  assumes rep: "solver_rep u p c" and sl: "SL F0 A c" and q: "qh c = length (trail c)" and sk: "sk2 cs c"
    and dlb: "dl c < ms_int_max - 1" and alb: "length A < ms_int_max - 1"
    and n2: "heap_MsLit_C u nx = MsLit_C 0xFFFFFFFE" and rn: "root_ptr_valid (heap_typing u) nx" and xl: "xloc u p (ptr_span nx)"
  shows "dd_loop p nx ∙ u ⦃lp_inv2 F0 A cs p nx u True⦄"
proof -
  have I0: "lp_inv2 F0 A cs p nx u False (Result ()) u" using rep sl q sk dlb n2 by (auto simp: lp_inv2_def)
  show ?thesis
    unfolding dd_loop_def
    apply (rule runs_to_whileLoop_exn[where I="lp_inv2 F0 A cs p nx u False" and
        R="measure (λ(r, t). length A - unat (MsIntVec_C.size_C (heap_MsIntVec_C t (PTR(MsIntVec_C) &(p→[''trail_lim_C''])))))"])
        apply simp
       apply (rule I0)
    subgoal premises P for r t
    proof -
      obtain c' where r': "solver_rep t p c'" and sl': "SL F0 A c'" and q': "qh c' = length (trail c')"
        and sk': "sk2 cs c'" and d': "dl c' < ms_int_max - 1" and n': "heap_MsLit_C t nx = MsLit_C 0xFFFFFFFE"
        using P(2) by (auto simp: lp_inv2_def)
      have "¬ dl c' < length A" using P(1) solver_dl_cond(1)[OF r'] SLD(7)[OF sl'] by simp
      then show ?thesis using P(2) r' sl' q' sk' d' n' unfolding lp_inv2_def by (intro conjI disjI1) (auto simp del: One_nat_def)
    qed
    subgoal for e t by (simp add: lp_inv2_def)
    subgoal premises P for r t
    proof -
      have L: "sstep u p (ptr_span nx) t" "∀x∈ptr_span nx. heap_typing t x = heap_typing u x"
        using P(2) by (simp_all add: lp_inv2_def)
      obtain c' where r': "solver_rep t p c'" and sl': "SL F0 A c'" and q': "qh c' = length (trail c')"
        and sk': "sk2 cs c'" and nt: "heap_MsLit_C t nx = MsLit_C 0xFFFFFFFE" and rr: "r = ()"
        using P(2) by (auto simp: lp_inv2_def)
      have lt: "dl c' < length A" using P(1) r' SLD(7)[OF sl'] by (simp add: solver_dl_cond)
      have xt: "xloc t p (ptr_span nx)" by (rule xloc_step[OF L(1) xl L(2)])
      have vt: "IS_VALID(MsLit_C) t nx"
        using core.root_ptr_valid_ptr_valid[OF root_ptr_valid_cong[OF rn]] L(2) by simp
      show ?thesis
        apply (simp only: rr)
        apply (rule runs_to_weaken[OF dd_lbody_spec[OF r' sl' q' lt alb vt xt]])
        subgoal for r2 t2
        proof (elim conjE)
          assume st2: "sstep t p (ptr_span nx) t2" and ty2: "∀x∈ptr_span nx. heap_typing t2 x = heap_typing t x"
            and ex2: "∃c'. solver_rep t2 p c'" and vb: "vb_post F0 A c' p nx t r2 t2"
          have L2: "sstep u p (ptr_span nx) t2 ∧ (∀x∈ptr_span nx. heap_typing t2 x = heap_typing u x)"
            by (rule lst_transX[OF L xl st2 ty2])
          show ?thesis
            using vb[unfolded vb_post_def]
          proof (elim disjE conjE exE)
            fix c2 assume r2: "r2 = Result ()" and nn: "heap_MsLit_C t2 nx = heap_MsLit_C t nx"
              and rc2: "solver_rep t2 p c2" and sl2: "SL F0 A c2" and q2: "qh c2 = length (trail c2)"
              and d2: "dl c2 = Suc (dl c')" and k2: "skeep c' c2"
            have m: "length A - dl c2 < length A - dl c'" using d2 lt by simp
            show ?thesis
              using L2 ex2 rc2 sl2 q2 sk2_step[OF sk' k2, of "dl c2"] d2 lt alb nn nt m r2 r'
              by (auto simp: lp_inv2_def solver_dl_cond)
          next
            assume "r2 = Exn (Inl 0)" then show ?thesis using L2 ex2 by (simp add: lp_inv2_def)
          next
            fix c2 assume "r2 = Exn (Inl 2)" "solver_rep t2 p c2" "srch_false F0 A c2"
            then show ?thesis using L2 ex2 by (auto simp: lp_inv2_def)
          next
            assume "r2 = Exn (Inr ())" "solver_rep t2 p c'" "lit_of (heap_MsLit_C t2 nx) = A ! dl c'" "enq_pre c' (A ! dl c')"
            then show ?thesis using L2 sl' q' sk' lt alb by (auto simp: lp_inv2_def)
          qed
        qed
        done
    qed
    done
qed

lemma dec_out2_frame:
  assumes "dec_out2 F0 A cs p r t" "lframe X t t'" "X ∩ sfp t p = {}"
  shows "dec_out2 F0 A cs p r t'"
  using assms solver_rep_frame[of t p _ X t'] unfolding dec_out2_def by metis

lemma dd_lit_spec2:
  assumes rep: "solver_rep u p c" and sl: "SL F0 A c" and q: "qh c = length (trail c)" and sk: "sk2 cs c"
    and dlb: "dl c < ms_int_max - 1" and alb: "length A < ms_int_max - 1"
  shows "dd_lit p ∙ u ⦃λr t. sstep u p {} t ∧ dec_out2 F0 A cs p r t⦄"
  unfolding dd_lit_def
  apply (rule MsLit_C.runs_to_guard_with_fresh_stack_ptr)
  subgoal premises PA for d nx vs
  proof -
    have al: "(nx, d) ∈ stack_allocs 1 𝒮 TYPE(MsLit_C) (heap_typing u)" using PA by simp
    show ?thesis
      apply (rule runs_to_weaken[OF lit_stack_wrapV[OF rep al, where Y="{}" and R="λr t. dec_out2 F0 A cs p r t"]])
        defer
        apply (erule (2) dec_out2_frame)
       apply (auto simp: dec_out2_def)[1]
      subgoal premises P for s1
      proof -
        have r1: "solver_rep s1 p c" and rv1: "root_ptr_valid (heap_typing s1) nx"
          and lo1: "sloc s1 p (ptr_span nx)" and hv: "heap_MsLit_C s1 nx = MsLit_C 0xFFFFFFFE" using P PA by simp_all
        have xl1: "xloc s1 p (ptr_span nx)" using lo1 by (simp add: xloc_def sloc_def)
        note LP = dd_loop_spec2[OF r1 sl q sk dlb alb hv rv1 xl1]
        have TL: "dd_tail p nx ∙ t ⦃λr t'. sstep s1 p (ptr_span nx) t' ∧ (∀x∈ptr_span nx. heap_typing t' x = heap_typing s1 x) ∧
                     (∃c'. solver_rep t' p c') ∧ dec_out2 F0 A cs p r t'⦄"
          if L: "sstep s1 p (ptr_span nx) t" "∀x∈ptr_span nx. heap_typing t x = heap_typing s1 x"
            and c': "solver_rep t p c'" "SL F0 A c'" "qh c' = length (trail c')" "sk2 cs c'" "dl c' < ms_int_max - 1"
            and nxt: "(heap_MsLit_C t nx = MsLit_C 0xFFFFFFFE ∧ length A ≤ dl c') ∨
              (dl c' < length A ∧ lit_of (heap_MsLit_C t nx) = A ! dl c' ∧ enq_pre c' (A ! dl c'))"
          for t c'
        proof -
          have xt: "xloc t p (ptr_span nx)" by (rule xloc_step[OF L(1) xl1 L(2)])
          have rt: "root_ptr_valid (heap_typing t) nx" by (rule root_ptr_valid_cong[OF rv1]) (use L in simp)
          have vt: "IS_VALID(MsLit_C) t nx" by (rule core.root_ptr_valid_ptr_valid[OF rt])
          have sk': "sk2 cs c'" by (rule c'(4))
          show ?thesis
            apply (rule runs_to_weaken[OF dd_tail_spec2[OF c'(1-3) c'(5) sk' vt rt xt nxt]])
            subgoal for r t'
              using lst_transX[OF L xl1, of t'] by (simp add: dec_out2_def)
            done
        qed
        show ?thesis
          apply runs_to_vcg
          subgoal by (rule solver_rep_valid[OF r1])
          apply (rule runs_to_weaken[OF LP])
          subgoal premises PP for r t
          proof -
            have L: "sstep s1 p (ptr_span nx) t" "∀x∈ptr_span nx. heap_typing t x = heap_typing s1 x"
              and ex: "∃c'. solver_rep t p c'" using PP by (simp_all add: lp_inv2_def)
            from PP[unfolded lp_inv2_def, THEN conjunct2, THEN conjunct2, THEN conjunct2] show ?thesis
            proof (elim disjE conjE exE)
            fix c' assume r: "r = Result ()" and C: "solver_rep t p c'" "SL F0 A c'"
              "qh c' = length (trail c')" "sk2 cs c'" "dl c' < ms_int_max - 1"
              and n: "heap_MsLit_C t nx = MsLit_C 0xFFFFFFFE" and al': "True ⟶ length A ≤ dl c'"
            show ?thesis unfolding r using TL[OF L C] n al' by simp
          next
            assume r: "r = Exn (Inl 0)"
            show ?thesis using L ex r by (simp add: dec_out2_def)
          next
            fix c' assume r: "r = Exn (Inl 2)" and C: "solver_rep t p c'" "srch_false F0 A c'"
            show ?thesis using L ex r C by (auto simp: dec_out2_def dec_res2_def dec_res_def)
          next
            fix c' assume r: "r = Exn (Inr ())" and C: "solver_rep t p c'" "SL F0 A c'"
              "qh c' = length (trail c')" "sk2 cs c'" "dl c' < ms_int_max - 1"
              and nx': "dl c' < length A" "lit_of (heap_MsLit_C t nx) = A ! dl c'" "enq_pre c' (A ! dl c')"
            show ?thesis unfolding r using TL[OF L C] nx' by simp
            qed
          qed
          done
      qed
      done
  qed
  done

lemma dd_rest_spec2:
  assumes rep: "solver_rep u p c" and sl: "SL F0 A c" and q: "qh c = length (trail c)" and sk: "sk2 cs c"
    and dlb: "dl c < ms_int_max - 1" and alb: "length A < ms_int_max - 1"
    and nh: "coll_hook (hooks cs) = 0" and mo: "maint_ok F0 R" and RH: "red_hyp F0 A R p"
  shows "dd_rest p ∙ u ⦃λr t. sstep u p {} t ∧ dec_out2 F0 A cs p r t⦄"
proof -
  have nhc: "coll_hook (hooks c) = 0" using nh sk by (simp add: sk2_def skeep_def)
  have RD: "ms_solver_reduce_db' p ∙ u ⦃λr t. sstep u p {} t ∧ (∃c'. solver_rep t p c') ∧
          (r = Result 0 ∨ (r = Result 1 ∧ (∃c'. solver_rep t p c' ∧ R c c' ∧ skeep c c' ∧ tlim c' = tlim c ∧ ok c')))⦄"
    using RH rep sl q nhc by (simp add: red_hyp_def)
  show ?thesis
    unfolding dd_rest_def
    apply runs_to_vcg
    subgoal by (rule solver_rep_valid[OF rep])
    subgoal
      apply (rule runs_to_weaken[OF RD])
      subgoal premises PP for r t
      proof -
        have st: "sstep u p {} t" and ex: "∃c'. solver_rep t p c'" using PP by simp_all
        from PP(2)[THEN conjunct2, THEN conjunct2] show ?thesis
        proof (elim conjE disjE exE)
        assume r: "r = Result 0"
        show ?thesis unfolding r apply simp apply runs_to_vcg using st ex by (auto simp: dec_out2_def SEARCH_FAIL_def)
      next
        fix c' assume r: "r = Result 1"
          and C: "solver_rep t p c'" "R c c'" "skeep c c'" "tlim c' = tlim c" "ok c'"
        have M: "SL F0 A c' ∧ qh c' = length (trail c')" by (rule srch_maint(1)[OF mo C(2) sl q C(5)])
        have d': "dl c' < ms_int_max - 1" using dlb C(4) by (simp add: dl_def)
        show ?thesis
          unfolding r apply simp apply runs_to_vcg
          apply (rule runs_to_weaken[OF dd_lit_spec2[OF C(1) M[THEN conjunct1] M[THEN conjunct2] sk2_tl[OF sk C(3) C(4)] d' alb]])
          using sstep_trans[OF st] by blast
        qed
      qed
      done
    apply (rule runs_to_weaken[OF dd_lit_spec2[OF rep sl q sk dlb alb]])
    by blast
qed

lemma dd_simp_spec2:
  assumes rep: "solver_rep s p cs" and sl: "SL F0 A cs" and q: "qh cs = length (trail cs)" and t0: "tlim cs = []"
    and nh: "coll_hook (hooks cs) = 0" and mo: "maint_ok F0 R" and SH: "simp_hyp F0 A R p"
  shows "dd_simp p ∙ s ⦃λr t. sstep s p {} t ∧ (∃c. solver_rep t p c) ∧
     ((r = Result () ∧ (∃c'. solver_rep t p c' ∧ SL F0 A c' ∧ qh c' = length (trail c') ∧ sk2 cs c' ∧ tlim c' = [])) ∨
      r = Exn 0 ∨ (r = Exn 2 ∧ (∃c'. solver_rep t p c' ∧ srch_false F0 A c')))⦄"
proof -
  let ?R = "λr t. (∃c. solver_rep t p c) ∧
     ((r = Result () ∧ (∃c'. solver_rep t p c' ∧ SL F0 A c' ∧ qh c' = length (trail c') ∧ sk2 cs c' ∧ tlim c' = [])) ∨
      r = Exn 0 ∨ (r = Exn 2 ∧ (∃c'. solver_rep t p c' ∧ srch_false F0 A c')))"
  have Rst: "?R r t'" if "?R r t" "lframe X t t'" "X ∩ sfp t p = {}" for r t t' X
    using that solver_rep_frame[of t p _ X t'] by metis
  show ?thesis
    unfolding dd_simp_def
    apply (rule w8.runs_to_guard_with_fresh_stack_ptr)
    subgoal premises PA for d cp vs
    proof -
      have al: "(cp, d) ∈ stack_allocs 1 𝒮 TYPE(8 word) (heap_typing s)" using PA by simp
      show ?thesis
        apply (rule runs_to_weaken[OF w8_stack_wrapV[OF rep al, where Y="{}" and R="?R"]])
          defer
          apply (erule (2) Rst)
         apply blast
        subgoal premises P for s1
        proof -
          have r1: "solver_rep s1 p cs" and v1: "IS_VALID(8 word) s1 cp" and rv1: "root_ptr_valid (heap_typing s1) cp"
            and lo1: "sloc s1 p (ptr_span cp)" using P by simp_all
          have S: "ms_solver_simplify' p cp ∙ s1 ⦃λr t. sstep s1 p (ptr_span cp) t ∧
              (∀x∈ptr_span cp. heap_typing t x = heap_typing s1 x) ∧ (∃c'. solver_rep t p c') ∧
              (r = Result 0 ∨ (r = Result 1 ∧ (∃c'. solver_rep t p c' ∧ R cs c' ∧ skeep cs c' ∧ tlim c' = tlim cs ∧
                                                    (heap_w8 t cp ≠ 0 ⟷ ok c'))))⦄"
            using SH r1 sl q t0 nh lo1 v1 by (simp add: simp_hyp_def)
          show ?thesis
            apply runs_to_vcg
            apply (rule runs_to_weaken[OF S])
            subgoal premises PP for r t
            proof -
              have st: "sstep s1 p (ptr_span cp) t" and ty: "∀x∈ptr_span cp. heap_typing t x = heap_typing s1 x"
                and ex: "∃c'. solver_rep t p c'" using PP by simp_all
              have vt: "IS_VALID(8 word) t cp"
                using core.root_ptr_valid_ptr_valid[OF root_ptr_valid_cong[OF rv1]] ty by simp
              from PP[THEN conjunct2, THEN conjunct2, THEN conjunct2] show ?thesis
              proof (elim disjE conjE exE)
                assume r: "r = Result 0"
                show ?thesis unfolding r apply simp apply runs_to_vcg using st ty ex by (auto simp: SEARCH_FAIL_def)
              next
                fix c' assume r: "r = Result 1" and C: "solver_rep t p c'" "R cs c'" "skeep cs c'" "tlim c' = tlim cs"
                  "(heap_w8 t cp ≠ 0) = ok c'"
                have M1: "ok c' ⟹ SL F0 A c' ∧ qh c' = length (trail c')" by (rule srch_maint(1)[OF mo C(2) sl q])
                have M2: "¬ ok c' ⟹ srch_false F0 A c'" by (rule srch_maint(2)[OF mo C(2) sl q])
                show ?thesis
                  unfolding r apply simp apply runs_to_vcg
                  using st ty ex vt C M1 M2 t0 sk2_tl[OF sk2_refl C(3) C(4)] by (auto simp: SEARCH_FALSE_def)
              qed
            qed
            done
        qed
        done
    qed
    done
qed

text ‹For every configuration (finding S4 resolved); the configuration
  condition ‹coll_hook = NULL› is that of the maintenance functions.›
lemma search_decide'_spec_dl:
  assumes rep: "solver_rep s p cs" and sl: "SL F0 A cs" and q: "qh cs = length (trail cs)"
    and dlb: "dl cs < ms_int_max - 1" and alb: "length A < ms_int_max - 1" and nh: "coll_hook (hooks cs) = 0"
    and mo: "maint_ok F0 R" and SH: "simp_hyp F0 A R p" and RH: "red_hyp F0 A R p"
  shows "search_decide' p ∙ s ⦃λr t. sstep s p {} t ∧ (∃c. solver_rep t p c) ∧
     (r = Result 0 ∨ (∃v c. r = Result v ∧ solver_rep t p c ∧ dec_res2 F0 A cs v c))⦄"
proof -
  have dlu: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''trail_lim_C''])))) = dl cs"
    by (rule solver_dl_cond(2)[OF rep])
  have FIN: "dec_out2 F0 A cs p r t ⟹ (∃c. solver_rep t p c) ∧
     (∀v. r = Exn v ⟶ (Result v = Result 0 ∨ (∃va c. Result v = Result va ∧ solver_rep t p c ∧ dec_res2 F0 A cs va c))) ∧
     (∀v. r ≠ Result v)" for r :: "(int option, 'a) exception_or_result" and t
    by (auto simp: dec_out2_def)
  show ?thesis
    unfolding dd_fold
    apply runs_to_vcg
    subgoal by (rule solver_rep_valid[OF rep])
    defer
    subgoal
      apply (rule runs_to_weaken[OF dd_rest_spec2[OF rep sl q sk2_refl dlb alb nh mo RH]])
      subgoal for r t using FIN[of r t] by blast
      done
    subgoal premises P
    proof -
      have t0: "tlim cs = []" using P dlu by (simp add: dl_def unat_eq_zero)
      show ?thesis
        apply (rule runs_to_weaken[OF dd_simp_spec2[OF rep sl q t0 nh mo SH]])
        subgoal premises PP for r t
        proof -
          have st: "sstep s p {} t" and ex: "∃c. solver_rep t p c" using PP by simp_all
          from PP[THEN conjunct2, THEN conjunct2] show ?thesis
          proof (elim disjE conjE exE)
            fix c' assume r: "r = Result ()" and C: "solver_rep t p c'" "SL F0 A c'" "qh c' = length (trail c')"
              "sk2 cs c'" "tlim c' = []"
            have d': "dl c' < ms_int_max - 1" using C(5) by (simp add: dl_def ms_int_max_def)
            show ?thesis
              unfolding r apply simp
              apply (rule runs_to_weaken[OF dd_rest_spec2[OF C(1-4) d' alb nh mo RH]])
              subgoal for r' t' using FIN[of r' t'] sstep_trans[OF st, of "{}" t'] by auto
              done
          next
            assume r: "r = Exn 0" then show ?thesis using st ex by simp
          next
            fix c' assume r: "r = Exn 2" and C: "solver_rep t p c'" "srch_false F0 A c'"
            then show ?thesis using st by (auto simp: dec_res2_def dec_res_def)
          qed
        qed
        done
    qed
    done
qed



section ‹The body of the search loop›

definition sr_cstep where
  "sr_cstep p cc cf lvp ≡ do {
     guard (λs. IS_VALID(MsSolver_C) s p);
     modify (λs. heap_MsSolver_C_map p (λ_. conflicts_C_update (λa. a + 1) (heap_MsSolver_C s p)) s);
     when (cc = INT_MAX) (throw (Inr ()));
     liftE (do {
        guard (λs. 0 ≤ 2147483649 + cc);
        guard (λs. cc < INT_MAX);
        conflict ← gets (λs. heap_w32 s cf);
        status ← search_conflict' p conflict lvp;
        return (cc + 1, status)
      })
   }"

definition sr_dstep where
  "sr_dstep p (lim::int) (cc::int) ≡ liftE (do {
     ret ← return (0 ≤ lim ∧ lim ≤ cc);
     ret ← condition (λs. ret) (return (1::int))
             (do { ret'_Bool'1 ← ms_solver_within_budget' p; return (if ret'_Bool'1 = 0 then 1 else 0) });
     status ← condition (λs. ret ≠ 0) (search_stop' p) (search_decide' p);
     return (cc, status)
   })"

definition sr_disp where
  "sr_disp lvp out status cc ≡ do {
     when (status = sint SEARCH_FAIL) (throw (Inr ()));
     when (status = sint SEARCH_UNDEF) (do { ret ← liftE (search_finish' lvp (MsLbool_C 2) out); throw (Inl ret) });
     when (status = sint SEARCH_FALSE) (do { ret ← liftE (search_finish' lvp (MsLbool_C 1) out); throw (Inl ret) });
     when (status = sint SEARCH_TRUE) (do { ret ← liftE (search_finish' lvp (MsLbool_C 0) out); throw (Inl ret) });
     return cc
   }"

definition sr_inner where
  "sr_inner p lim out lvp cc cf ≡ do {
     ret'_Bool'1 ← liftE (ms_solver_propagate' p cf);
     when (ret'_Bool'1 = 0) (throw (Inr ()));
     guard (λs. IS_VALID(32 word) s cf);
     (cc, status) ← condition (λs. heap_w32 s cf ≠ 0xFFFFFFFF) (sr_cstep p cc cf lvp) (sr_dstep p lim cc);
     sr_disp lvp out status cc
   }"

definition sr_loop where
  "sr_loop p lim out lvp ≡ whileLoop (λconflict_count s. True)
     (λcc. heap_w32.guard_with_fresh_stack_ptr 1 (λta. UNIV) (sr_inner p lim out lvp cc)) 0"

lemmas sr_fold = ms_solver_search'_def[folded sr_cstep_def sr_dstep_def sr_disp_def, folded sr_inner_def, folded sr_loop_def]


section ‹Helpers›

lemma lframe_lbool: "lframe A u t ⟹ ptr_span q ∩ A = {} ⟹ heap_MsLbool_C t q = heap_MsLbool_C u q"
  unfolding heap_MsLbool_C_def lframe_def heaps_agree_def by (auto simp: field_lvalue_def)

text ‹A joint step that does not touch the caller region ‹X› keeps it
  separated, typed and unchanged (generalises ‹xsep_step›).›
lemma astep_out:
  assumes st: "astep s p lvp Y t" and l: "xsep s p lvp X" and d: "X ∩ Y = {}"
  shows "xsep t p lvp X ∧ (∀x∈X. heap_typing t x = heap_typing s x) ∧ (∃A. lframe A s t ∧ A ∩ X = {})"
proof -
  obtain B where b: "sfresh s (afp s p lvp) B" "lframe (afp s p lvp ∪ B ∪ Y) s t" "afp t p lvp ⊆ afp s p lvp ∪ B"
    using st by (auto simp: astep_def)
  have dj: "(afp s p lvp ∪ B ∪ Y) ∩ X = {}" using b(1) l d by (auto simp: sfresh_def xsep_def)
  have ty: "∀x∈X. heap_typing t x = heap_typing s x" using lframe_typing_out[OF b(2)] dj by blast
  have "xsep t p lvp X"
    unfolding xsep_def
  proof
    fix x assume x: "x ∈ X"
    have l1: "x ∉ afp s p lvp" "fst (heap_typing s x)" "x ∉ stack_free (heap_typing s)" using l x by (auto simp: xsep_def)
    have "x ∉ B" using b(1) l1 by (auto simp: sfresh_def)
    moreover have "x ∉ stack_free (heap_typing t)"
      using l1(3) stack_free_pt[of x "heap_typing t" "heap_typing s"] ty x by auto
    ultimately show "x ∉ afp t p lvp ∧ fst (heap_typing t x) ∧ x ∉ stack_free (heap_typing t)"
      using b(3) l1 ty x by auto
  qed
  then show ?thesis using b(2) dj ty by blast
qed

text ‹A step that writes into ‹X› but keeps its typing keeps it separated.›
lemma astep_xsep_ty:
  assumes st: "astep s p lvp Y t" and l: "xsep s p lvp X" and ty: "∀x∈X. heap_typing t x = heap_typing s x"
  shows "xsep t p lvp X"
proof -
  obtain B where b: "sfresh s (afp s p lvp) B" "lframe (afp s p lvp ∪ B ∪ Y) s t" "afp t p lvp ⊆ afp s p lvp ∪ B"
    using st by (auto simp: astep_def)
  show ?thesis
    unfolding xsep_def
  proof
    fix x assume x: "x ∈ X"
    have l1: "x ∉ afp s p lvp" "fst (heap_typing s x)" "x ∉ stack_free (heap_typing s)" using l x by (auto simp: xsep_def)
    have "x ∉ B" using b(1) l1 by (auto simp: sfresh_def)
    moreover have "x ∉ stack_free (heap_typing t)"
      using l1(3) stack_free_pt[of x "heap_typing t" "heap_typing s"] ty x by auto
    ultimately show "x ∉ afp t p lvp ∧ fst (heap_typing t x) ∧ x ∉ stack_free (heap_typing t)"
      using b(3) l1 ty x by auto
  qed
qed

lemma conflicts_write:
  assumes rep: "solver_rep s p cs"
  defines "t ≡ heap_MsSolver_C_map p (λ_. conflicts_C_update (λa. a + 1) (heap_MsSolver_C s p)) s"
  shows "solver_rep t p (cs⦇ctr := (ctr cs)⦇conflicts := conflicts (ctr cs) + 1⦈⦈) ∧ sfp t p = sfp s p ∧
         sstep s p {} t ∧ heap_typing t = heap_typing s ∧ lframe (ptr_span p) s t"
proof -
  let ?x = "conflicts_C_update (λa. a + 1) (heap_MsSolver_C s p)"
  have ae: "addr_eq ?x (heap_MsSolver_C s p)" by (simp add: addr_eq_def)
  have sc: "scalars_fields ?x (heap_MsReal_C s (spe p)) (cs⦇ctr := (ctr cs)⦇conflicts := conflicts (ctr cs) + 1⦈⦈)"
    using solver_rep_scalars_heap[OF rep] by (simp add: scalars_fields_def)
  have oth: "crep u p c (cs⦇ctr := (ctr cs)⦇conflicts := conflicts (ctr cs) + 1⦈⦈) = crep u p c cs" for u c
    by (cases c) simp_all
  note R = solver_rep_scalar_write[OF rep ae sc oth]
  have fr: "lframe (ptr_span p) s t"
    unfolding t_def heap_MsSolver_C_map_keep[OF ae]
    by (rule lframe_mono[OF lframe_ded_solver0]) (use ptr_span_self[of p] in blast)
  have st: "sstep s p {} t"
    by (rule sstepI[OF fr, where B="{}"]) (use span_sfp[of p s] R solver_rep_nv[OF rep] in ‹auto simp: sfresh_def t_def›)
  show ?thesis using R st fr solver_rep_nv[OF rep] by (simp add: t_def)
qed

lemma starts_write:
  assumes rep: "solver_rep s p cs"
  defines "t ≡ heap_MsSolver_C_map p (λ_. starts_C_update (λa. a + 1) (heap_MsSolver_C s p)) s"
  shows "solver_rep t p (cs⦇ctr := (ctr cs)⦇starts := starts (ctr cs) + 1⦈⦈) ∧ sfp t p = sfp s p ∧
         sstep s p {} t ∧ heap_typing t = heap_typing s ∧ lframe (ptr_span p) s t"
proof -
  let ?x = "starts_C_update (λa. a + 1) (heap_MsSolver_C s p)"
  have ae: "addr_eq ?x (heap_MsSolver_C s p)" by (simp add: addr_eq_def)
  have sc: "scalars_fields ?x (heap_MsReal_C s (spe p)) (cs⦇ctr := (ctr cs)⦇starts := starts (ctr cs) + 1⦈⦈)"
    using solver_rep_scalars_heap[OF rep] by (simp add: scalars_fields_def)
  have oth: "crep u p c (cs⦇ctr := (ctr cs)⦇starts := starts (ctr cs) + 1⦈⦈) = crep u p c cs" for u c
    by (cases c) simp_all
  note R = solver_rep_scalar_write[OF rep ae sc oth]
  have fr: "lframe (ptr_span p) s t"
    unfolding t_def heap_MsSolver_C_map_keep[OF ae]
    by (rule lframe_mono[OF lframe_ded_solver0]) (use ptr_span_self[of p] in blast)
  have st: "sstep s p {} t"
    by (rule sstepI[OF fr, where B="{}"]) (use span_sfp[of p s] R solver_rep_nv[OF rep] in ‹auto simp: sfresh_def t_def›)
  show ?thesis using R st fr solver_rep_nv[OF rep] by (simp add: t_def)
qed


section ‹‹search_finish› and the failure exit›

text ‹Clearing the ‹learned› vector (deallocating) in the joint frame.›
lemma learned_clear:
  assumes rep: "solver_rep u p c" and ir: "irep u lvp L" and ls: "lsep u p lvp"
  shows "ms_vec_clear' lvp 1 ∙ u ⦃λr t. solver_rep t p c ∧ sfp t p = sfp u p ∧ irep t lvp [] ∧ int.fp t lvp = ptr_span lvp ∧
     lframe (int.fp u lvp) u t ∧ astep u p lvp {} t ∧ Analyze3.aok t p lvp ∧
     (∀x∈ptr_span lvp. heap_typing t x = heap_typing u x)⦄"
proof -
  note r = irep_rep[OF ir]
  have dj: "ptr_span lvp ∩ int.blk u lvp = {}" by (rule int.rep_disj[OF r])
  show ?thesis
  proof (rule runs_to_weaken[OF ms_vec_clear'_fine[OF r, of 1]], simp only: if_False one_neq_zero, elim conjE)
    fix r t
    assume r0: "int.rep t lvp []" and b0: "int.blk t lvp = {}" and vf: "vframe (int.blk u lvp) lvp u t"
    have F: "lframe (int.fp u lvp) u t" using vframe_lframe[OF vf] by (simp add: int.fp_def Un_commute)
    have dS: "int.fp u lvp ∩ sfp u p = {}" using ls by (simp add: lsep_def)
    note R = solver_rep_frame[OF rep F dS]
    have fp: "int.fp t lvp = ptr_span lvp" using b0 by (simp add: int.fp_def)
    have ir': "irep t lvp []" using r0 by (simp add: irep_def irange_def)
    have ty: "∀x∈ptr_span lvp. heap_typing t x = heap_typing u x" using vframe_typing_out[OF vf] dj by blast
    have ns: "ptr_span lvp ∩ stack_free (heap_typing t) = {}"
    proof -
      have "x ∉ stack_free (heap_typing t)" if x: "x ∈ ptr_span lvp" for x
      proof
        assume "x ∈ stack_free (heap_typing t)"
        then have "x ∈ stack_free (heap_typing u)" using stack_free_pt[of x "heap_typing t" "heap_typing u"] ty x by simp
        then show False using ls x by (auto simp: lsep_def int.fp_def)
      qed
      then show ?thesis by blast
    qed
    have ls': "lsep t p lvp" using fp ns R dS by (auto simp: lsep_def int.fp_def)
    have st: "astep u p lvp {} t"
      by (rule astepI[OF F _ _ _ ty, where B="{}"]) (use R fp ir' ls' in ‹auto simp: afp_def sfresh_def int.fp_def lvok_def›)
    have ao: "Analyze3.aok t p lvp" using R ir' ls' by (auto simp: Analyze3.aok_def)
    show "solver_rep t p c ∧ sfp t p = sfp u p ∧ irep t lvp [] ∧ int.fp t lvp = ptr_span lvp ∧
     lframe (int.fp u lvp) u t ∧ astep u p lvp {} t ∧ Analyze3.aok t p lvp ∧
     (∀x∈ptr_span lvp. heap_typing t x = heap_typing u x)"
      using R fp ir' F st ao ty by simp
  qed
qed

lemma search_finish'_spec:
  assumes rep: "solver_rep u p c" and ir: "irep u lvp L" and ls: "lsep u p lvp"
    and xo: "xsep u p lvp (ptr_span out)" and vo: "IS_VALID(MsLbool_C) u out"
  shows "search_finish' lvp v out ∙ u ⦃λr t. r = Result 1 ∧ solver_rep t p c ∧ heap_MsLbool_C t out = v ∧
     astep u p lvp (ptr_span out) t ∧ Analyze3.aok t p lvp ∧
     (∀x∈ptr_span out ∪ ptr_span lvp. heap_typing t x = heap_typing u x)⦄"
proof -
  have dO: "ptr_span out ∩ int.fp u lvp = {}" using xo by (auto simp: xsep_def afp_def)
  show ?thesis
    unfolding search_finish'_def
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF learned_clear[OF rep ir ls]])
    subgoal premises P for r1 t1
    proof -
      have R1: "solver_rep t1 p c" "sfp t1 p = sfp u p" and F: "lframe (int.fp u lvp) u t1"
        and st1: "astep u p lvp {} t1" and ao1: "Analyze3.aok t1 p lvp"
        and tyl: "∀x∈ptr_span lvp. heap_typing t1 x = heap_typing u x" using P by simp_all
      have vo1: "IS_VALID(MsLbool_C) t1 out" using lframe_valid[OF F, of out] dO vo by (simp add: Int_commute)
      note XO = astep_out[OF st1 xo, simplified]
      let ?t2 = "heap_MsLbool_C_update (λh. h(out := v)) t1"
      have F2: "lframe (ptr_span out) t1 ?t2" by (rule lframe_heap_MsLbool_C_upd0) simp
      have dO1: "ptr_span out ∩ afp t1 p lvp = {}" using XO by (auto simp: xsep_def)
      note A2 = Analyze3.aok_frame[OF ao1 F2 dO1]
      have R2: "solver_rep ?t2 p c" using solver_rep_frame[OF R1(1) F2] dO1 by (auto simp: afp_def)
      have ty2l: "∀x∈ptr_span lvp. heap_typing ?t2 x = heap_typing t1 x" by simp
      have lk2: "lvok ?t2 p lvp" using A2 by (auto simp: Analyze3.aok_def lvok_def)
      have st2: "astep t1 p lvp (ptr_span out) ?t2"
        by (rule astepI[OF F2 _ _ _ ty2l, where B="{}"]) (use A2 lk2 in ‹auto simp: sfresh_def›)
      have ST: "astep u p lvp (ptr_span out) ?t2" by (rule astep_trans[OF st1 st2])
      have ty2: "∀x∈ptr_span out ∪ ptr_span lvp. heap_typing ?t2 x = heap_typing u x" using XO tyl by (simp add: ball_Un)
      show ?thesis
        apply (rule conjI)
        subgoal
          apply (intro allI impI)
          apply simp
          apply runs_to_vcg
          subgoal by (rule vo1)
          using R2 ST A2 XO tyl by auto
        subgoal by (auto simp: default_unit_def)
        done
    qed
    done
qed

text ‹The failure exit after the loop: ‹ms_vec_clear(&learned, 1)› and
  ‹solver_fail›.›
lemma search_fail_exit:
  assumes ao: "Analyze3.aok u p lvp"
  shows "(do { ret ← liftE (ms_vec_clear' lvp 1); liftE (solver_fail' p) >>= throw }) ∙ u
     ⦃λr t. r = Exn 0 ∧ Dead t p ∧ astep u p lvp {} t ∧ Analyze3.aok t p lvp ∧
            (∀x∈ptr_span lvp. heap_typing t x = heap_typing u x)⦄"
proof -
  obtain c L where rep: "solver_rep u p c" and ir: "irep u lvp L" and ls: "lsep u p lvp"
    using ao by (auto simp: Analyze3.aok_def)
  show ?thesis
    supply runs_to_weaken[OF learned_clear[OF rep ir ls], runs_to_vcg]
    apply runs_to_vcg
    subgoal premises P for t
    proof -
      have R: "solver_rep t p c" "irep t lvp []" "astep u p lvp {} t" "Analyze3.aok t p lvp"
        and ty: "∀x∈ptr_span lvp. heap_typing t x = heap_typing u x" using P by simp_all
      have lst: "lsep t p lvp" using R(4) by (simp add: Analyze3.aok_def)
      show ?thesis
        apply (rule runs_to_weaken[OF solver_fail'_spec[OF R(1)]])
        subgoal premises Q for r t'
        proof -
          have r0: "r = Result 0" and R': "solver_rep t' p (c⦇failed := True⦈)" "sfp t' p = sfp t p" "Dead t' p"
            and F: "lframe (ptr_span p) t t'" using Q by simp_all
          have dS: "ptr_span p ⊆ sfp t p" by (rule span_sfp)
          have dI: "ptr_span p ∩ int.fp t lvp = {}" using lst dS by (auto simp: lsep_def)
          note I = irep_frame[OF R(2) F dI]
          have tyI: "∀x∈int.fp t lvp. heap_typing t' x = heap_typing t x" using lframe_typing_out[OF F] dI by blast
          have ns: "int.fp t' lvp ∩ stack_free (heap_typing t') = {}"
          proof -
            have "x ∉ stack_free (heap_typing t')" if x: "x ∈ int.fp t' lvp" for x
            proof
              assume "x ∈ stack_free (heap_typing t')"
              then have "x ∈ stack_free (heap_typing t)"
                using stack_free_pt[of x "heap_typing t'" "heap_typing t"] tyI x I by simp
              then show False using lst x I by (auto simp: lsep_def)
            qed
            then show ?thesis by blast
          qed
          have ls': "lsep t' p lvp" using ns I R'(2) lst by (simp add: lsep_def)
          have ao': "Analyze3.aok t' p lvp" using R'(1) I ls' by (auto simp: Analyze3.aok_def)
          have tyl0: "∀x∈ptr_span lvp. heap_typing t' x = heap_typing t x" using tyI by (auto simp: int.fp_def)
          have st': "astep t p lvp {} t'"
            by (rule astepI[OF F _ _ _ tyl0, where B="{}"]) (use dS I R'(2) ls' in ‹auto simp: afp_def sfresh_def lvok_def›)
          have ST: "astep u p lvp {} t'" by (rule astep_trans[OF R(3) st'])
          have tyl: "∀x∈ptr_span lvp. heap_typing t' x = heap_typing u x"
            using ty tyI by (auto simp: int.fp_def)
          show ?thesis unfolding r0 apply simp apply runs_to_vcg using R'(3) ST ao' tyl by simp
        qed
        done
    qed
    done
qed


section ‹Pieces of the loop body›

lemma SL_hook_ok: "SL F0 A c ⟹ hook_ok c"
  by (auto simp: SL_def solver_wf_def W11_def hook_ok_def)

lemma sr_disp_fail: "sr_disp lvp out 0 cc ∙ u ⦃λr t. r = Exn (Inr ()) ∧ t = u⦄"
  unfolding sr_disp_def by runs_to_vcg (simp_all add: SEARCH_FAIL_def)

lemma sr_disp_cont: "sr_disp lvp out 1 cc ∙ u ⦃λr t. r = Result cc ∧ t = u⦄"
  unfolding sr_disp_def by runs_to_vcg (simp_all add: SEARCH_FAIL_def SEARCH_UNDEF_def SEARCH_FALSE_def SEARCH_TRUE_def)

definition lb_of :: "int ⇒ MsLbool_C" where
  "lb_of v = (if v = 4 then MsLbool_C 2 else if v = 2 then MsLbool_C 1 else MsLbool_C 0)"

lemma sr_disp_fin:
  assumes v: "v = 2 ∨ v = 3 ∨ v = 4"
    and rep: "solver_rep u p c" and ir: "irep u lvp L" and ls: "lsep u p lvp"
    and xo: "xsep u p lvp (ptr_span out)" and vo: "IS_VALID(MsLbool_C) u out"
  shows "sr_disp lvp out v cc ∙ u ⦃λr t. r = Exn (Inl 1) ∧ solver_rep t p c ∧ heap_MsLbool_C t out = lb_of v ∧
     astep u p lvp (ptr_span out) t ∧ Analyze3.aok t p lvp ∧
     (∀x∈ptr_span out ∪ ptr_span lvp. heap_typing t x = heap_typing u x)⦄"
  using v unfolding sr_disp_def
  apply (elim disjE)
  subgoal
    apply (simp add: SEARCH_FAIL_def SEARCH_UNDEF_def SEARCH_FALSE_def SEARCH_TRUE_def)
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF search_finish'_spec[OF rep ir ls xo vo]])
    by (simp add: lb_of_def)
  subgoal
    apply (simp add: SEARCH_FAIL_def SEARCH_UNDEF_def SEARCH_FALSE_def SEARCH_TRUE_def)
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF search_finish'_spec[OF rep ir ls xo vo]])
    by (simp add: lb_of_def)
  subgoal
    apply (simp add: SEARCH_FAIL_def SEARCH_UNDEF_def SEARCH_FALSE_def SEARCH_TRUE_def)
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF search_finish'_spec[OF rep ir ls xo vo]])
    by (simp add: lb_of_def)
  done

text ‹No conflict: the limit and budget tests, then ‹search_stop› or
  ‹search_decide›.›
lemma sr_dstep_spec:
  assumes rep: "solver_rep t1 p c1" and sl: "SL F0 A c1" and q: "qh c1 = length (trail c1)"
    and dlb: "dl c1 < ms_int_max - 1" and alb: "length A < ms_int_max - 1" and nh: "coll_hook (hooks c1) = 0"
  shows "sr_dstep p lim cc ∙ t1 ⦃λr t. sstep t1 p {} t ∧ (∃c'. solver_rep t p c') ∧
     (∃st. r = Result (cc, st) ∧ (st = 0 ∨ (∃c'. solver_rep t p c' ∧ dec_res2 F0 A c1 st c') ∨
                                   (st = 4 ∧ (∃c'. solver_rep t p c' ∧ srch_undef F0 A c'))))⦄"
proof -
  have hk: "hook_ok c1" by (rule SL_hook_ok[OF sl])
  note ST = search_stop'_spec[OF rep sl q]
  note DC = search_decide'_spec_dl[OF rep sl q dlb alb nh maint4_ok simp_hyp_holds red_hyp_holds]
  have SP: "search_stop' p ∙ t1 ⦃λr t. sstep t1 p {} t ∧ (∃c'. solver_rep t p c') ∧
     (∃st. r = Result st ∧ (st = 0 ∨ (∃c'. solver_rep t p c' ∧ dec_res2 F0 A c1 st c') ∨
                             (st = 4 ∧ (∃c'. solver_rep t p c' ∧ srch_undef F0 A c'))))⦄"
    by (rule runs_to_weaken[OF ST]) (auto simp: Dead_def)
  have DP: "search_decide' p ∙ t1 ⦃λr t. sstep t1 p {} t ∧ (∃c'. solver_rep t p c') ∧
     (∃st. r = Result st ∧ (st = 0 ∨ (∃c'. solver_rep t p c' ∧ dec_res2 F0 A c1 st c') ∨
                             (st = 4 ∧ (∃c'. solver_rep t p c' ∧ srch_undef F0 A c'))))⦄"
    by (rule runs_to_weaken[OF DC]) blast
  show ?thesis
    unfolding sr_dstep_def
    apply runs_to_vcg
    subgoal
      apply (rule runs_to_weaken[OF SP])
      apply runs_to_vcg
      by auto
    subgoal
      apply (rule runs_to_weaken[OF ms_solver_within_budget'_spec[OF rep hk]])
      subgoal for r t
        apply (elim conjE disjE)
        subgoal apply simp apply runs_to_vcg apply (rule runs_to_weaken[OF SP]) apply runs_to_vcg by auto
        subgoal apply simp apply runs_to_vcg apply (rule runs_to_weaken[OF DP]) apply runs_to_vcg by auto
        done
      done
    done
qed


text ‹The typing of the ‹learned› struct itself is kept (needed to release
  its stack cell).›
definition lty :: "MsIntVec_C ptr ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "lty v s t ⟷ (∀x∈ptr_span v. heap_typing t x = heap_typing s x)"

lemma lty_refl [simp]: "lty v s s" by (simp add: lty_def)

lemma lty_trans: "lty v s t ⟹ lty v t u ⟹ lty v s u" by (simp add: lty_def)

lemma lty_lframe: "lframe A s t ⟹ ptr_span v ∩ A = {} ⟹ lty v s t"
  unfolding lty_def using lframe_typing_out by blast

lemma lty_sstep:
  assumes st: "sstep s p Y t" and ir: "irep s v L" and ls: "lsep s p v" and d: "Y ∩ ptr_span v = {}"
  shows "lty v s t"
proof -
  have xl: "xloc s p (ptr_span v)"
    using ls irep_typed[OF ir] by (auto simp: xloc_def lsep_def int.fp_def)
  obtain A where "lframe A s t" "ptr_span v ∩ A ⊆ Y" using sstep_lframe_xloc[OF st xl] by blast
  then show ?thesis using d by (intro lty_lframe[of A]) blast+
qed

text ‹The one fact about the failure exit of ‹search_conflict› that the
  proofs of Analyze3/Search2 do not carry: when it returns ‹SEARCH_FAIL›,
  the solver and the caller's ‹learned› vector are still represented
  (‹Analyze3.aok›) and the joint footprint changed only by fresh blocks.
  The caller ‹ms_solver_search› releases ‹learned› afterwards
  (‹ms_vec_clear(&learned, 1)›), which needs the representation, and
  releases its stack cell, which needs the typing of the struct (‹lty›).
  Stated as a hypothesis of the search theorem and discharged below
  (‹conf_fail_hyp_holds›) from ‹search_conflict'_learn›: ‹astep› keeps the
  struct typing and the representation of ‹learned› on every exit.›
definition conf_fail_hyp :: "MsSolver_C ptr ⇒ bool" where
  "conf_fail_hyp p ⟷ (∀s cs cr qc lvp L F0 A. solver_rep s p cs ⟶ CM cs cr qc ⟶ PF F0 A cs ⟶ 0 < dl cs ⟶
     irep s lvp L ⟶ lsep s p lvp ⟶ 0 < learntsize_adjust_cnt (ctr cs) ⟶
     search_conflict' p cr lvp ∙ s ?⦃λr t. lty lvp s t ∧ (r = Result 0 ⟶ astep s p lvp {} t ∧ Analyze3.aok t p lvp)⦄)"

lemma xsep_xloc: "xsep s p lvp X ⟹ xloc s p X"
  by (auto simp: xsep_def xloc_def afp_def)

lemma astep_lty: "astep s p lvp X t ⟹ lty lvp s t"
  using astep_ty by (simp add: lty_def)

theorem conf_fail_hyp_holds: "conf_fail_hyp p"
  unfolding conf_fail_hyp_def
proof (intro allI impI)
  fix s cs cr qc lvp L F0 A
  assume rep: "solver_rep s p cs" and cm: "CM cs cr qc" and pf: "PF F0 A cs" and d: "0 < dl cs"
    and ir: "irep s lvp L" and ls: "lsep s p lvp" and cp: "0 < learntsize_adjust_cnt (ctr cs)"
  show "search_conflict' p cr lvp ∙ s ?⦃λr t. lty lvp s t ∧ (r = Result 0 ⟶ astep s p lvp {} t ∧ Analyze3.aok t p lvp)⦄"
    by (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF search_conflict'_learn[OF rep cm pf d ir ls cp]]])
       (auto dest: astep_lty)
qed

lemma search_conflict'_full:
  assumes CH: "conf_fail_hyp p" and rep: "solver_rep s p cs" and cm: "CM cs cr qc" and pf: "PF F0 A cs"
    and ir: "irep s lvp L" and ls: "lsep s p lvp" and cp: "0 < learntsize_adjust_cnt (ctr cs)"
  shows "search_conflict' p cr lvp ∙ s ⦃λr t. astep s p lvp {} t ∧ Analyze3.aok t p lvp ∧ lty lvp s t ∧
     (r = Result 0 ∨ (r = Result 1 ∧ (∃c'. solver_rep t p c' ∧ conf_res F0 A cs c')) ∨
      (r = Result 2 ∧ (∃c'. solver_rep t p c' ∧ srch_false F0 A c')))⦄"
proof (cases "dl cs = 0")
  case True
  have ao: "Analyze3.aok s p lvp" using rep ir ls by (auto simp: Analyze3.aok_def)
  show ?thesis
    by (rule runs_to_weaken[OF search_conflict'_root[OF rep cm pf True]]) (use ao rep in auto)
next
  case False
  then have d: "0 < dl cs" by simp
  have P: "search_conflict' p cr lvp ∙ s ?⦃λr t. lty lvp s t ∧ (r = Result 0 ⟶ astep s p lvp {} t ∧ Analyze3.aok t p lvp)⦄"
    using CH rep cm pf d ir ls cp unfolding conf_fail_hyp_def by blast
  show ?thesis
    by (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF P search_conflict'_learn[OF rep cm pf d ir ls cp]]])
       (auto simp: conf_R_def)
qed

text ‹A conflict: ‹++conflicts›, the overflow guard of the local counter,
  ‹search_conflict›.›
lemma sr_cstep_spec:
  assumes CH: "conf_fail_hyp p" and rep: "solver_rep t1 p c1" and cm: "CM c1 cr qc" and pf: "PF F0 A c1"
    and ir: "irep t1 lvp L" and ls: "lsep t1 p lvp" and cp: "0 < learntsize_adjust_cnt (ctr c1)"
    and xc: "xsep t1 p lvp (ptr_span cf)" and hc: "heap_w32 t1 cf = cr" and cc0: "0 ≤ cc" and cc1: "cc ≤ INT_MAX"
  shows "sr_cstep p cc cf lvp ∙ t1 ⦃λr t. astep t1 p lvp {} t ∧ Analyze3.aok t p lvp ∧ lty lvp t1 t ∧
     (r = Exn (Inr ()) ∨ (∃st. r = Result (cc + 1, st) ∧ cc < INT_MAX ∧
        (st = 0 ∨ (st = 1 ∧ (∃c'. solver_rep t p c' ∧
                                    conf_res F0 A (c1⦇ctr := (ctr c1)⦇conflicts := conflicts (ctr c1) + 1⦈⦈) c')) ∨
         (st = 2 ∧ (∃c'. solver_rep t p c' ∧ srch_false F0 A c')))))⦄"
proof -
  let ?c2 = "c1⦇ctr := (ctr c1)⦇conflicts := conflicts (ctr c1) + 1⦈⦈"
  let ?t2 = "heap_MsSolver_C_map p (λ_. conflicts_C_update (λa. a + 1) (heap_MsSolver_C t1 p)) t1"
  note W = conflicts_write[OF rep]
  have r2: "solver_rep ?t2 p ?c2" and st2: "sstep t1 p {} ?t2" and ht2: "heap_typing ?t2 = heap_typing t1" using W by simp_all
  have lt2: "lty lvp t1 ?t2" using ht2 by (simp add: lty_def)
  note SA = sstep_astep[OF rep ir ls st2]
  have ir2: "irep ?t2 lvp L" and ls2: "lsep ?t2 p lvp" and a2: "astep t1 p lvp {} ?t2" using SA by simp_all
  have hc2: "heap_w32 ?t2 cf = cr" using w32_keep[OF st2 xsep_xloc[OF xc]] hc by simp
  have sc: "srch_scal c1 ?c2" by (simp add: srch_scal_ctr)
  have cm2: "CM ?c2 cr qc" using srch_scal_CM[OF sc] cm by simp
  have pf2: "PF F0 A ?c2" using srch_scal_PF[OF sc] pf by simp
  have cp2: "0 < learntsize_adjust_cnt (ctr ?c2)" using cp by simp
  note SC = search_conflict'_full[OF CH r2 cm2 pf2 ir2 ls2 cp2]
  have ao2: "Analyze3.aok ?t2 p lvp" unfolding Analyze3.aok_def using r2 ir2 ls2 by blast
  show ?thesis
    unfolding sr_cstep_def
    apply runs_to_vcg
    subgoal by (rule solver_rep_valid[OF rep])
    subgoal using a2 by simp
    subgoal using ao2 by simp
    subgoal using lt2 by simp
    subgoal using cc0 by linarith
    subgoal using cc1 by linarith
    apply (simp only: hc)
    apply (rule runs_to_weaken[OF SC])
    apply runs_to_vcg
    using astep_trans[OF a2] lty_trans[OF lt2] cc1 by auto
qed


section ‹The loop body›

text ‹The loop invariant on the abstract state (finding S3: ‹dlinv›; the
  configuration condition of the maintenance functions; the learnt-size
  counter guard of ‹search_conflict›).›
definition sr_core :: "formula ⇒ lit list ⇒ cst ⇒ bool" where
  "sr_core F0 A c ⟷ SL F0 A c ∧ dlinv A c ∧ coll_hook (hooks c) = 0 ∧ 0 < learntsize_adjust_cnt (ctr c)"

text ‹Outcomes of one iteration from loop state ‹cc› with decision level
  ‹d›: continue with a larger counter, or the same counter and a larger
  decision level (the termination measure); a normal exit (‹search_finish›
  returned 1 with the status in ‹*out›); or a break (failure exit).›
definition sr_res :: "formula ⇒ lit list ⇒ MsSolver_C ptr ⇒ MsLbool_C ptr ⇒ int ⇒ nat ⇒
    ((8 word + unit) option, int) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "sr_res F0 A p out cc d r t ⟷
     (∀cc'. r = Result cc' ⟶ cc' ≤ INT_MAX ∧ cc ≤ cc' ∧ IS_VALID(MsLbool_C) t out ∧
        (∃c'. solver_rep t p c' ∧ sr_core F0 A c' ∧ (cc < cc' ∨ (cc' = cc ∧ d < dl c')))) ∧
     (∀e. r = Exn e ⟶ e = Inr () ∨ (e = Inl 1 ∧ fin_ok F0 A p out t))"

text ‹The facts of ‹ms_solver_propagate'_srch› from ‹pg_post›.›
lemma pg_post_srch:
  assumes pp: "pg_post cs cs' cr" and sl: "SL F0 A cs"
  shows "tlim cs' = tlim cs ∧ nv cs' = nv cs ∧ hooks cs' = hooks cs ∧ cfg cs' = cfg cs ∧
         length (trail cs) ≤ length (trail cs') ∧ learntsize_adjust_cnt (ctr cs') = learntsize_adjust_cnt (ctr cs) ∧
         ((cr = cref_undef ∧ SL F0 A cs' ∧ qh cs' = length (trail cs')) ∨ (∃qc. CM cs' cr qc ∧ PF F0 A cs'))"
proof -
  have pf: "PF F0 A cs" using sl by (simp add: SL_def)
  have PFk: "PF F0 A cs'" if "ok cs'" using that pf pg_postD(1)[OF pp] by (simp add: PF_def prel_def)
  note D = pg_postD[OF pp]
  have tn: "tlim cs' = tlim cs ∧ nv cs' = nv cs ∧ hooks cs' = hooks cs ∧ cfg cs' = cfg cs ∧
            length (trail cs) ≤ length (trail cs')" using D(1) by (simp add: prel_def)
  have cn: "learntsize_adjust_cnt (ctr cs') = learntsize_adjust_cnt (ctr cs)" using D(3) by auto
  show ?thesis
  proof (cases "cr = cref_undef ∧ PO cs' ∧ qh cs' = length (trail cs')")
    case True
    then have po: "PO cs'" and q: "qh cs' = length (trail cs')" by simp_all
    have pf': "PF F0 A cs'" using PFk po by (simp add: PO_def)
    show ?thesis using srch_prop_exit[OF po q pf'] True tn cn by simp
  next
    case False
    then obtain qc where cm: "CM cs' cr qc" using D(2) by blast
    show ?thesis using cm PFk[OF CMD(3)[OF cm]] tn cn by blast
  qed
qed

lemma xsep_sloc: "xsep s p lvp X ⟹ sloc s p X"
  by (auto simp: xsep_def sloc_def afp_def)

lemma sr_dl_bound:
  assumes sl: "SL F0 A c" and di: "dlinv A c" and alb: "length A < 2^30"
  shows "dl c < ms_int_max - 1" "dl c < 2^31"
proof -
  have wf: "solver_wf c" by (rule SLD(1)[OF sl])
  have "length (trail c) ≤ nv c" by (rule wf_trail_le_nv[OF solver_wfD(2)[OF wf]])
  moreover have "nv c < 1073741823" by (rule wf_nv_small[OF wf])
  moreover have "dl c ≤ length A + length (trail c)" using di by (simp add: dlinv_def)
  ultimately show "dl c < ms_int_max - 1" "dl c < 2^31" using alb by (simp_all add: ms_int_max_def)
qed


definition fin_st :: "formula ⇒ lit list ⇒ int ⇒ cst ⇒ bool" where
  "fin_st F0 A st c ⟷ (st = 4 ∧ srch_undef F0 A c) ∨ (st = 2 ∧ srch_false F0 A c) ∨ (st = 3 ∧ srch_sat F0 A c)"

text ‹The dispatch after one step ‹t1 → t› of the joint state.›
lemma sr_disp_after:
  assumes a2: "astep t1 p lvp {} t" and ao: "Analyze3.aok t p lvp"
    and xc: "xsep t1 p lvp (ptr_span cf)" and xo: "xsep t1 p lvp (ptr_span out)" and vo: "IS_VALID(MsLbool_C) t1 out"
    and dco: "ptr_span cf ∩ ptr_span out = {}" and tl: "lty lvp t1 t"
    and cs: "st = 0 ∨ (st = 1 ∧ R) ∨ ((st = 2 ∨ st = 3 ∨ st = 4) ∧ (∃c'. solver_rep t p c' ∧ fin_st F0 A st c'))"
  shows "sr_disp lvp out st cc' ∙ t ⦃λr u. (∀x∈ptr_span cf. heap_typing u x = heap_typing t1 x) ∧
     astep t1 p lvp (ptr_span out) u ∧ Analyze3.aok u p lvp ∧ (∀x∈ptr_span out. heap_typing u x = heap_typing t1 x) ∧
     lty lvp t1 u ∧ (r = Exn (Inr ()) ∨ (r = Result cc' ∧ st = 1 ∧ R ∧ u = t ∧ IS_VALID(MsLbool_C) u out) ∨ (r = Exn (Inl 1) ∧ fin_ok F0 A p out u))⦄"
proof -
  have XO: "xsep t p lvp (ptr_span out) ∧ (∀x∈ptr_span out. heap_typing t x = heap_typing t1 x) ∧
            (∃A. lframe A t1 t ∧ A ∩ ptr_span out = {})" by (rule astep_out[OF a2 xo]) simp
  have XC: "xsep t p lvp (ptr_span cf) ∧ (∀x∈ptr_span cf. heap_typing t x = heap_typing t1 x) ∧
            (∃A. lframe A t1 t ∧ A ∩ ptr_span cf = {})" by (rule astep_out[OF a2 xc]) simp
  have vo': "IS_VALID(MsLbool_C) t out" by (rule xsep_valid[OF a2 xo subset_refl vo])
  have at: "astep t1 p lvp (ptr_span out) t" by (rule astep_mono[OF a2]) simp
  have T0: "(∀x∈ptr_span cf. heap_typing t x = heap_typing t1 x) ∧ astep t1 p lvp (ptr_span out) t ∧ Analyze3.aok t p lvp ∧
            (∀x∈ptr_span out. heap_typing t x = heap_typing t1 x)" using XO XC at ao by blast
  from cs consider (f) "st = 0" | (c) "st = 1" "R" | (n) c' where "st = 2 ∨ st = 3 ∨ st = 4" "solver_rep t p c'" "fin_st F0 A st c'"
    by blast
  then show ?thesis
  proof cases
    case f
    show ?thesis unfolding f by (rule runs_to_weaken[OF sr_disp_fail]) (use T0 tl in simp)
  next
    case c
    show ?thesis unfolding c(1) by (rule runs_to_weaken[OF sr_disp_cont]) (use T0 c(2) vo' tl in simp)
  next
    case n
    note v = n(1) and rc = n(2) and fs = n(3)
    obtain L where ir: "irep t lvp L" and ls: "lsep t p lvp" using ao by (auto simp: Analyze3.aok_def)
    show ?thesis
      apply (rule runs_to_weaken[OF sr_disp_fin[OF v rc ir ls XO[THEN conjunct1] vo']])
      subgoal premises P for r u
      proof -
        have au: "astep t p lvp (ptr_span out) u" and tyu: "∀x∈ptr_span out ∪ ptr_span lvp. heap_typing u x = heap_typing t x"
          and ru: "solver_rep u p c'" and hv: "heap_MsLbool_C u out = lb_of st" and aou: "Analyze3.aok u p lvp"
          and r1: "r = Exn (Inl 1)" using P by simp_all
        have xct: "xsep t p lvp (ptr_span cf)" using XC by simp
        note YC = astep_out[OF au xct dco]
        have fo: "fin_ok F0 A p out u" using ru hv fs v unfolding fin_ok_def fin_st_def lb_of_def by auto
        have lu: "lty lvp t u" using tyu by (simp add: lty_def)
        show ?thesis using astep_trans[OF a2 au] YC XC XO tyu aou r1 fo lty_trans[OF tl lu] by simp
      qed
      done
  qed
qed

definition sr_rest where
  "sr_rest p lim out lvp cc cf ≡ do {
     guard (λs. IS_VALID(32 word) s cf);
     (cc, status) ← condition (λs. heap_w32 s cf ≠ 0xFFFFFFFF) (sr_cstep p cc cf lvp) (sr_dstep p lim cc);
     sr_disp lvp out status cc
   }"

lemmas sr_inner_fold = sr_inner_def[folded sr_rest_def]

lemma sr_rest_spec:
  assumes CH: "conf_fail_hyp p" and rep: "solver_rep t1 p c1" and alb: "length A < 2^30"
    and di: "dlinv A c1" and nh: "coll_hook (hooks c1) = 0" and cp: "0 < learntsize_adjust_cnt (ctr c1)"
    and st: "(heap_w32 t1 cf = cref_undef ∧ SL F0 A c1 ∧ qh c1 = length (trail c1)) ∨
             (∃qc. CM c1 (heap_w32 t1 cf) qc ∧ PF F0 A c1)"
    and ir: "irep t1 lvp L" and ls: "lsep t1 p lvp"
    and xc: "xsep t1 p lvp (ptr_span cf)" and rc: "root_ptr_valid (heap_typing t1) cf"
    and xo: "xsep t1 p lvp (ptr_span out)" and vo: "IS_VALID(MsLbool_C) t1 out" and dco: "ptr_span cf ∩ ptr_span out = {}"
    and cc0: "0 ≤ cc" and cc1: "cc ≤ INT_MAX"
  shows "sr_rest p lim out lvp cc cf ∙ t1 ⦃λr t. (∀x∈ptr_span cf. heap_typing t x = heap_typing t1 x) ∧
     astep t1 p lvp (ptr_span out) t ∧ Analyze3.aok t p lvp ∧
     (∀x∈ptr_span out. heap_typing t x = heap_typing t1 x) ∧ lty lvp t1 t ∧ sr_res F0 A p out cc (dl c1) r t⦄"
proof -
  have vc: "IS_VALID(32 word) t1 cf" by (rule core.root_ptr_valid_ptr_valid[OF rc])
  show ?thesis
    unfolding sr_rest_def
    apply runs_to_vcg
    subgoal by (rule vc)
    subgoal premises H
    proof -
      have ne: "heap_w32 t1 cf ≠ cref_undef" using H by (simp add: cref_undef_def)
      obtain qc where cm: "CM c1 (heap_w32 t1 cf) qc" and pf: "PF F0 A c1" using st ne by blast
      let ?c2 = "c1⦇ctr := (ctr c1)⦇conflicts := conflicts (ctr c1) + 1⦈⦈"
      have di2: "dlinv A ?c2" using di by (simp add: dlinv_def dl_def)
      have K: "sr_core F0 A c'" if "conf_res F0 A ?c2 c'" for c'
        using that dlinv_conf[OF that di2] nh by (simp add: conf_res_def sr_core_def)
      show ?thesis
        apply (rule runs_to_weaken[OF sr_cstep_spec[OF CH rep cm pf ir ls cp xc refl cc0 cc1]])
        subgoal premises P for r t
        proof -
          have a2: "astep t1 p lvp {} t" and ao: "Analyze3.aok t p lvp" and tl: "lty lvp t1 t" using P by simp_all
          have at: "astep t1 p lvp (ptr_span out) t" by (rule astep_mono[OF a2]) simp
          have XO: "∀x∈ptr_span out. heap_typing t x = heap_typing t1 x" using astep_out[OF a2 xo] by simp
          have XC: "∀x∈ptr_span cf. heap_typing t x = heap_typing t1 x" using astep_out[OF a2 xc] by simp
          from P[THEN conjunct2, THEN conjunct2]
          consider (b) "r = Exn (Inr ())"
            | (n) st where "r = Result (cc + 1, st)" "cc < INT_MAX"
                "st = 0 ∨ (st = 1 ∧ (∃c'. solver_rep t p c' ∧ conf_res F0 A ?c2 c')) ∨
                 (st = 2 ∧ (∃c'. solver_rep t p c' ∧ srch_false F0 A c'))"
            by blast
          then show ?thesis
          proof cases
            case b
            then show ?thesis using XO XC at ao tl by (simp add: sr_res_def)
          next
            case n
            have cs: "st = 0 ∨ (st = 1 ∧ (∃c'. solver_rep t p c' ∧ sr_core F0 A c')) ∨
                ((st = 2 ∨ st = 3 ∨ st = 4) ∧ (∃c'. solver_rep t p c' ∧ fin_st F0 A st c'))"
              using n(3) K unfolding fin_st_def by blast
            show ?thesis
              unfolding n(1) apply simp
              apply (rule runs_to_weaken[OF sr_disp_after[OF a2 ao xc xo vo dco tl cs]])
              using n(2) by (auto simp: sr_res_def)
          qed
        qed
        done
    qed
    subgoal premises H
    proof -
      have eu: "heap_w32 t1 cf = cref_undef" using H by (simp add: cref_undef_def)
      have ncm: "¬ CM c1 cref_undef qc" for qc
        using W5_db_ref_ne_undef[OF solver_wf_m7D(6)[OF CMD(1)], of c1 cref_undef] CMD(4) by blast
      have sl: "SL F0 A c1" and q: "qh c1 = length (trail c1)" using st eu ncm by auto
      note DB = sr_dl_bound[OF sl di alb]
      have alb': "length A < ms_int_max - 1" using alb by (simp add: ms_int_max_def)
      have asmA: "asm c1 = A" by (rule SLD(7)[OF sl])
      have K: "sr_core F0 A c' ∧ dl c1 < dl c'" if "dec_res2 F0 A c1 1 c'" for c'
        using that di nh cp asmA by (auto simp: dec_res2_def dec_res_def skeep_def sr_core_def)
      show ?thesis
        apply (rule runs_to_weaken[OF sr_dstep_spec[OF rep sl q DB(1) alb' nh]])
        subgoal premises P for r t
        proof -
          have s2: "sstep t1 p {} t" using P by simp
          note SA = sstep_astep[OF rep ir ls s2]
          have a2: "astep t1 p lvp {} t" and ir2: "irep t lvp L" and ls2: "lsep t p lvp" using SA by simp_all
          have tl: "lty lvp t1 t" by (rule lty_sstep[OF s2 ir ls]) simp
          have ao: "Analyze3.aok t p lvp" using P ir2 ls2 by (auto simp: Analyze3.aok_def)
          obtain st where r: "r = Result (cc, st)"
            and cs0: "st = 0 ∨ (∃c'. solver_rep t p c' ∧ dec_res2 F0 A c1 st c') ∨
                      (st = 4 ∧ (∃c'. solver_rep t p c' ∧ srch_undef F0 A c'))" using P by blast
          have cs: "st = 0 ∨ (st = 1 ∧ (∃c'. solver_rep t p c' ∧ sr_core F0 A c' ∧ dl c1 < dl c')) ∨
              ((st = 2 ∨ st = 3 ∨ st = 4) ∧ (∃c'. solver_rep t p c' ∧ fin_st F0 A st c'))"
          proof -
            { fix c' assume "solver_rep t p c'" "dec_res2 F0 A c1 st c'"
              then have ?thesis using K[of c'] unfolding dec_res2_def dec_res_def fin_st_def by auto }
            moreover { fix c' assume "st = 4" "solver_rep t p c'" "srch_undef F0 A c'"
              then have ?thesis unfolding fin_st_def by auto }
            ultimately show ?thesis using cs0 by blast
          qed
          show ?thesis
            unfolding r apply simp
            apply (rule runs_to_weaken[OF sr_disp_after[OF a2 ao xc xo vo dco tl cs]])
            using cc1 by (auto simp: sr_res_def)
        qed
        done
    qed
    done
qed


lemma xsep_Un: "xsep s p lvp (X ∪ Y) ⟷ xsep s p lvp X ∧ xsep s p lvp Y"
  by (auto simp: xsep_def)

lemma sr_inner_spec:
  assumes CH: "conf_fail_hyp p" and rep: "solver_rep s1 p c" and cr: "sr_core F0 A c" and alb: "length A < 2^30"
    and ir: "irep s1 lvp L" and ls: "lsep s1 p lvp"
    and xc: "xsep s1 p lvp (ptr_span cf)" and rc: "root_ptr_valid (heap_typing s1) cf"
    and xo: "xsep s1 p lvp (ptr_span out)" and vo: "IS_VALID(MsLbool_C) s1 out" and dco: "ptr_span cf ∩ ptr_span out = {}"
    and cc0: "0 ≤ cc" and cc1: "cc ≤ INT_MAX"
  shows "sr_inner p lim out lvp cc cf ∙ s1 ⦃λr t. (∀x∈ptr_span cf. heap_typing t x = heap_typing s1 x) ∧
     astep s1 p lvp (ptr_span cf ∪ ptr_span out) t ∧ Analyze3.aok t p lvp ∧
     (∀x∈ptr_span out. heap_typing t x = heap_typing s1 x) ∧ lty lvp s1 t ∧ sr_res F0 A p out cc (dl c) r t⦄"
proof -
  have sl: "SL F0 A c" and di: "dlinv A c" and nh: "coll_hook (hooks c) = 0" and cp: "0 < learntsize_adjust_cnt (ctr c)"
    using cr by (simp_all add: sr_core_def)
  have wf: "solver_wf c" and okc: "ok c" using SLD[OF sl] by simp_all
  have vc: "IS_VALID(32 word) s1 cf" by (rule core.root_ptr_valid_ptr_valid[OF rc])
  note PG = ms_solver_propagate'_spec_ty[OF rep wf okc xsep_sloc[OF xc] vc]
  have dY: "ptr_span cf ∩ int.fp s1 lvp = {}" using xc by (auto simp: xsep_def afp_def)
  show ?thesis
    unfolding sr_inner_fold
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF PG])
    subgoal premises P for r t1
    proof -
      have st1: "sstep s1 p (ptr_span cf) t1" and tc1: "∀x∈ptr_span cf. heap_typing t1 x = heap_typing s1 x"
        using P by simp_all
      note SA = sstep_astep[OF rep ir ls st1 dY]
      have ir1: "irep t1 lvp L" and ls1: "lsep t1 p lvp" and a1: "astep s1 p lvp (ptr_span cf) t1" using SA by simp_all
      have tl1: "lty lvp s1 t1" by (rule lty_sstep[OF st1 ir ls]) (use xc in ‹auto simp: xsep_def afp_def int.fp_def›)
      have doc: "ptr_span out ∩ ptr_span cf = {}" using dco by blast
      note XO = astep_out[OF a1 xo doc]
      have xo1: "xsep t1 p lvp (ptr_span out)" and to1: "∀x∈ptr_span out. heap_typing t1 x = heap_typing s1 x"
        using XO by simp_all
      obtain Af where Af: "lframe Af s1 t1" "Af ∩ ptr_span out = {}" using XO by blast
      have vo1: "IS_VALID(MsLbool_C) t1 out" using lframe_valid[OF Af(1), of out] Af(2) vo by (simp add: Int_commute)
      have xc1: "xsep t1 p lvp (ptr_span cf)" by (rule astep_xsep_ty[OF a1 xc tc1])
      have rc1: "root_ptr_valid (heap_typing t1) cf" using root_ptr_valid_cong[OF rc] tc1 by simp
      have a1X: "astep s1 p lvp (ptr_span cf ∪ ptr_span out) t1" by (rule astep_mono[OF a1]) simp
      have xX: "xsep t1 p lvp (ptr_span cf ∪ ptr_span out)" using xc1 xo1 by (simp add: xsep_Un)
      from P[THEN conjunct2, THEN conjunct2] show ?thesis
      proof (elim disjE conjE exE)
        assume r: "r = Result 0" and dd: "Dead t1 p"
        have ao1: "Analyze3.aok t1 p lvp" using dd ir1 ls1 by (auto simp: Analyze3.aok_def Dead_def)
        show ?thesis unfolding r apply simp apply runs_to_vcg
          using tc1 a1X ao1 to1 tl1 by (simp add: sr_res_def)
      next
        fix c1 assume r: "r = Result 1" and r1: "solver_rep t1 p c1" and pp: "pg_post c c1 (heap_w32 t1 cf)"
        note K = pg_post_srch[OF pp sl]
        have di1: "dlinv A c1" by (rule dlinv_same[OF di]) (use K in simp_all)
        have nh1: "coll_hook (hooks c1) = 0" and cp1: "0 < learntsize_adjust_cnt (ctr c1)" using K nh cp by simp_all
        have d1: "dl c1 = dl c" using K by (simp add: dl_def)
        have stt: "(heap_w32 t1 cf = cref_undef ∧ SL F0 A c1 ∧ qh c1 = length (trail c1)) ∨
             (∃qc. CM c1 (heap_w32 t1 cf) qc ∧ PF F0 A c1)" using K by blast
        note RS = sr_rest_spec[OF CH r1 alb di1 nh1 cp1 stt ir1 ls1 xc1 rc1 xo1 vo1 dco cc0 cc1, of lim]
        show ?thesis
          unfolding r apply simp
          apply (rule runs_to_weaken[OF RS])
          subgoal for r' t
            using astep_trans_x[OF a1X _ _ xX, of "ptr_span out" t] lty_trans[OF tl1, of t] tc1 to1 d1 by auto
          done
      qed
    qed
    done
qed


definition sr_bpost :: "formula ⇒ lit list ⇒ MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ MsLbool_C ptr ⇒ int ⇒ nat ⇒ lifted_globals ⇒
    ((8 word + unit) option, int) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "sr_bpost F0 A p lvp out cc d u r t ⟷ Analyze3.aok t p lvp ∧ (∀x∈ptr_span out. heap_typing t x = heap_typing u x) ∧
     lty lvp u t ∧ sr_res F0 A p out cc d r t"

lemma sr_res_frame:
  assumes "sr_res F0 A p out cc d r t" "lframe X t t'" "X ∩ sfp t p = {}" "X ∩ ptr_span out = {}"
  shows "sr_res F0 A p out cc d r t'"
proof -
  have R: "solver_rep t' p c'" if "solver_rep t p c'" for c' using solver_rep_frame[OF that assms(2,3)] by simp
  have O: "heap_MsLbool_C t' out = heap_MsLbool_C t out" by (rule lframe_lbool[OF assms(2)]) (use assms(4) in blast)
  have F: "fin_ok F0 A p out t'" if fo: "fin_ok F0 A p out t"
  proof -
    obtain c' where "solver_rep t p c'" and
      "(heap_MsLbool_C t out = MsLbool_C 2 ∧ srch_undef F0 A c') ∨ (heap_MsLbool_C t out = MsLbool_C 1 ∧ srch_false F0 A c') ∨
       (heap_MsLbool_C t out = MsLbool_C 0 ∧ srch_sat F0 A c')" using fo unfolding fin_ok_def by blast
    then show ?thesis unfolding fin_ok_def O using R by blast
  qed
  show ?thesis
    unfolding sr_res_def
  proof (rule conjI; intro allI impI)
    fix cc' assume r: "r = Result cc'"
    then have H: "cc' ≤ INT_MAX ∧ cc ≤ cc' ∧ IS_VALID(MsLbool_C) t out ∧ (∃c'. solver_rep t p c' ∧ sr_core F0 A c' ∧ (cc < cc' ∨ (cc' = cc ∧ d < dl c')))"
      using assms(1) unfolding sr_res_def by simp
    then obtain c' where "solver_rep t p c'" "sr_core F0 A c'" "cc < cc' ∨ (cc' = cc ∧ d < dl c')" by blast
    moreover have "IS_VALID(MsLbool_C) t' out" using lframe_valid[OF assms(2), of out] assms(4) H by (simp add: Int_commute)
    ultimately show "cc' ≤ INT_MAX ∧ cc ≤ cc' ∧ IS_VALID(MsLbool_C) t' out ∧
        (∃c'. solver_rep t' p c' ∧ sr_core F0 A c' ∧ (cc < cc' ∨ (cc' = cc ∧ d < dl c')))"
      using H R by blast
  next
    fix e assume r: "r = Exn e"
    then have "e = Inr () ∨ (e = Inl 1 ∧ fin_ok F0 A p out t)" using assms(1) unfolding sr_res_def by simp
    then show "e = Inr () ∨ (e = Inl 1 ∧ fin_ok F0 A p out t')" using F by blast
  qed
qed

lemma sr_bpost_frame:
  assumes P: "sr_bpost F0 A p lvp out cc d u r t" and fr: "lframe X t t'" and d1: "X ∩ afp t p lvp = {}"
    and d2: "X ∩ ptr_span out = {}"
  shows "sr_bpost F0 A p lvp out cc d u r t'"
proof -
  have ao: "Analyze3.aok t p lvp" and ty: "∀x∈ptr_span out. heap_typing t x = heap_typing u x"
    and sr: "sr_res F0 A p out cc d r t" and tl: "lty lvp u t" using P by (simp_all add: sr_bpost_def)
  obtain c0 L0 where "irep t lvp L0" using ao by (auto simp: Analyze3.aok_def)
  have tl': "lty lvp t t'" by (rule lty_lframe[OF fr]) (use d1 in ‹auto simp: afp_def int.fp_def›)
  have ao': "Analyze3.aok t' p lvp" using Analyze3.aok_frame[OF ao fr d1] by simp
  have ty': "∀x∈ptr_span out. heap_typing t' x = heap_typing u x"
  proof
    fix x assume x: "x ∈ ptr_span out"
    then have "x ∉ X" using d2 by blast
    then show "heap_typing t' x = heap_typing u x" using lframe_typing_out[OF fr] ty x by simp
  qed
  have sr': "sr_res F0 A p out cc d r t'" by (rule sr_res_frame[OF sr fr _ d2]) (use d1 in ‹auto simp: afp_def›)
  show ?thesis using ao' ty' sr' lty_trans[OF tl tl'] by (simp add: sr_bpost_def)
qed

text ‹One iteration of the loop, including the conflict cell.›
lemma sr_body_spec:
  assumes CH: "conf_fail_hyp p" and rep: "solver_rep u p c" and cr: "sr_core F0 A c" and alb: "length A < 2^30"
    and ir: "irep u lvp L" and ls: "lsep u p lvp"
    and xo: "xsep u p lvp (ptr_span out)" and vo: "IS_VALID(MsLbool_C) u out"
    and cc0: "0 ≤ cc" and cc1: "cc ≤ INT_MAX"
  shows "heap_w32.guard_with_fresh_stack_ptr 1 (λta. UNIV) (sr_inner p lim out lvp cc) ∙ u
     ⦃λr t. astep u p lvp (ptr_span out) t ∧ sr_bpost F0 A p lvp out cc (dl c) u r t⦄"
proof -
  have ao: "Analyze3.aok u p lvp" using rep ir ls by (auto simp: Analyze3.aok_def)
  show ?thesis
    apply (rule w32.runs_to_guard_with_fresh_stack_ptr)
    subgoal premises PA for d cf vs
    proof -
      have al: "(cf, d) ∈ stack_allocs 1 𝒮 TYPE(32 word) (heap_typing u)" using PA by simp
      note sfa = stack_alloc_facts[OF al]
      let ?s1 = "heap_w32.stack_ptr_acquire 1 vs cf d u"
      note AQ = w32_stack_acquire[OF al, of vs]
      have sfs: "ptr_span cf ⊆ stack_free (heap_typing u)" using sfa(2) by blast
      have dco: "ptr_span cf ∩ ptr_span out = {}" using sfs xo by (auto simp: xsep_def)
      have dj0: "ptr_span cf ∩ afp u p lvp = {}"
        using solver_rep_stack_disj[OF rep] sfs ls by (auto simp: afp_def lsep_def)
      have dj1: "ptr_span cf ∩ sfp u p = {}" "ptr_span cf ∩ int.fp u lvp = {}" using dj0 by (auto simp: afp_def)
      note R1 = solver_rep_frame[OF rep AQ[THEN conjunct1] dj1(1)]
      note I1 = irep_frame[OF ir AQ[THEN conjunct1] dj1(2)]
      have rv1: "root_ptr_valid (heap_typing ?s1) cf" using sfa(3) AQ by simp
      have tls1: "lty lvp u ?s1" by (rule lty_lframe[OF AQ[THEN conjunct1]]) (use dj1(2) in ‹auto simp: int.fp_def›)
      have tyo: "∀x∈ptr_span out. heap_typing ?s1 x = heap_typing u x"
        using lframe_typing_out[OF AQ[THEN conjunct1]] dco by blast
      have vo1: "IS_VALID(MsLbool_C) ?s1 out"
        using lframe_valid[OF AQ[THEN conjunct1], of out] dco vo by (simp add: Int_commute)
      show ?thesis
        unfolding One_nat_def[symmetric]
        apply (rule runs_to_weaken[OF cell_wrapA[OF ao sfs sfa(3) _ AQ[THEN conjunct1] AQ[THEN conjunct2],
                 where Y="ptr_span out" and R="sr_bpost F0 A p lvp out cc (dl c) u" and F="λr. False"
                   and relf="heap_w32.stack_ptr_release 1 cf"]])
        subgoal by simp
        subgoal for u' using w32_stack_release_local[OF al, of u'] by simp
        subgoal premises B
        proof -
          have ls1: "lsep ?s1 p lvp" using B(1) by (auto simp: Analyze3.aok_def)
          have xs1: "xsep ?s1 p lvp (ptr_span cf)" by (rule B(3))
          have xo1: "xsep ?s1 p lvp (ptr_span out)"
            unfolding xsep_def
          proof
            fix x assume x: "x ∈ ptr_span out"
            have l: "x ∉ afp u p lvp" "fst (heap_typing u x)" "x ∉ stack_free (heap_typing u)"
              using xo x by (auto simp: xsep_def)
            have "x ∉ stack_free (heap_typing ?s1)"
              using l(3) stack_free_pt[of x "heap_typing ?s1" "heap_typing u"] tyo x by auto
            then show "x ∉ afp ?s1 p lvp ∧ fst (heap_typing ?s1 x) ∧ x ∉ stack_free (heap_typing ?s1)"
              using l tyo x B(2) by simp
          qed
          show ?thesis
            apply (rule runs_to_weaken[OF sr_inner_spec[OF CH R1[THEN conjunct1] cr alb I1[THEN conjunct1] ls1 xs1 rv1
                      xo1 vo1 dco cc0 cc1, of lim]])
            using tyo lty_trans[OF tls1] by (auto simp: sr_bpost_def)
        qed
        subgoal for r t by (rule sr_bpost_frame, assumption+) (rule dco)
        subgoal for r t by simp
        done
    qed
    done
qed


section ‹The loop›

definition sr_inv :: "formula ⇒ lit list ⇒ MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ MsLbool_C ptr ⇒ lifted_globals ⇒
    ((8 word + unit) option, int) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "sr_inv F0 A p lvp out s0 r t ⟷ astep s0 p lvp (ptr_span out) t ∧ Analyze3.aok t p lvp ∧ lty lvp s0 t ∧
     (∀x∈ptr_span out. heap_typing t x = heap_typing s0 x) ∧
     (∀cc. r = Result cc ⟶ 0 ≤ cc ∧ cc ≤ INT_MAX ∧ xsep t p lvp (ptr_span out) ∧ IS_VALID(MsLbool_C) t out ∧
                          (∃c. solver_rep t p c ∧ sr_core F0 A c)) ∧
     (∀e. r = Exn e ⟶ e = Inr () ∨ (e = Inl 1 ∧ fin_ok F0 A p out t))"

definition dlh :: "MsSolver_C ptr ⇒ lifted_globals ⇒ nat" where
  "dlh p t = unat (MsIntVec_C.size_C (heap_MsIntVec_C t (PTR(MsIntVec_C) &(p→[''trail_lim_C'']))))"

text ‹Termination: lexicographic in ‹INT_MAX - conflict_count› and
  ‹2^31 - dl› (a conflict increments the counter; a decision step keeps it
  and increases the decision level, which stays below ‹2^31› by ‹dlinv›).›
lemma sr_loop_spec:
  assumes CH: "conf_fail_hyp p" and rep: "solver_rep s0 p c0" and cr: "sr_core F0 A c0" and alb: "length A < 2^30"
    and ir: "irep s0 lvp L0" and ls: "lsep s0 p lvp"
    and xo: "xsep s0 p lvp (ptr_span out)" and vo: "IS_VALID(MsLbool_C) s0 out"
  shows "sr_loop p lim out lvp ∙ s0 ⦃λr t. astep s0 p lvp (ptr_span out) t ∧ Analyze3.aok t p lvp ∧ lty lvp s0 t ∧
     (∀x∈ptr_span out. heap_typing t x = heap_typing s0 x) ∧
     (∀e. r = Exn e ⟶ e = Inr () ∨ (e = Inl 1 ∧ fin_ok F0 A p out t))⦄"
proof -
  have ao: "Analyze3.aok s0 p lvp" using rep ir ls by (auto simp: Analyze3.aok_def)
  have BODY: "heap_w32.guard_with_fresh_stack_ptr 1 (λta. UNIV) (sr_inner p lim out lvp a) ∙ s
     ⦃λr t. sr_inv F0 A p lvp out s0 r t ∧ (∀b. r = Result b ⟶
        ((b, t), a, s) ∈ inv_image (less_than <*lex*> less_than) (λ(cc::int, t). (nat (INT_MAX - cc), 2^31 - dlh p t)))⦄"
    if I: "sr_inv F0 A p lvp out s0 (Result a) s" for a s
  proof -
    have a0: "astep s0 p lvp (ptr_span out) s" and aos: "Analyze3.aok s p lvp" and tl0: "lty lvp s0 s"
      and tys: "∀x∈ptr_span out. heap_typing s x = heap_typing s0 x"
      and cc0: "0 ≤ a" and cc1: "a ≤ INT_MAX" and xs: "xsep s p lvp (ptr_span out)" and vs: "IS_VALID(MsLbool_C) s out"
      using I by (simp_all add: sr_inv_def)
    obtain c where rs: "solver_rep s p c" and crs: "sr_core F0 A c" using I by (auto simp: sr_inv_def)
    obtain L where irs: "irep s lvp L" and lss: "lsep s p lvp" using aos by (auto simp: Analyze3.aok_def)
    have dls: "dlh p s = dl c" unfolding dlh_def by (rule solver_dl_cond(2)[OF rs])
    show ?thesis
    proof (rule runs_to_weaken[OF sr_body_spec[OF CH rs crs alb irs lss xs vs cc0 cc1, of lim]])
      fix r t
      assume P: "astep s p lvp (ptr_span out) t ∧ sr_bpost F0 A p lvp out a (dl c) s r t"
      have at: "astep s p lvp (ptr_span out) t" and aot: "Analyze3.aok t p lvp"
        and tyt: "∀x∈ptr_span out. heap_typing t x = heap_typing s x" and sr: "sr_res F0 A p out a (dl c) r t"
        and tlt: "lty lvp s t" using P by (simp_all add: sr_bpost_def)
      have A0: "astep s0 p lvp (ptr_span out) t" by (rule astep_trans_x[OF a0 at subset_refl xs])
      have T0: "∀x∈ptr_span out. heap_typing t x = heap_typing s0 x" using tyt tys by simp
      have xt: "xsep t p lvp (ptr_span out)" by (rule astep_xsep_ty[OF at xs tyt])
      have R1: "∀cc. r = Result cc ⟶ 0 ≤ cc ∧ cc ≤ INT_MAX ∧ xsep t p lvp (ptr_span out) ∧ IS_VALID(MsLbool_C) t out ∧
                          (∃c. solver_rep t p c ∧ sr_core F0 A c)"
      proof (intro allI impI)
        fix b assume rb: "r = Result b"
        then have H: "b ≤ INT_MAX ∧ a ≤ b ∧ IS_VALID(MsLbool_C) t out ∧
            (∃c'. solver_rep t p c' ∧ sr_core F0 A c' ∧ (a < b ∨ (b = a ∧ dl c < dl c')))"
          using sr by (simp add: sr_res_def)
        then show "0 ≤ b ∧ b ≤ INT_MAX ∧ xsep t p lvp (ptr_span out) ∧ IS_VALID(MsLbool_C) t out ∧
                   (∃c. solver_rep t p c ∧ sr_core F0 A c)" using cc0 xt by auto
      qed
      have R2: "∀e. r = Exn e ⟶ e = Inr () ∨ (e = Inl 1 ∧ fin_ok F0 A p out t)" using sr by (simp add: sr_res_def)
      have SI: "sr_inv F0 A p lvp out s0 r t" unfolding sr_inv_def using A0 aot T0 R1 R2 lty_trans[OF tl0 tlt] by blast
      have M: "∀b. r = Result b ⟶
          ((b, t), a, s) ∈ inv_image (less_than <*lex*> less_than) (λ(cc::int, t). (nat (INT_MAX - cc), 2^31 - dlh p t))"
      proof (intro allI impI)
        fix b assume rb: "r = Result b"
        then have H: "b ≤ INT_MAX ∧ a ≤ b ∧
            (∃c'. solver_rep t p c' ∧ sr_core F0 A c' ∧ (a < b ∨ (b = a ∧ dl c < dl c')))"
          using sr by (simp add: sr_res_def)
        then obtain c' where rt: "solver_rep t p c'" and crt: "sr_core F0 A c'" and lt: "a < b ∨ (b = a ∧ dl c < dl c')"
          by blast
        have dlt: "dlh p t = dl c'" unfolding dlh_def by (rule solver_dl_cond(2)[OF rt])
        have bd: "dl c' < 2^31" using sr_dl_bound(2)[of F0 A c'] crt alb by (simp add: sr_core_def)
        have "nat (INT_MAX - b) < nat (INT_MAX - a) ∨
              (nat (INT_MAX - b) = nat (INT_MAX - a) ∧ (2::nat)^31 - dlh p t < 2^31 - dlh p s)"
        proof (cases "a < b")
          case True then show ?thesis using H by simp
        next
          case False then have "b = a ∧ dl c < dl c'" using lt by simp
          then show ?thesis using bd dls dlt by (simp add: diff_less_mono2)
        qed
        then show "((b, t), a, s) ∈ inv_image (less_than <*lex*> less_than) (λ(cc::int, t). (nat (INT_MAX - cc), 2^31 - dlh p t))"
          by simp
      qed
      show "sr_inv F0 A p lvp out s0 r t ∧ (∀b. r = Result b ⟶
          ((b, t), a, s) ∈ inv_image (less_than <*lex*> less_than) (λ(cc::int, t). (nat (INT_MAX - cc), 2^31 - dlh p t)))"
        using SI M by blast
    qed
  qed
  show ?thesis
    unfolding sr_loop_def
    apply (rule runs_to_whileLoop_exn[where I="sr_inv F0 A p lvp out s0" and
         R="inv_image (less_than <*lex*> less_than) (λ(cc::int, t). (nat (INT_MAX - cc), 2^31 - dlh p t))"])
    subgoal by (intro wf_inv_image wf_lex_prod wf_less_than)
    subgoal using ao xo vo rep cr by (auto simp: sr_inv_def INT_MAX_def)
    subgoal by simp
    subgoal for a s by (simp add: sr_inv_def)
    subgoal for a s by (rule BODY)
    done
qed


section ‹‹ms_solver_search› (total correctness)›

text ‹‹rb_final› (Maintain3) with a caller region ‹Y›: the joint step of
  solver and the stack-local vector, followed by the release of the
  vector's cell, is a solver step of the caller.›
lemma sr_final:
  assumes sf0: "ptr_span vp ⊆ stack_free (heap_typing s)" and s0fr: "lframe (ptr_span vp) s s0"
      and sfp0: "sfp s0 p = sfp s p" and fp0: "int.fp s0 vp = ptr_span vp"
      and st: "astep s0 p vp Y u" and rep: "solver_rep u p cs'" and ls: "lsep u p vp"
      and rel: "lframe (ptr_span vp) u t"
  shows "solver_rep t p cs' ∧ sstep s p Y t"
proof -
  obtain B where b: "sfresh s0 (afp s0 p vp) B" "lframe (afp s0 p vp ∪ B ∪ Y) s0 u" "afp u p vp ⊆ afp s0 p vp ∪ B"
    using st by (auto simp: astep_def)
  have a0: "afp s0 p vp = sfp s p ∪ ptr_span vp" using sfp0 fp0 by (simp add: afp_def)
  have dj: "ptr_span vp ∩ sfp u p = {}" using ls by (auto simp: lsep_def int.fp_def)
  note R = solver_rep_frame[OF rep rel dj]
  have Lall: "lframe (ptr_span vp ∪ (afp s0 p vp ∪ B ∪ Y) ∪ ptr_span vp) s t"
    by (rule lframe_trans[OF lframe_trans[OF s0fr b(2)] rel])
  have sfA: "sfresh s (sfp s p ∪ ptr_span vp) (ptr_span vp)" by (auto simp: sfresh_def)
  have sfB: "sfresh s0 (sfp s p ∪ ptr_span vp) B" using b(1) a0 by simp
  have "sfresh s (sfp s p ∪ ptr_span vp) (ptr_span vp ∪ B)" by (rule sfresh_back[OF s0fr sfB sfA])
  then have sf: "sfresh s (sfp s p) (ptr_span vp ∪ B)" using sf0 by (auto simp: sfresh_def)
  have "sstep s p Y t"
  proof (rule sstepI[OF Lall _ sf])
    show "ptr_span vp ∪ (afp s0 p vp ∪ B ∪ Y) ∪ ptr_span vp ⊆ sfp s p ∪ (ptr_span vp ∪ B) ∪ Y" using a0 by blast
    show "sfp t p ⊆ sfp s p ∪ (ptr_span vp ∪ B)" using R b(3) a0 by (auto simp: afp_def)
  qed
  then show ?thesis using R by simp
qed

definition srch_post :: "formula ⇒ lit list ⇒ MsSolver_C ptr ⇒ MsLbool_C ptr ⇒ lifted_globals ⇒
    ('e::default, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "srch_post F0 A p out u r t ⟷ sstep u p (ptr_span out) t ∧ (∀x∈ptr_span out. heap_typing t x = heap_typing u x) ∧
     (∃c'. solver_rep t p c') ∧ ((r = Result 0 ∧ Dead t p) ∨ (r = Result 1 ∧ fin_ok F0 A p out t))"

lemma srch_post_fail:
  assumes R: "solver_rep t p c'" and dd: "Dead t p" and F: "lframe (ptr_span p) u t" and sf: "sfp t p = sfp u p"
    and lo: "sloc u p (ptr_span out)"
  shows "srch_post F0 A p out u (Result 0) t"
proof -
  have st: "sstep u p (ptr_span out) t"
    by (rule sstepI[OF F, where B="{}"]) (use span_sfp[of p u] sf in ‹auto simp: sfresh_def›)
  have dO: "ptr_span out ∩ ptr_span p = {}" using lo span_sfp[of p u] by (auto simp: sloc_def)
  have ty: "∀x∈ptr_span out. heap_typing t x = heap_typing u x" using lframe_typing_out[OF F] dO by blast
  show ?thesis using st ty R dd unfolding srch_post_def by blast
qed

lemma fin_ok_frame:
  assumes fo: "fin_ok F0 A p out w" and R: "⋀c'. solver_rep w p c' ⟹ solver_rep w' p c'"
    and O: "heap_MsLbool_C w' out = heap_MsLbool_C w out"
  shows "fin_ok F0 A p out w'"
proof -
  obtain c' where "solver_rep w p c'" and
    "(heap_MsLbool_C w out = MsLbool_C 2 ∧ srch_undef F0 A c') ∨ (heap_MsLbool_C w out = MsLbool_C 1 ∧ srch_false F0 A c') ∨
     (heap_MsLbool_C w out = MsLbool_C 0 ∧ srch_sat F0 A c')" using fo unfolding fin_ok_def by blast
  then show ?thesis unfolding fin_ok_def O using R by blast
qed

theorem ms_solver_search'_spec:
  assumes CH: "conf_fail_hyp p" and rep: "solver_rep u p c" and sl: "SL F0 A c" and di: "dlinv A c"
    and alb: "length A < 2^30" and lo: "sloc u p (ptr_span out)" and vo: "IS_VALID(MsLbool_C) u out"
  shows "ms_solver_search' p lim out ∙ u ⦃srch_post F0 A p out u⦄"
proof -
  have wf: "solver_wf c" and okc: "ok c" using SLD[OF sl] by simp_all
  have nf: "¬ failed c" by (rule wf_not_failed[OF wf])
  have fr: "(failed_C (heap_MsSolver_C u p) ≠ 0) = failed c" by (rule solver_failed_read[OF rep])
  have okr: "(MsSolver_C.ok_C (heap_MsSolver_C u p) = 0) = (¬ ok c)"
    using solver_rep_scalars_heap[OF rep, unfolded scalars_fields_def, THEN conjunct1] by (cases "ok c") simp_all
  have cnr: "sint (learntsize_adjust_cnt_C (heap_MsSolver_C u p)) = learntsize_adjust_cnt (ctr c)"
    by (rule rep_scal_get(1)[OF rep])
  have FAIL: "solver_fail' p ∙ u ⦃srch_post F0 A p out u⦄"
    by (rule runs_to_weaken[OF solver_fail'_spec[OF rep]]) (use srch_post_fail[OF _ _ _ _ lo] in blast)
  show ?thesis
    unfolding sr_fold
    apply runs_to_vcg
    subgoal by (rule solver_rep_valid[OF rep])
    subgoal using fr okr nf okc by simp
    subgoal using FAIL by simp
    subgoal premises PA for d lvp vs
    proof -
      have al: "(lvp, d) ∈ stack_allocs 1 𝒮 TYPE(MsIntVec_C) (heap_typing u)" using PA by simp
      have cpos: "0 < learntsize_adjust_cnt (ctr c)" using PA cnr by simp
      note f = hb_stack_alloc_facts[OF al]
      let ?s1 = "heap_MsIntVec_C.stack_ptr_acquire 1 vs lvp d u"
      note a = ivec_stack_acquire[OF al, of vs]
      have v1: "IS_VALID(MsIntVec_C) ?s1 lvp" using core.root_ptr_valid_ptr_valid[OF f(3)] a by simp
      have dj: "ptr_span lvp ∩ sfp u p = {}" using f(2) solver_rep_stack_disj[OF rep] by blast
      have dout: "ptr_span lvp ∩ ptr_span out = {}" using f(2) lo by (auto simp: sloc_def)
      have stk: "stk u lvp" using f(2,4) by (simp add: stk_def)
      show ?thesis
        unfolding One_nat_def[symmetric]
        apply (rule runs_to_weaken[OF ms_vec_init'_spec_ty[OF v1]])
        subgoal premises P for r t0
        proof (cases r)
          case (Exception e)
          then show ?thesis by (simp add: default_unit_def)
        next
          case (Result v)
          have ty0: "heap_typing t0 = heap_typing ?s1" and r0: "int.rep t0 lvp []" and b0: "int.blk t0 lvp = {}"
            and fr0: "lframe (ptr_span lvp) ?s1 t0" using P by simp_all
          have L0: "lframe (ptr_span lvp) u t0" using lframe_trans[OF a[THEN conjunct1] fr0] by simp
          note R0 = solver_rep_frame[OF rep L0 dj]
          have fp0: "int.fp t0 lvp = ptr_span lvp" using b0 by (simp add: int.fp_def)
          have rv0: "root_ptr_valid (heap_typing t0) lvp" using f(3) ty0 a by simp
          have ns0: "ptr_span lvp ∩ stack_free (heap_typing t0) = {}" by (rule root_valid_not_stack_free[OF rv0]) simp
          have ls0: "lsep t0 p lvp" using fp0 ns0 R0 dj by (simp add: lsep_def)
          have ir0: "irep t0 lvp []" using r0 by (simp add: irep_def irange_def)
          let ?t1 = "heap_MsSolver_C_map p (λ_. starts_C_update (λa. a + 1) (heap_MsSolver_C t0 p)) t0"
          let ?c1 = "c⦇ctr := (ctr c)⦇starts := starts (ctr c) + 1⦈⦈"
          note W = starts_write[OF R0[THEN conjunct1]]
          have r1: "solver_rep ?t1 p ?c1" and st1: "sstep t0 p {} ?t1" and ht1: "heap_typing ?t1 = heap_typing t0"
            using W by simp_all
          note SA = sstep_astep[OF R0[THEN conjunct1] ir0 ls0 st1]
          have ir1: "irep ?t1 lvp []" and ls1: "lsep ?t1 p lvp" and a01: "astep t0 p lvp {} ?t1" using SA by simp_all
          have sc: "srch_scal c ?c1" by (simp add: srch_scal_ctr)
          have sl1: "SL F0 A ?c1" using srch_scal_SL[OF sc _ sl] by simp
          have nh1: "coll_hook (hooks ?c1) = 0" using solver_wfD(12)[OF wf] by (simp add: W11_def)
          have cr1: "sr_core F0 A ?c1" using sl1 di nh1 cpos by (simp add: sr_core_def dlinv_def dl_def)
          have tyo0: "∀x∈ptr_span out. heap_typing t0 x = heap_typing u x"
            using lframe_typing_out[OF L0] dout by blast
          have xo0: "xsep t0 p lvp (ptr_span out)"
            unfolding xsep_def
          proof
            fix x assume x: "x ∈ ptr_span out"
            have l: "x ∉ sfp u p" "fst (heap_typing u x)" "x ∉ stack_free (heap_typing u)" using lo x by (auto simp: sloc_def)
            have "x ∉ stack_free (heap_typing t0)"
              using l(3) stack_free_pt[of x "heap_typing t0" "heap_typing u"] tyo0 x by auto
            then show "x ∉ afp t0 p lvp ∧ fst (heap_typing t0 x) ∧ x ∉ stack_free (heap_typing t0)"
              using l tyo0 x R0 fp0 dout by (auto simp: afp_def)
          qed
          have xo1: "xsep ?t1 p lvp (ptr_span out)" using astep_out[OF a01 xo0] by simp
          have vo0: "IS_VALID(MsLbool_C) t0 out" using lframe_valid[OF L0, of out] dout vo by (simp add: Int_commute)
          have vo1: "IS_VALID(MsLbool_C) ?t1 out" by (rule xsep_valid[OF a01 xo0 subset_refl vo0])
          have tyo1: "∀x∈ptr_span out. heap_typing ?t1 x = heap_typing u x" using tyo0 ht1 by simp
          have rv1: "root_ptr_valid (heap_typing ?t1) lvp" using rv0 ht1 by simp
          have CLOSE: "root_ptr_valid (heap_typing w) lvp ∧ srch_post F0 A p out u r (heap_MsIntVec_C.stack_ptr_release (Suc 0) lvp w)"
            if aw: "astep t0 p lvp (ptr_span out) w" and rw: "solver_rep w p cw" and lw: "lsep w p lvp"
              and tw: "∀x∈ptr_span out. heap_typing w x = heap_typing u x" and lt: "lty lvp ?t1 w"
              and Q: "(r = Result 0 ∧ Dead w p) ∨ (r = Result 1 ∧ fin_ok F0 A p out w)" for w cw r
          proof -
            have rvw: "root_ptr_valid (heap_typing w) lvp"
              by (rule hb_root_ptr_valid_cong[OF rv1]) (use lt in ‹simp add: lty_def›)
            have rel: "lframe (ptr_span lvp) w (heap_MsIntVec_C.stack_ptr_release 1 lvp w)"
              by (rule ivec_stack_release_local[OF stk rvw])
            note FN = sr_final[OF f(2) L0 R0[THEN conjunct2] fp0 aw rw lw rel]
            let ?w = "heap_MsIntVec_C.stack_ptr_release 1 lvp w"
            have tyw: "∀x∈ptr_span out. heap_typing ?w x = heap_typing u x"
            proof
              fix x assume x: "x ∈ ptr_span out"
              then have "x ∉ ptr_span lvp" using dout by blast
              then show "heap_typing ?w x = heap_typing u x" using lframe_typing_out[OF rel, of x] tw x by simp
            qed
            have dS: "ptr_span lvp ∩ sfp w p = {}" using lw by (auto simp: lsep_def int.fp_def)
            have RR: "solver_rep ?w p c'" if "solver_rep w p c'" for c' using solver_rep_frame[OF that rel dS] by simp
            have OV: "heap_MsLbool_C ?w out = heap_MsLbool_C w out" by (rule lframe_lbool[OF rel]) (use dout in blast)
            have Q': "(r = Result 0 ∧ Dead ?w p) ∨ (r = Result 1 ∧ fin_ok F0 A p out ?w)"
            proof (rule disjE[OF Q])
              assume q: "r = Result 0 ∧ Dead w p"
              then obtain cs where "solver_rep w p cs" "failed cs" by (auto simp: Dead_def)
              then show ?thesis using q RR DeadI by blast
            next
              assume q: "r = Result 1 ∧ fin_ok F0 A p out w"
              then show ?thesis using fin_ok_frame[of F0 A p out w ?w] RR OV by blast
            qed
            show ?thesis using rvw FN tyw Q' unfolding srch_post_def One_nat_def by blast
          qed
          show ?thesis
            unfolding Result apply simp
            apply runs_to_vcg
            apply (rule runs_to_weaken[OF sr_loop_spec[OF CH r1 cr1 alb ir1 ls1 xo1 vo1, of lim]])
            subgoal premises P for r tf
            proof -
              have af: "astep ?t1 p lvp (ptr_span out) tf" and aof: "Analyze3.aok tf p lvp" and ltf: "lty lvp ?t1 tf"
                and tyf: "∀x∈ptr_span out. heap_typing tf x = heap_typing ?t1 x"
                and R2: "∀e. r = Exn e ⟶ e = Inr () ∨ (e = Inl 1 ∧ fin_ok F0 A p out tf)" using P by simp_all
              have A0f: "astep t0 p lvp (ptr_span out) tf" by (rule astep_trans[OF a01 af])
              have tyfu: "∀x∈ptr_span out. heap_typing tf x = heap_typing u x" using tyf tyo1 by simp
              obtain cf Lf where rf: "solver_rep tf p cf" and lsf: "lsep tf p lvp" using aof by (auto simp: Analyze3.aok_def)
              have xof: "xsep tf p lvp (ptr_span out)" by (rule astep_xsep_ty[OF af xo1 tyf])
              have EXIT: "(do { ret ← liftE (ms_vec_clear' lvp 1); liftE (solver_fail' p) >>= throw }) ∙ tf
                 ⦃λr t. (∀v. r = Result v ⟶ root_ptr_valid (heap_typing t) lvp ∧
                            srch_post F0 A p out u (Result v) (heap_MsIntVec_C.stack_ptr_release (Suc 0) lvp t)) ∧
                        (∀v. r = Exn v ⟶ root_ptr_valid (heap_typing t) lvp ∧
                            srch_post F0 A p out u (Result v) (heap_MsIntVec_C.stack_ptr_release (Suc 0) lvp t))⦄"
                apply (rule runs_to_weaken[OF search_fail_exit[OF aof]])
                subgoal premises Q for r' tg
                proof -
                  have r': "r' = Exn 0" and dg: "Dead tg p" and atg: "astep tf p lvp {} tg"
                    and aog: "Analyze3.aok tg p lvp" and tyl: "∀x∈ptr_span lvp. heap_typing tg x = heap_typing tf x"
                    using Q by simp_all
                  obtain cg where rg: "solver_rep tg p cg" using dg by (auto simp: Dead_def)
                  have lsg: "lsep tg p lvp" using aog by (simp add: Analyze3.aok_def)
                  have A0g: "astep t0 p lvp (ptr_span out) tg" by (rule astep_trans_x[OF A0f atg _ xof]) simp
                  have tyg: "∀x∈ptr_span out. heap_typing tg x = heap_typing u x" using astep_out[OF atg xof] tyfu by simp
                  have ltg: "lty lvp ?t1 tg" using lty_trans[OF ltf] tyl by (simp add: lty_def)
                  note C = CLOSE[OF A0g rg lsg tyg ltg, of "Result 0"]
                  show ?thesis using C dg r' by simp
                qed
                done
              have FIN: "root_ptr_valid (heap_typing tf) lvp ∧
                  srch_post F0 A p out u (Result 1) (heap_MsIntVec_C.stack_ptr_release (Suc 0) lvp tf)"
                if "fin_ok F0 A p out tf" using CLOSE[OF A0f rf lsf tyfu ltf, of "Result 1"] that by simp
              show ?thesis
                apply (intro conjI allI impI)
                subgoal using EXIT by simp
                subgoal using EXIT by simp
                subgoal by simp
                subgoal by simp
                subgoal for e ea v using R2 FIN by (cases e) auto
                subgoal for e ea v using R2 FIN by (cases e) auto
                done
            qed
            done
        qed
        done
    qed
    done
qed


section ‹The search contract of Solve discharged›

text ‹Solve's ‹search_hyp› holds under the failure frame of
  ‹search_conflict› (‹conf_fail_hyp›, discharged above by
  ‹conf_fail_hyp_holds›) and the bound ‹|A| < 2^30› on the assumptions,
  which ‹search_hyp› itself assumes (finding S3: with ‹nv < 2^30 - 1› it
  keeps the decision level below ‹INT_MAX - 1›, as ‹new_decision_level›
  needs).  The limit range ‹0 ≤ lim ≤ INT_MAX› is not used: the loop
  terminates for every limit.›
theorem search_hyp_holds:
  assumes CH: "conf_fail_hyp p" and alb: "length A < 2^30"
  shows "search_hyp F0 A p"
  unfolding search_hyp_def
proof (intro allI impI)
  fix u c lim st
  assume rep: "solver_rep u p c" and su: "srch_undef F0 A c" and lo: "sloc u p (ptr_span st)"
    and vo: "IS_VALID(MsLbool_C) u st"
  have sl: "SL F0 A c" and t0: "tlim c = []" using su by (simp_all add: srch_undef_def)
  have di: "dlinv A c" by (rule dlinv_nil[OF t0])
  have E: "fin_ok F0 A p st t ⟹ ∃c'. solver_rep t p c' ∧ sres_ok F0 A (heap_MsLbool_C t st) c'" for t
    unfolding fin_ok_def sres_ok_def by blast
  show "ms_solver_search' p lim st ∙ u ⦃λr t. sstep u p (ptr_span st) t ∧
          (∀x∈ptr_span st. heap_typing t x = heap_typing u x) ∧ (∃c'. solver_rep t p c') ∧
          ((r = Result 0 ∧ Dead t p) ∨
           (r = Result 1 ∧ (∃c'. solver_rep t p c' ∧ sres_ok F0 A (heap_MsLbool_C t st) c')))⦄"
    by (rule runs_to_weaken[OF ms_solver_search'_spec[OF CH rep sl di alb lo vo]]) (use E in ‹auto simp: srch_post_def›)
qed

theorem search_hyp_full: "length A < 2^30 ⟹ search_hyp F0 A p"
  by (rule search_hyp_holds[OF conf_fail_hyp_holds])

text ‹The solve entry points without the search contract.›
theorem ms_solver_solve'_spec_full:
  assumes rep: "solver_rep s p cs" and api: "API F0 cs" and al: "length (asm cs) < 2^30"
    and xo: "xloc s p (ptr_span out)" and rvo: "root_ptr_valid (heap_typing s) out"
  shows "ms_solver_solve' p out ∙ s ⦃λr t. sstep s p (ptr_span out) t ∧ solveR F0 (asm cs) p out r t⦄"
  by (rule ms_solver_solve'_spec[OF rep api al search_hyp_full[OF al] xo rvo])

theorem ms_solver_solve_limited'_spec_full:
  assumes rep: "solver_rep s p cs" and api: "API F0 cs" and al: "length A < 2^30"
    and av: "int.rep s av (map word_of_int A)" "irange A"
    and dis: "int.fp s av ∩ int.fp s (ivp p IAssumptions) = {}"
    and xo: "xloc s p (ptr_span out)" and rvo: "root_ptr_valid (heap_typing s) out"
  shows "ms_solver_solve_limited' p av out ∙ s ⦃λr t. sstep s p (ptr_span out) t ∧ solveR F0 A p out r t⦄"
  by (rule ms_solver_solve_limited'_spec[OF rep api al av dis search_hyp_full[OF al] xo rvo])

end
