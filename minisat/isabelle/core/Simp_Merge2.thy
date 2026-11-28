(* SIMP_PLAN WP5 helper, Simp_Merge2: ms_simp_merge'_spec (Simp_Merge) with
   the typing of the out cell kept in every outcome (ms_simp_merge'_spec_ty).
   The xstep of Simp_Merge's spec names ptr_span out (the cell is written),
   so its frame alone does not give the typing; the release of the caller's
   stack cell (ms_simp_eliminate_var', cell merged) needs root_ptr_valid of
   it afterwards.  The state predicate mst is extended by the typing; the
   loop lemmas merge_loop1/2 are generic in it, so only the main proof is
   copied. *)
theory Simp_Merge2
  imports Simp_Merge
begin

lemma mst_ty_step:
  assumes m: "mst q s ss ps qs cp cq out acc u"
    and fr: "lframe (int.fp u (ivp (bp q) IAddTmp) ∪ B) u t" and fresh: "fresh_in u (int.fp u (ivp (bp q) IAddTmp)) B"
  shows "∀y∈ptr_span out. heap_typing t y = heap_typing u y"
proof -
  have ov: "IS_VALID(8 word) u out" and od: "ptr_span out ∩ sr.ssfp u q = {}" using m by (simp_all add: mst_def)
  have fpv: "int.fp u (ivp (bp q) IAddTmp) ⊆ sr.ssfp u q" using cfp_sfp[of u "bp q" "CI IAddTmp"] sr.sfp_ssfp[of u q] by simp
  have oty: "∀y∈ptr_span out. fst (heap_typing u y)" using ptr_valid_typed[OF ov] by blast
  have dob: "ptr_span out ∩ (int.fp u (ivp (bp q) IAddTmp) ∪ B) = {}"
    using oty od fpv fresh by (auto simp: fresh_in_def)
  show ?thesis using lframe_typing_out[OF fr] dob by blast
qed

lemma mst_push_ty:
  assumes m: "mst q s ss ps qs cp cq out acc u" and x: "0 ≤ x" "x ≤ 2147483647"
  shows "ms_vec_push' (ivp (bp q) IAddTmp) x ∙ u ⦃λr t.
     (r = Result 1 ∧ mst q s ss ps qs cp cq out (acc @ [x]) t ∧ (∀y∈ptr_span out. heap_typing t y = heap_typing u y)) ∨
     (r = Result 0 ∧ t = u)⦄"
proof -
  let ?v = "ivp (bp q) IAddTmp"
  have r: "sr.simp_rep u q (ss⦇sb := iupd IAddTmp (λ_. acc) (sb ss)⦈)" using m by (simp add: mst_def)
  note rb = sr.simp_rep_base[OF r]
  have rep: "int.rep u ?v (map word_of_int acc)" and ir: "irange acc"
    using solver_rep_ivec_rep[OF rb, of IAddTmp] by simp_all
  have x': "- (2^31) ≤ x" "x < 2^31" using x by simp_all
  show ?thesis
    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF
              ms_vec_push'_ssded[OF rep sr.simp_rep_valid[OF r] sr.simp_rep_base_ivec_dj[OF r]]
              ms_vec_push'_spec_sd[OF rep solver_rep_valid[OF rb] solver_rep_ivec_dj[OF rb]]]])
    subgoal for res t
      using mst_step[OF m, where B = "int.blk t ?v" and t = t and xs = "acc @ [x]"] irange_append1[OF ir x']
        mst_ty_step[OF m, where B = "int.blk t ?v" and t = t]
      by (auto simp: irep_def ucast_s32_wi)
    done
qed

lemma mst_fail_ty:
  assumes m: "mst q s ss ps qs cp cq out acc u"
  shows "solver_fail' (bp q) ∙ u ⦃λr t. r = Result 0 ∧
     sr.simp_rep t q (sfail (ss⦇sb := iupd IAddTmp (λ_. acc) (sb ss)⦈)) ∧ sr.SDead t q ∧ xstep q (ptr_span out) s t ∧
     (∀y∈ptr_span out. heap_typing t y = heap_typing u y)⦄"
proof -
  have r: "sr.simp_rep u q (ss⦇sb := iupd IAddTmp (λ_. acc) (sb ss)⦈)" and x: "xstep q (ptr_span out) s u"
    and od: "ptr_span out ∩ sr.ssfp u q = {}"
    using m by (simp_all add: mst_def)
  have bs: "ptr_span (bp q) ⊆ sr.ssfp u q" using bp_span_sub[of q] sr.span_ssfp[of q u] by blast
  show ?thesis
    apply (rule runs_to_weaken[OF solver_fail'_simp[OF r]])
    subgoal for rr t
      using xstep_lframe[OF x, of "ptr_span (bp q)" t] bp_span_sub[of q] sr.span_ssfp[of q u]
        lframe_typing_out[of "ptr_span (bp q)" u t] od bs by auto
    done
qed

lemma ms_simp_merge'_spec_ty:
  assumes r: "sr.simp_rep s q ss" and vb: "v < 2^31"
    and gl: "ms_arena_get_const' (sar (bp q)) l s = Some ps"
    and gr: "ms_arena_get_const' (sar (bp q)) l' s = Some qs"
    and mp: "mclause s q ps cp" and mq: "mclause s q qs cq"
    and oo: "IS_VALID(8 word) s out" and doo: "ptr_span out ∩ sr.ssfp s q = {}"
    and ons: "ptr_span out ∩ stack_free (heap_typing s) = {}"
  defines "ss1 ≡ ss⦇s_merges := s_merges ss + 1⦈"
  shows "ms_simp_merge' q l l' v (ivp (bp q) IAddTmp) out ∙ s ⦃λres t.
     (res = Result 1 ∧ mpre ss v ps qs cp cq ∧ xstep q (ptr_span out) s t ∧
        (case merge (nat v) (c_lits cp) (c_lits cq) of
           None ⇒ heap_w8 t out = 0 ∧ (∃acc. sr.simp_rep t q (ss1⦇sb := iupd IAddTmp (λ_. acc) (sb ss1)⦈))
         | Some rs ⇒ heap_w8 t out = 1 ∧ sr.simp_rep t q (ss1⦇sb := iupd IAddTmp (λ_. rs) (sb ss1)⦈)) ∧
        (∀y∈ptr_span out. heap_typing t y = heap_typing s y)) ∨
     (res = Result 0 ∧ (∃m acc. sr.simp_rep t q (sfail (ss⦇s_merges := m, sb := iupd IAddTmp (λ_. acc) (sb ss)⦈))) ∧
        sr.SDead t q ∧ xstep q (ptr_span out) s t ∧ (∀y∈ptr_span out. heap_typing t y = heap_typing s y))⦄"
proof -
  let ?C = "c_lits cp" and ?D = "c_lits cq"
  define T1 where "T1 = heap_MsSimpSolver_C_map q (λ_. merges_C_update (λa. a + 1) (heap_MsSimpSolver_C s q)) s"
  define FP where "FP t ⟷ (∃m acc. sr.simp_rep t q (sfail (ss⦇s_merges := m, sb := iupd IAddTmp (λ_. acc) (sb ss)⦈))) ∧
      sr.SDead t q ∧ xstep q (ptr_span out) s t ∧ (∀y∈ptr_span out. heap_typing t y = heap_typing s y)" for t
  define MP where "MP ⟷ mpre ss v ps qs cp cq"
  define RS where "RS = (λacc u. mst q s ss1 ps qs cp cq out acc u ∧ (∀y∈ptr_span out. heap_typing u y = heap_typing s y))"
  have g1: "gets_the (ms_arena_get_const' (PTR(MsArena_C) &(q→[''base_C'', ''arena_C''])) l) ∙ s ⦃Q⦄"
    if "Q (Result ps) s" for Q
    unfolding base_arena_ptr using gl that by (simp add: runs_to_gets_the_iff)
  have g2: "gets_the (ms_arena_get_const' (PTR(MsArena_C) &(q→[''base_C'', ''arena_C''])) l') ∙ s ⦃Q⦄"
    if "Q (Result qs) s" for Q
    unfolding base_arena_ptr using gr that by (simp add: runs_to_gets_the_iff)
  have cpr: "ps ≠ NULL ⟹ clause_rep s ps cp" and cqr: "qs ≠ NULL ⟹ clause_rep s qs cq"
    using mp mq by (simp_all add: mclause_def)
  have M1: "ps ≠ NULL" "qs ≠ NULL" "s_merges ss < 2147483647" "svar_ok ss v" "?C ≠ []" "?D ≠ []"
    if "MP" using that by (simp_all add: MP_def mpre_def)
  have oty: "∀y∈ptr_span out. fst (heap_typing s y)" using ptr_valid_typed[OF oo] by blast
  have sty: "∀y∈ptr_span out. heap_typing t y = heap_typing s y" if st: "simp_step q s t" for t
  proof -
    obtain B where b: "sfresh s (sr.ssfp s q) B" "lframe (sr.ssfp s q ∪ B) s t"
      using st unfolding simp_step_def by blast
    have "ptr_span out ∩ (sr.ssfp s q ∪ B) = {}" using b(1) oty doo ons by (auto simp: sfresh_def)
    then show ?thesis using lframe_typing_out[OF b(2)] by blast
  qed
  have nokP: "FP t" if sf: "sfailed q ss s t" for t
  proof -
    have ty: "∀y∈ptr_span out. heap_typing t y = heap_typing s y" by (rule sty) (use sf in ‹auto simp: sfailed_def›)
    show ?thesis using sf ty unfolding FP_def sfailed_def
      by (auto intro: xstep_simp intro!: exI[of _ "s_merges ss"] exI[of _ "iget IAddTmp (sb ss)"])
  qed
  show ?thesis
  proof (cases MP)
    case False
    show ?thesis
      unfolding ms_simp_merge'_def
      supply g1[runs_to_vcg] g2[runs_to_vcg] simp_merge_premises'_vcg[OF r vb cpr cqr, runs_to_vcg]
      apply runs_to_vcg
      apply (simp_all only: flip: MP_def)
      using False nokP sr.simp_rep_valid[OF r] by (simp_all add: MP_def FP_def)
  next
    case True
    note cp' = cpr[OF M1(1)[OF True]] and cq' = cqr[OF M1(2)[OF True]]
    note ms = merges_state[OF r M1(3)[OF True], folded T1_def]
    have T1T: "heap_w32 T1 = heap_w32 s" "heap_w8 T1 = heap_w8 s" "heap_MsClause_C T1 = heap_MsClause_C s"
      "heap_typing T1 = heap_typing s" using ms(2-5) by simp_all
    have selc: "(MsIntVec_C.size_C (literals_C (heap_MsClause_C s ps)) <
                  MsIntVec_C.size_C (literals_C (heap_MsClause_C s qs))) ⟷ length ?C < length ?D"
      using clause_cells(1)[OF cp'] clause_cells(1)[OF cq'] by (simp add: word_less_nat_alt)
    note I1 = mst_init[OF r M1(3)[OF True] mp mq M1(1,2)[OF True] oo doo, folded T1_def ss1_def]
    note I2 = mst_clear[OF I1]
    have lok: "∀x∈set ?C. 0 ≤ x ∧ x ≤ 2147483647" "∀x∈set ?D. 0 ≤ x ∧ x ≤ 2147483647"
      using mp mq M1(1,2)[OF True] clause_cells(4)[OF cp'] clause_cells(4)[OF cq']
      by (auto simp: mclause_def in_set_conv_nth)
    have v0: "0 ≤ v" using M1(4)[OF True] by (simp add: svar_ok_def)
    have rv: "IS_VALID(MsIntVec_C) T1 (ivp (bp q) IAddTmp)"
      by (rule int.rep_valid[OF solver_rep_ivec_rep[OF sr.simp_rep_base[OF conjunct1[OF ms(1)]], of IAddTmp, THEN conjunct1]])
    have mfC: "length ?C < length ?D ⟹ merge (nat v) ?C ?D =
        (case mfold (nat v) ?D [] ?C of None ⇒ None | Some r ⇒ Some (r @ filter (λl. lit_var l ≠ nat v) ?D))"
      and mfD: "¬ length ?C < length ?D ⟹ merge (nat v) ?C ?D =
        (case mfold (nat v) ?C [] ?D of None ⇒ None | Some r ⇒ Some (r @ filter (λl. lit_var l ≠ nat v) ?C))"
      unfolding merge_def mlarge_def msmall_def by simp_all
    have rdp: "⋀acc u j. RS acc u ⟹ unat j < length ?C ⟹
        IS_VALID(32 word) u (lcell u ps j) ∧ sint (heap_w32 u (lcell u ps j)) = ?C ! unat j"
      unfolding RS_def using clause_rd mst_facts(1) by blast
    have rdq: "⋀acc u j. RS acc u ⟹ unat j < length ?D ⟹
        IS_VALID(32 word) u (lcell u qs j) ∧ sint (heap_w32 u (lcell u qs j)) = ?D ! unat j"
      unfolding RS_def using clause_rd mst_facts(2) by blast
    have nsp: "⋀acc u. RS acc u ⟹ unat (lsize u ps) = length ?C" unfolding RS_def using mst_facts(4) by blast
    have nsq: "⋀acc u. RS acc u ⟹ unat (lsize u qs) = length ?D" unfolding RS_def using mst_facts(5) by blast
    have vp: "⋀acc u. RS acc u ⟹ IS_VALID(MsClause_C) u ps" unfolding RS_def using mst_facts(6) by blast
    have vq: "⋀acc u. RS acc u ⟹ IS_VALID(MsClause_C) u qs" unfolding RS_def using mst_facts(7) by blast
    have w8: "⋀acc u. RS acc u ⟹ IS_VALID(8 word) u out" unfolding RS_def using mst_facts(3) by blast
    have psh: "⋀acc u x. RS acc u ⟹ 0 ≤ x ⟹ x ≤ 2147483647 ⟹ ms_vec_push' (ivp (bp q) IAddTmp) x ∙ u
        ⦃λr t. (r = Result 1 ∧ RS (acc @ [x]) t) ∨ (r = Result 0 ∧ t = u)⦄"
    proof -
      fix acc u and x :: int assume R: "RS acc u" and x: "0 ≤ x" "x ≤ 2147483647"
      show "ms_vec_push' (ivp (bp q) IAddTmp) x ∙ u ⦃λr t. (r = Result 1 ∧ RS (acc @ [x]) t) ∨ (r = Result 0 ∧ t = u)⦄"
        by (rule runs_to_weaken[OF mst_push_ty[OF conjunct1[OF R[unfolded RS_def]] x]]) (use R in ‹auto simp: RS_def›)
    qed
    have fl: "⋀acc u. RS acc u ⟹ solver_fail' (bp q) ∙ u ⦃λr t. r = Result 0 ∧ FP t⦄"
    proof -
      fix acc u assume "RS acc u"
      then show "solver_fail' (bp q) ∙ u ⦃λr t. r = Result 0 ∧ FP t⦄"
        unfolding RS_def
        by - (rule runs_to_weaken[OF mst_fail_ty], erule conjunct1,
              auto simp: FP_def ss1_def intro!: exI[of _ "s_merges ss + 1"] exI[of _ acc])
    qed
    have RSo: "sr.simp_rep (heap_w8_update (λh. h(out := b)) u) q (ss1⦇sb := iupd IAddTmp (λ_. acc) (sb ss1)⦈) ∧
        xstep q (ptr_span out) s (heap_w8_update (λh. h(out := b)) u) ∧
        (∀y∈ptr_span out. heap_typing (heap_w8_update (λh. h(out := b)) u) y = heap_typing s y)" if "RS acc u" for acc u b
      using that mst_out[of q s ss1 ps qs cp cq out acc u b] unfolding RS_def by simp
    note L1 = merge_loop1[where RS = RS and FP = FP]
    note L2 = merge_loop2[where RS = RS and FP = FP]
    show ?thesis
      unfolding ms_simp_merge'_def merge_scan_def[symmetric]
      supply g1[runs_to_vcg] g2[runs_to_vcg] simp_merge_premises'_vcg[OF r vb cpr cqr, runs_to_vcg]
      apply runs_to_vcg
      apply (simp_all only: flip: T1_def MP_def)
      apply (simp_all only: True simp_thms T1T selc)
      apply (all ‹(solves ‹use clause_rep_valid[OF cp'] clause_rep_valid[OF cq'] sr.simp_rep_valid[OF r] rv T1T(4) in simp›)?›)
      apply (rule runs_to_weaken[OF L1[where S = ?C and L = ?D]])
      apply (all ‹(solves ‹rule rdp rdq nsp nsq vp vq w8 psh fl lok v0; assumption›)?›)
      subgoal using I2 T1T(4) unfolding RS_def by simp
      subgoal premises p for r t
        apply (intro conjI allI impI)
        subgoal for va
          apply (frule p(4)[THEN conjunct1, rule_format])
          apply (elim exE conjE)
          apply runs_to_vcg
          subgoal by (rule vq)
          apply (rule runs_to_weaken[OF L2[where L = ?D]])
          apply (all ‹(solves ‹rule rdp rdq nsp nsq vp vq w8 psh fl lok v0; assumption›)?›)
          apply assumption
          subgoal premises p2 for acc r2 t2
          proof -
            have pst: "(∀i. r2 = Result i ⟶ RS (acc @ filter (λl. lit_var l ≠ nat v) ?D) t2) ∧
                (∀e. r2 = Exn e ⟶ e = 0 ∧ FP t2)" using p2 by blast
            have ms: "mfold (nat v) ?D [] ?C = Some acc" using p2 by blast
            show ?thesis
              apply (intro conjI allI impI)
              subgoal premises pv for va
              proof -
                have R2: "RS (acc @ filter (λl. lit_var l ≠ nat v) ?D) t2" using pst pv by blast
                show ?thesis
                  apply runs_to_vcg
                  using w8[OF R2] RSo[OF R2, of 1] mfC[OF p(2)] ms by auto
              qed
              subgoal by simp
              subgoal for e va using pst by (auto simp: FP_def)
              done
          qed
          done
        subgoal by simp
        subgoal for e va
          apply (frule p(4)[THEN conjunct2, rule_format])
          apply (elim disjE exE conjE)
          subgoal for acc u using RSo[of acc u 0] mfC[OF p(2)] by auto
          subgoal by (auto simp: FP_def)
          done
        done
      apply (rule runs_to_weaken[OF L1[where S = ?D and L = ?C]])
      apply (all ‹(solves ‹rule rdp rdq nsp nsq vp vq w8 psh fl lok v0; assumption›)?›)
      subgoal using I2 T1T(4) unfolding RS_def by simp
      subgoal premises p for r t
        apply (intro conjI allI impI)
        subgoal for va
          apply (frule p(4)[THEN conjunct1, rule_format])
          apply (elim exE conjE)
          apply runs_to_vcg
          subgoal by (rule vp)
          apply (rule runs_to_weaken[OF L2[where L = ?C]])
          apply (all ‹(solves ‹rule rdp rdq nsp nsq vp vq w8 psh fl lok v0; assumption›)?›)
          apply assumption
          subgoal premises p2 for acc r2 t2
          proof -
            have pst: "(∀i. r2 = Result i ⟶ RS (acc @ filter (λl. lit_var l ≠ nat v) ?C) t2) ∧
                (∀e. r2 = Exn e ⟶ e = 0 ∧ FP t2)" using p2 by blast
            have ms: "mfold (nat v) ?C [] ?D = Some acc" using p2 by blast
            show ?thesis
              apply (intro conjI allI impI)
              subgoal premises pv for va
              proof -
                have R2: "RS (acc @ filter (λl. lit_var l ≠ nat v) ?C) t2" using pst pv by blast
                show ?thesis
                  apply runs_to_vcg
                  using w8[OF R2] RSo[OF R2, of 1] mfD[OF p(2)] ms by auto
              qed
              subgoal by simp
              subgoal for e va using pst by (auto simp: FP_def)
              done
          qed
          done
        subgoal by simp
        subgoal for e va
          apply (frule p(4)[THEN conjunct2, rule_format])
          apply (elim disjE exE conjE)
          subgoal for acc u using RSo[of acc u 0] mfD[OF p(2)] by auto
          subgoal by (auto simp: FP_def)
          done
        done
      done
  qed
qed

end
