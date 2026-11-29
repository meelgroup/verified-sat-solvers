(* C-level specifications of the learning branch of search_conflict and of the
   search loop ms_solver_search (core.c), connected to Search_Steps (SL).
   Floating-point values come from the opaque float unit; the progress report
   is an external call whose spec only frames memory. *)
theory Search2
  imports Search Input Maintain4
begin

text ‹Names from Maintain3/Heap_Build that clash with those used here.›
hide_const (open) Maintain3.ldata

section ‹‹ms_solver_analyze› keeps the typing of the backjump cell›

text ‹The specification of Analyze3 states the effect on ‹*backjump› only
  through ‹astep … (ptr_span bj)›, which allows a retyping of the cell.  The
  caller ‹search_conflict› keeps the level in a stack cell (‹MsIntSlot›)
  that must still be typed when it is released.  The proofs of the tail of
  ‹ms_solver_analyze› are repeated here with this fact added (the only write
  to the cell, ‹an_bjset›, keeps the whole typing).›

definition tail_postT where
  "tail_postT cs p lvp bj s0 r t ⟷ tail_post cs p lvp bj s0 r t ∧ (∀x∈ptr_span bj. heap_typing t x = heap_typing s0 x)"

lemma an_tail2_specT:
  assumes ar: "arep cs p lvp u sn tc ln" and mi: "min_inv cs Lc0 sn tc (length Lc0) (unat kw) ln"
    and nn: "∀l∈set tc. 0 ≤ l" and st: "astep s0 p lvp {} u" and xs: "xsep s0 p lvp (ptr_span bj)"
    and bv: "IS_VALID(32 word) s0 (PTR_COERCE(32 signed word → 32 word) bj)"
  shows "an_tail2 p lvp bj kw ∙ u ⦃tail_postT cs p lvp bj s0⦄"
proof -
  note M = min_invD[OF mi]
  note X = min_exit[OF mi]
  have wf7: "wf_except_W7 cs" by (rule lc_okD(1)[OF M(1)])
  note RD = arep_reads[OF ar wf7]
  have kle: "unat kw ≤ length ln" using M(4,5,6) by simp
  note A1 = arep_ctr_write[OF ar ctr_write_cases(1)[of "λa. a + MsIntVec_C.size_C (heap_MsIntVec_C u lvp)"] ctr_write_cases(2)]
  note A2 = arep_size_write[OF A1[THEN conjunct1] kle]
  note A3 = arep_ctr_write[OF A2[THEN conjunct1] ctr_write_cases(3)[of "λa. a + kw"] ctr_write_cases(4)]
  have st3: "astep s0 p lvp {} (heap_MsSolver_C_map p
        (λ_. tot_literals_C_update (λa. a + kw)
              (heap_MsSolver_C
                (heap_MsIntVec_C_update (λh. h(lvp := MsIntVec_C.size_C_update (λ_. kw) (h lvp)))
                  (heap_MsSolver_C_map p (λ_. max_literals_C_update (λa. a + MsIntVec_C.size_C (heap_MsIntVec_C u lvp)) (heap_MsSolver_C u p)) u))
                p))
        (heap_MsIntVec_C_update (λh. h(lvp := MsIntVec_C.size_C_update (λ_. kw) (h lvp)))
          (heap_MsSolver_C_map p (λ_. max_literals_C_update (λa. a + MsIntVec_C.size_C (heap_MsIntVec_C u lvp)) (heap_MsSolver_C u p)) u)))"
    using astep_trans[OF st astep_trans[OF A1[THEN conjunct2] astep_trans[OF A2[THEN conjunct2, THEN conjunct1] A3[THEN conjunct2]]]] .
  note xs3 = xsep_step[OF st3 xs, THEN conjunct1]
  note bv3 = xsep_valid[OF st3 xs _ bv]
  note ty3 = xsep_step_ty[OF st3 xs]
  have vl: "∀l∈set tc. 0 ≤ l ∧ lit_var l < nv cs" using nn X(6) by blast
  note CLR = analyze_clear(1)[OF mi]
  show ?thesis
    unfolding an_tail2_def
    apply runs_to_vcg
    subgoal by (rule RD(1))
    subgoal by (rule RD(14))
    subgoal by (rule RD(14))
    subgoal by (rule RD(1))
    apply (rule runs_to_weaken[OF an_bjset_spec[OF X(1) A3[THEN conjunct1] xs3 bv3]])
    subgoal by assumption
    subgoal by assumption
    subgoal by simp
    subgoal premises Q for r t4
    proof -
      obtain K bjl where lo: "learn_ok cs K bjl" and ar4: "arep cs p lvp t4 sn tc K"
        and bjv: "sint (heap_w32 t4 (PTR_COERCE(32 signed word → 32 word) bj)) = int bjl" using Q by blast
      have r: "r = Result ()" using Q by blast
      have "∃t3. astep s0 p lvp {} t3 ∧ xsep t3 p lvp (ptr_span bj) ∧ astep t3 p lvp (ptr_span bj) t4 ∧
                 heap_typing t4 = heap_typing t3 ∧ (∀x∈ptr_span bj. heap_typing t3 x = heap_typing s0 x)"
        using st3 xs3 ty3 Q by blast
      then obtain t3 where st3': "astep s0 p lvp {} t3" and xs3': "xsep t3 p lvp (ptr_span bj)"
        and a34: "astep t3 p lvp (ptr_span bj) t4" and ty4: "heap_typing t4 = heap_typing t3"
        and ty03: "∀x∈ptr_span bj. heap_typing t3 x = heap_typing s0 x" by blast
      have xs4: "xsep t4 p lvp (ptr_span bj)" by (rule xsep_keep[OF a34 xs3']) (use ty4 in simp)
      note CL = arep_clear[OF ar4 wf7 M(2) vl]
      show ?thesis
        apply (simp add: r)
        apply runs_to_vcg
        subgoal by (rule arep_reads(1)[OF ar4 wf7])
        apply (rule runs_to_weaken[OF CL])
        subgoal premises R for r5 t5
        proof -
          have ar5: "arep cs p lvp t5 (clear_marks tc sn) tc K" and a45: "astep t4 p lvp {} t5" using R by blast+
          obtain A where fA: "lframe A t4 t5" "A ∩ ptr_span bj = {}" using xsep_step[OF a45 xs4] by blast
          have bj5: "heap_w32 t5 (PTR_COERCE(32 signed word → 32 word) bj) = heap_w32 t4 (PTR_COERCE(32 signed word → 32 word) bj)"
            using fA unfolding lframe_def heaps_agree_def by (auto simp: Int_commute)
          have ty5: "∀x∈ptr_span bj. heap_typing t5 x = heap_typing s0 x"
            using xsep_step_ty[OF a45 xs4] ty4 ty03 by simp
          have a05: "astep s0 p lvp (ptr_span bj) t5" by (rule astep_trans[OF st3' astep_trans_x[OF a34 a45 _ xs4]]) simp
          have tp: "tail_postT cs p lvp bj s0 (Exn 1) t5"
            unfolding tail_postT_def tail_post_def using a05 lo ar5 CLR bj5 bjv ty5 by auto
          show ?thesis
            apply (intro conjI allI impI)
            subgoal apply runs_to_vcg using tp by simp
            subgoal using R by simp
            done
        qed
        done
    qed
    done
qed

lemma tail_postT_fail:
  assumes "astep s0 p lvp {} t" "xsep s0 p lvp (ptr_span bj)" "Dead t p"
  shows "tail_postT cs p lvp bj s0 (Exn 0) t"
  using assms astep_mono[OF assms(1), where Y="ptr_span bj"] xsep_step_ty[OF assms(1,2)]
  by (simp add: tail_postT_def tail_post_def)

lemma an_tail_specT:
  assumes ar: "arep cs p lvp u sn tc (0 # Lt)" and ex: "ana_exit cs sn (lit_neg pl # Lt)"
    and st: "astep s0 p lvp {} u" and xs: "xsep s0 p lvp (ptr_span bj)"
    and bv: "IS_VALID(32 word) s0 (PTR_COERCE(32 signed word → 32 word) bj)"
  shows "an_tail p lvp bj pl ∙ u ⦃tail_postT cs p lvp bj s0⦄"
proof -
  let ?Lc = "lit_neg pl # Lt"
  have lc: "lc_ok cs ?Lc" using ex by (simp add: ana_exit_def)
  note C = lc_okD[OF lc]
  have wf7: "wf_except_W7 cs" by (rule C(1))
  note RD = arep_reads[OF ar wf7]
  have plt: "pl ∈ set (trail cs)" using C(5) by simp
  have pl0: "0 ≤ pl" "pl < 2^31"
    using lc_lit[OF lc, of 0] lit_neg_range[of "lit_neg pl"] by (auto simp: lit_neg_def split: if_splits)
  have nn: "∀l∈set ?Lc. 0 ≤ l" using lc_lit(1)[OF lc] by (metis in_set_conv_nth)
  let ?y = "UCAST(32 signed → 32) (word_of_int pl xor 1)"
  let ?c0 = "PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u lvp))"
  let ?t1 = "heap_w32_update (λa. a(?c0 := ?y)) u"
  have A1: "arep cs p lvp ?t1 sn tc ?Lc ∧ astep u p lvp {} ?t1"
  proof -
    note A = arep_learned_write[OF ar, of 0 ?y]
    have sy: "sint ?y = lit_neg pl" by (rule sint_xor1_lit[OF pl0])
    show ?thesis using A sy by simp
  qed
  have st1: "astep s0 p lvp {} ?t1" using astep_trans[OF st] A1 by blast
  show ?thesis
    unfolding an_tail_eq
    supply fun_upd_apply[simp del]
    apply runs_to_vcg
    subgoal by (rule RD(14))
    subgoal using conjunct1[OF RD(13)[of 0]] by simp
    apply (rule runs_to_weaken[OF arep_copy_toclear[OF A1[THEN conjunct1]]])
    subgoal premises Q for r t2
      using Q
    proof (elim disjE conjE)
      assume r1: "r = Result 1" and ar2: "arep cs p lvp t2 sn ?Lc ?Lc" and a12: "astep ?t1 p lvp {} t2"
      have st2: "astep s0 p lvp {} t2" by (rule astep_trans[OF st1 a12])
      show ?thesis
        apply (simp add: r1)
        supply runs_to_weaken[OF an_kept_spec[OF ar2 ex nn], runs_to_vcg]
        apply runs_to_vcg
        subgoal by (rule arep_reads(1)[OF ar2 wf7])
        subgoal premises K for t3 kv
          using K unfolding kept_post_def
        proof (elim conjE disjE exE)
          fix kw sn' tc' ln'
          assume a23: "astep t2 p lvp {} t3" and rk: "Result kv = Result kw"
            and mi: "min_inv cs ?Lc sn' tc' (length ?Lc) (unat kw) ln'" and nn': "∀l∈set tc'. 0 ≤ l"
            and ar3: "arep cs p lvp t3 sn' tc' ln'"
          show ?thesis
            using an_tail2_specT[OF ar3 mi nn' astep_trans[OF st2 a23] xs bv] rk by simp
        qed simp
        subgoal premises K for t3 e
          using K unfolding kept_post_def
        proof (elim conjE disjE exE)
          assume a23: "astep t2 p lvp {} t3" and rk: "Exn e = Exn 0" and d: "Dead t3 p"
          show ?thesis
            using rk tail_postT_fail[OF astep_trans[OF st2 a23] xs d] by simp
        qed simp
        done
    next
      assume r0: "r = Result 0" and tt: "t2 = ?t1"
      show ?thesis
        apply (simp add: r0 tt)
        supply runs_to_weaken[OF arep_fail[OF A1[THEN conjunct1]], runs_to_vcg]
        apply runs_to_vcg
        using tail_postT_fail[OF astep_trans[OF st1] xs] by auto
    qed
    done
qed

lemma an_oloop_tailT:
  assumes ol: "ol_inv cs cr p lvp tc s0 cfw0 idxw0 pl0 pcw0 u0"
    and xs: "xsep s0 p lvp (ptr_span bj)" and bv: "IS_VALID(32 word) s0 (PTR_COERCE(32 signed word → 32 word) bj)"
  shows "whileLoop (λ(conflict, index, pl, path_count) s. 0 < path_count) (an_obody p lvp) (cfw0, idxw0, pl0, pcw0) ∙ u0
     ⦃λr t. (∀v. r = Result v ⟶ (case v of (cf, ix, pl, pc) ⇒ an_tail p lvp bj pl) ∙ t ⦃tail_postT cs p lvp bj s0⦄) ∧
            (∀e. r = Exn e ⟶ tail_postT cs p lvp bj s0 (Exn e) t)⦄"
  apply (rule runs_to_weaken[OF an_oloop[OF ol]])
  subgoal for r t
  proof (elim disjE exE conjE)
    fix cfw idxw pl
    assume r: "r = Result (cfw, idxw, pl, 0)" and o: "ol_inv cs cr p lvp tc s0 cfw idxw pl 0 t"
    obtain sn Lt where ar: "arep cs p lvp t sn tc (0 # Lt)" and ex: "ana_exit cs sn (lit_neg pl # Lt)"
      and st: "astep s0 p lvp {} t" using o by (auto simp: ol_inv_def)
    show ?thesis using an_tail_specT[OF ar ex st xs bv] r by simp
  next
    assume "r = Exn 0" "Dead t p" "astep s0 p lvp {} t"
    then show ?thesis using tail_postT_fail[OF _ xs] by auto
  qed
  done

lemma an_first_specT:
  assumes mid: "ana_mid cs cr sn pc idx Lt" and ar: "arep cs p lvp u sn tc (0 # Lt)"
    and iw: "unat idxw = idx" and pw: "unat pcw = pc" and st: "astep s0 p lvp {} u"
    and xs: "xsep s0 p lvp (ptr_span bj)" and bv: "IS_VALID(32 word) s0 (PTR_COERCE(32 signed word → 32 word) bj)"
  shows "an_first p lvp bj idxw pcw ∙ u ⦃tail_postT cs p lvp bj s0⦄"
proof -
  have b: "ana_book cs cr sn pc idx Lt" and pc0: "0 < pc" using mid by (simp_all add: ana_mid_def)
  note B = ana_bookD[OF b]
  note W = ana_preD[OF B(1)]
  have wf7: "wf_except_W7 cs" using B(1) by (simp add: ana_pre_def)
  note RD = arep_reads[OF ar wf7]
  have pw1: "unat (pcw - 1) = pc - 1" using pw pc0 by (simp add: unat_minus_one unat_gt_0[symmetric])
  have FAIL: "⋀Q. (⋀t. Dead t p ⟹ astep u p lvp {} t ⟹ Q (Result 0) t) ⟹ solver_fail' p ∙ u ⦃Q⦄"
    by (rule runs_to_weaken[OF arep_fail[OF ar]]) blast
  have DT: "⋀t. Dead t p ⟹ astep u p lvp {} t ⟹ tail_postT cs p lvp bj s0 (Exn 0) t"
    using tail_postT_fail[OF astep_trans[OF st] xs] by blast
  show ?thesis
    unfolding an_first_def
    supply runs_to_weaken[OF an_scan[OF mid ar iw], runs_to_vcg]
    apply runs_to_vcg
    subgoal premises P for r t a kw pl v
    proof -
      have tu: "t = u" using sc_postD(1)[OF P(1) P(2)] by simp
      show ?thesis unfolding tu apply (rule FAIL) apply runs_to_vcg using DT by auto
    qed
    subgoal premises P for r t a kw pl v
    proof -
      have tu: "t = u" using sc_postD(1)[OF P(1) P(2)] by simp
      show ?thesis unfolding tu apply (rule FAIL) apply runs_to_vcg using DT by auto
    qed
    subgoal for r t a kw pl v using sc_postD(1)[of cs sn idx u r t a kw pl v] RD(1) by auto
    subgoal premises P for r t a kw pl v
    proof -
      note S = sc_postD(1)[OF P(1) P(2)]
      have x: "lit_var (trail cs ! unat kw) < nv cs" using trail_var_lt[OF W(2)] S B(7) by simp
      show ?thesis using S RD(10)[OF x] by simp
    qed
    subgoal premises P for r t a kw pl v
    proof -
      note S = sc_postD(1)[OF P(1) P(2)]
      have x: "lit_var (trail cs ! unat kw) < length sn" using trail_var_lt[OF W(2)] S B(7) B(2) by simp
      show ?thesis using S RD(8)[OF x] by simp
    qed
    subgoal premises P for r t a kw pl v
    proof -
      note S = sc_postD(1)[OF P(1) P(2)]
      let ?k = "unat kw" let ?x = "lit_var (trail cs ! unat kw)"
      have xn: "?x < nv cs" using trail_var_lt[OF W(2)] S B(7) by simp
      have xs': "?x < length sn" using xn B(2) by simp
      note SW = arep_seen_write[OF ar xs', of 0]
      have rd: "heap_w32 u (MsCRefVec_C.data_C (heap_MsCRefVec_C u (PTR(MsCRefVec_C) &(p→[''reasons_C'']))) +⇩p int ?x) = rsn cs ! ?x"
        using RD(10)[OF xn] by simp
      have kk: "?k < idx" "sn ! lit_var (trail cs ! ?k) ≠ 0"
        "∀i'. ?k < i' ∧ i' < idx ⟶ sn ! lit_var (trail cs ! i') = 0" using S by auto
      note F = ana_found[OF mid kk]
      let ?u' = "heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (PTR(MsIntVec_C) &(p→[''seen_C'']))) +⇩p int ?x) := 0)) u"
      have ol: "ol_inv cs cr p lvp tc s0 (rsn cs ! ?x) kw (trail cs ! ?k) (pcw - 1) ?u'"
        unfolding ol_inv_def
        apply (rule conjI)
         apply (rule exI[of _ "sn[?x := 0]"], rule exI[of _ Lt])
        using S SW F(2) F(3) rd pw1 apply auto[1]
        using astep_trans[OF st SW[THEN conjunct2, THEN conjunct1]] S by simp
      show ?thesis using an_oloop_tailT[OF ol xs bv] S rd by simp
    qed
    subgoal for r t e using sc_postD(2) by blast
    done
qed

definition ana_postT where
  "ana_postT cs p lvp bj s r t ⟷ ana_post cs p lvp bj s r t ∧ (∀x∈ptr_span bj. heap_typing t x = heap_typing s x)"

lemma tail_postT_ana:
  assumes "tail_postT cs p lvp bj s (Exn e) t"
  shows "ana_postT cs p lvp bj s (Result e) t"
  using assms tail_post_ana[of cs p lvp bj s e t] unfolding tail_postT_def ana_postT_def by blast

theorem ms_solver_analyze'_specT:
  assumes rep: "solver_rep s p cs" and pre: "ana_pre cs cr" and ir: "irep s lvp []" and ls: "lsep s p lvp"
    and xs: "xsep s p lvp (ptr_span bj)" and bv: "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) bj)"
  shows "ms_solver_analyze' p cr lvp bj ∙ s ⦃ana_postT cs p lvp bj s⦄"
proof -
  note W = ana_preD[OF pre]
  have wf7: "wf_except_W7 cs" using pre by (simp add: ana_pre_def)
  have rep': "solver_rep s p (cs⦇seen := seen cs, stk := cst.stk cs, tocl := tocl cs⦈)" using rep by simp
  have ar0: "arep cs p lvp s (seen cs) (tocl cs) []" by (rule arepI[OF afr_refl[OF W(8)] rep' ir ls])
  note RD = arep_reads[OF ar0 wf7]
  have nf: "¬ failed cs" by (rule wf7_nf[OF wf7])
  have tl0: "MsIntVec_C.size_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''trail_lim_C'']))) ≠ 0"
    using RD(4) W(10) by (auto simp: dl_def)
  have lz: "MsIntVec_C.size_C (heap_MsIntVec_C s lvp) = 0" using RD(7) by (simp add: unat_eq_zero)
  note inv0 = ana_init[OF pre]
  have crn: "cr ≠ cref_undef" using ana_confl_db(2)[OF inv0] .
  have AF: "ana_postT cs p lvp bj s (Result 0) t" if "Dead t p" "astep s p lvp {} t" for t
  proof -
    have "astep s p lvp (ptr_span bj) t" by (rule astep_mono[OF that(2)]) simp
    moreover have "∀x∈ptr_span bj. heap_typing t x = heap_typing s x" by (rule xsep_step_ty[OF that(2) xs])
    ultimately show ?thesis using that(1) unfolding ana_postT_def ana_post_def by blast
  qed
  show ?thesis
    unfolding an_top
    supply runs_to_weaken[OF arep_push[OF ar0, of 0], runs_to_vcg]
    apply runs_to_vcg
    subgoal by (rule RD(1))
    subgoal by (rule RD(14))
    subgoal using RD(2) nf tl0 lz by simp
    subgoal premises P for t
    proof -
      have ar1: "arep cs p lvp t (seen cs) (tocl cs) [0]" and st1: "astep s p lvp {} t"
        and ae1: "heap_MsArena_C t (sar p) = heap_MsArena_C s (sar p)" using P by simp_all
      note CL = arep_clause[OF ar1 wf7 W(11)]
      have GC: "ms_arena_get_const' (sar p) cr t = Some (cpt t (sar p) (ar cs) cr)"
        using CL(4)[of "λx s. x = Result (cpt t (sar p) (ar cs) cr) ∧ s = t"] by (simp add: runs_to_gets_the_iff)
      have iw: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''trail_C''])))) = length (trail cs)"
        by (rule RD(5))
      have FIN: "⋀t2. arep cs p lvp t2 (seen cs) (tocl cs) [0] ⟹ astep s p lvp {} t2 ⟹
          heap_MsArena_C t2 (sar p) = heap_MsArena_C t (sar p) ⟹
          whileLoop (λ(j, path_count) s. j < MsIntVec_C.size_C (literals_C (heap_MsClause_C s (cpt t (sar p) (ar cs) cr))))
            (an_cbody p lvp (cpt t (sar p) (ar cs) cr)) (0, 0)
          ∙ t2 ⦃λr t'. (∀v. r = Result v ⟶
                  (case v of (j, x) ⇒ an_first p lvp bj (MsIntVec_C.size_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''trail_C''])))) x)
                  ∙ t' ⦃λr t'. (∀v. r = Result v ⟶ ana_postT cs p lvp bj s (Result v) t') ∧
                               (∀v. r = Exn v ⟶ ana_postT cs p lvp bj s (Result v) t')⦄) ∧
             (∀e. r = Exn e ⟶ (∀v. Exn e = Result v ⟶ ana_postT cs p lvp bj s (Result v) t') ∧
                              (∀v. Exn e = Exn v ⟶ ana_postT cs p lvp bj s (Result v) t'))⦄"
      proof -
        fix t2 assume ar2: "arep cs p lvp t2 (seen cs) (tocl cs) [0]" and st2: "astep s p lvp {} t2"
          and ae2: "heap_MsArena_C t2 (sar p) = heap_MsArena_C t (sar p)"
        have cd: "cpt t (sar p) (ar cs) cr = cpt t2 (sar p) (ar cs) cr" using ae2 by (simp add: cpt_def)
        have ar2': "arep cs p lvp t2 (seen cs) (tocl cs) (0 # [])" using ar2 by simp
        have j0: "unat (0::64 word) = ana_j0 lit_undef" by (simp add: ana_j0_def)
        show "?thesis t2"
          apply (rule runs_to_weaken[OF an_cloop[OF inv0 ar2' cd j0]])
           apply simp
          subgoal for r u3
          proof (elim disjE exE conjE)
            fix jw pcw sn Lt
            assume r: "r = Result (jw, pcw)" and mid: "ana_mid cs cr sn (unat pcw) (length (trail cs)) Lt"
              and ar3: "arep cs p lvp u3 sn (tocl cs) (0 # Lt)" and st3: "astep t2 p lvp {} u3"
            note AF2 = an_first_specT[OF mid ar3 iw refl astep_trans[OF st2 st3] xs bv]
            show ?thesis
              apply (simp add: r)
              apply (rule runs_to_weaken[OF AF2])
              subgoal premises T for r' t'
              proof -
                have "∃e. r' = Exn e" using T by (auto simp: tail_postT_def tail_post_def)
                then obtain e where e: "r' = Exn e" by blast
                show ?thesis using tail_postT_ana[of cs p lvp bj s e t'] T e by simp
              qed
              done
          next
            assume "r = Exn 0" "Dead u3 p" "astep t2 p lvp {} u3"
            then show ?thesis using AF[OF _ astep_trans[OF st2]] by auto
          qed
          done
      qed
      show ?thesis
        apply (rule exI, rule conjI, rule GC)
        apply runs_to_vcg
        subgoal using crn by (simp add: cref_undef_def)
        subgoal using CL(3) by simp
        subgoal by (rule CL(2))
        subgoal premises Q
        proof -
          obtain cv where cr: "clause_rep t (cpt t (sar p) (ar cs) cr) cv" and cvl: "c_learnt cv = c_learnt (cl cs cr)"
            using CL(1) by blast
          have lt: "c_learnt (cl cs cr)" using Q(3) clause_fields_read(1)[OF cr] cvl by simp
          show ?thesis
            apply (rule runs_to_weaken[OF arep_clause_bump[OF ar1 wf7 W(11) lt]])
            subgoal for r t2
              apply (elim conjE)
              apply simp
              apply runs_to_vcg
              apply (rule FIN)
              using astep_trans[OF st1] by simp_all
            done
        qed
        subgoal by (rule FIN[OF ar1 st1 refl])
        done
    qed
    subgoal
      apply (rule runs_to_weaken[OF arep_fail[OF ar0]])
      using AF by auto
    done
qed

corollary ms_solver_analyze'_CMT:
  assumes rep: "solver_rep s p cs" and cm: "CM cs cr qc" and d: "0 < dl cs"
    and ir: "irep s lvp []" and ls: "lsep s p lvp"
    and xs: "xsep s p lvp (ptr_span bj)" and bv: "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) bj)"
  shows "ms_solver_analyze' p cr lvp bj ∙ s ⦃λr t. astep s p lvp (ptr_span bj) t ∧
     (∀x∈ptr_span bj. heap_typing t x = heap_typing s x) ∧
     ((r = Result 1 ∧ (∃K bjl ca. learn_ok cs K bjl ∧ ana_frame cs ca ∧ W9 ca ∧ solver_rep t p ca ∧
          irep t lvp K ∧ lsep t p lvp ∧ sint (heap_w32 t (PTR_COERCE(32 signed word → 32 word) bj)) = int bjl ∧
          learn_ok ca K bjl ∧ wf_except_W7 ca ∧ tlast ca ≤ qc ∧ wl_inv qc ca ∧ G ca = G cs ∧ α ca = α cs ∧
          ASM ca = ASM cs ∧ ok ca = ok cs)) ∨
      (r = Result 0 ∧ Dead t p))⦄"
proof -
  have C: "wf_except_W7 cs" "cr ∈ db_refs cs" "∀l∈set (clits cs cr). false_lit cs l" "tlast cs ≤ qc"
    "qc < length (trail cs)" "lit_neg (trail cs ! qc) ∈ set (clits cs cr)" "wl_inv qc cs"
    using cm by (simp_all add: CM_def wf_except_W7_def solver_wf_m7_def)
  have pre: "ana_pre cs cr" by (rule ana_pre_CM[OF C(1) d C(2,3,4,5,6)])
  show ?thesis
    apply (rule runs_to_weaken[OF ms_solver_analyze'_specT[OF rep pre ir ls xs bv]])
    subgoal for r t
      unfolding ana_postT_def ana_post_def
    proof (elim conjE disjE exE)
      fix K bjl ca
      assume st: "astep s p lvp (ptr_span bj) t" and r: "r = Result 1" and lo: "learn_ok cs K bjl"
        and fr: "ana_frame cs ca" and w9: "W9 ca" and rt: "solver_rep t p ca" and irt: "irep t lvp K"
        and lst: "lsep t p lvp" and bjv: "sint (heap_w32 t (PTR_COERCE(32 signed word → 32 word) bj)) = int bjl"
        and ty: "∀x∈ptr_span bj. heap_typing t x = heap_typing s x"
      note T = analyze_post_frame[OF fr w9]
      have "learn_ok ca K bjl" by (rule learn_ok_frame[OF lo fr w9])
      then show ?thesis
        apply (intro conjI disjI1 exI[of _ K] exI[of _ bjl] exI[of _ ca])
        using st ty r lo fr w9 rt irt lst bjv T(1)[OF C(1)] T(2)[of qc] T(3,4,5,7,8) C(4,7) by simp_all
    next
      assume "astep s p lvp (ptr_span bj) t" "r = Result 0" "Dead t p" "∀x∈ptr_span bj. heap_typing t x = heap_typing s x"
      then show ?thesis by simp
    qed
    done
qed

section ‹Stack cells in the joint frame of solver and ‹learned››

text ‹A generic wrapper for one stack cell of any type around a step in the
  joint frame ‹astep›; the body may also end in a failure outcome ‹F r›
  about which nothing is claimed except the typing of the cell (needed by
  the release guard).›
lemma cell_wrapA:
  fixes ptr :: "'a::mem_type ptr"
  assumes ao: "Analyze3.aok s p lvp"
    and sfs: "ptr_span ptr ⊆ stack_free (heap_typing s)" and rv: "root_ptr_valid d ptr"
    and nsb: "typ_uinfo_t TYPE('a) ≠ typ_uinfo_t TYPE(stack_byte)"
    and fr1: "lframe (ptr_span ptr) s s1" and ty1: "heap_typing s1 = d"
    and rel: "⋀u. ∀x∈ptr_span ptr. heap_typing u x = d x ⟹ lframe (ptr_span ptr) u (relf u)"
    and body: "Analyze3.aok s1 p lvp ⟹ afp s1 p lvp = afp s p lvp ⟹ xsep s1 p lvp (ptr_span ptr) ⟹
        f ∙ s1 ⦃λr t. (∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧
                     ((astep s1 p lvp (ptr_span ptr ∪ Y) t ∧ Analyze3.aok t p lvp ∧ R r t) ∨ F r)⦄"
    and Rst: "⋀r t. R r t ⟹ ptr_span ptr ∩ afp t p lvp = {} ⟹ lframe (ptr_span ptr) t (relf t) ⟹ R r (relf t)"
  shows "f ∙ s1 ⦃λr t. root_ptr_valid (heap_typing t) ptr ∧ ((astep s p lvp Y (relf t) ∧ R r (relf t)) ∨ F r)⦄"
proof -
  obtain c0 L0 where rep: "solver_rep s p c0" and ir: "irep s lvp L0" and ls: "lsep s p lvp"
    using ao by (auto simp: Analyze3.aok_def)
  have dj0: "ptr_span ptr ∩ afp s p lvp = {}"
    using solver_rep_stack_disj[OF rep] sfs ls by (auto simp: afp_def lsep_def)
  note A1 = Analyze3.aok_frame[OF ao fr1 dj0]
  have nsf: "ptr_span ptr ∩ stack_free d = {}" by (rule root_valid_not_stack_free[OF rv nsb])
  have tyd: "∀x∈ptr_span ptr. fst (d x)" using root_ptr_valid_typed[OF rv] by blast
  have sf0: "sfresh s (afp s p lvp) (ptr_span ptr)" using sfs by (auto simp: sfresh_def)
  have xl1: "xsep s1 p lvp (ptr_span ptr)" unfolding xsep_def ty1 using tyd nsf dj0 A1 by (auto simp: disjoint_iff)
  show ?thesis
  proof (rule runs_to_weaken[OF body[OF A1[THEN conjunct1] A1[THEN conjunct2] xl1]])
    fix r t
    assume P: "(∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧
               ((astep s1 p lvp (ptr_span ptr ∪ Y) t ∧ Analyze3.aok t p lvp ∧ R r t) ∨ F r)"
    have tyt: "∀x∈ptr_span ptr. heap_typing t x = d x" using P ty1 by simp
    have rvt: "root_ptr_valid (heap_typing t) ptr" using root_ptr_valid_cong[OF rv] tyt by simp
    show "root_ptr_valid (heap_typing t) ptr ∧ ((astep s p lvp Y (relf t) ∧ R r (relf t)) ∨ F r)"
    proof (cases "F r")
      case True then show ?thesis using rvt by simp
    next
      case False
      then have P2: "astep s1 p lvp (ptr_span ptr ∪ Y) t" "Analyze3.aok t p lvp" "R r t" using P by blast+
      obtain B where b: "sfresh s1 (afp s1 p lvp) B" "lframe (afp s1 p lvp ∪ B ∪ (ptr_span ptr ∪ Y)) s1 t"
          "afp t p lvp ⊆ afp s1 p lvp ∪ B"
        using P2(1) by (auto simp: astep_def)
      have Bdj: "B ∩ ptr_span ptr = {}"
      proof (rule ccontr)
        assume "B ∩ ptr_span ptr ≠ {}"
        then obtain x where x: "x ∈ B" "x ∈ ptr_span ptr" by blast
        have "x ∈ afp s1 p lvp ∨ ¬ fst (heap_typing s1 x) ∨ x ∈ stack_free (heap_typing s1)"
          using b(1) x(1) by (simp add: sfresh_def)
        then show False using x(2) dj0 A1 tyd nsf ty1 by auto
      qed
      let ?t3 = "relf t"
      have lr: "lframe (ptr_span ptr) t ?t3" by (rule rel[OF tyt])
      have djt: "ptr_span ptr ∩ afp t p lvp = {}" using b(3) Bdj dj0 A1 by blast
      have sfB: "sfresh s (afp s p lvp) (ptr_span ptr ∪ B)"
        by (rule sfresh_back[OF fr1 _ sf0]) (use b(1) A1 in simp)
      note A3 = Analyze3.aok_frame[OF P2(2) lr djt]
      have L: "lframe (afp s p lvp ∪ (ptr_span ptr ∪ B) ∪ Y) s ?t3"
      proof -
        have "lframe (ptr_span ptr ∪ (afp s1 p lvp ∪ B ∪ (ptr_span ptr ∪ Y)) ∪ ptr_span ptr) s ?t3"
          by (rule lframe_trans[OF lframe_trans[OF fr1 b(2)] lr])
        then show ?thesis by (rule lframe_mono) (use A1 in auto)
      qed
      obtain ct where rt: "solver_rep t p ct" using P2(2) by (auto simp: Analyze3.aok_def)
      have "astep s p lvp Y ?t3" unfolding astep_def
        using L sfB A3 b(3) A1 astep_cell_extra[OF rep fr1 dj0 P2(1) rt lr djt] by blast
      then show ?thesis using Rst[OF P2(3) djt lr] rvt by simp
    qed
  qed
qed

section ‹Pieces of the learning branch›

text ‹‹learned->size = 0›.›
lemma learned_reset:
  assumes rep: "solver_rep u p c" and ir: "irep u lvp L" and ls: "lsep u p lvp"
  defines "t ≡ heap_MsIntVec_C_update (λh. h(lvp := MsIntVec_C.size_C_update (λ_. 0) (h lvp))) u"
  shows "solver_rep t p c ∧ sfp t p = sfp u p ∧ irep t lvp [] ∧ lsep t p lvp ∧ astep u p lvp {} t"
proof -
  note r = irep_rep[OF ir]
  have S: "int.rep t lvp (take (unat (0::64 word)) (map word_of_int L)) ∧ int.blk t lvp = int.blk u lvp ∧ int.fp t lvp = int.fp u lvp"
    by (rule int.rep_truncate[OF r]) (simp_all add: t_def)
  have ir': "irep t lvp []" using S by (simp add: irep_def irange_def)
  have fr0: "lframe (int.fp u lvp ∪ {}) u t"
    unfolding t_def by (rule lframe_mono[OF lframe_heap_MsIntVec_C_upd0]) (auto simp: int.fp_def)
  have tyt: "∀x∈ptr_span lvp. heap_typing t x = heap_typing u x" by (simp add: t_def)
  note LS = lstep_solver[OF rep ls ir fr0 _ ir' _ int_blk_not_stack[OF S[THEN conjunct1]] tyt]
  have "solver_rep t p c ∧ sfp t p = sfp u p ∧ lsep t p lvp ∧ astep u p lvp {} t"
    by (rule LS) (use S in ‹simp_all add: fresh_in_def›)
  then show ?thesis using ir' by simp
qed

text ‹The learnt clause allocation in Search_Steps' form (‹alloc_ok›), from
  the arena's ‹aalloc› (copy of Input's ‹inp_alloc_aalloc› for learnt
  clauses).›
lemma srch_alloc_aalloc:
  assumes wf: "arena_wf A" and ok: "Arena.alloc_ok A Ks True"
  shows "Search_Steps.alloc_ok A (aalloc A Ks True) (of_nat (length (a_slots A))) Ks"
proof -
  let ?A = "aalloc A Ks True" and ?S = "new_slot A Ks True" and ?r = "of_nat (length (a_slots A)) :: 32 word"
  have W: "arena_wf ?A" by (rule arena_wf_alloc[OF wf ok])
  have sl: "a_slots ?A = a_slots A @ [?S]" by (simp add: aalloc_def)
  have Sin: "?S ∈ set (a_slots ?A)" using sl by simp
  have Sr: "s_ref ?S = ?r" by (simp add: new_slot_def)
  have Sat: "a_slots ?A ! aidx ?A ?r = ?S" using slot_at[OF W Sin] Sr by simp
  have cS: "aclause ?A ?r = new_clause Ks (alloc_x A True) True" using Sat by (simp add: aclause_def new_slot_def)
  have ar: "arefs ?A = insert ?r (arefs A)" using sl Sr by (auto simp: arefs_def)
  have old: "aclause ?A r' = aclause A r' ∧ alive ?A r' = alive A r'" if r': "r' ∈ arefs A" for r'
  proof -
    obtain t where t: "t ∈ set (a_slots A)" "r' = s_ref t" using r' by (auto simp: arefs_def)
    have tA: "t ∈ set (a_slots ?A)" using t(1) sl by simp
    have e1: "a_slots ?A ! aidx ?A r' = t" using slot_at[OF W tA] t(2) by simp
    have e2: "a_slots A ! aidx A r' = t" using slot_at[OF wf t(1)] t(2) by simp
    have "r' ∈ arefs ?A" using ar r' by simp
    then show ?thesis using e1 e2 r' by (simp add: aclause_def alive_def)
  qed
  show ?thesis
    unfolding Search_Steps.alloc_ok_def
    using W new_ref_fresh'[OF wf] ar old cS Sat sl
    by (auto simp: aalloc_def alive_def new_clause_def new_slot_def)
qed

section ‹Folding ‹search_conflict››

definition sc_reset where
  "sc_reset p ≡ do {
     a ← gets (λs. learntsize_adjust_confl_C (heap_MsSolver_C s p));
     b ← gets (λs. learntsize_adjust_inc_C (heap_MsSolver_C s p));
     ret'struct_MsReal_C'1 ← liftE (ms_real_mul' a b);
     modify (λs. heap_MsSolver_C_map p (λ_. learntsize_adjust_confl_C_update (λ_. ret'struct_MsReal_C'1) (heap_MsSolver_C s p)) s);
     x ← gets (λs. learntsize_adjust_confl_C (heap_MsSolver_C s p));
     count ← liftE (ms_real_to_int' x);
     a ← gets (λs. learntsize_adjust_confl_C (heap_MsSolver_C s p));
     ret'_Bool'1 ← liftE (ms_real_ge' a (MsReal_C 0x3FF0000000000000));
     when (ret'_Bool'1 = 0 ∨ MsRealInt_C.ok_C count = 0 ∨ ¬ 1 ≤ sint (MsRealInt_C.value_C count)) (throw (sint SEARCH_FAIL));
     modify (λs. heap_MsSolver_C_map p (λ_. learntsize_adjust_cnt_C_update (λ_. MsRealInt_C.value_C count) (heap_MsSolver_C s p)) s);
     a ← gets (λs. max_learnts_C (heap_MsSolver_C s p));
     b ← gets (λs. learntsize_inc_C (heap_MsSolver_C s p));
     ret'struct_MsReal_C'1 ← liftE (ms_real_mul' a b);
     modify (λs. heap_MsSolver_C_map p (λ_. max_learnts_C_update (λ_. ret'struct_MsReal_C'1) (heap_MsSolver_C s p)) s);
     condition (λs. 1 ≤ sint (verbosity_C (heap_MsSolver_C s p)))
       (do {
          x ← gets (λs. max_learnts_C (heap_MsSolver_C s p));
          limit ← liftE (ms_real_to_int' x);
          when (MsRealInt_C.ok_C limit = 0) (throw (sint SEARCH_FAIL));
          ret ← liftE
             (condition (λs. MsIntVec_C.size_C (trail_lim_C (heap_MsSolver_C s p)) = 0)
                (gets (λs. MsIntVec_C.size_C (trail_C (heap_MsSolver_C s p))))
                (do {
                   guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (trail_lim_C (heap_MsSolver_C s p)))));
                   gets (λs. SCAST(32 signed → 64) (UCAST(32 → 32 signed)
                          (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (trail_lim_C (heap_MsSolver_C s p)))))))
                 }));
          heap_MsReal_C.assume_with_fresh_stack_ptr 1 (λt. UNIV)
           (λprogress⇩p.
               do {
                 ret'_Bool'1 ← liftE (ms_solver_progress_estimate' p progress⇩p);
                 when (ret'_Bool'1 = 0) (throw (sint SEARCH_FAIL));
                 liftE
                  (do {
                     x ← gets (λs. UCAST(64 → 32) (dec_vars_C (heap_MsSolver_C s p)) - UCAST(64 → 32) ret);
                     ret'int'1 ← gets_the (ms_wrap_int' x);
                     conflicts ← gets (λs. sint (UCAST(64 → 32 signed) (conflicts_C (heap_MsSolver_C s p))));
                     clauses ← gets (λs. sint (UCAST(64 → 32 signed) (MsCRefVec_C.size_C (clauses_C (heap_MsSolver_C s p)))));
                     clause_literals ← gets (λs. sint (UCAST(64 → 32 signed) (clauses_literals_C (heap_MsSolver_C s p))));
                     learnts ← gets (λs. sint (UCAST(64 → 32 signed) (MsCRefVec_C.size_C (learnts_C (heap_MsSolver_C s p)))));
                     learnts_literals ← gets (λs. learnts_literals_C (heap_MsSolver_C s p));
                     learnts_size ← gets (λs. MsCRefVec_C.size_C (learnts_C (heap_MsSolver_C s p)));
                     gets (λs. heap_MsReal_C s progress⇩p) >>=
                     ms_report_search_progress' conflicts ret'int'1 clauses clause_literals (sint (MsRealInt_C.value_C limit))
                       learnts learnts_literals learnts_size
                   })
               })
        })
       skip
   }"

definition sc_tl where
  "sc_tl p ≡ do {
     liftE (do {
        guard (λs. IS_VALID(MsSolver_C) s p);
        guard (λs. - INT_MAX - 1 < sint (learntsize_adjust_cnt_C (heap_MsSolver_C s p)));
        guard (λs. sint (learntsize_adjust_cnt_C (heap_MsSolver_C s p)) ≤ INT_MAX + 1)
      });
     modify (λs. heap_MsSolver_C_map p (λ_. learntsize_adjust_cnt_C_update (λa. a - 1) (heap_MsSolver_C s p)) s);
     guard (λs. IS_VALID(MsSolver_C) s p);
     ret ← condition (λs. learntsize_adjust_cnt_C (heap_MsSolver_C s p) = 0) (sc_reset p) skip;
     throw (sint SEARCH_CONTINUE)
   }"

definition sc_enq where
  "sc_enq p lvp rp ≡ do {
     liftE (do {
        guard (λs. IS_VALID(MsIntVec_C) s lvp);
        guard (λs. IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (ldata s lvp)))
      });
     x ← gets (λs. sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (ldata s lvp))));
     ret'struct_MsLit_C'1 ← return (ms_lit_from_int' x);
     guard (λs. IS_VALID(32 word) s rp);
     reason ← gets (λs. heap_w32 s rp);
     ret'_Bool'1 ← liftE (ms_solver_unchecked_enqueue' p ret'struct_MsLit_C'1 reason);
     when (ret'_Bool'1 = 0) (throw (sint SEARCH_FAIL));
     ret'_Bool'1 ← liftE (ms_solver_var_decay' p);
     when (ret'_Bool'1 = 0) (throw (sint SEARCH_FAIL));
     ret'_Bool'1 ← liftE (ms_solver_clause_decay' p);
     when (ret'_Bool'1 = 0) (throw (sint SEARCH_FAIL));
     sc_tl p
   }"

definition sc_long where
  "sc_long p lvp rp ≡ condition (λs. MsIntVec_C.size_C (heap_MsIntVec_C s lvp) ≠ 1)
     (do {
        condition (λs. MsIntVec_C.size_C (heap_MsIntVec_C s lvp) < 2) (throw (sint SEARCH_FAIL)) skip;
        ret'_Bool'1 ← liftE (ms_arena_alloc' (sar p) lvp 1 rp);
        when (ret'_Bool'1 = 0) (throw (sint SEARCH_FAIL));
        guard (λs. IS_VALID(32 word) s rp);
        x ← gets (λs. heap_w32 s rp);
        ret'_Bool'1 ← liftE (ms_cref_vec_push' (PTR(MsCRefVec_C) &(p→[''learnts_C''])) x);
        when (ret'_Bool'1 = 0) (throw (sint SEARCH_FAIL));
        guard (λs. IS_VALID(32 word) s rp);
        reference ← gets (λs. heap_w32 s rp);
        ret'_Bool'1 ← liftE (ms_solver_attach_clause' p reference);
        when (ret'_Bool'1 = 0) (throw (sint SEARCH_FAIL));
        guard (λs. IS_VALID(32 word) s rp);
        reference ← gets (λs. heap_w32 s rp);
        ret'_Bool'1 ← liftE (ms_solver_clause_bump' p reference);
        when (ret'_Bool'1 = 0) (throw (sint SEARCH_FAIL))
      })
     skip"

definition sc_rs where
  "sc_rs p lvp rp ≡ do {
     guard (λs. IS_VALID(MsIntVec_C) s lvp);
     finally (do { sc_long p lvp rp; sc_enq p lvp rp })
   }"

definition sc_bj where
  "sc_bj p cr lvp bj ≡ do {
     ret'_Bool'1 ← ms_solver_analyze' p cr lvp (nxp bj);
     condition (λs. ret'_Bool'1 = 0)
       (return (sint SEARCH_FAIL))
       (do {
          guard (λs. IS_VALID(MsIntSlot_C) s bj);
          level ← gets (λs. nxv s bj);
          ret'_Bool'1 ← ms_solver_cancel_until' p level;
          condition (λs. ret'_Bool'1 = 0)
            (return (sint SEARCH_FAIL))
            (heap_w32.guard_with_fresh_stack_ptr 1 (λta. {[0xFFFFFFFF]}) (λrp. sc_rs p lvp rp))
        })
   }"

lemmas sc_fold = search_conflict'_def[folded sc_reset_def, folded sc_tl_def, folded sc_enq_def sc_long_def,
  folded sc_rs_def, folded sc_bj_def]

section ‹The learnt-size adjustment (lines 2247-2264)›

lemma solver_rep_cnt_write:
  fixes g :: "32 signed word ⇒ 32 signed word"
  assumes rep: "solver_rep s p cs"
  defines "t ≡ heap_MsSolver_C_map p (λ_. learntsize_adjust_cnt_C_update g (heap_MsSolver_C s p)) s"
  shows "solver_rep t p (cs⦇ctr := (ctr cs)⦇learntsize_adjust_cnt :=
            sint (g (learntsize_adjust_cnt_C (heap_MsSolver_C s p)))⦈⦈) ∧ sstep s p {} t ∧ heap_typing t = heap_typing s"
proof -
  have ae: "addr_eq (learntsize_adjust_cnt_C_update g (heap_MsSolver_C s p)) (heap_MsSolver_C s p)"
    by (simp add: addr_eq_def)
  have r: "solver_rep t p (cs⦇ctr := (ctr cs)⦇learntsize_adjust_cnt :=
            sint (g (learntsize_adjust_cnt_C (heap_MsSolver_C s p)))⦈⦈) ∧ sfp t p = sfp s p"
    unfolding t_def
    by (rule solver_rep_scalar_write[OF rep ae])
       (use solver_rep_scalars_heap[OF rep] solver_rep_nv[OF rep] in ‹simp_all add: scalars_fields_def›)
  then show ?thesis using sstep_scalar_write[OF ae, of "{}"] by (simp add: t_def)
qed

lemma solver_rep_confl_write:
  fixes v :: MsReal_C
  assumes rep: "solver_rep s p cs"
  defines "t ≡ heap_MsSolver_C_map p (λ_. learntsize_adjust_confl_C_update (λ_. v) (heap_MsSolver_C s p)) s"
  shows "solver_rep t p (cs⦇cfg := (cfg cs)⦇learntsize_adjust_confl := MsReal_C.bits_C v⦈⦈) ∧ sstep s p {} t ∧
         heap_typing t = heap_typing s"
proof -
  have ae: "addr_eq (learntsize_adjust_confl_C_update (λ_. v) (heap_MsSolver_C s p)) (heap_MsSolver_C s p)"
    by (simp add: addr_eq_def)
  have r: "solver_rep t p (cs⦇cfg := (cfg cs)⦇learntsize_adjust_confl := MsReal_C.bits_C v⦈⦈) ∧ sfp t p = sfp s p"
    unfolding t_def
    by (rule solver_rep_scalar_write[OF rep ae])
       (use solver_rep_scalars_heap[OF rep] solver_rep_nv[OF rep] in ‹simp_all add: scalars_fields_def›)
  then show ?thesis using sstep_scalar_write[OF ae, of "{}"] by (simp add: t_def)
qed

lemma solver_rep_maxl_write:
  fixes v :: MsReal_C
  assumes rep: "solver_rep s p cs"
  defines "t ≡ heap_MsSolver_C_map p (λ_. max_learnts_C_update (λ_. v) (heap_MsSolver_C s p)) s"
  shows "solver_rep t p (cs⦇cfg := (cfg cs)⦇max_learnts := MsReal_C.bits_C v⦈⦈) ∧ sstep s p {} t ∧
         heap_typing t = heap_typing s"
proof -
  have ae: "addr_eq (max_learnts_C_update (λ_. v) (heap_MsSolver_C s p)) (heap_MsSolver_C s p)"
    by (simp add: addr_eq_def)
  have r: "solver_rep t p (cs⦇cfg := (cfg cs)⦇max_learnts := MsReal_C.bits_C v⦈⦈) ∧ sfp t p = sfp s p"
    unfolding t_def
    by (rule solver_rep_scalar_write[OF rep ae])
       (use solver_rep_scalars_heap[OF rep] solver_rep_nv[OF rep] in ‹simp_all add: scalars_fields_def›)
  then show ?thesis using sstep_scalar_write[OF ae, of "{}"] by (simp add: t_def)
qed

text ‹Effect of the adjustment on the abstract state: only the counter
  ‹learntsize_adjust_cnt› and the two float settings change.›
definition rs_eff :: "cst ⇒ cst ⇒ bool" where
  "rs_eff c c' ⟷ (∃v w1 w2. 1 ≤ v ∧ c' = c⦇ctr := (ctr c)⦇learntsize_adjust_cnt := v⦈,
                                   cfg := (cfg c)⦇learntsize_adjust_confl := w1, max_learnts := w2⦈⦈)"

lemma rep_scal_get:
  assumes "solver_rep s p cs"
  shows "sint (learntsize_adjust_cnt_C (heap_MsSolver_C s p)) = learntsize_adjust_cnt (ctr cs)"
    "sint (verbosity_C (heap_MsSolver_C s p)) = verbosity (cfg cs)"
    "dec_vars_C (heap_MsSolver_C s p) = dec_vars (ctr cs)"
  using solver_rep_scalars_heap[OF assms] by (simp_all add: scalars_fields_def)

definition sc_pe where
  "sc_pe p limit ret ≡ heap_MsReal_C.assume_with_fresh_stack_ptr 1 (λt. UNIV)
           (λprogress⇩p.
               do {
                 ret'_Bool'1 ← liftE (ms_solver_progress_estimate' p progress⇩p);
                 when (ret'_Bool'1 = 0) (throw (sint SEARCH_FAIL));
                 liftE
                  (do {
                     x ← gets (λs. UCAST(64 → 32) (dec_vars_C (heap_MsSolver_C s p)) - UCAST(64 → 32) ret);
                     ret'int'1 ← gets_the (ms_wrap_int' x);
                     conflicts ← gets (λs. sint (UCAST(64 → 32 signed) (conflicts_C (heap_MsSolver_C s p))));
                     clauses ← gets (λs. sint (UCAST(64 → 32 signed) (MsCRefVec_C.size_C (clauses_C (heap_MsSolver_C s p)))));
                     clause_literals ← gets (λs. sint (UCAST(64 → 32 signed) (clauses_literals_C (heap_MsSolver_C s p))));
                     learnts ← gets (λs. sint (UCAST(64 → 32 signed) (MsCRefVec_C.size_C (learnts_C (heap_MsSolver_C s p)))));
                     learnts_literals ← gets (λs. learnts_literals_C (heap_MsSolver_C s p));
                     learnts_size ← gets (λs. MsCRefVec_C.size_C (learnts_C (heap_MsSolver_C s p)));
                     gets (λs. heap_MsReal_C s progress⇩p) >>=
                     ms_report_search_progress' conflicts ret'int'1 clauses clause_literals (sint (MsRealInt_C.value_C limit))
                       learnts learnts_literals learnts_size
                   })
               })"

lemmas sc_reset_fold = sc_reset_def[folded sc_pe_def]

lemma uint_small: "unat (w::'a::len word) < 2147483648 ⟹ 0 ≤ uint w ∧ uint w < 2147483648"
  by (simp add: nat_int_comparison(2))

lemma sint_64_small: "unat (w::64 word) < 2147483648 ⟹ sint w = int (unat w)"
proof -
  assume a: "unat w < 2147483648"
  have "w < 2^63" using a by (simp add: word_less_nat_alt)
  then have "¬ msb w" by (intro not_msb_from_less) simp
  then have e: "sint w = uint w" by (simp add: sint_eq_uint)
  show ?thesis unfolding e by (rule uint_nat)
qed

text ‹The report argument goes through the total ‹ms_wrap_int› (C-port
  change removing finding S2); the float result and the report are opaque.›
lemma sc_pe_spec:
  assumes rep: "solver_rep u p c"
  shows "sc_pe p limit ret ∙ u ⦃λr t. sstep u p {} t ∧
     ((r = Result () ∧ solver_rep t p c) ∨ (r = Exn 0 ∧ (∃c'. solver_rep t p c')))⦄"
  unfolding sc_pe_def
  apply (rule MsReal_C.runs_to_with_fresh_stack_ptr(1))
  subgoal premises PA for d ptr vs
  proof -
    have al: "(ptr, d) ∈ stack_allocs 1 𝒮 TYPE(MsReal_C) (heap_typing u)" using PA by simp
    let ?R = "λr t. (r = Result () ∧ solver_rep t p c) ∨ (r = Exn 0 ∧ (∃c'. solver_rep t p c'))"
    show ?thesis
      apply (rule runs_to_weaken[OF real_stack_wrapY[OF rep al, where Y="{}" and R="?R"]])
        defer
        subgoal for r t
          using solver_rep_frame[of t p _ "ptr_span ptr" "heap_MsReal_C.stack_ptr_release 1 ptr t"] by blast
       apply simp
      subgoal premises P for s1
      proof -
        have r1: "solver_rep s1 p c" and v1: "IS_VALID(MsReal_C) s1 ptr" and xl1: "xloc s1 p (ptr_span ptr)"
          using P by simp_all
        show ?thesis
          apply runs_to_vcg
          apply (rule runs_to_weaken[OF pe_spec[OF r1 v1]])
          subgoal for r t
          proof (elim disjE conjE exE)
            fix w assume r: "r = Result 1" and t: "t = heap_MsReal_C_update (λh. h(ptr := w)) s1"
            have fr: "lframe (ptr_span ptr) s1 t" unfolding t by (rule lframe_heap_MsReal_C_upd0) simp
            have tyt: "heap_typing t = heap_typing s1" using t by simp
            note CW = cell_write_step[OF r1 fr tyt xl1 subset_refl]
            show ?thesis
              unfolding r apply simp
              apply runs_to_vcg
              apply (simp add: ms_wrap_int'_Some)
              apply runs_to_vcg
              using CW t by (auto simp: ms_report_search_progress'_spec)
          next
            assume r: "r = Result 0" and rr: "solver_rep t p (c⦇failed := True⦈)" and dd: "Dead t p" and st: "sstep s1 p {} t"
            have ty: "∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x" by (rule sstep_xloc_ty[OF st xl1])
            show ?thesis
              unfolding r apply simp
              apply runs_to_vcg
              using rr st ty sstep_mono[OF st, of "ptr_span ptr"] by (auto simp: SEARCH_FAIL_def)
          qed
          done
      qed
      done
  qed
  done

lemma sc_reset_spec:
  assumes rep: "solver_rep u p c" and wf: "solver_wf c"
  shows "sc_reset p ∙ u ⦃λr t. sstep u p {} t ∧ (∃c'. solver_rep t p c') ∧
     (r = Exn 0 ∨ (r = Result () ∧ (∃c'. solver_rep t p c' ∧ rs_eff c c')))⦄"
proof -
  let ?U1 = "λv. heap_MsSolver_C_map p (λ_. learntsize_adjust_confl_C_update (λ_. v) (heap_MsSolver_C u p)) u"
  let ?C1 = "λv. c⦇cfg := (cfg c)⦇learntsize_adjust_confl := MsReal_C.bits_C v⦈⦈"
  let ?U2 = "λv w. heap_MsSolver_C_map p (λ_. learntsize_adjust_cnt_C_update (λ_. w) (heap_MsSolver_C (?U1 v) p)) u"
  let ?C2 = "λv w. (?C1 v)⦇ctr := (ctr (?C1 v))⦇learntsize_adjust_cnt := sint w⦈⦈"
  let ?U3 = "λv w x. heap_MsSolver_C_map p (λ_. max_learnts_C_update (λ_. x) (heap_MsSolver_C (?U2 v w) p)) u"
  let ?C3 = "λv w x. (?C2 v w)⦇cfg := (cfg (?C2 v w))⦇max_learnts := MsReal_C.bits_C x⦈⦈"
  have W1: "solver_rep (?U1 v) p (?C1 v) ∧ sstep u p {} (?U1 v)" for v
    using solver_rep_confl_write[OF rep, of v] by simp
  have W2: "solver_rep (?U2 v w) p (?C2 v w) ∧ sstep u p {} (?U2 v w)" for v w
    using solver_rep_cnt_write[OF W1[of v, THEN conjunct1], of "λ_. w"] sstep_trans[OF W1[of v, THEN conjunct2]] by simp
  have W3: "solver_rep (?U3 v w x) p (?C3 v w x) ∧ sstep u p {} (?U3 v w x)" for v w x
    using solver_rep_maxl_write[OF W2[of w v, THEN conjunct1], of x] sstep_trans[OF W2[of w v, THEN conjunct2]] by simp
  have E3: "rs_eff c (?C3 v w x)" if "1 ≤ sint w" for v w x
    unfolding rs_eff_def using that
    by (intro exI[of _ "sint w"] exI[of _ "MsReal_C.bits_C v"] exI[of _ "MsReal_C.bits_C x"] conjI) simp_all
  have PE: "sc_pe p lim r ∙ (?U3 v w x) ⦃λr t. sstep u p {} t ∧ Ex (solver_rep t p) ∧
      (r = Exn 0 ∨ r = Result () ∧ (∃c'. solver_rep t p c' ∧ rs_eff c c'))⦄" if "1 ≤ sint w" for lim r v w x
    apply (rule runs_to_weaken[OF sc_pe_spec[OF W3[THEN conjunct1]]])
    using sstep_trans[OF W3[THEN conjunct2]] E3[OF that] by blast
  show ?thesis
    unfolding sc_reset_fold
    apply runs_to_vcg
    apply (all ‹(solves ‹simp add: SEARCH_FAIL_def›)?›)
    apply (all ‹(solves ‹use W1 W3 E3 in blast›)?›)
    subgoal for v va vaa vaaa vaaaa
      by (rule PE) simp
    subgoal for v va vaa vaaa vaaaa
      using solver_dl_cond(2)[OF W3[of vaaa "MsRealInt_C.value_C va" v, THEN conjunct1]]
        solver_ivec_read[OF W3[of vaaa "MsRealInt_C.value_C va" v, THEN conjunct1], of 0 ITrailLim]
      apply (simp add: dl_def)
      by (metis (no_types) length_0_conv unat_eq_zero)
    subgoal for v va vaa vaaa vaaaa
      by (rule PE) simp
    done
qed

text ‹The tail of the conflict step: ‹--learntsize_adjust_cnt› and, when it
  reaches 0, the adjustment.  Finding S1: the decrement is guarded by
  ‹cnt > INT_MIN›, an explicit precondition here.  After a reset the counter
  is the value of the opaque ‹ms_real_to_int›, about which nothing is known;
  the effect ‹tl_eff› records the exact new value otherwise.›
definition tl_eff :: "cst ⇒ cst ⇒ bool" where
  "tl_eff c c' ⟷ (learntsize_adjust_cnt (ctr c) = 1 ∧ rs_eff c c') ∨
     (learntsize_adjust_cnt (ctr c) ≠ 1 ∧ c' = c⦇ctr := (ctr c)⦇learntsize_adjust_cnt := learntsize_adjust_cnt (ctr c) - 1⦈⦈)"

lemma sint_dec:
  fixes w :: "32 signed word"
  assumes "- (2^31) < sint w"
  shows "sint (w - 1) = sint w - 1"
proof -
  have a: "- (2^31) ≤ sint w - 1" "sint w - 1 < 2^31" using assms sint_lt[of w] by simp_all
  have "sint (w - 1) = signed_take_bit 31 (sint w - sint (1::32 signed word))"
    by (simp add: sint_word_ariths)
  also have "… = sint w - 1" using a by (simp add: signed_take_bit_int_eq_self)
  finally show ?thesis .
qed

lemma rs_eff_ctr: "rs_eff (c⦇ctr := (ctr c)⦇learntsize_adjust_cnt := v⦈⦈) c' ⟹ rs_eff c c'"
  unfolding rs_eff_def by auto

lemma sc_tl_spec:
  assumes rep: "solver_rep u p c" and wf: "solver_wf c" and cok: "- (2^31) < learntsize_adjust_cnt (ctr c)"
  shows "sc_tl p ∙ u ⦃λr t. sstep u p {} t ∧ (∃c'. solver_rep t p c') ∧
     (r = Exn 0 ∨ (r = Exn 1 ∧ (∃c'. solver_rep t p c' ∧ tl_eff c c')))⦄"
proof -
  let ?w = "learntsize_adjust_cnt_C (heap_MsSolver_C u p)"
  have sw: "sint ?w = learntsize_adjust_cnt (ctr c)" by (rule rep_scal_get(1)[OF rep])
  have sd: "sint (?w - 1) = learntsize_adjust_cnt (ctr c) - 1" using sint_dec[of ?w] sw cok by simp
  let ?c1 = "c⦇ctr := (ctr c)⦇learntsize_adjust_cnt := learntsize_adjust_cnt (ctr c) - 1⦈⦈"
  let ?u1 = "heap_MsSolver_C_map p (λ_. learntsize_adjust_cnt_C_update (λa. a - 1) (heap_MsSolver_C u p)) u"
  have W1: "solver_rep ?u1 p ?c1 ∧ sstep u p {} ?u1"
    using solver_rep_cnt_write[OF rep, of "λa. a - 1"] sd by simp
  have sc1: "srch_scal c ?c1" by (simp add: srch_scal_ctr)
  have wf1: "solver_wf ?c1" by (rule srch_scal_wf[OF sc1 wf])
  have z: "(learntsize_adjust_cnt_C (heap_MsSolver_C ?u1 p) = 0) ⟷ learntsize_adjust_cnt (ctr c) = 1"
  proof -
    have "sint (learntsize_adjust_cnt_C (heap_MsSolver_C ?u1 p)) = learntsize_adjust_cnt (ctr c) - 1"
      using rep_scal_get(1)[OF W1[THEN conjunct1]] by simp
    then show ?thesis by (metis eq_iff_diff_eq_0 sint_0 word_sint.Rep_inject)
  qed
  show ?thesis
    unfolding sc_tl_def
    apply runs_to_vcg
    subgoal by (rule solver_rep_valid[OF rep])
    subgoal using sw cok by (simp add: INT_MAX_def)
    subgoal using sint_lt[of ?w] by (simp add: INT_MAX_def)
    subgoal using solver_rep_valid[OF W1[THEN conjunct1]] by simp
    subgoal premises P
      apply (rule runs_to_weaken[OF sc_reset_spec[OF W1[THEN conjunct1] wf1]])
      subgoal for r t
        using sstep_trans[OF W1[THEN conjunct2]] rs_eff_ctr P z
        by (auto simp: tl_eff_def SEARCH_CONTINUE_def)
      done
    subgoal using W1 by blast
    subgoal using W1 z by (auto simp: tl_eff_def SEARCH_CONTINUE_def)
    subgoal using W1 z by (auto simp: tl_eff_def SEARCH_CONTINUE_def)
    done
qed

section ‹Enqueue of the asserting literal, decays, tail (lines 2244-2265)›

text ‹Effect of the scalar part after the enqueue: decays, learnt-size
  adjustment.  Only statistics and float settings change.›
definition sc_eff :: "cst ⇒ cst ⇒ bool" where
  "sc_eff c1 c' ⟷ srch_scal c1 c' ∧ confl c' = confl c1 ∧ rnd_pol (cfg c') = rnd_pol (cfg c1) ∧
     verbosity (cfg c') = verbosity (cfg c1) ∧
     (learntsize_adjust_cnt (ctr c1) ≠ 1 ⟶ learntsize_adjust_cnt (ctr c') = learntsize_adjust_cnt (ctr c1) - 1) ∧
     (learntsize_adjust_cnt (ctr c1) = 1 ⟶ 1 ≤ learntsize_adjust_cnt (ctr c'))"

lemma sc_eff_SL: "SL F0 A c1 ⟹ sc_eff c1 c' ⟹ SL F0 A c'"
  using srch_conflict_tail by (auto simp: sc_eff_def)

lemma sc_eff_of:
  assumes te: "tl_eff (clause_decay (decay c1 vi) ci) c'"
  shows "sc_eff c1 c'"
proof -
  let ?c2 = "clause_decay (decay c1 vi) ci"
  have cc: "ctr ?c2 = ctr c1" "confl ?c2 = confl c1" "rnd_pol (cfg ?c2) = rnd_pol (cfg c1)"
    "verbosity (cfg ?c2) = verbosity (cfg c1)" by (simp_all add: decay_def clause_decay_def)
  have s12: "srch_scal c1 ?c2" unfolding srch_scal_def
    by (intro conjI exI[of _ "ctr c1"] exI[of _ "cfg ?c2"] exI[of _ "confl c1"] exI[of _ "model c1"])
       (simp_all add: decay_def clause_decay_def)
  from te show ?thesis unfolding tl_eff_def
  proof (elim disjE conjE)
    assume k: "learntsize_adjust_cnt (ctr ?c2) = 1" and rs: "rs_eff ?c2 c'"
    from rs obtain v w1 w2 where v: "1 ≤ v" and e: "c' = ?c2⦇ctr := (ctr ?c2)⦇learntsize_adjust_cnt := v⦈,
        cfg := (cfg ?c2)⦇learntsize_adjust_confl := w1, max_learnts := w2⦈⦈"
      unfolding rs_eff_def by blast
    have "srch_scal ?c2 c'" unfolding srch_scal_def e
      by (intro conjI exI[of _ "(ctr ?c2)⦇learntsize_adjust_cnt := v⦈"]
          exI[of _ "(cfg ?c2)⦇learntsize_adjust_confl := w1, max_learnts := w2⦈"]
          exI[of _ "confl ?c2"] exI[of _ "model ?c2"]) simp_all
    then have "srch_scal c1 c'" using srch_scal_trans[OF s12] by blast
    then show ?thesis using k v e cc by (simp add: sc_eff_def)
  next
    assume k: "learntsize_adjust_cnt (ctr ?c2) ≠ 1"
      and e: "c' = ?c2⦇ctr := (ctr ?c2)⦇learntsize_adjust_cnt := learntsize_adjust_cnt (ctr ?c2) - 1⦈⦈"
    have "srch_scal ?c2 c'" unfolding e by (simp add: srch_scal_ctr)
    then have "srch_scal c1 c'" using srch_scal_trans[OF s12] by blast
    then show ?thesis using k e cc by (simp add: sc_eff_def)
  qed
qed

lemma sc_enq_spec:
  assumes rep: "solver_rep u p c" and ir: "irep u lvp Kl" and kn: "Kl ≠ []"
    and vr: "IS_VALID(32 word) u rp" and rv: "heap_w32 u rp = r"
    and lr: "length (rsn c) = nv c" "length (lvl c) = nv c" and aw: "arena_wf (ar c)" and d: "dl c < 2^31"
    and sl: "SL F0 A (enq c (hd Kl) r)" and cok: "- (2^31) < learntsize_adjust_cnt (ctr c)"
  shows "sc_enq p lvp rp ∙ u ⦃λres t. sstep u p {} t ∧ (∃c'. solver_rep t p c') ∧
     (res = Exn 0 ∨ (res = Exn 1 ∧ (∃c'. solver_rep t p c' ∧ sc_eff (enq c (hd Kl) r) c')))⦄"
proof -
  note R = irep_rep[OF ir]
  have rg: "irange Kl" using ir by (simp add: irep_def)
  have k0: "0 < length Kl" using kn by simp
  have cv: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (ldata u lvp))"
  proof -
    have "0 < unat (MsIntVec_C.capacity_C (heap_MsIntVec_C u lvp))" using int.rep_cap[OF R] k0 by (metis length_map order.strict_trans2)
    then show ?thesis using int.rep_cell_valid[OF R, of 0] by simp
  qed
  have hk: "sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (ldata u lvp))) = hd Kl"
  proof -
    have "heap_w32 u (PTR_COERCE(32 signed word → 32 word) (ldata u lvp)) = word_of_int (Kl ! 0)"
      using int.rep_cell_val[OF R, of 0] k0 by simp
    moreover have "- (2^31) ≤ Kl ! 0" "Kl ! 0 < 2^31" using rg k0 by (auto simp: irange_def)
    ultimately show ?thesis using hd_conv_nth[OF kn] by (simp add: sint_of_int_eq)
  qed
  have hb: "- 2147483648 ≤ hd Kl" "hd Kl ≤ 2147483647" using rg hd_in_set[OF kn] by (auto simp: irange_def)
  have lf: "lit_of (ms_lit_from_int' (hd Kl)) = hd Kl" by (rule ms_lit_from_int'_spec[OF hb])
  note S = SLD[OF sl]
  have nf: "¬ failed (enq c (hd Kl) r)" by (rule wf_not_failed[OF S(1)])
  show ?thesis
    unfolding sc_enq_def
    apply runs_to_vcg
    subgoal using int.rep_valid[OF R] .
    subgoal by (rule cv)
    subgoal by (rule vr)
    apply (simp only: hk rv)
    apply (rule runs_to_weaken[OF ms_solver_unchecked_enqueue'_spec[OF rep lr aw d]])
    subgoal for res t1
    proof (cases "uenq_ok c (ms_lit_from_int' (hd Kl)) r")
      case False
      assume P: "sstep u p {} t1 ∧ (if uenq_ok c (ms_lit_from_int' (hd Kl)) r then res = Result 1 ∧
                 solver_rep t1 p (enq c (lit_of (ms_lit_from_int' (hd Kl))) r) else res = Result 0 ∧ Dead t1 p)"
      have rr: "res = Result 0" and dd: "Dead t1 p" and st1: "sstep u p {} t1" using P False by simp_all
      show ?thesis
        unfolding rr apply simp
        apply runs_to_vcg
        using dd st1 by (auto simp: Dead_def SEARCH_FAIL_def)
    next
      case True
      assume P: "sstep u p {} t1 ∧ (if uenq_ok c (ms_lit_from_int' (hd Kl)) r then res = Result 1 ∧
                 solver_rep t1 p (enq c (lit_of (ms_lit_from_int' (hd Kl))) r) else res = Result 0 ∧ Dead t1 p)"
      let ?c1 = "enq c (hd Kl) r"
      have r1: "solver_rep t1 p ?c1" and st1: "sstep u p {} t1" and rr: "res = Result 1" using P True lf by simp_all
      show ?thesis
        unfolding rr apply simp
        apply runs_to_vcg
        apply (rule runs_to_weaken[OF ms_solver_var_decay'_spec[OF r1]])
        subgoal for res2 t2
        proof -
          assume P2: "if failed ?c1 then res2 = Result 0 ∧ t2 = t1
             else res2 = Result 1 ∧ (∃vi. solver_rep t2 p (decay ?c1 vi)) ∧ sstep t1 p {} t2"
          obtain vi where r2: "solver_rep t2 p (decay ?c1 vi)" and st2: "sstep t1 p {} t2" and rr2: "res2 = Result 1"
            using P2 nf by auto
          have wf2: "solver_wf (decay ?c1 vi)" by (rule decay_wf[OF S(1)])
          have nf2: "¬ failed (decay ?c1 vi)" by (rule wf_not_failed[OF wf2])
          show ?thesis
            unfolding rr2 apply simp
            apply runs_to_vcg
            apply (rule runs_to_weaken[OF ms_solver_clause_decay'_spec[OF r2]])
            subgoal for res3 t3
            proof -
              assume P3: "if failed (decay ?c1 vi) then res3 = Result 0 ∧ t3 = t2
                 else res3 = Result 1 ∧ (∃ci. solver_rep t3 p (clause_decay (decay ?c1 vi) ci)) ∧ sstep t2 p {} t3"
              obtain ci where r3: "solver_rep t3 p (clause_decay (decay ?c1 vi) ci)" and st3: "sstep t2 p {} t3"
                and rr3: "res3 = Result 1" using P3 nf2 by auto
              have wf3: "solver_wf (clause_decay (decay ?c1 vi) ci)" by (rule clause_decay_wf[OF wf2])
              have ck: "learntsize_adjust_cnt (ctr (clause_decay (decay ?c1 vi) ci)) = learntsize_adjust_cnt (ctr c)"
                by (simp add: clause_decay_def decay_def enq_def)
              have st03: "sstep u p {} t3" using sstep_trans[OF st1 sstep_trans[OF st2 st3]] .
              show ?thesis
                unfolding rr3 apply simp
                apply (rule runs_to_weaken[OF sc_tl_spec[OF r3 wf3]])
                subgoal using cok ck by simp
                subgoal for res4 t4
                  using sstep_trans[OF st03] sc_eff_of[of ?c1 vi ci] by blast
                done
            qed
            done
        qed
        done
    qed
    done
qed

section ‹A learnt clause of length ‹≥ 2› (lines 2237-2243)›

lemma w32_keep:
  assumes "sstep u p {} t" "xloc u p (ptr_span q)"
  shows "heap_w32 t q = heap_w32 u q ∧ (∀x∈ptr_span q. heap_typing t x = heap_typing u x)"
proof -
  obtain A where A: "lframe A u t" "ptr_span q ∩ A ⊆ {}" using sstep_lframe_xloc[OF assms] by blast
  then have "heap_w32 t q = heap_w32 u q" unfolding lframe_def heaps_agree_def by auto
  moreover have "∀x∈ptr_span q. heap_typing t x = heap_typing u x" by (rule sstep_xloc_ty[OF assms])
  ultimately show ?thesis by simp
qed

definition lg_state :: "cst ⇒ int list ⇒ arena_abs ⇒ 64 word ⇒ cst" where
  "lg_state c1 Kl A'' ci = clause_bump (attach_eff (srch_push c1 (aalloc (ar c1) Kl True) (of_nat (length (a_slots (ar c1)))))
                                       (of_nat (length (a_slots (ar c1))))) A'' ci"

lemma sc_long_spec:
  assumes rep: "solver_rep u p c1" and ir: "irep u lvp Kl" and two: "2 ≤ length Kl"
    and vr: "IS_VALID(32 word) u rp" and rv: "root_ptr_valid (heap_typing u) rp"
    and xr: "xloc u p (ptr_span rp)" and aw: "arena_wf (ar c1)"
    and ap: "⋀A' r. Search_Steps.alloc_ok (ar c1) A' r Kl ⟹ attach_pre (srch_push c1 A' r) r"
  shows "sc_long p lvp rp ∙ u ⦃λres t. sstep u p (ptr_span rp) t ∧ (∀x∈ptr_span rp. heap_typing t x = heap_typing u x) ∧
     (∃c'. solver_rep t p c') ∧
     (res = Exn 0 ∨ (res = Result () ∧ heap_w32 t rp = of_nat (length (a_slots (ar c1))) ∧ Arena.alloc_ok (ar c1) Kl True ∧
        (∃A'' ci. act_equiv (ar (attach_eff (srch_push c1 (aalloc (ar c1) Kl True) (of_nat (length (a_slots (ar c1)))))
                                             (of_nat (length (a_slots (ar c1)))))) A'' ∧
                  solver_rep t p (lg_state c1 Kl A'' ci))))⦄"
proof -
  note R = irep_rep[OF ir]
  have rg: "irange Kl" using ir by (simp add: irep_def)
  have ms: "map sint (map word_of_int Kl :: 32 word list) = Kl"
    using rg by (simp add: irange_def sint_wi comp_def map_idI)
  have sz: "MsIntVec_C.size_C (heap_MsIntVec_C u lvp) ≠ 1" "¬ MsIntVec_C.size_C (heap_MsIntVec_C u lvp) < 2"
  proof -
    have l: "unat (MsIntVec_C.size_C (heap_MsIntVec_C u lvp)) = length Kl" using int.rep_len[OF R] by simp
    show "MsIntVec_C.size_C (heap_MsIntVec_C u lvp) ≠ 1" using l two by (auto simp: unat_eq_1)
    show "¬ MsIntVec_C.size_C (heap_MsIntVec_C u lvp) < 2" using l two by (simp add: word_less_nat_alt)
  qed
  have dr: "ptr_span rp ∩ sfp u p = {}" using xr by (auto simp: xloc_def)
  let ?r = "of_nat (length (a_slots (ar c1))) :: 32 word"
  let ?A' = "aalloc (ar c1) Kl True"
  let ?c2 = "srch_push c1 ?A' ?r"
  let ?c3 = "attach_eff ?c2 ?r"
  show ?thesis
    unfolding sc_long_def
    apply runs_to_vcg
    using sz apply simp_all
    apply (rule runs_to_weaken[OF ms_arena_alloc'_solver[OF rep R vr dr]])
    subgoal for res t1
    proof (elim disjE conjE)
      assume rr: "res = Result 1" and ok: "Arena.alloc_ok (ar c1) (map sint (map word_of_int Kl :: 32 word list)) ((1::8 word) ≠ 0)"
        and r1: "solver_rep t1 p (c1⦇ar := aalloc (ar c1) (map sint (map word_of_int Kl :: 32 word list)) ((1::8 word) ≠ 0)⦈)"
        and hv: "heap_w32 t1 rp = of_nat (length (a_slots (ar c1)))" and ty1: "∀x∈ptr_span rp. heap_typing t1 x = heap_typing u x"
        and st1: "sstep u p (ptr_span rp) t1"
      have ok': "Arena.alloc_ok (ar c1) Kl True" using ok ms by simp
      have r1': "solver_rep t1 p (c1⦇ar := ?A'⦈)" using r1 ms by simp
      have al: "Search_Steps.alloc_ok (ar c1) ?A' ?r Kl" by (rule srch_alloc_aalloc[OF aw ok'])
      note apre = ap[OF al]
      have xr1: "xloc t1 p (ptr_span rp)" by (rule xloc_step[OF st1 xr ty1])
      have VR: "IS_VALID(32 word) t rp" if "∀x∈ptr_span rp. heap_typing t x = heap_typing u x" for t
        using core.root_ptr_valid_ptr_valid[OF root_ptr_valid_cong[OF rv]] that by simp
      note XR = xloc_step[OF _ xr1]
      show ?thesis
        unfolding rr apply simp
        apply runs_to_vcg
        subgoal by (rule VR[OF ty1])
        apply (simp only: hv)
        apply (rule runs_to_weaken[OF ms_cref_vec_push'_solver[OF r1', of CLearnts, unfolded cvname.simps]])
        subgoal for res2 t2
        proof (elim disjE conjE)
          assume rr2: "res2 = Result 1" and r2: "solver_rep t2 p (cupd CLearnts (λxs. xs @ [?r]) (c1⦇ar := ?A'⦈))"
            and st2: "sstep t1 p {} t2"
          have e2: "cupd CLearnts (λxs. xs @ [?r]) (c1⦇ar := ?A'⦈) = ?c2" by (simp add: srch_push_def)
          have r2': "solver_rep t2 p ?c2" using r2 e2 by simp
          note K2 = w32_keep[OF st2 xr1]
          have ty2: "∀x∈ptr_span rp. heap_typing t2 x = heap_typing u x" using K2 ty1 by simp
          have xr2: "xloc t2 p (ptr_span rp)" by (rule xloc_step[OF st2 xr1]) (use K2 in simp)
          have L2: "sstep u p (ptr_span rp) t2 ∧ (∀x∈ptr_span rp. heap_typing t2 x = heap_typing u x)"
            by (rule lst_trans0[OF st1 ty1 xr st2])
          show ?thesis
            unfolding rr2 apply simp
            apply runs_to_vcg
            subgoal by (rule VR[OF ty2])
            apply (simp only: conjunct1[OF K2] hv)
            apply (rule runs_to_weaken[OF ms_solver_attach_clause'_wf[OF r2' apre]])
            subgoal for res3 t3
            proof (elim disjE conjE)
              assume rr3: "res3 = Result 1" and r3: "solver_rep t3 p ?c3" and m3: "solver_wf_m7 ?c3"
                and st3: "sstep t2 p {} t3"
              note K3 = w32_keep[OF st3 xr2]
              have ty3: "∀x∈ptr_span rp. heap_typing t3 x = heap_typing u x" using K3 ty2 by simp
              have xr3: "xloc t3 p (ptr_span rp)" by (rule xloc_step[OF st3 xr2]) (use K3 in simp)
              have L3: "sstep u p (ptr_span rp) t3 ∧ (∀x∈ptr_span rp. heap_typing t3 x = heap_typing u x)"
                by (rule lst_trans0[OF L2[THEN conjunct1] L2[THEN conjunct2] xr st3])
              have aw3: "arena_wf (ar ?c3)" using solver_wf_m7D(6)[OF m3] by (simp add: W5_def)
              show ?thesis
                unfolding rr3 apply simp
                apply runs_to_vcg
                subgoal by (rule VR[OF ty3])
                apply (simp only: conjunct1[OF K3] conjunct1[OF K2] hv)
                apply (rule runs_to_weaken[OF ms_solver_clause_bump'_spec[OF r3 aw3]])
                subgoal for res4 t4
                proof (cases "cb_bad ?c3 ?r")
                  case True
                  assume P4: "if cb_bad ?c3 ?r then res4 = Result 0 ∧ Dead t4 p ∧ solver_rep t4 p (?c3⦇failed := True⦈) ∧ sstep t3 p {} t4
                    else (res4 = Result 1 ∧ (∃A ci. act_equiv (ar ?c3) A ∧ solver_rep t4 p (clause_bump ?c3 A ci)) ∧ sstep t3 p {} t4) ∨
                         (res4 = Result 0 ∧ ¬ lrn_act_ok ?c3 ∧ Dead t4 p ∧ sstep t3 p {} t4)"
                  have rr4: "res4 = Result 0" and r4: "solver_rep t4 p (?c3⦇failed := True⦈)" and st4: "sstep t3 p {} t4"
                    using P4 True by simp_all
                  have L4: "sstep u p (ptr_span rp) t4 ∧ (∀x∈ptr_span rp. heap_typing t4 x = heap_typing u x)"
                    by (rule lst_trans0[OF L3[THEN conjunct1] L3[THEN conjunct2] xr st4])
                  show ?thesis unfolding rr4 apply simp apply runs_to_vcg using L4 r4 by (auto simp: SEARCH_FAIL_def)
                next
                  case False
                  assume P4: "if cb_bad ?c3 ?r then res4 = Result 0 ∧ Dead t4 p ∧ solver_rep t4 p (?c3⦇failed := True⦈) ∧ sstep t3 p {} t4
                    else (res4 = Result 1 ∧ (∃A ci. act_equiv (ar ?c3) A ∧ solver_rep t4 p (clause_bump ?c3 A ci)) ∧ sstep t3 p {} t4) ∨
                         (res4 = Result 0 ∧ ¬ lrn_act_ok ?c3 ∧ Dead t4 p ∧ sstep t3 p {} t4)"
                  have st4: "sstep t3 p {} t4" using P4 False by auto
                  note K4 = w32_keep[OF st4 xr3]
                  have L4: "sstep u p (ptr_span rp) t4 ∧ (∀x∈ptr_span rp. heap_typing t4 x = heap_typing u x)"
                    by (rule lst_trans0[OF L3[THEN conjunct1] L3[THEN conjunct2] xr st4])
                  have hv4: "heap_w32 t4 rp = ?r" using K4 K3 K2 hv by simp
                  from P4[unfolded if_not_P[OF False]] show ?thesis
                  proof (elim disjE conjE exE)
                    fix A ci assume rr4: "res4 = Result 1" and ae: "act_equiv (ar ?c3) A" and r4: "solver_rep t4 p (clause_bump ?c3 A ci)"
                    show ?thesis unfolding rr4 apply simp apply runs_to_vcg
                      using L4 hv4 ae r4 ok' by (auto simp: lg_state_def)
                  next
                    assume rr4: "res4 = Result 0" and dd: "Dead t4 p"
                    show ?thesis unfolding rr4 apply simp apply runs_to_vcg
                      using L4 dd by (auto simp: SEARCH_FAIL_def Dead_def)
                  qed
                qed
                done
            next
              assume rr3: "res3 = Result 0" and dd: "Dead t3 p" and st3: "sstep t2 p {} t3"
              have L3: "sstep u p (ptr_span rp) t3 ∧ (∀x∈ptr_span rp. heap_typing t3 x = heap_typing u x)"
                by (rule lst_trans0[OF L2[THEN conjunct1] L2[THEN conjunct2] xr st3])
              show ?thesis unfolding rr3 apply simp apply runs_to_vcg
                using L3 dd by (auto simp: SEARCH_FAIL_def Dead_def)
            qed
            done
        next
          assume rr2: "res2 = Result 0" and tt: "t2 = t1"
          show ?thesis unfolding rr2 tt apply simp apply runs_to_vcg
            using st1 ty1 r1' by (auto simp: SEARCH_FAIL_def)
        qed
        done
    next
      assume "res = Result 0" "solver_rep t1 p c1" "sfp t1 p = sfp u p" "∃B. lframe B u t1 ∧ sfresh u {} B" "sstep u p {} t1"
      then show ?thesis
        apply simp apply runs_to_vcg
        using sstep_xloc_ty[of u p t1 "ptr_span rp"] xr sstep_mono[of u p "{}" t1 "ptr_span rp"]
        by (auto simp: SEARCH_FAIL_def)
    qed
    done
qed

section ‹The reason cell body (lines 2236-2265)›

lemma lg_state_sel:
  "tlim (enq (lg_state c1 Kl A'' ci) l r) = tlim c1"
  "rnd_pol (cfg (enq (lg_state c1 Kl A'' ci) l r)) = rnd_pol (cfg c1)"
  "learntsize_adjust_cnt (ctr (enq (lg_state c1 Kl A'' ci) l r)) = learntsize_adjust_cnt (ctr c1)"
  "hooks (enq (lg_state c1 Kl A'' ci) l r) = hooks c1"
  "length (trail c1) ≤ length (trail (enq (lg_state c1 Kl A'' ci) l r))"
  by (simp_all add: lg_state_def enq_def clause_bump_def srch_push_def attach_ctr attach_eff_def Let_def)

lemma SL_enq_pre:
  assumes "SL F0 A (enq c l r)"
  shows "length (rsn c) = nv c" "length (lvl c) = nv c" "arena_wf (ar c)" "dl c < 2^31"
proof -
  note W = solver_wfD[OF SLD(1)[OF assms]]
  show "length (rsn c) = nv c" "length (lvl c) = nv c" using W(1) by (simp_all add: W0_def enq_def)
  show "arena_wf (ar c)" using W(6) by (simp add: W5_def enq_def)
  show "dl c < 2^31" using W(1) by (simp add: W0_def enq_def dl_def ms_int_max_def)
qed

lemma rs_fin:
  assumes r: "r = Exn 0 ∨ (r = Exn 1 ∧ (∃c'. solver_rep t p c' ∧ sc_eff e c'))"
    and e: "SL F0 A e" "tlim e = tlim c1" "rnd_pol (cfg e) = rnd_pol (cfg c1)"
      "learntsize_adjust_cnt (ctr e) = learntsize_adjust_cnt (ctr c1)"
      "hooks e = hooks c1" "length (trail c1) ≤ length (trail e)"
    and f: "sstep u p X t" "∀x∈X. heap_typing t x = heap_typing u x" "∃c'. solver_rep t p c'"
  shows "(∀v. r ≠ Result v) ∧
    (∀v. r = Exn v ⟶ sstep u p X t ∧ (∀x∈X. heap_typing t x = heap_typing u x) ∧ Ex (solver_rep t p) ∧
       (v = 0 ∨ v = 1 ∧ (∃e c'. solver_rep t p c' ∧ SL F0 A e ∧ sc_eff e c' ∧ tlim e = tlim c1 ∧
          rnd_pol (cfg e) = rnd_pol (cfg c1) ∧ learntsize_adjust_cnt (ctr e) = learntsize_adjust_cnt (ctr c1) ∧
          hooks e = hooks c1 ∧ length (trail c1) ≤ length (trail e))))"
  using r
proof (elim disjE conjE exE)
  assume "r = Exn 0" then show ?thesis using f by simp
next
  fix c' assume "r = Exn 1" "solver_rep t p c'" "sc_eff e c'"
  then show ?thesis using f e by simp blast
qed

lemma sc_rs_spec:
  assumes rep: "solver_rep u p c1" and ir: "irep u lvp Kl" and ls: "lsep u p lvp" and kn: "Kl ≠ []"
    and vr: "IS_VALID(32 word) u rp" and rv: "root_ptr_valid (heap_typing u) rp" and xr: "xloc u p (ptr_span rp)"
    and dj: "ptr_span rp ∩ int.fp u lvp = {}" and r0: "heap_w32 u rp = 0xFFFFFFFF"
    and cp: "0 < learntsize_adjust_cnt (ctr c1)"
    and U: "length Kl = 1 ⟹ SL F0 A (enq c1 (hd Kl) cref_undef)"
    and Lg: "length Kl ≠ 1 ⟹ 2 ≤ length Kl ∧ arena_wf (ar c1) ∧
              (∀A' r. Search_Steps.alloc_ok (ar c1) A' r Kl ⟶ attach_pre (srch_push c1 A' r) r) ∧
              (∀A'' ci. Search_Steps.alloc_ok (ar c1) (aalloc (ar c1) Kl True) (of_nat (length (a_slots (ar c1)))) Kl ⟶
                        act_equiv (ar (attach_eff (srch_push c1 (aalloc (ar c1) Kl True) (of_nat (length (a_slots (ar c1)))))
                                             (of_nat (length (a_slots (ar c1)))))) A'' ⟶
                        SL F0 A (enq (lg_state c1 Kl A'' ci) (hd Kl) (of_nat (length (a_slots (ar c1))))))"
  shows "sc_rs p lvp rp ∙ u ⦃λr t. sstep u p (ptr_span rp) t ∧ (∀x∈ptr_span rp. heap_typing t x = heap_typing u x) ∧
     (∃c'. solver_rep t p c') ∧
     (r = Result 0 ∨ (r = Result 1 ∧ (∃e c'. solver_rep t p c' ∧ SL F0 A e ∧ sc_eff e c' ∧ tlim e = tlim c1 ∧
         rnd_pol (cfg e) = rnd_pol (cfg c1) ∧ learntsize_adjust_cnt (ctr e) = learntsize_adjust_cnt (ctr c1) ∧
         hooks e = hooks c1 ∧ length (trail c1) ≤ length (trail e))))⦄"
proof -
  note R = irep_rep[OF ir]
  have cok: "- (2^31) < learntsize_adjust_cnt (ctr c1)" using cp by simp
  have lenK: "unat (MsIntVec_C.size_C (heap_MsIntVec_C u lvp)) = length Kl" using int.rep_len[OF R] by simp
  have FIN: "sstep u p (ptr_span rp) t ∧ (∀x∈ptr_span rp. heap_typing t x = heap_typing u x)"
    if "sstep u p (ptr_span rp) t1" "∀x∈ptr_span rp. heap_typing t1 x = heap_typing u x" "sstep t1 p {} t" for t1 t
    by (rule lst_trans0[OF that(1,2) xr that(3)])
  show ?thesis
  proof (cases "length Kl = 1")
    case True
    have sz1: "MsIntVec_C.size_C (heap_MsIntVec_C u lvp) = 1" using lenK True by (simp add: unat_eq_1)
    have sl: "SL F0 A (enq c1 (hd Kl) 0xFFFFFFFF)" using U[OF True] by (simp add: cref_undef_def)
    note E = SL_enq_pre[OF sl]
    show ?thesis
      unfolding sc_rs_def sc_long_def
      apply runs_to_vcg
      subgoal using int.rep_valid[OF R] .
      using sz1 apply simp_all
      apply (rule runs_to_weaken[OF sc_enq_spec[OF rep ir kn vr r0 E sl cok]])
      subgoal premises P for r t
      proof -
        have F: "sstep u p (ptr_span rp) t ∧ (∀x∈ptr_span rp. heap_typing t x = heap_typing u x)"
          using FIN[OF sstep_refl _, of t] P by simp
        have e: "tlim (enq c1 (hd Kl) 0xFFFFFFFF) = tlim c1" "rnd_pol (cfg (enq c1 (hd Kl) 0xFFFFFFFF)) = rnd_pol (cfg c1)"
          "learntsize_adjust_cnt (ctr (enq c1 (hd Kl) 0xFFFFFFFF)) = learntsize_adjust_cnt (ctr c1)"
          "hooks (enq c1 (hd Kl) 0xFFFFFFFF) = hooks c1" "length (trail c1) ≤ length (trail (enq c1 (hd Kl) 0xFFFFFFFF))"
          by (simp_all add: enq_def)
        have R: "r = Exn 0 ∨ (r = Exn 1 ∧ (∃c'. solver_rep t p c' ∧ sc_eff (enq c1 (hd Kl) 0xFFFFFFFF) c'))"
          and ex: "∃c'. solver_rep t p c'" using P by blast+
        show ?thesis using rs_fin[OF R sl e F[THEN conjunct1] F[THEN conjunct2] ex] by simp
      qed
      done
  next
    case False
    obtain two: "2 ≤ length Kl" and aw: "arena_wf (ar c1)"
      and ap: "⋀A' r. Search_Steps.alloc_ok (ar c1) A' r Kl ⟹ attach_pre (srch_push c1 A' r) r"
      and sls: "⋀A'' ci. Search_Steps.alloc_ok (ar c1) (aalloc (ar c1) Kl True) (of_nat (length (a_slots (ar c1)))) Kl ⟹
                        act_equiv (ar (attach_eff (srch_push c1 (aalloc (ar c1) Kl True) (of_nat (length (a_slots (ar c1)))))
                                             (of_nat (length (a_slots (ar c1)))))) A'' ⟹
                        SL F0 A (enq (lg_state c1 Kl A'' ci) (hd Kl) (of_nat (length (a_slots (ar c1)))))"
      using Lg[OF False] by blast
    show ?thesis
      unfolding sc_rs_def
      apply runs_to_vcg
      subgoal using int.rep_valid[OF R] .
      apply (rule runs_to_weaken[OF sc_long_spec[OF rep ir two vr rv xr aw]])
      subgoal using ap by blast
      subgoal for r1 t1
      proof (elim conjE disjE)
        assume st1: "sstep u p (ptr_span rp) t1" and ty1: "∀x∈ptr_span rp. heap_typing t1 x = heap_typing u x"
          and ex1: "∃c'. solver_rep t1 p c'" and rr: "r1 = Exn 0"
        show ?thesis using st1 ty1 ex1 rr by simp
      next
        assume st1: "sstep u p (ptr_span rp) t1" and ty1: "∀x∈ptr_span rp. heap_typing t1 x = heap_typing u x"
          and rr: "r1 = Result ()" and hv: "heap_w32 t1 rp = of_nat (length (a_slots (ar c1)))"
          and okA: "Arena.alloc_ok (ar c1) Kl True"
          and EX: "∃A'' ci. act_equiv (ar (attach_eff (srch_push c1 (aalloc (ar c1) Kl True) (of_nat (length (a_slots (ar c1)))))
                                             (of_nat (length (a_slots (ar c1)))))) A'' ∧ solver_rep t1 p (lg_state c1 Kl A'' ci)"
        obtain A'' ci where ae: "act_equiv (ar (attach_eff (srch_push c1 (aalloc (ar c1) Kl True) (of_nat (length (a_slots (ar c1)))))
                                             (of_nat (length (a_slots (ar c1)))))) A''"
          and r1: "solver_rep t1 p (lg_state c1 Kl A'' ci)" using EX by blast
        let ?l = "lg_state c1 Kl A'' ci" and ?r = "of_nat (length (a_slots (ar c1))) :: 32 word"
        note sl = sls[OF srch_alloc_aalloc[OF aw okA] ae, of ci]
        note E = SL_enq_pre[OF sl]
        have st1': "sstep t1 p {} t1" by simp
        note SA = sstep_astep[OF rep ir ls st1 dj]
        have vr1: "IS_VALID(32 word) t1 rp"
          using core.root_ptr_valid_ptr_valid[OF root_ptr_valid_cong[OF rv]] ty1 by simp
        have ck: "- (2^31) < learntsize_adjust_cnt (ctr ?l)"
          using lg_state_sel(3)[of c1 Kl A'' ci "hd Kl" ?r] cok by (simp add: enq_def)
        show ?thesis
          unfolding rr apply simp
          apply (rule runs_to_weaken[OF sc_enq_spec[OF r1 SA[THEN conjunct1] kn vr1 hv E sl ck]])
          subgoal premises P for r t
          proof -
            have R: "r = Exn 0 ∨ (r = Exn 1 ∧ (∃c'. solver_rep t p c' ∧ sc_eff (enq ?l (hd Kl) ?r) c'))"
              and ex: "∃c'. solver_rep t p c'" and st: "sstep t1 p {} t" using P by blast+
            note F = FIN[OF st1 ty1 st]
            show ?thesis using rs_fin[OF R sl lg_state_sel F[THEN conjunct1] F[THEN conjunct2] ex] by simp
          qed
          done
      qed
      done
  qed
qed

section ‹Inside the backjump cell›

text ‹‹w32_stack_wrapV› (Maintain2) with the initial cell value exposed.›
lemma w32_stack_wrapH:
  assumes rep: "solver_rep s p cs"
    and al: "(ptr, d) ∈ stack_allocs 1 S TYPE(32 word) (heap_typing s)"
    and body: "⋀s1. solver_rep s1 p cs ⟹ sfp s1 p = sfp s p ⟹ IS_VALID(32 word) s1 ptr ⟹ root_ptr_valid (heap_typing s1) ptr ⟹
                sloc s1 p (ptr_span ptr) ⟹ lframe (ptr_span ptr) s s1 ⟹ ptr_span ptr ⊆ stack_free (heap_typing s) ⟹
                heap_w32 s1 ptr = vs ! 0 ⟹
        f ∙ s1 ⦃λr t. sstep s1 p (ptr_span ptr ∪ Y) t ∧ (∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧
                     (∃cs'. solver_rep t p cs') ∧ R r t⦄"
    and Rst: "⋀r t. R r t ⟹ ptr_span ptr ∩ sfp t p = {} ⟹ lframe (ptr_span ptr) t (heap_w32.stack_ptr_release 1 ptr t) ⟹
                     R r (heap_w32.stack_ptr_release 1 ptr t)"
  shows "f ∙ (heap_w32.stack_ptr_acquire 1 vs ptr d s) ⦃λr t. (∀i<1. root_ptr_valid (heap_typing t) (ptr +⇩p int i)) ∧
           sstep s p Y (heap_w32.stack_ptr_release 1 ptr t) ∧ R r (heap_w32.stack_ptr_release 1 ptr t)⦄"
proof -
  let ?s1 = "heap_w32.stack_ptr_acquire 1 vs ptr d s"
  note sfa = stack_alloc_facts[OF al]
  have fr1: "lframe (ptr_span ptr) s ?s1" and ty1: "heap_typing ?s1 = d"
    using w32_stack_acquire[OF al, of vs] by simp_all
  have dj0: "ptr_span ptr ∩ sfp s p = {}" using solver_rep_stack_disj[OF rep] sfa(2) by blast
  have r1: "solver_rep ?s1 p cs ∧ sfp ?s1 p = sfp s p" by (rule solver_rep_frame[OF rep fr1 dj0])
  have v1: "IS_VALID(32 word) ?s1 ptr" using core.root_ptr_valid_ptr_valid[OF sfa(3)] ty1 by simp
  have nsf: "ptr_span ptr ∩ stack_free d = {}" by (rule root_valid_not_stack_free[OF sfa(3)]) simp
  have tyd: "∀x∈ptr_span ptr. fst (d x)" using root_ptr_valid_typed[OF sfa(3)] by blast
  have sf0: "sfresh s (sfp s p) (ptr_span ptr)" using sfa(2) by (auto simp: sfresh_def)
  have xl1: "sloc ?s1 p (ptr_span ptr)" unfolding sloc_def ty1 using tyd nsf dj0 r1 by (auto simp: disjoint_iff)
  have sfs: "ptr_span ptr ⊆ stack_free (heap_typing s)" using sfa(2) by blast
  have rv1: "root_ptr_valid (heap_typing ?s1) ptr" using sfa(3) ty1 by simp
  have hv: "heap_w32 ?s1 ptr = vs ! 0" by (simp add: heap_w32.stack_ptr_acquire_def)
  show ?thesis
  proof (rule runs_to_weaken[OF body[OF r1[THEN conjunct1] r1[THEN conjunct2] v1 rv1 xl1 fr1 sfs hv]])
    fix r t
    assume P: "sstep ?s1 p (ptr_span ptr ∪ Y) t ∧ (∀x∈ptr_span ptr. heap_typing t x = heap_typing ?s1 x) ∧
               (∃cs'. solver_rep t p cs') ∧ R r t"
    obtain B where b: "sfresh ?s1 (sfp ?s1 p) B" "lframe (sfp ?s1 p ∪ B ∪ (ptr_span ptr ∪ Y)) ?s1 t"
        "sfp t p ⊆ sfp ?s1 p ∪ B"
      using P by (auto simp: sstep_def)
    obtain cs' where rt: "solver_rep t p cs'" using P by blast
    have Bdj: "B ∩ ptr_span ptr = {}"
    proof (rule ccontr)
      assume "B ∩ ptr_span ptr ≠ {}"
      then obtain x where x: "x ∈ B" "x ∈ ptr_span ptr" by blast
      have "x ∈ sfp ?s1 p ∨ ¬ fst (heap_typing ?s1 x) ∨ x ∈ stack_free (heap_typing ?s1)"
        using b(1) x(1) by (simp add: sfresh_def)
      then show False using x(2) dj0 r1 tyd nsf ty1 by auto
    qed
    have tyt: "∀x∈ptr_span ptr. heap_typing t x = d x" using P ty1 by simp
    let ?t3 = "heap_w32.stack_ptr_release 1 ptr t"
    have lr: "lframe (ptr_span ptr) t ?t3" by (rule w32_stack_release_local[OF al tyt])
    have djt: "ptr_span ptr ∩ sfp t p = {}" using b(3) Bdj dj0 r1 by blast
    have sfB: "sfresh s (sfp s p) (ptr_span ptr ∪ B)"
      by (rule sfresh_back[OF fr1 _ sf0]) (use b(1) r1 in simp)
    have r3: "solver_rep ?t3 p cs' ∧ sfp ?t3 p = sfp t p" by (rule solver_rep_frame[OF rt lr]) (use djt in blast)
    have L: "lframe (sfp s p ∪ (ptr_span ptr ∪ B) ∪ Y) s ?t3"
    proof -
      have "lframe (ptr_span ptr ∪ (sfp ?s1 p ∪ B ∪ (ptr_span ptr ∪ Y)) ∪ ptr_span ptr) s ?t3"
        by (rule lframe_trans[OF lframe_trans[OF fr1 b(2)] lr])
      then show ?thesis by (rule lframe_mono) (use r1 in auto)
    qed
    have "sstep s p Y ?t3" unfolding sstep_def using L sfB r3 b(3) r1 by blast
    moreover have "root_ptr_valid (heap_typing t) ptr" using root_ptr_valid_cong[OF sfa(3)] tyt by simp
    ultimately show "(∀i<1. root_ptr_valid (heap_typing t) (ptr +⇩p int i)) ∧ sstep s p Y ?t3 ∧ R r ?t3"
      using Rst[OF _ djt lr] P by simp
  qed
qed

text ‹What the Search_Steps conflict lemmas give for the state ‹c1› after
  analysis and backjump, in the form of ‹sc_rs_spec›'s premises.›
lemma learn_branch_facts:
  assumes cm: "CM cs cr qc" and pf: "PF F0 A cs" and fr: "ana_frame cs ca" and w9: "W9 ca"
    and lo: "learn_ok cs Kl bj" and hp: "cancel_heap ca bj H IX"
  shows "Kl ≠ []" "bj < dl cs"
    "length Kl = 1 ⟹ SL F0 A (enq (cancel ca bj H IX) (hd Kl) cref_undef)"
    "length Kl ≠ 1 ⟹ 2 ≤ length Kl ∧ arena_wf (ar (cancel ca bj H IX)) ∧
       (∀A' r. Search_Steps.alloc_ok (ar (cancel ca bj H IX)) A' r Kl ⟶
               attach_pre (srch_push (cancel ca bj H IX) A' r) r) ∧
       (∀A'' ci. Search_Steps.alloc_ok (ar (cancel ca bj H IX)) (aalloc (ar (cancel ca bj H IX)) Kl True)
                   (of_nat (length (a_slots (ar (cancel ca bj H IX))))) Kl ⟶
          act_equiv (ar (attach_eff (srch_push (cancel ca bj H IX) (aalloc (ar (cancel ca bj H IX)) Kl True)
                                       (of_nat (length (a_slots (ar (cancel ca bj H IX))))))
                        (of_nat (length (a_slots (ar (cancel ca bj H IX))))))) A'' ⟶
          SL F0 A (enq (lg_state (cancel ca bj H IX) Kl A'' ci) (hd Kl) (of_nat (length (a_slots (ar (cancel ca bj H IX)))))))"
    "tlim (cancel ca bj H IX) = take bj (tlim cs)" "rnd_pol (cfg (cancel ca bj H IX)) = rnd_pol (cfg cs)"
    "learntsize_adjust_cnt (ctr (cancel ca bj H IX)) = learntsize_adjust_cnt (ctr cs)"
    "hooks (cancel ca bj H IX) = hooks cs" "nat (tlim cs ! bj) ≤ length (trail (cancel ca bj H IX))"
proof -
  have lc: "lc_ok cs Kl" and bjd: "bj < dl cs" using lo by (simp_all add: learn_ok_def)
  show kn: "Kl ≠ []" by (rule lc_okD(3)[OF lc])
  show "bj < dl cs" by (rule bjd)
  have fd: "tlim ca = tlim cs" "(ctr ca)⦇max_literals := 0, tot_literals := 0⦈ = (ctr cs)⦇max_literals := 0, tot_literals := 0⦈"
    "(cfg ca)⦇var_inc := 0, cla_inc := 0⦈ = (cfg cs)⦇var_inc := 0, cla_inc := 0⦈"
    using fr by (simp_all add: ana_frame_def)
  have dla: "dl ca = dl cs" using fd(1) by (simp add: dl_def)
  have rp: "rnd_pol (cfg ca) = rnd_pol (cfg cs)" using arg_cong[OF fd(3), of rnd_pol] by simp
  have ck: "learntsize_adjust_cnt (ctr ca) = learntsize_adjust_cnt (ctr cs)"
    using arg_cong[OF fd(2), of learntsize_adjust_cnt] by simp
  show "tlim (cancel ca bj H IX) = take bj (tlim cs)" using bjd dla fd(1) by (simp add: cancel_def)
  show "rnd_pol (cfg (cancel ca bj H IX)) = rnd_pol (cfg cs)" using rp by (simp add: cancel_def)
  show "learntsize_adjust_cnt (ctr (cancel ca bj H IX)) = learntsize_adjust_cnt (ctr cs)"
    using ck by (simp add: cancel_def)
  show "hooks (cancel ca bj H IX) = hooks cs" using fr by (simp add: cancel_def ana_frame_def)
  have tra: "trail ca = trail cs" using fr by (simp add: ana_frame_def)
  have w2: "W2 cs" using cm by (simp add: CM_def solver_wf_m7_def)
  show "nat (tlim cs ! bj) ≤ length (trail (cancel ca bj H IX))"
    using W2_tlim_le[OF w2 bjd] bjd dla fd(1) tra by (simp add: cancel_def)
  show "length Kl = 1 ⟹ SL F0 A (enq (cancel ca bj H IX) (hd Kl) cref_undef)"
    by (rule srch_conflict_unit(1)[OF cm pf fr w9 lo _ hp])
  assume n1: "length Kl ≠ 1"
  have two: "2 ≤ length Kl" using n1 kn by (cases Kl) (auto simp: Suc_le_eq)
  note T = srch_ana_transfer[OF cm pf fr w9]
  have lo': "learn_ok ca Kl bj" by (rule learn_ok_frame[OF lo fr w9])
  note LL = learn_long_step[OF lo' two T(2,3) hp T(5)]
  have la: "2 ≤ length Kl" "distinct (map lit_var Kl)" "∀l∈set Kl. valid_lit (nv (cancel ca bj H IX)) l"
    using LL(2) unfolding learn_attach_ok_def by blast+
  have aw: "arena_wf (ar (cancel ca bj H IX))" using solver_wfD(6)[OF LL(1)] by (simp add: W5_def)
  show "2 ≤ length Kl ∧ arena_wf (ar (cancel ca bj H IX)) ∧
       (∀A' r. Search_Steps.alloc_ok (ar (cancel ca bj H IX)) A' r Kl ⟶
               attach_pre (srch_push (cancel ca bj H IX) A' r) r) ∧
       (∀A'' ci. Search_Steps.alloc_ok (ar (cancel ca bj H IX)) (aalloc (ar (cancel ca bj H IX)) Kl True)
                   (of_nat (length (a_slots (ar (cancel ca bj H IX))))) Kl ⟶
          act_equiv (ar (attach_eff (srch_push (cancel ca bj H IX) (aalloc (ar (cancel ca bj H IX)) Kl True)
                                       (of_nat (length (a_slots (ar (cancel ca bj H IX))))))
                        (of_nat (length (a_slots (ar (cancel ca bj H IX))))))) A'' ⟶
          SL F0 A (enq (lg_state (cancel ca bj H IX) Kl A'' ci) (hd Kl) (of_nat (length (a_slots (ar (cancel ca bj H IX)))))))"
    using two aw srch_push_attach_pre[OF LL(1) _ la] srch_conflict_long(1)[OF cm pf fr w9 lo two hp]
    by (auto simp: lg_state_def)
qed

text ‹Result of a learning conflict step relative to the entry state ‹cs›:
  the loop invariant, a backjump (the trail limits are a proper prefix), the
  configuration and a positive learnt-size counter.›
definition conf_res :: "formula ⇒ lit list ⇒ cst ⇒ cst ⇒ bool" where
  "conf_res F0 A cs c' ⟷ SL F0 A c' ∧
     (∃bj. bj < dl cs ∧ tlim c' = take bj (tlim cs) ∧ nat (tlim cs ! bj) ≤ length (trail c')) ∧
     rnd_pol (cfg c') = rnd_pol (cfg cs) ∧ 0 < learntsize_adjust_cnt (ctr c') ∧ hooks c' = hooks cs"

lemma conf_res_of:
  assumes "SL F0 A e" "sc_eff e c'" "tlim e = take bj (tlim cs)" "bj < dl cs" "rnd_pol (cfg e) = rnd_pol (cfg cs)"
    "learntsize_adjust_cnt (ctr e) = learntsize_adjust_cnt (ctr cs)" "0 < learntsize_adjust_cnt (ctr cs)"
    "hooks e = hooks cs" "nat (tlim cs ! bj) ≤ length (trail e)"
  shows "conf_res F0 A cs c'"
proof -
  have sc: "srch_scal e c'" using assms(2) by (simp add: sc_eff_def)
  have "SL F0 A c'" by (rule sc_eff_SL[OF assms(1,2)])
  moreover have "tlim c' = take bj (tlim cs)" using srch_scalD(12)[OF sc] assms(3) by simp
  moreover have "nat (tlim cs ! bj) ≤ length (trail c')" using srch_scalD(11)[OF sc] assms(9) by simp
  moreover have "hooks c' = hooks cs" using srch_scalD(26)[OF sc] assms(8) by simp
  moreover have "rnd_pol (cfg c') = rnd_pol (cfg cs)" using assms(2,5) by (simp add: sc_eff_def)
  moreover have "0 < learntsize_adjust_cnt (ctr c')" using assms(2,6,7) by (cases "learntsize_adjust_cnt (ctr e) = 1") (auto simp: sc_eff_def)
  ultimately show ?thesis using assms(4) by (auto simp: conf_res_def)
qed

text ‹The learning conflict step keeps the trail-limit invariant (S3).›
lemma dlinv_conf: "conf_res F0 A cs c' ⟹ dlinv A cs ⟹ dlinv A c'"
  unfolding conf_res_def using dlinv_take by blast

definition conf_R :: "formula ⇒ lit list ⇒ cst ⇒ MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ ('a::default, int) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "conf_R F0 A cs p lvp r t ⟷ r = Result 1 ∧ (∃c'. solver_rep t p c' ∧ conf_res F0 A cs c') ∧ Analyze3.aok t p lvp"

lemma conf_R_frame:
  assumes "conf_R F0 A cs p lvp r t" "lframe X t t'" "X ∩ afp t p lvp = {}"
  shows "conf_R F0 A cs p lvp r t'"
proof -
  obtain c' where rc: "solver_rep t p c'" "conf_res F0 A cs c'" and r: "r = Result 1" and ao: "Analyze3.aok t p lvp"
    using assms(1) by (auto simp: conf_R_def)
  have "X ∩ sfp t p = {}" using assms(3) by (auto simp: afp_def)
  note R = solver_rep_frame[OF rc(1) assms(2) this]
  note A = Analyze3.aok_frame[OF ao assms(2,3)]
  show ?thesis using R A rc(2) r by (auto simp: conf_R_def)
qed

lemma dead_lvok_aok: "Dead t p ⟹ lvok t p lvp ⟹ Analyze3.aok t p lvp"
  by (auto simp: Dead_def lvok_def Analyze3.aok_def)

lemma sc_bj_spec:
  assumes rep: "solver_rep s1 p cs" and cm: "CM cs cr qc" and pf: "PF F0 A cs" and d: "0 < dl cs"
    and ir: "irep s1 lvp []" and ls: "lsep s1 p lvp" and xs: "xsep s1 p lvp (ptr_span bj)"
    and vb: "IS_VALID(MsIntSlot_C) s1 bj" and rvb: "root_ptr_valid (heap_typing s1) bj"
    and cp: "0 < learntsize_adjust_cnt (ctr cs)"
  shows "sc_bj p cr lvp bj ∙ s1 ⦃λr t. (∀x∈ptr_span bj. heap_typing t x = heap_typing s1 x) ∧
     astep s1 p lvp (ptr_span bj ∪ {}) t ∧ Analyze3.aok t p lvp ∧ (conf_R F0 A cs p lvp r t ∨ r = Result 0)⦄"
proof -
  have lk1: "lvok s1 p lvp" by (rule lvokI[OF ir ls])
  have xs': "xsep s1 p lvp (ptr_span (nxp bj))" unfolding nxp_span by (rule xs)
  have bv: "IS_VALID(32 word) s1 (PTR_COERCE(32 signed word → 32 word) (nxp bj))" using slot_val_valid[OF vb] by simp
  show ?thesis
    unfolding sc_bj_def
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF ms_solver_analyze'_CMT[OF rep cm d ir ls xs' bv]])
    subgoal for r t
      unfolding nxp_span
    proof (elim conjE disjE exE)
      assume st: "astep s1 p lvp (ptr_span bj) t" and ty: "∀x∈ptr_span bj. heap_typing t x = heap_typing s1 x"
        and r: "r = Result 0" and dd: "Dead t p"
      have ao: "Analyze3.aok t p lvp" by (rule dead_lvok_aok[OF dd astep_lvok[OF st lk1]])
      show ?thesis unfolding r apply simp apply runs_to_vcg using ty st ao by (simp add: SEARCH_FAIL_def)
    next
      fix Kl bjl ca
      assume st: "astep s1 p lvp (ptr_span bj) t" and ty: "∀x∈ptr_span bj. heap_typing t x = heap_typing s1 x"
        and r: "r = Result 1" and lo: "learn_ok cs Kl bjl" and fr: "ana_frame cs ca" and w9: "W9 ca"
        and rt: "solver_rep t p ca" and irt: "irep t lvp Kl" and lst: "lsep t p lvp"
        and bjv: "sint (heap_w32 t (PTR_COERCE(32 signed word → 32 word) (nxp bj))) = int bjl"
        and lo': "learn_ok ca Kl bjl" and w7: "wf_except_W7 ca"
      have xst: "xsep t p lvp (ptr_span bj)" by (rule xsep_keep[OF st xs ty])
      have xlt: "xloc t p (ptr_span bj)" by (rule xsep_xloc[OF xst])
      have rvt: "root_ptr_valid (heap_typing t) bj" using root_ptr_valid_cong[OF rvb] ty by simp
      have vbt: "IS_VALID(MsIntSlot_C) t bj" by (rule core.root_ptr_valid_ptr_valid[OF rvt])
      have lev: "nxv t bj = int bjl" using bjv by (simp add: nxv_heap)
      have W: "W0 ca" "W1 ca" "W2 ca" using w7 by (simp_all add: wf_except_W7_def)
      note P = cu_pre_W012[OF W]
      have bjd: "bjl < dl cs" using lo by (simp add: learn_ok_def)
      have dla: "dl ca = dl cs" using fr by (simp add: ana_frame_def dl_def)
      have dlb: "dl ca ≤ ms_int_max - 1" using W(1) by (simp add: W0_def)
      have lb: "int bjl < 2^31" using bjd dla dlb by (simp add: ms_int_max_def)
      note CU = ms_solver_cancel_until'_spec[OF rt lb P(7,1-6)]
      show ?thesis
        unfolding r apply simp
        apply runs_to_vcg
        subgoal by (rule vbt)
        apply (simp only: lev)
        apply (rule runs_to_weaken[OF CU])
        subgoal for r2 t2
        proof (elim conjE)
          assume st2: "sstep t p {} t2" and C: "if failed ca ∨ int bjl < 0 then r2 = Result 0 ∧ Dead t2 p
              else if dl ca ≤ nat (int bjl) then r2 = Result 1 ∧ t2 = t
              else (r2 = Result 1 ∧ (∃H IX. cancel_heap ca (nat (int bjl)) H IX ∧ solver_rep t2 p (cancel ca (nat (int bjl)) H IX))) ∨
                   (r2 = Result 0 ∧ Dead t2 p)"
          have ty2: "∀x∈ptr_span bj. heap_typing t2 x = heap_typing s1 x" using sstep_xloc_ty[OF st2 xlt] ty by simp
          note SA = sstep_astep[OF rt irt lst st2]
          have C': "(r2 = Result 1 ∧ (∃H IX. cancel_heap ca bjl H IX ∧ solver_rep t2 p (cancel ca bjl H IX))) ∨
                    (r2 = Result 0 ∧ Dead t2 p)" using C P(8) bjd dla by (auto split: if_splits)
          from C' show ?thesis
          proof (elim disjE conjE exE)
            assume r2: "r2 = Result 0" and dd2: "Dead t2 p"
            have ir2: "irep t2 lvp Kl" and ls2: "lsep t2 p lvp" and a2: "astep t p lvp {} t2" using SA by simp_all
            have a02: "astep s1 p lvp (ptr_span bj) t2" by (rule astep_trans_x[OF st a2 _ xst]) simp
            have ao2: "Analyze3.aok t2 p lvp" by (rule dead_lvok_aok[OF dd2 lvokI[OF ir2 ls2]])
            show ?thesis unfolding r2 apply simp apply runs_to_vcg using ty2 a02 ao2 by (simp add: SEARCH_FAIL_def)
          next
            fix H IX assume r2: "r2 = Result 1" and hp: "cancel_heap ca bjl H IX"
              and rc: "solver_rep t2 p (cancel ca bjl H IX)"
            let ?c1 = "cancel ca bjl H IX"
            note LB = learn_branch_facts[OF cm pf fr w9 lo hp]
            have ir2: "irep t2 lvp Kl" and fp2: "int.fp t2 lvp = int.fp t lvp" and ls2: "lsep t2 p lvp"
              and a2: "astep t p lvp {} t2" using SA by simp_all
            have xst2: "xsep t2 p lvp (ptr_span bj)" using xsep_step[OF a2 xst] by blast
            have cp1: "0 < learntsize_adjust_cnt (ctr ?c1)" using LB(7) cp by simp
            show ?thesis
              unfolding r2 apply simp
              apply runs_to_vcg
              subgoal premises PA for d rp
              proof -
                have al: "(rp, d) ∈ stack_allocs 1 𝒮 TYPE(32 word) (heap_typing t2)" using PA by simp
                let ?R = "λr t. (r = Result 0 ∧ (∃c'. solver_rep t p c')) ∨ (r = Result 1 ∧ (∃e c'. solver_rep t p c' ∧ SL F0 A e ∧ sc_eff e c' ∧
                       tlim e = tlim ?c1 ∧ rnd_pol (cfg e) = rnd_pol (cfg ?c1) ∧
                       learntsize_adjust_cnt (ctr e) = learntsize_adjust_cnt (ctr ?c1) ∧
                       hooks e = hooks ?c1 ∧ length (trail ?c1) ≤ length (trail e)))"
                have sfs: "ptr_span rp ⊆ stack_free (heap_typing t2)" using stack_alloc_facts(2)[OF al] by blast
                have djl: "ptr_span rp ∩ int.fp t2 lvp = {}" using ls2 sfs by (auto simp: lsep_def)
                show ?thesis
                  unfolding One_nat_def[symmetric]
                  apply (rule runs_to_weaken[OF w32_stack_wrapH[OF rc al, where Y="{}" and R="?R"]])
                    defer
                    subgoal for r3 t3
                      using solver_rep_frame[of t3 p _ "ptr_span rp" "heap_w32.stack_ptr_release 1 rp t3"] by blast
                   prefer 2
                  subgoal premises B for s3
                  proof -
                    have r3: "solver_rep s3 p ?c1" and v3: "IS_VALID(32 word) s3 rp"
                      and rv3: "root_ptr_valid (heap_typing s3) rp" and sl3: "sloc s3 p (ptr_span rp)"
                      and fr3: "lframe (ptr_span rp) t2 s3" and hv3: "heap_w32 s3 rp = 0xFFFFFFFF" using B by simp_all
                    note I3 = irep_frame[OF ir2 fr3 djl]
                    have ty3: "∀x∈int.fp t2 lvp. heap_typing s3 x = heap_typing t2 x"
                      using lframe_typing_out[OF fr3] djl by blast
                    have ls3: "lsep s3 p lvp"
                    proof -
                      have "x ∉ stack_free (heap_typing s3)" if x: "x ∈ int.fp s3 lvp" for x
                      proof
                        assume "x ∈ stack_free (heap_typing s3)"
                        then have "x ∈ stack_free (heap_typing t2)"
                          using stack_free_pt[of x "heap_typing s3" "heap_typing t2"] ty3 x I3 by simp
                        then show False using ls2 x I3 by (auto simp: lsep_def)
                      qed
                      moreover have "int.fp s3 lvp ∩ sfp s3 p = {}"
                        using ls2 I3 solver_rep_frame[OF rc fr3] B by (auto simp: lsep_def)
                      ultimately show ?thesis by (auto simp: lsep_def)
                    qed
                    have xr3: "xloc s3 p (ptr_span rp)" using sl3 by (simp add: xloc_def sloc_def)
                    have dj3: "ptr_span rp ∩ int.fp s3 lvp = {}" using djl I3 by simp
                    note r03 = hv3
                    show ?thesis
                      apply (rule runs_to_weaken[OF sc_rs_spec[OF r3 I3[THEN conjunct1] ls3 LB(1) v3 rv3 xr3 dj3 r03 cp1 LB(3) LB(4)]])
                      by auto
                  qed
                  subgoal premises Q for r3 t3
                  proof -
                    let ?t4 = "heap_w32.stack_ptr_release 1 rp t3"
                    have st4: "sstep t2 p {} ?t4" and R4: "?R r3 ?t4" using Q by simp_all
                    have rv: "∀i<1. root_ptr_valid (heap_typing t3) (rp +⇩p int i)" using Q by simp
                    have ty4: "∀x∈ptr_span bj. heap_typing ?t4 x = heap_typing s1 x"
                      using sstep_xloc_ty[OF st4 xsep_xloc[OF xst2]] ty2 by simp
                    note SA4 = sstep_astep[OF rc ir2 ls2 st4]
                    have a04: "astep s1 p lvp (ptr_span bj) ?t4"
                      by (rule astep_trans_x[OF st astep_trans[OF a2 SA4[THEN conjunct2, THEN conjunct2, THEN conjunct2]] _ xst]) simp_all
                    from R4 show ?thesis
                    proof (elim disjE conjE exE)
                      fix c' assume r3: "r3 = Result 0" and rc4: "solver_rep ?t4 p c'"
                      have ao: "Analyze3.aok ?t4 p lvp" using rc4 SA4 by (auto simp: Analyze3.aok_def)
                      show ?thesis using rv ty4 a04 ao r3 by simp
                    next
                      fix e c' assume r3: "r3 = Result 1" and C4: "solver_rep ?t4 p c'" "SL F0 A e" "sc_eff e c'"
                        "tlim e = tlim ?c1" "rnd_pol (cfg e) = rnd_pol (cfg ?c1)"
                        "learntsize_adjust_cnt (ctr e) = learntsize_adjust_cnt (ctr ?c1)"
                        "hooks e = hooks ?c1" "length (trail ?c1) ≤ length (trail e)"
                      have cr: "conf_res F0 A cs c'"
                        by (rule conf_res_of[OF C4(2,3) _ LB(2)]) (use C4(4-8) LB(5-9) cp in ‹auto intro: le_trans›)
                      have ao: "Analyze3.aok ?t4 p lvp" using C4(1) SA4 by (auto simp: Analyze3.aok_def)
                      show ?thesis using rv ty4 a04 ao cr C4(1) r3 by (auto simp: conf_R_def)
                    qed
                  qed
                  done
              qed
              done
          qed
        qed
        done
    qed
    done
qed

section ‹‹search_conflict›: the learning branch›

text ‹A conflict at decision level ‹> 0› (the level-0 exit is
  ‹search_conflict'_root› of Search): either ‹SEARCH_FAIL› (0) or
  ‹SEARCH_CONTINUE› (1) with the loop invariant ‹SL›, a backjump and a
  positive learnt-size counter (‹conf_res›).  On both exits the joint
  footprint of solver and ‹learned› changes only by fresh blocks, the typing
  of the ‹learned› struct is kept (‹astep›) and both stay represented
  (‹Analyze3.aok›; the caller releases ‹learned› after a failure).  Finding S1 is discharged by the C check
  ‹count.value >= 1›: the counter stays positive.›
theorem search_conflict'_learn:
  assumes rep: "solver_rep s p cs" and cm: "CM cs cr qc" and pf: "PF F0 A cs" and d: "0 < dl cs"
    and ir: "irep s lvp L" and ls: "lsep s p lvp" and cp: "0 < learntsize_adjust_cnt (ctr cs)"
  shows "search_conflict' p cr lvp ∙ s ⦃λr t. astep s p lvp {} t ∧ Analyze3.aok t p lvp ∧
     (r = Result 0 ∨ conf_R F0 A cs p lvp r t)⦄"
proof -
  have tl0: "MsIntVec_C.size_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(p→[''trail_lim_C'']))) ≠ 0"
    using solver_dl_cond(2)[OF rep] d by (auto simp: unat_eq_zero)
  let ?t0 = "heap_MsIntVec_C_update (λh. h(lvp := MsIntVec_C.size_C_update (λ_. 0) (h lvp))) s"
  note LR = learned_reset[OF rep ir ls]
  have r0: "solver_rep ?t0 p cs" and ir0: "irep ?t0 lvp []" and ls0: "lsep ?t0 p lvp" and a0: "astep s p lvp {} ?t0"
    using LR by simp_all
  have ao0: "Analyze3.aok ?t0 p lvp" using r0 ir0 ls0 by (auto simp: Analyze3.aok_def)
  show ?thesis
    unfolding sc_fold
    apply runs_to_vcg
    subgoal by (rule solver_rep_valid[OF rep])
    subgoal using tl0 by simp
    subgoal using tl0 by simp
    subgoal using int.rep_valid[OF irep_rep[OF ir]] .
    subgoal premises PA for d bj vs
    proof -
      have al: "(bj, d) ∈ stack_allocs 1 𝒮 TYPE(MsIntSlot_C) (heap_typing ?t0)" using PA by simp
      note sfa = stack_alloc_facts[OF al]
      let ?s1 = "heap_MsIntSlot_C.stack_ptr_acquire 1 vs bj d ?t0"
      note AQ = slot_stack_acquire[OF al, of vs]
      have sfs: "ptr_span bj ⊆ stack_free (heap_typing ?t0)" using sfa(2) by blast
      have dj0: "ptr_span bj ∩ afp ?t0 p lvp = {}"
        using solver_rep_stack_disj[OF r0] sfs ls0 by (auto simp: afp_def lsep_def)
      have dj1: "ptr_span bj ∩ sfp ?t0 p = {}" "ptr_span bj ∩ int.fp ?t0 lvp = {}" using dj0 by (auto simp: afp_def)
      note R1 = solver_rep_frame[OF r0 AQ[THEN conjunct1] dj1(1)]
      note I1 = irep_frame[OF ir0 AQ[THEN conjunct1] dj1(2)]
      have rv1: "root_ptr_valid (heap_typing ?s1) bj" using sfa(3) AQ by simp
      have vb1: "IS_VALID(MsIntSlot_C) ?s1 bj" by (rule core.root_ptr_valid_ptr_valid[OF rv1])
      show ?thesis
        unfolding One_nat_def[symmetric]
        apply (rule runs_to_weaken[OF cell_wrapA[OF ao0 sfs sfa(3) _ AQ[THEN conjunct1] AQ[THEN conjunct2],
                 where Y="{}" and R="λr t. Analyze3.aok t p lvp ∧ (conf_R F0 A cs p lvp r t ∨ r = Result 0)" and F="λr. False"
                   and relf="heap_MsIntSlot_C.stack_ptr_release 1 bj"]])
        subgoal by simp
        subgoal for u using slot_stack_release_local[OF al, of u] by simp
        subgoal premises B
        proof -
          have ls1: "lsep ?s1 p lvp" using B(1) by (auto simp: Analyze3.aok_def)
          show ?thesis
            by (rule runs_to_weaken[OF sc_bj_spec[OF R1[THEN conjunct1] cm pf d I1[THEN conjunct1] ls1 B(3) vb1 rv1 cp]]) auto
        qed
        subgoal for r t using conf_R_frame[of F0 A cs p lvp r t] Analyze3.aok_frame[of t p lvp] by blast
        subgoal for r t using astep_trans[OF a0] by auto
        done
    qed
    done
qed

section ‹The search loop ‹ms_solver_search› (partial correctness)›

text ‹Partial-correctness counterpart of AutoCorres2's
  ‹runs_to_guard_with_fresh_stack_ptr› (for the caller's ‹learned› vector).›
lemma ivec_partial_fresh:
  assumes f: "⋀d ptr vs. (ptr, d) ∈ stack_allocs n 𝒮 TYPE(MsIntVec_C) (heap_typing s) ⟹ vs ∈ init s ⟹ length vs = n ⟹
      (∀i∈{0..<n}. heap_MsIntVec_C s (ptr +⇩p int i) = ZERO(MsIntVec_C)) ⟹
      (∀i∈{0..<n}. root_ptr_valid d (ptr +⇩p int i)) ⟹
      f ptr ∙ (heap_MsIntVec_C.stack_ptr_acquire n vs ptr d s) ?⦃λr u. (∀i<n. root_ptr_valid (heap_typing u) (ptr +⇩p int i)) ⟶
                                                               Q r (heap_MsIntVec_C.stack_ptr_release n ptr u)⦄"
  shows "heap_MsIntVec_C.guard_with_fresh_stack_ptr n init f ∙ s ?⦃Q⦄"
  unfolding heap_MsIntVec_C.guard_with_fresh_stack_ptr_def heap_MsIntVec_C.assume_stack_alloc_def
  apply runs_to_vcg
  subgoal for v d vs
    apply (rule runs_to_partial_weaken[OF f], assumption+)
     apply (auto elim: stack_allocs_cases)[1]
    by runs_to_vcg blast
  done

text ‹The decision step in the form used by the loop (‹dlinv› is defined in
  Search; propagation keeps it by ‹dlinv_same›, a learning conflict by
  ‹dlinv_conf›, the restart trivially).  Proved below (‹dec_hyp_holds›).›
definition dec_hyp :: "formula ⇒ lit list ⇒ MsSolver_C ptr ⇒ bool" where
  "dec_hyp F0 A p ⟷ (∀u c. solver_rep u p c ⟶ SL F0 A c ⟶ qh c = length (trail c) ⟶ dlinv A c ⟶
     dl c < ms_int_max - 1 ⟶ coll_hook (hooks c) = 0 ⟶
     search_decide' p ∙ u ⦃λr t. sstep u p {} t ∧ (∃c'. solver_rep t p c') ∧
        (r = Result 0 ∨ (∃v c'. r = Result v ∧ solver_rep t p c' ∧ dec_res F0 A c v c' ∧ (v = 1 ⟶ dlinv A c')))⦄)"

definition fin_ok :: "formula ⇒ lit list ⇒ MsSolver_C ptr ⇒ MsLbool_C ptr ⇒ lifted_globals ⇒ bool" where
  "fin_ok F0 A p out t ⟷ (∃c. solver_rep t p c ∧
     ((heap_MsLbool_C t out = MsLbool_C 2 ∧ srch_undef F0 A c) ∨ (heap_MsLbool_C t out = MsLbool_C 1 ∧ srch_false F0 A c) ∨
      (heap_MsLbool_C t out = MsLbool_C 0 ∧ srch_sat F0 A c)))"

section ‹The maintenance hypotheses of ‹search_decide› discharged›

text ‹The removal of clauses changes only the literal counters, so the
  learnt-size counter is kept (by ‹reduce_db› and by ‹simplify›).›
lemma detach_eff_cnt [simp]: "learntsize_adjust_cnt (ctr (detach_eff cs r)) = learntsize_adjust_cnt (ctr cs)"
  by (simp add: detach_eff_def Let_def mark_dirty_def)

lemma remove_eff_cnt [simp]: "learntsize_adjust_cnt (ctr (remove_eff cs r)) = learntsize_adjust_cnt (ctr cs)"
  by (simp add: remove_eff_def detach_eff_def Let_def mark_dirty_def split: if_split)

lemma foldl_remove_cnt: "learntsize_adjust_cnt (ctr (foldl remove_eff cs rs)) = learntsize_adjust_cnt (ctr cs)"
  by (induction rs arbitrary: cs) simp_all

lemma remove_all_cnt [simp]: "learntsize_adjust_cnt (ctr (remove_all cs rs)) = learntsize_adjust_cnt (ctr cs)"
  by (simp add: remove_all_def drop_refs_def foldl_remove_cnt)

lemma rdx_cnt [simp]: "learntsize_adjust_cnt (ctr (rdx_eff cs P B)) = learntsize_adjust_cnt (ctr cs)"
  by (simp add: rdx_eff_def)

lemma simp_removed_cnt [simp]: "learntsize_adjust_cnt (ctr (simp_removed cs)) = learntsize_adjust_cnt (ctr cs)"
  by (simp add: simp_removed_def Let_def remove_satisfied_eff_def)

lemma foldl_clean_hooks_ctr: "hooks (foldl clean_step cs ds) = hooks cs ∧ ctr (foldl clean_step cs ds) = ctr cs"
  by (induction ds arbitrary: cs) (simp_all add: clean_step_def clean_watch_eff_def split: if_split)

lemma gc_hooks_ctr [simp]:
  "hooks (garbage_collect_eff cs ρ B) = hooks cs" "ctr (garbage_collect_eff cs ρ B) = ctr cs"
  using foldl_clean_hooks_ctr[of cs "dirties cs"]
  by (simp_all add: garbage_collect_eff_def gc_reloc_def clean_all_eff_def)

lemma cg_hooks_ctr [simp]:
  "hooks (check_garbage_eff tg ρ B cs) = hooks cs" "ctr (check_garbage_eff tg ρ B cs) = ctr cs"
  by (cases tg; simp add: check_garbage_eff_def)+

text ‹‹ms_solver_simplify› (Maintain4) satisfies ‹simp_hyp› with the step
  relation ‹maint4›.›
theorem simp_hyp_holds: "simp_hyp F0 A maint4 p"
  unfolding simp_hyp_def
proof (intro allI impI)
  fix u c out
  assume rep: "solver_rep u p c" and sl: "SL F0 A c" and q: "qh c = length (trail c)" and t0: "tlim c = []"
    and nh: "coll_hook (hooks c) = 0" and lo: "sloc u p (ptr_span out)" and vo: "IS_VALID(8 word) u out"
  have wf: "solver_wf c" and okc: "ok c" using SLD[OF sl] by simp_all
  have d0: "dl c = 0" using t0 by (simp add: dl_def)
  have K: "skeep c c'" if "cfg c' = cfg c" "learntsize_adjust_cnt (ctr c') = learntsize_adjust_cnt (ctr c)"
    "hooks c' = hooks c" "asm c' = asm c" "tlim c' = []" for c'
    using that dlinv_nil[of c' "asm c"] by (simp add: skeep_def)
  have P: "cfg c1 = cfg c ∧ hooks c1 = hooks c ∧ asm c1 = asm c ∧ tlim c1 = [] ∧
           learntsize_adjust_cnt (ctr c1) = learntsize_adjust_cnt (ctr c)" if pp: "pg_post c c1 cr" for c1 cr
  proof -
    obtain n where n: "ctr c1 = (ctr c)⦇propagations := propagations (ctr c) + n,
                                        simpDB_props := simpDB_props (ctr c) - int (unat n)⦈"
      using pg_postD(3)[OF pp] by blast
    show ?thesis using pg_postD(1)[OF pp] t0 n by (simp add: prel_def)
  qed
  show "ms_solver_simplify' p out ∙ u ⦃λr t. sstep u p (ptr_span out) t ∧
          (∀x∈ptr_span out. heap_typing t x = heap_typing u x) ∧ (∃c'. solver_rep t p c') ∧
          (r = Result 0 ∨ (r = Result 1 ∧ (∃c'. solver_rep t p c' ∧ maint4 c c' ∧ skeep c c' ∧ tlim c' = tlim c ∧
                                                (heap_w8 t out ≠ 0 ⟷ ok c'))))⦄"
    apply (rule runs_to_weaken[OF ms_solver_simplify'_spec[OF rep wf t0 lo vo nh]])
    subgoal premises H for r t
    proof -
      have st: "sstep u p (ptr_span out) t" and ty: "∀x∈ptr_span out. heap_typing t x = heap_typing u x"
        and sp: "simp_post (simp_T p out) c p out r t" using H by simp_all
      have G: "(∃c'. solver_rep t p c') ∧
          (r = Result 0 ∨ (r = Result 1 ∧ (∃c'. solver_rep t p c' ∧ maint4 c c' ∧ skeep c c' ∧ tlim c' = tlim c ∧
                                                (heap_w8 t out ≠ 0 ⟷ ok c'))))"
        using sp unfolding simp_post_def
      proof (elim disjE exE conjE)
        assume "r = Result 0" "Dead t p" then show ?thesis by (auto simp: Dead_def)
      next
        assume "¬ ok c" then show ?thesis using okc by simp
      next
        fix c1 cr qc assume r: "r = Result 1" and w: "heap_w8 t out = 0" and pp: "pg_post c c1 cr"
          and cm: "CM c1 cr qc" and rt: "solver_rep t p (c1⦇ok := False⦈)"
        have m: "maint4 c (c1⦇ok := False⦈)" unfolding maint4_def inp_simplify_def pg_rel_def using d0 pp cm by blast
        have k: "skeep c (c1⦇ok := False⦈)" by (rule K) (use P[OF pp] in simp_all)
        show ?thesis using r w rt m k P[OF pp] t0 by auto
      next
        fix c1 assume r: "r = Result 1" and w: "heap_w8 t out = 1" and pp: "pg_post c c1 cref_undef"
          and po: "PO c1" and qq: "qh c1 = length (trail c1)" and rt: "solver_rep t p c1"
        have m: "maint4 c c1" unfolding maint4_def inp_simplify_def pg_rel_def using d0 pp po qq by blast
        have k: "skeep c c1" by (rule K) (use P[OF pp] in simp_all)
        have ok1: "ok c1" using po by (simp add: PO_def)
        show ?thesis using r w rt m k P[OF pp] t0 ok1 by auto
      next
        fix c1 assume pp: "pg_post c c1 cref_undef" and po: "PO c1" and qq: "qh c1 = length (trail c1)"
          and T: "simp_tail_post (simp_removed c1) p out r t"
        have ok1: "ok c1" using po by (simp add: PO_def)
        from T show ?thesis unfolding simp_tail_post_def
        proof (elim disjE exE conjE)
          assume "r = Result 0" "Dead t p" then show ?thesis by (auto simp: Dead_def)
        next
          fix tg ρ B H IX assume r: "r = Result 1" and w: "heap_w8 t out = 1"
            and g: "tg ⟶ gc_map_ok (simp_removed c1) ρ B" and hk: "rebuild_ok (simp_removed c1) H IX"
            and rt: "solver_rep t p (simpdb_upd (rebuild_eff (check_garbage_eff tg ρ B (simp_removed c1)) H IX)
                                     (length (trail (simp_removed c1))))"
          let ?c' = "simplify_eff c1 tg ρ B H IX"
          have rt': "solver_rep t p ?c'" using rt by (simp add: simplify_eff_def)
          have hk1: "rebuild_ok c1 H IX" using hk by (simp add: rebuild_ok_def)
          have m: "maint4 c ?c'" unfolding maint4_def inp_simplify_def pg_rel_def using d0 pp po qq g hk1 by blast
          have wf1: "solver_wf c1" by (rule inp_prop_PO(1)[OF po qq])
          have d1: "dl c1 = 0" using P[OF pp] by (simp add: dl_def)
          have wf2: "solver_wf (simp_removed c1)" by (rule simp_removed_wf[OF wf1 d1])
          note CG = check_garbage_sel[OF wf2, of tg ρ B]
          have S: "cfg ?c' = cfg c1" "hooks ?c' = hooks c1" "asm ?c' = asm c1" "tlim ?c' = tlim c1" "ok ?c' = ok c1"
            "learntsize_adjust_cnt (ctr ?c') = learntsize_adjust_cnt (ctr c1)"
            using CG by (simp_all add: simplify_eff_def simpdb_upd_def rebuild_eff_def)
          have k: "skeep c ?c'" by (rule K) (use S P[OF pp] in simp_all)
          show ?thesis using r w rt' m k S P[OF pp] t0 ok1 by auto
        qed
      qed
      show ?thesis using st ty G by blast
    qed
    done
qed

text ‹‹ms_solver_reduce_db› (Maintain4) satisfies ‹red_hyp› with ‹maint4›.›
theorem red_hyp_holds: "red_hyp F0 A maint4 p"
  unfolding red_hyp_def
proof (intro allI impI)
  fix u c
  assume rep: "solver_rep u p c" and sl: "SL F0 A c" and q: "qh c = length (trail c)" and nh: "coll_hook (hooks c) = 0"
  have wf: "solver_wf c" and okc: "ok c" using SLD[OF sl] by simp_all
  have K: "skeep c c' ∧ tlim c' = tlim c ∧ ok c'" if rr: "rdb_rel c c'" for c'
  proof -
    obtain P B where Pm: "mset P = mset (lrn c)"
      and e: "c' = rdx_eff c P B ∨ (∃ρ A. gc_map_ok (rdx_eff c P B) ρ A ∧ c' = garbage_collect_eff (rdx_eff c P B) ρ A)"
      using rr unfolding rdb_rel_def by blast
    have wX: "solver_wf (rdx_eff c P B)" by (rule rdx_wf[OF wf Pm])
    have S: "cfg c' = cfg c ∧ hooks c' = hooks c ∧ asm c' = asm c ∧ tlim c' = tlim c ∧ trail c' = trail c ∧
             ok c' = ok c ∧ learntsize_adjust_cnt (ctr c') = learntsize_adjust_cnt (ctr c)"
      using e by (elim disjE exE conjE) (simp_all add: garbage_collect_sel[OF wX])
    have "skeep c c'" using S dlinv_same[of "asm c" c c'] by (simp add: skeep_def)
    then show ?thesis using S okc by simp
  qed
  show "ms_solver_reduce_db' p ∙ u ⦃λr t. sstep u p {} t ∧ (∃c'. solver_rep t p c') ∧
          (r = Result 0 ∨ (r = Result 1 ∧ (∃c'. solver_rep t p c' ∧ maint4 c c' ∧ skeep c c' ∧ tlim c' = tlim c ∧
                                                ok c')))⦄"
    apply (rule runs_to_weaken[OF ms_solver_reduce_db'_spec[OF rep wf nh]])
    subgoal premises H for r t
      using H K unfolding maint4_def Dead_def by blast
    done
qed

text ‹‹search_decide› without hypotheses: the configuration condition
  ‹coll_hook = NULL› and the bounds on ‹dl› and ‹|A|› (finding S3) remain.›
theorem search_decide'_spec_full:
  assumes rep: "solver_rep s p cs" and sl: "SL F0 A cs" and q: "qh cs = length (trail cs)"
    and dlb: "dl cs < ms_int_max - 1" and alb: "length A < ms_int_max - 1" and nh: "coll_hook (hooks cs) = 0"
  shows "search_decide' p ∙ s ⦃λr t. sstep s p {} t ∧ (∃c. solver_rep t p c) ∧
     (r = Result 0 ∨ (∃v c. r = Result v ∧ solver_rep t p c ∧ dec_res F0 A cs v c))⦄"
  by (rule search_decide'_spec_any[OF rep sl q dlb alb nh maint4_ok simp_hyp_holds red_hyp_holds])

theorem dec_hyp_holds:
  assumes alb: "length A < ms_int_max - 1"
  shows "dec_hyp F0 A p"
  unfolding dec_hyp_def
proof (intro allI impI)
  fix u c
  assume rep: "solver_rep u p c" and sl: "SL F0 A c" and q: "qh c = length (trail c)" and di: "dlinv A c"
    and dlb: "dl c < ms_int_max - 1" and nh: "coll_hook (hooks c) = 0"
  show "search_decide' p ∙ u ⦃λr t. sstep u p {} t ∧ (∃c'. solver_rep t p c') ∧
          (r = Result 0 ∨ (∃v c'. r = Result v ∧ solver_rep t p c' ∧ dec_res F0 A c v c' ∧ (v = 1 ⟶ dlinv A c')))⦄"
    apply (rule runs_to_weaken[OF search_decide'_spec_full[OF rep sl q dlb alb nh]])
    subgoal for r t using dlinv_decide[OF _ sl di] by blast
    done
qed

end
