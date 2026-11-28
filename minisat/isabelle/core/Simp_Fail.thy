(*
  Discharging G-FAIL (Simp_Top.sfail_hyp): on a failure exit (Result 0) of
  ms_simp_solve_limited', the simplifier remains represented (∃S. sr.simp_rep t q S)
  and outside memory typing/disjointness is preserved (otyk q s t).

  Strategy: partial-correctness failure-path lemmas (?⦃λres t. res = Result 0 ⟶ ...⦄)
  fused with the existing total runs_to specifications via runs_to_partial_runs_to_fuse,
  using Simp_Cks (cks, simp_rep_keep_any, sstep_dead_rep, fstepG_dead_rep) at the
  base-solver failure leaves.
*)
theory Simp_Fail
  imports Simp_Cks
begin

section ‹Failure-step representation bridge›

lemma fstep_dead_rep:
  assumes f: "fstep q s t" and d: "Dead t (bp q)" and ck: "cks q t"
  shows "sr.SDead t q ∧ (∃S. sr.simp_rep t q S) ∧ otyk q s t"
proof -
  obtain s0 ss0 where r0: "sr.simp_rep s0 q ss0" and st: "sstep s0 (bp q) {} t"
    using f by (auto simp: fstep_def)
  note R = sstep_dead_rep[OF r0 st Int_empty_left d ck]
  show ?thesis using R simp_step_otyk[OF fstep_simp_step[OF f]] by blast
qed

section ‹1. Backward subsumption failure›

lemma bsubv_fail:
  fixes outp :: "8 word ptr"
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and ed: "elim_fn_distinct" and I: "einv H F ss"
    and okc: "ok (sb ss)" and ro: "root_ptr_valid (heap_typing s) outp" and od: "ptr_span outp ∩ sr.ssfp s q = {}"
  shows "ms_simp_backward_subsumption_verbose' q vb outp ∙ s
           ?⦃λres t. res = Result 0 ⟶ (∃S. sr.simp_rep t q S) ∧ otyk q s t⦄"
proof -
  obtain R X Z where w2: "simp_wf_full2 H F R X Z ss" using I unfolding einv_def ebase_def by blast
  note w = simp_wf_full2D(1)[OF w2] and qn = simp_wf_full2D(3)[OF w2]
  have b: "ebase H F ss" using I by (simp add: einv_def)
  have E: "s_use_simp ss" "lrn (sb ss) = []" "tlim (sb ss) = []" using b by (simp_all add: ebase_def)
  have I2: "0 ≤ s_bwd_assigns ss" "nat (s_bwd_assigns ss) ≤ length (trail (sb ss))"
    using I by (simp_all add: einv_def)
  have bf: "bfree (s_subsumption_lim ss) (nat (s_bwd_assigns ss)) R (sb ss)" by (rule einv_bfree[OF I w2])
  have hk: "hook_ok (sb ss)" using swfD(13)[OF simp_wf_fullD(3)[OF w]] by (simp add: SW11_def hook_ok_def)
  note M = ms_simp_backward_subsumption_verbose'_spec[OF r sd ed str_hypN_holds rm_pk_hyp_holds
             rm_fp_hyp_holds rm_ss_hyp_holds w qn E(3) bf I2 okc E(2) E(1) refl hk ro od, of vb]
  note CK = ms_simp_backward_subsumption_verbose'_ck[OF cks_from_rep[OF r sd], of q vb outp]
  show ?thesis
  proof (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF runs_to_partial_runs_to_fuse[OF CK M]]])
    fix res t
    assume P: "cks q t ∧ bs_post q outp s ss (s_subsumption_lim ss) H F R X Z res t"
    show "res = Result 0 ⟶ (∃S. sr.simp_rep t q S) ∧ otyk q s t"
    proof
      assume "res = Result 0"
      then have d: "Simp_Subsume.dfr q s t" and fg: "fstepG q (ptr_span outp) s t"
        using P by (auto simp: bs_post_def)
      show "(∃S. sr.simp_rep t q S) ∧ otyk q s t"
        using fstepG_dead_rep[OF fg d conjunct1[OF P]] by blast
    qed
  qed
qed

lemma bsubw_fail:
  fixes outp :: "8 word ptr"
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and ed: "elim_fn_distinct" and I: "einv H F ss"
    and okc: "ok (sb ss)" and ro: "root_ptr_valid (heap_typing s) outp" and od: "ptr_span outp ∩ sr.ssfp s q = {}"
  shows "ms_simp_backward_subsumption' q outp ∙ s
           ?⦃λres t. res = Result 0 ⟶ (∃S. sr.simp_rep t q S) ∧ otyk q s t⦄"
  unfolding ms_simp_backward_subsumption'_def
  by (rule bsubv_fail[OF r sd ed I okc ro od])

section ‹2. Clause removal and variable elimination failure›

lemma rm_fail:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and ed: "elim_fn_distinct"
    and w: "swf H R X Z (sb ss)" and us: "s_use_simp ss" and sl: "simp_lens ss" and tl: "tlim (sb ss) = []"
    and O: "length (s_occ ss) = nv (sb ss)" "nv (sb ss) ≤ length (s_frozen ss)" "nv (sb ss) ≤ length (s_elim ss)"
    and xc: "x ∈ set (cls (sb ss))" and xR: "x ∉ R"
  shows "ms_simp_remove_clause' q x ∙ s ?⦃λres t. res = Result 0 ⟶ (∃S. sr.simp_rep t q S)⦄"
proof -
  have w7: "swf_m7 H R X Z (sb ss)" using w by (simp add: swf_m7_iff)
  have L: "length (s_nocc ss) = 2 * nv (sb ss)" "length (s_eix ss) ≤ nv (sb ss)"
    using sl us by (simp_all add: simp_lens_def)
  have O': "s_use_simp ss ⟹ length (s_occ ss) = nv (sb ss) ∧ nv (sb ss) ≤ length (s_frozen ss) ∧
                              nv (sb ss) ≤ length (s_elim ss)" using O by simp
  have lk: "locked (sb ss) x ⟹ lv (sb ss) (lit_var (clits (sb ss) x ! 0)) = 0"
    by (rule lk_root_e[OF w tl])
  note S1 = ms_simp_remove_clause'_ss[OF r sd ed w7 xc xR L O']
  note S2 = ms_simp_remove_clause'_spec_k[OF r sskeep_refl[OF sd] ed w xc xR lk L O']
  note CK = ms_simp_remove_clause'_ck[OF cks_from_rep[OF r sd], of q x]
  note F = runs_to_partial_runs_to_fuse[OF CK runs_to_partial_runs_to_fuse[OF runs_to_partial_of_runs_to[OF S1] S2]]
  show ?thesis
    by (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF F]])
       (use us in ‹auto dest: fstep_dead_rep›)
qed

lemma ev_removals_rep:
  fixes inz :: lifted_globals
  assumes ed: "elim_fn_distinct"
    and G0: "ev_cg q inz u0 pp nn P N u" and R0: "sr.simp_rep u q ss"
    and w: "swf H R X Z (sb ss)" and us: "s_use_simp ss" and sl: "simp_lens ss" and tl: "tlim (sb ss) = []"
    and O: "length (s_occ ss) = nv (sb ss)" "nv (sb ss) ≤ length (s_frozen ss)" "nv (sb ss) ≤ length (s_elim ss)"
    and Ld: "distinct L" "set L ⊆ set (cls (sb ss))" "set L ∩ R = {}"
    and LR: "⋀t ss'. sr.simp_rep t q ss' ⟹ okeep q inz t ⟹ map fst (s_occ ss') = map fst (s_occ ss) ⟹
               cref.rep t list L"
  shows "whileLoop (λi s. i < MsCRefVec_C.size_C (heap_MsCRefVec_C s list)) (ev_dbody q list) 0 ∙ u
     ⦃λr t. ev_cg q inz u0 pp nn P N t ∧
      ((∃i ss'. r = Result i ∧ rmls L ss ss' ∧ sr.simp_rep t q ss' ∧ swf H (R ∪ set L) X Z (sb ss') ∧
                simp_lens ss') ∨
       (r = Exn (Inl (Inr ())) ∧ (∃S. sr.simp_rep t q S)))⦄"
proof -
  note OH = ocp_hyp_holds[of q] and RF = rmf_hyp_holds[of q]
  have H6: "⋀t. okeep q inz t ⟹ ms_simp_remove_clause' q x ∙ t ?⦃λ_ t'. okeep q inz t'⦄" for x
    using OH unfolding ocp_hyp_def by blast
  have HR: "⋀t ss' H' R' X' Z'. sr.simp_rep t q ss' ⟹ sskeep q t t ⟹ swf H' R' X' Z' (sb ss') ⟹ s_use_simp ss' ⟹
      simp_lens ss' ⟹ tlim (sb ss') = [] ⟹ length (s_occ ss') = nv (sb ss') ⟹ nv (sb ss') ≤ length (s_frozen ss') ⟹
      nv (sb ss') ≤ length (s_elim ss') ⟹ x ∈ set (cls (sb ss')) ⟹ x ∉ R' ⟹
      ms_simp_remove_clause' q x ∙ t ?⦃λ_ t'. simp_step q t t'⦄" for x
    using RF ed unfolding rmf_hyp_def by blast
  let ?I = "λr t. ev_cg q inz u0 pp nn P N t ∧
      ((∃i ss'. r = Result i ∧ unat i ≤ length L ∧ rmls (take (unat i) L) ss ss' ∧ sr.simp_rep t q ss' ∧
                swf H (R ∪ set (take (unat i) L)) X Z (sb ss') ∧ simp_lens ss') ∨
       (r = Exn (Inl (Inr ())) ∧ (∃S. sr.simp_rep t q S)))"
  show ?thesis
  apply (rule runs_to_whileLoop[where R = "measure (λ(i, _). length L - unat i)" and I = ?I])
  subgoal by simp
  subgoal using G0 R0 w sl by auto
  subgoal premises PS for i t
  proof -
    obtain ss' where G: "ev_cg q inz u0 pp nn P N t" and ri: "unat i ≤ length L"
      and rm: "rmls (take (unat i) L) ss ss'" and rt: "sr.simp_rep t q ss'"
      and w': "swf H (R ∪ set (take (unat i) L)) X Z (sb ss')" and sl': "simp_lens ss'"
      using PS(2) by auto
    have kt: "okeep q inz t" using G by (simp add: ev_cg_def)
    note K = rmls_keep[OF rm]
    have "unat i = length L"
      using PS(1) ri cref.rep_len[OF LR[OF rt kt conjunct1[OF K]]] by (simp add: word_less_nat_alt)
    then show ?thesis using G rm rt w' sl' by auto
  qed
  subgoal by auto
  subgoal premises PS for i t
  proof -
    have ci: "i < MsCRefVec_C.size_C (heap_MsCRefVec_C t list)" using PS(1) by simp
    obtain ssi where G: "ev_cg q inz u0 pp nn P N t" and ri: "unat i ≤ length L"
      and rm: "rmls (take (unat i) L) ss ssi" and rt: "sr.simp_rep t q ssi"
      and wi: "swf H (R ∪ set (take (unat i) L)) X Z (sb ssi)" and sli: "simp_lens ssi"
      using PS(2) by auto
    have kt: "okeep q inz t" using G by (simp add: ev_cg_def)
    note K = rmls_keep[OF rm]
    have cr: "cref.rep t list L" by (rule LR[OF rt kt conjunct1[OF K]])
    have il: "unat i < length L" using ci cref.rep_len[OF cr] by (simp add: word_less_nat_alt)
    have i1: "unat (i + 1) = Suc (unat i)" using ci by (metis unatSuc2 less_is_non_zero_p1)
    have ua: "uint i = int (unat i)" by (rule uint_nat)
    have gv: "IS_VALID(32 word) t (MsCRefVec_C.data_C (heap_MsCRefVec_C t list) +⇩p uint i)"
      using cref.rep_cell_valid[OF cr, of "unat i"] cref.rep_cap[OF cr] il unfolding ua by simp
    have hv: "heap_w32 t (MsCRefVec_C.data_C (heap_MsCRefVec_C t list) +⇩p uint i) = L ! unat i"
      using cref.rep_cell_val[OF cr il] unfolding ua by simp
    let ?x = "L ! unat i" and ?Ri = "R ∪ set (take (unat i) L)"
    have xc: "?x ∈ set (cls (sb ssi))" using Ld(2) il K by auto
    have xR1: "?x ∉ R" using Ld(3) nth_mem[OF il] by blast
    have xR2: "?x ∉ set (take (unat i) L)"
    proof
      assume "?x ∈ set (take (unat i) L)"
      then obtain j where j: "j < unat i" "L ! j = ?x" using il by (auto simp: in_set_conv_nth)
      then show False using nth_eq_iff_index_eq[OF Ld(1)] il by fastforce
    qed
    have xR: "?x ∉ ?Ri" using xR1 xR2 by blast
    have usi: "s_use_simp ssi" and tli: "tlim (sb ssi) = []" using K us tl by simp_all
    have Oi: "length (s_occ ssi) = nv (sb ssi)" "nv (sb ssi) ≤ length (s_frozen ssi)" "nv (sb ssi) ≤ length (s_elim ssi)"
      using K O by (metis length_map)+
    have Oi': "s_use_simp ssi ⟹ length (s_occ ssi) = nv (sb ssi) ∧ nv (sb ssi) ≤ length (s_frozen ssi) ∧
        nv (sb ssi) ≤ length (s_elim ssi)" using Oi by simp
    have Li: "length (s_nocc ssi) = 2 * nv (sb ssi)" "length (s_eix ssi) ≤ nv (sb ssi)"
      using sli usi by (simp_all add: simp_lens_def)
    have lk: "locked (sb ssi) ?x ⟹ lv (sb ssi) (lit_var (clits (sb ssi) ?x ! 0)) = 0"
      by (rule lk_root_e[OF wi tli])
    have sdt: "sdisj q t" by (rule okeep_sdisj[OF kt])
    have k0: "sskeep q t t" by (rule sskeep_refl[OF sdt])
    note RF0 = rm_fail[OF rt sdt ed wi usi sli tli Oi xc xR]
    note RC = runs_to_partial_runs_to_fuse[OF RF0
       runs_to_partial_runs_to_fuse[OF H6[OF kt] runs_to_partial_runs_to_fuse[OF
       HR[OF rt k0 wi usi sli tli Oi xc xR] ms_simp_remove_clause'_spec_k[OF rt k0 ed wi xc xR lk Li Oi']]]]
    have tk: "take (Suc (unat i)) L = take (unat i) L @ [?x]" using il by (simp add: take_Suc_conv_app_nth)
    show ?thesis
      unfolding ev_dbody_def
      apply runs_to_vcg
      subgoal by (rule cref.rep_valid[OF cr])
      subgoal by (rule gv)
      apply (simp only: hv)
      apply (rule runs_to_weaken[OF RC])
      apply (all ‹(assumption; fail)?›)
      subgoal premises PP for res t'
      proof -
        have kt': "okeep q inz t'" and st: "simp_step q t t'" using PP by simp_all
        have G': "ev_cg q inz u0 pp nn P N t'" by (rule ev_cg_step[OF G kt' nstep_simp[OF st]])
        have D: "(res = Result 1 ∧ (∃ss1. rml (clits (sb ssi) ?x) (nv (sb ssi)) ssi ss1 ∧
                    sr.simp_rep t' q (ss1⦇sb := remove_eff (sb ssi) ?x⦈) ∧
                    swf H (insert ?x ?Ri) X Z (remove_eff (sb ssi) ?x))) ∨
                 (res = Result 0 ∧ (∃S. sr.simp_rep t' q S))"
          using PP usi by auto
        from D show ?thesis
        proof (elim conjE disjE exE)
          fix ss1 assume r1: "res = Result 1" and ml: "rml (clits (sb ssi) ?x) (nv (sb ssi)) ssi ss1"
            and rt': "sr.simp_rep t' q (ss1⦇sb := remove_eff (sb ssi) ?x⦈)"
            and w1: "swf H (insert ?x ?Ri) X Z (remove_eff (sb ssi) ?x)"
          have rm': "rmls (take (unat (i + 1)) L) ss (ss1⦇sb := remove_eff (sb ssi) ?x⦈)"
            unfolding i1 tk rmls_snoc using rm ml by blast
          have w1': "swf H (R ∪ set (take (unat (i + 1)) L)) X Z (sb (ss1⦇sb := remove_eff (sb ssi) ?x⦈))"
            using w1 unfolding i1 tk by (simp add: insert_commute Un_insert_right)
          have sl1: "simp_lens (ss1⦇sb := remove_eff (sb ssi) ?x⦈)" by (rule rml_simp_lens[OF ml sli])
          have cr': "cref.rep t' list L"
            by (rule LR[OF rt' kt']) (use rml_keep[OF ml] K in simp)
          show ?thesis unfolding r1
            apply simp
            apply runs_to_vcg
            using cref.rep_valid[OF cr'] G' rt' rm' w1' sl1 i1 il by auto
        next
          fix S assume r0: "res = Result 0" and d: "sr.simp_rep t' q S"
          show ?thesis unfolding r0
            apply simp
            apply runs_to_vcg
            using G' d by auto
        qed
      qed
      done
  qed
  done
qed

lemma el_rm_rep_k:
  fixes inz :: lifted_globals
  assumes ed: "elim_fn_distinct"
    and G0: "ev_cg q inz u0 pp nn P N t" and R0: "sr.simp_rep t q ss"
    and w: "swf H R X Z (sb ss)" and us: "s_use_simp ss" and sl: "simp_lens ss" and tl: "tlim (sb ss) = []"
    and O: "length (s_occ ss) = nv (sb ss)" "nv (sb ss) ≤ length (s_frozen ss)" "nv (sb ss) ≤ length (s_elim ss)"
    and Ld: "distinct L" "set L ⊆ set (cls (sb ss))" "set L ∩ R = {}"
    and LR: "⋀t ss'. sr.simp_rep t q ss' ⟹ okeep q inz t ⟹ map fst (s_occ ss') = map fst (s_occ ss) ⟹
               cref.rep t list L"
    and K: "⋀t' ss'. ev_cg q inz u0 pp nn P N t' ⟹ rmls L ss ss' ⟹ sr.simp_rep t' q ss' ⟹
              swf H (R ∪ set L) X Z (sb ss') ⟹ simp_lens ss' ⟹ C ∙ t' ⦃Q⦄"
    and E: "⋀t' S. ev_cg q inz u0 pp nn P N t' ⟹ sr.simp_rep t' q S ⟹ Q (Exn (Inl (Inr ()))) t'"
  shows "do {
     guard (λs. IS_VALID(MsCRefVec_C) s list);
     i ← whileLoop (λi s. i < MsCRefVec_C.size_C (heap_MsCRefVec_C s list)) (ev_dbody q list) 0;
     C } ∙ t ⦃Q⦄"
proof -
  have kt: "okeep q inz t" using G0 by (simp add: ev_cg_def)
  have vl: "IS_VALID(MsCRefVec_C) t list" using cref.rep_valid[OF LR[OF R0 kt refl]] .
  show ?thesis
    apply runs_to_vcg
    using vl apply simp
    apply (rule runs_to_weaken[OF ev_removals_rep[OF ed G0 R0 w us sl tl O Ld]])
    subgoal by (rule LR)
    using K E by auto
qed

lemma el_tail_rep:
  fixes inz :: lifted_globals and cv :: "8 word ptr"
  assumes ed: "elim_fn_distinct"
    and r3: "sr.simp_rep t q ss3" and k3: "okeep q inz t" and lst: "list = oref inz (socc q) v"
    and vl: "v < length (s_occ ss3)" and lw: "length (cst.wl (sb ss3)) = 2 * nv (sb ss3)"
    and v: "v < nv (sb ss3)" "v < 2^31"
    and ss4: "ss4 = ss3⦇s_occ := (s_occ ss3)[v := ([], snd (s_occ ss3 ! v))]⦈"
    and E4: "einv H F ss4" and ok4: "ok (sb ss4)"
    and rv: "root_ptr_valid (heap_typing t) cv" and dcv: "ptr_span cv ∩ sr.ssfp t q = {}"
    and K: "⋀tw t' ss'. simp_step q t tw ⟹ nstep q (ptr_span cv) tw t' ⟹ otyk q tw t' ⟹ sdisj q t' ⟹
              sr.simp_rep t' q ss' ⟹ Q (Result ()) t'"
    and E: "⋀tw t' S. simp_step q t tw ⟹ nstep q (ptr_span cv) tw t' ⟹ otyk q tw t' ⟹ sdisj q t' ⟹
              sr.simp_rep t' q S ⟹ Q (Exn (Inl (Inr ()))) t'"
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
       "⋀r t'. nstep q (ptr_span cv) t2 t' ⟹ sdisj q t' ⟹ otyk q t2 t' ⟹
          ((r = Result 1 ∧ (∃ss'. sr.simp_rep t' q ss')) ∨
           (r = Result 0 ∧ (∃S. sr.simp_rep t' q S))) ⟹ Q' r t'" for t2 Q'
  proof -
    have s2: "sdisj q t2" by (rule okeep_sdisj[OF that(2)])
    note c = CV[OF that(3)]
    note W = bsubw_hyp_holds[of q H F, unfolded bsubw_hyp_def, rule_format, OF that(1) sskeep_refl[OF s2] ed E4 ok4 c[THEN conjunct1] c[THEN conjunct2]]
    note N = bsubf_hyp_holds[of q H F, unfolded bsubf_hyp_def, rule_format, OF that(1) sskeep_refl[OF s2] ed E4 ok4 c[THEN conjunct1] c[THEN conjunct2]]
    note F = bsubw_fail[OF that(1) s2 ed E4 ok4 c[THEN conjunct1] c[THEN conjunct2]]
    show ?thesis
      by (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF F runs_to_partial_runs_to_fuse[OF N W]]])
         (use that(4) in blast)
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
    subgoal for ta t2 t' S by (rule E[OF simp_step_trans]) auto
    done
qed

definition erp_rep :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ MsCRefVec_C ptr ⇒ MsCRefVec_C ptr ⇒ 8 word ptr ⇒
    ((('w + unit) + unit) option, unit) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "erp_rep q u pp nn cv r t ⟷ efr q u pp nn cv t ∧ sdisj q t ∧
     (∃P N. cref.rep t pp P ∧ cref.rep t nn N ∧ cref.fp t pp ∩ sr.ssfp t q = {} ∧ cref.fp t nn ∩ sr.ssfp t q = {}) ∧
     (∃S. sr.simp_rep t q S)"

lemma el_rest_rep:
  fixes s0 :: lifted_globals and cv :: "8 word ptr"
  assumes ed: "elim_fn_distinct"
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
  shows "el_rest TYPE(int) q (bp q) (int v) list pp nn cv ∙ u1 ⦃erp_rep q u pp nn cv⦄"
proof -
  note OH = ocp_hyp_holds[of q]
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
  have CGR: "erp_rep q u pp nn cv r t" if "ev_cg q s0 u1 pp nn P N t" "sr.simp_rep t q S" for r t S
    using CG[OF that(1)] that(2) unfolding erp_rep_def by blast
  note COUNT = ev_count[OF OH LRc aw Pok _ v31 r1 k1 cp1 cn1 dp1 dn1, simplified]
  show ?thesis
    unfolding el_rest_def
    apply (rule runs_to_bind_k[OF COUNT])
     apply assumption
    prefer 2
    subgoal by (auto intro: CGR[unfolded Exn_def])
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
        subgoal by (auto intro: CGR[unfolded Exn_def])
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
             prefer 2 subgoal by (rule CGR)
            subgoal premises p3 for t3 i
            proof -
              have G3: "ev_cg q s0 u1 pp nn P N t3" using p3 by blast
              have r3: "sr.simp_rep t3 q (ssb⦇s_ecl := s_ecl ssb @ concat (map (λx. rec_clause (nat (int v)) (c_lits (cl (sb ssb) x))) S0)⦈)"
                using p3 by (simp add: S0_def)
              show ?thesis
                apply (rule runs_to_bind_k[OF ev_reclit[OF OH G3 r3 vn(1) v30], unfolded bind_assoc])
                 prefer 2 subgoal by (auto intro: CGR[unfolded Exn_def])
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
                    apply (rule el_rm_rep_k[OF ed G4 r4 w4 us4 sl4 tl4 O4 Ld])
                      subgoal by (rule LR4)
                     prefer 2 subgoal by (rule CGR)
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
                            apply (rule el_tail_rep[OF ed r3 k3 lst vl lw v3 refl E4[unfolded ss4_def]
                                    ok4[unfolded ss4_def] rv3 dcv3])
                            subgoal premises p8 for tw t' ss'
                            proof -
                              have T: "efr q u pp nn cv t' ∧ cref.rep t' pp P ∧ cref.rep t' nn N ∧
                                  cref.fp t' pp ∩ sr.ssfp t' q = {} ∧ cref.fp t' nn ∩ sr.ssfp t' q = {}"
                                by (rule efr_tail[OF b EF3[THEN conjunct1] _ _ dp3 p8(1) p8(2) otyk_otykD[OF p8(3)]])
                                   (use EF3 in blast)+
                              show ?thesis using T p8(4,5) unfolding erp_rep_def by blast
                            qed
                            subgoal premises p9 for tw t' S
                            proof -
                              have T: "efr q u pp nn cv t' ∧ cref.rep t' pp P ∧ cref.rep t' nn N ∧
                                  cref.fp t' pp ∩ sr.ssfp t' q = {} ∧ cref.fp t' nn ∩ sr.ssfp t' q = {}"
                                by (rule efr_tail[OF b EF3[THEN conjunct1] _ _ dp3 p9(1) p9(2) otyk_otykD[OF p9(3)]])
                                   (use EF3 in blast)+
                              show ?thesis using T p9(4,5) unfolding erp_rep_def by blast
                            qed
                            done
                        qed
                        subgoal for t' ss' D using EF[of t'] unfolding erp_rep_def by blast
                        subgoal for t' ss' using EF[of t'] unfolding erp_rep_def by blast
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

lemma el_fail_rep:
  assumes b: "elb q u pp nn cv" and f: "efr q u pp nn cv t"
    and cp: "cref.rep t pp P" and cn: "cref.rep t nn N"
    and dp: "cref.fp t pp ∩ sr.ssfp t q = {}" and dn: "cref.fp t nn ∩ sr.ssfp t q = {}"
    and r: "sr.simp_rep t q S" and sd: "sdisj q t"
    and dc: "ptr_span pp ∩ ptr_span cv = {}" "ptr_span nn ∩ ptr_span cv = {}"
  shows "el_fail (bp q) pp nn ∙ t ⦃λres t'. res = Exn 0 ∧ sdisj q t' ∧ otyk q u t' ∧ (∃S'. sr.simp_rep t' q S')⦄"
proof -
  note C1 = efr_clear1[OF b f cp cn dp dn r sd dc(1)]
  have C2: "ms_cref_vec_clear' nn 1 ∙ t1 ⦃Q'⦄"
    if "efr q u pp nn cv t1 ∧ cref.rep t1 pp [] ∧ cref.rep t1 nn N ∧
     cref.fp t1 pp ∩ sr.ssfp t1 q = {} ∧ cref.fp t1 nn ∩ sr.ssfp t1 q = {} ∧ sr.simp_rep t1 q S ∧ sdisj q t1 ∧
     heap_w8 t1 cv = heap_w8 t cv"
       "⋀r' t2. efr q u pp nn cv t2 ⟹ sr.simp_rep t2 q S ⟹ sdisj q t2 ⟹ Q' r' t2"
    for t1 Q'
  proof -
    have b': "elb q u nn pp cv" using b elb_sym by blast
    have f': "efr q u nn pp cv t1" using that(1) efr_sym by blast
    show ?thesis
      by (rule runs_to_weaken[OF efr_clear1[OF b' f', of N "[]" S]]) (use that efr_sym dc(2) in auto)
  qed
  have FL: "solver_fail' (bp q) ∙ t2 ⦃Q'⦄"
    if "efr q u pp nn cv t2" "sr.simp_rep t2 q S" "sdisj q t2"
       "⋀r' t3. r' = Result 0 ⟹ sdisj q t3 ⟹ otyk q u t3 ⟹ (∃S'. sr.simp_rep t3 q S') ⟹ Q' r' t3" for t2 Q'
  proof -
    note SF = runs_to_partial_runs_to_fuse[OF solver_fail'_sk[OF sskeep_refl[OF that(3)]] solver_fail'_sfailed[OF that(2)]]
    show ?thesis
      apply (rule runs_to_weaken[OF SF])
      subgoal premises P for r3 t3
      proof -
        have sf: "sfailed q S t2 t3" and sk3: "sskeep q t2 t3" and r0: "r3 = Result 0" using P by blast+
        have st3: "simp_step q t2 t3" and rf: "sr.simp_rep t3 q (sfail S)" using sf by (auto simp: sfailed_def)
        have o3: "otyk q u t3" by (rule otyk_trans[OF efr_otyk[OF that(1)] simp_step_otyk[OF st3]])
        show ?thesis by (rule that(4)[OF r0 sskeep_sdisj[OF sk3] o3]) (use rf in blast)
      qed
      done
  qed
  show ?thesis
    unfolding el_fail_def
    supply C1[THEN runs_to_weaken, runs_to_vcg] C2[runs_to_vcg] FL[runs_to_vcg]
    by runs_to_vcg auto
qed

lemma el_body_rep:
  fixes s0 :: lifted_globals and cv out :: "8 word ptr"
  assumes ed: "elim_fn_distinct"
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
  shows "el_body q (bp q) (int v) out list pp nn cv ∙ u ⦃λr t. sdisj q t ∧ otyk q u t ∧ (∃S'. sr.simp_rep t q S')⦄"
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
      apply (rule runs_to_weaken[OF el_rest_rep[OF ed E okk v wx xx nd L_def P_def N_def b rvu
            CF[THEN conjunct1] r1 CF[THEN conjunct2, THEN conjunct1] lst cp1 cn1 dp1 dn1
            CF[THEN conjunct2, THEN conjunct2, THEN conjunct1] CF[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
            CF[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]]])
      subgoal premises p for r t'
      proof -
        obtain P' N' S where f: "efr q u pp nn cv t'" and sd: "sdisj q t'"
          and cp: "cref.rep t' pp P'" and cn: "cref.rep t' nn N'"
          and dp: "cref.fp t' pp ∩ sr.ssfp t' q = {}" and dn: "cref.fp t' nn ∩ sr.ssfp t' q = {}"
          and rS: "sr.simp_rep t' q S"
          using p(1) unfolding erp_rep_def by blast
        note FL = el_fail_rep[OF b f cp cn dp dn rS sd dj(2,3)]
        note K = el_ok_spec[OF b f cp cn dp dn rS sd dj(2,3) rvu rvo dout]
        have oy: "otyk q u t'" by (rule efr_otyk[OF f])
        show ?thesis
        proof (cases "unnest_exn r")
          case (Exception e)
          show ?thesis unfolding Exn_def[symmetric] Exception
            apply (cases e)
            subgoal by simp (rule runs_to_weaken[OF K]; auto)
            subgoal for a
              apply (cases a)
              subgoal using sd oy rS by auto
              subgoal by simp (rule runs_to_weaken[OF FL]; auto)
              done
            done
        next
          case (Result v')
          show ?thesis unfolding Result by simp (rule runs_to_weaken[OF K]; auto)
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
      note FL = el_fail_rep[OF b CF[THEN conjunct1] cp cn dp dn r sskeep_sdisj[OF p(1)] dj(2,3)]
      show ?thesis by (rule runs_to_weaken[OF FL]) auto
    qed
    done
qed

lemma el_release_rep:
  assumes frU: "lframe C s U" and sfs: "C ⊆ stack_free (heap_typing s)" and eU: "sr.ssfp U q = sr.ssfp s q"
    and cU: "∀a∈C. a ∉ sr.ssfp U q ∧ fst (heap_typing U a) ∧ a ∉ stack_free (heap_typing U)"
    and frT: "lframe C t T" and oy: "otyk q U t" and rt: "sr.simp_rep t q ss'"
  shows "otyk q s T ∧ sr.simp_rep T q ss'"
proof -
  have OUT: "heap_typing U a = heap_typing s a ∧ a ∉ sr.ssfp U q ∧ a ∉ stack_free (heap_typing U) ∧ a ∉ C"
    if a: "a ∉ sr.ssfp s q" "fst (heap_typing s a)" "a ∉ stack_free (heap_typing s)" for a
  proof -
    have ac: "a ∉ C" using a(3) sfs by blast
    have e: "heap_typing U a = heap_typing s a" using lframe_typing_out[OF frU] ac by blast
    show ?thesis using e ac a eU ec_nsf_keep[OF a(3) e] by simp
  qed
  have dt: "C ∩ sr.ssfp t q = {}" using oy cU by (auto simp: otyk_def)
  have rT: "sr.simp_rep T q ss' ∧ sr.ssfp T q = sr.ssfp t q" by (rule sr.simp_rep_frame[OF rt frT dt])
  have ot: "otyk q s T"
    unfolding otyk_def
  proof (intro allI impI)
    fix a assume a: "a ∉ sr.ssfp s q ∧ fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s)"
    note O = OUT[OF a[THEN conjunct1] a[THEN conjunct2, THEN conjunct1] a[THEN conjunct2, THEN conjunct2]]
    have "fst (heap_typing U a)" using O a by simp
    then have "heap_typing t a = heap_typing U a ∧ a ∉ sr.ssfp t q" using oy O by (auto simp: otyk_def)
    then show "heap_typing T a = heap_typing s a ∧ a ∉ sr.ssfp T q"
      using lframe_typing_out[OF frT] O rT by auto
  qed
  show ?thesis using ot rT by blast
qed

lemma el_cells_rep:
  fixes s0 :: lifted_globals and out :: "8 word ptr"
  assumes ed: "elim_fn_distinct"
    and E: "einv H F ss" and okk: "ok (sb ss)"
    and v: "v < nv (sb ss)" "v ∉ selim ss" "v ∉ sfroz ss" "ass (sb ss) ! v = 2"
    and wx: "simp_wf_full H F R X Z ssx" and xx: "ssx = ss ∨ ssx = clean_occ_eff ss v"
    and nd: "¬ snd (s_occ ssx ! v)"
    and L_def: "L = fst (s_occ ssx ! v)"
    and rs: "sr.simp_rep s q ssx" and ks: "okeep q s0 s" and lst: "list = oref s0 (socc q) v"
    and rvo: "root_ptr_valid (heap_typing s) out" and dout: "ptr_span out ∩ sr.ssfp s q = {}"
  shows "el_cells q (bp q) (int v) out list ∙ s ⦃λr t. sdisj q t ∧ otyk q s t ∧ (∃S'. sr.simp_rep t q S')⦄"
  unfolding el_cells_def
  apply runs_to_vcg
  subgoal premises PA for d1 pp vs1 d2 nn vs2
  proof -
    have al1: "(pp, d1) ∈ stack_allocs 1 𝒮 TYPE(MsCRefVec_C) (heap_typing s)" using PA by simp
    define S1 where "S1 = heap_MsCRefVec_C.stack_ptr_acquire 1 vs1 pp d1 s"
    have al2: "(nn, d2) ∈ stack_allocs 1 𝒮 TYPE(MsCRefVec_C) (heap_typing S1)" using PA by (simp add: S1_def)
    define S2 where "S2 = heap_MsCRefVec_C.stack_ptr_acquire 1 vs2 nn d2 S1"
    note f1 = stack_alloc_facts[OF al1] and f2 = stack_alloc_facts[OF al2]
    have A1: "lframe (ptr_span pp) s S1" "heap_typing S1 = d1"
      using cv_stack_acquire[OF al1, of vs1] by (simp_all add: S1_def)
    have A2: "lframe (ptr_span nn) S1 S2" "heap_typing S2 = d2"
      using cv_stack_acquire[OF al2, of vs2] by (simp_all add: S2_def)
    have sd: "sdisj q s" by (rule okeep_sdisj[OF ks])
    have dss1: "ptr_span pp ∩ sr.ssfp s q = {}" using sr.simp_rep_stack_disj[OF rs] f1(2) by blast
    have R1: "sr.simp_rep S1 q ssx ∧ sr.ssfp S1 q = sr.ssfp s q" by (rule sr.simp_rep_frame[OF rs A1(1) dss1])
    have dss2: "ptr_span nn ∩ sr.ssfp S1 q = {}" using sr.simp_rep_stack_disj[OF R1[THEN conjunct1]] f2(2) by blast
    have R2: "sr.simp_rep S2 q ssx ∧ sr.ssfp S2 q = sr.ssfp s q"
      using sr.simp_rep_frame[OF R1[THEN conjunct1] A2(1) dss2] R1 by simp
    have nsbc: "typ_uinfo_t TYPE(MsCRefVec_C) ≠ typ_uinfo_t TYPE(stack_byte)" by simp
    have nsb: "typ_uinfo_t TYPE(8 word) ≠ typ_uinfo_t TYPE(stack_byte)" by simp
    have rv1: "root_ptr_valid (heap_typing S1) pp" using f1(3) A1(2) by simp
    have rv2: "root_ptr_valid (heap_typing S2) nn" using f2(3) A2(2) by simp
    have dpn: "ptr_span pp ∩ ptr_span nn = {}" using root_valid_not_stack_free[OF rv1 nsbc] f2(2) by blast
    have rv12: "root_ptr_valid (heap_typing S2) pp"
      by (rule root_ptr_valid_cong[OF rv1]) (use lframe_typing_out[OF A2(1)] dpn in blast)
    have sk1: "sskeep q s S1" unfolding S1_def by (rule sk_acq_MsCRefVec_C[OF sskeep_refl[OF sd] al1])
    have sk2: "sskeep q s S2" unfolding S2_def by (rule sk_acq_MsCRefVec_C[OF sk1 al2])
    have sfn: "ptr_span nn ⊆ stack_free (heap_typing s)"
    proof
      fix x assume x: "x ∈ ptr_span nn"
      then have "x ∉ ptr_span pp" using dpn by blast
      then have "heap_typing S1 x = heap_typing s x" using lframe_typing_out[OF A1(1)] by blast
      then show "x ∈ stack_free (heap_typing s)"
        using f2(2) x stack_free_pt[of x "heap_typing S1" "heap_typing s"] by auto
    qed
    have vpp: "IS_VALID(MsCRefVec_C) S2 pp" by (rule core.root_ptr_valid_ptr_valid[OF rv12])
    have dpp: "ptr_span pp ∩ sr.ssfp S2 q = {}" using dss1 R2 by simp
    note I1 = runs_to_partial_runs_to_fuse[OF runs_to_partial_conj[OF ms_cref_vec_init'_sk[OF sk2]
                ms_cref_vec_init'_typ] ev_cv_init[OF R2[THEN conjunct1] vpp dpp]]
    show ?thesis
      unfolding One_nat_def[symmetric] S1_def[symmetric] S2_def[symmetric]
      apply (rule runs_to_weaken[OF I1])
      subgoal premises P1 for r1 T1
      proof -
        have skT1: "sskeep q s T1" and tyT1: "heap_typing T1 = heap_typing S2" and cT1: "cref.rep T1 pp []"
          and bT1: "cref.blk T1 pp = {}" and frT1: "lframe (ptr_span pp) S2 T1" and rT1: "sr.simp_rep T1 q ssx"
          and eT1: "sr.ssfp T1 q = sr.ssfp S2 q" using P1 by auto
        have vnn: "IS_VALID(MsCRefVec_C) T1 nn" using core.root_ptr_valid_ptr_valid[OF rv2] tyT1 by simp
        have dnn: "ptr_span nn ∩ sr.ssfp T1 q = {}" using dss2 R1 R2 eT1 by simp
        note I2 = runs_to_partial_runs_to_fuse[OF runs_to_partial_conj[OF ms_cref_vec_init'_sk[OF skT1]
                    ms_cref_vec_init'_typ] ev_cv_init[OF rT1 vnn dnn]]
        obtain x1 where rx: "r1 = Result x1" by (cases r1) auto
        show ?thesis
          unfolding rx
          supply I2[THEN runs_to_weaken, runs_to_vcg]
          apply simp
          apply runs_to_vcg
          subgoal premises P3 for T2 d3 cv
          proof -
            have skT2: "sskeep q s T2" and tyT2: "heap_typing T2 = heap_typing T1" and cT2: "cref.rep T2 nn []"
              and bT2: "cref.blk T2 nn = {}" and frT2: "lframe (ptr_span nn) T1 T2" and rT2: "sr.simp_rep T2 q ssx"
              and eT2: "sr.ssfp T2 q = sr.ssfp T1 q" using P3 by simp_all
            have al3: "(cv, d3) ∈ stack_allocs 1 𝒮 TYPE(8 word) (heap_typing T2)" using P3 by simp
            define U where "U = heap_w8.stack_ptr_acquire 1 [1] cv d3 T2"
            have A3: "lframe (ptr_span cv) T2 U" "heap_typing U = d3" "heap_w8 U cv = 1"
              using el_w8_acquire[OF al3, of "[1]"] by (simp_all add: U_def)
            note f3 = stack_alloc_facts[OF al3]
            have ty2: "heap_typing T2 = heap_typing S2" using tyT2 tyT1 by simp
            have tyU: "heap_typing U x = heap_typing S2 x" if "x ∉ ptr_span cv" for x
              using lframe_typing_out[OF A3(1) that] ty2 by simp
            have rv3: "root_ptr_valid (heap_typing U) cv" using f3(3) A3(2) by simp
            have dcp: "ptr_span pp ∩ ptr_span cv = {}"
              using root_valid_not_stack_free[OF rv12 nsbc] f3(2) ty2 by auto
            have dcn: "ptr_span nn ∩ ptr_span cv = {}"
              using root_valid_not_stack_free[OF rv2 nsbc] f3(2) ty2 by auto
            have rvUp: "root_ptr_valid (heap_typing U) pp"
              by (rule root_ptr_valid_cong[OF rv12]) (use tyU dcp in blast)
            have rvUn: "root_ptr_valid (heap_typing U) nn"
              by (rule root_ptr_valid_cong[OF rv2]) (use tyU dcn in blast)
            have tyS2: "heap_typing S2 x = heap_typing s x" if "x ∉ ptr_span pp" "x ∉ ptr_span nn" for x
              using lframe_typing_out[OF A2(1) that(2)] lframe_typing_out[OF A1(1) that(1)] by simp
            have sfc: "ptr_span cv ⊆ stack_free (heap_typing s)"
            proof
              fix x assume x: "x ∈ ptr_span cv"
              have xp: "x ∉ ptr_span pp" "x ∉ ptr_span nn" using x dcp dcn by blast+
              have e: "heap_typing s x = heap_typing T2 x" using ty2 tyS2[OF xp] by simp
              have "x ∈ stack_free (heap_typing T2)" using f3(2) x by blast
              then show "x ∈ stack_free (heap_typing s)" by (rule stack_free_pt[where d'="heap_typing s" and d="heap_typing T2", OF _ e])
            qed
            have sfs: "elX pp nn cv ⊆ stack_free (heap_typing s)" using f1(2) sfn sfc by (simp only: Un_subset_iff)
            have frU: "lframe (elX pp nn cv) s U"
              by (rule lframe_mono[OF lframe_trans[OF lframe_trans[OF lframe_trans[OF lframe_trans[OF A1(1) A2(1)] frT1] frT2] A3(1)]]) blast
            have ss0: "sr.ssfp s q ∩ stack_free (heap_typing s) = {}" by (rule sr.simp_rep_stack_disj[OF rs])
            have eT2s: "sr.ssfp T2 q = sr.ssfp s q" using eT2 eT1 R2 by simp
            have d3s: "ptr_span cv ∩ sr.ssfp T2 q = {}" using sfc ss0 eT2s by blast
            have RU: "sr.simp_rep U q ssx ∧ sr.ssfp U q = sr.ssfp T2 q" by (rule sr.simp_rep_frame[OF rT2 A3(1) d3s])
            have eU: "sr.ssfp U q = sr.ssfp s q" using RU eT2s by simp
            have skU: "sskeep q s U" unfolding U_def by (rule sk_acq_w8[OF skT2 al3])
            have so: "elX pp nn cv ∩ ptr_span (socc q) = {}" using socc_ssfp[OF rs] sfs ss0 by blast
            have kU: "okeep q s0 U" by (rule okeep_frame[OF ks sskeep_sdisj[OF skU] frU so])
            have cU: "∀a∈elX pp nn cv. a ∉ sr.ssfp U q ∧ fst (heap_typing U a) ∧ a ∉ stack_free (heap_typing U)"
              using ec_cell_ok[OF rvUp nsbc] ec_cell_ok[OF rvUn nsbc] ec_cell_ok[OF rv3 nsb] sfs ss0 eU by blast
            have bU: "elb q U pp nn cv" using cU by (simp add: elb_def)
            have fT1p: "cref.fp T1 pp = ptr_span pp" using bT1 by (simp add: cref.fp_def)
            have PT2: "cref.rep T2 pp [] ∧ cref.fp T2 pp = cref.fp T1 pp"
              by (rule cref_fr.frame[OF cT1 frT2]) (use fT1p dpn in blast)
            have PU: "cref.rep U pp [] ∧ cref.fp U pp = cref.fp T2 pp"
              by (rule cref_fr.frame[OF PT2[THEN conjunct1] A3(1)]) (use PT2 fT1p dcp in blast)
            have fT2n: "cref.fp T2 nn = ptr_span nn" using bT2 by (simp add: cref.fp_def)
            have NU: "cref.rep U nn [] ∧ cref.fp U nn = cref.fp T2 nn"
              by (rule cref_fr.frame[OF cT2 A3(1)]) (use fT2n dcn in blast)
            have bUp: "cref.blk U pp = {}"
              using PU PT2 fT1p cref.rep_disj[OF PU[THEN conjunct1]] by (auto simp: cref.fp_def)
            have bUn: "cref.blk U nn = {}"
              using NU fT2n cref.rep_disj[OF NU[THEN conjunct1]] by (auto simp: cref.fp_def)
            have oC: "ptr_span out ∩ elX pp nn cv = {}" using root_valid_not_stack_free[OF rvo nsb] sfs by blast
            have rvoU: "root_ptr_valid (heap_typing U) out"
              by (rule root_ptr_valid_cong[OF rvo]) (use lframe_typing_out[OF frU] oC in blast)
            have doutU: "ptr_span out ∩ sr.ssfp U q = {}" using dout eU by simp
            note EB = el_body_rep[OF ed E okk v wx xx nd L_def bU rv3 RU[THEN conjunct1] kU lst
                        PU[THEN conjunct1] NU[THEN conjunct1] bUp bUn dpn dcp dcn A3(3) rvoU doutU]
            show ?thesis
              unfolding One_nat_def[symmetric] U_def[symmetric]
              apply (rule runs_to_weaken[OF EB])
              subgoal premises P4 for r t
              proof -
                obtain S' where sdt: "sdisj q t" and oy: "otyk q U t" and rt': "sr.simp_rep t q S'"
                  using P4 by blast
                have CT: "∀a∈elX pp nn cv. heap_typing t a = heap_typing U a"
                  using oy cU by (auto simp: otyk_def)
                define T3 where "T3 = heap_w8.stack_ptr_release 1 cv t"
                define T4 where "T4 = heap_MsCRefVec_C.stack_ptr_release 1 nn T3"
                define T5 where "T5 = heap_MsCRefVec_C.stack_ptr_release 1 pp T4"
                have lr3: "lframe (ptr_span cv) t T3" unfolding T3_def
                  by (rule w8_stack_release_local[OF al3]) (use CT A3(2) in auto)
                have ty3: "heap_typing T3 x = heap_typing U x" if x: "x ∈ ptr_span pp ∪ ptr_span nn" for x
                proof -
                  have xc: "x ∉ ptr_span cv" using x dcp dcn by blast
                  have xe: "x ∈ elX pp nn cv" using x by blast
                  show ?thesis using lframe_typing_out[OF lr3 xc] bspec[OF CT xe] by simp
                qed
                have lr4: "lframe (ptr_span nn) T3 T4" unfolding T4_def
                proof (rule cv_stack_release_local[OF al2], intro ballI)
                  fix x assume x: "x ∈ ptr_span nn"
                  have xc: "x ∉ ptr_span cv" using x dcn by blast
                  have xu: "x ∈ ptr_span pp ∪ ptr_span nn" using x by blast
                  show "heap_typing T3 x = d2 x" using ty3[OF xu] tyU[OF xc] A2(2) by simp
                qed
                have ty4: "heap_typing T4 x = heap_typing U x" if x: "x ∈ ptr_span pp" for x
                proof -
                  have xn: "x ∉ ptr_span nn" using x dpn by blast
                  have xu: "x ∈ ptr_span pp ∪ ptr_span nn" using x by blast
                  show ?thesis using lframe_typing_out[OF lr4 xn] ty3[OF xu] by simp
                qed
                have lr5: "lframe (ptr_span pp) T4 T5" unfolding T5_def
                proof (rule cv_stack_release_local[OF al1], intro ballI)
                  fix x assume x: "x ∈ ptr_span pp"
                  have xn: "x ∉ ptr_span nn" using x dpn by blast
                  have xc: "x ∉ ptr_span cv" using x dcp by blast
                  have "heap_typing S2 x = heap_typing S1 x" using lframe_typing_out[OF A2(1) xn] .
                  then show "heap_typing T4 x = d1 x" using ty4[OF x] tyU[OF xc] A1(2) by simp
                qed
                have frT: "lframe (elX pp nn cv) t T5"
                  by (rule lframe_mono[OF lframe_trans[OF lframe_trans[OF lr3 lr4] lr5]]) blast
                have s3: "sdisj q T3" unfolding T3_def
                  by (rule sdisj_rel_w8[OF al3 sdt sskeep_sdisj[OF skT2]])
                have s4: "sdisj q T4" unfolding T4_def
                  by (rule sdisj_rel_cv[OF al2 s3 sskeep_sdisj[OF sk1]])
                have s5: "sdisj q T5" unfolding T5_def by (rule sdisj_rel_cv[OF al1 s4 sd])
                have r3: "root_ptr_valid (heap_typing t) cv"
                  by (rule root_ptr_valid_cong[OF rv3]) (use CT in blast)
                have r4: "root_ptr_valid (heap_typing T3) nn"
                  by (rule root_ptr_valid_cong[OF rvUn]) (use ty3 in blast)
                have r5: "root_ptr_valid (heap_typing T4) pp"
                  by (rule root_ptr_valid_cong[OF rvUp]) (use ty4 in blast)
                note RL = el_release_rep[OF frU sfs eU cU frT oy rt']
                show ?thesis using r3 r4 r5 s5 RL unfolding T3_def T4_def T5_def by auto
              qed
              done
          qed
          done
      qed
      done
  qed
  done

lemma elim_var_fail:
  fixes cp :: "8 word ptr"
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and ed: "elim_fn_distinct"
    and E: "einv H F ss" and okk: "ok (sb ss)"
    and v: "v < nv (sb ss)" "v ∉ selim ss" "v ∉ sfroz ss" "ass (sb ss) ! v = 2"
    and rvo: "root_ptr_valid (heap_typing s) cp" and dout: "ptr_span cp ∩ sr.ssfp s q = {}"
  shows "ms_simp_eliminate_var' q (int v) cp ∙ s ?⦃λres t. res = Result 0 ⟶ (∃S. sr.simp_rep t q S) ∧ otyk q s t⦄"
proof -
  note OH = ocp_hyp_holds[of q]
  have eb: "ebase H F ss" using E by (simp add: einv_def)
  obtain R X Z where w2: "simp_wf_full2 H F R X Z ss" using eb unfolding ebase_def by blast
  have w: "simp_wf_full H F R X Z ss" using w2 by (simp add: simp_wf_full2_def)
  note D = simp_wf_fullD[OF w]
  have us: "s_use_simp ss" using eb by (simp add: ebase_def)
  have vb: "int v < 2^31" using D(5) v(1) by simp
  have sv: "svar_ok ss (int v)" using D(4,6,7) v(1) by (simp add: svar_ok_def)
  have usC: "(use_simplification_C (heap_MsSimpSolver_C s q) ≠ 0) = s_use_simp ss" by (rule simp_rep_use_simp[OF r])
  have lf: "nat (int v) < length (siget SFrozen ss)" using v(1) D(6) by simp
  have le: "nat (int v) < length (siget SElim ss)" using v(1) D(7) by simp
  note Fz = simp_rep_scell[OF r of_nat_0_le_iff lf] and El = simp_rep_scell[OF r of_nat_0_le_iff le]
  have f0: "s_frozen ss ! v = 0" "s_elim ss ! v = 0" using v(1-3) by (auto simp: sfroz_def selim_def)
  have A: "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
            (MsIntVec_C.data_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(q→[''base_C'', ''assigns_C'']))) +⇩p int v)) ∧
           sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word)
            (MsIntVec_C.data_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(q→[''base_C'', ''assigns_C'']))) +⇩p int v))) = 2"
    using simp_rep_ass_cell[OF r, of "int v"] v(1,4) by simp
  have qv: "IS_VALID(MsSimpSolver_C) s q" by (rule sr.simp_rep_valid[OF r])
  have bv: "IS_VALID(MsSolver_C) s (bp q)" by (rule simp_bp_valid[OF qv])
  note OR = sr_simp_rep_occ[OF r]
  have lx: "length (s_occ ss) = nv (sb ss)" using D(12) us by simp
  have lo: "v < length (s_occ ss)" using lx v(1) by simp
  have sz: "unat (MsOccurrenceVec_C.size_C (heap_MsOccurrenceVec_C s (socc q))) = length (s_occ ss)"
    by (rule occ_rep_len[OF OR])
  have su: "unat (SCAST(32 signed → 64) (word_of_nat v :: 32 signed word)) = v"
    using ev_scast_unat[of "int v"] vb by simp
  have ks: "okeep q s s" using sd by (simp add: okeep_def)
  have nsb: "typ_uinfo_t TYPE(8 word) ≠ typ_uinfo_t TYPE(stack_byte)" by simp
  have TOT: "ms_simp_eliminate_var' q (int v) cp ∙ s ⦃λres t. sdisj q t ∧ otyk q s t ∧ (∃S. sr.simp_rep t q S)⦄"
    unfolding el_fold3
    supply simp_var'_vcg[OF r vb, runs_to_vcg]
    apply runs_to_vcg
    apply (all ‹(solves ‹use sv usC us Fz El f0 A qv bv in ‹simp››)?›)
    subgoal premises P using P(6) sz su lo by (simp add: word_le_nat_alt)
    subgoal by (rule occ_cell_valid[OF OR]) (use lo occ_rep_cap[OF OR] in simp)
    subgoal premises P
    proof -
      note CL = runs_to_partial_runs_to_fuse[OF OH[unfolded ocp_hyp_def, THEN conjunct1, rule_format, OF ks]
                  ms_simp_clean_occ'_wf[OF r D(1) us vb]]
      show ?thesis
        apply (rule runs_to_weaken[OF CL])
        subgoal premises Q for res t
        proof -
          have rt: "sr.simp_rep t q (clean_occ_eff ss v)" and wo: "simp_wf_occ H F R X Z (clean_occ_eff ss v)"
            and st: "simp_step q s t" and kt: "okeep q s t" and rs: "res = Result 1"
            using Q sv lo by (auto split: if_splits)
          have wc: "simp_wf_full H F R X Z (clean_occ_eff ss v)"
            using wo D(2) by (simp add: simp_wf_full_def simp_lens_def clean_occ_eff_def)
          have ndc: "¬ snd (s_occ (clean_occ_eff ss v) ! v)" using lo by (simp add: clean_occ_eff_def)
          have ot: "otyk q s t" by (rule simp_step_otyk[OF st])
          have dt: "ptr_span cp ∩ sr.ssfp t q = {}" using ot ec_cell_ok[OF rvo nsb] dout by (auto simp: otyk_def)
          have rvt: "root_ptr_valid (heap_typing t) cp"
            by (rule root_ptr_valid_cong[OF rvo]) (use ot ec_cell_ok[OF rvo nsb] dout in ‹auto simp: otyk_def›)
          note EC = el_cells_rep[OF ed E okk v wc disjI2[OF refl] ndc refl rt kt refl rvt dt]
          show ?thesis
            unfolding rs apply simp
            apply (rule runs_to_weaken[OF EC])
            using otyk_trans[OF ot] by blast
        qed
        done
    qed
    subgoal premises P
    proof -
      have ndx: "¬ snd (s_occ ss ! v)" using P(7) occ_rep_dirty[OF OR lo] by simp
      show ?thesis by (rule el_cells_rep[OF ed E okk v w disjI1[OF refl] ndx refl r ks refl rvo dout])
    qed
    done
  show ?thesis
    by (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF TOT]]) auto
qed

section ‹3. Garbage collection failure›

lemma gdead_simp_rep:
  assumes r0: "sr.simp_rep s0 q ss0" and da0: "arena_fp s0 ptr ∩ sr.ssfp s0 q = {}"
    and gd: "gdead (bp q) ptr s0 t" and ck: "cks q t"
  shows "∃S T'. sr.simp_rep t q S ∧ arena_rep t ptr T' ∧ arena_fp t ptr ∩ sr.ssfp t q = {} ∧ GC.gstep (bp q) ptr s0 {} t"
proof -
  obtain T' where dd: "Dead t (bp q)" and ar: "arena_rep t ptr T'"
    and dbs: "arena_fp t ptr ∩ sfp t (bp q) = {}" and gs: "GC.gstep (bp q) ptr s0 {} t"
    using gd by (auto simp: gdead_def)
  obtain cs' where b: "solver_rep t (bp q) cs'" using dd by (auto simp: Dead_def)
  obtain B where fB: "sfresh s0 (sfp s0 (bp q) ∪ arena_fp s0 ptr) B"
    and fr: "lframe (sfp s0 (bp q) ∪ arena_fp s0 ptr ∪ B ∪ {}) s0 t"
    and sub: "sfp t (bp q) ∪ arena_fp t ptr ⊆ sfp s0 (bp q) ∪ arena_fp s0 ptr ∪ B"
    using gs by (auto simp: GC.gstep_def)
  have dA: "(sfp s0 (bp q) ∪ arena_fp s0 ptr ∪ B) ∩ sr.sofp s0 q = {}"
    by (rule frame_sfresh_disj[OF fB])
       (use sr.simp_rep_sofp_sfp[OF r0] da0 sr.sofp_ssfp[of s0 q]
            sr.simp_rep_typed[OF r0] sr.simp_rep_stack_disj[OF r0] in auto)
  have fr': "lframe (sfp s0 (bp q) ∪ arena_fp s0 ptr ∪ B) s0 t" using fr by simp
  have bd: "sfp t (bp q) ∩ sr.sofp s0 q = {}" using sub dA by blast
  note K = simp_rep_keep_any[OF r0 fr' dA b bd cks_hooks[OF b ck]]
  have dso: "arena_fp t ptr ∩ sr.sofp t q = {}" using K sub dA by blast
  have da_span: "arena_fp t ptr ∩ ptr_span q = {}"
  proof -
    have "ptr_span q = ptr_span (bp q) ∪ (ptr_span q - ptr_span (bp q))"
      using bp_span_sub[of q] by blast
    moreover have "ptr_span (bp q) ⊆ sfp t (bp q)" by (rule span_sfp)
    moreover have "ptr_span q - ptr_span (bp q) ⊆ sr.sofp t q" by (auto simp: sr.sofp_def)
    ultimately show ?thesis using dbs dso by blast
  qed
  have dss: "arena_fp t ptr ∩ sr.ssfp t q = {}"
    using dbs dso da_span by (auto simp: sr.ssfp_def)
  show ?thesis using K ar dss gs by blast
qed

lemma sgc_rel_rep:
  assumes al: "(ptr, d) ∈ stack_allocs 1 𝒮 TYPE(MsArena_C) (heap_typing s)"
    and ru: "sr.simp_rep u q su" and ar: "arena_rep u ptr T'" and du: "arena_fp u ptr ∩ sr.ssfp u q = {}"
    and tyu: "∀x∈ptr_span ptr. heap_typing u x = d x"
  shows "ms_arena_release' ptr ∙ u
           ⦃λ_ t6. ∃S. sr.simp_rep (heap_MsArena_C.stack_ptr_release 1 ptr t6) q S⦄"
proof -
  show ?thesis
    apply (rule runs_to_weaken[OF ms_arena_release'_spec_tk[OF ar]])
    subgoal premises Q6 for r6 t6
    proof -
      have fr6: "lframe (arena_fp u ptr) u t6" and k6: "GC.tkeep ptr u t6" using Q6 by simp_all
      have rt6: "sr.simp_rep t6 q su ∧ sr.ssfp t6 q = sr.ssfp u q"
        by (rule sr.simp_rep_frame[OF ru fr6 du])
      have tyt: "∀x∈ptr_span ptr. heap_typing t6 x = d x"
        using tyu k6 by (auto simp: GC.tkeep_def)
      have spu: "ptr_span ptr ⊆ arena_fp u ptr" by (rule arena_span_sub)
      have dt6: "ptr_span ptr ∩ sr.ssfp t6 q = {}" using rt6 du spu by blast
      have lr: "lframe (ptr_span ptr) t6 (heap_MsArena_C.stack_ptr_release 1 ptr t6)"
        by (rule arena_stack_release_local[OF al tyt])
      have "sr.simp_rep (heap_MsArena_C.stack_ptr_release 1 ptr t6) q su"
        using sr.simp_rep_frame[OF conjunct1[OF rt6] lr dt6] by blast
      then show ?thesis by blast
    qed
    done
qed

lemma rtp_not0_bind:
  assumes "⋀x t'. g x ∙ t' ?⦃λres u. res = Result (0::8 word) ⟶ P u⦄"
  shows "(f >>= g) ∙ t ?⦃λres u. res = Result (0::8 word) ⟶ P u⦄"
proof -
  have T: "f ∙ t ?⦃λ_ _. True⦄"
    by ((simp; fail) | simp add: top_fun_def[symmetric])
  show ?thesis
    apply runs_to_vcg
    apply (rule runs_to_partial_weaken[OF T])
    using assms by (auto split: exception_or_result_splits)
qed

lemma sgc_on_fail:
  assumes r: "sr.simp_rep s q ss" and on: "s_use_simp ss" and nf: "¬ failed (sb ss)"
    and sd: "sdisj q s" and ok: "ca_ok ss"
    and sw: "swf H R X Z ((sb ss)⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈)"
    and sa: "srefs (cleanup_eff ss) ⊆ arefs (ar (sb ss))"
  shows "ms_simp_garbage_collect' q ∙ s ?⦃λres t. res = Result 0 ⟶ (∃S. sr.simp_rep t q S)⦄"
proof -
  define c0 where "c0 = (sb (cleanup_eff ss))⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈"
  let ?c = "sb ss" let ?ss1 = "cleanup_eff ss" let ?c1 = "sb (cleanup_eff ss)"
  let ?S = "ar ?c" let ?xf = "a_xfield (ar ?c)"
  note sw0 = swfD[OF sw]
  have "arena_wf' ((ar ?c)⦇a_xfield := x⦈)" using sw0(6) unfolding SW5_def by simp
  then have aw: "arena_wfx (ar ?c)" unfolding arena_wfx_def by blast
  have ca: "set (cls ?c) ⊆ arefs (ar ?c)"
  proof -
    have "set (cls ?c) ⊆ db_refs (drop_refs R ((sb ss)⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈)) ∪ R"
      by (auto simp: db_refs_drop)
    moreover have "db_refs (drop_refs R ((sb ss)⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈)) ⊆ arefs (ar ?c)"
      using swf_reloc_hyps(11,12)[OF sw refl, of x "{}" id 0] by (auto simp: db_refs_def)
    moreover have "R ⊆ arefs (ar ?c)" using sw0(6) unfolding SW5_def by auto
    ultimately show ?thesis by blast
  qed
  have c1: "?c1 = ?c⦇cls := filter (cu_keep ?c) (cls ?c)⦈"
    by (simp add: cleanup_eff_def occ_clean_all_eff_def)
  have e0: "c0 = ((sb ss)⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈)⦇cls := filter (cu_keep (sb ss)) (cls (sb ss))⦈"
    by (simp add: c0_def c1)
  have sw1: "swf H {} X Z c0" using swf_cleanup[OF sw] unfolding e0 by simp
  have arc1: "ar ?c1 = ?S" using c1 by simp
  have Sc0: "(ar c0)⦇a_xfield := ?xf⦈ = ?S" by (simp add: c0_def arc1)
  have c0c1: "c0⦇ar := ?S⦈ = ?c1" by (simp add: c0_def c1)
  show ?thesis
    unfolding ms_simp_garbage_collect'_def
    apply runs_to_vcg
    subgoal using simp_rep_failed[OF r] nf by simp
    subgoal premises P for d ptr vs
    proof -
      let ?s1 = "heap_MsArena_C.stack_ptr_acquire (Suc 0) vs ptr d s"
      let ?own = "ptr_val ptr"
      have al: "(ptr, d) ∈ stack_allocs 1 𝒮 TYPE(MsArena_C) (heap_typing s)" using P(3) by simp
      note sfa = stack_alloc_facts[OF al]
      have A1: "lframe (ptr_span ptr) s ?s1" "heap_typing ?s1 = d" using arena_stack_acquire[OF al, of vs] by simp_all
      have dps: "ptr_span ptr ∩ sr.ssfp s q = {}" using sr.simp_rep_stack_disj[OF r] sfa(2) by blast
      have r1: "sr.simp_rep ?s1 q ss ∧ sr.ssfp ?s1 q = sr.ssfp s q"
        by (rule sr.simp_rep_frame[OF r A1(1)]) (use dps in blast)
      have v1: "IS_VALID(MsArena_C) ?s1 ptr" using core.root_ptr_valid_ptr_valid[OF sfa(3)] A1(2) by simp
      have sk1: "sskeep q s ?s1" by (rule sk_acq_MsArena_C[OF sskeep_refl[OF sd] P(3)])
      have fl1: "(extra_clause_field_C (heap_MsArena_C ?s1 (PTR(MsArena_C) &(q→[''base_C'', ''arena_C'']))) ≠ 0) = ?xf"
      proof -
        have AR1: "arena_rep ?s1 (sar (bp q)) (ar ?c)" using solver_rep_arena[OF sr.simp_rep_base[OF conjunct1[OF r1]]] .
        show ?thesis unfolding base_arena_ptr using AR1 unfolding arena_rep_def by blast
      qed
      note INIT = runs_to_partial_runs_to_fuse[OF ms_arena_init'_sk[OF sk1]
                    runs_to_partial_runs_to_fuse[OF ms_arena_init_unchanged_typing ms_arena_init'_spec[OF v1]]]
      show ?thesis
        apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF INIT]])
        subgoal premises Q for r2 s2
        proof -
          have rv: "r2 = Result ()" by (cases r2) (simp_all add: default_unit_def)
          have sk2: "sskeep q s s2" and i2: "arena_rep s2 ptr (empty_arena ?xf)" and af2: "arena_fp s2 ptr = ptr_span ptr"
            and f12: "lframe (ptr_span ptr) ?s1 s2" using Q fl1 by simp_all
          have ty2: "heap_typing s2 = d" using Q A1(2) by (auto simp: unchanged_typing_on_def equal_on_def fun_eq_iff)
          have r2: "sr.simp_rep s2 q ss ∧ sr.ssfp s2 q = sr.ssfp s q"
            using sr.simp_rep_frame[OF conjunct1[OF r1] f12] dps r1 by auto
          note CU2 = runs_to_partial_runs_to_fuse[OF ms_simp_cleanup_clauses'_sk[OF sk2]
                       ms_simp_cleanup_clauses'_spec[OF conjunct1[OF r2] _ aw ca]]
          show ?thesis
            unfolding rv
            apply (simp only: case_exception_or_result_Result)
            apply runs_to_vcg
            apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF CU2]])
            subgoal using ok .
            subgoal premises Q3 for r3 s3
            proof -
              have e3: "r3 = Result 1" and r3: "sr.simp_rep s3 q ?ss1" and st3: "simp_step q s2 s3" and sk3: "sskeep q s s3"
                using Q3 nf by simp_all
              obtain B3 where b3: "sfresh s2 (sr.ssfp s2 q) B3" "lframe (sr.ssfp s2 q ∪ B3) s2 s3"
                  "sr.ssfp s3 q ⊆ sr.ssfp s2 q ∪ B3"
                using st3 by (auto simp: simp_step_def)
              have a3: "arena_rep s3 ptr (empty_arena ?xf) ∧ arena_fp s3 ptr = arena_fp s2 ptr ∧ B3 ∩ arena_fp s3 ptr = {}"
                by (rule arena_rep_frame_sfresh[OF i2 b3(2) b3(1)]) (use dps r2 af2 in auto)
              have dps3: "ptr_span ptr ∩ sr.ssfp s3 q = {}" using b3(3) a3 af2 dps r2 by blast
              have ty3: "∀x∈ptr_span ptr. heap_typing s3 x = d x"
                using lframe_typing_out[OF b3(2)] dps r2 a3 af2 ty2 by blast
              have rb3: "solver_rep s3 (bp q) ?c1" by (rule sr.simp_rep_base[OF r3])
              have dt3: "arena_fp s3 ptr ∩ sfp s3 (bp q) = {}"
                using dps3 a3 af2 sr.sfp_ssfp[of s3 q] by blast
              have dts3: "arena_fp s3 ptr ∩ sr.ssfp s3 q = {}" using dps3 a3 af2 by simp
              have G3': "gstX (bp q) ptr ?S {} id (empty_arena ?xf) ?c1 s3"
                unfolding gstX_def using rb3 a3 dt3 relinvX_init[of ?S id ?xf] arc1 by (simp add: empty_arena_def)
              have G3s: "sgstX q ptr ?S {} id (empty_arena ?xf) ?ss1 s3"
                unfolding sgstX_def using r3 G3' dts3 sskeep_sdisj[OF sk3] by simp
              have nrS: "∀s∈set (a_slots ?S). ¬ s_reloced s"
                using swf_reloc_hyps(2)[OF sw1 refl] by (simp add: c0_def c1)
              have u1: "s_use_simp ?ss1" using on by (simp add: cleanup_eff_def occ_clean_all_eff_def)
              have nf1: "¬ failed (sb ?ss1)" using nf c1 by simp
              note SRon = runs_to_partial_runs_to_fuse[OF ms_simp_reloc_all'_sk[OF sk3]
                            ms_simp_reloc_all'_on[OF G3s aw nrS u1 nf1 sa]]
              show ?thesis
                unfolding e3
                apply (simp only: case_exception_or_result_Result)
                apply runs_to_vcg
                apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF SRon]])
                subgoal premises S4 for r4 s4
                proof -
                  have sk4: "sskeep q s s4" using S4 by blast
                  consider (sfail) "r4 = Result 0" "sgdead q ptr s3 s4"
                    | (sok) R1 ρ1 T1 where "r4 = Result 1" "sgstX q ptr ?S R1 ρ1 T1 (sren ?ss1 ?S R1 ρ1 ?own) s4"
                        "R1 = srefs ?ss1" "sgstep q ptr s3 {} s4"
                    using S4 by auto
                  then show ?thesis
                  proof cases
                    case sfail
                    obtain ssd T' where ru: "sr.simp_rep s4 q ssd" and ar: "arena_rep s4 ptr T'"
                      and du: "arena_fp s4 ptr ∩ sr.ssfp s4 q = {}" and tk: "GC.tkeep ptr s3 s4"
                      using sfail(2) by (auto simp: sgdead_def sr.SDead_def sgstep_def)
                    have ty4: "∀x∈ptr_span ptr. heap_typing s4 x = d x"
                      using ty3 tk by (auto simp: GC.tkeep_def)
                    show ?thesis
                      supply runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF sgc_rel_rep[OF al ru ar du ty4]], runs_to_vcg]
                      using sfail(1) by (simp; runs_to_vcg; auto)
                  next
                    case sok
                    let ?ss4 = "sren ?ss1 ?S R1 ρ1 ?own"
                    have r4: "sr.simp_rep s4 q ?ss4" and da4: "arena_fp s4 ptr ∩ sr.ssfp s4 q = {}"
                      using sok(2) by (simp_all add: sgstX_def)
                    have ty4: "∀x∈ptr_span ptr. heap_typing s4 x = d x"
                      using ty3 sok(4) by (auto simp: sgstep_def GC.tkeep_def)
                    have sbe: "sb ?ss4 = c0⦇ar := gc_mark ?S R1 ρ1 ?own⦈" by (simp add: c0_def sren_def)
                    have G4: "gstX (bp q) ptr ?S R1 ρ1 T1 (c0⦇ar := gc_mark ?S R1 ρ1 ?own⦈) s4"
                      using sok(2) sbe by (simp add: sgstX_def)
                    note CK4 = ms_solver_reloc_all'_ck[OF cks_from_rep[OF r4 sskeep_sdisj[OF sk4]], of "bp q" ptr]
                    note RA = runs_to_partial_runs_to_fuse[OF CK4 ms_solver_reloc_all'_swf[OF sw1 Sc0[symmetric] G4]]
                    show ?thesis
                      unfolding sok(1)
                      apply (simp only: case_exception_or_result_Result)
                      apply runs_to_vcg
                      apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF RA]])
                      subgoal premises Q5 for r5 t
                      proof -
                        have ck5: "cks q t" using Q5 by blast
                        consider (fail) "r5 = Result 0" "gdead (bp q) ptr s4 t"
                          | (ok5) "r5 = Result 1"
                          using Q5 by auto
                        then show ?thesis
                        proof cases
                          case fail
                          obtain su T' where ru: "sr.simp_rep t q su" and ar: "arena_rep t ptr T'"
                            and du: "arena_fp t ptr ∩ sr.ssfp t q = {}" and gs: "GC.gstep (bp q) ptr s4 {} t"
                            using gdead_simp_rep[OF r4 da4 fail(2) ck5] by blast
                          have tyt: "∀x∈ptr_span ptr. heap_typing t x = d x"
                            using ty4 gs by (auto simp: GC.gstep_def GC.tkeep_def)
                          show ?thesis
                            supply runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF sgc_rel_rep[OF al ru ar du tyt]], runs_to_vcg]
                            using fail(1) by (simp; runs_to_vcg; auto)
                        next
                          case ok5
                          show ?thesis
                            using ok5 apply simp
                            by (intro rtp_not0_bind; runs_to_vcg; simp)
                        qed
                      qed
                      done
                  qed
                qed
                done
            qed
            done
        qed
        done
    qed
    done
qed

lemma sgc_wf_fail:
  assumes r: "sr.simp_rep s q ss" and w: "simp_wf_occ H F R X Z ss" and on: "s_use_simp ss"
    and nf: "¬ failed (sb ss)" and sd: "sdisj q s"
  shows "ms_simp_garbage_collect' q ∙ s ?⦃λres t. res = Result 0 ⟶ (∃S. sr.simp_rep t q S)⦄"
proof -
  let ?x = "a_xfield (ar (sb ss))"
  have sw: "swf H R X Z ((sb ss)⦇ar := (ar (sb ss))⦇a_xfield := ?x⦈⦈)"
    using simp_wf_occD(2)[OF w] by simp
  have ok: "ca_ok ss" by (rule simp_wf_occ_ca_ok[OF w on nf])
  note sa = simp_wf_occ_srefs_cleanup[OF w on]
  show ?thesis by (rule sgc_on_fail[OF r on nf sd ok sw sa])
qed

lemma check_garbage_fail:
  assumes r: "sr.simp_rep s q ss" and w: "simp_wf_occ H F R X Z ss" and on: "s_use_simp ss"
    and nf: "¬ failed (sb ss)" and sd: "sdisj q s"
    and h: "coll_hook (hooks (sb ss)) = ptr_val core.simp_collect_hook" and hn: "coll_hook (hooks (sb ss)) ≠ 0"
  shows "ms_solver_check_garbage' (bp q) fr ∙ s ?⦃λres t. res = Result 0 ⟶ (∃S. sr.simp_rep t q S)⦄"
proof -
  note GC = runs_to_partial_runs_to_fuse[OF sgc_wf_fail[OF r w on nf sd] ms_simp_garbage_collect'_wf[OF r w on nf sd]]
  have TOT: "ms_solver_check_garbage' (bp q) fr ∙ s ⦃λres t. res = Result 0 ⟶ (∃S. sr.simp_rep t q S)⦄"
  proof (rule ms_solver_check_garbage'_hook[OF r nf h hn])
    show "ms_simp_garbage_collect' q ∙ s ⦃λres t. (res = Result 0 ∨ res = Result 1) ∧ (res = Result 0 ⟶ (∃S. sr.simp_rep t q S))⦄"
      by (rule runs_to_weaken[OF GC]) auto
    show "solver_fail' (bp q) ∙ s ⦃λres t. res = Result 0 ⟶ (∃S. sr.simp_rep t q S)⦄"
      by (rule runs_to_weaken[OF solver_fail'_sfailed[OF r]]) (auto simp: sfailed_def)
  qed (use sskeep_refl[OF sd] in simp)
  show ?thesis by (rule runs_to_partial_of_runs_to[OF TOT])
qed

lemma sgc_off_fail:
  assumes r: "sr.simp_rep s q ss" and off: "¬ s_use_simp ss" and nf: "¬ failed (sb ss)"
    and sd: "sdisj q s" and ok: "ca_ok ss"
    and sw: "swf H R X Z ((sb ss)⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈)"
  shows "ms_simp_garbage_collect' q ∙ s ?⦃λres t. res = Result 0 ⟶ (∃S. sr.simp_rep t q S)⦄"
proof -
  define c0 where "c0 = (sb (cleanup_eff ss))⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈"
  let ?c = "sb ss" let ?ss1 = "cleanup_eff ss" let ?c1 = "sb (cleanup_eff ss)"
  let ?S = "ar ?c" let ?xf = "a_xfield (ar ?c)"
  note sw0 = swfD[OF sw]
  have "arena_wf' ((ar ?c)⦇a_xfield := x⦈)" using sw0(6) unfolding SW5_def by simp
  then have aw: "arena_wfx (ar ?c)" unfolding arena_wfx_def by blast
  have ca: "set (cls ?c) ⊆ arefs (ar ?c)"
  proof -
    have "set (cls ?c) ⊆ db_refs (drop_refs R ((sb ss)⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈)) ∪ R"
      by (auto simp: db_refs_drop)
    moreover have "db_refs (drop_refs R ((sb ss)⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈)) ⊆ arefs (ar ?c)"
      using swf_reloc_hyps(11,12)[OF sw refl, of x "{}" id 0] by (auto simp: db_refs_def)
    moreover have "R ⊆ arefs (ar ?c)" using sw0(6) unfolding SW5_def by auto
    ultimately show ?thesis by blast
  qed
  have c1: "?c1 = ?c⦇cls := filter (cu_keep ?c) (cls ?c)⦈"
    by (simp add: cleanup_eff_def occ_clean_all_eff_def)
  have e0: "c0 = ((sb ss)⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈)⦇cls := filter (cu_keep (sb ss)) (cls (sb ss))⦈"
    by (simp add: c0_def c1)
  have sw1: "swf H {} X Z c0" using swf_cleanup[OF sw] unfolding e0 by simp
  have arc1: "ar ?c1 = ?S" using c1 by simp
  have Sc0: "(ar c0)⦇a_xfield := ?xf⦈ = ?S" by (simp add: c0_def arc1)
  have c0c1: "c0⦇ar := ?S⦈ = ?c1" by (simp add: c0_def c1)
  show ?thesis
    unfolding ms_simp_garbage_collect'_def
    apply runs_to_vcg
    subgoal using simp_rep_failed[OF r] nf by simp
    subgoal premises P for d ptr vs
    proof -
      let ?s1 = "heap_MsArena_C.stack_ptr_acquire (Suc 0) vs ptr d s"
      let ?own = "ptr_val ptr"
      have al: "(ptr, d) ∈ stack_allocs 1 𝒮 TYPE(MsArena_C) (heap_typing s)" using P(3) by simp
      note sfa = stack_alloc_facts[OF al]
      have A1: "lframe (ptr_span ptr) s ?s1" "heap_typing ?s1 = d" using arena_stack_acquire[OF al, of vs] by simp_all
      have dps: "ptr_span ptr ∩ sr.ssfp s q = {}" using sr.simp_rep_stack_disj[OF r] sfa(2) by blast
      have r1: "sr.simp_rep ?s1 q ss ∧ sr.ssfp ?s1 q = sr.ssfp s q"
        by (rule sr.simp_rep_frame[OF r A1(1)]) (use dps in blast)
      have v1: "IS_VALID(MsArena_C) ?s1 ptr" using core.root_ptr_valid_ptr_valid[OF sfa(3)] A1(2) by simp
      have sk1: "sskeep q s ?s1" by (rule sk_acq_MsArena_C[OF sskeep_refl[OF sd] P(3)])
      have fl1: "(extra_clause_field_C (heap_MsArena_C ?s1 (PTR(MsArena_C) &(q→[''base_C'', ''arena_C'']))) ≠ 0) = ?xf"
      proof -
        have AR1: "arena_rep ?s1 (sar (bp q)) (ar ?c)" using solver_rep_arena[OF sr.simp_rep_base[OF conjunct1[OF r1]]] .
        show ?thesis unfolding base_arena_ptr using AR1 unfolding arena_rep_def by blast
      qed
      note INIT = runs_to_partial_runs_to_fuse[OF ms_arena_init'_sk[OF sk1]
                    runs_to_partial_runs_to_fuse[OF ms_arena_init_unchanged_typing ms_arena_init'_spec[OF v1]]]
      show ?thesis
        apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF INIT]])
        subgoal premises Q for r2 s2
        proof -
          have rv: "r2 = Result ()" by (cases r2) (simp_all add: default_unit_def)
          have sk2: "sskeep q s s2" and i2: "arena_rep s2 ptr (empty_arena ?xf)" and af2: "arena_fp s2 ptr = ptr_span ptr"
            and f12: "lframe (ptr_span ptr) ?s1 s2" using Q fl1 by simp_all
          have ty2: "heap_typing s2 = d" using Q A1(2) by (auto simp: unchanged_typing_on_def equal_on_def fun_eq_iff)
          have r2: "sr.simp_rep s2 q ss ∧ sr.ssfp s2 q = sr.ssfp s q"
            using sr.simp_rep_frame[OF conjunct1[OF r1] f12] dps r1 by auto
          note CU2 = runs_to_partial_runs_to_fuse[OF ms_simp_cleanup_clauses'_sk[OF sk2]
                       ms_simp_cleanup_clauses'_spec[OF conjunct1[OF r2] _ aw ca]]
          show ?thesis
            unfolding rv
            apply (simp only: case_exception_or_result_Result)
            apply runs_to_vcg
            apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF CU2]])
            subgoal using ok .
            subgoal premises Q3 for r3 s3
            proof -
              have e3: "r3 = Result 1" and r3: "sr.simp_rep s3 q ?ss1" and st3: "simp_step q s2 s3" and sk3: "sskeep q s s3"
                using Q3 nf by simp_all
              obtain B3 where b3: "sfresh s2 (sr.ssfp s2 q) B3" "lframe (sr.ssfp s2 q ∪ B3) s2 s3"
                  "sr.ssfp s3 q ⊆ sr.ssfp s2 q ∪ B3"
                using st3 by (auto simp: simp_step_def)
              have a3: "arena_rep s3 ptr (empty_arena ?xf) ∧ arena_fp s3 ptr = arena_fp s2 ptr ∧ B3 ∩ arena_fp s3 ptr = {}"
                by (rule arena_rep_frame_sfresh[OF i2 b3(2) b3(1)]) (use dps r2 af2 in auto)
              have dps3: "ptr_span ptr ∩ sr.ssfp s3 q = {}" using b3(3) a3 af2 dps r2 by blast
              have ty3: "∀x∈ptr_span ptr. heap_typing s3 x = d x"
                using lframe_typing_out[OF b3(2)] dps r2 a3 af2 ty2 by blast
              have rb3: "solver_rep s3 (bp q) ?c1" by (rule sr.simp_rep_base[OF r3])
              have dt3: "arena_fp s3 ptr ∩ sfp s3 (bp q) = {}"
                using dps3 a3 af2 sr.sfp_ssfp[of s3 q] by blast
              have da3: "arena_fp s3 ptr ∩ sr.ssfp s3 q = {}" using dps3 a3 af2 by simp
              have G3: "gstX (bp q) ptr ((ar c0)⦇a_xfield := ?xf⦈) {} id (empty_arena ?xf)
                          (c0⦇ar := gc_mark ((ar c0)⦇a_xfield := ?xf⦈) {} id ?own⦈) s3"
                unfolding gstX_def gc_mark_empty Sc0 c0c1
                using rb3 a3 dt3 relinvX_init[of ?S id ?xf] arc1 by (simp add: empty_arena_def)
              note CK3 = ms_solver_reloc_all'_ck[OF cks_from_rep[OF r3 sskeep_sdisj[OF sk3]], of "bp q" ptr]
              note RA = runs_to_partial_runs_to_fuse[OF CK3 ms_solver_reloc_all'_swf[OF sw1 refl G3]]
              have uss: "s_use_simp ?ss1 = s_use_simp ss" by (simp add: cleanup_eff_def occ_clean_all_eff_def)
              have nf1: "¬ failed ?c1" using nf c1 by simp
              have SR: "ms_simp_reloc_all' q ptr ∙ s3 ⦃λres t. t = s3 ∧ res = Result 1⦄"
                using ms_simp_reloc_all'_off[OF r3, of ptr] off uss nf1 by simp
              show ?thesis
                unfolding e3
                apply (simp only: case_exception_or_result_Result)
                apply runs_to_vcg
                apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF SR]])
                subgoal premises S4 for r4 s4
                  using S4
                  apply clarsimp
                  apply runs_to_vcg
                  apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF RA]])
                  subgoal premises Q5 for r5 t
                  proof -
                    have ck5: "cks q t" using Q5 by blast
                    consider (fail) "r5 = Result 0" "gdead (bp q) ptr s3 t"
                      | (ok5) "r5 = Result 1"
                      using Q5 by auto
                    then show ?thesis
                    proof cases
                      case fail
                      obtain su T' where ru: "sr.simp_rep t q su" and ar: "arena_rep t ptr T'"
                        and du: "arena_fp t ptr ∩ sr.ssfp t q = {}" and gs: "GC.gstep (bp q) ptr s3 {} t"
                        using gdead_simp_rep[OF r3 da3 fail(2) ck5] by blast
                      have tyt: "∀x∈ptr_span ptr. heap_typing t x = d x"
                        using ty3 gs by (auto simp: GC.gstep_def GC.tkeep_def)
                      show ?thesis
                        supply runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF sgc_rel_rep[OF al ru ar du tyt]], runs_to_vcg]
                        using fail(1) by (simp; runs_to_vcg; auto)
                    next
                      case ok5
                      show ?thesis
                        using ok5 apply simp
                        by (intro rtp_not0_bind; runs_to_vcg; simp)
                    qed
                  qed
                  done
                done
            qed
            done
        qed
        done
    qed
    done
qed

lemma solver_gc_off_fail:
  assumes r: "sr.simp_rep s q ss" and off: "¬ s_use_simp ss" and nf: "¬ failed (sb ss)"
    and sd: "sdisj q s" and ok: "ca_ok ss"
    and sw: "swf H R X Z ((sb ss)⦇ar := (ar (sb ss))⦇a_xfield := x⦈⦈)"
    and h: "coll_hook (hooks (sb ss)) = ptr_val core.simp_collect_hook" and hn: "coll_hook (hooks (sb ss)) ≠ 0"
  shows "ms_solver_garbage_collect' (bp q) ∙ s ?⦃λres t. res = Result 0 ⟶ (∃S. sr.simp_rep t q S)⦄"
proof -
  note GC = runs_to_partial_runs_to_fuse[OF sgc_off_fail[OF r off nf sd ok sw]
              ms_simp_garbage_collect'_off_fr[OF r off nf sd ok sw]]
  have TOT: "ms_solver_garbage_collect' (bp q) ∙ s ⦃λres t. res = Result 0 ⟶ (∃S. sr.simp_rep t q S)⦄"
    by (rule ms_solver_garbage_collect'_hook[OF r nf h hn runs_to_weaken[OF GC]]) auto
  show ?thesis by (rule runs_to_partial_of_runs_to[OF TOT])
qed

section ‹4. Entry simplification failure (‹ms_solver_simplify'›)›

lemma simp_db_ck: "cks q s ⟹ simp_db p out ∙ s ?⦃λ_ t. cks q t⦄"
  unfolding simp_db_def
  supply ckv[where q=q, runs_to_vcg]
  apply runs_to_vcg apply (all ‹ck?›) done

lemma simp_tail_fail_s:
  assumes r: "sr.simp_rep u q ss1" and sd: "sdisj q u" and gp: "GPf2 H F R X Z ss1"
    and lo: "ssloc q u (ptr_span out)" and vo: "IS_VALID(8 word) u out"
  shows "simp_tail (bp q) out ∙ u ⦃λr v. smstep q u (ptr_span out) v ∧ sskeep q u v ∧
           (∀x∈ptr_span out. heap_typing v x = heap_typing u x) ∧
           (r = Result 0 ⟶ (∃S. sr.simp_rep v q S))⦄"
proof -
  note rb = sr.simp_rep_base[OF r]
  have G: "simp_wf_occ H F R X Z ss1" "s_use_simp ss1" "¬ failed (sb ss1)"
    "coll_hook (hooks (sb ss1)) = ptr_val core.simp_collect_hook" "coll_hook (hooks (sb ss1)) ≠ 0"
    using gp unfolding GPf2_def GPf_def GPw_def by blast+
  have cellok: "(∀x∈ptr_span out. heap_typing v x = heap_typing u x) ∧ ssloc q v (ptr_span out) ∧ IS_VALID(8 word) v out"
    if "smstep q u {} v" for v
    using smstep_cell[OF that lo] vo by simp
  have dead_rep: "smstep q u (ptr_span out) v ∧ sskeep q u v ∧ (∀x∈ptr_span out. heap_typing v x = heap_typing u x) ∧
      (Result (0::8 word) = Result 0 ⟶ (∃S. sr.simp_rep v q S))"
    if "smstep q u {} v" "sskeep q u v" "∃S. sr.simp_rep v q S" for v
    using that cellok[OF that(1)] smstep_mono[OF that(1)] by simp
  note CGF = check_garbage_fail[OF r G(1,2,3) sd G(4,5)]
  have CG0: "ms_solver_check_garbage' (bp q) fr ∙ u ⦃λres v. sskeep q u v ∧ simp_step q u v ∧
         ((res = Result 0 ∧ Dead v (bp q)) ∨ (res = Result 1 ∧ (∃ss2. sr.simp_rep v q ss2 ∧ GQf3 H F ss1 ss2)))⦄" for fr
    using cg_hyp_full3[of q H F R X Z] r sd gp unfolding cg_hyp_def by blast
  have CG': "ms_solver_check_garbage' (bp q) fr ∙ u ⦃λres v. (res = Result 0 ⟶ (∃S. sr.simp_rep v q S)) ∧
         sskeep q u v ∧ simp_step q u v ∧
         ((res = Result 0 ∧ Dead v (bp q)) ∨ (res = Result 1 ∧ (∃ss2. sr.simp_rep v q ss2 ∧ GQf3 H F ss1 ss2)))⦄" for fr
    by (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF CGF CG0]]) auto
  show ?thesis
    unfolding simp_tail_unf
    apply runs_to_vcg
    subgoal by (rule solver_rep_valid[OF rb])
    apply (rule runs_to_weaken[OF CG'])
    subgoal premises Q for r1 v1
    proof -
      have st1: "smstep q u {} v1" and k1: "sskeep q u v1" using Q simp_step_smstep by blast+
      consider (d) "r1 = Result 0" "∃S. sr.simp_rep v1 q S"
        | (o) ss2 where "r1 = Result 1" "sr.simp_rep v1 q ss2" "GQf3 H F ss1 ss2" using Q by blast
      then show ?thesis
      proof cases
        case d
        then show ?thesis using dead_rep[OF st1 k1] by simp
      next
        case (o ss2)
        note r2 = o(2) and rb2 = sr.simp_rep_base[OF o(2)]
        have sd2: "sdisj q v1" using k1 by (simp add: sskeep_def)
        have w02: "W0 (sb ss2)" by (rule GQf3_W0[OF o(3)])
        note RB0 = lift_base[OF r2 sd2 ms_solver_rebuild_order_heap'_W0[OF rb2 w02]
                     ms_solver_rebuild_order_heap'_sk[OF sskeep_refl[OF sd2]] Int_empty_left]
        note RB = runs_to_partial_runs_to_fuse[OF ms_solver_rebuild_order_heap'_ck[OF cks_from_rep[OF r2 sd2]] RB0]
        show ?thesis
          unfolding o(1)
          apply simp
          apply runs_to_vcg
          apply (rule runs_to_weaken[OF RB])
          subgoal premises U for r2' v2
          proof -
            have ck2: "cks q v2" and st2: "smstep q v1 {} v2" and k2: "sskeep q v1 v2" and ss2: "sstep v1 (bp q) {} v2"
              using U by simp_all
            have st12: "smstep q u {} v2" by (rule smstep_trans0[OF st1 st2])
            have k12: "sskeep q u v2" by (rule sskeep_trans[OF k1 k2])
            consider (d2) "r2' = Result 0" "Dead v2 (bp q)"
              | (o2) HH IX where "r2' = Result 1" "solver_rep v2 (bp q) (rebuild_eff (sb ss2) HH IX)" "rebuild_ok (sb ss2) HH IX"
              using U by blast
            then show ?thesis
            proof cases
              case d2
              have "∃S. sr.simp_rep v2 q S" using sstep_dead_rep[OF r2 ss2 Int_empty_left d2(2) ck2] by blast
              then show ?thesis using d2(1) dead_rep[OF st12 k12] by simp
            next
              case (o2 HH IX)
              let ?c3 = "rebuild_eff (sb ss2) HH IX"
              have r3: "sr.simp_rep v2 q (ss2⦇sb := ?c3⦈)"
                by (rule rep_after[OF r2 ss2 _ sskeep_ssded[OF k2] o2(2)]) (simp_all add: rebuild_eff_def)
              have sd3: "sdisj q v2" using k2 by (simp add: sskeep_def)
              note C2 = cellok[OF st12]
              note DB0 = lift_base[OF r3 sd3 simp_db_spec[OF o2(2) ssloc_sloc[OF conjunct1[OF conjunct2[OF C2]]] conjunct2[OF conjunct2[OF C2]]]
                           simp_db_sk[OF sskeep_refl[OF sd3]] ssloc_sofp[OF conjunct1[OF conjunct2[OF C2]]]]
              note DB = runs_to_partial_runs_to_fuse[OF simp_db_ck[OF cks_from_rep[OF r3 sd3]] DB0]
              show ?thesis
                unfolding o2(1)
                apply simp
                apply (rule runs_to_weaken[OF DB])
                subgoal premises V for r3' w
                proof -
                  have ck3: "cks q w" and st3: "smstep q v2 (ptr_span out) w" and k3: "sskeep q v2 w"
                    and ss3: "sstep v2 (bp q) (ptr_span out) w"
                    and ty3: "∀x∈ptr_span out. heap_typing w x = heap_typing v2 x"
                    using V by simp_all
                  have st: "smstep q u (ptr_span out) w" by (rule smstep_trans0[OF st12 st3])
                  have k: "sskeep q u w" by (rule sskeep_trans[OF k12 k3])
                  have ty: "∀x∈ptr_span out. heap_typing w x = heap_typing u x" using ty3 C2 by simp
                  have R0: "r3' = Result 0 ⟶ (∃S. sr.simp_rep w q S)"
                  proof
                    assume "r3' = Result 0"
                    then have dd3: "Dead w (bp q)" using V by auto
                    show "∃S. sr.simp_rep w q S"
                      using sstep_dead_rep[OF r3 ss3 ssloc_sofp[OF conjunct1[OF conjunct2[OF C2]]] dd3 ck3] by blast
                  qed
                  show ?thesis using st k ty R0 by simp
                qed
                done
            qed
          qed
          done
      qed
    qed
    done
qed

lemma simp_rm_fail_s:
  assumes r: "sr.simp_rep t q ss" and w1: "swf H R X Z (sb ss)" and d1: "dl (sb ss) = 0"
    and rsR: "remove_satisfied (cfg (sb ss)) ⟹ R = {}"
    and sd: "sdisj q t" and lo: "ssloc q t (ptr_span out)" and vo: "IS_VALID(8 word) t out"
    and gp: "GPf2 H F R X Z (ss⦇sb := simp_removed (sb ss)⦈)"
  shows "simp_rm (bp q) out ∙ t ⦃λr u. smstep q t (ptr_span out) u ∧ sskeep q t u ∧
           (∀x∈ptr_span out. heap_typing u x = heap_typing t x) ∧
           (r = Result 0 ⟶ (∃S. sr.simp_rep u q S))⦄"
proof -
  let ?c1 = "sb ss" let ?c2 = "remove_satisfied_eff ?c1 True"
  let ?S = "ss⦇sb := simp_removed (sb ss)⦈"
  note rb = sr.simp_rep_base[OF r]
  have RS1: "ms_solver_remove_satisfied' (bp q) (PTR(MsCRefVec_C) &(bp q→[''learnts_C''])) ∙ t ⦃λres u. sstep t (bp q) {} u ∧
     ((res = Result 1 ∧ solver_rep u (bp q) ?c2 ∧ swf H R X Z ?c2) ∨ (res = Result 0 ∧ Dead u (bp q)))⦄"
    using ms_solver_remove_satisfied'_swf[OF rb w1 d1, of True] by simp
  note L10 = lift_base[OF r sd RS1 ms_solver_remove_satisfied'_sk[OF sskeep_refl[OF sd]] Int_empty_left]
  note L1 = runs_to_partial_runs_to_fuse[OF ms_solver_remove_satisfied'_ck[OF cks_from_rep[OF r sd]] L10]
  have cellok: "(∀x∈ptr_span out. heap_typing v x = heap_typing t x) ∧ ssloc q v (ptr_span out) ∧ IS_VALID(8 word) v out"
    if "smstep q t {} v" for v
    using smstep_cell[OF that lo] vo by simp
  have dead_rep: "smstep q t (ptr_span out) v ∧ sskeep q t v ∧ (∀x∈ptr_span out. heap_typing v x = heap_typing t x) ∧
      (Result (0::8 word) = Result 0 ⟶ (∃S. sr.simp_rep v q S))"
    if "smstep q t {} v" "sskeep q t v" "∃S. sr.simp_rep v q S" for v
    using that cellok[OF that(1)] smstep_mono[OF that(1)] by simp
  have tail: "simp_tail (bp q) out ∙ v ⦃λr u. smstep q t (ptr_span out) u ∧ sskeep q t u ∧
      (∀x∈ptr_span out. heap_typing u x = heap_typing t x) ∧ (r = Result 0 ⟶ (∃S. sr.simp_rep u q S))⦄"
    if rv: "sr.simp_rep v q ?S" and st: "smstep q t {} v" and k: "sskeep q t v" for v
  proof -
    have lv: "ssloc q v (ptr_span out)" and vv: "IS_VALID(8 word) v out" using cellok[OF st] by simp_all
    have sdv: "sdisj q v" using k by (simp add: sskeep_def)
    show ?thesis
    proof (rule runs_to_weaken[OF simp_tail_fail_s[OF rv sdv gp lv vv]])
      fix r u assume P: "smstep q v (ptr_span out) u ∧ sskeep q v u ∧ (∀x∈ptr_span out. heap_typing u x = heap_typing v x) ∧
                         (r = Result 0 ⟶ (∃S. sr.simp_rep u q S))"
      have "smstep q t (ptr_span out) u ∧ sskeep q t u ∧ (∀x∈ptr_span out. heap_typing u x = heap_typing t x)"
        by (rule seq_cell[OF st k lo]) (use P in simp)
      then show "smstep q t (ptr_span out) u ∧ sskeep q t u ∧ (∀x∈ptr_span out. heap_typing u x = heap_typing t x) ∧
          (r = Result 0 ⟶ (∃S. sr.simp_rep u q S))" using P by simp
    qed
  qed
  show ?thesis
    unfolding simp_rm_def
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF L1])
    subgoal premises A for r1 t1
    proof (cases "r1 = Result 0")
      case True
      then have ck1: "cks q t1" and st1: "smstep q t {} t1" and k1: "sskeep q t t1"
        and ss1: "sstep t (bp q) {} t1" and dd1: "Dead t1 (bp q)" using A by auto
      have ex1: "∃S. sr.simp_rep t1 q S" using sstep_dead_rep[OF r ss1 Int_empty_left dd1 ck1] by blast
      show ?thesis using True dead_rep[OF st1 k1 ex1] by (simp; runs_to_vcg; simp)
    next
      case False
      then have r1: "r1 = Result 1" and R1: "solver_rep t1 (bp q) ?c2" and W2: "swf H R X Z ?c2"
        and st1: "smstep q t {} t1" and k1: "sskeep q t t1" and ss1: "sstep t (bp q) {} t1" using A by auto
      have r2: "sr.simp_rep t1 q (ss⦇sb := ?c2⦈)" by (rule rep_after[OF r ss1 _ sskeep_ssded[OF k1] R1]) simp_all
      have rsf: "(remove_satisfied_C (heap_MsSolver_C t1 (bp q)) ≠ 0) = remove_satisfied (cfg ?c1)"
        using solver_rep_scalars_heap[OF R1] by (simp add: scalars_fields_def)
      show ?thesis
      proof (cases "remove_satisfied (cfg ?c1)")
        case False
        have e: "simp_removed ?c1 = ?c2" using False by (simp add: simp_removed_def)
        show ?thesis
          using r1 apply simp
          apply runs_to_vcg
          subgoal by (rule solver_rep_valid[OF R1])
          subgoal using rsf False by simp
          subgoal by (rule runs_to_weaken[OF tail[OF _ st1 k1]]) (use r2 e in simp_all)
          done
      next
        case True
        let ?c3 = "remove_satisfied_eff ?c2 False"
        have e: "simp_removed ?c1 = ?c3" using True by (simp add: simp_removed_def)
        have R0: "R = {}" by (rule rsR[OF True])
        have d2: "dl ?c2 = 0" using d1 by simp
        have sd1: "sdisj q t1" using k1 by (simp add: sskeep_def)
        have RS2: "ms_solver_remove_satisfied' (bp q) (PTR(MsCRefVec_C) &(q→[''base_C'', ''clauses_C''])) ∙ t1 ⦃λres u. sstep t1 (bp q) {} u ∧
           ((res = Result 1 ∧ solver_rep u (bp q) ?c3 ∧ swf H R X Z ?c3) ∨ (res = Result 0 ∧ Dead u (bp q)))⦄"
        proof -
          have ep: "PTR(MsCRefVec_C) &(q→[''base_C'', ''clauses_C'']) = cvp (bp q) (rf False)"
            by (simp only: base_clauses_ptr rf_def if_False)
          have lr0: "¬ False ⟹ R = {}" using R0 by simp
          show ?thesis unfolding ep by (rule ms_solver_remove_satisfied'_swf[OF R1 W2 d2 lr0])
        qed
        note L20 = lift_base[OF r2 sd1 RS2 ms_solver_remove_satisfied'_sk[OF sskeep_refl[OF sd1]] Int_empty_left]
        note L2 = runs_to_partial_runs_to_fuse[OF ms_solver_remove_satisfied'_ck[OF cks_from_rep[OF r2 sd1]] L20]
        show ?thesis
          using r1 apply simp
          apply runs_to_vcg
          subgoal by (rule solver_rep_valid[OF R1])
           prefer 2 subgoal using rsf True by simp
          apply (rule runs_to_weaken[OF L2])
          subgoal premises B for r2' t2
          proof -
            have ck2: "cks q t2" and ss2: "sstep t1 (bp q) {} t2" using B by simp_all
            have st2: "smstep q t {} t2" using smstep_trans0[OF st1] B by blast
            have k2: "sskeep q t t2" using sskeep_trans[OF k1] B by blast
            show ?thesis
            proof (cases "r2' = Result 0")
              case True
              then have dd2: "Dead t2 (bp q)" using B by auto
              have ex2: "∃S. sr.simp_rep t2 q S" using sstep_dead_rep[OF r2 ss2 Int_empty_left dd2 ck2] by blast
              show ?thesis using True dead_rep[OF st2 k2 ex2] by (simp; runs_to_vcg; simp)
            next
              case False
              then have r2': "r2' = Result 1" and R2: "solver_rep t2 (bp q) ?c3"
                and kk: "sskeep q t1 t2" using B by auto
              have r3: "sr.simp_rep t2 q (ss⦇sb := ?c3⦈)"
                using rep_after[OF r2 ss2 _ sskeep_ssded[OF kk] R2] by simp
              show ?thesis
                using r2' apply simp
                apply runs_to_vcg
                by (rule runs_to_weaken[OF tail[OF _ st2 k2]]) (use r3 e in simp_all)
            qed
          qed
          done
      qed
    qed
    done
qed

lemma simp_body_fail_s:
  assumes r: "sr.simp_rep s1 q ss" and w: "swf H R X Z (sb ss)" and okc: "ok (sb ss)" and d0: "tlim (sb ss) = []"
    and rsR: "remove_satisfied (cfg (sb ss)) ⟹ R = {}" and sd: "sdisj q s1"
    and lc: "ssloc q s1 (ptr_span cf)" and rc: "root_ptr_valid (heap_typing s1) cf"
    and lo: "ssloc q s1 (ptr_span out)" and vo: "IS_VALID(8 word) s1 out"
    and dco: "ptr_span cf ∩ ptr_span out = {}"
    and GPI: "⋀c1. SPropagate.spg_post H R X Z (sb ss) c1 cref_undef ⟹ GPf2 H F R X Z (ss⦇sb := simp_removed c1⦈)"
  shows "simp_body (bp q) out cf ∙ s1 ⦃λr t. smstep q s1 (ptr_span cf ∪ ptr_span out) t ∧ sskeep q s1 t ∧
           (∀x∈ptr_span cf. heap_typing t x = heap_typing s1 x) ∧ (∀x∈ptr_span out. heap_typing t x = heap_typing s1 x) ∧
           (r = Result 0 ⟶ (∃S. sr.simp_rep t q S))⦄"
proof -
  let ?X = "ptr_span cf ∪ ptr_span out" and ?cs = "sb ss"
  note rb = sr.simp_rep_base[OF r]
  have vc: "IS_VALID(32 word) s1 cf" by (rule core.root_ptr_valid_ptr_valid[OF rc])
  note PG = ms_solver_propagate'_swf_ty0[OF rb w okc ssloc_sloc[OF lc] vc]
  note L0 = lift_base[OF r sd PG ms_solver_propagate'_sk[OF sskeep_refl[OF sd]] ssloc_sofp[OF lc]]
  note L = runs_to_partial_runs_to_fuse[OF ms_solver_propagate'_ck[OF cks_from_rep[OF r sd]] L0]
  define BP where "BP = (λ(r::(unit, 8 word) exception_or_result) t. smstep q s1 ?X t ∧ sskeep q s1 t ∧ (∀x∈ptr_span cf. heap_typing t x = heap_typing s1 x) ∧
                              (∀x∈ptr_span out. heap_typing t x = heap_typing s1 x) ∧
                              (r = Result 0 ⟶ (∃S. sr.simp_rep t q S)))"
  show ?thesis
    unfolding simp_body_def
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF L])
    subgoal premises P for r1 t1
    proof -
      have ck1: "cks q t1" and st1: "smstep q s1 (ptr_span cf) t1" and k1: "sskeep q s1 t1"
        and ss1: "sstep s1 (bp q) (ptr_span cf) t1"
        and tc1: "∀x∈ptr_span cf. heap_typing t1 x = heap_typing s1 x" using P by simp_all
      note O1 = smstep_cell[OF st1 lo]
      have lo1: "ssloc q t1 (ptr_span out)" and vo1: "IS_VALID(8 word) t1 out"
        and to1: "∀x∈ptr_span out. heap_typing t1 x = heap_typing s1 x" using O1 dco vo by (auto simp: Int_commute)
      have lc1: "ssloc q t1 (ptr_span cf)" by (rule ssloc_step[OF st1 tc1 lc])
      have vc1: "IS_VALID(32 word) t1 cf"
        using core.root_ptr_valid_ptr_valid[OF root_ptr_valid_cong[OF rc tc1]] by simp
      have sd1: "sdisj q t1" using k1 by (simp add: sskeep_def)
      have BPI: "BP r u" if "smstep q t1 (ptr_span out) u" "sskeep q t1 u"
        "∀x∈ptr_span out. heap_typing u x = heap_typing t1 x" "r = Result 0 ⟶ (∃S. sr.simp_rep u q S)" for r u
      proof -
        have "smstep q s1 (ptr_span cf ∪ ptr_span out) u" by (rule smstep_trans[OF st1 that(1) lc1])
        moreover have "∀x∈ptr_span cf. heap_typing u x = heap_typing t1 x"
          using smstep_cell[OF that(1) lc1] dco by blast
        ultimately show ?thesis using that tc1 to1 sskeep_trans[OF k1 that(2)] by (simp add: BP_def)
      qed
      show ?thesis
      proof (cases "r1 = Result 0")
        case True
        then have dd: "Dead t1 (bp q)" using P by simp
        have ex1: "∃S. sr.simp_rep t1 q S" using sstep_dead_rep[OF r ss1 ssloc_sofp[OF lc] dd ck1] by blast
        have B: "BP (Result 0) t1" by (rule BPI[OF smstep_refl sskeep_refl[OF sd1]]) (use ex1 in simp_all)
        show ?thesis using True B by (simp add: BP_def; runs_to_vcg; simp)
      next
        case False
        then obtain c1 where r1: "r1 = Result 1" and R1: "solver_rep t1 (bp q) c1"
          and pp: "SPropagate.spg_post H R X Z ?cs c1 (heap_w32 t1 cf)" using P by auto
        have pr: "prel ?cs c1" by (rule SPropagate.spg_postD(1)[OF pp])
        have hk: "hooks c1 = hooks ?cs" using pr by (simp add: prel_def)
        have r1s: "sr.simp_rep t1 q (ss⦇sb := c1⦈)"
          by (rule rep_after[OF r ss1 ssloc_sofp[OF lc] sskeep_ssded[OF k1] R1 hk])
        have main: "(do {
            guard (λs. IS_VALID(32 word) s cf);
            condition (λs. heap_w32 s cf ≠ 0xFFFFFFFF)
              (do {
                 guard (λs. IS_VALID(MsSolver_C) s (bp q));
                 modify (λs. heap_MsSolver_C_map (bp q) (λ_. MsSolver_C.ok_C_update (λ_. 0) (heap_MsSolver_C s (bp q))) s);
                 guard (λs. IS_VALID(8 word) s out);
                 modify (heap_w8_update (λh. h(out := 0)));
                 return 1
               })
              (do {
                 guard (λs. IS_VALID(MsSolver_C) s (bp q));
                 ret ← gets (λs. 0 ≤ sint (simpDB_assigns_C (heap_MsSolver_C s (bp q))));
                 ret ← gets (λs. ret ∧ MsIntVec_C.size_C (trail_C (heap_MsSolver_C s (bp q))) =
                                       SCAST(32 signed → 64) (simpDB_assigns_C (heap_MsSolver_C s (bp q))));
                 ret ← condition (λs. ret) (return 1)
                         (gets (λs. if 0 < sint (simpDB_props_C (heap_MsSolver_C s (bp q))) then 1 else (0::int)));
                 condition (λs. ret ≠ 0)
                   (do {
                      guard (λs. IS_VALID(8 word) s out);
                      modify (heap_w8_update (λh. h(out := 1)));
                      return 1
                    })
                   (simp_rm (bp q) out)
               })
          }) ∙ t1 ⦃BP⦄"
        proof (cases "heap_w32 t1 cf = cref_undef")
          case False
          note OK = ok_write_step[OF R1]
          let ?t2 = "heap_MsSolver_C_map (bp q) (λ_. MsSolver_C.ok_C_update (λ_. 0) (heap_MsSolver_C t1 (bp q))) t1"
          have k2: "sskeep q t1 ?t2" by (rule sskeep_smap[OF sskeep_refl[OF sd1]])
          note S2 = sstep_smstep[OF r1s OK[THEN conjunct2] Int_empty_left]
          have r2: "sr.simp_rep ?t2 q (ss⦇sb := c1⦇ok := False⦈⦈)"
            using rep_after[OF r1s OK[THEN conjunct2] Int_empty_left sskeep_ssded[OF k2] OK[THEN conjunct1]] hk by simp
          note O2 = smstep_cell[OF S2[THEN conjunct1] lo1 Int_empty_right]
          have lo2: "ssloc q ?t2 (ptr_span out)" and vo2: "IS_VALID(8 word) ?t2 out" using O2 vo1 by simp_all
          note W = out_write_step[OF OK[THEN conjunct1] ssloc_sloc[OF lo2], of 0]
          let ?t3 = "heap_w8_update (λh. h(out := 0)) ?t2"
          have k3: "sskeep q t1 ?t3" by (rule sskeep_w8[OF k2])
          note S3 = sstep_smstep[OF r2 W[THEN conjunct2, THEN conjunct1] ssloc_sofp[OF lo2]]
          have st3: "smstep q t1 (ptr_span out) ?t3" by (rule smstep_trans0[OF S2[THEN conjunct1] S3[THEN conjunct1]])
          have ty3: "∀x∈ptr_span out. heap_typing ?t3 x = heap_typing t1 x" using W O2 by simp
          have B: "BP (Result 1) ?t3" by (rule BPI[OF st3 k3 ty3]) simp
          have ne: "heap_w32 t1 cf ≠ 0xFFFFFFFF" using False by (simp add: cref_undef_def)
          show ?thesis
            apply runs_to_vcg
            using vc1 ne solver_rep_valid[OF R1] solver_rep_valid[OF OK[THEN conjunct1]] vo2 B by simp_all
        next
          case True
          have pu: "SPropagate.spg_post H R X Z ?cs c1 cref_undef" using pp True by simp
          have sw1: "swf H R X Z c1" using SPropagate.spg_post_swf(1)[OF pu] by simp
          have d1: "dl c1 = 0" using pr d0 by (simp add: prel_def dl_def)
          have rs1: "remove_satisfied (cfg c1) ⟹ R = {}" using pr rsR by (simp add: prel_def)
          have gp: "GPf2 H F R X Z ((ss⦇sb := c1⦈)⦇sb := simp_removed (sb (ss⦇sb := c1⦈))⦈)" using GPI[OF pu] by simp
          have sw1': "swf H R X Z (sb (ss⦇sb := c1⦈))" and d1': "dl (sb (ss⦇sb := c1⦈)) = 0"
            and rs1': "remove_satisfied (cfg (sb (ss⦇sb := c1⦈))) ⟹ R = {}" using sw1 d1 rs1 by simp_all
          note RM = simp_rm_fail_s[OF r1s sw1' d1' rs1' sd1 lo1 vo1 gp]
          have RM': "simp_rm (bp q) out ∙ t1 ⦃BP⦄"
            by (rule runs_to_weaken[OF RM]) (use BPI in auto)
          note W = out_write_step[OF R1 ssloc_sloc[OF lo1], of 1]
          let ?t2 = "heap_w8_update (λh. h(out := 1)) t1"
          have k2: "sskeep q t1 ?t2" by (rule sskeep_w8[OF sskeep_refl[OF sd1]])
          note S2 = sstep_smstep[OF r1s W[THEN conjunct2, THEN conjunct1] ssloc_sofp[OF lo1]]
          have B: "BP (Result 1) ?t2"
            by (rule BPI[OF S2[THEN conjunct1] k2]) (use W in simp_all)
          have eq: "heap_w32 t1 cf = 0xFFFFFFFF" using True by (simp add: cref_undef_def)
          show ?thesis
            supply RM'[runs_to_vcg]
            apply runs_to_vcg
            using vc1 eq solver_rep_valid[OF R1] vo1 B by simp_all
        qed
        show ?thesis using r1 main by (simp add: BP_def)
      qed
    qed
    done
qed

lemma ms_solver_simplify'_fail:
  assumes r: "sr.simp_rep s q ss" and I: "einv H F ss"
    and sd: "sdisj q s" and lo: "ssloc q s (ptr_span out)" and vo: "IS_VALID(8 word) s out"
  shows "ms_solver_simplify' (bp q) out ∙ s ?⦃λr t. r = Result 0 ⟶ (∃S. sr.simp_rep t q S)⦄"
proof -
  obtain R X Z where wF: "simp_wf_full2 H F R X Z ss" using I unfolding einv_def ebase_def by blast
  have u: "s_use_simp ss" and h: "coll_hook (hooks (sb ss)) = ptr_val core.simp_collect_hook"
    and hn: "coll_hook (hooks (sb ss)) ≠ 0" and nrs: "¬ remove_satisfied (cfg (sb ss))"
    and lr: "lrn (sb ss) = []"
    using I by (auto simp: einv_def ebase_def)
  have le: "lent ss" by (rule lent_nil[OF lr])
  have w0: "simp_wf_occ H F R X Z ss" and ls: "simp_lens ss" and qn: "qnt ss"
    using wF by (simp_all add: simp_wf_full2_def simp_wf_full_def)
  note xf = spg_xf_holds[of H R X Z]
  have sw: "swf H R X Z (sb ss)" by (rule simp_wf_occD(2)[OF w0])
  have rsR: "remove_satisfied (cfg (sb ss)) ⟹ R = {}" using nrs by simp
  have pnv: "nv c1 = nv (sb ss)" if "SPropagate.spg_post H R X Z (sb ss) c1 cr" for c1 cr
    using SPropagate.spg_postD(1)[OF that] by (simp add: prel_def)
  have GPI: "GPf2 H F R X Z (ss⦇sb := simp_removed c1⦈)"
    if okS: "ok (sb ss)" and d0: "tlim (sb ss) = []" and pp: "SPropagate.spg_post H R X Z (sb ss) c1 cref_undef" for c1
  proof -
    have w1: "simp_wf_occ H F R X Z (ss⦇sb := simp_removed c1⦈)" by (rule spg_removed_simp_wf[OF w0 d0 okS le xf nrs pp])
    have nf: "¬ failed (simp_removed c1)"
      using swfD(1)[OF simp_wf_occD(2)[OF w1]] by (simp add: W0_def)
    have hk: "hooks (simp_removed c1) = hooks (sb ss)" using SPropagate.spg_postD(1)[OF pp] by (simp add: prel_def)
    have l1: "simp_lens (ss⦇sb := simp_removed c1⦈)" using ls pnv[OF pp] by (simp add: simp_lens_sb)
    show ?thesis using w1 u nf hk h hn l1 qn by (simp add: GPf2_def GPf_def GPw_def)
  qed
  note rb = sr.simp_rep_base[OF r]
  have SC: "(MsSolver_C.ok_C (heap_MsSolver_C s (bp q)) ≠ 0) = ok (sb ss)"
    using solver_rep_scalars_heap[OF rb] by (simp add: scalars_fields_def)
  have TLs: "unat (MsIntVec_C.size_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(bp q→[''trail_lim_C''])))) = length (tlim (sb ss))"
    using irep_len[OF solver_rep_ivec[OF rb, of ITrailLim]] by simp
  have TOT: "ms_solver_simplify' (bp q) out ∙ s ⦃λr t. r = Result 0 ⟶ (∃S. sr.simp_rep t q S)⦄"
    unfolding simp_unf
    apply runs_to_vcg
    apply (all ‹(solves ‹simp›)?›)
    subgoal by (rule solver_rep_valid[OF rb])
    subgoal by (rule runs_to_weaken[OF solver_fail'_sfailed[OF r]]) (auto simp: sfailed_def)
    subgoal by (rule vo)
    subgoal premises A for d ptr vs
    proof -
      have al: "(ptr, d) ∈ stack_allocs 1 𝒮 TYPE(32 word) (heap_typing s)" using A(4) by simp
      have okc: "ok (sb ss)" using A(3) SC by simp
      have d0: "tlim (sb ss) = []" using A(2) TLs by (simp add: unat_eq_zero)
      note sfa = stack_alloc_facts[OF al]
      have dco: "ptr_span ptr ∩ ptr_span out = {}" using sfa(2) lo by (auto simp: ssloc_def)
      have dpq: "ptr_span ptr ∩ ptr_span q = {}"
        using sfa(2) sr.simp_rep_stack_disj[OF r] sr.span_ssfp[of q s] by blast
      define Rr where "Rr = (λ(r::(unit, 8 word) exception_or_result) u. r = Result 0 ⟶ (∃S. sr.simp_rep u q S))"
      have W: "simp_body (bp q) out ptr ∙ (heap_w32.stack_ptr_acquire 1 vs ptr d s) ⦃λr t. (∀i<1. root_ptr_valid (heap_typing t) (ptr +⇩p int i)) ∧
                 smstep q s (ptr_span out) (heap_w32.stack_ptr_release 1 ptr t) ∧ Rr r (heap_w32.stack_ptr_release 1 ptr t)⦄"
      proof (rule w32_stack_wrapS[OF r al])
        fix s1 assume e1: "s1 = heap_w32.stack_ptr_acquire 1 vs ptr d s" and r1: "sr.simp_rep s1 q ss"
          and sf1: "sr.ssfp s1 q = sr.ssfp s q" and "IS_VALID(32 word) s1 ptr"
          and rv1: "root_ptr_valid (heap_typing s1) ptr" and lc1: "ssloc q s1 (ptr_span ptr)" and f1: "lframe (ptr_span ptr) s s1"
        have k1: "sskeep q s s1" by (rule sskeep_frame[OF sskeep_refl[OF sd] f1 dpq]) (simp add: e1)
        have sd1: "sdisj q s1" using k1 by (simp add: sskeep_def)
        have ty: "∀x∈ptr_span out. heap_typing s1 x = heap_typing s x" using lframe_typing_out[OF f1] dco by blast
        have lo1: "ssloc q s1 (ptr_span out)" using lo ty sf1 stack_free_pt[of _ "heap_typing s1" "heap_typing s"]
          by (auto simp: ssloc_def)
        have vo1: "IS_VALID(8 word) s1 out" using lframe_valid[OF f1, of out] dco vo by (simp add: Int_commute)
        show "simp_body (bp q) out ptr ∙ s1 ⦃λr t. smstep q s1 (ptr_span ptr ∪ ptr_span out) t ∧
                (∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧ Rr r t⦄"
          unfolding Rr_def
          by (rule runs_to_weaken[OF simp_body_fail_s[OF r1 sw okc d0 rsR sd1 lc1 rv1 lo1 vo1 dco GPI[OF okc d0]]]) auto
      next
        fix r t assume a: "Rr r t" "ptr_span ptr ∩ sr.ssfp t q = {}" "lframe (ptr_span ptr) t (heap_w32.stack_ptr_release 1 ptr t)"
        show "Rr r (heap_w32.stack_ptr_release 1 ptr t)"
          using a(1) sr.simp_rep_frame[OF _ a(3) a(2)] unfolding Rr_def by blast
      qed
      show ?thesis
        apply (simp only: One_nat_def[symmetric])
        by (rule runs_to_weaken[OF W[unfolded Rr_def]]) auto
    qed
    done
  show ?thesis by (rule runs_to_partial_of_runs_to[OF TOT])
qed

section ‹5. Variable-elimination loop failure (‹ms_simp_eliminate'›)›

lemma eo_rel_fail:
  assumes r: "sr.simp_rep s q ss" and k: "sskeep q s0 s"
  shows "eo_rel q ∙ s ?⦃λres t. res = Exn 0 ⟶ (∃S. sr.simp_rep t q S)⦄"
proof -
  have TOT: "eo_rel q ∙ s ⦃λres t. res = Exn 0 ⟶ (∃S. sr.simp_rep t q S)⦄"
    unfolding eo_rel_def
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF eo_vclear[OF r k, where f=STouched, simplified]])
    subgoal premises P1 for r1 t1
    proof -
      have k1: "sskeep q s0 t1" and r1: "sr.simp_rep t1 q (siset STouched [] ss)" using P1 by simp_all
      have rv1: "r1 = Result ()" by (cases r1) (simp_all add: default_unit_def)
      show ?thesis
        unfolding rv1 apply simp apply runs_to_vcg
        subgoal by (rule sr.simp_rep_valid[OF r1])
        apply (rule runs_to_weaken[OF eo_occ_loop2[OF r1 k1 refl]])
        subgoal premises P2 for r2 t2
        proof -
          obtain i where rv: "r2 = Result i" and rl: "rl_inv t1 q (siset STouched [] ss) i t2"
            and len: "length (s_occ (siset STouched [] ss)) ≤ unat i" and k2: "sskeep q s0 t2"
            using P2 by blast
          show ?thesis
            unfolding rv apply simp apply runs_to_vcg
            apply (rule runs_to_weaken[OF eo_occ_clear[OF r1 rl len k2]])
            subgoal premises P3 for r3 t3
            proof -
              let ?s3 = "(siset STouched [] ss)⦇s_occ := []⦈"
              have k3: "sskeep q s0 t3" and r3: "sr.simp_rep t3 q ?s3" using P3 by simp_all
              have rv3: "r3 = Result ()" by (cases r3) (simp_all add: default_unit_def)
              show ?thesis
                unfolding rv3 apply simp apply runs_to_vcg
                apply (rule runs_to_weaken[OF eo_vclear[OF r3 k3, where f=SDirty, simplified]])
                subgoal premises P4 for r4 t4
                proof -
                  let ?s4 = "siset SDirty [] ?s3"
                  have k4: "sskeep q s0 t4" and r4: "sr.simp_rep t4 q ?s4" using P4 by simp_all
                  have rv4: "r4 = Result ()" by (cases r4) (simp_all add: default_unit_def)
                  show ?thesis
                    unfolding rv4 apply simp apply runs_to_vcg
                    apply (rule runs_to_weaken[OF eo_vclear[OF r4 k4, where f=SNocc, simplified]])
                    subgoal premises P5 for r5 t5
                    proof -
                      let ?s5 = "siset SNocc [] ?s4"
                      have k5: "sskeep q s0 t5" and r5: "sr.simp_rep t5 q ?s5" using P5 by simp_all
                      have rv5: "r5 = Result ()" by (cases r5) (simp_all add: default_unit_def)
                      show ?thesis
                        unfolding rv5 apply simp apply runs_to_vcg
                        apply (rule runs_to_weaken[OF eo_heap_clear[OF r5 k5]])
                        subgoal premises P6 for r6 t6
                        proof -
                          let ?s6 = "?s5⦇s_eheap := [], s_eix := replicate (length (s_eix ?s5)) (-1)⦈"
                          have k6: "sskeep q s0 t6" and r6: "sr.simp_rep t6 q ?s6" using P6 by simp_all
                          have rv6: "r6 = Result ()" by (cases r6) (simp_all add: default_unit_def)
                          show ?thesis
                            unfolding rv6 apply simp apply runs_to_vcg
                            apply (rule runs_to_weaken[OF eo_queue_clear[OF r6 k6, of 1]])
                            subgoal premises P7 for r7 t7
                            proof -
                              from P7 consider (ok) "r7 = Result 1"
                                | (fl) "r7 = Result 0" "sr.simp_rep t7 q ?s6" by blast
                              then show ?thesis
                              proof cases
                                case ok then show ?thesis by simp
                              next
                                case fl
                                show ?thesis
                                  using fl(1) apply simp apply runs_to_vcg
                                  by (rule runs_to_weaken[OF solver_fail'_sfailed[OF fl(2)]]) (auto simp: sfailed_def)
                              qed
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
        done
    qed
    done
  show ?thesis by (rule runs_to_partial_of_runs_to[OF TOT])
qed

lemma eo_fin_fail:
  assumes r: "sr.simp_rep s q ss" and k: "sskeep q s0 s"
    and nf: "¬ failed (sb ss)" and sw: "swf H R X Z (sb ss)" and xf: "a_xfield (ar (sb ss))"
    and oe: "s_occ ss = []" and de: "s_dirty_occ ss = []"
    and h: "coll_hook (hooks (sb ss)) = ptr_val core.simp_collect_hook" and hn: "coll_hook (hooks (sb ss)) ≠ 0"
  shows "eo_fin q ∙ s ?⦃λres t. res = Exn 0 ⟶ (∃S. sr.simp_rep t q S)⦄"
proof -
  let ?c1 = "(sb ss)⦇cfg := (cfg (sb ss))⦇remove_satisfied := True⦈⦈"
  let ?c2 = "?c1⦇ar := (ar ?c1)⦇a_xfield := False⦈⦈"
  let ?ss1 = "ss⦇s_use_simp := False⦈"
  let ?ss2 = "?ss1⦇sb := ?c1⦈" let ?ss3 = "?ss2⦇sb := ?c2⦈"
  let ?t1 = "heap_MsSimpSolver_C_map q (λ_. use_simplification_C_update (λ_. 0) (heap_MsSimpSolver_C s q)) s"
  let ?t2 = "heap_MsSolver_C_map (bp q) (λ_. remove_satisfied_C_update (λ_. 1) (heap_MsSolver_C ?t1 (bp q))) ?t1"
  let ?t3 = "heap_MsSolver_C_map (bp q) (λ_. arena_C_update xf0 (heap_MsSolver_C ?t2 (bp q))) ?t2"
  have sd: "sdisj q s" using k by (simp add: sskeep_def)
  note W1 = eo_usesimp_write[OF r]
  have r1: "sr.simp_rep ?t1 q ?ss1" and sd1: "sdisj q ?t1" using W1 sd by auto
  note W2 = eo_remsat_write[OF r1]
  have r2: "sr.simp_rep ?t2 q ?ss2" and sd2: "sdisj q ?t2" using W2 sd1 by auto
  note W3 = eo_xf0_write[OF r2]
  have r3: "sr.simp_rep ?t3 q ?ss3" and sd3: "sdisj q ?t3" using W3 sd2 by auto
  have w0: "W0 ?c2" using swfD(1)[OF sw] by (simp add: W0_def dl_def)
  have rb3: "solver_rep ?t3 (bp q) ?c2" using sr.simp_rep_base[OF r3] by simp
  note RB0 = lift_base[OF r3 sd3 ms_solver_rebuild_order_heap'_W0[OF rb3 w0]
                       ms_solver_rebuild_order_heap'_sk[OF sskeep_refl[OF sd3]] Int_empty_left]
  note RB = runs_to_partial_runs_to_fuse[OF ms_solver_rebuild_order_heap'_ck[OF cks_from_rep[OF r3 sd3]] RB0]
  have TOT: "eo_fin q ∙ s ⦃λres t. res = Exn 0 ⟶ (∃S. sr.simp_rep t q S)⦄"
    unfolding eo_fin_def
    apply runs_to_vcg
    subgoal by (rule sr.simp_rep_valid[OF r])
    subgoal by (rule simp_bp_valid[OF sr.simp_rep_valid[OF r]])
    apply (rule eo_state_eq[where t="?t3"])
     apply (simp; fail)
    apply (rule runs_to_weaken[OF RB])
    subgoal premises P4 for r4 t4
    proof -
      have ck4: "cks q t4" and k4: "sskeep q ?t3 t4" and ss4: "sstep ?t3 (bp q) {} t4" using P4 by simp_all
      from P4 consider (d) "r4 = Result 0" "Dead t4 (bp q)"
        | (o) HH IX where "r4 = Result 1" "solver_rep t4 (bp q) (rebuild_eff ?c2 HH IX)" "rebuild_ok ?c2 HH IX"
        by blast
      then show ?thesis
      proof cases
        case d
        have "∃S. sr.simp_rep t4 q S" using sstep_dead_rep[OF r3 ss4 Int_empty_left d(2) ck4] by blast
        then show ?thesis using d(1) by (simp; runs_to_vcg; simp)
      next
        case (o HH IX)
        let ?c4 = "rebuild_eff ?c2 HH IX" let ?ss4 = "?ss3⦇sb := ?c4⦈"
        have r4: "sr.simp_rep t4 q ?ss4"
          by (rule rep_after[where Y="{}", OF r3 ss4 _ sskeep_ssded[OF k4] o(2)])
             (simp_all add: rebuild_eff_def)
        have sd4: "sdisj q t4" using k4 by (simp add: sskeep_def)
        have aw: "arena_wf' (ar (sb ss))" using swfD(6)[OF sw] by (simp add: SW5_def)
        have axe: "(ar (sb ss))⦇a_xfield := True⦈ = ar (sb ss)" using xf by (cases "ar (sb ss)") simp
        have cr: "cread_ok ?c4" by (rule cread_ok_xf[where x=True]) (use aw axe in ‹simp add: rebuild_eff_def›)
        have ca: "ca_ok ?ss4" using cr oe de by (simp add: ca_ok_def)
        have sw4: "swf H R X Z (?c4⦇ar := (ar ?c4)⦇a_xfield := True⦈⦈)"
        proof -
          have e: "?c4⦇ar := (ar ?c4)⦇a_xfield := True⦈⦈ = rebuild_eff ?c1 HH IX"
            using xf by (simp add: rebuild_eff_def)
          have ok1: "rebuild_ok ?c1 HH IX" using o(3) by (simp add: rebuild_ok_def)
          have s1: "swf H R X Z ?c1" using sw swf_cfg by blast
          show ?thesis unfolding e by (rule rebuild_swf[OF s1 ok1])
        qed
        have nx4: "¬ a_xfield (ar (sb ?ss4))" by (simp add: rebuild_eff_def)
        have nf4: "¬ failed (sb ?ss4)" using nf by (simp add: rebuild_eff_def)
        have h4: "coll_hook (hooks (sb ?ss4)) = ptr_val core.simp_collect_hook" "coll_hook (hooks (sb ?ss4)) ≠ 0"
          using h hn by (simp_all add: rebuild_eff_def)
        have sw4': "swf H R X Z ((sb ?ss4)⦇ar := (ar (sb ?ss4))⦇a_xfield := True⦈⦈)" using sw4 by simp
        have off4: "¬ s_use_simp ?ss4" by simp
        note GCF = solver_gc_off_fail[OF r4 off4 nf4 sd4 ca sw4' h4]
        note GCT = ms_solver_garbage_collect'_off_keep[OF r4 off4 nf4 sd4 ca nx4 sw4' h4]
        note GC = runs_to_partial_runs_to_fuse[OF GCF GCT]
        show ?thesis
          unfolding o(1)
          apply simp
          apply runs_to_vcg
          apply (rule runs_to_weaken[OF GC])
          subgoal premises P5 for r5 t5
          proof (cases "r5 = Result 0")
            case True
            then have "∃S. sr.simp_rep t5 q S" using P5 by auto
            then show ?thesis using True by (simp; runs_to_vcg; simp)
          next
            case False
            then obtain cR where "r5 = Result 1" "sr.simp_rep t5 q ((cleanup_eff ?ss4)⦇sb := cR⦈)" using P5 by auto
            then show ?thesis by (simp; runs_to_vcg; simp add: simp_bp_valid[OF sr.simp_rep_valid])
          qed
          done
      qed
    qed
    done
  show ?thesis by (rule runs_to_partial_of_runs_to[OF TOT])
qed

lemma eo_off_fail:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s"
    and w: "simp_wf_occ H F R X Z ss" and u: "s_use_simp ss" and nf: "¬ failed (sb ss)"
    and h: "coll_hook (hooks (sb ss)) = ptr_val core.simp_collect_hook" and hn: "coll_hook (hooks (sb ss)) ≠ 0"
  shows "me_off q ∙ s ?⦃λres t. res = Exn 0 ⟶ (∃S. sr.simp_rep t q S)⦄"
proof -
  note D = simp_wf_occD[OF w] simp_wfD[OF simp_wf_occD(1)[OF w]]
  have sw: "swf H R X Z (sb ss)" by (rule D(2))
  have xf: "a_xfield (ar (sb ss))" using D(10)[OF u] .
  note REL = runs_to_partial_runs_to_fuse[OF eo_rel_fail[OF r sskeep_refl[OF sd]] eo_rel_spec[OF r sskeep_refl[OF sd]]]
  show ?thesis
    unfolding me_off_def
    apply runs_to_vcg
    apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF REL]])
    subgoal premises P for r1 t1
    proof -
      have k1: "sskeep q s t1" using P by simp
      from P consider (d) "r1 = Exn 0" "∃S. sr.simp_rep t1 q S" | (o) "r1 = Result ()" "sr.simp_rep t1 q (eo_rel_eff ss)"
        by blast
      then show ?thesis
      proof cases
        case d then show ?thesis by simp
      next
        case o
        let ?e = "eo_rel_eff ss"
        have pr: "¬ failed (sb ?e)" "swf H R X Z (sb ?e)" "a_xfield (ar (sb ?e))" "s_occ ?e = []" "s_dirty_occ ?e = []"
          "coll_hook (hooks (sb ?e)) = ptr_val core.simp_collect_hook" "coll_hook (hooks (sb ?e)) ≠ 0"
          using nf sw xf h hn by simp_all
        show ?thesis
          using o(1) apply simp
          by (rule eo_fin_fail[OF o(2) k1 pr])
      qed
    qed
    done
qed

lemma eo_on_fail:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s"
    and w: "simp_wf_full2 H F R X Z ss" and u: "s_use_simp ss"
    and h: "coll_hook (hooks (sb ss)) = ptr_val core.simp_collect_hook" and hn: "coll_hook (hooks (sb ss)) ≠ 0"
  shows "eo_on q ∙ s ?⦃λres t. res = Exn 0 ⟶ (∃S. sr.simp_rep t q S)⦄"
proof -
  have w1: "simp_wf_full H F R X Z ss" using w by (simp add: simp_wf_full2_def)
  note D = simp_wf_fullD[OF w1]
  have nf: "¬ failed (sb ss)" by (rule D(4))
  have ca: "ca_ok ss" by (rule simp_wf_occ_ca_ok[OF D(1) u nf])
  have aw: "arena_wfx (ar (sb ss))"
    using swfD(6)[OF D(3)] unfolding SW5_def arena_wfx_def by (metis arena_abs.update_convs(4) arena_abs.surjective)
  have cs: "set (cls (sb ss)) ⊆ arefs (ar (sb ss))" by (rule swf_cls_arefs[OF D(3)])
  note CU = runs_to_partial_runs_to_fuse[OF ms_simp_cleanup_clauses'_sk[OF sskeep_refl[OF sd]]
              ms_simp_cleanup_clauses'_spec[OF r _ aw cs]]
  note E = simp_wf_full2_cleanup[OF w]
  let ?s1 = "cleanup_eff ss"
  show ?thesis
    unfolding eo_on_def
    apply runs_to_vcg
    apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF CU]])
    subgoal using ca .
    subgoal premises P for r1 t1
    proof -
      have r1e: "r1 = Result 1" and rt1: "sr.simp_rep t1 q ?s1" and k1: "sskeep q s t1"
        using P nf by simp_all
      have sd1: "sdisj q t1" using k1 by (simp add: sskeep_def)
      have w2: "simp_wf_full2 H F {} X Z ?s1" by (rule E(1))
      have w2o: "simp_wf_occ H F {} X Z ?s1" and nf1: "¬ failed (sb ?s1)"
        using simp_wf_fullD[OF simp_wf_full2D(1)[OF w2]] by blast+
      have h1: "coll_hook (hooks (sb ?s1)) = ptr_val core.simp_collect_hook" "coll_hook (hooks (sb ?s1)) ≠ 0"
        using h hn E(3) by simp_all
      have u1: "s_use_simp ?s1" using u E(4) by simp
      note CGF = check_garbage_fail[OF rt1 w2o u1 nf1 sd1 h1, of "garbage_frac_C (heap_MsSolver_C t1 (bp q))"]
      note CGT = ms_solver_check_garbage'_full2[OF rt1 w2 u1 sd1 h1, of "garbage_frac_C (heap_MsSolver_C t1 (bp q))"]
      note CG = runs_to_partial_runs_to_fuse[OF CGF CGT]
      show ?thesis
        unfolding r1e
        apply simp
        apply runs_to_vcg
        apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF CG]])
        subgoal premises Q for r2 t2
          using Q by (cases "r2 = Result 0"; auto; runs_to_vcg; simp)
        done
    qed
    done
qed

lemma me_tl_ok:
  "me_tl q out ∙ t ?⦃λres t'. (res = Result 0 ⟶ P t') ∧ (res = Exn 0 ⟶ Q t')⦄"
  unfolding me_tl_def
  supply runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF ms_report_eliminated_clauses'_spec[THEN iffD2, OF allI]], runs_to_vcg]
  by (runs_to_vcg; simp)

lemma me_tail_fail:
  assumes r: "sr.simp_rep u q ss" and sd: "sdisj q u" and b: "ebase H F ss"
    and oc: "∀a∈ptr_span out. a ∉ sr.ssfp u q ∧ fst (heap_typing u a) ∧ a ∉ stack_free (heap_typing u)"
    and ro: "root_ptr_valid (heap_typing u) out"
  shows "me_tail q turn_off out ∙ u ?⦃λres t. res = Result 0 ⟶ otyk q u t ∧ (∃S. sr.simp_rep t q S)⦄"
proof -
  obtain R X Z where w: "simp_wf_full2 H F R X Z ss" using b unfolding ebase_def by blast
  have w1: "simp_wf_full H F R X Z ss" using w by (simp add: simp_wf_full2_def)
  note D = simp_wf_fullD[OF w1]
  have us: "s_use_simp ss" and h: "coll_hook (hooks (sb ss)) = ptr_val core.simp_collect_hook"
    and hn: "coll_hook (hooks (sb ss)) ≠ 0" using b by (auto simp: ebase_def)
  have nf: "¬ failed (sb ss)" by (rule D(4))
  show ?thesis
  proof (cases "turn_off = 0")
    case True
    have ce: "(λs::lifted_globals. turn_off ≠ 0) = (λ_. False)" using True by simp
    note ON = runs_to_partial_runs_to_fuse[OF eo_on_fail[OF r sd w us h hn] eo_on_spec[OF r sd w us h hn]]
    show ?thesis
      unfolding me_tail_def ce condition_False
      apply runs_to_vcg
      apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF ON]])
      subgoal premises Q for res t
      proof (cases "res = Exn 0")
        case True
        then show ?thesis using Q by simp
      next
        case False
        then have "res = Result ()" using Q by blast
        then show ?thesis apply simp by (rule me_tl_ok)
      qed
      done
  next
    case False
    have ce: "(λs::lifted_globals. turn_off ≠ 0) = (λ_. True)" using False by simp
    note OFF = runs_to_partial_runs_to_fuse[OF eo_off_fail[OF r sd D(1) us nf h hn]
                 eo_off_spec[OF r sd D(1) us nf h hn, folded me_off_def]]
    show ?thesis
      unfolding me_tail_def ce condition_True
      apply runs_to_vcg
      apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF OFF]])
      subgoal premises Q for res t
      proof (cases "res = Exn 0")
        case True
        then show ?thesis using Q by simp
      next
        case False
        then have "res = Result ()" using Q by blast
        then show ?thesis apply simp by (rule me_tl_ok)
      qed
      done
  qed
qed

lemma ec_cg_fail:
  assumes r: "sr.simp_rep t q ss'" and sd: "sdisj q t" and I: "einv H F ss'"
  shows "ms_solver_check_garbage' (bp q) fr ∙ t ?⦃λres u. res = Result 0 ⟶ otyk q t u ∧ (∃S. sr.simp_rep u q S)⦄"
proof -
  obtain R X Z where w2: "simp_wf_full2 H F R X Z ss'" using I unfolding einv_def ebase_def by blast
  note D = simp_wf_fullD[OF simp_wf_full2D(1)[OF w2]]
  have us: "s_use_simp ss'" and h: "coll_hook (hooks (sb ss')) = ptr_val core.simp_collect_hook"
    and hn: "coll_hook (hooks (sb ss')) ≠ 0" using I by (auto simp: einv_def ebase_def)
  note CGF = check_garbage_fail[OF r D(1) us D(4) sd h hn, of fr]
  note CGT = ec_cg[OF r sd I, of fr]
  show ?thesis
    by (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF runs_to_partial_runs_to_fuse[OF CGF CGT]]]) auto
qed

lemma ec_fin_fail:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and ed: "elim_fn_distinct"
    and I: "einv H F ss" and ok: "ok (sb ss)"
    and vn: "v < nv (sb ss)" and ve: "v ∉ selim ss" and va: "ass (sb ss) ! v = 2"
    and rc: "root_ptr_valid (heap_typing s) c" and cd: "ptr_span c ∩ sr.ssfp s q = {}"
  shows "ec_fin q c (int v) ∙ s ?⦃λres t. res = Result (sint SIMP_STEP_ERROR) ⟶ otyk q s t ∧ (∃S. sr.simp_rep t q S)⦄"
proof -
  have cv: "IS_VALID(8 word) s c" by (rule core.root_ptr_valid_ptr_valid[OF rc])
  obtain R X Z where w: "simp_wf_full2 H F R X Z ss" using I unfolding einv_def ebase_def by blast
  note D = simp_wf_fullD[OF simp_wf_full2D(1)[OF w]]
  have sc: "simp_scalars (heap_MsSimpSolver_C s q) ss" by (rule sr.simp_rep_scalars_heap[OF r])
  have na: "¬ s_use_asymm ss" using I by (simp add: einv_def ebase_def)
  have ua: "use_asymm_C (heap_MsSimpSolver_C s q) = 0" using sc na by (simp add: simp_scalars_def)
  have ue: "(use_elim_C (heap_MsSimpSolver_C s q) ≠ 0) = s_use_elim ss" using sc by (simp add: simp_scalars_def)
  have A: "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
            (MsIntVec_C.data_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(q→[''base_C'', ''assigns_C'']))) +⇩p int v)) ∧
           sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word)
            (MsIntVec_C.data_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(q→[''base_C'', ''assigns_C'']))) +⇩p int v))) = 2"
    using simp_rep_ass_cell[OF r, of "int v"] vn va by simp
  have lf: "nat (int v) < length (siget SFrozen ss)" using vn D(6) by simp
  note Fz = simp_rep_scell[OF r of_nat_0_le_iff lf]
  have qv: "IS_VALID(MsSimpSolver_C) s q" by (rule sr.simp_rep_valid[OF r])
  have bv: "IS_VALID(MsSolver_C) s (bp q)" by (rule simp_bp_valid[OF qv])
  have CG0: "ms_solver_check_garbage' (bp q) fr ∙ s
      ⦃λres u. (res = Result 0 ∧ otyk q s u ∧ (∃S. sr.simp_rep u q S)) ∨ res = Result 1⦄" for fr
    by (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ec_cg_fail[OF r sd I] ec_cg[OF r sd I]]]) auto
  have TOT: "ec_fin q c (int v) ∙ s ⦃λres t. res = Result (sint SIMP_STEP_ERROR) ⟶ otyk q s t ∧ (∃S. sr.simp_rep t q S)⦄"
    unfolding ec_fin_def
    apply runs_to_vcg
    apply (all ‹(solves ‹use ua qv bv A Fz cv in ‹simp››)?›)
    subgoal premises P
    proof -
      have use_e: "s_use_elim ss" using P(2) ue by simp
      have vf: "v ∉ sfroz ss" using P(4) Fz by (simp add: sfroz_def)
      note ELT = elim_hyp_full[of q H F, unfolded elim_hyp_def, rule_format, OF r sskeep_refl[OF sd] ed I ok vn ve vf va use_e rc cd]
      note ELF = elim_var_fail[OF r sd ed I ok vn ve vf va rc cd]
      note EL = runs_to_partial_runs_to_fuse[OF ELF ELT]
      show ?thesis
        apply (rule runs_to_weaken[OF EL])
        subgoal premises Q for res t
        proof (cases "res = Result 0")
          case True
          then show ?thesis using Q by (auto simp: ss_codes; runs_to_vcg; simp add: ss_codes)
        next
          case False
          then obtain ss' where r1: "res = Result 1" and oy: "otyk q s t" and kt: "sdisj q t"
            and rt: "sr.simp_rep t q ss'" and ct: "IS_VALID(8 word) t c"
            and B: "(heap_w8 t c = 0 ∧ ebase H F (ss'⦇sb := (sb ss')⦇ok := False⦈⦈)) ∨
                    (heap_w8 t c ≠ 0 ∧ einv H F ss' ∧ ok (sb ss'))"
            using Q by auto
          show ?thesis
          proof (cases "heap_w8 t c = 0")
            case True
            have bt: "IS_VALID(MsSolver_C) t (bp q)" by (rule simp_bp_valid[OF sr.simp_rep_valid[OF rt]])
            show ?thesis unfolding r1 using True ct bt by (simp add: ss_codes; runs_to_vcg; simp add: ss_codes)
          next
            case False
            then have I': "einv H F ss'" using B by auto
            have qt: "IS_VALID(MsSimpSolver_C) t q" by (rule sr.simp_rep_valid[OF rt])
            have CGt: "ms_solver_check_garbage' (bp q) fr ∙ t
                ⦃λres u. (res = Result 0 ∧ otyk q s u ∧ (∃S. sr.simp_rep u q S)) ∨ res = Result 1⦄" for fr
              by (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ec_cg_fail[OF rt kt I'] ec_cg[OF rt kt I']]])
                 (use otyk_trans[OF oy] in auto)
            show ?thesis unfolding r1
              apply simp
              apply runs_to_vcg
              using ct False qt apply simp_all
              apply (rule runs_to_weaken[OF CGt])
              by (elim disjE conjE; simp; runs_to_vcg; simp add: ss_codes)
          qed
        qed
        done
    qed
    subgoal
      apply (rule runs_to_weaken[OF CG0])
      by (elim disjE conjE; simp; runs_to_vcg; simp add: ss_codes)
    subgoal
      apply (rule runs_to_weaken[OF CG0])
      by (elim disjE conjE; simp; runs_to_vcg; simp add: ss_codes)
    done
  show ?thesis by (rule runs_to_partial_of_runs_to[OF TOT])
qed

lemma ec_rest_fail:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and ed: "elim_fn_distinct"
    and I: "einv H F ss" and ok: "ok (sb ss)" and vn: "v < nv (sb ss)" and it: "0 ≤ it" "it ≤ INT_MAX"
    and rc: "root_ptr_valid (heap_typing s) c" and cd: "ptr_span c ∩ sr.ssfp s q = {}"
  shows "ec_rest q it c (int v) ∙ s ?⦃λres t. res = Result (sint SIMP_STEP_ERROR) ⟶ otyk q s t ∧ (∃S. sr.simp_rep t q S)⦄"
proof -
  obtain R X Z where w: "simp_wf_full2 H F R X Z ss" using I unfolding einv_def ebase_def by blast
  note D = simp_wf_fullD[OF simp_wf_full2D(1)[OF w]]
  have vb: "int v < 2^31" using vn D(5) by simp
  have sv: "svar_ok ss (int v)" using vn D(4,6,7) by (simp add: svar_ok_def)
  have le: "nat (int v) < length (siget SElim ss)" using vn D(7) by simp
  note El = simp_rep_scell[OF r of_nat_0_le_iff le]
  have Ac: "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
            (MsIntVec_C.data_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(q→[''base_C'', ''assigns_C'']))) +⇩p int v)) ∧
           sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word)
            (MsIntVec_C.data_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(q→[''base_C'', ''assigns_C'']))) +⇩p int v))) =
           ass (sb ss) ! v"
    using simp_rep_ass_cell[OF r, of "int v"] vn by simp
  have a3: "ass (sb ss) ! v ∈ {0, 1, 2}" using swfD(1)[OF D(3)] vn by (simp add: W0_def)
  have qv: "IS_VALID(MsSimpSolver_C) s q" by (rule sr.simp_rep_valid[OF r])
  have bv: "IS_VALID(MsSolver_C) s (bp q)" by (rule simp_bp_valid[OF qv])
  have sm: "- INT_MAX - 1 ≤ it smod 100" "it smod 100 ≤ INT_MAX"
    using it by (auto simp: smod_int_def INT_MAX_def sgn_if)
  have FN: "ec_fin q c (int v) ∙ s ⦃λres t. res = Result (sint SIMP_STEP_ERROR) ⟶ otyk q s t ∧ (∃S. sr.simp_rep t q S)⦄"
    if "v ∉ selim ss" "ass (sb ss) ! v = 2"
    by (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF
          ec_fin_fail[OF r sd ed I ok vn that rc cd]
          ec_fin_spec[OF elim_hyp_full r sd ed I ok vn that rc cd]]]) auto
  have TOT: "ec_rest q it c (int v) ∙ s ⦃λres t. res = Result (sint SIMP_STEP_ERROR) ⟶ otyk q s t ∧ (∃S. sr.simp_rep t q S)⦄"
    unfolding ec_rest_def
    supply simp_var'_vcg[OF r vb, runs_to_vcg] ms_wrap_int'_Some[simp] ms_report_elimination_left'_spec[runs_to_vcg]
    apply runs_to_vcg
    apply (all ‹(solves ‹use sv El Ac qv bv sm in ‹simp add: ss_codes››)?›)
    apply (all ‹(solves ‹rule sm(1)›)?›)
    apply (all ‹((simp only: ms_report_elimination_left'_spec), simp)?›)
    apply (all ‹(rule FN[unfolded ptr_span_w8_eq])?›)
    apply (all ‹(rule FN)?›)
    apply (all ‹(solves ‹use El Ac a3 in ‹simp add: selim_def››)?›)
    done
  show ?thesis by (rule runs_to_partial_of_runs_to[OF TOT])
qed

lemma ec_body_fail:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and ed: "elim_fn_distinct"
    and I: "einv H F ss" and ok: "ok (sb ss)" and ne: "s_eheap ss ≠ []" and it: "0 ≤ it" "it ≤ INT_MAX"
    and rc: "root_ptr_valid (heap_typing s) c" and cl: "ssloc q s (ptr_span c)"
    and ov: "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (nxp sp))"
    and od: "ptr_span (nxp sp) ∩ sr.ssfp s q = {}"
  shows "ec_body q it c sp ∙ s ?⦃λr t. r = Result (sint SIMP_STEP_ERROR) ⟶ otyk q s t ∧ (∃S. sr.simp_rep t q S)⦄"
proof -
  obtain R X Z where w: "simp_wf_full2 H F R X Z ss" using I unfolding einv_def ebase_def by blast
  have w1: "simp_wf_full H F R X Z ss" using w by (simp add: simp_wf_full2_def)
  note D = simp_wf_fullD[OF w1]
  have u: "s_use_simp ss" using I by (simp add: einv_def ebase_def)
  have hk: "hook_ok (sb ss)" using swfD(13)[OF D(3)] by (simp add: SW11_def hook_ok_def)
  have kok: "heap_keys_ok (s_eheap ss) (s_eix ss)" using sr.simp_rep_eheap[OF r] by (simp add: heap_rep_pair)
  have h0: "0 ≤ s_eheap ss ! 0" "nat (s_eheap ss ! 0) < nv (sb ss)"
    using heap_keys_ok_contains[OF kok, of "s_eheap ss ! 0"] ne D(9)[OF u] by auto
  note P = ec_pop[OF r sskeep_refl[OF sd] ed w1 u ne ov od]
  show ?thesis
    unfolding ec_body_def
    apply runs_to_vcg
    apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF P]])
    apply (elim conjE exE)
    subgoal premises Q for res t1 HS IX
    proof -
      let ?ss1 = "ss⦇s_eheap := HS, s_eix := IX⦈"
      have r1: "sr.simp_rep t1 q ?ss1" and k1: "sskeep q s t1" and ns: "nstep q (ptr_span (nxp sp)) s t1"
        and ty: "heap_typing t1 = heap_typing s" and rs: "res = Result 1"
        and vv: "sint (heap_w32 t1 (PTR_COERCE(32 signed word → 32 word) (nxp sp))) = s_eheap ss ! 0"
        and li: "length IX = length (s_eix ss)"
        using Q by blast+
      have sd1: "sdisj q t1" using k1 by (simp add: sskeep_def)
      have ot: "otyk q s t1" by (rule nstep_otyk[OF ns]) (use ty in simp)
      have I1: "einv H F ?ss1" by (rule einv_eheap[OF I li])
      have ok1: "ok (sb ?ss1)" using ok by simp
      have vn: "nat (s_eheap ss ! 0) < nv (sb ?ss1)" using h0 by simp
      have cv1: "root_ptr_valid (heap_typing t1) c" using rc ty by simp
      have cd1: "ptr_span c ∩ sr.ssfp t1 q = {}" using cl ot by (auto simp: ssloc_def otyk_def)
      have var: "nxv t1 sp = int (nat (s_eheap ss ! 0))" using vv h0 by (simp add: nxv_heap)
      have hk1: "hook_ok (sb ?ss1)" using hk by simp
      note RS = ec_rest_fail[OF r1 sd1 ed I1 ok1 vn it cv1 cd1]
      show ?thesis
        unfolding rs
        apply simp
        supply runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF eo_interrupted[OF r1 hk1]], runs_to_vcg]
        apply runs_to_vcg
        apply (all ‹(solves ‹simp add: ss_codes›)?›)
        apply (simp only: var)
        by (rule runs_to_partial_weaken[OF RS]) (use otyk_trans[OF ot] in auto)
    qed
    done
qed

lemma ec_fail:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and ed: "elim_fn_distinct"
    and I: "einv H F ss" and ok: "ok (sb ss)" and ne: "s_eheap ss ≠ []" and it: "0 ≤ it" "it ≤ INT_MAX"
  shows "simp_eliminate_candidate' q it ∙ s ?⦃λr t. r = Result (sint SIMP_STEP_ERROR) ⟶ otyk q s t ∧ (∃S. sr.simp_rep t q S)⦄"
  unfolding ec_unfold
  apply runs_to_vcg
  subgoal premises PA for d1 mp vs1 d2 sp vs2
  proof -
    let ?S1 = "heap_w8.stack_ptr_acquire 1 vs1 mp d1 s"
    let ?S2 = "heap_MsIntSlot_C.stack_ptr_acquire 1 vs2 sp d2 ?S1"
    let ?T2 = "λu. heap_MsIntSlot_C.stack_ptr_release 1 sp u"
    have al1: "(mp, d1) ∈ stack_allocs 1 𝒮 TYPE(8 word) (heap_typing s)" using PA by simp
    have al2: "(sp, d2) ∈ stack_allocs 1 𝒮 TYPE(MsIntSlot_C) (heap_typing ?S1)" using PA by simp
    note C = ec_cells[OF al1 al2 r sd]
    have r2: "sr.simp_rep ?S2 q ss" and sd2: "sdisj q ?S2" and rv1: "root_ptr_valid (heap_typing ?S2) mp"
      and rv2: "root_ptr_valid (heap_typing ?S2) sp"
      and cm: "∀a∈ptr_span mp ∪ ptr_span sp. a ∉ sr.ssfp ?S2 q ∧ fst (heap_typing ?S2 a) ∧ a ∉ stack_free (heap_typing ?S2)"
      using C(1) by blast+
    have cl: "ssloc q ?S2 (ptr_span mp)" using cm by (simp add: ssloc_def)
    have ov: "IS_VALID(32 word) ?S2 (PTR_COERCE(32 signed word → 32 word) (nxp sp))"
      by (rule slot_val_valid[OF core.root_ptr_valid_ptr_valid[OF rv2]])
    have od: "ptr_span (nxp sp) ∩ sr.ssfp ?S2 q = {}" by (simp only: nxp_span) (use cm in blast)
    note BF = ec_body_fail[OF r2 sd2 ed I ok ne it rv1 cl ov od]
    note BT = ec_body_spec[OF elim_hyp_full r2 sd2 ed I ok ne it rv1 cl ov od]
    note B = runs_to_partial_runs_to_fuse[OF BF BT]
    have X: "ec_body q it mp sp ∙ ?S2 ?⦃λr u. r = Result (sint SIMP_STEP_ERROR) ⟶
               otyk q s (heap_w8.stack_ptr_release 1 mp (?T2 u)) ∧
               (∃S. sr.simp_rep (heap_w8.stack_ptr_release 1 mp (?T2 u)) q S)⦄"
    proof (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF B]])
      fix res u
      assume P0: "(res = Result (sint SIMP_STEP_ERROR) ⟶ otyk q ?S2 u ∧ (∃S. sr.simp_rep u q S)) ∧
                  ec_bpost H F q ?S2 ss res u ∧ ofr q (ptr_span mp ∪ ptr_span (nxp sp)) ?S2 u"
      show "res = Result (sint SIMP_STEP_ERROR) ⟶
            otyk q s (heap_w8.stack_ptr_release 1 mp (?T2 u)) ∧
            (∃S. sr.simp_rep (heap_w8.stack_ptr_release 1 mp (?T2 u)) q S)"
      proof
        assume err: "res = Result (sint SIMP_STEP_ERROR)"
        then obtain S where oy: "otyk q ?S2 u" and ru: "sr.simp_rep u q S" and su: "sdisj q u"
          using P0 by (auto simp: ec_bpost_def)
        note T = C(3)[OF su oy ru]
        show "otyk q s (heap_w8.stack_ptr_release 1 mp (?T2 u)) ∧
              (∃S. sr.simp_rep (heap_w8.stack_ptr_release 1 mp (?T2 u)) q S)"
          using T by blast
      qed
    qed
    show ?thesis apply (simp only: One_nat_def) using X[unfolded One_nat_def] .
  qed
  done

lemma er_loop_fail:
  assumes ed: "elim_fn_distinct" and r: "sr.simp_rep s q ss" and sd: "sdisj q s"
    and I: "einv H F ss" and ok: "ok (sb ss)" and r0: "r0 = (if s_eheap ss ≠ [] then 1 else 0)"
  shows "er_loop q r0 ∙ s ?⦃λres t. ∀c st. res = Result (c, 0, st) ∧ st = sint SIMP_STEP_ERROR ⟶
           otyk q s t ∧ (∃S. sr.simp_rep t q S)⦄"
proof -
  let ?J = "λx u. el_inv H F q s ss x u ∧
            (snd (snd x) = sint SIMP_STEP_ERROR ⟶ otyk q s u ∧ (∃S. sr.simp_rep u q S))"
  have TOT: "er_loop q r0 ∙ s ⦃λres t. ∃c st. res = Result (c, 0, st) ∧ ?J (c, 0, st) t⦄"
    unfolding er_loop_def
    apply (rule runs_to_whileLoop_res'[where I="?J" and
           R="measure (λ((c, rt, st), u). nat (INT_MAX - c) + (if rt ≠ 0 then 1 else 0))"])
    subgoal by simp
    subgoal by (rule conjI, rule el_invN[OF _ _ sd ofr_refl _ otyk_refl r I ok ekeep_refl])
               (use r0 in ‹simp_all add: INT_MAX_def ss_codes›)
    subgoal for x u by (cases x) auto
    subgoal premises P for x u
    proof -
      obtain c rt st where x: "x = (c, rt, st)" by (cases x)
      have rt: "rt ≠ 0" using P(1) x by simp
      note J = P(2)[unfolded x, THEN conjunct1]
      have c0: "0 ≤ c" "c ≤ INT_MAX" and su: "sdisj q u" and ofu: "ofr q {} s u" using J by (simp_all add: el_inv_def)
      obtain ss' where st: "st = sint SIMP_STEP_NEXT" and ou: "otyk q s u" and ru: "sr.simp_rep u q ss'"
        and Iu: "einv H F ss'" and oku: "ok (sb ss')" and ku: "ekeep ss ss'"
        and eu: "selim ss' = selim ss ⟶ estay ss ss' ∧ length (s_eheap ss') + nat c ≤ length (s_eheap ss)"
        and ne: "s_eheap ss' ≠ []"
        using J rt unfolding el_inv_def prod.case by auto
      note EC = runs_to_partial_runs_to_fuse[OF ec_fail[OF ru su ed Iu oku ne c0]
                  ec_spec[OF elim_hyp_full ru su ed Iu oku ne c0]]
      show ?thesis
        unfolding x prod.case
        apply runs_to_vcg
        apply (all ‹(solves ‹simp add: ss_codes›)?›)
        apply (all ‹(solves ‹use c0 in ‹simp add: INT_MAX_def››)?›)
        apply (all ‹(solves ‹use c0 su ofu ou ru rt in ‹auto intro!: el_invF simp: INT_MAX_def››)?›)
        apply (rule runs_to_weaken[OF EC])
        subgoal premises Q for res t
        proof -
          have cI: "c < INT_MAX" using Q(1) c0 by simp
          have st1: "sdisj q t" using Q(2) by (simp add: ec_bpost_def)
          have ofs: "ofr q {} s t" by (rule ofr_trans0[OF ou ofu]) (use Q(2) in blast)
          consider (n) ss'' st' where "res = Result st'" "st' ∈ {sint SIMP_STEP_NEXT, sint SIMP_STEP_BREAK}"
              "otyk q u t" "sr.simp_rep t q ss''" "einv H F ss''" "ok (sb ss'')" "ekeep ss' ss''"
              "selim ss' ⊂ selim ss'' ∨ (selim ss'' = selim ss' ∧ estay ss' ss'' ∧ length (s_eheap ss'') < length (s_eheap ss'))"
            | (c) ss'' where "res = Result (sint SIMP_STEP_CLEANUP)" "otyk q u t" "sr.simp_rep t q ss''" "ebase H F ss''"
              "¬ ok (sb ss'')" "¬ satisfiable F" "ekeep ss' ss''"
            | (e) S where "res = Result (sint SIMP_STEP_ERROR)" "otyk q u t" "sr.simp_rep t q S" "Dead t (bp q)"
            using Q(2) unfolding ec_bpost_def by blast
          then show ?thesis
          proof cases
            case (n ss'' st')
            have k2: "ekeep ss ss''" by (rule ekeep_trans[OF ku n(7)])
            have E2: "selim ss'' = selim ss ⟶ estay ss ss'' ∧ length (s_eheap ss'') + nat (c + 1) ≤ length (s_eheap ss)"
            proof
              assume e: "selim ss'' = selim ss"
              have "selim ss ⊆ selim ss'" "selim ss' ⊆ selim ss''" using ku n(7) by (simp_all add: ekeep_def)
              then have e1: "selim ss' = selim ss" and e2: "selim ss'' = selim ss'" using e by blast+
              have "estay ss' ss'' ∧ length (s_eheap ss'') < length (s_eheap ss')" using n(8) e2 by blast
              then show "estay ss ss'' ∧ length (s_eheap ss'') + nat (c + 1) ≤ length (s_eheap ss)"
                using eu e1 estay_trans[of ss ss' ss''] c0 by auto
            qed
            have EI: "el_inv H F q s ss (c + 1, rr, st') t" if "rr ≠ 0 ⟷ st' = sint SIMP_STEP_NEXT ∧ s_eheap ss'' ≠ []" for rr
              by (rule el_invN[OF _ _ st1 ofs n(2) otyk_trans[OF ou n(3)] n(4,5,6) k2 E2 that]) (use c0 cI in simp_all)
            have ne_err: "st' ≠ sint SIMP_STEP_ERROR" using n(2) by (auto simp: ss_codes)
            show ?thesis unfolding n(1)
              apply (simp add: rt)
              apply runs_to_vcg
              using EI ne_err es_heap_size[OF n(4)] sr.simp_rep_valid[OF n(4)] cI by (auto simp: INT_MAX_def)
          next
            case (c ss'')
            have EI: "el_inv H F q s ss (c + 1, 0, sint SIMP_STEP_CLEANUP) t"
              by (rule el_invC[OF _ _ st1 ofs otyk_trans[OF ou c(2)] c(3-6) ekeep_trans[OF ku c(7)]]) (use c0 cI in simp_all)
            show ?thesis unfolding c(1)
              apply (simp add: rt)
              apply runs_to_vcg
              using EI cI by (auto simp: ss_codes INT_MAX_def)
          next
            case (e S)
            have o2: "otyk q s t" by (rule otyk_trans[OF ou e(2)])
            have EI: "el_inv H F q s ss (c + 1, 0, sint SIMP_STEP_ERROR) t"
              by (rule el_invE[OF _ _ st1 ofs otyk_otykD[OF o2] e(4)]) (use c0 cI in simp_all)
            show ?thesis unfolding e(1)
              apply (simp add: rt)
              apply runs_to_vcg
              using EI o2 e(3) cI by (auto simp: ss_codes INT_MAX_def)
          qed
        qed
        done
    qed
    done
  show ?thesis
    by (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF TOT]]) auto
qed

lemma er_tail_fail:
  assumes ed: "elim_fn_distinct"
    and r: "sr.simp_rep s1 q ss1" and sd: "sdisj q s1" and I: "einv H F ss1" and ok: "ok (sb ss1)"
    and oy: "otyk q s s1"
  shows "er_tail q ∙ s1 ?⦃λres t. (∀v. res ≠ Result v) ∧ (res = Exn (sint SIMP_STEP_ERROR) ⟶ otyk q s t ∧ (∃S. sr.simp_rep t q S))⦄"
proof -
  obtain R X Z where w: "simp_wf_full2 H F R X Z ss1" using I unfolding einv_def ebase_def by blast
  note D = simp_wf_fullD[OF simp_wf_full2D(1)[OF w]]
  have hk: "hook_ok (sb ss1)" using swfD(13)[OF D(3)] by (simp add: SW11_def hook_ok_def)
  have LP: "er_loop q r0 ∙ s1 ?⦃λres t. (∃c st. res = Result (c, 0, st) ∧ el_inv H F q s1 ss1 (c, 0, st) t) ∧
              (∀c st. res = Result (c, 0, st) ∧ st = sint SIMP_STEP_ERROR ⟶ otyk q s1 t ∧ (∃S. sr.simp_rep t q S))⦄"
    if "r0 = (if s_eheap ss1 ≠ [] then 1 else 0)" for r0
    by (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF runs_to_partial_runs_to_fuse[OF
          er_loop_fail[OF ed r sd I ok that] er_loop_spec[OF elim_hyp_full ed r sd I ok that]]]])
       (auto)
  have K: "er_k q st ∙ t ?⦃λres t'. (∀v. res ≠ Result v) ∧ (res = Exn (sint SIMP_STEP_ERROR) ⟶ otyk q s t' ∧ (∃S. sr.simp_rep t' q S))⦄"
    if "st = sint SIMP_STEP_ERROR ⟶ otyk q s1 t ∧ (∃S. sr.simp_rep t q S)" for st t
    unfolding er_k_def
    apply runs_to_vcg
    using that otyk_trans[OF oy] by (auto simp: ss_codes)
  show ?thesis
    unfolding er_tail_eq
    supply runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF eo_interrupted[OF r hk]], runs_to_vcg]
           runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF ec_heap_clear[OF r sskeep_refl[OF sd]]], runs_to_vcg]
    apply runs_to_vcg
    apply (all ‹(solves ‹simp add: ss_codes›)?›)
    unfolding er_rest_def
    apply runs_to_vcg
    apply (all ‹rule runs_to_partial_weaken[OF LP]›)
    apply (all ‹(solves ‹use es_heap_size2[OF r] in simp›)?›)
    apply (all ‹clarsimp, rule K, blast›)
    done
qed

lemma er_fin_fail:
  assumes ed: "elim_fn_distinct"
    and r: "sr.simp_rep s q ss" and sd: "sdisj q s" and I: "einv H F ss" and ok: "ok (sb ss)"
    and rc: "root_ptr_valid (heap_typing s) c" and cd: "ptr_span c ∩ sr.ssfp s q = {}"
  shows "er_fin q c ret ∙ s ?⦃λres t. res = Result (sint SIMP_STEP_ERROR) ⟶ otyk q s t ∧ (∃S. sr.simp_rep t q S)⦄"
proof -
  note BST = bsubv_hyp_holds[of q H F, unfolded bsubv_hyp_def, rule_format, OF r sskeep_refl[OF sd] ed I ok rc cd]
  note BSF = bsubv_fail[OF r sd ed I ok rc cd]
  note BS = runs_to_partial_runs_to_fuse[OF BSF BST]
  show ?thesis
    unfolding er_fin_eq
    apply runs_to_vcg
    subgoal
      apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF BS]])
      subgoal premises Q for res t
      proof (cases "res = Result 0")
        case True
        then show ?thesis using Q by (auto simp: ss_codes; runs_to_vcg; simp add: ss_codes)
      next
        case False
        then obtain ss' where r1: "res = Result 1" and kt: "sdisj q t" and ot: "otyk q s t"
          and rt: "sr.simp_rep t q ss'" and ct: "IS_VALID(8 word) t c"
          and B: "heap_w8 t c = 0 ∨ (heap_w8 t c ≠ 0 ∧ einv H F ss' ∧ ok (sb ss'))"
          using Q by auto
        show ?thesis
        proof (cases "heap_w8 t c = 0")
          case True
          then show ?thesis unfolding r1 by (simp add: ss_codes; runs_to_vcg; simp add: ss_codes)
        next
          case False
          then have I': "einv H F ss'" and ok': "ok (sb ss')" using B by auto
          show ?thesis unfolding r1
            apply simp
            apply runs_to_vcg
            using ct False apply simp_all
            by (rule runs_to_partial_weaken[OF er_tail_fail[OF ed rt kt I' ok' ot]]) auto
        qed
      qed
      done
    subgoal
      by (rule runs_to_partial_weaken[OF er_tail_fail[OF ed r sd I ok otyk_refl]]) auto
    done
qed

lemma er_body_fail:
  assumes ed: "elim_fn_distinct"
    and r: "sr.simp_rep s q ss" and sd: "sdisj q s" and I: "einv H F ss" and ok: "ok (sb ss)"
    and rc: "root_ptr_valid (heap_typing s) c"
    and cm: "∀a∈ptr_span c. a ∉ sr.ssfp s q ∧ fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s)"
  shows "er_body q c ∙ s ?⦃λres t. res = Result (sint SIMP_STEP_ERROR) ⟶ otyk q s t ∧ (∃S. sr.simp_rep t q S)⦄"
proof -
  obtain R X Z where w: "simp_wf_full2 H F R X Z ss" using I unfolding einv_def ebase_def by blast
  have u: "s_use_simp ss" using I by (simp add: einv_def ebase_def)
  have FS: "er_fin q c ret ∙ t ?⦃λres u. res = Result (sint SIMP_STEP_ERROR) ⟶ otyk q s u ∧ (∃S. sr.simp_rep u q S)⦄"
    if gt: "sdisj q t" "simp_step q s t" "sr.simp_rep t q (gather_eff ss)" "simp_wf_full2 H F R X Z (gather_eff ss)"
    for t ret
  proof -
    let ?G = "gather_eff ss"
    have I1: "einv H F ?G" by (rule einv_gather(1)[OF I gt(4)])
    have ok1: "ok (sb ?G)" using ok by (simp add: gather_eff_sel)
    have ot: "otyk q s t" by (rule simp_step_otyk[OF gt(2)])
    have ct: "∀a∈ptr_span c. heap_typing t a = heap_typing s a ∧ a ∉ sr.ssfp t q"
      using ot cm by (auto simp: otyk_def)
    have rc1: "root_ptr_valid (heap_typing t) c" by (rule root_ptr_valid_cong[OF rc]) (use ct in simp)
    have cd1: "ptr_span c ∩ sr.ssfp t q = {}" using ct by blast
    show ?thesis
      by (rule runs_to_partial_weaken[OF er_fin_fail[OF ed gt(3) gt(1) I1 ok1 rc1 cd1]])
         (use otyk_trans[OF ot] in auto)
  qed
  show ?thesis
    unfolding er_body_def
    supply runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF ms_simp_gather_touched'_full2[OF r sd w u]], runs_to_vcg]
    apply runs_to_vcg
    apply (all ‹(rule FS; assumption)?›)
    by (auto simp: sr.SDead_def intro: simp_step_otyk)
qed

lemma er_fail:
  assumes ed: "elim_fn_distinct"
    and r: "sr.simp_rep s q ss" and sd: "sdisj q s" and I: "einv H F ss" and ok: "ok (sb ss)"
  shows "simp_eliminate_round' q ∙ s ?⦃λres t. res = Result (sint SIMP_STEP_ERROR) ⟶ otyk q s t ∧ (∃S. sr.simp_rep t q S)⦄"
  unfolding er_unfold
  apply runs_to_vcg
  subgoal premises PA for d1 mp vs1
  proof -
    let ?S1 = "heap_w8.stack_ptr_acquire 1 vs1 mp d1 s"
    have al1: "(mp, d1) ∈ stack_allocs 1 𝒮 TYPE(8 word) (heap_typing s)" using PA by simp
    note C = er_cell[OF al1 r sd]
    have r1: "sr.simp_rep ?S1 q ss" and sd1: "sdisj q ?S1" and rv1: "root_ptr_valid (heap_typing ?S1) mp"
      and cm: "∀a∈ptr_span mp. a ∉ sr.ssfp ?S1 q ∧ fst (heap_typing ?S1 a) ∧ a ∉ stack_free (heap_typing ?S1)"
      using C(1) by blast+
    note BF = er_body_fail[OF ed r1 sd1 I ok rv1 cm]
    note BT = er_body_spec[OF elim_hyp_full bsubv_hyp_holds ed r1 sd1 I ok rv1 cm]
    note B = runs_to_partial_runs_to_fuse[OF BF BT]
    have X: "er_body q mp ∙ ?S1 ?⦃λr u. r = Result (sint SIMP_STEP_ERROR) ⟶
               otyk q s (heap_w8.stack_ptr_release 1 mp u) ∧
               (∃S. sr.simp_rep (heap_w8.stack_ptr_release 1 mp u) q S)⦄"
    proof (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF B]])
      fix res u
      assume P0: "(res = Result (sint SIMP_STEP_ERROR) ⟶ otyk q ?S1 u ∧ (∃S. sr.simp_rep u q S)) ∧
                  er_fpost H F q ?S1 (gather_eff ss) res u ∧ ofr q (ptr_span mp) ?S1 u"
      show "res = Result (sint SIMP_STEP_ERROR) ⟶
            otyk q s (heap_w8.stack_ptr_release 1 mp u) ∧
            (∃S. sr.simp_rep (heap_w8.stack_ptr_release 1 mp u) q S)"
      proof
        assume "res = Result (sint SIMP_STEP_ERROR)"
        then obtain S where oy: "otyk q ?S1 u" and ru: "sr.simp_rep u q S" and su: "sdisj q u"
          using P0 by (auto simp: er_fpost_def)
        note T = C(4)[OF su oy ru]
        show "otyk q s (heap_w8.stack_ptr_release 1 mp u) ∧
              (∃S. sr.simp_rep (heap_w8.stack_ptr_release 1 mp u) q S)"
          using T by blast
      qed
    qed
    show ?thesis apply (simp only: One_nat_def) using X[unfolded One_nat_def] .
  qed
  done

lemma me_loop_fail:
  assumes ed: "elim_fn_distinct"
    and r: "sr.simp_rep s1 q ss" and sd: "sdisj q s1" and I: "einv H F ss" and ok: "ok (sb ss)"
    and K: "ekeep ss0 ss" and r0: "r0 = (if emc ss then 1 else 0)"
  shows "whileLoop (λ(ret, status) s. ret ≠ 0) (me_round q) (r0, sint SIMP_STEP_NEXT) ∙ s1
           ⦃λres t. ∃st c. res = Result (0, st) ∧ mi_inv H F q s1 ss0 (0, st) t c ∧
              (st = sint SIMP_STEP_ERROR ⟶ otyk q s1 t ∧ (∃S. sr.simp_rep t q S))⦄"
proof -
  let ?M = "λx u c. mi_inv H F q s1 ss0 x u c ∧
            (snd x = sint SIMP_STEP_ERROR ⟶ otyk q s1 u ∧ (∃S. sr.simp_rep u q S))"
  have I0: "?M (r0, sint SIMP_STEP_NEXT) s1 (1, ss)"
    using sd r I ok K r0 by (simp add: mi_inv_def ss_codes)
  have L: "whileLoop (λ(ret, status) s. ret ≠ 0) (me_round q) (r0, sint SIMP_STEP_NEXT) ∙ s1
           ⦃λRes x t. fst x = 0 ∧ (∃c. ?M x t c)⦄"
    apply (rule runs_to_whileLoop_variant_res[where I="?M" and R=mi_rel, OF _ _ wf_mi_rel I0])
    subgoal premises P for x u c
    proof -
      obtain rt st where x: "x = (rt, st)" by (cases x)
      obtain k ss1 where c: "c = (k, ss1)" by (cases c)
      have rt: "rt ≠ 0" using P(2) x by simp
      have su: "sdisj q u" and st: "st = sint SIMP_STEP_NEXT" and k: "k = 1" and ou: "otyk q s1 u"
        and ru: "sr.simp_rep u q ss1" and Iu: "einv H F ss1" and oku: "ok (sb ss1)" and ku: "ekeep ss0 ss1"
        and em: "emc ss1" and ofu: "ofr q {} s1 u"
        using P(1) rt unfolding x c mi_inv_def prod.case by (auto simp: ss_codes)
      note RS = runs_to_partial_runs_to_fuse[OF er_fail[OF ed ru su Iu oku]
                  er_spec[OF elim_hyp_full bsubv_hyp_holds ed ru su Iu oku]]
      show ?thesis
        unfolding x me_round_def prod.case
        apply (rule runs_to_bind_iff[THEN iffD2])
        apply (rule runs_to_weaken[OF RS])
        subgoal premises Q for res t
        proof -
          have st1: "sdisj q t" using Q by (simp add: er_post_def)
          have oft: "ofr q {} s1 t" by (rule ofr_trans0[OF ou ofu]) (use Q in ‹simp add: er_post_def›)
          from Q[unfolded er_post_def] consider
              (n) ss' where "res = Result (sint SIMP_STEP_NEXT)" "otyk q u t" "sr.simp_rep t q ss'" "einv H F ss'"
                "ok (sb ss')" "ekeep ss1 ss'" "emc ss1 ⟶ (elim_meas ss', elim_meas ss1) ∈ elim_lex"
            | (cl) ss' where "res = Result (sint SIMP_STEP_CLEANUP)" "otyk q u t" "sr.simp_rep t q ss'" "ekeep ss1 ss'"
                "(ebase H F ss' ∧ ¬ ok (sb ss') ∧ ¬ satisfiable F) ∨ (einv H F ss' ∧ ok (sb ss'))"
            | (f) ss' where "res = Result (sint SIMP_STEP_FAIL)" "otyk q u t" "sr.simp_rep t q ss'"
            | (e) S where "res = Result (sint SIMP_STEP_ERROR)" "otyk q u t" "sr.simp_rep t q S" "Dead t (bp q)"
            by blast
          then show ?thesis
          proof cases
            case (n ss')
            have b0: "0 ≤ s_bwd_assigns ss'" using n(4) by (simp add: einv_def)
            have J: "?M (if emc ss' then 1 else 0, sint SIMP_STEP_NEXT) t (1, ss')"
              using st1 oft otyk_trans[OF ou n(2)] n(3-5) ekeep_trans[OF ku n(6)] by (simp add: mi_inv_def ss_codes)
            have Rl: "((1, ss'), c) ∈ mi_rel" using n(7) em c k by simp
            have qt: "IS_VALID(MsSimpSolver_C) t q" by (rule sr.simp_rep_valid[OF n(3)])
            show ?thesis unfolding n(1)
              supply runs_to_weaken[OF me_cond0_spec[OF n(3) b0], runs_to_vcg]
              apply (simp add: bind_assoc)
              apply runs_to_vcg
              using J Rl qt by auto
          next
            case (cl ss')
            have J: "?M (0, sint SIMP_STEP_CLEANUP) t (0, ss')"
              using st1 oft otyk_trans[OF ou cl(2)] cl(3,5) ekeep_trans[OF ku cl(4)] by (simp add: mi_inv_def ss_codes)
            have Rl: "((0, ss'), c) ∈ mi_rel" using c k by simp
            show ?thesis unfolding cl(1) apply runs_to_vcg using J Rl by (auto simp: ss_codes)
          next
            case (f ss')
            have J: "?M (0, sint SIMP_STEP_FAIL) t (0, ss')"
              using st1 oft otyk_trans[OF ou f(2)] f(3) by (simp add: mi_inv_def ss_codes)
            have Rl: "((0, ss'), c) ∈ mi_rel" using c k by simp
            show ?thesis unfolding f(1) apply runs_to_vcg using J Rl by (auto simp: ss_codes)
          next
            case (e S)
            have o2: "otyk q s1 t" by (rule otyk_trans[OF ou e(2)])
            have J: "?M (0, sint SIMP_STEP_ERROR) t (0, ss1)"
              using st1 oft otyk_otykD[OF o2] o2 e(3,4) by (auto simp: mi_inv_def)
            have Rl: "((0, ss1), c) ∈ mi_rel" using c k by simp
            show ?thesis unfolding e(1) apply runs_to_vcg using J Rl by (auto simp: ss_codes)
          qed
        qed
        done
    qed
    subgoal for x u c by (cases x; cases c) auto
    done
  show ?thesis
    apply (rule runs_to_weaken[OF L])
    by (fastforce split: exception_or_result_splits)
qed

lemma me_body_fail:
  assumes ed: "elim_fn_distinct"
    and r: "sr.simp_rep s q ss" and sd: "sdisj q s" and I: "einv H F ss"
    and rc: "root_ptr_valid (heap_typing s) c"
    and cm: "∀a∈ptr_span c. a ∉ sr.ssfp s q ∧ fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s)"
    and oc: "ocell q s out"
  shows "me_body q turn_off out c ∙ s ?⦃λres t. res = Result 0 ⟶ otyk q s t ∧ (∃S. sr.simp_rep t q S)⦄"
proof -
  have cv: "IS_VALID(8 word) s c" by (rule core.root_ptr_valid_ptr_valid[OF rc])
  have lo: "ssloc q s (ptr_span c)" using cm by (simp add: ssloc_def)
  note SM = runs_to_partial_runs_to_fuse[OF ms_solver_simplify'_fail[OF r I sd lo cv]
              ms_solver_simplify'_einv[OF r I sd lo cv]]
  show ?thesis
    unfolding me_body_def
    apply (rule runs_to_partial_bind)
    apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF SM]])
    subgoal premises P for res t
    proof -
      have st: "smstep q s (ptr_span c) t" and sk: "sskeep q s t"
        and ty: "∀x∈ptr_span c. heap_typing t x = heap_typing s x" and R: "ssimp_res_e H F ss q c res t"
        and RF: "res = Result 0 ⟶ (∃S. sr.simp_rep t q S)"
        using P by blast+
      have ot: "otyk q s t" by (rule smstep_otyk[OF st ty])
      have sdt: "sdisj q t" by (rule sskeep_sdisj[OF sk])
      have oct: "ocell q t out" by (rule ocell_otyk[OF oc ot])
      from R[unfolded ssimp_res_e_def] consider
          (d) "res = Result 0"
        | (u) "res = Result 1" "heap_w8 t c = 0"
        | (n) ss' where "res = Result 1" "heap_w8 t c = 1" "sr.simp_rep t q ss'" "einv H F ss'" "ok (sb ss')" "ekeep ss ss'"
        by blast
      then show ?thesis
      proof cases
        case d
        then show ?thesis using RF ot by (simp; runs_to_vcg; simp)
      next
        case u
        then show ?thesis by (simp; runs_to_vcg; simp)
      next
        case (n ss')
        have b0: "0 ≤ s_bwd_assigns ss'" using n(4) by (simp add: einv_def)
        have us: "use_simplification_C (heap_MsSimpSolver_C t q) ≠ 0"
          using sr.simp_rep_scalars_heap[OF n(3)] n(4) by (simp add: simp_scalars_def einv_def ebase_def)
        note LP = me_loop_fail[OF ed n(3) sdt n(4) n(5) n(6)]
        have KONT: "condition (λs. st = sint SIMP_STEP_ERROR) (return 0)
            (condition (λs. st = sint SIMP_STEP_FAIL) (solver_fail' (bp q)) (me_tail q turn_off out))
            ∙ t2 ?⦃λres t'. res = Result 0 ⟶ otyk q s t' ∧ (∃S. sr.simp_rep t' q S)⦄"
          if J: "mi_inv H F q t ss (0, st) t2 cc"
            and E: "st = sint SIMP_STEP_ERROR ⟶ otyk q t t2 ∧ (∃S. sr.simp_rep t2 q S)" for st t2 cc
        proof -
          obtain k ss2 where cc: "cc = (k, ss2)" by (cases cc)
          from J[unfolded cc mi_inv_def prod.case] consider
              (nx) "st = sint SIMP_STEP_NEXT" "sdisj q t2" "otyk q t t2" "sr.simp_rep t2 q ss2" "einv H F ss2"
            | (cl) "st = sint SIMP_STEP_CLEANUP" "sdisj q t2" "otyk q t t2" "sr.simp_rep t2 q ss2"
                "(ebase H F ss2 ∧ ¬ ok (sb ss2) ∧ ¬ satisfiable F) ∨ (einv H F ss2 ∧ ok (sb ss2))"
            | (f) "st = sint SIMP_STEP_FAIL" "sdisj q t2" "otyk q t t2" "sr.simp_rep t2 q ss2"
            | (e) "st = sint SIMP_STEP_ERROR"
            by blast
          then show ?thesis
          proof cases
            case nx
            have o2: "otyk q s t2" by (rule otyk_trans[OF ot nx(3)])
            have eb: "ebase H F ss2" using nx(5) by (simp add: einv_def)
            note T = me_tail_fail[OF nx(4) nx(2) eb ocell_otyk[OF oct nx(3), unfolded ocell_def, THEN conjunct2]
                ocell_otyk[OF oct nx(3), unfolded ocell_def, THEN conjunct1], of turn_off]
            show ?thesis unfolding nx(1) apply (simp add: ss_codes)
              by (rule runs_to_partial_weaken[OF T[folded ss_codes]]) (use otyk_trans[OF o2] in auto)
          next
            case cl
            have o2: "otyk q s t2" by (rule otyk_trans[OF ot cl(3)])
            have eb: "ebase H F ss2" using cl(5) by (auto simp: einv_def)
            note T = me_tail_fail[OF cl(4) cl(2) eb ocell_otyk[OF oct cl(3), unfolded ocell_def, THEN conjunct2]
                ocell_otyk[OF oct cl(3), unfolded ocell_def, THEN conjunct1], of turn_off]
            show ?thesis unfolding cl(1) apply (simp add: ss_codes)
              by (rule runs_to_partial_weaken[OF T]) (use otyk_trans[OF o2] in auto)
          next
            case f
            have o2: "otyk q s t2" by (rule otyk_trans[OF ot f(3)])
            show ?thesis unfolding f(1) apply (simp add: ss_codes)
              apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF solver_fail'_sfailed[OF f(4)]]])
              using otyk_trans[OF o2] simp_step_otyk by (auto simp: sfailed_def)
          next
            case e
            then show ?thesis using E otyk_trans[OF ot] by (simp add: ss_codes; runs_to_vcg; blast)
          qed
        qed
        show ?thesis unfolding n(1)
          apply simp
          supply runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF me_cond0_spec[OF n(3) b0]], runs_to_vcg]
          apply runs_to_vcg
          using n(2) us apply simp_all
          subgoal
            apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF LP[of 1]]])
            apply simp
            apply (elim exE conjE)
            apply simp
            by (rule KONT[unfolded ptr_span_w8_eq])
          subgoal
            apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF LP[of 0]]])
            apply simp
            apply (elim exE conjE)
            apply simp
            by (rule KONT[unfolded ptr_span_w8_eq])
          done
      qed
    qed
    done
qed

lemma ms_simp_eliminate'_fail:
  assumes ed: "elim_fn_distinct"
    and r: "sr.simp_rep s q ss" and sd: "sdisj q s" and I: "einv H F ss" and oc: "ocell q s out"
  shows "ms_simp_eliminate' q turn_off out ∙ s ?⦃λres t. res = Result 0 ⟶ otyk q s t ∧ (∃S. sr.simp_rep t q S)⦄"
  unfolding me_unfold
  apply runs_to_vcg
  subgoal premises PA for d1 mp vs1
  proof -
    let ?S1 = "heap_w8.stack_ptr_acquire 1 vs1 mp d1 s"
    have al1: "(mp, d1) ∈ stack_allocs 1 𝒮 TYPE(8 word) (heap_typing s)" using PA by simp
    note C = er_cell[OF al1 r sd]
    have r1: "sr.simp_rep ?S1 q ss" and sd1: "sdisj q ?S1" and rv1: "root_ptr_valid (heap_typing ?S1) mp"
      and cm: "∀a∈ptr_span mp. a ∉ sr.ssfp ?S1 q ∧ fst (heap_typing ?S1 a) ∧ a ∉ stack_free (heap_typing ?S1)"
      using C(1) by blast+
    have oc1: "ocell q ?S1 out" by (rule ocell_otyk[OF oc C(7)])
    note BF = me_body_fail[OF ed r1 sd1 I rv1 cm oc1, of turn_off]
    note BT = me_body_spec[OF elim_hyp_full bsubv_hyp_holds ed r1 sd1 I rv1 cm oc1, of turn_off]
    note B = runs_to_partial_runs_to_fuse[OF BF BT]
    have X: "me_body q turn_off out mp ∙ ?S1 ?⦃λr u. r = Result 0 ⟶
               otyk q s (heap_w8.stack_ptr_release 1 mp u) ∧
               (∃S. sr.simp_rep (heap_w8.stack_ptr_release 1 mp u) q S)⦄"
    proof (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF B]])
      fix res u
      assume P0: "(res = Result 0 ⟶ otyk q ?S1 u ∧ (∃S. sr.simp_rep u q S)) ∧
                  me_post H F q ?S1 ss turn_off out res u ∧ ofr q (ptr_span mp ∪ ptr_span out) ?S1 u ∧ mres q res u"
      show "res = Result 0 ⟶
            otyk q s (heap_w8.stack_ptr_release 1 mp u) ∧
            (∃S. sr.simp_rep (heap_w8.stack_ptr_release 1 mp u) q S)"
      proof
        assume "res = Result 0"
        then obtain S where oy: "otyk q ?S1 u" and ru: "sr.simp_rep u q S" and su: "sdisj q u"
          using P0 by (auto simp: me_post_def)
        note T = C(4)[OF su oy ru]
        show "otyk q s (heap_w8.stack_ptr_release 1 mp u) ∧
              (∃S. sr.simp_rep (heap_w8.stack_ptr_release 1 mp u) q S)"
          using T by blast
      qed
    qed
    show ?thesis apply (simp only: One_nat_def) using X[unfolded One_nat_def] .
  qed
  done

section ‹6. Simplifier solve failure (‹ms_simp_solve'›, ‹ms_simp_solve_limited'›, ‹sfail_hyp_holds›)›

lemma ss_elim_fail:
  fixes rp :: "MsLbool_C ptr"
  assumes ed: "elim_fn_distinct"
    and rt: "sr.simp_rep t q S1" and E: "efi q s1 ef t" and I: "einv H F S1" and to: "turn_off ≠ 0"
    and lc: "lc0 q s1 ef rp"
  shows "ss_elim q turn_off rp ∙ t ?⦃λr u. r = Exn (Inr ()) ⟶ efi q s1 ef u ∧ (∃S. sr.simp_rep u q S)⦄"
proof -
  have sdt: "sdisj q t" using E by (simp add: efi_def)
  obtain xs where ev: "int.rep t ef xs" using E by (auto simp: efi_def)
  have djt: "int.fp t ef ∩ sr.ssfp t q = {}" using E by (simp add: efi_def)
  have nsf: "int.fp t ef ∩ stack_free (heap_typing t) = {}" by (rule int_blk_not_stack[OF ev])
  show ?thesis
    unfolding ss_elim_def
    apply runs_to_vcg
    subgoal premises PA for d1 mp vs1
    proof -
      let ?S1 = "heap_w8.stack_ptr_acquire 1 vs1 mp d1 t"
      let ?R = "λu. heap_w8.stack_ptr_release 1 mp u"
      have al1: "(mp, d1) ∈ stack_allocs 1 𝒮 TYPE(8 word) (heap_typing t)" using PA by simp
      note C = er_cell[OF al1 rt sdt]
      note sf1 = stack_alloc_facts[OF al1]
      have fr1: "lframe (ptr_span mp) t ?S1" using w8_stack_acquire[OF al1, of vs1] by simp
      have r1: "sr.simp_rep ?S1 q S1" and e1: "sr.ssfp ?S1 q = sr.ssfp t q" and sd1: "sdisj q ?S1"
        and rv1: "root_ptr_valid (heap_typing ?S1) mp"
        and cm: "∀a∈ptr_span mp. a ∉ sr.ssfp ?S1 q ∧ fst (heap_typing ?S1 a) ∧ a ∉ stack_free (heap_typing ?S1)"
        using C(1) by blast+
      have dmp: "ptr_span mp ∩ int.fp t ef = {}" using sf1(2) nsf by blast
      have F1: "int.rep ?S1 ef xs ∧ int.fp ?S1 ef = int.fp t ef" using int.rep_frame[OF ev fr1] dmp by blast
      have dj1: "int.fp ?S1 ef ∩ sr.ssfp ?S1 q = {}" using F1 djt e1 by simp
      have oc1: "ocell q ?S1 mp" unfolding ocell_def using rv1 cm by blast
      have dmp1: "ptr_span mp ∩ int.fp ?S1 ef = {}" using dmp F1 by simp
      have KE: "efi q s1 ef u" if "otyk q t u" "sdisj q u" "int.rep u ef xs" "int.fp u ef = int.fp t ef" for u
      proof (rule efi_step[OF E that(2) that(1) that(3) that(4)])
        have "∀a∈int.fp t ef. a ∉ sr.ssfp t q ∧ fst (heap_typing t a) ∧ a ∉ stack_free (heap_typing t)"
          using djt int.rep_typed[OF ev] nsf by blast
        then show "int.fp u ef ∩ sr.ssfp u q = {}" using that(1,4) by (auto simp: otyk_def)
      qed
      note EF1 = elim_fr_hyp_holds[OF elim_hyp_full bsubv_hyp_holds ed, unfolded elim_fr_hyp_def, rule_format, OF r1 sd1 I oc1, of turn_off]
      note ELF = ms_simp_eliminate'_fail[OF ed r1 sd1 I oc1, of turn_off]
      note ELT = ms_simp_eliminate'_spec[OF elim_hyp_full bsubv_hyp_holds ed r1 sd1 I oc1, of turn_off]
      note ELIM = runs_to_partial_runs_to_fuse[OF ELF runs_to_partial_runs_to_fuse[OF EF1 ELT]]
      have FR: "int.rep u ef xs ∧ int.fp u ef = int.fp t ef" if "ofr q (ptr_span mp) ?S1 u" for u
        using ivec_ofr[OF that conjunct1[OF F1] dj1 dmp1] F1 by simp
      have ELV: "ms_simp_eliminate' q turn_off mp ∙ ?S1 ?⦃Q⦄"
        if D: "⋀u. ofr q (ptr_span mp) ?S1 u ⟹ otyk q ?S1 u ⟹ sdisj q u ⟹ (∃S. sr.simp_rep u q S) ⟹ Q (Result 0) u"
          and O: "⋀u. Q (Result 1) u" for Q
      proof (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF ELIM]])
        fix r u
        assume A: "(r = Result 0 ⟶ otyk q ?S1 u ∧ (∃S. sr.simp_rep u q S)) ∧
                   (ofr q (ptr_span mp) ?S1 u ∧ (Dead u (bp q) ⟶ r = Result 0)) ∧
                   me_post H F q ?S1 S1 turn_off mp r u"
        show "Q r u"
        proof (cases "r = Result 0")
          case True
          then have "ofr q (ptr_span mp) ?S1 u" "otyk q ?S1 u" "sdisj q u" "∃S. sr.simp_rep u q S"
            using A by (auto simp: me_post_def)
          then show ?thesis using True D by blast
        next
          case False
          then have "¬ Dead u (bp q)" using A by blast
          then have "r = Result 1" using A by (auto simp: me_post_def)
          then show ?thesis using O by simp
        qed
      qed
      show ?thesis
        supply ELV[runs_to_vcg]
        apply (simp only: One_nat_def[symmetric])
        apply runs_to_vcg
        subgoal premises Q for u
        proof -
          have ns: "ofr q (ptr_span mp) ?S1 u" using Q(1) by simp
          have oy: "otyk q ?S1 u" using Q(2) by simp
          have su: "sdisj q u" using Q(3) .
          obtain S where ru: "sr.simp_rep u q S" using Q(4) by blast
          have fr: "lframe (ptr_span mp) u (?R u)" by (rule C(6)[OF su otyk_otykD[OF oy]])
          note RT = C(4)[OF su oy ru]
          have FRu: "int.rep (?R u) ef xs ∧ int.fp (?R u) ef = int.fp t ef"
            using int.rep_frame[OF conjunct1[OF FR[OF ns]] fr] FR[OF ns] dmp by simp
          show ?thesis
            apply (simp only: One_nat_def[symmetric])
            by (rule KE[OF conjunct2[OF RT] C(3)[OF su otyk_otykD[OF oy]]]) (use FRu in simp_all)
        qed
        subgoal premises Q for u
          using Q(4) C(4)[unfolded One_nat_def, OF Q(3) Q(2)] by (auto simp: One_nat_def)
        done
    qed
    done
qed

lemma ss_mid_sat_fail:
  assumes E: "efi q s1 ef t" and lc: "lc0 q s1 ef rp"
    and FZ: "frzK H F Sb (length (asm (sb Sb))) S1" and al: "length (asm (sb Sb)) < 2^30"
    and h: "heap_MsLbool_C t rp = ms_lbool_from_bool' c" and c0: "c ≠ 0"
    and rt: "sr.simp_rep t q S" and I0: "einv H F S0" and ok0: "ok (sb S0)" and ek: "ekeep S1 S0"
    and eo: "eo_off_post S0 S" and asS: "asm (sb S) = asm (sb S1)"
  shows "ss_mid q rp ∙ t ?⦃λr u. r = Exn (Inr ()) ⟶ efi q s1 ef u ∧ (∃S'. sr.simp_rep u q S')⦄"
proof -
  note L = lc0_efi[OF lc E]
  have sdt: "sdisj q t" using E by (simp add: efi_def)
  obtain xs where ev: "int.rep t ef xs" using E by (auto simp: efi_def)
  have djt: "int.fp t ef ∩ sr.ssfp t q = {}" using E by (simp add: efi_def)
  have nsf: "int.fp t ef ∩ stack_free (heap_typing t) = {}" by (rule int_blk_not_stack[OF ev])
  have rpv: "IS_VALID(MsLbool_C) t rp" using core.root_ptr_valid_ptr_valid[OF conjunct1[OF L]] .
  obtain R X Z where w: "simp_wf_full2 H F R X Z S0" using I0 unfolding einv_def ebase_def by blast
  have si: "simp_inv F S0" using simp_wfD(2)[OF simp_wf_occD(1)[OF simp_wf_fullD(1)[OF simp_wf_full2D(1)[OF w]]]] .
  have li: "linv F (sv S0)" using si ok0 by (simp add: simp_inv_def)
  have dc: "sdc S0" and lr: "lrn (sb S0) = []" and tl: "tlim (sb S0) = []" using I0 by (auto simp: einv_def ebase_def)
  note AP = eo_off_API0[OF eo li ok0 dc lr tl]
  have sbS1: "sb S1 = sb Sb" and fz1: "∀j<length (asm (sb Sb)). lit_var (asm (sb Sb) ! j) ∈ sfroz S1"
    using FZ by (simp_all add: frzK_def)
  have A: "asm (sb S) = asm (sb Sb)" using asS sbS1 by simp
  have al': "length (asm (sb S)) < 2^30" using A al by simp
  have fe: "sfroz S0 = sfroz S1" using ek by (simp add: ekeep_def sfroz_def)
  have ae: "∀a∈set (asm (sb S)). lit_var a ∉ selim S0"
  proof
    fix a assume a: "a ∈ set (asm (sb S))"
    then obtain j where j: "j < length (asm (sb Sb))" "a = asm (sb Sb) ! j" using A by (metis in_set_conv_nth)
    have "lit_var a ∈ sfroz S0" using fz1 j fe by simp
    then show "lit_var a ∉ selim S0" using linvD(6)[OF li] by (auto simp: sv_def)
  qed
  have lo: "ssloc q t (ptr_span rp)" using L by (auto simp: ssloc_def)
  note CS0 = simp_core_solve2[OF rt sdt AP(1) al' lo conjunct1[OF L] solve_nd_hyp_holds]
  note CSS = ms_solver_solve'_spec0[OF sr.simp_rep_base[OF rt] AP(1) al' ssloc_sloc[OF lo, unfolded sloc_xloc] conjunct1[OF L]]
  note CSC = ms_solver_solve'_ck[OF cks_from_rep[OF rt sdt], of "bp q" rp]
  note CS = runs_to_partial_runs_to_fuse[OF CSC runs_to_partial_runs_to_fuse[OF runs_to_partial_of_runs_to[OF CSS] CS0]]
  have drp: "ptr_span rp ∩ int.fp t ef = {}" using L by blast
  have EU: "efi q s1 ef u"
    if "smstep q t (ptr_span rp) u" "∀x∈ptr_span rp. heap_typing u x = heap_typing t x" "sdisj q u" for u
  proof -
    have ot: "otyk q t u" by (rule smstep_otyk[OF that(1,2)])
    note F = ivec_smstep[OF that(1) ev djt drp]
    have "∀a∈int.fp t ef. a ∉ sr.ssfp t q ∧ fst (heap_typing t a) ∧ a ∉ stack_free (heap_typing t)"
      using djt int.rep_typed[OF ev] nsf by blast
    then have "int.fp u ef ∩ sr.ssfp u q = {}" using ot F by (auto simp: otyk_def)
    then show ?thesis using efi_step[OF E that(3) ot] F by blast
  qed
  have CSV: "ms_solver_solve' (bp q) rp ∙ t ?⦃Q⦄"
    if D: "⋀u. efi q s1 ef u ⟹ (∃S'. sr.simp_rep u q S') ⟹ Q (Result 0) u"
      and O: "⋀u c' sr'. efi q s1 ef u ⟹ sdisj q u ⟹ sr.simp_rep u q (S⦇sb := c'⦈) ⟹
              solve_post (scur S0) (asm (sb S)) sr' c' ⟹ nv c' = nv (sb S) ⟹ dec c' = dec (sb S) ⟹
              heap_MsLbool_C u rp = sres_enc sr' ⟹ Q (Result 1) u" for Q
  proof (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF CS]])
    fix r :: "(unit, 8 word) exception_or_result" and u
    assume 1: "cks q u ∧
      (sstep t (bp q) (ptr_span rp) u ∧ (∀x∈ptr_span rp. heap_typing u x = heap_typing t x) ∧ solveR (scur S0) (asm (sb S)) (bp q) rp r u) ∧
      (smstep q t (ptr_span rp) u ∧ sdisj q u ∧ (∀x∈ptr_span rp. heap_typing u x = heap_typing t x) ∧
       ((r = Result 0 ∧ Dead u (bp q)) ∨
        (r = Result 1 ∧ (∃c' sr'. sr.simp_rep u q (S⦇sb := c'⦈) ∧ solve_post (scur S0) (asm (sb S)) sr' c' ∧
                                    nv c' = nv (sb S) ∧ dec c' = dec (sb S) ∧ heap_MsLbool_C u rp = sres_enc sr'))))"
    have ck: "cks q u" and st: "sstep t (bp q) (ptr_span rp) u"
      and sm: "smstep q t (ptr_span rp) u" and sdu: "sdisj q u"
      and ty: "∀x∈ptr_span rp. heap_typing u x = heap_typing t x" using 1 by blast+
    have Eu: "efi q s1 ef u" by (rule EU[OF sm ty sdu])
    show "Q r u"
    proof (cases "r = Result 0")
      case True
      then have dd: "Dead u (bp q)" using 1 by auto
      have ex: "∃S'. sr.simp_rep u q S'"
        using sstep_dead_rep[OF rt st ssloc_sofp[OF lo] dd ck] by blast
      show ?thesis using True D[OF Eu ex] by simp
    next
      case False
      then obtain c' sr' where r1: "r = Result 1" and ru: "sr.simp_rep u q (S⦇sb := c'⦈)"
        and sp: "solve_post (scur S0) (asm (sb S)) sr' c'" and nv: "nv c' = nv (sb S)" and dc': "dec c' = dec (sb S)"
        and hp: "heap_MsLbool_C u rp = sres_enc sr'"
        using 1 by auto
      show ?thesis using r1 O[OF Eu sdu ru sp nv dc' hp] by simp
    qed
  qed
  have EXV: "ms_simp_extend_model' q ∙ u ?⦃Q⦄"
    if r: "sr.simp_rep u q (S⦇sb := c'⦈)" and sd: "sdisj q u" and sp: "solve_post (scur S0) (asm (sb S)) SR_True c'"
      and nv: "nv c' = nv (sb S)" and dec: "dec c' = dec (sb S)"
      and D: "⋀w S'. simp_step q u w ⟹ sdisj q w ⟹ sr.simp_rep w q S' ⟹ Q (Result 0) w"
      and O: "⋀w. Q (Result 1) w" for u c' Q
    by (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF
          runs_to_partial_runs_to_fuse[OF ms_simp_extend_model'_sk[OF sskeep_refl[OF sd]]
            simp_extend_sat[OF r sp eo I0 ok0 nv dec ae]]]])
       (use D O sskeep_sdisj in blast)
  have RPT: "ms_report_rule' ∙ x ?⦃Q⦄" if "Q (Result ()) x" for x Q
    by (rule runs_to_partial_of_runs_to) (simp add: ms_report_rule'_spec that)
  have EXT: "ms_simp_extend_model' q ∙ u ?⦃Q⦄"
    if Eu: "efi q s1 ef u" and su: "sdisj q u"
      and ex: "∃c' sr'. sr.simp_rep u q (S⦇sb := c'⦈) ∧ solve_post (scur S0) (asm (sb S)) sr' c' ∧
               nv c' = nv (sb S) ∧ dec c' = dec (sb S) ∧ heap_MsLbool_C u rp = sres_enc sr' ∧
               ms_lbool_equal' (heap_MsLbool_C u rp) (MsLbool_C 0) ≠ 0"
      and D: "⋀w S'. efi q s1 ef w ⟹ sr.simp_rep w q S' ⟹ Q (Result 0) w"
      and O: "⋀w. Q (Result 1) w"
    for u Q
  proof -
    obtain c' sr' where ru: "sr.simp_rep u q (S⦇sb := c'⦈)"
      and sp: "solve_post (scur S0) (asm (sb S)) sr' c'"
      and nv: "nv c' = nv (sb S)" and dc': "dec c' = dec (sb S)"
      and hp: "heap_MsLbool_C u rp = sres_enc sr'"
      and eq0: "ms_lbool_equal' (heap_MsLbool_C u rp) (MsLbool_C 0) ≠ 0"
      using ex by blast
    have srT: "sr' = SR_True" using hp eq0 lbool_facts(3) by simp
    show ?thesis
      by (rule EXV[OF ru su sp[unfolded srT] nv dc'])
         (use D O efi_simp_step[OF Eu] in blast)+
  qed
  have cc: "ms_lbool_equal' (heap_MsLbool_C t rp) (MsLbool_C 0) ≠ 0" using h c0 lbool_facts(2) by simp
  show ?thesis
    unfolding ss_mid_def
    supply RPT[runs_to_vcg] CSV[runs_to_vcg] EXT[runs_to_vcg]
    apply runs_to_vcg
    using cc by blast+
qed

lemma ss_core_fail:
  fixes rp out :: "MsLbool_C ptr"
  assumes ed: "elim_fn_distinct"
    and r: "sr.simp_rep s1 q ss" and I: "einv H F ss" and E: "efi q s1 ef s1" and to: "turn_off ≠ 0"
    and al: "length (asm (sb ss)) < 2^30" and lcr: "lc0 q s1 ef rp" and lco: "lc0 q s1 ef out"
  shows "ss_core q turn_off ef out rp True ∙ s1 ?⦃λr u. r = Exn (Inr ()) ⟶ efi q s1 ef u ∧ (∃S. sr.simp_rep u q S)⦄"
proof -
  have FRZV: "ss_frz q ef ∙ s1 ?⦃Q⦄"
    if "⋀t i S. efi q s1 ef t ⟹ sr.simp_rep t q S ⟹ frzK H F ss (length (asm (sb ss))) S ⟹ Q (Result i) t"
       "⋀t S. efi q s1 ef t ⟹ sr.simp_rep t q S ⟹ Q (Exn (Inr ())) t" for Q
    by (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF ss_frz_spec[OF r I E ed]]]) (use that in blast)
  have UNFV: "do { do { guard (λs. IS_VALID(MsIntVec_C) s ef); i ← ss_unfrz q ef; skip }; ss_fin q ef out rp } ∙ u
              ?⦃λr w. r = Exn (Inr ()) ⟶ efi q s1 ef w ∧ (∃S. sr.simp_rep w q S)⦄"
    if Eu: "efi q s1 ef u" and ru: "sr.simp_rep u q S'" and slu: "slen S'" for u S'
    supply runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF ss_unfrz_spec[OF ru slu Eu ed lcr]], runs_to_vcg]
           runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF ss_fin_spec[OF _ _ lcr lco]], runs_to_vcg]
    by runs_to_vcg auto
  show ?thesis
    unfolding ss_core_def when_def condition_True
    supply FRZV[runs_to_vcg]
    apply runs_to_vcg
    subgoal premises P for t S1
    proof -
      have IS: "einv H F S1" using P(3) by (simp add: frzK_def)
      note EL = runs_to_partial_runs_to_fuse[OF ss_elim_fail[OF ed P(2) P(1) IS to lcr]
                  ss_elim_spec[OF elim_hyp_full bsubv_hyp_holds ed elim_fr_hyp_holds[OF elim_hyp_full bsubv_hyp_holds ed] P(2) P(1) IS to lcr]]
      show ?thesis
        apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF EL]])
        subgoal premises ELP for r u
        proof -
          from ELP consider
              (z) c S where "r = Result ()" "efi q s1 ef u" "heap_MsLbool_C u rp = ms_lbool_from_bool' c" "c = 0"
                "¬ satisfiable F" "sr.simp_rep u q S" "slen S"
            | (o) c S0 S where "r = Result ()" "efi q s1 ef u" "heap_MsLbool_C u rp = ms_lbool_from_bool' c" "c ≠ 0"
                "sr.simp_rep u q S" "einv H F S0" "ok (sb S0)" "ekeep S1 S0" "eo_off_post S0 S" "asm (sb S) = asm (sb S1)"
            | (e) S where "r = Exn (Inr ())" "efi q s1 ef u" "sr.simp_rep u q S"
            by blast
          then show ?thesis
          proof cases
            case (z c S)
            note MU = ss_mid_unsat[OF z(2) lcr z(6) z(7) _ z(5), of ss]
            show ?thesis unfolding z(1)
              apply simp
              apply (rule runs_to_partial_bind)
              apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF MU]])
              subgoal using z(3,4) by simp
              using UNFV by auto
          next
            case (o c S0 S)
            note MF = ss_mid_sat_fail[OF o(2) lcr P(3) al o(3) o(4) o(5-10)]
            note MT = ss_mid_sat[OF solve_nd_hyp_holds o(2) lcr P(3) al o(3) o(4) o(5-10)]
            note MS = runs_to_partial_runs_to_fuse[OF MF MT]
            show ?thesis unfolding o(1)
              apply simp
              apply (rule runs_to_partial_bind)
              apply (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF MS]])
              using UNFV by auto
          next
            case (e S) then show ?thesis by auto
          qed
        qed
        done
    qed
    subgoal by blast
    done
qed

lemma ss_fail_rep:
  assumes E: "efi q s1 ef t" and rt: "sr.simp_rep t q S"
  shows "ss_fail q ef ∙ t ⦃λr u. r = Exn 0 ∧ sdisj q u ∧ otyk q s1 u ∧ (∃S'. sr.simp_rep u q S')⦄"
proof -
  have A: "liftE (solver_fail' (bp q)) ∙ u ⦃λr w. ∃v. r = Result v ∧ v = 0 ∧ sdisj q w ∧ otyk q s1 w ∧ (∃S'. sr.simp_rep w q S')⦄"
    if h: "sdisj q u" "otyk q s1 u" "sr.simp_rep u q S" for u
  proof -
    note SF = runs_to_partial_runs_to_fuse[OF solver_fail'_sk[OF sskeep_refl[OF h(1)]] solver_fail'_sfailed[OF h(3)]]
    show ?thesis
      apply (rule runs_to_liftE)
      apply (rule runs_to_weaken[OF SF])
      subgoal premises Q for r w
      proof -
        have sf: "sfailed q S u w" and sk: "sskeep q u w" and r0: "r = Result 0" using Q by blast+
        have ow: "otyk q u w" and rw: "sr.simp_rep w q (sfail S)" using sf simp_step_otyk by (auto simp: sfailed_def)
        show ?thesis using r0 sskeep_sdisj[OF sk] otyk_trans[OF h(2) ow] rw by auto
      qed
      done
  qed
  show ?thesis
    unfolding ss_fail_def
    apply (rule runs_to_bind)
    apply (rule runs_to_liftE)
    apply (rule runs_to_weaken[OF efi_clear[OF E rt]])
    apply clarsimp
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF A], assumption+)
    by fastforce
qed

lemma ss_in_fail:
  fixes out :: "MsLbool_C ptr"
  assumes ed: "elim_fn_distinct"
    and rb: "sr.simp_rep s0 q ss" and sdb: "sdisj q s0" and I: "einv H F ss"
    and sp: "simplify ≠ 0" and to: "turn_off ≠ 0" and al: "length (asm (sb ss)) < 2^30"
    and evb: "int.rep s0 ef []" and bb: "int.blk s0 ef = {}"
    and cmb: "∀a∈ptr_span ef. a ∉ sr.ssfp s0 q ∧ fst (heap_typing s0 a) ∧ a ∉ stack_free (heap_typing s0)"
    and rvo: "root_ptr_valid (heap_typing s0) out" and olb: "ssloc q s0 (ptr_span out)"
    and doe: "ptr_span out ∩ ptr_span ef = {}"
  shows "ss_in q simplify turn_off ef out ∙ s0
           ?⦃λr u. r = Result 0 ⟶ sdisj q u ∧ otyk q s0 u ∧ (∃S. sr.simp_rep u q S)⦄"
  unfolding ss_in_def
  apply runs_to_vcg
  subgoal premises PA for d1 mp
  proof -
    have al1: "(mp, d1) ∈ stack_allocs 1 𝒮 TYPE(MsLbool_C) (heap_typing s0)" using PA by simp
    let ?S1 = "heap_MsLbool_C.stack_ptr_acquire 1 [MsLbool_C 0] mp d1 s0"
    let ?R = "λu. heap_MsLbool_C.stack_ptr_release 1 mp u"
    note C = er_cellL[where ?vs1.0="[MsLbool_C 0]", OF al1 rb sdb]
    note sf1 = stack_alloc_facts[OF al1]
    have fr1: "lframe (ptr_span mp) s0 ?S1" using lbool_stack_acquire[OF al1, of "[MsLbool_C 0]"] by simp
    have r1: "sr.simp_rep ?S1 q ss" and e1: "sr.ssfp ?S1 q = sr.ssfp s0 q" and sd1: "sdisj q ?S1"
      and rv1: "root_ptr_valid (heap_typing ?S1) mp"
      and cm: "∀a∈ptr_span mp. a ∉ sr.ssfp ?S1 q ∧ fst (heap_typing ?S1 a) ∧ a ∉ stack_free (heap_typing ?S1)"
      using C(1) by blast+
    have fpb: "int.fp s0 ef = ptr_span ef" using bb by (simp add: int.fp_def)
    have dme: "ptr_span mp ∩ int.fp s0 ef = {}" using sf1(2) cmb fpb by blast
    have F1: "int.rep ?S1 ef [] ∧ int.fp ?S1 ef = int.fp s0 ef" using int.rep_frame[OF evb fr1] dme by blast
    have E1: "efi q ?S1 ef ?S1"
      unfolding efi_def efj_def using sd1 F1 fpb cmb e1 by auto
    have lcr: "lc0 q ?S1 ef mp" unfolding lc0_def using rv1 cm sf1(2) cmb by blast
    have dmo: "ptr_span out ∩ ptr_span mp = {}"
      using root_valid_not_stack_free[OF rvo] sf1(2) by fastforce
    have tyo: "∀a∈ptr_span out. heap_typing ?S1 a = heap_typing s0 a" using lframe_typing_out[OF fr1] dmo by blast
    have lco: "lc0 q ?S1 ef out"
      unfolding lc0_def
    proof
      show "root_ptr_valid (heap_typing ?S1) out" by (rule root_ptr_valid_cong[OF rvo]) (use tyo in simp)
      show "∀a∈ptr_span out. a ∉ sr.ssfp ?S1 q ∧ a ∉ ptr_span ef ∧ fst (heap_typing ?S1 a) ∧ a ∉ stack_free (heap_typing ?S1)"
        using olb tyo e1 doe ec_nsf_keep by (fastforce simp: ssloc_def)
    qed
    have us: "s_use_simp ss" using I by (simp add: einv_def ebase_def)
    have ret: "simplify ≠ 0 ∧ use_simplification_C (heap_MsSimpSolver_C ?S1 q) ≠ 0"
      using sp us sr.simp_rep_scalars_heap[OF r1] by (simp add: simp_scalars_def)
    note CF = ss_core_fail[OF ed r1 I E1 to al lcr lco]
    note CT = ss_core_spec[OF elim_hyp_full bsubv_hyp_holds ed elim_fr_hyp_holds[OF elim_hyp_full bsubv_hyp_holds ed] solve_nd_hyp_holds r1 I E1 to al lcr lco]
    note CS = runs_to_partial_runs_to_fuse[OF CF CT]
    have CORE: "ss_core q turn_off ef out mp b ∙ ?S1 ?⦃P⦄"
      if "b" "⋀u. P (Exn (Inl 1)) u"
         "⋀u. efi q ?S1 ef u ⟹ (∃S. sr.simp_rep u q S) ⟹ P (Exn (Inr ())) u" for b P
    proof -
      have "ss_core q turn_off ef out mp True ∙ ?S1 ?⦃P⦄"
        by (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF CS]]) (use that(2,3) in blast)
      then show ?thesis using that(1) by simp
    qed
    have FAIL: "ss_fail q ef ∙ u ?⦃P⦄"
      if f1: "efi q ?S1 ef u" and f2: "∃S. sr.simp_rep u q S"
        and f3: "⋀w. sdisj q w ⟹ otyk q ?S1 w ⟹ (∃S'. sr.simp_rep w q S') ⟹ P (Exn 0) w" for u P
    proof -
      obtain S where rS: "sr.simp_rep u q S" using f2 by blast
      show ?thesis
        by (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF ss_fail_rep[OF f1 rS]]])
           (use f3 in blast)
    qed
    have DEADF: "sdisj q (?R u) ∧ otyk q s0 (?R u) ∧ (∃S. sr.simp_rep (?R u) q S)"
      if "sdisj q u" "otyk q ?S1 u" "∃S. sr.simp_rep u q S" for u
      using that(3) C(3)[OF that(1) otyk_otykD[OF that(2)]] C(4)[OF that(1,2)] by blast
    show ?thesis
      supply CORE[runs_to_vcg] FAIL[runs_to_vcg]
      apply (simp only: One_nat_def[symmetric])
      apply runs_to_vcg
      using ret DEADF by auto
  qed
  done

lemma ms_simp_solve'_fail:
  fixes out :: "MsLbool_C ptr"
  assumes ed: "elim_fn_distinct"
    and r: "sr.simp_rep s q ss" and sd: "sdisj q s" and I: "einv H F ss"
    and sp: "simplify ≠ 0" and to: "turn_off ≠ 0" and al: "length (asm (sb ss)) < 2^30"
    and rvo: "root_ptr_valid (heap_typing s) out" and ol: "ssloc q s (ptr_span out)"
  shows "ms_simp_solve' q simplify turn_off out ∙ s ?⦃λr t. r = Result 0 ⟶ (∃S. sr.simp_rep t q S) ∧ otyk q s t⦄"
  unfolding ss_unfold3
  apply runs_to_vcg
  subgoal using r otyk_refl by blast
  subgoal premises PA for d ef vs
  proof -
    have al0: "(ef, d) ∈ stack_allocs 1 𝒮 TYPE(MsIntVec_C) (heap_typing s)" using PA by simp
    let ?Sa = "heap_MsIntVec_C.stack_ptr_acquire 1 vs ef d s"
    note A = ivec_stack_acquire[OF al0, of vs]
    note sf = hb_stack_alloc_facts[OF al0]
    have v1: "IS_VALID(MsIntVec_C) ?Sa ef" using core.root_ptr_valid_ptr_valid[OF sf(3)] A by simp
    have sda: "sdisj q ?Sa" using sskeep_sdisj[OF sk_acq_MsIntVec_C[OF sskeep_refl[OF sd] al0]] by blast
    note INIT = runs_to_partial_runs_to_fuse[OF ms_vec_init'_sk[OF sskeep_refl[OF sda]] ms_vec_init'_spec_ty[OF v1]]
    have doe: "ptr_span out ∩ ptr_span ef = {}" using root_valid_not_stack_free[OF rvo] sf(2) by fastforce
    have AFTER: "ss_in q simplify turn_off ef out ∙ t ?⦃λr u. r = Result 0 ⟶
        (∃S. sr.simp_rep (heap_MsIntVec_C.stack_ptr_release 1 ef u) q S) ∧
        otyk q s (heap_MsIntVec_C.stack_ptr_release 1 ef u)⦄"
      if P: "sskeep q ?Sa t" "heap_typing t = heap_typing ?Sa" "int.rep t ef []" "int.blk t ef = {}" "lframe (ptr_span ef) ?Sa t"
      for t
    proof -
      have sdt: "sdisj q t" using sskeep_sdisj[OF P(1)] .
      have fr: "lframe (ptr_span ef) s t" using lframe_trans[OF conjunct1[OF A] P(5)] by simp
      have ty: "heap_typing t = d" using P(2) A by simp
      note V = er_cellV[OF al0 fr ty r sd]
      have rb: "sr.simp_rep t q ss" and est: "sr.ssfp t q = sr.ssfp s q"
        and cmb: "∀a∈ptr_span ef. a ∉ sr.ssfp t q ∧ fst (heap_typing t a) ∧ a ∉ stack_free (heap_typing t)"
        using V(1) by blast+
      have tyo: "∀a∈ptr_span out. heap_typing t a = heap_typing s a" using lframe_typing_out[OF fr] doe by blast
      have rvt: "root_ptr_valid (heap_typing t) out" by (rule root_ptr_valid_cong[OF rvo]) (use tyo in simp)
      have olt: "ssloc q t (ptr_span out)" using ol tyo est ec_nsf_keep by (fastforce simp: ssloc_def)
      show ?thesis
      proof (rule runs_to_partial_weaken[OF ss_in_fail[OF ed rb sdt I sp to al P(3,4) cmb rvt olt doe]])
        fix r' u assume "r' = Result 0 ⟶ sdisj q u ∧ otyk q t u ∧ (∃S. sr.simp_rep u q S)"
        then show "r' = Result 0 ⟶
          (∃S. sr.simp_rep (heap_MsIntVec_C.stack_ptr_release 1 ef u) q S) ∧
          otyk q s (heap_MsIntVec_C.stack_ptr_release 1 ef u)"
          using V(4) by blast
      qed
    qed
    show ?thesis
      supply runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF INIT], unfolded One_nat_def, runs_to_vcg]
      apply runs_to_vcg
      subgoal premises P for t
      proof -
        have l5: "lframe (ptr_span ef) (heap_MsIntVec_C.stack_ptr_acquire (Suc 0) vs ef d s) t" using P(5) by simp
        show ?thesis
          by (rule runs_to_partial_weaken[OF AFTER[unfolded One_nat_def, OF P(1-4) l5]]) simp
      qed
      done
  qed
  done

lemma ms_simp_solve_limited'_fail:
  fixes out :: "MsLbool_C ptr"
  assumes ed: "elim_fn_distinct"
    and r: "sr.simp_rep s q ss" and sd: "sdisj q s" and I: "einv H F (ss⦇sb := (sb ss)⦇asm := A⦈⦈)"
    and sp: "simplify ≠ 0" and to: "turn_off ≠ 0" and al: "length A < 2^30"
    and av: "int.rep s av (map word_of_int A)" "irange A"
    and dis: "int.fp s av ∩ int.fp s (ivp (bp q) IAssumptions) = {}"
    and rvo: "root_ptr_valid (heap_typing s) out" and ol: "ssloc q s (ptr_span out)"
  shows "ms_simp_solve_limited' q av simplify turn_off out ∙ s
           ?⦃λr t. r = Result 0 ⟶ (∃S. sr.simp_rep t q S) ∧ otyk q s t⦄"
proof -
  let ?ss = "ss⦇sb := (sb ss)⦇asm := A⦈⦈"
  note rb = sr.simp_rep_base[OF r]
  have f: "IAssumptions ≠ IAssigns" "IAssumptions ≠ ITrail" by simp_all
  have eqp: "ivp (bp q) IAssumptions = PTR(MsIntVec_C) &(q→[''base_C'', ''assumptions_C''])" by simp
  note COPY = runs_to_partial_runs_to_fuse[OF ms_vec_copy'_sk[OF sskeep_refl[OF sd]] ms_vec_copy'_solver[OF rb f av(1) dis]]
  have AFT: "ms_simp_solve' q simplify turn_off out ∙ t ?⦃λr u. r = Result 0 ⟶ (∃S. sr.simp_rep u q S) ∧ otyk q s u⦄"
    if k: "sskeep q s t" and rt: "solver_rep t (bp q) ((sb ss)⦇asm := A⦈)" and st: "sstep s (bp q) {} t" for t
  proof -
    have hk: "coll_hook (hooks ((sb ss)⦇asm := A⦈)) ≠ 0 ⟶ coll_ctx (hooks ((sb ss)⦇asm := A⦈)) = ptr_val q"
      using sr.simp_rep_ctx[OF r] by simp
    note CS = sr.simp_rep_core_step[OF r st rt _ sskeep_ssded[OF k] hk]
    have r1: "sr.simp_rep t q ?ss" and sub: "sr.ssfp t q ⊆ sr.ssfp s q ∪ (sfp t (bp q) - sfp s (bp q))"
      using CS by simp_all
    obtain B where b: "sfresh s (sfp s (bp q)) B" "lframe (sfp s (bp q) ∪ B ∪ {}) s t" "sfp t (bp q) ⊆ sfp s (bp q) ∪ B"
      using st by (auto simp: sstep_def)
    have fs: "sfp s (bp q) ⊆ sr.ssfp s q" by (rule sr.sfp_ssfp)
    have "simp_step q s t"
      unfolding simp_step_def
    proof (intro exI conjI)
      show "sfresh s (sr.ssfp s q) B" using b(1) fs by (auto simp: sfresh_def)
      show "lframe (sr.ssfp s q ∪ B) s t" by (rule lframe_mono[OF b(2)]) (use fs in blast)
      show "sr.ssfp t q ⊆ sr.ssfp s q ∪ B" using sub b(3) by blast
    qed
    then have ot: "otyk q s t" by (rule simp_step_otyk)
    have sdt: "sdisj q t" by (rule sskeep_sdisj[OF k])
    have tyo: "∀a∈ptr_span out. heap_typing t a = heap_typing s a ∧ a ∉ sr.ssfp t q"
      using ot ol by (auto simp: otyk_def ssloc_def)
    have rvt: "root_ptr_valid (heap_typing t) out" by (rule root_ptr_valid_cong[OF rvo]) (use tyo in simp)
    have olt: "ssloc q t (ptr_span out)" using ol tyo ec_nsf_keep by (fastforce simp: ssloc_def)
    have al': "length (asm (sb ?ss)) < 2^30" using al by simp
    show ?thesis
      by (rule runs_to_partial_weaken[OF ms_simp_solve'_fail[OF ed r1 sdt I sp to al' rvt olt]])
         (use otyk_trans[OF ot] in blast)
  qed
  have FL: "solver_fail' (bp q) ∙ s ?⦃λr u. r = Result 0 ⟶ (∃S. sr.simp_rep u q S) ∧ otyk q s u⦄"
    by (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF solver_fail'_sfailed[OF r]]])
       (auto simp: sfailed_def intro: simp_step_otyk)
  show ?thesis
    unfolding ms_simp_solve_limited'_def
    supply runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF COPY[unfolded eqp]], runs_to_vcg]
    apply runs_to_vcg
    subgoal using r otyk_refl by blast
    subgoal premises P for t
    proof -
      have m: "map (sint ∘ (word_of_int :: int ⇒ 32 word)) A = A" using map_sint_woi[OF av(2)] by (simp add: comp_def)
      have sk: "sskeep q s t" and st: "sstep s (bp q) {} t" using P by simp_all
      show ?thesis by (rule AFT[OF sk _ st]) (use P m in simp)
    qed
    subgoal by (rule FL)
    done
qed

theorem (in core_global_addresses) sfail_hyp_holds: "sfail_hyp q"
  unfolding sfail_hyp_def
proof (intro allI impI)
  fix s ss H F A av and out :: "MsLbool_C ptr"
  assume r: "sr.simp_rep s q ss" and sd: "sdisj q s" and I: "einv H F (ss⦇sb := (sb ss)⦇asm := A⦈⦈)"
    and av: "irep s av A" and la: "length A < 2^30" and xl: "ssloc q s (int.fp s av ∪ ptr_span out)"
    and rvo: "root_ptr_valid (heap_typing s) out"
  have sub2: "int.fp s (ivp (bp q) IAssumptions) ⊆ sr.ssfp s q"
    using cfp_sfp[of s "bp q" "CI IAssumptions"] sr.sfp_ssfp[of s q] by simp
  have dis: "int.fp s av ∩ int.fp s (ivp (bp q) IAssumptions) = {}" using xl sub2 by (auto simp: ssloc_def)
  have ol: "ssloc q s (ptr_span out)" using xl by (auto simp: ssloc_def)
  have av2: "int.rep s av (map word_of_int A)" "irange A" using av by (simp_all add: irep_def)
  show "ms_simp_solve_limited' q av 1 1 out ∙ s ?⦃λr t. r = Result 0 ⟶ (∃S. sr.simp_rep t q S) ∧ otyk q s t⦄"
    by (rule ms_simp_solve_limited'_fail[OF elim_fn_distinct r sd I one_neq_zero one_neq_zero la av2 dis rvo ol])
qed

end
