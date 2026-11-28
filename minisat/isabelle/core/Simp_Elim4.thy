(* WP5 Simp_Elim4: ms_simp_eliminate_var', continued from Simp_Elim3.

   After the resolvent loop: the clear of the occurrence list of v (2d), the
   release of the two empty watch lists of v, and the field facts the
   not-eliminated branch and the loop invariant need (clean_occ_eff,
   set_dec, remove_eff). *)
theory Simp_Elim4
  imports Simp_Elim3
begin

section ‹Fields kept by the occurrence clean, ‹set_dec› and removals›

lemma clean_occ_eff_keep[simp]:
  "sb (clean_occ_eff ss v) = sb ss" "s_eheap (clean_occ_eff ss v) = s_eheap ss"
  "s_ntouched (clean_occ_eff ss v) = s_ntouched ss" "s_bwd_assigns (clean_occ_eff ss v) = s_bwd_assigns ss"
  "s_elim (clean_occ_eff ss v) = s_elim ss" "s_queue (clean_occ_eff ss v) = s_queue ss"
  "s_subsumption_lim (clean_occ_eff ss v) = s_subsumption_lim ss"
  "slive (clean_occ_eff ss v) = slive ss" "slits (clean_occ_eff ss v) = slits ss"
  by (simp_all add: clean_occ_eff_def slits_def slive_def[abs_def])

lemma set_dec_qh[simp]: "qh (set_dec cs v e H IX) = qh cs" "cfg (set_dec cs v e H IX) = cfg cs"
  "hooks (set_dec cs v e H IX) = hooks cs"
  by (simp_all add: set_dec_def)

lemma foldl_remove_keep[simp]: "qh (foldl remove_eff cs xs) = qh cs" "trail (foldl remove_eff cs xs) = trail cs"
  "cfg (foldl remove_eff cs xs) = cfg cs" "hooks (foldl remove_eff cs xs) = hooks cs"
  "dec (foldl remove_eff cs xs) = dec cs"
  by (induct xs arbitrary: cs) (simp_all add: remove_eff_def detach_eff_def Let_def)

lemma asm_set_dec_remove[simp]: "asm (set_dec cs v e H IX) = asm cs" "asm (foldl remove_eff cs xs) = asm cs"
  by (simp add: set_dec_def, induct xs arbitrary: cs) (simp_all add: remove_eff_def detach_eff_def Let_def)


section ‹Clearing the occurrence list of ‹v››

lemma ev_lclear:
  assumes r: "sr.simp_rep u q ss" and v: "v < length (s_occ ss)"
  shows "ms_cref_vec_clear' (oref u (socc q) v) 1 ∙ u ⦃λ_ t.
     sr.simp_rep t q (ss⦇s_occ := (s_occ ss)[v := ([], snd (s_occ ss ! v))]⦈) ∧ simp_step q u t ∧
     odata t (socc q) = odata u (socc q)⦄"
proof -
  let ?w = "socc q" let ?e = "oref u (socc q) v"
  have ou: "occ_rep u ?w (s_occ ss)" by (rule sr_simp_rep_occ[OF r])
  note CL = ms_cref_vec_clear'_occ[OF ou v, of 1]
  note SEP = occ_ent_sep[OF ou v]
  have sq: "cref.fp u ?e ∩ ptr_span q = {}" by (rule simp_rep_oent_sep[OF r v])
  have efp: "cref.fp u ?e ⊆ occ_fp u ?w" by (rule occ_ent_fp[OF ou v])
  show ?thesis
  proof (rule runs_to_weaken[OF CL], elim conjE)
    fix res t
    assume ot: "occ_rep t ?w ((s_occ ss)[v := ([], snd (s_occ ss ! v))])" and nf: "occ_fp t ?w ⊆ occ_fp u ?w"
      and fr: "lframe (cref.fp u ?e) u t"
    have sd: "ssded q u t" by (rule lframe_ssded[OF fr]) (use sq in blast)
    have K: "sr.simp_rep t q (ss⦇s_occ := (s_occ ss)[v := ([], snd (s_occ ss ! v))]⦈) ∧ simp_step q u t"
      by (rule simp_rep_occ_step[OF r fr efp ot nf sd])
    have hw: "heap_MsOccurrenceVec_C t ?w = heap_MsOccurrenceVec_C u ?w"
      using heap_MsOccurrenceVec_C_lframe[OF fr, of ?w] SEP(1) by (simp add: Int_commute)
    show "sr.simp_rep t q (ss⦇s_occ := (s_occ ss)[v := ([], snd (s_occ ss ! v))]⦈) ∧ simp_step q u t ∧
          odata t ?w = odata u ?w"
      using K hw by simp
  qed
qed

text ‹The view: clearing the list of a variable none of whose listed
  clauses is live keeps the simp invariant (Simp_Steps.occ_clear).›
lemma simp_wf_full_occ_clear:
  assumes w: "simp_wf_full H Gs R X Z ss" and v: "v < length (s_occ ss)"
    and dead: "∀r∈set (fst (s_occ ss ! v)). ¬ slive ss r"
  shows "simp_wf_full H Gs R X Z (ss⦇s_occ := (s_occ ss)[v := ([], snd (s_occ ss ! v))]⦈)"
proof -
  let ?oc = "(s_occ ss)[v := ([], snd (s_occ ss ! v))]"
  have wo: "simp_wf_occ H Gs R X Z ss" and sl: "simp_lens ss" using w by (simp_all add: simp_wf_full_def)
  have eq: "ss⦇s_occ := ?oc⦈ = ss⦇s_occ := ?oc, s_dirty_occ := s_dirty_occ ss⦈" by simp
  have "simp_wf_occ H Gs R X Z (ss⦇s_occ := ?oc, s_dirty_occ := s_dirty_occ ss⦈)"
  proof (rule simp_wf_occ_upd[OF wo])
    assume u: "s_use_simp ss"
    have e: "occ_ext X ss" and o: "occ_inv ss" using simp_wf_occD(3,4)[OF wo u] by simp_all
    have l: "length (s_occ ss) = nv (sb ss)" by (rule occ_ext_lenD[OF e o])
    have ok: "occ_ok (nv (sb ss)) (s_occ ss) (slive ss) (clits (sb ss)) (arefs (ar (sb ss))) (s_dirty_occ ss)"
      using o by (simp add: occ_inv_def)
    have dd: "snd (s_occ ss ! v) ⟶ int v ∈ set (s_dirty_occ ss)"
      using occ_okD(9)[OF ok] v l by simp
    have "occ_ok (nv (sb ss)) ?oc (slive ss) (clits (sb ss)) (arefs (ar (sb ss))) (s_dirty_occ ss)"
      by (rule occ_clear[OF ok _ dead dd]) (use v l in simp)
    then have o': "occ_inv (ss⦇s_occ := ?oc, s_dirty_occ := s_dirty_occ ss⦈)"
      by (simp add: occ_inv_def slive_def[abs_def])
    have "occ_refs_ok X (set (lrn (sb ss))) ?oc"
      by (rule occ_refs_ok_sub[of X "set (lrn (sb ss))" "s_occ ss"])
         (use e v in ‹auto simp: occ_ext_def nth_list_update›)
    then have e': "occ_ext X (ss⦇s_occ := ?oc, s_dirty_occ := s_dirty_occ ss⦈)"
      using e by (simp add: occ_ext_def)
    show "occ_inv (ss⦇s_occ := ?oc, s_dirty_occ := s_dirty_occ ss⦈) ∧
          occ_ext X (ss⦇s_occ := ?oc, s_dirty_occ := s_dirty_occ ss⦈)" using o' e' by blast
  qed
  moreover have "simp_lens (ss⦇s_occ := ?oc⦈)" using sl by (simp add: simp_lens_def)
  ultimately show ?thesis using eq by (simp add: simp_wf_full_def)
qed


section ‹Releasing the empty watch lists of ‹v››

lemma ev_wclear_solver:
  assumes rep: "solver_rep s p cs" and i: "i < length (cst.wl cs)"
  shows "ms_watcher_vec_clear' (ent s (swl p) i) 1 ∙ s ⦃λr t.
     solver_rep t p (cs⦇cst.wl := (cst.wl cs)[i := ([], snd (cst.wl cs ! i))]⦈) ∧ sstep s p {} t ∧
     heap_MsWatchListVec_C t (swl p) = heap_MsWatchListVec_C s (swl p)⦄"
proof -
  let ?w = "swl p" let ?e = "ent s (swl p) i" let ?c = "wdata s (swl p) +⇩p int i"
  let ?a = "ptr_val (wdata s (swl p))"
  have r: "wl_rep s ?w (cst.wl cs)" by (rule solver_rep_wl[OF rep])
  note we = wl_rep_entry[OF r i]
  note H = solver_rep_entry_hyps[OF rep i]
  have efp: "watcher.fp s ?e ⊆ sfp s p"
    using wl_ent_fp[OF r i] cfp_sfp[of s p CWl] by simp
  show ?thesis
  proof (rule runs_to_weaken[OF ms_watcher_vec_clear'_spec_went[OF we[THEN conjunct1] H(2)]], elim conjE)
    fix r t
    assume wt: "went p ?c ?a s t" and nr: "watcher.rep t ?e []" and nb: "watcher.blk t ?e = {}"
      and fr: "lframe (watcher.fp s ?e) s t" and ut: "∀x∈watcher.blk s ?e. ¬ fst (heap_typing t x)"
    have S: "solver_rep t p (cs⦇cst.wl := (cst.wl cs)[i := ([], snd (cst.wl cs ! i))]⦈) ∧ sfp t p ⊆ sfp s p ∪ {}"
      by (rule solver_rep_upd_wl_entry[OF rep i fr, where B="{}" and X="{}"])
         (use nr nb wt H(3) went_dirty[OF wt] in ‹auto simp: went_def sfresh_def intro: sd_eq_sded›)
    have st: "sstep s p {} t"
      unfolding sstep_def
      by (rule exI[of _ "{}"]) (use S efp in ‹auto simp: sfresh_def intro: lframe_mono[OF fr]›)
    have ht: "heap_MsWatchListVec_C t ?w = heap_MsWatchListVec_C s ?w"
      using heap_MsWatchListVec_C_lframe[OF fr] wl_ent_disjs(1)[OF r i] by simp
    show "solver_rep t p (cs⦇cst.wl := (cst.wl cs)[i := ([], snd (cst.wl cs ! i))]⦈) ∧ sstep s p {} t ∧
          heap_MsWatchListVec_C t ?w = heap_MsWatchListVec_C s ?w"
      using S st ht by blast
  qed
qed

lemma ev_wclear:
  fixes inz :: lifted_globals
  assumes r: "sr.simp_rep u q ss" and k: "okeep q inz u" and i: "i < length (cst.wl (sb ss))"
    and e: "fst (cst.wl (sb ss) ! i) = []"
  shows "ms_watcher_vec_clear' (ent u (swl (bp q)) i) 1 ∙ u ⦃λ_ t.
     sr.simp_rep t q ss ∧ simp_step q u t ∧ okeep q inz t ∧
     heap_MsWatchListVec_C t (swl (bp q)) = heap_MsWatchListVec_C u (swl (bp q))⦄"
proof -
  have sd: "sdisj q u" using k by (simp add: okeep_def)
  note rb = sr.simp_rep_base[OF r]
  show ?thesis
  proof (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_watcher_vec_clear'_sk[OF sskeep_refl[OF sd]]
                                                          ev_wclear_solver[OF rb i]]], elim conjE)
    fix res t
    assume kt: "sskeep q u t"
      and bt: "solver_rep t (bp q) ((sb ss)⦇cst.wl := (cst.wl (sb ss))[i := ([], snd (cst.wl (sb ss) ! i))]⦈)"
      and st: "sstep u (bp q) {} t" and hw: "heap_MsWatchListVec_C t (swl (bp q)) = heap_MsWatchListVec_C u (swl (bp q))"
    have eq: "(sb ss)⦇cst.wl := (cst.wl (sb ss))[i := ([], snd (cst.wl (sb ss) ! i))]⦈ = sb ss"
    proof -
      have "(cst.wl (sb ss))[i := ([], snd (cst.wl (sb ss) ! i))] = cst.wl (sb ss)"
        using e by (metis list_update_id prod.collapse)
      then show ?thesis by simp
    qed
    have K: "sr.simp_rep t q (ss⦇sb := sb ss⦈) ∧ simp_step q u t"
      by (rule simp_rep_sstep[OF r st _ sskeep_ssded[OF kt]]) (use bt eq in simp_all)
    have od: "odata t (socc q) = odata u (socc q)" by (rule sstep_odata[OF r st])
    show "sr.simp_rep t q ss ∧ simp_step q u t ∧ okeep q inz t ∧
          heap_MsWatchListVec_C t (swl (bp q)) = heap_MsWatchListVec_C u (swl (bp q))"
      using K od k sskeep_sdisj[OF kt] hw by (simp add: okeep_def)
  qed
qed

lemma ev_scast_unat:
  assumes "0 ≤ x" "x < 2^31"
  shows "unat (SCAST(32 signed → 64) (word_of_int x :: 32 signed word)) = nat x"
proof -
  have si: "sint (word_of_int x :: 32 signed word) = x" by (rule sint_of_int_eq) (use assms in simp_all)
  have "SCAST(32 signed → 64) (word_of_int x :: 32 signed word) = (word_of_int x :: 64 word)"
    by (metis si scast_eq)
  then show ?thesis using wi64_unat[of x] assms by simp
qed

text ‹The release loop over the watch lists ‹2v›, ‹2v+1› (C lines 723-725):
  an empty list is released; the abstract state is unchanged.›
lemma ev_wloop:
  fixes inz :: lifted_globals
  assumes r: "sr.simp_rep u q ss" and k: "okeep q inz u"
    and lw: "length (cst.wl (sb ss)) = 2 * nv (sb ss)" and v: "0 ≤ var" "nat var < nv (sb ss)" "var < 2^31"
  shows "whileLoop (λi s. i < 2 * SCAST(32 signed → 64) (word_of_int var) + 2)
      (ev_wbody (wdata u (swl (bp q)))) (2 * SCAST(32 signed → 64) (word_of_int var)) ∙ u
     ⦃λres t. (∃i. res = Result i) ∧ sr.simp_rep t q ss ∧ simp_step q u t ∧ okeep q inz t⦄"
proof -
  let ?W = "SCAST(32 signed → 64) (word_of_int var :: 32 signed word)"
  have uW: "unat ?W = nat var" by (rule ev_scast_unat[OF v(1) v(3)])
  have u2: "unat (2 * ?W) = 2 * nat var" using uW v(3) by (simp add: unat_mult_lem[THEN iffD1] unat_word_ariths)
  have u22: "unat (2 * ?W + 2) = 2 * nat var + 2" using u2 v(3) by (simp add: unat_add_lem[THEN iffD1] unat_word_ariths)
  let ?I = "λr t. ∃i. r = Result i ∧ 2 * nat var ≤ unat i ∧ unat i ≤ 2 * nat var + 2 ∧
      sr.simp_rep t q ss ∧ simp_step q u t ∧ okeep q inz t ∧
      heap_MsWatchListVec_C t (swl (bp q)) = heap_MsWatchListVec_C u (swl (bp q))"
  show ?thesis
    apply (rule runs_to_whileLoop[where R = "measure (λ(i, _). 2 * nat var + 2 - unat i)" and I = ?I])
    subgoal by simp
    subgoal using r k u2 by (auto intro: simp_step_refl)
    subgoal by auto
    subgoal by auto
    subgoal premises PS for i t
    proof -
      obtain ru: "sr.simp_rep t q ss" and st: "simp_step q u t" and kt: "okeep q inz t"
          and hw: "heap_MsWatchListVec_C t (swl (bp q)) = heap_MsWatchListVec_C u (swl (bp q))"
          and lo: "2 * nat var ≤ unat i" and hi: "unat i ≤ 2 * nat var + 2"
        using PS(2) by auto
      have lt: "unat i < 2 * nat var + 2" using PS(1) u22 by (simp add: word_less_nat_alt)
      have il: "unat i < length (cst.wl (sb ss))" using lt lw v by simp
      have i1: "unat (i + 1) = Suc (unat i)" using lt v(3) by (simp add: unat_add_lem[THEN iffD1] unat_word_ariths)
      note rb = sr.simp_rep_base[OF ru]
      have hw': "wdata t (swl (bp q)) = wdata u (swl (bp q))" using hw by simp
      have ui: "uint i = int (unat i)" by (rule uint_nat)
      have ent: "PTR(MsWatcherVec_C) &(wdata u (swl (bp q)) +⇩p uint i→[''entries_C'']) = ent t (swl (bp q)) (unat i)"
        by (simp only: hw' ui)
      note WR = wl_read[OF rb il, unfolded hw' ui[symmetric]]
      have cv: "IS_VALID(MsWatchList_C) t (wdata u (swl (bp q)) +⇩p uint i)" by (rule WR(1))
      have e0: "MsWatcherVec_C.size_C (entries_C (heap_MsWatchList_C t (wdata u (swl (bp q)) +⇩p uint i))) = 0 ⟹
                fst (cst.wl (sb ss) ! unat i) = []"
        using WR(2,3) by (simp only: hw') simp
      have STEP: "sr.simp_rep t' q ss ∧ simp_step q u t' ∧ okeep q inz t' ∧
          heap_MsWatchListVec_C t' (swl (bp q)) = heap_MsWatchListVec_C u (swl (bp q))"
        if "sr.simp_rep t' q ss" "simp_step q t t'" "okeep q inz t'"
           "heap_MsWatchListVec_C t' (swl (bp q)) = heap_MsWatchListVec_C t (swl (bp q))" for t'
        using that st hw simp_step_trans by metis
      show ?thesis
        unfolding ev_wbody_def ent
        apply runs_to_vcg
        subgoal using cv ent by simp
        subgoal premises Z
          apply (rule runs_to_weaken[OF ev_wclear[OF ru kt il e0]])
          apply (all ‹(use Z in simp; fail)?›)
          using STEP i1 lo hi lt by auto
        using ru st kt hw i1 lo hi lt by auto
    qed
    done
qed


section ‹The view after the occurrence clear›

lemma foldl_remove_clits[simp]: "clits (foldl remove_eff cs xs) = clits cs"
  by (induct xs arbitrary: cs) simp_all

lemma set_dec_clits[simp]: "clits (set_dec cs v e H IX) = clits cs"
  by (simp add: fun_eq_iff clits_def)

text ‹Backward-subsumption freedom of one clause.›
definition bfC :: "int ⇒ nat ⇒ lit list ⇒ lit list ⇒ bool" where
  "bfC L B T C ⟷ ((L = -1 ∨ int (length C) < L) ⟶ (∀l∈set C. lit_neg l ∉ set (take B T)))"

text ‹Live-clause view of Simp_Eliminate's ‹ebfree› (‹slcl›), stated here so
  that this theory does not depend on Simp_Eliminate.›
definition elfree :: "int ⇒ nat ⇒ sst ⇒ bool" where
  "elfree L B S ⟷ (∀C∈set (map (clits (sb S)) (filter (slive S) (cls (sb S)))). bfC L B (trail (sb S)) C)"

lemma bfC_cong: "mset C' = mset C ⟹ bfC L B T C ⟹ bfC L B T C'"
  unfolding bfC_def by (metis mset_eq_setD size_mset)

lemma bfC_take: "take B T' = take B T ⟹ bfC L B T C ⟹ bfC L B T' C"
  by (simp add: bfC_def)

lemma neg_not_in_trail:
  assumes w1: "W1 cs" and lt: "l ∈ set (trail cs)"
  shows "lit_neg l ∉ set (trail cs)"
proof
  assume n: "lit_neg l ∈ set (trail cs)"
  have d: "distinct (map lit_var (trail cs))" using w1 by (simp add: W1_def trail_consistent_def)
  have "lit_var (lit_neg l) = lit_var l" by (rule lit_var_neg)
  then have "lit_neg l = l" using inj_on_eq_iff[OF iffD1[OF distinct_map d, THEN conjunct2]] n lt by blast
  then show False by (simp add: lit_neg_def split: if_splits)
qed

lemma bfC_scur:
  assumes e: "elfree L B S" and w1: "W1 (sb S)" and C: "C ∈ set (scur S)"
  shows "bfC L B (trail (sb S)) C"
proof (cases "C ∈ set (map (clits (sb S)) (filter (slive S) (cls (sb S))))")
  case True then show ?thesis using e unfolding elfree_def by blast
next
  case False
  then obtain l where l: "l ∈ set (take (rootlen (sb S)) (trail (sb S)))" "C = [l]"
    using C by (auto simp: scur_def units_def α_def)
  have lt: "l ∈ set (trail (sb S))" using l(1) by (meson in_set_takeD)
  have "lit_neg l ∉ set (trail (sb S))" by (rule neg_not_in_trail[OF w1 lt])
  then show ?thesis using l(2) by (auto simp: bfC_def dest: in_set_takeD)
qed

text ‹The view after the resolvent loop and the clear of the list of ‹v›
  (eliminated branch, before backward subsumption).  ‹ss›: the state at the
  call; ‹ssa›: after the clean of the list of ‹v› and the counting loop;
  ‹ssc›: before the removals; ‹ss2›: after them; ‹ss3›: after the
  resolvent loop; ‹ss4›: after the clear.›
theorem ev_view:
  assumes wx: "simp_wf_full H F R X Z ssx" and xx: "ssx = ss ∨ ssx = clean_occ_eff ss v"
    and ssa: "ssa = ssx⦇s_merges := m⦈" and us: "s_use_simp ss" and okk: "ok (sb ss)" and qn: "qnt ss"
    and v: "v < nv (sb ss)" "v ∉ selim ss" "v ∉ sfroz ss" "ass (sb ss) ! v = 2"
    and nd: "¬ snd (s_occ ssa ! v)"
    and bw: "nat (s_bwd_assigns ss) ≤ length (trail (sb ss))" and tl0: "tlim (sb ss) = []"
    and qh: "¬ asynch_interrupt (cfg (sb ss)) ⟶ qh (sb ss) = length (trail (sb ss))"
    and bf: "elfree (s_subsumption_lim ss) (nat (s_bwd_assigns ss)) ss"
    and ssc: "ssc = ssa⦇s_elim := (s_elim ssa)[v := 1], sb := set_dec (sb ssa) v False Hh IXh, s_elim_vars := ev,
                 s_ecl := s_ecl ssa @ concat (map (λx. rec_clause v (c_lits (cl (sb ssa) x))) S0) @
                          rec_unit (2 * int v + (if length N < length P then 0 else 1))⦈"
    and rm: "rmls L ssc ss2" and w2: "swf H (R ∪ set L) X Z (sb ss2)" and sl2: "simp_lens ss2"
    and L_def: "L = fst (s_occ ssa ! v)"
    and P_def: "P = filter (λr. 2 * int v ∈ set (clits (sb ssa) r)) L"
    and N_def: "N = filter (λr. 2 * int v ∉ set (clits (sb ssa) r)) L"
    and S0: "S0 = (if length N < length P then N else P)"
    and A: "rok H (R ∪ set L) X Z (scur ss2) v ss2 (set P × set N) ss3" and ok3: "ok (sb ss3)"
    and ss4: "ss4 = ss3⦇s_occ := (s_occ ss3)[v := ([], snd (s_occ ss3 ! v))]⦈"
  shows "simp_wf_full2 H F (R ∪ set L) X Z ss4" "ok (sb ss4)" "s_use_simp ss4"
    "hooks (sb ss4) = hooks (sb ss)" "cfg (sb ss4) = cfg (sb ss)" "s_use_asymm ss4 = s_use_asymm ss"
    "s_use_rcheck ss4 = s_use_rcheck ss" "s_use_elim ss4 = s_use_elim ss" "lrn (sb ss4) = lrn (sb ss)"
    "tlim (sb ss4) = tlim (sb ss)" "dec (sb ss4) = (dec (sb ss))[v := 0]" "selim ss4 = insert v (selim ss)"
    "nv (sb ss4) = nv (sb ss)" "s_frozen ss4 = s_frozen ss" "s_bwd_assigns ss4 = s_bwd_assigns ss"
    "prefix (trail (sb ss)) (trail (sb ss4))"
    "¬ asynch_interrupt (cfg (sb ss4)) ⟶ qh (sb ss4) = length (trail (sb ss4))"
    "s_subsumption_lim ss4 = s_subsumption_lim ss"
    "elfree (s_subsumption_lim ss) (nat (s_bwd_assigns ss)) ss4" "asm (sb ss4) = asm (sb ss)"
proof -
  have fa: "sb ssa = sb ss" "s_elim ssa = s_elim ss" "s_frozen ssa = s_frozen ss" "s_queue ssa = s_queue ss"
    "s_tmpunit ssa = s_tmpunit ss" "s_use_simp ssa = s_use_simp ss" "s_use_elim ssa = s_use_elim ss"
    "s_use_asymm ssa = s_use_asymm ss" "s_use_rcheck ssa = s_use_rcheck ss" "s_bwd_assigns ssa = s_bwd_assigns ss"
    "s_subsumption_lim ssa = s_subsumption_lim ss" "slive ssa = slive ss" "scur ssa = scur ss" "selim ssa = selim ss"
    "sfroz ssa = sfroz ss"
    using xx by (auto simp: ssa clean_occ_eff_def slive_def[abs_def] scur_def selim_def sfroz_def)
  have wa: "simp_wf_full H F R X Z ssa" using wx by (simp add: ssa)
  have okA: "ok (sb ssa)" using okk fa by simp
  have usA: "s_use_simp ssa" using us fa by simp
  have vA: "v < nv (sb ssa)" "v ∉ selim ssa" "v ∉ sfroz ssa" "ass (sb ssa) ! v = 2" using v fa by simp_all
  note M = ev_mid[OF wa usA okA vA nd ssc rm w2 sl2 L_def P_def N_def S0]
  obtain N2 OC D2 HS IX where e2: "ss2 = ssc⦇sb := foldl remove_eff (sb ssc) L, s_nocc := N2, s_occ := OC,
      s_dirty_occ := D2, s_eheap := HS, s_eix := IX⦈"
    using rmls_shape[OF rm] by blast
  have f2: "hooks (sb ss2) = hooks (sb ss)" "cfg (sb ss2) = cfg (sb ss)" "trail (sb ss2) = trail (sb ss)"
    "qh (sb ss2) = qh (sb ss)" "dec (sb ss2) = (dec (sb ss))[v := 0]" "lrn (sb ss2) = lrn (sb ss)"
    "tlim (sb ss2) = tlim (sb ss)" "nv (sb ss2) = nv (sb ss)" "clits (sb ss2) = clits (sb ssa)"
    "s_queue ss2 = s_queue ss" "s_tmpunit ss2 = s_tmpunit ss" "s_use_simp ss2 = s_use_simp ss"
    "s_use_elim ss2 = s_use_elim ss" "s_use_asymm ss2 = s_use_asymm ss" "s_use_rcheck ss2 = s_use_rcheck ss"
    "s_bwd_assigns ss2 = s_bwd_assigns ss" "s_subsumption_lim ss2 = s_subsumption_lim ss"
    "s_frozen ss2 = s_frozen ss" "W1 (sb ss)" "asm (sb ss2) = asm (sb ss)"
    using fa swfD(2)[OF simp_wf_fullD(3)[OF wa]] by (simp_all add: e2 ssc)
  obtain Cs where w3: "simp_wf_full H (scur ss2 @ Cs) (R ∪ set L) X Z ss3"
      and cov: "rcov v (clits (sb ss2)) (set P × set N) Cs" and ch: "rch ss2 ss3"
    using A unfolding rok_def by blast
  have c3: "tlim (sb ss3) = []" "s_use_rcheck ss3 = s_use_rcheck ss2" "s_ecl ss3 = s_ecl ss2"
    "s_elim ss3 = s_elim ss2" "s_frozen ss3 = s_frozen ss2" "nv (sb ss3) = nv (sb ss2)" "lrn (sb ss3) = lrn (sb ss2)"
    "prefix (trail (sb ss2)) (trail (sb ss3))" "qnt ss2 ⟶ qnt ss3" "hooks (sb ss3) = hooks (sb ss2)"
    "cfg (sb ss3) = cfg (sb ss2)" "dec (sb ss3) = dec (sb ss2)" "s_use_elim ss3 = s_use_elim ss2"
    "s_use_asymm ss3 = s_use_asymm ss2" "s_use_simp ss3 = s_use_simp ss2" "s_bwd_assigns ss3 = s_bwd_assigns ss2"
    "ok (sb ss3) ⟶ qh (sb ss2) = length (trail (sb ss2)) ⟶ qh (sb ss3) = length (trail (sb ss3))"
    "length (s_occ ss3) = length (s_occ ss2)"
    "∀r∈arefs (ar (sb ss2)). r ∈ arefs (ar (sb ss3)) ∧ mset (clits (sb ss3) r) = mset (clits (sb ss2) r)"
    "rbf ss2 ss3" "asm (sb ss3) = asm (sb ss2)"
    using ch unfolding rch_def by blast+
  have tl2: "tlim (sb ss2) = []" using f2(7) tl0 by simp
  have el3: "selim ss3 = insert v (selim ss)" using M(3) c3(4,6) fa by (simp add: selim_def)
  have us3: "s_use_simp ss3" using c3(15) f2 us by simp
  text ‹No live clause of ‹ss3› mentions ‹v›.›
  have li3: "linv (scur ss2 @ Cs) (sv ss3)"
    using simp_wfD(2)[OF simp_wf_occD(1)[OF simp_wf_fullD(1)[OF w3]]] ok3 by (simp add: simp_inv_def)
  have nf: "v ∉ fvars (scur ss3)" using linvD(6)[OF li3] el3 by (simp add: sv_def)
  have oi3: "occ_inv ss3" by (rule simp_wf_occD(4)[OF simp_wf_fullD(1)[OF w3] us3])
  note O3 = occ_okD[OF oi3[unfolded occ_inv_def]]
  have vn3: "v < nv (sb ss3)" using v c3(6) f2 by simp
  have dead: "∀r∈set (fst (s_occ ss3 ! v)). ¬ slive ss3 r"
  proof (intro ballI notI)
    fix r assume r: "r ∈ set (fst (s_occ ss3 ! v))" and lr: "slive ss3 r"
    have "v ∈ lit_var ` set (clits (sb ss3) r)" by (rule O3(6)[OF vn3 r lr])
    moreover have "clits (sb ss3) r ∈ set (scur ss3)" using lr by (auto simp: scur_def slive_def)
    ultimately show False using nf by (auto simp: fvars_def)
  qed
  have ln3: "v < length (s_occ ss3)" using O3(1) vn3 by simp
  have w4: "simp_wf_full H (scur ss2 @ Cs) (R ∪ set L) X Z ss4"
    unfolding ss4 by (rule simp_wf_full_occ_clear[OF w3 ln3 dead])
  have s4: "sb ss4 = sb ss3" "slive ss4 = slive ss3" "s_ecl ss4 = s_ecl ss3" "selim ss4 = selim ss3"
    "s_queue ss4 = s_queue ss3" "s_tmpunit ss4 = s_tmpunit ss3"
    by (simp_all add: ss4 slive_def[abs_def] selim_def)
  have cov': "rcov v (clits (sb ssa)) (set P × set N) Cs" using cov f2(9) by simp
  have G1: "∀C∈set Cs. ∃a∈set P. ∃b∈set N. ∃r. merge v (clits (sb ssa) a) (clits (sb ssa) b) = Some r ∧ set C = set r"
    using cov' unfolding rcov_def by fastforce
  have G3: "∀a∈set P. ∀b∈set N. ∀r. merge v (clits (sb ssa) a) (clits (sb ssa) b) = Some r ⟶ (∃C∈set Cs. set C = set r)"
  proof (intro ballI allI impI)
    fix a b r assume "a ∈ set P" "b ∈ set N" "merge v (clits (sb ssa) a) (clits (sb ssa) b) = Some r"
    then show "∃C∈set Cs. set C = set r" using cov' unfolding rcov_def by blast
  qed
  have ecl: "s_ecl ss4 = s_ecl ssa @ concat (map (λx. rec_clause v (c_lits (cl (sb ssa) x))) S0) @
                          rec_unit (2 * int v + (if length N < length P then 0 else 1))"
    using s4 c3(3) M(5) by (simp add: ssc)
  have nv4: "nv (sb ss4) = nv (sb ssa)" using s4 c3(6) f2 fa by simp
  have ok4: "ok (sb ss4)" using s4 ok3 by simp
  have wF: "simp_wf_full H F (R ∪ set L) X Z ss4"
    by (rule ev_fin[OF wa usA okA vA nd L_def P_def N_def S0 M(2) ecl _ nv4 w4 ok4 G1 G3])
       (use s4 el3 fa in simp)
  have qn4: "qnt ss4" using c3(9) qn f2 s4 by (simp add: qnt_def)
  show "simp_wf_full2 H F (R ∪ set L) X Z ss4" by (rule simp_wf_full2I[OF wF qn4])
  show "ok (sb ss4)" by (rule ok4)
  show "s_use_simp ss4" using us3 by (simp add: ss4)
  show "hooks (sb ss4) = hooks (sb ss)" "cfg (sb ss4) = cfg (sb ss)" "s_use_asymm ss4 = s_use_asymm ss"
    "s_use_rcheck ss4 = s_use_rcheck ss" "s_use_elim ss4 = s_use_elim ss" "lrn (sb ss4) = lrn (sb ss)"
    "dec (sb ss4) = (dec (sb ss))[v := 0]" "nv (sb ss4) = nv (sb ss)" "s_frozen ss4 = s_frozen ss"
    "s_bwd_assigns ss4 = s_bwd_assigns ss"
    using s4 c3 f2 by (simp_all add: ss4)
  show "tlim (sb ss4) = tlim (sb ss)" using s4 c3(1) f2(7) tl2 by simp
  show "selim ss4 = insert v (selim ss)" using s4 el3 by simp
  show "prefix (trail (sb ss)) (trail (sb ss4))" using s4 c3(8) f2(3) by simp
  show "¬ asynch_interrupt (cfg (sb ss4)) ⟶ qh (sb ss4) = length (trail (sb ss4))"
    using s4 c3(11,17) f2(2,3,4) qh ok3 by simp
  have sl4: "s_subsumption_lim ss4 = s_subsumption_lim ss" using c3(20) f2(17) by (simp add: ss4 rbf_def)
  show "s_subsumption_lim ss4 = s_subsumption_lim ss" by (rule sl4)
  show "asm (sb ss4) = asm (sb ss)" using s4 c3(21) f2(20) by simp
  text ‹Backward-subsumption freedom.›
  let ?L = "s_subsumption_lim ss" and ?B = "nat (s_bwd_assigns ss)"
  have tk: "take ?B (trail (sb ss3)) = take ?B (trail (sb ss))"
    using c3(8) f2(3) bw by (metis prefix_def take_append diff_is_0_eq take0 append_Nil2)
  show "elfree ?L ?B ss4"
    unfolding elfree_def
  proof
    fix C assume "C ∈ set (map (clits (sb ss4)) (filter (slive ss4) (cls (sb ss4))))"
    then obtain r where lr: "slive ss3 r" and C: "C = clits (sb ss3) r" using s4 by auto
    have "slive ss2 r ∨ (∀l∈set (clits (sb ss3) r). lit_neg l ∉ set (trail (sb ss2)))"
      using c3(20) lr by (simp add: rbf_def)
    then show "bfC ?L ?B (trail (sb ss4)) C"
    proof
      assume l2: "slive ss2 r"
      have r2: "r ∈ arefs (ar (sb ss2))" using l2 by (simp add: slive_def alive_def)
      have ms: "mset (clits (sb ss3) r) = mset (clits (sb ss2) r)" using c3(19) r2 by blast
      have "clits (sb ss2) r ∈ set (scur ss2)" using l2 by (auto simp: scur_def slive_def)
      then have "clits (sb ss2) r ∈ set (scur ss)" using M(2) fa by auto
      then have "bfC ?L ?B (trail (sb ss)) (clits (sb ss2) r)" by (rule bfC_scur[OF bf f2(19)])
      then have "bfC ?L ?B (trail (sb ss)) C" using C ms by (metis bfC_cong)
      then show ?thesis using tk s4 by (metis bfC_take)
    next
      assume n: "∀l∈set (clits (sb ss3) r). lit_neg l ∉ set (trail (sb ss2))"
      show ?thesis using n C s4 tk f2(3) by (auto simp: bfC_def dest: in_set_takeD)
    qed
  qed
qed

theorem ev_view_unsat:
  assumes wx: "simp_wf_full H F R X Z ssx" and xx: "ssx = ss ∨ ssx = clean_occ_eff ss v"
    and ssa: "ssa = ssx⦇s_merges := m⦈" and us: "s_use_simp ss" and okk: "ok (sb ss)" and qn: "qnt ss"
    and v: "v < nv (sb ss)" "v ∉ selim ss" "v ∉ sfroz ss" "ass (sb ss) ! v = 2"
    and nd: "¬ snd (s_occ ssa ! v)"
    and bw: "nat (s_bwd_assigns ss) ≤ length (trail (sb ss))" and tl0: "tlim (sb ss) = []"
    and qh: "¬ asynch_interrupt (cfg (sb ss)) ⟶ qh (sb ss) = length (trail (sb ss))"
    and bf: "elfree (s_subsumption_lim ss) (nat (s_bwd_assigns ss)) ss"
    and ssc: "ssc = ssa⦇s_elim := (s_elim ssa)[v := 1], sb := set_dec (sb ssa) v False Hh IXh, s_elim_vars := ev,
                 s_ecl := s_ecl ssa @ concat (map (λx. rec_clause v (c_lits (cl (sb ssa) x))) S0) @
                          rec_unit (2 * int v + (if length N < length P then 0 else 1))⦈"
    and rm: "rmls L ssc ss2" and w2: "swf H (R ∪ set L) X Z (sb ss2)" and sl2: "simp_lens ss2"
    and L_def: "L = fst (s_occ ssa ! v)"
    and P_def: "P = filter (λr. 2 * int v ∈ set (clits (sb ssa) r)) L"
    and N_def: "N = filter (λr. 2 * int v ∉ set (clits (sb ssa) r)) L"
    and S0: "S0 = (if length N < length P then N else P)"
    and D: "D ⊆ set P × set N" and A: "rok H (R ∪ set L) X Z (scur ss2) v ss2 D ss3" and ok3: "¬ ok (sb ss3)"
  shows "simp_wf_full2 H F (R ∪ set L) X Z ss3" "¬ satisfiable F" "s_use_simp ss3"
    "hooks (sb ss3) = hooks (sb ss)" "cfg (sb ss3) = cfg (sb ss)" "s_use_asymm ss3 = s_use_asymm ss"
    "s_use_rcheck ss3 = s_use_rcheck ss" "s_use_elim ss3 = s_use_elim ss" "lrn (sb ss3) = lrn (sb ss)"
    "tlim (sb ss3) = tlim (sb ss)" "selim ss3 = insert v (selim ss)"
    "nv (sb ss3) = nv (sb ss)" "s_frozen ss3 = s_frozen ss" "asm (sb ss3) = asm (sb ss)"
proof -
  have fa: "sb ssa = sb ss" "s_elim ssa = s_elim ss" "s_frozen ssa = s_frozen ss" "s_queue ssa = s_queue ss"
    "s_tmpunit ssa = s_tmpunit ss" "s_use_simp ssa = s_use_simp ss" "s_use_elim ssa = s_use_elim ss"
    "s_use_asymm ssa = s_use_asymm ss" "s_use_rcheck ssa = s_use_rcheck ss"
    "slive ssa = slive ss" "scur ssa = scur ss" "selim ssa = selim ss" "sfroz ssa = sfroz ss"
    using xx by (auto simp: ssa clean_occ_eff_def slive_def[abs_def] scur_def selim_def sfroz_def)
  have wa: "simp_wf_full H F R X Z ssa" using wx by (simp add: ssa)
  have okA: "ok (sb ssa)" using okk fa by simp
  have usA: "s_use_simp ssa" using us fa by simp
  have vA: "v < nv (sb ssa)" "v ∉ selim ssa" "v ∉ sfroz ssa" "ass (sb ssa) ! v = 2" using v fa by simp_all
  note M = ev_mid[OF wa usA okA vA nd ssc rm w2 sl2 L_def P_def N_def S0]
  obtain N2 OC D2 HS IX where e2: "ss2 = ssc⦇sb := foldl remove_eff (sb ssc) L, s_nocc := N2, s_occ := OC,
      s_dirty_occ := D2, s_eheap := HS, s_eix := IX⦈"
    using rmls_shape[OF rm] by blast
  have f2: "hooks (sb ss2) = hooks (sb ss)" "cfg (sb ss2) = cfg (sb ss)"
    "lrn (sb ss2) = lrn (sb ss)" "tlim (sb ss2) = tlim (sb ss)" "nv (sb ss2) = nv (sb ss)"
    "clits (sb ss2) = clits (sb ssa)"
    "s_queue ss2 = s_queue ss" "s_tmpunit ss2 = s_tmpunit ss" "s_use_simp ss2 = s_use_simp ss"
    "s_use_elim ss2 = s_use_elim ss" "s_use_asymm ss2 = s_use_asymm ss" "s_use_rcheck ss2 = s_use_rcheck ss"
    "s_frozen ss2 = s_frozen ss" "asm (sb ss2) = asm (sb ss)"
    using fa by (simp_all add: e2 ssc)
  obtain Cs where w3: "simp_wf_full H (scur ss2 @ Cs) (R ∪ set L) X Z ss3"
      and cov: "rcov v (clits (sb ss2)) D Cs" and ch: "rch ss2 ss3"
    using A unfolding rok_def by blast
  have c3: "tlim (sb ss3) = []" "s_use_rcheck ss3 = s_use_rcheck ss2"
    "s_elim ss3 = s_elim ss2" "s_frozen ss3 = s_frozen ss2" "nv (sb ss3) = nv (sb ss2)" "lrn (sb ss3) = lrn (sb ss2)"
    "qnt ss2 ⟶ qnt ss3" "hooks (sb ss3) = hooks (sb ss2)"
    "cfg (sb ss3) = cfg (sb ss2)" "s_use_elim ss3 = s_use_elim ss2"
    "s_use_asymm ss3 = s_use_asymm ss2" "s_use_simp ss3 = s_use_simp ss2" "asm (sb ss3) = asm (sb ss2)"
    using ch unfolding rch_def by blast+
  have cov': "rcov v (clits (sb ssa)) D Cs" using cov f2(6) by simp
  have G1: "∀C∈set Cs. ∃a∈set P. ∃b∈set N. ∃r. merge v (clits (sb ssa) a) (clits (sb ssa) b) = Some r ∧ set C = set r"
    using cov' D unfolding rcov_def by fastforce
  have G0: "set (scur ss2) ⊆ set (scur ssa)" using M(2) by auto
  have ent: "∀C∈set (scur ss2 @ Cs). F ⊨c C" by (rule ev_gs_ent[OF wa usA okA vA(1,4) nd L_def P_def N_def G0 G1])
  have ns: "¬ satisfiable (scur ss2 @ Cs)"
    using simp_wfD(2)[OF simp_wf_occD(1)[OF simp_wf_fullD(1)[OF w3]]] ok3 by (simp add: simp_inv_def)
  have nF: "¬ satisfiable F" by (rule unsat_entailed[OF ns ent])
  have wF: "simp_wf_full H F (R ∪ set L) X Z ss3" by (rule simp_wf_full_reform[OF w3]) (use ok3 nF in simp_all)
  have qn3: "qnt ss3" using c3(7) qn f2 by (simp add: qnt_def)
  show "simp_wf_full2 H F (R ∪ set L) X Z ss3" by (rule simp_wf_full2I[OF wF qn3])
  show "¬ satisfiable F" by (rule nF)
  show "s_use_simp ss3" using c3 f2 us by simp
  show "hooks (sb ss3) = hooks (sb ss)" "cfg (sb ss3) = cfg (sb ss)" "s_use_asymm ss3 = s_use_asymm ss"
    "s_use_rcheck ss3 = s_use_rcheck ss" "s_use_elim ss3 = s_use_elim ss" "lrn (sb ss3) = lrn (sb ss)"
    "nv (sb ss3) = nv (sb ss)" "s_frozen ss3 = s_frozen ss"
    using c3 f2 by simp_all
  show "tlim (sb ss3) = tlim (sb ss)" using c3(1) f2(4) tl0 by simp
  show "selim ss3 = insert v (selim ss)" using M(3) c3(3,5) f2(5) fa by (simp add: selim_def e2 ssc)
  show "asm (sb ss3) = asm (sb ss)" using c3(13) f2(14) by simp
qed

end
