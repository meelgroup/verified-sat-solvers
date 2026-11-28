(* SIMP_PLAN WP5 Simp_Clause: total runs_to specifications of the clause-level
   operations of the simplifier (c/minisat_simp.c) over sr.simp_rep:
     ms_simp_update_elim_heap'_spec, ms_simp_remove_clause'_spec (+ _k with
     sskeep), and simp_wf_occ_remove (the subsumption step on the simp state).
   sostep: steps confined to the simplifier-only footprint (the base, and so
   the clause pointer held by the removal loop, is untouched).
   Open: ms_simp_strengthen_clause (see the hand-back report / SIMP_PLAN). *)
theory Simp_Clause
  imports Simp_Wf SGC2 SAssign Clause_Subsume Simp_Merge
begin

section ‹‹sskeep› for the remaining callees›

lemma heap_percolate_down'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ heap_percolate_down' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding heap_percolate_down'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma heap_percolate_down'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ heap_percolate_down' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF heap_percolate_down'_sk]) auto

lemma ms_heap_update'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_heap_update' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_heap_update'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_heap_update'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_heap_update' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_heap_update'_sk]) auto

lemma ms_simp_update_elim_heap'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_simp_update_elim_heap' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_simp_update_elim_heap'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_simp_update_elim_heap'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_simp_update_elim_heap' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_simp_update_elim_heap'_sk]) auto

section ‹Steps confined to the simplifier-only footprint›

text ‹Like ‹simp_step›, but only the simplifier-only footprint ‹sofp› and
  fresh blocks change: the base solver's memory (in particular clause
  structs in the arena) is untouched.  Needed by loops that keep a clause
  pointer across simplifier operations (‹ms_simp_remove_clause›).›
definition sostep :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "sostep q s t ≡ ∃B. sfresh s (sr.sofp s q) B ∧ lframe (sr.sofp s q ∪ B) s t ∧ sr.sofp t q ⊆ sr.sofp s q ∪ B"

lemma sostep_refl[simp]: "sostep q s s"
  unfolding sostep_def by (rule exI[of _ "{}"]) (simp add: lframe_refl)

lemma sostep_trans:
  assumes 1: "sostep q s t" and 2: "sostep q t u"
  shows "sostep q s u"
proof -
  obtain B1 where b1: "sfresh s (sr.sofp s q) B1" "lframe (sr.sofp s q ∪ B1) s t" "sr.sofp t q ⊆ sr.sofp s q ∪ B1"
    using 1 by (auto simp: sostep_def)
  obtain B2 where b2: "sfresh t (sr.sofp t q) B2" "lframe (sr.sofp t q ∪ B2) t u" "sr.sofp u q ⊆ sr.sofp t q ∪ B2"
    using 2 by (auto simp: sostep_def)
  have fr: "lframe (sr.sofp s q ∪ (B1 ∪ B2)) s u"
    by (rule lframe_mono[OF lframe_trans[OF b1(2) b2(2)]]) (use b1(3) in blast)
  have sf: "sfresh s (sr.sofp s q) (B1 ∪ B2)"
    unfolding sfresh_def
  proof
    fix x assume x: "x ∈ B1 ∪ B2"
    show "x ∈ sr.sofp s q ∨ ¬ fst (heap_typing s x) ∨ x ∈ stack_free (heap_typing s)"
    proof (cases "x ∈ sr.sofp s q ∪ B1")
      case True then show ?thesis using b1(1) by (auto simp: sfresh_def)
    next
      case False
      then have xB2: "x ∈ B2" and ty: "heap_typing t x = heap_typing s x" using x lframe_typing_out[OF b1(2)] by auto
      have "x ∉ sr.sofp t q" using False b1(3) by blast
      then have "¬ fst (heap_typing t x) ∨ x ∈ stack_free (heap_typing t)" using b2(1) xB2 by (auto simp: sfresh_def)
      then show ?thesis
      proof (elim disjE)
        assume "¬ fst (heap_typing t x)" then show ?thesis using ty by simp
      next
        assume "x ∈ stack_free (heap_typing t)"
        then show ?thesis using stack_free_pt[of x "heap_typing t" "heap_typing s"] ty by simp
      qed
    qed
  qed
  show ?thesis unfolding sostep_def using fr sf b2(3) b1(3) by blast
qed

lemma sostep_base:
  assumes r: "sr.simp_rep s q ss" and st: "sostep q s t"
  shows "solver_rep t (bp q) (sb ss) ∧ sfp t (bp q) = sfp s (bp q) ∧
         (∃B. sfresh s (sr.sofp s q) B ∧ lframe (sr.sofp s q ∪ B) s t ∧ sr.sofp t q ⊆ sr.sofp s q ∪ B ∧
              B ∩ sfp t (bp q) = {})"
proof -
  obtain B where b: "sfresh s (sr.sofp s q) B" "lframe (sr.sofp s q ∪ B) s t" "sr.sofp t q ⊆ sr.sofp s q ∪ B"
    using st by (auto simp: sostep_def)
  note k = solver_rep_frame_sfresh[OF sr.simp_rep_base[OF r] b(2,1) sr.simp_rep_sofp_sfp[OF r]]
  then show ?thesis using b by blast
qed

lemma sostep_simp_step:
  assumes r: "sr.simp_rep s q ss" and st: "sostep q s t"
  shows "simp_step q s t"
proof -
  obtain B where b: "sfresh s (sr.sofp s q) B" "lframe (sr.sofp s q ∪ B) s t" "sr.sofp t q ⊆ sr.sofp s q ∪ B"
    and e: "sfp t (bp q) = sfp s (bp q)"
    using sostep_base[OF r st] by blast
  show ?thesis
    unfolding simp_step_def
  proof (intro exI conjI)
    show "sfresh s (sr.ssfp s q) B" by (rule sfresh_mono[OF b(1) sr.sofp_ssfp order_refl])
    show "lframe (sr.ssfp s q ∪ B) s t" by (rule lframe_mono[OF b(2)]) (use sr.sofp_ssfp[of s q] in blast)
    show "sr.ssfp t q ⊆ sr.ssfp s q ∪ B" using b(3) e by (auto simp: sr.ssfp_def)
  qed
qed

lemma sostep_clause:
  assumes r: "sr.simp_rep s q ss" and st: "sostep q s t"
    and c: "clause_rep s c cv" "clause_fp s c ⊆ sfp s (bp q)"
  shows "clause_rep t c cv"
proof -
  obtain B where b: "lframe (sr.sofp s q ∪ B) s t" "B ∩ sfp t (bp q) = {}"
    and e: "sfp t (bp q) = sfp s (bp q)"
    using sostep_base[OF r st] by blast
  have "(sr.sofp s q ∪ B) ∩ clause_fp s c = {}" using sr.simp_rep_sofp_sfp[OF r] b(2) e c(2) by blast
  then show ?thesis using clause_rep_frame[OF c(1) b(1)] by blast
qed

lemma comp_sostep:
  assumes r: "sr.simp_rep s q ss" and rt: "sr.simp_rep t q ss'"
    and fr: "lframe (sr.scfp s q c ∪ B) s t" and f: "sfresh s (sr.scfp s q c) B"
    and sub: "sr.ssfp t q ⊆ sr.ssfp s q ∪ B"
  shows "sostep q s t"
proof -
  have c: "sr.scfp s q c ⊆ sr.sofp s q" by (rule sr.scfp_sofp[OF r])
  have d: "sr.scfp s q c ∩ sfp s (bp q) = {}" using c sr.simp_rep_sofp_sfp[OF r] by blast
  note k = solver_rep_frame_sfresh[OF sr.simp_rep_base[OF r] fr f d]
  have so: "sr.sofp t q ⊆ sr.sofp s q ∪ B"
  proof
    fix x assume x: "x ∈ sr.sofp t q"
    then have "x ∉ sfp t (bp q)" using sr.simp_rep_sofp_sfp[OF rt] by blast
    moreover have "x ∈ sr.ssfp s q ∪ B" using x sub sr.sofp_ssfp[of t q] by blast
    ultimately show "x ∈ sr.sofp s q ∪ B" using k by (auto simp: sr.ssfp_def)
  qed
  show ?thesis
    unfolding sostep_def
  proof (intro exI conjI)
    show "sfresh s (sr.sofp s q) B" by (rule sfresh_mono[OF f c order_refl])
    show "lframe (sr.sofp s q ∪ B) s t" by (rule lframe_mono[OF fr]) (use c in blast)
  qed (rule so)
qed

section ‹‹sostep› versions of the occurrence steps of Simp_Occ›

lemma simp_rep_occ_so:
  assumes r: "sr.simp_rep s q ss"
    and fr: "lframe A s t" and A: "A ⊆ occ_fp s (socc q)"
    and new: "occ_rep t (socc q) OC'" and nfp: "occ_fp t (socc q) ⊆ occ_fp s (socc q)"
    and sdt: "ssded q s t"
  shows "sr.simp_rep t q (ss⦇s_occ := OC'⦈) ∧ sostep q s t"
proof -
  have fr': "lframe (sr.scfp s q SOcc ∪ {} ∪ {}) s t" using lframe_mono[OF fr] A by simp
  have f: "sfresh s (sr.scfp s q SOcc) {}" by (simp add: sfresh_def)
  have k: "sr.simp_rep t q (ss⦇s_occ := OC'⦈) ∧ sr.ssfp t q ⊆ sr.ssfp s q ∪ {}"
  proof (rule sr.simp_rep_comp_step[where c=SOcc and X="{}", OF r fr' f _ _ _ _ _ _ _ sdt])
    show "sr.screp t q SOcc (ss⦇s_occ := OC'⦈)" using new by simp
    show "sr.scfp t q SOcc ⊆ sr.scfp s q SOcc ∪ {}" using nfp by simp
    show "sr.screp u q c' (ss⦇s_occ := OC'⦈) = sr.screp u q c' ss" if "c' ≠ SOcc" for c' u
      using that by (cases c') simp_all
    show "simp_scalars x (ss⦇s_occ := OC'⦈) = simp_scalars x ss" for x
      by (simp add: simp_scalars_def)
  qed simp_all
  moreover have "lframe (sr.scfp s q SOcc ∪ {}) s t" using fr' by simp
  ultimately show ?thesis using comp_sostep[OF r conjunct1[OF k] _ f] by simp
qed

lemma simp_rep_nocc_write_so:
  fixes y :: "32 word"
  assumes r: "sr.simp_rep s q ss" and k: "0 ≤ k" "nat k < length (s_nocc ss)"
  defines "p ≡ PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (enocc q)) +⇩p k)"
  defines "t ≡ heap_w32_update (λf. f(p := y)) s"
  shows "IS_VALID(32 word) s p ∧ sr.simp_rep t q (ss⦇s_nocc := (s_nocc ss)[nat k := sint y]⦈) ∧
         sostep q s t ∧
         (elim_fn_distinct ⟶ n < 2^31 ⟶ 2 * n ≤ length (s_nocc ss) ⟶ ecmp_ok t (seh q) n)"
proof -
  let ?ss = "ss⦇s_nocc := (s_nocc ss)[nat k := sint y]⦈"
  have ir: "irep s (enocc q) (s_nocc ss)" using sr.simp_rep_ivec[OF r, of SNocc] by simp
  note W = irep_set_cell[OF ir k, of y, folded p_def t_def]
  have fr: "lframe (sr.scfp s q (SV SNocc) ∪ {} ∪ {}) s t"
    using lframe_mono[OF conjunct1[OF conjunct2[OF conjunct2[OF conjunct2[OF W]]]]] W
    by (simp add: int.fp_def) blast
  have f: "sfresh s (sr.scfp s q (SV SNocc)) {}" by (simp add: sfresh_def)
  have k1: "sr.simp_rep t q ?ss ∧ sr.ssfp t q ⊆ sr.ssfp s q ∪ {}"
  proof (rule sr.simp_rep_comp_step[where c="SV SNocc" and X="{}", OF r fr f])
    show "sr.screp t q (SV SNocc) ?ss" using W by simp
    show "sr.scfp t q (SV SNocc) ⊆ sr.scfp s q (SV SNocc) ∪ {}" using W by simp
    show "sr.screp u q c' ?ss = sr.screp u q c' ss" if "c' ≠ SV SNocc" for c' u
      using that by (cases c') (auto simp: siget_nocc_other)
    show "simp_scalars x ?ss = simp_scalars x ss" for x by (simp add: simp_scalars_def)
    show "ssded q s t" by (simp add: t_def)
  qed simp_all
  have st: "sostep q s t" using comp_sostep[OF r conjunct1[OF k1] _ f] fr k1 by simp
  have ec: "ecmp_ok t (seh q) n" if "elim_fn_distinct" "n < 2^31" "2 * n ≤ length (s_nocc ss)"
    using simp_rep_ecmp_ok[OF conjunct1[OF k1] that(1,2)] that(3) by simp
  show ?thesis using W k1 st ec by simp
qed

lemma smudge_push_so:
  assumes r: "sr.simp_rep s q ss" and nl: "n < length (s_occ ss)" and n31: "n < 2^31"
  defines "c ≡ odata s (socc q) +⇩p int n"
  defines "u1 ≡ heap_MsOccurrence_C_map c (λ_. MsOccurrence_C.dirty_C_update (λ_. 1) (heap_MsOccurrence_C s c)) s"
  shows "ms_vec_push' (PTR(MsIntVec_C) &(q→[''dirty_occ_C''])) (int n) ∙ u1 ⦃λres t.
           (res = Result 1 ∧ sr.simp_rep t q (smudge_eff ss n) ∧ sostep q s t) ∨
           (res = Result 0 ∧ t = u1 ∧ sostep q s u1 ∧
            sr.simp_rep u1 q (ss⦇s_occ := (s_occ ss)[n := (fst (s_occ ss ! n), True)]⦈))⦄"
proof -
  let ?OC = "s_occ ss" and ?w = "socc q"
  let ?ss1 = "ss⦇s_occ := ?OC[n := (fst (?OC ! n), True)]⦈"
  note DW = occ_rep_dirty_write[OF sr_simp_rep_occ[OF r] nl, of 1, folded c_def u1_def]
  have sd1: "ssded q s u1" by (rule ssdedI) (simp add: u1_def)
  have e: "PTR(MsCRefVec_C) &(c→[''refs_C'']) = oref s ?w n" by (simp add: c_def)
  have S1: "sr.simp_rep u1 q ?ss1 ∧ sostep q s u1"
    by (rule simp_rep_occ_so[OF r _ _ _ _ sd1]) (use DW occ_ent_fp[OF sr_simp_rep_occ[OF r] nl] e in ‹auto simp: cref.fp_def›)
  have r1: "sr.simp_rep u1 q ?ss1" and st1: "sostep q s u1" using S1 by simp_all
  have vp: "PTR(MsIntVec_C) &(q→[''dirty_occ_C'']) = sivp q SDirty" by simp
  have ir: "irep u1 (sivp q SDirty) (s_dirty_occ ss)" using sr.simp_rep_ivec[OF r1, of SDirty] by simp
  note rep = irep_rep[OF ir]
  have pv: "IS_VALID(MsSimpSolver_C) u1 q" by (rule sr.simp_rep_valid[OF r1])
  have dj: "ptr_span q ∩ int.blk u1 (sivp q SDirty) = {}" by (rule sr.simp_rep_simp_ivec_dj[OF r1])
  show ?thesis
    unfolding vp
  proof (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_vec_push'_ssded[OF rep pv dj]
                                                                ms_vec_push'_spec[OF rep]]])
    fix res :: "(unit, 8 word) exception_or_result" and t
    assume P: "ssded q u1 t ∧
      ((res = Result 1 ∧ int.rep t (sivp q SDirty) (map word_of_int (s_dirty_occ ss) @ [UCAST(32 signed → 32) (word_of_int (int n))]) ∧
        lframe (int.fp u1 (sivp q SDirty) ∪ int.blk t (sivp q SDirty)) u1 t ∧
        fresh_in u1 (int.fp u1 (sivp q SDirty)) (int.blk t (sivp q SDirty))) ∨
       (res = Result 0 ∧ t = u1))"
    show "(res = Result 1 ∧ sr.simp_rep t q (smudge_eff ss n) ∧ sostep q s t) ∨
          (res = Result 0 ∧ t = u1 ∧ sostep q s u1 ∧ sr.simp_rep u1 q ?ss1)"
    proof (cases "res = Result 1")
      case False then show ?thesis using P r1 st1 by auto
    next
      case True
      let ?B = "int.blk t (sivp q SDirty)"
      let ?ss2 = "?ss1⦇s_dirty_occ := s_dirty_occ ss @ [int n]⦈"
      have sd: "ssded q u1 t" and nr: "int.rep t (sivp q SDirty) (map word_of_int (s_dirty_occ ss @ [int n]))"
        and fr0: "lframe (int.fp u1 (sivp q SDirty) ∪ ?B) u1 t"
        and fi: "fresh_in u1 (int.fp u1 (sivp q SDirty)) ?B"
        using P True ucast_s32_wi[of "int n"] by auto
      have ra: "irange (s_dirty_occ ss @ [int n])"
        by (rule irange_append1[OF conjunct2[OF ir[unfolded irep_def]]]) (use n31 in simp_all)
      have fr: "lframe (sr.scfp u1 q (SV SDirty) ∪ ?B ∪ {}) u1 t" using fr0 by simp
      have f: "sfresh u1 (sr.scfp u1 q (SV SDirty)) ?B" using fresh_in_sfresh[OF fi] by simp
      have K: "sr.simp_rep t q ?ss2 ∧ sr.ssfp t q ⊆ sr.ssfp u1 q ∪ ?B"
      proof (rule sr.simp_rep_comp_step[where c="SV SDirty" and X="{}", OF r1 fr f])
        show "sr.screp t q (SV SDirty) ?ss2" using nr ra by (simp add: irep_def)
        show "sr.scfp t q (SV SDirty) ⊆ sr.scfp u1 q (SV SDirty) ∪ ?B" by (auto simp: int.fp_def)
        show "sr.screp u q c' ?ss2 = sr.screp u q c' ?ss1" if "c' ≠ SV SDirty" for c' u
          using that by (cases c') (auto simp: siget_dirty_other)
        show "simp_scalars x ?ss2 = simp_scalars x ?ss1" for x by (simp add: simp_scalars_def)
      qed (use sd in simp_all)
      have st2: "sostep q u1 t" using comp_sostep[OF r1 conjunct1[OF K] _ f] fr K by simp
      have "?ss2 = smudge_eff ss n" by (simp add: smudge_eff_def)
      then show ?thesis using True K sostep_trans[OF st1 st2] by simp
    qed
  qed
qed

lemma ms_simp_smudge'_so:
  assumes r: "sr.simp_rep s q ss" and vb: "v < 2^31"
  shows "ms_simp_smudge' q v ∙ s ⦃λres t.
           if svar_ok ss v ∧ nat v < length (s_occ ss) then
             (if snd (s_occ ss ! nat v) then res = Result 1 ∧ t = s
              else simp_step q s t ∧
                   ((res = Result 1 ∧ sostep q s t ∧ sr.simp_rep t q (smudge_eff ss (nat v))) ∨
                    (res = Result 0 ∧ sr.SDead t q ∧
                     sr.simp_rep t q (sfail (ss⦇s_occ := (s_occ ss)[nat v := (fst (s_occ ss ! nat v), True)]⦈)))))
           else res = Result 0 ∧ sfailed q ss s t⦄"
proof -
  show ?thesis
    unfolding ms_simp_smudge'_def
    supply simp_var'_vcg[OF r vb, runs_to_vcg]
    apply runs_to_vcg
    subgoal by (rule sr.simp_rep_valid[OF r])
    subgoal by (rule sr.simp_rep_valid[OF r])
    subgoal premises P
      apply (rule solver_fail'_sfailed_vcg[OF r])
      using P simp_occ_range_test[OF r _ vb] by (auto simp: svar_ok_def)
    subgoal premises P
    proof -
      have v0: "0 ≤ v" using P(1) by (simp add: svar_ok_def)
      have nl: "nat v < length (s_occ ss)" using P(2) simp_occ_range_test[OF r v0 vb] by simp
      show ?thesis
        using occ_cell_valid[OF sr_simp_rep_occ[OF r], of "nat v"] occ_rep_cap[OF sr_simp_rep_occ[OF r]] nl v0 by simp
    qed
    subgoal premises P
    proof -
      have v0: "0 ≤ v" using P(1) by (simp add: svar_ok_def)
      obtain n where vn: "v = int n" using v0 nonneg_eq_int by blast
      have nl: "n < length (s_occ ss)" using P(2) simp_occ_range_test[OF r v0 vb] vn by simp
      have n31: "n < 2^31" using vb vn by simp
      have nd: "¬ snd (s_occ ss ! n)" using P(3) occ_rep_dirty[OF sr_simp_rep_occ[OF r] nl] vn by simp
      have ok: "svar_ok ss (int n)" "nat (int n) < length (s_occ ss)" using P(1) nl vn by simp_all
      show ?thesis
        unfolding vn
        apply (rule runs_to_weaken[OF smudge_push_so[OF r nl n31]])
        subgoal premises Q for res t
          using Q
        proof (elim disjE conjE)
          assume a: "res = Result 1" "sr.simp_rep t q (smudge_eff ss n)" "sostep q s t"
          show ?thesis
            unfolding a(1)
            apply simp
            apply runs_to_vcg
            using ok nd a sostep_simp_step[OF r a(3)] by simp_all
        next
          let ?ss1 = "ss⦇s_occ := (s_occ ss)[n := (fst (s_occ ss ! n), True)]⦈"
          assume a: "res = Result 0" "t = heap_MsOccurrence_C_map (odata s (socc q) +⇩p int n)
                  (λ_. MsOccurrence_C.dirty_C_update (λ_. 1) (heap_MsOccurrence_C s (odata s (socc q) +⇩p int n))) s"
            "sostep q s (heap_MsOccurrence_C_map (odata s (socc q) +⇩p int n)
                  (λ_. MsOccurrence_C.dirty_C_update (λ_. 1) (heap_MsOccurrence_C s (odata s (socc q) +⇩p int n))) s)"
            "sr.simp_rep (heap_MsOccurrence_C_map (odata s (socc q) +⇩p int n)
                  (λ_. MsOccurrence_C.dirty_C_update (λ_. 1) (heap_MsOccurrence_C s (odata s (socc q) +⇩p int n))) s) q ?ss1"
          have r1: "sr.simp_rep t q ?ss1" and st1: "sostep q s t" using a by simp_all
          show ?thesis
            unfolding a(1)
            apply simp
            apply runs_to_vcg
            apply (rule solver_fail'_sfailed_vcg[OF r1])
            apply runs_to_vcg
            using ok nd sostep_simp_step[OF r st1] by (auto simp: sfailed_def intro: simp_step_trans)
        qed
        done
    qed
    subgoal premises P
    proof -
      have v0: "0 ≤ v" using P(1) by (simp add: svar_ok_def)
      show ?thesis using P(2) simp_occ_range_test[OF r v0 vb] by simp
    qed
    subgoal premises P
    proof -
      have v0: "0 ≤ v" using P(1) by (simp add: svar_ok_def)
      have nl: "nat v < length (s_occ ss)" using P(2) simp_occ_range_test[OF r v0 vb] by simp
      have "snd (s_occ ss ! nat v)" using P(3) occ_rep_dirty[OF sr_simp_rep_occ[OF r] nl] v0 by simp
      then show ?thesis using P(4) by simp
    qed
    subgoal premises P
    proof -
      have v0: "0 ≤ v" using P(1) by (simp add: svar_ok_def)
      show ?thesis using P(2) simp_occ_range_test[OF r v0 vb] by simp
    qed
    subgoal premises P using sr.simp_rep_valid[OF sfailed_simp_rep[OF P(2)]] .
    subgoal premises P
      apply (rule solver_fail'_after_sfailed[OF P(2)])
      using P by simp
    done
qed

section ‹‹ms_simp_update_elim_heap››

text ‹The variable goes into (or moves within) the elimination heap when it
  is there already, or it is neither frozen nor eliminated and unassigned.›
definition ueh_cond :: "sst ⇒ int ⇒ bool" where
  "ueh_cond ss v ⟷ v ∈ set (s_eheap ss) ∨
     (s_frozen ss ! nat v = 0 ∧ s_elim ss ! nat v = 0 ∧ 2 ≤ ass (sb ss) ! nat v)"

lemma base_assigns_ptr: "PTR(MsIntVec_C) &(q→[''base_C'', ''assigns_C'']) = ivp (bp q) IAssigns"
  by (simp add: field_lvalue_def)

lemma simp_rep_ass_cell:
  assumes r: "sr.simp_rep s q ss" and k: "0 ≤ k" "nat k < nv (sb ss)"
  defines "c ≡ PTR_COERCE(32 signed word → 32 word)
            (MsIntVec_C.data_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(q→[''base_C'', ''assigns_C'']))) +⇩p k)"
  shows "IS_VALID(32 word) s c ∧ sint (heap_w32 s c) = ass (sb ss) ! nat k"
proof -
  note rb = sr.simp_rep_base[OF r]
  have l: "nat k < length (iget IAssigns (sb ss))"
    using k solver_rep_nv[OF rb] simp_rep_assigns_len[OF r] int.rep_len[OF solver_rep_ivec_rep[OF rb, THEN conjunct1], of IAssigns]
    by simp
  note rd = solver_ivec_read[OF rb k(1) l]
  show ?thesis unfolding c_def base_assigns_ptr using rd[unfolded iget.simps] by blast
qed

text ‹Copies of ‹simp_rep_eheap_step› and ‹ms_heap_update'_simp› (Simp_Basic) with ‹sostep›.  A change of the elimination heap alone, lifted to the simplifier.›
lemma simp_rep_eheap_so:
  assumes r: "sr.simp_rep s q ss"
    and new: "heap_rep t (seh q) (HS', IX')" and fr: "lframe (heap_fp s (seh q) ∪ B) s t"
    and f: "sfresh s (heap_fp s (seh q)) B" and nfp: "heap_fp t (seh q) ⊆ heap_fp s (seh q) ∪ B"
    and hf: "hfields t (seh q) = hfields s (seh q)" and sdt: "ssded q s t"
  shows "sr.simp_rep t q (ss⦇s_eheap := HS', s_eix := IX'⦈) ∧ sostep q s t"
proof -
  have k: "sr.simp_rep t q (ss⦇s_eheap := HS', s_eix := IX'⦈) ∧ sr.ssfp t q ⊆ sr.ssfp s q ∪ B"
  proof (rule sr.simp_rep_comp_step[where c=SEh and X="{}", OF r _ _ _ _ _ _ _ _ _ sdt])
    show "lframe (sr.scfp s q SEh ∪ B ∪ {}) s t" using fr by simp
    show "sfresh s (sr.scfp s q SEh) B" using f by simp
    show "sr.screp t q SEh (ss⦇s_eheap := HS', s_eix := IX'⦈)" using new by simp
    show "sr.scfp t q SEh ⊆ sr.scfp s q SEh ∪ B" using nfp by simp
    show "sr.screp u q c' (ss⦇s_eheap := HS', s_eix := IX'⦈) = sr.screp u q c' ss" if "c' ≠ SEh" for c' u
      using that by (cases c') (simp_all add: siget_upd)
    show "simp_scalars x (ss⦇s_eheap := HS', s_eix := IX'⦈) = simp_scalars x ss" for x
      by (simp add: simp_scalars_def)
  qed (use hf in simp_all)
  then show ?thesis using comp_sostep[OF r conjunct1[OF k], where c=SEh and B=B] fr f by simp
qed

text ‹‹ms_heap_update› on the elimination heap, lifted to the simplifier.
  The simplifier scalars must survive the call (‹sd›): this is the
  ‹ssded› fact for ‹ms_heap_update'› (open item; Simp_Ssded supplies such
  facts as ‹_sk› lemmas).›
lemma ms_heap_update'_so:
  assumes r: "sr.simp_rep s q ss" and kr: "key < 2^31" and ed: "elim_fn_distinct"
    and n: "n < 2^31" "2 * n ≤ length (s_nocc ss)" "length (s_eix ss) ≤ n" "key < int n"
    and sd: "ms_heap_update' (seh q) key ∙ s ?⦃λ_ t. ssded q s t⦄"
  shows "ms_heap_update' (seh q) key ∙ s ⦃λr t. sostep q s t ∧ (∃HS' IX'.
           sr.simp_rep t q (ss⦇s_eheap := HS', s_eix := IX'⦈) ∧
           length (s_eix ss) ≤ length IX' ∧ length IX' ≤ max (length (s_eix ss)) (nat key + 1) ∧
           (r = Result 1 ⟶ mset HS' = mset (s_eheap ss) + (if key ∈ set (s_eheap ss) then {#} else {#key#})) ∧
           (r ≠ Result 1 ⟶ r = Result 0 ∧ HS' = s_eheap ss))⦄"
proof -
  let ?HS = "s_eheap ss" and ?IX = "s_eix ss"
  note hr = sr.simp_rep_eheap[OF r]
  note cmp = simp_rep_ecmp_ok[OF r ed n(1,2)]
  show ?thesis
    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF sd elim.ms_heap_update'_spec_c[OF hr kr cmp n(3,4)]]])
    apply (elim conjE)
    subgoal premises p for r t
    proof (cases "key ∈ set ?HS")
      case True
      then have P: "r = Result 1" "heap_moved s (seh q) ?HS ?IX t" using p(2) by simp_all
      then obtain HS' IX' f where m: "heap_rep t (seh q) (HS', IX')" "mset HS' = mset ?HS" "length IX' = length ?IX"
          "t = heap_w32_update f s" "lframe (int.blk s (hh (seh q)) ∪ int.blk s (hi (seh q))) s t"
        unfolding heap_moved_def by blast
      have fp: "heap_fp t (seh q) = heap_fp s (seh q)" using m(4) by (simp add: heap_fp_def int.blk_def)
      have fr: "lframe (heap_fp s (seh q) ∪ {}) s t"
        by (rule lframe_mono[OF m(5)]) (auto simp: heap_fp_def)
      have "sr.simp_rep t q (ss⦇s_eheap := HS', s_eix := IX'⦈) ∧ sostep q s t"
        by (rule simp_rep_eheap_so[OF r m(1) fr]) (use fp m(4) p(1) in ‹simp_all add: hfields_def›)
      then show ?thesis using m P True
        by (intro conjI exI[of _ HS'] exI[of _ IX']) simp_all
    next
      case False
      show ?thesis
      proof (cases "key < 0 ∨ 2147483646 ≤ key ∨ 2147483646 ≤ length ?HS ∨ fst (hfields s (seh q)) = NULL")
        case True
        then have "r = Result 0" "t = s" using p(2) False by simp_all
        then show ?thesis using r
          by (intro conjI exI[of _ ?HS] exI[of _ ?IX]) simp_all
      next
        case nf: False
        then have Q: "hfields t (seh q) = hfields s (seh q)" "lframe (heap_fp s (seh q) ∪ heap_fp t (seh q)) s t"
            "fresh_in s (heap_fp s (seh q)) (heap_fp t (seh q))"
            "(r = Result 1 ∧ (∃HS' IX'. heap_rep t (seh q) (HS', IX') ∧ mset HS' = mset ?HS + {#key#} ∧
                                      length IX' = max (length ?IX) (nat key + 1))) ∨
             (r = Result 0 ∧ (∃IX'. heap_rep t (seh q) (?HS, IX') ∧ length ?IX ≤ length IX' ∧
                                  length IX' ≤ max (length ?IX) (nat key + 1)))"
          using p(2) False by (simp_all only: if_False if_not_P not_False_eq_True)
        have st: "sr.simp_rep t q (ss⦇s_eheap := HS', s_eix := IX'⦈) ∧ sostep q s t"
          if "heap_rep t (seh q) (HS', IX')" for HS' IX'
          by (rule simp_rep_eheap_so[OF r that Q(2) fresh_in_sfresh[OF Q(3)] _ Q(1) p(1)]) simp
        from Q(4) show ?thesis
        proof (elim disjE conjE exE)
          fix HS' IX' assume a: "r = Result 1" "heap_rep t (seh q) (HS', IX')" "mset HS' = mset ?HS + {#key#}"
            "length IX' = max (length ?IX) (nat key + 1)"
          show ?thesis
            apply (rule conjI[OF conjunct2[OF st[OF a(2)]]])
            apply (rule exI[of _ HS'], rule exI[of _ IX'])
            using st[OF a(2)] a False by simp
        next
          fix IX' assume a: "r = Result 0" "heap_rep t (seh q) (?HS, IX')" "length ?IX ≤ length IX'"
            "length IX' ≤ max (length ?IX) (nat key + 1)"
          show ?thesis
            apply (rule conjI[OF conjunct2[OF st[OF a(2)]]])
            apply (rule exI[of _ ?HS], rule exI[of _ IX'])
            using st[OF a(2)] a by simp
        qed
      qed
    qed
    done
qed


definition ueh_ms :: "sst ⇒ int ⇒ int multiset" where
  "ueh_ms ss v = (if v ∈ set (s_eheap ss) then {#} else {#v#})"

lemma ms_heap_update'_svcg:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and kr: "key < 2^31" and ed: "elim_fn_distinct"
    and k0: "0 ≤ key" and n: "n < 2^31" "2 * n ≤ length (s_nocc ss)" "length (s_eix ss) ≤ n" "key < int n"
    and Q: "⋀res t HS IX. sostep q s t ⟹ sr.simp_rep t q (ss⦇s_eheap := HS, s_eix := IX⦈) ⟹
             length IX ≤ n ⟹ (res = Result 1 ⟹ mset HS = mset (s_eheap ss) + ueh_ms ss key) ⟹
             (res ≠ Result 1 ⟹ res = Result 0 ∧ HS = s_eheap ss) ⟹ Q res t"
  shows "ms_heap_update' (seh q) key ∙ s ⦃Q⦄"
proof -
  have k: "sskeep q s s" by (rule sskeep_refl[OF sd])
  have sdd: "ms_heap_update' (seh q) key ∙ s ?⦃λ_ t. ssded q s t⦄"
    by (rule runs_to_partial_weaken[OF ms_heap_update'_sk[OF k]]) (simp add: sskeep_ssded)
  show ?thesis
    apply (rule runs_to_weaken[OF ms_heap_update'_so[OF r kr ed n sdd]])
    apply (elim conjE exE)
    subgoal premises p for res t HS IX
    proof (rule Q[where res=res and t=t and HS=HS and IX=IX])
      show "sostep q s t" "sr.simp_rep t q (ss⦇s_eheap := HS, s_eix := IX⦈)" using p by simp_all
      show "length IX ≤ n" using p(4) n(3,4) k0 by (simp add: max_def split: if_splits)
      show "res = Result 1 ⟹ mset HS = mset (s_eheap ss) + ueh_ms ss key"
        using p by (simp add: ueh_ms_def)
      show "res ≠ Result 1 ⟹ res = Result 0 ∧ HS = s_eheap ss" using p by simp
    qed
    done
qed

lemma simp_rep_use_simp: "sr.simp_rep s q ss ⟹ (use_simplification_C (heap_MsSimpSolver_C s q) ≠ 0) = s_use_simp ss"
  using sr.simp_rep_scalars_heap by (simp add: simp_scalars_def)

lemma ms_simp_update_elim_heap'_spec:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and vb: "v < 2^31" and ed: "elim_fn_distinct"
    and L: "length (s_nocc ss) = 2 * nv (sb ss)" "length (s_eix ss) ≤ nv (sb ss)" "nv (sb ss) < 2^31"
  shows "ms_simp_update_elim_heap' q v ∙ s ⦃λres t.
     if svar_ok ss v ∧ s_use_simp ss then simp_step q s t ∧ (∃HS IX. length IX ≤ nv (sb ss) ∧
          ((res = Result 1 ∧ sostep q s t ∧ sr.simp_rep t q (ss⦇s_eheap := HS, s_eix := IX⦈) ∧
            (ueh_cond ss v ⟶ mset HS = mset (s_eheap ss) + ueh_ms ss v) ∧
            (¬ ueh_cond ss v ⟶ HS = s_eheap ss ∧ IX = s_eix ss)) ∨
           (res = Result 0 ∧ ueh_cond ss v ∧ sr.SDead t q ∧ sr.simp_rep t q (sfail (ss⦇s_eheap := HS, s_eix := IX⦈)))))
     else res = Result 0 ∧ sfailed q ss s t⦄"
proof -
  note hr = sr.simp_rep_eheap[OF r]
  note us = simp_rep_use_simp[OF r]
  have C: "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
              (MsIntVec_C.data_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(q→[''frozen_C'']))) +⇩p v)) ∧
           (heap_w32 s (PTR_COERCE(32 signed word → 32 word)
              (MsIntVec_C.data_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(q→[''frozen_C'']))) +⇩p v)) = 0 ⟷
            s_frozen ss ! nat v = 0) ∧
           IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
              (MsIntVec_C.data_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(q→[''eliminated_C'']))) +⇩p v)) ∧
           (heap_w32 s (PTR_COERCE(32 signed word → 32 word)
              (MsIntVec_C.data_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(q→[''eliminated_C'']))) +⇩p v)) = 0 ⟷
            s_elim ss ! nat v = 0) ∧
           IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word)
              (MsIntVec_C.data_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(q→[''base_C'', ''assigns_C'']))) +⇩p v)) ∧
           sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word)
              (MsIntVec_C.data_C (heap_MsIntVec_C s (PTR(MsIntVec_C) &(q→[''base_C'', ''assigns_C'']))) +⇩p v))) =
            ass (sb ss) ! nat v" if sv: "svar_ok ss v"
  proof -
    have v0: "0 ≤ v" and l: "nat v < length (s_frozen ss)" "nat v < length (s_elim ss)" "nat v < nv (sb ss)"
      using sv by (auto simp: svar_ok_def)
    note F = simp_rep_scell[OF r v0, of SFrozen, simplified] and E = simp_rep_scell[OF r v0, of SElim, simplified]
    show ?thesis using F[OF l(1)] E[OF l(2)] simp_rep_ass_cell[OF r v0 l(3)] by blast
  qed
  show ?thesis
    unfolding ms_simp_update_elim_heap'_def
    supply simp_var'_vcg[OF r vb, runs_to_vcg] ms_heap_contains'_vcg[OF hr vb, runs_to_vcg]
    apply runs_to_vcg
    subgoal by (rule sr.simp_rep_valid[OF r])
    subgoal by (rule sr.simp_rep_valid[OF r])
    subgoal
      apply (rule solver_fail'_sfailed_vcg[OF r])
      using us by auto
    subgoal premises P
    proof -
      have sv: "svar_ok ss v" and u: "s_use_simp ss" and inh: "v ∈ set (s_eheap ss)" using P us by auto
      have v0: "0 ≤ v" and vn: "v < int (nv (sb ss))" using sv by (auto simp: svar_ok_def)
      have uc: "ueh_cond ss v" using inh by (simp add: ueh_cond_def)
      show ?thesis
        apply (rule ms_heap_update'_svcg[OF r sd vb ed v0 L(3) _ L(2) vn])
        subgoal using L(1) by simp
        subgoal premises Q for res t HS IX
        proof (cases "res = Result 1")
          case True
          show ?thesis unfolding True apply runs_to_vcg using Q True sv u uc sostep_simp_step[OF r Q(1)] by auto
        next
          case False
          then have r0: "res = Result 0" and h: "HS = s_eheap ss" using Q(5) by auto
          show ?thesis unfolding r0
            apply simp
            apply runs_to_vcg
            apply (rule solver_fail'_sfailed_vcg[OF Q(2)])
            apply runs_to_vcg
            using Q sv u uc sostep_simp_step[OF r Q(1)] by (auto simp: sfailed_def intro: simp_step_trans)
        qed
        done
    qed
    subgoal premises P using C[OF P(1)] by simp
    subgoal premises P using C[OF P(1)] by simp
    subgoal premises P using C[OF P(1)] by simp
    subgoal premises P
    proof -
      have sv: "svar_ok ss v" and u: "s_use_simp ss" and inh: "v ∉ set (s_eheap ss)" using P us by auto
      have v0: "0 ≤ v" and vn: "v < int (nv (sb ss))" using sv by (auto simp: svar_ok_def)
      have uc: "ueh_cond ss v" using P(4-) C[OF sv] by (simp add: ueh_cond_def)
      show ?thesis
        apply (rule ms_heap_update'_svcg[OF r sd vb ed v0 L(3) _ L(2) vn])
        subgoal using L(1) by simp
        subgoal premises Q for res t HS IX
        proof (cases "res = Result 1")
          case True
          show ?thesis unfolding True apply runs_to_vcg using Q True sv u uc sostep_simp_step[OF r Q(1)] by auto
        next
          case False
          then have r0: "res = Result 0" and h: "HS = s_eheap ss" using Q(5) by auto
          show ?thesis unfolding r0
            apply simp
            apply runs_to_vcg
            apply (rule solver_fail'_sfailed_vcg[OF Q(2)])
            apply runs_to_vcg
            using Q sv u uc sostep_simp_step[OF r Q(1)] by (auto simp: sfailed_def intro: simp_step_trans)
        qed
        done
    qed
    subgoal premises P
    proof -
      have sv: "svar_ok ss v" using P by simp
      have "¬ ueh_cond ss v" using P(3,4) C[OF sv] by (auto simp: ueh_cond_def)
      then show ?thesis using r L(2) by auto
    qed
    subgoal premises P using P us by simp
    subgoal premises P by (rule sr.simp_rep_valid[OF sfailed_simp_rep[OF P(2)]])
    subgoal premises P
      apply (rule solver_fail'_after_sfailed[OF P(2)])
      using P by simp
    done
qed

section ‹‹ms_simp_remove_clause››

subsection ‹The effect of the occurrence loop›

text ‹One iteration for literal ‹l›: ‹n_occ[l]› is decremented, the
  elimination heap changes (its contents are a heuristic), and the
  occurrence list of ‹l›'s variable is smudged unless already dirty.›
definition rml_step :: "int ⇒ nat ⇒ sst ⇒ sst ⇒ bool" where
  "rml_step l n ss ss' ⟷ (∃HS IX. length IX ≤ n ∧
     (let s1 = ss⦇s_nocc := (s_nocc ss)[nat l := s_nocc ss ! nat l - 1], s_eheap := HS, s_eix := IX⦈ in
      ss' = (if snd (s_occ ss ! lit_var l) then s1 else smudge_eff s1 (lit_var l))))"

fun rml :: "int list ⇒ nat ⇒ sst ⇒ sst ⇒ bool" where
  "rml [] n ss ss' ⟷ ss' = ss"
| "rml (l # L) n ss ss' ⟷ (∃s1. rml_step l n ss s1 ∧ rml L n s1 ss')"

lemma rml_snoc: "rml (L @ [l]) n ss ss' ⟷ (∃s1. rml L n ss s1 ∧ rml_step l n s1 ss')"
  by (induct L arbitrary: ss) auto

definition rml_ok :: "int list ⇒ nat ⇒ sst ⇒ sst ⇒ bool" where
  "rml_ok L n ss ss' ⟷ (∃N OC D HS IX.
     ss' = ss⦇s_nocc := N, s_occ := OC, s_dirty_occ := D, s_eheap := HS, s_eix := IX⦈ ∧
     length N = length (s_nocc ss) ∧ length OC = length (s_occ ss) ∧
     (∀v<length OC. fst (OC ! v) = fst (s_occ ss ! v) ∧ snd (OC ! v) = (snd (s_occ ss ! v) ∨ v ∈ lit_var ` set L)) ∧
     set (s_dirty_occ ss) ⊆ set D ∧ set D ⊆ set (s_dirty_occ ss) ∪ int ` lit_var ` set L ∧
     ((∀v<length (s_occ ss). snd (s_occ ss ! v) ⟶ int v ∈ set (s_dirty_occ ss)) ⟶
      (∀v<length OC. snd (OC ! v) ⟶ int v ∈ set D)) ∧
     (L = [] ⟶ IX = s_eix ss) ∧ (L ≠ [] ⟶ length IX ≤ n))"

lemma rml_ok_nil: "rml_ok [] n ss ss"
  unfolding rml_ok_def
  by (rule exI[of _ "s_nocc ss"], rule exI[of _ "s_occ ss"], rule exI[of _ "s_dirty_occ ss"],
      rule exI[of _ "s_eheap ss"], rule exI[of _ "s_eix ss"]) simp

lemma rml_step_ok:
  assumes st: "rml_step l n ss1 ss2" and ok: "rml_ok L n ss ss1" and lv: "lit_var l < length (s_occ ss)"
  shows "rml_ok (L @ [l]) n ss ss2"
proof -
  obtain N OC D HS IX where e: "ss1 = ss⦇s_nocc := N, s_occ := OC, s_dirty_occ := D, s_eheap := HS, s_eix := IX⦈"
    and P: "length N = length (s_nocc ss)" "length OC = length (s_occ ss)"
      "∀v<length OC. fst (OC ! v) = fst (s_occ ss ! v) ∧ snd (OC ! v) = (snd (s_occ ss ! v) ∨ v ∈ lit_var ` set L)"
      "set (s_dirty_occ ss) ⊆ set D" "set D ⊆ set (s_dirty_occ ss) ∪ int ` lit_var ` set L"
      "(∀v<length (s_occ ss). snd (s_occ ss ! v) ⟶ int v ∈ set (s_dirty_occ ss)) ⟶
       (∀v<length OC. snd (OC ! v) ⟶ int v ∈ set D)"
    using ok unfolding rml_ok_def by blast
  obtain HS' IX' where ix: "length IX' ≤ n"
    and e2: "ss2 = (if snd (s_occ ss1 ! lit_var l)
                    then ss1⦇s_nocc := (s_nocc ss1)[nat l := s_nocc ss1 ! nat l - 1], s_eheap := HS', s_eix := IX'⦈
                    else smudge_eff (ss1⦇s_nocc := (s_nocc ss1)[nat l := s_nocc ss1 ! nat l - 1], s_eheap := HS', s_eix := IX'⦈) (lit_var l))"
    using st unfolding rml_step_def Let_def by blast
  let ?v = "lit_var l"
  have lv': "?v < length OC" using lv P(2) by simp
  show ?thesis
  proof (cases "snd (OC ! ?v)")
    case True
    have "ss2 = ss⦇s_nocc := N[nat l := N ! nat l - 1], s_occ := OC, s_dirty_occ := D, s_eheap := HS', s_eix := IX'⦈"
      using e2 e True by (simp add: Let_def)
    moreover have "∀v<length OC. snd (OC ! v) = (snd (s_occ ss ! v) ∨ v ∈ lit_var ` set (L @ [l]))"
      using P(3) True by auto
    moreover have "(∀v<length (s_occ ss). snd (s_occ ss ! v) ⟶ int v ∈ set (s_dirty_occ ss)) ⟶
       (∀v<length OC. snd (OC ! v) ⟶ int v ∈ set D)" by (rule P(6))
    ultimately show ?thesis unfolding rml_ok_def using P ix by (intro exI) auto
  next
    case False
    let ?OC = "OC[?v := (fst (OC ! ?v), True)]"
    have "ss2 = ss⦇s_nocc := N[nat l := N ! nat l - 1], s_occ := ?OC, s_dirty_occ := D @ [int ?v], s_eheap := HS', s_eix := IX'⦈"
      using e2 e False by (simp add: Let_def smudge_eff_def)
    moreover have "∀v<length ?OC. fst (?OC ! v) = fst (s_occ ss ! v) ∧ snd (?OC ! v) = (snd (s_occ ss ! v) ∨ v ∈ lit_var ` set (L @ [l]))"
      using P(3) lv' by (auto simp: nth_list_update)
    moreover have "(∀v<length (s_occ ss). snd (s_occ ss ! v) ⟶ int v ∈ set (s_dirty_occ ss)) ⟶
       (∀v<length ?OC. snd (?OC ! v) ⟶ int v ∈ set (D @ [int ?v]))"
    proof (intro impI allI)
      fix v assume H: "∀v<length (s_occ ss). snd (s_occ ss ! v) ⟶ int v ∈ set (s_dirty_occ ss)"
        and v: "v < length ?OC" "snd (?OC ! v)"
      show "int v ∈ set (D @ [int ?v])"
      proof (cases "v = ?v")
        case True then show ?thesis by simp
      next
        case False then have "snd (OC ! v)" using v by simp
        then show ?thesis using P(6) H v P(2) by simp
      qed
    qed
    ultimately show ?thesis unfolding rml_ok_def using P ix lv' by (intro exI) auto
  qed
qed

lemma rml_ok:
  "rml L n ss ss' ⟹ ∀l∈set L. lit_var l < length (s_occ ss) ⟹ rml_ok L n ss ss'"
proof (induct L arbitrary: ss' rule: rev_induct)
  case Nil then show ?case using rml_ok_nil by simp
next
  case (snoc l L)
  obtain s1 where a: "rml L n ss s1" "rml_step l n s1 ss'" using snoc(2) rml_snoc by blast
  show ?case by (rule rml_step_ok[OF a(2) snoc(1)[OF a(1)]]) (use snoc(3) in simp_all)
qed

subsection ‹C-level helpers›

lemma ms_simp_smudge'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_simp_smudge' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_simp_smudge'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_simp_smudge'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_simp_smudge' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_simp_smudge'_sk]) auto

lemma ms_simp_remove_clause'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_simp_remove_clause' x1 x2 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_simp_remove_clause'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_simp_remove_clause'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_simp_remove_clause' x1 x2 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_simp_remove_clause'_sk]) auto

lemma sdisj_w32'[simp]: "sdisj q (heap_w32_update f u) = sdisj q u"
  by (simp add: sdisj_def)

lemma w32_upd_dec: "heap_w32_update (λa. a(x := a x - 1)) u = heap_w32_update (λh. h(x := heap_w32 u x - 1)) u"
  by simp

lemma SDead_Dead: "sr.SDead t q ⟹ Dead t (bp q)"
  unfolding sr.SDead_def using sr.simp_rep_base by (blast intro: DeadI)

lemma sint_minus1: "- 2147483648 < sint (w::32 word) ⟹ sint (w - 1) = sint w - 1"
  using sint_lt[of w] by (simp add: sint_word_ariths signed_take_bit_int_eq_self)

subsection ‹The specification›

lemma hooks_remove_eff[simp]: "hooks (remove_eff cs r) = hooks cs"
  by (simp add: remove_eff_def detach_eff_def Let_def)

text ‹The final base call, lifted to the simplifier.›
lemma srm_tail:
  assumes ru: "sr.simp_rep u q ss1" and sdu: "sdisj q u"
    and w: "swf H R X Z (sb ss1)" and xc: "x ∈ set (cls (sb ss1))" and xR: "x ∉ R"
    and lk: "locked (sb ss1) x ⟹ lv (sb ss1) (lit_var (clits (sb ss1) x ! 0)) = 0"
    and Q1: "⋀t. simp_step q u t ⟹ sr.simp_rep t q (ss1⦇sb := remove_eff (sb ss1) x⦈) ⟹
               swf H (insert x R) X Z (remove_eff (sb ss1) x) ⟹ α (remove_eff (sb ss1) x) = α (sb ss1) ⟹
               Q (Result 1) t"
    and Q0: "⋀t. Dead t (bp q) ⟹ Q (Result 0) t"
  shows "ms_solver_remove_clause' (bp q) x ∙ u ⦃Q⦄"
proof -
  note rb = sr.simp_rep_base[OF ru]
  show ?thesis
    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_solver_remove_clause'_sk[OF sskeep_refl[OF sdu]]
                                                                ms_solver_remove_clause'_swf[OF rb w xc xR lk]]])
    subgoal by assumption
    apply (elim conjE disjE)
    subgoal premises p for res t
    proof -
      have "sr.simp_rep t q (ss1⦇sb := remove_eff (sb ss1) x⦈) ∧ simp_step q u t"
        by (rule simp_rep_sstep[OF ru p(2) p(4) sskeep_ssded[OF p(1)]]) simp
      then show ?thesis using p Q1 by simp
    qed
    subgoal using Q0 by simp
    done
qed

lemma rml_step_I:
  "length IX ≤ n ⟹ rml_step l n ss
     (if snd (s_occ ss ! lit_var l)
      then ss⦇s_nocc := (s_nocc ss)[nat l := s_nocc ss ! nat l - 1], s_eheap := HS, s_eix := IX⦈
      else smudge_eff (ss⦇s_nocc := (s_nocc ss)[nat l := s_nocc ss ! nat l - 1], s_eheap := HS, s_eix := IX⦈) (lit_var l))"
  unfolding rml_step_def Let_def by blast

lemma ms_simp_remove_clause'_spec:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and ed: "elim_fn_distinct"
    and w: "swf H R X Z (sb ss)" and xc: "x ∈ set (cls (sb ss))" and xR: "x ∉ R"
    and lk: "locked (sb ss) x ⟹ lv (sb ss) (lit_var (clits (sb ss) x ! 0)) = 0"
    and L: "length (s_nocc ss) = 2 * nv (sb ss)" "length (s_eix ss) ≤ nv (sb ss)"
    and O: "s_use_simp ss ⟹ length (s_occ ss) = nv (sb ss) ∧ nv (sb ss) ≤ length (s_frozen ss) ∧
                            nv (sb ss) ≤ length (s_elim ss)"
  shows "ms_simp_remove_clause' q x ∙ s ⦃λres t.
     (res = Result 1 ∧ simp_step q s t ∧
      (∃ss1. (if s_use_simp ss then rml (clits (sb ss) x) (nv (sb ss)) ss ss1 else ss1 = ss) ∧
             sr.simp_rep t q (ss1⦇sb := remove_eff (sb ss) x⦈) ∧
             swf H (insert x R) X Z (remove_eff (sb ss) x) ∧ α (remove_eff (sb ss) x) = α (sb ss))) ∨
     (res = Result 0 ∧ Dead t (bp q))⦄"
proof -
  let ?cs = "sb ss" and ?A = "ar (sb ss)"
  let ?LL = "clits (sb ss) x"
  note W = swfD[OF w]
  have nf: "¬ failed ?cs" using W(1) by (simp add: W0_def)
  have nv31: "nv ?cs < 2^31" using W(1) by (simp add: W0_def ms_int_max_def)
  have nv30: "nv ?cs < 2^30" using W(1) by (simp add: W0_def ms_int_max_def)
  have xdb: "x ∈ db_refs ?cs" using xc by (simp add: db_refs_def)
  note C = SW5_clause[OF W(6) xdb xR]
  have aw: "arena_wf' ?A" by (rule SW5_arena[OF W(6)])
  note rb = sr.simp_rep_base[OF r]
  define cp where "cp = cpt s (sar (bp q)) ?A x"
  note CP = clause_ptr_w2[OF rb aw C(2), folded cp_def]
  have lv: "∀l∈set ?LL. valid_lit (nv ?cs) l" by (rule C(5))
  have nn: "∀l∈set (c_lits (aclause ?A x)). 0 ≤ l" using lv by (simp add: clits_def cl_def valid_lit_def)
  have cfp: "clause_fp s cp ⊆ sfp s (bp q)"
    using arena_mclause_w2[OF r aw C(2) nn] CP(2) cblk_sfp unfolding mclause_def cp_def by blast
  have fl: "(failed_C (heap_MsSolver_C s (bp q)) ≠ 0) = False" using simp_rep_failed[OF r] nf by simp
  define RI where "RI i u ⟷ unat i ≤ length ?LL ∧ sdisj q u ∧
     (∃ssi. sr.simp_rep u q ssi ∧ sostep q s u ∧ rml (take (unat i) ?LL) (nv ?cs) ss ssi)"
    for i :: "64 word" and u
  have gc: "ms_arena_get_const' (PTR(MsArena_C) &(q→[''base_C'', ''arena_C''])) x s = Some cp"
    using get_const_w2[OF r aw] C(2) unfolding cp_def base_arena_ptr by simp
  show ?thesis
    unfolding ms_simp_remove_clause'_def
    supply gc[simp] CP(2)[simp] fl[simp]
    apply runs_to_vcg
    subgoal by (rule sr.simp_rep_valid[OF r])
    subgoal by (rule solver_rep_valid[OF rb])
    subgoal by (rule CP(3))
    defer
    subgoal premises P
      apply (rule srm_tail[OF r sd w xc xR])
      subgoal by (rule lk)
      subgoal for t
        apply runs_to_vcg
        using P simp_rep_use_simp[OF r] by auto
      subgoal by runs_to_vcg simp
      done
    subgoal premises P
      apply (rule runs_to_whileLoop_exn[where R="measure (λ(i, u). length ?LL - unat i)" and
              I="λr u. (∀i. r = Result i ⟶ RI i u) ∧ (∀e. r = Exn e ⟶ e = 0 ∧ Dead u (bp q))"])
      subgoal by simp
      subgoal using sd r by (simp add: RI_def)
      subgoal premises E for i u
      proof -
        obtain ssi where ru: "sr.simp_rep u q ssi" and so: "sostep q s u"
          and rm: "rml (take (unat i) ?LL) (nv ?cs) ss ssi" and sdu: "sdisj q u" and il: "unat i ≤ length ?LL"
          using E(2) unfolding RI_def by auto
        have cr: "clause_rep u cp (cl ?cs x)" by (rule sostep_clause[OF r so CP(1) cfp])
        have ls: "unat (lsize u cp) = length ?LL" using clause_cells(1)[OF cr] by (simp add: clits_def)
        have ie: "unat i = length ?LL" using E(1) il ls by (simp add: word_less_nat_alt)
        have us: "s_use_simp ss" using P simp_rep_use_simp[OF r] by simp
        have lvo: "∀l∈set (take (unat i) ?LL). lit_var l < length (s_occ ss)"
          using lv O[OF us] by (auto simp: valid_lit_def dest: in_set_takeD)
        have bs: "sb ssi = sb ss" using rml_ok[OF rm lvo] by (auto simp: rml_ok_def)
        have rm': "rml ?LL (nv ?cs) ss ssi" using rm ie by simp
        show ?thesis
          apply simp
          apply runs_to_vcg
          apply (rule srm_tail[OF ru sdu, where H=H and R=R and X=X and Z=Z])
          subgoal using w bs by simp
          subgoal using xc bs by simp
          subgoal by (rule xR)
          subgoal using lk bs by simp
          subgoal for t
            apply runs_to_vcg
            using bs rm' us so sostep_simp_step[OF r so] by (auto intro!: exI[of _ ssi] intro: simp_step_trans)
          subgoal by runs_to_vcg simp
          done
      qed
      subgoal for e u by runs_to_vcg auto
      subgoal premises B for i u
      proof -
        have RI: "RI i u" using B(2) by simp
        obtain ssi where ru: "sr.simp_rep u q ssi" and so: "sostep q s u"
          and rm: "rml (take (unat i) ?LL) (nv ?cs) ss ssi" and sdu: "sdisj q u" and il: "unat i ≤ length ?LL"
          using RI unfolding RI_def by blast
        have us: "s_use_simp ss" using P simp_rep_use_simp[OF r] by simp
        note Oc = O[OF us]
        have cr: "clause_rep u cp (cl ?cs x)" by (rule sostep_clause[OF r so CP(1) cfp])
        have ls: "unat (lsize u cp) = length ?LL" using clause_cells(1)[OF cr] by (simp add: clits_def)
        have ilt: "unat i < length ?LL" using B(1) ls by (simp add: word_less_nat_alt)
        define l where "l = ?LL ! unat i"
        have vl: "valid_lit (nv ?cs) l" using lv ilt by (simp add: l_def)
        note CR = clause_cell_read[OF cr, of i, folded clits_def, OF ilt, folded l_def]
        have lvo: "∀l∈set (take (unat i) ?LL). lit_var l < length (s_occ ss)"
          using lv Oc by (auto simp: valid_lit_def dest: in_set_takeD)
        obtain N OC D HS IX where ei: "ssi = ss⦇s_nocc := N, s_occ := OC, s_dirty_occ := D, s_eheap := HS, s_eix := IX⦈"
          and lN: "length N = length (s_nocc ss)" and lOC: "length OC = length (s_occ ss)"
          and IXc: "take (unat i) ?LL = [] ⟶ IX = s_eix ss" "take (unat i) ?LL ≠ [] ⟶ length IX ≤ nv ?cs"
          using rml_ok[OF rm lvo] unfolding rml_ok_def by (elim exE conjE) (rule that, assumption+)
        have lIX: "length IX ≤ nv ?cs" using IXc L(2) by (cases "take (unat i) ?LL = []") simp_all
        have l0a: "0 ≤ l" "nat l < 2 * nv ?cs" using valid_lit_idx[OF vl] by linarith+
        have e1: "int (nat l) < int (2 * nv ?cs)" using l0a(2) by (simp only: of_nat_less_iff)
        have e2: "int (nv ?cs) < 2^30" using nv30 by simp
        have l0: "0 ≤ l" "nat l < 2 * nv ?cs" "l < 2^31" using l0a e1 e2 by simp_all
        have rN: "s_nocc ssi = N" using ei by simp
        have NL: "unat (MsIntVec_C.size_C (heap_MsIntVec_C u (enocc q))) = 2 * nv ?cs"
          using simp_rep_sivec_len[OF ru, of SNocc] rN lN L(1) by simp
        have nlN: "nat l < length N" using lN L(1) l0 by simp
        have irN: "irange N" using sr.simp_rep_ivec[OF ru, of SNocc] rN by (simp add: irep_def)
        have NC: "IS_VALID(32 word) u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (enocc q)) +⇩p l)) ∧
                  heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (enocc q)) +⇩p l)) =
                    word_of_int (N ! nat l)"
          using simp_rep_scell[OF ru l0(1), of SNocc] rN nlN by simp
        have NCs: "sint (heap_w32 u (PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (enocc q)) +⇩p l))) =
                    N ! nat l" using NC irange_sint[OF irN nlN] by simp
        have szt: "(MsIntVec_C.size_C (heap_MsIntVec_C u (enocc q)) ≤ SCAST(32 signed → 64) (word_of_int l)) = False"
          using size_le_scast_s[OF l0(1,3), of "MsIntVec_C.size_C (heap_MsIntVec_C u (enocc q))"] NL l0(2) by simp
        have sdv: "l sdiv 2 = int (lit_var l)" using l0(1) by (simp add: sdiv2_nonneg lit_var_def)
        show ?thesis
          supply CR[THEN conjunct1, simp] CR[THEN conjunct2, THEN conjunct1, simp] NC[THEN conjunct1, simp]
            NCs[simp] szt[simp] sdv[simp] clause_rep_valid[OF cr, simp] sr.simp_rep_valid[OF ru, simp]
          apply runs_to_vcg
          subgoal by (simp add: INT_MAX_def)
          subgoal using vl nv30 by (simp add: valid_lit_def INT_MAX_def)
          subgoal
            apply (rule solver_fail'_sfailed_vcg[OF ru])
            apply runs_to_vcg
            using SDead_Dead by (auto simp: sfailed_def)
          subgoal
            apply (rule solver_fail'_sfailed_vcg[OF ru])
            apply runs_to_vcg
            using SDead_Dead by (auto simp: sfailed_def)
          subgoal using irN nlN by (auto simp: irange_def INT_MAX_def)
          subgoal using irN nth_mem[OF nlN] by (fastforce simp: irange_def INT_MAX_def)
          subgoal premises G
          proof -
            let ?p = "PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C u (enocc q)) +⇩p l)"
            let ?u1 = "heap_w32_update (λh. h(?p := heap_w32 u ?p - 1)) u"
            let ?v = "lit_var l"
            have pos: "0 < N ! nat l" using G by auto
            have nlN': "nat l < length (s_nocc ssi)" using rN nlN by simp
            note NW = simp_rep_nocc_write_so[OF ru l0(1) nlN', of "heap_w32 u ?p - 1"]
            have sw: "sint (heap_w32 u ?p - 1) = N ! nat l - 1" using sint_minus1[of "heap_w32 u ?p"] NCs pos by simp
            define ss1 where "ss1 = ssi⦇s_nocc := N[nat l := N ! nat l - 1]⦈"
            have r1: "sr.simp_rep ?u1 q ss1" and so1: "sostep q u ?u1" using NW sw rN unfolding ss1_def by auto
            have sd1: "sdisj q ?u1" using sdu by simp
            have vb: "int ?v < 2^31" using vl nv30 by (simp add: valid_lit_def)
            have b1: "sb ss1 = sb ss" using ei by (simp add: ss1_def)
            have L1: "length (s_nocc ss1) = 2 * nv (sb ss1)" using lN L(1) ei b1 by (simp add: ss1_def)
            have L2: "length (s_eix ss1) ≤ nv (sb ss1)" using lIX ei b1 by (simp add: ss1_def)
            have L3: "nv (sb ss1) < 2^31" using nv31 b1 by simp
            have sv1: "svar_ok ss1 (int ?v)" using b1 nf vl Oc ei by (simp add: ss1_def svar_ok_def valid_lit_def)
            have us1: "s_use_simp ss1" using us ei by (simp add: ss1_def)
            have i1: "unat (i + 1) = Suc (unat i)"
              by (rule unat_Suc2) (use B(1) word_order.extremum[of "lsize u cp"] in ‹auto›)
            have tk: "take (Suc (unat i)) ?LL = take (unat i) ?LL @ [l]"
              using ilt by (simp add: take_Suc_conv_app_nth l_def)
            show ?thesis
              unfolding w32_upd_dec
              apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_simp_update_elim_heap'_sk[OF sskeep_refl[OF sd1]]
                                             ms_simp_update_elim_heap'_spec[OF r1 sd1 vb ed L1 L2 L3]]])
              subgoal premises H for res t
              proof -
                have sk: "sskeep q ?u1 t" using H by simp
                obtain HS IX where lx: "length IX ≤ nv (sb ss1)" and
                  C: "(res = Result 1 ∧ sostep q ?u1 t ∧ sr.simp_rep t q (ss1⦇s_eheap := HS, s_eix := IX⦈)) ∨
                      (res = Result 0 ∧ sr.SDead t q)"
                  using H sv1 us1 by (auto simp: sfailed_def)
                from C show ?thesis
                proof (elim disjE conjE)
                  assume a: "res = Result 0" "sr.SDead t q"
                  show ?thesis unfolding a(1) apply simp apply runs_to_vcg using SDead_Dead[OF a(2)] by simp
                next
                  assume a: "res = Result 1" "sostep q ?u1 t" "sr.simp_rep t q (ss1⦇s_eheap := HS, s_eix := IX⦈)"
                  define ss2 where "ss2 = ss1⦇s_eheap := HS, s_eix := IX⦈"
                  have r2: "sr.simp_rep t q ss2" using a(3) by (simp add: ss2_def)
                  have sd2: "sdisj q t" by (rule sskeep_sdisj[OF sk])
                  have sv2: "svar_ok ss2 (int ?v)" "nat (int ?v) < length (s_occ ss2)"
                    using sv1 Oc lOC ei vl by (simp_all add: ss2_def ss1_def svar_ok_def valid_lit_def)
                  have dd: "snd (s_occ ss2 ! ?v) = snd (s_occ ssi ! ?v)" by (simp add: ss2_def ss1_def)
                  have e2: "ss2 = ssi⦇s_nocc := (s_nocc ssi)[nat l := s_nocc ssi ! nat l - 1], s_eheap := HS, s_eix := IX⦈"
                    using rN by (simp add: ss2_def ss1_def)
                  have so2: "sostep q s t" using sostep_trans[OF sostep_trans[OF so so1] a(2)] .
                  have RIok: "RI (i + 1) t2" if "sdisj q t2" "sr.simp_rep t2 q ss3" "sostep q t t2"
                    "ss3 = (if snd (s_occ ssi ! ?v) then ss2 else smudge_eff ss2 ?v)" for t2 ss3
                  proof -
                    have "rml_step l (nv ?cs) ssi ss3" unfolding that(4) e2 by (rule rml_step_I[OF lx[unfolded b1]])
                    then have "rml (take (unat (i + 1)) ?LL) (nv ?cs) ss ss3" using rm i1 tk rml_snoc by auto
                    then show ?thesis unfolding RI_def using that(1-3) i1 ilt sostep_trans[OF so2 that(3)] by auto
                  qed
                  have ms: "((i + 1, t2), i, u) ∈ measure (λ(i, u). length ?LL - unat i)" for t2
                    using i1 ilt by simp
                  show ?thesis
                    unfolding a(1)
                    apply simp
                    apply runs_to_vcg
                    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_simp_smudge'_sk[OF sskeep_refl[OF sd2]]
                                                   ms_simp_smudge'_so[OF r2 vb]]])
                    subgoal premises S for res2 t2
                    proof -
                      have sd3: "sdisj q t2" using S sskeep_sdisj by blast
                      show ?thesis
                      proof (cases "snd (s_occ ss2 ! ?v)")
                        case True
                        then have "res2 = Result 1" "t2 = t" using S sv2 by auto
                        then show ?thesis apply simp apply runs_to_vcg
                          using RIok[of t ss2] sd2 r2 True dd ms clause_rep_valid[OF sostep_clause[OF r so2 CP(1) cfp]] by auto
                      next
                        case False
                        then have "(res2 = Result 1 ∧ sostep q t t2 ∧ sr.simp_rep t2 q (smudge_eff ss2 ?v)) ∨
                                   (res2 = Result 0 ∧ sr.SDead t2 q)" using S sv2 by auto
                        then show ?thesis
                        proof (elim disjE conjE)
                          assume b: "res2 = Result 1" "sostep q t t2" "sr.simp_rep t2 q (smudge_eff ss2 ?v)"
                          have so3: "sostep q s t2" by (rule sostep_trans[OF so2 b(2)])
                          show ?thesis unfolding b(1) apply simp apply runs_to_vcg
                            using RIok[of t2 "smudge_eff ss2 ?v"] sd3 b False dd ms
                              clause_rep_valid[OF sostep_clause[OF r so3 CP(1) cfp]] by auto
                        next
                          assume b: "res2 = Result 0" "sr.SDead t2 q"
                          show ?thesis unfolding b(1) apply simp apply runs_to_vcg using SDead_Dead[OF b(2)] by simp
                        qed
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
    done
qed

subsection ‹The invariant across a removal (subsumption step)›

lemma slive_remove:
  assumes aw: "arena_wf' (ar (sb S))" and xa: "x ∈ arefs (ar (sb S))" and e: "sb S' = remove_eff (sb S) x"
  shows "slive S' u ⟷ slive S u ∧ u ≠ x"
proof -
  note RA = remove_alive_w2[OF aw xa]
  have "alive (ar (sb S)) u ⟹ u ∈ arefs (ar (sb S))" by (simp add: alive_def)
  then show ?thesis using RA(2,3)[of u] by (auto simp: slive_def e)
qed

lemma scur_remove:
  assumes aw: "arena_wf' (ar (sb S))" and xa: "x ∈ arefs (ar (sb S))" and e: "sb S' = remove_eff (sb S) x"
  shows "set (scur S') ⊆ set (scur S)" "∀C∈set (scur S). C ∈ set (scur S') ∨ C = clits (sb S) x"
proof -
  note L = slive_remove[OF aw xa e]
  have c: "clits (sb S') = clits (sb S)" "cls (sb S') = cls (sb S)" "α (sb S') = α (sb S)" by (simp_all add: e)
  show "set (scur S') ⊆ set (scur S)" unfolding scur_def c using L by auto
  show "∀C∈set (scur S). C ∈ set (scur S') ∨ C = clits (sb S) x" unfolding scur_def c using L by auto
qed

lemma simp_wf_occ_remove:
  assumes w: "simp_wf_occ H F R X Z ss" and us: "s_use_simp ss"
    and xc: "x ∈ set (cls (sb ss))" and xR: "x ∉ R"
    and rm: "rml (clits (sb ss) x) (nv (sb ss)) ss ss1"
    and w': "swf H (insert x R) X Z (remove_eff (sb ss) x)"
    and sub: "∃D∈set (scur (ss1⦇sb := remove_eff (sb ss) x⦈)). set D ⊆ set (clits (sb ss) x)"
  shows "simp_wf_occ H F (insert x R) X Z (ss1⦇sb := remove_eff (sb ss) x⦈)"
proof -
  let ?cs = "sb ss" and ?S = "ss1⦇sb := remove_eff (sb ss) x⦈"
  note SW = simp_wf_occD[OF w]
  note W = swfD[OF SW(2)]
  have xdb: "x ∈ db_refs ?cs" using xc by (simp add: db_refs_def)
  note C = SW5_clause[OF W(6) xdb xR]
  have aw: "arena_wf' (ar ?cs)" by (rule SW5_arena[OF W(6)])
  have oi: "occ_inv ss" and oe: "occ_ext X ss" using SW(3,4) us by simp_all
  note O = occ_okD[OF oi[unfolded occ_inv_def]]
  have lo: "length (s_occ ss) = nv ?cs" by (rule O(1))
  have lvo: "∀l∈set (clits ?cs x). lit_var l < length (s_occ ss)" using C(5) lo by (simp add: valid_lit_def)
  obtain N OC D HS IX where e1: "ss1 = ss⦇s_nocc := N, s_occ := OC, s_dirty_occ := D, s_eheap := HS, s_eix := IX⦈"
    and P: "length N = length (s_nocc ss)" "length OC = length (s_occ ss)"
      "∀v<length OC. fst (OC ! v) = fst (s_occ ss ! v) ∧ snd (OC ! v) = (snd (s_occ ss ! v) ∨ v ∈ lit_var ` set (clits ?cs x))"
      "set (s_dirty_occ ss) ⊆ set D" "set D ⊆ set (s_dirty_occ ss) ∪ int ` lit_var ` set (clits ?cs x)"
      "(∀v<length (s_occ ss). snd (s_occ ss ! v) ⟶ int v ∈ set (s_dirty_occ ss)) ⟶
       (∀v<length OC. snd (OC ! v) ⟶ int v ∈ set D)"
    using rml_ok[OF rm lvo] unfolding rml_ok_def by (elim exE conjE) (rule that, assumption+)
  have eS: "?S = ss⦇sb := remove_eff ?cs x, s_nocc := N, s_occ := OC, s_dirty_occ := D, s_eheap := HS, s_eix := IX⦈"
    using e1 by simp
  have bS: "sb ?S = remove_eff ?cs x" by simp
  note SL = slive_remove[OF aw C(2) bS]
  note SC = scur_remove[OF aw C(2) bS]
  note RA = remove_alive_w2[OF aw C(2)]
  have sv: "vE (sv ?S) = vE (sv ss)" "velim (sv ?S) = velim (sv ss)" "vn (sv ?S) = vn (sv ss)"
    "vfroz (sv ?S) = vfroz (sv ss)" "vdec (sv ?S) = vdec (sv ss)"
    using eS by (simp_all add: sv_def selim_def sfroz_def sdec_def)
  have si: "simp_inv F ss" by (rule simp_wfD(2)[OF SW(1)])
  have linv': "linv F (sv ?S)" if okS: "ok (sb ?S)"
  proof -
    have l0: "linv F (sv ss)" using si okS by (simp add: simp_inv_def)
    note LD = linvD[OF l0]
    have fr: "Simp_Steps.vframe (sv ss) (sv ?S)" using sv LD(6) by (auto simp: Simp_Steps.vframe_def)
    have cs: "set (vcur (sv ?S)) ⊆ set (vcur (sv ss))" using SC(1) by (simp add: sv_def)
    have cov: "∀C∈set (vcur (sv ss)). ∃D∈set (vcur (sv ?S)). set D ⊆ set C"
    proof
      fix C assume "C ∈ set (vcur (sv ss))"
      then have "C ∈ set (scur ss)" by (simp add: sv_def)
      then have "C ∈ set (scur ?S) ∨ C = clits ?cs x" using SC(2) by blast
      then show "∃D∈set (vcur (sv ?S)). set D ⊆ set C"
      proof
        assume "C ∈ set (scur ?S)" then show ?thesis by (auto simp: sv_def)
      next
        assume "C = clits ?cs x" then show ?thesis using sub by (simp add: sv_def)
      qed
    qed
    show ?thesis by (rule linv_subsume[OF l0 fr cs cov])
  qed
  have oo: "occ_ok (nv ?cs) OC (slive ?S) (clits ?cs) (arefs (ar ?cs)) D"
  proof (rule occ_remove[OF oi[unfolded occ_inv_def], where r=x])
    show "length OC = nv ?cs" using P(2) lo by simp
    show "∀v<nv ?cs. fst (OC ! v) = fst (s_occ ss ! v) ∧ (snd (s_occ ss ! v) ⟶ snd (OC ! v)) ∧
            (v ∈ lit_var ` set (clits ?cs x) ⟶ snd (OC ! v)) ∧ (snd (OC ! v) ⟶ int v ∈ set D)"
      using P(2,3) P(6) O(9) lo by auto
    show "∀u. slive ?S u ⟶ slive ss u ∧ clits ?cs u = clits ?cs u" using SL by simp
    show "∀u. slive ss u ∧ ¬ slive ?S u ⟶ u = x" using SL by simp
  qed simp
  have oi': "occ_inv ?S" using oo RA(1) eS by (simp add: occ_inv_def)
  have qo: "queue_ok ?S" using si us RA(1) eS by (simp add: simp_inv_def queue_ok_def)
  have si': "simp_inv F ?S"
    unfolding simp_inv_def using linv' si oi' qo eS by (simp add: simp_inv_def)
  have xf: "a_xfield (ar (sb ?S)) = a_xfield (ar ?cs)" by simp
  have sw': "simp_wf H F (insert x R) X Z ?S"
    using simp_wfD[OF SW(1)] w' si' xf eS by (simp add: simp_wf_def)
  have sl': "slen_ok ?S" using SW(5) eS by (simp add: slen_ok_def)
  have oe': "occ_ext X ?S"
  proof -
    have r: "occ_refs_ok X (set (lrn (sb ?S))) (s_occ ?S)"
      by (rule occ_refs_ok_sub[of X "set (lrn ?cs)" "s_occ ss"]) (use oe P(2,3) eS in ‹auto simp: occ_ext_def›)
    have d: "dirty_ok (nv (sb ?S)) (s_dirty_occ ?S)"
      using oe P(5) eS C(5) by (fastforce simp: occ_ext_def dirty_ok_def valid_lit_def)
    show ?thesis using r d oe eS by (simp add: occ_ext_def)
  qed
  show ?thesis using sw' sl' oe' by (simp add: simp_wf_occ_def)
qed

subsection ‹Corollaries with ‹sskeep››

corollary ms_simp_update_elim_heap'_spec_k:
  fixes inz :: lifted_globals
  assumes r: "sr.simp_rep s q ss" and k: "sskeep q inz s" and vb: "v < 2^31" and ed: "elim_fn_distinct"
    and L: "length (s_nocc ss) = 2 * nv (sb ss)" "length (s_eix ss) ≤ nv (sb ss)" "nv (sb ss) < 2^31"
  shows "ms_simp_update_elim_heap' q v ∙ s ⦃λres t. sskeep q inz t ∧
     (if svar_ok ss v ∧ s_use_simp ss then simp_step q s t ∧ (∃HS IX. length IX ≤ nv (sb ss) ∧
          ((res = Result 1 ∧ sostep q s t ∧ sr.simp_rep t q (ss⦇s_eheap := HS, s_eix := IX⦈) ∧
            (ueh_cond ss v ⟶ mset HS = mset (s_eheap ss) + ueh_ms ss v) ∧
            (¬ ueh_cond ss v ⟶ HS = s_eheap ss ∧ IX = s_eix ss)) ∨
           (res = Result 0 ∧ ueh_cond ss v ∧ sr.SDead t q ∧ sr.simp_rep t q (sfail (ss⦇s_eheap := HS, s_eix := IX⦈)))))
      else res = Result 0 ∧ sfailed q ss s t)⦄"
  by (rule runs_to_partial_runs_to_fuse[OF ms_simp_update_elim_heap'_sk[OF k]
        ms_simp_update_elim_heap'_spec[OF r sskeep_sdisj[OF k] vb ed L]])

corollary ms_simp_remove_clause'_spec_k:
  fixes inz :: lifted_globals
  assumes r: "sr.simp_rep s q ss" and k: "sskeep q inz s" and ed: "elim_fn_distinct"
    and w: "swf H R X Z (sb ss)" and xc: "x ∈ set (cls (sb ss))" and xR: "x ∉ R"
    and lk: "locked (sb ss) x ⟹ lv (sb ss) (lit_var (clits (sb ss) x ! 0)) = 0"
    and L: "length (s_nocc ss) = 2 * nv (sb ss)" "length (s_eix ss) ≤ nv (sb ss)"
    and O: "s_use_simp ss ⟹ length (s_occ ss) = nv (sb ss) ∧ nv (sb ss) ≤ length (s_frozen ss) ∧
                            nv (sb ss) ≤ length (s_elim ss)"
  shows "ms_simp_remove_clause' q x ∙ s ⦃λres t. sskeep q inz t ∧
     ((res = Result 1 ∧ simp_step q s t ∧
      (∃ss1. (if s_use_simp ss then rml (clits (sb ss) x) (nv (sb ss)) ss ss1 else ss1 = ss) ∧
             sr.simp_rep t q (ss1⦇sb := remove_eff (sb ss) x⦈) ∧
             swf H (insert x R) X Z (remove_eff (sb ss) x) ∧ α (remove_eff (sb ss) x) = α (sb ss))) ∨
     (res = Result 0 ∧ Dead t (bp q)))⦄"
  by (rule runs_to_partial_runs_to_fuse[OF ms_simp_remove_clause'_sk[OF k]
        ms_simp_remove_clause'_spec[OF r sskeep_sdisj[OF k] ed w xc xR lk L O]])

end
