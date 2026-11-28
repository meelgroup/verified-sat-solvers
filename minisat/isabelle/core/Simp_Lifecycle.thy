(* SIMP_PLAN WP5 Simp_Lifecycle: total runs_to specifications of the small
   simplifier-level functions of c/minisat_simp.c not covered elsewhere
   (ms_simp_set_frozen; release corollaries), over sr.simp_rep, keeping
   simp_wf_occ (core/Simp_Wf.thy). *)
theory Simp_Lifecycle
  imports SInput Simp_Clause
begin

section ‹‹sskeep››

lemma ms_simp_set_frozen'_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ ms_simp_set_frozen' x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding ms_simp_set_frozen'_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma ms_simp_set_frozen'_skv[skv]:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ (⋀r t. sskeep q ini t ⟹ Q r t) ⟹ ms_simp_set_frozen' x1 x2 x3 ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_simp_set_frozen'_sk]) auto

section ‹Writing a ‹frozen› cell›

lemma siget_frozen_other: "f ≠ SFrozen ⟹ siget f (ss⦇s_frozen := xs⦈) = siget f ss"
  by (cases f) simp_all

lemma simp_rep_frozen_write:
  fixes y :: "32 word"
  assumes r: "sr.simp_rep s q ss" and k: "0 ≤ k" "nat k < length (s_frozen ss)"
  defines "p ≡ PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (sivp q SFrozen)) +⇩p k)"
  defines "t ≡ heap_w32_update (λf. f(p := y)) s"
  shows "IS_VALID(32 word) s p ∧ sr.simp_rep t q (ss⦇s_frozen := (s_frozen ss)[nat k := sint y]⦈) ∧
         sostep q s t"
proof -
  let ?ss = "ss⦇s_frozen := (s_frozen ss)[nat k := sint y]⦈"
  have ir: "irep s (sivp q SFrozen) (s_frozen ss)" using sr.simp_rep_ivec[OF r, of SFrozen] by simp
  note W = irep_set_cell[OF ir k, of y, folded p_def t_def]
  have fr: "lframe (sr.scfp s q (SV SFrozen) ∪ {} ∪ {}) s t"
    using lframe_mono[OF conjunct1[OF conjunct2[OF conjunct2[OF conjunct2[OF W]]]]] W
    by (simp add: int.fp_def) blast
  have f: "sfresh s (sr.scfp s q (SV SFrozen)) {}" by (simp add: sfresh_def)
  have k1: "sr.simp_rep t q ?ss ∧ sr.ssfp t q ⊆ sr.ssfp s q ∪ {}"
  proof (rule sr.simp_rep_comp_step[where c="SV SFrozen" and X="{}", OF r fr f])
    show "sr.screp t q (SV SFrozen) ?ss" using W by simp
    show "sr.scfp t q (SV SFrozen) ⊆ sr.scfp s q (SV SFrozen) ∪ {}" using W by simp
    show "sr.screp u q c' ?ss = sr.screp u q c' ss" if "c' ≠ SV SFrozen" for c' u
      using that by (cases c') (auto simp: siget_frozen_other)
    show "simp_scalars x ?ss = simp_scalars x ss" for x by (simp add: simp_scalars_def)
    show "ssded q s t" by (simp add: t_def)
  qed simp_all
  have st: "sostep q s t" using comp_sostep[OF r conjunct1[OF k1] _ f] fr k1 by simp
  show ?thesis using W k1 st by simp
qed

section ‹‹ms_simp_set_frozen››

text ‹The effect of ‹solver->frozen.data[var] = frozen› (C line 116).›
definition sfrz_eff :: "sst ⇒ int ⇒ 8 word ⇒ sst" where
  "sfrz_eff ss v fz = ss⦇s_frozen := (s_frozen ss)[nat v := uint fz]⦈"

lemma sint_ucast_8_32: "sint (UCAST(8 → 32) (fz :: 8 word)) = uint fz"
proof -
  have a: "uint fz < 2^8" using uint_lt2p[of fz] by simp
  have b: "0 ≤ uint fz" by simp
  have "signed_take_bit 31 (uint fz) = uint fz"
  proof (rule signed_take_bit_int_eq_self)
    have "- (2 ^ 31) ≤ (0::int)" by simp
    then show "- (2 ^ 31) ≤ uint fz" using b by (rule order_trans)
    show "uint fz < 2 ^ 31" using a by simp
  qed
  then show ?thesis by (simp add: sint_uint uint_up_ucast)
qed

lemma ms_simp_set_frozen'_spec:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and vb: "v < 2^31" and ed: "elim_fn_distinct"
    and L: "s_use_simp ss ⟹ length (s_nocc ss) = 2 * nv (sb ss) ∧ length (s_eix ss) ≤ nv (sb ss) ∧
                            nv (sb ss) < 2^31"
  shows "ms_simp_set_frozen' q v fz ∙ s ⦃λres t.
     if svar_ok ss v then simp_step q s t ∧
       (if s_use_simp ss ∧ fz = 0 then
          ∃HS IX. length IX ≤ nv (sb ss) ∧
            ((res = Result 1 ∧ sr.simp_rep t q ((sfrz_eff ss v fz)⦇s_eheap := HS, s_eix := IX⦈) ∧
              (ueh_cond (sfrz_eff ss v fz) v ⟶ mset HS = mset (s_eheap ss) + ueh_ms ss v) ∧
              (¬ ueh_cond (sfrz_eff ss v fz) v ⟶ HS = s_eheap ss ∧ IX = s_eix ss)) ∨
             (res = Result 0 ∧ sr.SDead t q ∧
              sr.simp_rep t q (sfail ((sfrz_eff ss v fz)⦇s_eheap := HS, s_eix := IX⦈))))
        else res = Result 1 ∧ sr.simp_rep t q (sfrz_eff ss v fz))
     else res = Result 0 ∧ sfailed q ss s t⦄"
proof (cases "svar_ok ss v")
  case False
  show ?thesis
    unfolding ms_simp_set_frozen'_def
    supply simp_var'_vcg[OF r vb, runs_to_vcg]
    apply runs_to_vcg
    using False by simp_all
next
  case sv: True
  have v0: "0 ≤ v" and vl: "nat v < length (s_frozen ss)" using sv by (auto simp: svar_ok_def)
  let ?p = "PTR_COERCE(32 signed word → 32 word) (MsIntVec_C.data_C (heap_MsIntVec_C s (sivp q SFrozen)) +⇩p v)"
  define t where "t = heap_w32_update (λf. f(?p := UCAST(8 → 32) fz)) s"
  let ?ss1 = "sfrz_eff ss v fz"
  note W = simp_rep_frozen_write[OF r v0 vl, of "UCAST(8 → 32) fz", folded t_def, unfolded sint_ucast_8_32]
  have pv: "IS_VALID(32 word) s ?p" and r1: "sr.simp_rep t q ?ss1" and so: "sostep q s t"
    using W by (simp_all add: sfrz_eff_def)
  have st: "simp_step q s t" by (rule sostep_simp_step[OF r so])
  have sd1: "sdisj q t" using sd by (simp add: t_def sdisj_def)
  have sv1: "svar_ok ?ss1 v" using sv by (simp add: svar_ok_def sfrz_eff_def)
  have us1: "s_use_simp ?ss1 = s_use_simp ss" by (simp add: sfrz_eff_def)
  have um: "ueh_ms ?ss1 v = ueh_ms ss v" by (simp add: sfrz_eff_def ueh_ms_def)
  have U: "ms_simp_update_elim_heap' q v ∙ t ⦃λres u. simp_step q s u ∧ (∃HS IX. length IX ≤ nv (sb ss) ∧
          ((res = Result 1 ∧ sr.simp_rep u q (?ss1⦇s_eheap := HS, s_eix := IX⦈) ∧
            (ueh_cond ?ss1 v ⟶ mset HS = mset (s_eheap ss) + ueh_ms ss v) ∧
            (¬ ueh_cond ?ss1 v ⟶ HS = s_eheap ss ∧ IX = s_eix ss)) ∨
           (res = Result 0 ∧ sr.SDead u q ∧ sr.simp_rep u q (sfail (?ss1⦇s_eheap := HS, s_eix := IX⦈)))))⦄"
    if u: "s_use_simp ss"
  proof -
    have L1: "length (s_nocc ?ss1) = 2 * nv (sb ?ss1)" "length (s_eix ?ss1) ≤ nv (sb ?ss1)" "nv (sb ?ss1) < 2^31"
      using L[OF u] by (simp_all add: sfrz_eff_def)
    show ?thesis
      apply (rule runs_to_weaken[OF ms_simp_update_elim_heap'_spec[OF r1 sd1 vb ed L1]])
      using sv1 us1 u um simp_step_trans[OF st]
      by (auto simp: sfrz_eff_def)
  qed
  show ?thesis
    unfolding ms_simp_set_frozen'_def
    supply simp_var'_vcg[OF r vb, runs_to_vcg]
    apply runs_to_vcg
    apply (all ‹(insert sr.simp_rep_valid[OF r] pv st r1 simp_rep_use_simp[OF r1] us1 sv, simp add: t_def; fail)?›)
    subgoal premises P
    proof -
      have u: "s_use_simp ss" using P(2) simp_rep_use_simp[OF r1] us1 by (simp add: t_def)
      show ?thesis
        apply (rule runs_to_weaken[OF U[OF u, unfolded t_def sivname.simps]])
        apply runs_to_vcg
        using P sv u by auto
    qed
    done
qed

text ‹Preservation of ‹simp_wf_occ›.  Freezing an eliminated variable would
  break I3 (‹velim ∩ vfroz = {}›, see SIMP_PLAN Status/WP1); this source-level
  API misuse is excluded by the explicit premise ‹fe›.  Unfreezing is always
  allowed.  The elimination heap is not constrained by ‹simp_wf_occ›.›
lemma simp_wf_occ_frozen:
  assumes w: "simp_wf_occ H F R X Z ss" and fe: "fz ≠ 0 ⟹ nat v ∉ selim ss"
  shows "simp_wf_occ H F R X Z ((sfrz_eff ss v fz)⦇s_eheap := HS, s_eix := IX⦈)"
proof -
  let ?S = "ss⦇s_frozen := (s_frozen ss)[nat v := uint fz], s_eheap := HS, s_eix := IX⦈"
  have sl0: "slive ?S = slive ss" by (rule ext) (simp add: slive_def)
  have cur: "scur ?S = scur ss" by (simp add: scur_def sl0)
  have el: "selim ?S = selim ss" by (simp add: selim_def)
  have de: "sdec ?S = sdec ss" by (simp add: sdec_def)
  have fr: "fz ≠ 0 ∧ x = nat v" if a: "x ∈ sfroz ?S" "x ∉ sfroz ss" for x
  proof (cases "x = nat v")
    case True
    have "nat v < length (s_frozen ss)"
    proof (rule ccontr)
      assume "¬ nat v < length (s_frozen ss)"
      then have "(s_frozen ss)[nat v := uint fz] = s_frozen ss" by (simp add: not_less list_update_beyond)
      then show False using a by (simp add: sfroz_def)
    qed
    then have "uint fz ≠ 0" using a True by (simp add: sfroz_def)
    then show ?thesis using True by (cases "fz = 0") simp_all
  next
    case False
    then show ?thesis using a by (simp add: sfroz_def)
  qed
  have lv: "linv F (sv ?S)" if l: "linv F (sv ss)"
  proof -
    have i3: "∀u∈selim ss. u ∉ sfroz ss" using linvD(6)[OF l] by (simp add: sv_def)
    have "∀u∈selim ss. u ∉ sfroz ?S" using i3 fr fe by blast
    then show ?thesis using l unfolding linv_def sv_def by (simp add: cur el de)
  qed
  have oi: "occ_inv ?S = occ_inv ss" by (simp add: occ_inv_def sl0)
  have qo: "queue_ok ?S = queue_ok ss" by (simp add: queue_ok_def)
  have sl: "slen_ok ?S = slen_ok ss" by (simp add: slen_ok_def)
  have oe: "occ_ext X' ?S = occ_ext X' ss" for X' by (simp add: occ_ext_def)
  have "simp_wf_occ H F R X Z ?S"
    using w lv unfolding simp_wf_occ_def simp_wf_def simp_inv_def
    by (auto simp: oi qo sl oe)
  then show ?thesis by (simp add: sfrz_eff_def)
qed

text ‹With the simplifier invariant: success keeps ‹simp_wf_occ› with the
  base solver untouched and the ‹frozen› entry set; any failure is dead.›
corollary ms_simp_set_frozen'_wf:
  assumes r: "sr.simp_rep s q ss" and w: "simp_wf_occ H F R X Z ss" and sd: "sdisj q s"
    and vb: "v < 2^31" and ed: "elim_fn_distinct" and fe: "fz ≠ 0 ⟹ nat v ∉ selim ss"
    and lens: "s_use_simp ss ⟹ length (s_nocc ss) = 2 * nv (sb ss) ∧ length (s_eix ss) ≤ nv (sb ss)"
  shows "ms_simp_set_frozen' q v fz ∙ s ⦃λres t. simp_step q s t ∧
     ((res = Result 1 ∧ (∃ss'. sr.simp_rep t q ss' ∧ simp_wf_occ H F R X Z ss' ∧ sb ss' = sb ss ∧
                               s_frozen ss' = (s_frozen ss)[nat v := uint fz] ∧ selim ss' = selim ss)) ∨
      (res = Result 0 ∧ sr.SDead t q))⦄"
proof -
  have nb: "nv (sb ss) < 2^31"
    using swfD(1)[OF simp_wf_occD(2)[OF w]] by (simp add: W0_def ms_int_max_def)
  have L: "s_use_simp ss ⟹ length (s_nocc ss) = 2 * nv (sb ss) ∧ length (s_eix ss) ≤ nv (sb ss) ∧
                            nv (sb ss) < 2^31" using lens nb by simp
  have W: "simp_wf_occ H F R X Z ((sfrz_eff ss v fz)⦇s_eheap := HS, s_eix := IX⦈)" for HS IX
    by (rule simp_wf_occ_frozen[OF w fe])
  have W0: "simp_wf_occ H F R X Z (sfrz_eff ss v fz)"
    using W[where HS="s_eheap ss" and IX="s_eix ss"] by (simp add: sfrz_eff_def)
  have E: "selim ((sfrz_eff ss v fz)⦇s_eheap := HS, s_eix := IX⦈) = selim ss" for HS IX
    by (simp add: sfrz_eff_def selim_def)
  have E0: "selim (sfrz_eff ss v fz) = selim ss" by (simp add: sfrz_eff_def selim_def)
  have B: "sb ((sfrz_eff ss v fz)⦇s_eheap := HS, s_eix := IX⦈) = sb ss" "sb (sfrz_eff ss v fz) = sb ss"
    "s_frozen ((sfrz_eff ss v fz)⦇s_eheap := HS, s_eix := IX⦈) = (s_frozen ss)[nat v := uint fz]"
    "s_frozen (sfrz_eff ss v fz) = (s_frozen ss)[nat v := uint fz]" for HS IX
    by (simp_all add: sfrz_eff_def)
  show ?thesis
    apply (rule runs_to_weaken[OF ms_simp_set_frozen'_spec[OF r sd vb ed L]])
    using W W0 E E0 B by (auto simp: sfailed_def split: if_splits)
qed

section ‹‹ms_simp_is_eliminated› and ‹ms_simp_update_elim_heap› under ‹simp_wf_occ››

lemma simp_wf_occ_svar_ok:
  assumes w: "simp_wf_occ H F R X Z ss"
  shows "svar_ok ss v ⟷ 0 ≤ v ∧ nat v < nv (sb ss)"
proof -
  have "¬ failed (sb ss)" using swfD(1)[OF simp_wf_occD(2)[OF w]] by (simp add: W0_def)
  then show ?thesis using simp_wf_occD(5)[OF w] by (auto simp: svar_ok_def slen_ok_def)
qed

corollary ms_simp_is_eliminated'_wf:
  assumes r: "sr.simp_rep s q ss" and w: "simp_wf_occ H F R X Z ss" and vb: "v < 2^31"
    and ov: "IS_VALID(8 word) s out" and od: "ptr_span out ∩ sr.ssfp s q = {}"
  shows "ms_simp_is_eliminated' q v out ∙ s ⦃λr t.
           if 0 ≤ v ∧ nat v < nv (sb ss)
           then r = Result 1 ∧ sr.simp_rep t q ss ∧ sr.ssfp t q = sr.ssfp s q ∧ lframe (ptr_span out) s t ∧
                heap_w8 t out ≤ 1 ∧ (heap_w8 t out ≠ 0 ⟷ nat v ∈ selim ss)
           else r = Result 0 ∧ sfailed q ss s t⦄"
  apply (rule runs_to_weaken[OF ms_simp_is_eliminated'_spec[OF r vb ov od]])
  using simp_wf_occ_svar_ok[OF w, of v] by (auto simp: selim_def split: if_splits)

lemma simp_wf_occ_eheap:
  "simp_wf_occ H F R X Z ss ⟹ simp_wf_occ H F R X Z (ss⦇s_eheap := HS, s_eix := IX⦈)"
proof -
  assume w: "simp_wf_occ H F R X Z ss"
  let ?S = "ss⦇s_eheap := HS, s_eix := IX⦈"
  have sl0: "slive ?S = slive ss" by (rule ext) (simp add: slive_def)
  have "sv ?S = sv ss" by (simp add: sv_def scur_def sl0 selim_def sfroz_def sdec_def)
  moreover have "occ_inv ?S = occ_inv ss" by (simp add: occ_inv_def sl0)
  moreover have "queue_ok ?S = queue_ok ss" by (simp add: queue_ok_def)
  moreover have "slen_ok ?S = slen_ok ss" by (simp add: slen_ok_def)
  moreover have "occ_ext X' ?S = occ_ext X' ss" for X' by (simp add: occ_ext_def)
  ultimately show ?thesis using w unfolding simp_wf_occ_def simp_wf_def simp_inv_def by auto
qed

corollary ms_simp_update_elim_heap'_wf:
  assumes r: "sr.simp_rep s q ss" and w: "simp_wf_occ H F R X Z ss" and sd: "sdisj q s"
    and vb: "v < 2^31" and ed: "elim_fn_distinct"
    and lens: "length (s_nocc ss) = 2 * nv (sb ss)" "length (s_eix ss) ≤ nv (sb ss)"
  shows "ms_simp_update_elim_heap' q v ∙ s ⦃λres t. simp_step q s t ∧
     ((res = Result 1 ∧ s_use_simp ss ∧ 0 ≤ v ∧ nat v < nv (sb ss) ∧
       (∃HS IX. length IX ≤ nv (sb ss) ∧ sr.simp_rep t q (ss⦇s_eheap := HS, s_eix := IX⦈) ∧
                simp_wf_occ H F R X Z (ss⦇s_eheap := HS, s_eix := IX⦈) ∧
                (ueh_cond ss v ⟶ mset HS = mset (s_eheap ss) + ueh_ms ss v))) ∨
      (res = Result 0 ∧ sr.SDead t q))⦄"
proof -
  have nb: "nv (sb ss) < 2^31"
    using swfD(1)[OF simp_wf_occD(2)[OF w]] by (simp add: W0_def ms_int_max_def)
  note sv = simp_wf_occ_svar_ok[OF w, of v]
  note W = simp_wf_occ_eheap[OF w]
  show ?thesis
    apply (rule runs_to_weaken[OF ms_simp_update_elim_heap'_spec[OF r sd vb ed lens nb]])
    using sv W r w by (auto simp: sfailed_def split: if_splits)
qed

end
