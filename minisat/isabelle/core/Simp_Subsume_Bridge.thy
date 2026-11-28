(* WP5 Simp_Subsume_Bridge: the parametric hypotheses bsubv_hyp (Simp_Eliminate,
   verbose backward subsumption) and bsubw_hyp (Simp_BsubW, the non-verbose
   wrapper) of the elimination proofs, discharged from the main theorem of
   Simp_Subsume3 with the callee interfaces str_hyp_holds (Simp_Strengthen6)
   and rm_pk_hyp_holds / rm_fp_hyp_holds (Simp_Strengthen3). *)
theory Simp_Subsume_Bridge
  imports Simp_Subsume3 Simp_BsubW Simp_Strengthen6
begin

section ‹The failure frame of ‹ms_simp_remove_clause'› (‹rm_ss_hyp›)›

theorem rm_ss_hyp_holds: "rm_ss_hyp q L H F X Z"
  unfolding rm_ss_hyp_def
proof (intro allI impI)
  fix s ss and inz :: lifted_globals and B R x
  assume r: "sr.simp_rep s q ss" and k: "sskeep q inz s" and ed: "elim_fn_distinct"
    and w: "simp_wfB L B H F R X Z ss" and us: "s_use_simp ss" and xl: "slive ss x"
  note W = simp_wfBD[OF w]
  have xR: "x ∈ set (cls (sb ss))" "x ∉ R" using xl slive_swfB[OF W(1)] by blast+
  note F = simp_wf_fullD[OF W(2)]
  have L: "length (s_nocc ss) = 2 * nv (sb ss)" "length (s_eix ss) ≤ nv (sb ss)"
    using F(8,9) us by (simp_all add: qh0_def)
  have O: "s_use_simp ss ⟹ length (s_occ ss) = nv (sb ss) ∧ nv (sb ss) ≤ length (s_frozen ss) ∧
                            nv (sb ss) ≤ length (s_elim ss)" using F(6,7,12) by (simp add: qh0_def)
  have m7: "swf_m7 H R X Z (sb ss)" using W(1) by (simp add: swfB_def)
  show "ms_simp_remove_clause' q x ∙ s ?⦃λres t. fstepG q {} s t⦄"
    by (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF ms_simp_remove_clause'_ss[OF r sskeep_sdisj[OF k] ed m7 xR L O]]])
       (auto intro: fstep_fstepG simp: ssloc_def)
qed

section ‹From the loop relations to the caller's relations›

lemma skeep_ekeep: "skeep S S' ⟹ ekeep S S' ∧ selim S' = selim S"
  by (simp add: skeep_def ekeep_def selim_def)

lemma bkeepI_ekeep: "bkeepI S S' ⟹ ekeep S S' ∧ selim S' = selim S"
  by (simp add: bkeepI_def skeep_def ekeep_def selim_def)

lemma bs_ebase:
  assumes w: "simp_wf_full H F R X Z S" and qn: "s_tmpunit S ∉ set (s_queue S)" and b: "ebase H F S0"
    and k: "s_use_simp S = s_use_simp S0" "hooks (sb S) = hooks (sb S0)"
      "s_use_asymm S = s_use_asymm S0" "s_use_rcheck S = s_use_rcheck S0"
      "remove_satisfied (cfg (sb S)) = remove_satisfied (cfg (sb S0))"
      "lrn (sb S) = lrn (sb S0)" "tlim (sb S) = tlim (sb S0)"
  shows "ebase H F S"
proof -
  have "simp_wf_full2 H F R X Z S" by (rule simp_wf_full2I[OF w]) (simp add: qnt_def qn)
  then show ?thesis using b k unfolding ebase_def by auto
qed

lemma okF_sel[simp]:
  "s_use_simp (okF S) = s_use_simp S" "hooks (sb (okF S)) = hooks (sb S)" "s_use_asymm (okF S) = s_use_asymm S"
  "s_use_rcheck (okF S) = s_use_rcheck S" "cfg (sb (okF S)) = cfg (sb S)" "lrn (sb (okF S)) = lrn (sb S)"
  "tlim (sb (okF S)) = tlim (sb S)" "s_tmpunit (okF S) = s_tmpunit S" "s_queue (okF S) = s_queue S"
  by (simp_all add: okF_def)

section ‹The bridge›

lemma bs_bridge:
  fixes inz :: lifted_globals and outp :: "8 word ptr"
  assumes r: "sr.simp_rep s q ss" and k: "sskeep q inz s" and ed: "elim_fn_distinct" and I: "einv H F ss"
    and okc: "ok (sb ss)" and ro: "root_ptr_valid (heap_typing s) outp" and od: "ptr_span outp ∩ sr.ssfp s q = {}"
  shows "ms_simp_backward_subsumption_verbose' q vb outp ∙ s ⦃λres t. sdisj q t ∧ ofr q (ptr_span outp) s t ∧
       ((res = Result 1 ∧ otyk q s t ∧ IS_VALID(8 word) t outp ∧
          (∃ss'. sr.simp_rep t q ss' ∧ ekeep ss ss' ∧ selim ss' = selim ss ∧
            ((heap_w8 t outp = 0 ∧ ebase H F (ss'⦇sb := (sb ss')⦇ok := False⦈⦈) ∧ ¬ satisfiable F) ∨
             (heap_w8 t outp ≠ 0 ∧ einv H F ss' ∧ ok (sb ss') ∧ s_queue ss' = [] ∧
              (asynch_interrupt (cfg (sb ss')) ∨
               (nat (s_bwd_assigns ss') = length (trail (sb ss')) ∧ slits ss' ≤ slits ss ∧
                (slits ss' = slits ss ⟶ s_eheap ss' = s_eheap ss ∧ s_ntouched ss' = s_ntouched ss))))))) ∨
        (res = Result 0 ∧ otykD q s t ∧ Dead t (bp q)))⦄"
proof -
  obtain R X Z where w2: "simp_wf_full2 H F R X Z ss" using I unfolding einv_def ebase_def by blast
  note w = simp_wf_full2D(1)[OF w2] and qn = simp_wf_full2D(3)[OF w2]
  have b: "ebase H F ss" using I by (simp add: einv_def)
  have E: "s_use_simp ss" "lrn (sb ss) = []" "tlim (sb ss) = []" using b by (simp_all add: ebase_def)
  have I2: "sdc ss" "0 ≤ s_bwd_assigns ss" "nat (s_bwd_assigns ss) ≤ length (trail (sb ss))"
    "ok (sb ss) ∧ ¬ asynch_interrupt (cfg (sb ss)) ⟶ qh (sb ss) = length (trail (sb ss))"
    using I by (simp_all add: einv_def)
  have bf: "bfree (s_subsumption_lim ss) (nat (s_bwd_assigns ss)) R (sb ss)" by (rule einv_bfree[OF I w2])
  have hk: "hook_ok (sb ss)" using swfD(13)[OF simp_wf_fullD(3)[OF w]] by (simp add: SW11_def hook_ok_def)
  note M = ms_simp_backward_subsumption_verbose'_spec[OF r sskeep_sdisj[OF k] ed str_hypN_holds rm_pk_hyp_holds
             rm_fp_hyp_holds rm_ss_hyp_holds w qn E(3) bf I2(2,3) okc E(2) E(1) refl hk ro od, of vb]
  show ?thesis
  proof (rule runs_to_weaken[OF M])
    fix res t
    assume P: "bs_post q outp s ss (s_subsumption_lim ss) H F R X Z res t"
    have sdt: "sdisj q t" using P by (simp add: bs_post_def)
    have oft: "ofr q (ptr_span outp) s t" using P by (auto simp: bs_post_def dest: fstepG_nstep nstep_ofr)
    show "sdisj q t ∧ ofr q (ptr_span outp) s t ∧
       ((res = Result 1 ∧ otyk q s t ∧ IS_VALID(8 word) t outp ∧
          (∃ss'. sr.simp_rep t q ss' ∧ ekeep ss ss' ∧ selim ss' = selim ss ∧
            ((heap_w8 t outp = 0 ∧ ebase H F (ss'⦇sb := (sb ss')⦇ok := False⦈⦈) ∧ ¬ satisfiable F) ∨
             (heap_w8 t outp ≠ 0 ∧ einv H F ss' ∧ ok (sb ss') ∧ s_queue ss' = [] ∧
              (asynch_interrupt (cfg (sb ss')) ∨
               (nat (s_bwd_assigns ss') = length (trail (sb ss')) ∧ slits ss' ≤ slits ss ∧
                (slits ss' = slits ss ⟶ s_eheap ss' = s_eheap ss ∧ s_ntouched ss' = s_ntouched ss))))))) ∨
        (res = Result 0 ∧ otykD q s t ∧ Dead t (bp q)))"
    proof (cases "res = Result 0")
      case True
      then have "Simp_Subsume.dfr q s t" using P by (simp add: bs_post_def)
      then show ?thesis using True sdt oft by (simp add: Simp_Subsume.dfr_def otykD_def)
    next
      case False
      then have r1: "res = Result 1" and st: "nstep q (ptr_span outp) s t"
        and ty: "∀x∈ptr_span outp. heap_typing t x = heap_typing s x" and v: "IS_VALID(8 word) t outp"
        and ex: "∃ss'. sr.simp_rep t q ss' ∧
          ((heap_w8 t outp = 0 ∧ ¬ satisfiable F ∧ (∃R'. simp_wf_full H F R' X Z (okF ss')) ∧ skeep ss ss' ∧
            s_tmpunit ss' = s_tmpunit ss ∧ s_tmpunit ss' ∉ set (s_queue ss')) ∨
           (heap_w8 t outp ≠ 0 ∧
            (∃R'. R ⊆ R' ∧ simp_wf_full H F R' X Z ss' ∧ bfree (s_subsumption_lim ss) (nat (s_bwd_assigns ss')) R' (sb ss')) ∧
            ok (sb ss') ∧ s_queue ss' = [] ∧ 0 ≤ s_bwd_assigns ss' ∧
            nat (s_bwd_assigns ss') ≤ length (trail (sb ss')) ∧ qh (sb ss') ≤ length (trail (sb ss')) ∧
            s_tmpunit ss' = s_tmpunit ss ∧ s_subsumption_lim ss' = s_subsumption_lim ss ∧
            ((asynch_interrupt (cfg (sb ss')) ∧ bkeepI ss ss') ∨
             (bkeep ss ss' ∧ nat (s_bwd_assigns ss') = length (trail (sb ss'))))))"
        using P unfolding bs_post_def by auto
      have oy: "otyk q s t" by (rule nstep_otyk[OF st ty])
      from ex obtain ss' where r': "sr.simp_rep t q ss'" and C:
          "(heap_w8 t outp = 0 ∧ ¬ satisfiable F ∧ (∃R'. simp_wf_full H F R' X Z (okF ss')) ∧ skeep ss ss' ∧
            s_tmpunit ss' = s_tmpunit ss ∧ s_tmpunit ss' ∉ set (s_queue ss')) ∨
           (heap_w8 t outp ≠ 0 ∧
            (∃R'. R ⊆ R' ∧ simp_wf_full H F R' X Z ss' ∧ bfree (s_subsumption_lim ss) (nat (s_bwd_assigns ss')) R' (sb ss')) ∧
            ok (sb ss') ∧ s_queue ss' = [] ∧ 0 ≤ s_bwd_assigns ss' ∧
            nat (s_bwd_assigns ss') ≤ length (trail (sb ss')) ∧ qh (sb ss') ≤ length (trail (sb ss')) ∧
            s_tmpunit ss' = s_tmpunit ss ∧ s_subsumption_lim ss' = s_subsumption_lim ss ∧
            ((asynch_interrupt (cfg (sb ss')) ∧ bkeepI ss ss') ∨
             (bkeep ss ss' ∧ nat (s_bwd_assigns ss') = length (trail (sb ss')))))"
        by blast
      have G: "ekeep ss ss' ∧ selim ss' = selim ss ∧
            ((heap_w8 t outp = 0 ∧ ebase H F (ss'⦇sb := (sb ss')⦇ok := False⦈⦈) ∧ ¬ satisfiable F) ∨
             (heap_w8 t outp ≠ 0 ∧ einv H F ss' ∧ ok (sb ss') ∧ s_queue ss' = [] ∧
              (asynch_interrupt (cfg (sb ss')) ∨
               (nat (s_bwd_assigns ss') = length (trail (sb ss')) ∧ slits ss' ≤ slits ss ∧
                (slits ss' = slits ss ⟶ s_eheap ss' = s_eheap ss ∧ s_ntouched ss' = s_ntouched ss)))))"
        using C
      proof (elim disjE conjE exE)
        fix R'
        assume a: "heap_w8 t outp = 0" "¬ satisfiable F" "simp_wf_full H F R' X Z (okF ss')" "skeep ss ss'"
          "s_tmpunit ss' = s_tmpunit ss" "s_tmpunit ss' ∉ set (s_queue ss')"
        have ek: "ekeep ss ss' ∧ selim ss' = selim ss" by (rule skeep_ekeep[OF a(4)])
        have "ebase H F (okF ss')"
          by (rule bs_ebase[OF a(3) _ b]) (use a(4,6) in ‹simp_all add: skeep_def›)
        then show ?thesis using a(1,2) ek by (simp add: okF_def)
      next
        fix R'
        assume a: "heap_w8 t outp ≠ 0" "R ⊆ R'" "simp_wf_full H F R' X Z ss'"
          "bfree (s_subsumption_lim ss) (nat (s_bwd_assigns ss')) R' (sb ss')" "ok (sb ss')" "s_queue ss' = []"
          "0 ≤ s_bwd_assigns ss'" "nat (s_bwd_assigns ss') ≤ length (trail (sb ss'))"
          "qh (sb ss') ≤ length (trail (sb ss'))" "s_tmpunit ss' = s_tmpunit ss"
          "s_subsumption_lim ss' = s_subsumption_lim ss"
          and ai: "asynch_interrupt (cfg (sb ss'))" and bI: "bkeepI ss ss'"
        have eb': "ebfree (s_subsumption_lim ss') (nat (s_bwd_assigns ss')) ss'"
          using ebfree_bfree[OF simp_wf_fullD(3)[OF a(3)]] a(4,11) by simp
        have ek: "ekeep ss ss' ∧ selim ss' = selim ss" by (rule bkeepI_ekeep[OF bI])
        have kf: "nv (sb ss') = nv (sb ss)" "dec (sb ss') = dec (sb ss)" "s_use_simp ss' = s_use_simp ss"
          "hooks (sb ss') = hooks (sb ss)" "s_use_asymm ss' = s_use_asymm ss" "s_use_rcheck ss' = s_use_rcheck ss"
          "remove_satisfied (cfg (sb ss')) = remove_satisfied (cfg (sb ss))"
          "lrn (sb ss') = lrn (sb ss)" "tlim (sb ss') = tlim (sb ss)"
          using bI by (simp_all add: bkeepI_def skeep_def)
        have be: "ebase H F ss'" by (rule bs_ebase[OF a(3) _ b kf(3-9)]) (simp add: a(6))
        have sd': "sdc ss'" using I2(1) sdc_cong[OF kf(1) conjunct2[OF ek] kf(2)] by simp
        have "einv H F ss'" unfolding einv_def using be sd' a(7,8,9) ai eb' by simp
        then show ?thesis using a(1,5,6) ai ek by simp
      next
        fix R'
        assume a: "heap_w8 t outp ≠ 0" "R ⊆ R'" "simp_wf_full H F R' X Z ss'"
          "bfree (s_subsumption_lim ss) (nat (s_bwd_assigns ss')) R' (sb ss')" "ok (sb ss')" "s_queue ss' = []"
          "0 ≤ s_bwd_assigns ss'" "nat (s_bwd_assigns ss') ≤ length (trail (sb ss'))"
          "qh (sb ss') ≤ length (trail (sb ss'))" "s_tmpunit ss' = s_tmpunit ss"
          "s_subsumption_lim ss' = s_subsumption_lim ss"
          and bk: "bkeep ss ss'" and bt': "nat (s_bwd_assigns ss') = length (trail (sb ss'))"
        have eb': "ebfree (s_subsumption_lim ss') (nat (s_bwd_assigns ss')) ss'"
          using ebfree_bfree[OF simp_wf_fullD(3)[OF a(3)]] a(4,11) by simp
        have sk: "skeep ss ss'" by (rule bkeep_skeep[OF bk])
        have ek: "ekeep ss ss' ∧ selim ss' = selim ss" by (rule skeep_ekeep[OF sk])
        have kf: "nv (sb ss') = nv (sb ss)" "dec (sb ss') = dec (sb ss)" "s_use_simp ss' = s_use_simp ss"
          "hooks (sb ss') = hooks (sb ss)" "s_use_asymm ss' = s_use_asymm ss" "s_use_rcheck ss' = s_use_rcheck ss"
          "remove_satisfied (cfg (sb ss')) = remove_satisfied (cfg (sb ss))"
          "lrn (sb ss') = lrn (sb ss)" "tlim (sb ss') = tlim (sb ss)" "cfg (sb ss') = cfg (sb ss)"
          using sk by (simp_all add: skeep_def)
        have be: "ebase H F ss'" by (rule bs_ebase[OF a(3) _ b kf(3-9)]) (simp add: a(6))
        have sd': "sdc ss'" using I2(1) sdc_cong[OF kf(1) conjunct2[OF ek] kf(2)] by simp
        have qh': "ok (sb ss') ∧ ¬ asynch_interrupt (cfg (sb ss')) ⟶ qh (sb ss') = length (trail (sb ss'))"
          using I2(4) okc kf(10) bk by (simp add: bkeep_def)
        have "einv H F ss'" unfolding einv_def using be sd' a(7,8,9) qh' eb' by simp
        moreover have "slits ss' ≤ slits ss ∧ (slits ss' = slits ss ⟶ s_eheap ss' = s_eheap ss ∧ s_ntouched ss' = s_ntouched ss)"
          using bk by (simp add: bkeep_def)
        ultimately show ?thesis using a(1,5,6) ek bt' by simp
      qed
      show ?thesis using sdt oft r1 oy v r' G by blast
    qed
  qed
qed

theorem bsubv_hyp_holds: "bsubv_hyp q H F"
  unfolding bsubv_hyp_def by (intro allI impI) (rule bs_bridge)

theorem bsubw_hyp_holds: "bsubw_hyp q H F"
  unfolding bsubw_hyp_def ms_simp_backward_subsumption'_def by (intro allI impI) (rule bs_bridge)

end
