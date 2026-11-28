(* WP5 Simp_BsubF: the frame hypothesis bsubf_hyp (Simp_Elim5) of the
   elimination proofs: every outcome of ms_simp_backward_subsumption',
   including failure, is an nstep with the caller cell out.  From the main
   theorem of Simp_Subsume3, whose failure outcome carries the failure step
   fstepG (Simp_Subsume), with the callee interfaces str_hypN_holds
   (Simp_Strengthen6), rm_pk_hyp_holds / rm_fp_hyp_holds (Simp_Strengthen3)
   and rm_ss_hyp_holds (Simp_Subsume_Bridge). *)
theory Simp_BsubF
  imports Simp_Subsume_Bridge Simp_Elim5
begin

theorem bsubf_hyp_holds: "bsubf_hyp q H F"
  unfolding bsubf_hyp_def
proof (intro allI impI)
  fix s ss and inz :: lifted_globals and outp :: "8 word ptr"
  assume r: "sr.simp_rep s q ss" and k: "sskeep q inz s" and ed: "elim_fn_distinct" and I: "einv H F ss"
    and okc: "ok (sb ss)" and ro: "root_ptr_valid (heap_typing s) outp" and od: "ptr_span outp ∩ sr.ssfp s q = {}"
  obtain R X Z where w2: "simp_wf_full2 H F R X Z ss" using I unfolding einv_def ebase_def by blast
  note w = simp_wf_full2D(1)[OF w2] and qn = simp_wf_full2D(3)[OF w2]
  have b: "ebase H F ss" using I by (simp add: einv_def)
  have E: "s_use_simp ss" "lrn (sb ss) = []" "tlim (sb ss) = []" using b by (simp_all add: ebase_def)
  have I2: "0 ≤ s_bwd_assigns ss" "nat (s_bwd_assigns ss) ≤ length (trail (sb ss))"
    using I by (simp_all add: einv_def)
  have bf: "bfree (s_subsumption_lim ss) (nat (s_bwd_assigns ss)) R (sb ss)" by (rule einv_bfree[OF I w2])
  have hk: "hook_ok (sb ss)" using swfD(13)[OF simp_wf_fullD(3)[OF w]] by (simp add: SW11_def hook_ok_def)
  note M = ms_simp_backward_subsumption'_spec[OF r sskeep_sdisj[OF k] ed str_hypN_holds rm_pk_hyp_holds
             rm_fp_hyp_holds rm_ss_hyp_holds w qn E(3) bf I2 okc E(2) E(1) refl hk ro od]
  show "ms_simp_backward_subsumption' q outp ∙ s ?⦃λ_ t. nstep q (ptr_span outp) s t⦄"
    by (rule runs_to_partial_weaken[OF runs_to_partial_of_runs_to[OF M]])
       (auto simp: bs_post_def dest: fstepG_nstep)
qed

end
