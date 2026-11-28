(* The elimination hypothesis elim_hyp with every parametric callee
   hypothesis discharged: ocp_hyp_holds (Simp_Elim_Frames), rmf_hyp_holds
   (Simp_PFrame), bsubw_hyp_holds (Simp_Subsume_Bridge), bsubf_hyp_holds
   (Simp_BsubF).  elim_hyp_full: elim_hyp q H F unconditionally. *)
theory Simp_Elim7
  imports Simp_Elim6 Simp_PFrame Simp_BsubF Simp_Elim_Frames
begin

theorem elim_hyp_holds_bf:
  assumes BF: "bsubf_hyp q H F"
  shows "elim_hyp q H F"
  by (rule elim_hyp_holds[OF ocp_hyp_holds rmf_hyp_holds bsubw_hyp_holds BF])

theorem elim_hyp_full: "elim_hyp q H F"
  by (rule elim_hyp_holds_bf[OF bsubf_hyp_holds])

end
