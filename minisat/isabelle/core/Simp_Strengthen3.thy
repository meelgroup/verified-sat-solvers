(* SR3_DESIGN.md section 4 item 3: bridge between the strengthening/removal
   specs of Simp_Strengthen2 and the interface hypotheses of Simp_Subsume
   (rm_pk_hyp, rm_fp_hyp now; str_hyp once ms_simp_strengthen_clause'_spec is done).
   Kept apart from both to avoid an import cycle. *)
theory Simp_Strengthen3
  imports Simp_Strengthen2 Simp_Subsume
begin

lemma spk_pk: "spk q s t ⟹ pk q s t"
  by (simp add: spk_def opk_def bak_def pk_def)

text ‹The pointer stability of ‹ms_simp_remove_clause'› assumed by the
  backward-subsumption loop (Simp_Subsume ‹rm_pk_hyp›).›
theorem rm_pk_hyp_holds: "rm_pk_hyp q L H F X Z"
  unfolding rm_pk_hyp_def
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
  show "ms_simp_remove_clause' q x ∙ s ?⦃λres t. (res = Result 1 ⟶ pk q s t) ∧
       (∀a. a ∉ sr.ssfp s q ∧ fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s) ⟶ heap_typing t a = heap_typing s a)⦄"
    by (rule runs_to_partial_weaken[OF ms_simp_remove_clause'_spk[OF r sskeep_sdisj[OF k] ed m7 xR L O]])
       (auto simp: tyk_def intro: spk_pk)
qed


text ‹The solver footprint after ‹ms_simp_remove_clause'› avoids outside cells,
  in every outcome (Simp_Subsume ‹rm_fp_hyp›), from ‹tyk›.›
theorem rm_fp_hyp_holds: "rm_fp_hyp q L H F X Z"
  unfolding rm_fp_hyp_def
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
  show "ms_simp_remove_clause' q x ∙ s ?⦃λres t.
       (∀a. a ∉ sr.ssfp s q ∧ fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s) ⟶ a ∉ sfp t (bp q))⦄"
    by (rule runs_to_partial_weaken[OF ms_simp_remove_clause'_spk[OF r sskeep_sdisj[OF k] ed m7 xR L O]])
       (auto simp: tyk_def)
qed

end
