(* Typing frame of the final collection on the turn-off path of
   ms_simp_eliminate' (c/minisat_simp.c:901).

   The proofs formerly here (ms_simp_garbage_collect'_off_fr,
   ms_solver_garbage_collect'_off_otyk) were moved into Simp_Eliminate, where
   gco_hyp is now stated with the use-site premises of eo_fin_spec and proved
   (gco_hyp_holds), so it is no longer a parameter of
   Simp_Eliminate2.ms_simp_eliminate'_spec.

   Why the premises are needed: the original gco_hyp quantified over every
   simp_rep state with simplification off, with no well-formedness of the
   base and an arbitrary collect hook.  For hook 0 that is the core
   collection ms_solver_garbage_collect on an ill-formed base, and for hook
   simp_collect_hook it is ms_simp_garbage_collect without swf.  Every
   available frame proof of the relocation (GC2.ms_solver_reloc_all'_spec,
   SGC3/SGC4 ms_solver_reloc_all'_swf) depends on solver_wf/swf: e.g. the
   reason loop indexes reasons[var] for var < assigns.size, and
   |reasons| = |assigns| is part of W0, not of solver_rep; out-of-block
   writes of a relocated reference would then reach a typed 32-bit cell that
   need not be outside the (contents-dependent) footprint ssfp.

   This theory keeps the name gco_hyp2 as an alias. *)
theory Simp_GCO
  imports Simp_Eliminate
begin

definition gco_hyp2 :: "MsSimpSolver_C ptr ⇒ bool" where
  "gco_hyp2 q ⟷ gco_hyp q"

theorem gco_hyp2_holds: "gco_hyp2 q"
  unfolding gco_hyp2_def by (rule gco_hyp_holds)

end
