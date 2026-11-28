(* Interpretation of locale simp_reps (core/Simp_Rep.thy) by the concrete
   occurrence-table representation occ_rep/occ_fp (core/Occ_Vec.thy) and the
   subsumption-queue representation queue_rep/queue_fp (core/Queue.thy),
   isabelle/SIMP_PLAN.md WP3 open item / WP4a.  This yields the concrete
   simp_rep, ssfp, sofp and SDead (prefix sr.) used by the WP4/WP5 specs. *)
theory Simp_Reps_Inst
  imports Simp_Rep Occ_Vec Queue
begin

interpretation occ_fr: frame_rep occ_rep occ_fp
  by (unfold_locales; fact occ_frame_rep_props)

lemma queue_rep_span: "queue_rep s q xs ⟹ ptr_span q ⊆ queue_fp s q"
  by (simp add: queue_fp_def)

lemma queue_rep_typed: "queue_rep s q xs ⟹ a ∈ queue_fp s q ⟹ fst (heap_typing s a)"
  by (auto elim!: queue_repE intro: qraw_typed)

lemma queue_rep_stack_disj: "queue_rep s q xs ⟹ queue_fp s q ∩ stack_free (heap_typing s) = {}"
  by (auto elim!: queue_repE dest: qraw_stack_disj)

interpretation queue_fr: frame_rep queue_rep queue_fp
  apply unfold_locales
  subgoal by (rule queue_rep_frame)
  subgoal by (rule queue_rep_span)
  subgoal by (rule queue_rep_typed)
  subgoal by (rule queue_rep_stack_disj)
  done

interpretation sr: simp_reps occ_rep occ_fp queue_rep queue_fp
  by unfold_locales

text ‹The concrete representation: base solver, simplifier vectors, the
  occurrence table and the subsumption queue.›
lemma sr_simp_rep_occ: "sr.simp_rep s q ss ⟹ occ_rep s (socc q) (s_occ ss)"
  by (rule sr.simp_rep_occ)

lemma sr_simp_rep_queue: "sr.simp_rep s q ss ⟹ queue_rep s (sque q) (s_queue ss)"
  by (rule sr.simp_rep_queue)

end
