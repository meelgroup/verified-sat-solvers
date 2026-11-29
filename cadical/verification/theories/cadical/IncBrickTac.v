(*
 * Layer 3 Incremental Foundation: `sub_module` Lifting, AST Extractions, &
 *                                 `this->k->...` Indirection Combinators
 *                                 (`IncBrickTac.v`)
 *
 * Bridges `cadical_core_cpp.source` (`CdclKernel`) into `cadical_inc_cpp.source`
 * (`IncrementalKernel`) with ZERO recompilation of existing `.vo` proofs via
 * BRiCk `sub_module`, verifies `supported.report.run` across all `IncrementalKernel`
 * entities, extracts all 45 verified `IncrementalKernel` method ASTs via
 * `vm_compute`, and proves composable separation-logic combinators for
 * `this->k->field`, `this->k->arr[idx]`, and `this->k->method(...)` calls.
 *)
#[local] Set Warnings "-rewrite-rw,-notation-overridden,-notation-incompatible-prefix".
Require Import skylabs.prelude.base.
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.notations.
Require Import skylabs.lang.cpp.compile.
Require Import skylabs.lang.cpp.syntax.translation_unit.
Require Import skylabs.lang.cpp.syntax.supported.
From stdpp Require Import list.
From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From CaDiCaLVerif.ast Require Import cadical_core_cpp cadical_inc_cpp.
From CaDiCaLVerif.cadical Require Import
  VarWatchProof BrickTac KernelArena TrailProof ArenaExtendProof CdclCoreProof
  InprocBaseProof InprocProof.

Open Scope Z_scope.

(* ========================================================================== *)
(** ** 1. `sub_module` Inclusion & BRiCk Support Check                        *)
(* ========================================================================== *)

Definition inc_tu : translation_unit := cadical_inc_cpp.source.
Definition inc_cls : globname := "CaDiCaL::IncrementalKernel"%cpp_name.

Lemma cadical_inc_tu_cpp17 :
  language_version inc_tu = lang_version.Cpp17.
Proof. vm_compute. reflexivity. Qed.

Theorem cadical_core_sub_inc :
  sub_module cadical_core_cpp.source inc_tu.
Proof.
  apply sub_module_mismatch.sound.
  vm_compute. reflexivity.
Qed.

Section SubModuleLift.
  Context `{Σ : cpp_logic} {σ : genv}.

  Lemma denoteModule_inc_to_core :
    denoteModule inc_tu |-- denoteModule cadical_core_cpp.source.
  Proof.
    exact (denoteModule_weaken _ _ cadical_core_sub_inc).
  Qed.

  Lemma wp_method_lift_inc (m : Method) (args : list ptr) (Q : ptr -> epred) :
    wp_method cadical_core_cpp.source m args Q |--
    wp_method inc_tu m args Q.
  Proof.
    iIntros "Hwp".
    iApply (wp_method_frame cadical_core_cpp.source inc_tu with "[] Hwp");
      [exact cadical_core_sub_inc | iIntros (rp) "$"].
  Qed.
End SubModuleLift.

Definition inc_supported_entities : list PrimString.string :=
  [ "CaDiCaL::IncrementalKernel"
  ; "CaDiCaL::IncrementalKernel::ensure_var(int)"
  ; "CaDiCaL::IncrementalKernel::freeze_lit(int)"
  ; "CaDiCaL::IncrementalKernel::melt_lit(int)"
  ; "CaDiCaL::IncrementalKernel::is_frozen(int)"
  ; "CaDiCaL::IncrementalKernel::add_lit(int)"
  ; "CaDiCaL::IncrementalKernel::clear_failed_flags()"
  ; "CaDiCaL::IncrementalKernel::assume_lit(int)"
  ; "CaDiCaL::IncrementalKernel::reset_assumptions()"
  ; "CaDiCaL::IncrementalKernel::constrain_lit(int)"
  ; "CaDiCaL::IncrementalKernel::failed_constraint()"
  ; "CaDiCaL::IncrementalKernel::reset_constraint()"
  ; "CaDiCaL::IncrementalKernel::val_lit(int)"
  ; "CaDiCaL::IncrementalKernel::failed_lit(int)"
  ; "CaDiCaL::IncrementalKernel::assign_root_unit(int)"
  ; "CaDiCaL::IncrementalKernel::ingest_clause_slice(int, int, int)"
  ; "CaDiCaL::IncrementalKernel::push_tagged_ext_cid(int, int, int)"
  ; "CaDiCaL::IncrementalKernel::restore_and_sync()"
  ; "CaDiCaL::IncrementalKernel::simplify_root()"
  ; "CaDiCaL::IncrementalKernel::build_occ(bool)"
  ; "CaDiCaL::IncrementalKernel::drop_redundant()"
  ; "CaDiCaL::IncrementalKernel::subst_equiv(int, int)"
  ; "CaDiCaL::IncrementalKernel::trace_marked_trail_to_failed()"
  ; "CaDiCaL::IncrementalKernel::analyze_final_lit(int)"
  ; "CaDiCaL::IncrementalKernel::analyze_final_clause(int)"
  ; "CaDiCaL::IncrementalKernel::analyze_final_constraint()"
  ; "CaDiCaL::IncrementalKernel::deduplicate_binaries_round()"
  ; "CaDiCaL::IncrementalKernel::transred_round()"
  ; "CaDiCaL::IncrementalKernel::htr_round()"
  ; "CaDiCaL::IncrementalKernel::hbr_probe_round()"
  ; "CaDiCaL::IncrementalKernel::backbone_round()"
  ; "CaDiCaL::IncrementalKernel::instantiate_round()"
  ; "CaDiCaL::IncrementalKernel::shrink_learnt_len(int)"
  ; "CaDiCaL::IncrementalKernel::congruence_round()"
  ; "CaDiCaL::IncrementalKernel::sweep_round()"
  ; "CaDiCaL::IncrementalKernel::condition_round()"
  ; "CaDiCaL::IncrementalKernel::cover_round()"
  ; "CaDiCaL::IncrementalKernel::factor_round()"
  ; "CaDiCaL::IncrementalKernel::elimfast_round()"
  ; "CaDiCaL::IncrementalKernel::check_candidate_phases_sat()"
  ; "CaDiCaL::IncrementalKernel::check_phases_orig_sat()"
  ; "CaDiCaL::IncrementalKernel::commit_phases_as_model()"
  ; "CaDiCaL::IncrementalKernel::lucky_phases()"
  ; "CaDiCaL::IncrementalKernel::warmup_round()"
  ; "CaDiCaL::IncrementalKernel::walk_round()"
  ; "CaDiCaL::IncrementalKernel::rephase_round()"
  ; "CaDiCaL::IncrementalKernel::flippable_lit(int)"
  ; "CaDiCaL::IncrementalKernel::flip_lit(int)"
  ; "CaDiCaL::IncrementalKernel::preprocess_full()"
  ; "CaDiCaL::IncrementalKernel::inprocess_full()"
  ; "CaDiCaL::IncrementalKernel::restart_search()"
  ; "CaDiCaL::IncrementalKernel::reduce_search()"
  ; "CaDiCaL::IncrementalKernel::analyze_with_shrink(int)"
  ; "CaDiCaL::IncrementalKernel::check_assumptions_and_constraint()"
  ; "CaDiCaL::IncrementalKernel::decide_search()"
  ; "CaDiCaL::IncrementalKernel::solve()"
  ]%pstring.

Theorem all_cadical_inc_entities_supported :
  List.forallb
    (fun e =>
       match PrimString.compare (supported.report.status e) "supported"%pstring with
       | Eq => true
       | _ => false
       end)
    (supported.report.run inc_tu inc_supported_entities) = true.
Proof. vm_compute. reflexivity. Qed.

(* ========================================================================== *)
(** ** 2. Machine-Checked AST Extractions for `IncrementalKernel`             *)
(* ========================================================================== *)

Definition dummy_inc_method : Method :=
  Build_Method Tvoid inc_cls QM [] CC_C Ar_Definite exception_spec.MayThrow None.

Definition extract_inc_method (nm : obj_name) : Method :=
  match inc_tu.(symbols) !! nm with
  | Some (Omethod m) => m
  | _ => dummy_inc_method
  end.

(* Reused `CdclKernel` methods present identically in `inc_tu`: *)
Lemma m_abs_lit_in_inc_tu               : inc_tu.(symbols) !! fn_abs_lit               = Some (Omethod m_abs_lit).               Proof. vm_compute; reflexivity. Qed.
Lemma m_lit_index_in_inc_tu             : inc_tu.(symbols) !! fn_lit_index             = Some (Omethod m_lit_index).             Proof. vm_compute; reflexivity. Qed.
Lemma m_val_in_inc_tu                   : inc_tu.(symbols) !! fn_val                   = Some (Omethod m_val).                   Proof. vm_compute; reflexivity. Qed.
Lemma m_all_assigned_in_inc_tu          : inc_tu.(symbols) !! fn_all_assigned          = Some (Omethod m_all_assigned).          Proof. vm_compute; reflexivity. Qed.
Lemma m_find_falsified_clause_in_inc_tu : inc_tu.(symbols) !! fn_find_falsified_clause = Some (Omethod m_find_falsified_clause). Proof. vm_compute; reflexivity. Qed.
Lemma m_bump_var_in_inc_tu              : inc_tu.(symbols) !! fn_bump_var              = Some (Omethod m_bump_var).              Proof. vm_compute; reflexivity. Qed.
Lemma m_assign_lit_in_inc_tu            : inc_tu.(symbols) !! fn_assign_lit            = Some (Omethod m_assign_lit).            Proof. vm_compute; reflexivity. Qed.
Lemma m_unassign_lit_in_inc_tu          : inc_tu.(symbols) !! fn_unassign_lit          = Some (Omethod m_unassign_lit).          Proof. vm_compute; reflexivity. Qed.
Lemma m_backtrack_in_inc_tu             : inc_tu.(symbols) !! fn_backtrack             = Some (Omethod m_backtrack).             Proof. vm_compute; reflexivity. Qed.
Lemma m_rebuild_watches_in_inc_tu       : inc_tu.(symbols) !! fn_rebuild_watches       = Some (Omethod m_rebuild_watches).       Proof. vm_compute; reflexivity. Qed.
Lemma m_append_learnt_buf_in_inc_tu     : inc_tu.(symbols) !! fn_append_learnt_buf     = Some (Omethod m_append_learnt_buf).     Proof. vm_compute; reflexivity. Qed.
Lemma m_compact_clauses_in_inc_tu       : inc_tu.(symbols) !! fn_compact_clauses       = Some (Omethod m_compact_clauses).       Proof. vm_compute; reflexivity. Qed.
Lemma m_push_ext_from_learnt_in_inc_tu  : inc_tu.(symbols) !! fn_push_ext_from_learnt  = Some (Omethod m_push_ext_from_learnt).  Proof. vm_compute; reflexivity. Qed.
Lemma m_push_ext_clause_cid_in_inc_tu   : inc_tu.(symbols) !! fn_push_ext_clause_cid   = Some (Omethod m_push_ext_clause_cid).   Proof. vm_compute; reflexivity. Qed.
Lemma m_extend_model_in_inc_tu          : inc_tu.(symbols) !! fn_extend_model          = Some (Omethod m_extend_model).          Proof. vm_compute; reflexivity. Qed.
Lemma m_preprocess_in_inc_tu            : inc_tu.(symbols) !! fn_preprocess            = Some (Omethod m_preprocess).            Proof. vm_compute; reflexivity. Qed.
Lemma m_inprocess_in_inc_tu             : inc_tu.(symbols) !! fn_inprocess             = Some (Omethod m_inprocess).             Proof. vm_compute; reflexivity. Qed.
Lemma m_propagate_in_inc_tu             : inc_tu.(symbols) !! fn_propagate             = Some (Omethod m_propagate).             Proof. vm_compute; reflexivity. Qed.
Lemma m_lit_redundant_in_inc_tu         : inc_tu.(symbols) !! fn_lit_redundant         = Some (Omethod m_lit_redundant).         Proof. vm_compute; reflexivity. Qed.
Lemma m_compute_luby_in_inc_tu          : inc_tu.(symbols) !! fn_compute_luby          = Some (Omethod m_compute_luby).          Proof. vm_compute; reflexivity. Qed.

(* `IncrementalKernel` method symbol names: *)
Definition fn_inc_ensure_var          : obj_name := "CaDiCaL::IncrementalKernel::ensure_var(int)"%cpp_name.
Definition fn_inc_freeze_lit          : obj_name := "CaDiCaL::IncrementalKernel::freeze_lit(int)"%cpp_name.
Definition fn_inc_melt_lit            : obj_name := "CaDiCaL::IncrementalKernel::melt_lit(int)"%cpp_name.
Definition fn_inc_is_frozen           : obj_name := "CaDiCaL::IncrementalKernel::is_frozen(int)"%cpp_name.
Definition fn_inc_add_lit             : obj_name := "CaDiCaL::IncrementalKernel::add_lit(int)"%cpp_name.
Definition fn_inc_clear_failed_flags  : obj_name := "CaDiCaL::IncrementalKernel::clear_failed_flags()"%cpp_name.
Definition fn_inc_assume_lit          : obj_name := "CaDiCaL::IncrementalKernel::assume_lit(int)"%cpp_name.
Definition fn_inc_reset_assumptions   : obj_name := "CaDiCaL::IncrementalKernel::reset_assumptions()"%cpp_name.
Definition fn_inc_constrain_lit       : obj_name := "CaDiCaL::IncrementalKernel::constrain_lit(int)"%cpp_name.
Definition fn_inc_failed_constraint   : obj_name := "CaDiCaL::IncrementalKernel::failed_constraint()"%cpp_name.
Definition fn_inc_reset_constraint    : obj_name := "CaDiCaL::IncrementalKernel::reset_constraint()"%cpp_name.
Definition fn_inc_val_lit             : obj_name := "CaDiCaL::IncrementalKernel::val_lit(int)"%cpp_name.
Definition fn_inc_failed_lit          : obj_name := "CaDiCaL::IncrementalKernel::failed_lit(int)"%cpp_name.
Definition fn_inc_assign_root_unit    : obj_name := "CaDiCaL::IncrementalKernel::assign_root_unit(int)"%cpp_name.
Definition fn_inc_ingest_clause_slice : obj_name := "CaDiCaL::IncrementalKernel::ingest_clause_slice(int, int, int)"%cpp_name.
Definition fn_inc_push_tagged_ext_cid : obj_name := "CaDiCaL::IncrementalKernel::push_tagged_ext_cid(int, int, int)"%cpp_name.
Definition fn_inc_restore_and_sync    : obj_name := "CaDiCaL::IncrementalKernel::restore_and_sync()"%cpp_name.
Definition fn_inc_simplify_root       : obj_name := "CaDiCaL::IncrementalKernel::simplify_root()"%cpp_name.
Definition fn_inc_build_occ           : obj_name := "CaDiCaL::IncrementalKernel::build_occ(bool)"%cpp_name.
Definition fn_inc_drop_redundant      : obj_name := "CaDiCaL::IncrementalKernel::drop_redundant()"%cpp_name.
Definition fn_inc_subst_equiv         : obj_name := "CaDiCaL::IncrementalKernel::subst_equiv(int, int)"%cpp_name.
Definition fn_inc_trace_marked        : obj_name := "CaDiCaL::IncrementalKernel::trace_marked_trail_to_failed()"%cpp_name.
Definition fn_inc_analyze_final_lit   : obj_name := "CaDiCaL::IncrementalKernel::analyze_final_lit(int)"%cpp_name.
Definition fn_inc_analyze_final_cl    : obj_name := "CaDiCaL::IncrementalKernel::analyze_final_clause(int)"%cpp_name.
Definition fn_inc_analyze_final_con   : obj_name := "CaDiCaL::IncrementalKernel::analyze_final_constraint()"%cpp_name.
Definition fn_inc_deduplicate         : obj_name := "CaDiCaL::IncrementalKernel::deduplicate_binaries_round()"%cpp_name.
Definition fn_inc_transred            : obj_name := "CaDiCaL::IncrementalKernel::transred_round()"%cpp_name.
Definition fn_inc_htr                 : obj_name := "CaDiCaL::IncrementalKernel::htr_round()"%cpp_name.
Definition fn_inc_hbr_probe           : obj_name := "CaDiCaL::IncrementalKernel::hbr_probe_round()"%cpp_name.
Definition fn_inc_backbone            : obj_name := "CaDiCaL::IncrementalKernel::backbone_round()"%cpp_name.
Definition fn_inc_instantiate         : obj_name := "CaDiCaL::IncrementalKernel::instantiate_round()"%cpp_name.
Definition fn_inc_shrink_learnt       : obj_name := "CaDiCaL::IncrementalKernel::shrink_learnt_len(int)"%cpp_name.
Definition fn_inc_congruence          : obj_name := "CaDiCaL::IncrementalKernel::congruence_round()"%cpp_name.
Definition fn_inc_sweep               : obj_name := "CaDiCaL::IncrementalKernel::sweep_round()"%cpp_name.
Definition fn_inc_condition           : obj_name := "CaDiCaL::IncrementalKernel::condition_round()"%cpp_name.
Definition fn_inc_cover               : obj_name := "CaDiCaL::IncrementalKernel::cover_round()"%cpp_name.
Definition fn_inc_factor              : obj_name := "CaDiCaL::IncrementalKernel::factor_round()"%cpp_name.
Definition fn_inc_elimfast            : obj_name := "CaDiCaL::IncrementalKernel::elimfast_round()"%cpp_name.
Definition fn_inc_check_cand_sat      : obj_name := "CaDiCaL::IncrementalKernel::check_candidate_phases_sat()"%cpp_name.
Definition fn_inc_check_orig_sat      : obj_name := "CaDiCaL::IncrementalKernel::check_phases_orig_sat()"%cpp_name.
Definition fn_inc_commit_phases       : obj_name := "CaDiCaL::IncrementalKernel::commit_phases_as_model()"%cpp_name.
Definition fn_inc_lucky_phases        : obj_name := "CaDiCaL::IncrementalKernel::lucky_phases()"%cpp_name.
Definition fn_inc_warmup              : obj_name := "CaDiCaL::IncrementalKernel::warmup_round()"%cpp_name.
Definition fn_inc_walk                : obj_name := "CaDiCaL::IncrementalKernel::walk_round()"%cpp_name.
Definition fn_inc_rephase             : obj_name := "CaDiCaL::IncrementalKernel::rephase_round()"%cpp_name.
Definition fn_inc_flippable_lit       : obj_name := "CaDiCaL::IncrementalKernel::flippable_lit(int)"%cpp_name.
Definition fn_inc_flip_lit            : obj_name := "CaDiCaL::IncrementalKernel::flip_lit(int)"%cpp_name.
Definition fn_inc_preprocess_full     : obj_name := "CaDiCaL::IncrementalKernel::preprocess_full()"%cpp_name.
Definition fn_inc_inprocess_full      : obj_name := "CaDiCaL::IncrementalKernel::inprocess_full()"%cpp_name.
Definition fn_inc_restart_search      : obj_name := "CaDiCaL::IncrementalKernel::restart_search()"%cpp_name.
Definition fn_inc_reduce_search       : obj_name := "CaDiCaL::IncrementalKernel::reduce_search()"%cpp_name.
Definition fn_inc_analyze_shrink      : obj_name := "CaDiCaL::IncrementalKernel::analyze_with_shrink(int)"%cpp_name.
Definition fn_inc_check_assump_con    : obj_name := "CaDiCaL::IncrementalKernel::check_assumptions_and_constraint()"%cpp_name.
Definition fn_inc_decide_search       : obj_name := "CaDiCaL::IncrementalKernel::decide_search()"%cpp_name.
Definition fn_inc_solve               : obj_name := "CaDiCaL::IncrementalKernel::solve()"%cpp_name.

Definition m_inc_ensure_var          : Method := Eval vm_compute in extract_inc_method fn_inc_ensure_var.
Definition m_inc_freeze_lit          : Method := Eval vm_compute in extract_inc_method fn_inc_freeze_lit.
Definition m_inc_melt_lit            : Method := Eval vm_compute in extract_inc_method fn_inc_melt_lit.
Definition m_inc_is_frozen           : Method := Eval vm_compute in extract_inc_method fn_inc_is_frozen.
Definition m_inc_add_lit             : Method := Eval vm_compute in extract_inc_method fn_inc_add_lit.
Definition m_inc_clear_failed_flags  : Method := Eval vm_compute in extract_inc_method fn_inc_clear_failed_flags.
Definition m_inc_assume_lit          : Method := Eval vm_compute in extract_inc_method fn_inc_assume_lit.
Definition m_inc_reset_assumptions   : Method := Eval vm_compute in extract_inc_method fn_inc_reset_assumptions.
Definition m_inc_constrain_lit       : Method := Eval vm_compute in extract_inc_method fn_inc_constrain_lit.
Definition m_inc_failed_constraint   : Method := Eval vm_compute in extract_inc_method fn_inc_failed_constraint.
Definition m_inc_reset_constraint    : Method := Eval vm_compute in extract_inc_method fn_inc_reset_constraint.
Definition m_inc_val_lit             : Method := Eval vm_compute in extract_inc_method fn_inc_val_lit.
Definition m_inc_failed_lit          : Method := Eval vm_compute in extract_inc_method fn_inc_failed_lit.
Definition m_inc_assign_root_unit    : Method := Eval vm_compute in extract_inc_method fn_inc_assign_root_unit.
Definition m_inc_ingest_clause_slice : Method := Eval vm_compute in extract_inc_method fn_inc_ingest_clause_slice.
Definition m_inc_push_tagged_ext_cid : Method := Eval vm_compute in extract_inc_method fn_inc_push_tagged_ext_cid.
Definition m_inc_restore_and_sync    : Method := Eval vm_compute in extract_inc_method fn_inc_restore_and_sync.
Definition m_inc_simplify_root       : Method := Eval vm_compute in extract_inc_method fn_inc_simplify_root.
Definition m_inc_build_occ           : Method := Eval vm_compute in extract_inc_method fn_inc_build_occ.
Definition m_inc_drop_redundant      : Method := Eval vm_compute in extract_inc_method fn_inc_drop_redundant.
Definition m_inc_subst_equiv         : Method := Eval vm_compute in extract_inc_method fn_inc_subst_equiv.
Definition m_inc_trace_marked        : Method := Eval vm_compute in extract_inc_method fn_inc_trace_marked.
Definition m_inc_analyze_final_lit   : Method := Eval vm_compute in extract_inc_method fn_inc_analyze_final_lit.
Definition m_inc_analyze_final_cl    : Method := Eval vm_compute in extract_inc_method fn_inc_analyze_final_cl.
Definition m_inc_analyze_final_con   : Method := Eval vm_compute in extract_inc_method fn_inc_analyze_final_con.
Definition m_inc_deduplicate         : Method := Eval vm_compute in extract_inc_method fn_inc_deduplicate.
Definition m_inc_transred            : Method := Eval vm_compute in extract_inc_method fn_inc_transred.
Definition m_inc_htr                 : Method := Eval vm_compute in extract_inc_method fn_inc_htr.
Definition m_inc_hbr_probe           : Method := Eval vm_compute in extract_inc_method fn_inc_hbr_probe.
Definition m_inc_backbone            : Method := Eval vm_compute in extract_inc_method fn_inc_backbone.
Definition m_inc_instantiate         : Method := Eval vm_compute in extract_inc_method fn_inc_instantiate.
Definition m_inc_shrink_learnt       : Method := Eval vm_compute in extract_inc_method fn_inc_shrink_learnt.
Definition m_inc_congruence          : Method := Eval vm_compute in extract_inc_method fn_inc_congruence.
Definition m_inc_sweep               : Method := Eval vm_compute in extract_inc_method fn_inc_sweep.
Definition m_inc_condition           : Method := Eval vm_compute in extract_inc_method fn_inc_condition.
Definition m_inc_cover               : Method := Eval vm_compute in extract_inc_method fn_inc_cover.
Definition m_inc_factor              : Method := Eval vm_compute in extract_inc_method fn_inc_factor.
Definition m_inc_elimfast            : Method := Eval vm_compute in extract_inc_method fn_inc_elimfast.
Definition m_inc_check_cand_sat      : Method := Eval vm_compute in extract_inc_method fn_inc_check_cand_sat.
Definition m_inc_check_orig_sat      : Method := Eval vm_compute in extract_inc_method fn_inc_check_orig_sat.
Definition m_inc_commit_phases       : Method := Eval vm_compute in extract_inc_method fn_inc_commit_phases.
Definition m_inc_lucky_phases        : Method := Eval vm_compute in extract_inc_method fn_inc_lucky_phases.
Definition m_inc_warmup              : Method := Eval vm_compute in extract_inc_method fn_inc_warmup.
Definition m_inc_walk                : Method := Eval vm_compute in extract_inc_method fn_inc_walk.
Definition m_inc_rephase             : Method := Eval vm_compute in extract_inc_method fn_inc_rephase.
Definition m_inc_flippable_lit       : Method := Eval vm_compute in extract_inc_method fn_inc_flippable_lit.
Definition m_inc_flip_lit            : Method := Eval vm_compute in extract_inc_method fn_inc_flip_lit.
Definition m_inc_preprocess_full     : Method := Eval vm_compute in extract_inc_method fn_inc_preprocess_full.
Definition m_inc_inprocess_full      : Method := Eval vm_compute in extract_inc_method fn_inc_inprocess_full.
Definition m_inc_restart_search      : Method := Eval vm_compute in extract_inc_method fn_inc_restart_search.
Definition m_inc_reduce_search       : Method := Eval vm_compute in extract_inc_method fn_inc_reduce_search.
Definition m_inc_analyze_shrink      : Method := Eval vm_compute in extract_inc_method fn_inc_analyze_shrink.
Definition m_inc_check_assump_con    : Method := Eval vm_compute in extract_inc_method fn_inc_check_assump_con.
Definition m_inc_decide_search       : Method := Eval vm_compute in extract_inc_method fn_inc_decide_search.
Definition m_inc_solve               : Method := Eval vm_compute in extract_inc_method fn_inc_solve.

Lemma m_inc_ensure_var_in_tu          : inc_tu.(symbols) !! fn_inc_ensure_var          = Some (Omethod m_inc_ensure_var).          Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_freeze_lit_in_tu          : inc_tu.(symbols) !! fn_inc_freeze_lit          = Some (Omethod m_inc_freeze_lit).          Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_melt_lit_in_tu            : inc_tu.(symbols) !! fn_inc_melt_lit            = Some (Omethod m_inc_melt_lit).            Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_is_frozen_in_tu           : inc_tu.(symbols) !! fn_inc_is_frozen           = Some (Omethod m_inc_is_frozen).           Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_add_lit_in_tu             : inc_tu.(symbols) !! fn_inc_add_lit             = Some (Omethod m_inc_add_lit).             Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_clear_failed_flags_in_tu  : inc_tu.(symbols) !! fn_inc_clear_failed_flags  = Some (Omethod m_inc_clear_failed_flags).  Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_assume_lit_in_tu          : inc_tu.(symbols) !! fn_inc_assume_lit          = Some (Omethod m_inc_assume_lit).          Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_reset_assumptions_in_tu   : inc_tu.(symbols) !! fn_inc_reset_assumptions   = Some (Omethod m_inc_reset_assumptions).   Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_constrain_lit_in_tu       : inc_tu.(symbols) !! fn_inc_constrain_lit       = Some (Omethod m_inc_constrain_lit).       Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_failed_constraint_in_tu   : inc_tu.(symbols) !! fn_inc_failed_constraint   = Some (Omethod m_inc_failed_constraint).   Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_reset_constraint_in_tu    : inc_tu.(symbols) !! fn_inc_reset_constraint    = Some (Omethod m_inc_reset_constraint).    Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_val_lit_in_tu             : inc_tu.(symbols) !! fn_inc_val_lit             = Some (Omethod m_inc_val_lit).             Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_failed_lit_in_tu          : inc_tu.(symbols) !! fn_inc_failed_lit          = Some (Omethod m_inc_failed_lit).          Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_assign_root_unit_in_tu    : inc_tu.(symbols) !! fn_inc_assign_root_unit    = Some (Omethod m_inc_assign_root_unit).    Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_ingest_clause_slice_in_tu : inc_tu.(symbols) !! fn_inc_ingest_clause_slice = Some (Omethod m_inc_ingest_clause_slice). Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_push_tagged_ext_cid_in_tu : inc_tu.(symbols) !! fn_inc_push_tagged_ext_cid = Some (Omethod m_inc_push_tagged_ext_cid). Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_restore_and_sync_in_tu    : inc_tu.(symbols) !! fn_inc_restore_and_sync    = Some (Omethod m_inc_restore_and_sync).    Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_simplify_root_in_tu       : inc_tu.(symbols) !! fn_inc_simplify_root       = Some (Omethod m_inc_simplify_root).       Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_build_occ_in_tu           : inc_tu.(symbols) !! fn_inc_build_occ           = Some (Omethod m_inc_build_occ).           Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_drop_redundant_in_tu      : inc_tu.(symbols) !! fn_inc_drop_redundant      = Some (Omethod m_inc_drop_redundant).      Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_subst_equiv_in_tu         : inc_tu.(symbols) !! fn_inc_subst_equiv         = Some (Omethod m_inc_subst_equiv).         Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_trace_marked_in_tu        : inc_tu.(symbols) !! fn_inc_trace_marked        = Some (Omethod m_inc_trace_marked).        Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_analyze_final_lit_in_tu   : inc_tu.(symbols) !! fn_inc_analyze_final_lit   = Some (Omethod m_inc_analyze_final_lit).   Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_analyze_final_cl_in_tu    : inc_tu.(symbols) !! fn_inc_analyze_final_cl    = Some (Omethod m_inc_analyze_final_cl).    Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_analyze_final_con_in_tu   : inc_tu.(symbols) !! fn_inc_analyze_final_con   = Some (Omethod m_inc_analyze_final_con).   Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_deduplicate_in_tu         : inc_tu.(symbols) !! fn_inc_deduplicate         = Some (Omethod m_inc_deduplicate).         Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_transred_in_tu            : inc_tu.(symbols) !! fn_inc_transred            = Some (Omethod m_inc_transred).            Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_htr_in_tu                 : inc_tu.(symbols) !! fn_inc_htr                 = Some (Omethod m_inc_htr).                 Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_hbr_probe_in_tu           : inc_tu.(symbols) !! fn_inc_hbr_probe           = Some (Omethod m_inc_hbr_probe).           Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_backbone_in_tu            : inc_tu.(symbols) !! fn_inc_backbone            = Some (Omethod m_inc_backbone).            Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_instantiate_in_tu         : inc_tu.(symbols) !! fn_inc_instantiate         = Some (Omethod m_inc_instantiate).         Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_shrink_learnt_in_tu       : inc_tu.(symbols) !! fn_inc_shrink_learnt       = Some (Omethod m_inc_shrink_learnt).       Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_congruence_in_tu          : inc_tu.(symbols) !! fn_inc_congruence          = Some (Omethod m_inc_congruence).          Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_sweep_in_tu               : inc_tu.(symbols) !! fn_inc_sweep               = Some (Omethod m_inc_sweep).               Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_condition_in_tu           : inc_tu.(symbols) !! fn_inc_condition           = Some (Omethod m_inc_condition).           Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_cover_in_tu               : inc_tu.(symbols) !! fn_inc_cover               = Some (Omethod m_inc_cover).               Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_factor_in_tu              : inc_tu.(symbols) !! fn_inc_factor              = Some (Omethod m_inc_factor).              Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_elimfast_in_tu            : inc_tu.(symbols) !! fn_inc_elimfast            = Some (Omethod m_inc_elimfast).            Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_check_cand_sat_in_tu      : inc_tu.(symbols) !! fn_inc_check_cand_sat      = Some (Omethod m_inc_check_cand_sat).      Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_check_orig_sat_in_tu      : inc_tu.(symbols) !! fn_inc_check_orig_sat      = Some (Omethod m_inc_check_orig_sat).      Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_commit_phases_in_tu       : inc_tu.(symbols) !! fn_inc_commit_phases       = Some (Omethod m_inc_commit_phases).       Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_lucky_phases_in_tu        : inc_tu.(symbols) !! fn_inc_lucky_phases        = Some (Omethod m_inc_lucky_phases).        Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_warmup_in_tu              : inc_tu.(symbols) !! fn_inc_warmup              = Some (Omethod m_inc_warmup).              Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_walk_in_tu                : inc_tu.(symbols) !! fn_inc_walk                = Some (Omethod m_inc_walk).                Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_rephase_in_tu             : inc_tu.(symbols) !! fn_inc_rephase             = Some (Omethod m_inc_rephase).             Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_flippable_lit_in_tu       : inc_tu.(symbols) !! fn_inc_flippable_lit       = Some (Omethod m_inc_flippable_lit).       Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_flip_lit_in_tu            : inc_tu.(symbols) !! fn_inc_flip_lit            = Some (Omethod m_inc_flip_lit).            Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_preprocess_full_in_tu     : inc_tu.(symbols) !! fn_inc_preprocess_full     = Some (Omethod m_inc_preprocess_full).     Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_inprocess_full_in_tu      : inc_tu.(symbols) !! fn_inc_inprocess_full      = Some (Omethod m_inc_inprocess_full).      Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_restart_search_in_tu      : inc_tu.(symbols) !! fn_inc_restart_search      = Some (Omethod m_inc_restart_search).      Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_reduce_search_in_tu       : inc_tu.(symbols) !! fn_inc_reduce_search       = Some (Omethod m_inc_reduce_search).       Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_analyze_shrink_in_tu      : inc_tu.(symbols) !! fn_inc_analyze_shrink      = Some (Omethod m_inc_analyze_shrink).      Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_check_assump_con_in_tu    : inc_tu.(symbols) !! fn_inc_check_assump_con    = Some (Omethod m_inc_check_assump_con).    Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_decide_search_in_tu       : inc_tu.(symbols) !! fn_inc_decide_search       = Some (Omethod m_inc_decide_search).       Proof. vm_compute; reflexivity. Qed.
Lemma m_inc_solve_in_tu               : inc_tu.(symbols) !! fn_inc_solve               = Some (Omethod m_inc_solve).               Proof. vm_compute; reflexivity. Qed.

(* ========================================================================== *)
(** ** 3. `this->k->...` Pointer-Indirection BRiCk Combinators                *)
(* ========================================================================== *)

Section IndirectionCombinators.
  Context `{Σ : cpp_logic} {σ : genv}.

  #[local] Abbreviation _field := (@o_field σ).

  Definition k_ptr_ty : type := Tptr (Tnamed kernel_cls).

  Definition k_expr : Expr :=
    Ecast Cl2r
      (Emember true (Ethis (Tptr (Tnamed inc_cls)))
         (field_name.Id "k") false k_ptr_ty).

  (** 3a. Evaluate `this->k` as a `Vptr kp` operand and as `read_arrow`: *)
  Lemma wp_op_this_k_ptr (tu : translation_unit) (ρ : region)
      (this kp : ptr) (qfk qs : Qp) K :
    _this ρ = this ->
    this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    (this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
     this |-> structR inc_cls qs$m -* K (Vptr kp) FreeTemps.id)
    |-- wp_operand tu ρ k_expr K.
  Proof.
    intros Hthis. iIntros "(Hk & Hst & HK)".
    unfold k_expr.
    iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow _ _ _ _ _ false with "[$Hst Hk HK]"); [exact Hthis|].
    iIntros "Hst". cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to k_ptr_ty (this ,, _field (Field inc_cls (field_name.Id "k"))))
                 with "Hk") as "#Href".
    iSplitR; [iExact "Href"|].
    iExists (Vptr kp).
    iSplit; [iExists (cQp.mk false qfk); iSplitL "Hk"; [iExact "Hk" | done]
            | iApply ("HK" with "Hk Hst")].
  Qed.

  Lemma wp_k_read_arrow (tu : translation_unit) (ρ : region)
      (this kp : ptr) (qfk qs qks : Qp) K :
    _this ρ = this ->
    this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    (this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
     this |-> structR inc_cls qs$m -*
     kp |-> structR kernel_cls qks$m -*
     K kp FreeTemps.id)
    |-- read_arrow tu ρ true k_expr K.
  Proof.
    intros Hthis. iIntros "(Hk & Hst & Hkst & HK)".
    iDestruct (structR_reference_to with "Hkst") as "#Href_kst".
    cbn [read_arrow].
    iApply (wp_op_this_k_ptr tu ρ this kp qfk qs with "[$Hk $Hst Hkst HK]"); [exact Hthis|].
    iIntros "Hk Hst". cbn.
    repeat (iSplitR; [first [done | iExact "Href_kst"]|]).
    iApply ("HK" with "Hk Hst Hkst").
  Qed.

  (** 3b. Read `this->k->fnm` (`int`, `bool`, `int*`): *)
  Lemma wp_op_k_field_int (tu : translation_unit) (ρ : region)
      (fnm : PrimString.string)
      (this kp : ptr) (qfk qs qks qf : Qp) (z : Z) K :
    _this ρ = this ->
    this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    kp ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint z) **
    (this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
     this |-> structR inc_cls qs$m -*
     kp |-> structR kernel_cls qks$m -*
     kp ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint z) -*
     K (Vint z) FreeTemps.id)
    |-- wp_operand tu ρ
          (Ecast Cl2r (Emember true k_expr (field_name.Id fnm) false Tint)) K.
  Proof.
    intros Hthis. iIntros "(Hk & Hst & Hkst & Hf & HK)".
    iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_member; [reflexivity|].
    iApply (wp_k_read_arrow tu ρ this kp qfk qs qks with "[$Hk $Hst $Hkst Hf HK]"); [exact Hthis|].
    iIntros "Hk Hst Hkst". cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tint (kp ,, _field (Field kernel_cls (field_name.Id fnm))))
                 with "Hf") as "#Href".
    iSplitR; [iExact "Href"|].
    iExists (Vint z).
    iSplit; [iExists (cQp.mk false qf); iSplitL "Hf"; [iExact "Hf" | done]
            | iApply ("HK" with "Hk Hst Hkst Hf")].
  Qed.

  Lemma wp_op_k_field_int_ft (tu : translation_unit) (ρ : region)
      (fnm : PrimString.string)
      (this kp : ptr) (qfk qs qks qf : Qp) (z : Z) (R : mpred) K :
    _this ρ = this ->
    (this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) **
     this |-> structR inc_cls qs$m **
     kp |-> structR kernel_cls qks$m **
     kp ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint z) **
     R) **
    (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -*
       (this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) **
        this |-> structR inc_cls qs$m **
        kp |-> structR kernel_cls qks$m **
        kp ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint z) **
        R) -* K (Vint z) ft)
    |-- wp_operand tu ρ
          (Ecast Cl2r (Emember true k_expr (field_name.Id fnm) false Tint)) K.
  Proof.
    intros Hthis. iIntros "[(Hk & Hst & Hkst & Hf & HR) HK]".
    iApply (wp_op_k_field_int tu ρ fnm this kp qfk qs qks qf z
              with "[$Hk $Hst $Hkst $Hf HR HK]"); [exact Hthis|].
    iIntros "Hk Hst Hkst Hf".
    iApply ("HK" with "[%] [$Hk $Hst $Hkst $Hf $HR]"); exact (ft_nop_id tu).
  Qed.

  Lemma wp_op_k_field_bool (tu : translation_unit) (ρ : region)
      (fnm : PrimString.string)
      (this kp : ptr) (qfk qs qks qf : Qp) (b : bool) K :
    _this ρ = this ->
    this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    kp ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tbool qf$m (Vbool b) **
    (this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
     this |-> structR inc_cls qs$m -*
     kp |-> structR kernel_cls qks$m -*
     kp ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tbool qf$m (Vbool b) -*
     K (Vbool b) FreeTemps.id)
    |-- wp_operand tu ρ
          (Ecast Cl2r (Emember true k_expr (field_name.Id fnm) false Tbool)) K.
  Proof.
    intros Hthis. iIntros "(Hk & Hst & Hkst & Hf & HK)".
    iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_member; [reflexivity|].
    iApply (wp_k_read_arrow tu ρ this kp qfk qs qks with "[$Hk $Hst $Hkst Hf HK]"); [exact Hthis|].
    iIntros "Hk Hst Hkst". cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tbool (kp ,, _field (Field kernel_cls (field_name.Id fnm))))
                 with "Hf") as "#Href".
    iSplitR; [iExact "Href"|].
    iExists (Vbool b).
    iSplit; [iExists (cQp.mk false qf); iSplitL "Hf"; [iExact "Hf" | done]
            | iApply ("HK" with "Hk Hst Hkst Hf")].
  Qed.

  Lemma wp_op_k_field_bool_ft (tu : translation_unit) (ρ : region)
      (fnm : PrimString.string)
      (this kp : ptr) (qfk qs qks qf : Qp) (b : bool) (R : mpred) K :
    _this ρ = this ->
    (this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) **
     this |-> structR inc_cls qs$m **
     kp |-> structR kernel_cls qks$m **
     kp ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tbool qf$m (Vbool b) **
     R) **
    (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -*
       (this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) **
        this |-> structR inc_cls qs$m **
        kp |-> structR kernel_cls qks$m **
        kp ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tbool qf$m (Vbool b) **
        R) -* K (Vbool b) ft)
    |-- wp_operand tu ρ
          (Ecast Cl2r (Emember true k_expr (field_name.Id fnm) false Tbool)) K.
  Proof.
    intros Hthis. iIntros "[(Hk & Hst & Hkst & Hf & HR) HK]".
    iApply (wp_op_k_field_bool tu ρ fnm this kp qfk qs qks qf b
              with "[$Hk $Hst $Hkst $Hf HR HK]"); [exact Hthis|].
    iIntros "Hk Hst Hkst Hf".
    iApply ("HK" with "[%] [$Hk $Hst $Hkst $Hf $HR]"); exact (ft_nop_id tu).
  Qed.

  Lemma wp_op_k_field_ptr (tu : translation_unit) (ρ : region)
      (fnm : PrimString.string)
      (this kp arr_p : ptr) (qfk qs qks qf : Qp) K :
    _this ρ = this ->
    this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    kp ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
    (this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
     this |-> structR inc_cls qs$m -*
     kp |-> structR kernel_cls qks$m -*
     kp ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) -*
     K (Vptr arr_p) FreeTemps.id)
    |-- wp_operand tu ρ
          (Ecast Cl2r (Emember true k_expr (field_name.Id fnm) false (Tptr Tint))) K.
  Proof.
    intros Hthis. iIntros "(Hk & Hst & Hkst & Hf & HK)".
    iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_member; [reflexivity|].
    iApply (wp_k_read_arrow tu ρ this kp qfk qs qks with "[$Hk $Hst $Hkst Hf HK]"); [exact Hthis|].
    iIntros "Hk Hst Hkst". cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to (Tptr Tint) (kp ,, _field (Field kernel_cls (field_name.Id fnm))))
                 with "Hf") as "#Href".
    iSplitR; [iExact "Href"|].
    iExists (Vptr arr_p).
    iSplit; [iExists (cQp.mk false qf); iSplitL "Hf"; [iExact "Hf" | done]
            | iApply ("HK" with "Hk Hst Hkst Hf")].
  Qed.

  (** 3c. Read `this->k->arr_nm[idx_e]`: *)
  Lemma wp_op_k_arr_int (tu : translation_unit) (ρ : region)
      (arr_nm : PrimString.string) (idx_e : Expr)
      (this kp arr_p : ptr) (qfk qs qks qf qa : Qp)
      (xs : list Z) (idx z : Z) (P : mpred) K :
    _this ρ = this ->
    decltype.of_expr idx_e = Some Tint ->
    0 <= idx ->
    xs !! Z.to_nat idx = Some z ->
    (forall K_i,
       P ** (Forall ft_i : FreeTemps.t, [| ft_nop tu ft_i |] -* P -* K_i (Vint idx) ft_i)
       |-- wp_operand tu ρ idx_e K_i) ->
    this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    kp ,, _field (Field kernel_cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
    arr_p |-> arrayR Tint (fun x => primR Tint qa$m (Vint x)) xs **
    P **
    (Forall ft : FreeTemps.t,
       [| ft_nop tu ft |] -*
       this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       this |-> structR inc_cls qs$m -*
       kp |-> structR kernel_cls qks$m -*
       kp ,, _field (Field kernel_cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) -*
       arr_p |-> arrayR Tint (fun x => primR Tint qa$m (Vint x)) xs -*
       P -*
       K (Vint z) ft)
    |-- wp_operand tu ρ
          (Ecast Cl2r
            (Esubscript
              (Ecast Cl2r (Emember true k_expr (field_name.Id arr_nm) false (Tptr Tint)))
              idx_e Tint)) K.
  Proof.
    intros Hthis Hty_i Hge Hlook Hidx_e.
    iIntros "(Hk & Hst & Hkst & Hfp & Harr & HP & HK)".
    iDestruct (arrayR_read_int arr_p qa xs idx z Hge Hlook with "Harr") as "[Hcell Hclose]".
    iDestruct (observe (reference_to Tint (arr_p .[ Tint ! idx ])) with "Hcell") as "#Href_cell".
    assert (Hsc :
      subscript_scheme
        (Ecast Cl2r (Emember true k_expr (field_name.Id arr_nm) false (Tptr Tint)))
        idx_e = Some (true, Prvalue, Tint)).
    { unfold subscript_scheme, decltype_of_expr; cbn; rewrite Hty_i; reflexivity. }
    assert (Hsub_dt :
      decltype.of_expr
        (Esubscript
          (Ecast Cl2r (Emember true k_expr (field_name.Id arr_nm) false (Tptr Tint)))
          idx_e Tint) = Some (Tref Tint)).
    { change (decltype.of_expr (Esubscript ?a ?b ?t)) with
        (decltype.internal.of_subscript decltype.of_expr a b t).
      unfold decltype.internal.of_subscript; rewrite Hty_i; reflexivity. }
    assert (Hsub_ty :
      type_of
        (Esubscript
          (Ecast Cl2r (Emember true k_expr (field_name.Id arr_nm) false (Tptr Tint)))
          idx_e Tint) = Tint).
    { unfold type_of, exprtype_of_expr, decltype_of_expr; rewrite Hsub_dt; reflexivity. }
    iApply wp_operand_cast_l2r_prim.
    rewrite Hsub_ty.
    iApply wp_glval_lval;
      [unfold valcat_of, exprtype_of_expr, decltype_of_expr; rewrite Hsub_dt; reflexivity|].
    iApply (wp_lval_subscript _ _ _ true Prvalue _ Tint); [exact Hsc|].
    iApply eval2_intro.
    iSplit.
    - unfold wp_ptr, wp_int.
      iApply (wp_op_k_field_ptr tu ρ arr_nm this kp arr_p qfk qs qks qf
                with "[$Hk $Hst $Hkst $Hfp Hcell Hclose HP HK]"); [exact Hthis|].
      iIntros "Hk Hst Hkst Hfp". iExists arr_p. iSplitR; [done|].
      iApply (Hidx_e with "[$HP Hk Hst Hkst Hfp Hcell Hclose HK]").
      iIntros (ft_i Hft_i) "HP". iExists idx. iSplitR; [done|].
      cbn [erase_qualifiers]. iSplitR; [iExact "Href_cell"|].
      iExists (Vint z). iSplit; [iExists (cQp.mk false qa); iSplitL "Hcell"; [iExact "Hcell" | done]|].
      iDestruct ("Hclose" with "Hcell") as "Harr".
      iApply ("HK" with "[%] Hk Hst Hkst Hfp Harr HP").
      exact (ft_nop_seq tu _ _ Hft_i (ft_nop_id tu)).
    - unfold wp_ptr, wp_int.
      iApply (Hidx_e with "[$HP Hk Hst Hkst Hfp Hcell Hclose HK]").
      iIntros (ft_i Hft_i) "HP". iExists idx. iSplitR; [done|].
      iApply (wp_op_k_field_ptr tu ρ arr_nm this kp arr_p qfk qs qks qf
                with "[$Hk $Hst $Hkst $Hfp Hcell Hclose HP HK]"); [exact Hthis|].
      iIntros "Hk Hst Hkst Hfp". iExists arr_p. iSplitR; [done|].
      cbn [erase_qualifiers]. iSplitR; [iExact "Href_cell"|].
      iExists (Vint z). iSplit; [iExists (cQp.mk false qa); iSplitL "Hcell"; [iExact "Hcell" | done]|].
      iDestruct ("Hclose" with "Hcell") as "Harr".
      iApply ("HK" with "[%] Hk Hst Hkst Hfp Harr HP").
      exact (ft_nop_seq tu _ _ (ft_nop_id tu) Hft_i).
  Qed.

  Lemma wp_op_k_arr_local_int_ft (tu : translation_unit) (ρ : region)
      (arr_nm : PrimString.string) (idx_nm : ident)
      (this kp arr_p idx_p : ptr) (qfk qs qks qf qa qi : Qp)
      (xs : list Z) (idx z : Z) (R : mpred) K :
    _this ρ = this ->
    _local ρ idx_nm = idx_p ->
    0 <= idx ->
    xs !! Z.to_nat idx = Some z ->
    (this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) **
     this |-> structR inc_cls qs$m **
     kp |-> structR kernel_cls qks$m **
     kp ,, _field (Field kernel_cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
     arr_p |-> arrayR Tint (fun x => primR Tint qa$m (Vint x)) xs **
     idx_p |-> primR Tint qi$m (Vint idx) **
     R) **
    (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -*
       (this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) **
        this |-> structR inc_cls qs$m **
        kp |-> structR kernel_cls qks$m **
        kp ,, _field (Field kernel_cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
        arr_p |-> arrayR Tint (fun x => primR Tint qa$m (Vint x)) xs **
        idx_p |-> primR Tint qi$m (Vint idx) **
        R) -* K (Vint z) ft)
    |-- wp_operand tu ρ
          (Ecast Cl2r
            (Esubscript
              (Ecast Cl2r (Emember true k_expr (field_name.Id arr_nm) false (Tptr Tint)))
              (Ecast Cl2r (Evar idx_nm Tint)) Tint)) K.
  Proof.
    intros Hthis Hloc Hge Hlook.
    iIntros "[(Hk & Hst & Hkst & Hfp & Harr & Hidx & HR) HK]".
    iApply (wp_op_k_arr_int tu ρ arr_nm (Ecast Cl2r (Evar idx_nm Tint))
              this kp arr_p qfk qs qks qf qa xs idx z
              (idx_p |-> primR Tint qi$m (Vint idx) ** R)
              with "[$Hk $Hst $Hkst $Hfp $Harr $Hidx $HR HK]");
      [exact Hthis | reflexivity | exact Hge | exact Hlook |
       intros Ki; apply (wp_op_local_int_ft tu ρ idx_nm idx_p qi idx R); exact Hloc |].
    iIntros (ft Hft) "Hk Hst Hkst Hfp Harr [Hidx HR]".
    iApply ("HK" with "[%] [$Hk $Hst $Hkst $Hfp $Harr $Hidx $HR]"); exact Hft.
  Qed.

  (** 3d. Write `this->k->fnm = rhs; ss` (`int` & `bool`): *)
  Lemma wp_block_assign_k_field_int_r (tu : translation_unit) (ρ : region)
      (fnm : PrimString.string) (rhs : Expr)
      (ss : list Stmt) (K : Kpred)
      (this kp : ptr) (qfk qs qks : Qp) (old_z new_z : Z) (P : mpred) :
    language_version tu = lang_version.Cpp17 ->
    _this ρ = this ->
    (forall K_r,
       (this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) **
        this |-> structR inc_cls qs$m **
        kp |-> structR kernel_cls qks$m **
        kp ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tint 1$m (Vint old_z) **
        P) **
       (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -*
          (this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) **
           this |-> structR inc_cls qs$m **
           kp |-> structR kernel_cls qks$m **
           kp ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tint 1$m (Vint old_z) **
           P) -* K_r (Vint new_z) ft)
       |-- wp_operand tu ρ rhs K_r) ->
    this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    kp ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tint 1$m (Vint old_z) **
    P **
    (this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
     this |-> structR inc_cls qs$m -*
     kp |-> structR kernel_cls qks$m -*
     kp ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tint 1$m (Vint new_z) -*
     P -* wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Eassign
            (Emember true k_expr (field_name.Id fnm) false Tint)
            rhs Tint) :: ss) K.
  Proof.
    intros Hver Hthis Hrhs.
    iIntros "(Hk & Hst & Hkst & Hf & HP & Hnext)".
    iEval (rewrite wp_block_unfold).
    iModIntro. iNext. iModIntro.
    iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of is_bf_glvalue].
    iApply wp_lval_assign.
    rewrite Hver /=.
    unfold WPE.Mseq.
    iApply (Hrhs with "[$Hk $Hst $Hkst $Hf $HP Hnext]").
    iIntros (ft Hft) "(Hk & Hst & Hkst & Hf & HP)".
    iApply wp_lval_member; [reflexivity|].
    iApply (wp_k_read_arrow tu ρ this kp qfk qs qks
              with "[$Hk $Hst $Hkst Hf HP Hnext]"); [exact Hthis|].
    iIntros "Hk Hst Hkst". cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tint (kp ,, _field (Field kernel_cls (field_name.Id fnm))))
                 with "Hf") as "#Href".
    iSplitR; [iExact "Href"|].
    iEval (rewrite primR_anyR) in "Hf".
    iFrame "Hf".
    iIntros "Hnew".
    iDestruct (tptstoR_primR_int with "Hnew") as "Hnew".
    iApply (ft_nop_seq tu _ _ (ft_nop_id tu) Hft).
    cbn [Kseq Kseq_inner].
    iApply wp_block_fupd_mono.
    iApply ("Hnext" with "Hk Hst Hkst Hnew HP").
  Qed.

  Lemma wp_block_assign_k_field_bool_r (tu : translation_unit) (ρ : region)
      (fnm : PrimString.string) (rhs : Expr)
      (ss : list Stmt) (K : Kpred)
      (this kp : ptr) (qfk qs qks : Qp) (old_b new_b : bool) (P : mpred) :
    language_version tu = lang_version.Cpp17 ->
    _this ρ = this ->
    (forall K_r,
       (this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) **
        this |-> structR inc_cls qs$m **
        kp |-> structR kernel_cls qks$m **
        kp ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tbool 1$m (Vbool old_b) **
        P) **
       (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -*
          (this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) **
           this |-> structR inc_cls qs$m **
           kp |-> structR kernel_cls qks$m **
           kp ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tbool 1$m (Vbool old_b) **
           P) -* K_r (Vbool new_b) ft)
       |-- wp_operand tu ρ rhs K_r) ->
    this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    kp ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tbool 1$m (Vbool old_b) **
    P **
    (this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
     this |-> structR inc_cls qs$m -*
     kp |-> structR kernel_cls qks$m -*
     kp ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tbool 1$m (Vbool new_b) -*
     P -* wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Eassign
            (Emember true k_expr (field_name.Id fnm) false Tbool)
            rhs Tbool) :: ss) K.
  Proof.
    intros Hver Hthis Hrhs.
    iIntros "(Hk & Hst & Hkst & Hf & HP & Hnext)".
    iEval (rewrite wp_block_unfold).
    iModIntro. iNext. iModIntro.
    iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of is_bf_glvalue].
    iApply wp_lval_assign.
    rewrite Hver /=.
    unfold WPE.Mseq.
    iApply (Hrhs with "[$Hk $Hst $Hkst $Hf $HP Hnext]").
    iIntros (ft Hft) "(Hk & Hst & Hkst & Hf & HP)".
    iApply wp_lval_member; [reflexivity|].
    iApply (wp_k_read_arrow tu ρ this kp qfk qs qks
              with "[$Hk $Hst $Hkst Hf HP Hnext]"); [exact Hthis|].
    iIntros "Hk Hst Hkst". cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tbool (kp ,, _field (Field kernel_cls (field_name.Id fnm))))
                 with "Hf") as "#Href".
    iSplitR; [iExact "Href"|].
    iEval (rewrite primR_anyR) in "Hf".
    iFrame "Hf".
    iIntros "Hnew".
    iDestruct (tptstoR_primR_bool with "Hnew") as "Hnew".
    iApply (ft_nop_seq tu _ _ (ft_nop_id tu) Hft).
    cbn [Kseq Kseq_inner].
    iApply wp_block_fupd_mono.
    iApply ("Hnext" with "Hk Hst Hkst Hnew HP").
  Qed.

  (** 3e. Write `this->k->arr_nm[idx_e] = rhs; ss`: *)
  Lemma wp_block_assign_k_arr_int_r (tu : translation_unit) (ρ : region)
      (arr_nm : PrimString.string) (idx_e rhs : Expr)
      (ss : list Stmt) (K : Kpred)
      (this kp arr_p : ptr) (qfk qs qks qf : Qp)
      (xs : list Z) (idx old_z new_z : Z) (P : mpred) :
    language_version tu = lang_version.Cpp17 ->
    _this ρ = this ->
    decltype.of_expr idx_e = Some Tint ->
    0 <= idx ->
    xs !! Z.to_nat idx = Some old_z ->
    (forall K_r,
       (this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) **
        this |-> structR inc_cls qs$m **
        kp |-> structR kernel_cls qks$m **
        kp ,, _field (Field kernel_cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
        arr_p |-> arrayR Tint (fun x => primR Tint 1$m (Vint x)) xs **
        P) **
       (Forall ft_r : FreeTemps.t, [| ft_nop tu ft_r |] -*
          (this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) **
           this |-> structR inc_cls qs$m **
           kp |-> structR kernel_cls qks$m **
           kp ,, _field (Field kernel_cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
           arr_p |-> arrayR Tint (fun x => primR Tint 1$m (Vint x)) xs **
           P) -* K_r (Vint new_z) ft_r)
       |-- wp_operand tu ρ rhs K_r) ->
    (forall K_i,
       P ** (Forall ft_i : FreeTemps.t, [| ft_nop tu ft_i |] -* P -* K_i (Vint idx) ft_i)
       |-- wp_operand tu ρ idx_e K_i) ->
    this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    kp ,, _field (Field kernel_cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
    arr_p |-> arrayR Tint (fun x => primR Tint 1$m (Vint x)) xs **
    P **
    (this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
     this |-> structR inc_cls qs$m -*
     kp |-> structR kernel_cls qks$m -*
     kp ,, _field (Field kernel_cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) -*
     arr_p |-> arrayR Tint (fun x => primR Tint 1$m (Vint x)) (<[Z.to_nat idx := new_z]> xs) -*
     P -* wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Eassign
            (Esubscript
              (Ecast Cl2r (Emember true k_expr (field_name.Id arr_nm) false (Tptr Tint)))
              idx_e Tint)
            rhs Tint) :: ss) K.
  Proof.
    intros Hver Hthis Hty_i Hge Hlook Hrhs Hidx.
    iIntros "(Hk & Hst & Hkst & Hfp & Harr & HP & Hnext)".
    iEval (rewrite wp_block_unfold).
    iModIntro. iNext. iModIntro.
    iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of is_bf_glvalue].
    iApply wp_lval_assign.
    rewrite Hver /=.
    unfold WPE.Mseq.
    iApply (Hrhs with "[$Hk $Hst $Hkst $Hfp $Harr $HP Hnext]").
    iIntros (ft_r Hft_r) "(Hk & Hst & Hkst & Hfp & Harr & HP)".
    assert (Hsc :
      subscript_scheme
        (Ecast Cl2r (Emember true k_expr (field_name.Id arr_nm) false (Tptr Tint)))
        idx_e = Some (true, Prvalue, Tint)).
    { unfold subscript_scheme, decltype_of_expr; cbn; rewrite Hty_i; reflexivity. }
    iDestruct (arrayR_write_int arr_p xs idx old_z Hge Hlook with "Harr") as "[Hcell Hclose]".
    iDestruct (observe (reference_to Tint (arr_p .[ Tint ! idx ])) with "Hcell") as "#Href_cell".
    iApply (wp_lval_subscript _ _ _ true Prvalue _ Tint); [exact Hsc|].
    rewrite Hver /=.
    unfold WPE.Mseq, wp_ptr, wp_int.
    iApply (wp_op_k_field_ptr tu ρ arr_nm this kp arr_p qfk qs qks qf
              with "[$Hk $Hst $Hkst $Hfp Hcell Hclose HP Hnext]"); [exact Hthis|].
    iIntros "Hk Hst Hkst Hfp". iExists arr_p. iSplitR; [done|].
    iApply (Hidx with "[$HP Hk Hst Hkst Hfp Hcell Hclose Hnext]").
    iIntros (ft_i Hft_i) "HP". iExists idx. iSplitR; [done|].
    cbn [erase_qualifiers]. iSplitR; [iExact "Href_cell"|].
    iEval (rewrite primR_anyR) in "Hcell".
    iFrame "Hcell".
    iIntros "Hnew".
    iDestruct (tptstoR_primR_int with "Hnew") as "Hnew".
    iDestruct ("Hclose" $! new_z with "Hnew") as "Harr".
    iApply (ft_nop_seq tu _ _ (ft_nop_seq tu _ _ Hft_i (ft_nop_id tu)) Hft_r).
    cbn [Kseq Kseq_inner].
    iApply wp_block_fupd_mono.
    iApply ("Hnext" with "Hk Hst Hkst Hfp Harr HP").
  Qed.

  (** 3f. `this->k->fn(args...)` Member Call Combinators (0, 1, 2, 3 args),
      directly accepting `wp_method cadical_core_cpp.source m [kp; ...]` and
      lifting via `wp_method_lift_inc`! *)

  Local Lemma wp_arg_read_inc (ρ : region)
      (ak : ArgKind) (e : Expr) (P : mpred)
      (K : ptr -> FreeTemps.t -> epred) :
    type_of e = ak_type ak ->
    (forall Ke,
       P ** (Forall fte : FreeTemps.t, [| ft_nop inc_tu fte |] -* P -* Ke (ak_val ak) fte)
       |-- wp_operand inc_tu ρ e Ke) ->
    P **
    (Forall (p : ptr) (ft : FreeTemps.t),
       [| ft_nop inc_tu ft |] -*
       p |-> primR (ak_type ak) 1$m (ak_val ak) -*
       P -* K p ft)
    |-- (Forall p : ptr,
           wp_initialize inc_tu ρ (ak_type ak) p e (fun free =>
             K p (if is_trivially_destructible inc_tu (ak_type ak)
                  then free
                  else FreeTemps.delete None (ak_type ak) p >*> free)%free)).
  Proof.
    intros Hty He.
    destruct ak as [z | b]; simpl in *;
      (iIntros "[HP HK]"; iIntros (p);
       iApply wp_initialize_unqualified_intro_val;
         [unfold can_init; rewrite Hty; reflexivity | reflexivity | reflexivity |];
       simpl;
       iApply (He with "[$HP HK]");
       iIntros (fte Hfte) "HP Hfuzz";
       iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hfuzz";
       simpl;
       iApply ("HK" with "[%] Hfuzz HP");
       exact Hfte).
  Qed.

  (** 0-argument `this->k->fn()`: *)
  Lemma wp_op_k_core_mcall0_ft (ρ : region)
      (fn : obj_name) (m : Method) (rk : RetKind)
      (this kp : ptr) (qfk qs qks : Qp)
      (P Qpost : mpred) K :
    _this ρ = this ->
    inc_tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed kernel_cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite (rk_type rk) []))) ->
    is_Some m.(m_body) ->
    (forall Qm : ptr -> epred,
       kp |-> structR kernel_cls qks$m ** P **
       (Forall rp : ptr,
          Qpost -*
          rp |-> primR (rk_type rk) 1$m (rk_val rk) -*
          Qm rp)
       |-- wp_method cadical_core_cpp.source m [kp] Qm) ->
    denoteModule inc_tu **
    this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    P **
    (Forall ft : FreeTemps.t,
       [| ft_nop inc_tu ft |] -*
       this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       this |-> structR inc_cls qs$m -*
       Qpost -*
       K (rk_val rk) ft)
    |-- wp_operand inc_tu ρ
          (Emember_call true
            (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite (rk_type rk) [])))
            k_expr []) K.
  Proof.
    intros Hthis Hsym Hty_eq Hbdy Hmwp.
    iIntros "(#Hmod & Hk & Hst & Hkst & HP & HK)".
    iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall. rewrite cadical_inc_tu_cpp17. iIntros "_". simpl.
    iApply (wp_k_read_arrow inc_tu ρ this kp qfk qs qks
              with "[$Hk $Hst $Hkst HP HK]"); [exact Hthis|].
    iIntros "Hk Hst Hkst". simpl.
    iNext.
    iApply (denoteModule_wp_mfptr inc_tu fn m kernel_cls (rk_type rk) [] [kp]
              with "[$Hmod Hk Hst Hkst HP HK]");
      [exact Hsym | exact Hty_eq | exact Hbdy |].
    iApply wp_method_lift_inc.
    iApply (Hmwp with "[$Hkst $HP Hk Hst HK]").
    iIntros (rp) "HQpost Hrp".
    iApply interp_intro_id.
    rewrite operand_receive.unlock.
    iExists (rk_val rk).
    iDestruct (rk_primR_fuzzy rk rp with "Hrp") as "Hrp".
    destruct rk as [| z | b]; simpl;
      (iSplitL "Hrp";
       [iExact "Hrp" |
        iApply ("HK" with "[%] Hk Hst HQpost");
        exact (ft_nop_seq inc_tu _ _ (ft_nop_id inc_tu) (ft_nop_id inc_tu))]).
  Qed.

  (** 1-argument `this->k->fn(e1)`: *)
  Lemma wp_op_k_core_mcall1_ft (ρ : region)
      (fn : obj_name) (m : Method)
      (ak1 : ArgKind) (rk : RetKind) (e1 : Expr)
      (this kp : ptr) (qfk qs qks : Qp)
      (P Qpost : mpred) K :
    _this ρ = this ->
    inc_tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed kernel_cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite (rk_type rk) [ak_type ak1]))) ->
    is_Some m.(m_body) ->
    type_of e1 = ak_type ak1 ->
    (forall K1,
       P ** (Forall ft1 : FreeTemps.t, [| ft_nop inc_tu ft1 |] -* P -* K1 (ak_val ak1) ft1)
       |-- wp_operand inc_tu ρ e1 K1) ->
    (forall (p1 : ptr) (Qm : ptr -> epred),
       kp |-> structR kernel_cls qks$m **
       p1 |-> primR (ak_type ak1) 1$m (ak_val ak1) **
       P **
       (Forall rp : ptr,
          p1 |-> primR (ak_type ak1) 1$m (ak_val ak1) -*
          Qpost -*
          rp |-> primR (rk_type rk) 1$m (rk_val rk) -*
          Qm rp)
       |-- wp_method cadical_core_cpp.source m [kp; p1] Qm) ->
    denoteModule inc_tu **
    this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    P **
    (Forall ft : FreeTemps.t,
       [| ft_nop inc_tu ft |] -*
       this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       this |-> structR inc_cls qs$m -*
       Qpost -*
       K (rk_val rk) ft)
    |-- wp_operand inc_tu ρ
          (Emember_call true
            (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite (rk_type rk) [ak_type ak1])))
            k_expr [e1]) K.
  Proof.
    intros Hthis Hsym Hty_eq Hbdy Ht1 He1 Hmwp.
    iIntros "(#Hmod & Hk & Hst & Hkst & HP & HK)".
    iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall. rewrite cadical_inc_tu_cpp17. iIntros "_".
    assert (Has1 :
      args_for <$>
        as_function (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite (rk_type rk) [ak_type ak1]))) =
      Some ([ak_type ak1], Ar_Definite)) by (destruct rk, ak1; reflexivity).
    rewrite Has1.
    unfold wp_args. cbn [check_arity setup_args split_at length combine map app eval evaluation_order.order_of evaluation_order.since_cpp17].
    iApply (wp_k_read_arrow inc_tu ρ this kp qfk qs qks
              with "[$Hk $Hst $Hkst HP HK]"); [exact Hthis|].
    iIntros "Hk Hst Hkst". unfold WPE.nd_seqs. cbn [length WPE.nd_seqs'].
    iIntros (pre post q Heq).
    destruct pre as [|x0 [|x1 ?]]; inversion Heq; subst post q; simpl.
    iApply (wp_arg_read_inc ρ ak1 e1 P with "[$HP Hk Hst Hkst HK]"); [exact Ht1 | exact He1 |].
    iIntros (p1 ft1 Hft1) "Hp1 HP".
    assert (Hed :
      FreeTemps.seqs_rev (early_destroy inc_tu (zip_with (fun '(ty, _) p => (ty, p)) [(ak_type ak1, e1)] [p1])) =
      (FreeTemps.delete None (ak_type ak1) p1 >*> FreeTemps.id)%free) by (destruct ak1; reflexivity).
    cbn [split_at app]; cbv beta iota zeta.
    iNext.
    iApply (denoteModule_wp_mfptr inc_tu fn m kernel_cls (rk_type rk) [ak_type ak1] [kp; p1]
              with "[$Hmod Hk Hst Hkst Hp1 HP HK]");
      [exact Hsym | exact Hty_eq | exact Hbdy |].
    iApply wp_method_lift_inc.
    iApply (Hmwp p1 with "[$Hkst $Hp1 $HP Hk Hst HK]").
    iIntros (rp) "Hp1 HQpost Hrp".
    rewrite Hed.
    iApply interp_intro_seq.
    iApply interp_intro_delete.
    iApply (ak_destroy_val inc_tu ak1 p1). iFrame "Hp1".
    iApply interp_intro_id.
    rewrite operand_receive.unlock.
    iExists (rk_val rk).
    iDestruct (rk_primR_fuzzy rk rp with "Hrp") as "Hrp".
    destruct rk as [| zr | br]; simpl;
      (iSplitL "Hrp";
       [iExact "Hrp" |
        iApply ("HK" with "[%] Hk Hst HQpost");
        exact (ft_nop_seq inc_tu _ _ (ft_nop_seq inc_tu _ _ (ft_nop_id inc_tu) Hft1) (ft_nop_id inc_tu))]).
  Qed.

  (** 2-argument `this->k->fn(e1, e2)`: *)
  Lemma wp_op_k_core_mcall2 (ρ : region)
      (fn : obj_name) (m : Method)
      (ak1 ak2 : ArgKind) (rk : RetKind) (e1 e2 : Expr)
      (this kp : ptr) (qfk qs qks : Qp)
      (P Qpost : mpred) K :
    _this ρ = this ->
    inc_tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed kernel_cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite (rk_type rk) [ak_type ak1; ak_type ak2]))) ->
    is_Some m.(m_body) ->
    type_of e1 = ak_type ak1 ->
    type_of e2 = ak_type ak2 ->
    (forall K1,
       P ** (Forall ft1 : FreeTemps.t, [| ft_nop inc_tu ft1 |] -* P -* K1 (ak_val ak1) ft1)
       |-- wp_operand inc_tu ρ e1 K1) ->
    (forall K2,
       P ** (Forall ft2 : FreeTemps.t, [| ft_nop inc_tu ft2 |] -* P -* K2 (ak_val ak2) ft2)
       |-- wp_operand inc_tu ρ e2 K2) ->
    (forall (p1 p2 : ptr) (Qm : ptr -> epred),
       kp |-> structR kernel_cls qks$m **
       p1 |-> primR (ak_type ak1) 1$m (ak_val ak1) **
       p2 |-> primR (ak_type ak2) 1$m (ak_val ak2) **
       P **
       (Forall rp : ptr,
          p1 |-> primR (ak_type ak1) 1$m (ak_val ak1) -*
          p2 |-> primR (ak_type ak2) 1$m (ak_val ak2) -*
          Qpost -*
          rp |-> primR (rk_type rk) 1$m (rk_val rk) -*
          Qm rp)
       |-- wp_method cadical_core_cpp.source m [kp; p1; p2] Qm) ->
    denoteModule inc_tu **
    this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    P **
    (Forall ft : FreeTemps.t,
       [| ft_nop inc_tu ft |] -*
       this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       this |-> structR inc_cls qs$m -*
       Qpost -*
       K (rk_val rk) ft)
    |-- wp_operand inc_tu ρ
          (Emember_call true
            (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite (rk_type rk) [ak_type ak1; ak_type ak2])))
            k_expr [e1; e2]) K.
  Proof.
    intros Hthis Hsym Hty_eq Hbdy Ht1 Ht2 He1 He2 Hmwp.
    iIntros "(#Hmod & Hk & Hst & Hkst & HP & HK)".
    iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall. rewrite cadical_inc_tu_cpp17. iIntros "_".
    assert (Has2 :
      args_for <$>
        as_function (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite (rk_type rk) [ak_type ak1; ak_type ak2]))) =
      Some ([ak_type ak1; ak_type ak2], Ar_Definite)) by (destruct rk, ak1, ak2; reflexivity).
    rewrite Has2.
    unfold wp_args. cbn [check_arity setup_args split_at length combine map app eval evaluation_order.order_of evaluation_order.since_cpp17].
    iApply (wp_k_read_arrow inc_tu ρ this kp qfk qs qks
              with "[$Hk $Hst $Hkst HP HK]"); [exact Hthis|].
    iIntros "Hk Hst Hkst". unfold WPE.nd_seqs. cbn [length WPE.nd_seqs'].
    assert (Hed : forall (p1 p2 : ptr),
      FreeTemps.seqs_rev (early_destroy inc_tu
        (zip_with (fun '(ty, _) p => (ty, p)) [(ak_type ak1, e1); (ak_type ak2, e2)] [p1; p2])) =
      (FreeTemps.delete None (ak_type ak2) p2 >*>
       (FreeTemps.delete None (ak_type ak1) p1 >*> FreeTemps.id))%free)
      by (intros; destruct ak1, ak2; reflexivity).
    assert (Hcont2 : forall (p1 p2 : ptr) ft_args,
      ft_nop inc_tu ft_args ->
      denoteModule inc_tu **
      this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) **
      this |-> structR inc_cls qs$m **
      kp |-> structR kernel_cls qks$m **
      p1 |-> primR (ak_type ak1) 1$m (ak_val ak1) **
      p2 |-> primR (ak_type ak2) 1$m (ak_val ak2) **
      P **
      (Forall ft : FreeTemps.t,
         [| ft_nop inc_tu ft |] -*
         this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
         this |-> structR inc_cls qs$m -*
         Qpost -* K (rk_val rk) ft)
      |-- (fun ps fs =>
             let '(pre0, ps0) := split_at 1 ps in
             let ed := FreeTemps.seqs_rev (early_destroy inc_tu
               (zip_with (fun '(ty, _) p => (ty, p))
                  [(ak_type ak1, e1); (ak_type ak2, e2)] ps0)) in
             |> wp_mfptr (Tnamed kernel_cls)
                  (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite (rk_type rk) [ak_type ak1; ak_type ak2])))
                  (_global fn) (pre0 ++ ps0)
                  (fun res => interp inc_tu ed
                    (operand_receive (type_of (Emember_call true
                      (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite (rk_type rk) [ak_type ak1; ak_type ak2])))
                      k_expr [e1; e2])) res
                      (fun v => K v fs))))
            (kp :: [p1; p2]) (ft_args >*> FreeTemps.id)%free).
    { intros p1 p2 ft_args Hft_args.
      iIntros "(#Hmod & Hk & Hst & Hkst & Hp1 & Hp2 & HP & HK)".
      cbn [split_at app]; cbv beta iota zeta.
      iNext.
      iApply (denoteModule_wp_mfptr inc_tu fn m kernel_cls (rk_type rk) [ak_type ak1; ak_type ak2] [kp; p1; p2]
                with "[$Hmod Hk Hst Hkst Hp1 Hp2 HP HK]");
        [exact Hsym | exact Hty_eq | exact Hbdy |].
      iApply wp_method_lift_inc.
      iApply (Hmwp p1 p2 with "[$Hkst $Hp1 $Hp2 $HP Hk Hst HK]").
      iIntros (rp) "Hp1 Hp2 HQpost Hrp".
      rewrite (Hed p1 p2).
      iApply interp_intro_seq. iApply interp_intro_delete.
      iApply (ak_destroy_val inc_tu ak2 p2). iFrame "Hp2".
      iApply interp_intro_seq. iApply interp_intro_delete.
      iApply (ak_destroy_val inc_tu ak1 p1). iFrame "Hp1".
      iApply interp_intro_id.
      rewrite operand_receive.unlock.
      iExists (rk_val rk).
      iDestruct (rk_primR_fuzzy rk rp with "Hrp") as "Hrp".
      destruct rk as [| zr | br]; simpl;
        (iSplitL "Hrp";
         [iExact "Hrp" |
          iApply ("HK" with "[%] Hk Hst HQpost");
          exact (ft_nop_seq inc_tu _ _ Hft_args (ft_nop_id inc_tu))]). }
    iIntros (pre post q Heq).
    destruct pre as [|x0 [|x1 [|x2 ?]]]; inversion Heq; subst; simpl.
    - iApply (wp_arg_read_inc ρ ak1 e1 P with "[$HP Hk Hst Hkst HK]"); [exact Ht1 | exact He1 |].
      iIntros (p1 ft1 Hft1) "Hp1 HP".
      iIntros (pre2 post2 q2 Heq2).
      destruct pre2 as [|y0 [|y1 ?]]; inversion Heq2; subst; simpl.
      iApply (wp_arg_read_inc ρ ak2 e2 P with "[$HP Hk Hst Hkst Hp1 HK]"); [exact Ht2 | exact He2 |].
      iIntros (p2 ft2 Hft2) "Hp2 HP".
      iApply (Hcont2 p1 p2 ((FreeTemps.id >*> ft2) >*> ft1)%free
                (ft_nop_seq inc_tu _ _ (ft_nop_seq inc_tu _ _ (ft_nop_id inc_tu) Hft2) Hft1)
                with "[$Hmod $Hk $Hst $Hkst $Hp1 $Hp2 $HP $HK]").
    - iApply (wp_arg_read_inc ρ ak2 e2 P with "[$HP Hk Hst Hkst HK]"); [exact Ht2 | exact He2 |].
      iIntros (p2 ft2 Hft2) "Hp2 HP".
      iIntros (pre2 post2 q2 Heq2).
      destruct pre2 as [|y0 [|y1 ?]]; inversion Heq2; subst; simpl.
      iApply (wp_arg_read_inc ρ ak1 e1 P with "[$HP Hk Hst Hkst Hp2 HK]"); [exact Ht1 | exact He1 |].
      iIntros (p1 ft1 Hft1) "Hp1 HP".
      iApply (Hcont2 p1 p2 ((FreeTemps.id >*> ft1) >*> ft2)%free
                (ft_nop_seq inc_tu _ _ (ft_nop_seq inc_tu _ _ (ft_nop_id inc_tu) Hft1) Hft2)
                with "[$Hmod $Hk $Hst $Hkst $Hp1 $Hp2 $HP $HK]").
  Qed.

  (** 3-argument `this->k->fn(e1, e2, e3)`: *)
  Lemma wp_op_k_core_mcall3 (ρ : region)
      (fn : obj_name) (m : Method)
      (ak1 ak2 ak3 : ArgKind) (rk : RetKind) (e1 e2 e3 : Expr)
      (this kp : ptr) (qfk qs qks : Qp)
      (P Qpost : mpred) K :
    _this ρ = this ->
    inc_tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed kernel_cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite (rk_type rk) [ak_type ak1; ak_type ak2; ak_type ak3]))) ->
    is_Some m.(m_body) ->
    type_of e1 = ak_type ak1 ->
    type_of e2 = ak_type ak2 ->
    type_of e3 = ak_type ak3 ->
    (forall K1,
       P ** (Forall ft1 : FreeTemps.t, [| ft_nop inc_tu ft1 |] -* P -* K1 (ak_val ak1) ft1)
       |-- wp_operand inc_tu ρ e1 K1) ->
    (forall K2,
       P ** (Forall ft2 : FreeTemps.t, [| ft_nop inc_tu ft2 |] -* P -* K2 (ak_val ak2) ft2)
       |-- wp_operand inc_tu ρ e2 K2) ->
    (forall K3,
       P ** (Forall ft3 : FreeTemps.t, [| ft_nop inc_tu ft3 |] -* P -* K3 (ak_val ak3) ft3)
       |-- wp_operand inc_tu ρ e3 K3) ->
    (forall (p1 p2 p3 : ptr) (Qm : ptr -> epred),
       kp |-> structR kernel_cls qks$m **
       p1 |-> primR (ak_type ak1) 1$m (ak_val ak1) **
       p2 |-> primR (ak_type ak2) 1$m (ak_val ak2) **
       p3 |-> primR (ak_type ak3) 1$m (ak_val ak3) **
       P **
       (Forall rp : ptr,
          p1 |-> primR (ak_type ak1) 1$m (ak_val ak1) -*
          p2 |-> primR (ak_type ak2) 1$m (ak_val ak2) -*
          p3 |-> primR (ak_type ak3) 1$m (ak_val ak3) -*
          Qpost -*
          rp |-> primR (rk_type rk) 1$m (rk_val rk) -*
          Qm rp)
       |-- wp_method cadical_core_cpp.source m [kp; p1; p2; p3] Qm) ->
    denoteModule inc_tu **
    this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    P **
    (Forall ft : FreeTemps.t,
       [| ft_nop inc_tu ft |] -*
       this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       this |-> structR inc_cls qs$m -*
       Qpost -*
       K (rk_val rk) ft)
    |-- wp_operand inc_tu ρ
          (Emember_call true
            (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite (rk_type rk) [ak_type ak1; ak_type ak2; ak_type ak3])))
            k_expr [e1; e2; e3]) K.
  Proof.
    intros Hthis Hsym Hty_eq Hbdy Ht1 Ht2 Ht3 He1 He2 He3 Hmwp.
    iIntros "(#Hmod & Hk & Hst & Hkst & HP & HK)".
    iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall. rewrite cadical_inc_tu_cpp17. iIntros "_".
    assert (Has3 :
      args_for <$>
        as_function (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite (rk_type rk) [ak_type ak1; ak_type ak2; ak_type ak3]))) =
      Some ([ak_type ak1; ak_type ak2; ak_type ak3], Ar_Definite)) by (destruct rk, ak1, ak2, ak3; reflexivity).
    rewrite Has3.
    unfold wp_args. cbn [check_arity setup_args split_at length combine map app eval evaluation_order.order_of evaluation_order.since_cpp17].
    iApply (wp_k_read_arrow inc_tu ρ this kp qfk qs qks
              with "[$Hk $Hst $Hkst HP HK]"); [exact Hthis|].
    iIntros "Hk Hst Hkst". unfold WPE.nd_seqs. cbn [length].
    assert (Hed : forall (p1 p2 p3 : ptr),
      FreeTemps.seqs_rev (early_destroy inc_tu
        (zip_with (fun '(ty, _) p => (ty, p))
           [(ak_type ak1, e1); (ak_type ak2, e2); (ak_type ak3, e3)] [p1; p2; p3])) =
      (FreeTemps.delete None (ak_type ak3) p3 >*>
       (FreeTemps.delete None (ak_type ak2) p2 >*>
        (FreeTemps.delete None (ak_type ak1) p1 >*> FreeTemps.id)))%free)
      by (intros; destruct ak1, ak2, ak3; reflexivity).
    assert (Hcont : forall (p1 p2 p3 : ptr) ft_args,
      ft_nop inc_tu ft_args ->
      denoteModule inc_tu **
      this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) **
      this |-> structR inc_cls qs$m **
      kp |-> structR kernel_cls qks$m **
      p1 |-> primR (ak_type ak1) 1$m (ak_val ak1) **
      p2 |-> primR (ak_type ak2) 1$m (ak_val ak2) **
      p3 |-> primR (ak_type ak3) 1$m (ak_val ak3) **
      P **
      (Forall ft : FreeTemps.t,
         [| ft_nop inc_tu ft |] -*
         this ,, _field (Field inc_cls (field_name.Id "k")) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
         this |-> structR inc_cls qs$m -*
         Qpost -* K (rk_val rk) ft)
      |-- (fun ps fs =>
             let '(pre0, ps0) := split_at 1 ps in
             let ed := FreeTemps.seqs_rev (early_destroy inc_tu
               (zip_with (fun '(ty, _) p => (ty, p))
                  [(ak_type ak1, e1); (ak_type ak2, e2); (ak_type ak3, e3)] ps0)) in
             |> wp_mfptr (Tnamed kernel_cls)
                  (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite (rk_type rk) [ak_type ak1; ak_type ak2; ak_type ak3])))
                  (_global fn) (pre0 ++ ps0)
                  (fun res => interp inc_tu ed
                    (operand_receive (type_of (Emember_call true
                      (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite (rk_type rk) [ak_type ak1; ak_type ak2; ak_type ak3])))
                      k_expr [e1; e2; e3])) res
                      (fun v => K v fs))))
            (kp :: [p1; p2; p3]) (ft_args >*> FreeTemps.id)%free).
    { intros p1 p2 p3 ft_args Hft_args.
      iIntros "(#Hmod & Hk & Hst & Hkst & Hp1 & Hp2 & Hp3 & HP & HK)".
      cbn [split_at app]; cbv beta iota zeta.
      iNext.
      iApply (denoteModule_wp_mfptr inc_tu fn m kernel_cls (rk_type rk) [ak_type ak1; ak_type ak2; ak_type ak3] [kp; p1; p2; p3]
                with "[$Hmod Hk Hst Hkst Hp1 Hp2 Hp3 HP HK]");
        [exact Hsym | exact Hty_eq | exact Hbdy |].
      iApply wp_method_lift_inc.
      iApply (Hmwp p1 p2 p3 with "[$Hkst $Hp1 $Hp2 $Hp3 $HP Hk Hst HK]").
      iIntros (rp) "Hp1 Hp2 Hp3 HQpost Hrp".
      rewrite (Hed p1 p2 p3).
      iApply interp_intro_seq. iApply interp_intro_delete.
      iApply (ak_destroy_val inc_tu ak3 p3). iFrame "Hp3".
      iApply interp_intro_seq. iApply interp_intro_delete.
      iApply (ak_destroy_val inc_tu ak2 p2). iFrame "Hp2".
      iApply interp_intro_seq. iApply interp_intro_delete.
      iApply (ak_destroy_val inc_tu ak1 p1). iFrame "Hp1".
      iApply interp_intro_id.
      rewrite operand_receive.unlock.
      iExists (rk_val rk).
      iDestruct (rk_primR_fuzzy rk rp with "Hrp") as "Hrp".
      destruct rk as [| zr | br]; simpl;
        (iSplitL "Hrp";
         [iExact "Hrp" |
          iApply ("HK" with "[%] Hk Hst HQpost");
          exact (ft_nop_seq inc_tu _ _ Hft_args (ft_nop_id inc_tu))]). }
    cbn [WPE.nd_seqs'].
    iIntros (pre post q Heq).
    destruct pre as [|x0 [|x1 [|x2 [|x3 ?]]]]; inversion Heq; subst; simpl.
    - iApply (wp_arg_read_inc ρ ak1 e1 P with "[$HP Hk Hst Hkst HK]"); [exact Ht1 | exact He1 |].
      iIntros (p1 ft1 Hft1) "Hp1 HP".
      iIntros (pre2 post2 q2 Heq2).
      destruct pre2 as [|y0 [|y1 [|y2 ?]]]; inversion Heq2; subst; simpl.
      + iApply (wp_arg_read_inc ρ ak2 e2 P with "[$HP Hk Hst Hkst Hp1 HK]"); [exact Ht2 | exact He2 |].
        iIntros (p2 ft2 Hft2) "Hp2 HP".
        iIntros (pre3 post3 q3 Heq3).
        destruct pre3 as [|z0 [|z1 ?]]; inversion Heq3; subst; simpl.
        iApply (wp_arg_read_inc ρ ak3 e3 P with "[$HP Hk Hst Hkst Hp1 Hp2 HK]"); [exact Ht3 | exact He3 |].
        iIntros (p3 ft3 Hft3) "Hp3 HP".
        iApply (Hcont p1 p2 p3 (((FreeTemps.id >*> ft3) >*> ft2) >*> ft1)%free
                  (ft_nop_seq inc_tu _ _ (ft_nop_seq inc_tu _ _ (ft_nop_seq inc_tu _ _ (ft_nop_id inc_tu) Hft3) Hft2) Hft1)
                  with "[$Hmod $Hk $Hst $Hkst $Hp1 $Hp2 $Hp3 $HP $HK]").
      + iApply (wp_arg_read_inc ρ ak3 e3 P with "[$HP Hk Hst Hkst Hp1 HK]"); [exact Ht3 | exact He3 |].
        iIntros (p3 ft3 Hft3) "Hp3 HP".
        iIntros (pre3 post3 q3 Heq3).
        destruct pre3 as [|z0 [|z1 ?]]; inversion Heq3; subst; simpl.
        iApply (wp_arg_read_inc ρ ak2 e2 P with "[$HP Hk Hst Hkst Hp1 Hp3 HK]"); [exact Ht2 | exact He2 |].
        iIntros (p2 ft2 Hft2) "Hp2 HP".
        iApply (Hcont p1 p2 p3 (((FreeTemps.id >*> ft2) >*> ft3) >*> ft1)%free
                  (ft_nop_seq inc_tu _ _ (ft_nop_seq inc_tu _ _ (ft_nop_seq inc_tu _ _ (ft_nop_id inc_tu) Hft2) Hft3) Hft1)
                  with "[$Hmod $Hk $Hst $Hkst $Hp1 $Hp2 $Hp3 $HP $HK]").
    - iApply (wp_arg_read_inc ρ ak2 e2 P with "[$HP Hk Hst Hkst HK]"); [exact Ht2 | exact He2 |].
      iIntros (p2 ft2 Hft2) "Hp2 HP".
      iIntros (pre2 post2 q2 Heq2).
      destruct pre2 as [|y0 [|y1 [|y2 ?]]]; inversion Heq2; subst; simpl.
      + iApply (wp_arg_read_inc ρ ak1 e1 P with "[$HP Hk Hst Hkst Hp2 HK]"); [exact Ht1 | exact He1 |].
        iIntros (p1 ft1 Hft1) "Hp1 HP".
        iIntros (pre3 post3 q3 Heq3).
        destruct pre3 as [|z0 [|z1 ?]]; inversion Heq3; subst; simpl.
        iApply (wp_arg_read_inc ρ ak3 e3 P with "[$HP Hk Hst Hkst Hp1 Hp2 HK]"); [exact Ht3 | exact He3 |].
        iIntros (p3 ft3 Hft3) "Hp3 HP".
        iApply (Hcont p1 p2 p3 (((FreeTemps.id >*> ft3) >*> ft1) >*> ft2)%free
                  (ft_nop_seq inc_tu _ _ (ft_nop_seq inc_tu _ _ (ft_nop_seq inc_tu _ _ (ft_nop_id inc_tu) Hft3) Hft1) Hft2)
                  with "[$Hmod $Hk $Hst $Hkst $Hp1 $Hp2 $Hp3 $HP $HK]").
      + iApply (wp_arg_read_inc ρ ak3 e3 P with "[$HP Hk Hst Hkst Hp2 HK]"); [exact Ht3 | exact He3 |].
        iIntros (p3 ft3 Hft3) "Hp3 HP".
        iIntros (pre3 post3 q3 Heq3).
        destruct pre3 as [|z0 [|z1 ?]]; inversion Heq3; subst; simpl.
        iApply (wp_arg_read_inc ρ ak1 e1 P with "[$HP Hk Hst Hkst Hp2 Hp3 HK]"); [exact Ht1 | exact He1 |].
        iIntros (p1 ft1 Hft1) "Hp1 HP".
        iApply (Hcont p1 p2 p3 (((FreeTemps.id >*> ft1) >*> ft3) >*> ft2)%free
                  (ft_nop_seq inc_tu _ _ (ft_nop_seq inc_tu _ _ (ft_nop_seq inc_tu _ _ (ft_nop_id inc_tu) Hft1) Hft3) Hft2)
                  with "[$Hmod $Hk $Hst $Hkst $Hp1 $Hp2 $Hp3 $HP $HK]").
    - iApply (wp_arg_read_inc ρ ak3 e3 P with "[$HP Hk Hst Hkst HK]"); [exact Ht3 | exact He3 |].
      iIntros (p3 ft3 Hft3) "Hp3 HP".
      iIntros (pre2 post2 q2 Heq2).
      destruct pre2 as [|y0 [|y1 [|y2 ?]]]; inversion Heq2; subst; simpl.
      + iApply (wp_arg_read_inc ρ ak1 e1 P with "[$HP Hk Hst Hkst Hp3 HK]"); [exact Ht1 | exact He1 |].
        iIntros (p1 ft1 Hft1) "Hp1 HP".
        iIntros (pre3 post3 q3 Heq3).
        destruct pre3 as [|z0 [|z1 ?]]; inversion Heq3; subst; simpl.
        iApply (wp_arg_read_inc ρ ak2 e2 P with "[$HP Hk Hst Hkst Hp1 Hp3 HK]"); [exact Ht2 | exact He2 |].
        iIntros (p2 ft2 Hft2) "Hp2 HP".
        iApply (Hcont p1 p2 p3 (((FreeTemps.id >*> ft2) >*> ft1) >*> ft3)%free
                  (ft_nop_seq inc_tu _ _ (ft_nop_seq inc_tu _ _ (ft_nop_seq inc_tu _ _ (ft_nop_id inc_tu) Hft2) Hft1) Hft3)
                  with "[$Hmod $Hk $Hst $Hkst $Hp1 $Hp2 $Hp3 $HP $HK]").
      + iApply (wp_arg_read_inc ρ ak2 e2 P with "[$HP Hk Hst Hkst Hp3 HK]"); [exact Ht2 | exact He2 |].
        iIntros (p2 ft2 Hft2) "Hp2 HP".
        iIntros (pre3 post3 q3 Heq3).
        destruct pre3 as [|z0 [|z1 ?]]; inversion Heq3; subst; simpl.
        iApply (wp_arg_read_inc ρ ak1 e1 P with "[$HP Hk Hst Hkst Hp2 Hp3 HK]"); [exact Ht1 | exact He1 |].
        iIntros (p1 ft1 Hft1) "Hp1 HP".
        iApply (Hcont p1 p2 p3 (((FreeTemps.id >*> ft1) >*> ft2) >*> ft3)%free
                  (ft_nop_seq inc_tu _ _ (ft_nop_seq inc_tu _ _ (ft_nop_seq inc_tu _ _ (ft_nop_id inc_tu) Hft1) Hft2) Hft3)
                  with "[$Hmod $Hk $Hst $Hkst $Hp1 $Hp2 $Hp3 $HP $HK]").
  Qed.

End IndirectionCombinators.
