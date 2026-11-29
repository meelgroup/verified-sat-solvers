(*
 * Layer 1: Variant-Modular BRiCk Interface for CDCL + Preprocessing +
 *          Interleaved Inprocessing + Witness Stack Reconstruction (`extend`)
 *
 * Generalizes [CdclSolverRep] to solvers that perform equisatisfiable
 * preprocessing and interleaved inprocessing (BVE, BCE, equivalent-literal
 * decomposition, subsumption, probing, vivification) and reconstruct a
 * satisfying model of the original formula via `extend_model()`.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.lang.cpp.logic.
From CaDiCaLVerif.spec Require Import SatModel CdclModel InprocessingModel.

Open Scope Z_scope.

(** Separation-logic representation interface for a CDCL solver with
    preprocessing, interleaved inprocessing, and witness reconstruction. *)
Class InprocCdclSolverRep `{Σ : cpp_logic} {σ : genv} := {
  inproc_solver_ty : globname;

  (** Heap representation predicate owning a solver instance solving [F_orig],
      currently in CDCL state [S], witness reconstruction stack [stk],
      eliminated-variable mask [elim_set], and reconstructed model valuation
      [M_ext] stored in `model_vals_buf`. *)
  inproc_solverR :
    Qp -> SatModel.cnf -> CdclModel.SolverState ->
    list (SatModel.lit * SatModel.clause) ->
    (SatModel.var -> bool) ->
    SatModel.valuation -> Rep;

  inproc_solverR_inv (p : ptr) q F_orig S stk elim_set M_ext :
    p |-> inproc_solverR q F_orig S stk elim_set M_ext |--
    [| InprocessingModel.ExtendedSolverInv F_orig S stk elim_set |];

  inproc_solverR_timeless (p : ptr) q F_orig S stk elim_set M_ext :
    Timeless (p |-> inproc_solverR q F_orig S stk elim_set M_ext);
}.

(** Terminal postcondition of `solve()` with preprocessing, inprocessing, and
    `extend_model()`:
    - [ret = 10]: `st_unsat = false`, all non-eliminated variables are assigned,
      and `extend_model()` has populated `M_ext` to agree with
      `reconstructed_model stk S'.(st_assign)` on all variables `1..num_vars`
      (yielding `SatModel.sat_cnf M_ext F_orig`);
    - [ret = 20]: `st_unsat = true` (unsatisfiability proved). *)
Definition inproc_solve_post_state (F_orig : SatModel.cnf) (ret : Z)
    (S' : CdclModel.SolverState)
    (stk' : list (SatModel.lit * SatModel.clause))
    (elim_set' : SatModel.var -> bool)
    (M_ext' : SatModel.valuation) : Prop :=
  (ret = 10 /\
   S'.(CdclModel.st_unsat) = false /\
   InprocessingModel.active_total_assignment S' elim_set' /\
   (forall v, 1 <= v <= S'.(CdclModel.st_num_vars) ->
      M_ext' v = InprocessingModel.reconstructed_model stk' S'.(CdclModel.st_assign) v) /\
   SatModel.sat_cnf M_ext' F_orig) \/
  (ret = 20 /\ S'.(CdclModel.st_unsat) = true).

Section VariantInprocSoundness.
  Context `{Σ : cpp_logic} {σ : genv} {ISR : InprocCdclSolverRep}.

  (** END-TO-END VARIANT SAT + EXTENDED MODEL CORRECTNESS THEOREM: *)
  Theorem variant_inproc_solve_sat_model_sound (this : ptr) (q : Qp)
      (F_orig : SatModel.cnf) (S' : CdclModel.SolverState)
      (stk' : list (SatModel.lit * SatModel.clause))
      (elim_set' : SatModel.var -> bool)
      (M_ext' : SatModel.valuation) (ret : Z) :
    ret = 10 ->
    this |-> inproc_solverR q F_orig S' stk' elim_set' M_ext' **
    [| inproc_solve_post_state F_orig ret S' stk' elim_set' M_ext' |] |--
    this |-> inproc_solverR q F_orig S' stk' elim_set' M_ext' **
    [| SatModel.satisfiable F_orig /\
       SatModel.sat_cnf M_ext' F_orig /\
       SatModel.sat_cnf
         (InprocessingModel.reconstructed_model stk' S'.(CdclModel.st_assign))
         F_orig |].
  Proof.
    intros ->.
    iIntros "[Hs %Hpost]".
    iDestruct (inproc_solverR_inv with "Hs") as %Hesi.
    iFrame "Hs". iPureIntro.
    destruct Hpost as [[_ [Hnu [Hatot [_ HM]]]] | [Hbad _]]; [|lia].
    destruct (InprocessingModel.inproc_cdcl_sat_extend_sound
                F_orig S' stk' elim_set' Hesi Hnu Hatot)
      as [Hrec_sat Hsat].
    exact (conj Hsat (conj HM Hrec_sat)).
  Qed.

  (** END-TO-END VARIANT UNSAT SOUNDNESS THEOREM (WITH PRE/INPROCESSING): *)
  Theorem variant_inproc_solve_unsat_sound (this : ptr) (q : Qp)
      (F_orig : SatModel.cnf) (S' : CdclModel.SolverState)
      (stk' : list (SatModel.lit * SatModel.clause))
      (elim_set' : SatModel.var -> bool)
      (M_ext' : SatModel.valuation) (ret : Z) :
    ret = 20 ->
    this |-> inproc_solverR q F_orig S' stk' elim_set' M_ext' **
    [| inproc_solve_post_state F_orig ret S' stk' elim_set' M_ext' |] |--
    this |-> inproc_solverR q F_orig S' stk' elim_set' M_ext' **
    [| SatModel.unsatisfiable F_orig |].
  Proof.
    intros ->.
    iIntros "[Hs %Hpost]".
    iDestruct (inproc_solverR_inv with "Hs") as %Hesi.
    iFrame "Hs". iPureIntro.
    destruct Hpost as [[Hbad _] | [_ Huns]]; [lia|].
    exact (InprocessingModel.inproc_cdcl_unsat_sound
             F_orig S' stk' elim_set' Hesi Huns).
  Qed.

End VariantInprocSoundness.
