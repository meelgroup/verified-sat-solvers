(*
 * Layer 1: Variant-Modular BRiCk Solver Representation & End-to-End Soundness
 *
 * Defines the abstract BRiCk separation-logic representation interface
 * [CdclSolverRep] for ANY CaDiCaL solver variant (decoupling concrete C++
 * struct layout, branching heuristics, restart policies, clause deletion
 * schedules, and pluggable inprocessing passes from end-to-end SAT/UNSAT
 * soundness).
 *
 * Proves ONCE for every variant:
 *   1. [variant_solve_sat_model_sound]: if [solve()] returns [10], then
 *      the input formula [F] is satisfiable AND the solver's model valuation
 *      satisfies EVERY clause of [F].
 *   2. [variant_solve_unsat_sound]: if [solve()] returns [20], then [F] is
 *      unsatisfiable.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.lang.cpp.logic.
From CaDiCaLVerif.spec Require Import SatModel CdclModel.
From CaDiCaLVerif.iface Require Import CoreIfaces.

Open Scope Z_scope.

(** Separation-logic representation interface for a CDCL solver kernel. *)
Class CdclSolverRep `{Σ : cpp_logic} {σ : genv} := {
  solver_ty : globname;

  (** Heap representation predicate owning a solver instance solving [F_orig]
      currently in abstract state [S]. *)
  solverR : Qp -> SatModel.cnf -> CdclModel.SolverState -> Rep;

  (** Well-formedness law: heap ownership guarantees [CdclModel.SolverInv]. *)
  solverR_inv (p : ptr) q F S :
    p |-> solverR q F S |-- [| CdclModel.SolverInv F S |];

  solverR_timeless (p : ptr) q F S :
    Timeless (p |-> solverR q F S);
}.

(** Standard solver postcondition contract for [solve()] returning [ret : Z]:
    - [ret = 10]: [st_unsat = false] and [total_assignment S'] (all variables assigned)
    - [ret = 20]: [st_unsat = true] (unsatisfiability derived) *)
Definition solve_post_state (ret : Z) (S' : CdclModel.SolverState) : Prop :=
  (ret = 10 /\ S'.(CdclModel.st_unsat) = false /\ CdclModel.total_assignment S') \/
  (ret = 20 /\ S'.(CdclModel.st_unsat) = true).

Section VariantSolverSoundness.
  Context `{Σ : cpp_logic} {σ : genv} {SR : CdclSolverRep}.

  (** END-TO-END VARIANT SAT + MODEL CORRECTNESS THEOREM:
      For ANY CaDiCaL solver variant implementing [CdclSolverRep], when [solve()]
      returns [10] in post-state [S'], [F_orig] is satisfiable AND the solver's
      assignment [CdclModel.model_of_assign S'.(st_assign)] is a valid model of [F_orig]. *)
  Theorem variant_solve_sat_model_sound (this : ptr) (q : Qp)
      (F_orig : SatModel.cnf) (S' : CdclModel.SolverState) (ret : Z) :
    ret = 10 ->
    this |-> solverR q F_orig S' ** [| solve_post_state ret S' |] |--
    this |-> solverR q F_orig S' **
    [| SatModel.satisfiable F_orig /\
       SatModel.sat_cnf (CdclModel.model_of_assign S'.(CdclModel.st_assign)) F_orig |].
  Proof.
    intros ->.
    iIntros "[Hs %Hpost]".
    iDestruct (solverR_inv with "Hs") as %Hinv.
    iFrame "Hs". iPureIntro.
    destruct Hpost as [[_ [Hnu Htot]] | [Hbad _]]; [|lia].
    destruct (CdclModel.cdcl_total_assign_sat_sound F_orig S' Hinv Hnu Htot)
      as [Hmodel Hsat].
    exact (conj Hsat Hmodel).
  Qed.

  (** END-TO-END VARIANT UNSAT SOUNDNESS THEOREM:
      For ANY CaDiCaL solver variant implementing [CdclSolverRep], when [solve()]
      returns [20] in post-state [S'], [F_orig] is provably unsatisfiable. *)
  Theorem variant_solve_unsat_sound (this : ptr) (q : Qp)
      (F_orig : SatModel.cnf) (S' : CdclModel.SolverState) (ret : Z) :
    ret = 20 ->
    this |-> solverR q F_orig S' ** [| solve_post_state ret S' |] |--
    this |-> solverR q F_orig S' **
    [| SatModel.unsatisfiable F_orig |].
  Proof.
    intros ->.
    iIntros "[Hs %Hpost]".
    iDestruct (solverR_inv with "Hs") as %Hinv.
    iFrame "Hs". iPureIntro.
    destruct Hpost as [[Hbad _] | [_ Hunsat]]; [lia|].
    exact (CdclModel.cdcl_unsat_sound F_orig S' Hinv Hunsat).
  Qed.

End VariantSolverSoundness.
