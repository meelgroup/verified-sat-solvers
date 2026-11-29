(*
 * Layer 1: Variant-Modular BRiCk Interface for Full Incremental CDCL +
 *          All Preprocessing/Inprocessing Passes + Assumptions + Temporary
 *          Constraints + Clause Restoration (`IncrementalIface.v`)
 *
 * Generalizes [InprocCdclSolverRep] (`InprocessingIface.v`) to the full
 * stateful IPASIR / CaDiCaL incremental solver contract:
 *   - Multi-call incremental clause addition (`add` / `restore_clauses`)
 *   - Assumption solving (`assume`) and UNSAT core query (`failed`)
 *   - One-shot constraint clauses (`constrain`, `failed_constraint`)
 *   - Variable freezing/melting (`freeze`, `melt`, `frozen`)
 *   - Satisfying model query (`val`) and model literal flipping (`flip`, `flippable`)
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.lang.cpp.logic.
From Stdlib Require Import ZArith List Bool Lia.
From CaDiCaLVerif.spec Require Import
  SatModel CdclModel InprocessingModel AdvancedInprocModel IncrementalModel.
Import ListNotations.

Open Scope Z_scope.

(** Exact mathematical postcondition of an incremental `solve()` call on
    cumulative added clauses [F_Added], current assumptions [A_cur], and
    optional temporary constraint clause [C_opt]:
    - [ret = 10] (SATISFIABLE):
      The reconstructed valuation [M_ext'] simultaneously satisfies EVERY
      clause ever added in [F_Added], EVERY assumption literal in [A_cur],
      and the temporary constraint clause [C_opt] (if active).
    - [ret = 20] (UNSATISFIABLE):
      Either [F_Added] itself is permanently unsatisfiable (`C_core = []`,
      `failed_con' = false`), OR there exists a verified UNSAT core subset
      `C_core ⊆ A_cur` (every literal of which has `failed_fn' l = true`,
      and `failed_fn'` marks ONLY literals in `A_cur`) such that:
        * if `failed_con' = false`: `F_Added ∧ /\_{l in C_core} l` is UNSAT;
        * if `failed_con' = true`: `C_opt = Some C_t` and
          `C_t ∧ F_Added ∧ /\_{l in C_core} l` is UNSAT! *)
Definition inc_solve_post_state
    (F_Added : SatModel.cnf)
    (A_cur : list SatModel.lit)
    (C_opt : option SatModel.clause)
    (ret : Z)
    (M_ext' : SatModel.valuation)
    (failed_fn' : SatModel.lit -> bool)
    (failed_con' : bool) : Prop :=
  (ret = 10 /\
   SatModel.satisfiable (IncrementalModel.full_query_cnf F_Added A_cur C_opt) /\
   SatModel.sat_cnf M_ext' F_Added /\
   (forall a, In a A_cur -> SatModel.eval_lit M_ext' a = true) /\
   (match C_opt with
    | None     => True
    | Some C_t => SatModel.sat_clause M_ext' C_t
    end)) \/
  (ret = 20 /\
   (forall l, failed_fn' l = true -> In l A_cur) /\
   exists C_core : list SatModel.lit,
     incl C_core A_cur /\
     (forall l, In l C_core -> failed_fn' l = true) /\
     ((failed_con' = false /\
       SatModel.unsatisfiable (F_Added ++ IncrementalModel.assump_unit_cnf C_core)) \/
      (exists C_t,
         C_opt = Some C_t /\
         failed_con' = true /\
         SatModel.unsatisfiable
           (C_t :: F_Added ++ IncrementalModel.assump_unit_cnf C_core)))).

(** Separation-logic representation interface for a full incremental CDCL +
    inprocessing solver. *)
Class IncrementalCdclSolverRep `{Σ : cpp_logic} {σ : genv} := {
  inc_solver_ty : globname;

  inc_solverR :
    Qp ->
    SatModel.cnf ->                      (* F_Added: all added clauses *)
    list SatModel.lit ->                 (* A_cur: active assumptions *)
    option SatModel.clause ->            (* C_opt: optional active constraint *)
    (SatModel.var -> bool) ->            (* frozen_fn: user-frozen variables *)
    SatModel.valuation ->                (* M_ext: latest reconstructed model *)
    (SatModel.lit -> bool) ->            (* failed_fn: failed assumption flags *)
    bool ->                              (* failed_con: failed_constraint() *)
    Rep;

  inc_solverR_timeless (p : ptr) q F_Added A_cur C_opt frozen_fn M_ext failed_fn failed_con :
    Timeless (p |-> inc_solverR q F_Added A_cur C_opt frozen_fn M_ext failed_fn failed_con);
}.

Section VariantIncrementalSoundness.
  Context `{Σ : cpp_logic} {σ : genv} {ICSR : IncrementalCdclSolverRep}.

  (** END-TO-END VARIANT INCREMENTAL SAT SOUNDNESS: *)
  Theorem variant_inc_solve_sat_sound (this : ptr) (q : Qp)
      (F_Added : SatModel.cnf) (A_cur : list SatModel.lit)
      (C_opt : option SatModel.clause) (frozen_fn : SatModel.var -> bool)
      (M_ext' : SatModel.valuation) (failed_fn' : SatModel.lit -> bool)
      (failed_con' : bool) :
    this |-> inc_solverR q F_Added A_cur C_opt frozen_fn M_ext' failed_fn' failed_con' **
    [| inc_solve_post_state F_Added A_cur C_opt 10 M_ext' failed_fn' failed_con' |] |--
    this |-> inc_solverR q F_Added A_cur C_opt frozen_fn M_ext' failed_fn' failed_con' **
    [| SatModel.satisfiable (IncrementalModel.full_query_cnf F_Added A_cur C_opt) /\
       SatModel.sat_cnf M_ext' F_Added /\
       (forall a, In a A_cur -> SatModel.eval_lit M_ext' a = true) /\
       match C_opt with None => True | Some C_t => SatModel.sat_clause M_ext' C_t end |].
  Proof.
    iIntros "[Hs %Hpost]". iFrame "Hs". iPureIntro.
    destruct Hpost as [[_ Hsat] | [Hbad _]]; [exact Hsat | lia].
  Qed.

  (** END-TO-END VARIANT INCREMENTAL UNSAT + FAILED CORE SOUNDNESS: *)
  Theorem variant_inc_solve_unsat_core_sound (this : ptr) (q : Qp)
      (F_Added : SatModel.cnf) (A_cur : list SatModel.lit)
      (C_opt : option SatModel.clause) (frozen_fn : SatModel.var -> bool)
      (M_ext' : SatModel.valuation) (failed_fn' : SatModel.lit -> bool)
      (failed_con' : bool) :
    this |-> inc_solverR q F_Added A_cur C_opt frozen_fn M_ext' failed_fn' failed_con' **
    [| inc_solve_post_state F_Added A_cur C_opt 20 M_ext' failed_fn' failed_con' |] |--
    this |-> inc_solverR q F_Added A_cur C_opt frozen_fn M_ext' failed_fn' failed_con' **
    [| SatModel.unsatisfiable (IncrementalModel.full_query_cnf F_Added A_cur C_opt) /\
       (failed_con' = false ->
        SatModel.unsatisfiable (F_Added ++ IncrementalModel.assump_unit_cnf
          (filter failed_fn' A_cur))) |].
  Proof.
    iIntros "[Hs %Hpost]". iFrame "Hs". iPureIntro.
    destruct Hpost as [[Hbad _] | [_ [Hf_sub [C_core [Hincl [Hf_sup Hcases]]]]]]; [lia|].
    split.
    - intros [V HV].
      unfold IncrementalModel.full_query_cnf, SatModel.sat_cnf in HV.
      rewrite !Forall_app in HV.
      destruct HV as [HV_F [HV_A HV_C]].
      pose proof (proj1 (IncrementalModel.sat_assump_unit_cnf_iff V A_cur) HV_A) as HV_Aa.
      assert (HV_core : SatModel.sat_cnf V (IncrementalModel.assump_unit_cnf C_core)).
      { apply (proj2 (IncrementalModel.sat_assump_unit_cnf_iff V C_core)).
        intros a Ha. exact (HV_Aa a (Hincl a Ha)). }
      destruct Hcases as [[_ Huns] | [C_t [-> [_ Huns]]]].
      + apply Huns. exists V.
        unfold SatModel.sat_cnf; rewrite Forall_app; exact (conj HV_F HV_core).
      + pose proof (proj1 (IncrementalModel.sat_opt_constraint_cnf_iff V (Some C_t)) HV_C) as HV_Ct; simpl in HV_Ct.
        apply Huns. exists V. constructor; [exact HV_Ct|].
        unfold SatModel.sat_cnf; rewrite Forall_app; exact (conj HV_F HV_core).
    - intros Hfc_false [V HV].
      unfold SatModel.sat_cnf in HV. rewrite Forall_app in HV.
      destruct HV as [HV_F HV_filt].
      pose proof (proj1 (IncrementalModel.sat_assump_unit_cnf_iff V (filter failed_fn' A_cur)) HV_filt) as HV_fa.
      destruct Hcases as [[_ Huns] | [_ [_ [Hbad _]]]]; [|congruence].
      apply Huns. exists V.
      unfold SatModel.sat_cnf; rewrite Forall_app; split; [exact HV_F|].
      apply (proj2 (IncrementalModel.sat_assump_unit_cnf_iff V C_core)).
      intros a Ha. apply HV_fa, filter_In.
      exact (conj (Hincl a Ha) (Hf_sup a Ha)).
  Qed.

  (** Single-shot specialization (`A_cur = []`, `C_opt = None`): *)
  Corollary variant_inc_solve_unconstrained_sound
      (F_Added : SatModel.cnf) (ret : Z)
      (M_ext' : SatModel.valuation) (failed_fn' : SatModel.lit -> bool)
      (failed_con' : bool) :
    inc_solve_post_state F_Added [] None ret M_ext' failed_fn' failed_con' ->
    (ret = 10 \/ ret = 20) /\
    (ret = 10 -> SatModel.satisfiable F_Added /\ SatModel.sat_cnf M_ext' F_Added) /\
    (ret = 20 -> SatModel.unsatisfiable F_Added).
  Proof.
    intros Hpost.
    destruct Hpost as [[-> [Hsat [HM _]]] | [-> [_ [C_core [Hincl [_ Hcases]]]]]].
    - split; [left; reflexivity|].
      split; [|intros; lia].
      intros _. split; [exists M_ext'; exact HM | exact HM].
    - split; [right; reflexivity|].
      split; [intros; lia|].
      intros _.
      assert (HC_nil : C_core = []).
      { destruct C_core as [|x xs]; [reflexivity|].
        exfalso; exact (Hincl x (or_introl eq_refl)). }
      subst C_core.
      destruct Hcases as [[_ Huns] | [C_t [Hbad _]]]; [|discriminate].
      simpl in Huns; rewrite app_nil_r in Huns. exact Huns.
  Qed.

End VariantIncrementalSoundness.
