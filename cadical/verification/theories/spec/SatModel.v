(*
 * Layer 0: Pure Mathematical SAT / CDCL Specification
 *
 * Completely independent of C++, memory layouts, and solver heuristics.
 * Shared across CaDiCaL and any CaDiCaL variant.
 *)
From Stdlib Require Import ZArith List Bool Lia.
Import ListNotations.

Open Scope Z_scope.

Module SatModel.

  (** Literals are non-zero signed 32-bit integers (excluding INT_MIN). *)
  Definition lit := Z.
  Definition var := Z.

  Definition lit_var (l : lit) : var := Z.abs l.
  Definition lit_neg (l : lit) : lit := - l.
  Definition lit_sign (l : lit) : Z :=
    if (0 <? l) then 1 else if (l <? 0) then -1 else 0.

  Definition valid_lit (l : lit) : Prop :=
    l <> 0 /\ -2147483647 <= l <= 2147483647.

  Lemma lit_neg_involutive l : lit_neg (lit_neg l) = l.
  Proof. unfold lit_neg. lia. Qed.

  Lemma lit_var_neg l : lit_var (lit_neg l) = lit_var l.
  Proof. unfold lit_var, lit_neg. lia. Qed.

  Lemma lit_sign_spec l :
    lit_sign l = (if 0 <? l then 1 else 0) - (if l <? 0 then 1 else 0).
  Proof.
    unfold lit_sign.
    destruct (0 <? l) eqn:H1; destruct (l <? 0) eqn:H2;
      try (apply Z.ltb_lt in H1; apply Z.ltb_lt in H2; lia);
      lia.
  Qed.

  Lemma lit_sign_neg l : lit_sign (lit_neg l) = - lit_sign l.
  Proof.
    unfold lit_sign, lit_neg.
    destruct (0 <? -l) eqn:H1; destruct (-l <? 0) eqn:H2;
      destruct (0 <? l) eqn:H3; destruct (l <? 0) eqn:H4;
      repeat match goal with
      | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
      | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H
      end; lia.
  Qed.

  (** Total boolean valuation and partial assignment (-1 = false, 0 = undef, 1 = true). *)
  Definition valuation := var -> bool.
  Definition partial_assign := lit -> Z.

  Definition valid_partial (A : partial_assign) : Prop :=
    forall l, valid_lit l ->
      (A l = -1 \/ A l = 0 \/ A l = 1) /\ A (lit_neg l) = - A l.

  Definition eval_lit (V : valuation) (l : lit) : bool :=
    if (0 <? l) then V (lit_var l) else negb (V (lit_var l)).

  Lemma eval_lit_neg V l :
    l <> 0 -> eval_lit V (lit_neg l) = negb (eval_lit V l).
  Proof.
    intros Hnz. unfold eval_lit, lit_neg, lit_var.
    destruct (0 <? -l) eqn:H1; destruct (0 <? l) eqn:H2;
      repeat match goal with
      | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
      | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H
      end; try lia.
    - replace (Z.abs (- l)) with (Z.abs l) by lia.
      rewrite Bool.negb_involutive. reflexivity.
    - replace (Z.abs (- l)) with (Z.abs l) by lia.
      reflexivity.
  Qed.

  (** Clauses and CNF formulas. *)
  Definition clause := list lit.
  Definition cnf := list clause.

  Definition sat_clause (V : valuation) (C : clause) : Prop :=
    Exists (fun l => eval_lit V l = true) C.

  Definition sat_cnf (V : valuation) (F : cnf) : Prop :=
    Forall (sat_clause V) F.

  Definition satisfiable (F : cnf) : Prop := exists V, sat_cnf V F.
  Definition unsatisfiable (F : cnf) : Prop := ~ satisfiable F.

  (** Partial-assignment clause evaluation. *)
  Definition clause_sat_under (A : partial_assign) (C : clause) : Prop :=
    Exists (fun l => A l = 1) C.

  Definition clause_falsified_under (A : partial_assign) (C : clause) : Prop :=
    Forall (fun l => A l = -1) C.

  Definition extends (V : valuation) (A : partial_assign) : Prop :=
    forall l, valid_lit l ->
      (A l = 1 -> eval_lit V l = true) /\
      (A l = -1 -> eval_lit V l = false).

  Lemma sat_under_implies_sat V A C :
    Forall valid_lit C ->
    extends V A ->
    clause_sat_under A C ->
    sat_clause V C.
  Proof.
    intros Hval Hext Hsat.
    unfold clause_sat_under, sat_clause in *.
    induction Hsat as [l C Hl | l C _ IH]; inversion Hval as [| ? ? Hvl Hvl']; subst.
    - constructor 1. apply (proj1 (Hext l Hvl) Hl).
    - constructor 2. exact (IH Hvl').
  Qed.

  Lemma falsified_under_implies_unsat V A C :
    Forall valid_lit C ->
    extends V A ->
    clause_falsified_under A C ->
    ~ sat_clause V C.
  Proof.
    intros Hval Hext Hfal Hsat.
    unfold clause_falsified_under, sat_clause in *.
    induction Hsat as [l C Hl | l C _ IH];
      inversion Hval as [| ? ? Hvl Hvl'];
      inversion Hfal as [| ? ? Hfl Hfl']; subst.
    - pose proof (proj2 (Hext l Hvl) Hfl) as Hfalse.
      congruence.
    - exact (IH Hvl' Hfl').
  Qed.

  (** Two-Watched-Literal (2-WL) invariant used by CaDiCaL propagation. *)
  Definition watched_clause_inv (A : partial_assign) (C : clause) : Prop :=
    match C with
    | l0 :: l1 :: rest =>
        clause_sat_under A C \/
        (A l0 <> -1 /\ A l1 <> -1)
    | _ => True
    end.

  (** Unit propagation soundness: if all other literals are false under A,
      then any valuation extending A that satisfies C must set l0 to true. *)
  Lemma unit_prop_sound V A l0 rest :
    Forall valid_lit (l0 :: rest) ->
    extends V A ->
    sat_clause V (l0 :: rest) ->
    Forall (fun l => A l = -1) rest ->
    eval_lit V l0 = true.
  Proof.
    intros Hval Hext Hsat Hfal.
    inversion Hval as [| ? ? Hvl0 Hvr]; subst.
    inversion Hsat as [? ? Htrue | ? ? Hrest]; subst; [exact Htrue|].
    exfalso. eapply falsified_under_implies_unsat; eauto.
  Qed.

  (** Semantic entailment for learned clauses (CDCL soundness core). *)
  Definition entails (F : cnf) (C : clause) : Prop :=
    forall V, sat_cnf V F -> sat_clause V C.

  Lemma add_entailed_preserves_sat F C :
    entails F C -> (satisfiable (C :: F) <-> satisfiable F).
  Proof.
    intros Hent. split; intros [V HV].
    - exists V. inversion HV; assumption.
    - exists V. constructor; [apply Hent; exact HV | exact HV].
  Qed.

  Lemma empty_clause_entailed_unsat F :
    entails F [] -> unsatisfiable F.
  Proof.
    intros Hent [V HV].
    specialize (Hent V HV).
    inversion Hent.
  Qed.

End SatModel.
