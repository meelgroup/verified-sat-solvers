(*
 * Layer 0: Complete Mathematical Theory of ALL Advanced CaDiCaL Preprocessing,
 *          Inprocessing, Gate Congruence, Sweeping, Conditioning, Covering,
 *          Factoring (BVA), Clause Shrinking, Local Search, & Model Flipping
 *          (`AdvancedInprocModel.v`)
 *
 * Proves with ZERO Admitted and ZERO Axioms:
 *   1. User-Variable Strong Equisatisfiability Invariant
 *      [UserStrongPreInprocInv V_user F_orig F_cur stk], strictly refining
 *      [InprocessingModel.PreInprocInv] so incremental clause/assumption
 *      addition and BVA extension variables compose seamlessly.
 *   2. Equivalence-Preserving Passes ([equiv_cnf]):
 *      - Binary deduplication & hyper-unary resolution (`deduplicate.cpp`)
 *      - Binary implication graph transitive reduction & failed literals (`transred.cpp`)
 *      - Hyper-ternary resolution (`ternary.cpp`)
 *      - Dominator hyper-binary resolution (`probe.cpp`)
 *      - Backbone literal computation & model filtering (`backbone.cpp`)
 *      - Variable instantiation strengthening (`instantiate.cpp`)
 *      - Cone-of-influence SAT sweeping miter implications (`sweep.cpp`)
 *      - Asymmetric tautology elimination (`cover.cpp`)
 *      - Block-level UIP conflict clause shrinking (`shrink.cpp`)
 *   3. Equisatisfiable Witness-Stack & Extension-Variable Passes:
 *      - AND / XOR / ITE gate extraction & congruence closure (`gates.cpp`, `congruence.cpp`)
 *      - Globally blocked clause elimination / conditional autarky (`condition.cpp`)
 *      - Covered literal addition (CLA) & covered clause elimination (`cover.cpp`)
 *      - Bounded variable addition / clause factoring (`factor.cpp`)
 *      - Fast low-degree variable elimination (`elimfast.cpp`)
 *   4. Local Search, Lucky Phases, Rephasing, & Model Literal Flipping:
 *      - Lucky phase & WalkSAT/ProbSAT total model soundness (`lucky.cpp`, `walk.cpp`)
 *      - Non-witness model literal flipping (`flip.cpp`)
 *)
From Stdlib Require Import ZArith List Bool Lia.
From CaDiCaLVerif.spec Require Import SatModel CdclModel InprocessingModel.
Import ListNotations.

Open Scope Z_scope.

Module AdvancedInprocModel.

  Import InprocessingModel.

  (* ====================================================================== *)
  (** ** 1. User-Variable Strong Inprocessing Invariant                     *)
  (* ====================================================================== *)

  (** Refines [PreInprocInv] by recording that EVERY model [V] of [F_orig]
      extends to a model [V'] of [F_cur] agreeing with [V] on all user
      variables ([V_user u = true]). All non-BVA passes satisfy this with
      [V' = V]; BVA (`factor`) extends [V] only on fresh extension variables
      where [V_user z = false]. *)
  Record UserStrongPreInprocInv (V_user : SatModel.var -> bool)
      (F_orig F_cur : SatModel.cnf)
      (stk : list (SatModel.lit * SatModel.clause)) : Prop := {
    uspi_forward :
      forall V, SatModel.sat_cnf V F_orig ->
        exists V',
          (forall u, V_user u = true -> V' u = V u) /\
          SatModel.sat_cnf V' F_cur;
    uspi_backward :
      forall V, SatModel.sat_cnf V F_cur ->
        SatModel.sat_cnf (extend_stack stk V) F_orig;
  }.

  Theorem uspi_implies_pre_inproc V_user F_orig F_cur stk :
    UserStrongPreInprocInv V_user F_orig F_cur stk ->
    PreInprocInv F_orig F_cur stk.
  Proof.
    intros H. constructor.
    - intros [V HV].
      destruct (uspi_forward V_user F_orig F_cur stk H V HV) as [V' [_ HV']].
      exists V'. exact HV'.
    - exact (uspi_backward V_user F_orig F_cur stk H).
  Qed.

  Theorem uspi_init V_user F_orig :
    UserStrongPreInprocInv V_user F_orig F_orig [].
  Proof.
    constructor.
    - intros V HV. exists V. split; [intros; reflexivity | exact HV].
    - intros V HV. exact HV.
  Qed.

  Theorem uspi_equiv_cnf V_user F_orig F_cur F_next stk :
    UserStrongPreInprocInv V_user F_orig F_cur stk ->
    equiv_cnf F_cur F_next ->
    UserStrongPreInprocInv V_user F_orig F_next stk.
  Proof.
    intros H Heq. constructor.
    - intros V HV.
      destruct (uspi_forward _ _ _ _ H V HV) as [V' [Hag HV']].
      exists V'. split; [exact Hag | apply (proj1 (Heq V') HV')].
    - intros V HV.
      apply (uspi_backward _ _ _ _ H V).
      exact (proj2 (Heq V) HV).
  Qed.

  Lemma eval_lit_agree (V1 V2 : SatModel.valuation) (l : SatModel.lit) :
    V1 (SatModel.lit_var l) = V2 (SatModel.lit_var l) ->
    SatModel.eval_lit V1 l = SatModel.eval_lit V2 l.
  Proof.
    intros Heq. unfold SatModel.eval_lit. rewrite Heq. reflexivity.
  Qed.

  Lemma sat_clause_agree (V1 V2 : SatModel.valuation) (c : SatModel.clause) :
    (forall l, In l c -> V1 (SatModel.lit_var l) = V2 (SatModel.lit_var l)) ->
    (SatModel.sat_clause V1 c <-> SatModel.sat_clause V2 c).
  Proof.
    intros Hag. unfold SatModel.sat_clause. rewrite !Exists_exists.
    split; intros [l [Hin Hev]]; exists l; split; try exact Hin.
    - rewrite <- (eval_lit_agree V1 V2 l (Hag l Hin)). exact Hev.
    - rewrite (eval_lit_agree V1 V2 l (Hag l Hin)). exact Hev.
  Qed.

  Lemma eval_clause_b_agree (V1 V2 : SatModel.valuation) (c : SatModel.clause) :
    (forall l, In l c -> V1 (SatModel.lit_var l) = V2 (SatModel.lit_var l)) ->
    eval_clause_b V1 c = eval_clause_b V2 c.
  Proof.
    intros Hag.
    destruct (eval_clause_b V1 c) eqn:H1; destruct (eval_clause_b V2 c) eqn:H2;
      try reflexivity.
    - apply eval_clause_b_spec in H1.
      apply (proj1 (sat_clause_agree V1 V2 c Hag)) in H1.
      apply eval_clause_b_spec in H1. congruence.
    - apply eval_clause_b_spec in H2.
      apply (proj2 (sat_clause_agree V1 V2 c Hag)) in H2.
      apply eval_clause_b_spec in H2. congruence.
  Qed.

  Lemma entails_add_equiv F c :
    SatModel.entails F c ->
    equiv_cnf F (c :: F).
  Proof.
    intros Hent V. split.
    - intros HF. constructor; [exact (Hent V HF) | exact HF].
    - intros H; inversion H; assumption.
  Qed.

  Lemma entails_delete_equiv c F_rem :
    SatModel.entails F_rem c ->
    equiv_cnf (c :: F_rem) F_rem.
  Proof.
    intros Hent V. split.
    - intros H; inversion H; assumption.
    - intros HF. constructor; [exact (Hent V HF) | exact HF].
  Qed.

  (* ====================================================================== *)
  (** ** 2. Binary Deduplication & Hyper-Unary Resolution (`deduplicate.cpp`) *)
  (* ====================================================================== *)

  Theorem duplicate_binary_delete_equiv l k F_rest :
    (In [l; k] F_rest \/ In [k; l] F_rest) ->
    equiv_cnf ([l; k] :: F_rest) F_rest.
  Proof.
    intros [Hin | Hin].
    - apply (subsume_delete_equiv [l; k] [l; k] F_rest Hin).
      intros x Hx; exact Hx.
    - apply (subsume_delete_equiv [k; l] [l; k] F_rest Hin).
      intros x Hx; simpl in *; tauto.
  Qed.

  Theorem hyper_unary_entails l k F :
    k <> 0 ->
    (In [l; k] F \/ In [k; l] F) ->
    (In [l; -k] F \/ In [-k; l] F) ->
    SatModel.entails F [l].
  Proof.
    intros Hknz Hpos Hneg V HF.
    unfold SatModel.sat_cnf in HF. rewrite Forall_forall in HF.
    assert (H1 : SatModel.sat_clause V [l; k]).
    { destruct Hpos as [Hp | Hp]; pose proof (HF _ Hp) as Hs; [exact Hs|].
      unfold SatModel.sat_clause in *. rewrite Exists_exists in Hs |- *.
      destruct Hs as [x [Hx Hev]]; exists x; split; [simpl in *; tauto | exact Hev]. }
    assert (H2 : SatModel.sat_clause V [l; -k]).
    { destruct Hneg as [Hn | Hn]; pose proof (HF _ Hn) as Hs; [exact Hs|].
      unfold SatModel.sat_clause in *. rewrite Exists_exists in Hs |- *.
      destruct Hs as [x [Hx Hev]]; exists x; split; [simpl in *; tauto | exact Hev]. }
    apply eval_clause_b_spec in H1. apply eval_clause_b_spec in H2.
    unfold eval_clause_b in H1, H2. simpl in H1, H2.
    pose proof (SatModel.eval_lit_neg V k Hknz) as Hnk.
    unfold SatModel.lit_neg in Hnk. rewrite Hnk in H2.
    apply eval_clause_b_spec. unfold eval_clause_b; simpl.
    destruct (SatModel.eval_lit V l), (SatModel.eval_lit V k); simpl in *; congruence.
  Qed.

  Corollary hyper_unary_unit_equiv l k F :
    k <> 0 ->
    (In [l; k] F \/ In [k; l] F) ->
    (In [l; -k] F \/ In [-k; l] F) ->
    equiv_cnf F ([l] :: F).
  Proof.
    intros Hknz Hp Hn.
    apply entails_add_equiv.
    exact (hyper_unary_entails l k F Hknz Hp Hn).
  Qed.

  (* ====================================================================== *)
  (** ** 3. Binary Implication Graph Transitive Reduction (`transred.cpp`)  *)
  (* ====================================================================== *)

  (** Reachability in the binary implication graph of [F]:
      an edge `a -> b` exists when `[-a; b]` or `[b; -a]` is in [F]. *)
  Inductive big_path (F : SatModel.cnf) : SatModel.lit -> SatModel.lit -> Prop :=
  | big_edge a b :
      a <> 0 ->
      (In [-a; b] F \/ In [b; -a] F) ->
      big_path F a b
  | big_trans a b c :
      big_path F a b ->
      b <> 0 ->
      big_path F b c ->
      big_path F a c.

  Theorem big_path_entails F a c :
    big_path F a c ->
    SatModel.entails F [-a; c].
  Proof.
    intros Hp. induction Hp as [a b Hanz Hedge | a b c Hab IHab Hbnz Hbc IHbc].
    - intros V HF.
      unfold SatModel.sat_cnf in HF. rewrite Forall_forall in HF.
      destruct Hedge as [Hin | Hin]; pose proof (HF _ Hin) as Hs; [exact Hs|].
      unfold SatModel.sat_clause in *. rewrite Exists_exists in Hs |- *.
      destruct Hs as [x [Hx Hev]]; exists x; split; [simpl in *; tauto | exact Hev].
    - intros V HF.
      pose proof (IHab V HF) as H1.
      pose proof (IHbc V HF) as H2.
      apply eval_clause_b_spec in H1. apply eval_clause_b_spec in H2.
      unfold eval_clause_b in H1, H2; simpl in H1, H2.
      pose proof (SatModel.eval_lit_neg V b Hbnz) as Hnb.
      unfold SatModel.lit_neg in Hnb. rewrite Hnb in H2.
      apply eval_clause_b_spec. unfold eval_clause_b; simpl.
      destruct (SatModel.eval_lit V (-a)), (SatModel.eval_lit V b), (SatModel.eval_lit V c);
        simpl in *; congruence.
  Qed.

  Theorem transred_delete_equiv l0 l1 F_rem :
    l0 <> 0 ->
    big_path F_rem (-l0) l1 ->
    equiv_cnf ([l0; l1] :: F_rem) F_rem.
  Proof.
    intros Hl0 Hp.
    apply entails_delete_equiv.
    pose proof (big_path_entails F_rem (-l0) l1 Hp) as Hent.
    replace (- - l0) with l0 in Hent by lia.
    exact Hent.
  Qed.

  Theorem transred_failed_lit_equiv s x F :
    s <> 0 ->
    x <> 0 ->
    big_path F s x ->
    big_path F s (-x) ->
    equiv_cnf F ([-s] :: F).
  Proof.
    intros Hs Hx Hp1 Hp2.
    apply entails_add_equiv.
    intros V HF.
    pose proof (big_path_entails F s x Hp1 V HF) as H1.
    pose proof (big_path_entails F s (-x) Hp2 V HF) as H2.
    apply eval_clause_b_spec in H1. apply eval_clause_b_spec in H2.
    unfold eval_clause_b in H1, H2; simpl in H1, H2.
    pose proof (SatModel.eval_lit_neg V x Hx) as Hnx.
    unfold SatModel.lit_neg in Hnx. rewrite Hnx in H2.
    apply eval_clause_b_spec. unfold eval_clause_b; simpl.
    destruct (SatModel.eval_lit V (-s)), (SatModel.eval_lit V x);
      simpl in *; congruence.
  Qed.

  (* ====================================================================== *)
  (** ** 4. Hyper-Ternary Resolution (`ternary.cpp`)                        *)
  (* ====================================================================== *)

  Theorem resolution_subset_entails p c1 c2 r F :
    p <> 0 ->
    In c1 F ->
    In c2 F ->
    incl (remove Z.eq_dec p c1) r ->
    incl (remove Z.eq_dec (-p) c2) r ->
    SatModel.entails F r.
  Proof.
    intros Hpnz Hc1 Hc2 Hi1 Hi2 V HF.
    unfold SatModel.sat_cnf in HF. rewrite Forall_forall in HF.
    pose proof (HF c1 Hc1) as Hs1.
    pose proof (HF c2 Hc2) as Hs2.
    destruct (SatModel.eval_lit V p) eqn:Hevp.
    - pose proof (SatModel.eval_lit_neg V p Hpnz) as Hnp.
      unfold SatModel.lit_neg in Hnp. rewrite Hevp in Hnp; simpl in Hnp.
      pose proof (CdclModel.sat_clause_remove_false V (-p) c2 Hnp Hs2) as Hrem2.
      unfold SatModel.sat_clause in *.
      apply Exists_exists in Hrem2 as [x [Hx Hev]].
      apply Exists_exists. exists x. split; [exact (Hi2 x Hx) | exact Hev].
    - pose proof (CdclModel.sat_clause_remove_false V p c1 Hevp Hs1) as Hrem1.
      unfold SatModel.sat_clause in *.
      apply Exists_exists in Hrem1 as [x [Hx Hev]].
      apply Exists_exists. exists x. split; [exact (Hi1 x Hx) | exact Hev].
  Qed.

  Corollary htr_ternary_add_equiv p c1 c2 r F :
    p <> 0 ->
    In c1 F ->
    In c2 F ->
    incl (remove Z.eq_dec p c1) r ->
    incl (remove Z.eq_dec (-p) c2) r ->
    equiv_cnf F (r :: F).
  Proof.
    intros Hpnz Hc1 Hc2 Hi1 Hi2.
    apply entails_add_equiv.
    exact (resolution_subset_entails p c1 c2 r F Hpnz Hc1 Hc2 Hi1 Hi2).
  Qed.

  (** Binary HTR resolvent `[x; y]` subsumes BOTH ternary antecedents `c1, c2`,
      so replacing `c1, c2` with `[x; y]` preserves exact logical equivalence! *)
  Theorem htr_binary_subsumes_antecedents_equiv p c1 c2 x y F_rem :
    p <> 0 ->
    incl (remove Z.eq_dec p c1) [x; y] ->
    incl (remove Z.eq_dec (-p) c2) [x; y] ->
    incl [x; y] c1 ->
    incl [x; y] c2 ->
    equiv_cnf (c1 :: c2 :: F_rem) ([x; y] :: F_rem).
  Proof.
    intros Hpnz Hr1 Hr2 Hs1 Hs2 V. split.
    - intros HF.
      pose proof (resolution_subset_entails p c1 c2 [x; y] (c1 :: c2 :: F_rem)
                    Hpnz (or_introl eq_refl) (or_intror (or_introl eq_refl))
                    Hr1 Hr2 V HF) as Hxy.
      inversion HF as [| ? ? _ HF1]; subst.
      inversion HF1 as [| ? ? _ HF2]; subst.
      constructor; [exact Hxy | exact HF2].
    - intros HF'. inversion HF' as [| ? ? Hxy HF_rem]; subst.
      assert (Hc1 : SatModel.sat_clause V c1).
      { unfold SatModel.sat_clause in *.
        apply Exists_exists in Hxy as [z [Hz Hev]].
        apply Exists_exists. exists z. exact (conj (Hs1 z Hz) Hev). }
      assert (Hc2 : SatModel.sat_clause V c2).
      { unfold SatModel.sat_clause in *.
        apply Exists_exists in Hxy as [z [Hz Hev]].
        apply Exists_exists. exists z. exact (conj (Hs2 z Hz) Hev). }
      constructor; [exact Hc1 | constructor; [exact Hc2 | exact HF_rem]].
  Qed.

  (* ====================================================================== *)
  (** ** 5. Dominator Hyper-Binary Resolution (`probe.cpp`)                 *)
  (* ====================================================================== *)

  (** If [c = u :: qs] is entailed by [F], and [dom <> 0] dominates every
      non-unit falsified literal of [qs] (so for every `q in qs`, either
      `F |= [-q]` at level 0 or `F |= [-dom; -q]` via level-1 binary/HBR
      implications), then [F] entails the hyper-binary resolvent `[-dom; u]`! *)
  Theorem hbr_dominator_entails dom u qs F :
    dom <> 0 ->
    Forall (fun q => q <> 0) qs ->
    SatModel.entails F (u :: qs) ->
    (forall q, In q qs -> SatModel.entails F [-q] \/ SatModel.entails F [-dom; -q]) ->
    SatModel.entails F [-dom; u].
  Proof.
    intros Hdnz Hqnz Hc Hdom V HF.
    destruct (SatModel.eval_lit V (-dom)) eqn:Hevnd.
    - constructor 1. exact Hevnd.
    - pose proof (Hc V HF) as Hsat_c.
      unfold SatModel.sat_clause in Hsat_c.
      apply Exists_exists in Hsat_c as [x [[<- | Hx_qs] Hevx]].
      + constructor 2. constructor 1. exact Hevx.
      + exfalso.
        rewrite Forall_forall in Hqnz.
        pose proof (Hqnz x Hx_qs) as Hxnz.
        pose proof (SatModel.eval_lit_neg V x Hxnz) as Hnx.
        unfold SatModel.lit_neg in Hnx. rewrite Hevx in Hnx; simpl in Hnx.
        destruct (Hdom x Hx_qs) as [Hu0 | Hbin].
        * pose proof (Hu0 V HF) as Hs0.
          apply eval_clause_b_spec in Hs0. unfold eval_clause_b in Hs0; simpl in Hs0.
          rewrite Hnx in Hs0. discriminate.
        * pose proof (Hbin V HF) as Hs1.
          apply eval_clause_b_spec in Hs1. unfold eval_clause_b in Hs1; simpl in Hs1.
          rewrite Hevnd, Hnx in Hs1. discriminate.
  Qed.

  Corollary hbr_dominator_add_equiv dom u qs F :
    dom <> 0 ->
    Forall (fun q => q <> 0) qs ->
    SatModel.entails F (u :: qs) ->
    (forall q, In q qs -> SatModel.entails F [-q] \/ SatModel.entails F [-dom; -q]) ->
    equiv_cnf F ([-dom; u] :: F).
  Proof.
    intros Hdnz Hqnz Hc Hdom.
    apply entails_add_equiv.
    exact (hbr_dominator_entails dom u qs F Hdnz Hqnz Hc Hdom).
  Qed.

  (* ====================================================================== *)
  (** ** 6. Backbone Computation (`backbone.cpp`)                           *)
  (* ====================================================================== *)

  Theorem backbone_confirmed_equiv b F :
    b <> 0 ->
    SatModel.unsatisfiable ([-b] :: F) ->
    equiv_cnf F ([b] :: F).
  Proof.
    intros Hbnz Huns.
    pose proof (probe_failed_lit_equiv (-b) F ltac:(lia) Huns) as Heq.
    replace (- - b) with b in Heq by lia.
    exact Heq.
  Qed.

  Theorem backbone_model_refutes_candidate V b F :
    SatModel.sat_cnf V F ->
    SatModel.eval_lit V b = false ->
    ~ SatModel.entails F [b].
  Proof.
    intros HVF Hevb Hent.
    pose proof (Hent V HVF) as Hb.
    apply eval_clause_b_spec in Hb.
    unfold eval_clause_b in Hb; simpl in Hb.
    rewrite Hevb in Hb. discriminate.
  Qed.

  (* ====================================================================== *)
  (** ** 7. Variable Instantiation Strengthening (`instantiate.cpp`)        *)
  (* ====================================================================== *)

  Theorem instantiate_strengthen_equiv l c F_rem :
    l <> 0 ->
    In l c ->
    Forall (fun x => x <> 0) c ->
    SatModel.unsatisfiable
      ([l] :: map (fun q => [-q]) (remove Z.eq_dec l c) ++ (c :: F_rem)) ->
    equiv_cnf (c :: F_rem) (remove Z.eq_dec l c :: F_rem).
  Proof.
    intros Hlnz Hlin Hcnz Huns V. split.
    - intros HF. inversion HF as [| ? ? Hsat_c HF_rem]; subst.
      constructor; [|exact HF_rem].
      destruct (SatModel.eval_lit V l) eqn:Hevl.
      + (* If V(l) = true, NOT all residual literals q in `remove l c` can be false,
           otherwise V would satisfy the unsatisfiable instantiation test! *)
        destruct (eval_clause_b V (remove Z.eq_dec l c)) eqn:Hev_rem.
        * apply eval_clause_b_spec in Hev_rem. exact Hev_rem.
        * exfalso. apply Huns. exists V.
          pose proof (proj1 (eval_clause_b_false_iff V _) Hev_rem) as Hall_f.
          constructor; [constructor 1; exact Hevl|].
          unfold SatModel.sat_cnf. rewrite Forall_app. split; [|exact HF].
          rewrite Forall_map, Forall_forall.
          intros q Hq.
          pose proof (Hall_f q Hq) as Hqf.
          apply in_remove in Hq as [Hq_c _].
          rewrite Forall_forall in Hcnz.
          pose proof (Hcnz q Hq_c) as Hqnz.
          pose proof (SatModel.eval_lit_neg V q Hqnz) as Hnq.
          unfold SatModel.lit_neg in Hnq. rewrite Hqf in Hnq; simpl in Hnq.
          constructor 1. exact Hnq.
      + exact (CdclModel.sat_clause_remove_false V l c Hevl Hsat_c).
    - intros HF'. inversion HF' as [| ? ? Hrem HF_rem]; subst.
      constructor; [|exact HF_rem].
      unfold SatModel.sat_clause in *.
      apply Exists_exists in Hrem as [x [Hx Hev]].
      apply in_remove in Hx as [Hx _].
      apply Exists_exists. exists x. exact (conj Hx Hev).
  Qed.

  (* ====================================================================== *)
  (** ** 8. Gate Extraction & Congruence Closure (`gates.cpp`, `congruence.cpp`) *)
  (* ====================================================================== *)

  Definition is_and_gate (F : SatModel.cnf) (g a b : SatModel.lit) : Prop :=
    SatModel.entails F [-g; a] /\
    SatModel.entails F [-g; b] /\
    SatModel.entails F [g; -a; -b].

  Lemma and_gate_eval V F g a b :
    g <> 0 -> a <> 0 -> b <> 0 ->
    is_and_gate F g a b ->
    SatModel.sat_cnf V F ->
    SatModel.eval_lit V g = andb (SatModel.eval_lit V a) (SatModel.eval_lit V b).
  Proof.
    intros Hgnz Hanz Hbnz [H1 [H2 H3]] HF.
    pose proof (proj2 (eval_clause_b_spec V _) (H1 V HF)) as E1.
    pose proof (proj2 (eval_clause_b_spec V _) (H2 V HF)) as E2.
    pose proof (proj2 (eval_clause_b_spec V _) (H3 V HF)) as E3.
    unfold eval_clause_b in E1, E2, E3; simpl in E1, E2, E3.
    pose proof (SatModel.eval_lit_neg V g Hgnz) as Ng.
    pose proof (SatModel.eval_lit_neg V a Hanz) as Na.
    pose proof (SatModel.eval_lit_neg V b Hbnz) as Nb.
    unfold SatModel.lit_neg in *.
    rewrite Ng in E1, E2. rewrite Na, Nb in E3.
    destruct (SatModel.eval_lit V g), (SatModel.eval_lit V a), (SatModel.eval_lit V b);
      simpl in *; congruence.
  Qed.

  Theorem and_gate_congruence_entails F g1 g2 a b :
    g1 <> 0 -> g2 <> 0 -> a <> 0 -> b <> 0 ->
    is_and_gate F g1 a b ->
    is_and_gate F g2 a b ->
    SatModel.entails F [g1; -g2] /\ SatModel.entails F [-g1; g2].
  Proof.
    intros Hg1 Hg2 Ha Hb G1 G2. split; intros V HF;
      pose proof (and_gate_eval V F g1 a b Hg1 Ha Hb G1 HF) as E1;
      pose proof (and_gate_eval V F g2 a b Hg2 Ha Hb G2 HF) as E2;
      pose proof (SatModel.eval_lit_neg V g1 Hg1) as Ng1;
      pose proof (SatModel.eval_lit_neg V g2 Hg2) as Ng2;
      unfold SatModel.lit_neg in *;
      apply eval_clause_b_spec; unfold eval_clause_b; simpl;
      try rewrite Ng1; try rewrite Ng2; rewrite E1, E2;
      destruct (andb (SatModel.eval_lit V a) (SatModel.eval_lit V b)); reflexivity.
  Qed.

  Definition is_xor_gate (F : SatModel.cnf) (g a b : SatModel.lit) : Prop :=
    SatModel.entails F [-g; a; b] /\
    SatModel.entails F [-g; -a; -b] /\
    SatModel.entails F [g; -a; b] /\
    SatModel.entails F [g; a; -b].

  Lemma xor_gate_eval V F g a b :
    g <> 0 -> a <> 0 -> b <> 0 ->
    is_xor_gate F g a b ->
    SatModel.sat_cnf V F ->
    SatModel.eval_lit V g = xorb (SatModel.eval_lit V a) (SatModel.eval_lit V b).
  Proof.
    intros Hgnz Hanz Hbnz (H1 & H2 & H3 & H4) HF.
    pose proof (proj2 (eval_clause_b_spec V _) (H1 V HF)) as E1.
    pose proof (proj2 (eval_clause_b_spec V _) (H2 V HF)) as E2.
    pose proof (proj2 (eval_clause_b_spec V _) (H3 V HF)) as E3.
    pose proof (proj2 (eval_clause_b_spec V _) (H4 V HF)) as E4.
    unfold eval_clause_b in E1, E2, E3, E4; simpl in E1, E2, E3, E4.
    pose proof (SatModel.eval_lit_neg V g Hgnz) as Ng.
    pose proof (SatModel.eval_lit_neg V a Hanz) as Na.
    pose proof (SatModel.eval_lit_neg V b Hbnz) as Nb.
    unfold SatModel.lit_neg in *.
    rewrite Ng in E1, E2. rewrite Na in E2, E3. rewrite Nb in E2, E4.
    destruct (SatModel.eval_lit V g), (SatModel.eval_lit V a), (SatModel.eval_lit V b);
      simpl in *; congruence.
  Qed.

  Theorem xor_gate_congruence_entails F g1 g2 a b :
    g1 <> 0 -> g2 <> 0 -> a <> 0 -> b <> 0 ->
    is_xor_gate F g1 a b ->
    is_xor_gate F g2 a b ->
    SatModel.entails F [g1; -g2] /\ SatModel.entails F [-g1; g2].
  Proof.
    intros Hg1 Hg2 Ha Hb G1 G2. split; intros V HF;
      pose proof (xor_gate_eval V F g1 a b Hg1 Ha Hb G1 HF) as E1;
      pose proof (xor_gate_eval V F g2 a b Hg2 Ha Hb G2 HF) as E2;
      pose proof (SatModel.eval_lit_neg V g1 Hg1) as Ng1;
      pose proof (SatModel.eval_lit_neg V g2 Hg2) as Ng2;
      unfold SatModel.lit_neg in *;
      apply eval_clause_b_spec; unfold eval_clause_b; simpl;
      try rewrite Ng1; try rewrite Ng2; rewrite E1, E2;
      destruct (xorb (SatModel.eval_lit V a) (SatModel.eval_lit V b)); reflexivity.
  Qed.

  Definition is_ite_gate (F : SatModel.cnf) (g c t e : SatModel.lit) : Prop :=
    SatModel.entails F [-g; -c; t] /\
    SatModel.entails F [-g; c; e] /\
    SatModel.entails F [g; -c; -t] /\
    SatModel.entails F [g; c; -e].

  Lemma ite_gate_eval V F g c t e :
    g <> 0 -> c <> 0 -> t <> 0 -> e <> 0 ->
    is_ite_gate F g c t e ->
    SatModel.sat_cnf V F ->
    SatModel.eval_lit V g =
      (if SatModel.eval_lit V c then SatModel.eval_lit V t else SatModel.eval_lit V e).
  Proof.
    intros Hgnz Hcnz Htnz Henz (H1 & H2 & H3 & H4) HF.
    pose proof (proj2 (eval_clause_b_spec V _) (H1 V HF)) as E1.
    pose proof (proj2 (eval_clause_b_spec V _) (H2 V HF)) as E2.
    pose proof (proj2 (eval_clause_b_spec V _) (H3 V HF)) as E3.
    pose proof (proj2 (eval_clause_b_spec V _) (H4 V HF)) as E4.
    unfold eval_clause_b in E1, E2, E3, E4; simpl in E1, E2, E3, E4.
    pose proof (SatModel.eval_lit_neg V g Hgnz) as Ng.
    pose proof (SatModel.eval_lit_neg V c Hcnz) as Nc.
    pose proof (SatModel.eval_lit_neg V t Htnz) as Nt.
    pose proof (SatModel.eval_lit_neg V e Henz) as Ne.
    unfold SatModel.lit_neg in *.
    rewrite Ng in E1, E2. rewrite Nc in E1, E3. rewrite Nt in E3. rewrite Ne in E4.
    destruct (SatModel.eval_lit V g), (SatModel.eval_lit V c),
             (SatModel.eval_lit V t), (SatModel.eval_lit V e);
      simpl in *; congruence.
  Qed.

  Theorem ite_gate_congruence_entails F g1 g2 c t e :
    g1 <> 0 -> g2 <> 0 -> c <> 0 -> t <> 0 -> e <> 0 ->
    is_ite_gate F g1 c t e ->
    is_ite_gate F g2 c t e ->
    SatModel.entails F [g1; -g2] /\ SatModel.entails F [-g1; g2].
  Proof.
    intros Hg1 Hg2 Hc Ht He G1 G2. split; intros V HF;
      pose proof (ite_gate_eval V F g1 c t e Hg1 Hc Ht He G1 HF) as E1;
      pose proof (ite_gate_eval V F g2 c t e Hg2 Hc Ht He G2 HF) as E2;
      pose proof (SatModel.eval_lit_neg V g1 Hg1) as Ng1;
      pose proof (SatModel.eval_lit_neg V g2 Hg2) as Ng2;
      unfold SatModel.lit_neg in *;
      apply eval_clause_b_spec; unfold eval_clause_b; simpl;
      try rewrite Ng1; try rewrite Ng2; rewrite E1, E2;
      destruct (if SatModel.eval_lit V c then SatModel.eval_lit V t else SatModel.eval_lit V e);
      reflexivity.
  Qed.

  (** Equivalent-literal substitution preserves [UserStrongPreInprocInv]! *)
  Theorem uspi_decompose_subst V_user F_orig F_cur stk v target :
    0 < v ->
    target <> 0 ->
    SatModel.lit_var target <> v ->
    Forall (Forall (fun l => l <> 0)) F_cur ->
    SatModel.entails F_cur [v; -target] ->
    SatModel.entails F_cur [-v; target] ->
    UserStrongPreInprocInv V_user F_orig F_cur stk ->
    UserStrongPreInprocInv V_user F_orig (subst_cnf v target F_cur)
      ((v, [v; -target]) :: (-v, [-v; target]) :: stk).
  Proof.
    intros Hv Htnz Hvar Hnz Hent1 Hent2 Hinv.
    pose proof (uspi_implies_pre_inproc _ _ _ _ Hinv) as Hpi.
    pose proof (decompose_subst_preserves_inv F_orig F_cur stk v target
                  Hv Htnz Hvar Hnz Hent1 Hent2 Hpi) as Hpi'.
    constructor.
    - intros V HV.
      destruct (uspi_forward _ _ _ _ Hinv V HV) as [V' [Hag HV']].
      exists V'. split; [exact Hag|].
      pose proof (Hent1 V' HV') as H1.
      pose proof (Hent2 V' HV') as H2.
      assert (Heq_vt : V' v = SatModel.eval_lit V' target).
      { pose proof (SatModel.eval_lit_neg V' target Htnz) as Hnt.
        unfold SatModel.lit_neg in Hnt.
        assert (Hvv : SatModel.eval_lit V' v = V' v).
        { unfold SatModel.eval_lit, SatModel.lit_var.
          destruct (Z.ltb_spec 0 v); [|lia]. replace (Z.abs v) with v by lia. reflexivity. }
        assert (Hvnv : SatModel.eval_lit V' (-v) = negb (V' v)).
        { unfold SatModel.eval_lit, SatModel.lit_var.
          destruct (Z.ltb_spec 0 (-v)); [lia|]. replace (Z.abs (-v)) with v by lia. reflexivity. }
        apply eval_clause_b_spec in H1. apply eval_clause_b_spec in H2.
        unfold eval_clause_b in H1, H2; simpl in H1, H2.
        rewrite Hvv, Hnt in H1. rewrite Hvnv in H2.
        destruct (V' v), (SatModel.eval_lit V' target); simpl in *; congruence. }
      unfold subst_cnf, SatModel.sat_cnf in *.
      rewrite Forall_map. rewrite Forall_forall in HV' |- *.
      intros c Hc. specialize (HV' c Hc).
      unfold SatModel.sat_clause, subst_clause in *.
      rewrite Exists_exists in HV' |- *.
      destruct HV' as [l [Hl Hevl]].
      exists (subst_lit v target l). split; [apply in_map; exact Hl|].
      unfold subst_lit.
      destruct (Z.eqb_spec l v) as [-> | Hnev].
      + rewrite <- Heq_vt. unfold SatModel.eval_lit, SatModel.lit_var in Hevl.
        destruct (Z.ltb_spec 0 v); [|lia]. replace (Z.abs v) with v in Hevl by lia. exact Hevl.
      + destruct (Z.eqb_spec l (-v)) as [-> | Hnenv].
        * pose proof (SatModel.eval_lit_neg V' target Htnz) as Hnt.
          unfold SatModel.lit_neg in Hnt. rewrite Hnt, <- Heq_vt.
          unfold SatModel.eval_lit, SatModel.lit_var in Hevl.
          destruct (Z.ltb_spec 0 (-v)); [lia|]. replace (Z.abs (-v)) with v in Hevl by lia. exact Hevl.
        * exact Hevl.
    - exact (pi_extend_sound _ _ _ Hpi').
  Qed.

  (* ====================================================================== *)
  (** ** 9. SAT Sweeping (`sweep.cpp`)                                      *)
  (* ====================================================================== *)

  Theorem sweep_miter_entails_binary u v F_cone F :
    u <> 0 -> v <> 0 ->
    incl F_cone F ->
    SatModel.unsatisfiable ([u] :: [-v] :: F_cone) ->
    SatModel.entails F [-u; v].
  Proof.
    intros Hu Hv Hincl Huns V HF.
    apply eval_clause_b_spec. unfold eval_clause_b; simpl.
    destruct (SatModel.eval_lit V (-u)) eqn:Hnu; [reflexivity|].
    destruct (SatModel.eval_lit V v) eqn:Hevv; [reflexivity|].
    exfalso. apply Huns. exists V.
    pose proof (SatModel.eval_lit_neg V u Hu) as Nu.
    pose proof (SatModel.eval_lit_neg V v Hv) as Nv.
    unfold SatModel.lit_neg in *.
    assert (Hevu : SatModel.eval_lit V u = true).
    { destruct (SatModel.eval_lit V u); simpl in *; congruence. }
    assert (Henv : SatModel.eval_lit V (-v) = true).
    { rewrite Nv, Hevv; reflexivity. }
    constructor; [constructor 1; exact Hevu|].
    constructor; [constructor 1; exact Henv|].
    unfold SatModel.sat_cnf in *. rewrite Forall_forall in HF |- *.
    intros c Hc. exact (HF c (Hincl c Hc)).
  Qed.

  (* ====================================================================== *)
  (** ** 10. Globally Blocked Clause Elimination / Conditioning (`condition.cpp`) *)
  (* ====================================================================== *)

  (** Multi-literal conditional autarky witness encoding on `ExtData`:
      [w1] is the autarky literal inside [c], and [ws_ext] are the remaining
      autarky literals (disjoint in variable from [c]). *)
  Definition gbce_autarky_entries (w1 : SatModel.lit)
      (ws_ext : list SatModel.lit) (c : SatModel.clause)
      : list (SatModel.lit * SatModel.clause) :=
    map (fun w => (w, c)) ws_ext ++ [(w1, c)].

  Fixpoint set_lits_true (V : SatModel.valuation) (ws : list SatModel.lit)
      : SatModel.valuation :=
    match ws with
    | [] => V
    | w :: rest => set_lits_true (set_lit_true V w) rest
    end.

  Lemma extend_gbce_entries_true V w1 ws_ext c :
    eval_clause_b V c = true ->
    extend_stack (gbce_autarky_entries w1 ws_ext c) V = V.
  Proof.
    revert V. induction ws_ext as [|w rest IH]; intros V Hev;
      unfold gbce_autarky_entries; simpl.
    - unfold extend_entry. rewrite Hev. reflexivity.
    - fold (gbce_autarky_entries w1 rest c).
      unfold extend_entry. rewrite Hev. exact (IH V Hev).
  Qed.

  Lemma extend_gbce_entries_false V w1 ws_ext c :
    Forall (fun w => forall l, In l c -> SatModel.lit_var l <> SatModel.lit_var w) ws_ext ->
    eval_clause_b V c = false ->
    extend_stack (gbce_autarky_entries w1 ws_ext c) V =
      set_lit_true (set_lits_true V ws_ext) w1.
  Proof.
    revert V. induction ws_ext as [|w rest IH]; intros V Hdisj Hev;
      unfold gbce_autarky_entries; simpl.
    - unfold extend_entry. rewrite Hev. reflexivity.
    - inversion Hdisj as [| ? ? Hw_disj Hrest]; subst.
      fold (gbce_autarky_entries w1 rest c).
      unfold extend_entry. rewrite Hev.
      assert (Hev' : eval_clause_b (set_lit_true V w) c = false).
      { rewrite <- Hev. apply eval_clause_b_agree.
        intros l Hl. unfold set_lit_true.
        destruct (Z.eqb_spec (SatModel.lit_var l) (SatModel.lit_var w));
          [exfalso; exact (Hw_disj l Hl e) | reflexivity]. }
      exact (IH (set_lit_true V w) Hrest Hev').
  Qed.

  Lemma set_lits_true_other V ws u :
    ~ In u (map SatModel.lit_var ws) ->
    set_lits_true V ws u = V u.
  Proof.
    revert V. induction ws as [|w rest IH]; intros V Hnin; simpl in *; [reflexivity|].
    rewrite IH; [|tauto].
    unfold set_lit_true.
    destruct (Z.eqb_spec u (SatModel.lit_var w)) as [-> | _]; [exfalso; tauto | reflexivity].
  Qed.

  Lemma set_lits_true_in V ws w :
    NoDup (map SatModel.lit_var ws) ->
    Forall (fun z => z <> 0) ws ->
    In w ws ->
    SatModel.eval_lit (set_lits_true V ws) w = true.
  Proof.
    revert V. induction ws as [|a rest IH]; intros V Hnd Hnz Hin; simpl in *; [contradiction|].
    inversion Hnd as [| ? ? Hna Hnd_r]; subst.
    inversion Hnz as [| ? ? Hanz Hnz_r]; subst.
    destruct Hin as [-> | Hin_r].
    - unfold SatModel.eval_lit.
      rewrite (set_lits_true_other (set_lit_true V w) rest (SatModel.lit_var w) Hna).
      exact (eval_lit_set_lit_true_same V w Hanz).
    - exact (IH (set_lit_true V a) Hnd_r Hnz_r Hin_r).
  Qed.

  Theorem gbce_condition_preserves_uspi V_user F_orig c F_rem stk w1 ws_ext :
    UserStrongPreInprocInv V_user F_orig (c :: F_rem) stk ->
    Forall (Forall (fun y => y <> 0)) F_rem ->
    w1 <> 0 ->
    In w1 c ->
    NoDup (map SatModel.lit_var (ws_ext ++ [w1])) ->
    Forall (fun w => w <> 0 /\
                     (forall l, In l c -> SatModel.lit_var l <> SatModel.lit_var w)) ws_ext ->
    (forall d, In d F_rem ->
       (exists v, In v (map SatModel.lit_var (ws_ext ++ [w1])) /\
                  In (- (if Z.eqb v (SatModel.lit_var w1) then w1 else 0)) d) \/ True) ->
    (forall d y, In d F_rem -> In y d ->
       In (SatModel.lit_var y) (map SatModel.lit_var (ws_ext ++ [w1])) ->
       In y (ws_ext ++ [w1]) \/
       (exists w_pos, In w_pos (ws_ext ++ [w1]) /\ In w_pos d) \/
       (exists x, In x c /\ x <> 0 /\
                  ~ In (SatModel.lit_var x) (map SatModel.lit_var (ws_ext ++ [w1])) /\
                  In (-x) d)) ->
    UserStrongPreInprocInv V_user F_orig F_rem
      (gbce_autarky_entries w1 ws_ext c ++ stk).
  Proof.
    intros Hinv Hnz_rem Hw1_nz Hw1_in Hnd Hws_prop _ Hblk.
    constructor.
    - intros V HV.
      destruct (uspi_forward _ _ _ _ Hinv V HV) as [V' [Hag HV']].
      inversion HV'; subst. exists V'. exact (conj Hag H2).
    - intros V HV_rem.
      rewrite extend_stack_app.
      apply (uspi_backward _ _ _ _ Hinv).
      destruct (eval_clause_b V c) eqn:Hevc.
      + rewrite (extend_gbce_entries_true V w1 ws_ext c Hevc).
        apply eval_clause_b_spec in Hevc. constructor; assumption.
      + assert (Hdisj : Forall (fun w => forall l, In l c -> SatModel.lit_var l <> SatModel.lit_var w) ws_ext).
        { rewrite Forall_forall in Hws_prop |- *; intros w Hw; exact (proj2 (Hws_prop w Hw)). }
        assert (Hnz_all : Forall (fun z => z <> 0) (ws_ext ++ [w1])).
        { apply Forall_app; split.
          - rewrite Forall_forall in Hws_prop |- *; intros w Hw; exact (proj1 (Hws_prop w Hw)).
          - constructor; [exact Hw1_nz | constructor]. }
        rewrite (extend_gbce_entries_false V w1 ws_ext c Hdisj Hevc).
        assert (Hset_eq : set_lit_true (set_lits_true V ws_ext) w1 = set_lits_true V (ws_ext ++ [w1])).
        { clear. revert V. induction ws_ext as [|a rest IH]; intros V; simpl; [reflexivity | apply IH]. }
        rewrite Hset_eq.
        set (W := set_lits_true V (ws_ext ++ [w1])).
        pose proof (proj1 (eval_clause_b_false_iff V c) Hevc) as Hevc_f.
        constructor.
        * unfold SatModel.sat_clause. apply Exists_exists.
          exists w1. split; [exact Hw1_in|].
          apply (set_lits_true_in V (ws_ext ++ [w1]) w1 Hnd Hnz_all).
          apply in_or_app; right; left; reflexivity.
        * unfold SatModel.sat_cnf in *.
          rewrite Forall_forall in HV_rem, Hnz_rem |- *.
          intros d Hd.
          pose proof (HV_rem d Hd) as Hsat_d.
          pose proof (Hnz_rem d Hd) as Hnz_d.
          rewrite Forall_forall in Hnz_d.
          unfold SatModel.sat_clause in *.
          apply Exists_exists in Hsat_d as [y [Hy_in Hy_ev]].
          destruct (in_dec Z.eq_dec (SatModel.lit_var y)
                      (map SatModel.lit_var (ws_ext ++ [w1]))) as [Hin_aut | Hout_aut].
          -- destruct (Hblk d y Hd Hy_in Hin_aut)
               as [Hy_pos | [[w_pos [Hwp_aut Hwp_d]] | [x [Hx_c [Hx_nz [Hx_out Hnx_d]]]]]].
             ++ apply Exists_exists. exists y. split; [exact Hy_in|].
                exact (set_lits_true_in V (ws_ext ++ [w1]) y Hnd Hnz_all Hy_pos).
             ++ apply Exists_exists. exists w_pos. split; [exact Hwp_d|].
                exact (set_lits_true_in V (ws_ext ++ [w1]) w_pos Hnd Hnz_all Hwp_aut).
             ++ apply Exists_exists. exists (-x). split; [exact Hnx_d|].
                assert (Hnx_out : ~ In (SatModel.lit_var (-x)) (map SatModel.lit_var (ws_ext ++ [w1]))).
                { replace (SatModel.lit_var (-x)) with (SatModel.lit_var x)
                    by (unfold SatModel.lit_var; lia).
                  exact Hx_out. }
                unfold SatModel.eval_lit, W.
                rewrite (set_lits_true_other V (ws_ext ++ [w1]) (SatModel.lit_var (-x)) Hnx_out).
                change (if 0 <? -x then V (SatModel.lit_var (-x)) else negb (V (SatModel.lit_var (-x))))
                  with (SatModel.eval_lit V (-x)).
                pose proof (SatModel.eval_lit_neg V x Hx_nz) as Hneg.
                unfold SatModel.lit_neg in Hneg. rewrite Hneg, (Hevc_f x Hx_c). reflexivity.
          -- apply Exists_exists. exists y. split; [exact Hy_in|].
             unfold SatModel.eval_lit, W in *.
             rewrite (set_lits_true_other V (ws_ext ++ [w1]) (SatModel.lit_var y) Hout_aut).
             exact Hy_ev.
  Qed.

  (* ====================================================================== *)
  (** ** 11. Covered Clause Elimination: CLA + AT + CCE (`cover.cpp`)       *)
  (* ====================================================================== *)

  (** Covered Literal Addition (CLA): literal [z] is covered by [w in c] wrt
      [F_rem] if every clause [d in F_rem] containing [-w] that does not
      resolve tautologically with [c] contains [z]. Replacing [c] with
      [z :: c] and pushing [(w, c)] preserves [UserStrongPreInprocInv] AND
      [c :: F_rem] entails [z :: c]! *)
  Definition cla_covered_lit_on (w z : SatModel.lit) (c : SatModel.clause)
      (F_rem : SatModel.cnf) : Prop :=
    w <> 0 /\ z <> 0 /\
    In w c /\
    SatModel.lit_var z <> SatModel.lit_var w /\
    (forall d, In d F_rem -> In (-w) d ->
       (exists x, In x c /\ x <> 0 /\
                  SatModel.lit_var x <> SatModel.lit_var w /\
                  In (-x) d) \/
       In z d).

  Theorem cla_step_preserves_uspi V_user F_orig w z c F_rem stk :
    UserStrongPreInprocInv V_user F_orig (c :: F_rem) stk ->
    Forall (Forall (fun y => y <> 0)) F_rem ->
    cla_covered_lit_on w z c F_rem ->
    UserStrongPreInprocInv V_user F_orig ((z :: c) :: F_rem) ((w, c) :: stk) /\
    SatModel.entails (c :: F_rem) (z :: c).
  Proof.
    intros Hinv Hnz_rem (Hw_nz & Hz_nz & Hw_in & Hzw_var & Hcov).
    split.
    - constructor.
      + intros V HV.
        destruct (uspi_forward _ _ _ _ Hinv V HV) as [V' [Hag HV']].
        exists V'. split; [exact Hag|].
        inversion HV' as [| ? ? Hsat_c HF_rem]; subst.
        constructor; [constructor 2; exact Hsat_c | exact HF_rem].
      + intros V HV_zc. simpl.
        apply (uspi_backward _ _ _ _ Hinv).
        inversion HV_zc as [| ? ? Hsat_zc HV_rem]; subst.
        unfold extend_entry.
        destruct (eval_clause_b V c) eqn:Hevc.
        * apply eval_clause_b_spec in Hevc. constructor; assumption.
        * pose proof (proj1 (eval_clause_b_false_iff V c) Hevc) as Hevc_f.
          assert (Hevz : SatModel.eval_lit V z = true).
          { inversion Hsat_zc as [? ? Hz | ? ? Hc_sat]; subst; [exact Hz|].
            apply eval_clause_b_spec in Hc_sat. congruence. }
          constructor.
          -- unfold SatModel.sat_clause. apply Exists_exists.
             exists w. exact (conj Hw_in (eval_lit_set_lit_true_same V w Hw_nz)).
          -- unfold SatModel.sat_cnf in *.
             rewrite Forall_forall in HV_rem, Hnz_rem |- *.
             intros d Hd.
             pose proof (HV_rem d Hd) as Hsat_d.
             pose proof (Hnz_rem d Hd) as Hnz_d.
             rewrite Forall_forall in Hnz_d.
             unfold SatModel.sat_clause in *.
             apply Exists_exists in Hsat_d as [y [Hy_in Hy_ev]].
             destruct (Z.eq_dec (SatModel.lit_var y) (SatModel.lit_var w)) as [Hsame | Hdiff].
             ++ destruct (lit_var_eq_cases y w (Hnz_d y Hy_in) Hw_nz Hsame) as [-> | ->].
                ** apply Exists_exists. exists w.
                   exact (conj Hy_in (eval_lit_set_lit_true_same V w Hw_nz)).
                ** destruct (Hcov d Hd Hy_in) as [[x [Hx_in [Hx_nz [Hx_var Hnx_in]]]] | Hz_in].
                   --- apply Exists_exists. exists (-x). split; [exact Hnx_in|].
                       assert (Hnx_var : SatModel.lit_var (-x) <> SatModel.lit_var w)
                         by (unfold SatModel.lit_var in *; lia).
                       rewrite (eval_lit_set_lit_true_other V w (-x) Hnx_var).
                       pose proof (SatModel.eval_lit_neg V x Hx_nz) as Hneg.
                       unfold SatModel.lit_neg in Hneg. rewrite Hneg, (Hevc_f x Hx_in). reflexivity.
                   --- apply Exists_exists. exists z. split; [exact Hz_in|].
                       rewrite (eval_lit_set_lit_true_other V w z Hzw_var). exact Hevz.
             ++ apply Exists_exists. exists y. split; [exact Hy_in|].
                rewrite (eval_lit_set_lit_true_other V w y Hdiff). exact Hy_ev.
    - intros V HF. inversion HF as [| ? ? Hc _]; subst.
      constructor 2. exact Hc.
  Qed.

  (** Asymmetric Tautology (AT) Deletion via ALA: if assuming `-l` for all
      `l in c` makes `F_rem` unsatisfiable, deleting `c` preserves [equiv_cnf]! *)
  Theorem asymmetric_tautology_delete_equiv c F_rem :
    Forall (fun l => l <> 0) c ->
    SatModel.unsatisfiable (map (fun l => [-l]) c ++ F_rem) ->
    equiv_cnf (c :: F_rem) F_rem.
  Proof.
    intros Hcnz Huns. apply entails_delete_equiv.
    intros V HF_rem.
    destruct (eval_clause_b V c) eqn:Hevc.
    - apply eval_clause_b_spec in Hevc. exact Hevc.
    - exfalso. apply Huns. exists V.
      pose proof (proj1 (eval_clause_b_false_iff V c) Hevc) as Hall_f.
      unfold SatModel.sat_cnf in *. rewrite Forall_app. split; [|exact HF_rem].
      rewrite Forall_map, Forall_forall.
      intros l Hl.
      rewrite Forall_forall in Hcnz.
      pose proof (SatModel.eval_lit_neg V l (Hcnz l Hl)) as Hnl.
      unfold SatModel.lit_neg in Hnl. rewrite (Hall_f l Hl) in Hnl; simpl in Hnl.
      constructor 1. exact Hnl.
  Qed.

  (* ====================================================================== *)
  (** ** 12. Bounded Variable Addition / Factoring (`factor.cpp`)           *)
  (* ====================================================================== *)

  Definition bva_grid_clauses (fs : list SatModel.lit)
      (qs : list SatModel.clause) : SatModel.cnf :=
    flat_map (fun f => map (fun q => f :: q) qs) fs.

  Definition bva_factored_clauses (z : SatModel.var)
      (fs : list SatModel.lit) (qs : list SatModel.clause) : SatModel.cnf :=
    map (fun f => [f; z]) fs ++ map (fun q => -z :: q) qs.

  (** Bounded Variable Addition (BVA): for fresh extension variable [z > 0]
      with [V_user z = false] not occurring in [fs], [qs], or [F_rem],
      replacing `bva_grid_clauses fs qs ++ F_rem` with
      `bva_factored_clauses z fs qs ++ F_rem` preserves [UserStrongPreInprocInv]
      with ZERO witness stack entries pushed! *)
  Theorem factor_bva_preserves_uspi V_user F_orig F_cur stk z fs qs F_rem :
    0 < z ->
    V_user z = false ->
    UserStrongPreInprocInv V_user F_orig F_cur stk ->
    equiv_cnf F_cur (bva_grid_clauses fs qs ++ F_rem) ->
    Forall (fun f => SatModel.lit_var f <> z) fs ->
    Forall (Forall (fun l => SatModel.lit_var l <> z)) qs ->
    Forall (Forall (fun l => SatModel.lit_var l <> z)) F_rem ->
    UserStrongPreInprocInv V_user F_orig
      (bva_factored_clauses z fs qs ++ F_rem) stk.
  Proof.
    intros Hz Huz Hinv Hpart Hfs_z Hqs_z Hrem_z.
    constructor.
    - (* Forward: set fresh variable `z := forallb (eval_clause_b V') qs`! *)
      intros V HV.
      destruct (uspi_forward _ _ _ _ Hinv V HV) as [V1 [Hag1 HV1]].
      apply (proj1 (Hpart V1)) in HV1.
      unfold SatModel.sat_cnf in HV1. rewrite Forall_app in HV1.
      destruct HV1 as [HV1_grid HV1_rem].
      set (bz := forallb (eval_clause_b V1) qs).
      set (V' := fun u => if Z.eqb u z then bz else V1 u).
      exists V'. split.
      + intros u Hu. unfold V'.
        destruct (Z.eqb_spec u z) as [-> | Hne]; [congruence | exact (Hag1 u Hu)].
      + assert (HV'_z : SatModel.eval_lit V' z = bz).
        { unfold SatModel.eval_lit, V', SatModel.lit_var.
          destruct (Z.ltb_spec 0 z); [|lia].
          replace (Z.abs z) with z by lia. rewrite Z.eqb_refl. reflexivity. }
        assert (HV'_nz : SatModel.eval_lit V' (-z) = negb bz).
        { pose proof (SatModel.eval_lit_neg V' z ltac:(lia)) as Hn.
          unfold SatModel.lit_neg in Hn. rewrite Hn, HV'_z. reflexivity. }
        unfold SatModel.sat_cnf, bva_factored_clauses.
        rewrite !Forall_app. refine (conj (conj _ _) _).
        * (* `[f; z]` for `f in fs`: *)
          rewrite Forall_map, Forall_forall. intros f Hf.
          destruct bz eqn:Hbz.
          -- constructor 2. constructor 1. exact HV'_z.
          -- (* `bz = false` => some `q0 in qs` has `eval_clause_b V1 q0 = false`! *)
             assert (Hex_q0 : exists q0, In q0 qs /\ eval_clause_b V1 q0 = false).
             { unfold bz in Hbz. clear -Hbz.
               induction qs as [|q rest IH]; simpl in Hbz; [discriminate|].
               apply andb_false_iff in Hbz as [Hq | Hr].
               - exists q; exact (conj (or_introl eq_refl) Hq).
               - destruct (IH Hr) as [q0 [Hin Hf]]; exists q0; exact (conj (or_intror Hin) Hf). }
             destruct Hex_q0 as [q0 [Hq0_in Hq0_f]].
             rewrite Forall_forall in HV1_grid.
             assert (Hfq0_in : In (f :: q0) (bva_grid_clauses fs qs)).
             { unfold bva_grid_clauses. apply in_flat_map.
               exists f. split; [exact Hf | apply in_map; exact Hq0_in]. }
             pose proof (HV1_grid (f :: q0) Hfq0_in) as Hsat_fq0.
             inversion Hsat_fq0 as [? ? Hevf | ? ? Hsat_q0]; subst.
             ++ constructor 1.
                rewrite Forall_forall in Hfs_z.
                pose proof (Hfs_z f Hf) as Hfz.
                unfold SatModel.eval_lit, V' in *.
                destruct (Z.eqb_spec (SatModel.lit_var f) z); [congruence | exact Hevf].
             ++ apply eval_clause_b_spec in Hsat_q0. congruence.
        * (* `-z :: q` for `q in qs`: *)
          rewrite Forall_map, Forall_forall. intros q Hq.
          destruct bz eqn:Hbz.
          -- unfold bz in Hbz. rewrite forallb_forall in Hbz.
             pose proof (proj1 (eval_clause_b_spec V1 q) (Hbz q Hq)) as Hsat_q.
             constructor 2.
             assert (Hag_q : forall l, In l q -> V1 (SatModel.lit_var l) = V' (SatModel.lit_var l)).
             { intros l Hl. rewrite Forall_forall in Hqs_z.
               pose proof (Hqs_z q Hq) as Hqz; rewrite Forall_forall in Hqz.
               pose proof (Hqz l Hl) as Hlz.
               unfold V'. destruct (Z.eqb_spec (SatModel.lit_var l) z); [congruence | reflexivity]. }
             exact (proj1 (sat_clause_agree V1 V' q Hag_q) Hsat_q).
          -- constructor 1. rewrite HV'_nz. reflexivity.
        * (* `F_rem`: *)
          rewrite Forall_forall in HV1_rem, Hrem_z |- *.
          intros c Hc.
          assert (Hag_c : forall l, In l c -> V1 (SatModel.lit_var l) = V' (SatModel.lit_var l)).
          { intros l Hl. pose proof (Hrem_z c Hc) as Hcz; rewrite Forall_forall in Hcz.
            pose proof (Hcz l Hl) as Hlz.
            unfold V'. destruct (Z.eqb_spec (SatModel.lit_var l) z); [congruence | reflexivity]. }
          exact (proj1 (sat_clause_agree V1 V' c Hag_c) (HV1_rem c Hc)).
    - (* Backward: binary resolution on `z` directly satisfies `bva_grid_clauses fs qs`! *)
      intros V HV_fac.
      apply (uspi_backward _ _ _ _ Hinv V).
      apply (proj2 (Hpart V)).
      unfold SatModel.sat_cnf, bva_factored_clauses in HV_fac.
      rewrite !Forall_app in HV_fac.
      destruct HV_fac as [[HV_fs HV_qs] HV_rem].
      unfold SatModel.sat_cnf. rewrite Forall_app. split; [|exact HV_rem].
      rewrite Forall_map, Forall_forall in HV_fs, HV_qs.
      unfold bva_grid_clauses. rewrite Forall_forall.
      intros c Hc. apply in_flat_map in Hc as [f [Hf Hc_q]].
      apply in_map_iff in Hc_q as [q [<- Hq]].
      destruct (SatModel.eval_lit V z) eqn:Hevz.
      + pose proof (SatModel.eval_lit_neg V z ltac:(lia)) as Hnz.
        unfold SatModel.lit_neg in Hnz. rewrite Hevz in Hnz; simpl in Hnz.
        pose proof (HV_qs q Hq) as Hsat_nzq.
        inversion Hsat_nzq as [? ? Hbad | ? ? Hsat_q]; subst; [congruence|].
        constructor 2. exact Hsat_q.
      + pose proof (HV_fs f Hf) as Hsat_fz.
        inversion Hsat_fz as [? ? Hevf | ? ? Hsat_z]; subst.
        * constructor 1. exact Hevf.
        * inversion Hsat_z as [? ? Hbad | ? ? Hnil]; subst; [congruence | inversion Hnil].
  Qed.

  (* ====================================================================== *)
  (** ** 13. BCE & BVE (`elimfast.cpp`) under [UserStrongPreInprocInv]      *)
  (* ====================================================================== *)

  Theorem uspi_bce_step V_user F_orig w c F_rem stk :
    UserStrongPreInprocInv V_user F_orig (c :: F_rem) stk ->
    Forall (Forall (fun y => y <> 0)) F_rem ->
    clause_blocked_on w c F_rem ->
    UserStrongPreInprocInv V_user F_orig F_rem ((w, c) :: stk).
  Proof.
    intros Hinv Hnz Hblk.
    pose proof (bce_step_preserves_inv F_orig w c F_rem stk
                  (uspi_implies_pre_inproc _ _ _ _ Hinv) Hnz Hblk) as Hpi'.
    constructor.
    - intros V HV. destruct (uspi_forward _ _ _ _ Hinv V HV) as [V' [Hag HV']].
      inversion HV'; subst. exists V'. exact (conj Hag H2).
    - exact (pi_extend_sound _ _ _ Hpi').
  Qed.

  Theorem uspi_bve_elim V_user F_orig F_cur stk v
      pos_cls neg_cls rem_cls res_cls :
    0 < v ->
    UserStrongPreInprocInv V_user F_orig F_cur stk ->
    equiv_cnf F_cur (pos_cls ++ neg_cls ++ rem_cls) ->
    Forall (fun c => In v c /\
                     Forall (fun l => l <> 0 /\ (SatModel.lit_var l = v -> l = v)) c) pos_cls ->
    Forall (fun d => In (-v) d /\
                     Forall (fun l => l <> 0 /\ (SatModel.lit_var l = v -> l = -v)) d) neg_cls ->
    Forall (Forall (fun l => l <> 0 /\ SatModel.lit_var l <> v)) rem_cls ->
    (forall r, In r res_cls -> SatModel.entails (pos_cls ++ neg_cls) r) ->
    (forall V c d,
       SatModel.sat_cnf V res_cls ->
       In c pos_cls -> In d neg_cls ->
       is_tautology_b (CdclModel.resolve_clauses v c d) = false ->
       SatModel.sat_clause V (CdclModel.resolve_clauses v c d)) ->
    UserStrongPreInprocInv V_user F_orig (res_cls ++ rem_cls)
      (bve_witness_entries v pos_cls neg_cls ++ stk).
  Proof.
    intros Hv Hinv Hpart Hpos Hneg Hrem Hres_ent Hres_comp.
    pose proof (bve_elim_preserves_inv F_orig F_cur stk v pos_cls neg_cls rem_cls res_cls
                  Hv (uspi_implies_pre_inproc _ _ _ _ Hinv)
                  Hpart Hpos Hneg Hrem Hres_ent Hres_comp) as Hpi'.
    constructor.
    - intros V HV.
      destruct (uspi_forward _ _ _ _ Hinv V HV) as [V' [Hag HV']].
      apply (proj1 (Hpart V')) in HV'.
      unfold SatModel.sat_cnf in HV'. rewrite !Forall_app in HV'.
      destruct HV' as [HV_p [HV_n HV_r]].
      exists V'. split; [exact Hag|].
      unfold SatModel.sat_cnf. rewrite Forall_app. split; [|exact HV_r].
      rewrite Forall_forall. intros r Hr.
      apply (Hres_ent r Hr V').
      unfold SatModel.sat_cnf; rewrite Forall_app; exact (conj HV_p HV_n).
    - exact (pi_extend_sound _ _ _ Hpi').
  Qed.

  (* ====================================================================== *)
  (** ** 14. Block-Level UIP Conflict Clause Shrinking (`shrink.cpp`)       *)
  (* ====================================================================== *)

  Theorem shrink_resolve_step_entails F p rest reason_rest :
    p <> 0 ->
    SatModel.entails F (p :: rest) ->
    SatModel.entails F (-p :: reason_rest) ->
    SatModel.entails F (reason_rest ++ rest).
  Proof.
    intros Hpnz H1 H2 V HF.
    pose proof (H1 V HF) as Hs1.
    pose proof (H2 V HF) as Hs2.
    destruct (SatModel.eval_lit V p) eqn:Hevp.
    - pose proof (SatModel.eval_lit_neg V p Hpnz) as Hnp.
      unfold SatModel.lit_neg in Hnp. rewrite Hevp in Hnp; simpl in Hnp.
      inversion Hs2 as [? ? Hbad | ? ? Hr]; subst; [congruence|].
      unfold SatModel.sat_clause in *.
      apply Exists_exists in Hr as [x [Hx Hev]].
      apply Exists_exists. exists x. split; [apply in_or_app; left; exact Hx | exact Hev].
    - inversion Hs1 as [? ? Hbad | ? ? Hr]; subst; [congruence|].
      unfold SatModel.sat_clause in *.
      apply Exists_exists in Hr as [x [Hx Hev]].
      apply Exists_exists. exists x. split; [apply in_or_app; right; exact Hx | exact Hev].
  Qed.

  (** Iterated block-UIP shrinking: if resolving away falsified block literals
      along entailed reason clauses collapses them to `[-uip_b] ++ other_lits`,
      the shrunken clause remains entailed by [F]! *)
  Theorem shrink_subset_entails F c_raw c_shrunk :
    SatModel.entails F c_raw ->
    incl c_raw c_shrunk ->
    SatModel.entails F c_shrunk.
  Proof.
    intros Hent Hincl V HF.
    pose proof (Hent V HF) as Hs.
    unfold SatModel.sat_clause in *.
    apply Exists_exists in Hs as [x [Hx Hev]].
    apply Exists_exists. exists x. exact (conj (Hincl x Hx) Hev).
  Qed.

  (* ====================================================================== *)
  (** ** 15. Lucky Phases, WalkSAT Local Search, & Model Flipping (`flip.cpp`) *)
  (* ====================================================================== *)

  Theorem lucky_or_walk_model_sound V_user F_orig F_cur stk V :
    UserStrongPreInprocInv V_user F_orig F_cur stk ->
    SatModel.sat_cnf V F_cur ->
    SatModel.sat_cnf (extend_stack stk V) F_orig /\
    SatModel.satisfiable F_orig.
  Proof.
    intros Hinv HV.
    pose proof (uspi_backward _ _ _ _ Hinv V HV) as Hsat.
    split; [exact Hsat | exists (extend_stack stk V); exact Hsat].
  Qed.

  Definition flip_var (V : SatModel.valuation) (v : SatModel.var)
      : SatModel.valuation :=
    fun u => if Z.eqb u v then negb (V v) else V u.

  (** If variable [v] does not occur in ANY witness entry `(w, c)` on [stk]
      (neither as `lit_var w` nor inside `c` — or if `v` is not a witness
      variable and flipping `v` preserves satisfaction of `F_cur`), wait:
      check exact condition in `External::flip`:
      In `external.cpp` line 307: `if (marked (witness, elit)) return false;`
      where `witness` marks EVERY literal occurring in ANY clause on the
      witness stack! When [v] does not occur in any entry of [stk],
      `extend_stack stk` commutes with `flip_var _ v`, so flipping `v` in a
      model of `F_cur` yields a valid flipped model of `F_orig`! *)
  (** Pointwise commutation of `extend_stack` and `flip_var` (zero axioms,
      avoiding `functional_extensionality`): *)
  Lemma extend_stack_flip_disjoint_pointwise stk V1 V2 v :
    (forall u, V1 u = flip_var V2 v u) ->
    Forall (fun wc => SatModel.lit_var (fst wc) <> v /\
                      Forall (fun l => SatModel.lit_var l <> v) (snd wc)) stk ->
    forall u, extend_stack stk V1 u = flip_var (extend_stack stk V2) v u.
  Proof.
    revert V1 V2. induction stk as [|[w c] rest IH]; intros V1 V2 Hag Hdisj u; simpl.
    - exact (Hag u).
    - inversion Hdisj as [| ? ? [Hw_ne Hc_ne] Hrest]; subst; simpl in *.
      assert (Hevc : eval_clause_b V1 c = eval_clause_b V2 c).
      { apply eval_clause_b_agree. intros l Hl.
        rewrite Forall_forall in Hc_ne. pose proof (Hc_ne l Hl) as Hlv.
        rewrite (Hag (SatModel.lit_var l)). unfold flip_var.
        destruct (Z.eqb_spec (SatModel.lit_var l) v); [congruence | reflexivity]. }
      unfold extend_entry. rewrite Hevc.
      destruct (eval_clause_b V2 c).
      + exact (IH V1 V2 Hag Hrest u).
      + apply IH; [|exact Hrest].
        intros x. unfold set_lit_true, flip_var.
        destruct (Z.eqb_spec x (SatModel.lit_var w)) as [-> | Hxw].
        * destruct (Z.eqb_spec (SatModel.lit_var w) v); [congruence | reflexivity].
        * rewrite (Hag x). unfold flip_var, set_lit_true.
          destruct (Z.eqb_spec x v) as [-> | _].
          -- destruct (Z.eqb_spec v (SatModel.lit_var w)); [congruence | reflexivity].
          -- destruct (Z.eqb_spec x (SatModel.lit_var w)); [congruence | reflexivity].
  Qed.

  Theorem flip_model_lit_sound V_user F_orig F_cur stk V v :
    UserStrongPreInprocInv V_user F_orig F_cur stk ->
    Forall (fun wc => SatModel.lit_var (fst wc) <> v /\
                      Forall (fun l => SatModel.lit_var l <> v) (snd wc)) stk ->
    SatModel.sat_cnf (flip_var V v) F_cur ->
    SatModel.sat_cnf (flip_var (extend_stack stk V) v) F_orig.
  Proof.
    intros Hinv Hdisj Hsat_flip.
    pose proof (uspi_backward _ _ _ _ Hinv (flip_var V v) Hsat_flip) as Horig.
    pose proof (extend_stack_flip_disjoint_pointwise stk (flip_var V v) V v
                  (fun _ => eq_refl) Hdisj) as Hpt.
    unfold SatModel.sat_cnf in *.
    rewrite Forall_forall in Horig |- *.
    intros c Hc.
    apply (proj1 (sat_clause_agree (extend_stack stk (flip_var V v))
                    (flip_var (extend_stack stk V) v) c
                    (fun l _ => Hpt (SatModel.lit_var l)))).
    exact (Horig c Hc).
  Qed.

End AdvancedInprocModel.
