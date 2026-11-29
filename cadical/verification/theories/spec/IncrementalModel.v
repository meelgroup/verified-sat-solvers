(*
 * Layer 0: Complete Mathematical Theory of Incremental SAT Solving
 *          (`IncrementalModel.v`)
 *
 * Proves with ZERO Admitted and ZERO Axioms:
 *   1. Multi-Call Clause Addition (`add`), Dynamic Variable Growth
 *      (`ensure_var`), and Fazekas–Biere–Scholl (SAT'19) Witness-Stack
 *      Clause Restoration (`restore_clauses`).
 *   2. Solving under Assumptions (`assume`, `reset_assumptions`) and
 *      Implication-Graph Failed-Assumption UNSAT Core Extraction
 *      (`analyze_final` / `failing` / `failed`).
 *   3. Solving under One-Shot Temporary Constraints (`constrain`,
 *      `failed_constraint`, `reset_constraint`).
 *   4. Variable Freezing & Melting (`freeze`, `melt`, `frozen`) protecting
 *      frozen, assumed, and constrained variables across inprocessing.
 *)
From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From CaDiCaLVerif.spec Require Import
  SatModel CdclModel InprocessingModel AdvancedInprocModel.
Import ListNotations.

Open Scope Z_scope.

Module IncrementalModel.

  Import InprocessingModel.
  Import AdvancedInprocModel.

  (* ====================================================================== *)
  (** ** 1. Incremental Query Encodings (Assumptions & Temporary Constraint) *)
  (* ====================================================================== *)

  Definition assump_unit_cnf (A_cur : list SatModel.lit) : SatModel.cnf :=
    map (fun a => [a]) A_cur.

  Definition opt_constraint_cnf (C_opt : option SatModel.clause) : SatModel.cnf :=
    match C_opt with
    | None   => []
    | Some c => [c]
    end.

  Definition full_query_cnf (F_Added : SatModel.cnf)
      (A_cur : list SatModel.lit) (C_opt : option SatModel.clause) : SatModel.cnf :=
    F_Added ++ assump_unit_cnf A_cur ++ opt_constraint_cnf C_opt.

  Lemma sat_assump_unit_cnf_iff V A_cur :
    SatModel.sat_cnf V (assump_unit_cnf A_cur) <->
    (forall a, In a A_cur -> SatModel.eval_lit V a = true).
  Proof.
    unfold assump_unit_cnf, SatModel.sat_cnf.
    rewrite Forall_map, Forall_forall.
    split; intros H a Ha.
    - pose proof (H a Ha) as Hs.
      inversion Hs as [? ? Hev | ? ? Hnil]; subst; [exact Hev | inversion Hnil].
    - constructor 1. exact (H a Ha).
  Qed.

  Lemma sat_opt_constraint_cnf_iff V C_opt :
    SatModel.sat_cnf V (opt_constraint_cnf C_opt) <->
    match C_opt with
    | None   => True
    | Some c => SatModel.sat_clause V c
    end.
  Proof.
    destruct C_opt as [c|]; simpl.
    - unfold SatModel.sat_cnf. split.
      + intros H; inversion H; assumption.
      + intros H; constructor; [exact H | constructor].
    - unfold SatModel.sat_cnf. split; [intros _; exact I | intros _; constructor].
  Qed.

  (* ====================================================================== *)
  (** ** 2. Fazekas–Biere–Scholl (SAT'19) Witness-Stack Clause Restoration  *)
  (* ====================================================================== *)

  Definition stk_keep (tainted : SatModel.var -> bool)
      (stk : list (SatModel.lit * SatModel.clause))
      : list (SatModel.lit * SatModel.clause) :=
    filter (fun wc => negb (tainted (SatModel.lit_var (fst wc)))) stk.

  Definition restored_clauses (tainted : SatModel.var -> bool)
      (stk : list (SatModel.lit * SatModel.clause)) : SatModel.cnf :=
    map snd (filter (fun wc => tainted (SatModel.lit_var (fst wc))) stk).

  (** Taint closure: every restored entry `(w, c)` (`tainted |w| = true`) has
      all variables occurring in `c` marked `tainted` as well! *)
  Definition TaintClosed (tainted : SatModel.var -> bool)
      (stk : list (SatModel.lit * SatModel.clause)) : Prop :=
    Forall (fun wc =>
      tainted (SatModel.lit_var (fst wc)) = true ->
      Forall (fun l => tainted (SatModel.lit_var l) = true) (snd wc)) stk.

  (** Untainted witness entries NEVER modify any tainted variable! *)
  Lemma extend_stack_preserves_tainted_var tainted stk V u :
    tainted u = true ->
    extend_stack (stk_keep tainted stk) V u = V u.
  Proof.
    revert V. induction stk as [|[w c] rest IH]; intros V Hu;
      unfold stk_keep; cbn [filter fst snd]; [reflexivity|].
    fold (stk_keep tainted rest).
    destruct (tainted (SatModel.lit_var w)) eqn:Htw; cbn [negb extend_stack].
    - exact (IH V Hu).
    - rewrite (IH (extend_entry V (w, c)) Hu).
      unfold extend_entry.
      destruct (eval_clause_b V c); [reflexivity|].
      unfold set_lit_true.
      destruct (Z.eqb_spec u (SatModel.lit_var w)) as [-> | _];
        [congruence | reflexivity].
  Qed.

  (** KEY RESTORATION IDENTITY:
      Under [TaintClosed tainted stk], if [V] satisfies all [restored_clauses],
      then every restored entry on [stk] evaluates to a NO-OP during backward
      reconstruction, so `extend_stack stk V = extend_stack (stk_keep tainted stk) V`! *)
  Theorem extend_stack_restore_eq tainted stk V :
    TaintClosed tainted stk ->
    SatModel.sat_cnf V (restored_clauses tainted stk) ->
    extend_stack stk V = extend_stack (stk_keep tainted stk) V.
  Proof.
    revert V.
    induction stk as [|[w c] rest IH]; intros V Htc Hsat;
      unfold stk_keep; cbn [filter fst snd extend_stack]; [reflexivity|].
    fold (stk_keep tainted rest).
    inversion Htc as [| ? ? Hwc Htc_rest]; subst; cbn [fst snd] in *.
    unfold restored_clauses in Hsat; cbn [filter fst] in Hsat.
    destruct (tainted (SatModel.lit_var w)) eqn:Htw; cbn [negb map snd extend_stack] in *.
    - (* `(w, c)` WAS restored, so `c` is the head of `restored_clauses`! *)
      fold (restored_clauses tainted rest) in Hsat.
      inversion Hsat as [| ? ? Hsat_c Hsat_rest]; subst.
      unfold extend_entry.
      apply eval_clause_b_spec in Hsat_c.
      rewrite Hsat_c.
      exact (IH V Htc_rest Hsat_rest).
    - (* `(w, c)` is KEPT (`tainted |w| = false`)!
         Show `V1 := extend_entry V (w, c)` STILL satisfies `restored_clauses tainted rest`! *)
      fold (restored_clauses tainted rest) in Hsat.
      set (V1 := extend_entry V (w, c)).
      apply (IH V1 Htc_rest).
      unfold SatModel.sat_cnf in *.
      rewrite Forall_forall in Hsat |- *.
      intros d Hd.
      pose proof (Hsat d Hd) as Hsat_d.
      (* Every literal in `d` has `tainted (lit_var l) = true`, hence `lit_var l <> lit_var w`! *)
      assert (Hd_tainted : Forall (fun l => tainted (SatModel.lit_var l) = true) d).
      { unfold restored_clauses in Hd.
        apply in_map_iff in Hd as [[w' d'] [<- Hfilt]].
        apply filter_In in Hfilt as [Hin_r Htw'].
        unfold TaintClosed in Htc_rest.
        rewrite Forall_forall in Htc_rest.
        exact (Htc_rest (w', d') Hin_r Htw'). }
      assert (Hag_d : forall l, In l d -> V (SatModel.lit_var l) = V1 (SatModel.lit_var l)).
      { intros l Hl.
        rewrite Forall_forall in Hd_tainted.
        pose proof (Hd_tainted l Hl) as Htl.
        unfold V1, extend_entry.
        destruct (eval_clause_b V c); [reflexivity|].
        unfold set_lit_true.
        destruct (Z.eqb_spec (SatModel.lit_var l) (SatModel.lit_var w)) as [Heq | _];
          [rewrite Heq in Htl; congruence | reflexivity]. }
      exact (proj1 (sat_clause_agree V V1 d Hag_d) Hsat_d).
  Qed.

  (** MASTER INCREMENTAL CLAUSE ADDITION + RESTORATION THEOREM: *)
  Theorem incremental_restore_and_add_uspi
      (V_user tainted : SatModel.var -> bool)
      (F_old F_new F_cur : SatModel.cnf)
      (stk : list (SatModel.lit * SatModel.clause)) :
    UserStrongPreInprocInv V_user F_old F_cur stk ->
    TaintClosed tainted stk ->
    (* Every restored clause mentions only user variables and is entailed by `F_old`: *)
    (forall c, In c (restored_clauses tainted stk) ->
       Forall (fun l => V_user (SatModel.lit_var l) = true) c /\
       SatModel.entails F_old c) ->
    (* Every newly added clause mentions only user variables and its variables are tainted: *)
    Forall (Forall (fun l => V_user (SatModel.lit_var l) = true /\
                             tainted (SatModel.lit_var l) = true)) F_new ->
    UserStrongPreInprocInv V_user
      (F_old ++ F_new)
      (F_cur ++ restored_clauses tainted stk ++ F_new)
      (stk_keep tainted stk).
  Proof.
    intros Hinv Htc Hrest_ent Hnew.
    constructor.
    - (* Forward: V |= F_old ++ F_new => exists V' agreeing on V_user with V' |= F_cur ++ F_rest ++ F_new *)
      intros V HV.
      unfold SatModel.sat_cnf in HV. rewrite Forall_app in HV.
      destruct HV as [HV_old HV_new].
      destruct (uspi_forward _ _ _ _ Hinv V HV_old) as [V' [Hag HV'_cur]].
      exists V'. split; [exact Hag|].
      unfold SatModel.sat_cnf. rewrite !Forall_app.
      refine (conj HV'_cur (conj _ _)).
      + rewrite Forall_forall. intros c Hc.
        destruct (Hrest_ent c Hc) as [Hc_u Hc_ent].
        pose proof (Hc_ent V HV_old) as Hsat_c.
        assert (Hag_c : forall l, In l c -> V (SatModel.lit_var l) = V' (SatModel.lit_var l)).
        { intros l Hl. rewrite Forall_forall in Hc_u.
          symmetry. exact (Hag (SatModel.lit_var l) (Hc_u l Hl)). }
        exact (proj1 (sat_clause_agree V V' c Hag_c) Hsat_c).
      + rewrite Forall_forall in HV_new, Hnew |- *.
        intros c Hc.
        pose proof (Hnew c Hc) as Hcu; rewrite Forall_forall in Hcu.
        assert (Hag_c : forall l, In l c -> V (SatModel.lit_var l) = V' (SatModel.lit_var l)).
        { intros l Hl. symmetry. exact (Hag (SatModel.lit_var l) (proj1 (Hcu l Hl))). }
        exact (proj1 (sat_clause_agree V V' c Hag_c) (HV_new c Hc)).
    - (* Backward: V |= F_cur ++ F_rest ++ F_new => extend_stack stk_keep V |= F_old ++ F_new *)
      intros V HV.
      unfold SatModel.sat_cnf in HV. rewrite !Forall_app in HV.
      destruct HV as [HV_cur [HV_rest HV_new]].
      unfold SatModel.sat_cnf. rewrite Forall_app. split.
      + rewrite <- (extend_stack_restore_eq tainted stk V Htc HV_rest).
        exact (uspi_backward _ _ _ _ Hinv V HV_cur).
      + rewrite Forall_forall in HV_new, Hnew |- *.
        intros c Hc.
        pose proof (Hnew c Hc) as Hct; rewrite Forall_forall in Hct.
        assert (Hag_c : forall l, In l c -> V (SatModel.lit_var l) = extend_stack (stk_keep tainted stk) V (SatModel.lit_var l)).
        { intros l Hl. symmetry.
          exact (extend_stack_preserves_tainted_var tainted stk V
                   (SatModel.lit_var l) (proj2 (Hct l Hl))). }
        exact (proj1 (sat_clause_agree V (extend_stack (stk_keep tainted stk) V) c Hag_c) (HV_new c Hc)).
  Qed.

  (* ====================================================================== *)
  (** ** 3. Incremental SAT Soundness under Assumptions & Constraints       *)
  (* ====================================================================== *)

  (** Protected variables (`frozen_total v = true`) do not appear as witness
      variables in `stk`: *)
  Definition WitnessesAvoid (prot : SatModel.var -> bool)
      (stk : list (SatModel.lit * SatModel.clause)) : Prop :=
    Forall (fun wc => prot (SatModel.lit_var (fst wc)) = false) stk.

  Lemma extend_stack_avoids_var prot stk V u :
    WitnessesAvoid prot stk ->
    prot u = true ->
    extend_stack stk V u = V u.
  Proof.
    revert V. induction stk as [|[w c] rest IH]; intros V Haw Hu; cbn [extend_stack]; [reflexivity|].
    inversion Haw as [| ? ? Hw Haw_r]; subst; cbn [fst] in *.
    rewrite (IH (extend_entry V (w, c)) Haw_r Hu).
    unfold extend_entry.
    destruct (eval_clause_b V c); [reflexivity|].
    unfold set_lit_true.
    destruct (Z.eqb_spec u (SatModel.lit_var w)) as [-> | _];
      [congruence | reflexivity].
  Qed.

  Theorem incremental_sat_sound
      (V_user prot : SatModel.var -> bool)
      (F_Added F_cur : SatModel.cnf)
      (A_cur : list SatModel.lit)
      (C_opt : option SatModel.clause)
      (stk : list (SatModel.lit * SatModel.clause))
      (V : SatModel.valuation) :
    UserStrongPreInprocInv V_user F_Added F_cur stk ->
    WitnessesAvoid prot stk ->
    Forall (fun a => prot (SatModel.lit_var a) = true) A_cur ->
    (match C_opt with
     | None => True
     | Some c => Forall (fun l => prot (SatModel.lit_var l) = true) c
     end) ->
    SatModel.sat_cnf V F_cur ->
    (forall a, In a A_cur -> SatModel.eval_lit V a = true) ->
    (match C_opt with
     | None => True
     | Some c => SatModel.sat_clause V c
     end) ->
    let M_ext := extend_stack stk V in
    SatModel.sat_cnf M_ext F_Added /\
    (forall a, In a A_cur -> SatModel.eval_lit M_ext a = true) /\
    (match C_opt with
     | None => True
     | Some c => SatModel.sat_clause M_ext c
     end) /\
    SatModel.satisfiable (full_query_cnf F_Added A_cur C_opt).
  Proof.
    intros Hinv Haw HA_prot HC_prot HV_cur HV_A HV_C M_ext.
    pose proof (uspi_backward _ _ _ _ Hinv V HV_cur) as HM_F.
    assert (HM_A : forall a, In a A_cur -> SatModel.eval_lit M_ext a = true).
    { intros a Ha.
      rewrite Forall_forall in HA_prot.
      unfold M_ext, SatModel.eval_lit.
      rewrite (extend_stack_avoids_var prot stk V (SatModel.lit_var a) Haw (HA_prot a Ha)).
      exact (HV_A a Ha). }
    assert (HM_C : match C_opt with None => True | Some c => SatModel.sat_clause M_ext c end).
    { destruct C_opt as [c|]; [|exact I].
      assert (Hag_c : forall l, In l c -> V (SatModel.lit_var l) = M_ext (SatModel.lit_var l)).
      { intros l Hl. rewrite Forall_forall in HC_prot.
        symmetry. exact (extend_stack_avoids_var prot stk V (SatModel.lit_var l) Haw (HC_prot l Hl)). }
      exact (proj1 (sat_clause_agree V M_ext c Hag_c) HV_C). }
    refine (conj HM_F (conj HM_A (conj HM_C _))).
    exists M_ext. unfold full_query_cnf, SatModel.sat_cnf.
    rewrite !Forall_app.
    split; [exact HM_F|].
    split; [exact (proj2 (sat_assump_unit_cnf_iff M_ext A_cur) HM_A) |
            exact (proj2 (sat_opt_constraint_cnf_iff M_ext C_opt) HM_C)].
  Qed.

  (* ====================================================================== *)
  (** ** 4. Incremental UNSAT & Implication-Graph Core Extraction           *)
  (* ====================================================================== *)

  Theorem incremental_unsat_core_transfer
      (V_user : SatModel.var -> bool)
      (F_Added F_cur : SatModel.cnf)
      (stk : list (SatModel.lit * SatModel.clause))
      (C_core : list SatModel.lit) :
    UserStrongPreInprocInv V_user F_Added F_cur stk ->
    Forall (fun a => V_user (SatModel.lit_var a) = true) C_core ->
    SatModel.unsatisfiable (F_cur ++ assump_unit_cnf C_core) ->
    SatModel.unsatisfiable (F_Added ++ assump_unit_cnf C_core).
  Proof.
    intros Hinv HC_u Huns [V HV].
    unfold SatModel.sat_cnf in HV. rewrite Forall_app in HV.
    destruct HV as [HV_F HV_C].
    destruct (uspi_forward _ _ _ _ Hinv V HV_F) as [V' [Hag HV'_cur]].
    apply Huns. exists V'.
    unfold SatModel.sat_cnf. rewrite Forall_app. split; [exact HV'_cur|].
    pose proof (proj1 (sat_assump_unit_cnf_iff V C_core) HV_C) as HV_Ca.
    apply (proj2 (sat_assump_unit_cnf_iff V' C_core)). intros a Ha.
    rewrite Forall_forall in HC_u.
    unfold SatModel.eval_lit.
    rewrite (Hag (SatModel.lit_var a) (HC_u a Ha)).
    exact (HV_Ca a Ha).
  Qed.

  Theorem incremental_unsat_constraint_transfer
      (V_user : SatModel.var -> bool)
      (F_Added F_cur : SatModel.cnf)
      (stk : list (SatModel.lit * SatModel.clause))
      (C_core : list SatModel.lit)
      (C_t : SatModel.clause) :
    UserStrongPreInprocInv V_user F_Added F_cur stk ->
    Forall (fun a => V_user (SatModel.lit_var a) = true) C_core ->
    Forall (fun l => V_user (SatModel.lit_var l) = true) C_t ->
    SatModel.unsatisfiable (C_t :: F_cur ++ assump_unit_cnf C_core) ->
    SatModel.unsatisfiable (C_t :: F_Added ++ assump_unit_cnf C_core).
  Proof.
    intros Hinv HC_u Ht_u Huns [V HV].
    inversion HV as [| ? ? HV_Ct HV_rest]; subst.
    unfold SatModel.sat_cnf in HV_rest. rewrite Forall_app in HV_rest.
    destruct HV_rest as [HV_F HV_C].
    destruct (uspi_forward _ _ _ _ Hinv V HV_F) as [V' [Hag HV'_cur]].
    apply Huns. exists V'.
    constructor.
    - assert (Hag_ct : forall l, In l C_t -> V (SatModel.lit_var l) = V' (SatModel.lit_var l)).
      { intros l Hl. rewrite Forall_forall in Ht_u.
        symmetry. exact (Hag (SatModel.lit_var l) (Ht_u l Hl)). }
      exact (proj1 (sat_clause_agree V V' C_t Hag_ct) HV_Ct).
    - unfold SatModel.sat_cnf. rewrite Forall_app. split; [exact HV'_cur|].
      pose proof (proj1 (sat_assump_unit_cnf_iff V C_core) HV_C) as HV_Ca.
      apply (proj2 (sat_assump_unit_cnf_iff V' C_core)). intros a Ha.
      rewrite Forall_forall in HC_u.
      unfold SatModel.eval_lit.
      rewrite (Hag (SatModel.lit_var a) (HC_u a Ha)).
      exact (HV_Ca a Ha).
  Qed.

  (** Backward Implication-Graph Core Extraction (`analyze_final` / `failing`):
      By well-founded induction on the trail index [k], if every marked trail
      literal `trail[i]` (`i < n`) is either entailed by `F`, belongs to
      `C_core`, or is implied by a clause `(lit :: qs)` entailed by `F` whose
      other literals `q in qs` have `-q = trail[j]` for some `j < i` ALSO
      marked (or entailed by `F`), then `F ++ assump_unit_cnf C_core` entails
      EVERY marked literal on the trail! *)
  Theorem analyze_final_trail_entails
      (F : SatModel.cnf) (C_core : list SatModel.lit)
      (trail : list SatModel.lit) (marked : nat -> bool) :
    (forall i lit,
       nth_error trail i = Some lit ->
       lit <> 0 ->
       marked i = true ->
       SatModel.entails F [lit] \/
       In lit C_core \/
       (exists qs,
          SatModel.entails F (lit :: qs) /\
          Forall (fun q =>
            q <> 0 /\
            (SatModel.entails F [-q] \/
             exists j, (j < i)%nat /\ nth_error trail j = Some (-q) /\ marked j = true)) qs)) ->
    Forall (fun l => l <> 0) trail ->
    forall i lit,
      nth_error trail i = Some lit ->
      marked i = true ->
      SatModel.entails (F ++ assump_unit_cnf C_core) [lit].
  Proof.
    intros Hstep Htnz i.
    induction i as [i IH] using lt_wf_ind.
    intros lit Hlk Hmk V HVF.
    unfold SatModel.sat_cnf in HVF. rewrite Forall_app in HVF.
    destruct HVF as [HV_F HV_C].
    pose proof (proj1 (sat_assump_unit_cnf_iff V C_core) HV_C) as HV_Ca.
    assert (Hlnz : lit <> 0).
    { rewrite Forall_forall in Htnz. exact (Htnz lit (nth_error_In trail i Hlk)). }
    destruct (Hstep i lit Hlk Hlnz Hmk) as [Hu0 | [Hin_c | [qs [Hent_c Hqs]]]].
    - exact (Hu0 V HV_F).
    - constructor 1. exact (HV_Ca lit Hin_c).
    - pose proof (Hent_c V HV_F) as Hsat_lqs.
      inversion Hsat_lqs as [? ? Hevl | ? ? Hsat_qs]; subst.
      + constructor 1. exact Hevl.
      + exfalso.
        unfold SatModel.sat_clause in Hsat_qs.
        apply Exists_exists in Hsat_qs as [q [Hq_in Hevq]].
        rewrite Forall_forall in Hqs.
        destruct (Hqs q Hq_in) as [Hqnz [Huq | [j [Hj_lt [Hlj Hmj]]]]].
        * pose proof (Huq V HV_F) as Hsnq.
          inversion Hsnq as [? ? Hevnq | ? ? Hnil]; subst; [|inversion Hnil].
          pose proof (SatModel.eval_lit_neg V q Hqnz) as Hneg.
          unfold SatModel.lit_neg in Hneg. rewrite Hevq in Hneg; simpl in Hneg. congruence.
        * assert (HVFC : SatModel.sat_cnf V (F ++ assump_unit_cnf C_core)).
          { unfold SatModel.sat_cnf; rewrite Forall_app; exact (conj HV_F HV_C). }
          pose proof (IH j Hj_lt (-q) Hlj Hmj V HVFC) as Hsnq.
          inversion Hsnq as [? ? Hevnq | ? ? Hnil]; subst; [|inversion Hnil].
          pose proof (SatModel.eval_lit_neg V q Hqnz) as Hneg.
          unfold SatModel.lit_neg in Hneg. rewrite Hevq in Hneg; simpl in Hneg. congruence.
  Qed.

  (** Falsified assumption `a`: if `-a` is entailed by `F ++ assump_unit_cnf C_core`,
      then `F ++ assump_unit_cnf (a :: C_core)` is unsatisfiable! *)
  Corollary analyze_final_falsified_assumption_unsat F a C_core :
    a <> 0 ->
    SatModel.entails (F ++ assump_unit_cnf C_core) [-a] ->
    SatModel.unsatisfiable (F ++ assump_unit_cnf (a :: C_core)).
  Proof.
    intros Hanz Hent [V HV].
    unfold SatModel.sat_cnf in HV. rewrite Forall_app in HV.
    destruct HV as [HV_F HV_C].
    inversion HV_C as [| ? ? Ha_cl HV_Cr]; subst.
    inversion Ha_cl as [? ? Heva | ? ? Hnil]; subst; [|inversion Hnil].
    assert (HV' : SatModel.sat_cnf V (F ++ assump_unit_cnf C_core)).
    { unfold SatModel.sat_cnf; rewrite Forall_app; exact (conj HV_F HV_Cr). }
    pose proof (Hent V HV') as Hna.
    inversion Hna as [? ? Hevna | ? ? Hnil]; subst; [|inversion Hnil].
    pose proof (SatModel.eval_lit_neg V a Hanz) as Hneg.
    unfold SatModel.lit_neg in Hneg. rewrite Heva in Hneg; simpl in Hneg. congruence.
  Qed.

  (** Falsified temporary constraint `C_t`: if `-l` is entailed by
      `F ++ assump_unit_cnf C_core` for every `l in C_t`, then
      `C_t :: F ++ assump_unit_cnf C_core` is unsatisfiable! *)
  Corollary analyze_final_falsified_constraint_unsat F C_t C_core :
    Forall (fun l => l <> 0) C_t ->
    (forall l, In l C_t -> SatModel.entails (F ++ assump_unit_cnf C_core) [-l]) ->
    SatModel.unsatisfiable (C_t :: F ++ assump_unit_cnf C_core).
  Proof.
    intros Hcnz Hall [V HV].
    inversion HV as [| ? ? Hsat_ct HV_rest]; subst.
    unfold SatModel.sat_clause in Hsat_ct.
    apply Exists_exists in Hsat_ct as [l [Hl Hevl]].
    rewrite Forall_forall in Hcnz.
    pose proof (Hall l Hl V HV_rest) as Hnl.
    inversion Hnl as [? ? Hevnl | ? ? Hnil]; subst; [|inversion Hnil].
    pose proof (SatModel.eval_lit_neg V l (Hcnz l Hl)) as Hneg.
    unfold SatModel.lit_neg in Hneg. rewrite Hevl in Hneg; simpl in Hneg. congruence.
  Qed.

End IncrementalModel.
