(*
 * Layer 0: Complete Mathematical Theory of SAT Preprocessing, Interleaved
 *          Inprocessing, and Backward Witness Stack Reconstruction (`extend`)
 *
 * Proves with ZERO Admitted:
 *   1. Backward Witness Stack Reconstruction (`extend_entry`, `extend_stack`)
 *      matching CaDiCaL's `extend` / `CdclKernel::extend_model()`.
 *   2. Master Equisatisfiability + Model-Reconstruction Invariant
 *      [PreInprocInv F_orig F_cur stk]:
 *      - [pre_inproc_unsat_final]: UNSAT of [F_cur] => UNSAT of [F_orig].
 *      - [pre_inproc_sat_extend_final]: any model [V] of [F_cur] extends via
 *        [extend_stack stk V] to a genuine satisfying model of EVERY clause in
 *        [F_orig] ([SatModel.sat_cnf (extend_stack stk V) F_orig]).
 *   3. Soundness of ALL Equivalence-Preserving Passes ([equiv_cnf]):
 *      - Tautology deletion ([filter_non_tautology_equiv])
 *      - Literal deduplication ([map_nodup_clause_equiv])
 *      - Root-level unit simplification ([unit_simplify_equiv])
 *      - Forward/backward subsumption ([subsume_delete_equiv])
 *      - Self-subsuming resolution / clause strengthening ([self_subsume_equiv])
 *      - Failed-literal backbone probing ([probe_failed_lit_equiv])
 *      - Clause vivification ([vivify_strengthen_equiv])
 *   4. Soundness of ALL Equisatisfiable Passes WITH Witness Reconstruction:
 *      - Blocked Clause Elimination ([bce_step_preserves_inv])
 *      - Pure Literal Elimination ([pure_lit_elim_preserves_inv])
 *      - Equivalent Literal Substitution / SCC Decomposition
 *        ([decompose_subst_preserves_inv])
 *      - Bounded Variable Elimination / Davis-Putnam Resolution
 *        ([bve_elim_preserves_inv])
 *)
From Stdlib Require Import ZArith List Bool Lia.
From CaDiCaLVerif.spec Require Import SatModel CdclModel.
Import ListNotations.

Open Scope Z_scope.

Module InprocessingModel.

  (* ====================================================================== *)
  (** ** 1. Boolean Clause Evaluation & Witness Reconstruction (`extend`)   *)
  (* ====================================================================== *)

  Definition eval_clause_b (V : SatModel.valuation) (c : SatModel.clause) : bool :=
    existsb (SatModel.eval_lit V) c.

  Lemma eval_clause_b_spec V c :
    eval_clause_b V c = true <-> SatModel.sat_clause V c.
  Proof.
    unfold eval_clause_b, SatModel.sat_clause.
    rewrite Exists_exists, existsb_exists. reflexivity.
  Qed.

  Lemma eval_clause_b_false_iff V c :
    eval_clause_b V c = false <->
    (forall l, In l c -> SatModel.eval_lit V l = false).
  Proof.
    unfold eval_clause_b. split.
    - intros Hf l Hin.
      destruct (SatModel.eval_lit V l) eqn:Hev; [|reflexivity].
      assert (Htrue : existsb (SatModel.eval_lit V) c = true).
      { apply existsb_exists. exists l. exact (conj Hin Hev). }
      congruence.
    - intros Hall.
      destruct (existsb (SatModel.eval_lit V) c) eqn:Hex; [|reflexivity].
      apply existsb_exists in Hex as [l [Hin Hev]].
      rewrite (Hall l Hin) in Hev. discriminate.
  Qed.

  (** Set variable [lit_var w] so that non-zero literal [w] evaluates to [true],
      leaving all other variables unchanged. *)
  Definition set_lit_true (V : SatModel.valuation) (w : SatModel.lit)
      : SatModel.valuation :=
    fun v => if Z.eqb v (SatModel.lit_var w) then (0 <? w) else V v.

  Lemma eval_lit_set_lit_true_same V w :
    w <> 0 ->
    SatModel.eval_lit (set_lit_true V w) w = true.
  Proof.
    intros Hnz.
    unfold SatModel.eval_lit, set_lit_true, SatModel.lit_var.
    rewrite Z.eqb_refl.
    destruct (Z.ltb_spec 0 w); reflexivity.
  Qed.

  Lemma eval_lit_set_lit_true_neg V w :
    w <> 0 ->
    SatModel.eval_lit (set_lit_true V w) (-w) = false.
  Proof.
    intros Hnz.
    pose proof (SatModel.eval_lit_neg (set_lit_true V w) w Hnz) as Hn.
    unfold SatModel.lit_neg in Hn.
    rewrite Hn, eval_lit_set_lit_true_same; [reflexivity | exact Hnz].
  Qed.

  Lemma eval_lit_set_lit_true_other V w l :
    SatModel.lit_var l <> SatModel.lit_var w ->
    SatModel.eval_lit (set_lit_true V w) l = SatModel.eval_lit V l.
  Proof.
    intros Hne.
    unfold SatModel.eval_lit, set_lit_true.
    destruct (Z.eqb_spec (SatModel.lit_var l) (SatModel.lit_var w)); [congruence | reflexivity].
  Qed.

  (** Single witness-stack reconstruction step: if clause [c] is not satisfied
      by [V], flip/assign witness literal [w] to [true]. *)
  Definition extend_entry (V : SatModel.valuation)
      (wc : SatModel.lit * SatModel.clause) : SatModel.valuation :=
    let '(w, c) := wc in
    if eval_clause_b V c then V else set_lit_true V w.

  (** Full witness stack reconstruction (processing newest pushed entry first,
      matching CaDiCaL's backward scan of `ext_wits`). *)
  Fixpoint extend_stack (stk : list (SatModel.lit * SatModel.clause))
      (V : SatModel.valuation) : SatModel.valuation :=
    match stk with
    | [] => V
    | wc :: rest => extend_stack rest (extend_entry V wc)
    end.

  Lemma extend_stack_app stk1 stk2 V :
    extend_stack (stk1 ++ stk2) V = extend_stack stk2 (extend_stack stk1 V).
  Proof.
    revert V. induction stk1 as [|wc rest IH]; intros V; simpl; [reflexivity | apply IH].
  Qed.

  (* ====================================================================== *)
  (** ** 2. Master Preprocessing / Inprocessing Invariant [PreInprocInv]    *)
  (* ====================================================================== *)

  Record PreInprocInv (F_orig F_cur : SatModel.cnf)
      (stk : list (SatModel.lit * SatModel.clause)) : Prop := {
    pi_unsat_sound :
      SatModel.satisfiable F_orig -> SatModel.satisfiable F_cur;
    pi_extend_sound :
      forall V, SatModel.sat_cnf V F_cur ->
                SatModel.sat_cnf (extend_stack stk V) F_orig;
  }.

  Theorem pre_inproc_init F_orig :
    PreInprocInv F_orig F_orig [].
  Proof.
    constructor; simpl; auto.
  Qed.

  Theorem pre_inproc_unsat_final F_orig F_cur stk :
    PreInprocInv F_orig F_cur stk ->
    SatModel.unsatisfiable F_cur ->
    SatModel.unsatisfiable F_orig.
  Proof.
    intros Hinv Huns Hsat.
    apply Huns, (pi_unsat_sound F_orig F_cur stk Hinv Hsat).
  Qed.

  Theorem pre_inproc_sat_extend_final F_orig F_cur stk V :
    PreInprocInv F_orig F_cur stk ->
    SatModel.sat_cnf V F_cur ->
    SatModel.sat_cnf (extend_stack stk V) F_orig /\
    SatModel.satisfiable F_orig.
  Proof.
    intros Hinv HV.
    pose proof (pi_extend_sound F_orig F_cur stk Hinv V HV) as Horig.
    split; [exact Horig | exists (extend_stack stk V); exact Horig].
  Qed.

  (* ====================================================================== *)
  (** ** 3. Equivalence-Preserving Passes ([equiv_cnf])                     *)
  (* ====================================================================== *)

  Definition equiv_cnf (F1 F2 : SatModel.cnf) : Prop :=
    forall V, SatModel.sat_cnf V F1 <-> SatModel.sat_cnf V F2.

  Lemma equiv_cnf_refl F : equiv_cnf F F.
  Proof. intros V. tauto. Qed.

  Lemma equiv_cnf_trans F1 F2 F3 :
    equiv_cnf F1 F2 -> equiv_cnf F2 F3 -> equiv_cnf F1 F3.
  Proof. intros H12 H23 V. rewrite (H12 V). exact (H23 V). Qed.

  Theorem equiv_cnf_preserves_inv F_orig F_cur F_next stk :
    PreInprocInv F_orig F_cur stk ->
    equiv_cnf F_cur F_next ->
    PreInprocInv F_orig F_next stk.
  Proof.
    intros Hinv Heq. constructor.
    - intros Hsat. destruct (pi_unsat_sound _ _ _ Hinv Hsat) as [V HV].
      exists V. apply (proj1 (Heq V) HV).
    - intros V HV. apply (pi_extend_sound _ _ _ Hinv V).
      apply (proj2 (Heq V) HV).
  Qed.

  (** 3a. Tautology Elimination (`deduplicate` / `simplify_root_clauses`). *)
  Definition is_tautology_b (c : SatModel.clause) : bool :=
    existsb (fun l => negb (Z.eqb l 0) && existsb (Z.eqb (-l)) c) c.

  Lemma tautology_always_sat V c :
    is_tautology_b c = true ->
    SatModel.sat_clause V c.
  Proof.
    unfold is_tautology_b. intros Ht.
    apply existsb_exists in Ht as [l [Hin Hconj]].
    apply andb_true_iff in Hconj as [Hnz_b Hex].
    apply negb_true_iff, Z.eqb_neq in Hnz_b.
    apply existsb_exists in Hex as [nl [Hin_nl Heq_b]].
    apply Z.eqb_eq in Heq_b. subst nl.
    unfold SatModel.sat_clause. apply Exists_exists.
    destruct (SatModel.eval_lit V l) eqn:Hev.
    - exists l. exact (conj Hin Hev).
    - exists (-l). split; [exact Hin_nl|].
      pose proof (SatModel.eval_lit_neg V l Hnz_b) as Hneg.
      unfold SatModel.lit_neg in Hneg. rewrite Hneg, Hev. reflexivity.
  Qed.

  Theorem filter_non_tautology_equiv F :
    equiv_cnf F (filter (fun c => negb (is_tautology_b c)) F).
  Proof.
    intros V. unfold SatModel.sat_cnf. rewrite !Forall_forall. split.
    - intros HF c Hc. apply filter_In in Hc as [Hc _]. exact (HF c Hc).
    - intros HF c Hc.
      destruct (is_tautology_b c) eqn:Ht.
      + exact (tautology_always_sat V c Ht).
      + apply HF, filter_In. split; [exact Hc | rewrite Ht; reflexivity].
  Qed.

  (** 3b. Clause Literal Deduplication. *)
  Definition nodup_clause (c : SatModel.clause) : SatModel.clause :=
    nodup Z.eq_dec c.

  Theorem map_nodup_clause_equiv F :
    equiv_cnf F (map nodup_clause F).
  Proof.
    intros V. unfold SatModel.sat_cnf. rewrite Forall_map, !Forall_forall.
    split; intros HF c Hc; specialize (HF c Hc);
      unfold SatModel.sat_clause, nodup_clause in *;
      rewrite Exists_exists in HF |- *;
      destruct HF as [l [Hin Hev]]; exists l; split; try exact Hev;
      [apply nodup_In | eapply nodup_In]; exact Hin.
  Qed.

  (** 3c. Root-Level Unit Clause Simplification:
      Deleting clauses containing forced unit [u] and removing [-u] from
      remaining clauses preserves exact logical equivalence. *)
  Definition simplify_with_unit (u : SatModel.lit) (F : SatModel.cnf) : SatModel.cnf :=
    [u] :: map (remove Z.eq_dec (-u)) (filter (fun c => negb (existsb (Z.eqb u) c)) F).

  Theorem unit_simplify_equiv u F :
    u <> 0 ->
    SatModel.entails F [u] ->
    equiv_cnf F (simplify_with_unit u F).
  Proof.
    intros Hnz Hent V. unfold simplify_with_unit. split.
    - intros HF. pose proof (Hent V HF) as Hu_cl.
      inversion Hu_cl as [? ? Hu_true | ? ? Hnil]; subst; [|inversion Hnil].
      pose proof (SatModel.eval_lit_neg V u Hnz) as Hnu_false.
      unfold SatModel.lit_neg in Hnu_false. rewrite Hu_true in Hnu_false.
      simpl in Hnu_false.
      unfold SatModel.sat_cnf in *. constructor.
      + constructor 1. exact Hu_true.
      + rewrite Forall_map, Forall_forall. intros c Hc.
        apply filter_In in Hc as [Hc _].
        rewrite Forall_forall in HF.
        exact (CdclModel.sat_clause_remove_false V (-u) c Hnu_false (HF c Hc)).
    - intros Hsimp.
      inversion Hsimp as [| ? ? Hu_cl Hrest]; subst.
      inversion Hu_cl as [? ? Hu_true | ? ? Hnil]; subst; [|inversion Hnil].
      rewrite Forall_map, Forall_forall in Hrest.
      unfold SatModel.sat_cnf. rewrite Forall_forall. intros c Hc.
      destruct (existsb (Z.eqb u) c) eqn:Hhas_u.
      + apply existsb_exists in Hhas_u as [x [Hx Heq]].
        apply Z.eqb_eq in Heq. subst x.
        unfold SatModel.sat_clause. apply Exists_exists.
        exists u. exact (conj Hx Hu_true).
      + assert (Hfilt : In c (filter (fun d => negb (existsb (Z.eqb u) d)) F)).
        { apply filter_In. rewrite Hhas_u. exact (conj Hc eq_refl). }
        pose proof (Hrest c Hfilt) as Hsat_rem.
        unfold SatModel.sat_clause in *.
        apply Exists_exists in Hsat_rem as [x [Hx Hev]].
        apply in_remove in Hx as [Hx _].
        apply Exists_exists. exists x. exact (conj Hx Hev).
  Qed.

  (** 3d. Forward / Backward Subsumption (`subsume_round`):
      If [c] is in [F_rest] and [incl c d], deleting [d] preserves [equiv_cnf]. *)
  Theorem subsume_delete_equiv c d F_rest :
    In c F_rest ->
    incl c d ->
    equiv_cnf (d :: F_rest) F_rest.
  Proof.
    intros Hc Hincl V. split.
    - intros H; inversion H; assumption.
    - intros HF. constructor; [|exact HF].
      unfold SatModel.sat_cnf in HF. rewrite Forall_forall in HF.
      pose proof (HF c Hc) as Hsat_c.
      unfold SatModel.sat_clause in *.
      apply Exists_exists in Hsat_c as [x [Hx Hev]].
      apply Exists_exists. exists x. split; [apply Hincl; exact Hx | exact Hev].
  Qed.

  (** 3e. Self-Subsuming Resolution / Clause Strengthening (`subsume_round`):
      If [(l :: r)] is in [F_rest], [-l] is in [d], and [incl r (remove (-l) d)],
      strengthening [d] to [remove (-l) d] preserves [equiv_cnf]. *)
  Theorem self_subsume_equiv l r d F_rest :
    l <> 0 ->
    In (l :: r) F_rest ->
    In (-l) d ->
    incl r (remove Z.eq_dec (-l) d) ->
    equiv_cnf (d :: F_rest) (remove Z.eq_dec (-l) d :: F_rest).
  Proof.
    intros Hnz Hlr Hnl Hincl V. split.
    - intros H. inversion H as [| ? ? Hd HF]; subst.
      constructor; [|exact HF].
      unfold SatModel.sat_cnf in HF. rewrite Forall_forall in HF.
      pose proof (HF (l :: r) Hlr) as Hsat_lr.
      destruct (SatModel.eval_lit V l) eqn:Hev_l.
      + pose proof (SatModel.eval_lit_neg V l Hnz) as Hneg.
        unfold SatModel.lit_neg in Hneg. rewrite Hev_l in Hneg. simpl in Hneg.
        exact (CdclModel.sat_clause_remove_false V (-l) d Hneg Hd).
      + unfold SatModel.sat_clause in Hsat_lr.
        inversion Hsat_lr as [? ? Hbad | ? ? Hsat_r]; subst; [congruence|].
        unfold SatModel.sat_clause in *.
        apply Exists_exists in Hsat_r as [x [Hx Hev]].
        apply Exists_exists. exists x. split; [apply Hincl; exact Hx | exact Hev].
    - intros H. inversion H as [| ? ? Hd' HF]; subst.
      constructor; [|exact HF].
      unfold SatModel.sat_clause in *.
      apply Exists_exists in Hd' as [x [Hx Hev]].
      apply in_remove in Hx as [Hx _].
      apply Exists_exists. exists x. exact (conj Hx Hev).
  Qed.

  (** 3f. Failed-Literal Backbone Probing (`probe_round`):
      If assuming [l] makes [F] unsatisfiable, adding forced unit [-l]
      preserves [equiv_cnf]. *)
  Theorem probe_failed_lit_equiv l F :
    l <> 0 ->
    SatModel.unsatisfiable ([l] :: F) ->
    equiv_cnf F ([-l] :: F).
  Proof.
    intros Hnz Huns V. split.
    - intros HF. constructor; [|exact HF].
      destruct (SatModel.eval_lit V l) eqn:Hev.
      + exfalso. apply Huns. exists V. constructor; [constructor 1; exact Hev | exact HF].
      + constructor 1.
        pose proof (SatModel.eval_lit_neg V l Hnz) as Hneg.
        unfold SatModel.lit_neg in Hneg. rewrite Hneg, Hev. reflexivity.
    - intros H; inversion H; assumption.
  Qed.

  (** 3g. Clause Vivification (`vivify_round`):
      If [c'] is a subset of [c] ([incl c' c]) entailed by [c :: F_rest],
      replacing [c] with shortened clause [c'] preserves [equiv_cnf]. *)
  Theorem vivify_strengthen_equiv c c' F_rest :
    incl c' c ->
    SatModel.entails (c :: F_rest) c' ->
    equiv_cnf (c :: F_rest) (c' :: F_rest).
  Proof.
    intros Hincl Hent V. split.
    - intros HF. inversion HF as [| ? ? _ Hrest]; subst.
      constructor; [exact (Hent V HF) | exact Hrest].
    - intros HF'. inversion HF' as [| ? ? Hc' Hrest]; subst.
      constructor; [|exact Hrest].
      unfold SatModel.sat_clause in *.
      apply Exists_exists in Hc' as [x [Hx Hev]].
      apply Exists_exists. exists x. split; [apply Hincl; exact Hx | exact Hev].
  Qed.

  (* ====================================================================== *)
  (** ** 4. Equisatisfiable Passes WITH Witness Stack Reconstruction        *)
  (* ====================================================================== *)

  Lemma lit_var_eq_cases a b :
    a <> 0 -> b <> 0 ->
    SatModel.lit_var a = SatModel.lit_var b ->
    a = b \/ a = -b.
  Proof.
    unfold SatModel.lit_var. lia.
  Qed.

  (** 4a. Blocked Clause Elimination (`bce_round` / `block` / `condition`):
      Clause [c] is blocked on literal [w] wrt [F_rem] if every clause [d] in
      [F_rem] containing [-w] resolves tautologically with [c] on another
      variable. Deleting [c] and pushing [(w, c)] preserves [PreInprocInv]! *)
  Definition clause_blocked_on (w : SatModel.lit) (c : SatModel.clause)
      (F_rem : SatModel.cnf) : Prop :=
    w <> 0 /\
    In w c /\
    (forall d, In d F_rem -> In (-w) d ->
       exists x, In x c /\ x <> 0 /\
                 SatModel.lit_var x <> SatModel.lit_var w /\
                 In (-x) d).

  Theorem bce_step_preserves_inv F_orig w c F_rem stk :
    PreInprocInv F_orig (c :: F_rem) stk ->
    Forall (Forall (fun y => y <> 0)) F_rem ->
    clause_blocked_on w c F_rem ->
    PreInprocInv F_orig F_rem ((w, c) :: stk).
  Proof.
    intros Hinv Hnz_rem [Hw_nz [Hw_in Hblk]].
    constructor.
    - intros Hsat. destruct (pi_unsat_sound _ _ _ Hinv Hsat) as [V HV].
      inversion HV; subst. exists V. assumption.
    - intros V HV_rem. simpl.
      apply (pi_extend_sound _ _ _ Hinv).
      unfold extend_entry.
      destruct (eval_clause_b V c) eqn:Hevc.
      + apply eval_clause_b_spec in Hevc.
        constructor; assumption.
      + pose proof (proj1 (eval_clause_b_false_iff V c) Hevc) as Hevc_f.
        constructor.
        * unfold SatModel.sat_clause. apply Exists_exists.
          exists w. split; [exact Hw_in | exact (eval_lit_set_lit_true_same V w Hw_nz)].
        * unfold SatModel.sat_cnf in *.
          rewrite Forall_forall in HV_rem, Hnz_rem |- *.
          intros d Hd.
          pose proof (HV_rem d Hd) as Hsat_d.
          pose proof (Hnz_rem d Hd) as Hnz_d.
          rewrite Forall_forall in Hnz_d.
          unfold SatModel.sat_clause in *.
          apply Exists_exists in Hsat_d as [y [Hy_in Hy_ev]].
          destruct (Z.eq_dec (SatModel.lit_var y) (SatModel.lit_var w)) as [Hsame | Hdiff].
          -- destruct (lit_var_eq_cases y w (Hnz_d y Hy_in) Hw_nz Hsame) as [-> | ->].
             ++ apply Exists_exists. exists w.
                split; [exact Hy_in | exact (eval_lit_set_lit_true_same V w Hw_nz)].
             ++ destruct (Hblk d Hd Hy_in) as [x [Hx_in [Hx_nz [Hx_var Hnx_in]]]].
                apply Exists_exists. exists (-x). split; [exact Hnx_in|].
                assert (Hnx_var : SatModel.lit_var (-x) <> SatModel.lit_var w).
                { replace (SatModel.lit_var (-x)) with (SatModel.lit_var x)
                    by (unfold SatModel.lit_var; lia).
                  exact Hx_var. }
                rewrite (eval_lit_set_lit_true_other V w (-x) Hnx_var).
                pose proof (SatModel.eval_lit_neg V x Hx_nz) as Hneg.
                unfold SatModel.lit_neg in Hneg.
                rewrite Hneg, (Hevc_f x Hx_in). reflexivity.
          -- apply Exists_exists. exists y. split; [exact Hy_in|].
             rewrite (eval_lit_set_lit_true_other V w y Hdiff). exact Hy_ev.
  Qed.

  (** Pure Literal Elimination is an immediate special case of BCE! *)
  Corollary pure_lit_elim_preserves_inv F_orig w c F_rem stk :
    PreInprocInv F_orig (c :: F_rem) stk ->
    Forall (Forall (fun y => y <> 0)) F_rem ->
    w <> 0 ->
    In w c ->
    (forall d, In d F_rem -> ~ In (-w) d) ->
    PreInprocInv F_orig F_rem ((w, c) :: stk).
  Proof.
    intros Hinv Hnz Hw Hwin Hpure.
    apply (bce_step_preserves_inv F_orig w c F_rem stk Hinv Hnz).
    refine (conj Hw (conj Hwin _)).
    intros d Hd Hnw. exfalso. exact (Hpure d Hd Hnw).
  Qed.

  (** 4b. Equivalent Literal Substitution / Binary SCC Decomposition (`decompose_round`):
      When [F_cur] entails [v <-> target] (clauses `[v; -target]` and `[-v; target]`,
      with `v > 0` and `lit_var target <> v`), substituting `v -> target` across
      [F_cur] and pushing `(v, [v; -target])` + `(-v, [-v; target])` onto the
      witness stack preserves [PreInprocInv]! *)
  Definition subst_lit (v : SatModel.var) (target : SatModel.lit)
      (l : SatModel.lit) : SatModel.lit :=
    if Z.eqb l v then target
    else if Z.eqb l (-v) then -target
    else l.

  Definition subst_clause (v : SatModel.var) (target : SatModel.lit)
      (c : SatModel.clause) : SatModel.clause :=
    map (subst_lit v target) c.

  Definition subst_cnf (v : SatModel.var) (target : SatModel.lit)
      (F : SatModel.cnf) : SatModel.cnf :=
    map (subst_clause v target) F.

  Lemma extend_equiv_pair_spec V v target :
    0 < v ->
    target <> 0 ->
    SatModel.lit_var target <> v ->
    let V1 := extend_entry V (v, [v; -target]) in
    let V2 := extend_entry V1 (-v, [-v; target]) in
    V2 v = SatModel.eval_lit V target /\
    (forall u, u <> v -> V2 u = V u).
  Proof.
    intros Hv Htnz Hvar V1 V2.
    assert (Hv_nz : v <> 0) by lia.
    assert (Hnv_nz : -v <> 0) by lia.
    assert (Ht_var_v : SatModel.lit_var target <> SatModel.lit_var v)
      by (unfold SatModel.lit_var in *; lia).
    assert (Ht_var_nv : SatModel.lit_var target <> SatModel.lit_var (-v))
      by (unfold SatModel.lit_var in *; lia).
    assert (Hnt_var_v : SatModel.lit_var (-target) <> SatModel.lit_var v)
      by (unfold SatModel.lit_var in *; lia).
    pose proof (SatModel.eval_lit_neg V target Htnz) as Hneg_t.
    unfold SatModel.lit_neg in Hneg_t.
    unfold V2, V1, extend_entry, eval_clause_b. simpl.
    destruct (SatModel.eval_lit V target) eqn:Hevt.
    - rewrite Hneg_t. simpl.
      assert (HV1_v : (if SatModel.eval_lit V v || false then V else set_lit_true V v) v = true).
      { destruct (SatModel.eval_lit V v) eqn:Hevv; simpl.
        - unfold SatModel.eval_lit, SatModel.lit_var in Hevv.
          destruct (Z.ltb_spec 0 v); [|lia].
          replace (Z.abs v) with v in Hevv by lia. exact Hevv.
        - unfold set_lit_true, SatModel.lit_var.
          replace (Z.abs v) with v by lia. rewrite Z.eqb_refl.
          destruct (Z.ltb_spec 0 v); [reflexivity | lia]. }
      assert (HV1_other : forall u, u <> v ->
        (if SatModel.eval_lit V v || false then V else set_lit_true V v) u = V u).
      { intros u Hu. destruct (SatModel.eval_lit V v); simpl; [reflexivity|].
        unfold set_lit_true, SatModel.lit_var.
        replace (Z.abs v) with v by lia.
        destruct (Z.eqb_spec u v); [congruence | reflexivity]. }
      set (W := if SatModel.eval_lit V v || false then V else set_lit_true V v) in *.
      assert (HW_t : SatModel.eval_lit W target = true).
      { unfold SatModel.eval_lit in *.
        rewrite (HV1_other (SatModel.lit_var target) Hvar). exact Hevt. }
      rewrite HW_t, !orb_true_r.
      exact (conj HV1_v HV1_other).
    - rewrite Hneg_t. simpl. rewrite orb_true_r.
      (* V1 = V! Now examine V2 on [-v; target]: *)
      rewrite Hevt, !orb_false_r.
      destruct (SatModel.eval_lit V (-v)) eqn:Hevnv; simpl.
      + split.
        * unfold SatModel.eval_lit, SatModel.lit_var in Hevnv.
          destruct (Z.ltb_spec 0 (-v)); [lia|].
          replace (Z.abs (-v)) with v in Hevnv by lia.
          destruct (V v); simpl in Hevnv; [discriminate | reflexivity].
        * intros u _. reflexivity.
      + split.
        * unfold set_lit_true, SatModel.lit_var.
          replace (Z.abs (-v)) with v by lia. rewrite Z.eqb_refl.
          destruct (Z.ltb_spec 0 (-v)); [lia | reflexivity].
        * intros u Hu. unfold set_lit_true, SatModel.lit_var.
          replace (Z.abs (-v)) with v by lia.
          destruct (Z.eqb_spec u v); [congruence | reflexivity].
  Qed.

  Theorem decompose_subst_preserves_inv F_orig F_cur stk v target :
    0 < v ->
    target <> 0 ->
    SatModel.lit_var target <> v ->
    Forall (Forall (fun l => l <> 0)) F_cur ->
    SatModel.entails F_cur [v; -target] ->
    SatModel.entails F_cur [-v; target] ->
    PreInprocInv F_orig F_cur stk ->
    PreInprocInv F_orig (subst_cnf v target F_cur)
      ((v, [v; -target]) :: (-v, [-v; target]) :: stk).
  Proof.
    intros Hv Htnz Hvar Hnz Hent1 Hent2 Hinv.
    constructor.
    - (* Forward satisfiability: any model V of F_cur already satisfies V v = eval_lit V target *)
      intros Hsat. destruct (pi_unsat_sound _ _ _ Hinv Hsat) as [V HV].
      exists V.
      pose proof (Hent1 V HV) as H1.
      pose proof (Hent2 V HV) as H2.
      assert (Heq_vt : V v = SatModel.eval_lit V target).
      { pose proof (SatModel.eval_lit_neg V target Htnz) as Hnt.
        unfold SatModel.lit_neg in Hnt.
        assert (Hvv : SatModel.eval_lit V v = V v).
        { unfold SatModel.eval_lit, SatModel.lit_var.
          destruct (Z.ltb_spec 0 v); [|lia]. replace (Z.abs v) with v by lia. reflexivity. }
        assert (Hvnv : SatModel.eval_lit V (-v) = negb (V v)).
        { unfold SatModel.eval_lit, SatModel.lit_var.
          destruct (Z.ltb_spec 0 (-v)); [lia|]. replace (Z.abs (-v)) with v by lia. reflexivity. }
        apply eval_clause_b_spec in H1. apply eval_clause_b_spec in H2.
        unfold eval_clause_b in H1, H2. simpl in H1, H2.
        rewrite Hvv in H1. rewrite Hnt in H1.
        rewrite Hvnv in H2.
        destruct (V v), (SatModel.eval_lit V target); simpl in *; congruence. }
      unfold subst_cnf, SatModel.sat_cnf in *.
      rewrite Forall_map. rewrite Forall_forall in HV |- *.
      intros c Hc. specialize (HV c Hc).
      rewrite Forall_forall in Hnz. pose proof (Hnz c Hc) as Hnzc.
      rewrite Forall_forall in Hnzc.
      unfold SatModel.sat_clause, subst_clause in *.
      rewrite Exists_exists in HV |- *.
      destruct HV as [l [Hl Hevl]].
      exists (subst_lit v target l). split; [apply in_map; exact Hl|].
      unfold subst_lit.
      destruct (Z.eqb_spec l v) as [-> | Hnev].
      + rewrite <- Heq_vt. unfold SatModel.eval_lit, SatModel.lit_var in Hevl.
        destruct (Z.ltb_spec 0 v); [|lia]. replace (Z.abs v) with v in Hevl by lia. exact Hevl.
      + destruct (Z.eqb_spec l (-v)) as [-> | Hnenv].
        * pose proof (SatModel.eval_lit_neg V target Htnz) as Hnt.
          unfold SatModel.lit_neg in Hnt. rewrite Hnt, <- Heq_vt.
          unfold SatModel.eval_lit, SatModel.lit_var in Hevl.
          destruct (Z.ltb_spec 0 (-v)); [lia|]. replace (Z.abs (-v)) with v in Hevl by lia. exact Hevl.
        * exact Hevl.
    - (* Backward witness extension: V -> V1 -> V2 satisfies F_cur! *)
      intros V HV_sub. cbn [extend_stack].
      apply (pi_extend_sound _ _ _ Hinv).
      destruct (extend_equiv_pair_spec V v target Hv Htnz Hvar) as [HV2_v HV2_other].
      set (V2 := extend_entry (extend_entry V (v, [v; -target])) (-v, [-v; target])) in *.
      unfold subst_cnf, SatModel.sat_cnf in *.
      rewrite Forall_map, Forall_forall in HV_sub.
      rewrite Forall_forall. intros c Hc.
      specialize (HV_sub c Hc).
      rewrite Forall_forall in Hnz. pose proof (Hnz c Hc) as Hnzc.
      rewrite Forall_forall in Hnzc.
      unfold SatModel.sat_clause, subst_clause in *.
      rewrite Exists_exists in HV_sub.
      destruct HV_sub as [sl [Hsl Hev_sub]].
      apply in_map_iff in Hsl as [l [<- Hl]].
      apply Exists_exists. exists l. split; [exact Hl|].
      pose proof (Hnzc l Hl) as Hlnz.
      unfold subst_lit in Hev_sub.
      destruct (Z.eqb_spec l v) as [-> | Hnev].
      + unfold SatModel.eval_lit, SatModel.lit_var.
        destruct (Z.ltb_spec 0 v); [|lia]. replace (Z.abs v) with v by lia.
        rewrite HV2_v. exact Hev_sub.
      + destruct (Z.eqb_spec l (-v)) as [-> | Hnenv].
        * unfold SatModel.eval_lit, SatModel.lit_var.
          destruct (Z.ltb_spec 0 (-v)); [lia|]. replace (Z.abs (-v)) with v by lia.
          rewrite HV2_v.
          pose proof (SatModel.eval_lit_neg V target Htnz) as Hnt.
          unfold SatModel.lit_neg in Hnt. rewrite Hnt in Hev_sub. exact Hev_sub.
        * assert (Hlvar : SatModel.lit_var l <> v).
          { unfold SatModel.lit_var. lia. }
          unfold SatModel.eval_lit in *.
          rewrite (HV2_other (SatModel.lit_var l) Hlvar). exact Hev_sub.
  Qed.

  (** 4c. Bounded Variable Elimination / Davis-Putnam Resolution (`bve_round`):
      Eliminating variable [v > 0] by replacing [pos_cls ++ neg_cls ++ rem_cls]
      with [res_cls ++ rem_cls] (where [res_cls] contains all non-tautological
      resolvents of [pos_cls] and [neg_cls] on [v]) and pushing `(v, c)` for all
      `c in pos_cls` and `(-v, d)` for all `d in neg_cls` onto the witness stack
      preserves [PreInprocInv]! *)
  Definition wit_entries (w : SatModel.lit) (cls : SatModel.cnf)
      : list (SatModel.lit * SatModel.clause) :=
    map (fun c => (w, c)) cls.

  Definition bve_witness_entries (v : SatModel.var)
      (pos_cls neg_cls : SatModel.cnf) : list (SatModel.lit * SatModel.clause) :=
    wit_entries v pos_cls ++ wit_entries (-v) neg_cls.

  (** Helper: extending over `(w, c)` entries only ever modifies `lit_var w`,
      and if all `c` already have a `true` literal on another variable, leaves
      [V] completely unchanged; otherwise sets `w` to `true`! *)
  Lemma extend_same_wit_list (w : SatModel.lit) (cls : SatModel.cnf)
      (V : SatModel.valuation) :
    w <> 0 ->
    Forall (fun c => In w c /\
                     Forall (fun l => l <> 0 /\ (SatModel.lit_var l = SatModel.lit_var w -> l = w)) c) cls ->
    (forall u, u <> SatModel.lit_var w ->
       extend_stack (wit_entries w cls) V u = V u) /\
    ((forall c, In c cls -> exists l, In l c /\ l <> w /\ SatModel.eval_lit V l = true) ->
     extend_stack (wit_entries w cls) V = V) /\
    SatModel.sat_cnf (extend_stack (wit_entries w cls) V) cls.
  Proof.
    intros Hwnz Hcls.
    revert V.
    induction cls as [|c rest IH]; intros V; unfold wit_entries; cbn [map extend_stack].
    - refine (conj (fun _ _ => eq_refl) (conj (fun _ => eq_refl) (Forall_nil _))).
    - fold (wit_entries w rest).
      inversion Hcls as [| ? ? [Hwin Hclits] Hrest]; subst.
      set (V1 := extend_entry V (w, c)).
      destruct (IH Hrest V1) as [Hother_rest [Hidle_rest Hsat_rest]].
      assert (HV1_other : forall u, u <> SatModel.lit_var w -> V1 u = V u).
      { intros u Hu. unfold V1, extend_entry.
        destruct (eval_clause_b V c); [reflexivity|].
        unfold set_lit_true. destruct (Z.eqb_spec u (SatModel.lit_var w)); [congruence | reflexivity]. }
      split; [intros u Hu; rewrite (Hother_rest u Hu); exact (HV1_other u Hu)|].
      split.
      + intros Hall_res.
        destruct (Hall_res c (or_introl eq_refl)) as [l [Hlin [Hlne Hlev]]].
        assert (HV1_eq : V1 = V).
        { unfold V1, extend_entry.
          assert (Hevb : eval_clause_b V c = true).
          { apply eval_clause_b_spec. unfold SatModel.sat_clause.
            apply Exists_exists. exists l. exact (conj Hlin Hlev). }
          rewrite Hevb. reflexivity. }
        rewrite HV1_eq in Hidle_rest |- *.
        apply Hidle_rest. intros c' Hc'. exact (Hall_res c' (or_intror Hc')).
      + constructor; [|exact Hsat_rest].
        (* Show [V'] satisfies [c]: either [c] has a residual literal true in [V]
           (hence true in [V']), OR [V1] set [w = true] AND every clause in [rest]
            then ALREADY has [w = true] so [rest] doesn't touch [V1]! *)
        destruct (existsb (fun l => negb (Z.eqb l w) && SatModel.eval_lit V l) c) eqn:Hres_c.
        * apply existsb_exists in Hres_c as [l [Hlin Hconj]].
          apply andb_true_iff in Hconj as [Hlne_b Hlev].
          apply negb_true_iff, Z.eqb_neq in Hlne_b.
          rewrite Forall_forall in Hclits.
          destruct (Hclits l Hlin) as [_ Hlvar_imp].
          assert (Hlvar_ne : SatModel.lit_var l <> SatModel.lit_var w).
          { intros Heq. exact (Hlne_b (Hlvar_imp Heq)). }
          unfold SatModel.sat_clause. apply Exists_exists.
          exists l. split; [exact Hlin|].
          unfold SatModel.eval_lit in *.
          rewrite (Hother_rest (SatModel.lit_var l) Hlvar_ne),
                  (HV1_other (SatModel.lit_var l) Hlvar_ne).
          exact Hlev.
        * (* No residual literal of [c] is true in [V]! *)
          assert (HV1_w : SatModel.eval_lit V1 w = true).
          { unfold V1, extend_entry.
            destruct (eval_clause_b V c) eqn:Hevc.
            - apply eval_clause_b_spec in Hevc. unfold SatModel.sat_clause in Hevc.
              apply Exists_exists in Hevc as [x [Hxin Hxev]].
              destruct (Z.eq_dec x w) as [-> | Hxne]; [exact Hxev|].
              exfalso. assert (Htrue : existsb (fun l => negb (Z.eqb l w) && SatModel.eval_lit V l) c = true).
              { apply existsb_exists. exists x. split; [exact Hxin|].
                apply andb_true_iff. split; [apply negb_true_iff, Z.eqb_neq; exact Hxne | exact Hxev]. }
              congruence.
            - exact (eval_lit_set_lit_true_same V w Hwnz). }
          (* Since [SatModel.eval_lit V1 w = true] and EVERY clause in [rest] contains [w],
             [extend_stack (map (pair w) rest) V1 = V1]! *)
          assert (Hrest_noop : forall (cls' : SatModel.cnf) W,
            Forall (fun d : SatModel.clause => In w d) cls' ->
            SatModel.eval_lit W w = true ->
            extend_stack (wit_entries w cls') W = W).
          { clear. induction cls' as [|d ds IHd]; intros W Hd Hw; unfold wit_entries; simpl; [reflexivity|].
            inversion Hd as [| ? ? Hwin' Hds]; subst.
            assert (Hevd : eval_clause_b W d = true).
            { apply eval_clause_b_spec. unfold SatModel.sat_clause.
              apply Exists_exists. exists w. exact (conj Hwin' Hw). }
            unfold extend_entry. rewrite Hevd. exact (IHd W Hds Hw). }
          assert (Hrest_in_w : Forall (fun d : SatModel.clause => In w d) rest).
          { rewrite Forall_forall in Hrest |- *. intros d Hd. exact (proj1 (Hrest d Hd)). }
          rewrite (Hrest_noop rest V1 Hrest_in_w HV1_w).
          unfold SatModel.sat_clause. apply Exists_exists.
          exists w. exact (conj Hwin HV1_w).
  Qed.

  Theorem bve_elim_preserves_inv F_orig F_cur stk v
      pos_cls neg_cls rem_cls res_cls :
    0 < v ->
    PreInprocInv F_orig F_cur stk ->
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
    PreInprocInv F_orig (res_cls ++ rem_cls)
      (bve_witness_entries v pos_cls neg_cls ++ stk).
  Proof.
    intros Hv Hinv Hpart Hpos Hneg Hrem Hres_ent Hres_comp.
    assert (Hv_nz : v <> 0) by lia.
    assert (Hnv_nz : -v <> 0) by lia.
    assert (Hv_var : SatModel.lit_var v = v) by (unfold SatModel.lit_var; lia).
    assert (Hnv_var : SatModel.lit_var (-v) = v) by (unfold SatModel.lit_var; lia).
    constructor.
    - (* Forward satisfiability: F_orig sat => F_cur sat => res_cls ++ rem_cls sat *)
      intros Hsat. destruct (pi_unsat_sound _ _ _ Hinv Hsat) as [V HV_cur].
      apply (proj1 (Hpart V)) in HV_cur.
      exists V. unfold SatModel.sat_cnf in *.
      rewrite !Forall_app in HV_cur. destruct HV_cur as [HV_p [HV_n HV_r]].
      rewrite Forall_app. split; [|exact HV_r].
      rewrite Forall_forall. intros r Hr.
      apply (Hres_ent r Hr V).
      unfold SatModel.sat_cnf. rewrite Forall_app. exact (conj HV_p HV_n).
    - (* Backward witness reconstruction via `bve_witness_entries v pos_cls neg_cls`: *)
      intros V HV_after.
      rewrite extend_stack_app.
      apply (pi_extend_sound _ _ _ Hinv).
      apply (proj2 (Hpart _)).
      unfold bve_witness_entries. rewrite extend_stack_app.
      unfold SatModel.sat_cnf in HV_after.
      rewrite Forall_app in HV_after. destruct HV_after as [HV_res HV_rem].
      assert (Hpos' : Forall (fun c => In v c /\
        Forall (fun l => l <> 0 /\ (SatModel.lit_var l = SatModel.lit_var v -> l = v)) c) pos_cls).
      { rewrite Hv_var. exact Hpos. }
      destruct (extend_same_wit_list v pos_cls V Hv_nz Hpos')
        as [HV1_other [HV1_idle HV1_pos]].
      set (V1 := extend_stack (wit_entries v pos_cls) V) in *.
      assert (Hneg' : Forall (fun d => In (-v) d /\
        Forall (fun l => l <> 0 /\ (SatModel.lit_var l = SatModel.lit_var (-v) -> l = -v)) d) neg_cls).
      { rewrite Hnv_var. exact Hneg. }
      destruct (extend_same_wit_list (-v) neg_cls V1 Hnv_nz Hneg')
        as [HV2_other [HV2_idle HV2_neg]].
      set (V2 := extend_stack (wit_entries (-v) neg_cls) V1) in *.
      rewrite Hv_var in HV1_other.
      rewrite Hnv_var in HV2_other.
      (* Key Davis-Putnam Dichotomy: Either EVERY d in neg_cls has a residual
         literal true in V ( hence true in V1, so V2 = V1 and HV1_pos + HV2_neg hold!),
         OR some d0 in neg_cls has ALL residual literals false in V, which forces
         EVERY c in pos_cls to have a residual literal true in V (hence true in V2)! *)
      assert (HV2_rem : SatModel.sat_cnf V2 rem_cls).
      { unfold SatModel.sat_cnf in *.
        rewrite Forall_forall in HV_rem, Hrem |- *.
        intros r Hr. specialize (HV_rem r Hr). pose proof (Hrem r Hr) as Hrr.
        rewrite Forall_forall in Hrr.
        unfold SatModel.sat_clause in *.
        rewrite Exists_exists in HV_rem |- *.
        destruct HV_rem as [l [Hlin Hlev]].
        destruct (Hrr l Hlin) as [_ Hlv].
        exists l. split; [exact Hlin|].
        unfold SatModel.eval_lit, V2, V1 in *.
        rewrite (HV2_other (SatModel.lit_var l) Hlv),
                (HV1_other (SatModel.lit_var l) Hlv).
        exact Hlev. }
      assert (HV2_pos : SatModel.sat_cnf V2 pos_cls).
      { destruct (forallb (fun d => existsb (fun l => negb (Z.eqb l (-v)) && SatModel.eval_lit V l) d) neg_cls) eqn:Hall_neg.
        - (* Case A: Every d in neg_cls already has a true residual literal in V (and hence in V1),
             so V2 = V1, and V1 already satisfies pos_cls! *)
          assert (HV2_eq_V1 : V2 = V1).
          { unfold V2. apply HV2_idle. intros d Hd.
            rewrite forallb_forall in Hall_neg.
            pose proof (Hall_neg d Hd) as Hex.
            apply existsb_exists in Hex as [l [Hlin Hconj]].
            apply andb_true_iff in Hconj as [Hlne_b Hlev].
            apply negb_true_iff, Z.eqb_neq in Hlne_b.
            rewrite Forall_forall in Hneg.
            destruct (Hneg d Hd) as [_ Hdlits].
            rewrite Forall_forall in Hdlits.
            destruct (Hdlits l Hlin) as [_ Hlvar_imp].
            assert (Hlv : SatModel.lit_var l <> v).
            { intros Heq. exact (Hlne_b (Hlvar_imp Heq)). }
            exists l. refine (conj Hlin (conj Hlne_b _)).
            unfold SatModel.eval_lit, V1 in *.
            rewrite (HV1_other (SatModel.lit_var l) Hlv). exact Hlev. }
          rewrite HV2_eq_V1. exact HV1_pos.
        - (* Case B: Some d0 in neg_cls has ALL residual literals false in V!
             Then by resolution completeness, EVERY c in pos_cls has a residual
             literal true in V — hence true in V2! *)
          assert (Hex_d0 : exists d0, In d0 neg_cls /\
            forall y, In y d0 -> y <> -v -> SatModel.eval_lit V y = false).
          { clear -Hall_neg. induction neg_cls as [|d ds IH]; simpl in Hall_neg; [discriminate|].
            apply andb_false_iff in Hall_neg as [Hd_f | Hds_f].
            - exists d. split; [left; reflexivity|].
              intros y Hy Hyne.
              destruct (SatModel.eval_lit V y) eqn:Hevy; [|reflexivity].
              assert (Ht : existsb (fun l => negb (Z.eqb l (-v)) && SatModel.eval_lit V l) d = true).
              { apply existsb_exists. exists y. split; [exact Hy|].
                apply andb_true_iff. split; [apply negb_true_iff, Z.eqb_neq; exact Hyne | exact Hevy]. }
              congruence.
            - destruct (IH Hds_f) as [d0 [Hin Hall]].
              exists d0. exact (conj (or_intror Hin) Hall). }
          destruct Hex_d0 as [d0 [Hd0_in Hd0_false]].
          unfold SatModel.sat_cnf. rewrite Forall_forall.
          intros c Hc_in.
          rewrite Forall_forall in Hpos, Hneg.
          destruct (Hpos c Hc_in) as [_ Hclits].
          destruct (Hneg d0 Hd0_in) as [_ Hd0lits].
          rewrite Forall_forall in Hclits, Hd0lits.
          destruct (is_tautology_b (CdclModel.resolve_clauses v c d0)) eqn:Htaut.
          + (* Resolvent (c \ {v}) ++ (d0 \ {-v}) is tautological! *)
            unfold is_tautology_b in Htaut.
            apply existsb_exists in Htaut as [a [Ha_in Haconj]].
            apply andb_true_iff in Haconj as [Hanz_b Haex].
            apply negb_true_iff, Z.eqb_neq in Hanz_b.
            apply existsb_exists in Haex as [b [Hb_in Hbeq]].
            apply Z.eqb_eq in Hbeq. subst b.
            unfold CdclModel.resolve_clauses in Ha_in, Hb_in.
            apply in_app_or in Ha_in. apply in_app_or in Hb_in.
            (* Analyze which half of the resolvent contains a true literal of c in V: *)
            assert (Hex_c_true : exists x, In x c /\ x <> v /\ SatModel.eval_lit V x = true).
            { destruct Ha_in as [Ha_c | Ha_d]; destruct Hb_in as [Hb_c | Hb_d].
              - apply in_remove in Ha_c as [Ha_c Ha_nev].
                apply in_remove in Hb_c as [Hb_c Hb_nev].
                destruct (SatModel.eval_lit V a) eqn:Heva.
                + exists a. exact (conj Ha_c (conj Ha_nev Heva)).
                + exists (-a). refine (conj Hb_c (conj Hb_nev _)).
                  pose proof (SatModel.eval_lit_neg V a Hanz_b) as Hn.
                  unfold SatModel.lit_neg in Hn. rewrite Hn, Heva. reflexivity.
              - apply in_remove in Ha_c as [Ha_c Ha_nev].
                apply in_remove in Hb_d as [Hb_d Hb_nenv].
                pose proof (Hd0_false (-a) Hb_d Hb_nenv) as Hna_f.
                pose proof (SatModel.eval_lit_neg V a Hanz_b) as Hn.
                unfold SatModel.lit_neg in Hn.
                exists a. refine (conj Ha_c (conj Ha_nev _)).
                destruct (SatModel.eval_lit V a); simpl in *; congruence.
              - apply in_remove in Ha_d as [Ha_d Ha_nenv].
                apply in_remove in Hb_c as [Hb_c Hb_nev].
                pose proof (Hd0_false a Ha_d Ha_nenv) as Ha_f.
                exists (-a). refine (conj Hb_c (conj Hb_nev _)).
                pose proof (SatModel.eval_lit_neg V a Hanz_b) as Hn.
                unfold SatModel.lit_neg in Hn. rewrite Hn, Ha_f. reflexivity.
              - apply in_remove in Ha_d as [Ha_d Ha_nenv].
                apply in_remove in Hb_d as [Hb_d Hb_nenv].
                pose proof (Hd0_false a Ha_d Ha_nenv) as Ha_f.
                pose proof (Hd0_false (-a) Hb_d Hb_nenv) as Hna_f.
                pose proof (SatModel.eval_lit_neg V a Hanz_b) as Hn.
                unfold SatModel.lit_neg in Hn. rewrite Ha_f in Hn. simpl in Hn. congruence. }
            destruct Hex_c_true as [x [Hx_in [Hx_nev Hx_ev]]].
            assert (Hx_var : SatModel.lit_var x <> v).
            { intros Heq. exact (Hx_nev (proj2 (Hclits x Hx_in) Heq)). }
            unfold SatModel.sat_clause. apply Exists_exists.
            exists x. split; [exact Hx_in|].
            unfold SatModel.eval_lit, V2, V1 in *.
            rewrite (HV2_other (SatModel.lit_var x) Hx_var),
                    (HV1_other (SatModel.lit_var x) Hx_var).
            exact Hx_ev.
          + (* Resolvent is non-tautological => in res_cls => satisfied by V! *)
            pose proof (Hres_comp V c d0 HV_res Hc_in Hd0_in Htaut) as Hsat_res.
            unfold SatModel.sat_clause, CdclModel.resolve_clauses in Hsat_res.
            apply Exists_exists in Hsat_res as [x [Hx_in Hx_ev]].
            apply in_app_or in Hx_in as [Hx_c | Hx_d].
            * apply in_remove in Hx_c as [Hx_c Hx_nev].
              assert (Hx_var : SatModel.lit_var x <> v).
              { intros Heq. exact (Hx_nev (proj2 (Hclits x Hx_c) Heq)). }
              unfold SatModel.sat_clause. apply Exists_exists.
              exists x. split; [exact Hx_c|].
              unfold SatModel.eval_lit, V2, V1 in *.
              rewrite (HV2_other (SatModel.lit_var x) Hx_var),
                      (HV1_other (SatModel.lit_var x) Hx_var).
              exact Hx_ev.
            * apply in_remove in Hx_d as [Hx_d Hx_nenv].
              rewrite (Hd0_false x Hx_d Hx_nenv) in Hx_ev. discriminate. }
      unfold SatModel.sat_cnf. rewrite !Forall_app.
      exact (conj HV2_pos (conj HV2_neg HV2_rem)).
  Qed.

  (* ====================================================================== *)
  (** ** 5. Unified CDCL + Preprocessing/Inprocessing + `extend` Soundness  *)
  (* ====================================================================== *)

  (** Initial valuation seeded into `model_vals_buf` before running backward
      witness extension: `v -> (A(v) >= 0)` (matching `vals_buf[2*v - 2] >= 0`). *)
  Definition init_model_of_assign (A : SatModel.partial_assign)
      : SatModel.valuation :=
    fun v => 0 <=? A v.

  Lemma init_model_eval_true n A l :
    CdclModel.valid_lit_n n l ->
    (forall x, CdclModel.valid_lit_n n x ->
       (A x = -1 \/ A x = 0 \/ A x = 1) /\ A (-x) = - A x) ->
    A l = 1 ->
    SatModel.eval_lit (init_model_of_assign A) l = true.
  Proof.
    intros [Hnz Hb] Hcons Hl1.
    unfold SatModel.eval_lit, init_model_of_assign, SatModel.lit_var.
    destruct (Z.ltb_spec 0 l).
    - replace (Z.abs l) with l by lia. rewrite Hl1. reflexivity.
    - replace (Z.abs l) with (-l) by lia.
      destruct (Hcons l (conj Hnz Hb)) as [_ Hsym].
      rewrite Hsym, Hl1. reflexivity.
  Qed.

  (** Unified global invariant combining:
      - [PreInprocInv F_orig F_cur stk] (equisatisfiability + witness stack),
      - [CdclModel.SolverInv F_cur S] (2-WL + entailed learned clauses on [F_cur]),
      - Active-variable discipline ([elim_set v = false] on all clauses/units of [F_cur]). *)
  Definition ExtendedSolverInv (F_orig : SatModel.cnf)
      (S : CdclModel.SolverState)
      (stk : list (SatModel.lit * SatModel.clause))
      (elim_set : SatModel.var -> bool) : Prop :=
    exists F_cur : SatModel.cnf,
      PreInprocInv F_orig F_cur stk /\
      CdclModel.SolverInv F_cur S /\
      (S.(CdclModel.st_unsat) = false ->
       Forall (Forall (fun l => elim_set (SatModel.lit_var l) = false))
         S.(CdclModel.st_orig)).

  (** Every non-eliminated variable in [1..num_vars] is assigned on the trail
      (established in C++ when `trail_sz + eliminated_vars == max_var`). *)
  Definition active_total_assignment (S : CdclModel.SolverState)
      (elim_set : SatModel.var -> bool) : Prop :=
    forall v, 1 <= v <= S.(CdclModel.st_num_vars) ->
      elim_set v = false -> S.(CdclModel.st_assign) v <> 0.

  (** Full reconstructed model returned by CaDiCaL (`extend_model()`): *)
  Definition reconstructed_model
      (stk : list (SatModel.lit * SatModel.clause))
      (A : SatModel.partial_assign) : SatModel.valuation :=
    extend_stack stk (init_model_of_assign A).

  (** END-TO-END UNSAT SOUNDNESS WITH PREPROCESSING & INPROCESSING: *)
  Theorem inproc_cdcl_unsat_sound F_orig S stk elim_set :
    ExtendedSolverInv F_orig S stk elim_set ->
    S.(CdclModel.st_unsat) = true ->
    SatModel.unsatisfiable F_orig.
  Proof.
    intros [F_cur [Hpre [Hcdcl _]]] Huns.
    pose proof (CdclModel.cdcl_unsat_sound F_cur S Hcdcl Huns) as Hcur.
    exact (pre_inproc_unsat_final F_orig F_cur stk Hpre Hcur).
  Qed.

  (** END-TO-END SAT + WITNESS-EXTENDED MODEL SOUNDNESS: *)
  Theorem inproc_cdcl_sat_extend_sound F_orig S stk elim_set :
    ExtendedSolverInv F_orig S stk elim_set ->
    S.(CdclModel.st_unsat) = false ->
    active_total_assignment S elim_set ->
    SatModel.sat_cnf (reconstructed_model stk S.(CdclModel.st_assign)) F_orig /\
    SatModel.satisfiable F_orig.
  Proof.
    intros [F_cur [Hpre [Hcdcl Hact]]] Hnu Hatot.
    set (V0 := init_model_of_assign S.(CdclModel.st_assign)).
    destruct (CdclModel.si_active_inv F_cur S Hcdcl Hnu)
      as [Hn [_ [Hcons [Hunits [Horig [_ Hcov]]]]]].
    pose proof (Hact Hnu) as Ha_orig.
    assert (HV0_cur : SatModel.sat_cnf V0 F_cur).
    { apply Hcov.
      - intros u Hu.
        rewrite Forall_forall in Hunits.
        destruct (Hunits u Hu) as [Hvu [Hu1 _]].
        exact (init_model_eval_true S.(CdclModel.st_num_vars) S.(CdclModel.st_assign) u Hvu Hcons Hu1).
      - unfold SatModel.sat_cnf. rewrite Forall_forall.
        intros c Hc.
        rewrite Forall_forall in Horig, Ha_orig.
        destruct (Horig c Hc) as [Hvc [Hwl _]].
        pose proof (Ha_orig c Hc) as Hac.
        pose proof (CdclModel.watched_level_inv_implies_2wl S c Hwl) as H2wl.
        destruct c as [|l0 [|l1 rest]]; [contradiction | contradiction |].
        simpl in H2wl.
        destruct H2wl as [Hsat | [Hn0 Hn1]].
        + unfold SatModel.clause_sat_under in Hsat.
          apply Exists_exists in Hsat as [w [Hw_in Hw1]].
          rewrite Forall_forall in Hvc.
          pose proof (Hvc w Hw_in) as Hvw.
          unfold SatModel.sat_clause. apply Exists_exists.
          exists w. split; [exact Hw_in|].
          exact (init_model_eval_true S.(CdclModel.st_num_vars) S.(CdclModel.st_assign) w Hvw Hcons Hw1).
        + inversion Hvc as [| ? ? Hvl0 _]; subst.
          inversion Hac as [| ? ? Hal0 _]; subst.
          pose proof (CdclModel.valid_lit_n_var _ _ Hvl0) as Hvar0.
          pose proof (Hatot (SatModel.lit_var l0) Hvar0 Hal0) as Hnz_v0.
          destruct (Hcons l0 Hvl0) as [Htri Hsym].
          assert (Hl0_1 : S.(CdclModel.st_assign) l0 = 1).
          { unfold SatModel.lit_var in Hnz_v0.
            destruct Hvl0 as [Hnz0 Hb0].
            destruct (Z_lt_ge_dec 0 l0).
            - replace (Z.abs l0) with l0 in Hnz_v0 by lia. lia.
            - replace (Z.abs l0) with (-l0) in Hnz_v0 by lia. lia. }
          unfold SatModel.sat_clause. constructor 1.
          exact (init_model_eval_true S.(CdclModel.st_num_vars) S.(CdclModel.st_assign) l0 Hvl0 Hcons Hl0_1). }
    exact (pre_inproc_sat_extend_final F_orig F_cur stk V0 Hpre HV0_cur).
  Qed.

End InprocessingModel.
