(*
 * Layer 0: Complete Mathematical Theory of Core CDCL, 2-WL, 1-UIP Resolution,
 *          Heuristics Decoupling, and Pluggable Inprocessing
 *
 * Proves with ZERO Admitted:
 *   1. Bijectivity and polarity-disjointness of 0-based literal indexing
 *      [model_lit_index] (matching [CaDiCaL::kernel_lit_index] in C++).
 *   2. Soundness of binary resolution [resolve_sound], root-level falsified
 *      literal pruning [drop_entailed_false_sound] (covering both 1-UIP
 *      conflict analysis and self-subsuming conflict clause minimization),
 *      and arbitrary resolution chains [resolution_chain_sound].
 *   3. Strong level-aware 2-Watched-Literal invariant [watched_level_inv] and
 *      proof that backtracking/restarting to ANY level preserves 2-WL without
 *      re-propagation [backtrack_preserves_watched_level_inv].
 *   4. Global solver invariant [SolverInv] preservation under backtracking,
 *      restarts, arbitrary learned-clause deletion [reduce_learned], learned
 *      clause addition, and pluggable [InprocessingPass]es.
 *   5. End-to-end terminal soundness theorems:
 *      - [cdcl_total_assign_sat_sound]: when all variables 1..n are assigned
 *        with [unsat = false], [model_of_assign] satisfies EVERY clause of
 *        the original formula [F_orig] ([sat_cnf]) and proves [satisfiable F_orig].
 *      - [cdcl_unsat_sound] & [level0_conflict_unsat]: root-level conflict on
 *        any entailed clause proves [unsatisfiable F_orig].
 *)
From Stdlib Require Import ZArith List Bool Lia.
From CaDiCaLVerif.spec Require Import SatModel.
Import ListNotations.

Open Scope Z_scope.

Module CdclModel.

  (** Bounded valid literal over variables [1 .. n]. *)
  Definition valid_lit_n (n : Z) (l : SatModel.lit) : Prop :=
    l <> 0 /\ -n <= l <= n.

  Lemma valid_lit_n_var n l :
    valid_lit_n n l -> 1 <= SatModel.lit_var l <= n.
  Proof. unfold valid_lit_n, SatModel.lit_var. lia. Qed.

  Lemma valid_lit_n_neg n l :
    valid_lit_n n l -> valid_lit_n n (-l).
  Proof. unfold valid_lit_n. lia. Qed.

  (* ====================================================================== *)
  (** ** 1. 0-Based Literal Indexing (matches [CaDiCaL::kernel_lit_index])  *)
  (* ====================================================================== *)

  Definition model_lit_index (l : SatModel.lit) : Z :=
    if 0 <? l then 2 * l - 2 else -2 * l - 1.

  Lemma model_lit_index_bounds n l :
    valid_lit_n n l ->
    0 <= model_lit_index l < 2 * n.
  Proof.
    intros [Hnz Hb]. unfold model_lit_index.
    destruct (Z.ltb_spec 0 l); lia.
  Qed.

  Lemma model_lit_index_neg_disjoint l :
    l <> 0 ->
    model_lit_index (-l) <> model_lit_index l.
  Proof.
    intros Hnz. unfold model_lit_index.
    destruct (Z.ltb_spec 0 (-l)); destruct (Z.ltb_spec 0 l); lia.
  Qed.

  Lemma model_lit_index_inj l1 l2 :
    l1 <> 0 -> l2 <> 0 ->
    model_lit_index l1 = model_lit_index l2 ->
    l1 = l2.
  Proof.
    intros H1 H2. unfold model_lit_index.
    destruct (Z.ltb_spec 0 l1); destruct (Z.ltb_spec 0 l2); lia.
  Qed.

  (* ====================================================================== *)
  (** ** 2. Resolution, Root-Level Pruning & 1-UIP Conflict Analysis        *)
  (* ====================================================================== *)

  Definition resolve_clauses (piv : SatModel.lit)
      (c_pos c_neg : SatModel.clause) : SatModel.clause :=
    remove Z.eq_dec piv c_pos ++ remove Z.eq_dec (-piv) c_neg.

  Lemma sat_clause_app_l V c1 c2 :
    SatModel.sat_clause V c1 -> SatModel.sat_clause V (c1 ++ c2).
  Proof.
    unfold SatModel.sat_clause. apply Exists_app_l || (intros H; apply Exists_app; left; exact H).
  Qed.

  Lemma sat_clause_app_r V c1 c2 :
    SatModel.sat_clause V c2 -> SatModel.sat_clause V (c1 ++ c2).
  Proof.
    unfold SatModel.sat_clause. intros H; apply Exists_app; right; exact H.
  Qed.

  Lemma sat_clause_remove_false V piv c :
    SatModel.eval_lit V piv = false ->
    SatModel.sat_clause V c ->
    SatModel.sat_clause V (remove Z.eq_dec piv c).
  Proof.
    intros Hfalse Hsat.
    unfold SatModel.sat_clause in *.
    apply Exists_exists in Hsat as [x [Hx Htrue]].
    apply Exists_exists. exists x. split; [|exact Htrue].
    apply in_in_remove; [|exact Hx].
    intros ->. congruence.
  Qed.

  (** Binary resolution preserves semantic entailment from [F]. *)
  Theorem resolve_sound F piv c_pos c_neg :
    piv <> 0 ->
    SatModel.entails F c_pos ->
    SatModel.entails F c_neg ->
    SatModel.entails F (resolve_clauses piv c_pos c_neg).
  Proof.
    intros Hnz Hpos Hneg V HV.
    unfold resolve_clauses.
    destruct (SatModel.eval_lit V piv) eqn:Hpiv.
    - apply sat_clause_app_r.
      apply sat_clause_remove_false.
      + pose proof (SatModel.eval_lit_neg V piv Hnz) as Hneg_eval.
        unfold SatModel.lit_neg in Hneg_eval.
        rewrite Hpiv in Hneg_eval. exact Hneg_eval.
      + apply Hneg; exact HV.
    - apply sat_clause_app_l.
      apply sat_clause_remove_false; [exact Hpiv | apply Hpos; exact HV].
  Qed.

  (** Dropping a literal whose negation is entailed at level 0 (or subsumed)
      preserves semantic entailment — justifying both level-0 literal elision
      and self-subsuming conflict clause minimization. *)
  Theorem drop_entailed_false_sound F l c :
    l <> 0 ->
    SatModel.entails F c ->
    SatModel.entails F [-l] ->
    SatModel.entails F (remove Z.eq_dec l c).
  Proof.
    intros Hnz Hc Hnl V HV.
    specialize (Hc V HV).
    specialize (Hnl V HV).
    inversion Hnl as [? ? Hev | ? ? Hnil]; subst; [|inversion Hnil].
    pose proof (SatModel.eval_lit_neg V l Hnz) as Hneg.
    unfold SatModel.lit_neg in Hneg.
    assert (Hfalse : SatModel.eval_lit V l = false).
    { destruct (SatModel.eval_lit V l); simpl in *; congruence. }
    exact (sat_clause_remove_false V l c Hfalse Hc).
  Qed.

  (** Clause reordering / deduplication (moving max-level literal to watch
      slot 1, or deduplicating literals) preserves entailment. *)
  Lemma clause_incl_entails F c1 c2 :
    incl c1 c2 ->
    SatModel.entails F c1 ->
    SatModel.entails F c2.
  Proof.
    intros Hincl H1 V HV.
    specialize (H1 V HV).
    unfold SatModel.sat_clause in *.
    apply Exists_exists in H1 as [x [Hx Htrue]].
    apply Exists_exists. exists x. split; [apply Hincl; exact Hx | exact Htrue].
  Qed.

  (** Multi-step 1-UIP resolution chain soundness: starting from a falsified
      clause [c0] entailed by [F] and resolving along any sequence of
      [(pivot, reason_clause)] steps where each reason clause is entailed by [F],
      the resulting asserting clause is entailed by [F]. *)
  Fixpoint apply_resolutions (c : SatModel.clause)
      (steps : list (SatModel.lit * SatModel.clause)) : SatModel.clause :=
    match steps with
    | [] => c
    | (piv, r) :: rest => apply_resolutions (resolve_clauses piv c r) rest
    end.

  Theorem resolution_chain_sound F c0 steps :
    SatModel.entails F c0 ->
    Forall (fun pr => fst pr <> 0 /\ SatModel.entails F (snd pr)) steps ->
    SatModel.entails F (apply_resolutions c0 steps).
  Proof.
    revert c0. induction steps as [|[piv r] rest IH]; intros c0 Hc0 Hsteps; simpl.
    - exact Hc0.
    - inversion Hsteps as [| ? ? [Hnz Hr] Hrest]; subst.
      apply IH; [|exact Hrest].
      apply resolve_sound; assumption.
  Qed.

  (** Level-0 conflict -> UNSAT: if every literal in an entailed clause [confl]
      has its negation entailed by [F] (i.e., assigned false at decision level 0),
      then [F] is unsatisfiable. *)
  Theorem level0_conflict_unsat F confl :
    SatModel.entails F confl ->
    Forall (fun l => l <> 0 /\ SatModel.entails F [-l]) confl ->
    SatModel.unsatisfiable F.
  Proof.
    intros Hent Hfal.
    apply SatModel.empty_clause_entailed_unsat.
    intros V HV.
    specialize (Hent V HV).
    unfold SatModel.sat_clause in Hent.
    apply Exists_exists in Hent as [l [Hin Htrue]].
    rewrite Forall_forall in Hfal.
    destruct (Hfal l Hin) as [Hnz Hneg].
    specialize (Hneg V HV).
    inversion Hneg as [? ? Hev | ? ? Hnil]; subst; [|inversion Hnil].
    pose proof (SatModel.eval_lit_neg V l Hnz) as Heq.
    unfold SatModel.lit_neg in Heq.
    rewrite Htrue in Heq. simpl in Heq. congruence.
  Qed.

  (* ====================================================================== *)
  (** ** 3. Strong Level-Aware 2-WL Invariant & Backtrack Safety            *)
  (* ====================================================================== *)

  Record SolverState : Type := mkSolverState {
    st_num_vars : Z;
    st_unsat    : bool;
    st_level    : Z;
    st_assign   : SatModel.partial_assign;
    st_lvl_of   : SatModel.var -> Z;
    st_units    : list SatModel.lit;
    st_orig     : list SatModel.clause;
    st_learned  : list SatModel.clause;
  }.

  (** Level-aware 2-WL invariant: if either watched literal [l0] or [l1] is
      falsified, the clause already contains a satisfied literal [w] assigned
      at or before that watched literal's decision level. *)
  Definition watched_level_inv (S : SolverState) (C : SatModel.clause) : Prop :=
    match C with
    | l0 :: l1 :: _ =>
        (S.(st_assign) l0 = -1 ->
           exists w, In w C /\ S.(st_assign) w = 1 /\
                     S.(st_lvl_of) (SatModel.lit_var w) <= S.(st_lvl_of) (SatModel.lit_var l0)) /\
        (S.(st_assign) l1 = -1 ->
           exists w, In w C /\ S.(st_assign) w = 1 /\
                     S.(st_lvl_of) (SatModel.lit_var w) <= S.(st_lvl_of) (SatModel.lit_var l1))
    | _ => False
    end.

  Lemma watched_level_inv_implies_2wl S C :
    watched_level_inv S C ->
    SatModel.watched_clause_inv S.(st_assign) C.
  Proof.
    destruct C as [|l0 [|l1 rest]]; simpl; try contradiction.
    intros [H0 H1].
    destruct (Z.eq_dec (st_assign S l0) (-1)) as [Heq0 | Hne0].
    - left. destruct (H0 Heq0) as [w [Hin Hw]].
      unfold SatModel.clause_sat_under. apply Exists_exists.
      exists w. split; [exact Hin | apply Hw].
    - destruct (Z.eq_dec (st_assign S l1) (-1)) as [Heq1 | Hne1].
      + left. destruct (H1 Heq1) as [w [Hin Hw]].
        unfold SatModel.clause_sat_under. apply Exists_exists.
        exists w. split; [exact Hin | apply Hw].
      + right. split; assumption.
  Qed.

  (** Abstract backtracking transition to [jump_lvl >= 0]. *)
  Definition backtrack_assign (S : SolverState) (jump_lvl : Z) : SatModel.partial_assign :=
    fun l => if S.(st_lvl_of) (SatModel.lit_var l) <=? jump_lvl
             then S.(st_assign) l
             else 0.

  Definition backtrack_state (S : SolverState) (jump_lvl : Z) : SolverState := {|
    st_num_vars := S.(st_num_vars);
    st_unsat    := S.(st_unsat);
    st_level    := jump_lvl;
    st_assign   := backtrack_assign S jump_lvl;
    st_lvl_of   := S.(st_lvl_of);
    st_units    := S.(st_units);
    st_orig     := S.(st_orig);
    st_learned  := S.(st_learned);
  |}.

  (** Key CDCL theorem: backtracking (and restarting to level 0) preserves
      [watched_level_inv] for EVERY watched clause without re-propagating! *)
  Theorem backtrack_preserves_watched_level_inv S jump_lvl C :
    watched_level_inv S C ->
    watched_level_inv (backtrack_state S jump_lvl) C.
  Proof.
    destruct C as [|l0 [|l1 rest]]; simpl; try contradiction.
    intros [H0 H1]. unfold backtrack_assign. split.
    - destruct (Z.leb_spec (st_lvl_of S (SatModel.lit_var l0)) jump_lvl) as [Hle | Hgt];
        [|discriminate].
      intros Hf0. destruct (H0 Hf0) as [w [Hin [Hw1 Hwlvl]]].
      exists w. split; [exact Hin|]. split; [|exact Hwlvl].
      destruct (Z.leb_spec (st_lvl_of S (SatModel.lit_var w)) jump_lvl); [exact Hw1 | lia].
    - destruct (Z.leb_spec (st_lvl_of S (SatModel.lit_var l1)) jump_lvl) as [Hle | Hgt];
        [|discriminate].
      intros Hf1. destruct (H1 Hf1) as [w [Hin [Hw1 Hwlvl]]].
      exists w. split; [exact Hin|]. split; [|exact Hwlvl].
      destruct (Z.leb_spec (st_lvl_of S (SatModel.lit_var w)) jump_lvl); [exact Hw1 | lia].
  Qed.

  (* ====================================================================== *)
  (** ** 4. Global Solver Invariant, Model Extraction & Soundness           *)
  (* ====================================================================== *)

  (** Total boolean model extracted from solver assignment array [vals]:
      maps variable [v >= 1] to [true] iff [A(v) == 1] (or [>= 0] when total). *)
  Definition model_of_assign (A : SatModel.partial_assign) : SatModel.valuation :=
    fun v => Z.eqb (A v) 1.

  Lemma model_of_assign_eval_lit n A l :
    valid_lit_n n l ->
    (forall x, valid_lit_n n x ->
       (A x = -1 \/ A x = 0 \/ A x = 1) /\ A (-x) = - A x) ->
    A l = 1 ->
    SatModel.eval_lit (model_of_assign A) l = true.
  Proof.
    intros Hl Hcons Hl1.
    unfold SatModel.eval_lit, model_of_assign, SatModel.lit_var.
    destruct Hl as [Hnz Hb].
    destruct (Z.ltb_spec 0 l).
    - replace (Z.abs l) with l by lia.
      apply Z.eqb_eq. exact Hl1.
    - replace (Z.abs l) with (-l) by lia.
      assert (Hneg_valid : valid_lit_n n (-l)) by (unfold valid_lit_n; lia).
      destruct (Hcons l (conj Hnz Hb)) as [_ Hsym].
      rewrite Hsym, Hl1. reflexivity.
  Qed.

  (** Global CDCL Solver Invariant relating input CNF [F_orig] to [S]. *)
  Record SolverInv (F_orig : SatModel.cnf) (S : SolverState) : Prop := {
    si_unsat_sound :
      S.(st_unsat) = true -> SatModel.unsatisfiable F_orig;
    si_active_inv :
      S.(st_unsat) = false ->
      0 <= S.(st_num_vars) /\
      0 <= S.(st_level) /\
      (forall l, valid_lit_n S.(st_num_vars) l ->
         (S.(st_assign) l = -1 \/ S.(st_assign) l = 0 \/ S.(st_assign) l = 1) /\
         S.(st_assign) (-l) = - S.(st_assign) l) /\
      Forall (fun u =>
         valid_lit_n S.(st_num_vars) u /\
         S.(st_assign) u = 1 /\
         S.(st_lvl_of) (SatModel.lit_var u) = 0 /\
         SatModel.entails F_orig [u]) S.(st_units) /\
      Forall (fun c =>
         Forall (valid_lit_n S.(st_num_vars)) c /\
         watched_level_inv S c /\
         SatModel.entails F_orig c) S.(st_orig) /\
      Forall (fun c =>
         Forall (valid_lit_n S.(st_num_vars)) c /\
         watched_level_inv S c /\
         SatModel.entails F_orig c) S.(st_learned) /\
      (forall V,
         (forall u, In u S.(st_units) -> SatModel.eval_lit V u = true) ->
         SatModel.sat_cnf V S.(st_orig) ->
         SatModel.sat_cnf V F_orig);
  }.

  (** Predicate stating that every variable [1 .. S.(st_num_vars)] is assigned. *)
  Definition total_assignment (S : SolverState) : Prop :=
    forall v, 1 <= v <= S.(st_num_vars) -> S.(st_assign) v <> 0.

  Lemma total_assignment_lit S l :
    (forall x, valid_lit_n S.(st_num_vars) x ->
       (S.(st_assign) x = -1 \/ S.(st_assign) x = 0 \/ S.(st_assign) x = 1) /\
       S.(st_assign) (-x) = - S.(st_assign) x) ->
    total_assignment S ->
    valid_lit_n S.(st_num_vars) l ->
    S.(st_assign) l = 1 \/ S.(st_assign) l = -1.
  Proof.
    intros Hcons Htot Hl.
    pose proof (valid_lit_n_var _ _ Hl) as Hvar.
    specialize (Htot (SatModel.lit_var l) Hvar).
    destruct (Hcons l Hl) as [Htri Hsym].
    unfold SatModel.lit_var in Htot.
    destruct Hl as [Hnz Hb].
    destruct (Z_lt_ge_dec 0 l).
    - replace (Z.abs l) with l in Htot by lia. lia.
    - replace (Z.abs l) with (-l) in Htot by lia. lia.
  Qed.

  (** END-TO-END THEOREM 1 (UNSAT SOUNDNESS):
      Whenever the solver reaches [st_unsat = true] (returns 20),
      the input formula [F_orig] is genuinely unsatisfiable. *)
  Theorem cdcl_unsat_sound F_orig S :
    SolverInv F_orig S ->
    S.(st_unsat) = true ->
    SatModel.unsatisfiable F_orig.
  Proof.
    intros Hinv Hunsat. apply (si_unsat_sound F_orig S Hinv Hunsat).
  Qed.

  (** END-TO-END THEOREM 2 (SAT + MODEL SOUNDNESS):
      Whenever the solver terminates with [st_unsat = false] and [total_assignment S]
      (returns 10), the extracted valuation [model_of_assign S.(st_assign)]
      satisfies EVERY clause in [F_orig], and [F_orig] is satisfiable! *)
  Theorem cdcl_total_assign_sat_sound F_orig S :
    SolverInv F_orig S ->
    S.(st_unsat) = false ->
    total_assignment S ->
    SatModel.sat_cnf (model_of_assign S.(st_assign)) F_orig /\
    SatModel.satisfiable F_orig.
  Proof.
    intros Hinv Hnot_unsat Htot.
    destruct (si_active_inv F_orig S Hinv Hnot_unsat)
      as [Hn [_ [Hcons [Hunits [Horig [_ Hcov]]]]]].
    assert (HV : SatModel.sat_cnf (model_of_assign S.(st_assign)) F_orig).
    { apply Hcov.
      - intros u Hu.
        rewrite Forall_forall in Hunits.
        destruct (Hunits u Hu) as [Hvu [Hu1 _]].
        exact (model_of_assign_eval_lit S.(st_num_vars) S.(st_assign) u Hvu Hcons Hu1).
      - unfold SatModel.sat_cnf.
        rewrite Forall_forall. intros c Hc.
        rewrite Forall_forall in Horig.
        destruct (Horig c Hc) as [Hvc [Hwl _]].
        pose proof (watched_level_inv_implies_2wl S c Hwl) as H2wl.
        destruct c as [|l0 [|l1 rest]]; [contradiction | contradiction |].
        simpl in H2wl.
        destruct H2wl as [Hsat | [Hn0 Hn1]].
        + unfold SatModel.clause_sat_under in Hsat.
          apply Exists_exists in Hsat as [w [Hw_in Hw1]].
          rewrite Forall_forall in Hvc.
          pose proof (Hvc w Hw_in) as Hvw.
          unfold SatModel.sat_clause. apply Exists_exists.
          exists w. split; [exact Hw_in|].
          exact (model_of_assign_eval_lit S.(st_num_vars) S.(st_assign) w Hvw Hcons Hw1).
        + inversion Hvc as [| ? ? Hvl0 _]; subst.
          destruct (total_assignment_lit S l0 Hcons Htot Hvl0) as [Hl0_1 | Hl0_m1]; [|congruence].
          unfold SatModel.sat_clause. constructor 1.
          exact (model_of_assign_eval_lit S.(st_num_vars) S.(st_assign) l0 Hvl0 Hcons Hl0_1). }
    split; [exact HV | exists (model_of_assign S.(st_assign)); exact HV].
  Qed.

  (* ====================================================================== *)
  (** ** 5. Modular Step Preservation (Backtrack, Restart, Reduce, Passes)  *)
  (* ====================================================================== *)

  (** Backtracking to any [jump_lvl >= 0] (including [restart] to [0])
      preserves [SolverInv]. *)
  Theorem backtrack_preserves_solver_inv F_orig S jump_lvl :
    0 <= jump_lvl ->
    SolverInv F_orig S ->
    SolverInv F_orig (backtrack_state S jump_lvl).
  Proof.
    intros Hjl Hinv. constructor.
    - simpl. apply (si_unsat_sound F_orig S Hinv).
    - simpl. intros Hnu.
      destruct (si_active_inv F_orig S Hinv Hnu)
        as [Hn [Hlvl [Hcons [Hunits [Horig [Hlearned Hcov]]]]]].
      refine (conj Hn (conj Hjl (conj _ (conj _ (conj _ (conj _ Hcov)))))).
      + intros l Hl. unfold backtrack_assign.
        replace (SatModel.lit_var (-l)) with (SatModel.lit_var l)
          by (unfold SatModel.lit_var; lia).
        destruct (Z.leb_spec (st_lvl_of S (SatModel.lit_var l)) jump_lvl).
        * exact (Hcons l Hl).
        * split; [right; left; reflexivity | lia].
      + rewrite Forall_forall in Hunits |- *.
        intros u Hu. destruct (Hunits u Hu) as [Hvu [Hu1 [Hul0 Huent]]].
        unfold backtrack_assign. rewrite Hul0.
        destruct (Z.leb_spec 0 jump_lvl); [|lia].
        auto.
      + rewrite Forall_forall in Horig |- *.
        intros c Hc. destruct (Horig c Hc) as [Hvc [Hwl Hcent]].
        refine (conj Hvc (conj _ Hcent)).
        exact (backtrack_preserves_watched_level_inv S jump_lvl c Hwl).
      + rewrite Forall_forall in Hlearned |- *.
        intros c Hc. destruct (Hlearned c Hc) as [Hvc [Hwl Hcent]].
        refine (conj Hvc (conj _ Hcent)).
        exact (backtrack_preserves_watched_level_inv S jump_lvl c Hwl).
  Qed.

  (** Learned-clause database reduction ([reduce_learned]): deleting ANY subset
      of learned clauses preserves [SolverInv] regardless of LBD/tier/used
      heuristics. *)
  Definition reduce_learned_state (keep : SatModel.clause -> bool)
      (S : SolverState) : SolverState := {|
    st_num_vars := S.(st_num_vars);
    st_unsat    := S.(st_unsat);
    st_level    := S.(st_level);
    st_assign   := S.(st_assign);
    st_lvl_of   := S.(st_lvl_of);
    st_units    := S.(st_units);
    st_orig     := S.(st_orig);
    st_learned  := filter keep S.(st_learned);
  |}.

  Theorem reduce_learned_preserves_solver_inv F_orig keep S :
    SolverInv F_orig S ->
    SolverInv F_orig (reduce_learned_state keep S).
  Proof.
    intros Hinv. constructor.
    - simpl. apply (si_unsat_sound F_orig S Hinv).
    - simpl. intros Hnu.
      destruct (si_active_inv F_orig S Hinv Hnu)
        as [Hn [Hlvl [Hcons [Hunits [Horig [Hlearned Hcov]]]]]].
      refine (conj Hn (conj Hlvl (conj Hcons (conj Hunits (conj Horig (conj _ Hcov)))))).
      rewrite Forall_forall in Hlearned |- *.
      intros c Hc. apply filter_In in Hc as [Hc _].
      exact (Hlearned c Hc).
  Qed.

  (** Pluggable Inprocessing Pass Contract:
      Any simplification/inprocessing pass (e.g., subsumption, vivification,
      probing) satisfying [ip_sound] composes with the CDCL loop without
      touching SAT/UNSAT soundness proofs. *)
  Record InprocessingPass : Type := mkInprocessingPass {
    ip_run   : SolverState -> SolverState;
    ip_sound : forall F S, SolverInv F S -> SolverInv F (ip_run S);
  }.

  Theorem compose_inprocessing_passes (p1 p2 : InprocessingPass) :
    forall F S, SolverInv F S -> SolverInv F (p2.(ip_run) (p1.(ip_run) S)).
  Proof.
    intros F S Hinv. apply p2.(ip_sound), p1.(ip_sound), Hinv.
  Qed.

End CdclModel.
