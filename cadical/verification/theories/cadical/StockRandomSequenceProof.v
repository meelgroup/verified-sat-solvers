From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockQueueSearchProof StockQueueCallerProof StockScoreRemovalProof
  StockScoreSelectorProof StockDecisionDispatchProof StockSatisfiedProof.

Open Scope Z_scope.

Definition stock_random_assumption_depth :=
  Eexplicit_cast cast_style.c Tint
    (Ecast (Cnoop Tint) (Ecast (Cintegral Tint) (stock_int_vector_field_size "assumptions"))).
Definition stock_random_required_depth :=
  Ebinop Badd stock_random_assumption_depth (stock_constraint_present_as Tint) Tint.
Definition stock_random_too_deep :=
  Ebinop Bgt (stock_satisfied_int_field "level") stock_random_required_depth Tbool.
Definition stock_random_inactive :=
  Eunop Unot (Ecast Cint2bool (Ecast Cl2r
    (Emember true stock_decision_this (field_name.Id "randomized_deciding") false Tulonglong))) Tbool.
Definition stock_start_random_name : obj_name := "CaDiCaL::Internal::start_random_sequence()"%cpp_name.
Definition stock_start_random_call :=
  Sexpr (Emember_call true
    (inl (stock_start_random_name, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [])))
    stock_decision_this []).
Definition stock_random_delay :=
  Sif None None stock_random_too_deep
    (Sseq [stock_evsids_release_log; Sreturn (Some (Eint 0 Tint))]) Sskip.
Definition stock_random_sequence_branch :=
  Sif None None stock_random_inactive (Sseq [stock_random_delay; stock_start_random_call]) Sskip.
Definition stock_random_after_sequence := tl stock_random_decision_after_satisfied.

Lemma stock_random_sequence_in_tu :
  stock_random_decision_after_satisfied =
    (stock_random_sequence_branch :: stock_random_after_sequence).
Proof. vm_compute. reflexivity. Qed.

Section SequenceTests.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_random_remainingR (this : ptr) q remaining : mpred :=
    (this ,, @o_field σ (Field stock_internal_class (field_name.Id "randomized_deciding")) |->
      primR Tulonglong q$m (Vint remaining))%I.

  Lemma wp_stock_random_inactive ρ (this : ptr) qo qr remaining K :
    _this ρ = this ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let R := stock_random_remainingR this qr remaining in
    O ** R ** (O -* R -* K (Vbool (Z.eqb remaining 0)) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ stock_random_inactive K.
  Proof.
    intros Hthis O R. iIntros "(HO & HR & HK)".
    unfold stock_random_inactive, stock_decision_this.
    iApply wp_operand_unop. iApply wp_operand_cast_int2bool.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_internal_class this qo false
      with "[$HO HR HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tulonglong _) with "HR") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vint remaining). iSplit.
    - iExists (cQp.mk false qr). iFrame "HR".
    - iExists (Vbool (Z.eqb remaining 0)). iSplitR.
      + iPureIntro.
        replace (Z.eqb remaining 0) with (negb (bool_decide (remaining <> 0))).
        * apply eval_not_bool.
        * destruct (Z.eqb_spec remaining 0); [rewrite bool_decide_false|rewrite bool_decide_true]; intuition.
      + iApply ("HK" with "HO HR").
  Qed.

  Local Lemma wp_stock_random_assumption_depth ρ (this buffer : ptr) qo qv qb qe count K :
    _this ρ = this -> is_Some (size_of σ Tint) -> 0 <= count <= 2147483647 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let A := stock_int_vector_fieldR this buffer "assumptions" qv qb qe count in
    denoteModule stock_decision_tu ** O ** A **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* O -* A -* K (Vint count) ft)
    |-- wp_operand stock_decision_tu ρ stock_random_assumption_depth K.
  Proof.
    intros Hthis Hsize Hcount O A. iIntros "(#Hmod & HO & HA & HK)".
    unfold stock_random_assumption_depth.
    iApply wp_operand_explicit_cast. iApply wp_operand_cast_noop. iApply wp_operand_cast_integral.
    iApply (wp_stock_int_vector_field_size with "[$Hmod $HO $HA HK]");
      [exact Hthis|exact Hsize|lia|].
    iIntros (ft Hft) "HO HA". iExists (Vint count). iSplitR.
    - iPureIntro. unfold conv_int. split.
      + rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia.
      + split; [apply int_bound_has_type; unfold int_bound; lia|reflexivity].
    - iSplitR.
      + rewrite has_type_nonptr //. iPureIntro. apply int_bound_has_type. unfold int_bound. lia.
      + iApply ("HK" with "[%] HO HA"); exact Hft.
  Qed.

  Theorem wp_stock_random_too_deep ρ (this assumptions constraint : ptr)
      qo qlevel qa qab qae qc qcb qce level nassumptions nconstraint K :
    _this ρ = this -> is_Some (size_of σ Tint) -> int_bound level ->
    0 <= nassumptions -> 0 <= nconstraint <= 9223372036854775807 ->
    let bit := if Z.eqb nconstraint 0 then 0 else 1 in
    nassumptions + bit <= 2147483647 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let L := stock_satisfied_intR this "level" qlevel level in
    let A := stock_int_vector_fieldR this assumptions "assumptions" qa qab qae nassumptions in
    let C := stock_int_vector_fieldR this constraint "constraint" qc qcb qce nconstraint in
    let P := (denoteModule stock_decision_tu ** O ** L ** A ** C)%I in
    P ** (Forall ft, [| ft_nop stock_decision_tu ft |] -* P -*
      K (Vbool (bool_decide (level > nassumptions + bit))) ft)
    |-- wp_operand stock_decision_tu ρ stock_random_too_deep K.
  Proof.
    intros Hthis Hsize Hlevel Hassumptions Hconstraint bit Hsum O L A C P.
    assert (Hbit : 0 <= bit <= 1) by (unfold bit; destruct (Z.eqb nconstraint 0); lia).
    assert (Htyped : forall z, 0 <= z <= 2147483647 -> has_type_prop (Vint z) Tint).
    { intros z Hz. apply int_bound_has_type. unfold int_bound. lia. }
    unfold stock_random_too_deep.
    iApply (wp_stock_heap_unsigned_binop _ Bgt _ _ level (nassumptions + bit) Tint _ _ P);
      [reflexivity|reflexivity|eexists; split; reflexivity| | |].
    - eapply eval_gt; [typeclasses eauto|constructor|apply int_bound_has_type; exact Hlevel|apply Htyped; lia].
    - intros K_e. unfold P. iIntros "((#Hmod & HO & HL & HA & HC) & HK)".
      unfold stock_satisfied_int_field, stock_decision_this.
      iApply (wp_op_field_int stock_decision_tu ρ stock_internal_class "level" false
        this qlevel qo level with "[$HL $HO HA HC HK]"); [exact Hthis|].
      iIntros "HL HO". iApply ("HK" with "[] [$Hmod $HO $HL $HA $HC]").
      iPureIntro. apply ft_nop_id.
    - intros K_e. unfold stock_random_required_depth.
      iApply (wp_stock_heap_unsigned_binop _ Badd _ _ nassumptions bit Tint _ (Vint (nassumptions + bit)) P);
        [reflexivity|reflexivity|eexists; split; reflexivity| | |].
      + eapply eval_add; [apply Htyped; lia|apply Htyped; lia|reflexivity|apply Htyped; lia].
      + intros K_a. unfold P. iIntros "((#Hmod & HO & HL & HA & HC) & HK)".
        iApply (wp_stock_random_assumption_depth with "[$Hmod $HO $HA HL HC HK]");
          [exact Hthis|exact Hsize|lia|].
        iIntros (ft Hft) "HO HA". iApply ("HK" with "[%] [$Hmod $HO $HL $HA $HC]"); exact Hft.
      + intros K_c. unfold P. iIntros "((#Hmod & HO & HL & HA & HC) & HK)".
        iApply (wp_stock_constraint_present_as Tint with "[$Hmod $HO $HC HL HA HK]");
          [now right|exact Hthis|exact Hsize|exact Hconstraint|].
        iIntros (ft Hft) "HO HC". iApply ("HK" with "[%] [$Hmod $HO $HL $HA $HC]"); exact Hft.
  Qed.
End SequenceTests.

Definition stock_start_random_body : list Stmt :=
  match stock_decision_tu.(symbols) !! stock_start_random_name with
  | Some (Omethod method) =>
    match method.(m_body) with
    | Some (UserDefined (Sseq body)) => body
    | _ => []
    end
  | _ => []
  end.
Definition stock_start_random_ast : Method :=
  Build_Method Tvoid stock_internal_class QM [] CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq stock_start_random_body))).

Lemma stock_start_random_in_tu :
  stock_decision_tu.(symbols) !! stock_start_random_name = Some (Omethod stock_start_random_ast).
Proof. vm_compute. reflexivity. Qed.

Section SequenceControl.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_random_delay_stmt ρ (taken : bool) rest (P : mpred) (K : Kpred) :
    get_return_type ρ = Tint ->
    (forall K_test, P ** (Forall ft, [| ft_nop stock_decision_tu ft |] -* P -* K_test (Vbool taken) ft)
      |-- wp_operand stock_decision_tu ρ stock_random_too_deep K_test) ->
    P ** (P -* if taken then
      Forall (rp : ptr), rp |-> primR Tint 1$m (Vint 0) -* K (ReturnVal rp)
      else wp_block stock_decision_tu ρ rest K)%I
    |-- wp_block stock_decision_tu ρ (stock_random_delay :: rest) K.
  Proof.
    intros Hret Htest.
    set (Pre := (P ** (P -* if taken then
      Forall (rp : ptr), rp |-> primR Tint 1$m (Vint 0) -* K (ReturnVal rp)
      else wp_block stock_decision_tu ρ rest K))%I).
    unfold stock_random_delay.
    iApply (wp_block_if stock_decision_tu ρ _ _ _ rest K taken Pre Pre).
    - intros K_test. iIntros "((HP & HF) & HK)".
      iApply (Htest with "[$HP HF HK]"). iIntros (ft Hft) "HP".
      iApply ("HK" with "[%] [$HP $HF]"); exact Hft.
    - intros ->. iIntros "(HP & HF)". iApply wp_seq.
      rewrite wp_block_unfold. iModIntro. iNext. iModIntro.
      iApply wp_stock_evsids_release_log. simpl.
      iApply (wp_block_return_int stock_decision_tu _ _ [] _ 0 (P ** (P -*
        Forall (rp : ptr), rp |-> primR Tint 1$m (Vint 0) -* K (ReturnVal rp)))%I);
        [exact Hret|reflexivity| |iFrame].
      intros K_ret. iIntros "((HP & HF) & HK)".
      iApply (wp_op_int _ _ 0); [exact int_bound_0|].
      iApply ("HK" with "[] [HP HF]").
      + iPureIntro. apply ft_nop_id.
      + iIntros (rp) "Hret". rewrite /Kseq /Kseq_inner /=.
        iModIntro. iApply ("HF" with "HP Hret").
    - intros ->. iApply wp_skip_seq. iIntros "[HP HF]". iApply ("HF" with "HP").
  Qed.

  Local Lemma wp_stock_start_random_stmt ρ (this : ptr) q (Before After : mpred) rest (K : Kpred) :
    _this ρ = this ->
    let O := (this |-> structR stock_internal_class q$m)%I in
    (O ** Before |-- wp_method stock_decision_tu stock_start_random_ast [this]
      (fun rp => (rp |-> primR Tvoid 1$m Vvoid ** After)%I)) ->
    denoteModule stock_decision_tu ** O ** Before **
    (After -* wp_block stock_decision_tu ρ rest K)
    |-- wp_block stock_decision_tu ρ (stock_start_random_call :: rest) K.
  Proof.
    intros Hthis O Hstart. iIntros "(#Hmod & HO & Hbefore & HK)".
    rewrite (wp_block_unfold stock_decision_tu ρ (stock_start_random_call :: rest) K).
    iModIntro. iNext. iModIntro.
    unfold stock_start_random_call. iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of type_of is_value_type].
    iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    unfold stock_decision_this.
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_internal_class this q false
      with "[$HO Hbefore HK]"); [exact Hthis|].
    iIntros "HO". unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_decision_tu stock_start_random_name stock_start_random_ast
      stock_internal_class Tvoid [] [this] with "[$Hmod HO Hbefore HK]");
      [exact stock_start_random_in_tu|reflexivity|eexists; reflexivity|].
    iApply (wp_method_frame _ _ _ _ (fun rp => (rp |-> primR Tvoid 1$m Vvoid ** After)%I)
      with "[HK] [HO Hbefore]"); [reflexivity| |iApply (Hstart with "[$HO $Hbefore]")].
    iIntros (rp) "[Hret Hafter]". iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists Vvoid. iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    iApply (ft_nop_seq _ _ _ (ft_nop_id stock_decision_tu) (ft_nop_id stock_decision_tu)).
    iApply wp_block_fupd_mono. iApply ("HK" with "Hafter").
  Qed.

  (** The active path skips the start method. The inactive path tests depth
      and starts a sequence only when the depth is within the stock limit. *)
  Theorem wp_stock_random_sequence_branch ρ (this assumptions constraint : ptr)
      qo qr qlevel qa qab qae qc qcb qce remaining level nassumptions nconstraint
      (Extra After : mpred) (Q : ptr -> epred) :
    _this ρ = this -> get_return_type ρ = Tint -> is_Some (size_of σ Tint) -> int_bound level ->
    0 <= nassumptions -> 0 <= nconstraint <= 9223372036854775807 ->
    let bit := if Z.eqb nconstraint 0 then 0 else 1 in
    nassumptions + bit <= 2147483647 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let R := stock_random_remainingR this qr remaining in
    let L := stock_satisfied_intR this "level" qlevel level in
    let A := stock_int_vector_fieldR this assumptions "assumptions" qa qab qae nassumptions in
    let C := stock_int_vector_fieldR this constraint "constraint" qc qcb qce nconstraint in
    let Before := (R ** L ** A ** C ** Extra)%I in
    let State := (denoteModule stock_decision_tu ** O ** Before)%I in
    let deep := bool_decide (level > nassumptions + bit) in
    (remaining = 0 -> deep = false -> O ** Before
      |-- wp_method stock_decision_tu stock_start_random_ast [this]
        (fun rp => (rp |-> primR Tvoid 1$m Vvoid ** After)%I)) ->
    State ** (if Z.eqb remaining 0 then
      if deep then State -* Forall (rp : ptr), rp |-> primR Tint 1$m (Vint 0) -* Q rp
      else After -* wp_block stock_decision_tu ρ stock_random_after_sequence (Kmeth Q)
      else State -* wp_block stock_decision_tu ρ stock_random_after_sequence (Kmeth Q))%I
    |-- wp_block stock_decision_tu ρ stock_random_decision_after_satisfied (Kmeth Q).
  Proof.
    intros Hthis Hret Hsize Hlevel Hassumptions Hconstraint bit Hsum O R L A C Before State deep Hstart.
    rewrite stock_random_sequence_in_tu. unfold stock_random_sequence_branch.
    set (Post := (if Z.eqb remaining 0 then
      if deep then State -* Forall (rp : ptr), rp |-> primR Tint 1$m (Vint 0) -* Q rp
      else After -* wp_block stock_decision_tu ρ stock_random_after_sequence (Kmeth Q)
      else State -* wp_block stock_decision_tu ρ stock_random_after_sequence (Kmeth Q))%I).
    set (P := (State ** Post)%I).
    iApply (wp_block_if stock_decision_tu ρ _ _ _ _ _ (Z.eqb remaining 0) P P).
    - intros K_test. unfold P, State, Before.
      iIntros "(((#Hmod & HO & HR & HL & HA & HC & HE) & HF) & HK)".
      iApply (wp_stock_random_inactive with "[$HO $HR HL HA HC HE HF HK]"); [exact Hthis|].
      iIntros "HO HR". iApply ("HK" with "[] [HO HR HL HA HC HE HF]").
      + iPureIntro. apply ft_nop_id.
      + iFrame "#∗".
    - intros Hinactive. iIntros "(Hstate & HF)". iEval (unfold Post; rewrite Hinactive) in "HF".
      iApply wp_seq.
      iApply (wp_stock_random_delay_stmt _ deep _ State with "[$Hstate HF]"); [exact Hret| |].
      { intros K_test. unfold State, Before.
        iIntros "((#Hmod & HO & HR & HL & HA & HC & HE) & HK)".
        iApply (wp_stock_random_too_deep with "[$Hmod $HO $HL $HA $HC HR HE HK]");
          [exact Hthis|exact Hsize|exact Hlevel|exact Hassumptions|exact Hconstraint|exact Hsum|].
        iIntros (ft Hft) "(_ & HO & HL & HA & HC)".
        iApply ("HK" with "[%] [$Hmod $HO $HR $HL $HA $HC $HE]"); exact Hft. }
      iIntros "Hstate". destruct deep eqn:Hdeep.
      + iIntros (rp) "Hret". rewrite /Kseq /Kseq_inner /=.
        iApply Kmeth_val_ret. iApply ("HF" with "Hstate Hret").
      + iDestruct "Hstate" as "(#Hmod & HO & Hbefore)".
        iApply (wp_stock_start_random_stmt ρ this qo Before After with "[$Hmod $HO $Hbefore HF]");
          [exact Hthis| |].
        { apply Hstart; [now apply Z.eqb_eq|reflexivity]. }
        iIntros "Hafter". iApply wp_block_nil. simpl.
        iApply ("HF" with "Hafter").
    - intros Hactive. iApply wp_skip_seq. iIntros "(Hstate & HF)".
      iEval (unfold Post; rewrite Hactive) in "HF". iApply ("HF" with "Hstate").
  Qed.
End SequenceControl.

Definition stock_random_stats_cell member :=
  Emember false
    (Emember true stock_decision_this (field_name.Id "stats") false (Tnamed stock_satisfied_stats_class))
    (field_name.Id member) false Tlonglong.
Definition stock_phase_cell := stock_random_stats_cell "decision_random_phase".
Definition stock_phase_increment := Ecast Cl2r (Epreinc stock_phase_cell Tlonglong).
Definition stock_phase_count_init := Ecast (Cintegral (Tconst Tulonglong)) stock_phase_increment.
Definition stock_phase_count_decl := Sdecl [Dvar "count" (Tconst Tulonglong) (Some stock_phase_count_init)].

Lemma stock_phase_count_in_tu :
  nth_error stock_start_random_body 4 = Some stock_phase_count_decl.
Proof. vm_compute. reflexivity. Qed.

Section SequencePhaseCount.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_random_phaseR (this : ptr) qs qphase old :=
    stock_internal_nested_longR this "stats" "decision_random_phase" stock_satisfied_stats_class qs qphase old.

  Local Definition stock_phase_stats_address (this : ptr) :=
    this ,, @o_field σ (Field stock_internal_class (field_name.Id "stats")).
  Local Definition stock_random_stats_address (this : ptr) member :=
    stock_phase_stats_address this ,,
    @o_field σ (Field stock_satisfied_stats_class (field_name.Id member)).

  Local Lemma wp_stock_random_stats_cell ρ (this : ptr) member qo qs old K :
    _this ρ = this ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let S := (stock_phase_stats_address this |-> structR stock_satisfied_stats_class qs$m)%I in
    let M := (stock_random_stats_address this member |-> primR Tlonglong 1$m (Vint old))%I in
    O ** S ** M ** (O -* S -* M -* K (stock_random_stats_address this member) FreeTemps.id)
    |-- wp_lval stock_decision_tu ρ (stock_random_stats_cell member) K.
  Proof.
    intros Hthis O S M. iIntros "(HO & HS & HM & HK)".
    unfold stock_random_stats_cell, stock_decision_this.
    iApply wp_lval_member; [reflexivity|]. cbn [read_arrow].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_internal_class this qo false
      with "[$HO HS HM HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers].
    iDestruct (structR_reference_to with "HS") as "#Hstats".
    iSplitR; [iExact "Hstats"|].
    iDestruct (observe (reference_to Tlonglong _) with "HM") as "#Hphase".
    iSplitR; [iExact "Hphase"|].
    iApply ("HK" with "HO HS HM").
  Qed.

  Lemma wp_stock_random_stats_preinc ρ (this : ptr) member qo qs old K :
    _this ρ = this -> 0 <= old < 9223372036854775807 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let P value := stock_internal_nested_longR this "stats" member stock_satisfied_stats_class qs 1 value in
    O ** P old ** (O -* P (old + 1) -* K (stock_random_stats_address this member) FreeTemps.id)
    |-- wp_lval stock_decision_tu ρ (Epreinc (stock_random_stats_cell member) Tlonglong) K.
  Proof.
    intros Hthis Hold O P. iIntros "(HO & (HS & HM) & HK)".
    iApply wp_lval_preinc. unfold pre_op.
    iApply (wp_stock_random_stats_cell with "[$HO $HS $HM HK]"); [exact Hthis|].
    iIntros "HO HS HM".
    iExists (Vint old), (Vint (old + 1)). iSplit.
    - iSplit; [|done].
      unfold inc_dec_op. cbn [type_of erase_qualifiers is_arithmetic promote_integral].
      iExists (Vint old), (Vint (old + 1)). iSplit.
      { iPureIntro. apply stock_conv_longlong; [reflexivity|lia]. }
      iSplit.
      { iLeft. iPureIntro. eapply eval_add; try reflexivity; apply stock_longlong_type; lia. }
      iPureIntro. apply stock_conv_longlong; [reflexivity|lia].
    - iFrame "HM". iIntros "HM". iApply ("HK" with "HO [$HS $HM]").
  Qed.

  Local Lemma wp_stock_phase_increment ρ (this : ptr) qo qs old K :
    _this ρ = this -> 0 <= old < 9223372036854775807 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    O ** stock_random_phaseR this qs 1 old **
    (O -* stock_random_phaseR this qs 1 (old + 1) -* K (Vint (old + 1)) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ stock_phase_increment K.
  Proof.
    intros Hthis Hold O. iIntros "(HO & Hphase & HK)".
    unfold stock_phase_increment, stock_phase_cell.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_random_stats_preinc with "[$HO $Hphase HK]"); [exact Hthis|exact Hold|].
    iIntros "HO [HS HM]".
    iExists (Vint (old + 1)). iSplit.
    - iExists (cQp.mk false 1). iFrame "HM".
    - iApply ("HK" with "HO [$HS $HM]").
  Qed.

  Theorem wp_stock_phase_count_init ρ (this : ptr) qo qs old K :
    _this ρ = this -> 0 <= old < 9223372036854775807 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    O ** stock_random_phaseR this qs 1 old **
    (O -* stock_random_phaseR this qs 1 (old + 1) -* K (Vint (old + 1)) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ stock_phase_count_init K.
  Proof.
    intros Hthis Hold O. iIntros "(HO & Hphase & HK)".
    unfold stock_phase_count_init. iApply wp_operand_cast_integral.
    iApply (wp_stock_phase_increment with "[$HO $Hphase HK]"); [exact Hthis|exact Hold|].
    iIntros "HO Hphase". iExists (Vint (old + 1)). iSplitR.
    - iPureIntro. unfold conv_int. split; [apply stock_longlong_type; lia|].
      cbn [representation_type erase_qualifiers]. unfold to_unsigned.
      f_equal. symmetry. apply Z.mod_small. cbn. lia.
    - iApply ("HK" with "HO Hphase").
  Qed.
End SequencePhaseCount.

Section PhaseDeclaration.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_phase_count_decl ρ (this : ptr) qo qs old rest (K : Kpred) :
    _this ρ = this -> 0 <= old < 9223372036854775807 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    O ** stock_random_phaseR this qs 1 old **
    (Forall (pa : ptr), O -* stock_random_phaseR this qs 1 (old + 1) -*
      pa |-> primR Tulonglong 1$c (Vint (old + 1)) -*
      wp_block stock_decision_tu (Rbind "count" pa ρ) rest
        (Kfree stock_decision_tu
          (FreeTemps.id >*> FreeTemps.delete (Some "count"%pstring) (Tconst Tulonglong) pa)%free K))
    |-- wp_block stock_decision_tu ρ (stock_phase_count_decl :: rest) K.
  Proof.
    intros Hthis Hold O. iIntros "(HO & Hphase & HK)".
    rewrite (wp_block_unfold stock_decision_tu ρ (stock_phase_count_decl :: rest) K).
    unfold stock_phase_count_decl. rewrite wp_decls_eq /=.
    iModIntro. iNext. iIntros (pa).
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    iApply (wp_stock_phase_count_init with "[$HO $Hphase HK]"); [exact Hthis|exact Hold|].
    iIntros "HO Hphase Hcount".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hcount".
    iApply (ft_nop_id stock_decision_tu). do 2 iModIntro. iNext. iModIntro.
    iApply ("HK" with "HO Hphase Hcount").
  Qed.
End PhaseDeclaration.

Definition stock_start_random_disabled :=
  Sif None None (stock_random_option_off "randec") (Sreturn None) Sskip.
Definition stock_start_random_after_count := skipn 5 stock_start_random_body.

Lemma stock_start_random_prefix_in_tu :
  stock_start_random_body = (stock_start_random_disabled :: release_assert :: release_assert ::
    release_assert :: stock_phase_count_decl :: stock_start_random_after_count).
Proof. vm_compute. reflexivity. Qed.

Section StartPrefix.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_start_random_prefix (this : ptr) qo qopts qrand qs flag old (Q : ptr -> epred) :
    0 <= old < 9223372036854775807 ->
    let ρ := Remp (Some this) None Tvoid in
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let F := stock_random_flagR this qopts qrand "randec" flag in
    let Phase n := stock_random_phaseR this qs 1 n in
    let Count pa := (pa |-> primR Tulonglong 1$c (Vint (old + 1)))%I in
    let P := (O ** F ** Phase old)%I in
    P ** (if Z.eqb flag 0 then
      Forall (rp : ptr), P -* rp |-> primR Tvoid 1$m Vvoid -* Q rp
      else Forall (pa : ptr), O -* F -* Phase (old + 1) -* Count pa -*
        wp_block stock_decision_tu (Rbind "count" pa ρ) stock_start_random_after_count
          (Kfree stock_decision_tu
            (FreeTemps.id >*> FreeTemps.delete (Some "count"%pstring) (Tconst Tulonglong) pa)%free (Kmeth Q)))%I
    |-- wp_method stock_decision_tu stock_start_random_ast [this] Q.
  Proof.
    intros Hold ρ O F Phase Count P.
    set (Post := (if Z.eqb flag 0 then
      Forall (rp : ptr), P -* rp |-> primR Tvoid 1$m Vvoid -* Q rp
      else Forall (pa : ptr), O -* F -* Phase (old + 1) -* Count pa -*
        wp_block stock_decision_tu (Rbind "count" pa ρ) stock_start_random_after_count
          (Kfree stock_decision_tu
            (FreeTemps.id >*> FreeTemps.delete (Some "count"%pstring) (Tconst Tulonglong) pa)%free (Kmeth Q)))%I).
    set (Pre := (P ** Post)%I).
    iIntros "HP".
    iApply wp_method_intro. unfold stock_start_random_ast. cbn [m_body m_params bind_vars].
    iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [HP]"); [iIntros (rt); iApply Kmeth_to_Kcleanup|].
    rewrite stock_start_random_prefix_in_tu. unfold stock_start_random_disabled.
    iApply (wp_block_if stock_decision_tu _ _ _ _ _ _ (Z.eqb flag 0) Pre Pre);
      [| | |iExact "HP"].
    - intros K. unfold Pre, P. iIntros "(((HO & HF & Hphase) & HQ) & HK)".
      iApply (wp_stock_random_option_off with "[$HO $HF Hphase HQ HK]"); [reflexivity|].
      iIntros "HO HF". iApply ("HK" with "[] [HO HF Hphase HQ]").
      + iPureIntro. apply ft_nop_id.
      + iFrame.
    - intros Hdisabled. iIntros "[HP HQ]".
      iEval (unfold Post; rewrite Hdisabled) in "HQ".
      iApply wp_return_void; [reflexivity|].
      iNext. rewrite /Kseq /Kseq_inner /=.
      iApply (Kmeth_void_ret Q P). iFrame.
    - intros Henabled. iApply wp_skip_seq. iIntros "((HO & HF & Hphase) & HQ)".
      iEval (unfold Post; rewrite Henabled) in "HQ".
      do 3 iApply wp_stock_release_assert.
      iApply (wp_stock_phase_count_decl with "[$HO $Hphase HF HQ]"); [reflexivity|exact Hold|].
      iIntros (pa) "HO Hphase Hcount".
      iApply ("HQ" with "HO HF Hphase Hcount").
  Qed.
End StartPrefix.
