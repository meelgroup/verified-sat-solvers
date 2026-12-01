From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From CaDiCaLVerif.ast Require Import cadical_stock_queue_caller_cpp.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockQueueCallerProof StockQueueSearchProof StockScoreHeapProof StockScoreRemovalProof StockScoreSelectorProof StockDecisionDispatchProof.

Open Scope Z_scope.

Definition stock_int_vector_class : globname :=
  Ninst "std::__1::vector"%cpp_name
    [Atype Tint; Atype (Tnamed (Ninst "std::__1::allocator"%cpp_name [Atype Tint]))].
Definition stock_int_vector_size_name : obj_name :=
  Nscoped stock_int_vector_class (Nfunction function_qualifiers.Nc "size" []).
Definition stock_int_vector_size_ast := stock_libcpp_vector_size_ast stock_int_vector_class Tint.

Lemma stock_int_vector_size_in_tu :
  stock_decision_tu.(symbols) !! stock_int_vector_size_name = Some (Omethod stock_int_vector_size_ast).
Proof. vm_compute. reflexivity. Qed.

Definition stock_variable_tu := cadical_stock_queue_caller_cpp.Variables.source.
Definition stock_check_var_stats_name : obj_name := "CaDiCaL::Internal::check_var_stats()"%cpp_name.
Definition stock_check_var_stats_ast : Method :=
  Build_Method Tvoid stock_internal_class QM [] CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq []))).

Lemma stock_check_var_stats_in_tu :
  stock_variable_tu.(symbols) !! stock_check_var_stats_name = Some (Omethod stock_check_var_stats_ast).
Proof. vm_compute. reflexivity. Qed.

Definition stock_check_var_stats_call :=
  Sexpr (Emember_call true
    (inl (stock_check_var_stats_name, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [])))
    stock_decision_this []).

Definition stock_satisfied_name : obj_name := "CaDiCaL::Internal::satisfied()"%cpp_name.
Definition stock_satisfied_checks : list Stmt :=
  match stock_decision_tu.(symbols) !! stock_satisfied_name with
  | Some (Omethod method) =>
    match method.(m_body) with
    | Some (UserDefined (Sseq (_ :: _ :: checks))) => checks
    | _ => []
    end
  | _ => []
  end.
Definition stock_satisfied_ast : Method :=
  Build_Method Tbool stock_internal_class QM [] CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq (stock_check_var_stats_call :: stock_evsids_release_log :: stock_satisfied_checks)))).

Lemma stock_satisfied_in_tu :
  stock_decision_tu.(symbols) !! stock_satisfied_name = Some (Omethod stock_satisfied_ast).
Proof. vm_compute. reflexivity. Qed.

Section Satisfied.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_int_vector_extentR :=
    stock_libcpp_vector_extentR stock_int_vector_class Tint.

  Lemma wp_stock_int_vector_size (vec buffer : ptr) qs qb qe count Q :
    is_Some (size_of σ Tint) -> 0 <= count <= 9223372036854775807 ->
    stock_int_vector_extentR vec buffer qs qb qe count **
    (Forall (rp : ptr), stock_int_vector_extentR vec buffer qs qb qe count -*
      rp |-> primR Tulong 1$m (Vint count) -* Q rp)
    |-- wp_method stock_decision_tu stock_int_vector_size_ast [vec] Q.
  Proof. apply wp_stock_libcpp_vector_size; reflexivity. Qed.

  Lemma wp_stock_check_var_stats (this : ptr) (Q : ptr -> epred) :
    (Forall (rp : ptr), rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_variable_tu stock_check_var_stats_ast [this] Q.
  Proof.
    iIntros "HQ". iApply wp_method_intro.
    unfold stock_check_var_stats_ast. cbn. iNext. iApply wp_seq.
    iApply wp_block_nil. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iIntros (rp) "Hret". iNext. iApply ("HQ" with "Hret").
  Qed.

  Lemma wp_stock_check_var_stats_stmt ρ (this : ptr) q ss (K : Kpred) :
    _this ρ = this ->
    let O := (this |-> structR stock_internal_class q$m)%I in
    denoteModule stock_variable_tu ** O ** (O -* wp_block stock_decision_tu ρ ss K)
    |-- wp_block stock_decision_tu ρ (stock_check_var_stats_call :: ss) K.
  Proof.
    intros Hthis O. iIntros "(#Hmod & HO & HK)".
    rewrite (wp_block_unfold stock_decision_tu ρ (stock_check_var_stats_call :: ss) K).
    iModIntro. iNext. iModIntro. unfold stock_check_var_stats_call. iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of type_of is_value_type].
    iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    unfold stock_decision_this.
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_internal_class this q false
      with "[$HO HK]"); [exact Hthis|].
    iIntros "HO". unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_variable_tu stock_check_var_stats_name stock_check_var_stats_ast
      stock_internal_class Tvoid [] [this] with "[$Hmod HO HK]");
      [exact stock_check_var_stats_in_tu|reflexivity|eexists; reflexivity|].
    iApply wp_stock_check_var_stats.
    iIntros (rp) "Hret". iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists Vvoid. iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    iApply (ft_nop_seq _ _ _ (ft_nop_id stock_decision_tu) (ft_nop_id stock_decision_tu)).
    iApply wp_block_fupd_mono. iApply ("HK" with "HO").
  Qed.

  Theorem wp_stock_satisfied_prefix (this : ptr) q (Q : ptr -> epred) :
    let O := (this |-> structR stock_internal_class q$m)%I in
    let ρ := Remp (Some this) None Tbool in
    denoteModule stock_variable_tu ** O **
    (O -* wp_block stock_decision_tu ρ stock_satisfied_checks (Kmeth Q))
    |-- wp_method stock_decision_tu stock_satisfied_ast [this] Q.
  Proof.
    intros O ρ. iIntros "(#Hmod & HO & HK)".
    iApply wp_method_intro. unfold stock_satisfied_ast. cbn [m_body m_params bind_vars]. iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [HO HK]"); [iIntros (rt); iApply Kmeth_to_Kcleanup|].
    iApply (wp_stock_check_var_stats_stmt with "[$Hmod $HO HK]"); [reflexivity|].
    iIntros "HO". rewrite (wp_block_unfold stock_decision_tu ρ (stock_evsids_release_log :: stock_satisfied_checks) (Kmeth Q)).
    iModIntro. iNext. iModIntro.
    iApply wp_stock_evsids_release_log.
    iApply wp_block_fupd_mono. iApply ("HK" with "HO").
  Qed.
End Satisfied.

Definition stock_int_vector_field (field : ident) :=
  Ecast (Cnoop (Tref (Tconst (Tnamed stock_int_vector_class))))
    (Emember true stock_decision_this (field_name.Id field) false (Tnamed stock_int_vector_class)).
Definition stock_int_vector_field_size field :=
  stock_libcpp_vector_size_call stock_int_vector_class (stock_int_vector_field field).

Section VectorFields.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_int_vector_fieldR (this buffer : ptr) field qv qb qe count :=
    stock_int_vector_extentR
      (this ,, @o_field σ (Field stock_internal_class (field_name.Id field))) buffer qv qb qe count.

  Lemma wp_stock_int_vector_field_size ρ (this buffer : ptr) field qo qv qb qe count K :
    _this ρ = this -> is_Some (size_of σ Tint) -> 0 <= count <= 9223372036854775807 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let V := stock_int_vector_fieldR this buffer field qv qb qe count in
    denoteModule stock_decision_tu ** O ** V **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* O -* V -* K (Vint count) ft)
    |-- wp_operand stock_decision_tu ρ (stock_int_vector_field_size field) K.
  Proof.
    intros Hthis Hsize Hcount O V.
    iIntros "(#Hmod & HO & HV & HK)".
    unfold stock_int_vector_field_size.
    iApply (wp_stock_libcpp_vector_size_call stock_int_vector_class Tint ρ (stock_int_vector_field field)
      _ buffer qv qb qe count O with "[$Hmod $HO $HV $HK]");
      [reflexivity|exact stock_int_vector_size_in_tu|reflexivity|exact Hsize|exact Hcount|].
    intros K_o. iIntros "(HO & HV & HK)".
    cbn [read_arrow]. iApply wp_glval_lval; [reflexivity|].
    unfold stock_int_vector_field. iApply wp_lval_cast_noop.
    iApply wp_glval_lval; [reflexivity|].
    unfold stock_decision_this. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_internal_class this qo false
      with "[$HO HV HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers].
    iEval (unfold stock_libcpp_vector_extentR, indexed_bufferR; rewrite !_at_sep) in "HV".
    iDestruct "HV" as "([HV Hbegin] & Hend)".
    iDestruct (structR_reference_to with "HV") as "#Href".
    iSplitR; [iExact "Href"|].
    iSplitR; [rewrite (reference_to_erase (Tconst (Tnamed stock_int_vector_class))); iExact "Href"|].
    iApply ("HK" with "HO [HV Hbegin Hend]").
    unfold stock_libcpp_vector_extentR, indexed_bufferR. rewrite !_at_sep. iFrame.
  Qed.
End VectorFields.

Definition stock_satisfied_ulong_field (field : ident) :=
  Ecast Cl2r (Emember true stock_decision_this (field_name.Id field) false Tulong).
Definition stock_satisfied_propagated := stock_satisfied_ulong_field "propagated".
Definition stock_satisfied_trail_test :=
  Ebinop Blt stock_satisfied_propagated (stock_int_vector_field_size "trail") Tbool.
Definition stock_satisfied_trail_check :=
  Sif None None stock_satisfied_trail_test (Sreturn (Some (Ebool false))) Sskip.

Lemma stock_satisfied_trail_check_in_tu :
  nth_error stock_satisfied_checks 3 = Some stock_satisfied_trail_check.
Proof. vm_compute. reflexivity. Qed.

Section SatisfiedTrail.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_satisfied_ulongR (this : ptr) field qp propagated : mpred :=
    (this ,, @o_field σ (Field stock_internal_class (field_name.Id field)) |->
      primR Tulong qp$m (Vint propagated))%I.

  Definition stock_satisfied_propagatedR (this : ptr) := stock_satisfied_ulongR this "propagated".

  Local Lemma wp_stock_satisfied_ulong_field ρ (this : ptr) field qo qp (propagated : Z) K :
    _this ρ = this ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let P := stock_satisfied_ulongR this field qp propagated in
    O ** P ** (O -* P -* K (Vint propagated) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ (stock_satisfied_ulong_field field) K.
  Proof.
    intros Hthis O P. iIntros "(HO & HP & HK)".
    unfold stock_satisfied_ulong_field, stock_decision_this.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_internal_class this qo false
      with "[$HO HP HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tulong _) with "HP") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vint propagated). iSplit.
    - iExists (cQp.mk false qp). iFrame "HP".
    - iApply ("HK" with "HO HP").
  Qed.

  Theorem wp_stock_satisfied_trail_test ρ (this buffer : ptr) qo qp qv qb qe propagated count K :
    _this ρ = this -> is_Some (size_of σ Tint) ->
    0 <= propagated <= 18446744073709551615 -> 0 <= count <= 9223372036854775807 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let P := stock_satisfied_propagatedR this qp propagated in
    let V := stock_int_vector_fieldR this buffer "trail" qv qb qe count in
    denoteModule stock_decision_tu ** O ** P ** V **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* O -* P -* V -*
      K (Vbool (bool_decide (propagated < count))) ft)
    |-- wp_operand stock_decision_tu ρ stock_satisfied_trail_test K.
  Proof.
    intros Hthis Hsize Hprop Hcount O P V.
    iIntros "(#Hmod & HO & HP & HV & HK)".
    assert (Htype : forall z, 0 <= z <= 18446744073709551615 -> has_type_prop (Vint z) Tulong).
    { intros z Hz. rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia. }
    assert (Hop : eval_binop_pure stock_decision_tu Blt Tulong Tulong Tbool
      (Vint propagated) (Vint count) (Vbool (bool_decide (propagated < count)))).
    { eapply eval_lt; [typeclasses eauto|constructor|apply Htype; lia|apply Htype; lia]. }
    unfold stock_satisfied_trail_test. iApply wp_operand_binop; [reflexivity|].
    iApply eval2_intro. iSplit.
    - iApply (wp_stock_satisfied_ulong_field _ this "propagated" with "[$HO $HP HV HK]"); [exact Hthis|].
      iIntros "HO HP".
      iApply (wp_stock_int_vector_field_size with "[$Hmod $HO $HV HP HK]");
        [exact Hthis|exact Hsize|exact Hcount|].
      iIntros (ft Hft) "HO HV".
      iExists (Vbool (bool_decide (propagated < count))). iSplitR.
      + iSplitR; [iLeft; iPureIntro; exact Hop|done].
      + iApply ("HK" with "[] HO HP HV"). iPureIntro. apply ft_nop_seq; [exact Hft|apply ft_nop_id].
    - iApply (wp_stock_int_vector_field_size with "[$Hmod $HO $HV HP HK]");
        [exact Hthis|exact Hsize|exact Hcount|].
      iIntros (ft Hft) "HO HV".
      iApply (wp_stock_satisfied_ulong_field _ this "propagated" with "[$HO $HP HV HK]"); [exact Hthis|].
      iIntros "HO HP".
      iExists (Vbool (bool_decide (propagated < count))). iSplitR.
      + iSplitR; [iLeft; iPureIntro; exact Hop|done].
      + iApply ("HK" with "[] HO HP HV"). iPureIntro. apply ft_nop_seq; [apply ft_nop_id|exact Hft].
  Qed.
  Theorem wp_stock_satisfied_trail_check ρ (this buffer : ptr) qo qp qv qb qe propagated count
      rest (Q : ptr -> epred) :
    _this ρ = this -> get_return_type ρ = Tbool -> is_Some (size_of σ Tint) ->
    0 <= propagated <= 18446744073709551615 -> 0 <= count <= 9223372036854775807 ->
    let P := (denoteModule stock_decision_tu **
      this |-> structR stock_internal_class qo$m ** stock_satisfied_propagatedR this qp propagated **
      stock_int_vector_fieldR this buffer "trail" qv qb qe count)%I in
    P ** (P -* if bool_decide (propagated < count) then
      Forall (rp : ptr), rp |-> primR Tbool 1$m (Vbool false) -* Q rp
      else wp_block stock_decision_tu ρ rest (Kmeth Q))%I
    |-- wp_block stock_decision_tu ρ (stock_satisfied_trail_check :: rest) (Kmeth Q).
  Proof.
    intros Hthis Hty Hsize Hprop Hcount P.
    set (Pre := (P ** (P -* if bool_decide (propagated < count) then
      Forall (rp : ptr), rp |-> primR Tbool 1$m (Vbool false) -* Q rp
      else wp_block stock_decision_tu ρ rest (Kmeth Q)))%I).
    unfold stock_satisfied_trail_check.
    iApply (wp_block_if stock_decision_tu ρ _ _ _ rest _ (bool_decide (propagated < count)) Pre Pre).
    - intros K. unfold Pre, P. iIntros "(((#Hmod & HO & HP & HV) & HF) & HK)".
      iApply (wp_stock_satisfied_trail_test with "[$Hmod $HO $HP $HV HF HK]");
        [exact Hthis|exact Hsize|exact Hprop|exact Hcount|].
      iIntros (ft Hft) "HO HP HV". iApply ("HK" with "[%] [HO HP HV HF]"); [exact Hft|].
      iFrame "#∗".
    - intros Htaken. iIntros "(HP & HF)". iEval (rewrite Htaken) in "HF".
      iApply wp_return. rewrite Hty. iIntros (rp).
      iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
      iApply wp_op_bool. iIntros "Hret". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hret".
      iApply (ft_nop_id stock_decision_tu). iNext.
      rewrite /Kseq /Kseq_inner /=. iApply Kmeth_val_ret. iApply ("HF" with "HP Hret").
    - intros Hskip. iApply wp_skip_seq. iIntros "[HP HF]".
      iEval (rewrite Hskip) in "HF". iApply ("HF" with "HP").
  Qed.
End SatisfiedTrail.

Definition stock_satisfied_call :=
  Emember_call true
    (inl (stock_satisfied_name, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tbool [])))
    stock_decision_this [].

Section SatisfiedCall.
  Context `{Σ : cpp_logic} {σ : genv}.

  Lemma wp_stock_satisfied_call ρ (this : ptr) q (K : val -> FreeTemps.t -> mpred) :
    _this ρ = this ->
    let O := (this |-> structR stock_internal_class q$m)%I in
    denoteModule stock_decision_tu ** O **
    (O -* wp_method stock_decision_tu stock_satisfied_ast [this]
      (fun rp => Exists complete : bool, rp |-> primR Tbool 1$m (Vbool complete) **
        (Forall ft, [| ft_nop stock_decision_tu ft |] -* K (Vbool complete) ft)))%I
    |-- wp_operand stock_decision_tu ρ stock_satisfied_call K.
  Proof.
    intros Hthis O. iIntros "(#Hmod & HO & HK)".
    unfold stock_satisfied_call. iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    unfold stock_decision_this.
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_internal_class this q false
      with "[$HO HK]"); [exact Hthis|].
    iIntros "HO". unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_decision_tu stock_satisfied_name stock_satisfied_ast
      stock_internal_class Tbool [] [this] with "[$Hmod HO HK]");
      [exact stock_satisfied_in_tu|reflexivity|eexists; reflexivity|].
    iApply (wp_method_frame with "[] [HO HK]"); [reflexivity| |iApply ("HK" with "HO")].
    iIntros (rp) "(%complete & Hresult & HK)".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists (Vbool complete). iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hresult".
    iFrame "Hresult". iApply "HK".
    iPureIntro. apply ft_nop_seq; apply ft_nop_id.
  Qed.
End SatisfiedCall.

Definition stock_random_decision_after_satisfied := tl stock_random_decision_after_limit.

Lemma stock_random_satisfied_gate_in_tu :
  stock_random_decision_after_limit =
    (Sif None None stock_satisfied_call (Sreturn (Some (Eint 0 Tint))) Sskip ::
     stock_random_decision_after_satisfied).
Proof. vm_compute. reflexivity. Qed.

Section RandomSatisfiedGate.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_random_satisfied_gate ρ (this : ptr) q (complete : bool)
      (P : mpred) (Q : ptr -> epred) :
    _this ρ = this -> get_return_type ρ = Tint ->
    let O := (this |-> structR stock_internal_class q$m)%I in
    let State := (denoteModule stock_decision_tu ** O ** P)%I in
    (O ** P |-- wp_method stock_decision_tu stock_satisfied_ast [this]
      (fun rp => (rp |-> primR Tbool 1$m (Vbool complete) ** O ** P)%I)) ->
    State ** (State -* if complete then
      Forall (rp : ptr), rp |-> primR Tint 1$m (Vint 0) -* Q rp
      else wp_block stock_decision_tu ρ stock_random_decision_after_satisfied (Kmeth Q))%I
    |-- wp_block stock_decision_tu ρ stock_random_decision_after_limit (Kmeth Q).
  Proof.
    intros Hthis Hty O State Hmethod.
    rewrite stock_random_satisfied_gate_in_tu.
    apply wp_stock_random_gate; [exact Hty|].
    intros K. iIntros "((#Hmod & HO & HP) & HK)".
    iApply (wp_stock_satisfied_call with "[$Hmod $HO HP HK]"); [exact Hthis|].
    iIntros "HO".
    iApply (wp_method_frame _ _ _ _ (fun rp => (rp |-> primR Tbool 1$m (Vbool complete) ** O ** P)%I)
      with "[HK] [HO HP]"); [reflexivity| |].
    - iIntros (rp) "(Hret & HO & HP)".
      iExists complete. iFrame "Hret".
      iIntros (ft Hft). iApply ("HK" with "[%] [$Hmod $HO $HP]"); exact Hft.
    - iApply (Hmethod with "[$HO $HP]").
  Qed.
End RandomSatisfiedGate.

Definition stock_satisfied_int_field (field : ident) :=
  Ecast Cl2r (Emember true stock_decision_this (field_name.Id field) false Tint).
Definition stock_satisfied_size_cast operand :=
  Eexplicit_cast cast_style.c Tulong (Ecast (Cnoop Tulong) (Ecast (Cintegral Tulong) operand)).
Definition stock_satisfied_depth := stock_satisfied_size_cast (stock_satisfied_int_field "level").
Definition stock_constraint_present_as ty :=
  Ecast (Cintegral ty) (Eunop Unot (Eunop Unot
    (Ecast Cint2bool (stock_int_vector_field_size "constraint")) Tbool) Tbool).
Definition stock_satisfied_constraint_bit := stock_constraint_present_as Tulong.
Definition stock_satisfied_required_depth :=
  Ebinop Badd (stock_int_vector_field_size "assumptions") stock_satisfied_constraint_bit Tulong.
Definition stock_satisfied_depth_test :=
  Ebinop Blt stock_satisfied_depth stock_satisfied_required_depth Tbool.
Definition stock_satisfied_false_if test :=
  Sif None None test (Sreturn (Some (Ebool false))) Sskip.
Definition stock_satisfied_after_depth := tl stock_satisfied_checks.

Lemma stock_satisfied_depth_in_tu :
  stock_satisfied_checks = (stock_satisfied_false_if stock_satisfied_depth_test :: stock_satisfied_after_depth).
Proof. vm_compute. reflexivity. Qed.

Section SatisfiedDepth.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma stock_satisfied_ulong z :
    0 <= z <= 18446744073709551615 -> has_type_prop (Vint z) Tulong.
  Proof. rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia. Qed.

  Local Lemma stock_satisfied_unsigned_cast tu ty target z :
    has_type_prop (Vint z) ty -> 0 <= z <= 18446744073709551615 ->
    (exists rank sign, representation_type tu ty = Tnum rank sign) ->
    (target = Tulong \/ target = Tulonglong) ->
    conv_int tu ty target (Vint z) (Vint z).
  Proof.
    intros Htype Hz (rank & sign & Hnum) [-> | ->]; unfold conv_int; split; try exact Htype;
    rewrite Hnum; cbn [representation_type]; unfold to_unsigned;
    f_equal; symmetry; apply Z.mod_small; cbn; lia.
  Qed.

  Definition stock_satisfied_intR (this : ptr) field q value : mpred :=
    (this ,, @o_field σ (Field stock_internal_class (field_name.Id field)) |->
      primR Tint q$m (Vint value))%I.

  Local Lemma wp_stock_satisfied_size_cast ρ (this : ptr) field qo qf value K :
    _this ρ = this -> 0 <= value <= 2147483647 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let F := stock_satisfied_intR this field qf value in
    O ** F ** (O -* F -* K (Vint value) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ
      (stock_satisfied_size_cast (stock_satisfied_int_field field)) K.
  Proof.
    intros Hthis Hbound O F. iIntros "(HO & HF & HK)".
    unfold stock_satisfied_size_cast, stock_satisfied_int_field, stock_decision_this.
    iApply wp_operand_explicit_cast. iApply wp_operand_cast_noop. iApply wp_operand_cast_integral.
    iApply (wp_op_field_int stock_decision_tu ρ stock_internal_class field false
      this qf qo value with "[$HF $HO HK]"); [exact Hthis|].
    iIntros "HF HO". iExists (Vint value). iSplitR.
    - iPureIntro. apply stock_satisfied_unsigned_cast;
        [apply int_bound_has_type; unfold int_bound; lia|lia|do 2 eexists; reflexivity|now left].
    - iSplitR.
      + rewrite has_type_nonptr //. iPureIntro. apply stock_satisfied_ulong. lia.
      + iApply ("HK" with "HO HF").
  Qed.

  Lemma wp_stock_constraint_present_as ty ρ (this buffer : ptr) qo qv qb qe count K :
    (ty = Tulong \/ ty = Tint) -> _this ρ = this -> is_Some (size_of σ Tint) -> 0 <= count <= 9223372036854775807 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let V := stock_int_vector_fieldR this buffer "constraint" qv qb qe count in
    denoteModule stock_decision_tu ** O ** V **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* O -* V -*
      K (Vint (if Z.eqb count 0 then 0 else 1)) ft)
    |-- wp_operand stock_decision_tu ρ (stock_constraint_present_as ty) K.
  Proof.
    intros Hty Hthis Hsize Hcount O V. iIntros "(#Hmod & HO & HV & HK)".
    unfold stock_constraint_present_as.
    iApply wp_operand_cast_integral. iApply wp_operand_unop. iApply wp_operand_unop.
    iApply wp_operand_cast_int2bool.
    iApply (wp_stock_int_vector_field_size with "[$Hmod $HO $HV HK]");
      [exact Hthis|exact Hsize|exact Hcount|].
    iIntros (ft Hft) "HO HV". set (b := bool_decide (count <> 0)).
    iExists (Vbool (negb b)). iSplitR; [iPureIntro; apply eval_not_bool|].
    iExists (Vbool b). iSplitR; [iPureIntro; destruct b; apply eval_not_bool|].
    assert (Hb : (if b then 1 else 0) = (if Z.eqb count 0 then 0 else 1)).
    { unfold b. destruct (Z.eqb_spec count 0);
        [rewrite bool_decide_false|rewrite bool_decide_true]; intuition. }
    rewrite -Hb. iExists (Vint (if b then 1 else 0)). iSplitR.
    - iPureIntro. unfold conv_int. cbn [representation_type]. split.
      + rewrite has_type_prop_bool. exists b. reflexivity.
      + destruct Hty as [-> | ->]; destruct b; reflexivity.
    - iApply ("HK" with "[%] HO HV"); exact Hft.
  Qed.

  Theorem wp_stock_satisfied_depth_test ρ (this assumptions constraint : ptr)
      qo qlevel qa qab qae qc qcb qce level nassumptions nconstraint K :
    _this ρ = this -> is_Some (size_of σ Tint) ->
    0 <= level <= 2147483647 -> 0 <= nassumptions <= 9223372036854775807 ->
    0 <= nconstraint <= 9223372036854775807 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let L := stock_satisfied_intR this "level" qlevel level in
    let A := stock_int_vector_fieldR this assumptions "assumptions" qa qab qae nassumptions in
    let C := stock_int_vector_fieldR this constraint "constraint" qc qcb qce nconstraint in
    let P := (denoteModule stock_decision_tu ** O ** L ** A ** C)%I in
    let bit := if Z.eqb nconstraint 0 then 0 else 1 in
    P ** (Forall ft, [| ft_nop stock_decision_tu ft |] -* P -*
      K (Vbool (bool_decide (level < nassumptions + bit))) ft)
    |-- wp_operand stock_decision_tu ρ stock_satisfied_depth_test K.
  Proof.
    intros Hthis Hsize Hlevel Hassumptions Hconstraint O L A C P bit.
    assert (Hbit : 0 <= bit <= 1) by (unfold bit; destruct (Z.eqb nconstraint 0); lia).
    unfold stock_satisfied_depth_test.
    iApply (wp_stock_heap_unsigned_binop _ Blt _ _ level (nassumptions + bit) Tulong _ _ P);
      [reflexivity|reflexivity|eexists; split; reflexivity| | |].
    - eapply eval_lt; [typeclasses eauto|constructor|apply stock_satisfied_ulong; lia|apply stock_satisfied_ulong; lia].
    - intros K_e. unfold P. iIntros "((#Hmod & HO & HL & HA & HC) & HK)".
      unfold stock_satisfied_depth.
      iApply (wp_stock_satisfied_size_cast with "[$HO $HL HA HC HK]"); [exact Hthis|exact Hlevel|].
      iIntros "HO HL". iApply ("HK" with "[] [$Hmod $HO $HL $HA $HC]").
      iPureIntro. apply ft_nop_id.
    - intros K_e. unfold stock_satisfied_required_depth.
      iApply (wp_stock_heap_unsigned_binop _ Badd _ _ nassumptions bit Tulong _ (Vint (nassumptions + bit)) P);
        [reflexivity|reflexivity|eexists; split; reflexivity| | |].
      + eapply eval_add; try (apply stock_satisfied_ulong; lia).
        cbn [arith_as]. symmetry. apply to_unsigned_bits_id. cbn. lia.
      + intros K_a. unfold P. iIntros "((#Hmod & HO & HL & HA & HC) & HK)".
        iApply (wp_stock_int_vector_field_size with "[$Hmod $HO $HA HL HC HK]");
          [exact Hthis|exact Hsize|exact Hassumptions|].
        iIntros (ft Hft) "HO HA". iApply ("HK" with "[%] [$Hmod $HO $HL $HA $HC]"); exact Hft.
      + intros K_c. unfold P. iIntros "((#Hmod & HO & HL & HA & HC) & HK)".
        iApply (wp_stock_constraint_present_as Tulong with "[$Hmod $HO $HC HL HA HK]");
          [now left|exact Hthis|exact Hsize|exact Hconstraint|].
        iIntros (ft Hft) "HO HC". iApply ("HK" with "[%] [$Hmod $HO $HL $HA $HC]"); exact Hft.
  Qed.
End SatisfiedDepth.

Definition stock_satisfied_stats_class : globname := "CaDiCaL::Stats"%cpp_name.
Definition stock_satisfied_unused :=
  stock_internal_nested_long "stats" "vars_unused" stock_satisfied_stats_class.
Definition stock_satisfied_max :=
  Ecast (Cintegral Tulonglong) (stock_satisfied_size_cast (stock_satisfied_int_field "max_var")).
Definition stock_satisfied_count assigned :=
  Ebinop Badd (Ecast (Cintegral Tulonglong) assigned)
    (Ecast (Cintegral Tulonglong) stock_satisfied_unused) Tulonglong.
Definition stock_satisfied_assigned := stock_satisfied_ulong_field "num_assigned".
Definition stock_satisfied_cached := Ecast Cl2r (Evar "assigned" Tulong).
Definition stock_satisfied_count_test :=
  Ebinop Blt (stock_satisfied_count stock_satisfied_assigned) stock_satisfied_max Tbool.
Definition stock_satisfied_after_count := tl stock_satisfied_after_depth.

Lemma stock_satisfied_count_in_tu :
  stock_satisfied_after_depth =
    (stock_satisfied_false_if stock_satisfied_count_test :: stock_satisfied_after_count).
Proof. vm_compute. reflexivity. Qed.

Section SatisfiedCounts.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_satisfied_unusedR (this : ptr) qs qu unused :=
    stock_internal_nested_longR this "stats" "vars_unused" stock_satisfied_stats_class qs qu unused.

  Local Lemma stock_satisfied_ulonglong z :
    0 <= z <= 18446744073709551615 -> has_type_prop (Vint z) Tulonglong.
  Proof. rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia. Qed.

  Local Lemma wp_stock_satisfied_widen ρ expr value (P : mpred) K :
    has_type_prop (Vint value) (type_of expr) -> 0 <= value <= 18446744073709551615 ->
    (exists rank sign, representation_type stock_decision_tu (type_of expr) = Tnum rank sign) ->
    (forall K_e, P ** (Forall ft, [| ft_nop stock_decision_tu ft |] -* P -* K_e (Vint value) ft)
      |-- wp_operand stock_decision_tu ρ expr K_e) ->
    P ** (Forall ft, [| ft_nop stock_decision_tu ft |] -* P -* K (Vint value) ft)
    |-- wp_operand stock_decision_tu ρ (Ecast (Cintegral Tulonglong) expr) K.
  Proof.
    intros Htype Hvalue Hnum Heval. iIntros "[HP HK]". iApply wp_operand_cast_integral.
    iApply (Heval with "[$HP HK]"). iIntros (ft Hft) "HP".
    iExists (Vint value). iSplitR.
    - iPureIntro. apply stock_satisfied_unsigned_cast; auto.
    - iApply ("HK" with "[%] HP"); exact Hft.
  Qed.

  Local Lemma wp_stock_satisfied_count_compare ρ (this : ptr)
      qo qs qu qm unused max_var assigned (expr : Expr) op (result : bool)
      (Input : mpred) K :
    _this ρ = this -> (expr = stock_satisfied_assigned \/ expr = stock_satisfied_cached) ->
    0 <= assigned <= 18446744073709551615 ->
    0 <= unused <= 9223372036854775807 ->
    assigned + unused <= 18446744073709551615 ->
    0 <= max_var <= 2147483647 ->
    (exists oper, to_operator op = Some oper /\
      evaluation_order.order_of (language_version stock_decision_tu) oper = evaluation_order.nd) ->
    eval_binop_pure stock_decision_tu op Tulonglong Tulonglong Tbool
      (Vint (assigned + unused)) (Vint max_var) (Vbool result) ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let U := stock_satisfied_unusedR this qs qu unused in
    let M := stock_satisfied_intR this "max_var" qm max_var in
    (forall K_e, O ** Input **
      (Forall ft, [| ft_nop stock_decision_tu ft |] -* O -* Input -* K_e (Vint assigned) ft)
      |-- wp_operand stock_decision_tu ρ expr K_e) ->
    O ** U ** M ** Input **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* O -* U -* M -* Input -* K (Vbool result) ft)
    |-- wp_operand stock_decision_tu ρ (Ebinop op (stock_satisfied_count expr) stock_satisfied_max Tbool) K.
  Proof.
    intros Hthis Hexpr Hassigned Hunused Hsum Hmax Horder Hop O U M Hread.
    assert (Htype : type_of expr = Tulong) by (destruct Hexpr as [-> | ->]; reflexivity).
    assert (Hcast : drop_qualifiers (type_of (Ecast (Cintegral Tulonglong) expr)) = Tulonglong)
      by (destruct Hexpr as [-> | ->]; reflexivity).
    set (P := (O ** U ** M ** Input)%I).
    iIntros "(HO & HU & HM & HI & HK)".
    iApply (wp_stock_heap_unsigned_binop _ op _ _ (assigned + unused) max_var Tulonglong _ _ P
      with "[$HO $HU $HM $HI HK]"); [reflexivity|reflexivity|exact Horder|exact Hop| | |].
    - intros K_e. unfold stock_satisfied_count.
      iApply (wp_stock_heap_unsigned_binop _ Badd _ _ assigned unused Tulonglong _ (Vint (assigned + unused)) P);
        [exact Hcast|reflexivity|eexists; split; reflexivity| | |].
      + eapply eval_add; try (apply stock_satisfied_ulonglong; lia).
        cbn [arith_as]. symmetry. apply to_unsigned_bits_id. cbn. lia.
      + intros K_a. apply wp_stock_satisfied_widen; [rewrite Htype; apply stock_satisfied_ulong; exact Hassigned|exact Hassigned|rewrite Htype; do 2 eexists; reflexivity|].
        intros K_r. unfold P. iIntros "((HO & HU & HM & HI) & HK)".
        iApply (Hread with "[$HO $HI HU HM HK]").
        iIntros (ft Hft) "HO HI". iApply ("HK" with "[%] [$HO $HU $HM $HI]"); exact Hft.
      + intros K_u. apply wp_stock_satisfied_widen; [apply stock_longlong_type; lia|lia|do 2 eexists; reflexivity|].
        intros K_r. unfold P. iIntros "((HO & HU & HM & HI) & HK)".
        unfold stock_satisfied_unused.
        iApply (wp_stock_internal_nested_long with "[$HO $HU HM HI HK]"); [exact Hthis|].
        iIntros "HO HU". iApply ("HK" with "[] [$HO $HU $HM $HI]").
        iPureIntro. apply ft_nop_id.
    - intros K_e. unfold stock_satisfied_max.
      apply wp_stock_satisfied_widen; [apply stock_satisfied_ulong; lia|lia|do 2 eexists; reflexivity|].
      intros K_r. unfold P. iIntros "((HO & HU & HM & HI) & HK)".
      iApply (wp_stock_satisfied_size_cast with "[$HO $HM HU HI HK]"); [exact Hthis|exact Hmax|].
      iIntros "HO HM". iApply ("HK" with "[] [$HO $HU $HM $HI]").
      iPureIntro. apply ft_nop_id.
    - iIntros (ft Hft) "(HO & HU & HM & HI)".
      iApply ("HK" with "[%] HO HU HM HI"); exact Hft.
  Qed.

  Theorem wp_stock_satisfied_count_test ρ (this : ptr) qo qa qs qu qm assigned unused max_var K :
    _this ρ = this ->
    0 <= assigned <= 18446744073709551615 -> 0 <= unused <= 9223372036854775807 ->
    assigned + unused <= 18446744073709551615 -> 0 <= max_var <= 2147483647 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let A := stock_satisfied_ulongR this "num_assigned" qa assigned in
    let U := stock_satisfied_unusedR this qs qu unused in
    let M := stock_satisfied_intR this "max_var" qm max_var in
    O ** U ** M ** A **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* O -* U -* M -* A -*
      K (Vbool (bool_decide (assigned + unused < max_var))) ft)
    |-- wp_operand stock_decision_tu ρ stock_satisfied_count_test K.
  Proof.
    intros Hthis Hassigned Hunused Hsum Hmax O A U M.
    unfold stock_satisfied_count_test.
    iApply (wp_stock_satisfied_count_compare _ this qo qs qu qm unused max_var assigned _ Blt _ A);
      [exact Hthis|now left|exact Hassigned|exact Hunused|exact Hsum|exact Hmax|
       eexists; split; reflexivity| |].
    - eapply eval_lt; [typeclasses eauto|constructor|apply stock_satisfied_ulonglong; lia|apply stock_satisfied_ulonglong; lia].
    - intros K_r. iIntros "(HO & HA & HK)".
      unfold stock_satisfied_assigned.
      iApply (wp_stock_satisfied_ulong_field _ this "num_assigned" with "[$HO $HA HK]"); [exact Hthis|].
      iIntros "HO HA". iApply ("HK" with "[] HO HA"). iPureIntro. apply ft_nop_id.
  Qed.
End SatisfiedCounts.

Definition stock_satisfied_cache :=
  Sdecl [Dvar "assigned" Tulong (Some stock_satisfied_assigned)].
Definition stock_satisfied_final_test :=
  Ebinop Beq (stock_satisfied_count stock_satisfied_cached) stock_satisfied_max Tbool.
Definition stock_satisfied_final := [stock_satisfied_cache; Sreturn (Some stock_satisfied_final_test)].

Lemma stock_satisfied_tail_in_tu :
  stock_satisfied_after_count =
    (release_assert :: stock_satisfied_trail_check :: stock_satisfied_final).
Proof. vm_compute. reflexivity. Qed.

Section SatisfiedFinal.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_satisfied_cached ρ (pa : ptr) assigned K :
    _local ρ "assigned" = pa ->
    let A := (pa |-> primR Tulong 1$m (Vint assigned))%I in
    A ** (A -* K (Vint assigned) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ stock_satisfied_cached K.
  Proof.
    intros Hpa A. iIntros "[HA HK]".
    unfold stock_satisfied_cached. iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_var. rewrite Hpa.
    cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tulong pa) with "HA") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vint assigned). iSplit.
    - iExists (cQp.mk false 1). iFrame "HA".
    - iApply ("HK" with "HA").
  Qed.

  Theorem wp_stock_satisfied_final ρ (this : ptr) qo qa qs qu qm assigned unused max_var
      (Q : ptr -> epred) :
    _this ρ = this -> get_return_type ρ = Tbool ->
    0 <= assigned <= 18446744073709551615 -> 0 <= unused <= 9223372036854775807 ->
    assigned + unused <= 18446744073709551615 -> 0 <= max_var <= 2147483647 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let A := stock_satisfied_ulongR this "num_assigned" qa assigned in
    let U := stock_satisfied_unusedR this qs qu unused in
    let M := stock_satisfied_intR this "max_var" qm max_var in
    let P := (O ** A ** U ** M)%I in
    P ** (Forall (rp : ptr), P -* rp |-> primR Tbool 1$m (Vbool (bool_decide (assigned + unused = max_var))) -* Q rp)
    |-- wp_block stock_decision_tu ρ stock_satisfied_final (Kmeth Q).
  Proof.
    intros Hthis Hret Hassigned Hunused Hsum Hmax O A U M P.
    iIntros "((HO & HA & HU & HM) & HQ)".
    rewrite (wp_block_unfold stock_decision_tu ρ stock_satisfied_final (Kmeth Q)).
    unfold stock_satisfied_final, stock_satisfied_cache. rewrite wp_decls_eq /=.
    iModIntro. iNext. iIntros (pa).
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    unfold stock_satisfied_assigned.
    iApply (wp_stock_satisfied_ulong_field _ this "num_assigned" with "[$HO $HA HU HM HQ]"); [exact Hthis|].
    iIntros "HO HA Hcached". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hcached".
    iApply (ft_nop_id stock_decision_tu).
    do 2 iModIntro. iNext. iModIntro.
    set (Local := (pa |-> primR Tulong 1$m (Vint assigned))%I).
    set (Post := (Forall (rp : ptr), P -* rp |-> primR Tbool 1$m (Vbool (bool_decide (assigned + unused = max_var))) -* Q rp)%I).
    iApply (wp_block_return_bool stock_decision_tu _ stock_satisfied_final_test [] _
      (bool_decide (assigned + unused = max_var)) (O ** U ** M ** Local ** A ** Post)%I);
      [exact Hret|reflexivity| |iFrame].
    intros K_ret. iIntros "((HO & HU & HM & Hcached & HA & HQ) & HK)".
    unfold stock_satisfied_final_test.
    iApply (wp_stock_satisfied_count_compare _ this qo qs qu qm unused max_var assigned _ Beq _ Local
      with "[$HO $HU $HM $Hcached HA HQ HK]");
      [exact Hthis|now right|exact Hassigned|exact Hunused|exact Hsum|exact Hmax|
       eexists; split; reflexivity| | |].
    - eapply eval_eq; [typeclasses eauto|constructor|apply stock_satisfied_ulonglong; lia|apply stock_satisfied_ulonglong; lia].
    - intros K_a. iIntros "(HO & Hcached & HK)".
      iApply (wp_stock_satisfied_cached with "[$Hcached HO HK]"); [reflexivity|].
      iIntros "Hcached". iApply ("HK" with "[] HO Hcached"). iPureIntro. apply ft_nop_id.
    - iIntros (ft Hft) "HO HU HM Hcached".
      iApply ("HK" with "[%] [HO HA HU HM Hcached HQ]"); [exact Hft|].
      iIntros (rp) "Hresult".
      rewrite /Kfree /Kfree_inner /= -interp_intro_seq -interp_intro_id -interp_intro_delete.
      iApply anyR_destroy_val_val; [reflexivity|].
      iEval (unfold Local; rewrite primR_anyR) in "Hcached". iFrame "Hcached".
      iApply Kmeth_val_ret. iApply ("HQ" with "[$HO $HA $HU $HM] Hresult").
  Qed.
End SatisfiedFinal.

Section SatisfiedMethod.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_satisfied_guard ρ expr taken rest (P : mpred) (Q : ptr -> epred) :
    get_return_type ρ = Tbool ->
    (forall K, P ** (Forall ft, [| ft_nop stock_decision_tu ft |] -* P -* K (Vbool taken) ft)
      |-- wp_operand stock_decision_tu ρ expr K) ->
    P ** (P -* if taken then
      Forall (rp : ptr), rp |-> primR Tbool 1$m (Vbool false) -* Q rp
      else wp_block stock_decision_tu ρ rest (Kmeth Q))%I
    |-- wp_block stock_decision_tu ρ (stock_satisfied_false_if expr :: rest) (Kmeth Q).
  Proof.
    intros Hret Hexpr. unfold stock_satisfied_false_if.
    set (Pre := (P ** (P -* if taken then
      Forall (rp : ptr), rp |-> primR Tbool 1$m (Vbool false) -* Q rp
      else wp_block stock_decision_tu ρ rest (Kmeth Q)))%I).
    iApply (wp_block_if stock_decision_tu ρ _ _ _ rest _ taken Pre Pre).
    - intros K. iIntros "((HP & HF) & HK)".
      iApply (Hexpr with "[$HP HF HK]").
      iIntros (ft Hft) "HP". iApply ("HK" with "[%] [$HP $HF]"); exact Hft.
    - intros ->. iIntros "(HP & HF)".
      iApply wp_return. rewrite Hret. iIntros (rp).
      iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
      iApply wp_op_bool. iIntros "Hret". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hret".
      iApply (ft_nop_id stock_decision_tu). iNext.
      rewrite /Kseq /Kseq_inner /=. iApply Kmeth_val_ret. iApply ("HF" with "HP Hret").
    - intros ->. iApply wp_skip_seq. iIntros "[HP HF]". iApply ("HF" with "HP").
  Qed.

  Definition stock_satisfied_result level nassumptions nconstraint assigned unused max_var propagated ntrail :=
    negb (bool_decide (level < nassumptions + (if Z.eqb nconstraint 0 then 0 else 1))) &&
    negb (bool_decide (assigned + unused < max_var)) &&
    negb (bool_decide (propagated < ntrail)) &&
    bool_decide (assigned + unused = max_var).

  (** Complete release implementation, including the final equality check
      even if the earlier lower-bound check succeeds. *)
  Theorem wp_stock_satisfied (this assumptions constraint trail : ptr)
      qo qlevel qa qab qae qc qcb qce qt qtb qte qp qassigned qs qu qm
      level nassumptions nconstraint ntrail propagated assigned unused max_var (Q : ptr -> epred) :
    is_Some (size_of σ Tint) ->
    0 <= level <= 2147483647 -> 0 <= nassumptions <= 9223372036854775807 ->
    0 <= nconstraint <= 9223372036854775807 -> 0 <= ntrail <= 9223372036854775807 ->
    0 <= propagated <= 18446744073709551615 ->
    0 <= assigned <= 18446744073709551615 -> 0 <= unused <= 9223372036854775807 ->
    assigned + unused <= 18446744073709551615 -> 0 <= max_var <= 2147483647 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let L := stock_satisfied_intR this "level" qlevel level in
    let A := stock_int_vector_fieldR this assumptions "assumptions" qa qab qae nassumptions in
    let C := stock_int_vector_fieldR this constraint "constraint" qc qcb qce nconstraint in
    let T := stock_int_vector_fieldR this trail "trail" qt qtb qte ntrail in
    let N := stock_satisfied_propagatedR this qp propagated in
    let X := stock_satisfied_ulongR this "num_assigned" qassigned assigned in
    let U := stock_satisfied_unusedR this qs qu unused in
    let M := stock_satisfied_intR this "max_var" qm max_var in
    let P := (O ** L ** A ** C ** T ** N ** X ** U ** M)%I in
    let result := stock_satisfied_result level nassumptions nconstraint assigned unused max_var propagated ntrail in
    denoteModule stock_variable_tu ** denoteModule stock_decision_tu ** P **
    (Forall (rp : ptr), P -* rp |-> primR Tbool 1$m (Vbool result) -* Q rp)
    |-- wp_method stock_decision_tu stock_satisfied_ast [this] Q.
  Proof.
    intros Hsize Hlevel Hassumptions Hconstraint Htrail Hpropagated Hassigned Hunused Hsum Hmax O L A C T N X U M P result.
    unfold P. iIntros "(#Hvar & #Hmod & (HO & HL & HA & HC & HT & HN & HX & HU & HM) & HQ)".
    iApply (wp_stock_satisfied_prefix with "[$Hvar $HO HL HA HC HT HN HX HU HM HQ]").
    iIntros "HO". rewrite stock_satisfied_depth_in_tu.
    set (state := (denoteModule stock_decision_tu ** P)%I).
    pose (depth := bool_decide (level < nassumptions + (if Z.eqb nconstraint 0 then 0 else 1))).
    iApply (wp_stock_satisfied_guard _ _ depth _ state Q
      with "[$Hmod $HO $HL $HA $HC $HT $HN $HX $HU $HM HQ]"); [reflexivity| |].
    { intros K. unfold state, P.
      iIntros "((#Hmod & HO & HL & HA & HC & HT & HN & HX & HU & HM) & HK)".
      iApply (wp_stock_satisfied_depth_test with "[$Hmod $HO $HL $HA $HC HT HN HX HU HM HK]");
        [reflexivity|exact Hsize|exact Hlevel|exact Hassumptions|exact Hconstraint|].
      iIntros (ft Hft) "(_ & HO & HL & HA & HC)".
      iApply ("HK" with "[%] [$Hmod $HO $HL $HA $HC $HT $HN $HX $HU $HM]"); exact Hft. }
    iIntros "(#_ & HO & HL & HA & HC & HT & HN & HX & HU & HM)".
    unfold result, stock_satisfied_result. fold depth.
    destruct depth; [iIntros (rp) "Hret"; iApply ("HQ" with "[$HO $HL $HA $HC $HT $HN $HX $HU $HM] Hret")|].
    rewrite stock_satisfied_count_in_tu.
    iApply (wp_stock_satisfied_guard _ _ (bool_decide (assigned + unused < max_var)) _ state Q
      with "[$Hmod $HO $HL $HA $HC $HT $HN $HX $HU $HM HQ]"); [reflexivity| |].
    { intros K. unfold state, P.
      iIntros "((#Hmod & HO & HL & HA & HC & HT & HN & HX & HU & HM) & HK)".
      iApply (wp_stock_satisfied_count_test with "[$HO $HU $HM $HX HL HA HC HT HN HK]");
        [reflexivity|exact Hassigned|exact Hunused|exact Hsum|exact Hmax|].
      iIntros (ft Hft) "HO HU HM HX".
      iApply ("HK" with "[%] [$Hmod $HO $HL $HA $HC $HT $HN $HX $HU $HM]"); exact Hft. }
    iIntros "(#_ & HO & HL & HA & HC & HT & HN & HX & HU & HM)".
    destruct (bool_decide (assigned + unused < max_var));
      [iIntros (rp) "Hret"; iApply ("HQ" with "[$HO $HL $HA $HC $HT $HN $HX $HU $HM] Hret")|].
    rewrite stock_satisfied_tail_in_tu. iApply wp_stock_release_assert.
    iApply (wp_stock_satisfied_trail_check with "[$Hmod $HO $HN $HT HL HA HC HX HU HM HQ]");
      [reflexivity|reflexivity|exact Hsize|exact Hpropagated|exact Htrail|].
    iIntros "(#_ & HO & HN & HT)". destruct (bool_decide (propagated < ntrail)).
    - iIntros (rp) "Hret". iApply ("HQ" with "[$HO $HL $HA $HC $HT $HN $HX $HU $HM] Hret").
    - iApply (wp_stock_satisfied_final with "[HO HX HU HM HL HA HC HT HN HQ]");
        [reflexivity|reflexivity|exact Hassigned|exact Hunused|exact Hsum|exact Hmax|].
      iSplitL "HO HX HU HM"; [iFrame|].
      iIntros (rp) "(HO & HX & HU & HM) Hret".
      iApply ("HQ" with "[$HO $HL $HA $HC $HT $HN $HX $HU $HM] Hret").
  Qed.
End SatisfiedMethod.

Section RandomSatisfiedComposition.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_random_satisfied_from_fields ρ (this assumptions constraint trail : ptr)
      qo qlevel qa qab qae qc qcb qce qt qtb qte qp qassigned qs qu qm
      level nassumptions nconstraint ntrail propagated assigned unused max_var (Q : ptr -> epred) :
    _this ρ = this -> get_return_type ρ = Tint -> is_Some (size_of σ Tint) ->
    0 <= level <= 2147483647 -> 0 <= nassumptions <= 9223372036854775807 ->
    0 <= nconstraint <= 9223372036854775807 -> 0 <= ntrail <= 9223372036854775807 ->
    0 <= propagated <= 18446744073709551615 ->
    0 <= assigned <= 18446744073709551615 -> 0 <= unused <= 9223372036854775807 ->
    assigned + unused <= 18446744073709551615 -> 0 <= max_var <= 2147483647 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let L := stock_satisfied_intR this "level" qlevel level in
    let A := stock_int_vector_fieldR this assumptions "assumptions" qa qab qae nassumptions in
    let C := stock_int_vector_fieldR this constraint "constraint" qc qcb qce nconstraint in
    let T := stock_int_vector_fieldR this trail "trail" qt qtb qte ntrail in
    let N := stock_satisfied_propagatedR this qp propagated in
    let X := stock_satisfied_ulongR this "num_assigned" qassigned assigned in
    let U := stock_satisfied_unusedR this qs qu unused in
    let M := stock_satisfied_intR this "max_var" qm max_var in
    let P := (denoteModule stock_variable_tu ** denoteModule stock_decision_tu ** L ** A ** C ** T ** N ** X ** U ** M)%I in
    let State := (denoteModule stock_decision_tu ** O ** P)%I in
    let complete := stock_satisfied_result level nassumptions nconstraint assigned unused max_var propagated ntrail in
    State ** (State -* if complete then
      Forall (rp : ptr), rp |-> primR Tint 1$m (Vint 0) -* Q rp
      else wp_block stock_decision_tu ρ stock_random_decision_after_satisfied (Kmeth Q))%I
    |-- wp_block stock_decision_tu ρ stock_random_decision_after_limit (Kmeth Q).
  Proof.
    intros Hthis Hret Hsize Hlevel Hassumptions Hconstraint Htrail Hpropagated
      Hassigned Hunused Hsum Hmax O L A C T N X U M P State complete.
    apply wp_stock_random_satisfied_gate; [exact Hthis|exact Hret|].
    unfold P. iIntros "(HO & #Hvar & #Hmod & HL & HA & HC & HT & HN & HX & HU & HM)".
    iApply (wp_stock_satisfied with "[$Hvar $Hmod $HO $HL $HA $HC $HT $HN $HX $HU $HM]");
      [exact Hsize|exact Hlevel|exact Hassumptions|exact Hconstraint|exact Htrail|
       exact Hpropagated|exact Hassigned|exact Hunused|exact Hsum|exact Hmax|].
    iIntros (rp) "(HO & HL & HA & HC & HT & HN & HX & HU & HM) Hret".
    iFrame "#∗".
  Qed.
End RandomSatisfiedComposition.
