From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockQueueLinkProof StockQueueSearchProof
  StockQueueCallerProof StockScoreRemovalProof StockScoreSelectorProof StockDecisionDispatchProof.

Open Scope Z_scope.

Definition stock_phase_choice_name : obj_name := "CaDiCaL::Internal::decide_phase(int, bool)"%cpp_name.
Definition stock_phases_class : globname := "CaDiCaL::Phases"%cpp_name.
Definition stock_phase_vector_class : globname :=
  Ninst "std::__1::vector"%cpp_name
    [Atype Tschar; Atype (Tnamed (Ninst "std::__1::allocator"%cpp_name [Atype Tschar]))].
Definition stock_phase_vector_index_name : obj_name :=
  Nscoped stock_phase_vector_class (Nop function_qualifiers.N OOSubscript [Tulong]).
Definition stock_phase_vector_index_ast :=
  indexed_buffer_method stock_phase_vector_class Tschar "__begin_" "__n" exception_spec.NoThrow.

Lemma stock_phase_vector_index_in_tu :
  stock_decision_tu.(symbols) !! stock_phase_vector_index_name = Some (Omethod stock_phase_vector_index_ast).
Proof. vm_compute. reflexivity. Qed.

Definition stock_phase_index := Ecast Cl2r (Evar "idx" Tint).
Definition stock_phases_object :=
  Emember true stock_decision_this (field_name.Id "phases") false (Tnamed stock_phases_class).
Definition stock_phase_vector member :=
  Emember false stock_phases_object (field_name.Id member) false (Tnamed stock_phase_vector_class).
Definition stock_phase_slot_at member arg :=
  Eoperator_call OOSubscript (operator_impl.MFunc stock_phase_vector_index_name Direct
    (Tfunction (@FunctionType type CC_C Ar_Definite (Tref Tschar) [Tulong])))
    [stock_phase_vector member; Ecast (Cintegral Tulong) arg].
Definition stock_phase_slot member := stock_phase_slot_at member stock_phase_index.
Definition stock_phase_read member := Ecast (Cintegral Tint) (Ecast Cl2r (stock_phase_slot member)).

Definition stock_phase_options_class : globname := "CaDiCaL::Options"%cpp_name.
Definition stock_phase_option field :=
  Ecast Cl2r (Emember false
    (Emember true stock_decision_this (field_name.Id "opts") false (Tnamed stock_phase_options_class))
    (field_name.Id field) false Tint).
Definition stock_phase_initial :=
  Eif (Ecast Cint2bool (stock_phase_option "phase")) (Eint 1 Tint) (Eunop Uminus (Eint 1 Tint) Tint) Tint.
Definition stock_phase_initial_decl := Sdecl [Dvar "initial_phase" (Tconst Tint) (Some stock_phase_initial)].
Definition stock_phase_var_decl := Sdecl [Dvar "phase" Tint (Some (Eint 0 Tint))].
Definition stock_phase_set e := Sexpr (Eassign (Evar "phase" Tint) e Tint).
Definition stock_phase_read_initial := Ecast Cl2r (Evar "initial_phase" (Tconst Tint)).
Definition stock_phase_read_local := Ecast Cl2r (Evar "phase" Tint).
Definition stock_phase_zero := Eunop Unot (Ecast Cint2bool stock_phase_read_local) Tbool.
Definition stock_phase_force_saved :=
  Ecast Cl2r (Emember true stock_decision_this (field_name.Id "force_saved_phase") false Tbool).
Definition stock_phase_saved_branch :=
  Sif None None stock_phase_force_saved
    (Sseq [stock_phase_set (stock_phase_read "saved"); stock_evsids_release_log]) Sskip.
Definition stock_phase_forced_branch :=
  Sif None None stock_phase_zero
    (Sseq [stock_phase_set (stock_phase_read "forced"); stock_evsids_release_log]) Sskip.
Definition stock_phase_option_branch :=
  Sif None None (Eseqand stock_phase_zero (Ecast Cint2bool (stock_phase_option "forcephase")))
    (Sseq [stock_phase_set stock_phase_read_initial; stock_evsids_release_log]) Sskip.
Definition stock_phase_target_branch :=
  Sif None None (Eseqand stock_phase_zero (Ecast Cl2r (Evar "target" Tbool)))
    (Sseq [stock_phase_set (stock_phase_read "target")]) Sskip.
Definition stock_phase_periodic :=
  Eseqand (Ecast Cint2bool (stock_phase_option "stubbornIOfocused"))
    (Ebinop Beq (stock_phase_option "rephase") (Eint 2 Tint) Tbool).
Definition stock_phase_stats_class : globname := "CaDiCaL::Stats"%cpp_name.
Definition stock_phase_case_expr :=
  Ebinop Band
    (Ebinop Bshr (stock_internal_nested_long "stats" "rephased" stock_phase_stats_class)
      (Eint 1 Tint) Tlonglong)
    (Ecast (Cintegral Tlonglong) (Eint 7 Tint)) Tlonglong.
Definition stock_phase_periodic_switch :=
  Sswitch None None stock_phase_case_expr
    (Sseq [Scase (Exact 1); stock_phase_set stock_phase_read_initial; Sbreak;
           Scase (Exact 5); stock_phase_set (Eunop Uminus stock_phase_read_initial Tint); Sbreak;
           Sdefault; stock_phase_set (stock_phase_read "saved"); Sbreak]).
Definition stock_phase_saved_fallback :=
  Sif None None stock_phase_zero
    (Sseq [Sif None None stock_phase_periodic stock_phase_periodic_switch
      (stock_phase_set (stock_phase_read "saved"))]) Sskip.
Definition stock_phase_default :=
  Sif None None stock_phase_zero (stock_phase_set stock_phase_read_initial) Sskip.
Definition stock_phase_result := Ebinop Bmul stock_phase_read_local stock_phase_index Tint.

Definition stock_phase_choice_ast : Method :=
  Build_Method Tint stock_internal_class QM [("idx", Tint); ("target", Tbool)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq [stock_phase_initial_decl; stock_phase_var_decl; stock_phase_saved_branch; release_assert;
      stock_phase_forced_branch; stock_phase_option_branch; stock_phase_target_branch;
      stock_phase_saved_fallback; stock_phase_default; Sreturn (Some stock_phase_result)]))).

Lemma stock_phase_choice_in_tu :
  stock_decision_tu.(symbols) !! stock_phase_choice_name = Some (Omethod stock_phase_choice_ast).
Proof. vm_compute. reflexivity. Qed.

Definition stock_phase_initial_value option := if Z.eqb option 0 then -1 else 1.
Definition stock_phase_default_to phase alternative := if Z.eqb phase 0 then alternative else phase.
Definition stock_phase_before_fallback option (force_saved force_initial use_target : bool) saved forced target :=
  let p := if force_saved then saved else 0 in
  let p := stock_phase_default_to p forced in
  let p := if Z.eqb p 0 && force_initial then stock_phase_initial_value option else p in
  if Z.eqb p 0 && use_target then target else p.
Definition stock_phase_fallback_value option stubborn rephase rephased saved :=
  let initial := stock_phase_initial_value option in
  let selector := Z.land (Z.shiftr rephased 1) 7 in
  if negb (Z.eqb stubborn 0) && Z.eqb rephase 2 then
    if Z.eqb selector 1 then initial else if Z.eqb selector 5 then -initial else saved
  else saved.
Definition stock_phase_choice option (force_saved force_initial use_target : bool)
    saved forced target stubborn rephase rephased :=
  let early := stock_phase_before_fallback option force_saved force_initial use_target saved forced target in
  let p := stock_phase_default_to early (stock_phase_fallback_value option stubborn rephase rephased saved) in
  stock_phase_default_to p (stock_phase_initial_value option).

Lemma stock_phase_choice_sign option force_saved force_initial target_flag saved forced target stubborn rephase rephased :
  -1 <= saved <= 1 -> -1 <= forced <= 1 -> -1 <= target <= 1 ->
  let sign := stock_phase_choice option force_saved force_initial target_flag saved forced target stubborn rephase rephased in
  sign = -1 \/ sign = 1.
Proof.
  intros Hsaved Hforced Htarget.
  unfold stock_phase_choice, stock_phase_before_fallback, stock_phase_fallback_value,
    stock_phase_default_to, stock_phase_initial_value.
  repeat match goal with
  | |- context [if ?b then _ else _] => destruct b eqn:?
  end.
  all: repeat match goal with
  | H : (_ =? _)%Z = true |- _ => apply Z.eqb_eq in H
  | H : (_ =? _)%Z = false |- _ => apply Z.eqb_neq in H
  end; lia.
Qed.

Section PhaseTables.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_phases_address (this : ptr) :=
    this ,, @o_field σ (Field stock_internal_class (field_name.Id "phases")).
  Definition stock_phase_vector_address (this : ptr) member :=
    stock_phases_address this ,, @o_field σ (Field stock_phases_class (field_name.Id member)).
  Definition stock_phasesR (this : ptr) q : mpred :=
    (stock_phases_address this |-> structR stock_phases_class q$m)%I.
  Definition stock_phase_vectorR (this buffer : ptr) member qs qb : mpred :=
    (stock_phase_vector_address this member |->
      indexed_bufferR stock_phase_vector_class Tschar "__begin_" qs qb buffer)%I.

  Local Lemma wp_stock_phase_vector_receiver tu ρ (this : ptr) member qo qph K :
    _this ρ = this ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let H := stock_phasesR this qph in
    O ** H ** reference_to (Tnamed stock_phase_vector_class) (stock_phase_vector_address this member) **
    (O -* H -* K (stock_phase_vector_address this member) FreeTemps.id)
    |-- read_arrow tu ρ false (stock_phase_vector member) K.
  Proof.
    intros Hthis O H. iIntros "(HO & Hph & #Hvec & HK)".
    iDestruct (structR_reference_to with "HO") as "#Hobj".
    iDestruct (structR_reference_to with "Hph") as "#Hphref".
    cbn [read_arrow]. iApply wp_glval_lval; [reflexivity|].
    unfold stock_phase_vector. iApply wp_lval_member; [reflexivity|].
    cbn [read_arrow]. iApply wp_glval_lval; [reflexivity|].
    unfold stock_phases_object.
    iApply (wp_stock_embedded_references with "[$Hobj $Hphref HO Hph HK]"); [exact Hthis|].
    iSplitR; [done|]. cbn [read_decl erase_qualifiers]. iSplitR; [iExact "Hvec"|].
    iApply ("HK" with "HO Hph").
  Qed.

  Lemma wp_stock_phase_slot_at tu (Hversion : language_version tu = lang_version.Cpp17)
      ρ (this buffer : ptr) member qo qph qs qb idx arg (I : mpred) K :
    _this ρ = this -> 0 <= idx -> int_bound idx -> type_of arg = Tint ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let H := stock_phasesR this qph in
    let V := stock_phase_vectorR this buffer member qs qb in
    let slot := buffer .[ Tschar ! idx ] in
    (forall K_e, I ** (Forall ft, [| ft_nop tu ft |] -* I -* K_e (Vint idx) ft)
      |-- wp_operand tu ρ arg K_e) ->
    denoteModule stock_decision_tu ** O ** H ** V ** I ** reference_to Tschar slot **
    (Forall ft, [| ft_nop tu ft |] -* O -* H -* V -* I -* K slot ft)
    |-- wp_lval tu ρ (stock_phase_slot_at member arg) K.
  Proof.
    intros Hthis Hnonnegative Hbound Htype O H V slot Harg.
    iIntros "(#Hmod & HO & Hph & HV & HI & #Hslot & HK)".
    unfold stock_phase_slot_at. iApply wp_lval_operator_call. unfold wp_operator_call.
    rewrite Hversion. iIntros "_". unfold wp_mcall. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    iEval (unfold V, stock_phase_vectorR, indexed_bufferR; rewrite _at_sep) in "HV".
    iDestruct "HV" as "[Hvec Hbuf]".
    iDestruct (structR_reference_to with "Hvec") as "#Hvecref".
    iApply (wp_stock_phase_vector_receiver with "[$HO $Hph $Hvecref Hvec Hbuf HI HK]"); [exact Hthis|].
    iIntros "HO Hph".
    iIntros (pre post e Hargs).
    destruct pre as [|dummy [|extra ?]]; inversion Hargs; subst post e; simpl.
    iIntros (pa). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_positive_index_cast tu ρ arg idx I with "[$HI HO Hph Hvec Hbuf HK]");
      [exact Htype|exact Hnonnegative|exact Hbound|exact Harg|].
    iIntros (ft Hft) "HI HA". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HA".
    unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_decision_tu stock_phase_vector_index_name
      stock_phase_vector_index_ast stock_phase_vector_class (Tref Tschar) [Tulong]
      [stock_phase_vector_address this member; pa] with "[$Hmod Hvec Hbuf HA HO Hph HI HK]");
      [exact stock_phase_vector_index_in_tu|reflexivity|eexists; reflexivity|].
    unfold stock_phase_vector_index_ast.
    iApply (wp_indexed_buffer_method with "[$HA $Hslot Hvec Hbuf HO Hph HI HK]"); [reflexivity|].
    iSplitL "Hvec Hbuf"; [unfold indexed_bufferR; rewrite _at_sep; iFrame|].
    iIntros (r) "HV HA Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy tu
        (zip_with (fun '(ty, _) p => (ty, p)) [(Tulong, Ecast (Cintegral Tulong) arg)] [pa])) =
      (FreeTemps.delete None Tulong pa >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "HA". iFrame "HA".
    iApply interp_intro_id. iExists slot. iFrame "Hret".
    iApply ("HK" with "[] HO Hph HV HI").
    iPureIntro. repeat apply ft_nop_seq; first [exact Hft|apply ft_nop_id].
  Qed.

  Theorem wp_stock_phase_read ρ (this pi buffer : ptr) member qo qph qs qb qi qc idx z K :
    _this ρ = this -> _local ρ "idx" = pi -> 0 <= idx -> int_bound idx -> -128 <= z <= 127 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let H := stock_phasesR this qph in
    let V := stock_phase_vectorR this buffer member qs qb in
    let I := (pi |-> primR Tint qi$m (Vint idx))%I in
    let C := (buffer .[ Tschar ! idx ] |-> primR Tschar qc$m (Vint z))%I in
    denoteModule stock_decision_tu ** O ** H ** V ** I ** C **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* O -* H -* V -* I -* C -* K (Vint z) ft)
    |-- wp_operand stock_decision_tu ρ (stock_phase_read member) K.
  Proof.
    intros Hthis Hlocal Hidx Hbound Hz O H V I C.
    iIntros "(#Hmod & HO & Hph & HV & HI & HC & HK)".
    iDestruct (observe (reference_to Tschar _) with "HC") as "#Hslot".
    unfold stock_phase_read. iApply wp_operand_cast_integral. iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|].
    unfold stock_phase_slot.
    iApply (wp_stock_phase_slot_at stock_decision_tu eq_refl ρ this buffer member qo qph qs qb idx stock_phase_index I
      with "[$Hmod $HO $Hph $HV $HI $Hslot HC HK]");
      [exact Hthis|exact Hidx|exact Hbound|reflexivity| |].
    { intros K_e. iIntros "[HI HK]". unfold stock_phase_index.
      iApply (wp_op_local_int with "[$HI HK]"); [exact Hlocal|].
      iIntros "HI". iApply ("HK" with "[] HI"). iPureIntro. apply ft_nop_id. }
    iIntros (ft Hft) "HO Hph HV HI".
    iExists (Vint z). iSplit.
    - iExists (cQp.mk false qc). iFrame "HC".
    - iExists (Vint z). iSplitR.
      + iPureIntro. unfold conv_int. split.
        * rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia.
        * split; [apply int_bound_has_type; unfold int_bound; lia|reflexivity].
      + iApply ("HK" with "[%] HO Hph HV HI HC"); exact Hft.
  Qed.
End PhaseTables.

Section PhaseOperands.
  Context `{Σ : cpp_logic} {σ : genv}.

  Lemma wp_stock_phase_option_value ρ (this : ptr) qo qs qv field value K :
    _this ρ = this ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let F := stock_random_flagR this qs qv field value in
    O ** F ** (O -* F -* K (Vint value) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ (stock_phase_option field) K.
  Proof.
    intros Hthis O F. iIntros "(HO & [Hopts Hflag] & HK)".
    unfold stock_phase_option, stock_decision_this.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_member; [reflexivity|]. cbn [read_arrow].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_internal_class this qo false
      with "[$HO Hopts Hflag HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers].
    iDestruct (structR_reference_to with "Hopts") as "#Hoptsref".
    iSplitR; [iExact "Hoptsref"|]. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tint _) with "Hflag") as "#Hflagref".
    iSplitR; [iExact "Hflagref"|]. iExists (Vint value). iSplit.
    - iExists (cQp.mk false qv). iFrame "Hflag".
    - iApply ("HK" with "HO [$Hopts $Hflag]").
  Qed.

  Theorem wp_stock_phase_initial_value ρ (this : ptr) qo qs qv option K :
    _this ρ = this ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let F := stock_random_flagR this qs qv "phase" option in
    O ** F **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* O -* F -*
      K (Vint (stock_phase_initial_value option)) ft)
    |-- wp_operand stock_decision_tu ρ stock_phase_initial K.
  Proof.
    intros Hthis O F. iIntros "(HO & HF & HK)".
    unfold stock_phase_initial. iApply wp_operand_condition. iApply wp_operand_cast_int2bool.
    iApply (wp_stock_phase_option_value with "[$HO $HF HK]"); [exact Hthis|].
    iIntros "HO HF".
    assert (Htest : bool_decide (option <> 0) = negb (Z.eqb option 0)).
    { destruct (Z.eqb_spec option 0); [rewrite bool_decide_false|rewrite bool_decide_true]; intuition. }
    cbn [is_true]. rewrite Htest. unfold stock_phase_initial_value.
    assert (Hone : int_bound 1) by (unfold int_bound; lia).
    destruct (Z.eqb option 0).
    - iApply wp_operand_unop. iApply (wp_op_int _ _ 1); [exact Hone|].
      iExists (Vint (-1)). iSplitR.
      + iPureIntro. apply eval_minus_int; [now apply int_bound_has_type|reflexivity|].
        apply int_bound_has_type. unfold int_bound. lia.
      + iApply ("HK" with "[] HO HF"). iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
    - iApply (wp_op_int _ _ 1); [exact Hone|].
      iApply ("HK" with "[] HO HF"). iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Theorem wp_stock_phase_result ρ (pp pi : ptr) qphase qidx phase idx K :
    _local ρ "phase" = pp -> _local ρ "idx" = pi ->
    -1 <= phase <= 1 -> 0 <= idx -> int_bound idx ->
    let P := (pp |-> primR Tint qphase$m (Vint phase))%I in
    let I := (pi |-> primR Tint qidx$m (Vint idx))%I in
    P ** I **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* P -* I -* K (Vint (phase * idx)) ft)
    |-- wp_operand stock_decision_tu ρ stock_phase_result K.
  Proof.
    intros Hphase Hidx Hsign Hnonnegative Hbound P I.
    iIntros "(HP & HI & HK)". unfold stock_phase_result, stock_phase_read_local, stock_phase_index.
    iApply (wp_stock_heap_unsigned_binop _ Bmul _ _ phase idx Tint _ _ (P ** I)%I
      with "[$HP $HI HK]"); [reflexivity|reflexivity|eexists; split; reflexivity| | | |].
    - apply eval_mul; [apply int_bound_has_type; unfold int_bound; lia|
        now apply int_bound_has_type|reflexivity|].
      apply int_bound_has_type. unfold int_bound in *. nia.
    - intros K_e. iIntros "([HP HI] & HK)".
      iApply (wp_op_local_int with "[$HP HI HK]"); [exact Hphase|].
      iIntros "HP". iApply ("HK" with "[] [$HP $HI]"). iPureIntro. apply ft_nop_id.
    - intros K_e. iIntros "([HP HI] & HK)".
      iApply (wp_op_local_int with "[$HI HP HK]"); [exact Hidx|].
      iIntros "HI". iApply ("HK" with "[] [$HP $HI]"). iPureIntro. apply ft_nop_id.
    - iIntros (ft Hft) "[HP HI]". iApply ("HK" with "[%] HP HI"). exact Hft.
  Qed.
End PhaseOperands.

Section PeriodicPhaseOperand.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_phase_case_expr ρ (this : ptr) qo qs qr rephased K :
    _this ρ = this -> 0 <= rephased <= 9223372036854775807 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let R := stock_internal_nested_longR this "stats" "rephased" stock_phase_stats_class qs qr rephased in
    O ** R **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* O -* R -*
      K (Vint (Z.land (Z.shiftr rephased 1) 7)) ft)
    |-- wp_operand stock_decision_tu ρ stock_phase_case_expr K.
  Proof.
    intros Hthis Hrange O R.
    set (shifted := Z.shiftr rephased 1).
    assert (Hshifted : 0 <= shifted <= 9223372036854775807).
    { unfold shifted. rewrite Z.shiftr_div_pow2; [|lia]. change (0 <= rephased / 2 <= 9223372036854775807).
      split; [apply Z.div_pos|apply Z.div_le_upper_bound]; lia. }
    set (P := (O ** R)%I).
    assert (Hone : int_bound 1) by (unfold int_bound; lia).
    assert (Hseven : int_bound 7) by (unfold int_bound; lia).
    iIntros "(HO & HR & HK)". unfold stock_phase_case_expr.
    iApply (wp_stock_heap_unsigned_binop _ Band _ _ shifted 7 Tlonglong _ _ P
      with "[$HO $HR HK]"); [reflexivity|reflexivity|eexists; split; reflexivity| | | |].
    - eapply eval_and; [typeclasses eauto|apply stock_longlong_type; lia|apply stock_longlong_type; lia].
    - intros K_s. unfold P. iIntros "((HO & HR) & HK)".
      assert (Hshr : eval_binop_pure stock_decision_tu Bshr Tlonglong Tint Tlonglong
        (Vint rephased) (Vint 1) (Vint shifted)).
      { eapply eval_shr with (w := int_rank.Ilonglong) (sgn := Signed);
          [typeclasses eauto|reflexivity|change (0 <= 1 < 64); lia|change (0 <= rephased); lia|
           apply stock_longlong_type; lia|now apply int_bound_has_type|apply stock_longlong_type; lia]. }
      iApply wp_operand_binop; [reflexivity|].
      cbn [evaluation_order.order_of evaluation_order.since_cpp17 WPE.eval2]. unfold WPE.Mseq.
      iApply (wp_stock_internal_nested_long with "[$HO $HR HK]"); [exact Hthis|].
      iIntros "HO HR". iApply (wp_op_int _ _ 1); [exact Hone|].
      iExists (Vint shifted). iSplitR.
      + iSplitR; [iLeft; iPureIntro; exact Hshr|done].
      + iApply ("HK" with "[] [$HO $HR]"). iPureIntro. apply ft_nop_seq; apply ft_nop_id.
    - intros K_m. unfold P. iIntros "((HO & HR) & HK)".
      iApply wp_operand_cast_integral. iApply (wp_op_int _ _ 7); [exact Hseven|].
      iExists (Vint 7). iSplitR.
      + iPureIntro. unfold conv_int. split; [now apply int_bound_has_type|].
        split; [apply stock_longlong_type; lia|reflexivity].
      + iApply ("HK" with "[] [$HO $HR]"). iPureIntro. apply ft_nop_id.
    - iIntros (ft Hft) "[HO HR]". iApply ("HK" with "[%] HO HR"). exact Hft.
  Qed.
End PeriodicPhaseOperand.

Section PhaseBranches.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_phase_zero ρ (pp : ptr) q z K :
    _local ρ "phase" = pp ->
    let P := (pp |-> primR Tint q$m (Vint z))%I in
    P ** (P -* K (Vbool (Z.eqb z 0)) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ stock_phase_zero K.
  Proof.
    intros Hphase P. iIntros "[HP HK]".
    unfold stock_phase_zero, stock_phase_read_local.
    iApply wp_operand_unop. iApply wp_operand_cast_int2bool.
    iApply (wp_op_local_int with "[$HP HK]"); [exact Hphase|].
    iIntros "HP". iExists (Vbool (Z.eqb z 0)). iSplitR.
    - iPureIntro. replace (Z.eqb z 0) with (negb (bool_decide (z <> 0))).
      + apply eval_not_bool.
      + destruct (Z.eqb_spec z 0); [rewrite bool_decide_false|rewrite bool_decide_true]; intuition.
    - iApply ("HK" with "HP").
  Qed.

  Local Lemma wp_stock_phase_set_when ρ (pp : ptr) test rhs (logged : bool) old new (b : bool)
      (P : mpred) rest (K : Kpred) :
    _local ρ "phase" = pp ->
    let M n := (pp |-> primR Tint 1$m (Vint n))%I in
    let tail := if logged then [stock_evsids_release_log] else [] in
    (forall K_t, M old ** P **
      (Forall ft, [| ft_nop stock_decision_tu ft |] -* M old -* P -* K_t (Vbool b) ft)
      |-- wp_operand stock_decision_tu ρ test K_t) ->
    (b = true -> forall K_e, M old ** P **
      (Forall ft, [| ft_nop stock_decision_tu ft |] -* M old -* P -* K_e (Vint new) ft)
      |-- wp_operand stock_decision_tu ρ rhs K_e) ->
    M old ** P ** (M (if b then new else old) -* P -* wp_block stock_decision_tu ρ rest K)
    |-- wp_block stock_decision_tu ρ (Sif None None test (Sseq (stock_phase_set rhs :: tail)) Sskip :: rest) K.
  Proof.
    intros Hphase M tail Htest Hrhs.
    set (Post := (M (if b then new else old) -* P -* wp_block stock_decision_tu ρ rest K)%I).
    set (State := (M old ** P ** Post)%I).
    iApply (wp_block_if stock_decision_tu ρ _ _ _ _ _ b State State).
    - intros K_t. iIntros "((HM & HP & Hpost) & HK)".
      iApply (Htest with "[$HM $HP Hpost HK]").
      iIntros (ft Hft) "HM HP". unfold State.
      iApply ("HK" with "[%] [$HM $HP $Hpost]"). exact Hft.
    - intros Hb. iIntros "(HM & HP & Hpost)". iApply wp_seq.
      unfold stock_phase_set.
      iApply (wp_block_assign_local_int stock_decision_tu ρ "phase" rhs tail _ pp old new
        (P ** Post)%I (P ** Post)%I);
        [reflexivity|exact Hphase| | |iFrame].
      + intros K_e. iIntros "(HM & [HP Hpost] & HK)".
        iApply (Hrhs Hb with "[$HM $HP Hpost HK]").
        iIntros (ft Hft) "HM HP". iApply ("HK" with "[%] HM [$HP $Hpost]"). exact Hft.
      + iIntros "(HM & HP & Hpost)".
        assert (Htail : M new ** P ** Post |-- Kseq (wp_block stock_decision_tu ρ rest) K Normal).
        { simpl. iIntros "(HM & HP & Hpost)".
          iEval (unfold Post; rewrite Hb) in "Hpost".
          iApply ("Hpost" with "HM HP"). }
        unfold tail. destruct logged.
        * rewrite wp_block_unfold. iModIntro. iNext. iModIntro.
          iApply wp_stock_evsids_release_log. simpl. iApply wp_block_fupd_mono. iApply wp_block_nil.
          iApply (Htail with "[$HM $HP $Hpost]").
        * iApply wp_block_nil. iApply (Htail with "[$HM $HP $Hpost]").
    - intros Hb. iApply wp_skip_seq. iIntros "(HM & HP & Hpost)".
      iEval (unfold Post; rewrite Hb) in "Hpost".
      iApply ("Hpost" with "HM HP").
  Qed.

  Definition stock_force_savedR (this : ptr) q force :=
    (this ,, @o_field σ (Field stock_internal_class (field_name.Id "force_saved_phase")) |->
      primR Tbool q$m (Vbool force))%I.

  Theorem wp_stock_phase_saved_branch ρ (this pi pp buffer : ptr)
      qo qph qs qb qi qc qforce idx saved force old rest (K : Kpred) :
    _this ρ = this -> _local ρ "idx" = pi -> _local ρ "phase" = pp ->
    0 <= idx -> int_bound idx -> -128 <= saved <= 127 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let H := stock_phasesR this qph in
    let V := stock_phase_vectorR this buffer "saved" qs qb in
    let I := (pi |-> primR Tint qi$m (Vint idx))%I in
    let C := (buffer .[ Tschar ! idx ] |-> primR Tschar qc$m (Vint saved))%I in
    let B := stock_force_savedR this qforce force in
    let P := (denoteModule stock_decision_tu ** O ** H ** V ** I ** C ** B)%I in
    let M n := (pp |-> primR Tint 1$m (Vint n))%I in
    M old ** P ** (M (if force then saved else old) -* P -* wp_block stock_decision_tu ρ rest K)
    |-- wp_block stock_decision_tu ρ (stock_phase_saved_branch :: rest) K.
  Proof.
    intros Hthis Hi Hp Hidx Hbound Hsaved O H V I C B P M.
    unfold stock_phase_saved_branch. iApply (wp_stock_phase_set_when _ _ _ _ true old saved force P);
      [exact Hp| |].
    - intros K_t. unfold P. iIntros "(HM & (#Hmod & HO & Hph & HV & HI & HC & HB) & HK)".
      unfold stock_phase_force_saved, stock_decision_this.
      iApply (wp_op_field_bool stock_decision_tu ρ stock_internal_class "force_saved_phase" false
        this qforce qo with "[$HB $HO HM Hph HV HI HC HK]"); [exact Hthis|].
      iIntros "HB HO". iApply ("HK" with "[] HM [$Hmod $HO $Hph $HV $HI $HC $HB]").
      iPureIntro. apply ft_nop_id.
    - intros _ K_e. unfold P. iIntros "(HM & (#Hmod & HO & Hph & HV & HI & HC & HB) & HK)".
      iApply (wp_stock_phase_read with "[$Hmod $HO $Hph $HV $HI $HC HM HB HK]");
        [exact Hthis|exact Hi|exact Hidx|exact Hbound|exact Hsaved|].
      iIntros (ft Hft) "HO Hph HV HI HC".
      iApply ("HK" with "[%] HM [$Hmod $HO $Hph $HV $HI $HC $HB]"). exact Hft.
  Qed.

  Theorem wp_stock_phase_forced_branch ρ (this pi pp buffer : ptr)
      qo qph qs qb qi qc idx forced old rest (K : Kpred) :
    _this ρ = this -> _local ρ "idx" = pi -> _local ρ "phase" = pp ->
    0 <= idx -> int_bound idx -> -128 <= forced <= 127 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let H := stock_phasesR this qph in
    let V := stock_phase_vectorR this buffer "forced" qs qb in
    let I := (pi |-> primR Tint qi$m (Vint idx))%I in
    let C := (buffer .[ Tschar ! idx ] |-> primR Tschar qc$m (Vint forced))%I in
    let P := (denoteModule stock_decision_tu ** O ** H ** V ** I ** C)%I in
    let M n := (pp |-> primR Tint 1$m (Vint n))%I in
    M old ** P ** (M (stock_phase_default_to old forced) -* P -* wp_block stock_decision_tu ρ rest K)
    |-- wp_block stock_decision_tu ρ (stock_phase_forced_branch :: rest) K.
  Proof.
    intros Hthis Hi Hp Hidx Hbound Hforced O H V I C P M.
    unfold stock_phase_forced_branch, stock_phase_default_to.
    iApply (wp_stock_phase_set_when _ _ _ _ true old forced (Z.eqb old 0) P); [exact Hp| |].
    - intros K_t. iIntros "(HM & HP & HK)".
      iApply (wp_stock_phase_zero with "[$HM HP HK]"); [exact Hp|].
      iIntros "HM". iApply ("HK" with "[] HM HP"). iPureIntro. apply ft_nop_id.
    - intros _ K_e. unfold P. iIntros "(HM & (#Hmod & HO & Hph & HV & HI & HC) & HK)".
      iApply (wp_stock_phase_read with "[$Hmod $HO $Hph $HV $HI $HC HM HK]");
        [exact Hthis|exact Hi|exact Hidx|exact Hbound|exact Hforced|].
      iIntros (ft Hft) "HO Hph HV HI HC".
      iApply ("HK" with "[%] HM [$Hmod $HO $Hph $HV $HI $HC]"). exact Hft.
  Qed.

  Local Lemma wp_stock_phase_zero_and ρ (pp : ptr) alt (b : bool) old q (P : mpred) K :
    _local ρ "phase" = pp ->
    (forall K_b, P ** (P -* K_b (Vbool b) FreeTemps.id)
      |-- wp_operand stock_decision_tu ρ alt K_b) ->
    let M := (pp |-> primR Tint q$m (Vint old))%I in
    M ** P ** (Forall ft, [| ft_nop stock_decision_tu ft |] -* M -* P -*
      K (Vbool (Z.eqb old 0 && b)) ft)
    |-- wp_operand stock_decision_tu ρ (Eseqand stock_phase_zero alt) K.
  Proof.
    intros Hphase Halt M. iIntros "(HM & HP & HK)".
    iApply wp_operand_seqand. iApply (wp_stock_phase_zero with "[$HM HP HK]"); [exact Hphase|].
    iIntros "HM". destruct (Z.eqb old 0); cbn [is_true andb].
    - iApply (Halt with "[$HP HM HK]"). iIntros "HP". destruct b; cbn [is_true].
      all: iApply ("HK" with "[] HM HP"); iPureIntro; apply ft_nop_seq; apply ft_nop_id.
    - iApply ("HK" with "[] HM HP"). iPureIntro. apply ft_nop_id.
  Qed.

  Local Lemma wp_stock_phase_read_initial ρ (pinit : ptr) q initial K :
    _local ρ "initial_phase" = pinit ->
    let J := (pinit |-> primR Tint q$c (Vint initial))%I in
    J ** (J -* K (Vint initial) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ stock_phase_read_initial K.
  Proof.
    intros Hinit J. iIntros "[HJ HK]". unfold stock_phase_read_initial.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_var. rewrite Hinit. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tint _) with "HJ") as "#Hptr".
    iSplitR; [iExact "Hptr"|]. iExists (Vint initial). iSplit.
    - iExists (cQp.mk true q). iFrame "HJ".
    - iApply ("HK" with "HJ").
  Qed.

  Theorem wp_stock_phase_option_branch ρ (this pp pinit : ptr)
      qo qopts qflag qinit option initial old rest (K : Kpred) :
    _this ρ = this -> _local ρ "phase" = pp -> _local ρ "initial_phase" = pinit ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let F := stock_random_flagR this qopts qflag "forcephase" option in
    let J := (pinit |-> primR Tint qinit$c (Vint initial))%I in
    let P := (O ** F ** J)%I in
    let M n := (pp |-> primR Tint 1$m (Vint n))%I in
    let b := Z.eqb old 0 && bool_decide (option <> 0) in
    M old ** P ** (M (if b then initial else old) -* P -* wp_block stock_decision_tu ρ rest K)
    |-- wp_block stock_decision_tu ρ (stock_phase_option_branch :: rest) K.
  Proof.
    intros Hthis Hphase Hinit O F J P M b.
    unfold stock_phase_option_branch.
    iApply (wp_stock_phase_set_when _ _ _ _ true old initial b P); [exact Hphase| |].
    - intros K_t. apply wp_stock_phase_zero_and; [exact Hphase|].
      intros K_b. unfold P. iIntros "((HO & HF & HJ) & HK)".
      iApply wp_operand_cast_int2bool.
      iApply (wp_stock_phase_option_value with "[$HO $HF HJ HK]"); [exact Hthis|].
      iIntros "HO HF". iApply ("HK" with "[$HO $HF $HJ]").
    - intros _ K_e. unfold P. iIntros "(HM & (HO & HF & HJ) & HK)".
      iApply (wp_stock_phase_read_initial with "[$HJ HM HO HF HK]"); [exact Hinit|].
      iIntros "HJ". iApply ("HK" with "[] HM [$HO $HF $HJ]").
      iPureIntro. apply ft_nop_id.
  Qed.

  Theorem wp_stock_phase_target_branch ρ (this pi pp pt buffer : ptr)
      qo qph qs qb qi qc qt idx target use_target old rest (K : Kpred) :
    _this ρ = this -> _local ρ "idx" = pi -> _local ρ "phase" = pp ->
    _local ρ "target" = pt -> 0 <= idx -> int_bound idx -> -128 <= target <= 127 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let H := stock_phasesR this qph in
    let V := stock_phase_vectorR this buffer "target" qs qb in
    let I := (pi |-> primR Tint qi$m (Vint idx))%I in
    let C := (buffer .[ Tschar ! idx ] |-> primR Tschar qc$m (Vint target))%I in
    let T := (pt |-> primR Tbool qt$m (Vbool use_target))%I in
    let P := (denoteModule stock_decision_tu ** O ** H ** V ** I ** C ** T)%I in
    let M n := (pp |-> primR Tint 1$m (Vint n))%I in
    let b := Z.eqb old 0 && use_target in
    M old ** P ** (M (if b then target else old) -* P -* wp_block stock_decision_tu ρ rest K)
    |-- wp_block stock_decision_tu ρ (stock_phase_target_branch :: rest) K.
  Proof.
    intros Hthis Hidx Hphase Htarget Hnonnegative Hbound Hz O H V I C T P M b.
    unfold stock_phase_target_branch.
    iApply (wp_stock_phase_set_when _ _ _ _ false old target b P); [exact Hphase| |].
    - intros K_t. apply wp_stock_phase_zero_and; [exact Hphase|].
      intros K_b. unfold P. iIntros "((#Hmod & HO & Hph & HV & HI & HC & HT) & HK)".
      iApply (wp_op_local_bool with "[$HT HO Hph HV HI HC HK]"); [exact Htarget|].
      iIntros "HT". iApply ("HK" with "[$Hmod $HO $Hph $HV $HI $HC $HT]").
    - intros _ K_e. unfold P. iIntros "(HM & (#Hmod & HO & Hph & HV & HI & HC & HT) & HK)".
      iApply (wp_stock_phase_read with "[$Hmod $HO $Hph $HV $HI $HC HM HT HK]");
        [exact Hthis|exact Hidx|exact Hnonnegative|exact Hbound|exact Hz|].
      iIntros (ft Hft) "HO Hph HV HI HC".
      iApply ("HK" with "[%] HM [$Hmod $HO $Hph $HV $HI $HC $HT]"). exact Hft.
  Qed.
End PhaseBranches.

Definition stock_phase_priority := [stock_phase_saved_branch; release_assert; stock_phase_forced_branch;
  stock_phase_option_branch; stock_phase_target_branch].

Section PhasePriority.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_phase_entryR (this buffer : ptr) member qs qb qc idx z :=
    (stock_phase_vectorR this buffer member qs qb **
     buffer .[ Tschar ! idx ] |-> primR Tschar qc$m (Vint z))%I.

  Theorem wp_stock_phase_priority ρ (this pi pp pinit pt saved_buf forced_buf target_buf : ptr)
      qo qph qi qinit qt qsave qsavebuf qsavecell qforcevec qforcebuf qforcecell
      qtarg qtargbuf qtargcell qforce_saved qopts qforcephase
      idx option force_initial saved forced target force_saved use_target rest (K : Kpred) :
    _this ρ = this -> _local ρ "idx" = pi -> _local ρ "phase" = pp ->
    _local ρ "initial_phase" = pinit -> _local ρ "target" = pt -> 0 <= idx -> int_bound idx ->
    -128 <= saved <= 127 -> -128 <= forced <= 127 -> -128 <= target <= 127 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let H := stock_phasesR this qph in
    let I := (pi |-> primR Tint qi$m (Vint idx))%I in
    let J := (pinit |-> primR Tint qinit$c (Vint (stock_phase_initial_value option)))%I in
    let T := (pt |-> primR Tbool qt$m (Vbool use_target))%I in
    let S := stock_phase_entryR this saved_buf "saved" qsave qsavebuf qsavecell idx saved in
    let F := stock_phase_entryR this forced_buf "forced" qforcevec qforcebuf qforcecell idx forced in
    let A := stock_phase_entryR this target_buf "target" qtarg qtargbuf qtargcell idx target in
    let B := stock_force_savedR this qforce_saved force_saved in
    let C := stock_random_flagR this qopts qforcephase "forcephase" force_initial in
    let M p := (pp |-> primR Tint 1$m (Vint p))%I in
    let P := (O ** H ** I ** J ** T ** S ** F ** A ** B ** C)%I in
    let selected := stock_phase_before_fallback option force_saved (bool_decide (force_initial <> 0))
      use_target saved forced target in
    denoteModule stock_decision_tu ** M 0 ** P **
    (M selected -* P -* wp_block stock_decision_tu ρ rest K)
    |-- wp_block stock_decision_tu ρ (stock_phase_priority ++ rest) K.
  Proof.
    intros Hthis Hidx Hphase Hinit Htarget Hnonnegative Hbound Hsaved Hforced Htarg O H I J T S F A B C M P selected.
    iIntros "(#Hmod & Hphase & (HO & Hph & HI & HJ & HT & HS & HF & HA & HB & HC) & HK)".
    unfold stock_phase_priority. cbn [app].
    iDestruct "HS" as "[HSvec HScell]".
    iApply (wp_stock_phase_saved_branch with "[$Hphase $Hmod $HO $Hph $HSvec $HI $HScell $HB HJ HT HF HA HC HK]");
      [exact Hthis|exact Hidx|exact Hphase|exact Hnonnegative|exact Hbound|exact Hsaved|].
    iIntros "Hphase (_ & HO & Hph & HSvec & HI & HScell & HB)".
    iApply wp_stock_release_assert.
    iDestruct "HF" as "[HFvec HFcell]".
    iApply (wp_stock_phase_forced_branch with "[$Hphase $Hmod $HO $Hph $HFvec $HI $HFcell HSvec HScell HB HJ HT HA HC HK]");
      [exact Hthis|exact Hidx|exact Hphase|exact Hnonnegative|exact Hbound|exact Hforced|].
    iIntros "Hphase (_ & HO & Hph & HFvec & HI & HFcell)".
    iApply (wp_stock_phase_option_branch with "[$Hphase $HO $HC $HJ Hph HSvec HScell HB HFvec HFcell HI HT HA HK]");
      [exact Hthis|exact Hphase|exact Hinit|].
    iIntros "Hphase (HO & HC & HJ)".
    iDestruct "HA" as "[HAvec HAcell]".
    iApply (wp_stock_phase_target_branch with "[$Hphase $Hmod $HO $Hph $HAvec $HI $HAcell $HT HSvec HScell HB HFvec HFcell HJ HC HK]");
      [exact Hthis|exact Hidx|exact Hphase|exact Htarget|exact Hnonnegative|exact Hbound|exact Htarg|].
    iIntros "Hphase (_ & HO & Hph & HAvec & HI & HAcell & HT)".
    iApply ("HK" with "[Hphase] [HO Hph HI HJ HT HSvec HScell HFvec HFcell HAvec HAcell HB HC]").
    - iExact "Hphase".
    - unfold P, S, F, A, stock_phase_entryR. iFrame.
  Qed.
End PhasePriority.

Definition stock_phase_periodic_rhs selector :=
  if Z.eqb selector 1 then stock_phase_read_initial
  else if Z.eqb selector 5 then Eunop Uminus stock_phase_read_initial Tint
  else stock_phase_read "saved".

Definition stock_phase_periodic_value selector initial saved :=
  if Z.eqb selector 1 then initial
  else if Z.eqb selector 5 then -initial
  else saved.

Section PeriodicPhaseSwitch.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_phase_set_and_break ρ (pp : ptr) rhs old new (P : mpred) tail (K : Kpred) :
    _local ρ "phase" = pp ->
    let M n := (pp |-> primR Tint 1$m (Vint n))%I in
    (forall K_e, P ** (Forall ft, [| ft_nop stock_decision_tu ft |] -* P -* K_e (Vint new) ft)
      |-- wp_operand stock_decision_tu ρ rhs K_e) ->
    M old ** P ** (M new -* P -* K Normal)
    |-- wp_block stock_decision_tu ρ (stock_phase_set rhs :: Sbreak :: tail) (Kswitch K).
  Proof.
    intros Hphase M Hrhs. iIntros "(HM & HP & HK)".
    set (Post := (M new -* P -* K Normal)%I).
    unfold stock_phase_set.
    iApply (wp_block_assign_local_int stock_decision_tu ρ "phase" rhs _ _ pp old new
      (P ** Post)%I (P ** Post)%I); [reflexivity|exact Hphase| | |iFrame].
    - intros K_e. iIntros "(HM & [HP Hpost] & HK)".
      iApply (Hrhs with "[$HP HM Hpost HK]"). iIntros (ft Hft) "HP".
      iApply ("HK" with "[%] HM [$HP $Hpost]"). exact Hft.
    - iIntros "(HM & HP & Hpost)".
      rewrite wp_block_unfold. iModIntro. iNext. iModIntro.
      iApply wp_break. iNext. simpl. iModIntro. unfold Kswitch, KP. simpl.
      iApply ("Hpost" with "HM HP").
  Qed.

  Theorem wp_stock_phase_periodic_switch ρ (this pp : ptr) qo qs qr rephased old initial saved
      (P : mpred) (K : Kpred) :
    _this ρ = this -> _local ρ "phase" = pp -> 0 <= rephased <= 9223372036854775807 ->
    let selector := Z.land (Z.shiftr rephased 1) 7 in
    let phase := stock_phase_periodic_value selector initial saved in
    let M n := (pp |-> primR Tint 1$m (Vint n))%I in
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let R := stock_internal_nested_longR this "stats" "rephased" stock_phase_stats_class qs qr rephased in
    (forall K_e, O ** P **
      (Forall ft, [| ft_nop stock_decision_tu ft |] -* O -* P -* K_e (Vint phase) ft)
      |-- wp_operand stock_decision_tu ρ (stock_phase_periodic_rhs selector) K_e) ->
    M old ** O ** R ** P ** (M phase -* O -* R -* P -* K Normal)
    |-- wp stock_decision_tu ρ stock_phase_periodic_switch K.
  Proof.
    intros Hthis Hphase Hrange selector phase M O R Hrhs.
    iIntros "(HM & HO & HR & HP & HK)".
    unfold stock_phase_periodic_switch. iApply wp_switch.
    cbn [pre_stmt get_cases wp_switch_block no_case].
    iApply (wp_stock_phase_case_expr with "[$HO $HR HM HP HK]"); [exact Hthis|exact Hrange|].
    iIntros (ft Hft) "HO HR". iApply Hft. iExists selector. iSplitR; [done|].
    simpl.
    assert (Hassign : forall tail,
       M old ** O ** R ** P ** (M phase -* O -* R -* P -* K Normal)
       |-- wp_block stock_decision_tu ρ
         (stock_phase_set (stock_phase_periodic_rhs selector) :: Sbreak :: tail) (Kswitch K)).
    { intros tail. iIntros "(HM & HO & HR & HP & HK)".
      iApply (wp_stock_phase_set_and_break _ _ _ _ _ (O ** R ** P)%I with "[$HM $HO $HR $HP HK]");
        [exact Hphase| |].
      - intros K_e. iIntros "((HO & HR & HP) & HK)".
        iApply (Hrhs with "[$HO $HP HR HK]").
        iIntros (ftr Hft') "HO HP".
        iApply ("HK" with "[%] [$HO $HR $HP]"). exact Hft'.
      - iIntros "HM (HO & HR & HP)". iApply ("HK" with "HM HO HR HP"). }
    iSplit.
    - iIntros "%Hcase".
      assert (Hrhs1 : stock_phase_periodic_rhs selector = stock_phase_read_initial).
      { unfold stock_phase_periodic_rhs. rewrite (proj2 (Z.eqb_eq _ _) Hcase). reflexivity. }
      rewrite -Hrhs1. iApply (Hassign with "[$HM $HO $HR $HP $HK]").
    - iSplit.
      + iIntros "%Hcase".
        assert (Hrhs5 : stock_phase_periodic_rhs selector = Eunop Uminus stock_phase_read_initial Tint).
        { unfold stock_phase_periodic_rhs. rewrite (proj2 (Z.eqb_neq selector 1) ltac:(lia))
            (proj2 (Z.eqb_eq _ _) Hcase). reflexivity. }
        rewrite -Hrhs5. iApply (Hassign with "[$HM $HO $HR $HP $HK]").
      + iSplit.
        * iIntros "%Hdefault". destruct Hdefault as (Hone & Hfive & _).
          assert (Hrhs0 : stock_phase_periodic_rhs selector = stock_phase_read "saved").
          { unfold stock_phase_periodic_rhs. rewrite (proj2 (Z.eqb_neq _ _) Hone)
              (proj2 (Z.eqb_neq _ _) Hfive). reflexivity. }
          rewrite -Hrhs0. iApply (Hassign with "[$HM $HO $HR $HP $HK]").
        * done.
  Qed.

  Theorem wp_stock_phase_switch_with_saved ρ (this pi pp pinit buffer : ptr)
      qo qph qs qb qi qc qinit qstats qrephase idx rephased old initial saved (K : Kpred) :
    _this ρ = this -> _local ρ "idx" = pi -> _local ρ "phase" = pp ->
    _local ρ "initial_phase" = pinit ->
    0 <= idx -> int_bound idx -> -128 <= saved <= 127 -> -1 <= initial <= 1 ->
    0 <= rephased <= 9223372036854775807 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let R := stock_internal_nested_longR this "stats" "rephased" stock_phase_stats_class qstats qrephase rephased in
    let H := stock_phasesR this qph in
    let V := stock_phase_vectorR this buffer "saved" qs qb in
    let I := (pi |-> primR Tint qi$m (Vint idx))%I in
    let C := (buffer .[ Tschar ! idx ] |-> primR Tschar qc$m (Vint saved))%I in
    let J := (pinit |-> primR Tint qinit$c (Vint initial))%I in
    let M n := (pp |-> primR Tint 1$m (Vint n))%I in
    let phase := stock_phase_periodic_value (Z.land (Z.shiftr rephased 1) 7) initial saved in
    let P := (denoteModule stock_decision_tu ** H ** V ** I ** C ** J)%I in
    M old ** O ** R ** P ** (M phase -* O -* R -* P -* K Normal)
    |-- wp stock_decision_tu ρ stock_phase_periodic_switch K.
  Proof.
    intros Hthis Hidx Hphase Hinit Hnonnegative Hbound Hsaved Hinitial Hrange O R H V I C J M phase P.
    iApply (wp_stock_phase_periodic_switch ρ this pp qo qstats qrephase rephased old initial saved P K);
      [exact Hthis|exact Hphase|exact Hrange|].
    intros K_e. unfold P, stock_phase_periodic_rhs, stock_phase_periodic_value.
    iIntros "(HO & (#Hmod & Hph & HV & HI & HC & HJ) & HK)".
    destruct (Z.land (Z.shiftr rephased 1) 7 =? 1) eqn:Hone.
    - iApply (wp_stock_phase_read_initial with "[$HJ HO Hph HV HI HC HK]"); [exact Hinit|].
      iIntros "HJ". iApply ("HK" with "[] HO [$Hmod $Hph $HV $HI $HC $HJ]").
      iPureIntro. apply ft_nop_id.
    - destruct (Z.land (Z.shiftr rephased 1) 7 =? 5) eqn:Hfive.
      + iApply wp_operand_unop.
        iApply (wp_stock_phase_read_initial with "[$HJ HO Hph HV HI HC HK]"); [exact Hinit|].
        iIntros "HJ". iExists (Vint (-initial)). iSplitR.
        * iPureIntro. apply eval_minus_int; [|change (-initial = 0 - initial); lia|]; apply int_bound_has_type; unfold int_bound; lia.
        * iApply ("HK" with "[] HO [$Hmod $Hph $HV $HI $HC $HJ]").
          iPureIntro. apply ft_nop_id.
      + iApply (wp_stock_phase_read with "[$Hmod $HO $Hph $HV $HI $HC HJ HK]");
          [exact Hthis|exact Hidx|exact Hnonnegative|exact Hbound|exact Hsaved|].
        iIntros (ft Hft) "HO Hph HV HI HC".
        iApply ("HK" with "[%] HO [$Hmod $Hph $HV $HI $HC $HJ]"). exact Hft.
  Qed.
End PeriodicPhaseSwitch.

Section PhaseFallback.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_phase_set ρ (pp : ptr) rhs old new (P : mpred) (K : Kpred) :
    _local ρ "phase" = pp ->
    let M n := (pp |-> primR Tint 1$m (Vint n))%I in
    (forall K_e, P ** (Forall ft, [| ft_nop stock_decision_tu ft |] -* P -* K_e (Vint new) ft)
      |-- wp_operand stock_decision_tu ρ rhs K_e) ->
    M old ** P ** (M new -* P -* K Normal)
    |-- wp stock_decision_tu ρ (stock_phase_set rhs) K.
  Proof.
    intros Hphase M Hrhs. iIntros "(HM & HP & HK)".
    unfold stock_phase_set. iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of is_bf_glvalue].
    iApply wp_lval_assign.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver /=. unfold WPE.Mseq.
    iApply (Hrhs with "[$HP HM HK]"). iIntros (ft Hft) "HP".
    iApply wp_lval_var. rewrite Hphase. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tint pp) with "HM") as "#Href".
    iSplitR; [iExact "Href"|].
    iEval (unfold M; rewrite primR_anyR) in "HM". iFrame "HM".
    iIntros "Hnew". iDestruct (tptstoR_primR_int with "Hnew") as "Hnew".
    iApply (ft_nop_seq stock_decision_tu _ _ (ft_nop_id stock_decision_tu) Hft).
    iApply ("HK" with "Hnew HP").
  Qed.

  Local Lemma wp_stock_phase_periodic_test ρ (this : ptr) qo qs qb qr qv stubborn rephase K :
    _this ρ = this -> int_bound rephase ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let S := stock_random_flagR this qs qb "stubbornIOfocused" stubborn in
    let R := stock_random_flagR this qr qv "rephase" rephase in
    let P := (O ** S ** R)%I in
    P ** (Forall ft, [| ft_nop stock_decision_tu ft |] -* P -*
      K (Vbool (negb (Z.eqb stubborn 0) && Z.eqb rephase 2)) ft)
    |-- wp_operand stock_decision_tu ρ stock_phase_periodic K.
  Proof.
    intros Hthis Hrephase O S R P.
    iIntros "((HO & HS & HR) & HK)".
    unfold stock_phase_periodic. iApply wp_operand_seqand. iApply wp_operand_cast_int2bool.
    iApply (wp_stock_phase_option_value with "[$HO $HS HR HK]"); [exact Hthis|].
    iIntros "HO HS".
    assert (Htest : bool_decide (stubborn <> 0) = negb (Z.eqb stubborn 0)).
    { destruct (Z.eqb_spec stubborn 0); [rewrite bool_decide_false|rewrite bool_decide_true]; intuition. }
    cbn [is_true]. rewrite Htest.
    destruct (Z.eqb stubborn 0).
    - iApply ("HK" with "[] [$HO $HS $HR]"). iPureIntro. apply ft_nop_id.
    - iApply (wp_stock_heap_unsigned_binop _ Beq _ _ rephase 2 Tint _ (Vbool (Z.eqb rephase 2)) P
        with "[$HO $HS $HR HK]"); [reflexivity|reflexivity|eexists; split; reflexivity| | | |].
      + assert (Heq : Z.eqb rephase 2 = bool_decide (rephase = 2)).
        { destruct (Z.eqb_spec rephase 2); [rewrite bool_decide_true|rewrite bool_decide_false]; intuition. }
        rewrite Heq. eapply eval_eq; [typeclasses eauto|constructor|now apply int_bound_has_type|].
        apply int_bound_has_type. unfold int_bound. lia.
      + intros K_e. unfold P. iIntros "((HO & HS & HR) & HK)".
        iApply (wp_stock_phase_option_value with "[$HO $HR HS HK]"); [exact Hthis|].
        iIntros "HO HR". iApply ("HK" with "[] [$HO $HS $HR]").
        iPureIntro. apply ft_nop_id.
      + intros K_e. iIntros "[HP HK]".
        iApply (wp_op_int _ _ 2); [unfold int_bound; lia|].
        iApply ("HK" with "[] HP"). iPureIntro. apply ft_nop_id.
      + iIntros (ft Hft) "HP". destruct (Z.eqb rephase 2); cbn [is_true];
          iApply ("HK" with "[] HP"); iPureIntro; repeat apply ft_nop_seq; first [exact Hft|apply ft_nop_id].
  Qed.

  Theorem wp_stock_phase_fallback ρ (this pi pp pinit buffer : ptr)
      qo qph qs qb qi qc qinit qstats qrephased qstubborn_opts qstubborn qrephase_opts qrephase
      idx rephased old option saved stubborn rephase rest (K : Kpred) :
    _this ρ = this -> _local ρ "idx" = pi -> _local ρ "phase" = pp ->
    _local ρ "initial_phase" = pinit -> 0 <= idx -> int_bound idx -> -128 <= saved <= 127 ->
    0 <= rephased <= 9223372036854775807 -> int_bound rephase ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let R := stock_internal_nested_longR this "stats" "rephased" stock_phase_stats_class qstats qrephased rephased in
    let H := stock_phasesR this qph in
    let V := stock_phase_vectorR this buffer "saved" qs qb in
    let I := (pi |-> primR Tint qi$m (Vint idx))%I in
    let C := (buffer .[ Tschar ! idx ] |-> primR Tschar qc$m (Vint saved))%I in
    let initial := stock_phase_initial_value option in
    let J := (pinit |-> primR Tint qinit$c (Vint initial))%I in
    let S := stock_random_flagR this qstubborn_opts qstubborn "stubbornIOfocused" stubborn in
    let A := stock_random_flagR this qrephase_opts qrephase "rephase" rephase in
    let P := (denoteModule stock_decision_tu ** O ** R ** H ** V ** I ** C ** J ** S ** A)%I in
    let M n := (pp |-> primR Tint 1$m (Vint n))%I in
    let phase := stock_phase_default_to old (stock_phase_fallback_value option stubborn rephase rephased saved) in
    M old ** P ** (M phase -* P -* wp_block stock_decision_tu ρ rest K)
    |-- wp_block stock_decision_tu ρ (stock_phase_saved_fallback :: rest) K.
  Proof.
    intros Hthis Hidx Hphase Hinit Hnonnegative Hbound Hsaved Hrephased Hrephase
      O R H V I C initial J S A P M phase.
    assert (Hinitial : -1 <= initial <= 1) by
      (unfold initial, stock_phase_initial_value; destruct (Z.eqb option 0); lia).
    set (Post := (M phase -* P -* wp_block stock_decision_tu ρ rest K)%I).
    set (State := (M old ** P ** Post)%I).
    unfold stock_phase_saved_fallback.
    iApply (wp_block_if stock_decision_tu ρ _ _ _ _ _ (Z.eqb old 0) State State).
    - intros K_e. iIntros "((HM & HP & Hpost) & HK)".
      iApply (wp_stock_phase_zero with "[$HM HP Hpost HK]"); [exact Hphase|].
      iIntros "HM". unfold State. iApply ("HK" with "[] [$HM $HP $Hpost]").
      iPureIntro. apply ft_nop_id.
    - intros Hz. iIntros "(HM & HP & Hpost)".
      iEval (unfold Post, phase, stock_phase_default_to; rewrite Hz) in "Hpost".
      iApply wp_seq.
      rewrite (wp_block_unfold stock_decision_tu ρ
        [Sif None None stock_phase_periodic stock_phase_periodic_switch
          (stock_phase_set (stock_phase_read "saved"))] _).
      iModIntro. iNext. iModIntro. iApply wp_if. cbn [pre_stmt]. iNext. unfold wp_test.
      unfold P. iDestruct "HP" as "(#Hmod & HO & HR & Hph & HV & HI & HC & HJ & HS & HA)".
      iApply (wp_stock_phase_periodic_test with "[$HO $HS $HA HM HR Hph HV HI HC HJ Hpost]");
        [exact Hthis|exact Hrephase|].
      iIntros (ft Hft) "(HO & HS & HA)". iApply Hft.
      cbn [is_true].
      destruct (negb (Z.eqb stubborn 0) && Z.eqb rephase 2) eqn:Hperiodic.
      + iApply (wp_stock_phase_switch_with_saved ρ this pi pp pinit buffer
          qo qph qs qb qi qc qinit qstats qrephased idx rephased old initial saved
          with "[$HM $HO $HR $Hmod $Hph $HV $HI $HC $HJ HS HA Hpost]");
          [exact Hthis|exact Hidx|exact Hphase|exact Hinit|exact Hnonnegative|exact Hbound|
           exact Hsaved|exact Hinitial|exact Hrephased|].
        iIntros "HM HO HR (_ & Hph & HV & HI & HC & HJ)".
        cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono. iApply wp_block_nil.
        simpl. iApply ("Hpost" with "[HM] [$Hmod $HO $HR $Hph $HV $HI $HC $HJ $HS $HA]").
        unfold stock_phase_fallback_value. rewrite Hperiodic. iExact "HM".
      + set (Prepared := (denoteModule stock_decision_tu ** O ** H ** V ** I ** C)%I).
        iApply (wp_stock_phase_set _ pp (stock_phase_read "saved") old saved Prepared
          with "[$HM $Hmod $HO $Hph $HV $HI $HC HR HJ HS HA Hpost]"); [exact Hphase| |].
        * intros K_e. unfold Prepared.
          iIntros "((#Hmod & HO & Hph & HV & HI & HC) & HK)".
          iApply (wp_stock_phase_read with "[$Hmod $HO $Hph $HV $HI $HC HK]");
            [exact Hthis|exact Hidx|exact Hnonnegative|exact Hbound|exact Hsaved|].
          iIntros (free Hfree) "HO Hph HV HI HC".
          iApply ("HK" with "[%] [$Hmod $HO $Hph $HV $HI $HC]"). exact Hfree.
        * iIntros "HM (_ & HO & Hph & HV & HI & HC)".
          cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono. iApply wp_block_nil.
          simpl. iApply ("Hpost" with "[HM] [$Hmod $HO $HR $Hph $HV $HI $HC $HJ $HS $HA]").
          unfold stock_phase_fallback_value. rewrite Hperiodic. iExact "HM".
    - intros Hz. iApply wp_skip_seq. iIntros "(HM & HP & Hpost)".
      iApply ("Hpost" with "[HM] HP").
      unfold phase, stock_phase_default_to. rewrite Hz. iExact "HM".
  Qed.

  Theorem wp_stock_phase_default ρ (pp pinit : ptr) qinit old initial rest (K : Kpred) :
    _local ρ "phase" = pp -> _local ρ "initial_phase" = pinit ->
    let M n := (pp |-> primR Tint 1$m (Vint n))%I in
    let J := (pinit |-> primR Tint qinit$c (Vint initial))%I in
    M old ** J ** (M (stock_phase_default_to old initial) -* J -* wp_block stock_decision_tu ρ rest K)
    |-- wp_block stock_decision_tu ρ (stock_phase_default :: rest) K.
  Proof.
    intros Hphase Hinit M J.
    set (Post := (M (stock_phase_default_to old initial) -* J -* wp_block stock_decision_tu ρ rest K)%I).
    set (State := (M old ** J ** Post)%I).
    unfold stock_phase_default.
    iApply (wp_block_if stock_decision_tu ρ _ _ _ _ _ (Z.eqb old 0) State State).
    - intros K_e. iIntros "((HM & HJ & Hpost) & HK)".
      iApply (wp_stock_phase_zero with "[$HM HJ Hpost HK]"); [exact Hphase|].
      iIntros "HM". unfold State. iApply ("HK" with "[] [$HM $HJ $Hpost]").
      iPureIntro. apply ft_nop_id.
    - intros Hz. iIntros "(HM & HJ & Hpost)".
      iApply (wp_stock_phase_set _ pp _ old initial J with "[$HM $HJ Hpost]"); [exact Hphase| |].
      + intros K_e. iIntros "[HJ HK]".
        iApply (wp_stock_phase_read_initial with "[$HJ HK]"); [exact Hinit|].
        iIntros "HJ". iApply ("HK" with "[] HJ"). iPureIntro. apply ft_nop_id.
      + iIntros "HM HJ". simpl.
        iEval (unfold Post, stock_phase_default_to; rewrite Hz) in "Hpost".
        iApply ("Hpost" with "HM HJ").
    - intros Hz. iApply wp_skip_seq. iIntros "(HM & HJ & Hpost)".
      iEval (unfold Post, stock_phase_default_to; rewrite Hz) in "Hpost".
      iApply ("Hpost" with "HM HJ").
  Qed.
End PhaseFallback.

Section PhaseDeclaration.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_phase_initial_scope (pinit : ptr) (K : Kpred) :=
    Kfree stock_decision_tu
      (FreeTemps.id >*> FreeTemps.delete (Some "initial_phase"%pstring) (Tconst Tint) pinit)%free K.

  Local Lemma wp_stock_phase_initial_decl ρ (this : ptr) qo qopts qflag option
      rest (K : Kpred) :
    _this ρ = this ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let F := stock_random_flagR this qopts qflag "phase" option in
    O ** F **
    (Forall (pinit : ptr), O -* F -*
      pinit |-> primR Tint 1$c (Vint (stock_phase_initial_value option)) -*
      wp_block stock_decision_tu (Rbind "initial_phase" pinit ρ) rest (stock_phase_initial_scope pinit K))
    |-- wp_block stock_decision_tu ρ (stock_phase_initial_decl :: rest) K.
  Proof.
    intros Hthis O F. iIntros "(HO & HF & HK)".
    rewrite (wp_block_unfold stock_decision_tu ρ (stock_phase_initial_decl :: rest) K).
    unfold stock_phase_initial_decl. rewrite wp_decls_eq /=.
    iModIntro. iNext. iIntros (pinit).
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    iApply (wp_stock_phase_initial_value with "[$HO $HF HK]"); [exact Hthis|].
    iIntros (ft Hft) "HO HF Hinit".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hinit".
    iApply Hft. do 2 iModIntro. iNext. iModIntro.
    iApply ("HK" with "HO HF Hinit").
  Qed.

  Local Lemma wp_stock_phase_cleanup_return (pinit pp rp : ptr) initial result (Q : ptr -> epred) :
    pp |-> primR Tint 1$m (Vint result) **
    pinit |-> primR Tint 1$c (Vint initial) ** Q rp
    |-- Kdel_int pp (stock_phase_initial_scope pinit (Kmeth Q)) (ReturnVal rp).
  Proof.
    iIntros "(HM & Hinit & HQ)".
    unfold Kdel_int, KP. simpl. iSplitR; [done|].
    iSplitL "HM"; [iExists result; iExact "HM"|].
    unfold stock_phase_initial_scope, Kfree, KP. simpl.
    rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Hinit". iFrame "Hinit".
    iApply Kmeth_val_ret. iExact "HQ".
  Qed.
End PhaseDeclaration.

Section PhaseMethod.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_phase_choice_memoryR
      (this pi pt saved_buf forced_buf target_buf : ptr)
      qo qph qi qt qsave qsavebuf qsavecell qforcevec qforcebuf qforcecell
      qtarg qtargbuf qtargcell qforce_saved qopts qforcephase qinitial_opts qinitial
      qstubborn_opts qstubborn qrephase_opts qrephase qstats qrephased
      idx option force_initial saved forced target stubborn rephase rephased force_saved use_target : mpred :=
    (this |-> structR stock_internal_class qo$m **
     stock_phasesR this qph **
     pi |-> primR Tint qi$m (Vint idx) **
     pt |-> primR Tbool qt$m (Vbool use_target) **
     stock_phase_entryR this saved_buf "saved" qsave qsavebuf qsavecell idx saved **
     stock_phase_entryR this forced_buf "forced" qforcevec qforcebuf qforcecell idx forced **
     stock_phase_entryR this target_buf "target" qtarg qtargbuf qtargcell idx target **
     stock_force_savedR this qforce_saved force_saved **
     stock_random_flagR this qopts qforcephase "forcephase" force_initial **
     stock_random_flagR this qinitial_opts qinitial "phase" option **
     stock_random_flagR this qstubborn_opts qstubborn "stubbornIOfocused" stubborn **
     stock_random_flagR this qrephase_opts qrephase "rephase" rephase **
     stock_internal_nested_longR this "stats" "rephased" stock_phase_stats_class qstats qrephased rephased)%I.

  (** Entire release implementation, including the local lifetimes. *)
  Theorem wp_stock_phase_choice (this pi pt saved_buf forced_buf target_buf : ptr)
      qo qph qi qt qsave qsavebuf qsavecell qforcevec qforcebuf qforcecell
      qtarg qtargbuf qtargcell qforce_saved qopts qforcephase qinitial_opts qinitial
      qstubborn_opts qstubborn qrephase_opts qrephase qstats qrephased
      idx option force_initial saved forced target stubborn rephase rephased force_saved use_target
      (Q : ptr -> epred) :
    0 <= idx -> int_bound idx -> -1 <= saved <= 1 -> -1 <= forced <= 1 -> -1 <= target <= 1 ->
    0 <= rephased <= 9223372036854775807 -> int_bound rephase ->
    let P := stock_phase_choice_memoryR this pi pt saved_buf forced_buf target_buf
      qo qph qi qt qsave qsavebuf qsavecell qforcevec qforcebuf qforcecell
      qtarg qtargbuf qtargcell qforce_saved qopts qforcephase qinitial_opts qinitial
      qstubborn_opts qstubborn qrephase_opts qrephase qstats qrephased
      idx option force_initial saved forced target stubborn rephase rephased force_saved use_target in
    let phase := stock_phase_choice option force_saved (bool_decide (force_initial <> 0))
      use_target saved forced target stubborn rephase rephased in
    denoteModule stock_decision_tu ** P **
    (Forall rp : ptr, P -* rp |-> primR Tint 1$m (Vint (phase * idx)) -* Q rp)
    |-- wp_method stock_decision_tu stock_phase_choice_ast [this; pi; pt] Q.
  Proof.
    intros Hidx Hbound Hsaved Hforced Htarget Hrephased Hrephase P phase.
    assert (Hsign : -1 <= phase <= 1).
    { unfold phase. destruct (stock_phase_choice_sign option force_saved (bool_decide (force_initial <> 0))
        use_target saved forced target stubborn rephase rephased Hsaved Hforced Htarget) as [Hneg | Hpos];
        [rewrite Hneg|rewrite Hpos]; lia. }
    set (Post := (Forall rp : ptr, P -* rp |-> primR Tint 1$m (Vint (phase * idx)) -* Q rp)%I).
    iIntros "(#Hmod & HP & HQ)".
    iApply wp_method_intro. unfold stock_phase_choice_ast. cbn. iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [HP HQ]").
    { iIntros (rt). iApply Kmeth_to_Kcleanup. }
    fold stock_phase_initial_decl stock_phase_var_decl.
    fold stock_phase_saved_branch stock_phase_forced_branch stock_phase_option_branch stock_phase_target_branch.
    fold release_assert stock_phase_saved_fallback stock_phase_default stock_phase_result.
    change ([stock_phase_saved_branch; release_assert; stock_phase_forced_branch;
      stock_phase_option_branch; stock_phase_target_branch; stock_phase_saved_fallback;
      stock_phase_default; Sreturn (Some stock_phase_result)])
      with (stock_phase_priority ++ [stock_phase_saved_fallback; stock_phase_default; Sreturn (Some stock_phase_result)]).
    unfold P, stock_phase_choice_memoryR.
    iDestruct "HP" as "(HO & Hph & HI & HT & HS & HF & HA & HB & HC & Hinitial & Hstubborn & Hrephase & HR)".
    iApply (wp_stock_phase_initial_decl with "[$HO $Hinitial Hph HI HT HS HF HA HB HC Hstubborn Hrephase HR HQ]");
      [reflexivity|].
    iIntros (pinit) "HO Hinitial HJ".
    set (Init := (pinit |-> primR Tint 1$c (Vint (stock_phase_initial_value option)))%I).
    set (Prepared := (denoteModule stock_decision_tu ** P ** Init ** Post)%I).
    unfold stock_phase_var_decl.
    iApply (wp_block_decl_int stock_decision_tu _ "phase" (Eint 0 Tint) _ _ Prepared);
      [reflexivity| |unfold Prepared, P, stock_phase_choice_memoryR; iFrame "#∗"].
    intros pp K_e. iIntros "([#Hmod [HP [HJ HQ]]] & Hnext)".
    iApply (wp_op_int _ _ 0); [exact int_bound_0|].
    iApply ("Hnext" $! 0 FreeTemps.id with "[] [HP HJ HQ]"); [iPureIntro; apply ft_nop_id|].
    iIntros "HM".
    unfold P, stock_phase_choice_memoryR.
    iDestruct "HP" as "(HO & Hph & HI & HT & HS & HF & HA & HB & HC & Hinitial & Hstubborn & Hrephase & HR)".
    iApply (wp_stock_phase_priority _ this pi pp pinit pt saved_buf forced_buf target_buf
      qo qph qi 1 qt qsave qsavebuf qsavecell qforcevec qforcebuf qforcecell
      qtarg qtargbuf qtargcell qforce_saved qopts qforcephase
      idx option force_initial saved forced target force_saved use_target
      with "[$Hmod $HM $HO $Hph $HI $HJ $HT $HS $HF $HA $HB $HC Hinitial Hstubborn Hrephase HR HQ]");
      [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|exact Hidx|exact Hbound|lia|lia|lia|].
    iIntros "HM (HO & Hph & HI & HJ & HT & HS & HF & HA & HB & HC)".
    iDestruct "HS" as "[HSvec HScell]".
    iApply (wp_stock_phase_fallback _ this pi pp pinit saved_buf
      qo qph qsave qsavebuf qi qsavecell 1 qstats qrephased qstubborn_opts qstubborn qrephase_opts qrephase
      idx rephased _ option saved stubborn rephase
      with "[$HM $Hmod $HO $HR $Hph $HSvec $HI $HScell $HJ $Hstubborn $Hrephase HT HF HA HB HC Hinitial HQ]");
      [reflexivity|reflexivity|reflexivity|reflexivity|exact Hidx|exact Hbound|lia|exact Hrephased|exact Hrephase|].
    iIntros "HM (_ & HO & HR & Hph & HSvec & HI & HScell & HJ & Hstubborn & Hrephase)".
    iApply (wp_stock_phase_default with "[$HM $HJ HO HR Hph HSvec HI HScell Hstubborn Hrephase HT HF HA HB HC Hinitial HQ]");
      [reflexivity|reflexivity|].
    iIntros "HM HJ".
    set (Final := (P ** Init ** pp |-> primR Tint 1$m (Vint phase) ** Post)%I).
    iApply (wp_block_return_int stock_decision_tu _ stock_phase_result [] _ (phase * idx) Final);
      [reflexivity|reflexivity| |].
    - intros K_ret. unfold Final, P, stock_phase_choice_memoryR.
      iIntros "(((HO & Hph & HI & HT & HS & HF & HA & HB & HC & Hinitial & Hstubborn & Hrephase & HR) &
        HJ & HM & HQ) & HK)".
      iApply (wp_stock_phase_result with "[$HM $HI HO Hph HT HS HF HA HB HC Hinitial Hstubborn Hrephase HR HJ HQ HK]");
        [reflexivity|reflexivity|exact Hsign|exact Hidx|exact Hbound|].
      iIntros (ft Hft) "HM HI". iApply ("HK" with "[%] [-]"); [exact Hft|].
      iIntros (rp) "Hret".
      iApply (wp_stock_phase_cleanup_return with "[$HM $HJ HO Hph HI HT HS HF HA HB HC Hinitial Hstubborn Hrephase HR HQ Hret]").
      iSplitR; [done|]. iApply ("HQ" with "[-Hret] Hret"). unfold P, stock_phase_choice_memoryR. iFrame.
    - unfold Final, P, stock_phase_choice_memoryR, stock_phase_entryR. iFrame.
  Qed.
End PhaseMethod.
