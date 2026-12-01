From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockQueueSearchProof
  StockQueueCallerProof StockScoreHeapProof StockScoreShrinkProof StockControlVectorProof.

Open Scope Z_scope.

Definition stock_control_tx_class : globname :=
  Nscoped stock_control_vector_class (Nid "_ConstructTransaction").
Definition stock_control_tx_type := Tnamed stock_control_tx_class.
Definition stock_control_tx_variable := Evar "__tx" stock_control_tx_type.
Definition stock_control_tx_position (arrow : bool) (base : Expr) :=
  Emember arrow base (field_name.Id "__pos_") false stock_level_pointer.
Definition stock_control_tx_advance :=
  Sexpr (Epreinc (stock_control_tx_position false stock_control_tx_variable) stock_level_pointer).
Definition stock_control_tx_this := Ethis (Tptr stock_control_tx_type).
Definition stock_control_tx_ref_type := Tref (Tnamed stock_control_vector_class).
Definition stock_control_tx_vector :=
  Emember true stock_control_tx_this (field_name.Id "__v_") false stock_control_tx_ref_type.
Definition stock_control_tx_commit :=
  Sexpr (Eassign
    (Emember false stock_control_tx_vector (field_name.Id "__end_") false stock_level_pointer)
    (Ecast Cl2r (stock_control_tx_position true stock_control_tx_this)) stock_level_pointer).
Definition stock_control_tx_dtor_name : obj_name := Nscoped stock_control_tx_class Ndtor.
Definition stock_control_tx_helper_name := stock_control_specialization "__emplace_back_assume_capacity".

Section Transaction.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_control_tx_positionR (tx position : ptr) q :=
    (tx ,, _field (Field stock_control_tx_class (field_name.Id "__pos_"))
      |-> primR stock_level_pointer q$m (Vptr position))%I.
  Definition stock_control_tx_vectorR (tx vec : ptr) q :=
    (tx ,, _field (Field stock_control_tx_class (field_name.Id "__v_"))
      |-> primR stock_control_tx_ref_type q$m (Vref vec))%I.

  Theorem wp_stock_control_tx_advance ρ (tx buffer : ptr) qt index (K : Kpred) :
    _local ρ "__tx" = tx -> is_Some (size_of σ stock_level_type) ->
    let O := (tx |-> structR stock_control_tx_class qt$m)%I in
    let Pos i := stock_control_tx_positionR tx (buffer .[ stock_level_type ! i ]) 1 in
    O ** Pos index ** valid_ptr (buffer .[ stock_level_type ! (index + 1) ]) **
    (O -* Pos (index + 1) -* K Normal)
    |-- wp stock_decision_tu ρ stock_control_tx_advance K.
  Proof.
    intros Hlocal Hsize O Pos. iIntros "(HO & HP & #Hvalid & HK)".
    iEval (unfold Pos, stock_control_tx_positionR) in "HP".
    iDestruct (observe (has_type (Vptr (buffer .[ stock_level_type ! index ]))
      stock_level_pointer) with "HP") as "#Htype".
    unfold stock_control_tx_advance. iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of is_bf_glvalue].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_preinc. unfold pre_op.
    unfold stock_control_tx_position, stock_control_tx_variable.
    iApply wp_lval_member; [reflexivity|].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_var.
    rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (structR_reference_to with "HO") as "#Htx".
    iDestruct (observe (reference_to stock_level_pointer _) with "HP") as "#Hpos".
    iSplitR; [iExact "Htx"|]. iSplitR; [iExact "Hpos"|].
    iExists (Vptr (buffer .[ stock_level_type ! index ])),
      (Vptr (buffer .[ stock_level_type ! (index + 1) ])). iSplit.
    - unfold inc_dec_op. cbn [stock_level_pointer is_arithmetic is_pointer].
      iSplitR; [|done]. iRight.
      iApply (eval_ptr_int_add stock_decision_tu int_rank.Iint Signed
        (buffer .[ stock_level_type ! index ]) (buffer .[ stock_level_type ! (index + 1) ])
        1 stock_level_type); [exact Hsize| |].
      { change (buffer .[ stock_level_type ! (index + 1) ] =
         (buffer .[ stock_level_type ! index ]) .[ stock_level_type ! 1 ]).
        rewrite o_sub_sub. reflexivity. }
      iFrame "Htype Hvalid".
      rewrite (has_type_nonptr (Vint 1) Tint) //. iPureIntro. apply int_bound_has_type, int_bound_1.
    - iFrame "HP". iIntros "HP".
      iApply (ft_nop_id stock_decision_tu). iApply ("HK" with "HO HP").
  Qed.

  Local Lemma wp_stock_control_tx_read_position ρ (tx position : ptr) qt qp K :
    _this ρ = tx ->
    let O := (tx |-> structR stock_control_tx_class qt$m)%I in
    let P := stock_control_tx_positionR tx position qp in
    O ** P ** (O -* P -* K (Vptr position) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ
      (Ecast Cl2r (stock_control_tx_position true stock_control_tx_this)) K.
  Proof.
    intros Hthis O P. iIntros "(HO & HP & HK)".
    change (Ecast Cl2r (stock_control_tx_position true stock_control_tx_this)) with
      (indexed_buffer_read_on false stock_control_tx_class stock_level_type "__pos_").
    iApply (wp_stock_vector_endpoint stock_control_tx_class stock_level_type _ tx position qt qp false "__pos_"
      with "[$HO $HP HK]"); [reflexivity|exact Hthis|].
    iIntros "HO HP". iApply ("HK" with "HO HP").
  Qed.

  Theorem wp_stock_control_tx_commit ρ (tx vec previous position : ptr) qt qv qp qo (K : Kpred) :
    _this ρ = tx ->
    let O := (tx |-> structR stock_control_tx_class qt$m)%I in
    let V := (vec |-> structR stock_control_vector_class qo$m)%I in
    let R := stock_control_tx_vectorR tx vec qv in
    let P := stock_control_tx_positionR tx position qp in
    O ** V ** R ** P ** stock_control_endR vec previous 1 **
    (O -* V -* R -* P -* stock_control_endR vec position 1 -* K Normal)
    |-- wp stock_decision_tu ρ stock_control_tx_commit K.
  Proof.
    intros Hthis O V R P. iIntros "(HO & HV & HR & HP & HE & HK)".
    unfold stock_control_tx_commit. iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of is_bf_glvalue].
    iApply wp_lval_assign.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver /=. unfold WPE.Mseq.
    iApply (wp_stock_control_tx_read_position with "[$HO $HP HV HR HE HK]"); [exact Hthis|].
    iIntros "HO HP".
    unfold stock_control_tx_vector, stock_control_tx_this.
    iApply wp_lval_member; [reflexivity|].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_control_tx_class tx qt false
      with "[$HO HV HR HP HE HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers].
    iExists vec. iSplit.
    - iExists (cQp.mk false qv). iFrame "HR".
    - cbn [read_decl stock_level_pointer erase_qualifiers].
      iEval (unfold stock_control_endR) in "HE".
      iDestruct (observe (reference_to stock_level_pointer _) with "HE") as "#Href_end".
      iSplitR; [iExact "Href_end"|].
      iEval (rewrite primR_anyR) in "HE". iFrame "HE".
      iIntros "HE". iEval (rewrite tptsto_fuzzyR_intro tptsto_fuzzyR_Vxxx_primR //) in "HE".
      iApply (ft_nop_seq _ _ _ (ft_nop_id stock_decision_tu) (ft_nop_id stock_decision_tu)).
      iApply ("HK" with "HO HV HR HP HE").
  Qed.
End Transaction.

Definition stock_control_const_level_pointer := Tptr (Tconst stock_level_type).
Definition stock_control_tx_limit :=
  Ecast Cl2r (Emember true stock_control_tx_this (field_name.Id "__new_end_") false
    (Tconst stock_control_const_level_pointer)).
Definition stock_control_tx_const_position :=
  Ecast (Cnoop stock_control_const_level_pointer)
    (Ecast Cl2r (stock_control_tx_position true stock_control_tx_this)).
Definition stock_control_tx_incomplete :=
  Ebinop Bneq stock_control_tx_const_position stock_control_tx_limit Tbool.
Definition stock_control_tx_recovery :=
  match stock_decision_tu.(symbols) !! stock_control_tx_dtor_name with
  | Some (Odestructor dtor) =>
    match dtor.(d_body) with
    | Some (UserDefined (Sseq [_; Sif None None _ body Sskip])) => body
    | _ => Sskip
    end
  | _ => Sskip
  end.
Definition stock_control_tx_finish :=
  Sif None None stock_control_tx_incomplete stock_control_tx_recovery Sskip.
Definition stock_control_tx_dtor_ast :=
  Build_Dtor stock_control_tx_class CC_C exception_spec.NoThrow
    (Some (UserDefined (Sseq [stock_control_tx_commit; stock_control_tx_finish]))).

Lemma stock_control_tx_dtor_in_tu :
  stock_decision_tu.(symbols) !! stock_control_tx_dtor_name = Some (Odestructor stock_control_tx_dtor_ast).
Proof. vm_compute. reflexivity. Qed.

Section TransactionCompletion.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_control_tx_limitR (tx limit : ptr) q :=
    (tx ,, _field (Field stock_control_tx_class (field_name.Id "__new_end_"))
      |-> primR stock_level_pointer q$c (Vptr limit))%I.

  Local Lemma wp_stock_control_tx_limit ρ (tx limit : ptr) qt ql K :
    _this ρ = tx ->
    let O := (tx |-> structR stock_control_tx_class qt$m)%I in
    let L := stock_control_tx_limitR tx limit ql in
    O ** L ** (O -* L -* K (Vptr limit) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ stock_control_tx_limit K.
  Proof.
    intros Hthis O L. iIntros "(HO & HL & HK)".
    unfold stock_control_tx_limit, stock_control_tx_this.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_control_tx_class tx qt false
      with "[$HO HL HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to stock_level_pointer _) with "HL") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vptr limit). iSplit.
    - iExists (cQp.mk true ql). iFrame "HL".
    - iApply ("HK" with "HO HL").
  Qed.

  Local Lemma wp_stock_control_tx_const_position ρ (tx endptr : ptr) qt qp K :
    _this ρ = tx ->
    let O := (tx |-> structR stock_control_tx_class qt$m)%I in
    let P := stock_control_tx_positionR tx endptr qp in
    O ** P ** (O -* P -* K (Vptr endptr) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ stock_control_tx_const_position K.
  Proof.
    intros Hthis O P. iIntros "(HO & HP & HK)".
    unfold stock_control_tx_const_position. iApply wp_operand_cast_noop.
    iApply (wp_stock_control_tx_read_position with "[$HO $HP HK]"); [exact Hthis|].
    iIntros "HO HP".
    iDestruct (observe (has_type (Vptr endptr) stock_level_pointer) with "HP") as "#Hptr".
    iSplitR.
    - rewrite (has_type_erase_qualifiers stock_control_const_level_pointer). iExact "Hptr".
    - iApply ("HK" with "HO HP").
  Qed.

  Lemma wp_stock_control_tx_complete_test ρ (tx endptr : ptr) qt qp ql K :
    _this ρ = tx ->
    let O := (tx |-> structR stock_control_tx_class qt$m)%I in
    let P := stock_control_tx_positionR tx endptr qp in
    let L := stock_control_tx_limitR tx endptr ql in
    O ** P ** L ** (O -* P -* L -* K (Vbool false) (FreeTemps.id >*> FreeTemps.id)%free)
    |-- wp_operand stock_decision_tu ρ stock_control_tx_incomplete K.
  Proof.
    intros Hthis O P L. iIntros "(HO & HP & HL & HK)".
    iDestruct (observe (has_type (Vptr endptr) stock_level_pointer) with "HL") as "#Hraw".
    iAssert (has_type (Vptr endptr) stock_control_const_level_pointer) as "#Htype".
    { rewrite (has_type_erase_qualifiers stock_control_const_level_pointer). iExact "Hraw". }
    assert (Hcompare : has_type (Vptr endptr) stock_control_const_level_pointer
      |-- eval_binop stock_decision_tu Bneq stock_control_const_level_pointer
        stock_control_const_level_pointer Tbool (Vptr endptr) (Vptr endptr) (Vbool false)).
    { iIntros "#Htype". iRight.
      iDestruct (eval_ptr_self_eq stock_decision_tu (Tconst stock_level_type) endptr with "Htype") as "Hsame".
      iDestruct (eval_ptr_neq stock_decision_tu (Tconst stock_level_type) endptr endptr true
        with "Hsame") as "[$ _]". }
    unfold stock_control_tx_incomplete. iApply wp_operand_binop; [reflexivity|].
    iApply eval2_intro. iSplit.
    - iApply (wp_stock_control_tx_const_position with "[$HO $HP HL HK]"); [exact Hthis|].
      iIntros "HO HP".
      iApply (wp_stock_control_tx_limit with "[$HO $HL HP HK]"); [exact Hthis|].
      iIntros "HO HL". iExists (Vbool false). iSplitR.
      + iSplitR; [iApply Hcompare; iExact "Htype"|done].
      + iApply ("HK" with "HO HP HL").
    - iApply (wp_stock_control_tx_limit with "[$HO $HL HP HK]"); [exact Hthis|].
      iIntros "HO HL".
      iApply (wp_stock_control_tx_const_position with "[$HO $HP HL HK]"); [exact Hthis|].
      iIntros "HO HP". iExists (Vbool false). iSplitR.
      + iSplitR; [iApply Hcompare; iExact "Htype"|done].
      + iApply ("HK" with "HO HP HL").
  Qed.

  Theorem wp_stock_control_tx_commit_body ρ (tx vec old endptr : ptr) qt qv qp qo ql (K : Kpred) :
    _this ρ = tx ->
    let O := (tx |-> structR stock_control_tx_class qt$m)%I in
    let V := (vec |-> structR stock_control_vector_class qo$m)%I in
    let R := stock_control_tx_vectorR tx vec qv in
    let P := stock_control_tx_positionR tx endptr qp in
    let L := stock_control_tx_limitR tx endptr ql in
    let End := stock_control_endR vec endptr 1 in
    O ** V ** R ** P ** L ** stock_control_endR vec old 1 **
    (O -* V -* R -* P -* L -* End -* K Normal)
    |-- wp_block stock_decision_tu ρ [stock_control_tx_commit; stock_control_tx_finish] K.
  Proof.
    intros Hthis O V R P L End. iIntros "(HO & HV & HR & HP & HL & HE & HK)".
    rewrite (wp_block_unfold stock_decision_tu ρ [stock_control_tx_commit; stock_control_tx_finish] K).
    iModIntro. iNext. iModIntro.
    iApply (wp_stock_control_tx_commit with "[$HO $HV $HR $HP $HE HL HK]"); [exact Hthis|].
    iIntros "HO HV HR HP HE". cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono.
    set (State := (O ** P ** L ** V ** R ** End **
      (O -* V -* R -* P -* L -* End -* K Normal))%I).
    unfold stock_control_tx_finish.
    iApply (wp_block_if stock_decision_tu ρ stock_control_tx_incomplete
      stock_control_tx_recovery Sskip [] K false State State); [|discriminate| |iFrame].
    - intros K_test. iIntros "((HO & HP & HL & HV & HR & HE & HK) & HT)".
      iApply (wp_stock_control_tx_complete_test with "[$HO $HP $HL HV HR HE HK HT]"); [exact Hthis|].
      iIntros "HO HP HL". iApply ("HT" with "[] [$HO $HP $HL $HV $HR $HE $HK]").
      iPureIntro. apply ft_nop_seq; apply ft_nop_id.
    - intros _. iIntros "(HO & HP & HL & HV & HR & HE & HK)".
      iApply wp_skip_seq. iApply wp_block_nil.
      iApply ("HK" with "HO HV HR HP HL HE").
  Qed.
End TransactionCompletion.

Local Definition stock_control_tx_struct :=
  Build_Struct []
    [mkMember (field_name.Id "__v_") stock_control_tx_ref_type false None (Build_LayoutInfo 0);
     mkMember (field_name.Id "__pos_") stock_level_pointer false None (Build_LayoutInfo 64);
     mkMember (field_name.Id "__new_end_") (Tconst stock_control_const_level_pointer) false None (Build_LayoutInfo 128)]
    [] [] stock_control_tx_dtor_name false None Unspecified 24 8.
Local Lemma stock_control_tx_struct_in_tu :
  stock_decision_tu.(types) !! stock_control_tx_class = Some (Gstruct stock_control_tx_struct).
Proof. vm_compute. reflexivity. Qed.

Section CompletedDestructor.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma stock_control_tx_identity_empty incl path :
    stock_decision_tu ⊧ σ ->
    derivationsR stock_decision_tu incl stock_control_tx_class path 1$m -|- emp.
  Proof.
    intros Hmodel.
    pose proof (sub_module_preserves_gstruct _ _ _ _ (genv_compat_submodule _ _ Hmodel)
      stock_control_tx_struct_in_tu) as Hstruct.
    unfold derivationsR. rewrite NM.cardinal_1.
    pose proof (@NM.elements_1 _ (types _) stock_control_tx_class (Gstruct stock_control_tx_struct)
      (@NM.find_2 _ _ _ _ Hstruct)) as Hin.
    destruct (NM.elements (types (genv_tu σ))) as [|entry more]; [inversion Hin|].
    cbn [length func.derivationsR']. rewrite stock_control_tx_struct_in_tu.
    assert (Hv : has_vtable stock_control_tx_struct = false) by reflexivity.
    destruct incl; cbn [andb stock_control_tx_struct s_bases]; rewrite ?Hv;
      change ((emp : Rep) ** emp -|- emp); apply bi.emp_sep.
  Qed.

  (** On success the transaction publishes its position and destroys
      its own fields without entering the annotation recovery branch. *)
  Theorem wp_stock_control_tx_dtor_complete (tx vec previous endptr : ptr) qo (Q : ptr -> epred) :
    let V := (vec |-> structR stock_control_vector_class qo$m)%I in
    let E := stock_control_endR vec endptr 1 in
    denoteModule stock_decision_tu ** (tx |-> structR stock_control_tx_class 1$m) **
    stock_control_tx_vectorR tx vec 1 ** stock_control_tx_positionR tx endptr 1 **
    stock_control_tx_limitR tx endptr 1 ** V ** stock_control_endR vec previous 1 **
    (Forall rp : ptr, tx |-> tblockR stock_control_tx_type 1$m -* V -* E -*
      rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_dtor stock_decision_tu stock_control_tx_dtor_ast [tx] Q.
  Proof.
    intros V E. iIntros "(#Hmod & HO & HR & HP & HL & HV & HE & HQ)".
    iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iApply wp_dtor_intro. cbn [stock_control_tx_dtor_ast d_body d_class].
    iNext. iApply wp_seq.
    iApply (wp_stock_control_tx_commit_body with "[$HO $HV $HR $HP $HL $HE HQ]"); [reflexivity|].
    iIntros "HO HV HR HP HL HE".
    rewrite /Kreturn_void /Kreturn_void_inner /KP /=.
    iFrame "HO".
    unfold wpd_members. cbn [stock_control_tx_struct s_fields].
    rewrite -!interp_intro_seq -!interp_intro_delete -!interp_intro_id.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (unfold stock_control_tx_limitR; rewrite primR_anyR) in "HL". iFrame "HL".
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (unfold stock_control_tx_positionR; rewrite primR_anyR) in "HP". iFrame "HP".
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (unfold stock_control_tx_vectorR; rewrite primR_anyR) in "HR". iFrame "HR".
    unfold wp_revert_identity.
    rewrite (stock_control_tx_identity_empty true [stock_control_tx_class] Hmodel)
      (stock_control_tx_identity_empty false [] Hmodel) !_at_emp.
    iSplitR; [done|]. iIntros "_".
    unfold wpd_bases. cbn [stock_control_tx_struct s_bases map FreeTemps.seqs_rev].
    iApply interp_intro_id. iIntros "Hstorage". iNext.
    iIntros (rp) "Hret". iApply ("HQ" with "Hstorage HV HE Hret").
  Qed.
End CompletedDestructor.

Section TransactionScope.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_control_tx_scope (tx : ptr) (K : Kpred) :=
    Kfree stock_decision_tu
      (FreeTemps.id >*> FreeTemps.delete (Some "__tx"%pstring) stock_control_tx_type tx)%free K.

  Lemma wp_stock_control_tx_scope_complete (tx vec previous endptr : ptr) qo (K : Kpred) :
    let V := (vec |-> structR stock_control_vector_class qo$m)%I in
    let E := stock_control_endR vec endptr 1 in
    denoteModule stock_decision_tu ** (tx |-> structR stock_control_tx_class 1$m) **
    stock_control_tx_vectorR tx vec 1 ** stock_control_tx_positionR tx endptr 1 **
    stock_control_tx_limitR tx endptr 1 ** V ** stock_control_endR vec previous 1 **
    (V -* E -* K Normal)
    |-- stock_control_tx_scope tx K Normal.
  Proof.
    intros V E. iIntros "(#Hmod & HO & HR & HP & HL & HV & HE & HK)".
    unfold stock_control_tx_scope, Kfree, Kfree_inner, KP. simpl.
    rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete.
    rewrite destroy_val_unfold /=. iModIntro. iNext.
    iApply wp_destroy_named_intro_struct; [exact stock_control_tx_struct_in_tu|].
    iApply wp_destructor_intro. unfold wp_mfptr.
    iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_control_tx_dtor_in_tu with "Hmod") as "#Hdtor".
    iEval (unfold denoteSymbol; cbn [stock_control_tx_dtor_ast d_body]; rewrite _at_as_Rep) in "Hdtor".
    iDestruct (dtor_at_ok stock_decision_tu Hmodel stock_control_tx_dtor_ast
      (_global stock_control_tx_dtor_name) with "Hdtor") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_control_tx_dtor_complete with "[$Hmod $HO $HR $HP $HL $HV $HE HK]").
    iIntros (result) "Hstorage HV HE Hret". iExists Vvoid. iFrame "Hret Hstorage".
    iApply ("HK" with "HV HE").
  Qed.
End TransactionScope.

Definition stock_control_tx_ctor_name :=
  Nscoped stock_control_tx_class (Nctor [stock_control_tx_ref_type; Tulong]).
Definition stock_control_tx_initialize :=
  Econstructor stock_control_tx_ctor_name
    [Ederef stock_control_this (Tnamed stock_control_vector_class);
      Ecast (Cintegral Tulong) (Eint 1 Tint)] stock_control_tx_type.
Definition stock_control_tx_decl :=
  Sdecl [Dvar "__tx" stock_control_tx_type (Some stock_control_tx_initialize)].
Definition stock_control_tx_construct_entry :=
  match stock_decision_tu.(symbols) !! stock_control_tx_helper_name with
  | Some (Omethod method) =>
    match method.(m_body) with
    | Some (UserDefined (Sseq [_; _; construct; _])) => construct
    | _ => Sskip
    end
  | _ => Sskip
  end.
Definition stock_control_tx_helper_ast :=
  Build_Method Tvoid stock_control_vector_class QM
    [("__args", Trv_ref stock_level_type)]%pstring CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq [release_assert; stock_control_tx_decl;
      stock_control_tx_construct_entry; stock_control_tx_advance]))).

Lemma stock_control_tx_helper_in_tu :
  stock_decision_tu.(symbols) !! stock_control_tx_helper_name = Some (Omethod stock_control_tx_helper_ast).
Proof. vm_compute. reflexivity. Qed.

Section InPlaceAppend.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_control_tx_live (tx vec buffer : ptr) index :=
    ((tx |-> structR stock_control_tx_class 1$m) **
     stock_control_tx_vectorR tx vec 1 **
     stock_control_tx_positionR tx (buffer .[ stock_level_type ! index ]) 1 **
     stock_control_tx_limitR tx (buffer .[ stock_level_type ! (index + 1) ]) 1)%I.

End InPlaceAppend.

Definition stock_tx_vector_arg := Evar "__v" stock_control_tx_ref_type.
Definition stock_tx_count_arg := Ecast Cl2r (Evar "__n" Tulong).
Definition stock_tx_read_old_end :=
  Ecast Cl2r (Emember false stock_tx_vector_arg (field_name.Id "__end_") false stock_level_pointer).
Definition stock_tx_compute_limit :=
  Ecast (Cnoop stock_control_const_level_pointer)
    (Ebinop Badd stock_tx_read_old_end stock_tx_count_arg stock_level_pointer).
Definition stock_tx_annotate_name : obj_name :=
  Nscoped stock_control_vector_class (Nfunction function_qualifiers.Nc "__annotate_increase" [Tulong]).
Definition stock_tx_annotate :=
  Sexpr (Emember_call false (inl (stock_tx_annotate_name, Direct,
    Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tulong])))
    (Ecast (Cnoop (Tref (Tconst (Tnamed stock_control_vector_class)))) stock_control_tx_vector)
    [stock_tx_count_arg]).
Definition stock_control_tx_ctor_ast :=
  Build_Ctor stock_control_tx_class
    [("__v", stock_control_tx_ref_type); ("__n", Tulong)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined ([
      Build_Initializer (InitField (field_name.Id "__v_")) stock_tx_vector_arg;
      Build_Initializer (InitField (field_name.Id "__pos_")) stock_tx_read_old_end;
      Build_Initializer (InitField (field_name.Id "__new_end_")) stock_tx_compute_limit
    ], Sseq [stock_tx_annotate]))).

Lemma stock_control_tx_ctor_in_tu :
  stock_decision_tu.(symbols) !! stock_control_tx_ctor_name = Some (Oconstructor stock_control_tx_ctor_ast).
Proof. vm_compute. reflexivity. Qed.

Section TransactionInitialization.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_tx_read_vector ρ (pv vec : ptr) K :
    _local ρ "__v" = pv ->
    let A := (pv |-> primR stock_control_tx_ref_type 1$m (Vref vec))%I in
    A ** (A -* K vec FreeTemps.id)
    |-- wp_lval stock_decision_tu ρ stock_tx_vector_arg K.
  Proof.
    intros Hlocal A. iIntros "[HA HK]". unfold stock_tx_vector_arg.
    iApply wp_lval_var. rewrite Hlocal. cbn [read_decl stock_control_tx_ref_type erase_qualifiers].
    iExists vec. iSplit.
    - iExists (cQp.mk false 1). iFrame.
    - iApply ("HK" with "HA").
  Qed.

  Local Lemma wp_stock_tx_read_old_end ρ (pv vec old : ptr) q K :
    _local ρ "__v" = pv ->
    let A := (pv |-> primR stock_control_tx_ref_type 1$m (Vref vec))%I in
    let E := stock_control_endR vec old q in
    A ** E ** (A -* E -* K (Vptr old) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ stock_tx_read_old_end K.
  Proof.
    intros Hlocal A E. iIntros "(HA & HE & HK)". unfold stock_tx_read_old_end.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_member; [reflexivity|]. iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_tx_read_vector with "[$HA HE HK]"); [exact Hlocal|].
    iIntros "HA". cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to stock_level_pointer _) with "HE") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vptr old). iSplit.
    - iExists (cQp.mk false q). iFrame "HE".
    - iApply ("HK" with "HA HE").
  Qed.

  Lemma wp_stock_tx_read_count ρ (pn : ptr) K :
    _local ρ "__n" = pn ->
    let N := (pn |-> primR Tulong 1$m (Vint 1))%I in
    N ** (N -* K (Vint 1) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ stock_tx_count_arg K.
  Proof.
    intros Hlocal N. iIntros "[HN HK]". unfold stock_tx_count_arg.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_var. rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tulong pn) with "HN") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vint 1). iSplit.
    - iExists (cQp.mk false 1). iFrame "HN".
    - iApply ("HK" with "HN").
  Qed.

  Local Lemma wp_stock_tx_compute_limit ρ (pv pn vec buffer : ptr) q index K :
    _local ρ "__v" = pv -> _local ρ "__n" = pn ->
    is_Some (size_of σ stock_level_type) ->
    let A := (pv |-> primR stock_control_tx_ref_type 1$m (Vref vec))%I in
    let N := (pn |-> primR Tulong 1$m (Vint 1))%I in
    let Old := buffer .[ stock_level_type ! index ] in
    let Next := buffer .[ stock_level_type ! (index + 1) ] in
    let E := stock_control_endR vec Old q in
    A ** N ** E ** valid_ptr Next **
    (A -* N -* E -* K (Vptr Next) (FreeTemps.id >*> FreeTemps.id)%free)
    |-- wp_operand stock_decision_tu ρ stock_tx_compute_limit K.
  Proof.
    intros Hv Hn Hsize A N Old Next E. iIntros "(HA & HN & HE & #Hv & HK)".
    iDestruct (observe (has_type (Vptr Old) stock_level_pointer) with "HE") as "#Hold".
    iDestruct (observe (has_type (Vint 1) Tulong) with "HN") as "#Hone".
    assert (Hnext_addr : Next = Old .[ stock_level_type ! 1 ]).
    { unfold Old, Next. rewrite o_sub_sub. reflexivity. }
    assert (Hadd : (has_type (Vptr Old) stock_level_pointer ** has_type (Vint 1) Tulong ** valid_ptr Next)%I
      |-- eval_binop stock_decision_tu Badd stock_level_pointer Tulong stock_level_pointer
        (Vptr Old) (Vint 1) (Vptr Next)).
    { iIntros "(#Hold & #Hone & #Hv)". iRight.
      iApply (eval_ptr_int_add stock_decision_tu int_rank.Ilong Unsigned Old Next 1 stock_level_type);
        [exact Hsize|exact Hnext_addr|iFrame "#"]. }
    iAssert (has_type (Vptr Next) stock_control_const_level_pointer) as "#Hnext".
    { rewrite (has_type_erase_qualifiers stock_control_const_level_pointer).
      rewrite Hnext_addr. iApply (has_type_ptr_sub_erase Old 1 stock_level_type); [exact Hsize|].
      iFrame "Hold". unfold Old. rewrite o_sub_sub. iExact "Hv". }
    unfold stock_tx_compute_limit. iApply wp_operand_cast_noop.
    iApply wp_operand_binop; [reflexivity|]. iApply eval2_intro. iSplit.
    - iApply (wp_stock_tx_read_old_end with "[$HA $HE HN HK]"); [exact Hv|].
      iIntros "HA HE".
      iApply (wp_stock_tx_read_count with "[$HN HA HE HK]"); [exact Hn|].
      iIntros "HN". iExists (Vptr Next). iSplitR.
      + iSplitR; [iApply Hadd; iFrame "#"|done].
      + iFrame "Hnext". iApply ("HK" with "HA HN HE").
    - iApply (wp_stock_tx_read_count with "[$HN HA HE HK]"); [exact Hn|].
      iIntros "HN".
      iApply (wp_stock_tx_read_old_end with "[$HA $HE HN HK]"); [exact Hv|].
      iIntros "HA HE". iExists (Vptr Next). iSplitR.
      + iSplitR; [iApply Hadd; iFrame "#"|done].
      + iFrame "Hnext". iApply ("HK" with "HA HN HE").
  Qed.
End TransactionInitialization.

Section TransactionConstructor.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_control_tx_ctor (tx pv pn vec buffer : ptr) qo index (Frame : mpred) (Q : ptr -> epred) :
    is_Some (size_of σ stock_level_type) ->
    let V := (vec |-> structR stock_control_vector_class qo$m)%I in
    let E := stock_control_endR vec (buffer .[ stock_level_type ! index ]) 1 in
    let A := (pv |-> primR stock_control_tx_ref_type 1$m (Vref vec))%I in
    let N := (pn |-> primR Tulong 1$m (Vint 1))%I in
    let Live := stock_control_tx_live tx vec buffer index in
    (forall ρ (K : Kpred), _this ρ = tx -> _local ρ "__v" = pv -> _local ρ "__n" = pn ->
      denoteModule stock_decision_tu ** V ** E ** A ** N ** Live ** Frame **
      (V -* E -* A -* N -* Live -* Frame -* K Normal)
      |-- wp stock_decision_tu ρ stock_tx_annotate K) ->
    denoteModule stock_decision_tu ** tx |-> tblockR stock_control_tx_type 1$m **
    valid_ptr (buffer .[ stock_level_type ! (index + 1) ]) ** V ** E ** A ** N ** Frame **
    (Forall rp : ptr, V -* E -* A -* N -* Live -* Frame -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_ctor stock_decision_tu stock_control_tx_ctor_ast [tx; pv; pn] Q.
  Proof.
    intros Hsize V E A N Live Hannotate.
    iIntros "(#Hmod & Hstorage & #Hvalid & HV & HE & HA & HN & HF & HQ)".
    iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iApply wp_ctor_intro. unfold stock_control_tx_ctor_ast. cbn.
    iFrame "Hstorage". iNext. iIntros "_". unfold wp_init_identity.
    rewrite (stock_control_tx_identity_empty false [] Hmodel)
      (stock_control_tx_identity_empty true [stock_control_tx_class] Hmodel) !_at_emp.
    iSplitR; [done|]. iIntros "_".
    iApply wp_initialize_intro. cbn [qual_norm].
    iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_tx_read_vector with "[$HA HV HE HN HF HQ]"); [reflexivity|].
    iIntros "HA HR".
    iApply (ft_nop_id stock_decision_tu).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_tx_read_old_end with "[$HA $HE HV HN HR HF HQ]"); [reflexivity|].
    iIntros "HA HE HP". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HP".
    iApply (ft_nop_id stock_decision_tu).
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    iApply (wp_stock_tx_compute_limit with "[$HA $HN $HE $Hvalid HV HR HP HF HQ]");
      [reflexivity|reflexivity|exact Hsize|].
    iIntros "HA HN HE HL". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HL".
    iApply (ft_nop_seq _ _ _ (ft_nop_id stock_decision_tu) (ft_nop_id stock_decision_tu)).
    iIntros "HT". iApply wp_seq.
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro.
    iAssert Live with "[HT HR HP HL]" as "HL".
    { unfold Live, stock_control_tx_live, stock_control_tx_vectorR,
        stock_control_tx_positionR, stock_control_tx_limitR. iFrame. }
    iApply (Hannotate with "[$Hmod $HV $HE $HA $HN $HL $HF HQ]"); [reflexivity|reflexivity|reflexivity|].
    iIntros "HV HE HA HN HL HF".
    cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono. iApply wp_block_nil.
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn_void /Kreturn_void_inner /=.
    iNext. iIntros (rp) "Hret". iApply ("HQ" with "HV HE HA HN HL HF Hret").
  Qed.
End TransactionConstructor.

Section TransactionConstructionCall.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_tx_vector_arg ρ (vec : ptr) qo K :
    _this ρ = vec ->
    let V := (vec |-> structR stock_control_vector_class qo$m)%I in
    V ** (Forall pv : ptr, V -* pv |-> primR stock_control_tx_ref_type 1$m (Vref vec) -* K pv FreeTemps.id)
    |-- call.wp_arg stock_decision_tu ρ stock_control_tx_ref_type
          (Ederef stock_control_this (Tnamed stock_control_vector_class)) K.
  Proof.
    intros Hthis V. iIntros "[HV HK]". iIntros (pv).
    iApply wp_initialize_intro. cbn [qual_norm].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_deref.
    unfold stock_control_this.
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_control_vector_class vec qo false
      with "[$HV HK]"); [exact Hthis|].
    iIntros "HV HA". iApply ("HK" with "HV HA").
  Qed.

  Local Lemma wp_stock_tx_one_arg ρ K :
    (Forall pn : ptr, pn |-> primR Tulong 1$m (Vint 1) -* K pn FreeTemps.id)
    |-- call.wp_arg stock_decision_tu ρ Tulong (Ecast (Cintegral Tulong) (Eint 1 Tint)) K.
  Proof.
    iIntros "HK". iIntros (pn).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply wp_operand_cast_integral. iApply (wp_op_int _ _ 1); [exact int_bound_1|].
    iExists (Vint 1). iSplitR.
    - iPureIntro. unfold conv_int. split; [apply int_bound_has_type, int_bound_1|reflexivity].
    - iIntros "HN". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HN".
      iApply ("HK" with "HN").
  Qed.

  Local Lemma wp_stock_tx_ctor_args ρ (vec : ptr) qo K :
    _this ρ = vec ->
    let V := (vec |-> structR stock_control_vector_class qo$m)%I in
    V ** (Forall (pv pn : ptr) ft, [| ft_nop stock_decision_tu ft |] -* V -*
      pv |-> primR stock_control_tx_ref_type 1$m (Vref vec) -*
      pn |-> primR Tulong 1$m (Vint 1) -* K [pv; pn] ft)
    |-- WPE.nd_seqs' 2
      [call.wp_arg stock_decision_tu ρ stock_control_tx_ref_type
        (Ederef stock_control_this (Tnamed stock_control_vector_class));
       call.wp_arg stock_decision_tu ρ Tulong (Ecast (Cintegral Tulong) (Eint 1 Tint))] K.
  Proof.
    intros Hthis V. iIntros "[HV HK]". simpl.
    iIntros (pre post arg Hargs).
    destruct pre as [|first [|second [|more ?]]]; inversion Hargs; subst post arg; simpl.
    - iApply (wp_stock_tx_vector_arg with "[$HV HK]"); [exact Hthis|].
      iIntros (pv) "HV HA".
      iIntros (pre post arg Hrest).
      destruct pre as [|next [|extra ?]]; inversion Hrest; subst post arg; simpl.
      iApply wp_stock_tx_one_arg. iIntros (pn) "HN".
      iApply ("HK" with "[] HV HA HN").
      iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
    - iApply wp_stock_tx_one_arg. iIntros (pn) "HN".
      iIntros (pre post arg Hrest).
      destruct pre as [|next [|extra ?]]; inversion Hrest; subst post arg; simpl.
      iApply (wp_stock_tx_vector_arg with "[$HV HN HK]"); [exact Hthis|].
      iIntros (pv) "HV HA". iApply ("HK" with "[] HV HA HN").
      iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Definition stock_control_tx_annotation_contract (tx vec buffer : ptr) qo index (Frame : mpred) : Prop :=
    let V := (vec |-> structR stock_control_vector_class qo$m)%I in
    let E := stock_control_endR vec (buffer .[ stock_level_type ! index ]) 1 in
    let Live := stock_control_tx_live tx vec buffer index in
    forall ρ (K : Kpred) (pv pn : ptr),
      _this ρ = tx -> _local ρ "__v" = pv -> _local ρ "__n" = pn ->
      let A := (pv |-> primR stock_control_tx_ref_type 1$m (Vref vec))%I in
      let N := (pn |-> primR Tulong 1$m (Vint 1))%I in
      denoteModule stock_decision_tu ** V ** E ** A ** N ** Live ** Frame **
      (V -* E -* A -* N -* Live -* Frame -* K Normal)
      |-- wp stock_decision_tu ρ stock_tx_annotate K.

  Theorem wp_stock_control_tx_initializer ρ (tx vec buffer : ptr) qo index (Frame : mpred) K :
    _this ρ = vec -> is_Some (size_of σ stock_level_type) ->
    stock_control_tx_annotation_contract tx vec buffer qo index Frame ->
    let V := (vec |-> structR stock_control_vector_class qo$m)%I in
    let E := stock_control_endR vec (buffer .[ stock_level_type ! index ]) 1 in
    let Live := stock_control_tx_live tx vec buffer index in
    denoteModule stock_decision_tu ** valid_ptr (buffer .[ stock_level_type ! (index + 1) ]) ** V ** E ** Frame **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* V -* E -* Live -* Frame -* K ft)
    |-- wp_initialize stock_decision_tu ρ stock_control_tx_type tx stock_control_tx_initialize K.
  Proof.
    intros Hthis Hsize Hannotate V E Live.
    iIntros "(#Hmod & #Hvalid & HV & HE & HF & HK)".
    iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iApply wp_initialize_intro. cbn [qual_norm]. unfold stock_control_tx_initialize.
    iApply wp_init_constructor; [reflexivity|].
    unfold wp_args. cbn.
    iApply (wp_stock_tx_ctor_args with "[$HV HE HF HK]"); [exact Hthis|].
    iIntros (pv pn ft Hft) "HV HA HN". iNext. iIntros "Hstorage".
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_control_tx_ctor_in_tu with "Hmod") as "#Hctor".
    iEval (unfold denoteSymbol; cbn [stock_control_tx_ctor_ast c_body]; rewrite _at_as_Rep) in "Hctor".
    iDestruct (ctor_at_ok stock_decision_tu Hmodel stock_control_tx_ctor_ast
      (_global stock_control_tx_ctor_name) with "Hctor") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_control_tx_ctor tx pv pn vec buffer qo index Frame
      with "[$Hmod $Hstorage $Hvalid $HV $HE $HA $HN $HF HK]"); [exact Hsize| |].
    { intros ρ' K' Htx Hv Hn. exact (Hannotate ρ' K' pv pn Htx Hv Hn). }
    iIntros (result) "HV HE HA HN HL HF Hret".
    rewrite -!interp_intro_seq -!interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "HN". iFrame "HN".
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (rewrite primR_anyR) in "HA". iFrame "HA".
    iApply interp_intro_id. iFrame "Hret".
    iApply ("HK" with "[] HV HE HL HF").
    iPureIntro. repeat apply ft_nop_seq; first [exact Hft|apply ft_nop_id].
  Qed.
End TransactionConstructionCall.

Section InitializedInPlaceAppend.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** The in-place path, with obligations for the annotation and the
      exact allocator construction statement. *)
  Theorem wp_stock_control_append_in_place_helper (vec arg buffer : ptr) qo index
      (Before After : mpred) (Q : ptr -> epred) :
    is_Some (size_of σ stock_level_type) ->
    let V := (vec |-> structR stock_control_vector_class qo$m)%I in
    let Old := stock_control_endR vec (buffer .[ stock_level_type ! index ]) 1 in
    let Next := buffer .[ stock_level_type ! (index + 1) ] in
    let End := stock_control_endR vec Next 1 in
    (forall tx, stock_control_tx_annotation_contract tx vec buffer qo index Before) ->
    (forall ρ (tx : ptr) (K_construct : Kpred),
      _this ρ = vec -> _local ρ "__args" = arg -> _local ρ "__tx" = tx ->
      denoteModule stock_decision_tu ** V ** Old ** Before ** stock_control_tx_live tx vec buffer index **
      (V -* Old -* After -* stock_control_tx_live tx vec buffer index -* K_construct Normal)
      |-- wp stock_decision_tu ρ stock_control_tx_construct_entry K_construct) ->
    denoteModule stock_decision_tu ** valid_ptr Next ** V ** Old ** Before **
    (Forall rp : ptr, V -* End -* After -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_decision_tu stock_control_tx_helper_ast [vec; arg] Q.
  Proof.
    intros Hsize V Old Next End Hannotate Hconstruct.
    iIntros "(#Hmod & #Hvalid & HV & HE & HB & HQ)".
    iApply wp_method_intro. unfold stock_control_tx_helper_ast. cbn. iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [HV HE HB HQ]"); [iIntros (rt); iApply Kmeth_to_Kcleanup|].
    iApply wp_stock_release_assert.
    rewrite wp_block_unfold. unfold stock_control_tx_decl. rewrite wp_decls_eq /=.
    iModIntro. iNext. iIntros (tx).
    iApply (wp_stock_control_tx_initializer _ tx vec buffer qo index Before
      with "[$Hmod $Hvalid $HV $HE $HB HQ]"); [reflexivity|exact Hsize|apply Hannotate|].
    iIntros (ft Hft) "HV HE HT HB".
    iApply Hft. do 2 iModIntro. iNext. iModIntro.
    fold stock_control_tx_scope.
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro.
    iApply (Hconstruct with "[$Hmod $HV $HE $HB $HT HQ]"); [reflexivity|reflexivity|reflexivity|].
    iIntros "HV HE HA (HT & Href & HP & HL)".
    cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono.
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro.
    iApply (wp_stock_control_tx_advance with "[$HT $HP $Hvalid Href HL HV HE HA HQ]");
      [reflexivity|exact Hsize|].
    iIntros "HT HP". cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono.
    iApply wp_block_nil.
    iApply (wp_stock_control_tx_scope_complete with "[$Hmod $HT $Href $HP $HL $HV $HE HA HQ]").
    iIntros "HV HE". iApply (Kmeth_void_normal Q (V ** End ** After)%I).
    iFrame "HV HE HA".
    iIntros (result) "(HV & HE & HA) Hret". iApply ("HQ" with "HV HE HA Hret").
  Qed.
End InitializedInPlaceAppend.

Definition stock_level_to_address_name : obj_name :=
  Ninst (Nscoped "std::__1"%cpp_name
    (Nfunction function_qualifiers.N "__to_address" [stock_level_pointer]))
    [Atype stock_level_type].
Definition stock_level_to_address_result := Ecast Cl2r (Evar "__p" stock_level_pointer).
Definition stock_level_to_address_ast :=
  Build_Func stock_level_pointer [("__p", stock_level_pointer)]%pstring
    CC_C Ar_Definite exception_spec.NoThrow
    (Some (Impl (Sseq [Sdecl []; Sreturn (Some stock_level_to_address_result)]))).

Lemma stock_level_to_address_in_tu :
  stock_decision_tu.(symbols) !! stock_level_to_address_name = Some (Ofunction stock_level_to_address_ast).
Proof. vm_compute. reflexivity. Qed.

Section AppendAddress.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_level_to_address_result ρ (pa address : ptr) q K :
    _local ρ "__p" = pa ->
    let A := (pa |-> primR stock_level_pointer q$m (Vptr address))%I in
    A ** (A -* K (Vptr address) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ stock_level_to_address_result K.
  Proof.
    intros Hlocal A. iIntros "[HA HK]". unfold stock_level_to_address_result.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_var. rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to stock_level_pointer pa) with "HA") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vptr address). iSplit.
    - iExists (cQp.mk false q). iFrame "HA".
    - iApply ("HK" with "HA").
  Qed.

  Theorem wp_stock_level_to_address (pa address : ptr) q (Q : ptr -> epred) :
    let A := (pa |-> primR stock_level_pointer q$m (Vptr address))%I in
    A ** (Forall rp : ptr, A -* rp |-> primR stock_level_pointer 1$m (Vptr address) -* Q rp)
    |-- wp_func stock_decision_tu stock_level_to_address_ast [pa] Q.
  Proof.
    intros A. iIntros "[HA HQ]".
    iApply wp_func_intro. unfold stock_level_to_address_ast. cbn. iNext. iApply wp_seq.
    iApply wp_stock_shrink_skip_decl.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_level_to_address_result with "[$HA HQ]"); [reflexivity|].
    iIntros "HA HR". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HR".
    iApply (ft_nop_id stock_decision_tu). iNext.
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. cbn. iNext. iApply ("HQ" with "HA HR").
  Qed.
End AppendAddress.
