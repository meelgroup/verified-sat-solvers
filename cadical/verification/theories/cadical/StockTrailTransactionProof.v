From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockQueueSearchProof
  StockQueueCallerProof StockTrailDecisionProof StockTrailConstructProof.

Open Scope Z_scope.

Definition stock_trail_tx_this := Ethis (Tptr stock_trail_tx_type).
Definition stock_trail_tx_ref_type := Tref (Tnamed stock_trail_vector_class).
Definition stock_trail_tx_vector :=
  Emember true stock_trail_tx_this (field_name.Id "__v_") false stock_trail_tx_ref_type.
Definition stock_trail_tx_commit :=
  Sexpr (Eassign
    (Emember false stock_trail_tx_vector (field_name.Id "__end_") false stock_trail_int_pointer)
    (Ecast Cl2r (stock_trail_tx_position true stock_trail_tx_this)) stock_trail_int_pointer).
Definition stock_trail_tx_dtor_name : obj_name := Nscoped stock_trail_tx_class Ndtor.

Section TransactionCommit.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_trail_tx_vectorR (tx vec : ptr) q :=
    (tx ,, _field (Field stock_trail_tx_class (field_name.Id "__v_"))
      |-> primR stock_trail_tx_ref_type q$m (Vref vec))%I.

  Local Lemma wp_stock_trail_tx_read_position ρ (tx position : ptr) qt qp K :
    _this ρ = tx ->
    let O := (tx |-> structR stock_trail_tx_class qt$m)%I in
    let P := stock_trail_tx_positionR tx position qp in
    O ** P ** (O -* P -* K (Vptr position) FreeTemps.id)
    |-- wp_operand stock_propagation_tu ρ
      (Ecast Cl2r (stock_trail_tx_position true stock_trail_tx_this)) K.
  Proof.
    intros Hthis O P. iIntros "(HO & HP & HK)".
    change (Ecast Cl2r (stock_trail_tx_position true stock_trail_tx_this)) with
      (indexed_buffer_read_on false stock_trail_tx_class Tint "__pos_").
    iApply (wp_indexed_buffer_read_on stock_propagation_tu _ false stock_trail_tx_class Tint "__pos_"
      with "[HO HP HK]"); [reflexivity|exact Hthis|].
    iSplitL "HO HP".
    { unfold indexed_bufferR. rewrite _at_sep _at_offsetR. unfold O, P, stock_trail_tx_positionR. iFrame. }
    iIntros "Htx". iEval (unfold indexed_bufferR; rewrite _at_sep _at_offsetR) in "Htx".
    iDestruct "Htx" as "[HO HP]". iApply ("HK" with "HO HP").
  Qed.

  Theorem wp_stock_trail_tx_commit ρ (tx vec previous position : ptr) qt qv qp qo (K : Kpred) :
    _this ρ = tx ->
    let O := (tx |-> structR stock_trail_tx_class qt$m)%I in
    let V := (vec |-> structR stock_trail_vector_class qo$m)%I in
    let R := stock_trail_tx_vectorR tx vec qv in
    let P := stock_trail_tx_positionR tx position qp in
    O ** V ** R ** P ** stock_trail_endR vec previous 1 **
    (O -* V -* R -* P -* stock_trail_endR vec position 1 -* K Normal)
    |-- wp stock_propagation_tu ρ stock_trail_tx_commit K.
  Proof.
    intros Hthis O V R P. iIntros "(HO & HV & HR & HP & HE & HK)".
    unfold stock_trail_tx_commit. iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of is_bf_glvalue].
    iApply wp_lval_assign.
    assert (Hver : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver /=. unfold WPE.Mseq.
    iApply (wp_stock_trail_tx_read_position with "[$HO $HP HV HR HE HK]"); [exact Hthis|].
    iIntros "HO HP".
    unfold stock_trail_tx_vector, stock_trail_tx_this.
    iApply wp_lval_member; [reflexivity|].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_propagation_tu ρ stock_trail_tx_class tx qt false
      with "[$HO HV HR HP HE HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers].
    iExists vec. iSplit.
    - iExists (cQp.mk false qv). iFrame "HR".
    - cbn [read_decl stock_trail_int_pointer erase_qualifiers].
      iEval (unfold stock_trail_endR) in "HE".
      iDestruct (observe (reference_to stock_trail_int_pointer _) with "HE") as "#Href_end".
      iSplitR; [iExact "Href_end"|].
      iEval (rewrite primR_anyR) in "HE". iFrame "HE".
      iIntros "HE". iEval (rewrite tptsto_fuzzyR_intro tptsto_fuzzyR_Vxxx_primR //) in "HE".
      iApply (ft_nop_seq _ _ _ (ft_nop_id stock_propagation_tu) (ft_nop_id stock_propagation_tu)).
      iApply ("HK" with "HO HV HR HP HE").
  Qed.
End TransactionCommit.

Definition stock_trail_const_int_pointer := Tptr (Tconst Tint).
Definition stock_trail_tx_limit :=
  Ecast Cl2r (Emember true stock_trail_tx_this (field_name.Id "__new_end_") false
    (Tconst stock_trail_const_int_pointer)).
Definition stock_trail_tx_const_position :=
  Ecast (Cnoop stock_trail_const_int_pointer)
    (Ecast Cl2r (stock_trail_tx_position true stock_trail_tx_this)).
Definition stock_trail_tx_incomplete :=
  Ebinop Bneq stock_trail_tx_const_position stock_trail_tx_limit Tbool.
Definition stock_trail_tx_recovery :=
  match stock_propagation_tu.(symbols) !! stock_trail_tx_dtor_name with
  | Some (Odestructor dtor) =>
    match dtor.(d_body) with
    | Some (UserDefined (Sseq [_; Sif None None _ body Sskip])) => body
    | _ => Sskip
    end
  | _ => Sskip
  end.
Definition stock_trail_tx_finish :=
  Sif None None stock_trail_tx_incomplete stock_trail_tx_recovery Sskip.
Definition stock_trail_tx_dtor_ast :=
  Build_Dtor stock_trail_tx_class CC_C exception_spec.NoThrow
    (Some (UserDefined (Sseq [stock_trail_tx_commit; stock_trail_tx_finish]))).

Lemma stock_trail_tx_dtor_in_tu :
  stock_propagation_tu.(symbols) !! stock_trail_tx_dtor_name = Some (Odestructor stock_trail_tx_dtor_ast).
Proof. vm_compute. reflexivity. Qed.

Section TransactionCompletion.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_trail_tx_limitR (tx limit : ptr) q :=
    (tx ,, _field (Field stock_trail_tx_class (field_name.Id "__new_end_"))
      |-> primR stock_trail_int_pointer q$c (Vptr limit))%I.

  Local Lemma wp_stock_trail_tx_limit ρ (tx limit : ptr) qt ql K :
    _this ρ = tx ->
    let O := (tx |-> structR stock_trail_tx_class qt$m)%I in
    let L := stock_trail_tx_limitR tx limit ql in
    O ** L ** (O -* L -* K (Vptr limit) FreeTemps.id)
    |-- wp_operand stock_propagation_tu ρ stock_trail_tx_limit K.
  Proof.
    intros Hthis O L. iIntros "(HO & HL & HK)".
    unfold stock_trail_tx_limit, stock_trail_tx_this.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_propagation_tu ρ stock_trail_tx_class tx qt false
      with "[$HO HL HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to stock_trail_int_pointer _) with "HL") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vptr limit). iSplit.
    - iExists (cQp.mk true ql). iFrame "HL".
    - iApply ("HK" with "HO HL").
  Qed.

  Local Lemma wp_stock_trail_tx_const_position ρ (tx endptr : ptr) qt qp K :
    _this ρ = tx ->
    let O := (tx |-> structR stock_trail_tx_class qt$m)%I in
    let P := stock_trail_tx_positionR tx endptr qp in
    O ** P ** (O -* P -* K (Vptr endptr) FreeTemps.id)
    |-- wp_operand stock_propagation_tu ρ stock_trail_tx_const_position K.
  Proof.
    intros Hthis O P. iIntros "(HO & HP & HK)".
    unfold stock_trail_tx_const_position. iApply wp_operand_cast_noop.
    iApply (wp_stock_trail_tx_read_position with "[$HO $HP HK]"); [exact Hthis|].
    iIntros "HO HP".
    iDestruct (observe (has_type (Vptr endptr) stock_trail_int_pointer) with "HP") as "#Hptr".
    iSplitR.
    - rewrite (has_type_erase_qualifiers stock_trail_const_int_pointer). iExact "Hptr".
    - iApply ("HK" with "HO HP").
  Qed.

  Lemma wp_stock_trail_tx_complete_test ρ (tx endptr : ptr) qt qp ql K :
    _this ρ = tx ->
    let O := (tx |-> structR stock_trail_tx_class qt$m)%I in
    let P := stock_trail_tx_positionR tx endptr qp in
    let L := stock_trail_tx_limitR tx endptr ql in
    O ** P ** L ** (O -* P -* L -* K (Vbool false) (FreeTemps.id >*> FreeTemps.id)%free)
    |-- wp_operand stock_propagation_tu ρ stock_trail_tx_incomplete K.
  Proof.
    intros Hthis O P L. iIntros "(HO & HP & HL & HK)".
    iDestruct (observe (has_type (Vptr endptr) stock_trail_int_pointer) with "HL") as "#Hraw".
    iAssert (has_type (Vptr endptr) stock_trail_const_int_pointer) as "#Htype".
    { rewrite (has_type_erase_qualifiers stock_trail_const_int_pointer). iExact "Hraw". }
    assert (Hcompare : has_type (Vptr endptr) stock_trail_const_int_pointer
      |-- eval_binop stock_propagation_tu Bneq stock_trail_const_int_pointer
        stock_trail_const_int_pointer Tbool (Vptr endptr) (Vptr endptr) (Vbool false)).
    { iIntros "#Htype". iRight.
      iDestruct (eval_ptr_self_eq stock_propagation_tu (Tconst Tint) endptr with "Htype") as "Hsame".
      iDestruct (eval_ptr_neq stock_propagation_tu (Tconst Tint) endptr endptr true
        with "Hsame") as "[$ _]". }
    unfold stock_trail_tx_incomplete. iApply wp_operand_binop; [reflexivity|].
    iApply eval2_intro. iSplit.
    - iApply (wp_stock_trail_tx_const_position with "[$HO $HP HL HK]"); [exact Hthis|].
      iIntros "HO HP".
      iApply (wp_stock_trail_tx_limit with "[$HO $HL HP HK]"); [exact Hthis|].
      iIntros "HO HL". iExists (Vbool false). iSplitR.
      + iSplitR; [iApply Hcompare; iExact "Htype"|done].
      + iApply ("HK" with "HO HP HL").
    - iApply (wp_stock_trail_tx_limit with "[$HO $HL HP HK]"); [exact Hthis|].
      iIntros "HO HL".
      iApply (wp_stock_trail_tx_const_position with "[$HO $HP HL HK]"); [exact Hthis|].
      iIntros "HO HP". iExists (Vbool false). iSplitR.
      + iSplitR; [iApply Hcompare; iExact "Htype"|done].
      + iApply ("HK" with "HO HP HL").
  Qed.

  Theorem wp_stock_trail_tx_commit_body ρ (tx vec old endptr : ptr) qt qv qp qo ql (K : Kpred) :
    _this ρ = tx ->
    let O := (tx |-> structR stock_trail_tx_class qt$m)%I in
    let V := (vec |-> structR stock_trail_vector_class qo$m)%I in
    let R := stock_trail_tx_vectorR tx vec qv in
    let P := stock_trail_tx_positionR tx endptr qp in
    let L := stock_trail_tx_limitR tx endptr ql in
    let End := stock_trail_endR vec endptr 1 in
    O ** V ** R ** P ** L ** stock_trail_endR vec old 1 **
    (O -* V -* R -* P -* L -* End -* K Normal)
    |-- wp_block stock_propagation_tu ρ [stock_trail_tx_commit; stock_trail_tx_finish] K.
  Proof.
    intros Hthis O V R P L End. iIntros "(HO & HV & HR & HP & HL & HE & HK)".
    rewrite (wp_block_unfold stock_propagation_tu ρ [stock_trail_tx_commit; stock_trail_tx_finish] K).
    iModIntro. iNext. iModIntro.
    iApply (wp_stock_trail_tx_commit with "[$HO $HV $HR $HP $HE HL HK]"); [exact Hthis|].
    iIntros "HO HV HR HP HE". cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono.
    set (State := (O ** P ** L ** V ** R ** End **
      (O -* V -* R -* P -* L -* End -* K Normal))%I).
    unfold stock_trail_tx_finish.
    iApply (wp_block_if stock_propagation_tu ρ stock_trail_tx_incomplete
      stock_trail_tx_recovery Sskip [] K false State State); [|discriminate| |iFrame].
    - intros K_test. iIntros "((HO & HP & HL & HV & HR & HE & HK) & HT)".
      iApply (wp_stock_trail_tx_complete_test with "[$HO $HP $HL HV HR HE HK HT]"); [exact Hthis|].
      iIntros "HO HP HL". iApply ("HT" with "[] [$HO $HP $HL $HV $HR $HE $HK]").
      iPureIntro. apply ft_nop_seq; apply ft_nop_id.
    - intros _. iIntros "(HO & HP & HL & HV & HR & HE & HK)".
      iApply wp_skip_seq. iApply wp_block_nil.
      iApply ("HK" with "HO HV HR HP HL HE").
  Qed.
End TransactionCompletion.

Local Definition stock_trail_tx_struct :=
  Build_Struct []
    [mkMember (field_name.Id "__v_") stock_trail_tx_ref_type false None (Build_LayoutInfo 0);
     mkMember (field_name.Id "__pos_") stock_trail_int_pointer false None (Build_LayoutInfo 64);
     mkMember (field_name.Id "__new_end_") (Tconst stock_trail_const_int_pointer) false None (Build_LayoutInfo 128)]
    [] [] stock_trail_tx_dtor_name false None Unspecified 24 8.
Local Lemma stock_trail_tx_struct_in_tu :
  stock_propagation_tu.(types) !! stock_trail_tx_class = Some (Gstruct stock_trail_tx_struct).
Proof. vm_compute. reflexivity. Qed.

Section CompletedDestructor.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma stock_trail_tx_identity_empty incl path :
    stock_propagation_tu ⊧ σ ->
    derivationsR stock_propagation_tu incl stock_trail_tx_class path 1$m -|- emp.
  Proof.
    intros Hmodel.
    pose proof (sub_module_preserves_gstruct _ _ _ _ (genv_compat_submodule _ _ Hmodel)
      stock_trail_tx_struct_in_tu) as Hstruct.
    unfold derivationsR. rewrite NM.cardinal_1.
    pose proof (@NM.elements_1 _ (types _) stock_trail_tx_class (Gstruct stock_trail_tx_struct)
      (@NM.find_2 _ _ _ _ Hstruct)) as Hin.
    destruct (NM.elements (types (genv_tu σ))) as [|entry more]; [inversion Hin|].
    cbn [length func.derivationsR']. rewrite stock_trail_tx_struct_in_tu.
    assert (Hv : has_vtable stock_trail_tx_struct = false) by reflexivity.
    destruct incl; cbn [andb stock_trail_tx_struct s_bases]; rewrite ?Hv;
      change ((emp : Rep) ** emp -|- emp); apply bi.emp_sep.
  Qed.

  (** On success the transaction publishes its position and destroys
      its own fields without entering the annotation recovery branch. *)
  Theorem wp_stock_trail_tx_dtor_complete (tx vec previous endptr : ptr) qo (Q : ptr -> epred) :
    let V := (vec |-> structR stock_trail_vector_class qo$m)%I in
    let E := stock_trail_endR vec endptr 1 in
    denoteModule stock_propagation_tu ** (tx |-> structR stock_trail_tx_class 1$m) **
    stock_trail_tx_vectorR tx vec 1 ** stock_trail_tx_positionR tx endptr 1 **
    stock_trail_tx_limitR tx endptr 1 ** V ** stock_trail_endR vec previous 1 **
    (Forall rp : ptr, tx |-> tblockR stock_trail_tx_type 1$m -* V -* E -*
      rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_dtor stock_propagation_tu stock_trail_tx_dtor_ast [tx] Q.
  Proof.
    intros V E. iIntros "(#Hmod & HO & HR & HP & HL & HV & HE & HQ)".
    iDestruct (observe [| stock_propagation_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iApply wp_dtor_intro. cbn [stock_trail_tx_dtor_ast d_body d_class].
    iNext. iApply wp_seq.
    iApply (wp_stock_trail_tx_commit_body with "[$HO $HV $HR $HP $HL $HE HQ]"); [reflexivity|].
    iIntros "HO HV HR HP HL HE".
    rewrite /Kreturn_void /Kreturn_void_inner /KP /=.
    iFrame "HO".
    unfold wpd_members. cbn [stock_trail_tx_struct s_fields].
    rewrite -!interp_intro_seq -!interp_intro_delete -!interp_intro_id.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (unfold stock_trail_tx_limitR; rewrite primR_anyR) in "HL". iFrame "HL".
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (unfold stock_trail_tx_positionR; rewrite primR_anyR) in "HP". iFrame "HP".
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (unfold stock_trail_tx_vectorR; rewrite primR_anyR) in "HR". iFrame "HR".
    unfold wp_revert_identity.
    rewrite (stock_trail_tx_identity_empty true [stock_trail_tx_class] Hmodel)
      (stock_trail_tx_identity_empty false [] Hmodel) !_at_emp.
    iSplitR; [done|]. iIntros "_".
    unfold wpd_bases. cbn [stock_trail_tx_struct s_bases map FreeTemps.seqs_rev].
    iApply interp_intro_id. iIntros "Hstorage". iNext.
    iIntros (rp) "Hret". iApply ("HQ" with "Hstorage HV HE Hret").
  Qed.
End CompletedDestructor.

Section TransactionScope.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_trail_tx_scope (tx : ptr) (K : Kpred) :=
    Kfree stock_propagation_tu
      (FreeTemps.id >*> FreeTemps.delete (Some "__tx"%pstring) stock_trail_tx_type tx)%free K.

  Lemma wp_stock_trail_tx_scope_complete (tx vec previous endptr : ptr) qo (K : Kpred) :
    let V := (vec |-> structR stock_trail_vector_class qo$m)%I in
    let E := stock_trail_endR vec endptr 1 in
    denoteModule stock_propagation_tu ** (tx |-> structR stock_trail_tx_class 1$m) **
    stock_trail_tx_vectorR tx vec 1 ** stock_trail_tx_positionR tx endptr 1 **
    stock_trail_tx_limitR tx endptr 1 ** V ** stock_trail_endR vec previous 1 **
    (V -* E -* K Normal)
    |-- stock_trail_tx_scope tx K Normal.
  Proof.
    intros V E. iIntros "(#Hmod & HO & HR & HP & HL & HV & HE & HK)".
    unfold stock_trail_tx_scope, Kfree, Kfree_inner, KP. simpl.
    rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete.
    rewrite destroy_val_unfold /=. iModIntro. iNext.
    iApply wp_destroy_named_intro_struct; [exact stock_trail_tx_struct_in_tu|].
    iApply wp_destructor_intro. unfold wp_mfptr.
    iDestruct (observe [| stock_propagation_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_trail_tx_dtor_in_tu with "Hmod") as "#Hdtor".
    iEval (unfold denoteSymbol; cbn [stock_trail_tx_dtor_ast d_body]; rewrite _at_as_Rep) in "Hdtor".
    iDestruct (dtor_at_ok stock_propagation_tu Hmodel stock_trail_tx_dtor_ast
      (_global stock_trail_tx_dtor_name) with "Hdtor") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_trail_tx_dtor_complete with "[$Hmod $HO $HR $HP $HL $HV $HE HK]").
    iIntros (result) "Hstorage HV HE Hret". iExists Vvoid. iFrame "Hret Hstorage".
    iApply ("HK" with "HV HE").
  Qed.
End TransactionScope.

Section ConstructAndCommit.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_trail_initialized_transaction ρ (vec tx arg buffer src : ptr)
      qo qc q literal index (K : Kpred) :
    _this ρ = vec -> _local ρ "__tx" = tx -> _local ρ "__args" = arg ->
    size_of σ Tint = Some 4%N -> align_of Tint = Some 4%N ->
    let Slot := buffer .[ Tint ! index ] in
    let Next := buffer .[ Tint ! (index + 1) ] in
    let Source := (src |-> primR Tint q$m (Vint literal))%I in
    Slot <> nullptr ->
    stock_trail_construct_symbols ** stock_trail_construct_argsR vec tx arg Slot src qo qc 1 1 ** Source **
    stock_trail_tx_vectorR tx vec 1 ** stock_trail_tx_limitR tx Next 1 ** stock_trail_endR vec Slot 1 **
    Slot |-> blockR 4 1$m ** Slot |-> alignedR 4 ** valid_ptr Next **
    (Forall object : ptr, stock_trail_allocatorR vec qo qc -* stock_trail_argR arg src -* Source -*
      stock_trail_endR vec Next 1 -* stock_trail_constructedR Slot object literal -* K Normal)
    |-- wp_block stock_propagation_tu ρ (skipn 2 stock_trail_tx_helper_body) (stock_trail_tx_scope tx K).
  Proof.
    intros Hthis Htx Harg Hsize Halign Slot Next Source Hnonnull.
    iIntros "(#Hsymbols & HP & HS & HR & HL & HE & Hblock & Halign & #Hnext & HK)".
    iApply (wp_stock_trail_construct_tail ρ vec tx arg buffer src qo qc 1 q literal index
      with "[$Hsymbols $HP $HS $Hblock $Halign $Hnext HR HL HE HK]");
      [exact Hthis|exact Htx|exact Harg|exact Hsize|exact Halign|exact Hnonnull|].
    iIntros (object) "(HA & HO & HP & Harg) HS HD".
    iDestruct "HA" as "(HV & HC & #Halloc)".
    iDestruct "Hsymbols" as "(#Hmod & _)".
    iApply (wp_stock_trail_tx_scope_complete with "[$Hmod $HO $HR $HP $HL $HV $HE HC Harg HS HD HK]").
    iIntros "HV HE". iApply ("HK" with "[$HV $HC $Halloc] Harg HS HE HD").
  Qed.
End ConstructAndCommit.

Definition stock_trail_tx_ctor_name :=
  Nscoped stock_trail_tx_class (Nctor [stock_trail_tx_ref_type; Tulong]).
Definition stock_trail_tx_initialize :=
  Econstructor stock_trail_tx_ctor_name
    [Ederef stock_trail_vector_this (Tnamed stock_trail_vector_class);
      Ecast (Cintegral Tulong) (Eint 1 Tint)] stock_trail_tx_type.
Definition stock_trail_tx_decl :=
  Sdecl [Dvar "__tx" stock_trail_tx_type (Some stock_trail_tx_initialize)].
Definition stock_trail_tx_helper_ast :=
  Build_Method Tvoid stock_trail_vector_class QM
    [("__args", stock_trail_const_int_ref)]%pstring CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq [release_assert; stock_trail_tx_decl;
      stock_trail_tx_construct_entry; stock_trail_tx_advance]))).

Lemma stock_trail_tx_helper_in_tu :
  stock_propagation_tu.(symbols) !! stock_trail_spare_helper_name = Some (Omethod stock_trail_tx_helper_ast).
Proof. vm_compute. reflexivity. Qed.

Section InPlaceAppend.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_trail_tx_live (tx vec buffer : ptr) index :=
    ((tx |-> structR stock_trail_tx_class 1$m) **
     stock_trail_tx_vectorR tx vec 1 **
     stock_trail_tx_positionR tx (buffer .[ Tint ! index ]) 1 **
     stock_trail_tx_limitR tx (buffer .[ Tint ! (index + 1) ]) 1)%I.

End InPlaceAppend.

Definition stock_trail_tx_vector_arg := Evar "__v" stock_trail_tx_ref_type.
Definition stock_trail_tx_count_arg := Ecast Cl2r (Evar "__n" Tulong).
Definition stock_trail_tx_read_old_end :=
  Ecast Cl2r (Emember false stock_trail_tx_vector_arg (field_name.Id "__end_") false stock_trail_int_pointer).
Definition stock_trail_tx_compute_limit :=
  Ecast (Cnoop stock_trail_const_int_pointer)
    (Ebinop Badd stock_trail_tx_read_old_end stock_trail_tx_count_arg stock_trail_int_pointer).
Definition stock_trail_tx_annotate_name : obj_name :=
  Nscoped stock_trail_vector_class (Nfunction function_qualifiers.Nc "__annotate_increase" [Tulong]).
Definition stock_trail_tx_annotate :=
  Sexpr (Emember_call false (inl (stock_trail_tx_annotate_name, Direct,
    Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tulong])))
    (Ecast (Cnoop (Tref (Tconst (Tnamed stock_trail_vector_class)))) stock_trail_tx_vector)
    [stock_trail_tx_count_arg]).
Definition stock_trail_tx_ctor_ast :=
  Build_Ctor stock_trail_tx_class
    [("__v", stock_trail_tx_ref_type); ("__n", Tulong)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined ([
      Build_Initializer (InitField (field_name.Id "__v_")) stock_trail_tx_vector_arg;
      Build_Initializer (InitField (field_name.Id "__pos_")) stock_trail_tx_read_old_end;
      Build_Initializer (InitField (field_name.Id "__new_end_")) stock_trail_tx_compute_limit
    ], Sseq [stock_trail_tx_annotate]))).

Lemma stock_trail_tx_ctor_in_tu :
  stock_propagation_tu.(symbols) !! stock_trail_tx_ctor_name = Some (Oconstructor stock_trail_tx_ctor_ast).
Proof. vm_compute. reflexivity. Qed.

Section TransactionInitialization.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_trail_tx_read_vector ρ (pv vec : ptr) K :
    _local ρ "__v" = pv ->
    let A := (pv |-> primR stock_trail_tx_ref_type 1$m (Vref vec))%I in
    A ** (A -* K vec FreeTemps.id)
    |-- wp_lval stock_propagation_tu ρ stock_trail_tx_vector_arg K.
  Proof.
    intros Hlocal A. iIntros "[HA HK]". unfold stock_trail_tx_vector_arg.
    iApply wp_lval_var. rewrite Hlocal. cbn [read_decl stock_trail_tx_ref_type erase_qualifiers].
    iExists vec. iSplit.
    - iExists (cQp.mk false 1). iFrame.
    - iApply ("HK" with "HA").
  Qed.

  Local Lemma wp_stock_trail_tx_read_old_end ρ (pv vec old : ptr) q K :
    _local ρ "__v" = pv ->
    let A := (pv |-> primR stock_trail_tx_ref_type 1$m (Vref vec))%I in
    let E := stock_trail_endR vec old q in
    A ** E ** (A -* E -* K (Vptr old) FreeTemps.id)
    |-- wp_operand stock_propagation_tu ρ stock_trail_tx_read_old_end K.
  Proof.
    intros Hlocal A E. iIntros "(HA & HE & HK)". unfold stock_trail_tx_read_old_end.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_member; [reflexivity|]. iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_trail_tx_read_vector with "[$HA HE HK]"); [exact Hlocal|].
    iIntros "HA". cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to stock_trail_int_pointer _) with "HE") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vptr old). iSplit.
    - iExists (cQp.mk false q). iFrame "HE".
    - iApply ("HK" with "HA HE").
  Qed.

  Lemma wp_stock_trail_tx_read_count ρ (pn : ptr) K :
    _local ρ "__n" = pn ->
    let N := (pn |-> primR Tulong 1$m (Vint 1))%I in
    N ** (N -* K (Vint 1) FreeTemps.id)
    |-- wp_operand stock_propagation_tu ρ stock_trail_tx_count_arg K.
  Proof.
    intros Hlocal N. iIntros "[HN HK]". unfold stock_trail_tx_count_arg.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_var. rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tulong pn) with "HN") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vint 1). iSplit.
    - iExists (cQp.mk false 1). iFrame "HN".
    - iApply ("HK" with "HN").
  Qed.

  Local Lemma wp_stock_trail_tx_compute_limit ρ (pv pn vec buffer : ptr) q index K :
    _local ρ "__v" = pv -> _local ρ "__n" = pn ->
    is_Some (size_of σ Tint) ->
    let A := (pv |-> primR stock_trail_tx_ref_type 1$m (Vref vec))%I in
    let N := (pn |-> primR Tulong 1$m (Vint 1))%I in
    let Old := buffer .[ Tint ! index ] in
    let Next := buffer .[ Tint ! (index + 1) ] in
    let E := stock_trail_endR vec Old q in
    A ** N ** E ** valid_ptr Next **
    (A -* N -* E -* K (Vptr Next) (FreeTemps.id >*> FreeTemps.id)%free)
    |-- wp_operand stock_propagation_tu ρ stock_trail_tx_compute_limit K.
  Proof.
    intros Hv Hn Hsize A N Old Next E. iIntros "(HA & HN & HE & #Hv & HK)".
    iDestruct (observe (has_type (Vptr Old) stock_trail_int_pointer) with "HE") as "#Hold".
    iDestruct (observe (has_type (Vint 1) Tulong) with "HN") as "#Hone".
    assert (Hnext_addr : Next = Old .[ Tint ! 1 ]).
    { unfold Old, Next. rewrite o_sub_sub. reflexivity. }
    assert (Hadd : (has_type (Vptr Old) stock_trail_int_pointer ** has_type (Vint 1) Tulong ** valid_ptr Next)%I
      |-- eval_binop stock_propagation_tu Badd stock_trail_int_pointer Tulong stock_trail_int_pointer
        (Vptr Old) (Vint 1) (Vptr Next)).
    { iIntros "(#Hold & #Hone & #Hv)". iRight.
      iApply (eval_ptr_int_add stock_propagation_tu int_rank.Ilong Unsigned Old Next 1 Tint);
        [exact Hsize|exact Hnext_addr|iFrame "#"]. }
    iAssert (has_type (Vptr Next) stock_trail_const_int_pointer) as "#Hnext".
    { rewrite (has_type_erase_qualifiers stock_trail_const_int_pointer).
      rewrite Hnext_addr. iApply (has_type_ptr_sub_erase Old 1 Tint); [exact Hsize|].
      iFrame "Hold". unfold Old. rewrite o_sub_sub. iExact "Hv". }
    unfold stock_trail_tx_compute_limit. iApply wp_operand_cast_noop.
    iApply wp_operand_binop; [reflexivity|]. iApply eval2_intro. iSplit.
    - iApply (wp_stock_trail_tx_read_old_end with "[$HA $HE HN HK]"); [exact Hv|].
      iIntros "HA HE".
      iApply (wp_stock_trail_tx_read_count with "[$HN HA HE HK]"); [exact Hn|].
      iIntros "HN". iExists (Vptr Next). iSplitR.
      + iSplitR; [iApply Hadd; iFrame "#"|done].
      + iFrame "Hnext". iApply ("HK" with "HA HN HE").
    - iApply (wp_stock_trail_tx_read_count with "[$HN HA HE HK]"); [exact Hn|].
      iIntros "HN".
      iApply (wp_stock_trail_tx_read_old_end with "[$HA $HE HN HK]"); [exact Hv|].
      iIntros "HA HE". iExists (Vptr Next). iSplitR.
      + iSplitR; [iApply Hadd; iFrame "#"|done].
      + iFrame "Hnext". iApply ("HK" with "HA HN HE").
  Qed.
End TransactionInitialization.

Section TransactionConstructor.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_trail_tx_ctor (tx pv pn vec buffer : ptr) qo index (Frame : mpred) (Q : ptr -> epred) :
    is_Some (size_of σ Tint) ->
    let V := (vec |-> structR stock_trail_vector_class qo$m)%I in
    let E := stock_trail_endR vec (buffer .[ Tint ! index ]) 1 in
    let A := (pv |-> primR stock_trail_tx_ref_type 1$m (Vref vec))%I in
    let N := (pn |-> primR Tulong 1$m (Vint 1))%I in
    let Live := stock_trail_tx_live tx vec buffer index in
    (forall ρ (K : Kpred), _this ρ = tx -> _local ρ "__v" = pv -> _local ρ "__n" = pn ->
      denoteModule stock_propagation_tu ** V ** E ** A ** N ** Live ** Frame **
      (V -* E -* A -* N -* Live -* Frame -* K Normal)
      |-- wp stock_propagation_tu ρ stock_trail_tx_annotate K) ->
    denoteModule stock_propagation_tu ** tx |-> tblockR stock_trail_tx_type 1$m **
    valid_ptr (buffer .[ Tint ! (index + 1) ]) ** V ** E ** A ** N ** Frame **
    (Forall rp : ptr, V -* E -* A -* N -* Live -* Frame -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_ctor stock_propagation_tu stock_trail_tx_ctor_ast [tx; pv; pn] Q.
  Proof.
    intros Hsize V E A N Live Hannotate.
    iIntros "(#Hmod & Hstorage & #Hvalid & HV & HE & HA & HN & HF & HQ)".
    iDestruct (observe [| stock_propagation_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iApply wp_ctor_intro. unfold stock_trail_tx_ctor_ast. cbn.
    iFrame "Hstorage". iNext. iIntros "_". unfold wp_init_identity.
    rewrite (stock_trail_tx_identity_empty false [] Hmodel)
      (stock_trail_tx_identity_empty true [stock_trail_tx_class] Hmodel) !_at_emp.
    iSplitR; [done|]. iIntros "_".
    iApply wp_initialize_intro. cbn [qual_norm].
    iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_trail_tx_read_vector with "[$HA HV HE HN HF HQ]"); [reflexivity|].
    iIntros "HA HR".
    iApply (ft_nop_id stock_propagation_tu).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_trail_tx_read_old_end with "[$HA $HE HV HN HR HF HQ]"); [reflexivity|].
    iIntros "HA HE HP". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HP".
    iApply (ft_nop_id stock_propagation_tu).
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    iApply (wp_stock_trail_tx_compute_limit with "[$HA $HN $HE $Hvalid HV HR HP HF HQ]");
      [reflexivity|reflexivity|exact Hsize|].
    iIntros "HA HN HE HL". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HL".
    iApply (ft_nop_seq _ _ _ (ft_nop_id stock_propagation_tu) (ft_nop_id stock_propagation_tu)).
    iIntros "HT". iApply wp_seq.
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro.
    iAssert Live with "[HT HR HP HL]" as "HL".
    { unfold Live, stock_trail_tx_live, stock_trail_tx_vectorR,
        stock_trail_tx_positionR, stock_trail_tx_limitR. iFrame. }
    iApply (Hannotate with "[$Hmod $HV $HE $HA $HN $HL $HF HQ]"); [reflexivity|reflexivity|reflexivity|].
    iIntros "HV HE HA HN HL HF".
    cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono. iApply wp_block_nil.
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn_void /Kreturn_void_inner /=.
    iNext. iIntros (rp) "Hret". iApply ("HQ" with "HV HE HA HN HL HF Hret").
  Qed.
End TransactionConstructor.

Section TransactionConstructionCall.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_trail_tx_vector_arg ρ (vec : ptr) qo K :
    _this ρ = vec ->
    let V := (vec |-> structR stock_trail_vector_class qo$m)%I in
    V ** (Forall pv : ptr, V -* pv |-> primR stock_trail_tx_ref_type 1$m (Vref vec) -* K pv FreeTemps.id)
    |-- call.wp_arg stock_propagation_tu ρ stock_trail_tx_ref_type
          (Ederef stock_trail_vector_this (Tnamed stock_trail_vector_class)) K.
  Proof.
    intros Hthis V. iIntros "[HV HK]". iIntros (pv).
    iApply wp_initialize_intro. cbn [qual_norm].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_deref.
    unfold stock_trail_vector_this.
    iApply (wp_this_read_arrow stock_propagation_tu ρ stock_trail_vector_class vec qo false
      with "[$HV HK]"); [exact Hthis|].
    iIntros "HV HA". iApply ("HK" with "HV HA").
  Qed.

  Local Lemma wp_stock_trail_tx_one_arg ρ K :
    (Forall pn : ptr, pn |-> primR Tulong 1$m (Vint 1) -* K pn FreeTemps.id)
    |-- call.wp_arg stock_propagation_tu ρ Tulong (Ecast (Cintegral Tulong) (Eint 1 Tint)) K.
  Proof.
    iIntros "HK". iIntros (pn).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply wp_operand_cast_integral. iApply (wp_op_int _ _ 1); [exact int_bound_1|].
    iExists (Vint 1). iSplitR.
    - iPureIntro. unfold conv_int. split; [apply int_bound_has_type, int_bound_1|reflexivity].
    - iIntros "HN". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HN".
      iApply ("HK" with "HN").
  Qed.

  Local Lemma wp_stock_trail_tx_ctor_args ρ (vec : ptr) qo K :
    _this ρ = vec ->
    let V := (vec |-> structR stock_trail_vector_class qo$m)%I in
    V ** (Forall (pv pn : ptr) ft, [| ft_nop stock_propagation_tu ft |] -* V -*
      pv |-> primR stock_trail_tx_ref_type 1$m (Vref vec) -*
      pn |-> primR Tulong 1$m (Vint 1) -* K [pv; pn] ft)
    |-- WPE.nd_seqs' 2
      [call.wp_arg stock_propagation_tu ρ stock_trail_tx_ref_type
        (Ederef stock_trail_vector_this (Tnamed stock_trail_vector_class));
       call.wp_arg stock_propagation_tu ρ Tulong (Ecast (Cintegral Tulong) (Eint 1 Tint))] K.
  Proof.
    intros Hthis V. iIntros "[HV HK]". simpl.
    iIntros (pre post arg Hargs).
    destruct pre as [|first [|second [|more ?]]]; inversion Hargs; subst post arg; simpl.
    - iApply (wp_stock_trail_tx_vector_arg with "[$HV HK]"); [exact Hthis|].
      iIntros (pv) "HV HA".
      iIntros (pre post arg Hrest).
      destruct pre as [|next [|extra ?]]; inversion Hrest; subst post arg; simpl.
      iApply wp_stock_trail_tx_one_arg. iIntros (pn) "HN".
      iApply ("HK" with "[] HV HA HN").
      iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
    - iApply wp_stock_trail_tx_one_arg. iIntros (pn) "HN".
      iIntros (pre post arg Hrest).
      destruct pre as [|next [|extra ?]]; inversion Hrest; subst post arg; simpl.
      iApply (wp_stock_trail_tx_vector_arg with "[$HV HN HK]"); [exact Hthis|].
      iIntros (pv) "HV HA". iApply ("HK" with "[] HV HA HN").
      iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Definition stock_trail_tx_annotation_contract (tx vec buffer : ptr) qo index (Frame : mpred) : Prop :=
    let V := (vec |-> structR stock_trail_vector_class qo$m)%I in
    let E := stock_trail_endR vec (buffer .[ Tint ! index ]) 1 in
    let Live := stock_trail_tx_live tx vec buffer index in
    forall ρ (K : Kpred) (pv pn : ptr),
      _this ρ = tx -> _local ρ "__v" = pv -> _local ρ "__n" = pn ->
      let A := (pv |-> primR stock_trail_tx_ref_type 1$m (Vref vec))%I in
      let N := (pn |-> primR Tulong 1$m (Vint 1))%I in
      denoteModule stock_propagation_tu ** V ** E ** A ** N ** Live ** Frame **
      (V -* E -* A -* N -* Live -* Frame -* K Normal)
      |-- wp stock_propagation_tu ρ stock_trail_tx_annotate K.

  Theorem wp_stock_trail_tx_initializer ρ (tx vec buffer : ptr) qo index (Frame : mpred) K :
    _this ρ = vec -> is_Some (size_of σ Tint) ->
    stock_trail_tx_annotation_contract tx vec buffer qo index Frame ->
    let V := (vec |-> structR stock_trail_vector_class qo$m)%I in
    let E := stock_trail_endR vec (buffer .[ Tint ! index ]) 1 in
    let Live := stock_trail_tx_live tx vec buffer index in
    denoteModule stock_propagation_tu ** valid_ptr (buffer .[ Tint ! (index + 1) ]) ** V ** E ** Frame **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* V -* E -* Live -* Frame -* K ft)
    |-- wp_initialize stock_propagation_tu ρ stock_trail_tx_type tx stock_trail_tx_initialize K.
  Proof.
    intros Hthis Hsize Hannotate V E Live.
    iIntros "(#Hmod & #Hvalid & HV & HE & HF & HK)".
    iDestruct (observe [| stock_propagation_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iApply wp_initialize_intro. cbn [qual_norm]. unfold stock_trail_tx_initialize.
    iApply wp_init_constructor; [reflexivity|].
    unfold wp_args. cbn.
    iApply (wp_stock_trail_tx_ctor_args with "[$HV HE HF HK]"); [exact Hthis|].
    iIntros (pv pn ft Hft) "HV HA HN". iNext. iIntros "Hstorage".
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_trail_tx_ctor_in_tu with "Hmod") as "#Hctor".
    iEval (unfold denoteSymbol; cbn [stock_trail_tx_ctor_ast c_body]; rewrite _at_as_Rep) in "Hctor".
    iDestruct (ctor_at_ok stock_propagation_tu Hmodel stock_trail_tx_ctor_ast
      (_global stock_trail_tx_ctor_name) with "Hctor") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_trail_tx_ctor tx pv pn vec buffer qo index Frame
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

Section TrailAppendHelper.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_trail_append_frameR (vec arg slot src : ptr) qc q literal :=
    (stock_trail_construct_symbols **
     stock_trail_capacity_address vec |-> structR stock_trail_capacity_class qc$m **
     reference_to (Tnamed stock_trail_allocator_class) (stock_trail_allocator_ptr vec) **
     stock_trail_argR arg src ** src |-> primR Tint q$m (Vint literal) **
     slot |-> blockR 4 1$m ** slot |-> alignedR 4)%I.

  Theorem wp_stock_trail_append_helper (vec arg buffer src : ptr) qo qc q literal index
      (Extra : mpred) (Q : ptr -> epred) :
    size_of σ Tint = Some 4%N -> align_of Tint = Some 4%N ->
    let Slot := buffer .[ Tint ! index ] in
    let Next := buffer .[ Tint ! (index + 1) ] in
    let V := (vec |-> structR stock_trail_vector_class qo$m)%I in
    let Frame := (stock_trail_append_frameR vec arg Slot src qc q literal ** Extra)%I in
    let Source := (src |-> primR Tint q$m (Vint literal))%I in
    let Post object := (stock_trail_allocatorR vec qo qc ** stock_trail_argR arg src ** Source **
      stock_trail_endR vec Next 1 ** stock_trail_constructedR Slot object literal ** Extra)%I in
    Slot <> nullptr ->
    (forall tx, stock_trail_tx_annotation_contract tx vec buffer qo index Frame) ->
    denoteModule stock_propagation_tu ** valid_ptr Next ** V ** stock_trail_endR vec Slot 1 ** Frame **
    (Forall (object rp : ptr), Post object -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_propagation_tu stock_trail_tx_helper_ast [vec; arg] Q.
  Proof.
    intros Hsize Halign Slot Next V Frame Source Post Hnonnull Hannotate.
    iIntros "(#Hmod & #Hvalid & HV & HE & HF & HQ)".
    assert (Hsizeof : is_Some (size_of σ Tint)) by (rewrite Hsize; eexists; reflexivity).
    iApply wp_method_intro. unfold stock_trail_tx_helper_ast. cbn. iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [HV HE HF HQ]"); [iIntros (rt); iApply Kmeth_to_Kcleanup|].
    iApply wp_stock_release_assert.
    rewrite wp_block_unfold. unfold stock_trail_tx_decl. rewrite wp_decls_eq /=.
    iModIntro. iNext. iIntros (tx).
    iApply (wp_stock_trail_tx_initializer _ tx vec buffer qo index Frame
      with "[HV HE HF HQ]"); [reflexivity|exact Hsizeof|apply Hannotate|].
    iSplitR; [iExact "Hmod"|]. iSplitR; [iExact "Hvalid"|].
    iFrame "HV HE". iSplitL "HF"; [iExact "HF"|].
    iIntros (ft Hft) "HV HE (HO & HR & HP & HL) HF".
    iApply Hft. do 2 iModIntro. iNext. iModIntro.
    fold stock_trail_tx_scope.
    rewrite -stock_trail_tx_construct_tail_in_tu.
    iDestruct "HF" as "((#Hsymbols & HC & #Halloc & Harg & HS & Hblock & Halign) & HX)".
    iApply (wp_stock_trail_initialized_transaction _ vec tx arg buffer src qo qc q literal index
      with "[$Hsymbols $HV $HC $Halloc $HO $HP $Harg $HS $HR $HL $HE $Hblock $Halign $Hvalid HQ HX]");
      [reflexivity|reflexivity|reflexivity|exact Hsize|exact Halign|exact Hnonnull|].
    iIntros (object) "HA Harg HS HE HD".
    iApply (Kmeth_void_normal Q (Post object)).
    iSplitL "HA Harg HS HE HD HX".
    { unfold Post. iFrame. }
    iIntros (rp) "Hpost Hret". iApply ("HQ" with "Hpost Hret").
  Qed.
End TrailAppendHelper.

Definition stock_trail_spare_helper_expr :=
  Emember_call true (inl (stock_trail_spare_helper_name, Direct,
    Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [stock_trail_const_int_ref])))
    stock_trail_vector_this [stock_trail_forward].

Lemma stock_trail_spare_helper_call_in_tu :
  stock_trail_spare_helper_call = Sexpr stock_trail_spare_helper_expr.
Proof. vm_compute. reflexivity. Qed.

Section TrailSpareBranch.
  Context `{Σ : cpp_logic} {σ : genv}.

  Lemma wp_stock_trail_spare_helper_call ρ (vec arg buffer src : ptr) qo qc q literal index
      (Extra : mpred) (K : Kpred) :
    _this ρ = vec -> _local ρ "__args" = arg ->
    size_of σ Tint = Some 4%N -> align_of Tint = Some 4%N ->
    let Slot := buffer .[ Tint ! index ] in
    let Next := buffer .[ Tint ! (index + 1) ] in
    let V := (vec |-> structR stock_trail_vector_class qo$m)%I in
    let Source := (src |-> primR Tint q$m (Vint literal))%I in
    Slot <> nullptr ->
    (forall pa tx, stock_trail_tx_annotation_contract tx vec buffer qo index
      (stock_trail_append_frameR vec pa Slot src qc q literal ** Extra)%I) ->
    V ** stock_trail_endR vec Slot 1 ** stock_trail_append_frameR vec arg Slot src qc q literal **
    Extra ** valid_ptr Next **
    (Forall object : ptr, stock_trail_allocatorR vec qo qc -* stock_trail_argR arg src -* Source -*
      stock_trail_endR vec Next 1 -* stock_trail_constructedR Slot object literal -* Extra -* K Normal)
    |-- wp stock_propagation_tu ρ stock_trail_spare_helper_call K.
  Proof.
    intros Hthis Harg Hsize Halign Slot Next V Source Hnonnull Hannotate.
    iIntros "(HV & HE & (#Hsymbols & HC & #Halloc & HA & HS & Hblock & Halign) & HX & #Hnext & HK)".
    iDestruct "Hsymbols" as "(#Hmod & #Htraits & #Haddr & #Hforward)".
    rewrite stock_trail_spare_helper_call_in_tu. unfold stock_trail_spare_helper_expr.
    iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of type_of].
    iApply wp_operand_member_call; [reflexivity|]. unfold wp_mcall.
    assert (Hver : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    unfold stock_trail_vector_this.
    iApply (wp_this_read_arrow stock_propagation_tu ρ stock_trail_vector_class vec qo false
      with "[$HV HE HC HA HS Hblock Halign HX HK]"); [exact Hthis|].
    iIntros "HV". iIntros (pre post e Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post e; simpl.
    iIntros (pa). iApply wp_initialize_intro. cbn [qual_norm].
    iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_trail_forward with "[$Hmod $Hforward $HA HV HE HC HS Hblock Halign HX HK]"); [exact Harg|].
    iIntros (ft Hft) "HA Hpa". unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_propagation_tu stock_trail_spare_helper_name stock_trail_tx_helper_ast
      stock_trail_vector_class Tvoid [stock_trail_const_int_ref] [vec; pa]
      with "[$Hmod HV HE HC HA HS Hblock Halign Hpa HX HK]");
      [exact stock_trail_tx_helper_in_tu|reflexivity|eexists; reflexivity|].
    iApply (wp_stock_trail_append_helper vec pa buffer src qo qc q literal index Extra
      with "[HV HE HC HS Hblock Halign Hpa HX HA HK]");
      [exact Hsize|exact Halign|exact Hnonnull|apply Hannotate|].
    iSplitR; [iExact "Hmod"|]. iSplitR; [iExact "Hnext"|].
    iFrame "HV HE".
    iSplitL "HC HS Hblock Halign Hpa HX".
    { unfold stock_trail_append_frameR, stock_trail_construct_symbols. iFrame "#∗". }
    iIntros (object rp) "(HV & Hpa & HS & HE & HD & HX) Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_propagation_tu
        (zip_with (fun '(ty, _) p => (ty, p)) [(stock_trail_const_int_ref, stock_trail_forward)] [pa])) =
      (FreeTemps.delete None stock_trail_const_int_ref pa >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (unfold stock_trail_argR; rewrite primR_anyR) in "Hpa". iFrame "Hpa". iApply interp_intro_id.
    rewrite operand_receive.unlock. iExists Vvoid.
    iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    iApply (ft_nop_seq _ _ _ (ft_nop_seq _ _ _ (ft_nop_id stock_propagation_tu) Hft)
      (ft_nop_id stock_propagation_tu)).
    iApply ("HK" with "HV HA HS HE HD HX").
  Qed.

  Theorem wp_stock_trail_spare_append ρ (vec pend arg buffer src : ptr) qo qc q literal index
      (Extra : mpred) (K : Kpred) :
    _this ρ = vec -> _local ρ "__end" = pend -> _local ρ "__args" = arg ->
    size_of σ Tint = Some 4%N -> align_of Tint = Some 4%N ->
    let Slot := buffer .[ Tint ! index ] in
    let Next := buffer .[ Tint ! (index + 1) ] in
    let V := (vec |-> structR stock_trail_vector_class qo$m)%I in
    let Source := (src |-> primR Tint q$m (Vint literal))%I in
    Slot <> nullptr ->
    (forall pa tx, stock_trail_tx_annotation_contract tx vec buffer qo index
      (stock_trail_append_frameR vec pa Slot src qc q literal ** Extra)%I) ->
    V ** stock_trail_endR vec Slot 1 ** stock_trail_append_frameR vec arg Slot src qc q literal **
    Extra ** pend |-> primR stock_trail_int_pointer 1$m (Vptr Slot) ** valid_ptr Next **
    (Forall object : ptr, stock_trail_allocatorR vec qo qc -* stock_trail_argR arg src -* Source -*
      stock_trail_endR vec Next 1 -* stock_trail_constructedR Slot object literal -* Extra -*
      pend |-> primR stock_trail_int_pointer 1$m (Vptr Next) -* K Normal)
    |-- wp stock_propagation_tu ρ (stock_trail_emplace_branch true) K.
  Proof.
    intros Hthis Hend Harg Hsize Halign Slot Next V Source Hnonnull Hannotate.
    iIntros "(HV & HE & HF & HX & HC & #Hnext & HK)".
    set (Before := (V ** stock_trail_endR vec Slot 1 **
      stock_trail_append_frameR vec arg Slot src qc q literal ** Extra ** valid_ptr Next)%I).
    set (After := (Exists object : ptr, stock_trail_allocatorR vec qo qc **
      stock_trail_argR arg src ** Source ** stock_trail_endR vec Next 1 **
      stock_trail_constructedR Slot object literal ** Extra)%I).
    iApply (wp_stock_trail_spare_from_helper ρ pend buffer index Before After K);
      [exact Hend|rewrite Hsize; eexists; reflexivity| |].
    - intros Kcall. iIntros "((HV & HE & HF & HX & #Hnext) & HK)".
      iApply (wp_stock_trail_spare_helper_call ρ vec arg buffer src qo qc q literal index Extra Kcall
        with "[HV HE HF HX HK]"); [exact Hthis|exact Harg|exact Hsize|exact Halign|exact Hnonnull|apply Hannotate|].
      iFrame "HV HE". iSplitL "HF"; [iExact "HF"|].
      iSplitL "HX"; [iExact "HX"|]. iSplitR; [iExact "Hnext"|].
      iIntros (object) "HV HA HS HE HD HX". iApply "HK". iExists object. iFrame.
    - iSplitL "HV HE HF HX"; [unfold Before; iFrame "#∗"|].
      iFrame "HC Hnext".
      iIntros "(%object & HV & HA & HS & HE & HD & HX) HC".
      iApply ("HK" with "HV HA HS HE HD HX HC").
  Qed.
End TrailSpareBranch.

Section AssignmentSpareAppend.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_trail_raw_slotR (slot : ptr) :=
    (slot |-> blockR 4 1$m ** slot |-> alignedR 4)%I.

  Lemma stock_trail_raw_slot_ref (slot : ptr) :
    align_of Tint = Some 4%N -> stock_trail_raw_slotR slot |-- reference_to Tint slot.
  Proof.
    intros Halign. unfold stock_trail_raw_slotR. iIntros "[Hblock Hal]".
    iEval (rewrite blockR_eq /blockR_def _at_sep; cbn [N.to_nat seq big_sepL]) in "Hblock".
    iDestruct "Hblock" as "(_ & Hbyte & _)".
    iEval (rewrite _at_offsetR /= offset_ptr_sub_0 //) in "Hbyte".
    assert (Hbyte : slot |-> anyR Tbyte 1$m |-- (Exists v : val, slot |-> tptstoR Tbyte 1$m v)%I).
    { rewrite -_at_exists. apply _at_mono, anyR_tptstoR_val. done. }
    iDestruct (Hbyte with "Hbyte") as (v) "Hbyte".
    iDestruct (observe (reference_to Tbyte slot) with "Hbyte") as "#Hb".
    iDestruct (reference_to_elim with "Hb") as "(_ & _ & #Hv & #Hs)".
    iApply (reference_to_intro with "Hs").
    rewrite has_type_ptr'. iFrame "Hv".
    iEval (rewrite _at_alignedR) in "Hal". iDestruct "Hal" as %Ha.
    iPureIntro. exists 4%N. split; assumption.
  Qed.

  Theorem wp_stock_assignment_trail_spare_in tu ρ (solver plit cap buffer : ptr)
      qo qv qc qcap literal index (Extra : mpred) (K : Kpred) :
    sub_module stock_propagation_tu tu ->
    _this ρ = solver -> _local ρ "lit" = plit ->
    size_of σ Tint = Some 4%N -> align_of Tint = Some 4%N ->
    let vec := stock_trail_vector_address solver in
    let Slot := buffer .[ Tint ! index ] in
    let Next := buffer .[ Tint ! (index + 1) ] in
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let V := (vec |-> structR stock_trail_vector_class qv$m)%I in
    let Lit := (plit |-> primR Tint 1$m (Vint literal))%I in
    let CapField := (stock_trail_capacity_address vec ,, _field (Field stock_trail_capacity_class (field_name.Id "__cap_"))
      |-> primR stock_trail_int_pointer qcap$m (Vptr cap))%I in
    let C := stock_trail_capacityR vec cap qc qcap in
    let Allocator := reference_to (Tnamed stock_trail_allocator_class) (stock_trail_allocator_ptr vec) in
    let Before := (stock_trail_construct_symbols ** Allocator ** stock_trail_raw_slotR Slot ** valid_ptr Next ** Extra)%I in
    let After := (C ** Allocator ** Extra ** (Exists object, stock_trail_constructedR Slot object literal))%I in
    Slot <> nullptr ->
    (forall pa tx, stock_trail_tx_annotation_contract tx vec buffer qv index
      (stock_trail_append_frameR vec pa Slot plit qc 1 literal ** (CapField ** Extra))%I) ->
    denoteModule stock_propagation_tu ** O ** V ** Lit ** ptr_ord_comparable Slot cap N.ltb true **
    stock_trail_endR vec Slot 1 ** C ** Before **
    (O -* Lit -* (V ** stock_trail_endR vec Next 1 ** After) -*
      wp_block tu ρ (skipn 26 stock_assign_body) K)
    |-- wp_block tu ρ (skipn 25 stock_assign_body) K.
  Proof.
    intros Hsub Hthis Hlit Hsize Halign vec Slot Next O V Lit CapField C Allocator Before After Hnonnull Hannotate.
    assert (Hsizeof : is_Some (size_of σ Tint)) by (rewrite Hsize; eexists; reflexivity).
    apply (wp_stock_assignment_trail_from_branch_in tu ρ solver plit Slot cap buffer
      qo qv qc qcap literal index true Before After K Hsub Hthis Hlit Hsizeof).
    intros ρ' arg pend Kbranch Hrecv Harg.
    iIntros "(HV & HE & (HC & Hcap) & HA & HLit & (#Hsymbols & #Halloc & Hraw & #Hnext & HX) & Hcursor & HQ)".
    assert (Href : Observe (reference_to Tint Slot) (stock_trail_raw_slotR Slot)).
    { eapply observe_intro_persistent; [typeclasses eauto|apply stock_trail_raw_slot_ref, Halign]. }
    iDestruct (observe (reference_to Tint Slot) with "Hraw") as "#Hslot".
    iDestruct "Hraw" as "[Hblock Halign]".
    iApply (wp_stock_trail_spare_append (Rbind "__end" pend ρ') vec pend arg buffer plit
      qv qc 1 literal index (CapField ** Extra)%I Kbranch
        with "[HV HE HC Hcap HA HLit Hblock Halign HX Hcursor HQ]");
      [exact Hrecv|reflexivity|exact Harg|exact Hsize|exact Halign|exact Hnonnull|apply Hannotate|].
    iFrame "HV HE".
    iSplitL "HC HA HLit Hblock Halign"; [unfold stock_trail_append_frameR; iFrame "#∗"|].
    iFrame "Hcap HX Hcursor". iSplitR; [iExact "Hnext"|].
    iIntros (object) "(HV & HC & _) HA HLit HE HD [Hcap HX] Hcursor".
    iApply ("HQ" $! Next with "HV HE HA HLit Hcursor Hslot [HC Hcap HX HD]").
    unfold After, C, stock_trail_capacityR. iFrame "#∗".
  Qed.
  Theorem wp_stock_assignment_trail_spare ρ (solver plit cap buffer : ptr)
      qo qv qc qcap literal index (Extra : mpred) (K : Kpred) :
    _this ρ = solver -> _local ρ "lit" = plit ->
    size_of σ Tint = Some 4%N -> align_of Tint = Some 4%N ->
    let vec := stock_trail_vector_address solver in
    let Slot := buffer .[ Tint ! index ] in
    let Next := buffer .[ Tint ! (index + 1) ] in
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let V := (vec |-> structR stock_trail_vector_class qv$m)%I in
    let Lit := (plit |-> primR Tint 1$m (Vint literal))%I in
    let CapField := (stock_trail_capacity_address vec ,, _field (Field stock_trail_capacity_class (field_name.Id "__cap_"))
      |-> primR stock_trail_int_pointer qcap$m (Vptr cap))%I in
    let C := stock_trail_capacityR vec cap qc qcap in
    let Allocator := reference_to (Tnamed stock_trail_allocator_class) (stock_trail_allocator_ptr vec) in
    let Before := (stock_trail_construct_symbols ** Allocator ** stock_trail_raw_slotR Slot ** valid_ptr Next ** Extra)%I in
    let After := (C ** Allocator ** Extra ** (Exists object, stock_trail_constructedR Slot object literal))%I in
    Slot <> nullptr ->
    (forall pa tx, stock_trail_tx_annotation_contract tx vec buffer qv index
      (stock_trail_append_frameR vec pa Slot plit qc 1 literal ** (CapField ** Extra))%I) ->
    denoteModule stock_propagation_tu ** O ** V ** Lit ** ptr_ord_comparable Slot cap N.ltb true **
    stock_trail_endR vec Slot 1 ** C ** Before **
    (O -* Lit -* (V ** stock_trail_endR vec Next 1 ** After) -*
      wp_block stock_propagation_tu ρ (skipn 26 stock_assign_body) K)
    |-- wp_block stock_propagation_tu ρ (skipn 25 stock_assign_body) K.
  Proof. apply wp_stock_assignment_trail_spare_in. reflexivity. Qed.
End AssignmentSpareAppend.
