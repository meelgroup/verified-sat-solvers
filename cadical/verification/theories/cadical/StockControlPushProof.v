From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From skylabs.lang.cpp.logic Require Import builtins.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockQueueCallerProof
  StockControlVectorProof StockLevelMoveProof StockControlConstructProof
  StockControlAnnotationProof StockControlAppendProof.

Open Scope Z_scope.

Definition stock_control_move_name : obj_name :=
  Ninst (Nscoped "std::__1"%cpp_name
    (Nfunction function_qualifiers.N "move" [stock_level_reference]))
    [Atype stock_level_reference].
Definition stock_control_move_type :=
  Tfunction (@FunctionType type CC_C Ar_Definite stock_level_move_ref [stock_level_reference]).
Definition stock_control_move_ast :=
  Build_Func stock_level_move_ref [("__t", stock_level_reference)]%pstring
    CC_C Ar_Definite exception_spec.NoThrow (Some (Builtin "move")).
Definition stock_control_move :=
  Ecall (Ecast (Cbuiltin2fun (Tptr stock_control_move_type))
    (Eglobal stock_control_move_name stock_control_move_type))
    [Evar "__x" stock_level_move_ref].

Lemma stock_control_move_in_tu :
  stock_decision_tu.(symbols) !! stock_control_move_name = Some (Ofunction stock_control_move_ast).
Proof. vm_compute. reflexivity. Qed.

Definition stock_control_push_name : obj_name :=
  Nscoped stock_control_vector_class
    (Nfunction function_qualifiers.N "push_back" [stock_level_move_ref]).
Definition stock_control_push_emplace :=
  Emember_call true (inl (stock_control_emplace_name, Direct,
    Tfunction (@FunctionType type CC_C Ar_Definite stock_level_reference [stock_level_move_ref])))
    stock_control_this [stock_control_move].
Definition stock_control_push_ast :=
  Build_Method Tvoid stock_control_vector_class QM [("__x", stock_level_move_ref)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq [Sexpr stock_control_push_emplace]))).

Lemma stock_control_push_in_tu :
  stock_decision_tu.(symbols) !! stock_control_push_name = Some (Omethod stock_control_push_ast).
Proof. vm_compute. reflexivity. Qed.

Section PushWithSpareCapacity.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_control_move_func (arg src : ptr) (Q : ptr -> epred) :
    let A := (arg |-> primR stock_level_reference 1$m (Vref src))%I in
    A ** (Forall rp : ptr, A -* rp |-> primR stock_level_reference 1$m (Vref src) -* Q rp)
    |-- wp_func stock_decision_tu stock_control_move_ast [arg] Q.
  Proof.
    intros A. iIntros "[HA HQ]". iApply wp_func_intro. unfold stock_control_move_ast. cbn.
    iApply wp_builtin_func_intro. cbn [read_args].
    iExists (Vref src). iSplit.
    - iExists (cQp.mk false 1). iFrame "HA".
    - iApply wp_move; [reflexivity|].
      iIntros (rp) "HR". iApply ("HQ" with "HA HR").
  Qed.

  Local Lemma wp_stock_control_move ρ (arg src : ptr) q K :
    _local ρ "__x" = arg ->
    let A := (arg |-> primR stock_level_reference q$m (Vref src))%I in
    denoteModule stock_decision_tu **
    reference_to stock_control_move_type (_global stock_control_move_name) ** A **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* A -* K src ft)
    |-- wp_xval stock_decision_tu ρ stock_control_move K.
  Proof.
    intros Hlocal A. iIntros "(#Hmod & #Hfn & HA & HK)".
    unfold stock_control_move. iApply wp_xval_call.
    unfold wp_call. iIntros "%Hmodel".
    cbn [stock_control_move_type]. unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_builtin2fun_cpp. iApply wp_lval_global.
    cbn [read_decl erase_qualifiers]. iSplitR; [iExact "Hfn"|].
    iExists (_global stock_control_move_name). iSplitR; [done|].
    iIntros (pre post argument Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post argument; simpl.
    iIntros (pa). iApply wp_initialize_intro. cbn [qual_norm].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_var.
    rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iExists src. iSplit; [iExists (cQp.mk false q); iFrame "HA"|].
    iIntros "Harg". iNext.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_control_move_in_tu with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_control_move_ast f_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok stock_decision_tu Hmodel stock_control_move_ast
      (_global stock_control_move_name) with "Hcode") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_control_move_func with "[$Harg HA HK]").
    iIntros (rp) "Harg HR".
    rewrite -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (rewrite primR_anyR) in "Harg". iFrame "Harg".
    iApply interp_intro_id. iExists src. iFrame "HR".
    iApply ("HK" with "[] HA"). iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  (** Release push_back delegates to emplace_back and discards its reference result. *)
  Theorem wp_stock_control_push_emplace (vec arg src : ptr) qo qarg
      (P R : mpred) (Q : ptr -> epred) :
    let V := (vec |-> structR stock_control_vector_class qo$m)%I in
    let Ref (p : ptr) (qr : Qp) := (p |-> primR stock_level_reference qr$m (Vref src))%I in
    (forall pa U, V ** Ref pa 1%Qp ** P **
      (Forall (slot rp : ptr), Ref pa 1%Qp -* R -*
        rp |-> primR stock_level_reference 1$m (Vref slot) -* U rp)
      |-- wp_method stock_decision_tu stock_control_emplace_ast [vec; pa] U) ->
    denoteModule stock_decision_tu **
    reference_to stock_control_move_type (_global stock_control_move_name) **
    V ** Ref arg qarg ** P **
    (Forall rp : ptr, Ref arg qarg -* R -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_decision_tu stock_control_push_ast [vec; arg] Q.
  Proof.
    intros V Ref Hemplace.
    iIntros "(#Hmod & #Hmove & HV & HA & HP & HQ)".
    iApply wp_method_intro. unfold stock_control_push_ast. cbn. iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [HV HA HP HQ]"); [iIntros (rt); iApply Kmeth_to_Kcleanup|].
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard, stock_control_push_emplace. cbn [valcat_of is_bf_glvalue].
    iApply wp_lval_member_call; [reflexivity|]. unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    unfold stock_control_this.
    iApply (wp_this_read_arrow stock_decision_tu _ stock_control_vector_class vec qo false
      with "[$HV HA HP HQ]"); [reflexivity|].
    iIntros "HV". iIntros (pre post e Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post e; simpl.
    iIntros (pa). iApply wp_initialize_intro. cbn [qual_norm]. iApply wp_glval_xval; [reflexivity|].
    iApply (wp_stock_control_move with "[$Hmod $Hmove $HA HV HP HQ]"); [reflexivity|].
    iIntros (ft Hft) "HA Hpa". unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_decision_tu stock_control_emplace_name stock_control_emplace_ast
      stock_control_vector_class stock_level_reference [stock_level_move_ref] [vec; pa]
      with "[$Hmod HV HA HP Hpa HQ]");
      [exact stock_control_emplace_in_tu|reflexivity|eexists; reflexivity|].
    iApply (Hemplace with "[$HV $Hpa $HP HA HQ]").
    iIntros (slot rp) "Hpa HR Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_decision_tu
        (zip_with (fun '(ty, _) p => (ty, p)) [(stock_level_move_ref, stock_control_move)] [pa])) =
      (FreeTemps.delete None stock_level_move_ref pa >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (unfold Ref; rewrite primR_anyR) in "Hpa". iFrame "Hpa". iApply interp_intro_id.
    iExists slot. iFrame "Hret".
    change (is_trivially_destructible stock_decision_tu (Trv_ref (Tnamed stock_level_class))) with true.
    iApply (ft_nop_seq _ _ _ (ft_nop_seq _ _ _ (ft_nop_id stock_decision_tu) Hft)
      (ft_nop_id stock_decision_tu)).
    cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono. iApply wp_block_nil.
    iApply (Kmeth_void_normal Q (Ref arg qarg ** R)%I).
    iFrame "HA HR". iIntros (out) "[HA HR] Hret". iApply ("HQ" with "HA HR Hret").
  Qed.

  (** Release `push_back(Level&&)` uses the same emplacement operation
      and discards its reference result. *)
  Theorem wp_stock_control_push_spare (vec arg buffer src : ptr) (address : N)
      qo qc qb qcap qarg q index cap literal trail count min_trail (Q : ptr -> epred) :
    size_of σ stock_level_type = Some 16%N -> align_of stock_level_type = Some 4%N ->
    (0 <= index < cap /\ cap <= 9223372036854775807) ->
    let Slot := buffer .[ stock_level_type ! index ] in
    let Next := buffer .[ stock_level_type ! (index + 1) ] in
    let V := (vec |-> structR stock_control_vector_class qo$m)%I in
    let F := stock_control_construct_frameR vec arg src qc qarg q literal trail count min_trail in
    let H := stock_control_annotation_headerR vec buffer qb qcap index cap in
    Slot <> nullptr -> ptr_vaddr buffer = Some address ->
    reference_to stock_control_move_type (_global stock_control_move_name) **
    V ** stock_control_endR vec Slot 1 ** F ** H ** stock_control_new_slotR Slot **
    (Forall (object rp : ptr), V -* stock_control_endR vec Next 1 -* F -* H -*
      stock_level_constructedR Slot object literal trail count min_trail -*
      rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_decision_tu stock_control_push_ast [vec; arg] Q.
  Proof.
    intros Hsize Halign Hbounds Slot Next V F H Hnonnull Haddress.
    iIntros "(#Hmove & HV & HE & HF & HH & HR & HQ)".
    iDestruct "HF" as "(#Hsymbols & HC & #Halloc & HA & HS)".
    iPoseProof "Hsymbols" as "HSymbolsCopy".
    iDestruct "HSymbolsCopy" as "(#Hmod & _ & _ & _)".
    set (P := (stock_control_construct_symbols ** reference_to (Tnamed stock_level_allocator_class)
      (stock_control_allocator_ptr vec) ** stock_control_endR vec Slot 1 **
      stock_control_capacity_address vec |-> structR stock_control_capacity_class qc$m **
      stock_level_moveR src q literal trail count min_trail ** H ** stock_control_new_slotR Slot)%I).
    set (R := (Exists object : ptr, V ** stock_control_endR vec Next 1 **
      stock_control_capacity_address vec |-> structR stock_control_capacity_class qc$m **
      stock_level_moveR src q literal trail count min_trail ** H ** stock_level_constructedR Slot object literal trail count min_trail)%I).
    iAssert P with "[HE HC HS HH HR]" as "HP".
    { unfold P. iSplitR; [iExact "Hsymbols"|]. iFrame "#∗". }
    iApply (wp_stock_control_push_emplace vec arg src qo qarg P R Q
      with "[$HV $HA HP HQ]").
    - intros pa U. iIntros "(HV & Hpa & (#Hsymbols & #Halloc & HE & HC & HS & HH & HR) & HK)".
      iApply (wp_stock_control_emplace_spare vec pa buffer src address qo qc qb qcap 1 q
        index cap literal trail count min_trail with "[$HV $HE $HH $HR HC HS Hpa HK]");
        [exact Hsize|exact Halign|exact Hbounds|exact Hnonnull|exact Haddress|].
      iSplitL "HC HS Hpa".
      { unfold stock_control_construct_frameR. iFrame "#∗". }
      iIntros (object rp) "HV HE (_ & HC & _ & Hpa & HS) HH HD Hret".
      iApply ("HK" $! Slot rp with "Hpa [HV HE HC HS HH HD] Hret").
      unfold R. iExists object. iFrame.
    - iSplitR; [iExact "Hmod"|]. iSplitR; [iExact "Hmove"|].
      iSplitL "HP"; [iExact "HP"|].
      iIntros (rp) "HA HR Hret". iDestruct "HR" as (object) "(HV & HE & HC & HS & HH & HD)".
      iApply ("HQ" with "HV HE [HC HA HS] HH HD Hret").
      unfold F, stock_control_construct_frameR. iSplitR; [iExact "Hsymbols"|]. iFrame "#∗".
  Qed.
End PushWithSpareCapacity.
