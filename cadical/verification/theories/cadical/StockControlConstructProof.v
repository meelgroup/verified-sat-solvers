From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockQueueCallerProof
  StockControlVectorProof StockControlTransactionProof StockLevelMoveProof.

Open Scope Z_scope.

Definition stock_control_allocator :=
  Emember false stock_control_capacity_record (field_name.Id "__alloc_") false (Tnamed stock_level_allocator_class).
Definition stock_control_storage_read :=
  Ecast Cl2r (stock_control_tx_position false stock_control_tx_variable).
Definition stock_level_to_address_type :=
  Tfunction (@FunctionType type CC_C Ar_Definite stock_level_pointer [stock_level_pointer]).
Definition stock_control_storage_address :=
  Ecall (Ecast Cfun2ptr (Eglobal stock_level_to_address_name stock_level_to_address_type)) [stock_control_storage_read].
Definition stock_level_traits_construct_type :=
  Tfunction (@FunctionType type CC_C Ar_Definite Tvoid
    [stock_level_allocator_ref; stock_level_pointer; stock_level_move_ref]).
Definition stock_control_construct_call :=
  Ecall (Ecast Cfun2ptr (Eglobal stock_level_traits_construct_name stock_level_traits_construct_type))
    [stock_control_allocator; stock_control_storage_address; stock_control_forward].

Lemma stock_control_construct_call_in_tu :
  stock_control_tx_construct_entry = Sexpr stock_control_construct_call.
Proof. vm_compute. reflexivity. Qed.

Section SlotAndAllocator.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_control_allocator_ptr (vec : ptr) :=
    stock_control_capacity_address vec ,, _field (Field stock_control_capacity_class (field_name.Id "__alloc_")).
  Definition stock_control_allocatorR (vec : ptr) qo qc :=
    (vec |-> structR stock_control_vector_class qo$m **
     stock_control_capacity_address vec |-> structR stock_control_capacity_class qc$m **
     reference_to (Tnamed stock_level_allocator_class) (stock_control_allocator_ptr vec))%I.

  Lemma wp_stock_control_allocator ρ (vec : ptr) qo qc K :
    _this ρ = vec ->
    stock_control_allocatorR vec qo qc **
    (stock_control_allocatorR vec qo qc -* K (stock_control_allocator_ptr vec) FreeTemps.id)
    |-- wp_lval stock_decision_tu ρ stock_control_allocator K.
  Proof.
    intros Hthis. iIntros "((HO & HC & #Ha) & HK)".
    unfold stock_control_allocator, stock_control_capacity_record, stock_control_this.
    iApply wp_lval_member; [reflexivity|].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_control_vector_class vec qo false
      with "[$HO HC HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers].
    iDestruct (structR_reference_to with "HC") as "#Hcap".
    iSplitR; [iExact "Hcap"|]. iSplitR; [iExact "Ha"|].
    iApply ("HK" with "[$HO $HC $Ha]").
  Qed.

  Local Lemma wp_stock_control_storage_read ρ (tx storage : ptr) qt qp K :
    _local ρ "__tx" = tx ->
    let T := (tx |-> structR stock_control_tx_class qt$m)%I in
    let P := stock_control_tx_positionR tx storage qp in
    T ** P ** (T -* P -* K (Vptr storage) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ stock_control_storage_read K.
  Proof.
    intros Hlocal T P. iIntros "(HT & HP & HK)".
    unfold stock_control_storage_read, stock_control_tx_position, stock_control_tx_variable.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_member; [reflexivity|].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_var.
    rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (structR_reference_to with "HT") as "#Htx".
    iDestruct (observe (reference_to stock_level_pointer _) with "HP") as "#Hpos".
    iSplitR; [iExact "Htx"|]. iSplitR; [iExact "Hpos"|]. iExists (Vptr storage). iSplit.
    - iExists (cQp.mk false qp). iFrame "HP".
    - iApply ("HK" with "HT HP").
  Qed.

  Lemma wp_stock_control_storage_address ρ (tx storage : ptr) qt qp K :
    _local ρ "__tx" = tx ->
    let T := (tx |-> structR stock_control_tx_class qt$m)%I in
    let P := stock_control_tx_positionR tx storage qp in
    denoteModule stock_decision_tu **
    reference_to stock_level_to_address_type (_global stock_level_to_address_name) ** T ** P **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* T -* P -* K (Vptr storage) ft)
    |-- wp_operand stock_decision_tu ρ stock_control_storage_address K.
  Proof.
    intros Hlocal T P. iIntros "(#Hmod & #Hfn & HT & HP & HK)".
    unfold stock_control_storage_address. iApply wp_operand_call.
    unfold wp_call. iIntros "%Hmodel". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_fun2ptr_cpp. iApply wp_lval_global.
    cbn [read_decl erase_qualifiers]. iSplitR; [iExact "Hfn"|].
    iExists (_global stock_level_to_address_name). iSplitR; [done|].
    iIntros (pre post argument Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post argument; simpl.
    iIntros (pa). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_control_storage_read with "[$HT $HP HK]"); [exact Hlocal|].
    iIntros "HT HP Harg". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
    iNext.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_level_to_address_in_tu with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_level_to_address_ast f_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok stock_decision_tu Hmodel stock_level_to_address_ast
      (_global stock_level_to_address_name) with "Hcode") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_level_to_address with "[$Harg HT HP HK]").
    iIntros (rp) "Harg Hret".
    rewrite -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Harg". iFrame "Harg".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists (Vptr storage). iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hret". iFrame "Hret".
    iApply ("HK" with "[] HT HP"). iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.
End SlotAndAllocator.

Section ConstructArguments.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_construct_arg_in (tu : translation_unit) (P : mpred) (slot : ptr -> mpred)
      (arg : wp.WPE.M ptr) : Prop :=
    forall K_a, P ** (Forall (p : ptr) ft, [| ft_nop tu ft |] -* P -* slot p -* K_a p ft)
      |-- arg K_a.

  Lemma wp_stock_construct_three_args_in tu (first second third : wp.WPE.M ptr) (P : mpred)
      (A B C : ptr -> mpred) K :
    stock_construct_arg_in tu P A first -> stock_construct_arg_in tu P B second -> stock_construct_arg_in tu P C third ->
    P ** (Forall (pa pb pc : ptr) ft, [| ft_nop tu ft |] -* P -* A pa -* B pb -* C pc -* K [pa; pb; pc] ft)
    |-- WPE.nd_seqs' 3 [first; second; third] K.
  Proof.
    intros HA HB HC. iIntros "[HP HK]". simpl.
    iIntros (pre post arg Hargs).
    destruct pre as [|a [|b [|c [|more ?]]]]; inversion Hargs; subst; simpl.
    - iApply (HA with "[$HP HK]"). iIntros (pa ft1 Hft1) "HP HslotA".
      iIntros (pre2 post2 arg2 Hrest).
      destruct pre2 as [|next [|extra [|tail2 ?]]]; inversion Hrest; subst; simpl.
      + iApply (HB with "[$HP HslotA HK]"). iIntros (pb ft2 Hft2) "HP HslotB".
        iIntros (pre3 post3 arg3 Hlast).
        destruct pre3 as [|last [|unused ?]]; inversion Hlast; subst; simpl.
        iApply (HC with "[$HP HslotA HslotB HK]"). iIntros (pc ft3 Hft3) "HP HslotC".
        iApply ("HK" with "[] HP HslotA HslotB HslotC").
        iPureIntro. repeat apply ft_nop_seq; first [assumption|apply ft_nop_id].
      + iApply (HC with "[$HP HslotA HK]"). iIntros (pc ft2 Hft2) "HP HslotC".
        iIntros (pre3 post3 arg3 Hlast).
        destruct pre3 as [|last [|unused ?]]; inversion Hlast; subst; simpl.
        iApply (HB with "[$HP HslotA HslotC HK]"). iIntros (pb ft3 Hft3) "HP HslotB".
        iApply ("HK" with "[] HP HslotA HslotB HslotC").
        iPureIntro. repeat apply ft_nop_seq; first [assumption|apply ft_nop_id].
    - iApply (HB with "[$HP HK]"). iIntros (pb ft1 Hft1) "HP HslotB".
      iIntros (pre2 post2 arg2 Hrest).
      destruct pre2 as [|next [|extra [|tail2 ?]]]; inversion Hrest; subst; simpl.
      + iApply (HA with "[$HP HslotB HK]"). iIntros (pa ft2 Hft2) "HP HslotA".
        iIntros (pre3 post3 arg3 Hlast).
        destruct pre3 as [|last [|unused ?]]; inversion Hlast; subst; simpl.
        iApply (HC with "[$HP HslotB HslotA HK]"). iIntros (pc ft3 Hft3) "HP HslotC".
        iApply ("HK" with "[] HP HslotA HslotB HslotC").
        iPureIntro. repeat apply ft_nop_seq; first [assumption|apply ft_nop_id].
      + iApply (HC with "[$HP HslotB HK]"). iIntros (pc ft2 Hft2) "HP HslotC".
        iIntros (pre3 post3 arg3 Hlast).
        destruct pre3 as [|last [|unused ?]]; inversion Hlast; subst; simpl.
        iApply (HA with "[$HP HslotB HslotC HK]"). iIntros (pa ft3 Hft3) "HP HslotA".
        iApply ("HK" with "[] HP HslotA HslotB HslotC").
        iPureIntro. repeat apply ft_nop_seq; first [assumption|apply ft_nop_id].
    - iApply (HC with "[$HP HK]"). iIntros (pc ft1 Hft1) "HP HslotC".
      iIntros (pre2 post2 arg2 Hrest).
      destruct pre2 as [|next [|extra [|tail2 ?]]]; inversion Hrest; subst; simpl.
      + iApply (HA with "[$HP HslotC HK]"). iIntros (pa ft2 Hft2) "HP HslotA".
        iIntros (pre3 post3 arg3 Hlast).
        destruct pre3 as [|last [|unused ?]]; inversion Hlast; subst; simpl.
        iApply (HB with "[$HP HslotC HslotA HK]"). iIntros (pb ft3 Hft3) "HP HslotB".
        iApply ("HK" with "[] HP HslotA HslotB HslotC").
        iPureIntro. repeat apply ft_nop_seq; first [assumption|apply ft_nop_id].
      + iApply (HB with "[$HP HslotC HK]"). iIntros (pb ft2 Hft2) "HP HslotB".
        iIntros (pre3 post3 arg3 Hlast).
        destruct pre3 as [|last [|unused ?]]; inversion Hlast; subst; simpl.
        iApply (HA with "[$HP HslotC HslotB HK]"). iIntros (pa ft3 Hft3) "HP HslotA".
        iApply ("HK" with "[] HP HslotA HslotB HslotC").
        iPureIntro. repeat apply ft_nop_seq; first [assumption|apply ft_nop_id].
  Qed.

  Definition stock_construct_arg := stock_construct_arg_in stock_decision_tu.

  Lemma wp_stock_construct_three_args (first second third : wp.WPE.M ptr) (P : mpred)
      (A B C : ptr -> mpred) K :
    stock_construct_arg P A first -> stock_construct_arg P B second -> stock_construct_arg P C third ->
    P ** (Forall (pa pb pc : ptr) ft, [| ft_nop stock_decision_tu ft |] -* P -* A pa -* B pb -* C pc -* K [pa; pb; pc] ft)
    |-- WPE.nd_seqs' 3 [first; second; third] K.
  Proof. apply wp_stock_construct_three_args_in. Qed.

  Definition stock_control_construct_argsR (vec tx psource storage src : ptr) qo qc qt qp qarg :=
    (stock_control_allocatorR vec qo qc **
     tx |-> structR stock_control_tx_class qt$m **
     stock_control_tx_positionR tx storage qp **
     psource |-> primR stock_level_reference qarg$m (Vref src))%I.

  Local Lemma wp_stock_control_construct_args ρ (vec tx psource storage src : ptr) qo qc qt qp qarg K :
    _this ρ = vec -> _local ρ "__tx" = tx -> _local ρ "__args" = psource ->
    let P := stock_control_construct_argsR vec tx psource storage src qo qc qt qp qarg in
    let A pa := (pa |-> primR stock_level_allocator_ref 1$m (Vref (stock_control_allocator_ptr vec)))%I in
    let B pp := (pp |-> primR stock_level_pointer 1$m (Vptr storage))%I in
    let C ps := (ps |-> primR stock_level_reference 1$m (Vref src))%I in
    denoteModule stock_decision_tu **
    reference_to stock_level_to_address_type (_global stock_level_to_address_name) **
    reference_to stock_control_forward_type (_global stock_control_forward_name) ** P **
    (Forall (pa pp ps : ptr) ft, [| ft_nop stock_decision_tu ft |] -* P -* A pa -* B pp -* C ps -* K [pa; pp; ps] ft)
    |-- WPE.nd_seqs' 3
      [call.wp_arg stock_decision_tu ρ stock_level_allocator_ref stock_control_allocator;
       call.wp_arg stock_decision_tu ρ stock_level_pointer stock_control_storage_address;
       call.wp_arg stock_decision_tu ρ stock_level_move_ref stock_control_forward] K.
  Proof.
    intros Hthis Htx Harg P A B C. iIntros "(#Hmod & #Haddr & #Hforward & HP & HK)".
    set (Symbols := (denoteModule stock_decision_tu **
      reference_to stock_level_to_address_type (_global stock_level_to_address_name) **
      reference_to stock_control_forward_type (_global stock_control_forward_name))%I).
    iApply (wp_stock_construct_three_args _ _ _ (Symbols ** P)%I A B C with "[$Hmod $Haddr $Hforward $HP HK]").
    - intros K_a. iIntros "((#Hsymbols & HA & HT & HP & HS) & HK)". iIntros (pa).
      iApply wp_initialize_intro. cbn [qual_norm]. iApply wp_glval_lval; [reflexivity|].
      iApply (wp_stock_control_allocator with "[$HA HT HP HS HK]"); [exact Hthis|].
      iIntros "HA Harg".
      iApply ("HK" with "[] [$Hsymbols $HA $HT $HP $HS] Harg"). iPureIntro. apply ft_nop_id.
    - intros K_a. iIntros "((#(Hmod & Haddr & Hforward) & HA & HT & HP & HS) & HK)".
      iIntros (pp). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
      iApply (wp_stock_control_storage_address with "[$Hmod $Haddr $HT $HP HA HS HK]"); [exact Htx|].
      iIntros (ft Hft) "HT HP Harg". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
      iApply ("HK" with "[] [$Hmod $Haddr $Hforward $HA $HT $HP $HS] Harg"). iPureIntro. exact Hft.
    - intros K_a. iIntros "((#(Hmod & Haddr & Hforward) & HA & HT & HP & HS) & HK)".
      iIntros (ps). iApply wp_initialize_intro. cbn [qual_norm]. iApply wp_glval_xval; [reflexivity|].
      iApply (wp_stock_level_forward with "[$Hmod $Hforward $HS HA HT HP HK]"); [exact Harg|].
      iIntros (ft Hft) "HS Harg".
      iApply ("HK" with "[] [$Hmod $Haddr $Hforward $HA $HT $HP $HS] Harg"). iPureIntro. exact Hft.
    - iIntros (pa pp ps ft Hft) "[#_ HP] HA HB HC".
      iApply ("HK" with "[] HP HA HB HC"). iPureIntro. exact Hft.
  Qed.
End ConstructArguments.

Section ConstructEntry.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_control_construct_symbols : mpred :=
    (denoteModule stock_decision_tu **
     reference_to stock_level_traits_construct_type (_global stock_level_traits_construct_name) **
     reference_to stock_level_to_address_type (_global stock_level_to_address_name) **
     reference_to stock_control_forward_type (_global stock_control_forward_name))%I.

  Definition stock_level_constructedR (storage object : ptr) literal trail count min_trail :=
    (stock_level_moveR object 1 literal trail count min_trail **
     provides_storage storage object stock_level_type **
     object |-> new_token.R 1 (new_token.mk stock_level_type storage 0))%I.

  Theorem wp_stock_control_construct_entry ρ (vec tx psource storage src : ptr)
      qo qc qt qp qarg q literal trail count min_trail (K : Kpred) :
    _this ρ = vec -> _local ρ "__tx" = tx -> _local ρ "__args" = psource ->
    size_of σ stock_level_type = Some 16%N ->
    align_of stock_level_type = Some 4%N ->
    storage <> nullptr ->
    let P := stock_control_construct_argsR vec tx psource storage src qo qc qt qp qarg in
    let Source := stock_level_moveR src q literal trail count min_trail in
    let Dest object := stock_level_constructedR storage object literal trail count min_trail in
    stock_control_construct_symbols ** P ** Source **
    storage |-> blockR 16 1$m ** storage |-> alignedR 4 **
    (Forall object : ptr, P -* Source -* Dest object -* K Normal)
    |-- wp stock_decision_tu ρ stock_control_tx_construct_entry K.
  Proof.
    intros Hthis Htx Harg Hsize Halign Hnonzero P Source Dest.
    unfold stock_control_construct_symbols.
    iIntros "(#(Hmod & Htraits & Haddr & Hforward) & HP & HS & Hblock & Halign & HK)".
    rewrite stock_control_construct_call_in_tu. iApply wp_expr. iNext.
    unfold wp_discard, stock_control_construct_call. cbn [valcat_of type_of is_value_type].
    iApply wp_operand_call. unfold wp_call. iIntros "%Hmodel". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_fun2ptr_cpp. iApply wp_lval_global.
    cbn [read_decl erase_qualifiers]. iSplitR; [iExact "Htraits"|].
    iExists (_global stock_level_traits_construct_name). iSplitR; [done|].
    iApply (wp_stock_control_construct_args with "[$Hmod $Haddr $Hforward $HP HS Hblock Halign HK]");
      [exact Hthis|exact Htx|exact Harg|].
    iIntros (pa pp ps ft Hft) "HP HA Hptr Harg". iNext.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_level_traits_construct_in_tu with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_level_traits_construct_ast f_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok stock_decision_tu Hmodel stock_level_traits_construct_ast
      (_global stock_level_traits_construct_name) with "Hcode") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_level_traits_construct pa pp ps (stock_control_allocator_ptr vec)
      storage src 1 1 1 q literal trail count min_trail
      with "[$Hmod $Hforward $HA $Hptr $Harg $HS $Hblock $Halign HP HK]");
      [exact Hsize|exact Halign|exact Hnonzero|].
    iIntros (object rp) "HA Hptr Harg HS HD Hprovenance Htoken Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_decision_tu
        (zip_with (fun '(ty, _) p => (ty, p))
          [(stock_level_allocator_ref, stock_control_allocator);
           (stock_level_pointer, stock_control_storage_address);
           (stock_level_move_ref, stock_control_forward)] [pa; pp; ps])) =
      (FreeTemps.delete None stock_level_move_ref ps >*>
        (FreeTemps.delete None stock_level_pointer pp >*>
          (FreeTemps.delete None stock_level_allocator_ref pa >*> FreeTemps.id)))%free) by reflexivity.
    rewrite Hdestroy -!interp_intro_seq -!interp_intro_delete.
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (rewrite primR_anyR) in "Harg". iFrame "Harg".
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Hptr". iFrame "Hptr".
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (rewrite primR_anyR) in "HA". iFrame "HA".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists Vvoid. iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    iApply (ft_nop_seq stock_decision_tu _ _ Hft (ft_nop_id stock_decision_tu)).
    iApply ("HK" with "HP HS [$HD $Hprovenance $Htoken]").
  Qed.
End ConstructEntry.

Section InPlaceConstruction.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_control_construct_frameR (vec psource src : ptr) qc qarg q literal trail count min_trail :=
    (stock_control_construct_symbols **
     stock_control_capacity_address vec |-> structR stock_control_capacity_class qc$m **
     reference_to (Tnamed stock_level_allocator_class) (stock_control_allocator_ptr vec) **
     psource |-> primR stock_level_reference qarg$m (Vref src) **
     stock_level_moveR src q literal trail count min_trail)%I.

  (** The in-place helper from an aligned spare slot through publication of
      the next vector end. The SDK annotation remains a proof premise. *)
  Theorem wp_stock_control_append_with_storage (vec psource buffer src : ptr)
      qo qc qarg q index literal trail count min_trail (Extra : mpred) (Q : ptr -> epred) :
    size_of σ stock_level_type = Some 16%N ->
    align_of stock_level_type = Some 4%N ->
    let Slot := buffer .[ stock_level_type ! index ] in
    let Next := buffer .[ stock_level_type ! (index + 1) ] in
    let V := (vec |-> structR stock_control_vector_class qo$m)%I in
    let Frame := stock_control_construct_frameR vec psource src qc qarg q literal trail count min_trail in
    let Before := (Frame ** Extra ** Slot |-> blockR 16 1$m ** Slot |-> alignedR 4)%I in
    let Entry object := stock_level_constructedR Slot object literal trail count min_trail in
    Slot <> nullptr ->
    (forall tx, stock_control_tx_annotation_contract tx vec buffer qo index Before) ->
    valid_ptr Next ** V ** stock_control_endR vec Slot 1 ** Before **
    (Forall (object rp : ptr), V -* stock_control_endR vec Next 1 -* Frame -* Extra -* Entry object -*
      rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_decision_tu stock_control_tx_helper_ast [vec; psource] Q.
  Proof.
    intros Hsize Halign Slot Next V Frame Before Entry Hnonzero Hannotate.
    set (After := (Frame ** Extra ** (Exists object : ptr, Entry object))%I).
    iIntros "(#Hnext & HV & HE & HB & HQ)".
    iDestruct "HB" as "(HF & Hextra & Hblock & Halign)".
    iDestruct "HF" as "(#Hsymbols & HC & #Href & Harg & Hsrc)".
    iDestruct "Hsymbols" as "(#Hmod & #Htraits & #Haddr & #Hforward)".
    iApply (wp_stock_control_append_in_place_helper vec psource buffer qo index Before After Q
      with "[$Hmod $Hnext $HV $HE HC Harg Hsrc Hextra Hblock Halign HQ]");
      [rewrite Hsize; eexists; reflexivity|exact Hannotate| |].
    - intros ρ tx K Hthis Htx Harg.
      iIntros "(#Hmod & HV & HE & (HF & Hextra & Hblock & Halign) & (HT & Hvec & HP & HL) & HK)".
      iDestruct "HF" as "(#Hsymbols & HC & #Href & HA & HS)".
      iApply (wp_stock_control_construct_entry ρ vec tx psource Slot src
        qo qc 1 1 qarg q literal trail count min_trail K
        with "[$Hsymbols $HV $HC $Href $HT $HP $HA $HS $Hblock $Halign HE Hvec HL Hextra HK]");
        [exact Hthis|exact Harg|exact Htx|exact Hsize|exact Halign|exact Hnonzero|].
      iIntros (object) "((HV & HC & #_) & HT & HP & HA) HS HD".
      iApply ("HK" with "HV HE [HC HA HS Hextra HD] [$HT $Hvec $HP $HL]").
      unfold After, Frame, stock_control_construct_frameR. iFrame "#∗".
    - unfold Before, Frame, stock_control_construct_frameR, stock_control_construct_symbols.
      iFrame "#∗".
      iIntros (rp) "HV HE (HF & Hextra & (%object & HD)) Hret".
      iApply ("HQ" with "HV HE HF Hextra HD Hret").
  Qed.
End InPlaceConstruction.
