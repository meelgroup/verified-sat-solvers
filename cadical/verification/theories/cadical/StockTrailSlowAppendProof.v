From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockQueueCallerProof
  StockControlConstructProof StockTrailDecisionProof StockTrailConstructProof
  StockTrailGrowthProof StockTrailAllocatorProof.

Open Scope Z_scope.

Definition stock_trail_slow_end :=
  Emember false (Evar "__v" stock_trail_split_buffer_type) (field_name.Id "__end_") false stock_trail_int_pointer.
Definition stock_trail_slow_address := stock_trail_address_call (Ecast Cl2r stock_trail_slow_end).
Definition stock_trail_slow_construct :=
  Ecall (Ecast Cfun2ptr (Eglobal stock_trail_traits_construct_name stock_trail_traits_construct_type))
    [stock_trail_allocator; stock_trail_slow_address; stock_trail_forward].
Definition stock_trail_slow_increment :=
  Epostinc stock_trail_slow_end stock_trail_int_pointer.

Lemma stock_trail_slow_construct_and_increment_in_tu :
  (match stock_propagation_tu.(symbols) !! stock_trail_slow_name with
   | Some (Omethod m) =>
     match m_body m with Some (UserDefined (Sseq ss)) => Some (take 2 (drop 1 ss)) | _ => None end
   | _ => None
   end) = Some [Sexpr stock_trail_slow_construct; Sexpr stock_trail_slow_increment].
Proof. vm_compute. reflexivity. Qed.

Section SlowTrailConstruction.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_trail_slow_endR (split storage : ptr) q :=
    (stock_trail_split_field_ptr split "__end_" |-> primR stock_trail_int_pointer q$m (Vptr storage))%I.

  Local Lemma wp_stock_trail_slow_end_lval ρ (split : ptr) qs K :
    _local ρ "__v" = split ->
    let S := (split |-> structR stock_trail_split_buffer_class qs$m)%I in
    let slot := stock_trail_split_field_ptr split "__end_" in
    S ** reference_to stock_trail_int_pointer slot ** (S -* K slot FreeTemps.id)
    |-- wp_lval stock_propagation_tu ρ stock_trail_slow_end K.
  Proof.
    intros Hlocal S slot. iIntros "(HS & #Hslot & HK)".
    unfold stock_trail_slow_end. iApply wp_lval_member; [reflexivity|].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_var. rewrite Hlocal.
    cbn [read_decl erase_qualifiers].
    iDestruct (structR_reference_to with "HS") as "#Href".
    iSplitR; [iExact "Href"|]. iSplitR; [iExact "Hslot"|].
    iApply ("HK" with "HS").
  Qed.

  Local Lemma wp_stock_trail_slow_end_read ρ (split storage : ptr) qs qe K :
    _local ρ "__v" = split ->
    let S := (split |-> structR stock_trail_split_buffer_class qs$m)%I in
    let E := stock_trail_slow_endR split storage qe in
    S ** E ** (S -* E -* K (Vptr storage) FreeTemps.id)
    |-- wp_operand stock_propagation_tu ρ (Ecast Cl2r stock_trail_slow_end) K.
  Proof.
    intros Hlocal S E. iIntros "(HS & HE & HK)".
    iDestruct (observe (reference_to stock_trail_int_pointer _) with "HE") as "#Href".
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_trail_slow_end_lval with "[$HS $Href HE HK]"); [exact Hlocal|].
    iIntros "HS". iExists (Vptr storage). iSplit.
    - iExists (cQp.mk false qe). iFrame "HE".
    - iApply ("HK" with "HS HE").
  Qed.

  Theorem wp_stock_trail_slow_increment ρ (split dest : ptr) qs index (K : Kpred) :
    _local ρ "__v" = split -> is_Some (size_of σ Tint) ->
    let S := (split |-> structR stock_trail_split_buffer_class qs$m)%I in
    let End i := stock_trail_slow_endR split (dest .[ Tint ! i ]) 1 in
    S ** End index ** valid_ptr (dest .[ Tint ! (index + 1) ]) **
    (S -* End (index + 1) -* K Normal)
    |-- wp stock_propagation_tu ρ (Sexpr stock_trail_slow_increment) K.
  Proof.
    intros Hlocal Hsize S End. iIntros "(HS & HE & #Hnext & HK)".
    iDestruct (observe (reference_to stock_trail_int_pointer _) with "HE") as "#Href".
    iDestruct (observe (has_type (Vptr (dest .[ Tint ! index ])) stock_trail_int_pointer)
      with "HE") as "#Hold".
    unfold stock_trail_slow_increment. iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of is_bf_glvalue].
    iApply wp_operand_postinc. unfold post_op.
    iApply (wp_stock_trail_slow_end_lval with "[$HS $Href HE HK]"); [exact Hlocal|].
    iIntros "HS".
    iExists (Vptr (dest .[ Tint ! index ])),
      (Vptr (dest .[ Tint ! (index + 1) ])). iSplit.
    - iSplit; [|done]. unfold inc_dec_op. cbn [stock_trail_int_pointer is_arithmetic is_pointer].
      iRight. iApply (eval_ptr_int_add stock_propagation_tu int_rank.Iint Signed
        (dest .[ Tint ! index ]) (dest .[ Tint ! (index + 1) ]) 1 Tint);
        [exact Hsize| |].
      { rewrite o_sub_sub. reflexivity. }
      iFrame "Hold Hnext". rewrite (has_type_nonptr (Vint 1) Tint) //.
      iPureIntro. apply int_bound_has_type, int_bound_1.
    - iFrame "HE". iIntros "HE".
      iApply (ft_nop_id stock_propagation_tu). iApply ("HK" with "HS HE").
  Qed.

  Definition stock_trail_slow_construct_argsR (vec split psource storage src : ptr) qo qc qs qe :=
    (stock_trail_allocatorR vec qo qc **
     split |-> structR stock_trail_split_buffer_class qs$m **
     stock_trail_slow_endR split storage qe **
     stock_trail_argR psource src)%I.

  Local Lemma wp_stock_trail_slow_construct_args ρ (vec split psource storage src : ptr) qo qc qs qe K :
    _this ρ = vec -> _local ρ "__v" = split -> _local ρ "__args" = psource ->
    let P := stock_trail_slow_construct_argsR vec split psource storage src qo qc qs qe in
    let A pa := (pa |-> primR stock_trail_allocator_ref 1$m (Vref (stock_trail_allocator_ptr vec)))%I in
    let B pp := (pp |-> primR stock_trail_int_pointer 1$m (Vptr storage))%I in
    let C ps := (stock_trail_argR ps src)%I in
    denoteModule stock_propagation_tu **
    reference_to stock_trail_to_address_type (_global stock_trail_to_address_name) **
    reference_to stock_trail_forward_type (_global stock_trail_forward_name) ** P **
    (Forall (pa pp ps : ptr) ft, [| ft_nop stock_propagation_tu ft |] -* P -* A pa -* B pp -* C ps -* K [pa; pp; ps] ft)
    |-- WPE.nd_seqs' 3
      [call.wp_arg stock_propagation_tu ρ stock_trail_allocator_ref stock_trail_allocator;
       call.wp_arg stock_propagation_tu ρ stock_trail_int_pointer stock_trail_slow_address;
       call.wp_arg stock_propagation_tu ρ stock_trail_const_int_ref stock_trail_forward] K.
  Proof.
    intros Hthis Hsplit Harg P A B C. iIntros "(#Hmod & #Haddr & #Hforward & HP & HK)".
    set (Symbols := (denoteModule stock_propagation_tu **
      reference_to stock_trail_to_address_type (_global stock_trail_to_address_name) **
      reference_to stock_trail_forward_type (_global stock_trail_forward_name))%I).
    iApply (wp_stock_construct_three_args_in stock_propagation_tu _ _ _ (Symbols ** P)%I A B C with "[$Hmod $Haddr $Hforward $HP HK]").
    - intros K_a. iIntros "((#Hsymbols & HA & HT & HP & HS) & HK)". iIntros (pa).
      iApply wp_initialize_intro. cbn [qual_norm]. iApply wp_glval_lval; [reflexivity|].
      iApply (wp_stock_trail_allocator with "[$HA HT HP HS HK]"); [exact Hthis|].
      iIntros "HA Harg".
      iApply ("HK" with "[] [$Hsymbols $HA $HT $HP $HS] Harg"). iPureIntro. apply ft_nop_id.
    - intros K_a. iIntros "((#(Hmod & Haddr & Hforward) & HA & HT & HP & HS) & HK)".
      iIntros (pp). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
      unfold stock_trail_slow_address.
      iApply (wp_stock_trail_address_call ρ _ storage
        (split |-> structR stock_trail_split_buffer_class qs$m ** stock_trail_slow_endR split storage qe)%I
        with "[$Hmod $Haddr $HT $HP HA HS HK]").
      + intros Ke. iIntros "((HT & HP) & HK)".
        iApply (wp_stock_trail_slow_end_read with "[$HT $HP HK]"); [exact Hsplit|].
        iIntros "HT HP". iApply ("HK" with "[$HT $HP]").
      + iIntros (ft Hft) "[HT HP] Harg". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
        iApply ("HK" with "[] [$Hmod $Haddr $Hforward $HA $HT $HP $HS] Harg"). iPureIntro. exact Hft.
    - intros K_a. iIntros "((#(Hmod & Haddr & Hforward) & HA & HT & HP & HS) & HK)".
      iIntros (ps). iApply wp_initialize_intro. cbn [qual_norm]. iApply wp_glval_lval; [reflexivity|].
      iApply (wp_stock_trail_forward with "[$Hmod $Hforward $HS HA HT HP HK]"); [exact Harg|].
      iIntros (ft Hft) "HS Harg".
      iApply ("HK" with "[] [$Hmod $Haddr $Hforward $HA $HT $HP $HS] Harg"). iPureIntro. exact Hft.
    - iIntros (pa pp ps ft Hft) "[#_ HP] HA HB HC".
      iApply ("HK" with "[] HP HA HB HC"). iPureIntro. exact Hft.
  Qed.

  Theorem wp_stock_trail_slow_construct_entry ρ (vec split psource storage src : ptr)
      qo qc qs qe q literal (K : Kpred) :
    _this ρ = vec -> _local ρ "__v" = split -> _local ρ "__args" = psource ->
    size_of σ Tint = Some 4%N ->
    align_of Tint = Some 4%N ->
    storage <> nullptr ->
    let P := stock_trail_slow_construct_argsR vec split psource storage src qo qc qs qe in
    let Source := (src |-> primR Tint q$m (Vint literal))%I in
    let Dest object := stock_trail_constructedR storage object literal in
    stock_trail_construct_symbols ** P ** Source **
    storage |-> blockR 4 1$m ** storage |-> alignedR 4 **
    (Forall object : ptr, P -* Source -* Dest object -* K Normal)
    |-- wp stock_propagation_tu ρ (Sexpr stock_trail_slow_construct) K.
  Proof.
    intros Hthis Hsplit Harg Hsize Halign Hnonzero P Source Dest.
    unfold stock_trail_construct_symbols.
    iIntros "(#(Hmod & Htraits & Haddr & Hforward) & HP & HS & Hblock & Halign & HK)".
    iApply wp_expr. iNext.
    unfold wp_discard, stock_trail_slow_construct. cbn [valcat_of type_of is_value_type].
    iApply wp_operand_call. unfold wp_call. iIntros "%Hmodel". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_fun2ptr_cpp. iApply wp_lval_global.
    cbn [read_decl erase_qualifiers]. iSplitR.
    { rewrite -(reference_to_erase stock_trail_traits_construct_type). iExact "Htraits". }
    iExists (_global stock_trail_traits_construct_name). iSplitR; [done|].
    iApply (wp_stock_trail_slow_construct_args with "[$Hmod $Haddr $Hforward $HP HS Hblock Halign HK]");
      [exact Hthis|exact Hsplit|exact Harg|].
    iIntros (pa pp ps ft Hft) "HP HA Hptr Harg". iNext.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_trail_traits_construct_in_tu with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_trail_traits_construct_ast f_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok stock_propagation_tu Hmodel stock_trail_traits_construct_ast
      (_global stock_trail_traits_construct_name) with "Hcode") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_trail_traits_construct pa pp ps (stock_trail_allocator_ptr vec)
      storage src 1 1 q literal
      with "[$Hmod $Hforward $HA $Hptr $Harg $HS $Hblock $Halign HP HK]");
      [exact Hsize|exact Halign|exact Hnonzero|].
    iIntros (object rp) "HA Hptr Harg HS HD Hprovenance Htoken Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_propagation_tu
        (zip_with (fun '(ty, _) p => (ty, p))
          [(stock_trail_allocator_ref, stock_trail_allocator);
           (stock_trail_int_pointer, stock_trail_slow_address);
           (stock_trail_const_int_ref, stock_trail_forward)] [pa; pp; ps])) =
      (FreeTemps.delete None stock_trail_const_int_ref ps >*>
        (FreeTemps.delete None stock_trail_int_pointer pp >*>
          (FreeTemps.delete None stock_trail_allocator_ref pa >*> FreeTemps.id)))%free) by reflexivity.
    rewrite Hdestroy -!interp_intro_seq -!interp_intro_delete.
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (unfold stock_trail_argR; rewrite primR_anyR) in "Harg". iFrame "Harg".
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Hptr". iFrame "Hptr".
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (rewrite primR_anyR) in "HA". iFrame "HA".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists Vvoid. iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    iApply (ft_nop_seq stock_propagation_tu _ _ Hft (ft_nop_id stock_propagation_tu)).
    iApply ("HK" with "HP HS [$HD $Hprovenance $Htoken]").
  Qed.

  (** The split buffer receives the new integer at the old size before
      relocation. Its end advances by one, without changing the old vector. *)
  Theorem wp_stock_trail_slow_construct_and_increment ρ (vec split arg buffer src : ptr)
      qo qc qs index q literal rest (K : Kpred) :
    _this ρ = vec -> _local ρ "__v" = split -> _local ρ "__args" = arg ->
    size_of σ Tint = Some 4%N -> align_of Tint = Some 4%N ->
    let storage := buffer .[ Tint ! index ] in
    storage <> nullptr ->
    let State i := stock_trail_slow_construct_argsR vec split arg (buffer .[ Tint ! i ]) src qo qc qs 1 in
    let Source := (src |-> primR Tint q$m (Vint literal))%I in
    stock_trail_construct_symbols ** State index ** Source **
    storage |-> blockR 4 1$m ** storage |-> alignedR 4 **
    valid_ptr (buffer .[ Tint ! (index + 1) ]) **
    (Forall object : ptr, State (index + 1) -* Source -* stock_trail_constructedR storage object literal -*
      wp_block stock_propagation_tu ρ rest K)
    |-- wp_block stock_propagation_tu ρ
      (Sexpr stock_trail_slow_construct :: Sexpr stock_trail_slow_increment :: rest) K.
  Proof.
    intros Hthis Hsplit Harg Hsize Halign storage Hnonnull State Source.
    assert (Hsize_some : is_Some (size_of σ Tint)) by (rewrite Hsize; eexists; reflexivity).
    iIntros "(#Hsymbols & HState & HSrc & Hraw & Haligned & #Hnext & HK)".
    rewrite (wp_block_unfold stock_propagation_tu ρ
      (Sexpr stock_trail_slow_construct :: Sexpr stock_trail_slow_increment :: rest) K).
    iModIntro. iNext. iModIntro.
    iApply (wp_stock_trail_slow_construct_entry ρ vec split arg storage src qo qc qs 1 q literal
      with "[$Hsymbols $HState $HSrc $Hraw $Haligned HK]");
      [exact Hthis|exact Hsplit|exact Harg|exact Hsize|exact Halign|exact Hnonnull|].
    iIntros (object) "(HA & HS & HE & HArg) HSrc HNew".
    rewrite /Kseq /Kseq_inner /KP /=.
    rewrite (wp_block_unfold stock_propagation_tu ρ (Sexpr stock_trail_slow_increment :: rest) (|={⊤}=> K)%I).
    iModIntro. iNext. iModIntro.
    iApply (wp_stock_trail_slow_increment ρ split buffer qs index
      with "[$HS $HE $Hnext HA HArg HSrc HNew HK]");
      [exact Hsplit|exact Hsize_some|].
    iIntros "HS HE". cbn [Kseq Kseq_inner]. do 2 iApply wp_block_fupd_mono.
    iApply ("HK" with "[$HA $HS $HE $HArg] HSrc HNew").
  Qed.
End SlowTrailConstruction.
