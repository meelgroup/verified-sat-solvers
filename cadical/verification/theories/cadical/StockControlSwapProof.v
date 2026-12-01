From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockQueueCallerProof StockQueueSearchProof
  StockScoreHeapProof StockScoreExchangeProof StockScoreShrinkProof StockControlVectorProof StockControlLimitsProof StockControlAnnotationProof
  StockControlSlowAppendProof StockControlConstructProof StockControlTransactionProof
  StockLevelMoveProof StockLevelAllocatorProof StockSplitBufferFieldsProof StockLevelRelocationProof.

Open Scope Z_scope.

Definition stock_control_split_ref := Tref stock_split_buffer_type.
Definition stock_control_swap_name : obj_name :=
  Nscoped stock_control_vector_class
    (Nfunction function_qualifiers.N "__swap_out_circular_buffer" [stock_control_split_ref]).
Definition stock_control_swap_split_field field :=
  Emember false (Evar "__v" stock_control_split_ref) (field_name.Id field) false stock_level_pointer.
Definition stock_control_swap_extent := stock_vector_extent false stock_control_vector_class stock_level_type.
Definition stock_control_swap_new_begin :=
  Ebinop Bsub (Ecast Cl2r (stock_control_swap_split_field "__begin_")) stock_control_swap_extent stock_level_pointer.
Definition stock_control_swap_new_begin_decl :=
  Sdecl [Dvar "__new_begin" stock_level_pointer (Some stock_control_swap_new_begin)].

Lemma stock_control_swap_new_begin_in_tu :
  (match stock_decision_tu.(symbols) !! stock_control_swap_name with
   | Some (Omethod m) =>
     match m_body m with Some (UserDefined (Sseq ss)) => nth_error ss 1 | _ => None end
   | _ => None
   end) = Some stock_control_swap_new_begin_decl.
Proof. vm_compute. reflexivity. Qed.

Section RelocationDestination.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_control_swap_split_argR (arg split : ptr) q :=
    (arg |-> primR stock_control_split_ref q$m (Vref split))%I.
  Definition stock_control_swap_split_fieldR (split value : ptr) field q :=
    (stock_split_field_ptr split field |-> primR stock_level_pointer q$m (Vptr value))%I.

  Local Lemma wp_stock_control_swap_split_var ρ (arg split : ptr) q K :
    _local ρ "__v" = arg ->
    let A := stock_control_swap_split_argR arg split q in
    A ** (A -* K split FreeTemps.id)
    |-- wp_lval stock_decision_tu ρ (Evar "__v" stock_control_split_ref) K.
  Proof.
    intros Hlocal A. iIntros "[HA HK]".
    iApply wp_lval_var. rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iExists split. iSplit.
    - iExists (cQp.mk false q). iFrame "HA".
    - iApply ("HK" with "HA").
  Qed.

  Local Lemma wp_stock_control_swap_split_read ρ (arg split value : ptr) field qa qs qf K :
    _local ρ "__v" = arg ->
    let A := stock_control_swap_split_argR arg split qa in
    let S := (split |-> structR stock_split_buffer_class qs$m)%I in
    let F := stock_control_swap_split_fieldR split value field qf in
    A ** S ** F ** (A -* S -* F -* K (Vptr value) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ (Ecast Cl2r (stock_control_swap_split_field field)) K.
  Proof.
    intros Hlocal A S F. iIntros "(HA & HS & HF & HK)".
    unfold stock_control_swap_split_field. iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_member; [reflexivity|].
    iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_control_swap_split_var with "[$HA HS HF HK]"); [exact Hlocal|].
    iIntros "HA". cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to stock_level_pointer _) with "HF") as "#Hfield".
    iSplitR; [iExact "Hfield"|].
    iExists (Vptr value). iSplit.
    - iExists (cQp.mk false qf). iFrame "HF".
    - iApply ("HK" with "HA HS HF").
  Qed.

  Definition stock_control_swap_destinationR (arg split dest : ptr) qa qs qf count :=
    (stock_control_swap_split_argR arg split qa **
     split |-> structR stock_split_buffer_class qs$m **
     stock_control_swap_split_fieldR split (dest .[ stock_level_type ! count ]) "__begin_" qf)%I.

  Local Lemma stock_control_swap_eval_dest (dest : ptr) count :
    is_Some (size_of σ stock_level_type) -> has_type_prop (Vint count) Tlong ->
    has_type (Vptr (dest .[ stock_level_type ! count ])) stock_level_pointer ** valid_ptr dest
    |-- eval_binop stock_decision_tu Bsub stock_level_pointer Tlong stock_level_pointer
      (Vptr (dest .[ stock_level_type ! count ])) (Vint count) (Vptr dest).
  Proof.
    intros Hsize Hlong. iIntros "[#Hbegin #Hdest]". iRight.
    iApply (eval_ptr_int_sub stock_decision_tu int_rank.Ilong Signed
      (dest .[ stock_level_type ! count ]) dest count stock_level_type); [exact Hsize| |].
    { change (dest = (dest .[ stock_level_type ! count ]) .[ stock_level_type ! (-count) ]).
      rewrite o_sub_sub. replace (count + -count) with 0 by lia.
      symmetry. apply offset_ptr_sub_0, Hsize. }
    iFrame "Hbegin Hdest". rewrite (has_type_nonptr (Vint count) Tlong) //.
  Qed.

  Theorem wp_stock_control_swap_new_begin ρ (vec arg split source dest : ptr) qo qb qe qa qs qf count K :
    _this ρ = vec -> _local ρ "__v" = arg ->
    is_Some (size_of σ stock_level_type) -> 0 <= count <= stock_level_max_size ->
    let V := stock_libcpp_vector_extentR stock_control_vector_class stock_level_type vec source qo qb qe count in
    let S := stock_control_swap_destinationR arg split dest qa qs qf count in
    V ** S ** valid_ptr dest **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* V -* S -* K (Vptr dest) ft)
    |-- wp_operand stock_decision_tu ρ stock_control_swap_new_begin K.
  Proof.
    intros Hthis Hlocal Hsize Hcount V S.
    assert (Hlong : has_type_prop (Vint count) Tlong).
    { rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=.
      unfold stock_level_max_size in Hcount. lia. }
    iIntros "(HV & (HA & HS & HF) & #Hdest & HK)".
    iDestruct (observe (has_type (Vptr (dest .[ stock_level_type ! count ])) stock_level_pointer)
      with "HF") as "#Hbegin".
    unfold stock_control_swap_new_begin. iApply wp_operand_binop; [reflexivity|].
    iApply eval2_intro. iSplit.
    - iApply (wp_stock_control_swap_split_read with "[$HA $HS $HF HV HK]"); [exact Hlocal|].
      iIntros "HA HS HF". unfold stock_control_swap_extent.
      iApply (wp_stock_vector_extent false stock_control_vector_class stock_level_type
        with "[$HV HA HS HF HK]"); [reflexivity|exact Hthis|exact Hsize|exact Hlong|].
      iIntros "HV". iExists (Vptr dest). iSplitR.
      + iSplitR; [iApply (stock_control_swap_eval_dest with "[$Hbegin $Hdest]"); assumption|done].
      + iApply ("HK" with "[%] HV [$HA $HS $HF]").
        repeat apply ft_nop_seq; apply ft_nop_id.
    - unfold stock_control_swap_extent.
      iApply (wp_stock_vector_extent false stock_control_vector_class stock_level_type
        with "[$HV HA HS HF HK]"); [reflexivity|exact Hthis|exact Hsize|exact Hlong|].
      iIntros "HV".
      iApply (wp_stock_control_swap_split_read with "[$HA $HS $HF HV HK]"); [exact Hlocal|].
      iIntros "HA HS HF". iExists (Vptr dest). iSplitR.
      + iSplitR; [iApply (stock_control_swap_eval_dest with "[$Hbegin $Hdest]"); assumption|done].
      + iApply ("HK" with "[%] HV [$HA $HS $HF]").
        repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Theorem wp_stock_control_swap_new_begin_decl ρ (vec arg split source dest : ptr)
      qo qb qe qa qs qf count rest (K : Kpred) :
    _this ρ = vec -> _local ρ "__v" = arg ->
    is_Some (size_of σ stock_level_type) -> 0 <= count <= stock_level_max_size ->
    let V := stock_libcpp_vector_extentR stock_control_vector_class stock_level_type vec source qo qb qe count in
    let S := stock_control_swap_destinationR arg split dest qa qs qf count in
    V ** S ** valid_ptr dest **
    (Forall cursor : ptr, V -* S -* cursor |-> primR stock_level_pointer 1$m (Vptr dest) -*
      wp_block stock_decision_tu (Rbind "__new_begin" cursor ρ) rest
        (Kfree stock_decision_tu (FreeTemps.id >*>
          FreeTemps.delete (Some "__new_begin"%pstring) stock_level_pointer cursor)%free K))
    |-- wp_block stock_decision_tu ρ (stock_control_swap_new_begin_decl :: rest) K.
  Proof.
    intros Hthis Hlocal Hsize Hcount V S. iIntros "(HV & HS & #Hdest & HK)".
    unfold stock_control_swap_new_begin_decl. rewrite wp_block_unfold wp_decls_eq /=.
    iModIntro. iNext. iIntros (cursor).
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    iApply (wp_stock_control_swap_new_begin with "[$HV $HS $Hdest HK]");
      [exact Hthis|exact Hlocal|exact Hsize|exact Hcount|].
    iIntros (ft Hft) "HV HS HC". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HC".
    iApply Hft. do 2 iModIntro. iNext. iModIntro.
    iApply ("HK" with "HV HS HC").
  Qed.
End RelocationDestination.

Definition stock_control_swap_relocate_first :=
  stock_level_address_call (indexed_buffer_read_on false stock_control_vector_class stock_level_type "__begin_").
Definition stock_control_swap_relocate_last :=
  stock_level_address_call (indexed_buffer_read_on false stock_control_vector_class stock_level_type "__end_").
Definition stock_control_swap_relocate_result :=
  stock_level_address_call (stock_level_relocate_pointer "__new_begin").
Definition stock_control_swap_relocate :=
  Ecall (Ecast Cfun2ptr (Eglobal stock_level_relocate_name stock_level_relocate_type))
    [stock_control_allocator; stock_control_swap_relocate_first; stock_control_swap_relocate_last;
     stock_control_swap_relocate_result].

Lemma stock_control_swap_relocation_in_tu :
  (match stock_decision_tu.(symbols) !! stock_control_swap_name with
   | Some (Omethod m) =>
     match m_body m with Some (UserDefined (Sseq ss)) => nth_error ss 2 | _ => None end
   | _ => None
   end) = Some (Sexpr stock_control_swap_relocate).
Proof. vm_compute. reflexivity. Qed.

Section FourArguments.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** Choose the first argument, then reuse the three-argument rule for
      all remaining C++17 evaluation orders. *)
  Lemma wp_stock_relocate_four_args_in tu (a b c d : wp.WPE.M ptr) (P : mpred)
      (A B C D : ptr -> mpred) K :
    stock_construct_arg_in tu P A a -> stock_construct_arg_in tu P B b ->
    stock_construct_arg_in tu P C c -> stock_construct_arg_in tu P D d ->
    P ** (Forall (pa pb pc pd : ptr) ft, [| ft_nop tu ft |] -*
      P -* A pa -* B pb -* C pc -* D pd -* K [pa; pb; pc; pd] ft)
    |-- WPE.nd_seqs' 4 [a; b; c; d] K.
  Proof.
    intros HA HB HC HD. iIntros "[HP HK]". simpl.
    iIntros (pre post arg Hargs).
    destruct pre as [|x [|y [|z [|w [|v ?]]]]]; inversion Hargs; subst; simpl.
    - iApply (HA with "[$HP HK]"). iIntros (pa fa Hfa) "HP Harg".
      iApply (wp_stock_construct_three_args_in tu _ _ _ P B C D with "[$HP Harg HK]");
        [exact HB|exact HC|exact HD|].
      iIntros (pb pc pd ft Hft) "HP HB HC HD".
      iApply ("HK" with "[%] HP Harg HB HC HD"). apply ft_nop_seq; assumption.
    - iApply (HB with "[$HP HK]"). iIntros (pb fb Hfb) "HP Harg".
      iApply (wp_stock_construct_three_args_in tu _ _ _ P A C D with "[$HP Harg HK]");
        [exact HA|exact HC|exact HD|].
      iIntros (pa pc pd ft Hft) "HP HA HC HD".
      iApply ("HK" with "[%] HP HA Harg HC HD"). apply ft_nop_seq; assumption.
    - iApply (HC with "[$HP HK]"). iIntros (pc fc Hfc) "HP Harg".
      iApply (wp_stock_construct_three_args_in tu _ _ _ P A B D with "[$HP Harg HK]");
        [exact HA|exact HB|exact HD|].
      iIntros (pa pb pd ft Hft) "HP HA HB HD".
      iApply ("HK" with "[%] HP HA HB Harg HD"). apply ft_nop_seq; assumption.
    - iApply (HD with "[$HP HK]"). iIntros (pd fd Hfd) "HP Harg".
      iApply (wp_stock_construct_three_args_in tu _ _ _ P A B C with "[$HP Harg HK]");
        [exact HA|exact HB|exact HC|].
      iIntros (pa pb pc ft Hft) "HP HA HB HC".
      iApply ("HK" with "[%] HP HA HB HC Harg"). apply ft_nop_seq; assumption.
  Qed.
End FourArguments.

Section RelocationCall.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_control_swap_address_symbols :=
    (denoteModule stock_decision_tu **
     reference_to stock_level_to_address_type (_global stock_level_to_address_name))%I.

  Definition stock_control_swap_relocateR (vec cursor source dest : ptr) qo qc qb qe count :=
    (stock_control_allocatorR vec qo qc **
     stock_control_beginR vec source qb **
     stock_control_endR vec (source .[ stock_level_type ! count ]) qe **
     cursor |-> primR stock_level_pointer 1$m (Vptr dest))%I.

  Local Lemma wp_stock_control_swap_address_arg ρ e (value : ptr) (P : mpred) :
    type_of e = stock_level_pointer ->
    (forall Ke, P ** (P -* Ke (Vptr value) FreeTemps.id) |-- wp_operand stock_decision_tu ρ e Ke) ->
    stock_construct_arg (stock_control_swap_address_symbols ** P)%I
      (fun slot => (slot |-> primR stock_level_pointer 1$m (Vptr value))%I)
      (call.wp_arg stock_decision_tu ρ stock_level_pointer (stock_level_address_call e)).
  Proof.
    intros Htype Hexpr K. iIntros "((#HS & HP) & HK)".
    iDestruct "HS" as "[#Hmod #Haddr]". iIntros (slot).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_level_address_call ρ e value P with "[$Hmod $Haddr $HP HK]");
      [exact Htype|exact Hexpr|].
    iIntros (ft Hft) "HP Harg". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
    iApply ("HK" with "[%] [$Hmod $Haddr $HP] Harg"). exact Hft.
  Qed.

  Local Lemma wp_stock_control_swap_relocate_args ρ (vec cursor source dest : ptr) qo qc qb qe count K :
    _this ρ = vec -> _local ρ "__new_begin" = cursor ->
    let P := stock_control_swap_relocateR vec cursor source dest qo qc qb qe count in
    let A pa := (pa |-> primR stock_level_allocator_ref 1$m (Vref (stock_control_allocator_ptr vec)))%I in
    let R : ptr -> ptr -> mpred := fun p val => (p |-> primR stock_level_pointer 1$m (Vptr val))%I in
    let last := source .[ stock_level_type ! count ] in
    stock_control_swap_address_symbols ** P **
    (Forall (pa pb pc pd : ptr) ft, [| ft_nop stock_decision_tu ft |] -*
      P -* A pa -* R pb source -* R pc last -* R pd dest -* K [pa; pb; pc; pd] ft)
    |-- WPE.nd_seqs' 4
      [call.wp_arg stock_decision_tu ρ stock_level_allocator_ref stock_control_allocator;
       call.wp_arg stock_decision_tu ρ stock_level_pointer stock_control_swap_relocate_first;
       call.wp_arg stock_decision_tu ρ stock_level_pointer stock_control_swap_relocate_last;
       call.wp_arg stock_decision_tu ρ stock_level_pointer stock_control_swap_relocate_result] K.
  Proof.
    intros Hthis Hlocal P A R last. iIntros "(#HSymbols & HP & HK)".
    iApply (wp_stock_relocate_four_args_in stock_decision_tu _ _ _ _ (stock_control_swap_address_symbols ** P)%I A
      (fun p => R p source) (fun p => R p last) (fun p => R p dest) with "[$HSymbols $HP HK]").
    - intros Ka. iIntros "((#HSymbols & HA & HB & HE & Hlocal) & HK)". iIntros (pa).
      iApply wp_initialize_intro. cbn [qual_norm]. iApply wp_glval_lval; [reflexivity|].
      iApply (wp_stock_control_allocator with "[$HA HB HE Hlocal HK]"); [exact Hthis|].
      iIntros "HA Harg".
      iApply ("HK" with "[%] [$HSymbols $HA $HB $HE $Hlocal] Harg"). apply ft_nop_id.
    - apply wp_stock_control_swap_address_arg; [reflexivity|].
      intros Ke. iIntros "(((HV & HC & #Ha) & HB & HE & Hlocal) & HK)".
      iApply (wp_stock_vector_endpoint stock_control_vector_class stock_level_type _ vec source qo qb false "__begin_"
        with "[$HV $HB HC HE Hlocal HK]"); [reflexivity|exact Hthis|].
      iIntros "HV HB". iApply ("HK" with "[$HV $HC $Ha $HB $HE $Hlocal]").
    - apply wp_stock_control_swap_address_arg; [reflexivity|].
      intros Ke. iIntros "(((HV & HC & #Ha) & HB & HE & Hlocal) & HK)".
      iApply (wp_stock_vector_endpoint stock_control_vector_class stock_level_type _ vec last qo qe false "__end_"
        with "[$HV $HE HC HB Hlocal HK]"); [reflexivity|exact Hthis|].
      iIntros "HV HE". iApply ("HK" with "[$HV $HC $Ha $HB $HE $Hlocal]").
    - apply wp_stock_control_swap_address_arg; [reflexivity|].
      intros Ke. iIntros "((HA & HB & HE & Hlocal) & HK)".
      iApply (wp_stock_level_relocate_pointer with "[$Hlocal HA HB HE HK]"); [exact Hlocal|].
      iIntros "Hlocal". iApply ("HK" with "[$HA $HB $HE $Hlocal]").
    - iIntros (pa pb pc pd ft Hft) "[_ HP] HA HB HC HD".
      iApply ("HK" with "[%] HP HA HB HC HD"). exact Hft.
  Qed.

  Definition stock_control_swap_relocate_symbols :=
    (stock_control_swap_address_symbols ** stock_level_consteval_symbols ** stock_level_memcpy_symbols **
     reference_to stock_level_relocate_type (_global stock_level_relocate_name))%I.

  Theorem wp_stock_control_swap_relocate ρ (vec cursor source dest : ptr) qo qc qb qe count qr qm qd
      (Before After : mpred) K :
    _this ρ = vec -> _local ρ "__new_begin" = cursor ->
    size_of σ stock_level_type = Some 16%N -> 0 <= count <= stock_level_max_size ->
    stock_level_consteval_false ->
    stock_level_memcpy_success dest source (16 * count) Before After ->
    let P := stock_control_swap_relocateR vec cursor source dest qo qc qb qe count in
    let Traits := stock_level_relocate_traitsR qr qm qd in
    stock_control_swap_relocate_symbols ** P ** Traits ** Before **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* P -* Traits -* After -* K Vvoid ft)
    |-- wp_operand stock_decision_tu ρ stock_control_swap_relocate K.
  Proof.
    intros Hthis Hlocal Hsize Hcount Hruntime Hcopy P Traits.
    iIntros "((#(Hmod & Haddr) & #Hconst & #Hmemcpy & #Hfn) & HP & HT & HB & HK)".
    unfold stock_control_swap_relocate. iApply wp_operand_call. unfold wp_call.
    iIntros "%Hmodel". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_fun2ptr_cpp. iApply wp_lval_global.
    cbn [read_decl erase_qualifiers]. iSplitR; [iExact "Hfn"|].
    iExists (_global stock_level_relocate_name). iSplitR; [done|].
    iApply (wp_stock_control_swap_relocate_args with "[$Hmod $Haddr $HP HT HB HK]");
      [exact Hthis|exact Hlocal|].
    iIntros (pa pb pc pd ft Hft) "HP HA HF HL HD". iNext.
    iApply (wp_stock_level_relocate_runtime pa (stock_control_allocator_ptr vec) pb pc pd source dest
      count qr qm qd Before After with "[HA HF HL HD HT HB HP HK]");
      [exact Hsize|exact Hcount|exact Hruntime|exact Hcopy|].
    iSplitR "HA HF HL HD HT HB HP HK"; [iExact "Hmod"|].
    iSplitR "HA HF HL HD HT HB HP HK"; [iExact "Hconst"|].
    iSplitR "HA HF HL HD HT HB HP HK"; [iExact "Hmemcpy"|].
    iFrame "HA HF HL HD HT HB". iIntros (rp) "HA ((HF & HL) & HD) HT HAfter HR".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_decision_tu
        (zip_with (fun '(ty, _) p => (ty, p))
          [(stock_level_allocator_ref, stock_control_allocator);
           (stock_level_pointer, stock_control_swap_relocate_first);
           (stock_level_pointer, stock_control_swap_relocate_last);
           (stock_level_pointer, stock_control_swap_relocate_result)] [pa; pb; pc; pd])) =
      (FreeTemps.delete None stock_level_pointer pd >*>
        (FreeTemps.delete None stock_level_pointer pc >*>
          (FreeTemps.delete None stock_level_pointer pb >*>
            (FreeTemps.delete None stock_level_allocator_ref pa >*> FreeTemps.id))))%free) by reflexivity.
    rewrite Hdestroy -!interp_intro_seq -!interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "HD". iFrame "HD".
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "HL". iFrame "HL".
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "HF". iFrame "HF".
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (rewrite primR_anyR) in "HA". iFrame "HA".
    iApply interp_intro_id. rewrite operand_receive.unlock. iExists Vvoid.
    iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "HR". iFrame "HR".
    iApply ("HK" with "[%] HP HT HAfter"). repeat apply ft_nop_seq; try exact Hft; apply ft_nop_id.
  Qed.
End RelocationCall.

Section RelocationPrefix.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** Starting after the annotation, compute the new begin and use it
      as the destination of the native relocation call. *)
  Theorem wp_stock_control_swap_relocate_prefix ρ (vec arg split source dest : ptr)
      qo qc qb qe qa qs qf count qr qm qd (Before After : mpred) rest (K : Kpred) :
    _this ρ = vec -> _local ρ "__v" = arg ->
    size_of σ stock_level_type = Some 16%N -> 0 <= count <= stock_level_max_size ->
    stock_level_consteval_false ->
    stock_level_memcpy_success dest source (16 * count) Before After ->
    let V := stock_libcpp_vector_extentR stock_control_vector_class stock_level_type vec source qo qb qe count in
    let S := stock_control_swap_destinationR arg split dest qa qs qf count in
    let C := (stock_control_capacity_address vec |-> structR stock_control_capacity_class qc$m **
      reference_to (Tnamed stock_level_allocator_class) (stock_control_allocator_ptr vec))%I in
    let Traits := stock_level_relocate_traitsR qr qm qd in
    V ** S ** C ** Traits ** valid_ptr dest ** stock_control_swap_relocate_symbols ** Before **
    (Forall cursor : ptr, stock_control_swap_relocateR vec cursor source dest qo qc qb qe count -*
      S -* Traits -* After -*
      wp_block stock_decision_tu (Rbind "__new_begin" cursor ρ) rest
        (Kfree stock_decision_tu (FreeTemps.id >*>
          FreeTemps.delete (Some "__new_begin"%pstring) stock_level_pointer cursor)%free K))
    |-- wp_block stock_decision_tu ρ
      (stock_control_swap_new_begin_decl :: Sexpr stock_control_swap_relocate :: rest) K.
  Proof.
    intros Hthis Hlocal Hsize Hcount Hruntime Hcopy V S C Traits.
    assert (Hsize_some : is_Some (size_of σ stock_level_type)) by (rewrite Hsize; eexists; reflexivity).
    iIntros "(HV & HS & HC & HT & #Hdest & #HSymbols & HB & HK)".
    iApply (wp_stock_control_swap_new_begin_decl with "[$HV $HS $Hdest HC HT HB HK]");
      [exact Hthis|exact Hlocal|exact Hsize_some|exact Hcount|].
    iIntros (cursor) "[HV HE] HS Hcursor". iDestruct "HC" as "[HC #Ha]".
    iEval (unfold indexed_bufferR; rewrite _at_sep _at_offsetR) in "HV".
    iDestruct "HV" as "[HV HBegin]".
    set (P := stock_control_swap_relocateR vec cursor source dest qo qc qb qe count).
    set (Done := (Forall c : ptr, stock_control_swap_relocateR vec c source dest qo qc qb qe count -*
      S -* Traits -* After -*
      wp_block stock_decision_tu (Rbind "__new_begin" c ρ) rest
        (Kfree stock_decision_tu (FreeTemps.id >*>
          FreeTemps.delete (Some "__new_begin"%pstring) stock_level_pointer c)%free K))%I).
    iAssert P with "[$HV $HC $Ha $HBegin $HE $Hcursor]" as "HP".
    iApply (wp_block_expr_prval_val _ _ _ _ _ Vvoid
      (stock_control_swap_relocate_symbols ** P ** Traits ** Before ** S ** Done)%I
      (P ** Traits ** After ** S ** Done)%I with "[$HSymbols $HP $HT $HB $HS $HK]");
      [reflexivity|reflexivity| |].
    - intros Ke. iIntros "((#HSymbols & HP & HT & HB & HS & HD) & HK)".
      iApply (wp_stock_control_swap_relocate _ vec cursor source dest qo qc qb qe count qr qm qd Before After
        with "[$HSymbols $HP $HT $HB HS HD HK]");
        [exact Hthis|reflexivity|exact Hsize|exact Hcount|exact Hruntime|exact Hcopy|].
      iIntros (ft Hft) "HP HT HA". iApply ("HK" with "[%] [$HP $HT $HA $HS $HD]"). exact Hft.
    - iIntros "(HP & HT & HA & HS & HD)". iApply ("HD" with "HP HS HT HA").
  Qed.
End RelocationPrefix.

Definition stock_control_swap_vector_field (field : option ident) :=
  match field with
  | Some name => Emember true stock_control_this (field_name.Id name) false stock_level_pointer
  | None => Emember false stock_control_capacity_record (field_name.Id "__cap_") false stock_level_pointer
  end.
Definition stock_control_swap_buffer_field (field : option ident) :=
  match field with
  | Some name => stock_control_swap_split_field name
  | None => Emember false
      (Emember false (Evar "__v" stock_control_split_ref) (Nfirst_child "__cap_") false
        (Tnamed stock_split_buffer_cap_class)) (field_name.Id "__cap_") false stock_level_pointer
  end.
Definition stock_control_swap_field_stmt field :=
  Sexpr (stock_scalar_swap_call SwapLevelPointer
    (stock_control_swap_vector_field field) (stock_control_swap_buffer_field field)).

Lemma stock_control_swap_fields_in_tu :
  (match stock_decision_tu.(symbols) !! stock_control_swap_name with
   | Some (Omethod m) =>
     match m_body m with Some (UserDefined (Sseq ss)) => Some (take 3 (drop 5 ss)) | _ => None end
   | _ => None
   end) = Some (map stock_control_swap_field_stmt [Some "__begin_"%pstring; Some "__end_"%pstring; None]).
Proof. vm_compute. reflexivity. Qed.

Section SwapFields.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_control_swap_vector_slot (vec : ptr) (field : option ident) :=
    match field with
    | Some name => vec ,, _field (Field stock_control_vector_class (field_name.Id name))
    | None => stock_control_capacity_address vec ,, _field
        (Field stock_control_capacity_class (field_name.Id "__cap_"))
    end.
  Definition stock_control_swap_buffer_slot (split : ptr) (field : option ident) :=
    match field with
    | Some name => stock_split_field_ptr split name
    | None => stock_split_cap_ptr split
    end.
  Definition stock_control_swap_slotR (slot value : ptr) :=
    (slot |-> primR stock_level_pointer 1$m (Vptr value))%I.
  Definition stock_control_swap_headerR (vec arg split : ptr) qo qc qa qs qr :=
    (vec |-> structR stock_control_vector_class qo$m **
     stock_control_capacity_address vec |-> structR stock_control_capacity_class qc$m **
     stock_control_swap_split_argR arg split qa **
     split |-> structR stock_split_buffer_class qs$m **
     stock_split_cap_record_ptr split |-> structR stock_split_buffer_cap_class qr$m)%I.

  Local Lemma wp_stock_control_swap_vector_field ρ (vec : ptr) qo qc field K :
    _this ρ = vec ->
    let V := (vec |-> structR stock_control_vector_class qo$m)%I in
    let C := (stock_control_capacity_address vec |-> structR stock_control_capacity_class qc$m)%I in
    let p := stock_control_swap_vector_slot vec field in
    V ** C ** reference_to stock_level_pointer p ** (V -* C -* K p FreeTemps.id)
    |-- wp_lval stock_decision_tu ρ (stock_control_swap_vector_field field) K.
  Proof.
    intros Hthis V C p. iIntros "(HV & HC & #Href & HK)". destruct field as [name|].
    - unfold stock_control_swap_vector_field, stock_control_this. iApply wp_lval_member; [reflexivity|].
      iApply (wp_this_read_arrow stock_decision_tu ρ stock_control_vector_class vec qo false
        with "[$HV HC HK]"); [exact Hthis|].
      iIntros "HV". cbn [read_decl erase_qualifiers].
      iSplitR; [iExact "Href"|]. iApply ("HK" with "HV HC").
    - unfold stock_control_swap_vector_field, stock_control_capacity_record, stock_control_this.
      iApply wp_lval_member; [reflexivity|]. iApply wp_glval_lval; [reflexivity|].
      iApply wp_lval_member; [reflexivity|].
      iApply (wp_this_read_arrow stock_decision_tu ρ stock_control_vector_class vec qo false
        with "[$HV HC HK]"); [exact Hthis|].
      iIntros "HV". cbn [read_decl erase_qualifiers].
      iDestruct (structR_reference_to with "HC") as "#Hcap".
      iSplitR; [iExact "Hcap"|]. iSplitR; [iExact "Href"|].
      iApply ("HK" with "HV HC").
  Qed.

  Local Lemma wp_stock_control_swap_buffer_field ρ (arg split : ptr) qa qr field K :
    _local ρ "__v" = arg ->
    let A := stock_control_swap_split_argR arg split qa in
    let C := (stock_split_cap_record_ptr split |-> structR stock_split_buffer_cap_class qr$m)%I in
    let p := stock_control_swap_buffer_slot split field in
    A ** C ** reference_to stock_level_pointer p ** (A -* C -* K p FreeTemps.id)
    |-- wp_lval stock_decision_tu ρ (stock_control_swap_buffer_field field) K.
  Proof.
    intros Hlocal A C p. iIntros "(HA & HC & #Href & HK)". destruct field as [name|].
    - unfold stock_control_swap_buffer_field, stock_control_swap_split_field.
      iApply wp_lval_member; [reflexivity|]. iApply wp_glval_lval; [reflexivity|].
      iApply (wp_stock_control_swap_split_var with "[$HA HC HK]"); [exact Hlocal|].
      iIntros "HA". cbn [read_decl erase_qualifiers].
      iSplitR; [iExact "Href"|]. iApply ("HK" with "HA HC").
    - unfold stock_control_swap_buffer_field.
      iApply wp_lval_member; [reflexivity|]. iApply wp_glval_lval; [reflexivity|].
      iApply wp_lval_member; [reflexivity|]. iApply wp_glval_lval; [reflexivity|].
      iApply (wp_stock_control_swap_split_var with "[$HA HC HK]"); [exact Hlocal|].
      iIntros "HA". cbn [read_decl erase_qualifiers].
      iDestruct (structR_reference_to with "HC") as "#Hcap".
      iSplitR; [iExact "Hcap"|]. iSplitR; [iExact "Href"|].
      iApply ("HK" with "HA HC").
  Qed.

  Local Lemma wp_stock_control_swap_field_stmt ρ (vec arg split a b : ptr) qo qc qa qs qr field rest K :
    _this ρ = vec -> _local ρ "__v" = arg ->
    let H := stock_control_swap_headerR vec arg split qo qc qa qs qr in
    let V := stock_control_swap_vector_slot vec field in
    let S := stock_control_swap_buffer_slot split field in
    stock_scalar_swap_entry SwapLevelPointer ** H ** stock_control_swap_slotR V a ** stock_control_swap_slotR S b **
    (H -* stock_control_swap_slotR V b -* stock_control_swap_slotR S a -* wp_block stock_decision_tu ρ rest K)
    |-- wp_block stock_decision_tu ρ (stock_control_swap_field_stmt field :: rest) K.
  Proof.
    intros Hthis Hlocal H V S. iIntros "(#HS & HH & HV & HB & HK)".
    iDestruct (observe (reference_to stock_level_pointer V) with "HV") as "#HVref".
    iDestruct (observe (reference_to stock_level_pointer S) with "HB") as "#HSref".
    set (P := (H ** reference_to stock_level_pointer V ** reference_to stock_level_pointer S)%I).
    set (Done := (H -* stock_control_swap_slotR V b -* stock_control_swap_slotR S a -*
      wp_block stock_decision_tu ρ rest K)%I).
    unfold stock_control_swap_field_stmt.
    iApply (wp_block_expr_prval_val _ _ _ _ _ Vvoid
      (stock_scalar_swap_entry SwapLevelPointer ** P ** stock_control_swap_slotR V a **
        stock_control_swap_slotR S b ** Done)%I
      (P ** stock_control_swap_slotR V b ** stock_control_swap_slotR S a ** Done)%I
      with "[$HS $HH $HVref $HSref $HV $HB $HK]"); [destruct field; reflexivity|destruct field; reflexivity| |].
    - intros Ke. iIntros "((#HS & HP & HV & HB & HD) & HK)".
      iApply (wp_stock_scalar_swap_call SwapLevelPointer _ _ _ V S (Vptr a) (Vptr b) P
        with "[$HS $HP $HV $HB HD HK]"); [destruct field; reflexivity|destruct field; reflexivity| | |done|done|].
      + intros Karg. iIntros "(((HV & HC & HA & Hsplit & HR) & #HVref & #HSref) & HK)".
        iApply (wp_stock_control_swap_vector_field with "[$HV $HC $HVref HA Hsplit HR HK]"); [exact Hthis|].
        iIntros "HV HC". iApply ("HK" with "[%] [$HV $HC $HA $Hsplit $HR $HVref $HSref]").
        apply ft_nop_id.
      + intros Karg. iIntros "(((HV & HC & HA & Hsplit & HR) & #HVref & #HSref) & HK)".
        iApply (wp_stock_control_swap_buffer_field with "[$HA $HR $HSref HV HC Hsplit HK]"); [exact Hlocal|].
        iIntros "HA HR". iApply ("HK" with "[%] [$HV $HC $HA $Hsplit $HR $HVref $HSref]").
        apply ft_nop_id.
      + iIntros (ft Hft) "HP HV HB". iApply ("HK" with "[%] [$HP $HV $HB $HD]"). exact Hft.
    - iIntros "((HH & _ & _) & HV & HB & HD)". iApply ("HD" with "HH HV HB").
  Qed.

  Definition stock_control_swap_boundsR (slot : ptr -> option ident -> ptr) (object begin finish limit : ptr) :=
    (stock_control_swap_slotR (slot object (Some "__begin_"%pstring)) begin **
     stock_control_swap_slotR (slot object (Some "__end_"%pstring)) finish **
     stock_control_swap_slotR (slot object None) limit)%I.

  (** The three consecutive native swaps install the new bounds in the
      vector and put the old bounds in the split buffer. *)
  Theorem wp_stock_control_swap_bounds ρ (vec arg split old_begin old_end old_cap
      new_begin new_end new_cap : ptr) qo qc qa qs qr rest K :
    _this ρ = vec -> _local ρ "__v" = arg ->
    let H := stock_control_swap_headerR vec arg split qo qc qa qs qr in
    let V := stock_control_swap_boundsR stock_control_swap_vector_slot vec in
    let S := stock_control_swap_boundsR stock_control_swap_buffer_slot split in
    stock_scalar_swap_entry SwapLevelPointer ** H ** V old_begin old_end old_cap ** S new_begin new_end new_cap **
    (H -* V new_begin new_end new_cap -* S old_begin old_end old_cap -* wp_block stock_decision_tu ρ rest K)
    |-- wp_block stock_decision_tu ρ
      ((map stock_control_swap_field_stmt [Some "__begin_"%pstring; Some "__end_"%pstring; None]) ++ rest) K.
  Proof.
    intros Hthis Hlocal H V S. iIntros "(#HS & HH & (HVb & HVe & HVc) & (HSb & HSe & HSc) & HK)".
    iApply (wp_stock_control_swap_field_stmt _ vec arg split old_begin new_begin qo qc qa qs qr
      (Some "__begin_"%pstring) with "[$HS $HH $HVb $HSb HVe HVc HSe HSc HK]"); [exact Hthis|exact Hlocal|].
    iIntros "HH HVb HSb".
    iApply (wp_stock_control_swap_field_stmt _ vec arg split old_end new_end qo qc qa qs qr
      (Some "__end_"%pstring) with "[$HS $HH $HVe $HSe HVb HVc HSb HSc HK]"); [exact Hthis|exact Hlocal|].
    iIntros "HH HVe HSe".
    iApply (wp_stock_control_swap_field_stmt _ vec arg split old_cap new_cap qo qc qa qs qr None
      with "[$HS $HH $HVc $HSc HVb HVe HSb HSe HK]"); [exact Hthis|exact Hlocal|].
    iIntros "HH HVc HSc". iApply ("HK" with "HH [$HVb $HVe $HVc] [$HSb $HSe $HSc]").
  Qed.
End SwapFields.

Definition stock_control_swap_set_split_begin :=
  Sexpr (Eassign (stock_control_swap_buffer_field (Some "__begin_"%pstring))
    (stock_level_relocate_pointer "__new_begin") stock_level_pointer).
Definition stock_control_swap_empty_old_range :=
  Sexpr (Eassign (stock_control_swap_vector_field (Some "__end_"%pstring))
    (Ecast Cl2r (stock_control_swap_vector_field (Some "__begin_"%pstring))) stock_level_pointer).
Definition stock_control_swap_set_split_first :=
  Sexpr (Eassign (stock_control_swap_buffer_field (Some "__first_"%pstring))
    (Ecast Cl2r (stock_control_swap_buffer_field (Some "__begin_"%pstring))) stock_level_pointer).
Definition stock_control_swap_publish :=
  [stock_control_swap_set_split_begin; stock_control_swap_empty_old_range] ++
  map stock_control_swap_field_stmt [Some "__begin_"%pstring; Some "__end_"%pstring; None] ++
  [stock_control_swap_set_split_first].

Lemma stock_control_swap_publish_in_tu :
  (match stock_decision_tu.(symbols) !! stock_control_swap_name with
   | Some (Omethod m) =>
     match m_body m with Some (UserDefined (Sseq ss)) => Some (take 6 (drop 3 ss)) | _ => None end
   | _ => None
   end) = Some stock_control_swap_publish.
Proof. vm_compute. reflexivity. Qed.

Section PublishBounds.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_control_read_pointer ρ expr (slot value : ptr) (P : mpred) K :
    valcat_of expr = Lvalue -> type_of expr = stock_level_pointer ->
    (forall Ke, P ** reference_to stock_level_pointer slot ** (P -* Ke slot FreeTemps.id)
      |-- wp_lval stock_decision_tu ρ expr Ke) ->
    P ** stock_control_swap_slotR slot value **
    (P -* stock_control_swap_slotR slot value -* K (Vptr value) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ (Ecast Cl2r expr) K.
  Proof.
    intros Hcat Htype Hexpr. iIntros "(HP & HF & HK)".
    iDestruct (observe (reference_to stock_level_pointer slot) with "HF") as "#Href".
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [exact Hcat|].
    iApply (Hexpr with "[$HP $Href HF HK]"). iIntros "HP".
    rewrite Htype. iExists (Vptr value). iSplit.
    - iExists (cQp.mk false 1). iFrame "HF".
    - iApply ("HK" with "HP HF").
  Qed.

  Local Lemma wp_stock_control_assign_pointer ρ lhs rhs (slot before after : ptr) (P : mpred) rest K :
    valcat_of (Eassign lhs rhs stock_level_pointer) = Lvalue ->
    (forall Ke, P ** (P -* Ke (Vptr after) FreeTemps.id)
      |-- wp_operand stock_decision_tu ρ rhs Ke) ->
    (forall Ke, P ** reference_to stock_level_pointer slot ** (P -* Ke slot FreeTemps.id)
      |-- wp_lval stock_decision_tu ρ lhs Ke) ->
    P ** stock_control_swap_slotR slot before **
    (P -* stock_control_swap_slotR slot after -* wp_block stock_decision_tu ρ rest K)
    |-- wp_block stock_decision_tu ρ (Sexpr (Eassign lhs rhs stock_level_pointer) :: rest) K.
  Proof.
    intros Hcat Hrhs Hlhs. iIntros "(HP & HF & HK)".
    rewrite (wp_block_unfold stock_decision_tu ρ (Sexpr (Eassign lhs rhs stock_level_pointer) :: rest) K).
    iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard. rewrite Hcat. cbn [is_bf_glvalue].
    iApply wp_lval_assign.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver /=. unfold WPE.Mseq.
    iDestruct (observe (reference_to stock_level_pointer slot) with "HF") as "#Href".
    iApply (Hrhs with "[$HP HF HK]"). iIntros "HP".
    iApply (Hlhs with "[$HP $Href HF HK]"). iIntros "HP".
    iEval (unfold stock_control_swap_slotR; rewrite primR_anyR) in "HF". iFrame "HF".
    iIntros "HF". iEval (rewrite tptsto_fuzzyR_intro tptsto_fuzzyR_Vxxx_primR //) in "HF".
    iApply (ft_nop_seq _ _ _ (ft_nop_id stock_decision_tu) (ft_nop_id stock_decision_tu)).
    iApply wp_block_fupd_mono. iApply ("HK" with "HP HF").
  Qed.

  Local Lemma wp_stock_control_set_split_begin ρ (arg split cursor previous dest : ptr) qa qr rest K :
    _local ρ "__v" = arg -> _local ρ "__new_begin" = cursor ->
    let A := stock_control_swap_split_argR arg split qa in
    let C := (stock_split_cap_record_ptr split |-> structR stock_split_buffer_cap_class qr$m)%I in
    let D := stock_control_swap_slotR cursor dest in
    let F := stock_control_swap_buffer_slot split (Some "__begin_"%pstring) in
    A ** C ** D ** stock_control_swap_slotR F previous **
    (A -* C -* D -* stock_control_swap_slotR F dest -* wp_block stock_decision_tu ρ rest K)
    |-- wp_block stock_decision_tu ρ (stock_control_swap_set_split_begin :: rest) K.
  Proof.
    intros Hlocal Hcursor A C D F. iIntros "(HA & HC & HD & HF & HK)".
    unfold stock_control_swap_set_split_begin.
    iApply (wp_stock_control_assign_pointer _ _ _ F previous dest (A ** C ** D)%I
      with "[$HA $HC $HD $HF HK]"); [reflexivity| | |].
    - intros Ke. iIntros "((HA & HC & HD) & HK)".
      iApply (wp_stock_level_relocate_pointer with "[$HD HA HC HK]"); [exact Hcursor|].
      iIntros "HD". iApply ("HK" with "[$HA $HC $HD]").
    - intros Ke. iIntros "((HA & HC & HD) & #Href & HK)".
      iApply (wp_stock_control_swap_buffer_field with "[$HA $HC $Href HD HK]"); [exact Hlocal|].
      iIntros "HA HC". iApply ("HK" with "[$HA $HC $HD]").
    - iIntros "(HA & HC & HD) HF". iApply ("HK" with "HA HC HD HF").
  Qed.

  Local Lemma wp_stock_control_empty_old_range ρ (vec begin finish : ptr) qo qc rest K :
    _this ρ = vec ->
    let V := (vec |-> structR stock_control_vector_class qo$m)%I in
    let C := (stock_control_capacity_address vec |-> structR stock_control_capacity_class qc$m)%I in
    let B := stock_control_swap_vector_slot vec (Some "__begin_"%pstring) in
    let E := stock_control_swap_vector_slot vec (Some "__end_"%pstring) in
    V ** C ** stock_control_swap_slotR B begin ** stock_control_swap_slotR E finish **
    (V -* C -* stock_control_swap_slotR B begin -* stock_control_swap_slotR E begin -*
      wp_block stock_decision_tu ρ rest K)
    |-- wp_block stock_decision_tu ρ (stock_control_swap_empty_old_range :: rest) K.
  Proof.
    intros Hthis V C B E. iIntros "(HV & HC & HB & HE & HK)".
    unfold stock_control_swap_empty_old_range.
    iApply (wp_stock_control_assign_pointer _ _ _ E finish begin (V ** C ** stock_control_swap_slotR B begin)%I
      with "[$HV $HC $HB $HE HK]"); [reflexivity| | |].
    - intros Ke. iIntros "((HV & HC & HB) & HK)".
      iApply (wp_stock_control_read_pointer _ _ B begin (V ** C)%I with "[$HV $HC $HB HK]");
        [reflexivity|reflexivity| |].
      + intros Karg. iIntros "((HV & HC) & #Href & HK)".
        iApply (wp_stock_control_swap_vector_field with "[$HV $HC $Href HK]"); [exact Hthis|].
        iIntros "HV HC". iApply ("HK" with "[$HV $HC]").
      + iIntros "[HV HC] HB". iApply ("HK" with "[$HV $HC $HB]").
    - intros Ke. iIntros "((HV & HC & HB) & #Href & HK)".
      iApply (wp_stock_control_swap_vector_field with "[$HV $HC $Href HB HK]"); [exact Hthis|].
      iIntros "HV HC". iApply ("HK" with "[$HV $HC $HB]").
    - iIntros "(HV & HC & HB) HE". iApply ("HK" with "HV HC HB HE").
  Qed.

  Local Lemma wp_stock_control_set_split_first ρ (arg split previous begin : ptr) qa qr rest K :
    _local ρ "__v" = arg ->
    let A := stock_control_swap_split_argR arg split qa in
    let C := (stock_split_cap_record_ptr split |-> structR stock_split_buffer_cap_class qr$m)%I in
    let B := stock_control_swap_buffer_slot split (Some "__begin_"%pstring) in
    let F := stock_control_swap_buffer_slot split (Some "__first_"%pstring) in
    A ** C ** stock_control_swap_slotR B begin ** stock_control_swap_slotR F previous **
    (A -* C -* stock_control_swap_slotR B begin -* stock_control_swap_slotR F begin -*
      wp_block stock_decision_tu ρ rest K)
    |-- wp_block stock_decision_tu ρ (stock_control_swap_set_split_first :: rest) K.
  Proof.
    intros Hlocal A C B F. iIntros "(HA & HC & HB & HF & HK)".
    unfold stock_control_swap_set_split_first.
    iApply (wp_stock_control_assign_pointer _ _ _ F previous begin (A ** C ** stock_control_swap_slotR B begin)%I
      with "[$HA $HC $HB $HF HK]"); [reflexivity| | |].
    - intros Ke. iIntros "((HA & HC & HB) & HK)".
      iApply (wp_stock_control_read_pointer _ _ B begin (A ** C)%I with "[$HA $HC $HB HK]");
        [reflexivity|reflexivity| |].
      + intros Karg. iIntros "((HA & HC) & #Href & HK)".
        iApply (wp_stock_control_swap_buffer_field with "[$HA $HC $Href HK]"); [exact Hlocal|].
        iIntros "HA HC". iApply ("HK" with "[$HA $HC]").
      + iIntros "[HA HC] HB". iApply ("HK" with "[$HA $HC $HB]").
    - intros Ke. iIntros "((HA & HC & HB) & #Href & HK)".
      iApply (wp_stock_control_swap_buffer_field with "[$HA $HC $Href HB HK]"); [exact Hlocal|].
      iIntros "HA HC". iApply ("HK" with "[$HA $HC $HB]").
    - iIntros "(HA & HC & HB) HF". iApply ("HK" with "HA HC HB HF").
  Qed.

  (** Publish the new vector bounds and leave the old allocation's
      bounds in the split buffer with an empty element range. *)
  Theorem wp_stock_control_swap_publish ρ (vec arg split cursor source old_end old_cap
      dest new_end new_cap split_begin split_first : ptr) qo qc qa qs qr rest K :
    _this ρ = vec -> _local ρ "__v" = arg -> _local ρ "__new_begin" = cursor ->
    let H := stock_control_swap_headerR vec arg split qo qc qa qs qr in
    let V := stock_control_swap_boundsR stock_control_swap_vector_slot vec in
    let S := stock_control_swap_boundsR stock_control_swap_buffer_slot split in
    let F := stock_control_swap_buffer_slot split (Some "__first_"%pstring) in
    let D := stock_control_swap_slotR cursor dest in
    stock_scalar_swap_entry SwapLevelPointer ** H ** V source old_end old_cap **
    S split_begin new_end new_cap ** stock_control_swap_slotR F split_first ** D **
    (H -* V dest new_end new_cap -* S source source old_cap -* stock_control_swap_slotR F source -* D -*
      wp_block stock_decision_tu ρ rest K)
    |-- wp_block stock_decision_tu ρ (stock_control_swap_publish ++ rest) K.
  Proof.
    intros Hthis Hlocal Hcursor H V S F D.
    iIntros "(#Hswap & (HV & HC & HA & HS & HR) & (HVb & HVe & HVc) & (HSb & HSe & HSc) & HF & HD & HK)".
    unfold stock_control_swap_publish. cbn [app].
    iApply (wp_stock_control_set_split_begin _ arg split cursor split_begin dest qa qr
      with "[$HA $HR $HD $HSb HV HC HS HVb HVe HVc HSe HSc HF HK]"); [exact Hlocal|exact Hcursor|].
    iIntros "HA HR HD HSb".
    iApply (wp_stock_control_empty_old_range _ vec source old_end qo qc
      with "[$HV $HC $HVb $HVe HA HS HR HVc HSb HSe HSc HF HD HK]"); [exact Hthis|].
    iIntros "HV HC HVb HVe".
    iApply (wp_stock_control_swap_bounds _ vec arg split source source old_cap dest new_end new_cap qo qc qa qs qr
      with "[$Hswap $HV $HC $HA $HS $HR $HVb $HVe $HVc $HSb $HSe $HSc HF HD HK]"); [exact Hthis|exact Hlocal|].
    iIntros "(HV & HC & HA & HS & HR) HVbounds (HSb & HSe & HSc)".
    iApply (wp_stock_control_set_split_first _ arg split split_first source qa qr
      with "[$HA $HR $HSb $HF HV HC HS HVbounds HSe HSc HD HK]"); [exact Hlocal|].
    iIntros "HA HR HSb HF". iApply ("HK" with "[$HV $HC $HA $HS $HR] HVbounds [$HSb $HSe $HSc] HF HD").
  Qed.
End PublishBounds.

Definition stock_control_swap_copy_and_publish :=
  stock_control_swap_new_begin_decl :: Sexpr stock_control_swap_relocate :: stock_control_swap_publish.

Lemma stock_control_swap_copy_and_publish_in_tu :
  (match stock_decision_tu.(symbols) !! stock_control_swap_name with
   | Some (Omethod m) =>
     match m_body m with Some (UserDefined (Sseq ss)) => Some (take 8 (drop 1 ss)) | _ => None end
   | _ => None
   end) = Some stock_control_swap_copy_and_publish.
Proof. vm_compute. reflexivity. Qed.

Section CopyAndPublish.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** After the leading annotation, relocate the old elements and
      publish the new bounds. All three split-buffer pointers used for
      the old element range now equal its original allocation base. *)
  Theorem wp_stock_control_swap_copy_and_publish ρ
      (vec arg split source old_cap dest new_end new_cap split_first : ptr)
      qo qc qa qs qr count qrel qmove qdestroy (Before After : mpred) rest K :
    _this ρ = vec -> _local ρ "__v" = arg ->
    size_of σ stock_level_type = Some 16%N -> 0 <= count <= stock_level_max_size ->
    stock_level_consteval_false ->
    stock_level_memcpy_success dest source (16 * count) Before After ->
    let E := stock_libcpp_vector_extentR stock_control_vector_class stock_level_type vec source qo 1 1 count in
    let D := stock_control_swap_destinationR arg split dest qa qs 1 count in
    let C := (stock_control_capacity_address vec |-> structR stock_control_capacity_class qc$m **
      reference_to (Tnamed stock_level_allocator_class) (stock_control_allocator_ptr vec))%I in
    let H := stock_control_swap_headerR vec arg split qo qc qa qs qr in
    let V := stock_control_swap_boundsR stock_control_swap_vector_slot vec in
    let S := stock_control_swap_boundsR stock_control_swap_buffer_slot split in
    let F := stock_control_swap_buffer_slot split (Some "__first_"%pstring) in
    let Traits := stock_level_relocate_traitsR qrel qmove qdestroy in
    E ** D ** C ** Traits ** valid_ptr dest ** stock_control_swap_relocate_symbols **
    stock_scalar_swap_entry SwapLevelPointer ** Before **
    stock_control_swap_slotR (stock_control_swap_vector_slot vec None) old_cap **
    stock_split_cap_record_ptr split |-> structR stock_split_buffer_cap_class qr$m **
    stock_control_swap_split_fieldR split new_end "__end_" 1 **
    stock_control_swap_slotR (stock_control_swap_buffer_slot split None) new_cap **
    stock_control_swap_slotR F split_first **
    (Forall cursor : ptr, H -* V dest new_end new_cap -* S source source old_cap -*
      stock_control_swap_slotR F source -* stock_control_swap_slotR cursor dest -* Traits -* After -*
      wp_block stock_decision_tu (Rbind "__new_begin" cursor ρ) rest
        (Kfree stock_decision_tu (FreeTemps.id >*>
          FreeTemps.delete (Some "__new_begin"%pstring) stock_level_pointer cursor)%free K))
    |-- wp_block stock_decision_tu ρ (stock_control_swap_copy_and_publish ++ rest) K.
  Proof.
    intros Hthis Harg Hsize Hcount Hruntime Hcopy E D C H V S F Traits.
    iIntros "(HE & HD & HC & HT & #Hvalid & #Hrel & #Hswap & HB & HVc & HR & HSe & HSc & HF & HK)".
    unfold stock_control_swap_copy_and_publish. cbn [app].
    iApply (wp_stock_control_swap_relocate_prefix _ vec arg split source dest qo qc 1 1 qa qs 1
      count qrel qmove qdestroy Before After with "[$HE $HD $HC $HT $Hvalid $Hrel $HB HVc HR HSe HSc HF HK]");
      [exact Hthis|exact Harg|exact Hsize|exact Hcount|exact Hruntime|exact Hcopy|].
    iIntros (cursor) "((HV & HC & #Ha) & HVb & HVe & Hcursor) (HA & HS & HSb) HT HAfter".
    iApply (wp_stock_control_swap_publish _ vec arg split cursor source _ old_cap dest new_end new_cap
      _ split_first qo qc qa qs qr with
      "[$Hswap $HV $HC $HA $HS $HR $HVb $HVe $HVc $HSb $HSe $HSc $HF $Hcursor HT HAfter HK]");
      [exact Hthis|exact Harg|reflexivity|].
    iIntros "HH HV HS HF Hcursor".
    iApply ("HK" with "HH HV HS HF Hcursor HT HAfter").
  Qed.
End CopyAndPublish.

Definition stock_control_swap_const_receiver :=
  Ecast (Cnoop (Tptr (Tconst (Tnamed stock_control_vector_class)))) stock_control_this.
Definition stock_control_swap_size_call :=
  stock_vector_member_call stock_control_swap_const_receiver
    (stock_libcpp_vector_size_name stock_control_vector_class) Tulong [] [].
Definition stock_control_swap_annotate_delete :=
  stock_vector_member_call stock_control_swap_const_receiver stock_control_annotation_delete_name Tvoid [] [].
Definition stock_control_swap_annotate_new :=
  stock_vector_member_call stock_control_swap_const_receiver stock_control_annotation_new_name Tvoid
    [Tulong] [stock_control_swap_size_call].
Definition stock_control_swap_ast :=
  Build_Method Tvoid stock_control_vector_class QM [("__v", stock_control_split_ref)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow (Some (UserDefined (Sseq
      (Sexpr stock_control_swap_annotate_delete :: stock_control_swap_copy_and_publish ++
       [Sexpr stock_control_swap_annotate_new])))).

Lemma stock_control_swap_in_tu :
  stock_decision_tu.(symbols) !! stock_control_swap_name = Some (Omethod stock_control_swap_ast).
Proof. vm_compute. reflexivity. Qed.

Section SwapAnnotations.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_control_swap_const_receiver ρ (vec : ptr) K :
    _this ρ = vec ->
    reference_to (Tnamed stock_control_vector_class) vec ** K vec FreeTemps.id
    |-- read_arrow stock_decision_tu ρ true stock_control_swap_const_receiver K.
  Proof.
    intros Hthis. iIntros "[#Href HK]".
    cbn [read_arrow]. unfold stock_control_swap_const_receiver, stock_control_this.
    iApply wp_operand_cast_noop. iApply wp_operand_this. rewrite Hthis.
    iDestruct (observe (valid_ptr vec) with "Href") as "#Hv".
    iDestruct (observe [| aligned_ptr_ty (Tnamed stock_control_vector_class) vec |]
      with "Href") as %Halign.
    iSplitR; [iExact "Hv"|].
    iSplitR.
    { rewrite has_type_ptr'. iFrame "Hv". iPureIntro.
      apply (proj2 (aligned_ptr_ty_erase_qualifiers _ _)). exact Halign. }
    iSplitR; [rewrite reference_to_erase; iExact "Href"|].
    iExact "HK".
  Qed.

  Local Lemma wp_stock_control_swap_annotate_delete ρ (vec buffer : ptr) qo qb qe qc qcap size cap K :
    _this ρ = vec -> is_Some (size_of σ stock_level_type) ->
    0 <= size <= 9223372036854775807 -> 0 <= cap <= 9223372036854775807 ->
    let E := stock_control_annotation_extentR vec buffer qo qb qe size in
    let C := stock_control_capacityR vec (buffer .[ stock_level_type ! cap ]) qc qcap in
    denoteModule stock_decision_tu ** stock_control_annotation_symbols ** E ** C **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* E -* C -* K Vvoid ft)
    |-- wp_operand stock_decision_tu ρ stock_control_swap_annotate_delete K.
  Proof.
    intros Hthis Hsize Hbound Hcap E C.
    iIntros "(#Hmod & [#Haddr #Hleaf] & HE & HC & HK)".
    iEval (unfold E, stock_control_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR;
      rewrite _at_sep _at_offsetR) in "HE".
    iDestruct "HE" as "([HV HB] & HE)".
    iDestruct (structR_reference_to with "HV") as "#Href".
    iAssert E with "[HV HB HE]" as "HE".
    { unfold E, stock_control_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR.
      rewrite _at_sep _at_offsetR. iFrame. }
    unfold stock_control_swap_annotate_delete, stock_vector_member_call.
    iApply wp_operand_member_call; [reflexivity|]. unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply (wp_stock_control_swap_const_receiver with "[$Href HE HC HK]"); [exact Hthis|].
    iSplitR; [done|].
    cbn [nd_seqs wp.WPE.Mmap]. unfold dispatch. iNext. unfold wp_mfptr.
    iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_control_annotation_delete_in_tu with "Hmod") as "#Hmethod".
    iEval (unfold denoteSymbol; cbn [stock_control_annotation_delete_ast m_body]; rewrite _at_as_Rep) in "Hmethod".
    iDestruct (method_at_ok stock_decision_tu Hmodel stock_control_annotation_delete_ast
      (_global stock_control_annotation_delete_name) with "Hmethod") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_control_annotation_delete with "[$Hmod $Haddr $Hleaf $HE $HC HK]");
      [exact Hsize|exact Hbound|exact Hcap|].
    iIntros (rp) "HE HC Hret". iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists Vvoid. iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    iApply ("HK" with "[] HE HC").
    iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Local Lemma wp_stock_control_swap_size_call ρ (vec buffer : ptr) qo qb qe size K :
    _this ρ = vec -> is_Some (size_of σ stock_level_type) ->
    0 <= size <= 9223372036854775807 ->
    let E := stock_control_annotation_extentR vec buffer qo qb qe size in
    denoteModule stock_decision_tu ** E **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* E -* K (Vint size) ft)
    |-- wp_operand stock_decision_tu ρ stock_control_swap_size_call K.
  Proof.
    intros Hthis Hsize Hbound E. iIntros "(#Hmod & HE & HK)".
    iEval (unfold E, stock_control_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR;
      rewrite _at_sep _at_offsetR) in "HE".
    iDestruct "HE" as "([HV HB] & HE)".
    iDestruct (structR_reference_to with "HV") as "#Href".
    iAssert E with "[HV HB HE]" as "HE".
    { unfold E, stock_control_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR.
      rewrite _at_sep _at_offsetR. iFrame. }
    unfold stock_control_swap_size_call.
    iApply (wp_stock_vector_const_member_noargs stock_control_vector_class _ vec _ _
      (stock_libcpp_vector_size_ast stock_control_vector_class stock_level_type)
      Tulong (Vint size) E with "[$Hmod $Href $HE HK]").
    - reflexivity.
    - exact stock_control_size_in_tu.
    - reflexivity.
    - eexists. reflexivity.
    - done.
    - reflexivity.
    - reflexivity.
    - intros. apply wp_stock_control_swap_const_receiver, Hthis.
    - intros Q. apply wp_stock_libcpp_vector_size; [reflexivity|exact Hsize|exact Hbound].
    - iIntros (ft Hft) "HE". iApply ("HK" with "[%] HE"). exact Hft.
  Qed.

  Local Lemma wp_stock_control_swap_annotate_new ρ (vec buffer : ptr) qo qb qe qc qcap size cap K :
    _this ρ = vec -> is_Some (size_of σ stock_level_type) ->
    0 <= size <= 9223372036854775807 -> 0 <= cap <= 9223372036854775807 ->
    let E := stock_control_annotation_extentR vec buffer qo qb qe size in
    let C := stock_control_capacityR vec (buffer .[ stock_level_type ! cap ]) qc qcap in
    denoteModule stock_decision_tu ** stock_control_annotation_symbols ** E ** C **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* E -* C -* K Vvoid ft)
    |-- wp_operand stock_decision_tu ρ stock_control_swap_annotate_new K.
  Proof.
    intros Hthis Hsize Hbound Hcap E C.
    iIntros "(#Hmod & [#Haddr #Hleaf] & HE & HC & HK)".
    iEval (unfold E, stock_control_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR;
      rewrite _at_sep _at_offsetR) in "HE".
    iDestruct "HE" as "([HV HB] & HE)".
    iDestruct (structR_reference_to with "HV") as "#Href".
    iDestruct (observe (has_type (Vptr (buffer .[ stock_level_type ! size ])) stock_level_pointer)
      with "HE") as "#Hend".
    iDestruct (has_type_ptr_valid with "Hend") as "#Hv".
    iAssert E with "[HV HB HE]" as "HE".
    { unfold E, stock_control_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR.
      rewrite _at_sep _at_offsetR. iFrame. }
    unfold stock_control_swap_annotate_new, stock_vector_member_call.
    iApply wp_operand_member_call; [reflexivity|]. unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply (wp_stock_control_swap_const_receiver with "[$Href HE HC HK]"); [exact Hthis|].
    iSplitR; [done|]. iIntros (pre post arg Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post arg; simpl.
    iIntros (ps). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_control_swap_size_call with "[$Hmod $HE HC HK]");
      [exact Hthis|exact Hsize|exact Hbound|].
    iIntros (ft Hft) "HE Harg". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
    unfold dispatch. iNext. unfold wp_mfptr.
    iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_control_annotation_new_in_tu with "Hmod") as "#Hmethod".
    iEval (unfold denoteSymbol; cbn [stock_control_annotation_new_ast m_body]; rewrite _at_as_Rep) in "Hmethod".
    iDestruct (method_at_ok stock_decision_tu Hmodel stock_control_annotation_new_ast
      (_global stock_control_annotation_new_name) with "Hmethod") as "Hcall".
    iApply "Hcall".
    iEval (unfold E, stock_control_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR;
      rewrite _at_sep _at_offsetR) in "HE".
    iDestruct "HE" as "([HV HB] & HE)".
    iApply (wp_stock_control_annotation_new with "[$Hmod $Haddr $Hleaf $Hv $HV $HB $HC $Harg HE HK]");
      [exact Hsize|exact Hbound|exact Hcap|].
    iIntros (rp) "HV HB HC Harg Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_decision_tu
        (zip_with (fun '(ty, _) p => (ty, p)) [(Tulong, stock_control_swap_size_call)] [ps])) =
      (FreeTemps.delete None Tulong ps >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Harg". iFrame "Harg".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists Vvoid. iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    iApply ("HK" with "[] [HV HB HE] HC").
    - iPureIntro. repeat apply ft_nop_seq; first [exact Hft|apply ft_nop_id].
    - unfold E, stock_control_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR.
      rewrite _at_sep _at_offsetR. iFrame.
  Qed.
End SwapAnnotations.

Section SwapMethod.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_control_swap (vec arg split source dest split_first : ptr)
      qo qc qa qs qr old_size old_capacity new_size new_capacity qrel qmove qdestroy
      (Before After : mpred) (Q : ptr -> epred) :
    size_of σ stock_level_type = Some 16%N ->
    0 <= old_size <= stock_level_max_size ->
    0 <= old_capacity <= 9223372036854775807 ->
    0 <= new_size <= 9223372036854775807 ->
    0 <= new_capacity <= 9223372036854775807 ->
    stock_level_consteval_false ->
    stock_level_memcpy_success dest source (16 * old_size) Before After ->
    let old_cap := source .[ stock_level_type ! old_capacity ] in
    let new_end := dest .[ stock_level_type ! new_size ] in
    let new_cap := dest .[ stock_level_type ! new_capacity ] in
    let E := stock_control_annotation_extentR vec source qo 1 1 old_size in
    let D := stock_control_swap_destinationR arg split dest qa qs 1 old_size in
    let H := stock_control_swap_headerR vec arg split qo qc qa qs qr in
    let V := stock_control_swap_boundsR stock_control_swap_vector_slot vec in
    let S := stock_control_swap_boundsR stock_control_swap_buffer_slot split in
    let F := stock_control_swap_buffer_slot split (Some "__first_"%pstring) in
    let Alloc := reference_to (Tnamed stock_level_allocator_class) (stock_control_allocator_ptr vec) in
    let Traits := stock_level_relocate_traitsR qrel qmove qdestroy in
    let OldCap := stock_control_capacityR vec old_cap qc 1 in
    denoteModule stock_decision_tu ** stock_control_annotation_symbols **
    stock_control_swap_relocate_symbols ** stock_scalar_swap_entry SwapLevelPointer **
    valid_ptr dest ** Alloc ** E ** D ** OldCap ** Traits ** Before **
    stock_split_cap_record_ptr split |-> structR stock_split_buffer_cap_class qr$m **
    stock_control_swap_split_fieldR split new_end "__end_" 1 **
    stock_control_swap_slotR (stock_control_swap_buffer_slot split None) new_cap **
    stock_control_swap_slotR F split_first **
    (Forall rp : ptr, H -* V dest new_end new_cap -* S source source old_cap -*
      stock_control_swap_slotR F source -* Traits -* After -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_decision_tu stock_control_swap_ast [vec; arg] Q.
  Proof.
    intros Hsize Hold Holdcap Hnew Hnewcap Hruntime Hcopy old_cap new_end new_cap E D H V S F Alloc Traits OldCap.
    assert (Hsz : is_Some (size_of σ stock_level_type)) by (rewrite Hsize; eexists; reflexivity).
    assert (Hold' : 0 <= old_size <= 9223372036854775807) by (unfold stock_level_max_size in Hold; lia).
    iIntros "(#Hmod & #Hannot & #Hrel & #Hswap & #Hdest & #Halloc & HE & HD & HC & HT & HBefore & HR & HSE & HSC & HF & HQ)".
    iApply wp_method_intro. unfold stock_control_swap_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of type_of].
    iApply (wp_stock_control_swap_annotate_delete with "[$Hmod $Hannot $HE $HC HD HT HBefore HR HSE HSC HF HQ]");
      [reflexivity|exact Hsz|exact Hold'|exact Holdcap|].
    iIntros (ft Hft) "HE [HC HVc]". iApply Hft. cbn [Kseq].
    iApply (wp_stock_control_swap_copy_and_publish _ vec arg split source old_cap dest new_end new_cap split_first
      qo qc qa qs qr old_size qrel qmove qdestroy Before After
      with "[$HE $HD $HC $HT $Hdest $Hrel $Hswap $HBefore $HVc $HR $HSE $HSC $HF HQ]");
      [reflexivity|reflexivity|exact Hsize|exact Hold|exact Hruntime|exact Hcopy|].
    iSplitR "HQ"; [iExact "Halloc"|].
    iIntros (cursor) "(HV & HC & HA & HS & HR) (HVb & HVe & HVc) HSbounds HF Hcursor HT HAfter".
    set (NewExtent := stock_control_annotation_extentR vec dest qo 1 1 new_size).
    set (NewCap := stock_control_capacityR vec new_cap qc 1).
    iAssert NewExtent with "[HV HVb HVe]" as "HE".
    { unfold NewExtent, new_end, V, stock_control_swap_slotR, stock_control_swap_vector_slot,
        stock_control_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR in *.
      rewrite _at_sep _at_offsetR. iFrame. }
    iAssert NewCap with "[$HC $HVc]" as "HC".
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of type_of].
    iApply (wp_stock_control_swap_annotate_new with "[$Hmod $Hannot $HE $HC HA HS HR HSbounds HF Hcursor HT HAfter HQ]");
      [reflexivity|exact Hsz|exact Hnew|exact Hnewcap|].
    iIntros (ft' Hft') "HE [HC HVc]". iApply Hft'.
    iApply wp_block_fupd_mono. iApply wp_block_nil.
    rewrite /Kfree /Kfree_inner /= -interp_intro_seq -interp_intro_id -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (unfold stock_control_swap_slotR; rewrite primR_anyR) in "Hcursor". iFrame "Hcursor".
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. unfold KP. simpl.
    iIntros (rp) "Hret". iNext.
    iEval (unfold NewExtent, stock_control_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR;
      rewrite _at_sep _at_offsetR) in "HE".
    iDestruct "HE" as "([HV HVb] & HVe)".
    iApply ("HQ" with "[$HV $HC $HA $HS $HR] [$HVb $HVe $HVc] HSbounds HF HT HAfter Hret").
  Qed.
End SwapMethod.

Definition stock_control_slow_swap :=
  stock_vector_member_call stock_control_this stock_control_swap_name Tvoid [stock_control_split_ref]
    [Evar "__v" stock_split_buffer_type].

Lemma stock_control_slow_swap_in_tu :
  (match stock_decision_tu.(symbols) !! stock_control_slow_name with
   | Some (Omethod m) =>
     match m_body m with Some (UserDefined (Sseq ss)) => nth_error ss 3 | _ => None end
   | _ => None
   end) = Some (Sexpr stock_control_slow_swap).
Proof. vm_compute. reflexivity. Qed.

Section SlowAppendSwap.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_control_slow_swap_arg ρ (split : ptr) qs K :
    _local ρ "__v" = split ->
    let S := (split |-> structR stock_split_buffer_class qs$m)%I in
    S ** (Forall arg : ptr, S -* stock_control_swap_split_argR arg split 1 -* K arg FreeTemps.id)
    |-- call.wp_arg stock_decision_tu ρ stock_control_split_ref (Evar "__v" stock_split_buffer_type) K.
  Proof.
    intros Hlocal S. iIntros "[HS HK]". iIntros (arg).
    iApply wp_initialize_intro. cbn [qual_norm]. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_var. rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (structR_reference_to with "HS") as "#Href".
    iSplitR; [iExact "Href"|]. iIntros "HA".
    change (is_trivially_destructible stock_decision_tu stock_control_split_ref) with true.
    iApply ("HK" with "HS HA").
  Qed.

  Definition stock_control_slow_swap_inputR (vec split source dest split_first : ptr)
      qo qc qs qr old_size old_capacity new_size new_capacity qrel qmove qdestroy (Before : mpred) :=
    (denoteModule stock_decision_tu ** stock_control_annotation_symbols **
     stock_control_swap_relocate_symbols ** stock_scalar_swap_entry SwapLevelPointer **
     valid_ptr dest ** reference_to (Tnamed stock_level_allocator_class) (stock_control_allocator_ptr vec) **
     stock_control_annotation_extentR vec source qo 1 1 old_size **
     stock_control_capacityR vec (source .[ stock_level_type ! old_capacity ]) qc 1 **
     stock_level_relocate_traitsR qrel qmove qdestroy ** Before **
     split |-> structR stock_split_buffer_class qs$m **
     stock_split_cap_record_ptr split |-> structR stock_split_buffer_cap_class qr$m **
     stock_control_swap_split_fieldR split (dest .[ stock_level_type ! old_size ]) "__begin_" 1 **
     stock_control_swap_split_fieldR split (dest .[ stock_level_type ! new_size ]) "__end_" 1 **
     stock_control_swap_slotR (stock_control_swap_buffer_slot split None) (dest .[ stock_level_type ! new_capacity ]) **
     stock_control_swap_slotR (stock_control_swap_buffer_slot split (Some "__first_"%pstring)) split_first)%I.

  Definition stock_control_slow_swap_resultR (vec split source dest : ptr)
      qo qc qs qr old_capacity new_size new_capacity qrel qmove qdestroy (After : mpred) :=
    (vec |-> structR stock_control_vector_class qo$m **
     stock_control_capacity_address vec |-> structR stock_control_capacity_class qc$m **
     split |-> structR stock_split_buffer_class qs$m **
     stock_split_cap_record_ptr split |-> structR stock_split_buffer_cap_class qr$m **
     stock_control_swap_boundsR stock_control_swap_vector_slot vec dest
       (dest .[ stock_level_type ! new_size ]) (dest .[ stock_level_type ! new_capacity ]) **
     stock_control_swap_boundsR stock_control_swap_buffer_slot split source source
       (source .[ stock_level_type ! old_capacity ]) **
     stock_control_swap_slotR (stock_control_swap_buffer_slot split (Some "__first_"%pstring)) source **
     stock_level_relocate_traitsR qrel qmove qdestroy ** After)%I.

  Theorem wp_stock_control_slow_swap ρ (vec split source dest split_first : ptr)
      qo qc qs qr old_size old_capacity new_size new_capacity qrel qmove qdestroy
      (Before After : mpred) K :
    _this ρ = vec -> _local ρ "__v" = split ->
    size_of σ stock_level_type = Some 16%N ->
    0 <= old_size <= stock_level_max_size ->
    0 <= old_capacity <= 9223372036854775807 ->
    0 <= new_size <= 9223372036854775807 ->
    0 <= new_capacity <= 9223372036854775807 ->
    stock_level_consteval_false ->
    stock_level_memcpy_success dest source (16 * old_size) Before After ->
    stock_control_slow_swap_inputR vec split source dest split_first qo qc qs qr
      old_size old_capacity new_size new_capacity qrel qmove qdestroy Before **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -*
      stock_control_slow_swap_resultR vec split source dest qo qc qs qr
        old_capacity new_size new_capacity qrel qmove qdestroy After -* K Vvoid ft)
    |-- wp_operand stock_decision_tu ρ stock_control_slow_swap K.
  Proof.
    intros Hthis Hlocal Hsize Hold Holdcap Hnew Hnewcap Hruntime Hcopy.
    unfold stock_control_slow_swap_inputR.
    iIntros "((#Hmod & #Hannot & #Hrel & #Hswap & #Hdest & #Halloc & HE & HC & HT & HBefore &
      HS & HSC & HB & HSE & HSP & HF) & HK)".
    set (E := stock_control_annotation_extentR vec source qo 1 1 old_size).
    iEval (unfold E, stock_control_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR;
      rewrite _at_sep _at_offsetR) in "HE".
    iDestruct "HE" as "([HV HVb] & HVe)".
    unfold stock_control_slow_swap, stock_vector_member_call.
    iApply wp_operand_member_call; [reflexivity|]. unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_control_vector_class vec qo false
      with "[$HV HVb HVe HC HT HBefore HS HSC HB HSE HSP HF HK]"); [exact Hthis|].
    iIntros "HV". iIntros (pre post e He).
    destruct pre as [|unused [|extra ?]]; inversion He; subst post e; simpl.
    iApply (wp_stock_control_slow_swap_arg with "[$HS HV HVb HVe HC HT HBefore HSC HB HSE HSP HF HK]");
      [exact Hlocal|].
    iIntros (arg) "HS HA". unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_decision_tu stock_control_swap_name stock_control_swap_ast
      stock_control_vector_class Tvoid [stock_control_split_ref] [vec; arg]
      with "[$Hmod HV HVb HVe HC HT HBefore HS HA HSC HB HSE HSP HF HK]");
      [exact stock_control_swap_in_tu|reflexivity|eexists; reflexivity|].
    iAssert E with "[HV HVb HVe]" as "HE".
    { unfold E, stock_control_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR.
      rewrite _at_sep _at_offsetR. iFrame. }
    iApply (wp_stock_control_swap vec arg split source dest split_first qo qc 1 qs qr
      old_size old_capacity new_size new_capacity qrel qmove qdestroy Before After
      with "[$HE $HA $HS $HB $HC $HT $HBefore $HSC $HSE $HSP $HF HK]");
      [exact Hsize|exact Hold|exact Holdcap|exact Hnew|exact Hnewcap|exact Hruntime|exact Hcopy|].
    iSplitR "HK"; [iExact "Hmod"|].
    iSplitR "HK"; [iExact "Hannot"|].
    iSplitR "HK"; [iExact "Hrel"|].
    iSplitR "HK"; [iExact "Hswap"|].
    iSplitR "HK"; [iExact "Hdest"|].
    iSplitR "HK"; [iExact "Halloc"|].
    iIntros (rp) "(HV & HC & HA & HS & HR) HVec HSbounds HF HT HAfter Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_decision_tu
        (zip_with (fun '(ty, _) p => (ty, p))
          [(stock_control_split_ref, Evar "__v" stock_split_buffer_type)] [arg])) =
      (FreeTemps.delete None stock_control_split_ref arg >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (unfold stock_control_swap_split_argR; rewrite primR_anyR) in "HA". iFrame "HA".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists Vvoid. iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    iApply ("HK" with "[] [HV HC HS HR HVec HSbounds HF HT HAfter]").
    - iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
    - unfold stock_control_slow_swap_resultR. iFrame.
  Qed.
End SlowAppendSwap.

Definition stock_control_slow_end :=
  Emember false (Evar "__v" stock_split_buffer_type) (field_name.Id "__end_") false stock_level_pointer.
Definition stock_control_slow_construct :=
  Ecall (Ecast Cfun2ptr (Eglobal stock_level_traits_construct_name stock_level_traits_construct_type))
    [stock_control_allocator; stock_level_address_call (Ecast Cl2r stock_control_slow_end); stock_control_forward].
Definition stock_control_slow_increment :=
  Epostinc stock_control_slow_end stock_level_pointer.

Lemma stock_control_slow_construct_and_increment_in_tu :
  (match stock_decision_tu.(symbols) !! stock_control_slow_name with
   | Some (Omethod m) =>
     match m_body m with Some (UserDefined (Sseq ss)) => Some (take 2 (drop 1 ss)) | _ => None end
   | _ => None
   end) = Some [Sexpr stock_control_slow_construct; Sexpr stock_control_slow_increment].
Proof. vm_compute. reflexivity. Qed.

Section SlowAppendConstruction.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_control_slow_end_lval ρ (split : ptr) qs K :
    _local ρ "__v" = split ->
    let S := (split |-> structR stock_split_buffer_class qs$m)%I in
    let slot := stock_split_field_ptr split "__end_" in
    S ** reference_to stock_level_pointer slot ** (S -* K slot FreeTemps.id)
    |-- wp_lval stock_decision_tu ρ stock_control_slow_end K.
  Proof.
    intros Hlocal S slot. iIntros "(HS & #Hslot & HK)".
    unfold stock_control_slow_end. iApply wp_lval_member; [reflexivity|].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_var. rewrite Hlocal.
    cbn [read_decl erase_qualifiers].
    iDestruct (structR_reference_to with "HS") as "#Href".
    iSplitR; [iExact "Href"|]. iSplitR; [iExact "Hslot"|].
    iApply ("HK" with "HS").
  Qed.

  Local Lemma wp_stock_control_slow_end_read ρ (split storage : ptr) qs qe K :
    _local ρ "__v" = split ->
    let S := (split |-> structR stock_split_buffer_class qs$m)%I in
    let E := stock_control_swap_split_fieldR split storage "__end_" qe in
    S ** E ** (S -* E -* K (Vptr storage) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ (Ecast Cl2r stock_control_slow_end) K.
  Proof.
    intros Hlocal S E. iIntros "(HS & HE & HK)".
    iDestruct (observe (reference_to stock_level_pointer _) with "HE") as "#Href".
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_control_slow_end_lval with "[$HS $Href HE HK]"); [exact Hlocal|].
    iIntros "HS". iExists (Vptr storage). iSplit.
    - iExists (cQp.mk false qe). iFrame "HE".
    - iApply ("HK" with "HS HE").
  Qed.

  Theorem wp_stock_control_slow_increment ρ (split dest : ptr) qs index (K : Kpred) :
    _local ρ "__v" = split -> is_Some (size_of σ stock_level_type) ->
    let S := (split |-> structR stock_split_buffer_class qs$m)%I in
    let End i := stock_control_swap_split_fieldR split (dest .[ stock_level_type ! i ]) "__end_" 1 in
    S ** End index ** valid_ptr (dest .[ stock_level_type ! (index + 1) ]) **
    (S -* End (index + 1) -* K Normal)
    |-- wp stock_decision_tu ρ (Sexpr stock_control_slow_increment) K.
  Proof.
    intros Hlocal Hsize S End. iIntros "(HS & HE & #Hnext & HK)".
    iDestruct (observe (reference_to stock_level_pointer _) with "HE") as "#Href".
    iDestruct (observe (has_type (Vptr (dest .[ stock_level_type ! index ])) stock_level_pointer)
      with "HE") as "#Hold".
    unfold stock_control_slow_increment. iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of is_bf_glvalue].
    iApply wp_operand_postinc. unfold post_op.
    iApply (wp_stock_control_slow_end_lval with "[$HS $Href HE HK]"); [exact Hlocal|].
    iIntros "HS".
    iExists (Vptr (dest .[ stock_level_type ! index ])),
      (Vptr (dest .[ stock_level_type ! (index + 1) ])). iSplit.
    - iSplit; [|done]. unfold inc_dec_op. cbn [stock_level_pointer is_arithmetic is_pointer].
      iRight. iApply (eval_ptr_int_add stock_decision_tu int_rank.Iint Signed
        (dest .[ stock_level_type ! index ]) (dest .[ stock_level_type ! (index + 1) ]) 1 stock_level_type);
        [exact Hsize| |].
      { rewrite o_sub_sub. reflexivity. }
      iFrame "Hold Hnext". rewrite (has_type_nonptr (Vint 1) Tint) //.
      iPureIntro. apply int_bound_has_type, int_bound_1.
    - iFrame "HE". iIntros "HE".
      iApply (ft_nop_id stock_decision_tu). iApply ("HK" with "HS HE").
  Qed.

  Definition stock_control_slow_construct_argsR (vec split psource storage src : ptr) qo qc qs qe qarg :=
    (stock_control_allocatorR vec qo qc **
     split |-> structR stock_split_buffer_class qs$m **
     stock_control_swap_split_fieldR split storage "__end_" qe **
     psource |-> primR stock_level_reference qarg$m (Vref src))%I.

  Local Lemma wp_stock_control_slow_construct_args ρ (vec split psource storage src : ptr)
      qo qc qs qe qarg K :
    _this ρ = vec -> _local ρ "__v" = split -> _local ρ "__args" = psource ->
    let P := stock_control_slow_construct_argsR vec split psource storage src qo qc qs qe qarg in
    let A pa := (pa |-> primR stock_level_allocator_ref 1$m (Vref (stock_control_allocator_ptr vec)))%I in
    let B pp := (pp |-> primR stock_level_pointer 1$m (Vptr storage))%I in
    let C ps := (ps |-> primR stock_level_reference 1$m (Vref src))%I in
    stock_control_swap_address_symbols **
    reference_to stock_control_forward_type (_global stock_control_forward_name) ** P **
    (Forall (pa pp ps : ptr) ft, [| ft_nop stock_decision_tu ft |] -*
      P -* A pa -* B pp -* C ps -* K [pa; pp; ps] ft)
    |-- WPE.nd_seqs' 3
      [call.wp_arg stock_decision_tu ρ stock_level_allocator_ref stock_control_allocator;
       call.wp_arg stock_decision_tu ρ stock_level_pointer (stock_level_address_call (Ecast Cl2r stock_control_slow_end));
       call.wp_arg stock_decision_tu ρ stock_level_move_ref stock_control_forward] K.
  Proof.
    intros Hthis Hlocal Harg P A B C.
    set (Forward := reference_to stock_control_forward_type (_global stock_control_forward_name)).
    set (Resources := (stock_control_swap_address_symbols ** (Forward ** P))%I).
    iIntros "(#Haddr & #Hforward & HP & HK)".
    iAssert Resources with "[$Haddr $Hforward $HP]" as "Hresources".
    iApply (wp_stock_construct_three_args _ _ _ Resources A B C with "[$Hresources HK]").
    - intros K_a. iIntros "((#Haddr & #Hforward & HA & HS & HE & Hsource) & HK)".
      iIntros (pa). iApply wp_initialize_intro. cbn [qual_norm]. iApply wp_glval_lval; [reflexivity|].
      iApply (wp_stock_control_allocator with "[$HA HS HE Hsource HK]"); [exact Hthis|].
      iIntros "HA Harg". iApply ("HK" with "[] [$Haddr $Hforward $HA $HS $HE $Hsource] Harg").
      iPureIntro. apply ft_nop_id.
    - unfold Resources. apply wp_stock_control_swap_address_arg; [reflexivity|].
      intros K_e. iIntros "((#Hforward & HA & HS & HE & Hsource) & HK)".
      iApply (wp_stock_control_slow_end_read with "[$HS $HE HA Hsource HK]"); [exact Hlocal|].
      iIntros "HS HE". iApply ("HK" with "[$Hforward $HA $HS $HE $Hsource]").
    - intros K_a. iIntros "((#[Hmod Haddr] & #Hforward & HA & HS & HE & Hsource) & HK)".
      iIntros (ps). iApply wp_initialize_intro. cbn [qual_norm]. iApply wp_glval_xval; [reflexivity|].
      iApply (wp_stock_level_forward with "[$Hmod $Hforward $Hsource HA HS HE HK]"); [exact Harg|].
      iIntros (ft Hft) "Hsource Harg".
      iApply ("HK" with "[] [$Hmod $Haddr $Hforward $HA $HS $HE $Hsource] Harg").
      iPureIntro. exact Hft.
    - iIntros (pa pp ps ft Hft) "(_ & _ & HP) HA HB HC".
      iApply ("HK" with "[] HP HA HB HC"). iPureIntro. exact Hft.
  Qed.

  Theorem wp_stock_control_slow_construct ρ (vec split psource storage src : ptr)
      qo qc qs qe qarg q literal trail count min_trail (K : Kpred) :
    _this ρ = vec -> _local ρ "__v" = split -> _local ρ "__args" = psource ->
    size_of σ stock_level_type = Some 16%N -> align_of stock_level_type = Some 4%N ->
    storage <> nullptr ->
    let P := stock_control_slow_construct_argsR vec split psource storage src qo qc qs qe qarg in
    let Source := stock_level_moveR src q literal trail count min_trail in
    let Dest object := stock_level_constructedR storage object literal trail count min_trail in
    stock_control_construct_symbols ** P ** Source **
    storage |-> blockR 16 1$m ** storage |-> alignedR 4 **
    (Forall object : ptr, P -* Source -* Dest object -* K Normal)
    |-- wp stock_decision_tu ρ (Sexpr stock_control_slow_construct) K.
  Proof.
    intros Hthis Hlocal Harg Hsize Halign Hnonzero P Source Dest.
    unfold stock_control_construct_symbols.
    iIntros "(#(Hmod & Htraits & Haddr & Hforward) & HP & HS & Hblock & Halign & HK)".
    iApply wp_expr. iNext. unfold wp_discard, stock_control_slow_construct.
    cbn [valcat_of type_of is_value_type].
    iApply wp_operand_call. unfold wp_call. iIntros "%Hmodel". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_fun2ptr_cpp. iApply wp_lval_global.
    cbn [read_decl erase_qualifiers]. iSplitR; [iExact "Htraits"|].
    iExists (_global stock_level_traits_construct_name). iSplitR; [done|].
    iApply (wp_stock_control_slow_construct_args with "[$Hmod $Haddr $Hforward $HP HS Hblock Halign HK]");
      [exact Hthis|exact Hlocal|exact Harg|].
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
           (stock_level_pointer, stock_level_address_call (Ecast Cl2r stock_control_slow_end));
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
End SlowAppendConstruction.
