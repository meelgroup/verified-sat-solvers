From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From CaDiCaLVerif.cadical Require Import BrickTac StockQueueCallerProof StockQueueSearchProof StockScoreHeapProof StockScoreExchangeProof StockScoreShrinkProof
  StockControlVectorProof StockControlAnnotationProof StockControlConstructProof StockControlGrowthProof
  StockLevelMoveProof StockControlSlowAppendProof StockSplitBufferFieldsProof StockSplitAllocateProof
  StockControlLimitsProof StockLevelAllocatorProof StockLevelRelocationProof StockLevelDeallocateProof
  StockTrailGrowthProof StockTrailConstructProof StockTrailAllocatorProof StockTrailDeallocateProof
  StockTrailAnnotationProof StockTrailRelocationProof StockTrailPublishProof StockTrailTransactionProof
  StockControlSwapProof StockSplitCleanupProof StockControlAppendProof StockControlPushProof StockTrailDecisionProof
  StockWatchLookupProof StockLratClearProof.

Open Scope Z_scope.

Definition stock_split_padding_ctor_name cls := Nscoped cls (Nctor []).
Definition stock_split_padding_ctor cls :=
  Build_Ctor cls [] CC_C Ar_Definite exception_spec.NoThrow
    (Some (CompilerProvided ([], Sseq []))).
Definition stock_split_ctor_cap_init := Ecast (Cnull2ptr stock_level_pointer) Enull.
Definition stock_split_ctor_pad_init cls :=
  Econstructor (stock_split_padding_ctor_name cls) [] (Tnamed cls).
Definition stock_split_ctor_alloc_init := Evar "__a" stock_level_allocator_ref.
Definition stock_split_ctor_members :=
  let indirect field := InitIndirect [(Nfirst_child "__cap_", stock_split_buffer_cap_class)] (field_name.Id field) in
  [Build_Initializer (indirect "__cap_"%pstring) stock_split_ctor_cap_init;
   Build_Initializer (indirect "__padding1_84_"%pstring) (stock_split_ctor_pad_init stock_split_pointer_padding_class);
   Build_Initializer (indirect "__alloc_"%pstring) stock_split_ctor_alloc_init;
   Build_Initializer (indirect "__padding2_84_"%pstring) (stock_split_ctor_pad_init stock_split_allocator_padding_class)].
Definition stock_split_ctor_ast :=
  Build_Ctor stock_split_buffer_class [("__cap", Tulong); ("__start", Tulong); ("__a", stock_level_allocator_ref)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (stock_split_ctor_members, Sseq stock_split_ctor_statements))).

Lemma stock_split_ctor_in_tu :
  stock_decision_tu.(symbols) !! stock_split_buffer_ctor_name = Some (Oconstructor stock_split_ctor_ast).
Proof. vm_compute. reflexivity. Qed.

Lemma stock_split_pointer_padding_ctor_in_tu :
  stock_decision_tu.(symbols) !! stock_split_padding_ctor_name stock_split_pointer_padding_class =
    Some (Oconstructor (stock_split_padding_ctor stock_split_pointer_padding_class)).
Proof. vm_compute. reflexivity. Qed.

Lemma stock_split_allocator_padding_ctor_in_tu :
  stock_decision_tu.(symbols) !! stock_split_padding_ctor_name stock_split_allocator_padding_class =
    Some (Oconstructor (stock_split_padding_ctor stock_split_allocator_padding_class)).
Proof. vm_compute. reflexivity. Qed.

Section Padding.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_split_padding_ctor_in tu cls (object : ptr) (Q : ptr -> epred) :
    tu.(types) !! cls = Some (Gstruct (stock_split_padding_layout cls)) ->
    denoteModule tu ** object |-> tblockR (Tnamed cls) 1$m **
    (Forall rp : ptr, object |-> structR cls 1$m -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_ctor tu (stock_split_padding_ctor cls) [object] Q.
  Proof.
    intros Hlayout. iIntros "(#Hmod & HB & HQ)".
    iDestruct (observe [| tu ⊧ σ |] with "Hmod") as %Hmodel.
    iApply wp_ctor_intro. unfold stock_split_padding_ctor. cbn. rewrite Hlayout. cbn.
    iFrame "HB". iNext. iIntros "_". unfold wp_init_identity.
    rewrite (stock_level_identity_empty_in tu _ _ false [] Hmodel Hlayout eq_refl eq_refl)
      (stock_level_identity_empty_in tu _ _ true [cls] Hmodel Hlayout eq_refl eq_refl) !_at_emp.
    iSplitR; [done|]. iIntros "_ HO". iApply wp_seq. iApply wp_block_nil.
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn_void /Kreturn_void_inner /=.
    iNext. iIntros (rp) "HR". iApply ("HQ" with "HO HR").
  Qed.

  Local Lemma wp_stock_split_padding_init_in tu ρ cls (object : ptr) K :
    tu.(types) !! cls = Some (Gstruct (stock_split_padding_layout cls)) ->
    tu.(symbols) !! stock_split_padding_ctor_name cls =
      Some (Oconstructor (stock_split_padding_ctor cls)) ->
    denoteModule tu **
    (object |-> structR cls 1$m -* K)
    |-- wp_initialize tu ρ (Tnamed cls) object (stock_split_ctor_pad_init cls)
      (fun ft => interp tu ft K).
  Proof.
    intros Hlayout Hsymbol. iIntros "(#Hmod & HK)".
    iDestruct (observe [| tu ⊧ σ |] with "Hmod") as %Hmodel.
    iApply wp_initialize_intro. cbn [qual_norm]. unfold stock_split_ctor_pad_init.
    iApply wp_init_constructor; [reflexivity|]. unfold wp_args, type_of_ctor. rewrite Hsymbol. cbn. iNext. iIntros "HB".
    iDestruct (denoteModule_denoteSymbol _ _ _ Hsymbol with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_split_padding_ctor c_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (ctor_at_ok tu Hmodel (stock_split_padding_ctor cls)
      (_global (stock_split_padding_ctor_name cls)) with "Hcode") as "Hcall".
    iApply "Hcall". iApply (wp_stock_split_padding_ctor_in tu with "[$Hmod $HB HK]"); [exact Hlayout|].
    iIntros (rp) "HO Hret". iApply interp_intro_id. iFrame "Hret".
    iApply (ft_nop_id tu). iApply ("HK" with "HO").
  Qed.
End Padding.

Section Members.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_split_null_init ρ (slot : ptr) K :
    (slot |-> primR stock_level_pointer 1$m (Vptr nullptr) -* K)
    |-- wp_initialize stock_decision_tu ρ stock_level_pointer slot stock_split_ctor_cap_init
      (fun ft => interp stock_decision_tu ft K).
  Proof.
    iIntros "HK". iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    unfold stock_split_ctor_cap_init. iApply wp_operand_cast_null; [reflexivity|].
    unfold wp_discard. cbn [valcat_of type_of is_value_type]. iApply wp_null.
    iIntros "HP". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HP".
    iApply interp_intro_id. iApply ("HK" with "HP").
  Qed.

  Local Lemma wp_stock_split_allocator_init ρ (slot arg allocator : ptr) K :
    _local ρ "__a" = arg ->
    let A := (arg |-> primR stock_level_allocator_ref 1$m (Vref allocator))%I in
    A ** (A -* slot |-> primR stock_level_allocator_ref 1$m (Vref allocator) -* K)
    |-- wp_initialize stock_decision_tu ρ stock_level_allocator_ref slot stock_split_ctor_alloc_init
      (fun ft => interp stock_decision_tu ft K).
  Proof.
    intros Hlocal A. iIntros "[HA HK]".
    unfold stock_split_ctor_alloc_init. iApply wp_initialize_intro. cbn [qual_norm].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_var. rewrite Hlocal.
    unfold stock_level_allocator_ref. cbn [read_decl erase_qualifiers].
    iExists allocator. iSplit.
    - iExists (cQp.mk false 1). iFrame "HA".
    - iIntros "HP". iApply interp_intro_id.
      iApply ("HK" with "HA HP").
  Qed.

  Local Lemma stock_split_uninit_any (slot : ptr) :
    slot |-> uninitR stock_level_pointer 1$m |-- slot |-> anyR stock_level_pointer 1$m.
  Proof. apply _at_mono, uninitR_anyR. Qed.

  Theorem wp_stock_split_members ρ (split arg allocator : ptr) Q :
    _local ρ "__a" = arg ->
    let R := stock_split_allocatorR split allocator 1 1 1 in
    let A := (arg |-> primR stock_level_allocator_ref 1$m (Vref allocator))%I in
    let F := (stock_split_field_ptr split "__first_" |-> anyR stock_level_pointer 1$m)%I in
    let B := (stock_split_field_ptr split "__begin_" |-> anyR stock_level_pointer 1$m)%I in
    let E := (stock_split_field_ptr split "__end_" |-> anyR stock_level_pointer 1$m)%I in
    let C := (stock_split_cap_ptr split |-> anyR stock_level_pointer 1$m)%I in
    let Padding := stock_split_paddingR (stock_split_cap_record_ptr split) in
    denoteModule stock_decision_tu ** A **
    (A -* R -* F -* B -* E -* C -* Padding -* Q)
    |-- wp_struct_initializer_list stock_decision_tu stock_split_buffer_layout ρ
      stock_split_buffer_class split stock_split_ctor_members Q.
  Proof.
    intros Hlocal R A F B E C Padding. iIntros "(#Hmod & HA & HK)".
    iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
    pose proof (sub_module_preserves_gstruct _ _ _ _ (genv_compat_submodule _ _ Hmodel)
      stock_split_cap_layout_in_tu) as Hlayout.
    unfold wp_struct_initializer_list. cbn.
    iIntros "_". unfold wp_init_identity at 1.
    rewrite (stock_level_identity_empty _ _ false [] Hmodel stock_split_buffer_layout_in_tu eq_refl eq_refl)
      (stock_level_identity_empty _ _ true [stock_split_buffer_class] Hmodel stock_split_buffer_layout_in_tu eq_refl eq_refl)
      !_at_emp.
    iSplitR; [done|]. iIntros "_".
    assert (Hfirst : bool_decide (field_name.Id "__first_" = Nfirst_child "__cap_") = false) by reflexivity.
    assert (Hbegin : bool_decide (field_name.Id "__begin_" = Nfirst_child "__cap_") = false) by reflexivity.
    assert (Hend : bool_decide (field_name.Id "__end_" = Nfirst_child "__cap_") = false) by reflexivity.
    assert (Hcap : bool_decide (Nfirst_child "__cap_" = Nfirst_child "__cap_") = true)
      by (apply bool_decide_eq_true_2; reflexivity).
    rewrite !Hfirst !Hbegin !Hend !Hcap. cbn.
    default_initialize_unfold. iIntros "HF". iModIntro. iApply interp_intro_id.
    iIntros "HB". iModIntro. iApply interp_intro_id.
    iIntros "HE". iModIntro. iApply interp_intro_id.
    unfold wpi_indirect_member. cbn. rewrite Hlayout. cbn.
    iIntros "_". unfold wp_init_identity.
    rewrite (stock_level_identity_empty _ _ false [] Hmodel stock_split_cap_layout_in_tu eq_refl eq_refl)
      (stock_level_identity_empty _ _ true [stock_split_buffer_cap_class] Hmodel stock_split_cap_layout_in_tu eq_refl eq_refl)
      !_at_emp.
    iSplitR; [done|]. iIntros "_".
    iApply wp_stock_split_null_init. iIntros "HC".
    iApply (wp_stock_split_padding_init_in stock_decision_tu with "[$Hmod HA HF HB HE HC HK]");
      [exact stock_split_pointer_padding_in_tu|exact stock_split_pointer_padding_ctor_in_tu|].
    iIntros "HP1".
    iApply (wp_stock_split_allocator_init with "[$HA HF HB HE HC HP1 HK]"); [exact Hlocal|].
    iIntros "HA HR".
    iApply (wp_stock_split_padding_init_in stock_decision_tu with "[$Hmod HA HF HB HE HC HP1 HR HK]");
      [exact stock_split_allocator_padding_in_tu|exact stock_split_allocator_padding_ctor_in_tu|].
    iIntros "HP2 HCap HOuter".
    iDestruct (stock_split_uninit_any with "HF") as "HF".
    iDestruct (stock_split_uninit_any with "HB") as "HB".
    iDestruct (stock_split_uninit_any with "HE") as "HE".
    iEval (rewrite primR_anyR) in "HC".
    iApply ("HK" with "HA [$HOuter $HCap $HR] HF HB HE HC [$HP1 $HP2]").
  Qed.
End Members.

Section PositiveConstructor.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_split_positive_ctor (split allocator cap_arg start_arg alloc_arg : ptr)
      start count (Before : mpred) (Allocated : ptr -> mpred) (Q : ptr -> epred) :
    size_of σ stock_level_type = Some 16%N -> align_of stock_level_type = Some 4%N ->
    0 <= start < count -> count <= stock_level_max_size ->
    stock_level_consteval_false ->
    let Memory buffer := (Allocated buffer ** valid_ptr (buffer .[ stock_level_type ! start ]) **
      valid_ptr (buffer .[ stock_level_type ! count ]))%I in
    stock_level_new_success (count * 16) Before Memory ->
    let N := (cap_arg |-> primR Tulong 1$m (Vint count))%I in
    let S := (start_arg |-> primR Tulong 1$m (Vint start))%I in
    let A := (alloc_arg |-> primR stock_level_allocator_ref 1$m (Vref allocator))%I in
    let Padding := stock_split_paddingR (stock_split_cap_record_ptr split) in
    reference_to stock_allocate_at_least_type (_global stock_allocate_at_least_name) **
    stock_level_runtime_symbols allocator ** split |-> tblockR stock_split_buffer_type 1$m **
    N ** S ** A ** Before **
    (Forall (buffer rp : ptr), N -* S -* A -* stock_split_contentsR split allocator buffer 1 1 1 start count -*
      Padding -* Memory buffer -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_ctor stock_decision_tu stock_split_ctor_ast [split; cap_arg; start_arg; alloc_arg] Q.
  Proof.
    intros Hsize Halign Hbounds Hcount Hruntime Memory Hnew N S A Padding.
    iIntros "(#Halloc & #Hsymbols & Hstorage & HN & HS & HA & HBefore & HQ)".
    iPoseProof "Hsymbols" as "Hsym". iDestruct "Hsym" as "(_ & #Hmod & _ & _)".
    iApply wp_ctor_intro. unfold stock_split_ctor_ast. cbn. iFrame "Hstorage". iNext.
    iApply (wp_stock_split_members with "[$Hmod $HA HN HS HBefore HQ]"); [reflexivity|].
    iIntros "HA HR HF HB HE HC HPads". iApply wp_seq.
    iApply (wp_stock_split_positive_body_from_runtime_builtins _ split allocator cap_arg start_arg 1 1 1 start count
      Before Allocated with "[$Halloc $HR $HN $HS $HF $HB $HE $HC $Hsymbols $HBefore HA HPads HQ]");
      [reflexivity|reflexivity|reflexivity|exact Hsize|exact Halign|exact Hbounds|exact Hcount|exact Hruntime|exact Hnew|].
    iIntros (buffer) "HContents HN HS HMemory".
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn_void /Kreturn_void_inner /=.
    iNext. iIntros (rp) "HR".
    iApply ("HQ" with "HN HS HA HContents HPads HMemory HR").
  Qed.
End PositiveConstructor.

Definition stock_control_slow_ast :=
  Build_Method stock_level_pointer stock_control_vector_class QM [("__args", stock_level_move_ref)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq (stock_control_split_decl :: stock_control_slow_after_init)))).

Lemma stock_control_slow_in_tu :
  stock_decision_tu.(symbols) !! stock_control_slow_name = Some (Omethod stock_control_slow_ast).
Proof. vm_compute. reflexivity. Qed.

Section FullSlowAppend.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_control_slow (vec source arg src : ptr)
      qo qc qlimit qarg q old_size qrel qmove qdestroy literal trail count min_trail
      (BeforeAlloc Old : mpred) (NewMemory Copied Released : ptr -> mpred) (Q : ptr -> epred) :
    size_of σ stock_level_type = Some 16%N -> align_of stock_level_type = Some 4%N ->
    0 <= old_size < stock_level_max_size ->
    stock_level_consteval_false ->
    let new_capacity := stock_control_slow_recommended old_size in
    let storage dest := dest .[ stock_level_type ! old_size ] in
    let finish dest := dest .[ stock_level_type ! (old_size + 1) ] in
    let cap dest := dest .[ stock_level_type ! new_capacity ] in
    let Allocated dest := ([| storage dest <> nullptr |] ** valid_ptr dest ** valid_ptr (finish dest) **
      storage dest |-> blockR 16 1$m ** storage dest |-> alignedR 4 ** NewMemory dest)%I in
    stock_level_new_success (new_capacity * 16) BeforeAlloc
      (fun dest => (Allocated dest ** valid_ptr (storage dest) ** valid_ptr (cap dest))%I) ->
    (forall dest, stock_level_memcpy_success dest source (16 * old_size) (Old ** NewMemory dest)%I (Copied dest)) ->
    (source <> nullptr -> 0 < old_size <= stock_level_max_size /\
      forall dest, stock_level_delete_success source (Copied dest) (Released dest)) ->
    let State := stock_control_slow_stateR vec source qo 1 1 qc 1 qlimit old_size in
    let Alloc := stock_control_allocator_ptr vec in
    let V := (vec |-> structR stock_control_vector_class qo$m)%I in
    let C := (stock_control_capacity_address vec |-> structR stock_control_capacity_class qc$m)%I in
    let SrcRef := (arg |-> primR stock_level_reference qarg$m (Vref src))%I in
    let Src := stock_level_moveR src q literal trail count min_trail in
    let Traits := stock_level_relocate_traitsR qrel qmove qdestroy in
    let Final dest := if bool_decide (source <> nullptr) then Released dest else Copied dest in
    State ** reference_to stock_allocate_at_least_type (_global stock_allocate_at_least_name) **
    stock_level_runtime_symbols Alloc ** stock_control_annotation_symbols **
    stock_control_swap_relocate_symbols ** stock_scalar_swap_entry SwapLevelPointer **
    stock_control_construct_symbols ** stock_split_deallocate_symbols **
    BeforeAlloc ** Old ** SrcRef ** Src ** Traits **
    (Forall (dest object rp : ptr), V -* C -*
      stock_control_swap_boundsR stock_control_swap_vector_slot vec dest (finish dest) (cap dest) -*
      stock_long_limitR qlimit -* Traits -* Final dest -* SrcRef -* Src -*
      reference_to stock_level_type (storage dest) -*
      stock_level_constructedR (storage dest) object literal trail count min_trail -*
      rp |-> primR stock_level_pointer 1$m (Vptr (finish dest)) -* Q rp)
    |-- wp_method stock_decision_tu stock_control_slow_ast [vec; arg] Q.
  Proof.
    intros Hsize Halign Hold Hruntime new_capacity storage finish cap Allocated Hnew Hcopy Hrelease.
    intros State Alloc V C SrcRef Src Traits Final.
    pose proof (stock_control_slow_recommended_bounds old_size Hold) as Hcapacity.
    assert (Hpos : 0 <= old_size < new_capacity) by (fold new_capacity in Hcapacity; lia).
    assert (Hmax : new_capacity <= stock_level_max_size) by exact (proj2 Hcapacity).
    assert (Holdcap : 0 <= old_size <= 9223372036854775807) by (unfold stock_level_max_size in Hold; lia).
    set (Frame := (reference_to stock_allocate_at_least_type (_global stock_allocate_at_least_name) **
      stock_level_runtime_symbols Alloc ** BeforeAlloc)%I).
    set (Prepared := fun split => (Exists dest : ptr,
      stock_split_contentsR split Alloc dest 1 1 1 old_size new_capacity **
      stock_split_paddingR (stock_split_cap_record_ptr split) ** Allocated dest)%I).
    iIntros "(HState & #HallocCall & #HallocSym & #Hann & #Hrel & #Hswap & #Hconstruct & #Hdelete &
      HBefore & HOld & HsrcRef & HSrc & HT & HQ)".
    iAssert Frame with "[HBefore]" as "HFrame".
    { unfold Frame. iSplitR "HBefore"; [iExact "HallocCall"|].
      iSplitR "HBefore"; [iExact "HallocSym"|iExact "HBefore"]. }
    iApply wp_method_intro. unfold stock_control_slow_ast. cbn. iNext. iApply wp_seq.
    iApply (wp_stock_control_split_decl _ vec source qo 1 1 qc 1 qlimit old_size
      stock_split_ctor_ast _ Frame Prepared with "[$HState $HFrame HOld HsrcRef HSrc HT HQ]");
      [reflexivity|exact Hsize|exact Hold|exact stock_split_ctor_in_tu|reflexivity|reflexivity| |].
    - intros split pa pb pc K. iIntros "(Hraw & HState & [#HallocCall [#HallocSym HBefore]] & Hpa & Hpb & Hpc & HK)".
      iApply (wp_stock_split_positive_ctor split Alloc pa pb pc old_size new_capacity BeforeAlloc Allocated
        with "[$HallocCall $HallocSym $Hraw $Hpa $Hpb $Hpc $HBefore HState HK]");
        [exact Hsize|exact Halign|exact Hpos|exact Hmax|exact Hruntime|exact Hnew|].
      iIntros (dest rp) "Hpa Hpb Hpc HContents HPadding (HAllocated & _ & _) HRet".
      iApply ("HK" with "HState Hpa Hpb Hpc [HContents HPadding HAllocated] HRet").
      unfold Prepared. iExists dest. iFrame.
    - iIntros (split) "HState HP". iDestruct "HP" as (dest) "(HContents & HPadding & (%Hnon & #Hdest & #Hfinish & Hraw & Haligned & HNew))".
      iAssert (reference_to stock_level_type (storage dest)) with "[Hraw Haligned]" as "#Hslot".
      { iApply stock_control_raw_slot_ref; [exact Halign|]. iFrame. }
      iDestruct "HState" as "(#Hmod & #Hrecommend & HV & HVb & HVe & HCap & HLimit)".
      iDestruct "Hrecommend" as "(_ & _ & _ & #Hallocator)".
      iDestruct "HContents" as "((HS & HSC & HRef) & HF & HSb & HSe & HSc)".
      set (Input := stock_control_slow_swap_inputR vec split source dest dest qo qc 1 1
        old_size old_size old_size new_capacity qrel qmove qdestroy (Old ** NewMemory dest)%I).
      iAssert Input with "[HV HVb HVe HCap HT HOld HNew HS HSC HSb HSe HSc HF]" as "HInput".
      { unfold Input, stock_control_slow_swap_inputR, stock_control_annotation_extentR,
          stock_libcpp_vector_extentR, indexed_bufferR.
        iSplitR; [iExact "Hmod"|].
        iSplitR; [iExact "Hann"|].
        iSplitR; [iExact "Hrel"|].
        iSplitR; [iExact "Hswap"|].
        rewrite _at_sep _at_offsetR. iFrame "#∗". }
      iApply (wp_stock_control_slow_after_init _ vec split source dest arg src qo qc qarg q
        old_size old_size new_capacity qrel qmove qdestroy literal trail count min_trail
        (Old ** NewMemory dest)%I (Copied dest) (Released dest)
        with "[$HInput $Hconstruct $Hdelete $HRef $HPadding $HsrcRef $HSrc $Hfinish $Hraw $Haligned HLimit HQ]");
        [reflexivity|reflexivity|reflexivity|reflexivity|exact Hsize|exact Halign|exact Hold|exact Holdcap|
         lia|exact Hnon|exact Hruntime|apply Hcopy| |].
      { intros Hnonempty. destruct (Hrelease Hnonempty) as [Hrange Hdel]. split; [exact Hrange|apply Hdel]. }
      iIntros (object rp) "HV HC HBounds HT HFinal HSrcRef HSrc HObject HRet".
      rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
      iNext. iApply ("HQ" with "HV HC HBounds HLimit HT HFinal HSrcRef HSrc Hslot HObject HRet").
  Qed.
End FullSlowAppend.

Section SlowAppendCall.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_control_slow_call ρ (vec arg src : ptr) qo qarg
      (P : mpred) (Result : ptr -> mpred) K :
    _this ρ = vec -> _local ρ "__args" = arg ->
    let V := (vec |-> structR stock_control_vector_class qo$m)%I in
    let Ref (p : ptr) (q : Qp) := (p |-> primR stock_level_reference q$m (Vref src))%I in
    (forall pa Q, V ** Ref pa 1%Qp ** P **
      (Forall (finish rp : ptr), Ref pa 1%Qp -* Result finish -*
        rp |-> primR stock_level_pointer 1$m (Vptr finish) -* Q rp)
      |-- wp_method stock_decision_tu stock_control_slow_ast [vec; pa] Q) ->
    denoteModule stock_decision_tu **
    reference_to stock_control_forward_type (_global stock_control_forward_name) **
    V ** Ref arg qarg ** P **
    (Forall (finish : ptr) ft, [| ft_nop stock_decision_tu ft |] -*
      Ref arg qarg -* Result finish -* K (Vptr finish) ft)
    |-- wp_operand stock_decision_tu ρ (stock_control_append_call "__emplace_back_slow_path" stock_level_pointer) K.
  Proof.
    intros Hthis Harg V Ref Hslow.
    iIntros "(#Hmod & #Hforward & HV & HA & HP & HK)".
    unfold stock_control_append_call. iApply wp_operand_member_call; [reflexivity|]. unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    unfold stock_control_this.
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_control_vector_class vec qo false
      with "[$HV HA HP HK]"); [exact Hthis|].
    iIntros "HV". iIntros (pre post e Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post e; simpl.
    iIntros (pa). iApply wp_initialize_intro. cbn [qual_norm]. iApply wp_glval_xval; [reflexivity|].
    iApply (wp_stock_level_forward with "[$Hmod $Hforward $HA HV HP HK]"); [exact Harg|].
    iIntros (ft Hft) "HA Hpa". unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_decision_tu stock_control_slow_name stock_control_slow_ast
      stock_control_vector_class stock_level_pointer [stock_level_move_ref] [vec; pa]
      with "[$Hmod HV Hpa HP HA HK]"); [exact stock_control_slow_in_tu|reflexivity|eexists; reflexivity|].
    iApply (Hslow with "[$HV $Hpa $HP HA HK]").
    iIntros (finish rp) "Hpa HResult Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_decision_tu
        (zip_with (fun '(ty, _) p => (ty, p)) [(stock_level_move_ref, stock_control_forward)] [pa])) =
      (FreeTemps.delete None stock_level_move_ref pa >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (unfold Ref; rewrite primR_anyR) in "Hpa". iFrame "Hpa".
    iApply interp_intro_id. rewrite operand_receive.unlock. iExists (Vptr finish).
    iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hret". iFrame "Hret".
    change (is_trivially_destructible stock_decision_tu (Trv_ref (Tnamed stock_level_class))) with true.
    iApply ("HK" with "[] HA HResult").
    iPureIntro. repeat apply ft_nop_seq; first [exact Hft|apply ft_nop_id].
  Qed.

  Local Lemma wp_stock_control_grow_cursor ρ (pend last : ptr) (P : mpred) (Result : ptr -> mpred) (K : Kpred) :
    _local ρ "__end" = pend ->
    (forall Ke, P **
      (Forall (finish : ptr) ft, [| ft_nop stock_decision_tu ft |] -* Result finish -* Ke (Vptr finish) ft)
      |-- wp_operand stock_decision_tu ρ
        (stock_control_append_call "__emplace_back_slow_path" stock_level_pointer) Ke) ->
    stock_control_cursorR pend last ** P **
    (Forall finish : ptr, stock_control_cursorR pend finish -* Result finish -* K Normal)
    |-- wp stock_decision_tu ρ stock_control_append_grow K.
  Proof.
    intros Hlocal Hslow. iIntros "(Hcursor & HP & HK)".
    unfold stock_control_append_grow. iApply wp_seq.
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of is_bf_glvalue].
    iApply wp_lval_assign.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver /=. unfold WPE.Mseq.
    iApply (Hslow with "[$HP Hcursor HK]"). iIntros (finish ft Hft) "HResult".
    iApply wp_lval_var. rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to stock_level_pointer pend) with "Hcursor") as "#Href".
    iSplitR; [iExact "Href"|].
    iEval (unfold stock_control_cursorR; rewrite primR_anyR) in "Hcursor". iFrame "Hcursor".
    iIntros "Hcursor". iEval (rewrite tptsto_fuzzyR_intro tptsto_fuzzyR_Vxxx_primR //) in "Hcursor".
    iApply (ft_nop_seq _ _ _ (ft_nop_id stock_decision_tu) Hft).
    iApply wp_block_fupd_mono. iApply wp_block_nil.
    iApply ("HK" with "Hcursor HResult").
  Qed.
End SlowAppendCall.

Section EmplaceGrowth.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_control_emplace_grow (vec source arg src : ptr)
      qo qc qlimit qarg q old_size qrel qmove qdestroy literal trail count min_trail
      (BeforeAlloc Old : mpred) (NewMemory Copied Released : ptr -> mpred) (Q : ptr -> epred) :
    size_of σ stock_level_type = Some 16%N -> align_of stock_level_type = Some 4%N ->
    0 <= old_size < stock_level_max_size ->
    stock_level_consteval_false ->
    let new_capacity := stock_control_slow_recommended old_size in
    let storage dest := dest .[ stock_level_type ! old_size ] in
    let finish dest := dest .[ stock_level_type ! (old_size + 1) ] in
    let cap dest := dest .[ stock_level_type ! new_capacity ] in
    let Allocated dest := ([| storage dest <> nullptr |] ** valid_ptr dest ** valid_ptr (finish dest) **
      storage dest |-> blockR 16 1$m ** storage dest |-> alignedR 4 ** NewMemory dest)%I in
    stock_level_new_success (new_capacity * 16) BeforeAlloc
      (fun dest => (Allocated dest ** valid_ptr (storage dest) ** valid_ptr (cap dest))%I) ->
    (forall dest, stock_level_memcpy_success dest source (16 * old_size) (Old ** NewMemory dest)%I (Copied dest)) ->
    (source <> nullptr -> 0 < old_size <= stock_level_max_size /\
      forall dest, stock_level_delete_success source (Copied dest) (Released dest)) ->
    let State := stock_control_slow_stateR vec source qo 1 1 qc 1 qlimit old_size in
    let Alloc := stock_control_allocator_ptr vec in
    let V := (vec |-> structR stock_control_vector_class qo$m)%I in
    let SrcRef := (arg |-> primR stock_level_reference qarg$m (Vref src))%I in
    let Src := stock_level_moveR src q literal trail count min_trail in
    let Traits := stock_level_relocate_traitsR qrel qmove qdestroy in
    let Final dest := if bool_decide (source <> nullptr) then Released dest else Copied dest in
    State ** reference_to stock_allocate_at_least_type (_global stock_allocate_at_least_name) **
    stock_level_runtime_symbols Alloc ** stock_control_annotation_symbols **
    stock_control_swap_relocate_symbols ** stock_scalar_swap_entry SwapLevelPointer **
    stock_control_construct_symbols ** stock_split_deallocate_symbols **
    BeforeAlloc ** Old ** SrcRef ** Src ** Traits **
    (Forall (dest object rp : ptr), V -* stock_control_endR vec (finish dest) 1 -*
      stock_control_beginR vec dest 1 -* stock_control_capacityR vec (cap dest) qc 1 -*
      stock_long_limitR qlimit -* Traits -* Final dest -* SrcRef -* Src -*
      stock_level_constructedR (storage dest) object literal trail count min_trail -*
      rp |-> primR (Tref stock_level_type) 1$m (Vref (storage dest)) -* Q rp)
    |-- wp_method stock_decision_tu stock_control_emplace_ast [vec; arg] Q.
  Proof.
    intros Hsize Halign Hold Hruntime new_capacity storage finish cap Allocated Hnew Hcopy Hrelease.
    intros State Alloc V SrcRef Src Traits Final.
    assert (Hsz : is_Some (size_of σ stock_level_type)) by (rewrite Hsize; eexists; reflexivity).
    set (Last := storage source).
    set (End := stock_control_endR vec Last 1).
    set (Cap := stock_control_capacityR vec Last qc 1).
    set (Symbols := (denoteModule stock_decision_tu ** stock_control_recommend_symbols vec **
      reference_to stock_allocate_at_least_type (_global stock_allocate_at_least_name) **
      stock_level_runtime_symbols Alloc ** stock_control_annotation_symbols **
      stock_control_swap_relocate_symbols ** stock_scalar_swap_entry SwapLevelPointer **
      stock_control_construct_symbols ** stock_split_deallocate_symbols)%I).
    set (P := (Symbols ** stock_control_beginR vec source 1 ** stock_long_limitR qlimit **
      BeforeAlloc ** Old ** Src ** Traits)%I).
    set (Resource dest object := (stock_control_beginR vec dest 1 ** stock_control_capacityR vec (cap dest) qc 1 **
      stock_long_limitR qlimit ** Traits ** Final dest ** Src **
      stock_level_constructedR (storage dest) object literal trail count min_trail)%I).
    set (After slot := (Exists (dest object : ptr), [| slot = storage dest |] **
      SrcRef ** Resource dest object)%I).
    set (CalleeResult last := (Exists (dest object : ptr), [| last = finish dest |] **
      V ** stock_control_endR vec last 1 ** reference_to stock_level_type (storage dest) ** Resource dest object)%I).
    iIntros "((#Hmod & #Hrecommend & HV & HB & HE & HC & HL) & #HallocCall & #Halloc & #Hann & #Hrel &
      #Hswap & #Hconstruct & #Hdelete & HBefore & HOld & HA & HSrc & HT & HQ)".
    iDestruct "HC" as "[HC HBound]".
    iDestruct (observe (has_type (Vptr Last) stock_level_pointer) with "HBound") as "#Htyped".
    iDestruct (has_type_ptr_valid with "Htyped") as "#Hvalid".
    iAssert Cap with "[$HC $HBound]" as "HC".
    iAssert (ptr_ord_comparable Last Last N.ltb false) with "[]" as "#Hcmp".
    { unfold Last, storage. iApply (ptr_ord_comparable_off_off _ _ source); [reflexivity|reflexivity| |iFrame "#"].
      intros va1 va2 H1 H2. rewrite H1 in H2. injection H2 as <-. apply N.ltb_irrefl. }
    iAssert Symbols with "[]" as "#HSymbols".
    { unfold Symbols. iSplitR; [iExact "Hmod"|]. iSplitR; [iExact "Hrecommend"|].
      iSplitR; [iExact "HallocCall"|]. iSplitR; [iExact "Halloc"|].
      iSplitR; [iExact "Hann"|]. iSplitR; [iExact "Hrel"|]. iSplitR; [iExact "Hswap"|].
      iSplitR; [iExact "Hconstruct"|iExact "Hdelete"]. }
    iAssert P with "[HB HL HBefore HOld HSrc HT]" as "HP".
    { unfold P. iSplitR; [iExact "HSymbols"|iFrame]. }
    iApply (wp_stock_control_emplace vec arg Last Last qo qc 1 false (SrcRef ** P)%I After Q
      with "[$Hcmp $HV $HC $HE $HA $HP HQ]"); [exact Hsz| |].
    - intros ρ pend K Hthis Harg Hend. iIntros "(HV & HC & HE & HCursor & [HA HP] & HK)".
      iApply (wp_stock_control_grow_cursor ρ pend Last (V ** Cap ** End ** SrcRef ** P)%I
        (fun last => (SrcRef ** CalleeResult last)%I)
        with "[$HCursor $HV $HC $HE $HA $HP HK]"); [exact Hend| |].
      + intros Ke. iIntros "((HV & HC & HE & HA & HP) & HK)".
        iDestruct "HP" as "[#HSymbols HP]".
        iPoseProof "HSymbols" as "HSymbolsCopy".
        iDestruct "HSymbolsCopy" as "(#Hmod2 & _ & _ & _ & _ & _ & _ & #HConstruct2 & _)".
        iAssert P with "[HP]" as "HP".
        { unfold P. iSplitR; [iExact "HSymbols"|iExact "HP"]. }
        iDestruct "HConstruct2" as "(_ & _ & _ & #Hforward)".
        iApply (wp_stock_control_slow_call ρ vec arg src qo qarg (Cap ** End ** P)%I CalleeResult
          with "[$HV $HA $HC $HE HP HK]"); [exact Hthis|exact Harg| |].
        * intros pa Qslow. iIntros "(HV & Hpa & (HC & HE & HP) & HK)".
          iDestruct "HP" as "((#Hmod3 & #Hrecommend3 & #HallocCall3 & #Halloc3 & #Hann3 & #Hrel3 &
            #Hswap3 & #Hconstruct3 & #Hdelete3) & HB & HL & HBefore & HOld & HSrc & HT)".
          iAssert State with "[HV HB HE HC HL]" as "HState".
          { unfold State, stock_control_slow_stateR. iSplitR; [iExact "Hmod3"|].
            iSplitR; [iExact "Hrecommend3"|]. iFrame. }
          iApply (wp_stock_control_slow vec source pa src qo qc qlimit 1 q old_size qrel qmove qdestroy
            literal trail count min_trail BeforeAlloc Old NewMemory Copied Released
            with "[$HState $HBefore $HOld $Hpa $HSrc $HT HK]");
            [exact Hsize|exact Halign|exact Hold|exact Hruntime|exact Hnew|exact Hcopy|exact Hrelease|].
          iSplitR; [iExact "HallocCall3"|]. iSplitR; [iExact "Halloc3"|].
          iSplitR; [iExact "Hann3"|]. iSplitR; [iExact "Hrel3"|]. iSplitR; [iExact "Hswap3"|].
          iSplitR; [iExact "Hconstruct3"|]. iSplitR; [iExact "Hdelete3"|].
          iIntros (dest object rp) "HV HC (HB & HE & HCap) HL HT HFinal Hpa HSrc #Hslot HEntry HRet".
          iApply ("HK" with "Hpa [HV HC HB HE HCap HL HT HFinal HSrc HEntry] HRet").
          unfold CalleeResult, Resource. iExists dest, object. iSplitR; [done|]. iFrame "Hslot".
          iFrame.
        * iSplitR; [iExact "Hmod2"|]. iSplitR; [iExact "Hforward"|].
          iSplitL "HP"; [iExact "HP"|].
          iIntros (last ft Hft) "HA HR". iApply ("HK" with "[%] [$HA $HR]"). exact Hft.
      + iIntros (last) "HCursor [HA HR]".
        iDestruct "HR" as (dest object ->) "(HV & HE & #Hslot & HResource)".
        iApply "HK". unfold stock_control_branch_state.
        iExists dest, (finish dest), old_size. iFrame "HV HE HCursor Hslot".
        unfold After. iExists dest, object. iFrame. done.
    - iIntros (slot new_end rp Heq) "HV HE HA HRet".
      iDestruct "HA" as (dest object ->) "(HA & HB & HC & HL & HT & HFinal & HSrc & HEntry)".
      assert (Hend : new_end = finish dest) by (rewrite Heq /storage /finish o_sub_sub; reflexivity).
      iEval (rewrite Hend) in "HE".
      iApply ("HQ" $! dest object rp with "HV HE HB HC HL HT HFinal HA HSrc HEntry HRet").
  Qed.
End EmplaceGrowth.

Section PushGrowth.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_control_push_grow (vec source arg src : ptr)
      qo qc qlimit qarg q old_size qrel qmove qdestroy literal trail count min_trail
      (BeforeAlloc Old : mpred) (NewMemory Copied Released : ptr -> mpred) (Q : ptr -> epred) :
    size_of σ stock_level_type = Some 16%N -> align_of stock_level_type = Some 4%N ->
    0 <= old_size < stock_level_max_size ->
    stock_level_consteval_false ->
    let new_capacity := stock_control_slow_recommended old_size in
    let storage dest := dest .[ stock_level_type ! old_size ] in
    let finish dest := dest .[ stock_level_type ! (old_size + 1) ] in
    let cap dest := dest .[ stock_level_type ! new_capacity ] in
    let Allocated dest := ([| storage dest <> nullptr |] ** valid_ptr dest ** valid_ptr (finish dest) **
      storage dest |-> blockR 16 1$m ** storage dest |-> alignedR 4 ** NewMemory dest)%I in
    stock_level_new_success (new_capacity * 16) BeforeAlloc
      (fun dest => (Allocated dest ** valid_ptr (storage dest) ** valid_ptr (cap dest))%I) ->
    (forall dest, stock_level_memcpy_success dest source (16 * old_size) (Old ** NewMemory dest)%I (Copied dest)) ->
    (source <> nullptr -> 0 < old_size <= stock_level_max_size /\
      forall dest, stock_level_delete_success source (Copied dest) (Released dest)) ->
    let State := stock_control_slow_stateR vec source qo 1 1 qc 1 qlimit old_size in
    let Alloc := stock_control_allocator_ptr vec in
    let V := (vec |-> structR stock_control_vector_class qo$m)%I in
    let SrcRef := (arg |-> primR stock_level_reference qarg$m (Vref src))%I in
    let Src := stock_level_moveR src q literal trail count min_trail in
    let Traits := stock_level_relocate_traitsR qrel qmove qdestroy in
    let Final dest := if bool_decide (source <> nullptr) then Released dest else Copied dest in
    reference_to stock_control_move_type (_global stock_control_move_name) **
    State ** reference_to stock_allocate_at_least_type (_global stock_allocate_at_least_name) **
    stock_level_runtime_symbols Alloc ** stock_control_annotation_symbols **
    stock_control_swap_relocate_symbols ** stock_scalar_swap_entry SwapLevelPointer **
    stock_control_construct_symbols ** stock_split_deallocate_symbols **
    BeforeAlloc ** Old ** SrcRef ** Src ** Traits **
    (Forall (dest object rp : ptr), V -* stock_control_endR vec (finish dest) 1 -*
      stock_control_beginR vec dest 1 -* stock_control_capacityR vec (cap dest) qc 1 -*
      stock_long_limitR qlimit -* Traits -* Final dest -* SrcRef -* Src -*
      stock_level_constructedR (storage dest) object literal trail count min_trail -*
      rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_decision_tu stock_control_push_ast [vec; arg] Q.
  Proof.
    intros Hsize Halign Hold Hruntime new_capacity storage finish cap Allocated Hnew Hcopy Hrelease.
    intros State Alloc V SrcRef Src Traits Final.
    set (P := (denoteModule stock_decision_tu ** stock_control_recommend_symbols vec **
      stock_control_beginR vec source 1 ** stock_control_endR vec (storage source) 1 **
      stock_control_capacityR vec (storage source) qc 1 ** stock_long_limitR qlimit **
      reference_to stock_allocate_at_least_type (_global stock_allocate_at_least_name) **
      stock_level_runtime_symbols Alloc ** stock_control_annotation_symbols **
      stock_control_swap_relocate_symbols ** stock_scalar_swap_entry SwapLevelPointer **
      stock_control_construct_symbols ** stock_split_deallocate_symbols ** BeforeAlloc ** Old ** Src ** Traits)%I).
    set (R := (Exists (dest object : ptr), V ** stock_control_endR vec (finish dest) 1 **
      stock_control_beginR vec dest 1 ** stock_control_capacityR vec (cap dest) qc 1 **
      stock_long_limitR qlimit ** Traits ** Final dest ** Src **
      stock_level_constructedR (storage dest) object literal trail count min_trail)%I).
    iIntros "(#Hmove & (#Hmod & #Hrecommend & HV & HB & HE & HC & HL) & #HallocCall & #Halloc & #Hann & #Hrel &
      #Hswap & #Hconstruct & #Hdelete & HBefore & HOld & HA & HSrc & HT & HQ)".
    iAssert P with "[HB HE HC HL HBefore HOld HSrc HT]" as "HP".
    { unfold P. iSplitR; [iExact "Hmod"|]. iSplitR; [iExact "Hrecommend"|].
      iFrame "HB HE HC HL". iSplitR; [iExact "HallocCall"|]. iSplitR; [iExact "Halloc"|].
      iSplitR; [iExact "Hann"|]. iSplitR; [iExact "Hrel"|]. iSplitR; [iExact "Hswap"|].
      iSplitR; [iExact "Hconstruct"|]. iFrame "Hdelete HBefore HOld HSrc HT". }
    iApply (wp_stock_control_push_emplace vec arg src qo qarg P R Q with "[$HV $HA HP HQ]").
    - intros pa U. iIntros "(HV & Hpa & (#Hmod & #Hrec & HB & HE & HC & HL & #Hcall & #Halloc &
        #Hann & #Hrel & #Hswap & #Hconstruct & #Hdelete & HBefore & HOld & HSrc & HT) & HK)".
      iAssert State with "[HV HB HE HC HL]" as "HState".
      { unfold State, stock_control_slow_stateR. iSplitR; [iExact "Hmod"|].
        iSplitR; [iExact "Hrec"|]. iFrame. }
      iApply (wp_stock_control_emplace_grow vec source pa src qo qc qlimit 1 q old_size qrel qmove qdestroy
        literal trail count min_trail BeforeAlloc Old NewMemory Copied Released
        with "[$HState $HBefore $HOld $Hpa $HSrc $HT HK]");
        [exact Hsize|exact Halign|exact Hold|exact Hruntime|exact Hnew|exact Hcopy|exact Hrelease|].
      iSplitR; [iExact "Hcall"|]. iSplitR; [iExact "Halloc"|].
      iSplitR; [iExact "Hann"|]. iSplitR; [iExact "Hrel"|]. iSplitR; [iExact "Hswap"|].
      iSplitR; [iExact "Hconstruct"|]. iSplitR; [iExact "Hdelete"|].
      iIntros (dest object rp) "HV HE HB HC HL HT HFinal Hpa HSrc HEntry HRet".
      iApply ("HK" $! (storage dest) rp with "Hpa [HV HE HB HC HL HT HFinal HSrc HEntry] HRet").
      unfold R. iExists dest, object. iFrame.
    - iSplitR; [iExact "Hmod"|]. iSplitR; [iExact "Hmove"|].
      iSplitL "HP"; [iExact "HP"|].
      iIntros (rp) "HA HR Hret".
      iDestruct "HR" as (dest object) "(HV & HE & HB & HC & HL & HT & HFinal & HSrc & HEntry)".
      iApply ("HQ" $! dest object rp with "HV HE HB HC HL HT HFinal HA HSrc HEntry Hret").
  Qed.
End PushGrowth.

Section GrowingTrailLevel.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_new_trail_level_grow (solver plit trail_buffer source : ptr)
      qsolver qs qb qe qo qc qlimit level literal trail_size old_size qrel qmove qdestroy
      (BeforeAlloc Old : mpred) (NewMemory Copied Released : ptr -> mpred) (Q : ptr -> epred) :
    0 <= level < 2147483647 -> is_Some (size_of σ Tint) -> 0 <= trail_size <= 2147483647 ->
    size_of σ stock_level_type = Some 16%N -> align_of stock_level_type = Some 4%N ->
    0 <= old_size < stock_level_max_size ->
    stock_level_consteval_false ->
    let new_capacity := stock_control_slow_recommended old_size in
    let storage dest := dest .[ stock_level_type ! old_size ] in
    let finish dest := dest .[ stock_level_type ! (old_size + 1) ] in
    let cap dest := dest .[ stock_level_type ! new_capacity ] in
    let Allocated dest := ([| storage dest <> nullptr |] ** valid_ptr dest ** valid_ptr (finish dest) **
      storage dest |-> blockR 16 1$m ** storage dest |-> alignedR 4 ** NewMemory dest)%I in
    stock_level_new_success (new_capacity * 16) BeforeAlloc
      (fun dest => (Allocated dest ** valid_ptr (storage dest) ** valid_ptr (cap dest))%I) ->
    (forall dest, stock_level_memcpy_success dest source (16 * old_size) (Old ** NewMemory dest)%I (Copied dest)) ->
    (source <> nullptr -> 0 < old_size <= stock_level_max_size /\
      forall dest, stock_level_delete_success source (Copied dest) (Released dest)) ->
    let vec := stock_trail_control_address solver in
    let Solver := (solver |-> structR stock_internal_class qsolver$m)%I in
    let Trail := stock_trail_extentR solver trail_buffer qs qb qe trail_size in
    let Lit := (plit |-> primR Tint 1$m (Vint literal))%I in
    let State := stock_control_slow_stateR vec source qo 1 1 qc 1 qlimit old_size in
    let Alloc := stock_control_allocator_ptr vec in
    let V := (vec |-> structR stock_control_vector_class qo$m)%I in
    let Traits := stock_level_relocate_traitsR qrel qmove qdestroy in
    let Final dest := if bool_decide (source <> nullptr) then Released dest else Copied dest in
    Solver ** stock_trail_levelR solver level ** Trail ** Lit **
    reference_to stock_control_move_type (_global stock_control_move_name) **
    State ** reference_to stock_allocate_at_least_type (_global stock_allocate_at_least_name) **
    stock_level_runtime_symbols Alloc ** stock_control_annotation_symbols **
    stock_control_swap_relocate_symbols ** stock_scalar_swap_entry SwapLevelPointer **
    stock_control_construct_symbols ** stock_split_deallocate_symbols **
    BeforeAlloc ** Old ** Traits **
    (Forall (dest object rp : ptr), Solver -* stock_trail_levelR solver (level + 1) -* Trail -* Lit -*
      V -* stock_control_endR vec (finish dest) 1 -*
      stock_control_beginR vec dest 1 -* stock_control_capacityR vec (cap dest) qc 1 -*
      stock_long_limitR qlimit -* Traits -* Final dest -*
      stock_level_constructedR (storage dest) object literal trail_size 0 2147483647 -*
      rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_decision_tu stock_new_trail_level_ast [solver; plit] Q.
  Proof.
    intros Hlevel Htsize Htrail Hsize Halign Hold Hruntime new_capacity storage finish cap Allocated Hnew Hcopy Hrelease.
    intros vec Solver Trail Lit State Alloc V Traits Final.
    set (P := (denoteModule stock_decision_tu ** stock_control_recommend_symbols vec **
      stock_control_beginR vec source 1 ** stock_control_endR vec (storage source) 1 **
      stock_control_capacityR vec (storage source) qc 1 ** stock_long_limitR qlimit **
      reference_to stock_control_move_type (_global stock_control_move_name) **
      reference_to stock_allocate_at_least_type (_global stock_allocate_at_least_name) **
      stock_level_runtime_symbols Alloc ** stock_control_annotation_symbols **
      stock_control_swap_relocate_symbols ** stock_scalar_swap_entry SwapLevelPointer **
      stock_control_construct_symbols ** stock_split_deallocate_symbols ** BeforeAlloc ** Old ** Traits)%I).
    set (R := (Exists (dest object : ptr), V ** stock_control_endR vec (finish dest) 1 **
      stock_control_beginR vec dest 1 ** stock_control_capacityR vec (cap dest) qc 1 **
      stock_long_limitR qlimit ** Traits ** Final dest **
      stock_level_constructedR (storage dest) object literal trail_size 0 2147483647)%I).
    iIntros "(HO & HLevel & HTrail & HLit & #Hmove &
      (#Hmod & #Hrecommend & HV & HB & HE & HC & HL) & #HallocCall & #Halloc & #Hann & #Hrel &
      #Hswap & #Hconstruct & #Hdelete & HBefore & HOld & HT & HQ)".
    iAssert P with "[HB HE HC HL HBefore HOld HT]" as "HP".
    { unfold P. iSplitR; [iExact "Hmod"|]. iSplitR; [iExact "Hrecommend"|].
      iFrame "HB HE HC HL Hmove". iSplitR; [iExact "HallocCall"|]. iSplitR; [iExact "Halloc"|].
      iSplitR; [iExact "Hann"|]. iSplitR; [iExact "Hrel"|]. iSplitR; [iExact "Hswap"|].
      iSplitR; [iExact "Hconstruct"|]. iFrame "Hdelete HBefore HOld HT". }
    iApply (wp_stock_new_trail_level_native solver plit trail_buffer qsolver qs qb qe qo level literal trail_size P R Q
      with "[$HO $HLevel $HTrail $HLit $HV HP HQ]"); [exact Hlevel|exact Htsize|exact Htrail| |].
    - intros pa src Qpush. iIntros "(HV & Hpa & Hsrc &
        (#Hmod & #Hrec & HB & HE & HC & HL & #Hmove & #Hcall & #Halloc &
         #Hann & #Hrel & #Hswap & #Hconstruct & #Hdelete & HBefore & HOld & HT) & HK)".
      iAssert State with "[HV HB HE HC HL]" as "HState".
      { unfold State, stock_control_slow_stateR. iSplitR; [iExact "Hmod"|].
        iSplitR; [iExact "Hrec"|]. iFrame. }
      iApply (wp_stock_control_push_grow vec source pa src qo qc qlimit 1 1 old_size qrel qmove qdestroy
        literal trail_size 0 2147483647 BeforeAlloc Old NewMemory Copied Released
        with "[$HState $HBefore $HOld $Hpa $Hsrc $HT HK]");
        [exact Hsize|exact Halign|exact Hold|exact Hruntime|exact Hnew|exact Hcopy|exact Hrelease|].
      iSplitR; [iExact "Hmove"|]. iSplitR; [iExact "Hcall"|]. iSplitR; [iExact "Halloc"|].
      iSplitR; [iExact "Hann"|]. iSplitR; [iExact "Hrel"|]. iSplitR; [iExact "Hswap"|].
      iSplitR; [iExact "Hconstruct"|]. iSplitR; [iExact "Hdelete"|].
      iIntros (dest object rp) "HV HE HB HC HL HT HFinal Hpa Hsrc HEntry HRet".
      iApply ("HK" with "Hpa Hsrc [HV HE HB HC HL HT HFinal HEntry] HRet").
      unfold R. iExists dest, object. iFrame.
    - iSplitR; [iExact "Hmod"|]. iSplitL "HP"; [iExact "HP"|].
      iIntros (rp) "HO HLevel HTrail HLit HR HRet".
      iDestruct "HR" as (dest object) "(HV & HE & HB & HC & HL & HT & HFinal & HEntry)".
      iApply ("HQ" with "HO HLevel HTrail HLit HV HE HB HC HL HT HFinal HEntry HRet").
  Qed.
End GrowingTrailLevel.

Section GrowingDecisionLevel.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_search_assume_decision_grow (solver plit trail_buffer source reason : ptr)
      qsolver qp qf qr qs qb qe qo qc qlimit level literal trail_size old_size qrel qmove qdestroy
      (BeforeAlloc Old After : mpred) (NewMemory Copied Released : ptr -> mpred) (Q : ptr -> epred) :
    0 <= level < 2147483647 -> is_Some (size_of σ Tint) -> 0 <= trail_size <= 2147483647 ->
    size_of σ stock_level_type = Some 16%N -> align_of stock_level_type = Some 4%N ->
    0 <= old_size < stock_level_max_size ->
    stock_level_consteval_false ->
    let new_capacity := stock_control_slow_recommended old_size in
    let storage dest := dest .[ stock_level_type ! old_size ] in
    let finish dest := dest .[ stock_level_type ! (old_size + 1) ] in
    let cap dest := dest .[ stock_level_type ! new_capacity ] in
    let Allocated dest := ([| storage dest <> nullptr |] ** valid_ptr dest ** valid_ptr (finish dest) **
      storage dest |-> blockR 16 1$m ** storage dest |-> alignedR 4 ** NewMemory dest)%I in
    stock_level_new_success (new_capacity * 16) BeforeAlloc
      (fun dest => (Allocated dest ** valid_ptr (storage dest) ** valid_ptr (cap dest))%I) ->
    (forall dest, stock_level_memcpy_success dest source (16 * old_size) (Old ** NewMemory dest)%I (Copied dest)) ->
    (source <> nullptr -> 0 < old_size <= stock_level_max_size /\
      forall dest, stock_level_delete_success source (Copied dest) (Released dest)) ->
    let vec := stock_trail_control_address solver in
    let Solver := (solver |-> structR stock_internal_class qsolver$m)%I in
    let Trail := stock_trail_extentR solver trail_buffer qs qb qe trail_size in
    let Lit := (plit |-> primR Tint 1$m (Vint literal))%I in
    let State := stock_control_slow_stateR vec source qo 1 1 qc 1 qlimit old_size in
    let Alloc := stock_control_allocator_ptr vec in
    let V := (vec |-> structR stock_control_vector_class qo$m)%I in
    let Traits := stock_level_relocate_traitsR qrel qmove qdestroy in
    let Final dest := if bool_decide (source <> nullptr) then Released dest else Copied dest in
    let Before := (stock_trail_levelR solver level ** Trail **
      reference_to stock_control_move_type (_global stock_control_move_name) **
      State ** reference_to stock_allocate_at_least_type (_global stock_allocate_at_least_name) **
      stock_level_runtime_symbols Alloc ** stock_control_annotation_symbols **
      stock_control_swap_relocate_symbols ** stock_scalar_swap_entry SwapLevelPointer **
      stock_control_construct_symbols ** stock_split_deallocate_symbols ** BeforeAlloc ** Old ** Traits)%I in
    let Opened := (Exists (dest object : ptr), Trail ** V ** stock_control_endR vec (finish dest) 1 **
      stock_control_beginR vec dest 1 ** stock_control_capacityR vec (cap dest) qc 1 **
      stock_long_limitR qlimit ** Traits ** Final dest **
      stock_level_constructedR (storage dest) object literal trail_size 0 2147483647)%I in
    let Proxy := stock_mode_proxyR solver qp in
    let F := stock_external_disabledR solver qf in
    let Reason := stock_decision_reasonR qr reason in
    stock_decision_assignment_suffix solver qsolver qp qr (level + 1) literal reason Opened After ->
    denoteModule stock_decision_tu ** denoteModule stock_external_tu ** denoteModule stock_propagation_tu **
    Lit ** Solver ** Proxy ** F ** Reason ** Before **
    (Forall rp : ptr, Lit -* Solver -* Proxy -* F -* Reason -* stock_trail_levelR solver (level + 1) -* After -*
      rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_propagation_tu stock_search_assume_ast [solver; plit] Q.
  Proof.
    intros Hlevel Htsize Htrail Hsize Halign Hold Hruntime new_capacity storage finish cap Allocated Hnew Hcopy Hrelease.
    intros vec Solver Trail Lit State Alloc V Traits Final Before Opened Proxy F Reason Hassign.
    apply (wp_stock_search_assume_decision_without_external solver plit qsolver qp qf qr
      (level + 1) literal reason Before Opened After Q); [|exact Hassign].
    intros arg Qlevel.
    iIntros "(HO & HI & (HL & HV & Hmove & Hstate & Hcall & Halloc & Hann & Hrel &
      Hswap & Hconstruct & Hdelete & HBefore & HOld & HT) & HK)".
    iApply (wp_stock_new_trail_level_grow solver arg trail_buffer source qsolver qs qb qe qo qc qlimit
      level literal trail_size old_size qrel qmove qdestroy BeforeAlloc Old NewMemory Copied Released Qlevel
      with "[$HO $HL $HV $HI $Hmove Hstate Hcall Halloc Hann Hrel
             Hswap Hconstruct Hdelete HBefore HOld HT HK]");
      [exact Hlevel|exact Htsize|exact Htrail|exact Hsize|exact Halign|exact Hold|exact Hruntime|
       exact Hnew|exact Hcopy|exact Hrelease|].
    iSplitL "Hstate"; [iExact "Hstate"|]. iSplitL "Hcall"; [iExact "Hcall"|].
    iSplitL "Halloc"; [iExact "Halloc"|]. iSplitL "Hann"; [iExact "Hann"|].
    iSplitL "Hrel"; [iExact "Hrel"|]. iSplitL "Hswap"; [iExact "Hswap"|].
    iSplitL "Hconstruct"; [iExact "Hconstruct"|]. iSplitL "Hdelete"; [iExact "Hdelete"|].
    iFrame "HBefore HOld HT".
    iIntros (dest object rp) "HO HL HV HI HC HE HB HCap HLimit HT HFinal HEntry HRet".
    iApply ("HK" with "HO HI [HL HV HC HE HB HCap HLimit HT HFinal HEntry] HRet").
    iFrame "HL". unfold Opened. iExists dest, object. iFrame.
  Qed.
End GrowingDecisionLevel.

Definition stock_trail_split_ctor_cap_init := Ecast (Cnull2ptr stock_trail_int_pointer) Enull.
Definition stock_trail_split_ctor_alloc_init := Evar "__a" stock_trail_allocator_ref.
Definition stock_trail_split_ctor_members :=
  let indirect field := InitIndirect [(Nfirst_child "__cap_", stock_trail_split_buffer_cap_class)] (field_name.Id field) in
  [Build_Initializer (indirect "__cap_"%pstring) stock_trail_split_ctor_cap_init;
   Build_Initializer (indirect "__padding1_84_"%pstring) (stock_split_ctor_pad_init stock_trail_split_pointer_padding_class);
   Build_Initializer (indirect "__alloc_"%pstring) stock_trail_split_ctor_alloc_init;
   Build_Initializer (indirect "__padding2_84_"%pstring) (stock_split_ctor_pad_init stock_trail_split_allocator_padding_class)].
Definition stock_trail_split_ctor_ast :=
  Build_Ctor stock_trail_split_buffer_class [("__cap", Tulong); ("__start", Tulong); ("__a", stock_trail_allocator_ref)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (stock_trail_split_ctor_members, Sseq stock_trail_split_ctor_statements))).

Lemma stock_trail_split_ctor_in_tu :
  stock_propagation_tu.(symbols) !! stock_trail_split_buffer_ctor_name = Some (Oconstructor stock_trail_split_ctor_ast).
Proof. vm_compute. reflexivity. Qed.

Lemma stock_trail_split_pointer_padding_ctor_in_tu :
  stock_propagation_tu.(symbols) !! stock_split_padding_ctor_name stock_trail_split_pointer_padding_class =
    Some (Oconstructor (stock_split_padding_ctor stock_trail_split_pointer_padding_class)).
Proof. vm_compute. reflexivity. Qed.

Lemma stock_trail_split_allocator_padding_ctor_in_tu :
  stock_propagation_tu.(symbols) !! stock_split_padding_ctor_name stock_trail_split_allocator_padding_class =
    Some (Oconstructor (stock_split_padding_ctor stock_trail_split_allocator_padding_class)).
Proof. vm_compute. reflexivity. Qed.

Section TrailMembers.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_trail_split_null_init ρ (slot : ptr) K :
    (slot |-> primR stock_trail_int_pointer 1$m (Vptr nullptr) -* K)
    |-- wp_initialize stock_propagation_tu ρ stock_trail_int_pointer slot stock_trail_split_ctor_cap_init
      (fun ft => interp stock_propagation_tu ft K).
  Proof.
    iIntros "HK". iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    unfold stock_trail_split_ctor_cap_init. iApply wp_operand_cast_null; [reflexivity|].
    unfold wp_discard. cbn [valcat_of type_of is_value_type]. iApply wp_null.
    iIntros "HP". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HP".
    iApply interp_intro_id. iApply ("HK" with "HP").
  Qed.

  Local Lemma wp_stock_trail_split_allocator_init ρ (slot arg allocator : ptr) K :
    _local ρ "__a" = arg ->
    let A := (arg |-> primR stock_trail_allocator_ref 1$m (Vref allocator))%I in
    A ** (A -* slot |-> primR stock_trail_allocator_ref 1$m (Vref allocator) -* K)
    |-- wp_initialize stock_propagation_tu ρ stock_trail_allocator_ref slot stock_trail_split_ctor_alloc_init
      (fun ft => interp stock_propagation_tu ft K).
  Proof.
    intros Hlocal A. iIntros "[HA HK]".
    unfold stock_trail_split_ctor_alloc_init. iApply wp_initialize_intro. cbn [qual_norm].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_var. rewrite Hlocal.
    unfold stock_trail_allocator_ref. cbn [read_decl erase_qualifiers].
    iExists allocator. iSplit.
    - iExists (cQp.mk false 1). iFrame "HA".
    - iIntros "HP". iApply interp_intro_id.
      iApply ("HK" with "HA HP").
  Qed.

  Local Lemma stock_trail_split_uninit_any (slot : ptr) :
    slot |-> uninitR stock_trail_int_pointer 1$m |-- slot |-> anyR stock_trail_int_pointer 1$m.
  Proof. apply _at_mono, uninitR_anyR. Qed.

  Theorem wp_stock_trail_split_members ρ (split arg allocator : ptr) Q :
    _local ρ "__a" = arg ->
    let R := stock_trail_split_allocatorR split allocator 1 1 1 in
    let A := (arg |-> primR stock_trail_allocator_ref 1$m (Vref allocator))%I in
    let F := (stock_trail_split_field_ptr split "__first_" |-> anyR stock_trail_int_pointer 1$m)%I in
    let B := (stock_trail_split_field_ptr split "__begin_" |-> anyR stock_trail_int_pointer 1$m)%I in
    let E := (stock_trail_split_field_ptr split "__end_" |-> anyR stock_trail_int_pointer 1$m)%I in
    let C := (stock_trail_split_cap_ptr split |-> anyR stock_trail_int_pointer 1$m)%I in
    let Padding := stock_trail_split_paddingR (stock_trail_split_cap_record_ptr split) in
    denoteModule stock_propagation_tu ** A **
    (A -* R -* F -* B -* E -* C -* Padding -* Q)
    |-- wp_struct_initializer_list stock_propagation_tu stock_trail_split_buffer_layout ρ
      stock_trail_split_buffer_class split stock_trail_split_ctor_members Q.
  Proof.
    intros Hlocal R A F B E C Padding. iIntros "(#Hmod & HA & HK)".
    iDestruct (observe [| stock_propagation_tu ⊧ σ |] with "Hmod") as %Hmodel.
    pose proof (sub_module_preserves_gstruct _ _ _ _ (genv_compat_submodule _ _ Hmodel)
      stock_trail_split_cap_layout_in_tu) as Hlayout.
    unfold wp_struct_initializer_list. cbn.
    iIntros "_". unfold wp_init_identity at 1.
    rewrite (stock_level_identity_empty_in stock_propagation_tu _ _ false [] Hmodel stock_trail_split_buffer_layout_in_tu eq_refl eq_refl)
      (stock_level_identity_empty_in stock_propagation_tu _ _ true [stock_trail_split_buffer_class] Hmodel stock_trail_split_buffer_layout_in_tu eq_refl eq_refl)
      !_at_emp.
    iSplitR; [done|]. iIntros "_".
    assert (Hfirst : bool_decide (field_name.Id "__first_" = Nfirst_child "__cap_") = false) by reflexivity.
    assert (Hbegin : bool_decide (field_name.Id "__begin_" = Nfirst_child "__cap_") = false) by reflexivity.
    assert (Hend : bool_decide (field_name.Id "__end_" = Nfirst_child "__cap_") = false) by reflexivity.
    assert (Hcap : bool_decide (Nfirst_child "__cap_" = Nfirst_child "__cap_") = true)
      by (apply bool_decide_eq_true_2; reflexivity).
    rewrite !Hfirst !Hbegin !Hend !Hcap. cbn.
    default_initialize_unfold. iIntros "HF". iModIntro. iApply interp_intro_id.
    iIntros "HB". iModIntro. iApply interp_intro_id.
    iIntros "HE". iModIntro. iApply interp_intro_id.
    unfold wpi_indirect_member. cbn. rewrite Hlayout. cbn.
    iIntros "_". unfold wp_init_identity.
    rewrite (stock_level_identity_empty_in stock_propagation_tu _ _ false [] Hmodel stock_trail_split_cap_layout_in_tu eq_refl eq_refl)
      (stock_level_identity_empty_in stock_propagation_tu _ _ true [stock_trail_split_buffer_cap_class] Hmodel stock_trail_split_cap_layout_in_tu eq_refl eq_refl)
      !_at_emp.
    iSplitR; [done|]. iIntros "_".
    iApply wp_stock_trail_split_null_init. iIntros "HC".
    iApply (wp_stock_split_padding_init_in stock_propagation_tu with "[$Hmod HA HF HB HE HC HK]");
      [exact stock_trail_split_pointer_padding_in_tu|exact stock_trail_split_pointer_padding_ctor_in_tu|].
    iIntros "HP1".
    iApply (wp_stock_trail_split_allocator_init with "[$HA HF HB HE HC HP1 HK]"); [exact Hlocal|].
    iIntros "HA HR".
    iApply (wp_stock_split_padding_init_in stock_propagation_tu with "[$Hmod HA HF HB HE HC HP1 HR HK]");
      [exact stock_trail_split_allocator_padding_in_tu|exact stock_trail_split_allocator_padding_ctor_in_tu|].
    iIntros "HP2 HCap HOuter".
    iDestruct (stock_trail_split_uninit_any with "HF") as "HF".
    iDestruct (stock_trail_split_uninit_any with "HB") as "HB".
    iDestruct (stock_trail_split_uninit_any with "HE") as "HE".
    iEval (rewrite primR_anyR) in "HC".
    iApply ("HK" with "HA [$HOuter $HCap $HR] HF HB HE HC [$HP1 $HP2]").
  Qed.
End TrailMembers.

Section PositiveTrailConstructor.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_trail_split_positive_ctor (split allocator cap_arg start_arg alloc_arg : ptr)
      start count (Before : mpred) (Allocated : ptr -> mpred) (Q : ptr -> epred) :
    size_of σ Tint = Some 4%N -> align_of Tint = Some 4%N ->
    0 <= start < count -> count <= stock_trail_max_size ->
    stock_trail_consteval_false ->
    let Memory buffer := (Allocated buffer ** valid_ptr (buffer .[ Tint ! start ]) **
      valid_ptr (buffer .[ Tint ! count ]))%I in
    stock_trail_new_success (count * 4) Before Memory ->
    let N := (cap_arg |-> primR Tulong 1$m (Vint count))%I in
    let S := (start_arg |-> primR Tulong 1$m (Vint start))%I in
    let A := (alloc_arg |-> primR stock_trail_allocator_ref 1$m (Vref allocator))%I in
    let Padding := stock_trail_split_paddingR (stock_trail_split_cap_record_ptr split) in
    reference_to stock_trail_allocate_at_least_type (_global stock_trail_allocate_at_least_name) **
    stock_trail_runtime_symbols allocator ** split |-> tblockR stock_trail_split_buffer_type 1$m **
    N ** S ** A ** Before **
    (Forall (buffer rp : ptr), N -* S -* A -* stock_trail_split_contentsR split allocator buffer 1 1 1 start count -*
      Padding -* Memory buffer -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_ctor stock_propagation_tu stock_trail_split_ctor_ast [split; cap_arg; start_arg; alloc_arg] Q.
  Proof.
    intros Hsize Halign Hbounds Hcount Hruntime Memory Hnew N S A Padding.
    iIntros "(#Halloc & #Hsymbols & Hstorage & HN & HS & HA & HBefore & HQ)".
    iPoseProof "Hsymbols" as "Hsym". iDestruct "Hsym" as "(_ & #Hmod & _ & _)".
    iApply wp_ctor_intro. unfold stock_trail_split_ctor_ast. cbn. iFrame "Hstorage". iNext.
    iApply (wp_stock_trail_split_members with "[$Hmod $HA HN HS HBefore HQ]"); [reflexivity|].
    iIntros "HA HR HF HB HE HC HPads". iApply wp_seq.
    iApply (wp_stock_trail_split_positive_body _ split allocator cap_arg start_arg 1 1 1 start count
      Before Allocated with "[$Halloc $HR $HN $HS $HF $HB $HE $HC $HBefore HA HPads HQ]");
      [reflexivity|reflexivity|reflexivity|exact Hsize|exact Halign|exact Hbounds|exact Hcount|exact Hruntime|exact Hnew|].
    iSplitR "HA HPads HQ"; [iExact "Hmod"|].
    iSplitR "HA HPads HQ"; [iExact "Hsymbols"|].
    iIntros (buffer) "HContents HN HS HMemory".
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn_void /Kreturn_void_inner /=.
    iNext. iIntros (rp) "HR".
    iApply ("HQ" with "HN HS HA HContents HPads HMemory HR").
  Qed.
End PositiveTrailConstructor.


Section NativeTrailSplitDeclaration.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** The declaration used by the integer trail's native slow append.
      The initialized buffer is live at the continuation, which owns
      its eventual scope cleanup. *)
  Theorem wp_stock_trail_native_split_decl ρ (vec old : ptr) qo qb qe qc qcap q count
      (Extra Before : mpred) (Allocated : ptr -> mpred) rest (K : Kpred) :
    _this ρ = vec -> size_of σ Tint = Some 4%N -> align_of Tint = Some 4%N ->
    0 <= count < stock_trail_max_size ->
    stock_trail_consteval_false ->
    let allocator := stock_trail_allocator_ptr vec in
    let capacity := stock_trail_recommended_capacity count in
    let Memory dest := (Allocated dest ** valid_ptr (dest .[ Tint ! count ]) **
      valid_ptr (dest .[ Tint ! capacity ]))%I in
    stock_trail_new_success (capacity * 4) Before Memory ->
    let State := stock_trail_slow_stateR vec old qo qb qe qc qcap count
      (stock_trail_recommend_symbols vec ** stock_long_limitR q ** Extra)%I in
    let Prepared split := (Exists dest : ptr,
      stock_trail_split_contentsR split allocator dest 1 1 1 count capacity **
      stock_trail_split_paddingR (stock_trail_split_cap_record_ptr split) ** Memory dest)%I in
    State ** reference_to stock_trail_allocate_at_least_type (_global stock_trail_allocate_at_least_name) **
    stock_trail_runtime_symbols allocator ** Before **
    (Forall split : ptr, State -* Prepared split -*
      wp_block stock_propagation_tu (Rbind "__v" split ρ) rest
        (Kfree stock_propagation_tu
          (FreeTemps.id >*> FreeTemps.delete (Some "__v"%pstring) stock_trail_split_buffer_type split)%free K))
    |-- wp_block stock_propagation_tu ρ (stock_trail_split_decl :: rest) K.
  Proof.
    intros Hthis Hsize Halign Hcount Hruntime allocator capacity Memory Hnew State Prepared.
    pose proof (stock_trail_recommended_capacity_bounds count Hcount) as Hcapacity.
    assert (Hpositive : 0 <= count < capacity) by (fold capacity in Hcapacity; lia).
    assert (Hmax : capacity <= stock_trail_max_size) by exact (proj2 Hcapacity).
    set (Frame := (reference_to stock_trail_allocate_at_least_type (_global stock_trail_allocate_at_least_name) **
      stock_trail_runtime_symbols allocator ** Before)%I).
    iIntros "(HState & #Halloc & #Hsym & HBefore & HK)".
    iAssert Frame with "[HBefore]" as "HFrame".
    { unfold Frame. iSplitR "HBefore"; [iExact "Halloc"|].
      iSplitR "HBefore"; [iExact "Hsym"|iExact "HBefore"]. }
    iApply (wp_stock_trail_split_decl ρ vec old qo qb qe qc qcap q count
      stock_trail_split_ctor_ast _ Extra Frame Prepared with "[$HState $HFrame $HK]");
      [exact Hthis|exact Hsize|exact Hcount|exact stock_trail_split_ctor_in_tu|reflexivity|reflexivity|].
    intros split pa pb pc Q.
    iIntros "(Hraw & HState & (#Halloc & #Hsym & HBefore) & Hpa & Hpb & Hpc & HQ)".
    iApply (wp_stock_trail_split_positive_ctor split allocator pa pb pc count capacity Before Allocated
      with "[$Halloc $Hsym $Hraw $Hpa $Hpb $Hpc $HBefore HState HQ]");
      [exact Hsize|exact Halign|exact Hpositive|exact Hmax|exact Hruntime|exact Hnew|].
    iIntros (dest rp) "Hpa Hpb Hpc HContents HPadding HMemory HRet".
    iApply ("HQ" with "HState Hpa Hpb Hpc [HContents HPadding HMemory] HRet").
    unfold Prepared. iExists dest. iFrame.
  Qed.
End NativeTrailSplitDeclaration.

Definition stock_trail_slow_ast :=
  Build_Method stock_trail_int_pointer stock_trail_vector_class QM [("__args", stock_trail_const_int_ref)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq (stock_trail_split_decl :: stock_trail_slow_after_init)))).

Lemma stock_trail_slow_in_tu :
  stock_propagation_tu.(symbols) !! stock_trail_slow_name = Some (Omethod stock_trail_slow_ast).
Proof. vm_compute. reflexivity. Qed.

Section FullNativeTrailSlowAppend.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_trail_slow (vec source arg src : ptr)
      qo qc qlimit q old_size qrel qmove qdestroy literal
      (BeforeAlloc Old : mpred) (NewMemory Copied Released : ptr -> mpred) (Q : ptr -> epred) :
    size_of σ Tint = Some 4%N -> align_of Tint = Some 4%N ->
    0 <= old_size < stock_trail_max_size ->
    stock_trail_consteval_false ->
    let new_capacity := stock_trail_recommended_capacity old_size in
    let storage dest := dest .[ Tint ! old_size ] in
    let finish dest := dest .[ Tint ! (old_size + 1) ] in
    let cap dest := dest .[ Tint ! new_capacity ] in
    let Allocated dest := ([| storage dest <> nullptr |] ** valid_ptr dest ** valid_ptr (finish dest) **
      storage dest |-> blockR 4 1$m ** storage dest |-> alignedR 4 ** NewMemory dest)%I in
    stock_trail_new_success (new_capacity * 4) BeforeAlloc
      (fun dest => (Allocated dest ** valid_ptr (storage dest) ** valid_ptr (cap dest))%I) ->
    (forall dest, stock_level_memcpy_success dest source (4 * old_size) (Old ** NewMemory dest)%I (Copied dest)) ->
    (source <> nullptr -> 0 < old_size <= stock_trail_max_size /\
      forall dest, stock_level_delete_success source (Copied dest) (Released dest)) ->
    let State := stock_trail_slow_stateR vec source qo 1 1 qc 1 old_size
      (stock_trail_recommend_symbols vec ** stock_long_limitR qlimit ** emp)%I in
    let Alloc := stock_trail_allocator_ptr vec in
    let V := (vec |-> structR stock_trail_vector_class qo$m)%I in
    let C := (stock_trail_capacity_address vec |-> structR stock_trail_capacity_class qc$m)%I in
    let SrcRef := stock_trail_argR arg src in
    let Src := (src |-> primR Tint q$m (Vint literal))%I in
    let Traits := stock_trail_relocate_traitsR qrel qmove qdestroy in
    let Final dest := if bool_decide (source <> nullptr) then Released dest else Copied dest in
    State ** reference_to stock_trail_allocate_at_least_type (_global stock_trail_allocate_at_least_name) **
    stock_trail_runtime_symbols Alloc ** stock_trail_annotation_symbols **
    stock_trail_swap_relocate_symbols ** stock_scalar_swap_entry SwapIntPointer **
    stock_trail_construct_symbols ** stock_trail_split_deallocate_symbols **
    BeforeAlloc ** Old ** SrcRef ** Src ** Traits **
    (Forall (dest object rp : ptr), V -* C -*
      stock_trail_swap_boundsR stock_trail_swap_vector_slot vec dest (finish dest) (cap dest) -*
      stock_long_limitR qlimit -* Traits -* Final dest -* SrcRef -* Src -*
      reference_to Tint (storage dest) -*
      stock_trail_constructedR (storage dest) object literal -*
      rp |-> primR stock_trail_int_pointer 1$m (Vptr (finish dest)) -* Q rp)
    |-- wp_method stock_propagation_tu stock_trail_slow_ast [vec; arg] Q.
  Proof.
    intros Hsize Halign Hold Hruntime new_capacity storage finish cap Allocated Hnew Hcopy Hrelease.
    intros State Alloc V C SrcRef Src Traits Final.
    pose proof (stock_trail_recommended_capacity_bounds old_size Hold) as Hcapacity.
    assert (Hpos : 0 <= old_size < new_capacity) by (fold new_capacity in Hcapacity; lia).
    assert (Hmax : new_capacity <= stock_trail_max_size) by exact (proj2 Hcapacity).
    assert (Holdcap : 0 <= old_size <= 9223372036854775807) by (unfold stock_trail_max_size in Hold; lia).
    iIntros "(HState & #HallocCall & #HallocSym & #Hann & #Hrel & #Hswap & #Hconstruct & #Hdelete &
      HBefore & HOld & HsrcRef & HSrc & HT & HQ)".
    iApply wp_method_intro. unfold stock_trail_slow_ast. cbn. iNext. iApply wp_seq.
    iApply (wp_stock_trail_native_split_decl _ vec source qo 1 1 qc 1 qlimit old_size
      emp BeforeAlloc Allocated with "[$HState $HallocCall $HallocSym $HBefore HOld HsrcRef HSrc HT HQ]");
      [reflexivity|exact Hsize|exact Halign|exact Hold|exact Hruntime|exact Hnew|].
    iIntros (split) "HState HP".
    iDestruct "HP" as (dest) "(HContents & HPadding & ((%Hnon & #Hdest & #Hfinish & Hraw & Haligned & HNew) & _ & _))".
    assert (Hobserve : Observe (reference_to Tint (storage dest)) (stock_trail_raw_slotR (storage dest))).
    { eapply observe_intro_persistent; [typeclasses eauto|apply stock_trail_raw_slot_ref, Halign]. }
    iAssert (stock_trail_raw_slotR (storage dest)) with "[$Hraw $Haligned]" as "Hslot".
    iDestruct (observe (reference_to Tint (storage dest)) with "Hslot") as "#HslotRef".
    iDestruct "Hslot" as "[Hraw Haligned]".
    iDestruct "HState" as "(#Hmod & HV & HVb & HVe & HCap & #Hrecommend & HLimit & _)".
    iDestruct "Hrecommend" as "(_ & _ & _ & #Hallocator)".
      iDestruct "HContents" as "((HS & HSC & HRef) & HF & HSb & HSe & HSc)".
      set (Input := stock_trail_slow_swap_inputR vec split source dest dest qo qc 1 1
        old_size old_size old_size new_capacity qrel qmove qdestroy (Old ** NewMemory dest)%I).
      iAssert Input with "[HV HVb HVe HCap HT HOld HNew HS HSC HSb HSe HSc HF]" as "HInput".
      { unfold Input, stock_trail_slow_swap_inputR, stock_trail_annotation_extentR,
          stock_libcpp_vector_extentR, indexed_bufferR.
        iSplitR; [iExact "Hmod"|].
        iSplitR; [iExact "Hann"|].
        iSplitR; [iExact "Hrel"|].
        iSplitR; [iExact "Hswap"|].
        rewrite _at_sep _at_offsetR. iFrame "#∗". }
      iApply (wp_stock_trail_slow_after_init _ vec split source dest arg src qo qc q
        old_size old_size new_capacity qrel qmove qdestroy literal
        (Old ** NewMemory dest)%I (Copied dest) (Released dest)
        with "[$HInput $Hconstruct $Hdelete $HRef $HPadding $HsrcRef $HSrc $Hfinish $Hraw $Haligned HLimit HQ]");
        [reflexivity|reflexivity|reflexivity|reflexivity|exact Hsize|exact Halign|exact Hold|exact Holdcap|
         lia|exact Hnon|exact Hruntime|apply Hcopy| |].
      { intros Hnonempty. destruct (Hrelease Hnonempty) as [Hrange Hdel]. split; [exact Hrange|apply Hdel]. }
      iIntros (object rp) "HV HC HBounds HT HFinal HSrcRef HSrc HObject HRet".
      rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
      iNext. iApply ("HQ" with "HV HC HBounds HLimit HT HFinal HSrcRef HSrc HslotRef HObject HRet").
  Qed.
End FullNativeTrailSlowAppend.

Definition stock_trail_emplace_slow_call :=
  stock_vector_member_call stock_trail_vector_this stock_trail_slow_name stock_trail_int_pointer
    [stock_trail_const_int_ref] [stock_trail_forward].

Definition stock_trail_emplace_grow_branch :=
  Sseq [Sexpr (Eassign (Evar "__end" stock_trail_int_pointer)
    stock_trail_emplace_slow_call stock_trail_int_pointer)].

Lemma stock_trail_emplace_grow_branch_in_tu :
  stock_trail_emplace_branch false = stock_trail_emplace_grow_branch.
Proof. vm_compute. reflexivity. Qed.

Section NativeTrailCursorCell.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Definition stock_trail_grow_cursorR (cursor value : ptr) :=
    (cursor |-> primR stock_trail_int_pointer 1$m (Vptr value))%I.
End NativeTrailCursorCell.

Section NativeTrailSlowAppendCall.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_trail_slow_call ρ (vec arg src : ptr) qo
      (P : mpred) (Result : ptr -> mpred) K :
    _this ρ = vec -> _local ρ "__args" = arg ->
    let V := (vec |-> structR stock_trail_vector_class qo$m)%I in
    let Ref (p : ptr) := stock_trail_argR p src in
    (forall pa Q, V ** Ref pa ** P **
      (Forall (finish rp : ptr), Ref pa -* Result finish -*
        rp |-> primR stock_trail_int_pointer 1$m (Vptr finish) -* Q rp)
      |-- wp_method stock_propagation_tu stock_trail_slow_ast [vec; pa] Q) ->
    denoteModule stock_propagation_tu **
    reference_to stock_trail_forward_type (_global stock_trail_forward_name) **
    V ** Ref arg ** P **
    (Forall (finish : ptr) ft, [| ft_nop stock_propagation_tu ft |] -*
      Ref arg -* Result finish -* K (Vptr finish) ft)
    |-- wp_operand stock_propagation_tu ρ (stock_trail_emplace_slow_call) K.
  Proof.
    intros Hthis Harg V Ref Hslow.
    iIntros "(#Hmod & #Hforward & HV & HA & HP & HK)".
    unfold stock_trail_emplace_slow_call, stock_vector_member_call. iApply wp_operand_member_call; [reflexivity|]. unfold wp_mcall.
    assert (Hver : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    unfold stock_trail_vector_this.
    iApply (wp_this_read_arrow stock_propagation_tu ρ stock_trail_vector_class vec qo false
      with "[$HV HA HP HK]"); [exact Hthis|].
    iIntros "HV". iIntros (pre post e Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post e; simpl.
    iIntros (pa). iApply wp_initialize_intro. cbn [qual_norm]. iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_trail_forward with "[$Hmod $Hforward $HA HV HP HK]"); [exact Harg|].
    iIntros (ft Hft) "HA Hpa". unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_propagation_tu stock_trail_slow_name stock_trail_slow_ast
      stock_trail_vector_class stock_trail_int_pointer [stock_trail_const_int_ref] [vec; pa]
      with "[$Hmod HV Hpa HP HA HK]"); [exact stock_trail_slow_in_tu|reflexivity|eexists; reflexivity|].
    iApply (Hslow with "[$HV $Hpa $HP HA HK]").
    iIntros (finish rp) "Hpa HResult Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_propagation_tu
        (zip_with (fun '(ty, _) p => (ty, p)) [(stock_trail_const_int_ref, stock_trail_forward)] [pa])) =
      (FreeTemps.delete None stock_trail_const_int_ref pa >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (unfold Ref, stock_trail_argR; rewrite primR_anyR) in "Hpa". iFrame "Hpa".
    iApply interp_intro_id. rewrite operand_receive.unlock. iExists (Vptr finish).
    iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hret". iFrame "Hret".
    change (is_trivially_destructible stock_propagation_tu stock_trail_const_int_ref) with true.
    iApply ("HK" with "[] HA HResult").
    iPureIntro. repeat apply ft_nop_seq; first [exact Hft|apply ft_nop_id].
  Qed.

  Local Lemma wp_stock_trail_grow_cursor ρ (pend last : ptr) (P : mpred) (Result : ptr -> mpred) (K : Kpred) :
    _local ρ "__end" = pend ->
    (forall Ke, P **
      (Forall (finish : ptr) ft, [| ft_nop stock_propagation_tu ft |] -* Result finish -* Ke (Vptr finish) ft)
      |-- wp_operand stock_propagation_tu ρ
        (stock_trail_emplace_slow_call) Ke) ->
    stock_trail_grow_cursorR pend last ** P **
    (Forall finish : ptr, stock_trail_grow_cursorR pend finish -* Result finish -* K Normal)
    |-- wp stock_propagation_tu ρ stock_trail_emplace_grow_branch K.
  Proof.
    intros Hlocal Hslow. iIntros "(Hcursor & HP & HK)".
    unfold stock_trail_emplace_grow_branch. iApply wp_seq.
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of is_bf_glvalue].
    iApply wp_lval_assign.
    assert (Hver : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver /=. unfold WPE.Mseq.
    iApply (Hslow with "[$HP Hcursor HK]"). iIntros (finish ft Hft) "HResult".
    iApply wp_lval_var. rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to stock_trail_int_pointer pend) with "Hcursor") as "#Href".
    iSplitR; [iExact "Href"|].
    iEval (unfold stock_trail_grow_cursorR; rewrite primR_anyR) in "Hcursor". iFrame "Hcursor".
    iIntros "Hcursor". iEval (rewrite tptsto_fuzzyR_intro tptsto_fuzzyR_Vxxx_primR //) in "Hcursor".
    iApply (ft_nop_seq _ _ _ (ft_nop_id stock_propagation_tu) Hft).
    iApply wp_block_fupd_mono. iApply wp_block_nil.
    iApply ("HK" with "Hcursor HResult").
  Qed.
End NativeTrailSlowAppendCall.

Section NativeIntegerEmplaceGrowth.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_trail_emplace_grow (vec source arg src : ptr)
      qo qc qlimit q old_size qrel qmove qdestroy literal
      (BeforeAlloc Old : mpred) (NewMemory Copied Released : ptr -> mpred) (Q : ptr -> epred) :
    size_of σ Tint = Some 4%N -> align_of Tint = Some 4%N ->
    0 <= old_size < stock_trail_max_size ->
    stock_trail_consteval_false ->
    let new_capacity := stock_trail_recommended_capacity old_size in
    let storage dest := dest .[ Tint ! old_size ] in
    let finish dest := dest .[ Tint ! (old_size + 1) ] in
    let cap dest := dest .[ Tint ! new_capacity ] in
    let Allocated dest := ([| storage dest <> nullptr |] ** valid_ptr dest ** valid_ptr (finish dest) **
      storage dest |-> blockR 4 1$m ** storage dest |-> alignedR 4 ** NewMemory dest)%I in
    stock_trail_new_success (new_capacity * 4) BeforeAlloc
      (fun dest => (Allocated dest ** valid_ptr (storage dest) ** valid_ptr (cap dest))%I) ->
    (forall dest, stock_level_memcpy_success dest source (4 * old_size) (Old ** NewMemory dest)%I (Copied dest)) ->
    (source <> nullptr -> 0 < old_size <= stock_trail_max_size /\
      forall dest, stock_level_delete_success source (Copied dest) (Released dest)) ->
    let State := stock_trail_slow_stateR vec source qo 1 1 qc 1 old_size
      (stock_trail_recommend_symbols vec ** stock_long_limitR qlimit ** emp)%I in
    let Alloc := stock_trail_allocator_ptr vec in
    let V := (vec |-> structR stock_trail_vector_class qo$m)%I in
    let SrcRef := stock_trail_argR arg src in
    let Src := (src |-> primR Tint q$m (Vint literal))%I in
    let Traits := stock_trail_relocate_traitsR qrel qmove qdestroy in
    let Final dest := if bool_decide (source <> nullptr) then Released dest else Copied dest in
    State ** reference_to stock_trail_allocate_at_least_type (_global stock_trail_allocate_at_least_name) **
    stock_trail_runtime_symbols Alloc ** stock_trail_annotation_symbols **
    stock_trail_swap_relocate_symbols ** stock_scalar_swap_entry SwapIntPointer **
    stock_trail_construct_symbols ** stock_trail_split_deallocate_symbols **
    BeforeAlloc ** Old ** SrcRef ** Src ** Traits **
    (Forall (dest object rp : ptr), V -* stock_trail_endR vec (finish dest) 1 -*
      stock_trail_beginR vec dest 1 -* stock_trail_capacityR vec (cap dest) qc 1 -*
      stock_long_limitR qlimit -* Traits -* Final dest -* SrcRef -* Src -*
      stock_trail_constructedR (storage dest) object literal -*
      rp |-> primR (Tref Tint) 1$m (Vref (storage dest)) -* Q rp)
    |-- wp_method stock_propagation_tu stock_trail_emplace_ast [vec; arg] Q.
  Proof.
    intros Hsize Halign Hold Hruntime new_capacity storage finish cap Allocated Hnew Hcopy Hrelease.
    intros State Alloc V SrcRef Src Traits Final.
    assert (Hsz : is_Some (size_of σ Tint)) by (rewrite Hsize; eexists; reflexivity).
    set (Last := storage source).
    set (End := stock_trail_endR vec Last 1).
    set (Cap := stock_trail_capacityR vec Last qc 1).
    set (Symbols := (denoteModule stock_propagation_tu ** stock_trail_recommend_symbols vec **
      reference_to stock_trail_allocate_at_least_type (_global stock_trail_allocate_at_least_name) **
      stock_trail_runtime_symbols Alloc ** stock_trail_annotation_symbols **
      stock_trail_swap_relocate_symbols ** stock_scalar_swap_entry SwapIntPointer **
      stock_trail_construct_symbols ** stock_trail_split_deallocate_symbols)%I).
    set (P := (Symbols ** stock_trail_beginR vec source 1 ** stock_long_limitR qlimit **
      BeforeAlloc ** Old ** Src ** Traits)%I).
    set (Resource dest object := (stock_trail_beginR vec dest 1 ** stock_trail_capacityR vec (cap dest) qc 1 **
      stock_long_limitR qlimit ** Traits ** Final dest ** Src **
      stock_trail_constructedR (storage dest) object literal)%I).
    set (CalleeResult last := (Exists (dest object : ptr), [| last = finish dest |] **
      V ** stock_trail_endR vec last 1 ** reference_to Tint (storage dest) ** Resource dest object)%I).
    iIntros "((#Hmod & HV & HB & HE & HC & #Hrecommend & HL & _) & #HallocCall & #Halloc & #Hann & #Hrel &
      #Hswap & #Hconstruct & #Hdelete & HBefore & HOld & HA & HSrc & HT & HQ)".
    iDestruct "HC" as "[HC HBound]".
    iDestruct (observe (has_type (Vptr Last) stock_trail_int_pointer) with "HBound") as "#Htyped".
    iDestruct (has_type_ptr_valid with "Htyped") as "#Hvalid".
    iAssert Cap with "[$HC $HBound]" as "HC".
    iAssert (ptr_ord_comparable Last Last N.ltb false) with "[]" as "#Hcmp".
    { unfold Last, storage. iApply (ptr_ord_comparable_off_off _ _ source); [reflexivity|reflexivity| |iFrame "#"].
      intros va1 va2 H1 H2. rewrite H1 in H2. injection H2 as <-. apply N.ltb_irrefl. }
    iAssert Symbols with "[]" as "#HSymbols".
    { unfold Symbols. iSplitR; [iExact "Hmod"|]. iSplitR; [iExact "Hrecommend"|].
      iSplitR; [iExact "HallocCall"|]. iSplitR; [iExact "Halloc"|].
      iSplitR; [iExact "Hann"|]. iSplitR; [iExact "Hrel"|]. iSplitR; [iExact "Hswap"|].
      iSplitR; [iExact "Hconstruct"|iExact "Hdelete"]. }
    iAssert P with "[HB HL HBefore HOld HSrc HT]" as "HP".
    { unfold P. iSplitR; [iExact "HSymbols"|iFrame]. }
    set (Done := (Forall (dest object rp : ptr), V -* stock_trail_endR vec (finish dest) 1 -*
      stock_trail_beginR vec dest 1 -* stock_trail_capacityR vec (cap dest) qc 1 -*
      stock_long_limitR qlimit -* Traits -* Final dest -* SrcRef -* Src -*
      stock_trail_constructedR (storage dest) object literal -*
      rp |-> primR (Tref Tint) 1$m (Vref (storage dest)) -* Q rp)%I).
    iApply (wp_stock_trail_emplace_at_capacity_guard vec arg src Last Last qo 1 qc 1 false
      (P ** Done)%I Q with "[$Hcmp $HV $HC $HE $HA $HP HQ]").
    - intros ρ pend Hthis Harg Hret. iIntros "(HV & HE & HC & HA & [HP HQ] & HCursor)".
      rewrite stock_trail_emplace_grow_branch_in_tu.
      iApply (wp_stock_trail_grow_cursor (Rbind "__end" pend ρ) pend Last (V ** Cap ** End ** SrcRef ** P)%I
        (fun last => (SrcRef ** CalleeResult last)%I)
        with "[$HCursor $HV $HC $HE $HA $HP HQ]"); [reflexivity| |].
      + intros Ke. iIntros "((HV & HC & HE & HA & HP) & HK)".
        iDestruct "HP" as "[#HSymbols HP]".
        iPoseProof "HSymbols" as "HSymbolsCopy".
        iDestruct "HSymbolsCopy" as "(#Hmod2 & _ & _ & _ & _ & _ & _ & #HConstruct2 & _)".
        iAssert P with "[HP]" as "HP".
        { unfold P. iSplitR; [iExact "HSymbols"|iExact "HP"]. }
        iDestruct "HConstruct2" as "(_ & _ & _ & #Hforward)".
        iApply (wp_stock_trail_slow_call (Rbind "__end" pend ρ) vec arg src qo (Cap ** End ** P)%I CalleeResult
          with "[$HV $HA $HC $HE HP HK]"); [exact Hthis|exact Harg| |].
        * intros pa Qslow. iIntros "(HV & Hpa & (HC & HE & HP) & HK)".
          iDestruct "HP" as "((#Hmod3 & #Hrecommend3 & #HallocCall3 & #Halloc3 & #Hann3 & #Hrel3 &
            #Hswap3 & #Hconstruct3 & #Hdelete3) & HB & HL & HBefore & HOld & HSrc & HT)".
          iAssert State with "[HV HB HE HC HL]" as "HState".
          { unfold State, stock_trail_slow_stateR. iSplitR; [iExact "Hmod3"|].
            iFrame "HV HB HE HC". iSplitR "HL"; [iExact "Hrecommend3"|]. iFrame. }
          iApply (wp_stock_trail_slow vec source pa src qo qc qlimit q old_size qrel qmove qdestroy
            literal BeforeAlloc Old NewMemory Copied Released
            with "[$HState $HBefore $HOld $Hpa $HSrc $HT HK]");
            [exact Hsize|exact Halign|exact Hold|exact Hruntime|exact Hnew|exact Hcopy|exact Hrelease|].
          iSplitR; [iExact "HallocCall3"|]. iSplitR; [iExact "Halloc3"|].
          iSplitR; [iExact "Hann3"|]. iSplitR; [iExact "Hrel3"|]. iSplitR; [iExact "Hswap3"|].
          iSplitR; [iExact "Hconstruct3"|]. iSplitR; [iExact "Hdelete3"|].
          iIntros (dest object rp) "HV HC (HB & HE & HCap) HL HT HFinal Hpa HSrc #Hslot HEntry HRet".
          iApply ("HK" with "Hpa [HV HC HB HE HCap HL HT HFinal HSrc HEntry] HRet").
          unfold CalleeResult, Resource. iExists dest, object. iSplitR; [done|]. iFrame "Hslot".
          iFrame.
        * iSplitR; [iExact "Hmod2"|]. iSplitR; [iExact "Hforward"|].
          iSplitL "HP"; [iExact "HP"|].
          iIntros (last ft Hft) "HA HR". iApply ("HK" with "[%] [$HA $HR]"). exact Hft.
      + iIntros (last) "HCursor [HA HR]".
        iDestruct "HR" as (dest object ->) "(HV & HE & #Hslot & HB & HC & HL & HT & HFinal & HSrc & HEntry)".
        cbn [Kseq Kseq_inner KP].
        iApply (wp_stock_trail_emplace_publish (Rbind "__end" pend ρ) vec pend dest (finish dest) qo old_size Q
          with "[$HV $HE $HCursor $Hslot HQ HA HB HC HL HT HFinal HSrc HEntry]");
          [exact Hthis|reflexivity|exact Hret|exact Hsz|].
        iIntros (rp) "HV HE HRet".
        iApply ("HQ" $! dest object rp with "HV HE HB HC HL HT HFinal HA HSrc HEntry HRet").
    - iExact "HQ".
  Qed.
End NativeIntegerEmplaceGrowth.

Section NativeAssignmentTrailGrowth.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_assignment_trail_grow_in tu ρ (solver plit source : ptr)
      qo qv qc qlimit old_size qrel qmove qdestroy literal
      (BeforeAlloc Old : mpred) (NewMemory Copied Released : ptr -> mpred) (K : Kpred) :
    sub_module stock_propagation_tu tu ->
    _this ρ = solver -> _local ρ "lit" = plit ->
    size_of σ Tint = Some 4%N -> align_of Tint = Some 4%N ->
    0 <= old_size < stock_trail_max_size ->
    stock_trail_consteval_false ->
    let new_capacity := stock_trail_recommended_capacity old_size in
    let storage dest := dest .[ Tint ! old_size ] in
    let finish dest := dest .[ Tint ! (old_size + 1) ] in
    let cap dest := dest .[ Tint ! new_capacity ] in
    let Allocated dest := ([| storage dest <> nullptr |] ** valid_ptr dest ** valid_ptr (finish dest) **
      storage dest |-> blockR 4 1$m ** storage dest |-> alignedR 4 ** NewMemory dest)%I in
    stock_trail_new_success (new_capacity * 4) BeforeAlloc
      (fun dest => (Allocated dest ** valid_ptr (storage dest) ** valid_ptr (cap dest))%I) ->
    (forall dest, stock_level_memcpy_success dest source (4 * old_size) (Old ** NewMemory dest)%I (Copied dest)) ->
    (source <> nullptr -> 0 < old_size <= stock_trail_max_size /\
      forall dest, stock_level_delete_success source (Copied dest) (Released dest)) ->
    let vec := stock_trail_vector_address solver in
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let Alloc := stock_trail_allocator_ptr vec in
    let V := (vec |-> structR stock_trail_vector_class qv$m)%I in
    let Lit := (plit |-> primR Tint 1$m (Vint literal))%I in
    let Traits := stock_trail_relocate_traitsR qrel qmove qdestroy in
    let Final dest := if bool_decide (source <> nullptr) then Released dest else Copied dest in
    let Before := (stock_trail_beginR vec source 1 ** stock_trail_endR vec (storage source) 1 **
      stock_trail_capacityR vec (storage source) qc 1 **
      stock_trail_recommend_symbols vec ** stock_long_limitR qlimit **
      reference_to stock_trail_allocate_at_least_type (_global stock_trail_allocate_at_least_name) **
      stock_trail_runtime_symbols Alloc ** stock_trail_annotation_symbols **
      stock_trail_swap_relocate_symbols ** stock_scalar_swap_entry SwapIntPointer **
      stock_trail_construct_symbols ** stock_trail_split_deallocate_symbols **
      BeforeAlloc ** Old ** Traits)%I in
    let After := (Exists (dest object : ptr),
      V ** stock_trail_endR vec (finish dest) 1 **
      stock_trail_beginR vec dest 1 ** stock_trail_capacityR vec (cap dest) qc 1 **
      stock_long_limitR qlimit ** Traits ** Final dest **
      stock_trail_constructedR (storage dest) object literal)%I in
    denoteModule stock_propagation_tu ** O ** V ** Lit ** Before **
    (O -* Lit -* After -* wp_block tu ρ (skipn 26 stock_assign_body) K)
    |-- wp_block tu ρ (skipn 25 stock_assign_body) K.
  Proof.
    intros Hsub Hthis Hlit Hsize Halign Hold Hruntime new_capacity storage finish cap Allocated Hnew Hcopy Hrelease.
    intros vec O Alloc V Lit Traits Final Before After.
    apply (wp_stock_assignment_trail_push_result_in tu ρ solver plit qo qv literal Before After K Hsub Hthis Hlit).
    intros pa Q. iIntros "(HV & HA & HL & HB & HQ)".
    unfold Before.
    iDestruct "HB" as "(HB & HE & HC & #Hrecommend & HLimit & #HallocCall & #Halloc &
      #Hann & #Hrel & #Hswap & #Hconstruct & #Hdelete & HBefore & HOld & HT)".
    iPoseProof "Hconstruct" as "(#HM & _)".
    set (State := stock_trail_slow_stateR vec source qv 1 1 qc 1 old_size
      (stock_trail_recommend_symbols vec ** stock_long_limitR qlimit ** emp)%I).
    iAssert State with "[HV HB HE HC HLimit]" as "HState".
    { unfold State, stock_trail_slow_stateR. iSplitR; [iExact "HM"|].
      iFrame "HV HB HE HC". iSplitR "HLimit"; [iExact "Hrecommend"|]. iFrame. }
    iApply (wp_stock_trail_emplace_grow vec source pa plit qv qc qlimit 1 old_size qrel qmove qdestroy
      literal BeforeAlloc Old NewMemory Copied Released Q
      with "[$HState $HBefore $HOld $HA $HL $HT HQ]");
      [exact Hsize|exact Halign|exact Hold|exact Hruntime|exact Hnew|exact Hcopy|exact Hrelease|].
    iSplitR; [iExact "HallocCall"|]. iSplitR; [iExact "Halloc"|].
    iSplitR; [iExact "Hann"|]. iSplitR; [iExact "Hrel"|]. iSplitR; [iExact "Hswap"|].
    iSplitR; [iExact "Hconstruct"|]. iSplitR; [iExact "Hdelete"|].
    iIntros (dest object rp) "HV HE HB HC HLimit HT HFinal HA HL HEntry Hret".
    iApply ("HQ" $! rp (storage dest) with "HA HL [HV HE HB HC HLimit HT HFinal HEntry] Hret").
    unfold After. iExists dest, object. iFrame.
  Qed.
  Theorem wp_stock_assignment_trail_grow ρ (solver plit source : ptr)
      qo qv qc qlimit old_size qrel qmove qdestroy literal
      (BeforeAlloc Old : mpred) (NewMemory Copied Released : ptr -> mpred) (K : Kpred) :
    _this ρ = solver -> _local ρ "lit" = plit ->
    size_of σ Tint = Some 4%N -> align_of Tint = Some 4%N ->
    0 <= old_size < stock_trail_max_size ->
    stock_trail_consteval_false ->
    let new_capacity := stock_trail_recommended_capacity old_size in
    let storage dest := dest .[ Tint ! old_size ] in
    let finish dest := dest .[ Tint ! (old_size + 1) ] in
    let cap dest := dest .[ Tint ! new_capacity ] in
    let Allocated dest := ([| storage dest <> nullptr |] ** valid_ptr dest ** valid_ptr (finish dest) **
      storage dest |-> blockR 4 1$m ** storage dest |-> alignedR 4 ** NewMemory dest)%I in
    stock_trail_new_success (new_capacity * 4) BeforeAlloc
      (fun dest => (Allocated dest ** valid_ptr (storage dest) ** valid_ptr (cap dest))%I) ->
    (forall dest, stock_level_memcpy_success dest source (4 * old_size) (Old ** NewMemory dest)%I (Copied dest)) ->
    (source <> nullptr -> 0 < old_size <= stock_trail_max_size /\
      forall dest, stock_level_delete_success source (Copied dest) (Released dest)) ->
    let vec := stock_trail_vector_address solver in
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let Alloc := stock_trail_allocator_ptr vec in
    let V := (vec |-> structR stock_trail_vector_class qv$m)%I in
    let Lit := (plit |-> primR Tint 1$m (Vint literal))%I in
    let Traits := stock_trail_relocate_traitsR qrel qmove qdestroy in
    let Final dest := if bool_decide (source <> nullptr) then Released dest else Copied dest in
    let Before := (stock_trail_beginR vec source 1 ** stock_trail_endR vec (storage source) 1 **
      stock_trail_capacityR vec (storage source) qc 1 **
      stock_trail_recommend_symbols vec ** stock_long_limitR qlimit **
      reference_to stock_trail_allocate_at_least_type (_global stock_trail_allocate_at_least_name) **
      stock_trail_runtime_symbols Alloc ** stock_trail_annotation_symbols **
      stock_trail_swap_relocate_symbols ** stock_scalar_swap_entry SwapIntPointer **
      stock_trail_construct_symbols ** stock_trail_split_deallocate_symbols **
      BeforeAlloc ** Old ** Traits)%I in
    let After := (Exists (dest object : ptr),
      V ** stock_trail_endR vec (finish dest) 1 **
      stock_trail_beginR vec dest 1 ** stock_trail_capacityR vec (cap dest) qc 1 **
      stock_long_limitR qlimit ** Traits ** Final dest **
      stock_trail_constructedR (storage dest) object literal)%I in
    denoteModule stock_propagation_tu ** O ** V ** Lit ** Before **
    (O -* Lit -* After -* wp_block stock_propagation_tu ρ (skipn 26 stock_assign_body) K)
    |-- wp_block stock_propagation_tu ρ (skipn 25 stock_assign_body) K.
  Proof. apply wp_stock_assignment_trail_grow_in. reflexivity. Qed.
End NativeAssignmentTrailGrowth.

Section NativeTrailGrowthAssignmentSuffix.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_assign_trail_grow_watch_and_clear ρ (solver plit source table watches lrat : ptr)
      qo qtrail qcapacity qlimit old_size qrel qmove qdestroy qt qtb qte qw qbuf qv qb qa qc qe
      literal table_count count sz (n : nat) capacity (value : nat -> Z)
      (BeforeAlloc Old : mpred) (NewMemory Copied Released : ptr -> mpred) (K : Kpred) :
    _this ρ = solver -> _local ρ "lit" = plit -> -2147483647 <= literal <= 2147483647 ->
    size_of σ stock_watch_list_type = Some 24%N -> has_type_prop (Vint count) Tulong ->
    size_of σ Tlonglong = Some sz -> (0 < sz)%N ->
    Z.of_nat n <= 9223372036854775807 -> 0 <= capacity <= 9223372036854775807 ->
    size_of σ Tint = Some 4%N -> align_of Tint = Some 4%N ->
    0 <= old_size < stock_trail_max_size ->
    stock_trail_consteval_false ->
    let new_capacity := stock_trail_recommended_capacity old_size in
    let storage dest := dest .[ Tint ! old_size ] in
    let trail_finish dest := dest .[ Tint ! (old_size + 1) ] in
    let cap dest := dest .[ Tint ! new_capacity ] in
    let Allocated dest := ([| storage dest <> nullptr |] ** valid_ptr dest ** valid_ptr (trail_finish dest) **
      storage dest |-> blockR 4 1$m ** storage dest |-> alignedR 4 ** NewMemory dest)%I in
    stock_trail_new_success (new_capacity * 4) BeforeAlloc
      (fun dest => (Allocated dest ** valid_ptr (storage dest) ** valid_ptr (cap dest))%I) ->
    (forall dest, stock_level_memcpy_success dest source (4 * old_size) (Old ** NewMemory dest)%I (Copied dest)) ->
    (source <> nullptr -> 0 < old_size <= stock_trail_max_size /\
      forall dest, stock_level_delete_success source (Copied dest) (Released dest)) ->
    let trail_vec := stock_trail_vector_address solver in
    let Alloc := stock_trail_allocator_ptr trail_vec in
    let Trail := (trail_vec |-> structR stock_trail_vector_class qtrail$m)%I in
    let Traits := stock_trail_relocate_traitsR qrel qmove qdestroy in
    let Final dest := if bool_decide (source <> nullptr) then Released dest else Copied dest in
    let TrailBefore := (stock_trail_beginR trail_vec source 1 ** stock_trail_endR trail_vec (storage source) 1 **
      stock_trail_capacityR trail_vec (storage source) qcapacity 1 **
      stock_trail_recommend_symbols trail_vec ** stock_long_limitR qlimit **
      reference_to stock_trail_allocate_at_least_type (_global stock_trail_allocate_at_least_name) **
      stock_trail_runtime_symbols Alloc ** stock_trail_annotation_symbols **
      stock_trail_swap_relocate_symbols ** stock_scalar_swap_entry SwapIntPointer **
      stock_trail_construct_symbols ** stock_trail_split_deallocate_symbols **
      BeforeAlloc ** Old ** Traits)%I in
    let TrailAfter := (Exists (dest object : ptr),
      Trail ** stock_trail_endR trail_vec (trail_finish dest) 1 **
      stock_trail_beginR trail_vec dest 1 ** stock_trail_capacityR trail_vec (cap dest) qcapacity 1 **
      stock_long_limitR qlimit ** Traits ** Final dest **
      stock_trail_constructedR (storage dest) object literal)%I in
    let finish := table .[ stock_watch_list_type ! table_count ] in
    let W := stock_watchingR solver table finish qo qt qtb qte in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    let ws := table .[ stock_watch_list_type ! stock_watch_literal_index (-literal) ] in
    let L := stock_watch_list_lengthR ws qw 1 count in
    let F := (ws ,, @o_field σ (Field stock_watch_list_class (field_name.Id "buf"))
      |-> primR (Tptr stock_watch_type) qbuf$m (Vptr watches))%I in
    let Lists := (if bool_decide (table_count = 0) then emp else L ** F)%I in
    let slot := watches .[ stock_watch_type ! 0 ] in
    let Call := (reference_to stock_watch_prefetch_type (_global stock_watch_prefetch_name) **
      reference_to stock_watch_type slot)%I in
    let Ready := (if bool_decide (count = 0) then emp else Call)%I in
    let WatchState := (if bool_decide (table_count = 0) then emp else Ready)%I in
    let vec := stock_lrat_chain_address solver in
    let V k := stock_lrat_clear_extentR vec lrat qv qb 1 k in
    let P k := stock_lrat_clear_stateR vec lrat qa qc value n k in
    let Cap := (stock_lrat_capacity_address vec ,,
      @o_field σ (Field stock_lrat_capacity_class (field_name.Id "__cap_"))
      |-> primR stock_lrat_pointer qe$m (Vptr (lrat .[ Tlonglong ! capacity ])))%I in
    let Annot := reference_to (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid
      (replicate 4 (Tptr (Tconst Tvoid))))) (_global stock_lrat_contiguous_annotation_name) in
    (table_count <> 0 -> count <> 0 -> stock_watch_prefetch_contract slot) ->
    denoteModule stock_caller_tu ** denoteModule stock_propagation_tu **
    W ** I ** Lists ** WatchState ** Annot ** V (Z.of_nat n) ** P n ** Cap **
    Trail ** TrailBefore **
    (W -* I -* Lists -* V 0 -* P 0%nat -* Cap -* TrailAfter -* K Normal)
    |-- wp_block stock_propagation_tu ρ (skipn 25 stock_assign_body) K.
  Proof.
    intros Hthis Hlit Hliteral Hwatch_size Hcount Hlrat_size Hpositive Hbound Hcap
      Htrail_size Htrail_align Htrail_bounds Hruntime new_capacity storage trail_finish cap Allocated Hnew Hcopy Hrelease
      trail_vec Alloc Trail Traits Final TrailBefore TrailAfter
      finish W I ws L F Lists slot Call Ready WatchState vec V P Cap Annot Hprefetch.
    iIntros "(#Hcaller & #Hmod & HW & HI & Hlists & Hwatch & #Hannot & HV & HP & Hcap &
      Htrail & Hbefore & HK)".
    iEval (unfold W, stock_watchingR) in "HW".
    iDestruct "HW" as "[HO HT]".
    iApply (wp_stock_assignment_trail_grow ρ solver plit source
      qo qtrail qcapacity qlimit old_size qrel qmove qdestroy literal
      BeforeAlloc Old NewMemory Copied Released K
      Hthis Hlit Htrail_size Htrail_align Htrail_bounds Hruntime Hnew Hcopy Hrelease).
    iSplitR; [iExact "Hmod"|]. iSplitL "HO"; [iExact "HO"|].
    iSplitL "Htrail"; [iExact "Htrail"|]. iSplitL "HI"; [iExact "HI"|].
    iSplitL "Hbefore"; [iExact "Hbefore"|].
    iIntros "HO HI Htrail".
    iAssert W with "[HO HT]" as "HW".
    { unfold W, stock_watchingR. iFrame. }
    iApply (wp_stock_assign_watch_and_clear ρ solver plit table watches lrat
      qo qt qtb qte qw qbuf qv qb qa qc qe literal table_count count sz n capacity value TrailAfter K
      Hthis Hlit Hliteral Hwatch_size Hcount Hlrat_size Hpositive Hbound Hcap Hprefetch).
    iSplitR; [iExact "Hcaller"|]. iSplitR; [iExact "Hmod"|].
    iSplitL "HW"; [iExact "HW"|]. iSplitL "HI"; [iExact "HI"|].
    iSplitL "Hlists"; [iExact "Hlists"|]. iSplitL "Hwatch"; [iExact "Hwatch"|].
    iSplitR; [iExact "Hannot"|]. iSplitL "HV"; [iExact "HV"|].
    iSplitL "HP"; [iExact "HP"|]. iSplitL "Hcap"; [iExact "Hcap"|].
    iSplitL "Htrail"; [iExact "Htrail"|]. iExact "HK".
  Qed.
End NativeTrailGrowthAssignmentSuffix.

Section AssignmentPhaseGrowSuffix.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_assign_values_phase_and_grow_suffix ρ (solver plit pidx values saved source table watches lrat : ptr)
      qo qvalues qph qsaved qsaved_begin qsaved_end ql var_count pold nold old_phase (lucky : bool)
      qtrail qcapacity qlimit old_size qrel qmove qdestroy qt qtb qte qw qbuf qv qb qa qc qe
      literal table_count count sz (n : nat) capacity (value : nat -> Z)
      (BeforeAlloc Old : mpred) (NewMemory Copied Released : ptr -> mpred) (K : Kpred) :
    _this ρ = solver -> _local ρ "lit" = plit -> -2147483647 <= literal <= 2147483647 ->
    _local ρ "idx" = pidx -> literal <> 0 -> Z.abs literal < var_count ->
    size_of σ stock_watch_list_type = Some 24%N -> has_type_prop (Vint count) Tulong ->
    size_of σ Tlonglong = Some sz -> (0 < sz)%N ->
    Z.of_nat n <= 9223372036854775807 -> 0 <= capacity <= 9223372036854775807 ->
    size_of σ Tint = Some 4%N -> align_of Tint = Some 4%N ->
    0 <= old_size < stock_trail_max_size ->
    stock_trail_consteval_false ->
    let new_capacity := stock_trail_recommended_capacity old_size in
    let storage dest := dest .[ Tint ! old_size ] in
    let trail_finish dest := dest .[ Tint ! (old_size + 1) ] in
    let cap dest := dest .[ Tint ! new_capacity ] in
    let Allocated dest := ([| storage dest <> nullptr |] ** valid_ptr dest ** valid_ptr (trail_finish dest) **
      storage dest |-> blockR 4 1$m ** storage dest |-> alignedR 4 ** NewMemory dest)%I in
    stock_trail_new_success (new_capacity * 4) BeforeAlloc
      (fun dest => (Allocated dest ** valid_ptr (storage dest) ** valid_ptr (cap dest))%I) ->
    (forall dest, stock_level_memcpy_success dest source (4 * old_size) (Old ** NewMemory dest)%I (Copied dest)) ->
    (source <> nullptr -> 0 < old_size <= stock_trail_max_size /\
      forall dest, stock_level_delete_success source (Copied dest) (Released dest)) ->
    let trail_vec := stock_trail_vector_address solver in
    let Alloc := stock_trail_allocator_ptr trail_vec in
    let Trail := (trail_vec |-> structR stock_trail_vector_class qtrail$m)%I in
    let Traits := stock_trail_relocate_traitsR qrel qmove qdestroy in
    let Final dest := if bool_decide (source <> nullptr) then Released dest else Copied dest in
    let TrailBefore := (stock_trail_beginR trail_vec source 1 ** stock_trail_endR trail_vec (storage source) 1 **
      stock_trail_capacityR trail_vec (storage source) qcapacity 1 **
      stock_trail_recommend_symbols trail_vec ** stock_long_limitR qlimit **
      reference_to stock_trail_allocate_at_least_type (_global stock_trail_allocate_at_least_name) **
      stock_trail_runtime_symbols Alloc ** stock_trail_annotation_symbols **
      stock_trail_swap_relocate_symbols ** stock_scalar_swap_entry SwapIntPointer **
      stock_trail_construct_symbols ** stock_trail_split_deallocate_symbols **
      BeforeAlloc ** Old ** Traits)%I in
    let TrailAfter := (Exists (dest object : ptr),
      Trail ** stock_trail_endR trail_vec (trail_finish dest) 1 **
      stock_trail_beginR trail_vec dest 1 ** stock_trail_capacityR trail_vec (cap dest) qcapacity 1 **
      stock_long_limitR qlimit ** Traits ** Final dest **
      stock_trail_constructedR (storage dest) object literal)%I in
    let finish := table .[ stock_watch_list_type ! table_count ] in
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let Table := stock_watch_tableR (stock_watch_table_address solver) table finish qt qtb qte in
    let W := stock_watchingR solver table finish qo qt qtb qte in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    let ws := table .[ stock_watch_list_type ! stock_watch_literal_index (-literal) ] in
    let L := stock_watch_list_lengthR ws qw 1 count in
    let F := (ws ,, @o_field σ (Field stock_watch_list_class (field_name.Id "buf"))
      |-> primR (Tptr stock_watch_type) qbuf$m (Vptr watches))%I in
    let Lists := (if bool_decide (table_count = 0) then emp else L ** F)%I in
    let slot := watches .[ stock_watch_type ! 0 ] in
    let Call := (reference_to stock_watch_prefetch_type (_global stock_watch_prefetch_name) **
      reference_to stock_watch_type slot)%I in
    let Ready := (if bool_decide (count = 0) then emp else Call)%I in
    let WatchState := (if bool_decide (table_count = 0) then emp else Ready)%I in
    let vec := stock_lrat_chain_address solver in
    let V k := stock_lrat_clear_extentR vec lrat qv qb 1 k in
    let P k := stock_lrat_clear_stateR vec lrat qa qc value n k in
    let Cap := (stock_lrat_capacity_address vec ,,
      @o_field σ (Field stock_lrat_capacity_class (field_name.Id "__cap_"))
      |-> primR stock_lrat_pointer qe$m (Vptr (lrat .[ Tlonglong ! capacity ])))%I in
    let Annot := reference_to (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid
      (replicate 4 (Tptr (Tconst Tvoid))))) (_global stock_lrat_contiguous_annotation_name) in
    (table_count <> 0 -> count <> 0 -> stock_watch_prefetch_contract slot) ->
    let State := stock_assign_value_phaseR solver pidx values saved
      qvalues qph qsaved qsaved_begin qsaved_end ql literal var_count in
    let sign := Z.sgn literal in
    let SuffixBefore := (denoteModule stock_caller_tu ** denoteModule stock_propagation_tu **
      Table ** Lists ** WatchState ** Annot ** V (Z.of_nat n) ** P n ** Cap **
      Trail ** TrailBefore)%I in
    let SuffixAfter := (W ** I ** Lists ** V 0 ** P 0%nat ** Cap ** TrailAfter)%I in
    denoteModule stock_decision_tu ** denoteModule stock_propagation_tu **
    reference_to stock_sign_type (_global stock_sign_name) ** O ** I **
    State pold nold old_phase lucky ** SuffixBefore **
    (SuffixAfter -* State sign (-sign) (if lucky then old_phase else sign) lucky -* K Normal)
    |-- wp_block stock_propagation_tu ρ (skipn 20 stock_assign_body) K.
  Proof.
    intros Hthis Hlit Hliteral Hidx Hnonzero Hvar Hwatch_size Hcount Hlrat_size Hpositive Hbound Hcap
      Htrail_size Htrail_align Htrail_bounds Hruntime new_capacity storage trail_finish cap Allocated Hnew Hcopy Hrelease
      trail_vec Alloc Trail Traits Final TrailBefore TrailAfter
      finish O Table W I ws L F Lists slot Call Ready WatchState vec V P Cap Annot Hprefetch
      State sign SuffixBefore SuffixAfter.
    apply (wp_stock_assign_values_phase_then_suffix ρ solver plit pidx values saved
      qo qvalues qph qsaved qsaved_begin qsaved_end ql literal var_count pold nold old_phase (lucky : bool)
      SuffixBefore SuffixAfter K Hthis Hlit Hidx Hliteral Hnonzero Hvar).
    intros ρ' K' Hsolver Hlocal.
    iIntros "(HO & HI & (#Hcaller & #Hmod & HT & Hlists & Hwatch & #Hannot & HV & HP & Hcap &
      Htrail & Hbefore) & HK)".
    iAssert W with "[HO HT]" as "HW".
    { unfold W, O, Table, stock_watchingR. iFrame. }
    iApply (wp_stock_assign_trail_grow_watch_and_clear ρ' solver plit source table watches lrat
      qo qtrail qcapacity qlimit old_size qrel qmove qdestroy qt qtb qte qw qbuf qv qb qa qc qe
      literal table_count count sz n capacity value BeforeAlloc Old NewMemory Copied Released K'
      Hsolver Hlocal Hliteral Hwatch_size Hcount Hlrat_size Hpositive Hbound Hcap
      Htrail_size Htrail_align Htrail_bounds Hruntime Hnew Hcopy Hrelease Hprefetch).
    iSplitR; [iExact "Hcaller"|]. iSplitR; [iExact "Hmod"|].
    iSplitL "HW"; [iExact "HW"|]. iSplitL "HI"; [iExact "HI"|].
    iSplitL "Hlists"; [iExact "Hlists"|]. iSplitL "Hwatch"; [iExact "Hwatch"|].
    iSplitR; [iExact "Hannot"|]. iSplitL "HV"; [iExact "HV"|].
    iSplitL "HP"; [iExact "HP"|]. iSplitL "Hcap"; [iExact "Hcap"|].
    iSplitL "Htrail"; [iExact "Htrail"|].
    iSplitL "Hbefore"; [iExact "Hbefore"|].
    iIntros "HW HI Hlists HV HP Hcap Htrail".
    iApply "HK". unfold SuffixAfter. iFrame.
  Qed.
End AssignmentPhaseGrowSuffix.
