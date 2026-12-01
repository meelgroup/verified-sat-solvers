From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockQueueCallerProof
  StockControlVectorProof StockControlConstructProof StockLevelMoveProof StockScoreRemovalProof
  StockControlSlowAppendProof StockSplitBufferFieldsProof.

Open Scope Z_scope.

Definition stock_level_allocate_name : obj_name :=
  Nscoped stock_level_allocator_class (Nfunction function_qualifiers.N "allocate" [Tulong]).
Definition stock_level_allocate_type :=
  Tfunction (@FunctionType type CC_C Ar_Definite stock_level_pointer [Tulong]).
Definition stock_allocate_at_least_name : obj_name :=
  Ninst (Nscoped "std::__1"%cpp_name
    (Nfunction function_qualifiers.N "__allocate_at_least" [stock_level_allocator_ref; Tulong]))
    [Atype (Tnamed stock_level_allocator_class)].
Definition stock_allocate_at_least_type :=
  Tfunction (@FunctionType type CC_C Ar_Definite stock_split_allocation_type [stock_level_allocator_ref; Tulong]).
Definition stock_allocate_count local := Ecast Cl2r (Evar local Tulong).
Definition stock_level_allocate_call :=
  Emember_call false (inl (stock_level_allocate_name, Direct, stock_level_allocate_type))
    (Evar "__alloc" stock_level_allocator_ref) [stock_allocate_count "__n"].
Definition stock_allocate_at_least_result :=
  Einitlist [stock_level_allocate_call; stock_allocate_count "__n"] None stock_split_allocation_type.
Definition stock_allocate_at_least_ast :=
  Build_Func stock_split_allocation_type [("__alloc", stock_level_allocator_ref); ("__n", Tulong)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow (Some (Impl (Sseq [Sreturn (Some stock_allocate_at_least_result)]))).

Lemma stock_allocate_at_least_in_tu :
  stock_decision_tu.(symbols) !! stock_allocate_at_least_name = Some (Ofunction stock_allocate_at_least_ast).
Proof. vm_compute. reflexivity. Qed.

Lemma stock_level_allocate_in_tu :
  exists method body,
    stock_decision_tu.(symbols) !! stock_level_allocate_name = Some (Omethod method) /\
    type_of_value (Omethod method) = Tmember_func (Tnamed stock_level_allocator_class)
      (normalize_type stock_level_allocate_type) /\
    m_body method = Some body.
Proof. do 2 eexists. repeat split; vm_compute; reflexivity. Qed.

Section NativeAllocate.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_level_allocate_contract (method : Method) (allocator : ptr) count
      (Before : mpred) (Allocated : ptr -> mpred) : Prop :=
    forall (arg : ptr) (Q : ptr -> epred),
      let N := (arg |-> primR Tulong 1$m (Vint count))%I in
      Before ** N **
      (Forall (buffer rp : ptr), N -* Allocated buffer -*
        rp |-> primR stock_level_pointer 1$m (Vptr buffer) -* Q rp)
      |-- wp_method stock_decision_tu method [allocator; arg] Q.

  Lemma wp_stock_allocate_count_in tu ρ local (arg : ptr) count K :
    _local ρ local = arg ->
    let N := (arg |-> primR Tulong 1$m (Vint count))%I in
    N ** (N -* K (Vint count) FreeTemps.id)
    |-- wp_operand tu ρ (stock_allocate_count local) K.
  Proof.
    intros Hlocal N. iIntros "[HN HK]".
    unfold stock_allocate_count. iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_var.
    rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tulong arg) with "HN") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vint count). iSplit.
    - iExists (cQp.mk false 1). iFrame "HN".
    - iApply ("HK" with "HN").
  Qed.

  Lemma wp_stock_allocate_count ρ local (arg : ptr) count K :
    _local ρ local = arg ->
    let N := (arg |-> primR Tulong 1$m (Vint count))%I in
    N ** (N -* K (Vint count) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ (stock_allocate_count local) K.
  Proof. apply wp_stock_allocate_count_in. Qed.

  Local Lemma wp_stock_level_allocate_call ρ (alloc_arg count_arg allocator : ptr) count
      method body (Before : mpred) (Allocated : ptr -> mpred) K :
    _local ρ "__alloc" = alloc_arg -> _local ρ "__n" = count_arg ->
    stock_decision_tu.(symbols) !! stock_level_allocate_name = Some (Omethod method) ->
    type_of_value (Omethod method) = Tmember_func (Tnamed stock_level_allocator_class)
      (normalize_type stock_level_allocate_type) ->
    m_body method = Some body ->
    stock_level_allocate_contract method allocator count Before Allocated ->
    let A := (alloc_arg |-> primR stock_level_allocator_ref 1$m (Vref allocator))%I in
    let N := (count_arg |-> primR Tulong 1$m (Vint count))%I in
    denoteModule stock_decision_tu ** A ** N ** Before **
    (Forall (buffer : ptr) ft, [| ft_nop stock_decision_tu ft |] -*
      A -* N -* Allocated buffer -* K (Vptr buffer) ft)
    |-- wp_operand stock_decision_tu ρ stock_level_allocate_call K.
  Proof.
    intros Halloc Hcount Hsymbol Htype Hbody Hallocate A N.
    iIntros "(#Hmod & HA & HN & HB & HK)".
    unfold stock_level_allocate_call. iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_lval_var. rewrite Halloc. cbn [read_decl erase_qualifiers].
    iExists allocator. iSplit.
    { iExists (cQp.mk false 1). iFrame "HA". }
    unfold wp.WPE.Mmap. iIntros (pre post expr Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post expr; simpl.
    iIntros (pa). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_allocate_count with "[$HN HA HB HK]"); [exact Hcount|].
    iIntros "HN Harg". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
    unfold dispatch. iNext. unfold wp_mfptr.
    iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iDestruct (denoteModule_denoteSymbol _ _ _ Hsymbol with "Hmod") as "#Hmethod".
    iEval (unfold denoteSymbol; rewrite Hbody _at_as_Rep) in "Hmethod".
    iDestruct (method_at_ok stock_decision_tu Hmodel method
      (_global stock_level_allocate_name) with "Hmethod") as "Hcall".
    iEval (rewrite Htype) in "Hcall". iApply "Hcall".
    iApply (Hallocate pa with "[$HB $Harg HA HN HK]").
    iIntros (buffer rp) "Harg HM HR".
    assert (Hdestroy : FreeTemps.seqs_rev (early_destroy stock_decision_tu
      (zip_with (fun '(ty, _) p => (ty, p)) [(Tulong, stock_allocate_count "__n")] [pa])) =
      (FreeTemps.delete None Tulong pa >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Harg". iFrame "Harg". iApply interp_intro_id.
    rewrite operand_receive.unlock. iExists (Vptr buffer).
    iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "HR". iFrame "HR".
    iApply ("HK" with "[%] HA HN HM"). repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  (** In the pinned C++17 implementation the aggregate's count is
      the request, and its pointer comes from the original allocator. *)
  Theorem wp_stock_allocate_at_least (alloc_arg count_arg allocator : ptr) count
      method body (Before : mpred) (Allocated : ptr -> mpred) (Q : ptr -> epred) :
    stock_decision_tu.(symbols) !! stock_level_allocate_name = Some (Omethod method) ->
    type_of_value (Omethod method) = Tmember_func (Tnamed stock_level_allocator_class)
      (normalize_type stock_level_allocate_type) ->
    m_body method = Some body ->
    stock_level_allocate_contract method allocator count Before Allocated ->
    let A := (alloc_arg |-> primR stock_level_allocator_ref 1$m (Vref allocator))%I in
    let N := (count_arg |-> primR Tulong 1$m (Vint count))%I in
    denoteModule stock_decision_tu ** A ** N ** Before **
    (Forall (buffer result : ptr), A -* N -* Allocated buffer -*
      stock_split_allocation_resultR result buffer count -* Q result)
    |-- wp_func stock_decision_tu stock_allocate_at_least_ast [alloc_arg; count_arg] Q.
  Proof.
    intros Hsymbol Htype Hbody Hallocate A N.
    iIntros "(#Hmod & HA & HN & HB & HQ)".
    iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iApply wp_func_intro. unfold stock_allocate_at_least_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (result).
    iApply wp_initialize_intro. cbn [qual_norm]. unfold stock_allocate_at_least_result.
    iApply wp_init_initlist_struct; [reflexivity|].
    unfold wp_struct_initlist. cbn.
    unfold wp_init_identity.
    iSplitR.
    { rewrite (stock_split_allocation_identity false [] Hmodel) _at_emp. done. }
    iIntros "Hid".
    iEval (rewrite (stock_split_allocation_identity true [stock_split_allocation_class] Hmodel) _at_emp) in "Hid".
    iClear "Hid".
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    iApply (wp_stock_level_allocate_call _ alloc_arg count_arg allocator count method body Before Allocated with "[$Hmod $HA $HN $HB HQ]");
      [reflexivity|reflexivity|exact Hsymbol|exact Htype|exact Hbody|exact Hallocate|].
    iIntros (buffer ft Hft) "HA HN HM HP".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HP".
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    iApply (wp_stock_allocate_count with "[$HN HA HM HP HQ]"); [reflexivity|].
    iIntros "HN HC". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HC".
    iIntros "HO".
    iApply (ft_nop_seq _ _ _ (ft_nop_id stock_decision_tu)
      (ft_nop_seq _ _ _ Hft (ft_nop_id stock_decision_tu))).
    iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. simpl. iNext. iApply ("HQ" with "HA HN HM [$HO $HP $HC]").
  Qed.
End NativeAllocate.

Definition stock_split_allocator :=
  Emember false stock_split_buffer_cap_record (field_name.Id "__alloc_") false stock_level_allocator_ref.
Definition stock_split_allocate :=
  Ecall (Ecast Cfun2ptr (Eglobal stock_allocate_at_least_name stock_allocate_at_least_type))
    [stock_split_allocator; stock_allocate_count "__cap"].
Definition stock_split_allocation_decl :=
  Sdecl [Dvar "__allocation" stock_split_allocation_type (Some stock_split_allocate)].
Definition stock_split_nonzero_body := stock_split_allocation_decl :: stock_split_install_allocation.

Lemma stock_split_nonzero_body_in_tu :
  (match stock_decision_tu.(symbols) !! stock_split_buffer_ctor_name with
   | Some (Oconstructor ctor) =>
      match ctor.(c_body) with
      | Some (UserDefined (_, Sseq (Sif None None _ _ (Sseq ss) :: _))) => Some ss
      | _ => None
      end
   | _ => None
   end) = Some stock_split_nonzero_body.
Proof. vm_compute. reflexivity. Qed.

Section SplitAllocationCall.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_split_allocator_ptr (split : ptr) :=
    stock_split_cap_record_ptr split ,,
      _field (Field stock_split_buffer_cap_class (field_name.Id "__alloc_")).
  Definition stock_split_allocatorR (split allocator : ptr) qs qc qa :=
    (split |-> structR stock_split_buffer_class qs$m **
     stock_split_cap_record_ptr split |-> structR stock_split_buffer_cap_class qc$m **
     stock_split_allocator_ptr split |-> primR stock_level_allocator_ref qa$m (Vref allocator))%I.

  Lemma wp_stock_split_allocator ρ (split allocator : ptr) qs qc qa K :
    _this ρ = split ->
    let R := stock_split_allocatorR split allocator qs qc qa in
    R ** (R -* K allocator FreeTemps.id)
    |-- wp_lval stock_decision_tu ρ stock_split_allocator K.
  Proof.
    intros Hthis R. iIntros "((HO & HC & HA) & HK)".
    unfold stock_split_allocator, stock_split_buffer_cap_record, stock_split_buffer_this.
    iApply wp_lval_member; [reflexivity|]. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_split_buffer_class split qs false
      with "[$HO HC HA HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers].
    iDestruct (structR_reference_to with "HC") as "#Hcap".
    iSplitR; [iExact "Hcap"|]. iExists allocator. iSplit.
    - iExists (cQp.mk false qa). iFrame "HA".
    - iApply ("HK" with "[$HO $HC $HA]").
  Qed.

  Local Lemma wp_stock_split_allocator_arg ρ (split allocator : ptr) qs qc qa K :
    _this ρ = split ->
    let R := stock_split_allocatorR split allocator qs qc qa in
    R ** (Forall arg : ptr, R -* arg |-> primR stock_level_allocator_ref 1$m (Vref allocator) -*
      K arg FreeTemps.id)
    |-- call.wp_arg stock_decision_tu ρ stock_level_allocator_ref stock_split_allocator K.
  Proof.
    intros Hthis R. iIntros "[HR HK]". iIntros (arg).
    iApply wp_initialize_intro. cbn [qual_norm]. iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_split_allocator with "[$HR HK]"); [exact Hthis|].
    iIntros "HR HA". iApply ("HK" with "HR HA").
  Qed.

  Local Lemma wp_stock_split_count_arg ρ (cap_arg : ptr) count K :
    _local ρ "__cap" = cap_arg ->
    let N := (cap_arg |-> primR Tulong 1$m (Vint count))%I in
    N ** (Forall arg : ptr, N -* arg |-> primR Tulong 1$m (Vint count) -* K arg FreeTemps.id)
    |-- call.wp_arg stock_decision_tu ρ Tulong (stock_allocate_count "__cap") K.
  Proof.
    intros Hcap N. iIntros "[HN HK]". iIntros (arg).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_allocate_count with "[$HN HK]"); [exact Hcap|].
    iIntros "HN HA". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HA".
    iApply ("HK" with "HN HA").
  Qed.

  Local Lemma wp_stock_split_allocate_args ρ (split allocator cap_arg : ptr) qs qc qa count K :
    _this ρ = split -> _local ρ "__cap" = cap_arg ->
    let R := stock_split_allocatorR split allocator qs qc qa in
    let N := (cap_arg |-> primR Tulong 1$m (Vint count))%I in
    R ** N ** (Forall (pa pn : ptr) ft, [| ft_nop stock_decision_tu ft |] -*
      R -* N -* pa |-> primR stock_level_allocator_ref 1$m (Vref allocator) -*
      pn |-> primR Tulong 1$m (Vint count) -* K [pa; pn] ft)
    |-- WPE.nd_seqs' 2 [
      call.wp_arg stock_decision_tu ρ stock_level_allocator_ref stock_split_allocator;
      call.wp_arg stock_decision_tu ρ Tulong (stock_allocate_count "__cap")] K.
  Proof.
    intros Hthis Hcap R N. iIntros "(HR & HN & HK)". simpl.
    iIntros (pre post expr Hargs).
    destruct pre as [|unused [|extra [|more ?]]]; inversion Hargs; subst post expr; simpl.
    - iApply (wp_stock_split_allocator_arg with "[$HR HN HK]"); [exact Hthis|]. iIntros (pa) "HR HA".
      iIntros (pre post expr Harg2).
      destruct pre as [|unused2 [|extra2 ?]]; inversion Harg2; subst post expr; simpl.
      iApply (wp_stock_split_count_arg with "[$HN HR HA HK]"); [exact Hcap|]. iIntros (pn) "HN HC".
      iApply ("HK" with "[%] HR HN HA HC"). repeat apply ft_nop_seq; apply ft_nop_id.
    - iApply (wp_stock_split_count_arg with "[$HN HR HK]"); [exact Hcap|]. iIntros (pn) "HN HC".
      iIntros (pre post expr Harg2).
      destruct pre as [|unused2 [|extra2 ?]]; inversion Harg2; subst post expr; simpl.
      iApply (wp_stock_split_allocator_arg with "[$HR HN HC HK]"); [exact Hthis|]. iIntros (pa) "HR HA".
      iApply ("HK" with "[%] HR HN HA HC"). repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Theorem wp_stock_split_allocate ρ (dest split allocator cap_arg : ptr) qs qc qa count
      method body (Before : mpred) (Allocated : ptr -> mpred) K :
    _this ρ = split -> _local ρ "__cap" = cap_arg ->
    stock_decision_tu.(symbols) !! stock_level_allocate_name = Some (Omethod method) ->
    type_of_value (Omethod method) = Tmember_func (Tnamed stock_level_allocator_class)
      (normalize_type stock_level_allocate_type) ->
    m_body method = Some body ->
    stock_level_allocate_contract method allocator count Before Allocated ->
    let R := stock_split_allocatorR split allocator qs qc qa in
    let N := (cap_arg |-> primR Tulong 1$m (Vint count))%I in
    denoteModule stock_decision_tu **
    reference_to stock_allocate_at_least_type (_global stock_allocate_at_least_name) ** R ** N ** Before **
    (Forall (buffer : ptr) ft, [| ft_nop stock_decision_tu ft |] -*
      R -* N -* Allocated buffer -* stock_split_allocation_resultR dest buffer count -* K ft)
    |-- wp_initialize stock_decision_tu ρ stock_split_allocation_type dest stock_split_allocate K.
  Proof.
    intros Hthis Hcap Hsymbol Htype Hbody Hallocate R N.
    iIntros "(#Hmod & #Hfn & HR & HN & HB & HK)".
    iApply wp_initialize_intro. cbn [qual_norm]. unfold stock_split_allocate.
    iApply wp_init_call. unfold wp_call. iIntros "%Hmodel".
    unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_fun2ptr_cpp. iApply wp_lval_global.
    cbn [read_decl erase_qualifiers]. iSplitR; [iExact "Hfn"|].
    iExists (_global stock_allocate_at_least_name). iSplitR; [done|].
    iApply (wp_stock_split_allocate_args with "[$HR $HN HB HK]"); [exact Hthis|exact Hcap|].
    iIntros (pa pn ft Hft) "HR HN HA HC". iNext.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_allocate_at_least_in_tu with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_allocate_at_least_ast f_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok stock_decision_tu Hmodel stock_allocate_at_least_ast
      (_global stock_allocate_at_least_name) with "Hcode") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_allocate_at_least pa pn allocator count method body Before Allocated
      with "[$Hmod $HA $HC $HB HR HN HK]"); [exact Hsymbol|exact Htype|exact Hbody|exact Hallocate|].
    iIntros (buffer result) "HA HC HM Hresult".
    assert (Hdestroy : FreeTemps.seqs_rev (early_destroy stock_decision_tu
      (zip_with (fun '(ty, _) p => (ty, p))
        [(stock_level_allocator_ref, stock_split_allocator); (Tulong, stock_allocate_count "__cap")]
        [pa; pn])) =
      (FreeTemps.delete None Tulong pn >*> (FreeTemps.delete None stock_level_allocator_ref pa >*> FreeTemps.id))%free)
      by reflexivity.
    rewrite Hdestroy -!interp_intro_seq -!interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "HC". iFrame "HC".
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (rewrite primR_anyR) in "HA". iFrame "HA".
    iApply interp_intro_id. unfold init_receive. iIntros "%Heq". subst result.
    iApply ("HK" with "[%] HR HN HM Hresult").
    repeat apply ft_nop_seq; first [exact Hft|apply ft_nop_id].
  Qed.
End SplitAllocationCall.

Section AllocationBranch.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_split_nonzero_body ρ (split allocator cap_arg : ptr) qs qc qa count
      method body (Before : mpred) (Allocated : ptr -> mpred) (K : Kpred) :
    _this ρ = split -> _local ρ "__cap" = cap_arg ->
    stock_decision_tu.(symbols) !! stock_level_allocate_name = Some (Omethod method) ->
    type_of_value (Omethod method) = Tmember_func (Tnamed stock_level_allocator_class)
      (normalize_type stock_level_allocate_type) ->
    m_body method = Some body ->
    stock_level_allocate_contract method allocator count Before Allocated ->
    let R := stock_split_allocatorR split allocator qs qc qa in
    let N := (cap_arg |-> primR Tulong 1$m (Vint count))%I in
    let First := stock_split_field_ptr split "__first_" in
    denoteModule stock_decision_tu **
    reference_to stock_allocate_at_least_type (_global stock_allocate_at_least_name) ** R ** N **
    First |-> anyR stock_level_pointer 1$m ** Before **
    (Forall buffer : ptr, R -* N -* First |-> primR stock_level_pointer 1$m (Vptr buffer) -*
      Allocated buffer -* K Normal)
    |-- wp_block stock_decision_tu ρ stock_split_nonzero_body K.
  Proof.
    intros Hthis Hcap Hsymbol Htype Hbody Hallocate R N First.
    iIntros "(#Hmod & #Hfn & HR & HN & HF & HB & HK)".
    unfold stock_split_nonzero_body, stock_split_allocation_decl. rewrite wp_block_unfold.
    rewrite wp_decls_eq /=. iModIntro. iNext. iIntros (result).
    iApply (wp_stock_split_allocate _ result split allocator cap_arg qs qc qa count method body Before Allocated
      with "[$Hmod $Hfn $HR $HN $HB HF HK]");
      [exact Hthis|exact Hcap|exact Hsymbol|exact Htype|exact Hbody|exact Hallocate|].
    iIntros (buffer ft Hft) "HR HN HM Hresult". iApply Hft. do 2 iModIntro. iNext. iModIntro.
    iDestruct "HR" as "(HO & HC & HA)".
    iApply (wp_stock_split_install_allocation _ split result buffer cap_arg qs count count
      with "[$HO $Hresult $HF $HN HC HA HM HK]"); [exact Hthis|reflexivity|exact Hcap|].
    iIntros "HO Hresult HF HN".
    rewrite /Kfree /Kfree_inner /= -interp_intro_seq -interp_intro_id.
    iApply (wp_stock_split_allocation_scope with "[$Hmod $Hresult HO HC HA HF HN HM HK]").
    iSplitR; [done|]. iApply ("HK" with "[$HO $HC $HA] HN HF HM").
  Qed.
End AllocationBranch.

Definition stock_split_capacity_zero :=
  Ebinop Beq (stock_allocate_count "__cap") (Ecast (Cintegral Tulong) (Eint 0 Tint)) Tbool.
Definition stock_split_empty_branch :=
  Sseq [Sexpr (Eassign (stock_split_buffer_field "__first_")
    (Ecast (Cnull2ptr stock_level_pointer) Enull) stock_level_pointer)].
Definition stock_split_ctor_statements :=
  Sif None None stock_split_capacity_zero stock_split_empty_branch (Sseq stock_split_nonzero_body)
    :: stock_split_buffer_finish.

Lemma stock_split_ctor_statements_in_tu :
  (match stock_decision_tu.(symbols) !! stock_split_buffer_ctor_name with
   | Some (Oconstructor ctor) =>
      match ctor.(c_body) with Some (UserDefined (_, Sseq ss)) => Some ss | _ => None end
   | _ => None
   end) = Some stock_split_ctor_statements.
Proof. vm_compute. reflexivity. Qed.

Section PositiveSplitConstruction.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_split_capacity_zero ρ (cap_arg : ptr) count (P : mpred) K :
    _local ρ "__cap" = cap_arg -> 0 < count ->
    let N := (cap_arg |-> primR Tulong 1$m (Vint count))%I in
    N ** P ** (Forall ft, [| ft_nop stock_decision_tu ft |] -* N -* P -* K (Vbool false) ft)
    |-- wp_operand stock_decision_tu ρ stock_split_capacity_zero K.
  Proof.
    intros Hcap Hpos N. iIntros "(HN & HP & HK)".
    iDestruct (observe (has_type (Vint count) Tulong) with "HN") as "#Hcount".
    iEval (rewrite has_type_nonptr //) in "Hcount". iDestruct "Hcount" as %Htype.
    unfold stock_split_capacity_zero.
    iApply (wp_stock_heap_unsigned_binop _ Beq _ _ count 0 Tulong Tbool (Vbool false) (N ** P)%I
      with "[$HN $HP HK]"); [reflexivity|reflexivity|eexists; split; reflexivity| | | |].
    - replace (Vbool false) with (Vbool (bool_decide (count = 0))) by (rewrite bool_decide_false; [done|lia]).
      eapply eval_eq; [typeclasses eauto|constructor|exact Htype|].
      rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia.
    - intros Ke. iIntros "((HN & HP) & HK)".
      iApply (wp_stock_allocate_count with "[$HN HP HK]"); [exact Hcap|].
      iIntros "HN". iApply ("HK" with "[%] [$HN $HP]"). apply ft_nop_id.
    - intros Ke. iIntros "[HP HK]". iApply wp_operand_cast_integral.
      iApply (wp_op_int _ _ 0); [exact int_bound_0|]. iExists (Vint 0). iSplitR.
      + iPureIntro. unfold conv_int. split; [apply int_bound_has_type, int_bound_0|reflexivity].
      + iApply ("HK" with "[%] HP"). apply ft_nop_id.
    - iIntros (ft Hft) "[HN HP]". iApply ("HK" with "[%] HN HP"). exact Hft.
  Qed.

  Definition stock_split_contentsR (split allocator buffer : ptr) qs qc qa start count :=
    (stock_split_allocatorR split allocator qs qc qa **
     stock_split_field_ptr split "__first_" |-> primR stock_level_pointer 1$m (Vptr buffer) **
     stock_split_field_ptr split "__begin_" |-> primR stock_level_pointer 1$m
       (Vptr (buffer .[ stock_level_type ! start ])) **
     stock_split_field_ptr split "__end_" |-> primR stock_level_pointer 1$m
       (Vptr (buffer .[ stock_level_type ! start ])) **
     stock_split_cap_ptr split |-> primR stock_level_pointer 1$m
       (Vptr (buffer .[ stock_level_type ! count ])))%I.

  (** The stock positive-capacity constructor body, after member
      initialization, using the pinned allocator's successful-call contract. *)
  Theorem wp_stock_split_positive_body ρ (split allocator cap_arg start_arg : ptr) qs qc qa start count
      method body (Before : mpred) (Allocated : ptr -> mpred) (K : Kpred) :
    _this ρ = split -> _local ρ "__cap" = cap_arg -> _local ρ "__start" = start_arg ->
    0 <= start < count -> is_Some (size_of σ stock_level_type) ->
    stock_decision_tu.(symbols) !! stock_level_allocate_name = Some (Omethod method) ->
    type_of_value (Omethod method) = Tmember_func (Tnamed stock_level_allocator_class)
      (normalize_type stock_level_allocate_type) ->
    m_body method = Some body ->
    let Memory buffer := (Allocated buffer ** valid_ptr (buffer .[ stock_level_type ! start ]) **
      valid_ptr (buffer .[ stock_level_type ! count ]))%I in
    stock_level_allocate_contract method allocator count Before Memory ->
    let R := stock_split_allocatorR split allocator qs qc qa in
    let N := (cap_arg |-> primR Tulong 1$m (Vint count))%I in
    let S := (start_arg |-> primR Tulong 1$m (Vint start))%I in
    denoteModule stock_decision_tu **
    reference_to stock_allocate_at_least_type (_global stock_allocate_at_least_name) ** R ** N ** S **
    stock_split_field_ptr split "__first_" |-> anyR stock_level_pointer 1$m **
    stock_split_field_ptr split "__begin_" |-> anyR stock_level_pointer 1$m **
    stock_split_field_ptr split "__end_" |-> anyR stock_level_pointer 1$m **
    stock_split_cap_ptr split |-> anyR stock_level_pointer 1$m ** Before **
    (Forall buffer : ptr, stock_split_contentsR split allocator buffer qs qc qa start count -*
      N -* S -* Memory buffer -* K Normal)
    |-- wp_block stock_decision_tu ρ stock_split_ctor_statements K.
  Proof.
    intros Hthis Hcap Hstart Hbounds Hsize Hsymbol Htype Hbody Memory Hallocate R N S.
    set (Rest := (denoteModule stock_decision_tu **
      reference_to stock_allocate_at_least_type (_global stock_allocate_at_least_name) ** R ** S **
      stock_split_field_ptr split "__first_" |-> anyR stock_level_pointer 1$m **
      stock_split_field_ptr split "__begin_" |-> anyR stock_level_pointer 1$m **
      stock_split_field_ptr split "__end_" |-> anyR stock_level_pointer 1$m **
      stock_split_cap_ptr split |-> anyR stock_level_pointer 1$m ** Before **
      (Forall buffer : ptr, stock_split_contentsR split allocator buffer qs qc qa start count -*
        N -* S -* Memory buffer -* K Normal))%I).
    iIntros "(#Hmod & #Hfn & HR & HN & HS & HF & HB & HE & HC & Hbefore & HK)".
    iAssert Rest with "[HR HS HF HB HE HC Hbefore HK]" as "Hrest".
    { unfold Rest. iFrame "#∗". }
    unfold stock_split_ctor_statements.
    iApply (wp_block_if _ _ _ _ _ _ _ false (N ** Rest)%I (N ** Rest)%I with "[$HN $Hrest]").
    - intros Ke. iIntros "((HN & HRst) & HK)".
      iApply (wp_stock_split_capacity_zero _ cap_arg count Rest with "[$HN $HRst HK]");
        [exact Hcap|lia|].
      iIntros (ft Hft) "HN HRst". iApply ("HK" with "[%] [$HN $HRst]"). exact Hft.
    - discriminate.
    - intros _. iIntros "(HN & #Hmod & #Hfn & HR & HS & HF & HB & HE & HcapField & Hbefore & HK)".
      iApply wp_seq.
      iApply (wp_stock_split_nonzero_body _ split allocator cap_arg qs qc qa count method body Before Memory
        with "[$Hmod $Hfn $HR $HN $HF $Hbefore HS HB HE HcapField HK]");
        [exact Hthis|exact Hcap|exact Hsymbol|exact Htype|exact Hbody|exact Hallocate|].
      iIntros (buffer) "(HO & HC & Href) HN HF (HM & #Hpos & #Hlimit)".
      rewrite /Kseq /Kseq_inner /=.
      iApply (wp_stock_split_finish ρ split buffer start_arg cap_arg qs qc start count
        with "[$HO $HC $HF $HS $HN $HB $HE $HcapField $Hpos $Hlimit Href HM HK]");
        [exact Hthis|exact Hstart|exact Hcap|exact Hsize|].
      iIntros "HO HC HF HS HN HB HE HCend".
      iApply ("HK" with "[$HO $HC $Href $HF $HB $HE $HCend] HN HS [$HM $Hpos $Hlimit]").
  Qed.
End PositiveSplitConstruction.
