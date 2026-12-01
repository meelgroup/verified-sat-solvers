From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From skylabs.lang.cpp.logic Require Import builtins.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockQueueCallerProof StockQueueSearchProof
  StockScoreHeapProof StockControlAnnotationProof StockControlVectorProof StockControlLimitsProof StockControlConstructProof StockControlSlowAppendProof StockSplitAllocateProof
  StockLevelAllocatorProof StockLevelRelocationProof StockLevelMoveProof StockSplitBufferFieldsProof
  StockControlSwapProof StockSplitCleanupProof.

Open Scope Z_scope.

Definition stock_level_delete_name : obj_name := Nglobal (Nid "__builtin_operator_delete").
Definition stock_level_delete_unsized_type :=
  Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [stock_level_void_pointer]).
Definition stock_level_delete_storage :=
  Ecast (Cbitcast stock_level_void_pointer) (stock_level_relocate_pointer "__ptr").
Definition stock_level_delete_call fty args :=
  Ecall (Ecast (Cbuiltin2fun (Tptr fty)) (Eglobal stock_level_delete_name fty)) args.
Definition stock_level_delete_ordinary :=
  stock_level_delete_call stock_level_delete_unsized_type [stock_level_delete_storage].
Definition stock_level_delete_aligned :=
  let align_enum := Tenum "std::align_val_t"%cpp_name in
  stock_level_delete_call (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [stock_level_void_pointer; align_enum]))
    [stock_level_delete_storage;
     Eexplicit_cast cast_style.static align_enum (Ecast (Cintegral align_enum) (stock_allocate_count "__align"))].

Definition stock_level_libcpp_deallocate_name : obj_name :=
  Ninst (Nscoped "std::__1"%cpp_name (Nfunction function_qualifiers.N "__libcpp_deallocate"
    [stock_level_pointer; stock_level_element_count; Tulong])) [Atype stock_level_type].
Definition stock_level_libcpp_deallocate_type :=
  Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [stock_level_pointer; stock_level_element_count; Tulong]).
Definition stock_level_libcpp_deallocate_ast :=
  Build_Func Tvoid [("__ptr", stock_level_pointer); ("__n", stock_level_element_count); ("__align", Tulong)]%pstring
    CC_C Ar_Definite exception_spec.NoThrow (Some (Impl (Sseq [
      stock_level_byte_decl;
      Sif None None stock_level_overalign_call (Sreturn (Some stock_level_delete_aligned)) Sskip;
      Sreturn (Some stock_level_delete_ordinary)]))).

Lemma stock_level_libcpp_deallocate_in_tu :
  stock_decision_tu.(symbols) !! stock_level_libcpp_deallocate_name =
    Some (Ofunction stock_level_libcpp_deallocate_ast).
Proof. vm_compute. reflexivity. Qed.

Definition stock_level_delete_unsized_ast :=
  Build_Func Tvoid [(localname.anon 0, stock_level_void_pointer)] CC_C Ar_Definite exception_spec.NoThrow
    (Some (Builtin "__builtin_operator_delete")).

Lemma stock_level_delete_symbol_in_tu :
  stock_decision_tu.(symbols) !! stock_level_delete_name = Some (Ofunction stock_level_delete_unsized_ast).
Proof. vm_compute. reflexivity. Qed.

Section OrdinaryDelete.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** The runtime delete effect, at the builtin signature in the
      release extraction. The caller must supply the allocation base. *)
  Definition stock_level_delete_success (source : ptr) (Before After : mpred) : Prop :=
    forall (Q : val -> epred),
      Before ** (After -* Q Vvoid)
      |-- wp_builtin "__builtin_operator_delete" stock_level_delete_unsized_type [Vptr source] Q.

  Local Lemma wp_stock_level_delete_func (arg source : ptr) (Before After : mpred) (Q : ptr -> epred) :
    stock_level_delete_success source Before After ->
    let P := (arg |-> primR stock_level_void_pointer 1$m (Vptr source))%I in
    Before ** P ** (Forall rp : ptr, P -* After -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_func stock_decision_tu stock_level_delete_unsized_ast [arg] Q.
  Proof.
    intros Hdelete P. iIntros "(HB & HP & HQ)".
    iApply wp_func_intro. unfold stock_level_delete_unsized_ast. cbn.
    iApply wp_builtin_func_intro. cbn [read_args].
    iExists (Vptr source). iSplit.
    - iExists (cQp.mk false 1). iFrame "HP".
    - iApply (Hdelete with "[$HB HP HQ]"). iIntros "HA" (rp) "HR".
      iApply ("HQ" with "HP HA HR").
  Qed.

  Local Lemma wp_stock_level_delete_storage_arg ρ (arg source : ptr) K :
    _local ρ "__ptr" = arg ->
    let P := (arg |-> primR stock_level_pointer 1$m (Vptr source))%I in
    P ** (Forall pp : ptr, P -* pp |-> primR stock_level_void_pointer 1$m (Vptr source) -* K pp FreeTemps.id)
    |-- call.wp_arg stock_decision_tu ρ stock_level_void_pointer stock_level_delete_storage K.
  Proof.
    intros Hlocal P. iIntros "[HP HK]". iIntros (pp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    unfold stock_level_delete_storage. iApply wp_operand_cast_bitcast.
    iDestruct (observe (has_type (Vptr source) stock_level_pointer) with "HP") as "#Htype".
    iDestruct (stock_level_void_cast with "Htype") as "[#Hvoid _]".
    iApply (wp_stock_level_relocate_pointer with "[$HP HK]"); [exact Hlocal|].
    iIntros "HP". iFrame "Hvoid". iIntros "Harg".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
    iApply ("HK" with "HP Harg").
  Qed.

  Lemma wp_stock_level_delete_ordinary ρ (arg source : ptr) (Before After : mpred) K :
    _local ρ "__ptr" = arg -> stock_level_delete_success source Before After ->
    let P := (arg |-> primR stock_level_pointer 1$m (Vptr source))%I in
    denoteModule stock_decision_tu **
    reference_to stock_level_delete_unsized_type (_global stock_level_delete_name) ** P ** Before **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* P -* After -* K Vvoid ft)
    |-- wp_operand stock_decision_tu ρ stock_level_delete_ordinary K.
  Proof.
    intros Hptr Hdelete P. iIntros "(#Hmod & #Hfn & HP & HB & HK)".
    unfold stock_level_delete_ordinary, stock_level_delete_call. iApply wp_operand_call.
    unfold wp_call. iIntros "%Hmodel". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_builtin2fun_cpp. iApply wp_lval_global.
    cbn [read_decl erase_qualifiers]. iSplitR; [iExact "Hfn"|].
    iExists (_global stock_level_delete_name). iSplitR; [done|].
    iIntros (pre post argument Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post argument; simpl.
    iApply (wp_stock_level_delete_storage_arg with "[$HP HB HK]"); [exact Hptr|].
    iIntros (pa) "HP Harg". iNext.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_level_delete_symbol_in_tu with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_level_delete_unsized_ast f_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok stock_decision_tu Hmodel stock_level_delete_unsized_ast
      (_global stock_level_delete_name) with "Hcode") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_level_delete_func pa source Before After with "[$HB $Harg HP HK]"); [exact Hdelete|].
    iIntros (rp) "Harg HA HR". rewrite -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Harg". iFrame "Harg".
    iApply interp_intro_id. rewrite operand_receive.unlock. iExists Vvoid.
    iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "HR". iFrame "HR".
    iApply ("HK" with "[%] HP HA"). repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.
End OrdinaryDelete.

Section LibcppDeallocate.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_level_libcpp_deallocate_symbols :=
    (denoteModule stock_decision_tu **
     reference_to stock_level_overalign_type (_global stock_level_overalign_name) **
     reference_to stock_level_delete_unsized_type (_global stock_level_delete_name))%I.

  Theorem wp_stock_level_libcpp_deallocate (arg n align source : ptr) count (Before After : mpred) (Q : ptr -> epred) :
    size_of σ stock_level_type = Some 16%N -> 0 < count <= stock_level_max_size ->
    stock_level_delete_success source Before After ->
    let P := (arg |-> primR stock_level_pointer 1$m (Vptr source))%I in
    let N := (n |-> primR stock_level_element_count 1$m (Vint count))%I in
    let A := (align |-> primR Tulong 1$m (Vint 4))%I in
    stock_level_libcpp_deallocate_symbols ** P ** N ** A ** Before **
    (Forall rp : ptr, P -* N -* A -* After -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_func stock_decision_tu stock_level_libcpp_deallocate_ast [arg; n; align] Q.
  Proof.
    intros Hsize Hcount Hdelete P N A.
    set (Done := (Forall rp : ptr, P -* N -* A -* After -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)%I).
    iIntros "(#HS & HP & HN & HA & HB & HD)".
    iApply wp_func_intro. unfold stock_level_libcpp_deallocate_ast. cbn. iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [HP HN HA HB HD]"); [iIntros (rt); iApply Kmeth_to_Kcleanup|].
    unfold stock_level_byte_decl. rewrite wp_block_unfold wp_decls_eq /=.
    iModIntro. iNext. iIntros (size).
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    iApply (wp_stock_level_element_bytes _ n count with "[$HN HP HA HB HD]");
      [reflexivity|exact Hcount|exact Hsize|].
    iIntros (ft Hft) "HN Hsize". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hsize".
    iApply Hft. do 2 iModIntro. iNext. iModIntro.
    set (B := (size |-> primR Tulong 1$m (Vint (count * 16)))%I).
    set (R := (stock_level_libcpp_deallocate_symbols ** P ** N ** A ** B ** Before ** Done)%I).
    iApply (wp_block_if _ _ _ _ _ _ _ false R R with "[$HS $HP $HN $HA $Hsize $HB $HD]").
    - intros Ke. iIntros "(((#Hmod & #Hfn & #Hdelete) & HP & HN & HA & Hsize & HB & HD) & HK)".
      iApply (wp_stock_level_overalign_call _ align with "[$Hmod $Hfn $HA HP HN Hsize HB HD HK]");
        [reflexivity|].
      iIntros (cleanup Hcleanup) "HA".
      iApply ("HK" with "[%] [$Hmod $Hfn $Hdelete $HP $HN $HA $Hsize $HB $HD]"). exact Hcleanup.
    - discriminate.
    - intros _. iApply wp_skip_seq. iIntros "((#Hmod & _ & #Hdelete) & HP & HN & HA & Hsize & HB & HD)".
      rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
      iModIntro. iNext. iModIntro. iIntros (rp).
      iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
      iApply (wp_stock_level_delete_ordinary _ arg source Before After
        with "[$Hmod $Hdelete $HP $HB Hsize HN HA HD]"); [reflexivity|exact Hdelete|].
      iIntros (cleanup Hcleanup) "HP HM HR".
      iEval (rewrite tptsto_fuzzyR_Vvoid_primR) in "HR".
      iApply Hcleanup. iNext. rewrite /Kseq /Kseq_inner /=. iModIntro.
      rewrite /Kfree /Kfree_inner /=.
      rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete.
      iApply anyR_destroy_val_val; [reflexivity|].
      iEval (unfold B; rewrite primR_anyR) in "Hsize". iFrame "Hsize".
      iApply Kmeth_val_ret. iApply ("HD" with "HP HN HA HM HR").
  Qed.
End LibcppDeallocate.

Definition stock_level_allocator_deallocate_name : obj_name :=
  Nscoped stock_level_allocator_class (Nfunction function_qualifiers.N "deallocate" [stock_level_pointer; Tulong]).
Definition stock_level_allocator_deallocate_type :=
  Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [stock_level_pointer; Tulong]).
Definition stock_level_runtime_deallocate :=
  Ecall (Ecast Cfun2ptr (Eglobal stock_level_libcpp_deallocate_name stock_level_libcpp_deallocate_type))
    [stock_level_relocate_pointer "__p"; stock_level_request_as_elements; stock_level_native_align].
Definition stock_level_constant_deallocate :=
  Ecall (Ecast Cfun2ptr
    (Eglobal (Nglobal (Nop function_qualifiers.N (OODelete false) [stock_level_void_pointer]))
      stock_level_delete_unsized_type))
    [Ecast (Cbitcast stock_level_void_pointer) (stock_level_relocate_pointer "__p")].
Definition stock_level_allocator_deallocate_ast :=
  Build_Method Tvoid stock_level_allocator_class QM [("__p", stock_level_pointer); ("__n", Tulong)]%pstring
    CC_C Ar_Definite exception_spec.NoThrow (Some (UserDefined (Sseq [
      Sif None None stock_level_constant_evaluated (Sseq [Sexpr stock_level_constant_deallocate])
        (Sseq [Sexpr stock_level_runtime_deallocate])]))).

Lemma stock_level_allocator_deallocate_in_tu :
  stock_decision_tu.(symbols) !! stock_level_allocator_deallocate_name =
    Some (Omethod stock_level_allocator_deallocate_ast).
Proof. vm_compute. reflexivity. Qed.

Definition stock_level_allocator_deallocate_call :=
    Emember_call false (inl (stock_level_allocator_deallocate_name, Direct, stock_level_allocator_deallocate_type))
      (Evar "__a" stock_level_allocator_ref)
      [stock_level_relocate_pointer "__p"; stock_allocate_count "__n"].

Definition stock_level_traits_deallocate_ast :=
  Build_Func Tvoid [("__a", stock_level_allocator_ref); ("__p", stock_level_pointer); ("__n", Tulong)]%pstring
    CC_C Ar_Definite exception_spec.NoThrow (Some (Impl (Sseq [Sexpr stock_level_allocator_deallocate_call]))).

Lemma stock_level_traits_deallocate_in_tu :
  stock_decision_tu.(symbols) !! stock_split_deallocate_name = Some (Ofunction stock_level_traits_deallocate_ast).
Proof. vm_compute. reflexivity. Qed.

Section AllocatorDeallocate.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_level_deallocate_pointer_arg ρ (arg source : ptr) K :
    _local ρ "__p" = arg ->
    let P := (arg |-> primR stock_level_pointer 1$m (Vptr source))%I in
    P ** (Forall pp : ptr, P -* pp |-> primR stock_level_pointer 1$m (Vptr source) -* K pp FreeTemps.id)
    |-- call.wp_arg stock_decision_tu ρ stock_level_pointer (stock_level_relocate_pointer "__p") K.
  Proof.
    intros Hptr P. iIntros "[HP HK]". iIntros (pp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_level_relocate_pointer with "[$HP HK]"); [exact Hptr|].
    iIntros "HP HA". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HA".
    iApply ("HK" with "HP HA").
  Qed.

  Local Lemma wp_stock_level_runtime_deallocate_args ρ (arg n source : ptr) count K :
    _local ρ "__p" = arg -> _local ρ "__n" = n ->
    0 < count <= stock_level_max_size -> align_of stock_level_type = Some 4%N ->
    let P := (arg |-> primR stock_level_pointer 1$m (Vptr source))%I in
    let N := (n |-> primR Tulong 1$m (Vint count))%I in
    let A pa := (pa |-> primR stock_level_pointer 1$m (Vptr source))%I in
    let E pe := (pe |-> primR stock_level_element_count 1$m (Vint count))%I in
    let L pl := (pl |-> primR Tulong 1$m (Vint 4))%I in
    P ** N **
    (Forall (pa pe pl : ptr) ft, [| ft_nop stock_decision_tu ft |] -* P -* N -*
      A pa -* E pe -* L pl -* K [pa; pe; pl] ft)
    |-- WPE.nd_seqs' 3
      [call.wp_arg stock_decision_tu ρ stock_level_pointer (stock_level_relocate_pointer "__p");
       call.wp_arg stock_decision_tu ρ stock_level_element_count stock_level_request_as_elements;
       call.wp_arg stock_decision_tu ρ Tulong stock_level_native_align] K.
  Proof.
    intros Hptr Hn Hcount Halign P N A E L. iIntros "(HP & HN & HK)".
    iApply (wp_stock_construct_three_args _ _ _ (P ** N)%I A E L with "[$HP $HN HK]").
    - intros Ke. iIntros "((HP & HN) & HK)".
      iApply (wp_stock_level_deallocate_pointer_arg with "[$HP HN HK]"); [exact Hptr|].
      iIntros (pa) "HP HA".
      iApply ("HK" with "[%] [$HP $HN] HA"). apply ft_nop_id.
    - intros Ke. iIntros "((HP & HN) & HK)".
      iApply (wp_stock_level_element_arg with "[$HN HP HK]"); [exact Hn|exact Hcount|].
      iIntros (pe) "HN HE". iApply ("HK" with "[%] [$HP $HN] HE"). apply ft_nop_id.
    - intros Ke. iIntros "((HP & HN) & HK)".
      iApply wp_stock_level_align_arg; [exact Halign|].
      iIntros (pl) "HL". iApply ("HK" with "[%] [$HP $HN] HL"). apply ft_nop_id.
    - iIntros (pa pe pl ft Hft) "[HP HN] HA HE HL".
      iApply ("HK" with "[%] HP HN HA HE HL"). exact Hft.
  Qed.

  Definition stock_level_runtime_deallocate_symbols :=
    (stock_level_libcpp_deallocate_symbols **
     reference_to stock_level_libcpp_deallocate_type (_global stock_level_libcpp_deallocate_name))%I.

  Lemma wp_stock_level_runtime_deallocate ρ (arg n source : ptr) count (Before After : mpred) K :
    _local ρ "__p" = arg -> _local ρ "__n" = n ->
    size_of σ stock_level_type = Some 16%N -> align_of stock_level_type = Some 4%N ->
    0 < count <= stock_level_max_size -> stock_level_delete_success source Before After ->
    let P := (arg |-> primR stock_level_pointer 1$m (Vptr source))%I in
    let N := (n |-> primR Tulong 1$m (Vint count))%I in
    stock_level_runtime_deallocate_symbols ** P ** N ** Before **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* P -* N -* After -* K Vvoid ft)
    |-- wp_operand stock_decision_tu ρ stock_level_runtime_deallocate K.
  Proof.
    intros Hptr Hn Hsize Halign Hcount Hdelete P N.
    iIntros "((#(Hmod & Halign & Hdelete) & #Hfn) & HP & HN & HB & HK)".
    unfold stock_level_runtime_deallocate. iApply wp_operand_call. unfold wp_call.
    iIntros "%Hmodel". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_fun2ptr_cpp. iApply wp_lval_global.
    cbn [read_decl erase_qualifiers]. iSplitR; [iExact "Hfn"|].
    iExists (_global stock_level_libcpp_deallocate_name). iSplitR; [done|].
    iApply (wp_stock_level_runtime_deallocate_args with "[$HP $HN HB HK]");
      [exact Hptr|exact Hn|exact Hcount|exact Halign|].
    iIntros (pa pe pl ft Hft) "HP HN HA HE HL". iNext.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_level_libcpp_deallocate_in_tu with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_level_libcpp_deallocate_ast f_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok stock_decision_tu Hmodel stock_level_libcpp_deallocate_ast
      (_global stock_level_libcpp_deallocate_name) with "Hcode") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_level_libcpp_deallocate pa pe pl source count Before After
      with "[$Hmod $Halign $Hdelete $HA $HE $HL $HB HP HN HK]"); [exact Hsize|exact Hcount|exact Hdelete|].
    iIntros (rp) "HA HE HL HM HR".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_decision_tu
        (zip_with (fun '(ty, _) p => (ty, p))
          [(stock_level_pointer, stock_level_relocate_pointer "__p");
           (stock_level_element_count, stock_level_request_as_elements);
           (Tulong, stock_level_native_align)] [pa; pe; pl])) =
      (FreeTemps.delete None Tulong pl >*>
        (FreeTemps.delete None stock_level_element_count pe >*>
          (FreeTemps.delete None stock_level_pointer pa >*> FreeTemps.id)))%free) by reflexivity.
    rewrite Hdestroy -!interp_intro_seq -!interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "HL". iFrame "HL".
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "HE". iFrame "HE".
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "HA". iFrame "HA".
    iApply interp_intro_id. rewrite operand_receive.unlock. iExists Vvoid.
    iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "HR". iFrame "HR".
    iApply ("HK" with "[%] HP HN HM"). repeat apply ft_nop_seq; first [exact Hft|apply ft_nop_id].
  Qed.

  Theorem wp_stock_level_allocator_deallocate (allocator arg n source : ptr) count
      (Before After : mpred) (Q : ptr -> epred) :
    size_of σ stock_level_type = Some 16%N -> align_of stock_level_type = Some 4%N ->
    0 < count <= stock_level_max_size -> stock_level_consteval_false ->
    stock_level_delete_success source Before After ->
    let P := (arg |-> primR stock_level_pointer 1$m (Vptr source))%I in
    let N := (n |-> primR Tulong 1$m (Vint count))%I in
    stock_level_consteval_symbols ** stock_level_runtime_deallocate_symbols ** P ** N ** Before **
    (Forall rp : ptr, P -* N -* After -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_decision_tu stock_level_allocator_deallocate_ast [allocator; arg; n] Q.
  Proof.
    intros Hsize Halign Hcount Hruntime Hdelete P N.
    set (Done := (Forall rp : ptr, P -* N -* After -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)%I).
    set (F := (stock_level_consteval_symbols ** stock_level_runtime_deallocate_symbols ** P ** N ** Before ** Done)%I).
    iIntros "HF". iApply wp_method_intro. unfold stock_level_allocator_deallocate_ast. cbn.
    iNext. iApply wp_seq. iApply (wp_block_frame with "[] [HF]"); [iIntros (rt); iApply Kmeth_to_Kcleanup|].
    iApply (wp_block_if _ _ _ _ _ _ _ false F F with "HF").
    - intros Ke. iIntros "((#HC & #HL & HP & HN & HB & HD) & HK)".
      iApply (wp_stock_level_constant_evaluated_runtime with "[$HC HP HN HB HD HK]"); [exact Hruntime|].
      iIntros (ft Hft). iApply ("HK" with "[%] [$HC $HL $HP $HN $HB $HD]"). exact Hft.
    - discriminate.
    - intros _. iIntros "(_ & #HL & HP & HN & HB & HD)". iApply wp_seq.
      iApply (wp_block_expr_prval_val _ _ _ _ _ Vvoid
        (stock_level_runtime_deallocate_symbols ** P ** N ** Before ** Done)%I
        (P ** N ** After ** Done)%I with "[$HL $HP $HN $HB $HD]"); [reflexivity|reflexivity| |].
      + intros Ke. iIntros "((#HL & HP & HN & HB & HD) & HK)".
        iApply (wp_stock_level_runtime_deallocate _ arg n source count Before After
          with "[$HL $HP $HN $HB HD HK]");
          [reflexivity|reflexivity|exact Hsize|exact Halign|exact Hcount|exact Hdelete|].
        iIntros (ft Hft) "HP HN HA". iApply ("HK" with "[%] [$HP $HN $HA $HD]"). exact Hft.
      + iIntros "(HP & HN & HA & HD)". iApply wp_block_nil.
        rewrite /Kseq /Kseq_inner /=. iApply wp_block_nil.
        iApply (Kmeth_void_normal Q (P ** N ** After)%I with "[$HP $HN $HA HD]").
        iIntros (rp) "(HP & HN & HA) HR". iApply ("HD" with "HP HN HA HR").
  Qed.
End AllocatorDeallocate.

Section TraitsDeallocate.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_level_traits_deallocate_args ρ (arg n source : ptr) count K :
    _local ρ "__p" = arg -> _local ρ "__n" = n ->
    let P := (arg |-> primR stock_level_pointer 1$m (Vptr source))%I in
    let N := (n |-> primR Tulong 1$m (Vint count))%I in
    P ** N **
    (Forall (pp pn : ptr) ft, [| ft_nop stock_decision_tu ft |] -* P -* N -*
      pp |-> primR stock_level_pointer 1$m (Vptr source) -* pn |-> primR Tulong 1$m (Vint count) -* K [pp; pn] ft)
    |-- WPE.nd_seqs' 2
      [call.wp_arg stock_decision_tu ρ stock_level_pointer (stock_level_relocate_pointer "__p");
       call.wp_arg stock_decision_tu ρ Tulong (stock_allocate_count "__n")] K.
  Proof.
    intros Hptr Hn P N. iIntros "(HP & HN & HK)". simpl. iIntros (pre post arg0 Hargs).
    destruct pre as [|unused [|extra [|more ?]]]; inversion Hargs; subst post arg0; simpl.
    - iApply (wp_stock_level_deallocate_pointer_arg with "[$HP HN HK]"); [exact Hptr|].
      iIntros (pp) "HP Harg". iIntros (pre post arg0 Hrest).
      destruct pre as [|next_arg [|unexpected ?]]; inversion Hrest; subst post arg0; simpl.
      iApply (wp_stock_level_size_arg with "[$HN HP Harg HK]"); [exact Hn|].
      iIntros (pn) "HN Hnum". iApply ("HK" with "[%] HP HN Harg Hnum").
      repeat apply ft_nop_seq; apply ft_nop_id.
    - iApply (wp_stock_level_size_arg with "[$HN HP HK]"); [exact Hn|].
      iIntros (pn) "HN Hnum". iIntros (pre post arg0 Hrest).
      destruct pre as [|next_arg [|unexpected ?]]; inversion Hrest; subst post arg0; simpl.
      iApply (wp_stock_level_deallocate_pointer_arg with "[$HP HN Hnum HK]"); [exact Hptr|].
      iIntros (pp) "HP Harg". iApply ("HK" with "[%] HP HN Harg Hnum").
      repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Theorem wp_stock_level_traits_deallocate (alloc arg n allocator source : ptr) count
      (Before After : mpred) (Q : ptr -> epred) :
    size_of σ stock_level_type = Some 16%N -> align_of stock_level_type = Some 4%N ->
    0 < count <= stock_level_max_size -> stock_level_consteval_false ->
    stock_level_delete_success source Before After ->
    let A := (alloc |-> primR stock_level_allocator_ref 1$m (Vref allocator))%I in
    let P := (arg |-> primR stock_level_pointer 1$m (Vptr source))%I in
    let N := (n |-> primR Tulong 1$m (Vint count))%I in
    denoteModule stock_decision_tu ** stock_level_consteval_symbols ** stock_level_runtime_deallocate_symbols **
    A ** P ** N ** Before **
    (Forall rp : ptr, A -* P -* N -* After -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_func stock_decision_tu stock_level_traits_deallocate_ast [alloc; arg; n] Q.
  Proof.
    intros Hsize Halign Hcount Hruntime Hdelete A P N.
    iIntros "(#Hmod & #HC & #HL & HA & HP & HN & HB & HQ)".
    iApply wp_func_intro. unfold stock_level_traits_deallocate_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of type_of is_value_type].
    iApply wp_operand_member_call; [reflexivity|]. unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    cbn [read_arrow]. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_var. cbn [_local read_decl].
    iExists allocator. iSplit; [iExists (cQp.mk false 1); iFrame "HA"|].
    iApply (wp_stock_level_traits_deallocate_args with "[$HP $HN HA HB HQ]");
      [reflexivity|reflexivity|].
    iIntros (pp pn ft Hft) "HP HN Harg Hnum". unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_decision_tu stock_level_allocator_deallocate_name
      stock_level_allocator_deallocate_ast stock_level_allocator_class Tvoid
      [stock_level_pointer; Tulong] [allocator; pp; pn]
      with "[$Hmod HA HP HN Harg Hnum HB HQ]");
      [exact stock_level_allocator_deallocate_in_tu|reflexivity|eexists; reflexivity|].
    iApply (wp_stock_level_allocator_deallocate allocator pp pn source count Before After
      with "[$HC $HL $Harg $Hnum $HB HA HP HN HQ]");
      [exact Hsize|exact Halign|exact Hcount|exact Hruntime|exact Hdelete|].
    iIntros (rp) "Harg Hnum HAfter Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_decision_tu
        (zip_with (fun '(ty, _) p => (ty, p))
          [(stock_level_pointer, stock_level_relocate_pointer "__p"); (Tulong, stock_allocate_count "__n")] [pp; pn])) =
      (FreeTemps.delete None Tulong pn >*> (FreeTemps.delete None stock_level_pointer pp >*> FreeTemps.id))%free)
      by reflexivity.
    rewrite Hdestroy -!interp_intro_seq -!interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Hnum". iFrame "Hnum".
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Harg". iFrame "Harg".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists Vvoid. iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    iApply (ft_nop_seq stock_decision_tu _ _ Hft (ft_nop_id stock_decision_tu)).
    iApply wp_block_fupd_mono. iApply wp_block_nil.
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iIntros (rv) "Hret". iNext. iApply ("HQ" with "HA HP HN HAfter Hret").
  Qed.
End TraitsDeallocate.

Section SplitDeallocationCall.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_split_deallocate_symbols :=
    (denoteModule stock_decision_tu ** stock_level_consteval_symbols ** stock_level_runtime_deallocate_symbols **
     reference_to stock_split_deallocate_type (_global stock_split_deallocate_name))%I.

  Theorem wp_stock_split_deallocate ρ (split allocator source : ptr) qs qr qa qfirst qcap count
      (Before After : mpred) K :
    _this ρ = split -> size_of σ stock_level_type = Some 16%N -> align_of stock_level_type = Some 4%N ->
    0 < count <= stock_level_max_size -> stock_level_consteval_false ->
    stock_level_delete_success source Before After ->
    let P := stock_split_deallocateR split allocator source qs qr qa qfirst qcap count in
    stock_split_deallocate_symbols ** P ** Before **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* P -* After -* K Vvoid ft)
    |-- wp_operand stock_decision_tu ρ stock_split_deallocate K.
  Proof.
    intros Hthis Hsize Halign Hcount Hruntime Hdelete P.
    iIntros "((#Hmod & #HC & #HL & #Hfn) & HP & HB & HK)".
    unfold stock_split_deallocate. iApply wp_operand_call. unfold wp_call.
    iIntros "%Hmodel". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_fun2ptr_cpp. iApply wp_lval_global. cbn [read_decl erase_qualifiers].
    iSplitR; [iExact "Hfn"|].
    iExists (_global stock_split_deallocate_name). iSplitR; [done|].
    iApply (wp_stock_split_deallocate_args with "[$Hmod $HP HB HK]");
      [exact Hthis|rewrite Hsize; eexists; reflexivity|lia|].
    iIntros (pa pp pn ft Hft) "HP HA Harg Hnum". iNext.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_level_traits_deallocate_in_tu with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_level_traits_deallocate_ast f_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok stock_decision_tu Hmodel stock_level_traits_deallocate_ast
      (_global stock_split_deallocate_name) with "Hcode") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_level_traits_deallocate pa pp pn allocator source count Before After
      with "[HA Harg Hnum HB HP HK]"); [exact Hsize|exact Halign|exact Hcount|exact Hruntime|exact Hdelete|].
    iSplitR "HA Harg Hnum HB HP HK"; [iExact "Hmod"|].
    iSplitR "HA Harg Hnum HB HP HK"; [iExact "HC"|].
    iSplitR "HA Harg Hnum HB HP HK"; [iExact "HL"|].
    iFrame "HA Harg Hnum HB". iIntros (rp) "HA Harg Hnum HAfter Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_decision_tu
        (zip_with (fun '(ty, _) p => (ty, p))
          [(stock_level_allocator_ref, stock_split_allocator);
           (stock_level_pointer, Ecast Cl2r (stock_split_buffer_field "__first_"));
           (Tulong, stock_split_capacity_call)] [pa; pp; pn])) =
      (FreeTemps.delete None Tulong pn >*>
        (FreeTemps.delete None stock_level_pointer pp >*>
          (FreeTemps.delete None stock_level_allocator_ref pa >*> FreeTemps.id)))%free) by reflexivity.
    rewrite Hdestroy -!interp_intro_seq -!interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Hnum". iFrame "Hnum".
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Harg". iFrame "Harg".
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (rewrite primR_anyR) in "HA". iFrame "HA".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists Vvoid. iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    iApply ("HK" with "[%] HP HAfter"). repeat apply ft_nop_seq; first [exact Hft|apply ft_nop_id].
  Qed.

  (** The pinned destructor's release statement follows the clear call.
      Null storage is skipped and the non-null path calls ordinary delete. *)
  Theorem wp_stock_split_release ρ (split allocator source : ptr) qs qr qa qfirst qcap count
      (Before After : mpred) rest K :
    _this ρ = split -> size_of σ stock_level_type = Some 16%N -> align_of stock_level_type = Some 4%N ->
    stock_level_consteval_false ->
    (source <> nullptr -> 0 < count <= stock_level_max_size /\ stock_level_delete_success source Before After) ->
    let P := stock_split_deallocateR split allocator source qs qr qa qfirst qcap count in
    let Final := if bool_decide (source <> nullptr) then After else Before in
    stock_split_deallocate_symbols ** P ** Before ** (P -* Final -* wp_block stock_decision_tu ρ rest K)
    |-- wp_block stock_decision_tu ρ
          (Sif None None stock_split_storage_guard (Sexpr stock_split_deallocate) Sskip :: rest) K.
  Proof.
    intros Hthis Hsize Halign Hruntime Hrelease P Final.
    set (Done := (P -* Final -* wp_block stock_decision_tu ρ rest K)%I).
    set (F := (stock_split_deallocate_symbols ** P ** Before ** Done)%I).
    iIntros "HF".
    iApply (wp_block_if _ _ _ _ _ _ _ (bool_decide (source <> nullptr)) F F with "HF").
    - intros Ke. iIntros "((#HS & ((HO & HC & HF & HCp) & HA) & HB & HD) & HK)".
      iApply (wp_stock_split_storage_guard with "[$HO $HF HC HCp HA HB HD HK]"); [exact Hthis|].
      iIntros "HO HF". iApply ("HK" with "[%] [$HS $HO $HC $HF $HCp $HA $HB $HD]"). apply ft_nop_id.
    - intros Hnonnull.
      pose proof Hnonnull as Hnonzero. apply bool_decide_eq_true_1 in Hnonzero.
      destruct (Hrelease Hnonzero) as [Hcount Hdelete].
      iIntros "(#HS & HP & HB & HD)". iApply wp_expr. iNext.
      unfold wp_discard. cbn [valcat_of type_of is_value_type].
      iApply (wp_stock_split_deallocate _ split allocator source qs qr qa qfirst qcap count Before After
        with "[$HS $HP $HB HD]");
        [exact Hthis|exact Hsize|exact Halign|exact Hcount|exact Hruntime|exact Hdelete|].
      iIntros (ft Hft) "HP HA". iApply Hft.
      rewrite /Kseq /Kseq_inner /=.
      assert (Hfinal : Final = After) by (unfold Final; rewrite Hnonnull; reflexivity).
      iApply ("HD" with "HP [HA]"). rewrite Hfinal. iExact "HA".
    - intros Hnull. iApply wp_skip_seq. iIntros "(_ & HP & HB & HD)".
      assert (Hfinal : Final = Before) by (unfold Final; rewrite Hnull; reflexivity).
      iApply ("HD" with "HP [HB]"). rewrite Hfinal. iExact "HB".
  Qed.
End SplitDeallocationCall.

Section SplitDestructorStatements.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** Both pinned destructor statements execute on the post-swap empty
      range. The caller supplies the continuation for member teardown. *)
  Theorem wp_stock_split_dtor_empty_body ρ (split allocator source : ptr) qs qr qa qfirst qcap qb qe count
      (Before After : mpred) (K : Kpred) :
    _this ρ = split -> size_of σ stock_level_type = Some 16%N -> align_of stock_level_type = Some 4%N ->
    stock_level_consteval_false ->
    (source <> nullptr -> 0 < count <= stock_level_max_size /\ stock_level_delete_success source Before After) ->
    let P := stock_split_deallocateR split allocator source qs qr qa qfirst qcap count in
    let B := stock_split_beginR split source qb in
    let E := stock_split_endR split source qe in
    let Final := if bool_decide (source <> nullptr) then After else Before in
    stock_split_deallocate_symbols ** P ** B ** E ** Before **
    (P -* B -* E -* Final -* K Normal)
    |-- wp_block stock_decision_tu ρ stock_split_dtor_statements K.
  Proof.
    intros Hthis Hsize Halign Hruntime Hrelease P B E Final.
    set (Done := (P -* B -* E -* Final -* K Normal)%I).
    set (F := (stock_split_deallocate_symbols ** P ** B ** E ** Before ** Done)%I).
    iIntros "HF". unfold stock_split_dtor_statements.
    iApply (wp_block_expr_prval_val _ _ _ _ _ Vvoid F F with "HF"); [reflexivity|reflexivity| |].
    - intros Ke. iIntros "((#HS & ((HO & HR & HF & Hcap) & HA) & HBegin & HEnd & HB & HD) & HK)".
      iPoseProof "HS" as "HS2". iDestruct "HS2" as "(#Hmod & _ & _ & _)".
      iApply (wp_stock_split_clear_call _ split source qs qb qe 16%N
        with "[$Hmod $HO $HBegin $HEnd HR HF Hcap HA HB HD HK]");
        [exact Hthis|exact Hsize|lia|].
      iIntros (ft Hft) "HO HBegin HEnd".
      iApply ("HK" with "[%] [$HS $HO $HR $HF $Hcap $HA $HBegin $HEnd $HB $HD]"). exact Hft.
    - iIntros "(#HS & HP & HBegin & HEnd & HB & HD)".
      iApply (wp_stock_split_release _ split allocator source qs qr qa qfirst qcap count Before After
        with "[$HS $HP $HB HBegin HEnd HD]");
        [exact Hthis|exact Hsize|exact Halign|exact Hruntime|exact Hrelease|].
      iIntros "HP HF". iApply wp_block_nil. iApply ("HD" with "HP HBegin HEnd HF").
  Qed.
End SplitDestructorStatements.

Definition stock_split_padding_class ty : globname :=
  Ninst "std::__1::__compressed_pair_padding"%cpp_name [Atype ty; Avalue (Eint 1 Tbool)].
Definition stock_split_pointer_padding_class := stock_split_padding_class stock_level_pointer.
Definition stock_split_allocator_padding_class := stock_split_padding_class stock_level_allocator_ref.
Definition stock_split_default_dtor cls := Build_Dtor cls CC_C exception_spec.NoThrow (Some Defaulted).
Definition stock_split_padding_layout cls :=
  Build_Struct [] [] [] [] (Nscoped cls Ndtor) true None POD 1 1.

Lemma stock_split_pointer_padding_in_tu :
  stock_decision_tu.(types) !! stock_split_pointer_padding_class =
    Some (Gstruct (stock_split_padding_layout stock_split_pointer_padding_class)).
Proof. vm_compute. reflexivity. Qed.
Lemma stock_split_allocator_padding_in_tu :
  stock_decision_tu.(types) !! stock_split_allocator_padding_class =
    Some (Gstruct (stock_split_padding_layout stock_split_allocator_padding_class)).
Proof. vm_compute. reflexivity. Qed.
Lemma stock_split_pointer_padding_dtor_in_tu :
  stock_decision_tu.(symbols) !! Nscoped stock_split_pointer_padding_class Ndtor =
    Some (Odestructor (stock_split_default_dtor stock_split_pointer_padding_class)).
Proof. vm_compute. reflexivity. Qed.
Lemma stock_split_allocator_padding_dtor_in_tu :
  stock_decision_tu.(symbols) !! Nscoped stock_split_allocator_padding_class Ndtor =
    Some (Odestructor (stock_split_default_dtor stock_split_allocator_padding_class)).
Proof. vm_compute. reflexivity. Qed.

Definition stock_split_cap_dtor_name := Nscoped stock_split_buffer_cap_class Ndtor.
Definition stock_split_cap_layout :=
  Build_Struct []
    [mkMember (field_name.Id "__cap_") stock_level_pointer false None (Build_LayoutInfo 0);
     mkMember (field_name.Id "__padding1_84_") (Tnamed stock_split_pointer_padding_class) false None (Build_LayoutInfo 0);
     mkMember (field_name.Id "__alloc_") stock_level_allocator_ref false None (Build_LayoutInfo 64);
     mkMember (field_name.Id "__padding2_84_") (Tnamed stock_split_allocator_padding_class) false None (Build_LayoutInfo 0)]
    [] [] stock_split_cap_dtor_name true None Unspecified 16 8.
Definition stock_split_buffer_layout :=
  Build_Struct []
    [mkMember (field_name.Id "__first_") stock_level_pointer false None (Build_LayoutInfo 0);
     mkMember (field_name.Id "__begin_") stock_level_pointer false None (Build_LayoutInfo 64);
     mkMember (field_name.Id "__end_") stock_level_pointer false None (Build_LayoutInfo 128);
     mkMember (Nfirst_child "__cap_") (Tnamed stock_split_buffer_cap_class) false None (Build_LayoutInfo 192)]
    [] [] stock_split_dtor_name false None Unspecified 40 8.

Lemma stock_split_cap_layout_in_tu :
  stock_decision_tu.(types) !! stock_split_buffer_cap_class = Some (Gstruct stock_split_cap_layout).
Proof. vm_compute. reflexivity. Qed.
Lemma stock_split_cap_dtor_in_tu :
  stock_decision_tu.(symbols) !! stock_split_cap_dtor_name =
    Some (Odestructor (stock_split_default_dtor stock_split_buffer_cap_class)).
Proof. vm_compute. reflexivity. Qed.
Lemma stock_split_buffer_layout_in_tu :
  stock_decision_tu.(types) !! stock_split_buffer_class = Some (Gstruct stock_split_buffer_layout).
Proof. vm_compute. reflexivity. Qed.

Section SplitMemberTeardown.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_split_paddingR (record : ptr) :=
    ((record ,, _field (Field stock_split_buffer_cap_class (field_name.Id "__padding1_84_")))
       |-> structR stock_split_pointer_padding_class 1$m **
     (record ,, _field (Field stock_split_buffer_cap_class (field_name.Id "__padding2_84_")))
       |-> structR stock_split_allocator_padding_class 1$m)%I.

  Local Lemma wp_stock_split_padding_end cls (object : ptr) (K : epred) :
    stock_decision_tu.(types) !! cls = Some (Gstruct (stock_split_padding_layout cls)) ->
    stock_decision_tu.(symbols) !! Nscoped cls Ndtor = Some (Odestructor (stock_split_default_dtor cls)) ->
    denoteModule stock_decision_tu ** object |-> structR cls 1$m ** K
    |-- interp stock_decision_tu (FreeTemps.delete None (Tnamed cls) object) K.
  Proof.
    intros Hlayout Hsymbol. iIntros "(#Hmod & HO & HK)".
    iApply (wp_stock_named_scope_end cls (stock_split_padding_layout cls) (stock_split_default_dtor cls)
      None object (denoteModule stock_decision_tu ** object |-> structR cls 1$m)%I K
      with "[$Hmod $HO $HK]").
    - exact Hlayout.
    - exact Hsymbol.
    - reflexivity.
    - reflexivity.
    - eexists; reflexivity.
    - intros Q. iIntros "((#Hmod & HO) & HQ)".
      iApply (wp_stock_empty_default_dtor cls (stock_split_padding_layout cls) with "[$Hmod $HO $HQ]");
        [exact Hlayout|reflexivity|reflexivity|reflexivity].
  Qed.

  Definition stock_split_cap_membersR (split allocator cap : ptr) :=
    (stock_split_cap_record_ptr split |-> structR stock_split_buffer_cap_class 1$m **
     stock_split_allocator_ptr split |-> primR stock_level_allocator_ref 1$m (Vref allocator) **
     stock_split_cap_ptr split |-> primR stock_level_pointer 1$m (Vptr cap) **
     stock_split_paddingR (stock_split_cap_record_ptr split))%I.

  Local Lemma wp_stock_split_cap_dtor (split allocator cap : ptr) (Q : ptr -> epred) :
    let object := stock_split_cap_record_ptr split in
    denoteModule stock_decision_tu ** stock_split_cap_membersR split allocator cap **
    (Forall rp : ptr, object |-> tblockR (Tnamed stock_split_buffer_cap_class) 1$m -*
      rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_dtor stock_decision_tu (stock_split_default_dtor stock_split_buffer_cap_class) [object] Q.
  Proof.
    intros object. iIntros "(#Hmod & (HO & HA & HC & HP1 & HP2) & HQ)".
    iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iApply wp_dtor_intro. cbn [stock_split_default_dtor d_body d_class]. iNext.
    rewrite /Kreturn_void /Kreturn_void_inner /KP /=.
    iFrame "HO". unfold wpd_members. cbn [stock_split_cap_layout s_fields].
    rewrite -!interp_intro_seq.
    iApply (wp_stock_split_padding_end with "[$Hmod $HP2 HA HC HP1 HQ]");
      [exact stock_split_allocator_padding_in_tu|exact stock_split_allocator_padding_dtor_in_tu|].
    rewrite -interp_intro_delete. iSplitR; [done|].
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (unfold stock_split_allocator_ptr; rewrite primR_anyR) in "HA". iFrame "HA".
    iApply (wp_stock_split_padding_end with "[$Hmod $HP1 HC HQ]");
      [exact stock_split_pointer_padding_in_tu|exact stock_split_pointer_padding_dtor_in_tu|].
    rewrite -interp_intro_delete. iSplitR; [done|].
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (unfold stock_split_cap_ptr; rewrite primR_anyR) in "HC". iFrame "HC".
    iApply interp_intro_id. unfold wp_revert_identity.
    rewrite (stock_level_identity_empty _ _ true [stock_split_buffer_cap_class] Hmodel stock_split_cap_layout_in_tu eq_refl eq_refl)
      (stock_level_identity_empty _ _ false [] Hmodel stock_split_cap_layout_in_tu eq_refl eq_refl)
      !_at_emp.
    iSplitR; [done|]. iIntros "_".
    unfold wpd_bases. cbn [stock_split_cap_layout s_bases map FreeTemps.seqs_rev].
    iApply interp_intro_id. iIntros "Hstorage". iNext.
    iIntros (rp) "HR". iApply ("HQ" with "Hstorage HR").
  Qed.

  Local Lemma wp_stock_split_cap_scope_end (split allocator cap : ptr) (K : epred) :
    denoteModule stock_decision_tu ** stock_split_cap_membersR split allocator cap ** K
    |-- interp stock_decision_tu (FreeTemps.delete None (Tnamed stock_split_buffer_cap_class)
      (stock_split_cap_record_ptr split)) K.
  Proof.
    iIntros "(#Hmod & HP & HK)".
    iApply (wp_stock_named_scope_end stock_split_buffer_cap_class stock_split_cap_layout
      (stock_split_default_dtor stock_split_buffer_cap_class) None (stock_split_cap_record_ptr split)
      (denoteModule stock_decision_tu ** stock_split_cap_membersR split allocator cap)%I K
      with "[$Hmod $HP $HK]").
    - exact stock_split_cap_layout_in_tu.
    - exact stock_split_cap_dtor_in_tu.
    - reflexivity.
    - reflexivity.
    - eexists; reflexivity.
    - intros Q. iIntros "((#Hmod & HP) & HQ)".
      iApply (wp_stock_split_cap_dtor with "[$Hmod $HP $HQ]").
  Qed.

  (** The source-pinned destructor returns the split-buffer object's
      storage after releasing any old allocation and destroying its members. *)
  Theorem wp_stock_split_dtor_empty (split allocator source : ptr) count
      (Before After : mpred) (Q : ptr -> epred) :
    size_of σ stock_level_type = Some 16%N -> align_of stock_level_type = Some 4%N ->
    stock_level_consteval_false ->
    (source <> nullptr -> 0 < count <= stock_level_max_size /\ stock_level_delete_success source Before After) ->
    let P := stock_split_deallocateR split allocator source 1 1 1 1 1 count in
    let B := stock_split_beginR split source 1 in
    let E := stock_split_endR split source 1 in
    let Final := if bool_decide (source <> nullptr) then After else Before in
    stock_split_deallocate_symbols ** P ** B ** E **
    stock_split_paddingR (stock_split_cap_record_ptr split) ** Before **
    (Forall rp : ptr, split |-> tblockR stock_split_buffer_type 1$m -* Final -*
      rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_dtor stock_decision_tu stock_split_dtor_ast [split] Q.
  Proof.
    intros Hsize Halign Hruntime Hrelease P B E Final.
    iIntros "(#HS & HP & HB & HE & HPads & HBefore & HQ)".
    iPoseProof "HS" as "HS2". iDestruct "HS2" as "(#Hmod & _ & _ & _)".
    iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iApply wp_dtor_intro. cbn [stock_split_dtor_ast d_body d_class]. iNext. iApply wp_seq.
    iApply (wp_stock_split_dtor_empty_body _ split allocator source 1 1 1 1 1 1 1 count Before After
      with "[$HS $HP $HB $HE $HBefore HPads HQ]");
      [reflexivity|exact Hsize|exact Halign|exact Hruntime|exact Hrelease|].
    iIntros "((HO & HR & HF & HC) & HA) HB HE HFinal".
    rewrite /Kreturn_void /Kreturn_void_inner /KP /=.
    iFrame "HO". unfold wpd_members. cbn [stock_split_buffer_layout s_fields].
    rewrite -!interp_intro_seq.
    iApply (wp_stock_split_cap_scope_end _ allocator (source .[ stock_level_type ! count ])
      with "[$Hmod $HR $HA $HC $HPads HF HB HE HFinal HQ]").
    rewrite -!interp_intro_delete. iSplitR; [done|].
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (unfold stock_split_endR; rewrite primR_anyR) in "HE". iFrame "HE".
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (unfold stock_split_beginR; rewrite primR_anyR) in "HB". iFrame "HB".
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "HF". iFrame "HF".
    iApply interp_intro_id. unfold wp_revert_identity.
    rewrite (stock_level_identity_empty _ _ true [stock_split_buffer_class] Hmodel stock_split_buffer_layout_in_tu eq_refl eq_refl)
      (stock_level_identity_empty _ _ false [] Hmodel stock_split_buffer_layout_in_tu eq_refl eq_refl)
      !_at_emp.
    iSplitR; [done|]. iIntros "_".
    unfold wpd_bases. cbn [stock_split_buffer_layout s_bases map FreeTemps.seqs_rev].
    iApply interp_intro_id. iIntros "Hstorage". iNext.
    iIntros (rp) "HR". iApply ("HQ" with "Hstorage HFinal HR").
  Qed.

  Theorem wp_stock_split_scope_end (split allocator source : ptr) count
      (Before After : mpred) (K : epred) :
    size_of σ stock_level_type = Some 16%N -> align_of stock_level_type = Some 4%N ->
    stock_level_consteval_false ->
    (source <> nullptr -> 0 < count <= stock_level_max_size /\ stock_level_delete_success source Before After) ->
    let P := stock_split_deallocateR split allocator source 1 1 1 1 1 count in
    let B := stock_split_beginR split source 1 in
    let E := stock_split_endR split source 1 in
    let Final := if bool_decide (source <> nullptr) then After else Before in
    stock_split_deallocate_symbols ** P ** B ** E **
    stock_split_paddingR (stock_split_cap_record_ptr split) ** Before ** (Final -* K)
    |-- interp stock_decision_tu (FreeTemps.delete (Some "__v"%pstring) stock_split_buffer_type split) K.
  Proof.
    intros Hsize Halign Hruntime Hrelease P B E Final.
    iIntros "(#HS & HP & HB & HE & HPads & HBefore & HK)".
    iPoseProof "HS" as "HS2". iDestruct "HS2" as "(#Hmod & _ & _ & _)".
    rewrite -interp_intro_delete destroy_val_unfold /=.
    iModIntro. iNext. iApply wp_destroy_named_intro_struct; [exact stock_split_buffer_layout_in_tu|].
    iApply wp_destructor_intro. unfold wp_mfptr.
    iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_split_dtor_in_tu with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_split_dtor_ast d_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (dtor_at_ok stock_decision_tu Hmodel stock_split_dtor_ast
      (_global stock_split_dtor_name) with "Hcode") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_split_dtor_empty split allocator source count Before After
      with "[$HS $HP $HB $HE $HPads $HBefore HK]");
      [exact Hsize|exact Halign|exact Hruntime|exact Hrelease|].
    iIntros (rp) "Hstorage HFinal Hret". iExists Vvoid. iFrame "Hstorage Hret".
    iApply ("HK" with "HFinal").
  Qed.
End SplitMemberTeardown.

Definition stock_control_slow_return :=
  Sreturn (Some (indexed_buffer_read_on false stock_control_vector_class stock_level_type "__end_")).

Lemma stock_control_slow_return_in_tu :
  (match stock_decision_tu.(symbols) !! stock_control_slow_name with
   | Some (Omethod m) =>
     match m_body m with Some (UserDefined (Sseq ss)) => nth_error ss 4 | _ => None end
   | _ => None
   end) = Some stock_control_slow_return.
Proof. vm_compute. reflexivity. Qed.

Section SlowAppendReturn.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_control_slow_return ρ (vec split allocator source finish : ptr)
      qo qe count (Before After : mpred) (K : Kpred) :
    _this ρ = vec -> get_return_type ρ = stock_level_pointer ->
    size_of σ stock_level_type = Some 16%N -> align_of stock_level_type = Some 4%N ->
    stock_level_consteval_false ->
    (source <> nullptr -> 0 < count <= stock_level_max_size /\ stock_level_delete_success source Before After) ->
    let V := (vec |-> structR stock_control_vector_class qo$m)%I in
    let End := stock_control_endR vec finish qe in
    let P := stock_split_deallocateR split allocator source 1 1 1 1 1 count in
    let B := stock_split_beginR split source 1 in
    let E := stock_split_endR split source 1 in
    let Final := if bool_decide (source <> nullptr) then After else Before in
    V ** End ** stock_split_deallocate_symbols ** P ** B ** E **
    stock_split_paddingR (stock_split_cap_record_ptr split) ** Before **
    (Forall rp : ptr, V -* End -* Final -* rp |-> primR stock_level_pointer 1$m (Vptr finish) -* K (ReturnVal rp))
    |-- wp_block stock_decision_tu ρ [stock_control_slow_return]
      (Kfree stock_decision_tu
        (FreeTemps.id >*> FreeTemps.delete (Some "__v"%pstring) stock_split_buffer_type split)%free K).
  Proof.
    intros Hthis Hret Hsize Halign Hruntime Hrelease V End P B E Final.
    iIntros "(HV & HEnd & #Hsym & HP & HB & HE & HPads & HBefore & HK)".
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro.
    unfold stock_control_slow_return. iApply wp_return. rewrite Hret. iIntros (rp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_vector_endpoint stock_control_vector_class stock_level_type ρ vec finish qo qe false "__end_"
      with "[$HV $HEnd HP HB HE HPads HBefore HK]"); [reflexivity|exact Hthis|].
    iIntros "HV HEnd Hvalue".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hvalue".
    iApply interp_intro_id. iNext.
    rewrite /Kseq /Kseq_inner /KP /=. iModIntro.
    rewrite /Kfree /Kfree_inner /KP /= -interp_intro_seq -interp_intro_id.
    iApply (wp_stock_split_scope_end split allocator source count Before After
      with "[$Hsym $HP $HB $HE $HPads $HBefore HV HEnd Hvalue HK]");
      [exact Hsize|exact Halign|exact Hruntime|exact Hrelease|].
    iIntros "HFinal".
    iApply ("HK" with "HV HEnd HFinal Hvalue").
  Qed.
End SlowAppendReturn.

Definition stock_control_slow_epilogue := [Sexpr stock_control_slow_swap; stock_control_slow_return].

Lemma stock_control_slow_epilogue_in_tu :
  (match stock_decision_tu.(symbols) !! stock_control_slow_name with
   | Some (Omethod m) =>
     match m_body m with Some (UserDefined (Sseq ss)) => Some (drop 3 ss) | _ => None end
   | _ => None
   end) = Some stock_control_slow_epilogue.
Proof. vm_compute. reflexivity. Qed.

Section SlowAppendEpilogue.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_control_slow_epilogue ρ (vec split source dest split_first : ptr)
      qo qc old_size old_capacity new_size new_capacity qrel qmove qdestroy
      (Before Copied Released : mpred) (K : Kpred) :
    _this ρ = vec -> _local ρ "__v" = split -> get_return_type ρ = stock_level_pointer ->
    size_of σ stock_level_type = Some 16%N -> align_of stock_level_type = Some 4%N ->
    0 <= old_size <= stock_level_max_size ->
    0 <= old_capacity <= 9223372036854775807 ->
    0 <= new_size <= 9223372036854775807 ->
    0 <= new_capacity <= 9223372036854775807 ->
    stock_level_consteval_false ->
    stock_level_memcpy_success dest source (16 * old_size) Before Copied ->
    (source <> nullptr -> 0 < old_capacity <= stock_level_max_size /\ stock_level_delete_success source Copied Released) ->
    let finish := dest .[ stock_level_type ! new_size ] in
    let cap := dest .[ stock_level_type ! new_capacity ] in
    let V := (vec |-> structR stock_control_vector_class qo$m)%I in
    let C := (stock_control_capacity_address vec |-> structR stock_control_capacity_class qc$m)%I in
    let Bounds := stock_control_swap_boundsR stock_control_swap_vector_slot vec dest finish cap in
    let Alloc := stock_control_allocator_ptr vec in
    let Ref := (stock_split_allocator_ptr split |-> primR stock_level_allocator_ref 1$m (Vref Alloc))%I in
    let Traits := stock_level_relocate_traitsR qrel qmove qdestroy in
    let Final := if bool_decide (source <> nullptr) then Released else Copied in
    stock_control_slow_swap_inputR vec split source dest split_first qo qc 1 1
      old_size old_capacity new_size new_capacity qrel qmove qdestroy Before **
    stock_split_deallocate_symbols ** Ref ** stock_split_paddingR (stock_split_cap_record_ptr split) **
    (Forall rp : ptr, V -* C -* Bounds -* Traits -* Final -*
      rp |-> primR stock_level_pointer 1$m (Vptr finish) -* K (ReturnVal rp))
    |-- wp_block stock_decision_tu ρ stock_control_slow_epilogue
      (Kfree stock_decision_tu
        (FreeTemps.id >*> FreeTemps.delete (Some "__v"%pstring) stock_split_buffer_type split)%free K).
  Proof.
    intros Hthis Hlocal Htype Hsize Halign Hold Holdcap Hnew Hnewcap Hruntime Hcopy Hrelease.
    intros finish cap V C Bounds Alloc Ref Traits Final.
    iIntros "(HS & #Hsym & Href & HPads & HK)".
    unfold stock_control_slow_epilogue. rewrite wp_block_unfold.
    iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard. cbn [type_of valcat_of].
    iApply (wp_stock_control_slow_swap with "[$HS Href HPads HK]");
      [exact Hthis|exact Hlocal|exact Hsize|exact Hold|exact Holdcap|exact Hnew|exact Hnewcap|exact Hruntime|exact Hcopy|].
    iIntros (ft Hft) "Hresult". iApply Hft. cbn [Kseq Kseq_inner].
    iApply wp_block_fupd_mono.
    iEval (unfold stock_control_slow_swap_resultR) in "Hresult".
    iDestruct "Hresult" as "(HV & HC & HS & HSC & (HVb & HVe & HVc) & (HSb & HSe & HSc) & HF & HT & HCopy)".
    iAssert (stock_split_deallocateR split Alloc source 1 1 1 1 1 old_capacity)
      with "[HS HSC HF HSc Href]" as "HD".
    { unfold stock_split_deallocateR, stock_split_capacityR, stock_control_swap_slotR,
        stock_control_swap_buffer_slot. iFrame. }
    iApply (wp_stock_control_slow_return ρ vec split Alloc source finish qo 1 old_capacity Copied Released
      with "[$HV $HVe $Hsym $HD $HSb $HSe $HPads $HCopy HC HVb HVc HT HK]");
      [exact Hthis|exact Htype|exact Hsize|exact Halign|exact Hruntime|exact Hrelease|].
    iIntros (rp) "HV HVe HFinal Hret".
    iApply ("HK" with "HV HC [$HVb $HVe $HVc] HT HFinal Hret").
  Qed.
End SlowAppendEpilogue.

Definition stock_control_slow_after_init :=
  Sexpr stock_control_slow_construct :: Sexpr stock_control_slow_increment :: stock_control_slow_epilogue.

Lemma stock_control_slow_after_init_in_tu :
  (match stock_decision_tu.(symbols) !! stock_control_slow_name with
   | Some (Omethod m) =>
     match m_body m with Some (UserDefined (Sseq ss)) => Some (drop 1 ss) | _ => None end
   | _ => None
   end) = Some stock_control_slow_after_init.
Proof. vm_compute. reflexivity. Qed.

Section SlowAppendAfterInit.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_control_slow_after_init ρ (vec split source dest psource src : ptr)
      qo qc qarg q old_size old_capacity new_capacity qrel qmove qdestroy
      literal trail count min_trail (Before Copied Released : mpred) (K : Kpred) :
    _this ρ = vec -> _local ρ "__v" = split -> _local ρ "__args" = psource ->
    get_return_type ρ = stock_level_pointer ->
    size_of σ stock_level_type = Some 16%N -> align_of stock_level_type = Some 4%N ->
    0 <= old_size < stock_level_max_size ->
    0 <= old_capacity <= 9223372036854775807 ->
    old_size < new_capacity <= stock_level_max_size ->
    dest .[ stock_level_type ! old_size ] <> nullptr ->
    stock_level_consteval_false ->
    stock_level_memcpy_success dest source (16 * old_size) Before Copied ->
    (source <> nullptr -> 0 < old_capacity <= stock_level_max_size /\ stock_level_delete_success source Copied Released) ->
    let storage := dest .[ stock_level_type ! old_size ] in
    let finish := dest .[ stock_level_type ! (old_size + 1) ] in
    let cap := dest .[ stock_level_type ! new_capacity ] in
    let V := (vec |-> structR stock_control_vector_class qo$m)%I in
    let C := (stock_control_capacity_address vec |-> structR stock_control_capacity_class qc$m)%I in
    let Bounds := stock_control_swap_boundsR stock_control_swap_vector_slot vec dest finish cap in
    let Ref := (stock_split_allocator_ptr split |-> primR stock_level_allocator_ref 1$m
      (Vref (stock_control_allocator_ptr vec)))%I in
    let SrcRef := (psource |-> primR stock_level_reference qarg$m (Vref src))%I in
    let Src := stock_level_moveR src q literal trail count min_trail in
    let Traits := stock_level_relocate_traitsR qrel qmove qdestroy in
    let Entry object := stock_level_constructedR storage object literal trail count min_trail in
    let Final := if bool_decide (source <> nullptr) then Released else Copied in
    stock_control_slow_swap_inputR vec split source dest dest qo qc 1 1
      old_size old_capacity old_size new_capacity qrel qmove qdestroy Before **
    stock_control_construct_symbols ** stock_split_deallocate_symbols ** Ref **
    stock_split_paddingR (stock_split_cap_record_ptr split) ** SrcRef ** Src **
    valid_ptr finish ** storage |-> blockR 16 1$m ** storage |-> alignedR 4 **
    (Forall (object rp : ptr), V -* C -* Bounds -* Traits -* Final -* SrcRef -* Src -* Entry object -*
      rp |-> primR stock_level_pointer 1$m (Vptr finish) -* K (ReturnVal rp))
    |-- wp_block stock_decision_tu ρ stock_control_slow_after_init
      (Kfree stock_decision_tu
        (FreeTemps.id >*> FreeTemps.delete (Some "__v"%pstring) stock_split_buffer_type split)%free K).
  Proof.
    intros Hthis Hlocal Harg Htype Hsize Halign Hold Holdcap Hnew Hstorage Hruntime Hcopy Hrelease.
    intros storage finish cap V C Bounds Ref SrcRef Src Traits Entry Final.
    assert (Hsz : is_Some (size_of σ stock_level_type)) by (rewrite Hsize; eexists; reflexivity).
    assert (Hcount : 0 <= old_size <= stock_level_max_size) by lia.
    assert (Hfinish : 0 <= old_size + 1 <= 9223372036854775807) by (unfold stock_level_max_size in Hold; lia).
    assert (Hcap : 0 <= new_capacity <= 9223372036854775807) by (unfold stock_level_max_size in Hnew; lia).
    iIntros "(HS & #Hconstruct & #Hdelete & Href & HPads & Hsource & HSrc & #Hfinish & Hraw & Halign & HK)".
    iEval (unfold stock_control_slow_swap_inputR) in "HS".
    iDestruct "HS" as "(#Hmod & #Hann & #Hrel & #Hswap & #Hdest & #Halloc & HE & HCap & HT &
      HBefore & HS & HSC & HSb & HSe & HSc & HF)".
    iEval (unfold stock_control_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR;
      rewrite _at_sep _at_offsetR) in "HE".
    iDestruct "HE" as "([HV HVb] & HVe)". iDestruct "HCap" as "[HC HVc]".
    set (P := stock_control_slow_construct_argsR vec split psource storage src qo qc 1 1 qarg).
    iAssert P with "[HV HC HS HSe Hsource]" as "HP".
    { unfold P, stock_control_slow_construct_argsR, stock_control_allocatorR. iFrame "#∗". }
    unfold stock_control_slow_after_init. rewrite wp_block_unfold.
    iModIntro. iNext. iModIntro.
    iApply (wp_stock_control_slow_construct ρ vec split psource storage src qo qc 1 1 qarg q
      literal trail count min_trail
      with "[$Hconstruct $HP $HSrc $Hraw $Halign HVb HVe HVc HT HBefore HSC HSb HSc HF Href HPads HK]");
      [exact Hthis|exact Hlocal|exact Harg|exact Hsize|exact Halign|exact Hstorage|].
    iIntros (object) "((HV & HC & _) & HS & HSe & Hsource) HSrc HEntry".
    rewrite /Kseq /Kseq_inner /KP /= wp_block_unfold. iModIntro. iNext. iModIntro.
    iApply (wp_stock_control_slow_increment ρ split dest 1 old_size
      with "[$HS $HSe $Hfinish HV HC HVb HVe HVc HSC HSb HSc HF HT HBefore Hsource HSrc HEntry Href HPads HK]");
      [exact Hlocal|exact Hsz|].
    iIntros "HS HSe". cbn [Kseq Kseq_inner]. do 2 iApply wp_block_fupd_mono.
    set (Input := stock_control_slow_swap_inputR vec split source dest dest qo qc 1 1
      old_size old_capacity (old_size + 1) new_capacity qrel qmove qdestroy Before).
    iAssert Input with "[HV HVb HVe HC HVc HT HBefore HS HSC HSb HSe HSc HF]" as "HInput".
    { unfold Input, stock_control_slow_swap_inputR, stock_control_annotation_extentR,
        stock_libcpp_vector_extentR, indexed_bufferR, stock_control_capacityR.
      rewrite _at_sep _at_offsetR. iFrame "#∗". }
    iApply (wp_stock_control_slow_epilogue with "[$HInput $Hdelete $Href $HPads Hsource HSrc HEntry HK]");
      [exact Hthis|exact Hlocal|exact Htype|exact Hsize|exact Halign|exact Hcount|exact Holdcap|
       exact Hfinish|exact Hcap|exact Hruntime|exact Hcopy|exact Hrelease|].
    iIntros (rp) "HV HC HBounds HT HFinal Hret".
    iApply ("HK" with "HV HC HBounds HT HFinal Hsource HSrc HEntry Hret").
  Qed.
End SlowAppendAfterInit.
