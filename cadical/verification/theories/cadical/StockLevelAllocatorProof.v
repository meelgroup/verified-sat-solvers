From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From skylabs.lang.cpp.logic Require Import builtins.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockQueueCallerProof
  StockScoreRemovalProof StockScoreShrinkProof StockControlVectorProof StockLevelMoveProof StockControlLimitsProof
  StockControlGrowthProof StockControlSlowAppendProof StockSplitAllocateProof StockSplitBufferFieldsProof.

Open Scope Z_scope.

Definition stock_level_allocator_type := Tnamed stock_level_allocator_class.
Definition stock_level_allocator_this := Ethis (Tptr stock_level_allocator_type).
Definition stock_level_allocator_const_self :=
  Ecast (Cnoop stock_allocator_const_ref) (Ederef stock_level_allocator_this stock_level_allocator_type).
Definition stock_level_allocator_limit :=
  Ecall (Ecast Cfun2ptr (Eglobal stock_allocator_traits_max_name stock_allocator_traits_max_type))
    [stock_level_allocator_const_self].
Definition stock_level_requested := stock_allocate_count "__n".
Definition stock_level_over_limit := Ebinop Bgt stock_level_requested stock_level_allocator_limit Tbool.
Definition stock_level_bad_length :=
  Ecall (Ecast Cfun2ptr (Eglobal "std::__throw_bad_array_new_length()"%cpp_name
    (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [])))) [].
Definition stock_level_constant_evaluated_type :=
  Tfunction (@FunctionType type CC_C Ar_Definite Tbool []).
Definition stock_level_constant_evaluated :=
  Ecall (Ecast Cfun2ptr (Eglobal "std::__1::__libcpp_is_constant_evaluated()"%cpp_name
    stock_level_constant_evaluated_type)) [].
Definition stock_level_sizeof := Esizeof (inl stock_level_type) Tulong.
Definition stock_level_element_count_name : globname := "std::__1::__element_count"%cpp_name.
Definition stock_level_element_count := Tenum stock_level_element_count_name.
Definition stock_level_libcpp_allocate_name : obj_name :=
  Ninst (Nscoped "std::__1"%cpp_name (Nfunction function_qualifiers.N "__libcpp_allocate"
    [stock_level_element_count; Tulong])) [Atype stock_level_type].
Definition stock_level_libcpp_allocate_type :=
  Tfunction (@FunctionType type CC_C Ar_Definite stock_level_pointer [stock_level_element_count; Tulong]).
Definition stock_level_request_as_elements :=
  Eexplicit_cast cast_style.functional stock_level_element_count
    (Ecast (Cintegral stock_level_element_count) stock_level_requested).
Definition stock_level_native_align := Eimplicit (Ealignof (inl stock_level_type) Tulong).
Definition stock_level_runtime_allocate :=
  Ecall (Ecast Cfun2ptr (Eglobal stock_level_libcpp_allocate_name stock_level_libcpp_allocate_type))
    [stock_level_request_as_elements; stock_level_native_align].
Definition stock_level_constant_allocate :=
  Eexplicit_cast cast_style.static stock_level_pointer
    (Ecast (Cbitcast stock_level_pointer)
      (Ecall (Ecast Cfun2ptr
        (Eglobal (Nglobal (Nop function_qualifiers.N (OONew false) [Tulong]))
          (Tfunction (@FunctionType type CC_C Ar_Definite (Tptr Tvoid) [Tulong]))))
        [Ebinop Bmul stock_level_requested stock_level_sizeof Tulong])).
Definition stock_level_allocator_ast :=
  Build_Method stock_level_pointer stock_level_allocator_class QM [("__n", Tulong)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow (Some (UserDefined (Sseq [
      Sdecl []; Sif None None stock_level_over_limit (Sexpr stock_level_bad_length) Sskip;
      Sif None None stock_level_constant_evaluated
        (Sseq [Sreturn (Some stock_level_constant_allocate)])
        (Sseq [Sreturn (Some stock_level_runtime_allocate)])]))).

Lemma stock_level_allocator_in_tu :
  stock_decision_tu.(symbols) !! stock_level_allocate_name =
    Some (Omethod stock_level_allocator_ast).
Proof. vm_compute. reflexivity. Qed.

Section NativeAllocator.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_level_allocator_const_self ρ (allocator : ptr) K :
    _this ρ = allocator ->
    reference_to stock_level_allocator_type allocator ** K allocator FreeTemps.id
    |-- wp_lval stock_decision_tu ρ stock_level_allocator_const_self K.
  Proof.
    intros Hthis. iIntros "[#Href HK]".
    unfold stock_level_allocator_const_self, stock_allocator_const_ref.
    iApply wp_lval_cast_noop. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_deref. unfold stock_level_allocator_this.
    iApply wp_operand_this. rewrite Hthis.
    iDestruct (observe (valid_ptr allocator) with "Href") as "#Hv".
    iSplitR; [iExact "Hv"|]. iSplitR; [iExact "Href"|].
    iSplitR; [rewrite (reference_to_erase (Tconst stock_level_allocator_type)); iExact "Href"|iExact "HK"].
  Qed.

  Local Lemma wp_stock_level_allocator_limit ρ (allocator : ptr) K :
    _this ρ = allocator -> size_of σ stock_level_type = Some 16%N ->
    denoteModule stock_decision_tu **
    reference_to stock_allocator_traits_max_type (_global stock_allocator_traits_max_name) **
    reference_to stock_level_allocator_type allocator **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* K (Vint stock_level_max_size) ft)
    |-- wp_operand stock_decision_tu ρ stock_level_allocator_limit K.
  Proof.
    intros Hthis Hsize. iIntros "(#Hmod & #Hfn & #Href & HK)".
    unfold stock_level_allocator_limit. iApply wp_operand_call. unfold wp_call.
    iIntros "%Hmodel". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_fun2ptr_cpp. iApply wp_lval_global.
    cbn [read_decl]. iSplitR.
    { rewrite -(reference_to_erase stock_allocator_traits_max_type). iExact "Hfn". }
    iExists (_global stock_allocator_traits_max_name). iSplitR; [done|].
    iIntros (pre post arg Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post arg; simpl.
    iIntros (pa). iApply wp_initialize_intro. cbn [qual_norm]. iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_level_allocator_const_self with "[$Href HK]"); [exact Hthis|].
    iSplitR; [done|]. iIntros "HA". iNext.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_allocator_traits_max_in_tu with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_allocator_traits_max_ast f_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok stock_decision_tu Hmodel stock_allocator_traits_max_ast
      (_global stock_allocator_traits_max_name) with "Hcode") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_allocator_traits_max pa allocator 1 with "[$Hmod $HA HK]"); [exact Hsize|].
    iIntros (rp) "HA Hret". rewrite -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (rewrite primR_anyR) in "HA". iFrame "HA".
    iApply interp_intro_id. rewrite operand_receive.unlock. iExists (Vint stock_level_max_size).
    iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hret". iFrame "Hret".
    iApply ("HK" with "[%]"). repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Local Lemma stock_allocator_ulong z :
    0 <= z <= 18446744073709551615 -> has_type_prop (Vint z) Tulong.
  Proof. rewrite -has_int_type /bitsize.bound /bitsize.min_val /=. lia. Qed.

  Definition stock_level_allocator_symbols (allocator : ptr) :=
    (denoteModule stock_decision_tu **
     reference_to stock_allocator_traits_max_type (_global stock_allocator_traits_max_name) **
     reference_to stock_level_allocator_type allocator)%I.

  Lemma wp_stock_level_over_limit ρ (allocator arg : ptr) count (P : mpred) K :
    _this ρ = allocator -> _local ρ "__n" = arg -> size_of σ stock_level_type = Some 16%N ->
    0 <= count <= 18446744073709551615 ->
    let A := stock_level_allocator_symbols allocator in
    let N := (arg |-> primR Tulong 1$m (Vint count))%I in
    A ** N ** P ** (Forall ft, [| ft_nop stock_decision_tu ft |] -* A -* N -* P -*
      K (Vbool (bool_decide (count > stock_level_max_size))) ft)
    |-- wp_operand stock_decision_tu ρ stock_level_over_limit K.
  Proof.
    intros Hthis Hlocal Hsize Hcount A N. iIntros "(HA & HN & HP & HK)".
    unfold stock_level_over_limit.
    iApply (wp_stock_heap_unsigned_binop _ Bgt _ _ count stock_level_max_size Tulong Tbool _ (A ** N ** P)%I
      with "[$HA $HN $HP HK]"); [reflexivity|reflexivity|eexists; split; reflexivity| | | |].
    - eapply eval_gt; [typeclasses eauto|constructor|apply stock_allocator_ulong, Hcount|].
      apply stock_allocator_ulong. unfold stock_level_max_size. lia.
    - intros Ke. iIntros "((HA & HN & HP) & HK)".
      iApply (wp_stock_allocate_count with "[$HN HA HP HK]"); [exact Hlocal|].
      iIntros "HN". iApply ("HK" with "[%] [$HA $HN $HP]"). apply ft_nop_id.
    - intros Ke. iIntros "(((#Hmod & #Hfn & #Href) & HN & HP) & HK)".
      iApply (wp_stock_level_allocator_limit with "[$Hmod $Hfn $Href HN HP HK]"); [exact Hthis|exact Hsize|].
      iIntros (ft Hft). iApply ("HK" with "[%] [$Hmod $Hfn $Href $HN $HP]"). exact Hft.
    - iIntros (ft Hft) "(HA & HN & HP)". iApply ("HK" with "[%] HA HN HP"). exact Hft.
  Qed.
End NativeAllocator.

Section AllocatorRuntime.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** The positive-size runtime path. The two remaining contracts are
      the runtime result of the constant-evaluation query and the exact
      low-level allocation expression. *)
  Theorem stock_level_allocate_runtime_contract (allocator : ptr) count
      (Before : mpred) (Allocated : ptr -> mpred) :
    size_of σ stock_level_type = Some 16%N -> 0 < count <= stock_level_max_size ->
    (forall ρ Ke, Before ** (Forall ft, [| ft_nop stock_decision_tu ft |] -* Before -* Ke (Vbool false) ft)
      |-- wp_operand stock_decision_tu ρ stock_level_constant_evaluated Ke) ->
    (forall ρ (arg : ptr) Ke, _local ρ "__n" = arg ->
      let N := (arg |-> primR Tulong 1$m (Vint count))%I in
      N ** Before ** (Forall (buffer : ptr) ft, [| ft_nop stock_decision_tu ft |] -*
        N -* Allocated buffer -* Ke (Vptr buffer) ft)
      |-- wp_operand stock_decision_tu ρ stock_level_runtime_allocate Ke) ->
    stock_level_allocate_contract stock_level_allocator_ast allocator count
      (stock_level_allocator_symbols allocator ** Before)%I Allocated.
  Proof.
    intros Hsize Hbounds Hruntime Halloc arg Q N.
    assert (Hulong : 0 <= count <= 18446744073709551615) by (unfold stock_level_max_size in Hbounds; lia).
    set (Done := (Forall (buffer rp : ptr), N -* Allocated buffer -*
      rp |-> primR stock_level_pointer 1$m (Vptr buffer) -* Q rp)%I).
    set (A := stock_level_allocator_symbols allocator).
    set (P := (A ** N ** Before ** Done)%I).
    iIntros "((#HA & HB) & HN & HQ)".
    iAssert P with "[HN HB HQ]" as "HP".
    { unfold P. iFrame "#∗". }
    iApply wp_method_intro. unfold stock_level_allocator_ast. cbn. iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [HP]"); [iIntros (rt); iApply Kmeth_to_Kcleanup|].
    iApply wp_stock_shrink_skip_decl.
    iApply (wp_block_if _ _ _ _ _ _ _ false P P with "HP").
    - intros Ke. iIntros "((#HA & HN & HB & HQ) & HK)".
      iApply (wp_stock_level_over_limit _ allocator arg count (Before ** Done)%I
        with "[$HA $HN $HB $HQ HK]"); [reflexivity|reflexivity|exact Hsize|exact Hulong|].
      iIntros (ft Hft) "_ HN [HB HQ]".
      assert (Hok : bool_decide (count > stock_level_max_size) = false) by (apply bool_decide_false; lia).
      rewrite Hok. iApply ("HK" with "[%] [$HA $HN $HB $HQ]"). exact Hft.
    - discriminate.
    - intros _. iApply wp_skip_seq.
      iApply (wp_block_if _ _ _ _ _ _ _ false P P).
      + intros Ke. iIntros "((#HA & HN & HB & HQ) & HK)".
        iApply (Hruntime with "[$HB HN HQ HK]").
        iIntros (ft Hft) "HB". iApply ("HK" with "[%] [$HA $HN $HB $HQ]"). exact Hft.
      + discriminate.
      + intros _. iIntros "(#HA & HN & HB & HQ)". iApply wp_seq.
        rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
        iModIntro. iNext. iModIntro. iIntros (rp).
        iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
        iApply (Halloc with "[$HN $HB HQ]"); [reflexivity|].
        iIntros (buffer ft Hft) "HN HM HR". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HR".
        iApply Hft. iNext. rewrite /Kseq /Kseq_inner /=.
        iModIntro. rewrite /KP /Kreturn_inner /=. iSplitR; [done|]. iNext. iApply ("HQ" with "HN HM HR").
  Qed.
End AllocatorRuntime.

Definition stock_level_element_bytes :=
  Ebinop Bmul
    (Eexplicit_cast cast_style.static Tulong
      (Ecast (Cintegral Tulong) (Ecast Cl2r (Evar "__n" stock_level_element_count))))
    stock_level_sizeof Tulong.
Definition stock_level_byte_decl :=
  Sdecl [Dvar "__size" Tulong (Some stock_level_element_bytes)].

Lemma stock_level_byte_decl_in_tu :
  (match stock_decision_tu.(symbols) !! stock_level_libcpp_allocate_name with
   | Some (Ofunction f) =>
      match f.(f_body) with Some (Impl (Sseq ss)) => hd_error ss | _ => None end
   | _ => None
   end) = Some stock_level_byte_decl.
Proof. vm_compute. reflexivity. Qed.

Lemma stock_level_element_representation :
  representation_type stock_decision_tu stock_level_element_count = Tulong.
Proof. vm_compute. reflexivity. Qed.

Lemma stock_level_byte_count_bound count :
  0 < count <= stock_level_max_size ->
  0 < count * 16 <= 18446744073709551615.
Proof. unfold stock_level_max_size. lia. Qed.

Section NativeAllocationOperands.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma stock_level_unsigned_cast_identity z :
    0 <= z <= 18446744073709551615 ->
    to_unsigned (int_rank.bitsize int_rank.Ilong) z = z.
  Proof. intros Hz. unfold to_unsigned. apply Z.mod_small. change (0 <= z < 18446744073709551616). lia. Qed.

  Lemma wp_stock_level_request_as_elements ρ (arg : ptr) count K :
    _local ρ "__n" = arg -> 0 < count <= stock_level_max_size ->
    let N := (arg |-> primR Tulong 1$m (Vint count))%I in
    N ** (N -* K (Vint count) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ stock_level_request_as_elements K.
  Proof.
    intros Hlocal Hcount N. iIntros "[HN HK]".
    unfold stock_level_request_as_elements. iApply wp_operand_explicit_cast.
    iApply wp_operand_cast_integral.
    iApply (wp_stock_allocate_count with "[$HN HK]"); [exact Hlocal|].
    iIntros "HN". iExists (Vint count). iSplitR.
    - iPureIntro. unfold conv_int. rewrite stock_level_element_representation. split.
      + apply stock_allocator_ulong. unfold stock_level_max_size in Hcount. lia.
      + symmetry. f_equal. apply stock_level_unsigned_cast_identity. unfold stock_level_max_size in Hcount. lia.
    - iApply ("HK" with "HN").
  Qed.

  Lemma wp_stock_level_native_align ρ K :
    align_of stock_level_type = Some 4%N ->
    K (Vint 4) FreeTemps.id |-- wp_operand stock_decision_tu ρ stock_level_native_align K.
  Proof.
    intros Halign. iIntros "HK". unfold stock_level_native_align.
    iApply wp_operand_implicit. iApply wp_operand_alignof. iExists 4%N.
    iSplitR; [done|]. iSplitR; [iPureIntro; apply stock_allocator_ulong; lia|iExact "HK"].
  Qed.

  Lemma wp_stock_level_element_bytes ρ (arg : ptr) count K :
    _local ρ "__n" = arg -> 0 < count <= stock_level_max_size -> size_of σ stock_level_type = Some 16%N ->
    let N := (arg |-> primR stock_level_element_count 1$m (Vint count))%I in
    N ** (Forall ft, [| ft_nop stock_decision_tu ft |] -* N -* K (Vint (count * 16)) ft)
    |-- wp_operand stock_decision_tu ρ stock_level_element_bytes K.
  Proof.
    intros Hlocal Hcount Hsize N.
    pose proof (stock_level_byte_count_bound count Hcount) as Hbytes.
    unfold stock_level_element_bytes.
    iApply (wp_stock_heap_unsigned_binop _ Bmul _ _ count 16 Tulong Tulong (Vint (count * 16)) N);
      [reflexivity|reflexivity|eexists; split; reflexivity| | |].
    - eapply eval_mul.
      + apply stock_allocator_ulong. unfold stock_level_max_size in Hcount. lia.
      + apply stock_allocator_ulong. lia.
      + cbn [arith_as]. symmetry. apply to_unsigned_bits_id. cbn. lia.
      + change (has_type_prop (Vint (count * 16)) Tulong). apply stock_allocator_ulong. lia.
    - intros Ke. iIntros "[HN HK]".
      iDestruct (observe (has_type (Vint count) stock_level_element_count) with "HN") as "#Hvalid".
      iEval (rewrite has_type_nonptr //) in "Hvalid". iDestruct "Hvalid" as %Htype.
      iApply wp_operand_explicit_cast. iApply wp_operand_cast_integral.
      iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_var.
      rewrite Hlocal. cbn [read_decl erase_qualifiers].
      iDestruct (observe (reference_to stock_level_element_count arg) with "HN") as "#Href".
      iSplitR; [iExact "Href"|]. iExists (Vint count). iSplit.
      + iExists (cQp.mk false 1). iFrame "HN".
      + iExists (Vint count). iSplitR.
        { iPureIntro. unfold conv_int. rewrite stock_level_element_representation. split; [exact Htype|].
          f_equal. symmetry. apply stock_level_unsigned_cast_identity. unfold stock_level_max_size in Hcount. lia. }
        iApply ("HK" with "[%] HN"). apply ft_nop_id.
    - intros Ke. iIntros "[HN HK]". unfold stock_level_sizeof.
      iApply wp_operand_sizeof. iExists 16%N. iSplitR; [done|].
      iSplitR; [iPureIntro; apply stock_allocator_ulong; lia|].
      iApply ("HK" with "[%] HN"). apply ft_nop_id.
  Qed.
End NativeAllocationOperands.

Lemma stock_level_libcpp_allocate_in_tu :
  exists f body,
    stock_decision_tu.(symbols) !! stock_level_libcpp_allocate_name = Some (Ofunction f) /\
    type_of_value (Ofunction f) = normalize_type stock_level_libcpp_allocate_type /\
    f_body f = Some body.
Proof. do 2 eexists. repeat split; vm_compute; reflexivity. Qed.

Section LibcppAllocatorCall.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_libcpp_allocate_contract (f : Func) count (Before : mpred) (Allocated : ptr -> mpred) :=
    forall (pe pa : ptr) (Q : ptr -> epred),
      let E := (pe |-> primR stock_level_element_count 1$m (Vint count))%I in
      let A := (pa |-> primR Tulong 1$m (Vint 4))%I in
      Before ** E ** A **
      (Forall (buffer rp : ptr), E -* A -* Allocated buffer -*
        rp |-> primR stock_level_pointer 1$m (Vptr buffer) -* Q rp)
      |-- wp_func stock_decision_tu f [pe; pa] Q.

  Lemma wp_stock_level_element_arg ρ (arg : ptr) count K :
    _local ρ "__n" = arg -> 0 < count <= stock_level_max_size ->
    let N := (arg |-> primR Tulong 1$m (Vint count))%I in
    N ** (Forall pe : ptr, N -* pe |-> primR stock_level_element_count 1$m (Vint count) -*
      K pe FreeTemps.id)
    |-- call.wp_arg stock_decision_tu ρ stock_level_element_count stock_level_request_as_elements K.
  Proof.
    intros Hlocal Hcount N. iIntros "[HN HK]". iIntros (pe).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_level_request_as_elements with "[$HN HK]"); [exact Hlocal|exact Hcount|].
    iIntros "HN HE". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HE".
    iApply ("HK" with "HN HE").
  Qed.

  Lemma wp_stock_level_align_arg ρ K :
    align_of stock_level_type = Some 4%N ->
    (Forall pa : ptr, pa |-> primR Tulong 1$m (Vint 4) -* K pa FreeTemps.id)
    |-- call.wp_arg stock_decision_tu ρ Tulong stock_level_native_align K.
  Proof.
    intros Halign. iIntros "HK". iIntros (pa).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply wp_stock_level_native_align; [exact Halign|].
    iIntros "HA". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HA". iApply ("HK" with "HA").
  Qed.

  Local Lemma wp_stock_level_runtime_args ρ (arg : ptr) count K :
    _local ρ "__n" = arg -> 0 < count <= stock_level_max_size -> align_of stock_level_type = Some 4%N ->
    let N := (arg |-> primR Tulong 1$m (Vint count))%I in
    N ** (Forall (pe pa : ptr) ft, [| ft_nop stock_decision_tu ft |] -*
      N -* pe |-> primR stock_level_element_count 1$m (Vint count) -*
      pa |-> primR Tulong 1$m (Vint 4) -* K [pe; pa] ft)
    |-- WPE.nd_seqs' 2 [
      call.wp_arg stock_decision_tu ρ stock_level_element_count stock_level_request_as_elements;
      call.wp_arg stock_decision_tu ρ Tulong stock_level_native_align] K.
  Proof.
    intros Hlocal Hcount Halign N. iIntros "[HN HK]". simpl.
    iIntros (pre post expr Hargs).
    destruct pre as [|unused [|extra [|more ?]]]; inversion Hargs; subst post expr; simpl.
    - iApply (wp_stock_level_element_arg with "[$HN HK]"); [exact Hlocal|exact Hcount|].
      iIntros (pe) "HN HE". iIntros (pre post expr Harg2).
      destruct pre as [|unused2 [|extra2 ?]]; inversion Harg2; subst post expr; simpl.
      iApply wp_stock_level_align_arg; [exact Halign|]. iIntros (pa) "HA".
      iApply ("HK" with "[%] HN HE HA"). repeat apply ft_nop_seq; apply ft_nop_id.
    - iApply wp_stock_level_align_arg; [exact Halign|]. iIntros (pa) "HA".
      iIntros (pre post expr Harg2).
      destruct pre as [|unused2 [|extra2 ?]]; inversion Harg2; subst post expr; simpl.
      iApply (wp_stock_level_element_arg with "[$HN HA HK]"); [exact Hlocal|exact Hcount|].
      iIntros (pe) "HN HE".
      iApply ("HK" with "[%] HN HE HA"). repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Theorem wp_stock_level_runtime_allocate ρ (arg : ptr) count f body
      (Before : mpred) (Allocated : ptr -> mpred) K :
    _local ρ "__n" = arg -> 0 < count <= stock_level_max_size -> align_of stock_level_type = Some 4%N ->
    stock_decision_tu.(symbols) !! stock_level_libcpp_allocate_name = Some (Ofunction f) ->
    type_of_value (Ofunction f) = normalize_type stock_level_libcpp_allocate_type -> f_body f = Some body ->
    stock_libcpp_allocate_contract f count Before Allocated ->
    let N := (arg |-> primR Tulong 1$m (Vint count))%I in
    denoteModule stock_decision_tu **
    reference_to stock_level_libcpp_allocate_type (_global stock_level_libcpp_allocate_name) ** N ** Before **
    (Forall (buffer : ptr) ft, [| ft_nop stock_decision_tu ft |] -* N -* Allocated buffer -* K (Vptr buffer) ft)
    |-- wp_operand stock_decision_tu ρ stock_level_runtime_allocate K.
  Proof.
    intros Hlocal Hcount Halign Hsymbol Htype Hbody Hallocate N.
    iIntros "(#Hmod & #Hfn & HN & HB & HK)".
    unfold stock_level_runtime_allocate. iApply wp_operand_call. unfold wp_call. iIntros "%Hmodel".
    unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_fun2ptr_cpp. iApply wp_lval_global.
    cbn [read_decl]. iSplitR.
    { rewrite -(reference_to_erase stock_level_libcpp_allocate_type). iExact "Hfn". }
    iExists (_global stock_level_libcpp_allocate_name). iSplitR; [done|].
    iApply (wp_stock_level_runtime_args with "[$HN HB HK]"); [exact Hlocal|exact Hcount|exact Halign|].
    iIntros (pe pa ft Hft) "HN HE HA". iNext.
    iDestruct (denoteModule_denoteSymbol _ _ _ Hsymbol with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; rewrite Hbody _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok stock_decision_tu Hmodel f (_global stock_level_libcpp_allocate_name)
      with "Hcode") as "Hcall".
    iEval (rewrite Htype) in "Hcall". iApply "Hcall".
    iApply (Hallocate pe pa with "[$HB $HE $HA HN HK]").
    iIntros (buffer rp) "HE HA HM HR".
    assert (Hdestroy : FreeTemps.seqs_rev (early_destroy stock_decision_tu
      (zip_with (fun '(ty, _) p => (ty, p))
        [(stock_level_element_count, stock_level_request_as_elements); (Tulong, stock_level_native_align)] [pe; pa])) =
      (FreeTemps.delete None Tulong pa >*> (FreeTemps.delete None stock_level_element_count pe >*> FreeTemps.id))%free)
      by reflexivity.
    rewrite Hdestroy -!interp_intro_seq -!interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "HA". iFrame "HA".
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "HE". iFrame "HE".
    iApply interp_intro_id. rewrite operand_receive.unlock. iExists (Vptr buffer).
    iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "HR". iFrame "HR".
    iApply ("HK" with "[%] HN HM"). repeat apply ft_nop_seq; first [exact Hft|apply ft_nop_id].
  Qed.
End LibcppAllocatorCall.

Section LevelAllocatorSuccess.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** Connect the size guard and native runtime branch to the
      pinned lower allocator, including its exact count and alignment. *)
  Theorem stock_level_allocate_runtime_success (allocator : ptr) count f body
      (Before : mpred) (Allocated : ptr -> mpred) :
    size_of σ stock_level_type = Some 16%N -> align_of stock_level_type = Some 4%N ->
    0 < count <= stock_level_max_size ->
    stock_decision_tu.(symbols) !! stock_level_libcpp_allocate_name = Some (Ofunction f) ->
    type_of_value (Ofunction f) = normalize_type stock_level_libcpp_allocate_type ->
    f_body f = Some body -> stock_libcpp_allocate_contract f count Before Allocated ->
    (forall ρ Ke, Before ** (Forall ft, [| ft_nop stock_decision_tu ft |] -* Before -* Ke (Vbool false) ft)
      |-- wp_operand stock_decision_tu ρ stock_level_constant_evaluated Ke) ->
    stock_level_allocate_contract stock_level_allocator_ast allocator count
      (stock_level_allocator_symbols allocator **
       denoteModule stock_decision_tu **
       reference_to stock_level_libcpp_allocate_type (_global stock_level_libcpp_allocate_name) ** Before)%I
      Allocated.
  Proof.
    intros Hsize Halign Hcount Hsymbol Htype Hbody Hlower Hruntime.
    apply stock_level_allocate_runtime_contract; [exact Hsize|exact Hcount| |].
    - intros ρ Ke. iIntros "((#Hmod & #Hfn & HB) & HK)".
      iApply (Hruntime with "[$HB HK]").
      iIntros (ft Hft) "HB". iApply ("HK" with "[%] [$Hmod $Hfn $HB]"). exact Hft.
    - intros ρ arg Ke Hlocal. cbn zeta. iIntros "(HN & (#Hmod & #Hfn & HB) & HK)".
      iApply (wp_stock_level_runtime_allocate _ arg count f body Before Allocated
        with "[$Hmod $Hfn $HN $HB HK]");
        [exact Hlocal|exact Hcount|exact Halign|exact Hsymbol|exact Htype|exact Hbody|exact Hlower|].
      iIntros (buffer ft Hft) "HN HM". iApply ("HK" with "[%] HN HM"). exact Hft.
  Qed.
End LevelAllocatorSuccess.

Definition stock_level_overalign_name : obj_name :=
  "std::__1::__is_overaligned_for_new(unsigned long)"%cpp_name.
Definition stock_level_overalign_test :=
  Ebinop Bgt (stock_allocate_count "__align") (Eint 16 Tulong) Tbool.
Definition stock_level_overalign_ast :=
  Build_Func Tbool [("__align", Tulong)]%pstring CC_C Ar_Definite
    exception_spec.NoThrow (Some (Impl (Sseq [Sreturn (Some stock_level_overalign_test)]))).

Lemma stock_level_overalign_in_tu :
  stock_decision_tu.(symbols) !! stock_level_overalign_name =
    Some (Ofunction stock_level_overalign_ast).
Proof. vm_compute. reflexivity. Qed.

Definition stock_level_new_name : obj_name := Nglobal (Nid "__builtin_operator_new").
Definition stock_level_new_type :=
  Tfunction (@FunctionType type CC_C Ar_Definite (Tptr Tvoid) [Tulong]).
Definition stock_level_new_ast :=
  Build_Func (Tptr Tvoid) [(localname.anon 0, Tulong)] CC_C Ar_Definite
    exception_spec.MayThrow (Some (Builtin "__builtin_operator_new")).

Lemma stock_level_new_in_tu :
  stock_decision_tu.(symbols) !! stock_level_new_name = Some (Ofunction stock_level_new_ast).
Proof. vm_compute. reflexivity. Qed.

Section OrdinaryNew.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_level_overalign_test ρ (arg : ptr) K :
    _local ρ "__align" = arg ->
    let A := (arg |-> primR Tulong 1$m (Vint 4))%I in
    A ** (Forall ft, [| ft_nop stock_decision_tu ft |] -* A -* K (Vbool false) ft)
    |-- wp_operand stock_decision_tu ρ stock_level_overalign_test K.
  Proof.
    intros Hlocal A. unfold stock_level_overalign_test.
    iApply (wp_stock_heap_unsigned_binop _ Bgt _ _ 4 16 Tulong Tbool (Vbool false) A);
      [reflexivity|reflexivity|eexists; split; reflexivity| | |].
    - change (eval_binop_pure stock_decision_tu Bgt Tulong Tulong Tbool
        (Vint 4) (Vint 16) (Vbool (bool_decide (4 > 16)))).
      eapply eval_gt; try typeclasses eauto; try constructor; apply stock_allocator_ulong; lia.
    - intros Ke. iIntros "[HA HK]".
      iApply (wp_stock_allocate_count with "[$HA HK]"); [exact Hlocal|].
      iIntros "HA". iApply ("HK" with "[%] HA"). apply ft_nop_id.
    - intros Ke. iIntros "[HA HK]". iApply wp_operand_int. iSplit.
      + iPureIntro. apply stock_allocator_ulong. lia.
      + iApply ("HK" with "[%] HA"). apply ft_nop_id.
  Qed.

  Theorem wp_stock_level_is_overaligned_for_new (arg : ptr) (Q : ptr -> epred) :
    let A := (arg |-> primR Tulong 1$m (Vint 4))%I in
    A ** (Forall rp : ptr, A -* rp |-> primR Tbool 1$m (Vbool false) -* Q rp)
    |-- wp_func stock_decision_tu stock_level_overalign_ast [arg] Q.
  Proof.
    intros A. iIntros "[HA HQ]". iApply wp_func_intro. unfold stock_level_overalign_ast. cbn.
    iNext. iApply wp_seq. rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_level_overalign_test with "[$HA HQ]"); [reflexivity|].
    iIntros (ft Hft) "HA HR". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HR".
    iApply Hft. iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. simpl. iNext. iApply ("HQ" with "HA HR").
  Qed.

  (** The successful allocation result supplied by the runtime. The wrapper
      proofs use this premise for the builtin's exact function type and byte count. *)
  Definition stock_level_new_success bytes (Before : mpred) (Allocated : ptr -> mpred) : Prop :=
    forall (Q : val -> epred),
      Before ** (Forall buffer : ptr, has_type (Vptr buffer) stock_level_pointer -*
        Allocated buffer -* Q (Vptr buffer))
      |-- wp_builtin "__builtin_operator_new" stock_level_new_type [Vint bytes] Q.

  Theorem wp_stock_level_operator_new (arg : ptr) bytes (Before : mpred)
      (Allocated : ptr -> mpred) (Q : ptr -> epred) :
    stock_level_new_success bytes Before Allocated ->
    let B := (arg |-> primR Tulong 1$m (Vint bytes))%I in
    Before ** B ** (Forall (buffer rp : ptr), has_type (Vptr buffer) stock_level_pointer -*
      Allocated buffer -* B -* rp |-> primR (Tptr Tvoid) 1$m (Vptr buffer) -* Q rp)
    |-- wp_func stock_decision_tu stock_level_new_ast [arg] Q.
  Proof.
    intros Hnew B. iIntros "(HP & HB & HQ)". iApply wp_func_intro. unfold stock_level_new_ast. cbn.
    iApply wp_builtin_func_intro. cbn [read_args].
    iExists (Vint bytes). iSplit.
    - iExists (cQp.mk false 1). iFrame "HB".
    - iApply (Hnew with "[$HP HB HQ]"). iIntros (buffer) "HT HA". iIntros (rp) "HR".
      iApply ("HQ" with "HT HA HB HR").
  Qed.
End OrdinaryNew.

Definition stock_level_overalign_type :=
  Tfunction (@FunctionType type CC_C Ar_Definite Tbool [Tulong]).
Definition stock_level_overalign_call :=
  Ecall (Ecast Cfun2ptr (Eglobal stock_level_overalign_name stock_level_overalign_type))
    [stock_allocate_count "__align"].
Definition stock_level_new_expr (fty : type) args :=
  Eexplicit_cast cast_style.static stock_level_pointer
    (Ecast (Cbitcast stock_level_pointer)
      (Ecall (Ecast (Cbuiltin2fun (Tptr fty)) (Eglobal stock_level_new_name fty)) args)).
Definition stock_level_ordinary_new := stock_level_new_expr stock_level_new_type [stock_allocate_count "__size"].
Definition stock_level_aligned_new :=
  let align_enum := Tenum "std::align_val_t"%cpp_name in
  stock_level_new_expr (Tfunction (@FunctionType type CC_C Ar_Definite (Tptr Tvoid) [Tulong; align_enum]))
    [stock_allocate_count "__size";
     Eexplicit_cast cast_style.static align_enum (Ecast (Cintegral align_enum) (stock_allocate_count "__align"))].
Definition stock_level_libcpp_allocate_ast :=
  Build_Func stock_level_pointer [("__n", stock_level_element_count); ("__align", Tulong)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow
    (Some (Impl (Sseq [
      stock_level_byte_decl;
      Sif None None stock_level_overalign_call (Sreturn (Some stock_level_aligned_new)) Sskip;
      Sreturn (Some stock_level_ordinary_new)]))).

Lemma stock_level_libcpp_allocate_exact :
  stock_decision_tu.(symbols) !! stock_level_libcpp_allocate_name =
    Some (Ofunction stock_level_libcpp_allocate_ast).
Proof. vm_compute. reflexivity. Qed.

Section LibcppOrdinaryNew.
  Context `{Σ : cpp_logic} {σ : genv}.

  Lemma wp_stock_level_size_arg ρ local (arg : ptr) bytes K :
    _local ρ local = arg ->
    let B := (arg |-> primR Tulong 1$m (Vint bytes))%I in
    B ** (Forall pa : ptr, B -* pa |-> primR Tulong 1$m (Vint bytes) -* K pa FreeTemps.id)
    |-- call.wp_arg stock_decision_tu ρ Tulong (stock_allocate_count local) K.
  Proof.
    intros Hlocal B. iIntros "[HB HK]". iIntros (pa).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_allocate_count with "[$HB HK]"); [exact Hlocal|].
    iIntros "HB HR". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HR".
    iApply ("HK" with "HB HR").
  Qed.

  Lemma wp_stock_level_overalign_call ρ (arg : ptr) K :
    _local ρ "__align" = arg ->
    let A := (arg |-> primR Tulong 1$m (Vint 4))%I in
    denoteModule stock_decision_tu **
    reference_to stock_level_overalign_type (_global stock_level_overalign_name) ** A **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* A -* K (Vbool false) ft)
    |-- wp_operand stock_decision_tu ρ stock_level_overalign_call K.
  Proof.
    intros Hlocal A. iIntros "(#Hmod & #Hfn & HA & HK)".
    unfold stock_level_overalign_call. iApply wp_operand_call. unfold wp_call.
    iIntros "%Hmodel". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_fun2ptr_cpp. iApply wp_lval_global. cbn [read_decl erase_qualifiers].
    iSplitR; [iExact "Hfn"|].
    iExists (_global stock_level_overalign_name). iSplitR; [done|].
    iIntros (pre post argument Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post argument; simpl.
    iApply (wp_stock_level_size_arg with "[$HA HK]"); [exact Hlocal|].
    iIntros (pa) "HA Harg". iNext.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_level_overalign_in_tu with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_level_overalign_ast f_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok stock_decision_tu Hmodel stock_level_overalign_ast
      (_global stock_level_overalign_name) with "Hcode") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_level_is_overaligned_for_new with "[$Harg HA HK]").
    iIntros (rp) "Harg HR". rewrite -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Harg". iFrame "Harg".
    iApply interp_intro_id. rewrite operand_receive.unlock. iExists (Vbool false).
    iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "HR". iFrame "HR".
    iApply ("HK" with "[%] HA"). repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Local Lemma wp_stock_level_ordinary_new ρ (arg : ptr) bytes (Before : mpred) (Allocated : ptr -> mpred) K :
    _local ρ "__size" = arg -> stock_level_new_success bytes Before Allocated ->
    let B := (arg |-> primR Tulong 1$m (Vint bytes))%I in
    denoteModule stock_decision_tu **
    reference_to stock_level_new_type (_global stock_level_new_name) ** B ** Before **
    (Forall (buffer : ptr) ft, [| ft_nop stock_decision_tu ft |] -* B -* Allocated buffer -* K (Vptr buffer) ft)
    |-- wp_operand stock_decision_tu ρ stock_level_ordinary_new K.
  Proof.
    intros Hlocal Hnew B. iIntros "(#Hmod & #Hfn & HB & HP & HK)".
    unfold stock_level_ordinary_new, stock_level_new_expr. iApply wp_operand_explicit_cast.
    iApply wp_operand_cast_bitcast. iApply wp_operand_call. unfold wp_call.
    iIntros "%Hmodel". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_builtin2fun_cpp. iApply wp_lval_global. cbn [read_decl erase_qualifiers].
    iSplitR; [iExact "Hfn"|].
    iExists (_global stock_level_new_name). iSplitR; [done|].
    iIntros (pre post argument Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post argument; simpl.
    iApply (wp_stock_level_size_arg with "[$HB HP HK]"); [exact Hlocal|].
    iIntros (pa) "HB Harg". iNext.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_level_new_in_tu with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_level_new_ast f_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok stock_decision_tu Hmodel stock_level_new_ast
      (_global stock_level_new_name) with "Hcode") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_level_operator_new pa bytes Before Allocated with "[$HP $Harg HB HK]"); [exact Hnew|].
    iIntros (buffer rp) "HT HM Harg HR". rewrite -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Harg". iFrame "Harg".
    iApply interp_intro_id. rewrite operand_receive.unlock. iExists (Vptr buffer).
    iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "HR". iFrame "HR HT".
    iApply ("HK" with "[%] HB HM"). repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.
End LibcppOrdinaryNew.

Section LibcppAllocatorBody.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_level_libcpp_symbols :=
    (denoteModule stock_decision_tu **
     reference_to stock_level_overalign_type (_global stock_level_overalign_name) **
     reference_to stock_level_new_type (_global stock_level_new_name))%I.

  Theorem stock_libcpp_allocate_ordinary count (Before : mpred) (Allocated : ptr -> mpred) :
    size_of σ stock_level_type = Some 16%N -> 0 < count <= stock_level_max_size ->
    stock_level_new_success (count * 16) Before Allocated ->
    stock_libcpp_allocate_contract stock_level_libcpp_allocate_ast count
      (stock_level_libcpp_symbols ** Before)%I Allocated.
  Proof.
    intros Hsize Hcount Hnew pe pa Q E A.
    set (Done := (Forall (buffer rp : ptr), E -* A -* Allocated buffer -*
      rp |-> primR stock_level_pointer 1$m (Vptr buffer) -* Q rp)%I).
    iIntros "((#Hsymbols & HP) & HE & HA & HD)".
    iApply wp_func_intro. unfold stock_level_libcpp_allocate_ast. cbn.
    iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [HP HE HA HD]"); [iIntros (rt); iApply Kmeth_to_Kcleanup|].
    unfold stock_level_byte_decl. rewrite wp_block_unfold wp_decls_eq /=.
    iModIntro. iNext. iIntros (ps).
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    iApply (wp_stock_level_element_bytes _ pe count with "[$HE HP HA HD]");
      [reflexivity|exact Hcount|exact Hsize|].
    iIntros (ft Hft) "HE HB". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HB".
    iApply Hft. do 2 iModIntro. iNext. iModIntro.
    set (B := (ps |-> primR Tulong 1$m (Vint (count * 16)))%I).
    set (P := (stock_level_libcpp_symbols ** E ** A ** B ** Before ** Done)%I).
    iApply (wp_block_if _ _ _ _ _ _ _ false P P with "[$Hsymbols $HE $HA $HB $HP $HD]").
    - intros Ke. iIntros "(((#Hmod & #Halign & #Hnew) & HE & HA & HB & HP & HD) & HK)".
      iApply (wp_stock_level_overalign_call _ pa with "[$Hmod $Halign $HA HE HB HP HD HK]"); [reflexivity|].
      iIntros (cleanup Hcleanup) "HA". iApply ("HK" with "[%] [$Hmod $Halign $Hnew $HE $HA $HB $HP $HD]"). exact Hcleanup.
    - discriminate.
    - intros _. iApply wp_skip_seq. iIntros "((#Hmod & #Halign & #Hnew) & HE & HA & HB & HP & HD)".
      rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
      iModIntro. iNext. iModIntro. iIntros (rp).
      iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
      iApply (wp_stock_level_ordinary_new _ ps (count * 16) Before Allocated with
        "[$Hmod $Hnew $HB $HP HE HA HD]"); [reflexivity|exact Hnew|].
      iIntros (buffer cleanup Hcleanup) "HB HM HR". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HR".
      iApply Hcleanup. iNext. rewrite /Kseq /Kseq_inner /=. iModIntro.
      rewrite /Kfree /Kfree_inner /=.
      rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete.
      iApply anyR_destroy_val_val; [reflexivity|].
      iEval (unfold B; rewrite primR_anyR) in "HB". iFrame "HB".
      iApply Kmeth_val_ret. iApply ("HD" with "HE HA HM HR").
  Qed.
End LibcppAllocatorBody.

Section NativeOrdinaryAllocation.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem stock_level_allocate_ordinary_success (allocator : ptr) count
      (Before : mpred) (Allocated : ptr -> mpred) :
    size_of σ stock_level_type = Some 16%N -> align_of stock_level_type = Some 4%N ->
    0 < count <= stock_level_max_size ->
    stock_level_new_success (count * 16) Before Allocated ->
    (forall ρ Ke, Before ** (Forall ft, [| ft_nop stock_decision_tu ft |] -* Before -* Ke (Vbool false) ft)
      |-- wp_operand stock_decision_tu ρ stock_level_constant_evaluated Ke) ->
    stock_level_allocate_contract stock_level_allocator_ast allocator count
      (stock_level_allocator_symbols allocator ** denoteModule stock_decision_tu **
       reference_to stock_level_libcpp_allocate_type (_global stock_level_libcpp_allocate_name) **
       (stock_level_libcpp_symbols ** Before))%I Allocated.
  Proof.
    intros Hsize Halign Hcount Hnew Hruntime.
    eapply stock_level_allocate_runtime_success; [exact Hsize|exact Halign|exact Hcount|
      exact stock_level_libcpp_allocate_exact|reflexivity|reflexivity| |].
    - apply stock_libcpp_allocate_ordinary; assumption.
    - intros ρ Ke. iIntros "([#Hsymbols HP] & HK)".
      iApply (Hruntime with "[$HP HK]").
      iIntros (ft Hft) "HP". iApply ("HK" with "[%] [$Hsymbols $HP]"). exact Hft.
  Qed.
End NativeOrdinaryAllocation.

Definition stock_level_consteval_name : obj_name :=
  "std::__1::__libcpp_is_constant_evaluated()"%cpp_name.
Definition stock_level_consteval_builtin : obj_name := Nglobal (Nid "__builtin_is_constant_evaluated").
Definition stock_level_consteval_builtin_ast :=
  Build_Func Tbool [] CC_C Ar_Definite exception_spec.NoThrow
    (Some (Builtin "__builtin_is_constant_evaluated")).
Definition stock_level_consteval_builtin_call :=
  Ecall (Ecast (Cbuiltin2fun (Tptr stock_level_constant_evaluated_type))
    (Eglobal stock_level_consteval_builtin stock_level_constant_evaluated_type)) [].
Definition stock_level_consteval_ast :=
  Build_Func Tbool [] CC_C Ar_Definite exception_spec.NoThrow
    (Some (Impl (Sseq [Sreturn (Some stock_level_consteval_builtin_call)]))).

Lemma stock_level_consteval_builtin_in_tu :
  stock_decision_tu.(symbols) !! stock_level_consteval_builtin = Some (Ofunction stock_level_consteval_builtin_ast).
Proof. vm_compute. reflexivity. Qed.

Lemma stock_level_consteval_in_tu :
  stock_decision_tu.(symbols) !! stock_level_consteval_name = Some (Ofunction stock_level_consteval_ast).
Proof. vm_compute. reflexivity. Qed.

Section ConstantEvaluationQuery.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_level_consteval_false : Prop :=
    forall (Q : val -> epred), Q (Vbool false)
      |-- wp_builtin "__builtin_is_constant_evaluated" stock_level_constant_evaluated_type [] Q.

  Local Lemma wp_stock_level_consteval_builtin_call ρ K :
    stock_level_consteval_false ->
    denoteModule stock_decision_tu **
    reference_to stock_level_constant_evaluated_type (_global stock_level_consteval_builtin) **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* K (Vbool false) ft)
    |-- wp_operand stock_decision_tu ρ stock_level_consteval_builtin_call K.
  Proof.
    intros Hruntime. iIntros "(#Hmod & #Hfn & HK)".
    unfold stock_level_consteval_builtin_call. iApply wp_operand_call. unfold wp_call.
    iIntros "%Hmodel". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_builtin2fun_cpp. iApply wp_lval_global. cbn [read_decl erase_qualifiers].
    iSplitR; [iExact "Hfn"|].
    iExists (_global stock_level_consteval_builtin). iSplitR; [done|]. iNext.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_level_consteval_builtin_in_tu with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_level_consteval_builtin_ast f_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok stock_decision_tu Hmodel stock_level_consteval_builtin_ast
      (_global stock_level_consteval_builtin) with "Hcode") as "Hcall".
    iApply "Hcall". iApply wp_func_intro. cbn [stock_level_consteval_builtin_ast].
    iApply wp_builtin_func_intro. cbn [read_args]. iApply Hruntime.
    iIntros (rp) "HR". iApply interp_intro_id. rewrite operand_receive.unlock. iExists (Vbool false).
    iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "HR". iFrame "HR".
    iApply ("HK" with "[%]"). repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Local Lemma wp_stock_level_consteval_func (Q : ptr -> epred) :
    stock_level_consteval_false ->
    denoteModule stock_decision_tu **
    reference_to stock_level_constant_evaluated_type (_global stock_level_consteval_builtin) **
    (Forall rp : ptr, rp |-> primR Tbool 1$m (Vbool false) -* Q rp)
    |-- wp_func stock_decision_tu stock_level_consteval_ast [] Q.
  Proof.
    intros Hruntime. iIntros "(#Hmod & #Hfn & HQ)".
    iApply wp_func_intro. unfold stock_level_consteval_ast. cbn.
    iNext. iApply wp_seq. rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_level_consteval_builtin_call with "[$Hmod $Hfn HQ]"); [exact Hruntime|].
    iIntros (ft Hft) "HR". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HR".
    iApply Hft. iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. simpl. iNext. iApply ("HQ" with "HR").
  Qed.

  Definition stock_level_consteval_symbols :=
    (denoteModule stock_decision_tu **
     reference_to stock_level_constant_evaluated_type (_global stock_level_consteval_name) **
     reference_to stock_level_constant_evaluated_type (_global stock_level_consteval_builtin))%I.

  Theorem wp_stock_level_constant_evaluated_runtime ρ K :
    stock_level_consteval_false ->
    stock_level_consteval_symbols **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* K (Vbool false) ft)
    |-- wp_operand stock_decision_tu ρ stock_level_constant_evaluated K.
  Proof.
    intros Hruntime. iIntros "((#Hmod & #Hfn & #Hbuiltin) & HK)".
    unfold stock_level_constant_evaluated. iApply wp_operand_call. unfold wp_call.
    iIntros "%Hmodel". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_fun2ptr_cpp. iApply wp_lval_global. cbn [read_decl erase_qualifiers].
    iSplitR; [iExact "Hfn"|].
    iExists (_global stock_level_consteval_name). iSplitR; [done|]. iNext.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_level_consteval_in_tu with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_level_consteval_ast f_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok stock_decision_tu Hmodel stock_level_consteval_ast
      (_global stock_level_consteval_name) with "Hcode") as "Hcall".
    iApply "Hcall". iApply (wp_stock_level_consteval_func with "[$Hmod $Hbuiltin HK]"); [exact Hruntime|].
    iIntros (rp) "HR". iApply interp_intro_id. rewrite operand_receive.unlock. iExists (Vbool false).
    iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "HR". iFrame "HR".
    iApply ("HK" with "[%]"). repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Definition stock_level_runtime_symbols (allocator : ptr) :=
    (stock_level_allocator_symbols allocator ** denoteModule stock_decision_tu **
     reference_to stock_level_libcpp_allocate_type (_global stock_level_libcpp_allocate_name) **
     (stock_level_libcpp_symbols ** stock_level_consteval_symbols))%I.

  Theorem stock_level_allocate_from_runtime_builtins (allocator : ptr) count
      (Before : mpred) (Allocated : ptr -> mpred) :
    size_of σ stock_level_type = Some 16%N -> align_of stock_level_type = Some 4%N ->
    0 < count <= stock_level_max_size ->
    stock_level_consteval_false ->
    stock_level_new_success (count * 16) Before Allocated ->
    stock_level_allocate_contract stock_level_allocator_ast allocator count
      (stock_level_runtime_symbols allocator ** Before)%I Allocated.
  Proof.
    intros Hsize Halign Hcount Hruntime Hnew arg Q N.
    iIntros "((#Hsymbols & HP) & HN & HQ)".
    iApply (stock_level_allocate_ordinary_success allocator count (stock_level_consteval_symbols ** Before)%I
      Allocated with "[$HN $HQ HP]"); [exact Hsize|exact Halign|exact Hcount| | |].
    - intros Qbuiltin. iIntros "((#Hsymbols & HB) & HQ)".
      iApply (Hnew with "[$HB HQ]"). iIntros (buffer) "HT HM". iApply ("HQ" with "HT HM").
    - intros ρ Ke. iIntros "((#Hsymbols & HB) & HK)".
      iApply (wp_stock_level_constant_evaluated_runtime with "[$Hsymbols HB HK]"); [exact Hruntime|].
      iIntros (ft Hft). iApply ("HK" with "[%] [$Hsymbols $HB]"). exact Hft.
    - unfold stock_level_runtime_symbols. iDestruct "Hsymbols" as "(#HA & #Hmod & #Hlower & #Hlibcpp & #Hconst)".
      iFrame "HA Hlower Hlibcpp Hconst HP". iExact "Hmod".
  Qed.
End ConstantEvaluationQuery.

Section NativeSplitAllocation.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_split_positive_body_from_runtime_builtins ρ
      (split allocator cap_arg start_arg : ptr) qs qc qa start count
      (Before : mpred) (Allocated : ptr -> mpred) (K : Kpred) :
    _this ρ = split -> _local ρ "__cap" = cap_arg -> _local ρ "__start" = start_arg ->
    size_of σ stock_level_type = Some 16%N -> align_of stock_level_type = Some 4%N ->
    0 <= start < count -> count <= stock_level_max_size ->
    stock_level_consteval_false ->
    let Memory buffer := (Allocated buffer ** valid_ptr (buffer .[ stock_level_type ! start ]) **
      valid_ptr (buffer .[ stock_level_type ! count ]))%I in
    stock_level_new_success (count * 16) Before Memory ->
    let R := stock_split_allocatorR split allocator qs qc qa in
    let N := (cap_arg |-> primR Tulong 1$m (Vint count))%I in
    let S := (start_arg |-> primR Tulong 1$m (Vint start))%I in
    reference_to stock_allocate_at_least_type (_global stock_allocate_at_least_name) ** R ** N ** S **
    stock_split_field_ptr split "__first_" |-> anyR stock_level_pointer 1$m **
    stock_split_field_ptr split "__begin_" |-> anyR stock_level_pointer 1$m **
    stock_split_field_ptr split "__end_" |-> anyR stock_level_pointer 1$m **
    stock_split_cap_ptr split |-> anyR stock_level_pointer 1$m **
    stock_level_runtime_symbols allocator ** Before **
    (Forall buffer : ptr, stock_split_contentsR split allocator buffer qs qc qa start count -*
      N -* S -* Memory buffer -* K Normal)
    |-- wp_block stock_decision_tu ρ stock_split_ctor_statements K.
  Proof.
    intros Hthis Hcap Hstart Hsize Halign Hbounds Hcount Hruntime Memory Hnew R N S.
    assert (Hsize_some : is_Some (size_of σ stock_level_type)) by (rewrite Hsize; eexists; reflexivity).
    iIntros "(#HA & HR & HN & HS & HF & HB & HE & HC & #Hsymbols & HP & HK)".
    iPoseProof "Hsymbols" as "HsymbolsCopy".
    iDestruct "HsymbolsCopy" as "(_ & #Hmod & _ & _ & _)".
    iApply (wp_stock_split_positive_body ρ split allocator cap_arg start_arg qs qc qa start count
      stock_level_allocator_ast _ (stock_level_runtime_symbols allocator ** Before)%I Allocated
      with "[$HA $HR $HN $HS $HF $HB $HE $HC Hsymbols HP HK]");
      [exact Hthis|exact Hcap|exact Hstart|exact Hbounds|exact Hsize_some|
       exact stock_level_allocator_in_tu|reflexivity|reflexivity| |].
    - apply stock_level_allocate_from_runtime_builtins; try assumption. lia.
    - iSplitR "HP HK"; [iExact "Hmod"|].
      iSplitL "HP"; [iFrame "HP"; iExact "Hsymbols"|iExact "HK"].
  Qed.
End NativeSplitAllocation.


(** The pinned constructor initializes the anonymous capacity record by
    indirect paths. BRiCk's [wpi_members] reports these as unsupported. *)
Lemma stock_split_cap_initializer_paths :
  (match stock_decision_tu.(symbols) !! stock_split_buffer_ctor_name,
         stock_decision_tu.(types) !! stock_split_buffer_class with
   | Some (Oconstructor ctor), Some (Gstruct s) =>
     match c_body ctor with
     | Some (UserDefined (inits, _)) =>
       Some (init_path <$> inits, nth_error (mem_name <$> s.(s_fields)) 3)
     | _ => None
     end
   | _, _ => None
   end) =
  let record := Nfirst_child "__cap_" in
  let path := [(record, stock_split_buffer_cap_class)] in
  Some (InitIndirect path <$> [field_name.Id "__cap_"; field_name.Id "__padding1_84_";
    field_name.Id "__alloc_"; field_name.Id "__padding2_84_"], Some record).
Proof. vm_compute. reflexivity. Qed.
