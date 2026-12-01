From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From skylabs.lang.cpp.logic Require Import builtins.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockQueueCallerProof
  StockQueueSearchProof StockScoreHeapProof StockScoreRemovalProof StockSplitAllocateProof StockLevelMoveProof StockTrailDecisionProof
  StockTrailConstructProof StockTrailGrowthProof.

Open Scope Z_scope.

Definition stock_trail_allocate_name : obj_name :=
  Nscoped stock_trail_allocator_class (Nfunction function_qualifiers.N "allocate" [Tulong]).

Section AllocationContract.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_trail_allocate_contract (method : Method) (allocator : ptr) count
      (Before : mpred) (Allocated : ptr -> mpred) : Prop :=
    forall (arg : ptr) (Q : ptr -> epred),
      let N := (arg |-> primR Tulong 1$m (Vint count))%I in
      Before ** N **
      (Forall (buffer rp : ptr), N -* Allocated buffer -*
        rp |-> primR stock_trail_int_pointer 1$m (Vptr buffer) -* Q rp)
      |-- wp_method stock_propagation_tu method [allocator; arg] Q.

  Lemma wp_stock_trail_allocator_skip_decl ρ ss K :
    wp_block stock_propagation_tu ρ ss K |-- wp_block stock_propagation_tu ρ (Sdecl [] :: ss) K.
  Proof.
    iIntros "HK". rewrite (wp_block_unfold stock_propagation_tu ρ (Sdecl [] :: ss) K) wp_decls_eq /=.
    iModIntro. iIntros "!>". iNext.
    iModIntro. iApply (wp_block_frame with "[] HK").
    iIntros (rt) "HK". destruct rt; rewrite /Kfree /Kfree_inner /=;
      iApply (ft_nop_id stock_propagation_tu); iExact "HK".
  Qed.
End AllocationContract.

Definition stock_trail_allocator_type := Tnamed stock_trail_allocator_class.
Definition stock_trail_allocator_this := Ethis (Tptr stock_trail_allocator_type).
Definition stock_trail_allocator_const_self :=
  Ecast (Cnoop stock_trail_allocator_const_ref) (Ederef stock_trail_allocator_this stock_trail_allocator_type).
Definition stock_trail_allocator_limit :=
  Ecall (Ecast Cfun2ptr (Eglobal stock_trail_allocator_traits_max_name stock_trail_allocator_traits_max_type))
    [stock_trail_allocator_const_self].
Definition stock_trail_requested := stock_allocate_count "__n".
Definition stock_trail_over_limit := Ebinop Bgt stock_trail_requested stock_trail_allocator_limit Tbool.
Definition stock_trail_bad_length :=
  Ecall (Ecast Cfun2ptr (Eglobal "std::__throw_bad_array_new_length()"%cpp_name
    (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [])))) [].
Definition stock_trail_constant_evaluated_type :=
  Tfunction (@FunctionType type CC_C Ar_Definite Tbool []).
Definition stock_trail_constant_evaluated :=
  Ecall (Ecast Cfun2ptr (Eglobal "std::__1::__libcpp_is_constant_evaluated()"%cpp_name
    stock_trail_constant_evaluated_type)) [].
Definition stock_trail_sizeof := Esizeof (inl Tint) Tulong.
Definition stock_trail_element_count_name : globname := "std::__1::__element_count"%cpp_name.
Definition stock_trail_element_count := Tenum stock_trail_element_count_name.
Definition stock_trail_libcpp_allocate_name : obj_name :=
  Ninst (Nscoped "std::__1"%cpp_name (Nfunction function_qualifiers.N "__libcpp_allocate"
    [stock_trail_element_count; Tulong])) [Atype Tint].
Definition stock_trail_libcpp_allocate_type :=
  Tfunction (@FunctionType type CC_C Ar_Definite stock_trail_int_pointer [stock_trail_element_count; Tulong]).
Definition stock_trail_request_as_elements :=
  Eexplicit_cast cast_style.functional stock_trail_element_count
    (Ecast (Cintegral stock_trail_element_count) stock_trail_requested).
Definition stock_trail_native_align := Eimplicit (Ealignof (inl Tint) Tulong).
Definition stock_trail_runtime_allocate :=
  Ecall (Ecast Cfun2ptr (Eglobal stock_trail_libcpp_allocate_name stock_trail_libcpp_allocate_type))
    [stock_trail_request_as_elements; stock_trail_native_align].
Definition stock_trail_constant_allocate :=
  Eexplicit_cast cast_style.static stock_trail_int_pointer
    (Ecast (Cbitcast stock_trail_int_pointer)
      (Ecall (Ecast Cfun2ptr
        (Eglobal (Nglobal (Nop function_qualifiers.N (OONew false) [Tulong]))
          (Tfunction (@FunctionType type CC_C Ar_Definite (Tptr Tvoid) [Tulong]))))
        [Ebinop Bmul stock_trail_requested stock_trail_sizeof Tulong])).
Definition stock_trail_allocator_ast :=
  Build_Method stock_trail_int_pointer stock_trail_allocator_class QM [("__n", Tulong)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow (Some (UserDefined (Sseq [
      Sdecl []; Sif None None stock_trail_over_limit (Sexpr stock_trail_bad_length) Sskip;
      Sif None None stock_trail_constant_evaluated
        (Sseq [Sreturn (Some stock_trail_constant_allocate)])
        (Sseq [Sreturn (Some stock_trail_runtime_allocate)])]))).

Lemma stock_trail_allocator_in_tu :
  stock_propagation_tu.(symbols) !! stock_trail_allocate_name =
    Some (Omethod stock_trail_allocator_ast).
Proof. vm_compute. reflexivity. Qed.

Section NativeAllocator.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_trail_allocator_const_self ρ (allocator : ptr) K :
    _this ρ = allocator ->
    reference_to stock_trail_allocator_type allocator ** K allocator FreeTemps.id
    |-- wp_lval stock_propagation_tu ρ stock_trail_allocator_const_self K.
  Proof.
    intros Hthis. iIntros "[#Href HK]".
    unfold stock_trail_allocator_const_self, stock_trail_allocator_const_ref.
    iApply wp_lval_cast_noop. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_deref. unfold stock_trail_allocator_this.
    iApply wp_operand_this. rewrite Hthis.
    iDestruct (observe (valid_ptr allocator) with "Href") as "#Hv".
    iSplitR; [iExact "Hv"|]. iSplitR; [iExact "Href"|].
    iSplitR; [rewrite (reference_to_erase (Tconst stock_trail_allocator_type)); iExact "Href"|iExact "HK"].
  Qed.

  Local Lemma wp_stock_trail_allocator_limit ρ (allocator : ptr) K :
    _this ρ = allocator -> size_of σ Tint = Some 4%N ->
    denoteModule stock_propagation_tu **
    reference_to stock_trail_allocator_traits_max_type (_global stock_trail_allocator_traits_max_name) **
    reference_to stock_trail_allocator_type allocator **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* K (Vint stock_trail_max_size) ft)
    |-- wp_operand stock_propagation_tu ρ stock_trail_allocator_limit K.
  Proof.
    intros Hthis Hsize. iIntros "(#Hmod & #Hfn & #Href & HK)".
    unfold stock_trail_allocator_limit. iApply wp_operand_call. unfold wp_call.
    iIntros "%Hmodel". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_fun2ptr_cpp. iApply wp_lval_global.
    cbn [read_decl]. iSplitR.
    { rewrite -(reference_to_erase stock_trail_allocator_traits_max_type). iExact "Hfn". }
    iExists (_global stock_trail_allocator_traits_max_name). iSplitR; [done|].
    iIntros (pre post arg Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post arg; simpl.
    iIntros (pa). iApply wp_initialize_intro. cbn [qual_norm]. iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_trail_allocator_const_self with "[$Href HK]"); [exact Hthis|].
    iSplitR; [done|]. iIntros "HA". iNext.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_trail_allocator_traits_max_in_tu with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_trail_allocator_traits_max_ast f_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok stock_propagation_tu Hmodel stock_trail_allocator_traits_max_ast
      (_global stock_trail_allocator_traits_max_name) with "Hcode") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_trail_allocator_traits_max pa allocator 1 with "[$Hmod $HA HK]"); [exact Hsize|].
    iIntros (rp) "HA Hret". rewrite -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (rewrite primR_anyR) in "HA". iFrame "HA".
    iApply interp_intro_id. rewrite operand_receive.unlock. iExists (Vint stock_trail_max_size).
    iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hret". iFrame "Hret".
    iApply ("HK" with "[%]"). repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Local Lemma stock_allocator_ulong z :
    0 <= z <= 18446744073709551615 -> has_type_prop (Vint z) Tulong.
  Proof. rewrite -has_int_type /bitsize.bound /bitsize.min_val /=. lia. Qed.

  Definition stock_trail_allocator_symbols (allocator : ptr) :=
    (denoteModule stock_propagation_tu **
     reference_to stock_trail_allocator_traits_max_type (_global stock_trail_allocator_traits_max_name) **
     reference_to stock_trail_allocator_type allocator)%I.

  Lemma wp_stock_trail_over_limit ρ (allocator arg : ptr) count (P : mpred) K :
    _this ρ = allocator -> _local ρ "__n" = arg -> size_of σ Tint = Some 4%N ->
    0 <= count <= 18446744073709551615 ->
    let A := stock_trail_allocator_symbols allocator in
    let N := (arg |-> primR Tulong 1$m (Vint count))%I in
    A ** N ** P ** (Forall ft, [| ft_nop stock_propagation_tu ft |] -* A -* N -* P -*
      K (Vbool (bool_decide (count > stock_trail_max_size))) ft)
    |-- wp_operand stock_propagation_tu ρ stock_trail_over_limit K.
  Proof.
    intros Hthis Hlocal Hsize Hcount A N. iIntros "(HA & HN & HP & HK)".
    unfold stock_trail_over_limit.
    iApply (wp_stock_heap_unsigned_binop_in stock_propagation_tu _ Bgt _ _ count stock_trail_max_size Tulong Tbool _ (A ** N ** P)%I
      with "[$HA $HN $HP HK]"); [reflexivity|reflexivity|eexists; split; reflexivity| | | |].
    - eapply eval_gt; [typeclasses eauto|constructor|apply stock_allocator_ulong, Hcount|].
      apply stock_allocator_ulong. unfold stock_trail_max_size. lia.
    - intros Ke. iIntros "((HA & HN & HP) & HK)".
      iApply (wp_stock_allocate_count_in stock_propagation_tu with "[$HN HA HP HK]"); [exact Hlocal|].
      iIntros "HN". iApply ("HK" with "[%] [$HA $HN $HP]"). apply ft_nop_id.
    - intros Ke. iIntros "(((#Hmod & #Hfn & #Href) & HN & HP) & HK)".
      iApply (wp_stock_trail_allocator_limit with "[$Hmod $Hfn $Href HN HP HK]"); [exact Hthis|exact Hsize|].
      iIntros (ft Hft). iApply ("HK" with "[%] [$Hmod $Hfn $Href $HN $HP]"). exact Hft.
    - iIntros (ft Hft) "(HA & HN & HP)". iApply ("HK" with "[%] HA HN HP"). exact Hft.
  Qed.
End NativeAllocator.

Section AllocatorRuntime.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** The positive-size runtime path. The two remaining contracts are
      the runtime result of the constant-evaluation query and the exact
      low-level allocation expression. *)
  Theorem stock_trail_allocate_runtime_contract (allocator : ptr) count
      (Before : mpred) (Allocated : ptr -> mpred) :
    size_of σ Tint = Some 4%N -> 0 < count <= stock_trail_max_size ->
    (forall ρ Ke, Before ** (Forall ft, [| ft_nop stock_propagation_tu ft |] -* Before -* Ke (Vbool false) ft)
      |-- wp_operand stock_propagation_tu ρ stock_trail_constant_evaluated Ke) ->
    (forall ρ (arg : ptr) Ke, _local ρ "__n" = arg ->
      let N := (arg |-> primR Tulong 1$m (Vint count))%I in
      N ** Before ** (Forall (buffer : ptr) ft, [| ft_nop stock_propagation_tu ft |] -*
        N -* Allocated buffer -* Ke (Vptr buffer) ft)
      |-- wp_operand stock_propagation_tu ρ stock_trail_runtime_allocate Ke) ->
    stock_trail_allocate_contract stock_trail_allocator_ast allocator count
      (stock_trail_allocator_symbols allocator ** Before)%I Allocated.
  Proof.
    intros Hsize Hbounds Hruntime Halloc arg Q N.
    assert (Hulong : 0 <= count <= 18446744073709551615) by (unfold stock_trail_max_size in Hbounds; lia).
    set (Done := (Forall (buffer rp : ptr), N -* Allocated buffer -*
      rp |-> primR stock_trail_int_pointer 1$m (Vptr buffer) -* Q rp)%I).
    set (A := stock_trail_allocator_symbols allocator).
    set (P := (A ** N ** Before ** Done)%I).
    iIntros "((#HA & HB) & HN & HQ)".
    iAssert P with "[HN HB HQ]" as "HP".
    { unfold P. iFrame "#∗". }
    iApply wp_method_intro. unfold stock_trail_allocator_ast. cbn. iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [HP]"); [iIntros (rt); iApply Kmeth_to_Kcleanup|].
    iApply wp_stock_trail_allocator_skip_decl.
    iApply (wp_block_if _ _ _ _ _ _ _ false P P with "HP").
    - intros Ke. iIntros "((#HA & HN & HB & HQ) & HK)".
      iApply (wp_stock_trail_over_limit _ allocator arg count (Before ** Done)%I
        with "[$HA $HN $HB $HQ HK]"); [reflexivity|reflexivity|exact Hsize|exact Hulong|].
      iIntros (ft Hft) "_ HN [HB HQ]".
      assert (Hok : bool_decide (count > stock_trail_max_size) = false) by (apply bool_decide_false; lia).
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

Definition stock_trail_element_bytes :=
  Ebinop Bmul
    (Eexplicit_cast cast_style.static Tulong
      (Ecast (Cintegral Tulong) (Ecast Cl2r (Evar "__n" stock_trail_element_count))))
    stock_trail_sizeof Tulong.
Definition stock_trail_byte_decl :=
  Sdecl [Dvar "__size" Tulong (Some stock_trail_element_bytes)].

Lemma stock_trail_byte_decl_in_tu :
  (match stock_propagation_tu.(symbols) !! stock_trail_libcpp_allocate_name with
   | Some (Ofunction f) =>
      match f.(f_body) with Some (Impl (Sseq ss)) => hd_error ss | _ => None end
   | _ => None
   end) = Some stock_trail_byte_decl.
Proof. vm_compute. reflexivity. Qed.

Lemma stock_trail_element_representation :
  representation_type stock_propagation_tu stock_trail_element_count = Tulong.
Proof. vm_compute. reflexivity. Qed.

Lemma stock_trail_byte_count_bound count :
  0 < count <= stock_trail_max_size ->
  0 < count * 4 <= 18446744073709551615.
Proof. unfold stock_trail_max_size. lia. Qed.

Section NativeAllocationOperands.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma stock_trail_unsigned_cast_identity z :
    0 <= z <= 18446744073709551615 ->
    to_unsigned (int_rank.bitsize int_rank.Ilong) z = z.
  Proof. intros Hz. unfold to_unsigned. apply Z.mod_small. change (0 <= z < 18446744073709551616). lia. Qed.

  Lemma wp_stock_trail_request_as_elements ρ (arg : ptr) count K :
    _local ρ "__n" = arg -> 0 < count <= stock_trail_max_size ->
    let N := (arg |-> primR Tulong 1$m (Vint count))%I in
    N ** (N -* K (Vint count) FreeTemps.id)
    |-- wp_operand stock_propagation_tu ρ stock_trail_request_as_elements K.
  Proof.
    intros Hlocal Hcount N. iIntros "[HN HK]".
    unfold stock_trail_request_as_elements. iApply wp_operand_explicit_cast.
    iApply wp_operand_cast_integral.
    iApply (wp_stock_allocate_count_in stock_propagation_tu with "[$HN HK]"); [exact Hlocal|].
    iIntros "HN". iExists (Vint count). iSplitR.
    - iPureIntro. unfold conv_int. rewrite stock_trail_element_representation. split.
      + apply stock_allocator_ulong. unfold stock_trail_max_size in Hcount. lia.
      + symmetry. f_equal. apply stock_trail_unsigned_cast_identity. unfold stock_trail_max_size in Hcount. lia.
    - iApply ("HK" with "HN").
  Qed.

  Lemma wp_stock_trail_native_align ρ K :
    align_of Tint = Some 4%N ->
    K (Vint 4) FreeTemps.id |-- wp_operand stock_propagation_tu ρ stock_trail_native_align K.
  Proof.
    intros Halign. iIntros "HK". unfold stock_trail_native_align.
    iApply wp_operand_implicit. iApply wp_operand_alignof. iExists 4%N.
    iSplitR; [done|]. iSplitR; [iPureIntro; apply stock_allocator_ulong; lia|iExact "HK"].
  Qed.

  Lemma wp_stock_trail_element_bytes ρ (arg : ptr) count K :
    _local ρ "__n" = arg -> 0 < count <= stock_trail_max_size -> size_of σ Tint = Some 4%N ->
    let N := (arg |-> primR stock_trail_element_count 1$m (Vint count))%I in
    N ** (Forall ft, [| ft_nop stock_propagation_tu ft |] -* N -* K (Vint (count * 4)) ft)
    |-- wp_operand stock_propagation_tu ρ stock_trail_element_bytes K.
  Proof.
    intros Hlocal Hcount Hsize N.
    pose proof (stock_trail_byte_count_bound count Hcount) as Hbytes.
    unfold stock_trail_element_bytes.
    iApply (wp_stock_heap_unsigned_binop_in stock_propagation_tu _ Bmul _ _ count 4 Tulong Tulong (Vint (count * 4)) N);
      [reflexivity|reflexivity|eexists; split; reflexivity| | |].
    - eapply eval_mul.
      + apply stock_allocator_ulong. unfold stock_trail_max_size in Hcount. lia.
      + apply stock_allocator_ulong. lia.
      + cbn [arith_as]. symmetry. apply to_unsigned_bits_id. cbn. lia.
      + change (has_type_prop (Vint (count * 4)) Tulong). apply stock_allocator_ulong. lia.
    - intros Ke. iIntros "[HN HK]".
      iDestruct (observe (has_type (Vint count) stock_trail_element_count) with "HN") as "#Hvalid".
      iEval (rewrite has_type_nonptr //) in "Hvalid". iDestruct "Hvalid" as %Htype.
      iApply wp_operand_explicit_cast. iApply wp_operand_cast_integral.
      iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_var.
      rewrite Hlocal. cbn [read_decl erase_qualifiers].
      iDestruct (observe (reference_to stock_trail_element_count arg) with "HN") as "#Href".
      iSplitR; [iExact "Href"|]. iExists (Vint count). iSplit.
      + iExists (cQp.mk false 1). iFrame "HN".
      + iExists (Vint count). iSplitR.
        { iPureIntro. unfold conv_int. rewrite stock_trail_element_representation. split; [exact Htype|].
          f_equal. symmetry. apply stock_trail_unsigned_cast_identity. unfold stock_trail_max_size in Hcount. lia. }
        iApply ("HK" with "[%] HN"). apply ft_nop_id.
    - intros Ke. iIntros "[HN HK]". unfold stock_trail_sizeof.
      iApply wp_operand_sizeof. iExists 4%N. iSplitR; [done|].
      iSplitR; [iPureIntro; apply stock_allocator_ulong; lia|].
      iApply ("HK" with "[%] HN"). apply ft_nop_id.
  Qed.
End NativeAllocationOperands.

Section LibcppAllocatorCall.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_trail_libcpp_allocate_contract (f : Func) count (Before : mpred) (Allocated : ptr -> mpred) :=
    forall (pe pa : ptr) (Q : ptr -> epred),
      let E := (pe |-> primR stock_trail_element_count 1$m (Vint count))%I in
      let A := (pa |-> primR Tulong 1$m (Vint 4))%I in
      Before ** E ** A **
      (Forall (buffer rp : ptr), E -* A -* Allocated buffer -*
        rp |-> primR stock_trail_int_pointer 1$m (Vptr buffer) -* Q rp)
      |-- wp_func stock_propagation_tu f [pe; pa] Q.

  Lemma wp_stock_trail_element_arg ρ (arg : ptr) count K :
    _local ρ "__n" = arg -> 0 < count <= stock_trail_max_size ->
    let N := (arg |-> primR Tulong 1$m (Vint count))%I in
    N ** (Forall pe : ptr, N -* pe |-> primR stock_trail_element_count 1$m (Vint count) -*
      K pe FreeTemps.id)
    |-- call.wp_arg stock_propagation_tu ρ stock_trail_element_count stock_trail_request_as_elements K.
  Proof.
    intros Hlocal Hcount N. iIntros "[HN HK]". iIntros (pe).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_trail_request_as_elements with "[$HN HK]"); [exact Hlocal|exact Hcount|].
    iIntros "HN HE". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HE".
    iApply ("HK" with "HN HE").
  Qed.

  Lemma wp_stock_trail_align_arg ρ K :
    align_of Tint = Some 4%N ->
    (Forall pa : ptr, pa |-> primR Tulong 1$m (Vint 4) -* K pa FreeTemps.id)
    |-- call.wp_arg stock_propagation_tu ρ Tulong stock_trail_native_align K.
  Proof.
    intros Halign. iIntros "HK". iIntros (pa).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply wp_stock_trail_native_align; [exact Halign|].
    iIntros "HA". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HA". iApply ("HK" with "HA").
  Qed.

  Local Lemma wp_stock_trail_runtime_args ρ (arg : ptr) count K :
    _local ρ "__n" = arg -> 0 < count <= stock_trail_max_size -> align_of Tint = Some 4%N ->
    let N := (arg |-> primR Tulong 1$m (Vint count))%I in
    N ** (Forall (pe pa : ptr) ft, [| ft_nop stock_propagation_tu ft |] -*
      N -* pe |-> primR stock_trail_element_count 1$m (Vint count) -*
      pa |-> primR Tulong 1$m (Vint 4) -* K [pe; pa] ft)
    |-- WPE.nd_seqs' 2 [
      call.wp_arg stock_propagation_tu ρ stock_trail_element_count stock_trail_request_as_elements;
      call.wp_arg stock_propagation_tu ρ Tulong stock_trail_native_align] K.
  Proof.
    intros Hlocal Hcount Halign N. iIntros "[HN HK]". simpl.
    iIntros (pre post expr Hargs).
    destruct pre as [|unused [|extra [|more ?]]]; inversion Hargs; subst post expr; simpl.
    - iApply (wp_stock_trail_element_arg with "[$HN HK]"); [exact Hlocal|exact Hcount|].
      iIntros (pe) "HN HE". iIntros (pre post expr Harg2).
      destruct pre as [|unused2 [|extra2 ?]]; inversion Harg2; subst post expr; simpl.
      iApply wp_stock_trail_align_arg; [exact Halign|]. iIntros (pa) "HA".
      iApply ("HK" with "[%] HN HE HA"). repeat apply ft_nop_seq; apply ft_nop_id.
    - iApply wp_stock_trail_align_arg; [exact Halign|]. iIntros (pa) "HA".
      iIntros (pre post expr Harg2).
      destruct pre as [|unused2 [|extra2 ?]]; inversion Harg2; subst post expr; simpl.
      iApply (wp_stock_trail_element_arg with "[$HN HA HK]"); [exact Hlocal|exact Hcount|].
      iIntros (pe) "HN HE".
      iApply ("HK" with "[%] HN HE HA"). repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Theorem wp_stock_trail_runtime_allocate ρ (arg : ptr) count f body
      (Before : mpred) (Allocated : ptr -> mpred) K :
    _local ρ "__n" = arg -> 0 < count <= stock_trail_max_size -> align_of Tint = Some 4%N ->
    stock_propagation_tu.(symbols) !! stock_trail_libcpp_allocate_name = Some (Ofunction f) ->
    type_of_value (Ofunction f) = normalize_type stock_trail_libcpp_allocate_type -> f_body f = Some body ->
    stock_trail_libcpp_allocate_contract f count Before Allocated ->
    let N := (arg |-> primR Tulong 1$m (Vint count))%I in
    denoteModule stock_propagation_tu **
    reference_to stock_trail_libcpp_allocate_type (_global stock_trail_libcpp_allocate_name) ** N ** Before **
    (Forall (buffer : ptr) ft, [| ft_nop stock_propagation_tu ft |] -* N -* Allocated buffer -* K (Vptr buffer) ft)
    |-- wp_operand stock_propagation_tu ρ stock_trail_runtime_allocate K.
  Proof.
    intros Hlocal Hcount Halign Hsymbol Htype Hbody Hallocate N.
    iIntros "(#Hmod & #Hfn & HN & HB & HK)".
    unfold stock_trail_runtime_allocate. iApply wp_operand_call. unfold wp_call. iIntros "%Hmodel".
    unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_fun2ptr_cpp. iApply wp_lval_global.
    cbn [read_decl]. iSplitR.
    { rewrite -(reference_to_erase stock_trail_libcpp_allocate_type). iExact "Hfn". }
    iExists (_global stock_trail_libcpp_allocate_name). iSplitR; [done|].
    iApply (wp_stock_trail_runtime_args with "[$HN HB HK]"); [exact Hlocal|exact Hcount|exact Halign|].
    iIntros (pe pa ft Hft) "HN HE HA". iNext.
    iDestruct (denoteModule_denoteSymbol _ _ _ Hsymbol with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; rewrite Hbody _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok stock_propagation_tu Hmodel f (_global stock_trail_libcpp_allocate_name)
      with "Hcode") as "Hcall".
    iEval (rewrite Htype) in "Hcall". iApply "Hcall".
    iApply (Hallocate pe pa with "[$HB $HE $HA HN HK]").
    iIntros (buffer rp) "HE HA HM HR".
    assert (Hdestroy : FreeTemps.seqs_rev (early_destroy stock_propagation_tu
      (zip_with (fun '(ty, _) p => (ty, p))
        [(stock_trail_element_count, stock_trail_request_as_elements); (Tulong, stock_trail_native_align)] [pe; pa])) =
      (FreeTemps.delete None Tulong pa >*> (FreeTemps.delete None stock_trail_element_count pe >*> FreeTemps.id))%free)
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
  Theorem stock_trail_allocate_runtime_success (allocator : ptr) count f body
      (Before : mpred) (Allocated : ptr -> mpred) :
    size_of σ Tint = Some 4%N -> align_of Tint = Some 4%N ->
    0 < count <= stock_trail_max_size ->
    stock_propagation_tu.(symbols) !! stock_trail_libcpp_allocate_name = Some (Ofunction f) ->
    type_of_value (Ofunction f) = normalize_type stock_trail_libcpp_allocate_type ->
    f_body f = Some body -> stock_trail_libcpp_allocate_contract f count Before Allocated ->
    (forall ρ Ke, Before ** (Forall ft, [| ft_nop stock_propagation_tu ft |] -* Before -* Ke (Vbool false) ft)
      |-- wp_operand stock_propagation_tu ρ stock_trail_constant_evaluated Ke) ->
    stock_trail_allocate_contract stock_trail_allocator_ast allocator count
      (stock_trail_allocator_symbols allocator **
       denoteModule stock_propagation_tu **
       reference_to stock_trail_libcpp_allocate_type (_global stock_trail_libcpp_allocate_name) ** Before)%I
      Allocated.
  Proof.
    intros Hsize Halign Hcount Hsymbol Htype Hbody Hlower Hruntime.
    apply stock_trail_allocate_runtime_contract; [exact Hsize|exact Hcount| |].
    - intros ρ Ke. iIntros "((#Hmod & #Hfn & HB) & HK)".
      iApply (Hruntime with "[$HB HK]").
      iIntros (ft Hft) "HB". iApply ("HK" with "[%] [$Hmod $Hfn $HB]"). exact Hft.
    - intros ρ arg Ke Hlocal. cbn zeta. iIntros "(HN & (#Hmod & #Hfn & HB) & HK)".
      iApply (wp_stock_trail_runtime_allocate _ arg count f body Before Allocated
        with "[$Hmod $Hfn $HN $HB HK]");
        [exact Hlocal|exact Hcount|exact Halign|exact Hsymbol|exact Htype|exact Hbody|exact Hlower|].
      iIntros (buffer ft Hft) "HN HM". iApply ("HK" with "[%] HN HM"). exact Hft.
  Qed.
End LevelAllocatorSuccess.

Definition stock_trail_overalign_name : obj_name :=
  "std::__1::__is_overaligned_for_new(unsigned long)"%cpp_name.
Definition stock_trail_overalign_test :=
  Ebinop Bgt (stock_allocate_count "__align") (Eint 16 Tulong) Tbool.
Definition stock_trail_overalign_ast :=
  Build_Func Tbool [("__align", Tulong)]%pstring CC_C Ar_Definite
    exception_spec.NoThrow (Some (Impl (Sseq [Sreturn (Some stock_trail_overalign_test)]))).

Lemma stock_trail_overalign_in_tu :
  stock_propagation_tu.(symbols) !! stock_trail_overalign_name =
    Some (Ofunction stock_trail_overalign_ast).
Proof. vm_compute. reflexivity. Qed.

Definition stock_trail_new_name : obj_name := Nglobal (Nid "__builtin_operator_new").
Definition stock_trail_new_type :=
  Tfunction (@FunctionType type CC_C Ar_Definite (Tptr Tvoid) [Tulong]).
Definition stock_trail_new_ast :=
  Build_Func (Tptr Tvoid) [(localname.anon 0, Tulong)] CC_C Ar_Definite
    exception_spec.MayThrow (Some (Builtin "__builtin_operator_new")).

Lemma stock_trail_new_in_tu :
  stock_propagation_tu.(symbols) !! stock_trail_new_name = Some (Ofunction stock_trail_new_ast).
Proof. vm_compute. reflexivity. Qed.

Section OrdinaryNew.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_trail_overalign_test ρ (arg : ptr) K :
    _local ρ "__align" = arg ->
    let A := (arg |-> primR Tulong 1$m (Vint 4))%I in
    A ** (Forall ft, [| ft_nop stock_propagation_tu ft |] -* A -* K (Vbool false) ft)
    |-- wp_operand stock_propagation_tu ρ stock_trail_overalign_test K.
  Proof.
    intros Hlocal A. unfold stock_trail_overalign_test.
    iApply (wp_stock_heap_unsigned_binop_in stock_propagation_tu _ Bgt _ _ 4 16 Tulong Tbool (Vbool false) A);
      [reflexivity|reflexivity|eexists; split; reflexivity| | |].
    - change (eval_binop_pure stock_propagation_tu Bgt Tulong Tulong Tbool
        (Vint 4) (Vint 16) (Vbool (bool_decide (4 > 16)))).
      eapply eval_gt; try typeclasses eauto; try constructor; apply stock_allocator_ulong; lia.
    - intros Ke. iIntros "[HA HK]".
      iApply (wp_stock_allocate_count_in stock_propagation_tu with "[$HA HK]"); [exact Hlocal|].
      iIntros "HA". iApply ("HK" with "[%] HA"). apply ft_nop_id.
    - intros Ke. iIntros "[HA HK]". iApply wp_operand_int. iSplit.
      + iPureIntro. apply stock_allocator_ulong. lia.
      + iApply ("HK" with "[%] HA"). apply ft_nop_id.
  Qed.

  Theorem wp_stock_trail_is_overaligned_for_new (arg : ptr) (Q : ptr -> epred) :
    let A := (arg |-> primR Tulong 1$m (Vint 4))%I in
    A ** (Forall rp : ptr, A -* rp |-> primR Tbool 1$m (Vbool false) -* Q rp)
    |-- wp_func stock_propagation_tu stock_trail_overalign_ast [arg] Q.
  Proof.
    intros A. iIntros "[HA HQ]". iApply wp_func_intro. unfold stock_trail_overalign_ast. cbn.
    iNext. iApply wp_seq. rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_trail_overalign_test with "[$HA HQ]"); [reflexivity|].
    iIntros (ft Hft) "HA HR". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HR".
    iApply Hft. iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. simpl. iNext. iApply ("HQ" with "HA HR").
  Qed.

  (** The successful allocation result supplied by the runtime. The wrapper
      proofs use this premise for the builtin's exact function type and byte count. *)
  Definition stock_trail_new_success bytes (Before : mpred) (Allocated : ptr -> mpred) : Prop :=
    forall (Q : val -> epred),
      Before ** (Forall buffer : ptr, has_type (Vptr buffer) stock_trail_int_pointer -*
        Allocated buffer -* Q (Vptr buffer))
      |-- wp_builtin "__builtin_operator_new" stock_trail_new_type [Vint bytes] Q.

  Theorem wp_stock_trail_operator_new (arg : ptr) bytes (Before : mpred)
      (Allocated : ptr -> mpred) (Q : ptr -> epred) :
    stock_trail_new_success bytes Before Allocated ->
    let B := (arg |-> primR Tulong 1$m (Vint bytes))%I in
    Before ** B ** (Forall (buffer rp : ptr), has_type (Vptr buffer) stock_trail_int_pointer -*
      Allocated buffer -* B -* rp |-> primR (Tptr Tvoid) 1$m (Vptr buffer) -* Q rp)
    |-- wp_func stock_propagation_tu stock_trail_new_ast [arg] Q.
  Proof.
    intros Hnew B. iIntros "(HP & HB & HQ)". iApply wp_func_intro. unfold stock_trail_new_ast. cbn.
    iApply wp_builtin_func_intro. cbn [read_args].
    iExists (Vint bytes). iSplit.
    - iExists (cQp.mk false 1). iFrame "HB".
    - iApply (Hnew with "[$HP HB HQ]"). iIntros (buffer) "HT HA". iIntros (rp) "HR".
      iApply ("HQ" with "HT HA HB HR").
  Qed.
End OrdinaryNew.

Definition stock_trail_overalign_type :=
  Tfunction (@FunctionType type CC_C Ar_Definite Tbool [Tulong]).
Definition stock_trail_overalign_call :=
  Ecall (Ecast Cfun2ptr (Eglobal stock_trail_overalign_name stock_trail_overalign_type))
    [stock_allocate_count "__align"].
Definition stock_trail_new_expr (fty : type) args :=
  Eexplicit_cast cast_style.static stock_trail_int_pointer
    (Ecast (Cbitcast stock_trail_int_pointer)
      (Ecall (Ecast (Cbuiltin2fun (Tptr fty)) (Eglobal stock_trail_new_name fty)) args)).
Definition stock_trail_ordinary_new := stock_trail_new_expr stock_trail_new_type [stock_allocate_count "__size"].
Definition stock_trail_aligned_new :=
  let align_enum := Tenum "std::align_val_t"%cpp_name in
  stock_trail_new_expr (Tfunction (@FunctionType type CC_C Ar_Definite (Tptr Tvoid) [Tulong; align_enum]))
    [stock_allocate_count "__size";
     Eexplicit_cast cast_style.static align_enum (Ecast (Cintegral align_enum) (stock_allocate_count "__align"))].
Definition stock_trail_libcpp_allocate_ast :=
  Build_Func stock_trail_int_pointer [("__n", stock_trail_element_count); ("__align", Tulong)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow
    (Some (Impl (Sseq [
      stock_trail_byte_decl;
      Sif None None stock_trail_overalign_call (Sreturn (Some stock_trail_aligned_new)) Sskip;
      Sreturn (Some stock_trail_ordinary_new)]))).

Lemma stock_trail_libcpp_allocate_exact :
  stock_propagation_tu.(symbols) !! stock_trail_libcpp_allocate_name =
    Some (Ofunction stock_trail_libcpp_allocate_ast).
Proof. vm_compute. reflexivity. Qed.

Section LibcppOrdinaryNew.
  Context `{Σ : cpp_logic} {σ : genv}.

  Lemma wp_stock_trail_size_arg ρ local (arg : ptr) bytes K :
    _local ρ local = arg ->
    let B := (arg |-> primR Tulong 1$m (Vint bytes))%I in
    B ** (Forall pa : ptr, B -* pa |-> primR Tulong 1$m (Vint bytes) -* K pa FreeTemps.id)
    |-- call.wp_arg stock_propagation_tu ρ Tulong (stock_allocate_count local) K.
  Proof.
    intros Hlocal B. iIntros "[HB HK]". iIntros (pa).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_allocate_count_in stock_propagation_tu with "[$HB HK]"); [exact Hlocal|].
    iIntros "HB HR". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HR".
    iApply ("HK" with "HB HR").
  Qed.

  Lemma wp_stock_trail_overalign_call ρ (arg : ptr) K :
    _local ρ "__align" = arg ->
    let A := (arg |-> primR Tulong 1$m (Vint 4))%I in
    denoteModule stock_propagation_tu **
    reference_to stock_trail_overalign_type (_global stock_trail_overalign_name) ** A **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* A -* K (Vbool false) ft)
    |-- wp_operand stock_propagation_tu ρ stock_trail_overalign_call K.
  Proof.
    intros Hlocal A. iIntros "(#Hmod & #Hfn & HA & HK)".
    unfold stock_trail_overalign_call. iApply wp_operand_call. unfold wp_call.
    iIntros "%Hmodel". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_fun2ptr_cpp. iApply wp_lval_global. cbn [read_decl erase_qualifiers].
    iSplitR; [iExact "Hfn"|].
    iExists (_global stock_trail_overalign_name). iSplitR; [done|].
    iIntros (pre post argument Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post argument; simpl.
    iApply (wp_stock_trail_size_arg with "[$HA HK]"); [exact Hlocal|].
    iIntros (pa) "HA Harg". iNext.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_trail_overalign_in_tu with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_trail_overalign_ast f_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok stock_propagation_tu Hmodel stock_trail_overalign_ast
      (_global stock_trail_overalign_name) with "Hcode") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_trail_is_overaligned_for_new with "[$Harg HA HK]").
    iIntros (rp) "Harg HR". rewrite -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Harg". iFrame "Harg".
    iApply interp_intro_id. rewrite operand_receive.unlock. iExists (Vbool false).
    iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "HR". iFrame "HR".
    iApply ("HK" with "[%] HA"). repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Local Lemma wp_stock_trail_ordinary_new ρ (arg : ptr) bytes (Before : mpred) (Allocated : ptr -> mpred) K :
    _local ρ "__size" = arg -> stock_trail_new_success bytes Before Allocated ->
    let B := (arg |-> primR Tulong 1$m (Vint bytes))%I in
    denoteModule stock_propagation_tu **
    reference_to stock_trail_new_type (_global stock_trail_new_name) ** B ** Before **
    (Forall (buffer : ptr) ft, [| ft_nop stock_propagation_tu ft |] -* B -* Allocated buffer -* K (Vptr buffer) ft)
    |-- wp_operand stock_propagation_tu ρ stock_trail_ordinary_new K.
  Proof.
    intros Hlocal Hnew B. iIntros "(#Hmod & #Hfn & HB & HP & HK)".
    unfold stock_trail_ordinary_new, stock_trail_new_expr. iApply wp_operand_explicit_cast.
    iApply wp_operand_cast_bitcast. iApply wp_operand_call. unfold wp_call.
    iIntros "%Hmodel". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_builtin2fun_cpp. iApply wp_lval_global. cbn [read_decl erase_qualifiers].
    iSplitR; [iExact "Hfn"|].
    iExists (_global stock_trail_new_name). iSplitR; [done|].
    iIntros (pre post argument Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post argument; simpl.
    iApply (wp_stock_trail_size_arg with "[$HB HP HK]"); [exact Hlocal|].
    iIntros (pa) "HB Harg". iNext.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_trail_new_in_tu with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_trail_new_ast f_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok stock_propagation_tu Hmodel stock_trail_new_ast
      (_global stock_trail_new_name) with "Hcode") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_trail_operator_new pa bytes Before Allocated with "[$HP $Harg HB HK]"); [exact Hnew|].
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

  Definition stock_trail_libcpp_symbols :=
    (denoteModule stock_propagation_tu **
     reference_to stock_trail_overalign_type (_global stock_trail_overalign_name) **
     reference_to stock_trail_new_type (_global stock_trail_new_name))%I.

  Theorem stock_trail_libcpp_allocate_ordinary count (Before : mpred) (Allocated : ptr -> mpred) :
    size_of σ Tint = Some 4%N -> 0 < count <= stock_trail_max_size ->
    stock_trail_new_success (count * 4) Before Allocated ->
    stock_trail_libcpp_allocate_contract stock_trail_libcpp_allocate_ast count
      (stock_trail_libcpp_symbols ** Before)%I Allocated.
  Proof.
    intros Hsize Hcount Hnew pe pa Q E A.
    set (Done := (Forall (buffer rp : ptr), E -* A -* Allocated buffer -*
      rp |-> primR stock_trail_int_pointer 1$m (Vptr buffer) -* Q rp)%I).
    iIntros "((#Hsymbols & HP) & HE & HA & HD)".
    iApply wp_func_intro. unfold stock_trail_libcpp_allocate_ast. cbn.
    iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [HP HE HA HD]"); [iIntros (rt); iApply Kmeth_to_Kcleanup|].
    unfold stock_trail_byte_decl. rewrite wp_block_unfold wp_decls_eq /=.
    iModIntro. iNext. iIntros (ps).
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    iApply (wp_stock_trail_element_bytes _ pe count with "[$HE HP HA HD]");
      [reflexivity|exact Hcount|exact Hsize|].
    iIntros (ft Hft) "HE HB". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HB".
    iApply Hft. do 2 iModIntro. iNext. iModIntro.
    set (B := (ps |-> primR Tulong 1$m (Vint (count * 4)))%I).
    set (P := (stock_trail_libcpp_symbols ** E ** A ** B ** Before ** Done)%I).
    iApply (wp_block_if _ _ _ _ _ _ _ false P P with "[$Hsymbols $HE $HA $HB $HP $HD]").
    - intros Ke. iIntros "(((#Hmod & #Halign & #Hnew) & HE & HA & HB & HP & HD) & HK)".
      iApply (wp_stock_trail_overalign_call _ pa with "[$Hmod $Halign $HA HE HB HP HD HK]"); [reflexivity|].
      iIntros (cleanup Hcleanup) "HA". iApply ("HK" with "[%] [$Hmod $Halign $Hnew $HE $HA $HB $HP $HD]"). exact Hcleanup.
    - discriminate.
    - intros _. iApply wp_skip_seq. iIntros "((#Hmod & #Halign & #Hnew) & HE & HA & HB & HP & HD)".
      rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
      iModIntro. iNext. iModIntro. iIntros (rp).
      iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
      iApply (wp_stock_trail_ordinary_new _ ps (count * 4) Before Allocated with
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

  Theorem stock_trail_allocate_ordinary_success (allocator : ptr) count
      (Before : mpred) (Allocated : ptr -> mpred) :
    size_of σ Tint = Some 4%N -> align_of Tint = Some 4%N ->
    0 < count <= stock_trail_max_size ->
    stock_trail_new_success (count * 4) Before Allocated ->
    (forall ρ Ke, Before ** (Forall ft, [| ft_nop stock_propagation_tu ft |] -* Before -* Ke (Vbool false) ft)
      |-- wp_operand stock_propagation_tu ρ stock_trail_constant_evaluated Ke) ->
    stock_trail_allocate_contract stock_trail_allocator_ast allocator count
      (stock_trail_allocator_symbols allocator ** denoteModule stock_propagation_tu **
       reference_to stock_trail_libcpp_allocate_type (_global stock_trail_libcpp_allocate_name) **
       (stock_trail_libcpp_symbols ** Before))%I Allocated.
  Proof.
    intros Hsize Halign Hcount Hnew Hruntime.
    eapply stock_trail_allocate_runtime_success; [exact Hsize|exact Halign|exact Hcount|
      exact stock_trail_libcpp_allocate_exact|reflexivity|reflexivity| |].
    - apply stock_trail_libcpp_allocate_ordinary; assumption.
    - intros ρ Ke. iIntros "([#Hsymbols HP] & HK)".
      iApply (Hruntime with "[$HP HK]").
      iIntros (ft Hft) "HP". iApply ("HK" with "[%] [$Hsymbols $HP]"). exact Hft.
  Qed.
End NativeOrdinaryAllocation.

Definition stock_trail_consteval_name : obj_name :=
  "std::__1::__libcpp_is_constant_evaluated()"%cpp_name.
Definition stock_trail_consteval_builtin : obj_name := Nglobal (Nid "__builtin_is_constant_evaluated").
Definition stock_trail_consteval_builtin_ast :=
  Build_Func Tbool [] CC_C Ar_Definite exception_spec.NoThrow
    (Some (Builtin "__builtin_is_constant_evaluated")).
Definition stock_trail_consteval_builtin_call :=
  Ecall (Ecast (Cbuiltin2fun (Tptr stock_trail_constant_evaluated_type))
    (Eglobal stock_trail_consteval_builtin stock_trail_constant_evaluated_type)) [].
Definition stock_trail_consteval_ast :=
  Build_Func Tbool [] CC_C Ar_Definite exception_spec.NoThrow
    (Some (Impl (Sseq [Sreturn (Some stock_trail_consteval_builtin_call)]))).

Lemma stock_trail_consteval_builtin_in_tu :
  stock_propagation_tu.(symbols) !! stock_trail_consteval_builtin = Some (Ofunction stock_trail_consteval_builtin_ast).
Proof. vm_compute. reflexivity. Qed.

Lemma stock_trail_consteval_in_tu :
  stock_propagation_tu.(symbols) !! stock_trail_consteval_name = Some (Ofunction stock_trail_consteval_ast).
Proof. vm_compute. reflexivity. Qed.

Section ConstantEvaluationQuery.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_trail_consteval_false : Prop :=
    forall (Q : val -> epred), Q (Vbool false)
      |-- wp_builtin "__builtin_is_constant_evaluated" stock_trail_constant_evaluated_type [] Q.

  Local Lemma wp_stock_trail_consteval_builtin_call ρ K :
    stock_trail_consteval_false ->
    denoteModule stock_propagation_tu **
    reference_to stock_trail_constant_evaluated_type (_global stock_trail_consteval_builtin) **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* K (Vbool false) ft)
    |-- wp_operand stock_propagation_tu ρ stock_trail_consteval_builtin_call K.
  Proof.
    intros Hruntime. iIntros "(#Hmod & #Hfn & HK)".
    unfold stock_trail_consteval_builtin_call. iApply wp_operand_call. unfold wp_call.
    iIntros "%Hmodel". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_builtin2fun_cpp. iApply wp_lval_global. cbn [read_decl erase_qualifiers].
    iSplitR; [iExact "Hfn"|].
    iExists (_global stock_trail_consteval_builtin). iSplitR; [done|]. iNext.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_trail_consteval_builtin_in_tu with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_trail_consteval_builtin_ast f_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok stock_propagation_tu Hmodel stock_trail_consteval_builtin_ast
      (_global stock_trail_consteval_builtin) with "Hcode") as "Hcall".
    iApply "Hcall". iApply wp_func_intro. cbn [stock_trail_consteval_builtin_ast].
    iApply wp_builtin_func_intro. cbn [read_args]. iApply Hruntime.
    iIntros (rp) "HR". iApply interp_intro_id. rewrite operand_receive.unlock. iExists (Vbool false).
    iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "HR". iFrame "HR".
    iApply ("HK" with "[%]"). repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Local Lemma wp_stock_trail_consteval_func (Q : ptr -> epred) :
    stock_trail_consteval_false ->
    denoteModule stock_propagation_tu **
    reference_to stock_trail_constant_evaluated_type (_global stock_trail_consteval_builtin) **
    (Forall rp : ptr, rp |-> primR Tbool 1$m (Vbool false) -* Q rp)
    |-- wp_func stock_propagation_tu stock_trail_consteval_ast [] Q.
  Proof.
    intros Hruntime. iIntros "(#Hmod & #Hfn & HQ)".
    iApply wp_func_intro. unfold stock_trail_consteval_ast. cbn.
    iNext. iApply wp_seq. rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_trail_consteval_builtin_call with "[$Hmod $Hfn HQ]"); [exact Hruntime|].
    iIntros (ft Hft) "HR". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HR".
    iApply Hft. iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. simpl. iNext. iApply ("HQ" with "HR").
  Qed.

  Definition stock_trail_consteval_symbols :=
    (denoteModule stock_propagation_tu **
     reference_to stock_trail_constant_evaluated_type (_global stock_trail_consteval_name) **
     reference_to stock_trail_constant_evaluated_type (_global stock_trail_consteval_builtin))%I.

  Theorem wp_stock_trail_constant_evaluated_runtime ρ K :
    stock_trail_consteval_false ->
    stock_trail_consteval_symbols **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* K (Vbool false) ft)
    |-- wp_operand stock_propagation_tu ρ stock_trail_constant_evaluated K.
  Proof.
    intros Hruntime. iIntros "((#Hmod & #Hfn & #Hbuiltin) & HK)".
    unfold stock_trail_constant_evaluated. iApply wp_operand_call. unfold wp_call.
    iIntros "%Hmodel". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_fun2ptr_cpp. iApply wp_lval_global. cbn [read_decl erase_qualifiers].
    iSplitR; [iExact "Hfn"|].
    iExists (_global stock_trail_consteval_name). iSplitR; [done|]. iNext.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_trail_consteval_in_tu with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_trail_consteval_ast f_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok stock_propagation_tu Hmodel stock_trail_consteval_ast
      (_global stock_trail_consteval_name) with "Hcode") as "Hcall".
    iApply "Hcall". iApply (wp_stock_trail_consteval_func with "[$Hmod $Hbuiltin HK]"); [exact Hruntime|].
    iIntros (rp) "HR". iApply interp_intro_id. rewrite operand_receive.unlock. iExists (Vbool false).
    iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "HR". iFrame "HR".
    iApply ("HK" with "[%]"). repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Definition stock_trail_runtime_symbols (allocator : ptr) :=
    (stock_trail_allocator_symbols allocator ** denoteModule stock_propagation_tu **
     reference_to stock_trail_libcpp_allocate_type (_global stock_trail_libcpp_allocate_name) **
     (stock_trail_libcpp_symbols ** stock_trail_consteval_symbols))%I.

  Theorem stock_trail_allocate_from_runtime_builtins (allocator : ptr) count
      (Before : mpred) (Allocated : ptr -> mpred) :
    size_of σ Tint = Some 4%N -> align_of Tint = Some 4%N ->
    0 < count <= stock_trail_max_size ->
    stock_trail_consteval_false ->
    stock_trail_new_success (count * 4) Before Allocated ->
    stock_trail_allocate_contract stock_trail_allocator_ast allocator count
      (stock_trail_runtime_symbols allocator ** Before)%I Allocated.
  Proof.
    intros Hsize Halign Hcount Hruntime Hnew arg Q N.
    iIntros "((#Hsymbols & HP) & HN & HQ)".
    iApply (stock_trail_allocate_ordinary_success allocator count (stock_trail_consteval_symbols ** Before)%I
      Allocated with "[$HN $HQ HP]"); [exact Hsize|exact Halign|exact Hcount| | |].
    - intros Qbuiltin. iIntros "((#Hsymbols & HB) & HQ)".
      iApply (Hnew with "[$HB HQ]"). iIntros (buffer) "HT HM". iApply ("HQ" with "HT HM").
    - intros ρ Ke. iIntros "((#Hsymbols & HB) & HK)".
      iApply (wp_stock_trail_constant_evaluated_runtime with "[$Hsymbols HB HK]"); [exact Hruntime|].
      iIntros (ft Hft). iApply ("HK" with "[%] [$Hsymbols $HB]"). exact Hft.
    - unfold stock_trail_runtime_symbols. iDestruct "Hsymbols" as "(#HA & #Hmod & #Hlower & #Hlibcpp & #Hconst)".
      iFrame "HA Hlower Hlibcpp Hconst HP". iExact "Hmod".
  Qed.
End ConstantEvaluationQuery.

Definition stock_trail_allocation_class : globname :=
  Ninst "std::__1::__allocation_result"%cpp_name [Atype stock_trail_int_pointer].
Definition stock_trail_allocation_type := Tnamed stock_trail_allocation_class.
Definition stock_trail_allocation_dtor_name := Nscoped stock_trail_allocation_class Ndtor.
Definition stock_trail_allocation_layout :=
  Build_Struct [] [
    mkMember (field_name.Id "ptr") stock_trail_int_pointer false None (Build_LayoutInfo 0);
    mkMember (field_name.Id "count") Tulong false None (Build_LayoutInfo 64)]
    [] [] stock_trail_allocation_dtor_name true None POD 16 8.

Lemma stock_trail_allocation_layout_in_tu :
  stock_propagation_tu.(types) !! stock_trail_allocation_class = Some (Gstruct stock_trail_allocation_layout).
Proof. vm_compute. reflexivity. Qed.

Definition stock_trail_allocate_type :=
  Tfunction (@FunctionType type CC_C Ar_Definite stock_trail_int_pointer [Tulong]).
Definition stock_trail_allocate_at_least_name : obj_name :=
  Ninst (Nscoped "std::__1"%cpp_name
    (Nfunction function_qualifiers.N "__allocate_at_least" [stock_trail_allocator_ref; Tulong]))
    [Atype (Tnamed stock_trail_allocator_class)].
Definition stock_trail_allocate_at_least_type :=
  Tfunction (@FunctionType type CC_C Ar_Definite stock_trail_allocation_type [stock_trail_allocator_ref; Tulong]).
Definition stock_trail_allocate_call :=
  Emember_call false (inl (stock_trail_allocate_name, Direct, stock_trail_allocate_type))
    (Evar "__alloc" stock_trail_allocator_ref) [stock_allocate_count "__n"].
Definition stock_trail_allocate_at_least_result :=
  Einitlist [stock_trail_allocate_call; stock_allocate_count "__n"] None stock_trail_allocation_type.
Definition stock_trail_allocate_at_least_ast :=
  Build_Func stock_trail_allocation_type [("__alloc", stock_trail_allocator_ref); ("__n", Tulong)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow (Some (Impl (Sseq [Sreturn (Some stock_trail_allocate_at_least_result)]))).

Lemma stock_trail_allocate_at_least_in_tu :
  stock_propagation_tu.(symbols) !! stock_trail_allocate_at_least_name = Some (Ofunction stock_trail_allocate_at_least_ast).
Proof. vm_compute. reflexivity. Qed.

Section AllocateAtLeast.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_trail_allocation_field (result : ptr) field :=
    result ,, _field (Field stock_trail_allocation_class (field_name.Id field)).

  Definition stock_trail_allocation_resultR (result buffer : ptr) actual :=
    (result |-> structR stock_trail_allocation_class 1$m **
     stock_trail_allocation_field result "ptr" |-> primR stock_trail_int_pointer 1$m (Vptr buffer) **
     stock_trail_allocation_field result "count" |-> primR Tulong 1$m (Vint actual))%I.

  Local Lemma stock_trail_allocation_identity incl path :
    stock_propagation_tu ⊧ σ ->
    derivationsR stock_propagation_tu incl stock_trail_allocation_class path 1$m -|- emp.
  Proof.
    intros Hmodel.
    apply (stock_level_identity_empty_in stock_propagation_tu stock_trail_allocation_class
      stock_trail_allocation_layout); [exact Hmodel|exact stock_trail_allocation_layout_in_tu|reflexivity|reflexivity].
  Qed.

  Local Lemma wp_stock_trail_allocate_call ρ (alloc_arg count_arg allocator : ptr) count
      method body (Before : mpred) (Allocated : ptr -> mpred) K :
    _local ρ "__alloc" = alloc_arg -> _local ρ "__n" = count_arg ->
    stock_propagation_tu.(symbols) !! stock_trail_allocate_name = Some (Omethod method) ->
    type_of_value (Omethod method) = Tmember_func (Tnamed stock_trail_allocator_class)
      (normalize_type stock_trail_allocate_type) ->
    m_body method = Some body ->
    stock_trail_allocate_contract method allocator count Before Allocated ->
    let A := (alloc_arg |-> primR stock_trail_allocator_ref 1$m (Vref allocator))%I in
    let N := (count_arg |-> primR Tulong 1$m (Vint count))%I in
    denoteModule stock_propagation_tu ** A ** N ** Before **
    (Forall (buffer : ptr) ft, [| ft_nop stock_propagation_tu ft |] -*
      A -* N -* Allocated buffer -* K (Vptr buffer) ft)
    |-- wp_operand stock_propagation_tu ρ stock_trail_allocate_call K.
  Proof.
    intros Halloc Hcount Hsymbol Htype Hbody Hallocate A N.
    iIntros "(#Hmod & HA & HN & HB & HK)".
    unfold stock_trail_allocate_call. iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hver : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_lval_var. rewrite Halloc. cbn [read_decl erase_qualifiers].
    iExists allocator. iSplit.
    { iExists (cQp.mk false 1). iFrame "HA". }
    unfold wp.WPE.Mmap. iIntros (pre post expr Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post expr; simpl.
    iIntros (pa). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_allocate_count_in stock_propagation_tu with "[$HN HA HB HK]"); [exact Hcount|].
    iIntros "HN Harg". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
    unfold dispatch. iNext. unfold wp_mfptr.
    iDestruct (observe [| stock_propagation_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iDestruct (denoteModule_denoteSymbol _ _ _ Hsymbol with "Hmod") as "#Hmethod".
    iEval (unfold denoteSymbol; rewrite Hbody _at_as_Rep) in "Hmethod".
    iDestruct (method_at_ok stock_propagation_tu Hmodel method
      (_global stock_trail_allocate_name) with "Hmethod") as "Hcall".
    iEval (rewrite Htype) in "Hcall". iApply "Hcall".
    iApply (Hallocate pa with "[$HB $Harg HA HN HK]").
    iIntros (buffer rp) "Harg HM HR".
    assert (Hdestroy : FreeTemps.seqs_rev (early_destroy stock_propagation_tu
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
  Theorem wp_stock_trail_allocate_at_least (alloc_arg count_arg allocator : ptr) count
      method body (Before : mpred) (Allocated : ptr -> mpred) (Q : ptr -> epred) :
    stock_propagation_tu.(symbols) !! stock_trail_allocate_name = Some (Omethod method) ->
    type_of_value (Omethod method) = Tmember_func (Tnamed stock_trail_allocator_class)
      (normalize_type stock_trail_allocate_type) ->
    m_body method = Some body ->
    stock_trail_allocate_contract method allocator count Before Allocated ->
    let A := (alloc_arg |-> primR stock_trail_allocator_ref 1$m (Vref allocator))%I in
    let N := (count_arg |-> primR Tulong 1$m (Vint count))%I in
    denoteModule stock_propagation_tu ** A ** N ** Before **
    (Forall (buffer result : ptr), A -* N -* Allocated buffer -*
      stock_trail_allocation_resultR result buffer count -* Q result)
    |-- wp_func stock_propagation_tu stock_trail_allocate_at_least_ast [alloc_arg; count_arg] Q.
  Proof.
    intros Hsymbol Htype Hbody Hallocate A N.
    iIntros "(#Hmod & HA & HN & HB & HQ)".
    iDestruct (observe [| stock_propagation_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iApply wp_func_intro. unfold stock_trail_allocate_at_least_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (result).
    iApply wp_initialize_intro. cbn [qual_norm]. unfold stock_trail_allocate_at_least_result.
    iApply wp_init_initlist_struct; [reflexivity|].
    unfold wp_struct_initlist. cbn.
    unfold wp_init_identity.
    iSplitR.
    { rewrite (stock_trail_allocation_identity false [] Hmodel) _at_emp. done. }
    iIntros "Hid".
    iEval (rewrite (stock_trail_allocation_identity true [stock_trail_allocation_class] Hmodel) _at_emp) in "Hid".
    iClear "Hid".
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    iApply (wp_stock_trail_allocate_call _ alloc_arg count_arg allocator count method body Before Allocated with "[$Hmod $HA $HN $HB HQ]");
      [reflexivity|reflexivity|exact Hsymbol|exact Htype|exact Hbody|exact Hallocate|].
    iIntros (buffer ft Hft) "HA HN HM HP".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HP".
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    iApply (wp_stock_allocate_count_in stock_propagation_tu with "[$HN HA HM HP HQ]"); [reflexivity|].
    iIntros "HN HC". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HC".
    iIntros "HO".
    iApply (ft_nop_seq _ _ _ (ft_nop_id stock_propagation_tu)
      (ft_nop_seq _ _ _ Hft (ft_nop_id stock_propagation_tu))).
    iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. simpl. iNext. iApply ("HQ" with "HA HN HM [$HO $HP $HC]").
  Qed.
End AllocateAtLeast.

Definition stock_trail_split_buffer_this := Ethis (Tptr stock_trail_split_buffer_type).
Definition stock_trail_split_buffer_cap_class : globname :=
  Nscoped stock_trail_split_buffer_class (Nfirst_child "__cap_").
Definition stock_trail_split_buffer_cap_record :=
  Emember true stock_trail_split_buffer_this (Nfirst_child "__cap_") false (Tnamed stock_trail_split_buffer_cap_class).

Section TrailSplitCapacity.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_trail_split_cap_record_ptr (split : ptr) :=
    split ,, _field (Field stock_trail_split_buffer_class (Nfirst_child "__cap_")).
End TrailSplitCapacity.

Definition stock_trail_split_allocator :=
  Emember false stock_trail_split_buffer_cap_record (field_name.Id "__alloc_") false stock_trail_allocator_ref.
Definition stock_trail_split_allocate :=
  Ecall (Ecast Cfun2ptr (Eglobal stock_trail_allocate_at_least_name stock_trail_allocate_at_least_type))
    [stock_trail_split_allocator; stock_allocate_count "__cap"].
Definition stock_trail_split_allocation_decl :=
  Sdecl [Dvar "__allocation" stock_trail_allocation_type (Some stock_trail_split_allocate)].
Lemma stock_trail_split_allocation_decl_in_tu :
  (match stock_propagation_tu.(symbols) !! stock_trail_split_buffer_ctor_name with
   | Some (Oconstructor ctor) =>
      match ctor.(c_body) with
      | Some (UserDefined (_, Sseq (Sif None None _ _ (Sseq ss) :: _))) => hd_error ss
      | _ => None
      end
   | _ => None
   end) = Some stock_trail_split_allocation_decl.
Proof. vm_compute. reflexivity. Qed.

Section SplitAllocationCall.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_trail_split_allocator_ptr (split : ptr) :=
    stock_trail_split_cap_record_ptr split ,,
      _field (Field stock_trail_split_buffer_cap_class (field_name.Id "__alloc_")).
  Definition stock_trail_split_allocatorR (split allocator : ptr) qs qc qa :=
    (split |-> structR stock_trail_split_buffer_class qs$m **
     stock_trail_split_cap_record_ptr split |-> structR stock_trail_split_buffer_cap_class qc$m **
     stock_trail_split_allocator_ptr split |-> primR stock_trail_allocator_ref qa$m (Vref allocator))%I.

  Lemma wp_stock_trail_split_allocator ρ (split allocator : ptr) qs qc qa K :
    _this ρ = split ->
    let R := stock_trail_split_allocatorR split allocator qs qc qa in
    R ** (R -* K allocator FreeTemps.id)
    |-- wp_lval stock_propagation_tu ρ stock_trail_split_allocator K.
  Proof.
    intros Hthis R. iIntros "((HO & HC & HA) & HK)".
    unfold stock_trail_split_allocator, stock_trail_split_buffer_cap_record, stock_trail_split_buffer_this.
    iApply wp_lval_member; [reflexivity|]. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_propagation_tu ρ stock_trail_split_buffer_class split qs false
      with "[$HO HC HA HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers].
    iDestruct (structR_reference_to with "HC") as "#Hcap".
    iSplitR; [iExact "Hcap"|]. iExists allocator. iSplit.
    - iExists (cQp.mk false qa). iFrame "HA".
    - iApply ("HK" with "[$HO $HC $HA]").
  Qed.

  Local Lemma wp_stock_trail_split_allocator_arg ρ (split allocator : ptr) qs qc qa K :
    _this ρ = split ->
    let R := stock_trail_split_allocatorR split allocator qs qc qa in
    R ** (Forall arg : ptr, R -* arg |-> primR stock_trail_allocator_ref 1$m (Vref allocator) -*
      K arg FreeTemps.id)
    |-- call.wp_arg stock_propagation_tu ρ stock_trail_allocator_ref stock_trail_split_allocator K.
  Proof.
    intros Hthis R. iIntros "[HR HK]". iIntros (arg).
    iApply wp_initialize_intro. cbn [qual_norm]. iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_trail_split_allocator with "[$HR HK]"); [exact Hthis|].
    iIntros "HR HA". iApply ("HK" with "HR HA").
  Qed.

  Local Lemma wp_stock_trail_split_count_arg ρ (cap_arg : ptr) count K :
    _local ρ "__cap" = cap_arg ->
    let N := (cap_arg |-> primR Tulong 1$m (Vint count))%I in
    N ** (Forall arg : ptr, N -* arg |-> primR Tulong 1$m (Vint count) -* K arg FreeTemps.id)
    |-- call.wp_arg stock_propagation_tu ρ Tulong (stock_allocate_count "__cap") K.
  Proof.
    intros Hcap N. iIntros "[HN HK]". iIntros (arg).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_allocate_count_in stock_propagation_tu with "[$HN HK]"); [exact Hcap|].
    iIntros "HN HA". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HA".
    iApply ("HK" with "HN HA").
  Qed.

  Local Lemma wp_stock_trail_split_allocate_args ρ (split allocator cap_arg : ptr) qs qc qa count K :
    _this ρ = split -> _local ρ "__cap" = cap_arg ->
    let R := stock_trail_split_allocatorR split allocator qs qc qa in
    let N := (cap_arg |-> primR Tulong 1$m (Vint count))%I in
    R ** N ** (Forall (pa pn : ptr) ft, [| ft_nop stock_propagation_tu ft |] -*
      R -* N -* pa |-> primR stock_trail_allocator_ref 1$m (Vref allocator) -*
      pn |-> primR Tulong 1$m (Vint count) -* K [pa; pn] ft)
    |-- WPE.nd_seqs' 2 [
      call.wp_arg stock_propagation_tu ρ stock_trail_allocator_ref stock_trail_split_allocator;
      call.wp_arg stock_propagation_tu ρ Tulong (stock_allocate_count "__cap")] K.
  Proof.
    intros Hthis Hcap R N. iIntros "(HR & HN & HK)". simpl.
    iIntros (pre post expr Hargs).
    destruct pre as [|unused [|extra [|more ?]]]; inversion Hargs; subst post expr; simpl.
    - iApply (wp_stock_trail_split_allocator_arg with "[$HR HN HK]"); [exact Hthis|]. iIntros (pa) "HR HA".
      iIntros (pre post expr Harg2).
      destruct pre as [|unused2 [|extra2 ?]]; inversion Harg2; subst post expr; simpl.
      iApply (wp_stock_trail_split_count_arg with "[$HN HR HA HK]"); [exact Hcap|]. iIntros (pn) "HN HC".
      iApply ("HK" with "[%] HR HN HA HC"). repeat apply ft_nop_seq; apply ft_nop_id.
    - iApply (wp_stock_trail_split_count_arg with "[$HN HR HK]"); [exact Hcap|]. iIntros (pn) "HN HC".
      iIntros (pre post expr Harg2).
      destruct pre as [|unused2 [|extra2 ?]]; inversion Harg2; subst post expr; simpl.
      iApply (wp_stock_trail_split_allocator_arg with "[$HR HN HC HK]"); [exact Hthis|]. iIntros (pa) "HR HA".
      iApply ("HK" with "[%] HR HN HA HC"). repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Theorem wp_stock_trail_split_allocate ρ (dest split allocator cap_arg : ptr) qs qc qa count
      method body (Before : mpred) (Allocated : ptr -> mpred) K :
    _this ρ = split -> _local ρ "__cap" = cap_arg ->
    stock_propagation_tu.(symbols) !! stock_trail_allocate_name = Some (Omethod method) ->
    type_of_value (Omethod method) = Tmember_func (Tnamed stock_trail_allocator_class)
      (normalize_type stock_trail_allocate_type) ->
    m_body method = Some body ->
    stock_trail_allocate_contract method allocator count Before Allocated ->
    let R := stock_trail_split_allocatorR split allocator qs qc qa in
    let N := (cap_arg |-> primR Tulong 1$m (Vint count))%I in
    denoteModule stock_propagation_tu **
    reference_to stock_trail_allocate_at_least_type (_global stock_trail_allocate_at_least_name) ** R ** N ** Before **
    (Forall (buffer : ptr) ft, [| ft_nop stock_propagation_tu ft |] -*
      R -* N -* Allocated buffer -* stock_trail_allocation_resultR dest buffer count -* K ft)
    |-- wp_initialize stock_propagation_tu ρ stock_trail_allocation_type dest stock_trail_split_allocate K.
  Proof.
    intros Hthis Hcap Hsymbol Htype Hbody Hallocate R N.
    iIntros "(#Hmod & #Hfn & HR & HN & HB & HK)".
    iApply wp_initialize_intro. cbn [qual_norm]. unfold stock_trail_split_allocate.
    iApply wp_init_call. unfold wp_call. iIntros "%Hmodel".
    unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_fun2ptr_cpp. iApply wp_lval_global.
    cbn [read_decl erase_qualifiers]. iSplitR; [iExact "Hfn"|].
    iExists (_global stock_trail_allocate_at_least_name). iSplitR; [done|].
    iApply (wp_stock_trail_split_allocate_args with "[$HR $HN HB HK]"); [exact Hthis|exact Hcap|].
    iIntros (pa pn ft Hft) "HR HN HA HC". iNext.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_trail_allocate_at_least_in_tu with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_trail_allocate_at_least_ast f_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok stock_propagation_tu Hmodel stock_trail_allocate_at_least_ast
      (_global stock_trail_allocate_at_least_name) with "Hcode") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_trail_allocate_at_least pa pn allocator count method body Before Allocated
      with "[$Hmod $HA $HC $HB HR HN HK]"); [exact Hsymbol|exact Htype|exact Hbody|exact Hallocate|].
    iIntros (buffer result) "HA HC HM Hresult".
    assert (Hdestroy : FreeTemps.seqs_rev (early_destroy stock_propagation_tu
      (zip_with (fun '(ty, _) p => (ty, p))
        [(stock_trail_allocator_ref, stock_trail_split_allocator); (Tulong, stock_allocate_count "__cap")]
        [pa; pn])) =
      (FreeTemps.delete None Tulong pn >*> (FreeTemps.delete None stock_trail_allocator_ref pa >*> FreeTemps.id))%free)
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

Section NativeSplitResult.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_trail_split_allocate_from_builtins ρ (dest split allocator cap_arg : ptr) qs qc qa count
      (Before : mpred) (Allocated : ptr -> mpred) K :
    _this ρ = split -> _local ρ "__cap" = cap_arg ->
    size_of σ Tint = Some 4%N -> align_of Tint = Some 4%N ->
    0 < count <= stock_trail_max_size ->
    stock_trail_consteval_false ->
    stock_trail_new_success (count * 4) Before Allocated ->
    let R := stock_trail_split_allocatorR split allocator qs qc qa in
    let N := (cap_arg |-> primR Tulong 1$m (Vint count))%I in
    denoteModule stock_propagation_tu **
    reference_to stock_trail_allocate_at_least_type (_global stock_trail_allocate_at_least_name) **
    R ** N ** stock_trail_runtime_symbols allocator ** Before **
    (Forall (buffer : ptr) ft, [| ft_nop stock_propagation_tu ft |] -*
      R -* N -* Allocated buffer -* stock_trail_allocation_resultR dest buffer count -* K ft)
    |-- wp_initialize stock_propagation_tu ρ stock_trail_allocation_type dest stock_trail_split_allocate K.
  Proof.
    intros Hthis Hcap Hsize Halign Hcount Hruntime Hnew R N.
    iIntros "(#Hmod & #Hfn & HR & HN & #Hruntime & HB & HK)".
    iApply (wp_stock_trail_split_allocate ρ dest split allocator cap_arg qs qc qa count
      stock_trail_allocator_ast _ (stock_trail_runtime_symbols allocator ** Before)%I Allocated
      with "[$Hfn $HR $HN HB HK]");
      [exact Hthis|exact Hcap|exact stock_trail_allocator_in_tu|reflexivity|reflexivity| |].
    - apply stock_trail_allocate_from_runtime_builtins; assumption.
    - iSplitR "HB HK"; [iExact "Hmod"|].
      iSplitL "HB"; [|iExact "HK"].
      iSplitR "HB"; [iExact "Hruntime"|iExact "HB"].
  Qed.
End NativeSplitResult.

Definition stock_trail_split_buffer_field id :=
  Emember true stock_trail_split_buffer_this (field_name.Id id) false stock_trail_int_pointer.

Definition stock_trail_allocation_read id ty :=
  Ecast Cl2r (Emember false (Evar "__allocation" stock_trail_allocation_type) (field_name.Id id) false ty).
Definition stock_trail_split_install_first :=
  Sexpr (Eassign (stock_trail_split_buffer_field "__first_")
    (stock_trail_allocation_read "ptr" stock_trail_int_pointer) stock_trail_int_pointer).
Definition stock_trail_split_install_count :=
  Sexpr (Eassign (Evar "__cap" Tulong) (stock_trail_allocation_read "count" Tulong) Tulong).
Definition stock_trail_split_install_allocation := [stock_trail_split_install_first; stock_trail_split_install_count].

Lemma stock_trail_split_install_allocation_in_tu :
  (match stock_propagation_tu.(symbols) !! stock_trail_split_buffer_ctor_name with
   | Some (Oconstructor ctor) =>
      match ctor.(c_body) with
      | Some (UserDefined (_, Sseq (Sif None None _ _ (Sseq (_ :: install)) :: _))) => Some install
      | _ => None
      end
   | _ => None
   end) = Some stock_trail_split_install_allocation.
Proof. vm_compute. reflexivity. Qed.

Section InstallAllocationResult.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_trail_split_field_ptr (split : ptr) id :=
    split ,, _field (Field stock_trail_split_buffer_class (field_name.Id id)).
  Local Definition stock_trail_split_structR (split : ptr) qs :=
    (split |-> structR stock_trail_split_buffer_class qs$m)%I.
  Local Definition stock_trail_split_ptrR (field value : ptr) :=
    (field |-> primR stock_trail_int_pointer 1$m (Vptr value))%I.
  Local Definition stock_trail_split_rawR (field : ptr) :=
    (field |-> anyR stock_trail_int_pointer 1$m)%I.

  Local Lemma wp_stock_trail_split_direct_lval ρ (split : ptr) field qs K :
    _this ρ = split ->
    let O := stock_trail_split_structR split qs in
    let F := stock_trail_split_field_ptr split field in
    O ** reference_to stock_trail_int_pointer F ** (O -* K F FreeTemps.id)
    |-- wp_lval stock_propagation_tu ρ (stock_trail_split_buffer_field field) K.
  Proof.
    intros Hthis O F. iIntros "(HO & #HF & HK)".
    unfold stock_trail_split_buffer_field, stock_trail_split_buffer_this.
    iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_propagation_tu ρ stock_trail_split_buffer_class split qs false
      with "[$HO HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers].
    iSplitR; [iExact "HF"|]. iApply ("HK" with "HO").
  Qed.

  Local Lemma wp_stock_trail_allocation_read ρ (result : ptr) field ty info K :
    _local ρ "__allocation" = result -> (ty = stock_trail_int_pointer \/ ty = Tulong) ->
    let O := (result |-> structR stock_trail_allocation_class 1$m)%I in
    let F := (stock_trail_allocation_field result field |-> primR ty 1$m info)%I in
    O ** F ** (O -* F -* K info FreeTemps.id)
    |-- wp_operand stock_propagation_tu ρ (stock_trail_allocation_read field ty) K.
  Proof.
    intros Hlocal [-> | ->] O F.
    all: iIntros "(HO & HF & HK)"; unfold stock_trail_allocation_read;
      iApply wp_operand_cast_l2r_prim; iApply wp_glval_lval; [reflexivity|];
      iApply wp_lval_member; [reflexivity|]; iApply wp_glval_lval; [reflexivity|];
      iApply wp_lval_var; rewrite Hlocal; cbn [read_decl erase_qualifiers];
      iDestruct (structR_reference_to with "HO") as "#Href";
      iDestruct (observe (reference_to _ _) with "HF") as "#Fref";
      iSplitR; [iExact "Href"|]; iSplitR; [iExact "Fref"|];
      iExists info; iSplit;
      [iExists (cQp.mk false 1); iFrame "HF"|iApply ("HK" with "HO HF")].
  Qed.

  Local Lemma wp_stock_trail_split_pointer_store ρ lhs rhs (field value : ptr) (P S : mpred) K :
    (forall Ke, P ** (Forall ft, [| ft_nop stock_propagation_tu ft |] -* S -* Ke (Vptr value) ft)
      |-- wp_operand stock_propagation_tu ρ rhs Ke) ->
    (forall Ke, S ** reference_to stock_trail_int_pointer field ** (S -* Ke field FreeTemps.id)
      |-- wp_lval stock_propagation_tu ρ lhs Ke) ->
    P ** stock_trail_split_rawR field **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* S -* stock_trail_split_ptrR field value -* K field ft)
    |-- wp_lval stock_propagation_tu ρ (Eassign lhs rhs stock_trail_int_pointer) K.
  Proof.
    intros Hr Hl. iIntros "(HP & HF & HK)".
    iApply wp_lval_assign.
    assert (Hver : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver /=. unfold WPE.Mseq.
    iApply (Hr with "[$HP HF HK]"). iIntros (ft Hft) "HS".
    assert (Hobs : Observe (reference_to stock_trail_int_pointer field) (stock_trail_split_rawR field)).
    { eapply observe_intro_persistent; [typeclasses eauto|].
      assert (Hany : stock_trail_split_rawR field
        |-- (Exists v : val, field |-> tptstoR stock_trail_int_pointer 1$m v)%I).
      { unfold stock_trail_split_rawR. rewrite -_at_exists. apply _at_mono, anyR_tptstoR_val. done. }
      iIntros "HF". iDestruct (Hany with "HF") as (v) "HF".
      iDestruct (observe (reference_to stock_trail_int_pointer field) with "HF") as "#Htyped". iExact "Htyped". }
    iDestruct (observe (reference_to stock_trail_int_pointer field) with "HF") as "#Href".
    iApply (Hl with "[$HS $Href HF HK]"). iIntros "HS".
    iFrame "HF". iIntros "HF".
    iEval (rewrite tptsto_fuzzyR_intro tptsto_fuzzyR_Vxxx_primR //) in "HF".
    iApply ("HK" with "[%] HS HF"). repeat apply ft_nop_seq; first [assumption|apply ft_nop_id].
  Qed.
  Local Lemma wp_stock_trail_split_install_first ρ (split result buffer : ptr) qs actual rest K :
    _this ρ = split -> _local ρ "__allocation" = result ->
    let O := stock_trail_split_structR split qs in
    let R := stock_trail_allocation_resultR result buffer actual in
    let First := stock_trail_split_field_ptr split "__first_" in
    O ** R ** stock_trail_split_rawR First **
    (O -* R -* stock_trail_split_ptrR First buffer -* wp_block stock_propagation_tu ρ rest K)
    |-- wp_block stock_propagation_tu ρ (stock_trail_split_install_first :: rest) K.
  Proof.
    intros Hthis Hresult O R First. iIntros "(HO & HR & HF & HK)".
    rewrite (wp_block_unfold stock_propagation_tu ρ (stock_trail_split_install_first :: rest) K).
    iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard, stock_trail_split_install_first. cbn [valcat_of is_bf_glvalue].
    iApply (wp_stock_trail_split_pointer_store _ _ _ First buffer (O ** R)%I (O ** R)%I
      with "[$HO $HR $HF HK]").
    - intros Ke. iIntros "((HO & HA & HP & Hcount) & HK)".
      iApply (wp_stock_trail_allocation_read _ result "ptr" stock_trail_int_pointer (Vptr buffer)
        with "[$HA $HP HO Hcount HK]"); [exact Hresult|auto|].
      iIntros "HA HP". iApply ("HK" with "[%] [$HO $HA $HP $Hcount]"). apply ft_nop_id.
    - intros Ke. iIntros "((HO & HR) & #Href & HK)".
      iApply (wp_stock_trail_split_direct_lval _ split "__first_" qs with "[$HO $Href HR HK]"); [exact Hthis|].
      iIntros "HO". iApply ("HK" with "[$HO $HR]").
    - iIntros (ft Hft) "[HO HR] HF". iApply Hft.
      cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono. iApply ("HK" with "HO HR HF").
  Qed.

  Local Lemma wp_stock_trail_split_install_count ρ (result buffer cap_arg : ptr) request actual rest K :
    _local ρ "__allocation" = result -> _local ρ "__cap" = cap_arg ->
    let R := stock_trail_allocation_resultR result buffer actual in
    let Before := (cap_arg |-> primR Tulong 1$m (Vint request))%I in
    let After := (cap_arg |-> primR Tulong 1$m (Vint actual))%I in
    R ** Before ** (R -* After -* wp_block stock_propagation_tu ρ rest K)
    |-- wp_block stock_propagation_tu ρ (stock_trail_split_install_count :: rest) K.
  Proof.
    intros Hresult Hcap R Before After. iIntros "((HA & HP & Hcount) & Hcap & HK)".
    rewrite (wp_block_unfold stock_propagation_tu ρ (stock_trail_split_install_count :: rest) K).
    iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard, stock_trail_split_install_count. cbn [valcat_of is_bf_glvalue].
    iApply wp_lval_assign.
    assert (Hver : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver /=. unfold WPE.Mseq.
    iApply (wp_stock_trail_allocation_read _ result "count" Tulong (Vint actual)
      with "[$HA $Hcount HP Hcap HK]"); [exact Hresult|auto|].
    iIntros "HA Hcount".
    iApply wp_lval_var. rewrite Hcap. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tulong cap_arg) with "Hcap") as "#Href".
    iSplitR; [iExact "Href"|].
    iEval (unfold Before; rewrite primR_anyR) in "Hcap". iFrame "Hcap".
    iIntros "Hcap". iEval (rewrite tptsto_fuzzyR_intro tptsto_fuzzyR_Vxxx_primR //) in "Hcap".
    iApply (ft_nop_seq _ _ _ (ft_nop_id stock_propagation_tu) (ft_nop_id stock_propagation_tu)).
    cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono.
    iApply ("HK" with "[$HA $HP $Hcount] Hcap").
  Qed.

  (** Copy both fields of the native allocation result into the state
      consumed by the constructor's pointer-offset assignments. *)
  Theorem wp_stock_trail_split_install_allocation ρ (split result buffer cap_arg : ptr) qs request actual (K : Kpred) :
    _this ρ = split -> _local ρ "__allocation" = result -> _local ρ "__cap" = cap_arg ->
    let O := stock_trail_split_structR split qs in
    let R := stock_trail_allocation_resultR result buffer actual in
    let First := stock_trail_split_field_ptr split "__first_" in
    O ** R ** stock_trail_split_rawR First ** cap_arg |-> primR Tulong 1$m (Vint request) **
    (O -* R -* stock_trail_split_ptrR First buffer -* cap_arg |-> primR Tulong 1$m (Vint actual) -* K Normal)
    |-- wp_block stock_propagation_tu ρ stock_trail_split_install_allocation K.
  Proof.
    intros Hthis Hresult Hcap O R First. iIntros "(HO & HR & HF & HA & HK)".
    unfold stock_trail_split_install_allocation.
    iApply (wp_stock_trail_split_install_first with "[$HO $HR $HF HA HK]"); [exact Hthis|exact Hresult|].
    iIntros "HO HR HF".
    iApply (wp_stock_trail_split_install_count with "[$HR $HA HO HF HK]"); [exact Hresult|exact Hcap|].
    iIntros "HR HA". iApply wp_block_nil. iApply ("HK" with "HO HR HF HA").
  Qed.
End InstallAllocationResult.

Definition stock_trail_allocation_dtor :=
  Build_Dtor stock_trail_allocation_class CC_C exception_spec.NoThrow (Some Defaulted).
Lemma stock_trail_allocation_dtor_in_tu :
  stock_propagation_tu.(symbols) !! stock_trail_allocation_dtor_name =
    Some (Odestructor stock_trail_allocation_dtor).
Proof. vm_compute. reflexivity. Qed.

Section AllocationResultScope.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_trail_allocation_dtor (result buffer : ptr) actual (Q : ptr -> epred) :
    denoteModule stock_propagation_tu ** stock_trail_allocation_resultR result buffer actual **
    (Forall rp : ptr, result |-> tblockR stock_trail_allocation_type 1$m -*
      rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_dtor stock_propagation_tu stock_trail_allocation_dtor [result] Q.
  Proof.
    iIntros "(#Hmod & (HO & HP & HC) & HQ)".
    iDestruct (observe [| stock_propagation_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iApply wp_dtor_intro. cbn [stock_trail_allocation_dtor d_body d_class].
    iNext. rewrite /Kreturn_void /Kreturn_void_inner /KP /=.
    iFrame "HO". unfold wpd_members. cbn [stock_trail_allocation_layout s_fields].
    rewrite -!interp_intro_seq -!interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "HC". iFrame "HC".
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "HP". iFrame "HP".
    iApply interp_intro_id. unfold wp_revert_identity.
    rewrite (stock_trail_allocation_identity true [stock_trail_allocation_class] Hmodel)
      (stock_trail_allocation_identity false [] Hmodel) !_at_emp.
    iSplitR; [done|]. iIntros "_".
    unfold wpd_bases. cbn [stock_trail_allocation_layout s_bases map FreeTemps.seqs_rev].
    iApply interp_intro_id. iIntros "Hstorage". iNext.
    iIntros (rp) "HR". iApply ("HQ" with "Hstorage HR").
  Qed.

  Lemma wp_stock_trail_allocation_scope (result buffer : ptr) actual (K : epred) :
    denoteModule stock_propagation_tu ** stock_trail_allocation_resultR result buffer actual ** K
    |-- interp stock_propagation_tu (FreeTemps.delete (Some "__allocation"%pstring)
       stock_trail_allocation_type result) K.
  Proof.
    iIntros "(#Hmod & HO & HK)". rewrite -interp_intro_delete destroy_val_unfold /=.
    iModIntro. iNext.
    iApply wp_destroy_named_intro_struct; [exact stock_trail_allocation_layout_in_tu|].
    iApply wp_destructor_intro. unfold wp_mfptr.
    iDestruct (observe [| stock_propagation_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_trail_allocation_dtor_in_tu with "Hmod") as "#Hdtor".
    iEval (unfold denoteSymbol; cbn [stock_trail_allocation_dtor d_body]; rewrite _at_as_Rep) in "Hdtor".
    iDestruct (dtor_at_ok stock_propagation_tu Hmodel stock_trail_allocation_dtor
      (_global stock_trail_allocation_dtor_name) with "Hdtor") as "Hcall".
    iApply "Hcall". iApply (wp_stock_trail_allocation_dtor with "[$Hmod $HO HK]").
    iIntros (rp) "HB HR". iExists Vvoid. iFrame.
  Qed.
End AllocationResultScope.

Definition stock_trail_split_nonzero_body :=
  stock_trail_split_allocation_decl :: stock_trail_split_install_allocation.

Lemma stock_trail_split_nonzero_body_in_tu :
  (match stock_propagation_tu.(symbols) !! stock_trail_split_buffer_ctor_name with
   | Some (Oconstructor ctor) =>
      match ctor.(c_body) with
      | Some (UserDefined (_, Sseq (Sif None None _ _ (Sseq ss) :: _))) => Some ss
      | _ => None
      end
   | _ => None
   end) = Some stock_trail_split_nonzero_body.
Proof. vm_compute. reflexivity. Qed.

Section NativeSplitAllocation.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_trail_split_nonzero_body ρ (split allocator cap_arg : ptr) qs qc qa count
      (Before : mpred) (Allocated : ptr -> mpred) (K : Kpred) :
    _this ρ = split -> _local ρ "__cap" = cap_arg ->
    size_of σ Tint = Some 4%N -> align_of Tint = Some 4%N ->
    0 < count <= stock_trail_max_size ->
    stock_trail_consteval_false ->
    stock_trail_new_success (count * 4) Before Allocated ->
    let R := stock_trail_split_allocatorR split allocator qs qc qa in
    let N := (cap_arg |-> primR Tulong 1$m (Vint count))%I in
    let First := stock_trail_split_field_ptr split "__first_" in
    denoteModule stock_propagation_tu **
    reference_to stock_trail_allocate_at_least_type (_global stock_trail_allocate_at_least_name) **
    R ** N ** First |-> anyR stock_trail_int_pointer 1$m ** stock_trail_runtime_symbols allocator ** Before **
    (Forall buffer : ptr, R -* N -* First |-> primR stock_trail_int_pointer 1$m (Vptr buffer) -*
      Allocated buffer -* K Normal)
    |-- wp_block stock_propagation_tu ρ stock_trail_split_nonzero_body K.
  Proof.
    intros Hthis Hcap Hsize Halign Hcount Hruntime Hnew R N First.
    iIntros "(#Hmod & #Hfn & HR & HN & HF & #Hruntime & HB & HK)".
    unfold stock_trail_split_nonzero_body, stock_trail_split_allocation_decl. rewrite wp_block_unfold.
    rewrite wp_decls_eq /=. iModIntro. iNext. iIntros (result).
    iApply (wp_stock_trail_split_allocate_from_builtins _ result split allocator cap_arg qs qc qa count Before Allocated
      with "[$Hfn $HR $HN $HB HF HK]");
      [exact Hthis|exact Hcap|exact Hsize|exact Halign|exact Hcount|exact Hruntime|exact Hnew|].
    iSplitR "HF HK"; [iExact "Hmod"|].
    iSplitR "HF HK"; [iExact "Hruntime"|].
    iIntros (buffer ft Hft) "HR HN HM Hresult". iApply Hft. do 2 iModIntro. iNext. iModIntro.
    iDestruct "HR" as "(HO & HC & HA)".
    iApply (wp_stock_trail_split_install_allocation _ split result buffer cap_arg qs count count
      with "[$HO $Hresult $HF $HN HC HA HM HK]"); [exact Hthis|reflexivity|exact Hcap|].
    iIntros "HO Hresult HF HN".
    rewrite /Kfree /Kfree_inner /= -interp_intro_seq -interp_intro_id.
    iApply (wp_stock_trail_allocation_scope with "[$Hmod $Hresult HO HC HA HF HN HM HK]").
    iSplitR; [done|]. iApply ("HK" with "[$HO $HC $HA] HN HF HM").
  Qed.
End NativeSplitAllocation.

Definition stock_trail_split_buffer_cap_field :=
  Emember false stock_trail_split_buffer_cap_record (field_name.Id "__cap_") false stock_trail_int_pointer.
Definition stock_trail_split_buffer_offset local :=
  Ebinop Badd (Ecast Cl2r (stock_trail_split_buffer_field "__first_")) (Ecast Cl2r (Evar local Tulong))
    stock_trail_int_pointer.
Definition stock_trail_split_buffer_end_assign :=
  Eassign (stock_trail_split_buffer_field "__end_") (stock_trail_split_buffer_offset "__start") stock_trail_int_pointer.
Definition stock_trail_split_buffer_set_begin_end :=
  Sexpr (Eassign (stock_trail_split_buffer_field "__begin_") (Ecast Cl2r stock_trail_split_buffer_end_assign)
    stock_trail_int_pointer).
Definition stock_trail_split_buffer_set_cap :=
  Sexpr (Eassign stock_trail_split_buffer_cap_field (stock_trail_split_buffer_offset "__cap") stock_trail_int_pointer).
Definition stock_trail_split_buffer_finish := [stock_trail_split_buffer_set_begin_end; stock_trail_split_buffer_set_cap].

Lemma stock_trail_split_buffer_finish_in_tu :
  (match stock_propagation_tu.(symbols) !! stock_trail_split_buffer_ctor_name with
   | Some (Oconstructor ctor) =>
      match ctor.(c_body) with
      | Some (UserDefined (_, Sseq (_ :: rest))) => Some rest
      | _ => None
      end
   | _ => None
   end) = Some stock_trail_split_buffer_finish.
Proof. vm_compute. reflexivity. Qed.


Section TrailSplitBufferFields.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_trail_split_cap_ptr (split : ptr) :=
    stock_trail_split_cap_record_ptr split ,,
      _field (Field stock_trail_split_buffer_cap_class (field_name.Id "__cap_")).

  Local Definition stock_trail_split_cap_structR (split : ptr) qc :=
    (stock_trail_split_cap_record_ptr split |-> structR stock_trail_split_buffer_cap_class qc$m)%I.

  Local Lemma wp_stock_trail_split_cap_lval ρ (split : ptr) qs qc K :
    _this ρ = split ->
    let O := stock_trail_split_structR split qs in
    let C := stock_trail_split_cap_structR split qc in
    let F := stock_trail_split_cap_ptr split in
    O ** C ** reference_to stock_trail_int_pointer F ** (O -* C -* K F FreeTemps.id)
    |-- wp_lval stock_propagation_tu ρ stock_trail_split_buffer_cap_field K.
  Proof.
    intros Hthis O C F. iIntros "(HO & HC & #HF & HK)".
    unfold stock_trail_split_buffer_cap_field, stock_trail_split_buffer_cap_record, stock_trail_split_buffer_this.
    iApply wp_lval_member; [reflexivity|]. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_propagation_tu ρ stock_trail_split_buffer_class split qs false
      with "[$HO HC HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers].
    iDestruct (structR_reference_to with "HC") as "#Hcap".
    iSplitR; [iExact "Hcap"|]. iSplitR; [iExact "HF"|].
    iApply ("HK" with "HO HC").
  Qed.

  Local Lemma wp_stock_trail_split_offset ρ local (split buffer arg : ptr) qs offset K :
    _this ρ = split -> _local ρ local = arg -> is_Some (size_of σ Tint) ->
    let O := stock_trail_split_structR split qs in
    let A := (arg |-> primR Tulong 1$m (Vint offset))%I in
    let F := stock_trail_split_ptrR (stock_trail_split_field_ptr split "__first_") buffer in
    let Value := buffer .[ Tint ! offset ] in
    O ** F ** A ** valid_ptr Value **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* O -* F -* A -* K (Vptr Value) ft)
    |-- wp_operand stock_propagation_tu ρ (stock_trail_split_buffer_offset local) K.
  Proof.
    intros Hthis Hlocal Hsize O A F Value.
    iIntros "(HO & HF & HA & #Hv & HK)".
    iDestruct (observe (has_type (Vptr buffer) stock_trail_int_pointer) with "HF") as "#Hb".
    iDestruct (observe (has_type (Vint offset) Tulong) with "HA") as "#Hi".
    unfold stock_trail_split_buffer_offset.
    change (Ecast Cl2r (stock_trail_split_buffer_field "__first_")) with
      (indexed_buffer_read_on false stock_trail_split_buffer_class Tint "__first_").
    iApply wp_operand_binop; [reflexivity|]. iApply eval2_intro. iSplit.
    - iApply (wp_stock_vector_endpoint_in stock_propagation_tu _ _ _ _ _ _ _ _ _ with "[$HO $HF HA HK]"); [reflexivity|exact Hthis|].
      iIntros "HO HF".
      iApply (wp_stock_allocate_count_in stock_propagation_tu _ _ _ _ with "[$HA HO HF HK]"); [exact Hlocal|].
      iIntros "HA".
      iExists (Vptr Value). iSplitR.
      + iSplitR; [|done]. iRight.
        iApply (eval_ptr_int_add stock_propagation_tu int_rank.Ilong Unsigned buffer Value offset Tint);
          [exact Hsize|reflexivity|iFrame "#"].
      + iApply ("HK" with "[%] HO HF HA"). repeat apply ft_nop_seq; apply ft_nop_id.
    - iApply (wp_stock_allocate_count_in stock_propagation_tu _ _ _ _ with "[$HA HO HF HK]"); [exact Hlocal|].
      iIntros "HA". iApply (wp_stock_vector_endpoint_in stock_propagation_tu _ _ _ _ _ _ _ _ _ with "[$HO $HF HA HK]"); [reflexivity|exact Hthis|].
      iIntros "HO HF".
      iExists (Vptr Value). iSplitR.
      + iSplitR; [|done]. iRight.
        iApply (eval_ptr_int_add stock_propagation_tu int_rank.Ilong Unsigned buffer Value offset Tint);
          [exact Hsize|reflexivity|iFrame "#"].
      + iApply ("HK" with "[%] HO HF HA"). repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

End TrailSplitBufferFields.

Section PublishTrailSplitBuffer.
  Context `{Σ : cpp_logic} {σ : genv}.

  Section WithBuffer.
    Variables (ρ : region) (split buffer start_arg cap_arg : ptr) (qs qc : Qp) (start capacity : Z).

    Local Definition O := stock_trail_split_structR split qs.
    Local Definition C := stock_trail_split_cap_structR split qc.
    Local Definition First := stock_trail_split_ptrR (stock_trail_split_field_ptr split "__first_") buffer.
    Local Definition Start := (start_arg |-> primR Tulong 1$m (Vint start))%I.
    Local Definition Count := (cap_arg |-> primR Tulong 1$m (Vint capacity))%I.
    Local Definition Begin := stock_trail_split_field_ptr split "__begin_".
    Local Definition End := stock_trail_split_field_ptr split "__end_".
    Local Definition Limit := stock_trail_split_cap_ptr split.
    Local Definition Position := buffer .[ Tint ! start ].
    Local Definition Cap := buffer .[ Tint ! capacity ].

    Local Lemma wp_stock_trail_split_end_value K :
      _this ρ = split -> _local ρ "__start" = start_arg -> is_Some (size_of σ Tint) ->
      O ** First ** Start ** stock_trail_split_rawR End ** valid_ptr Position **
      (Forall ft, [| ft_nop stock_propagation_tu ft |] -* O -* First -* Start -*
        stock_trail_split_ptrR End Position -* K (Vptr Position) ft)
      |-- wp_operand stock_propagation_tu ρ (Ecast Cl2r stock_trail_split_buffer_end_assign) K.
    Proof.
      intros Hthis Hstart Hsize.
      iIntros "(HO & HF & HA & HE & #Hv & HK)".
      iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
      unfold stock_trail_split_buffer_end_assign.
      iApply (wp_stock_trail_split_pointer_store _ _ _ End Position (O ** First ** Start ** valid_ptr Position)%I
        (O ** First ** Start)%I with "[$HO $HF $HA $Hv $HE HK]").
      - intros Ke. iIntros "((HO & HF & HA & #Hv) & HK)".
        iApply (wp_stock_trail_split_offset _ "__start" split buffer start_arg qs start
          with "[$HO $HF $HA $Hv HK]"); [exact Hthis|exact Hstart|exact Hsize|].
        iIntros (ft Hft) "HO HF HA". iApply ("HK" with "[%] [$HO $HF $HA]"). exact Hft.
      - intros Ke. iIntros "((HO & HF & HA) & #Href & HK)".
        iApply (wp_stock_trail_split_direct_lval _ split "__end_" qs with "[$HO $Href HF HA HK]"); [exact Hthis|].
        iIntros "HO". iApply ("HK" with "[$HO $HF $HA]").
      - iIntros (ft Hft) "(HO & HF & HA) HE".
        iExists (Vptr Position). iSplit.
        + iExists (cQp.mk false 1). iFrame "HE".
        + iApply ("HK" with "[%] HO HF HA HE"). exact Hft.
    Qed.

    Local Lemma wp_stock_trail_split_begin_end rest (K : Kpred) :
      _this ρ = split -> _local ρ "__start" = start_arg -> is_Some (size_of σ Tint) ->
      O ** First ** Start ** stock_trail_split_rawR Begin ** stock_trail_split_rawR End ** valid_ptr Position **
      (O -* First -* Start -* stock_trail_split_ptrR Begin Position -* stock_trail_split_ptrR End Position -*
        wp_block stock_propagation_tu ρ rest K)
      |-- wp_block stock_propagation_tu ρ (stock_trail_split_buffer_set_begin_end :: rest) K.
    Proof.
      intros Hthis Hstart Hsize. iIntros "(HO & HF & HA & HB & HE & #Hv & HK)".
      rewrite (wp_block_unfold stock_propagation_tu ρ (stock_trail_split_buffer_set_begin_end :: rest) K).
      iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
      unfold wp_discard, stock_trail_split_buffer_set_begin_end. cbn [valcat_of is_bf_glvalue].
      iApply (wp_stock_trail_split_pointer_store _ _ _ Begin Position
        (O ** First ** Start ** stock_trail_split_rawR End ** valid_ptr Position)%I
        (O ** First ** Start ** stock_trail_split_ptrR End Position)%I with "[$HO $HF $HA $HE $Hv $HB HK]").
      - intros Ke. iIntros "((HO & HF & HA & HE & #Hv) & HK)".
        iApply (wp_stock_trail_split_end_value with "[$HO $HF $HA $HE $Hv HK]");
          [exact Hthis|exact Hstart|exact Hsize|].
        iIntros (ft Hft) "HO HF HA HE". iApply ("HK" with "[%] [$HO $HF $HA $HE]"). exact Hft.
      - intros Ke. iIntros "((HO & HF & HA & HE) & #Href & HK)".
        iApply (wp_stock_trail_split_direct_lval _ split "__begin_" qs with "[$HO $Href HF HA HE HK]"); [exact Hthis|].
        iIntros "HO". iApply ("HK" with "[$HO $HF $HA $HE]").
      - iIntros (ft Hft) "(HO & HF & HA & HE) HB". iApply Hft.
        cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono. iApply ("HK" with "HO HF HA HB HE").
    Qed.

    Local Lemma wp_stock_trail_split_capacity rest (K : Kpred) :
      _this ρ = split -> _local ρ "__cap" = cap_arg -> is_Some (size_of σ Tint) ->
      O ** C ** First ** Count ** stock_trail_split_rawR Limit ** valid_ptr Cap **
      (O -* C -* First -* Count -* stock_trail_split_ptrR Limit Cap -* wp_block stock_propagation_tu ρ rest K)
      |-- wp_block stock_propagation_tu ρ (stock_trail_split_buffer_set_cap :: rest) K.
    Proof.
      intros Hthis Hcap Hsize. iIntros "(HO & HC & HF & HA & HL & #Hv & HK)".
      rewrite (wp_block_unfold stock_propagation_tu ρ (stock_trail_split_buffer_set_cap :: rest) K).
      iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
      unfold wp_discard, stock_trail_split_buffer_set_cap. cbn [valcat_of is_bf_glvalue].
      iApply (wp_stock_trail_split_pointer_store _ _ _ Limit Cap (O ** C ** First ** Count ** valid_ptr Cap)%I
        (O ** C ** First ** Count)%I with "[$HO $HC $HF $HA $Hv $HL HK]").
      - intros Ke. iIntros "((HO & HC & HF & HA & #Hv) & HK)".
        iApply (wp_stock_trail_split_offset _ "__cap" split buffer cap_arg qs capacity
          with "[$HO $HF $HA $Hv HC HK]"); [exact Hthis|exact Hcap|exact Hsize|].
        iIntros (ft Hft) "HO HF HA". iApply ("HK" with "[%] [$HO $HC $HF $HA]"). exact Hft.
      - intros Ke. iIntros "((HO & HC & HF & HA) & #Href & HK)".
        iApply (wp_stock_trail_split_cap_lval _ split qs qc with "[$HO $HC $Href HF HA HK]"); [exact Hthis|].
        iIntros "HO HC". iApply ("HK" with "[$HO $HC $HF $HA]").
      - iIntros (ft Hft) "(HO & HC & HF & HA) HL". iApply Hft.
        cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono. iApply ("HK" with "HO HC HF HA HL").
    Qed.

    (** The final two statements of the native split-buffer constructor.
        Both offsets are relative to the returned allocation, and the
        newly constructed buffer has an empty live range at [start]. *)
    Theorem wp_stock_trail_split_finish (K : Kpred) :
      _this ρ = split -> _local ρ "__start" = start_arg -> _local ρ "__cap" = cap_arg ->
      is_Some (size_of σ Tint) ->
      O ** C ** First ** Start ** Count **
      stock_trail_split_rawR Begin ** stock_trail_split_rawR End ** stock_trail_split_rawR Limit **
      valid_ptr Position ** valid_ptr Cap **
      (O -* C -* First -* Start -* Count -* stock_trail_split_ptrR Begin Position -* stock_trail_split_ptrR End Position -*
        stock_trail_split_ptrR Limit Cap -* K Normal)
      |-- wp_block stock_propagation_tu ρ stock_trail_split_buffer_finish K.
    Proof.
      intros Hthis Hstart Hcap Hsize.
      iIntros "(HO & HC & HF & HA & HQ & HB & HE & HL & #Hv & #Hcap & HK)".
      unfold stock_trail_split_buffer_finish.
      iApply (wp_stock_trail_split_begin_end with "[$HO $HF $HA $HB $HE $Hv HC HQ HL HK]");
        [exact Hthis|exact Hstart|exact Hsize|].
      iIntros "HO HF HA HB HE".
      iApply (wp_stock_trail_split_capacity with "[$HO $HC $HF $HQ $HL $Hcap HA HB HE HK]");
        [exact Hthis|exact Hcap|exact Hsize|].
      iIntros "HO HC HF HQ HL". iApply wp_block_nil.
      iApply ("HK" with "HO HC HF HA HQ HB HE HL").
    Qed.
  End WithBuffer.
End PublishTrailSplitBuffer.

Definition stock_trail_split_empty_branch :=
  Sseq [Sexpr (Eassign (stock_trail_split_buffer_field "__first_")
    (Ecast (Cnull2ptr stock_trail_int_pointer) Enull) stock_trail_int_pointer)].
Definition stock_trail_split_ctor_statements :=
  Sif None None stock_split_capacity_zero stock_trail_split_empty_branch (Sseq stock_trail_split_nonzero_body)
    :: stock_trail_split_buffer_finish.

Lemma stock_trail_split_ctor_statements_in_tu :
  (match stock_propagation_tu.(symbols) !! stock_trail_split_buffer_ctor_name with
   | Some (Oconstructor ctor) =>
      match ctor.(c_body) with Some (UserDefined (_, Sseq ss)) => Some ss | _ => None end
   | _ => None
   end) = Some stock_trail_split_ctor_statements.
Proof. vm_compute. reflexivity. Qed.

Section PositiveTrailSplitConstruction.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_trail_split_capacity_zero ρ (cap_arg : ptr) count (P : mpred) K :
    _local ρ "__cap" = cap_arg -> 0 < count ->
    let N := (cap_arg |-> primR Tulong 1$m (Vint count))%I in
    N ** P ** (Forall ft, [| ft_nop stock_propagation_tu ft |] -* N -* P -* K (Vbool false) ft)
    |-- wp_operand stock_propagation_tu ρ stock_split_capacity_zero K.
  Proof.
    intros Hcap Hpos N. iIntros "(HN & HP & HK)".
    iDestruct (observe (has_type (Vint count) Tulong) with "HN") as "#Hcount".
    iEval (rewrite has_type_nonptr //) in "Hcount". iDestruct "Hcount" as %Htype.
    unfold stock_split_capacity_zero.
    iApply (wp_stock_heap_unsigned_binop_in stock_propagation_tu _ Beq _ _ count 0 Tulong Tbool (Vbool false) (N ** P)%I
      with "[$HN $HP HK]"); [reflexivity|reflexivity|eexists; split; reflexivity| | | |].
    - replace (Vbool false) with (Vbool (bool_decide (count = 0))) by (rewrite bool_decide_false; [done|lia]).
      eapply eval_eq; [typeclasses eauto|constructor|exact Htype|].
      rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia.
    - intros Ke. iIntros "((HN & HP) & HK)".
      iApply (wp_stock_allocate_count_in stock_propagation_tu _ "__cap" with "[$HN HP HK]"); [exact Hcap|].
      iIntros "HN". iApply ("HK" with "[%] [$HN $HP]"). apply ft_nop_id.
    - intros Ke. iIntros "[HP HK]". iApply wp_operand_cast_integral.
      iApply (wp_op_int _ _ 0); [exact int_bound_0|]. iExists (Vint 0). iSplitR.
      + iPureIntro. unfold conv_int. split; [apply int_bound_has_type, int_bound_0|reflexivity].
      + iApply ("HK" with "[%] HP"). apply ft_nop_id.
    - iIntros (ft Hft) "[HN HP]". iApply ("HK" with "[%] HN HP"). exact Hft.
  Qed.

  Definition stock_trail_split_contentsR (split allocator buffer : ptr) qs qc qa start count :=
    (stock_trail_split_allocatorR split allocator qs qc qa **
     stock_trail_split_field_ptr split "__first_" |-> primR stock_trail_int_pointer 1$m (Vptr buffer) **
     stock_trail_split_field_ptr split "__begin_" |-> primR stock_trail_int_pointer 1$m
       (Vptr (buffer .[ Tint ! start ])) **
     stock_trail_split_field_ptr split "__end_" |-> primR stock_trail_int_pointer 1$m
       (Vptr (buffer .[ Tint ! start ])) **
     stock_trail_split_cap_ptr split |-> primR stock_trail_int_pointer 1$m
       (Vptr (buffer .[ Tint ! count ])))%I.


  (** The successful positive-capacity constructor body after member
      initialization. The allocation supplies both the start pointer
      and the one-past-capacity pointer. *)
  Theorem wp_stock_trail_split_positive_body ρ (split allocator cap_arg start_arg : ptr) qs qc qa start count
      (Before : mpred) (Allocated : ptr -> mpred) (K : Kpred) :
    _this ρ = split -> _local ρ "__cap" = cap_arg -> _local ρ "__start" = start_arg ->
    size_of σ Tint = Some 4%N -> align_of Tint = Some 4%N ->
    0 <= start < count -> count <= stock_trail_max_size ->
    stock_trail_consteval_false ->
    let Memory buffer := (Allocated buffer ** valid_ptr (buffer .[ Tint ! start ]) **
      valid_ptr (buffer .[ Tint ! count ]))%I in
    stock_trail_new_success (count * 4) Before Memory ->
    let R := stock_trail_split_allocatorR split allocator qs qc qa in
    let N := (cap_arg |-> primR Tulong 1$m (Vint count))%I in
    let S := (start_arg |-> primR Tulong 1$m (Vint start))%I in
    denoteModule stock_propagation_tu **
    reference_to stock_trail_allocate_at_least_type (_global stock_trail_allocate_at_least_name) ** R ** N ** S **
    stock_trail_split_rawR (stock_trail_split_field_ptr split "__first_") **
    stock_trail_split_rawR (stock_trail_split_field_ptr split "__begin_") **
    stock_trail_split_rawR (stock_trail_split_field_ptr split "__end_") **
    stock_trail_split_rawR (stock_trail_split_cap_ptr split) ** stock_trail_runtime_symbols allocator ** Before **
    (Forall buffer : ptr, stock_trail_split_contentsR split allocator buffer qs qc qa start count -*
      N -* S -* Memory buffer -* K Normal)
    |-- wp_block stock_propagation_tu ρ stock_trail_split_ctor_statements K.
  Proof.
    intros Hthis Hcap Hstart Hsize Halign Hbounds Hcount Hruntime Memory Hnew R N S.
    assert (Hsize_some : is_Some (size_of σ Tint)) by (rewrite Hsize; eexists; reflexivity).
    assert (Hpositive : 0 < count <= stock_trail_max_size) by lia.
    set (Rest := (denoteModule stock_propagation_tu **
      reference_to stock_trail_allocate_at_least_type (_global stock_trail_allocate_at_least_name) ** R ** S **
      stock_trail_split_rawR (stock_trail_split_field_ptr split "__first_") **
      stock_trail_split_rawR (stock_trail_split_field_ptr split "__begin_") **
      stock_trail_split_rawR (stock_trail_split_field_ptr split "__end_") **
      stock_trail_split_rawR (stock_trail_split_cap_ptr split) ** stock_trail_runtime_symbols allocator ** Before **
      (Forall buffer : ptr, stock_trail_split_contentsR split allocator buffer qs qc qa start count -*
        N -* S -* Memory buffer -* K Normal))%I).
    iIntros "(#Hmod & #Hfn & HR & HN & HS & HF & HB & HE & HC & #Hsymbols & Hbefore & HK)".
    iAssert Rest with "[HR HS HF HB HE HC Hbefore HK]" as "Hrest".
    { unfold Rest. iSplitR; [iExact "Hmod"|]. iSplitR; [iExact "Hfn"|].
      iFrame "HR HS HF HB HE HC Hbefore HK". iExact "Hsymbols". }
    unfold stock_trail_split_ctor_statements.
    iApply (wp_block_if _ _ _ _ _ _ _ false (N ** Rest)%I (N ** Rest)%I with "[$HN $Hrest]").
    - intros Ke. iIntros "((HN & HRst) & HK)".
      iApply (wp_stock_trail_split_capacity_zero _ cap_arg count Rest with "[$HN $HRst HK]");
        [exact Hcap|lia|].
      iIntros (ft Hft) "HN HRst". iApply ("HK" with "[%] [$HN $HRst]"). exact Hft.
    - discriminate.
    - intros _. iIntros "(HN & #Hmod & #Hfn & HR & HS & HF & HB & HE & HcapField & #Hsymbols & Hbefore & HK)".
      iApply wp_seq.
      iApply (wp_stock_trail_split_nonzero_body _ split allocator cap_arg qs qc qa count Before Memory
        with "[$Hfn $HR $HN $HF $Hbefore HS HB HE HcapField HK]");
        [exact Hthis|exact Hcap|exact Hsize|exact Halign|exact Hpositive|exact Hruntime|exact Hnew|].
      iSplitR "HS HB HE HcapField HK"; [iExact "Hmod"|].
      iSplitR "HS HB HE HcapField HK"; [iExact "Hsymbols"|].
      iIntros (buffer) "(HO & HC & Href) HN HF (HM & #Hpos & #Hlimit)".
      rewrite /Kseq /Kseq_inner /=.
      iApply (wp_stock_trail_split_finish ρ split buffer start_arg cap_arg qs qc start count
        with "[$HO $HC $HF $HS $HN $HB $HE $HcapField $Hpos $Hlimit Href HM HK]");
        [exact Hthis|exact Hstart|exact Hcap|exact Hsize_some|].
      iIntros "HO HC HF HS HN HB HE HCend".
      iApply ("HK" with "[$HO $HC $Href $HF $HB $HE $HCend] HN HS [$HM $Hpos $Hlimit]").
  Qed.
End PositiveTrailSplitConstruction.
