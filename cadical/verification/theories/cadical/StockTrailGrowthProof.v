From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockScoreRemovalProof
  StockScoreHeapProof StockScoreShrinkProof
  StockControlLimitsProof StockControlExtremumProof StockControlGrowthProof StockControlConstructProof
  StockQueueCallerProof StockQueueSearchProof
  StockTrailDecisionProof StockTrailConstructProof StockTrailAnnotationProof.

Open Scope Z_scope.

Definition stock_trail_allocator_max_name : obj_name :=
  Nscoped stock_trail_allocator_class (Nfunction function_qualifiers.Nc "max_size" []).
Definition stock_trail_allocator_max_denominator := Esizeof (inl Tint) Tulong.
Definition stock_trail_allocator_max_expr :=
  Ebinop Bdiv stock_allocator_max_numerator stock_trail_allocator_max_denominator Tulong.
Definition stock_trail_allocator_max_ast :=
  Build_Method Tulong stock_trail_allocator_class QC [] CC_C Ar_Definite exception_spec.NoThrow
    (Some (UserDefined (Sseq [Sreturn (Some stock_trail_allocator_max_expr)]))).

Lemma stock_trail_allocator_max_in_tu :
  stock_propagation_tu.(symbols) !! stock_trail_allocator_max_name = Some (Omethod stock_trail_allocator_max_ast).
Proof. vm_compute. reflexivity. Qed.

Definition stock_trail_max_size : Z := 4611686018427387903.
Lemma stock_trail_max_size_arithmetic :
  stock_trail_max_size = 18446744073709551615 / 4 /\
  Z.min stock_trail_max_size 9223372036854775807 = stock_trail_max_size.
Proof. split; [reflexivity|apply Z.min_l; unfold stock_trail_max_size; lia]. Qed.

Definition stock_trail_allocator_const_ref := Tref (Tconst (Tnamed stock_trail_allocator_class)).
Definition stock_trail_allocator_traits_max_name : obj_name :=
  Ninst (Nscoped stock_trail_traits_class
    (Nfunction function_qualifiers.N "max_size" [stock_trail_allocator_const_ref]))
    [Atype (Tnamed stock_trail_allocator_class); Avalue (Eint 0 Tint)].
Definition stock_trail_allocator_traits_max_expr :=
  Emember_call false (inl (stock_trail_allocator_max_name, Direct,
    Tfunction (@FunctionType type CC_C Ar_Definite Tulong [])))
    (Evar "__a" stock_trail_allocator_const_ref) [].
Definition stock_trail_allocator_traits_max_ast :=
  Build_Func Tulong [("__a", stock_trail_allocator_const_ref)]%pstring CC_C Ar_Definite exception_spec.NoThrow
    (Some (Impl (Sseq [Sreturn (Some stock_trail_allocator_traits_max_expr)]))).

Lemma stock_trail_allocator_traits_max_in_tu :
  stock_propagation_tu.(symbols) !! stock_trail_allocator_traits_max_name =
    Some (Ofunction stock_trail_allocator_traits_max_ast).
Proof. vm_compute. reflexivity. Qed.

Section AllocatorLimits.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma stock_limit_ulong z :
    0 <= z <= 18446744073709551615 -> has_type_prop (Vint z) Tulong.
  Proof. rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia. Qed.

  Local Lemma wp_stock_trail_allocator_numerator ρ (P : mpred) K :
    P ** (Forall ft, [| ft_nop stock_propagation_tu ft |] -* P -* K (Vint 18446744073709551615) ft)
    |-- wp_operand stock_propagation_tu ρ stock_allocator_max_numerator K.
  Proof.
    iIntros "[HP HK]". unfold stock_allocator_max_numerator.
    iApply wp_operand_explicit_cast. iApply wp_operand_cast_noop. iApply wp_operand_cast_integral.
    iApply wp_operand_unop. iApply (wp_op_int _ _ 0); [exact int_bound_0|].
    iExists (Vint (-1)). iSplitR.
    { iPureIntro. apply (eval_unop_not stock_propagation_tu int_rank.Iint Signed 0).
      apply int_bound_has_type. unfold int_bound. lia. }
    iExists (Vint 18446744073709551615). iSplitR.
    { iPureIntro. unfold conv_int. split; [apply int_bound_has_type; unfold int_bound; lia|reflexivity]. }
    iSplitR; [rewrite has_type_nonptr //; iPureIntro; apply stock_limit_ulong; lia|].
    iApply ("HK" with "[%] HP"). apply ft_nop_id.
  Qed.

  Lemma wp_stock_trail_allocator_max_expr ρ (P : mpred) K :
    size_of σ Tint = Some 4%N ->
    P ** (Forall ft, [| ft_nop stock_propagation_tu ft |] -* P -* K (Vint stock_trail_max_size) ft)
    |-- wp_operand stock_propagation_tu ρ stock_trail_allocator_max_expr K.
  Proof.
    intros Hsize. unfold stock_trail_allocator_max_expr.
    iApply (wp_stock_heap_unsigned_binop_in stock_propagation_tu _ Bdiv _ _ 18446744073709551615 4 Tulong Tulong _ P);
      [reflexivity|reflexivity|eexists; split; reflexivity| |apply wp_stock_trail_allocator_numerator|].
    - change stock_trail_max_size with (Z.quot 18446744073709551615 4).
      refine (eval_div stock_propagation_tu (ty:=Tulong) 18446744073709551615 4 _ _ _ _);
        [lia|apply stock_limit_ulong; lia|apply stock_limit_ulong; lia|].
      change (has_type_prop (Vint stock_trail_max_size) Tulong).
      apply stock_limit_ulong. unfold stock_trail_max_size. lia.
    - intros Ke. iIntros "[HP HK]". unfold stock_trail_allocator_max_denominator.
      iApply wp_operand_sizeof. iExists 4%N. iSplitR; [done|]. iSplitR.
      { iPureIntro. apply stock_limit_ulong. lia. }
      iApply ("HK" with "[%] HP"). apply ft_nop_id.
  Qed.

  (** The pinned C++17 allocator bound for the exact layout of int. *)
  Theorem wp_stock_trail_allocator_max (allocator : ptr) (Q : ptr -> epred) :
    size_of σ Tint = Some 4%N ->
    (Forall rp : ptr, rp |-> primR Tulong 1$m (Vint stock_trail_max_size) -* Q rp)
    |-- wp_method stock_propagation_tu stock_trail_allocator_max_ast [allocator] Q.
  Proof.
    intros Hsize. iIntros "HQ".
    iApply wp_method_intro. unfold stock_trail_allocator_max_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_trail_allocator_max_expr _ (Forall rp : ptr,
      rp |-> primR Tulong 1$m (Vint stock_trail_max_size) -* Q rp)%I with "[$HQ]"); [exact Hsize|].
    iIntros (ft Hft) "HQ HR".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HR".
    iApply Hft. iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. simpl. iNext. iApply ("HQ" with "HR").
  Qed.

  Local Lemma wp_stock_trail_allocator_traits_max_expr ρ (arg allocator : ptr) q K :
    _local ρ "__a" = arg -> size_of σ Tint = Some 4%N ->
    let A := (arg |-> primR stock_trail_allocator_ref q$m (Vref allocator))%I in
    denoteModule stock_propagation_tu ** A **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* A -* K (Vint stock_trail_max_size) ft)
    |-- wp_operand stock_propagation_tu ρ stock_trail_allocator_traits_max_expr K.
  Proof.
    intros Hlocal Hsize A. iIntros "(#Hmod & HA & HK)".
    unfold stock_trail_allocator_traits_max_expr. iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hver : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_lval_var. rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iExists allocator. iSplit.
    - iExists (cQp.mk false q). iFrame "HA".
    - cbn [nd_seqs wp.WPE.Mmap]. unfold dispatch. iNext.
      unfold wp_mfptr.
      change (Tmember_func (Tconst (Tnamed stock_trail_allocator_class))
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tulong []))))
        with (type_of_value (Omethod stock_trail_allocator_max_ast)).
      iDestruct (observe [| stock_propagation_tu ⊧ σ |] with "Hmod") as %Hmodel.
      iDestruct (denoteModule_denoteSymbol _ _ _ stock_trail_allocator_max_in_tu with "Hmod") as "#Hmethod".
      iEval (unfold denoteSymbol; cbn [stock_trail_allocator_max_ast m_body]; rewrite _at_as_Rep) in "Hmethod".
      iDestruct (method_at_ok stock_propagation_tu Hmodel stock_trail_allocator_max_ast
        (_global stock_trail_allocator_max_name) with "Hmethod") as "Hcall".
      iApply "Hcall". iApply wp_stock_trail_allocator_max; [exact Hsize|].
      iIntros (rp) "HR". iApply interp_intro_id. rewrite operand_receive.unlock.
      iExists (Vint stock_trail_max_size).
      iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "HR". iFrame "HR".
      iApply ("HK" with "[%] HA"). repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  (** allocator_traits dispatches to the native allocator method on this SDK. *)
  Theorem wp_stock_trail_allocator_traits_max (arg allocator : ptr) q (Q : ptr -> epred) :
    size_of σ Tint = Some 4%N ->
    let A := (arg |-> primR stock_trail_allocator_ref q$m (Vref allocator))%I in
    denoteModule stock_propagation_tu ** A **
    (Forall rp : ptr, A -* rp |-> primR Tulong 1$m (Vint stock_trail_max_size) -* Q rp)
    |-- wp_func stock_propagation_tu stock_trail_allocator_traits_max_ast [arg] Q.
  Proof.
    intros Hsize A. iIntros "(#Hmod & HA & HQ)".
    iApply wp_func_intro. unfold stock_trail_allocator_traits_max_ast. cbn.
    iNext. iApply wp_seq. rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_trail_allocator_traits_max_expr with "[$Hmod $HA HQ]"); [reflexivity|exact Hsize|].
    iIntros (ft Hft) "HA HR". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HR".
    iApply Hft. iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. simpl. iNext. iApply ("HQ" with "HA HR").
  Qed.
End AllocatorLimits.

Definition stock_trail_recommend_name : obj_name :=
  Nscoped stock_trail_vector_class (Nfunction function_qualifiers.Nc "__recommend" [Tulong]).
Definition stock_trail_max_size_name : obj_name :=
  Nscoped stock_trail_vector_class (Nfunction function_qualifiers.Nc "max_size" []).
Definition stock_trail_growth_const_call name :=
  Emember_call true (inl (name, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tulong [])))
    stock_trail_const_this [].
Definition stock_trail_growth_length_error :=
  Sexpr (Ecall (Ecast Cfun2ptr
    (Emember_ignore true stock_trail_const_this
      (Eglobal (Nscoped stock_trail_vector_class
        (Nfunction function_qualifiers.N "__throw_length_error" []))
        (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid []))))) []).
Definition stock_trail_recommend_ast :=
  Build_Method Tulong stock_trail_vector_class QC [("__new_size", Tulong)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow (Some (UserDefined (Sseq [
      Sdecl [Dvar "__ms" (Tconst Tulong) (Some (stock_trail_growth_const_call stock_trail_max_size_name))];
      Sif None None stock_growth_request_exceeds stock_trail_growth_length_error Sskip;
      Sdecl [Dvar "__cap" (Tconst Tulong) (Some (stock_trail_growth_const_call stock_trail_get_capacity_name))];
      Sif None None stock_growth_at_half stock_growth_return_limit Sskip;
      Sreturn (Some stock_growth_return_max_expr)]))).

Lemma stock_trail_recommend_in_tu :
  stock_propagation_tu.(symbols) !! stock_trail_recommend_name = Some (Omethod stock_trail_recommend_ast).
Proof. vm_compute. reflexivity. Qed.

Lemma stock_trail_ulong_less_in_tu :
  stock_propagation_tu.(symbols) !! stock_ulong_less_name = Some (Omethod stock_ulong_less_ast).
Proof. vm_compute. reflexivity. Qed.
Lemma stock_trail_ulong_less_struct_in_tu :
  stock_propagation_tu.(types) !! stock_ulong_less_class = Some (Gstruct stock_ulong_less_struct).
Proof. vm_compute. reflexivity. Qed.
Lemma stock_trail_ulong_less_ctor_in_tu :
  stock_propagation_tu.(symbols) !! stock_ulong_less_ctor_name = Some (Oconstructor stock_ulong_less_ctor_ast).
Proof. vm_compute. reflexivity. Qed.
Lemma stock_trail_ulong_less_dtor_in_tu :
  stock_propagation_tu.(symbols) !! stock_ulong_less_dtor_name = Some (Odestructor stock_ulong_less_dtor_ast).
Proof. vm_compute. reflexivity. Qed.
Lemma stock_trail_ulong_comp_in_tu maximum :
  stock_propagation_tu.(symbols) !! stock_ulong_comp_name maximum =
    Some (Ofunction (stock_ulong_comp_ast maximum)).
Proof. destruct maximum; vm_compute; reflexivity. Qed.
Lemma stock_trail_ulong_minmax_in_tu maximum :
  stock_propagation_tu.(symbols) !! stock_ulong_minmax_name maximum =
    Some (Ofunction (stock_ulong_minmax_ast maximum)).
Proof. destruct maximum; vm_compute; reflexivity. Qed.
Lemma stock_trail_long_limit_impl_in_tu :
  stock_propagation_tu.(symbols) !! stock_long_limit_impl_name =
    Some (Ofunction (stock_long_limit_ast stock_long_limit_read)).
Proof. vm_compute. reflexivity. Qed.
Lemma stock_trail_long_limit_in_tu :
  stock_propagation_tu.(symbols) !! stock_long_limit_name =
    Some (Ofunction (stock_long_limit_ast stock_long_limit_impl_call)).
Proof. vm_compute. reflexivity. Qed.

Definition stock_trail_allocator_traits_max_type :=
  Tfunction (@FunctionType type CC_C Ar_Definite Tulong [stock_trail_allocator_const_ref]).
Definition stock_trail_const_allocator :=
  Emember false
    (Emember true stock_trail_const_this (Nfirst_child "__cap_") false (Tnamed stock_trail_capacity_class))
    (field_name.Id "__alloc_") false (Tnamed stock_trail_allocator_class).
Definition stock_trail_allocator_max_call :=
  Ecall (Ecast Cfun2ptr (Eglobal stock_trail_allocator_traits_max_name stock_trail_allocator_traits_max_type))
    [stock_trail_const_allocator].
Definition stock_trail_long_max_call :=
  Ecall (Ecast Cfun2ptr (Eglobal stock_long_limit_name stock_long_limit_type)) [].
Definition stock_trail_allocation_limit := Ecast (Cnoop (Tconst Tulong)) stock_trail_allocator_max_call.
Definition stock_trail_difference_limit := Ecast (Cintegral (Tconst Tulong)) stock_trail_long_max_call.
Definition stock_trail_limit_temp e := Ematerialize_temp e Lvalue.
Definition stock_trail_vector_max_expr :=
  Eandclean (Ecast Cl2r (Ecall (Ecast Cfun2ptr (Eglobal stock_growth_min_name stock_growth_max_type))
    [stock_trail_limit_temp stock_trail_allocation_limit;
     stock_trail_limit_temp stock_trail_difference_limit])).
Definition stock_trail_vector_max_ast :=
  Build_Method Tulong stock_trail_vector_class QC [] CC_C Ar_Definite exception_spec.NoThrow
    (Some (UserDefined (Sseq [Sreturn (Some stock_trail_vector_max_expr)]))).

Lemma stock_trail_vector_max_in_tu :
  stock_propagation_tu.(symbols) !! stock_trail_max_size_name = Some (Omethod stock_trail_vector_max_ast).
Proof. vm_compute. reflexivity. Qed.

Section MaxSizeQueries.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_trail_const_allocator ρ (vec : ptr) qo qc K :
    _this ρ = vec ->
    stock_trail_allocatorR vec qo qc **
    (stock_trail_allocatorR vec qo qc -* K (stock_trail_allocator_ptr vec) FreeTemps.id)
    |-- wp_lval stock_propagation_tu ρ stock_trail_const_allocator K.
  Proof.
    intros Hthis. iIntros "((HV & HC & #Ha) & HK)".
    unfold stock_trail_const_allocator, stock_trail_const_this.
    iApply wp_lval_member; [reflexivity|].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_propagation_tu ρ stock_trail_vector_class vec qo true
      with "[$HV HC HK]"); [exact Hthis|].
    iIntros "HV". cbn [read_decl erase_qualifiers].
    iDestruct (structR_reference_to with "HC") as "#Href".
    iSplitR; [iExact "Href"|]. iSplitR; [iExact "Ha"|].
    iApply ("HK" with "[$HV $HC $Ha]").
  Qed.

  Local Lemma wp_stock_trail_allocator_max_call ρ (vec : ptr) qo qc K :
    _this ρ = vec -> size_of σ Tint = Some 4%N ->
    let A := stock_trail_allocatorR vec qo qc in
    denoteModule stock_propagation_tu **
    reference_to stock_trail_allocator_traits_max_type (_global stock_trail_allocator_traits_max_name) ** A **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* A -* K (Vint stock_trail_max_size) ft)
    |-- wp_operand stock_propagation_tu ρ stock_trail_allocator_max_call K.
  Proof.
    intros Hthis Hsize A. iIntros "(#Hmod & #Hfn & HA & HK)".
    unfold stock_trail_allocator_max_call. iApply wp_operand_call. unfold wp_call.
    iIntros "%Hmodel". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_fun2ptr_cpp. iApply wp_lval_global.
    cbn [read_decl]. iSplitR.
    { rewrite -(reference_to_erase stock_trail_allocator_traits_max_type). iExact "Hfn". }
    iExists (_global stock_trail_allocator_traits_max_name). iSplitR; [done|].
    iIntros (pre post arg Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post arg; simpl.
    iIntros (pa). iApply wp_initialize_intro. cbn [qual_norm]. iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_trail_const_allocator with "[$HA HK]"); [exact Hthis|].
    iIntros "HA Harg". iNext.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_trail_allocator_traits_max_in_tu with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_trail_allocator_traits_max_ast f_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok stock_propagation_tu Hmodel stock_trail_allocator_traits_max_ast
      (_global stock_trail_allocator_traits_max_name) with "Hcode") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_trail_allocator_traits_max pa (stock_trail_allocator_ptr vec) 1 with "[$Hmod $Harg HA HK]");
      [exact Hsize|].
    iIntros (rp) "Harg Hret". rewrite -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (rewrite primR_anyR) in "Harg". iFrame "Harg".
    iApply interp_intro_id. rewrite operand_receive.unlock. iExists (Vint stock_trail_max_size).
    iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hret". iFrame "Hret".
    iApply ("HK" with "[%] HA"). repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Local Lemma wp_stock_trail_long_max_call ρ q K :
    denoteModule stock_propagation_tu **
    reference_to stock_long_limit_type (_global stock_long_limit_name) **
    reference_to stock_long_limit_type (_global stock_long_limit_impl_name) ** stock_long_limitR q **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* stock_long_limitR q -* K (Vint 9223372036854775807) ft)
    |-- wp_operand stock_propagation_tu ρ stock_trail_long_max_call K.
  Proof.
    iIntros "(#Hmod & #Hfn & #Himpl & HL & HK)".
    unfold stock_trail_long_max_call. iApply wp_operand_call. unfold wp_call.
    iIntros "%Hmodel". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_fun2ptr_cpp. iApply wp_lval_global.
    cbn [read_decl erase_qualifiers]. iSplitR; [iExact "Hfn"|].
    iExists (_global stock_long_limit_name). iSplitR; [done|]. iNext.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_trail_long_limit_in_tu with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_long_limit_ast f_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok stock_propagation_tu Hmodel (stock_long_limit_ast stock_long_limit_impl_call)
      (_global stock_long_limit_name) with "Hcode") as "Hcall".
    iApply "Hcall". iApply (wp_stock_long_limit_in stock_propagation_tu with "[$Hmod $Himpl $HL HK]");
      [reflexivity|exact stock_trail_long_limit_impl_in_tu|].
    iIntros (rp) "HL Hret". iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists (Vint 9223372036854775807).
    iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hret". iFrame "Hret".
    iApply ("HK" with "[%] HL"). repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.
End MaxSizeQueries.

Section VectorMaximumSize.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_trail_limit_symbols : mpred :=
    (reference_to stock_trail_allocator_traits_max_type (_global stock_trail_allocator_traits_max_name) **
     reference_to stock_long_limit_type (_global stock_long_limit_name) **
     reference_to stock_long_limit_type (_global stock_long_limit_impl_name) **
     reference_to stock_growth_max_type (_global stock_growth_min_name) **
     reference_to stock_ulong_comp_type (_global (stock_ulong_comp_name false)))%I.

  Local Lemma wp_stock_trail_limit_arg ρ expr value (P : mpred) K :
    valcat_of (stock_trail_limit_temp expr) = Lvalue ->
    type_of expr = Tconst Tulong ->
    (forall Ke, P **
      (Forall ft, [| ft_nop stock_propagation_tu ft |] -* P -* Ke (Vint value) ft)
      |-- wp_operand stock_propagation_tu ρ expr Ke) ->
    P ** (Forall (arg temp : ptr) ft, [| growth_temp_cleanup_in stock_propagation_tu temp value ft |] -*
      P -* growth_tempR temp value -* stock_ulong_refR arg temp 1 -* K arg ft)
    |-- call.wp_arg stock_propagation_tu ρ stock_growth_max_ref (stock_trail_limit_temp expr) K.
  Proof.
    intros Hcat Htype Hexpr. iIntros "[HP HK]". iIntros (arg).
    iApply wp_initialize_intro. cbn [qual_norm]. iApply wp_glval_lval; [exact Hcat|].
    unfold stock_trail_limit_temp. iApply wp_lval_temp. iIntros (temp).
    rewrite Htype.
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (Hexpr with "[$HP HK]"). iIntros (ft Hft) "HP HT".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HT". iIntros "HA".
    change (is_trivially_destructible stock_propagation_tu stock_growth_max_ref) with true.
    iApply ("HK" with "[%] HP HT HA"). apply growth_temp_cleanup_delete_in, Hft.
  Qed.

  Local Definition allocation_limit := stock_trail_max_size.
  Local Definition difference_limit : Z := 9223372036854775807.

  Local Definition growth_limit_cleanup a b ft :=
    forall Q : epred, growth_tempR a allocation_limit ** growth_tempR b difference_limit ** Q
      |-- interp stock_propagation_tu ft Q.

  Local Lemma wp_stock_trail_limit_args ρ (vec : ptr) qo qc q K :
    _this ρ = vec -> size_of σ Tint = Some 4%N ->
    let A := stock_trail_allocatorR vec qo qc in
    let L := stock_long_limitR q in
    denoteModule stock_propagation_tu ** stock_trail_limit_symbols ** A ** L **
    (Forall (pa pb a b : ptr) ft, [| growth_limit_cleanup a b ft |] -*
      A -* L -* growth_tempR a allocation_limit -* growth_tempR b difference_limit -*
      stock_ulong_refR pa a 1 -* stock_ulong_refR pb b 1 -* K [pa; pb] ft)
    |-- WPE.nd_seqs' 2 [
      call.wp_arg stock_propagation_tu ρ stock_growth_max_ref (stock_trail_limit_temp stock_trail_allocation_limit);
      call.wp_arg stock_propagation_tu ρ stock_growth_max_ref (stock_trail_limit_temp stock_trail_difference_limit)] K.
  Proof.
    intros Hthis Hsize A L. iIntros "(#Hmod & (#Halloc & #Hlimit & #Himpl & _ & _) & HA & HL & HK)".
    assert (Ha : forall Ke,
      (denoteModule stock_propagation_tu ** reference_to stock_trail_allocator_traits_max_type
        (_global stock_trail_allocator_traits_max_name) ** A)%I **
      (Forall ft, [| ft_nop stock_propagation_tu ft |] -*
        (denoteModule stock_propagation_tu ** reference_to stock_trail_allocator_traits_max_type
          (_global stock_trail_allocator_traits_max_name) ** A)%I -* Ke (Vint allocation_limit) ft)
      |-- wp_operand stock_propagation_tu ρ stock_trail_allocation_limit Ke).
    { intros Ke. iIntros "((#Hmod & #Halloc & HA) & HK)". unfold stock_trail_allocation_limit.
      iApply wp_operand_cast_noop.
      iApply (wp_stock_trail_allocator_max_call with "[$Hmod $Halloc $HA HK]");
        [exact Hthis|exact Hsize|].
      iIntros (ft Hft) "HA". iSplitR.
      { rewrite has_type_nonptr //. iPureIntro. rewrite has_type_prop_drop_qualifiers.
        apply stock_limit_ulong. unfold stock_trail_max_size. lia. }
      iApply ("HK" with "[%] [$Hmod $Halloc $HA]"). exact Hft. }
    assert (Hb : forall Ke,
      (denoteModule stock_propagation_tu **
       reference_to stock_long_limit_type (_global stock_long_limit_name) **
       reference_to stock_long_limit_type (_global stock_long_limit_impl_name) ** L)%I **
      (Forall ft, [| ft_nop stock_propagation_tu ft |] -*
        (denoteModule stock_propagation_tu **
         reference_to stock_long_limit_type (_global stock_long_limit_name) **
         reference_to stock_long_limit_type (_global stock_long_limit_impl_name) ** L)%I -*
         Ke (Vint difference_limit) ft)
      |-- wp_operand stock_propagation_tu ρ stock_trail_difference_limit Ke).
    { intros Ke. iIntros "((#Hmod & #Hlimit & #Himpl & HL) & HK)".
      unfold stock_trail_difference_limit. iApply wp_operand_cast_integral.
      iApply (wp_stock_trail_long_max_call with "[$Hmod $Hlimit $Himpl $HL HK]").
      iIntros (ft Hft) "HL". iExists (Vint difference_limit). iSplitR.
      { iPureIntro. unfold conv_int. split.
        - rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia.
        - reflexivity. }
      iApply ("HK" with "[%] [$Hmod $Hlimit $Himpl $HL]"). exact Hft. }
    simpl. iIntros (pre post arg Hargs).
    destruct pre as [|unused [|extra [|more ?]]]; inversion Hargs; subst post arg; simpl.
    - iApply (wp_stock_trail_limit_arg _ _ allocation_limit
        (denoteModule stock_propagation_tu ** reference_to stock_trail_allocator_traits_max_type
          (_global stock_trail_allocator_traits_max_name) ** A)%I with "[$Hmod $Halloc $HA HL HK]");
        [reflexivity|reflexivity|exact Ha|].
      iIntros (pa a fa Hfa) "(_ & _ & HA) HTa Hpa".
      iIntros (pre post arg Harg2).
      destruct pre as [|unused2 [|extra2 ?]]; inversion Harg2; subst post arg; simpl.
      iApply (wp_stock_trail_limit_arg _ _ difference_limit
        (denoteModule stock_propagation_tu **
         reference_to stock_long_limit_type (_global stock_long_limit_name) **
         reference_to stock_long_limit_type (_global stock_long_limit_impl_name) ** L)%I
        with "[$Hmod $Hlimit $Himpl $HL HA HTa Hpa HK]"); [reflexivity|reflexivity|exact Hb|].
      iIntros (pb b fb Hfb) "(_ & _ & _ & HL) HTb Hpb".
      iApply ("HK" with "[%] HA HL HTa HTb Hpa Hpb").
      intros Q. iIntros "(HTa & HTb & HQ)". rewrite -interp_intro_seq.
      iApply (growth_temp_cleanup_after_in stock_propagation_tu _ _ _ _ (ft_nop_id stock_propagation_tu) Hfb with "[$HTb HTa HQ]").
      iSplitR; [done|]. iApply (Hfa Q with "[$HTa $HQ]").
    - iApply (wp_stock_trail_limit_arg _ _ difference_limit
        (denoteModule stock_propagation_tu **
         reference_to stock_long_limit_type (_global stock_long_limit_name) **
         reference_to stock_long_limit_type (_global stock_long_limit_impl_name) ** L)%I
        with "[$Hmod $Hlimit $Himpl $HL HA HK]"); [reflexivity|reflexivity|exact Hb|].
      iIntros (pb b fb Hfb) "(_ & _ & _ & HL) HTb Hpb".
      iIntros (pre post arg Harg2).
      destruct pre as [|unused2 [|extra2 ?]]; inversion Harg2; subst post arg; simpl.
      iApply (wp_stock_trail_limit_arg _ _ allocation_limit
        (denoteModule stock_propagation_tu ** reference_to stock_trail_allocator_traits_max_type
          (_global stock_trail_allocator_traits_max_name) ** A)%I with "[$Hmod $Halloc $HA HL HTb Hpb HK]");
        [reflexivity|reflexivity|exact Ha|].
      iIntros (pa a fa Hfa) "(_ & _ & HA) HTa Hpa".
      iApply ("HK" with "[%] HA HL HTa HTb Hpa Hpb").
      intros Q. iIntros "(HTa & HTb & HQ)". rewrite -interp_intro_seq.
      iApply (growth_temp_cleanup_after_in stock_propagation_tu _ _ _ _ (ft_nop_id stock_propagation_tu) Hfa with "[$HTa HTb HQ]").
      iSplitR; [done|]. iApply (Hfb Q with "[$HTb $HQ]").
  Qed.

  Local Lemma stock_limit_chooses_allocation :
    stock_ulong_choose_b false allocation_limit difference_limit = false.
  Proof. apply bool_decide_false. unfold allocation_limit, difference_limit, stock_trail_max_size. lia. Qed.

  Local Lemma wp_stock_trail_vector_max_expr ρ (vec : ptr) qo qc q K :
    _this ρ = vec -> size_of σ Tint = Some 4%N ->
    let A := stock_trail_allocatorR vec qo qc in let L := stock_long_limitR q in
    denoteModule stock_propagation_tu ** stock_trail_limit_symbols ** A ** L **
    (A -* L -* K (Vint stock_trail_max_size) FreeTemps.id)
    |-- wp_operand stock_propagation_tu ρ stock_trail_vector_max_expr K.
  Proof.
    intros Hthis Hsize A L. iIntros "(#Hmod & #Hsym & HA & HL & HK)".
    iDestruct "Hsym" as "(#Halloc & #Hlimit & #Himpl & #Hmin & #Hcomp)".
    iAssert stock_trail_limit_symbols with "[$Halloc $Hlimit $Himpl $Hmin $Hcomp]" as "#Hsym".
    unfold stock_trail_vector_max_expr.
    iApply wp_operand_clean. iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_call. unfold wp_call. iIntros "%Hmodel". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_fun2ptr_cpp. iApply wp_lval_global.
    cbn [read_decl]. iSplitR.
    { rewrite -(reference_to_erase stock_growth_max_type). iExact "Hmin". }
    iExists (_global stock_growth_min_name). iSplitR; [done|].
    iApply (wp_stock_trail_limit_args with "[$Hmod $Hsym $HA $HL HK]"); [exact Hthis|exact Hsize|].
    iIntros (pa pb a b ft Hft) "HA HL HTa HTb Hpa Hpb". iNext.
    iDestruct (denoteModule_denoteSymbol _ _ _ (stock_trail_ulong_minmax_in_tu false) with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_ulong_minmax_ast f_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok stock_propagation_tu Hmodel (stock_ulong_minmax_ast false)
      (_global stock_growth_min_name) with "Hcode") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_ulong_minmax_in stock_propagation_tu eq_refl
      stock_trail_ulong_less_in_tu stock_trail_ulong_less_struct_in_tu
      stock_trail_ulong_less_ctor_in_tu stock_trail_ulong_less_dtor_in_tu stock_trail_ulong_comp_in_tu false pa pb a b (cQp.mk true 1) (cQp.mk true 1) 1 1
      allocation_limit difference_limit with "[$Hmod $Hcomp $Hpa $Hpb $HTa $HTb HA HL HK]").
    iIntros (rp) "Hpa Hpb HTa HTb Hret".
    assert (Hdestroy : FreeTemps.seqs_rev (early_destroy stock_propagation_tu
      (zip_with (fun '(ty, _) p => (ty, p))
        [(stock_growth_max_ref, stock_trail_limit_temp stock_trail_allocation_limit);
         (stock_growth_max_ref, stock_trail_limit_temp stock_trail_difference_limit)] [pa; pb])) =
      (FreeTemps.delete None stock_growth_max_ref pb >*>
        (FreeTemps.delete None stock_growth_max_ref pa >*> FreeTemps.id))%free) by reflexivity.
    rewrite Hdestroy -!interp_intro_seq -!interp_intro_delete.
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (unfold stock_ulong_refR; rewrite primR_anyR) in "Hpb". iFrame "Hpb".
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (unfold stock_ulong_refR; rewrite primR_anyR) in "Hpa". iFrame "Hpa".
    iApply interp_intro_id. iExists a. rewrite stock_limit_chooses_allocation. iFrame "Hret".
    iExists (Vint stock_trail_max_size). iSplit.
    - iExists (cQp.mk true 1). iFrame "HTa".
    - rewrite -interp_intro_seq. iApply (Hft with "[$HTa $HTb HA HL HK]").
      iSplitR; [done|]. iApply interp_intro_id. iApply ("HK" with "HA HL").
  Qed.
End VectorMaximumSize.

Section ControlMaxSizeMethod.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_trail_vector_max (vec : ptr) qo qc q (Q : ptr -> epred) :
    size_of σ Tint = Some 4%N ->
    let A := stock_trail_allocatorR vec qo qc in let L := stock_long_limitR q in
    denoteModule stock_propagation_tu ** stock_trail_limit_symbols ** A ** L **
    (Forall rp : ptr, A -* L -* rp |-> primR Tulong 1$m (Vint stock_trail_max_size) -* Q rp)
    |-- wp_method stock_propagation_tu stock_trail_vector_max_ast [vec] Q.
  Proof.
    intros Hsize A L. iIntros "(#Hmod & #Hsym & HA & HL & HQ)".
    iApply wp_method_intro. unfold stock_trail_vector_max_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_trail_vector_max_expr with "[$Hmod $Hsym $HA $HL HQ]");
      [reflexivity|exact Hsize|].
    iIntros "HA HL HR". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HR".
    iApply (ft_nop_id stock_propagation_tu). iNext.
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. simpl. iNext. iApply ("HQ" with "HA HL HR").
  Qed.

  Lemma wp_stock_trail_vector_max_call ρ (vec : ptr) qo qc q K :
    _this ρ = vec -> size_of σ Tint = Some 4%N ->
    let A := stock_trail_allocatorR vec qo qc in let L := stock_long_limitR q in
    denoteModule stock_propagation_tu ** stock_trail_limit_symbols ** A ** L **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* A -* L -* K (Vint stock_trail_max_size) ft)
    |-- wp_operand stock_propagation_tu ρ (stock_trail_growth_const_call stock_trail_max_size_name) K.
  Proof.
    intros Hthis Hsize A L. iIntros "(#Hmod & #Hsym & HA & HL & HK)".
    iDestruct "HA" as "(HV & HC & #Ha)".
    iDestruct (structR_reference_to with "HV") as "#Href".
    iAssert A with "[$HV $HC $Ha]" as "HA".
    unfold stock_trail_growth_const_call.
    iApply (wp_stock_vector_const_member_noargs_in stock_propagation_tu stock_trail_vector_class _ vec _ _
      stock_trail_vector_max_ast Tulong (Vint stock_trail_max_size)
      (denoteModule stock_propagation_tu ** stock_trail_limit_symbols ** A ** L)%I
      with "[$Hmod $Href $Hsym $HA $HL HK]").
    - reflexivity.
    - reflexivity.
    - exact stock_trail_vector_max_in_tu.
    - reflexivity.
    - eexists; reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - intros. apply wp_stock_trail_const_receiver, Hthis.
    - intros Q. iIntros "((#Hmod & #Hsym & HA & HL) & HQ)".
      iApply (wp_stock_trail_vector_max with "[$Hmod $Hsym $HA $HL HQ]"); [exact Hsize|].
      iIntros (rp) "HA HL Hret". iApply ("HQ" with "[$Hmod $Hsym $HA $HL] Hret").
    - iIntros (ft Hft) "(_ & _ & HA & HL)". iApply ("HK" with "[%] HA HL"). exact Hft.
  Qed.
End ControlMaxSizeMethod.

Section RecommendCapacity.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_trail_recommend_from_queries (vec arg buffer : ptr) qo qb qc qe cap requested
      (Extra : mpred) (Q : ptr -> epred) :
    is_Some (size_of σ Tint) -> 0 <= cap < requested -> requested <= stock_trail_max_size ->
    let limit := stock_trail_max_size in
    let V := (vec |-> structR stock_trail_vector_class qo$m)%I in
    let B := stock_trail_beginR vec buffer qb in
    let C := stock_trail_capacityR vec (buffer .[ Tint ! cap ]) qc qe in
    let N := (arg |-> primR Tulong 1$m (Vint requested))%I in
    let Frame := (denoteModule stock_propagation_tu ** V ** B ** C ** N ** Extra)%I in
    (forall ρ K, _this ρ = vec ->
      Frame ** (Forall ft, [| ft_nop stock_propagation_tu ft |] -* Frame -* K (Vint limit) ft)
      |-- wp_operand stock_propagation_tu ρ (stock_trail_growth_const_call stock_trail_max_size_name) K) ->
    (forall ρ (pc pl : ptr) K, _local ρ "__cap" = pc -> _local ρ "__ms" = pl ->
      _local ρ "__new_size" = arg -> cap < limit / 2 ->
      let A := (pc |-> primR Tulong (cQp.mk true 1) (Vint cap) **
        pl |-> primR Tulong (cQp.mk true 1) (Vint limit) ** Frame)%I in
      A ** (Forall ft, [| ft_nop stock_propagation_tu ft |] -* A -* K (Vint (Z.max (2 * cap) requested)) ft)
      |-- wp_operand stock_propagation_tu ρ stock_growth_return_max_expr K) ->
    Frame ** (Forall rp : ptr, Frame -*
      rp |-> primR Tulong 1$m (Vint (stock_growth_capacity cap limit requested)) -* Q rp)
    |-- wp_method stock_propagation_tu stock_trail_recommend_ast [vec; arg] Q.
  Proof.
    intros Hsize Hgrow Hreq limit V B C N Frame Hlimit_query Hmax_query.
    assert (Hlimit : requested <= limit <= 18446744073709551615) by (unfold limit, stock_trail_max_size in *; lia).
    assert (Hcap : 0 <= cap <= 9223372036854775807) by (unfold stock_trail_max_size in Hreq; lia).
    set (Done := (Forall rp : ptr, Frame -*
      rp |-> primR Tulong 1$m (Vint (stock_growth_capacity cap limit requested)) -* Q rp)%I).
    iIntros "[HF HD]".
    iApply wp_method_intro. unfold stock_trail_recommend_ast. cbn. iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [HF HD]"); [iIntros (rt); iApply Kmeth_to_Kcleanup|].
    iApply (wp_stock_growth_bind_in stock_propagation_tu _ "__ms" _ limit _ (Frame ** Done)%I with "[$HF $HD]");
      [reflexivity| |].
    { intros addr Ke. iIntros "((HF & HD) & HK)".
      iApply (Hlimit_query with "[$HF HD HK]"); [reflexivity|].
      iIntros (ft Hft) "HF". iApply ("HK" with "[%] [$HF $HD]"); exact Hft. }
    iIntros (limit_ptr) "[HF HD] HL".
    set (L := (limit_ptr |-> primR Tulong (cQp.mk true 1) (Vint limit))%I).
    iDestruct "HF" as "(#Hmod & HV & HB & HC & HN & HX)".
    iApply (wp_stock_growth_length_guard_in stock_propagation_tu stock_trail_growth_length_error
      _ arg limit_ptr requested limit (denoteModule stock_propagation_tu ** V ** B ** C ** Extra ** Done)%I
      with "[$HN $HL $Hmod $HV $HB $HC $HX $HD]");
      [reflexivity|reflexivity|lia|lia|].
    iIntros "(HN & HL & #Hmod & HV & HB & HC & HX & HD)".
    change (stock_trail_growth_const_call stock_trail_get_capacity_name) with stock_trail_capacity_call.
    iApply (wp_stock_growth_bind_in stock_propagation_tu _ "__cap" _ cap _
      (Frame ** L ** Done)%I with "[$Hmod $HV $HB $HC $HN $HX $HL $HD]"); [reflexivity| |].
    { intros addr Ke. iIntros "(((#Hmod & HV & HB & HC & HN & HX) & HL & HD) & HK)".
      iApply (wp_stock_trail_capacity_call with "[$Hmod $HV $HB $HC HN HX HL HD HK]");
        [reflexivity|exact Hsize|exact Hcap|].
      iIntros (ft Hft) "HV HB HC".
      iApply ("HK" with "[%] [HV HB HC HN HX HL HD]"); [exact Hft|].
      unfold Frame. iFrame "#∗". }
    iIntros (cap_ptr) "(HF & HL & HD) HC".
    iApply (wp_stock_growth_return_capacity_in stock_propagation_tu _ cap_ptr limit_ptr cap limit requested Frame
      with "[$HC $HL $HF HD]"); [reflexivity|reflexivity|reflexivity|exact Hgrow|exact Hlimit| |].
    { intros Hbelow Ke. apply Hmax_query; [reflexivity|reflexivity|reflexivity|exact Hbelow]. }
    iIntros (rp) "(HC & HL & HF) HR".
    iApply (stock_growth_cleanup_in stock_propagation_tu "__cap" cap_ptr rp cap with "[$HC HL HF HR HD]").
    iApply (stock_growth_cleanup_in stock_propagation_tu "__ms" limit_ptr rp limit with "[$HL HF HR HD]").
    iApply Kmeth_val_ret. iApply ("HD" with "HF HR").
  Qed.

  Definition stock_trail_recommend_symbols (vec : ptr) : mpred :=
    (reference_to stock_growth_max_type (_global stock_growth_max_name) **
     reference_to stock_ulong_comp_type (_global (stock_ulong_comp_name true)) **
     stock_trail_limit_symbols **
     reference_to (Tnamed stock_trail_allocator_class) (stock_trail_allocator_ptr vec))%I.

  Theorem wp_stock_trail_recommend (vec arg buffer : ptr) qo qb qc qe q cap requested
      (Extra : mpred) (Q : ptr -> epred) :
    size_of σ Tint = Some 4%N -> 0 <= cap < requested -> requested <= stock_trail_max_size ->
    let V := (vec |-> structR stock_trail_vector_class qo$m)%I in
    let B := stock_trail_beginR vec buffer qb in
    let C := stock_trail_capacityR vec (buffer .[ Tint ! cap ]) qc qe in
    let N := (arg |-> primR Tulong 1$m (Vint requested))%I in
    let State := (stock_trail_recommend_symbols vec ** stock_long_limitR q ** Extra)%I in
    let Frame := (denoteModule stock_propagation_tu ** V ** B ** C ** N ** State)%I in
    Frame ** (Forall rp : ptr, Frame -*
      rp |-> primR Tulong 1$m (Vint (stock_growth_capacity cap stock_trail_max_size requested)) -* Q rp)
    |-- wp_method stock_propagation_tu stock_trail_recommend_ast [vec; arg] Q.
  Proof.
    intros Hsize Hgrow Hreq V B C N State Frame.
    apply (wp_stock_trail_recommend_from_queries vec arg buffer qo qb qc qe cap requested State Q);
      [rewrite Hsize; eexists; reflexivity|exact Hgrow|exact Hreq| |].
    - intros ρ K Hrecv.
      iIntros "((#Hmod & HV & HB & (HC & Hend) & HN & ((#Hmax & #Hcomp & #Hlimits & #Halloc) & HG & HX)) & HK)".
      iApply (wp_stock_trail_vector_max_call ρ vec qo qc q
        with "[$Hmod $Hlimits $HG HV HC HB Hend HN HX HK]"); [exact Hrecv|exact Hsize|].
      iSplitL "HV HC"; [unfold stock_trail_allocatorR; iFrame "#∗"|].
      iIntros (ft Hft) "(HV & HC & _) HG".
      iApply ("HK" with "[%] [HV HC HB Hend HN HG HX]"); [exact Hft|].
      unfold Frame, C, State, stock_trail_recommend_symbols, stock_trail_capacityR. iFrame "#∗".
    - intros ρ pc pl K Hlocal Hlimit Harg Hbelow. cbn zeta.
      iIntros "((HC & HL & #Hmod & HV & HB & Hcap & HN & ((#Hmax & #Hcomp & #Hlimits & #Halloc) & HG & HX)) & HK)".
      iApply (wp_stock_growth_return_max_expr_in stock_propagation_tu eq_refl
        stock_trail_ulong_less_in_tu stock_trail_ulong_less_struct_in_tu stock_trail_ulong_less_ctor_in_tu
        stock_trail_ulong_less_dtor_in_tu stock_trail_ulong_comp_in_tu (stock_trail_ulong_minmax_in_tu true)
        ρ pc arg cap stock_trail_max_size requested
        (pl |-> primR Tulong (cQp.mk true 1) (Vint stock_trail_max_size) ** V ** B ** C ** stock_long_limitR q ** Extra)%I
        with "[$Hmod $Hmax $Hcomp $HC $HN $HL $HV $HB $Hcap $HG $HX HK]");
        [exact Hlocal|exact Harg|lia|unfold stock_trail_max_size; lia|].
      iIntros "HC HN (HL & HV & HB & Hcap & HG & HX)".
      iApply ("HK" with "[%] [HC HL HV HB Hcap HN HG HX]"); [apply ft_nop_id|].
      unfold State, stock_trail_recommend_symbols. iFrame "#∗".
  Qed.
End RecommendCapacity.

Definition stock_trail_split_buffer_class : globname :=
  Ninst "std::__1::__split_buffer"%cpp_name [Atype Tint; Atype stock_trail_allocator_ref].
Definition stock_trail_split_buffer_type := Tnamed stock_trail_split_buffer_class.
Definition stock_trail_split_buffer_ctor_name :=
  Nscoped stock_trail_split_buffer_class (Nctor [Tulong; Tulong; stock_trail_allocator_ref]).
Definition stock_trail_slow_name := Ninst (Nscoped stock_trail_vector_class
    (Nfunction function_qualifiers.N "__emplace_back_slow_path" [stock_trail_const_int_ref]))
    [Apack [Atype stock_trail_const_int_ref]].
Definition stock_trail_slow_receiver :=
  Ecast (Cnoop (Tptr (Tconst (Tnamed stock_trail_vector_class)))) stock_trail_vector_this.
Definition stock_trail_slow_size :=
  stock_vector_member_call stock_trail_slow_receiver
    (stock_libcpp_vector_size_name stock_trail_vector_class) Tulong [] [].
Definition stock_trail_slow_one := Ecast (Cintegral Tulong) (Eint 1 Tint).
Definition stock_trail_slow_request :=
  Ebinop Badd stock_trail_slow_size stock_trail_slow_one Tulong.
Definition stock_trail_slow_recommend :=
  stock_vector_member_call stock_trail_slow_receiver stock_trail_recommend_name Tulong
    [Tulong] [stock_trail_slow_request].
Definition stock_trail_split_init :=
  Econstructor stock_trail_split_buffer_ctor_name
    [stock_trail_slow_recommend; stock_trail_slow_size; stock_trail_allocator] stock_trail_split_buffer_type.
Definition stock_trail_split_decl :=
  Sdecl [Dvar "__v" stock_trail_split_buffer_type (Some stock_trail_split_init)].

Lemma stock_trail_slow_split_decl_in_tu :
  (match stock_propagation_tu.(symbols) !! stock_trail_slow_name with
   | Some (Omethod m) =>
      match m.(m_body) with Some (UserDefined (Sseq ss)) => hd_error ss | _ => None end
   | _ => None
   end) = Some stock_trail_split_decl.
Proof. vm_compute. reflexivity. Qed.

Section SlowRecommendation.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_trail_slow_stateR (vec buffer : ptr) qo qb qe qc qcap count Extra :=
    (denoteModule stock_propagation_tu **
     vec |-> structR stock_trail_vector_class qo$m **
     stock_trail_beginR vec buffer qb **
     stock_trail_endR vec (buffer .[ Tint ! count ]) qe **
     stock_trail_capacityR vec (buffer .[ Tint ! count ]) qc qcap **
     Extra)%I.

  Lemma wp_stock_trail_slow_receiver ρ (vec : ptr) K :
    _this ρ = vec ->
    reference_to (Tnamed stock_trail_vector_class) vec ** K vec FreeTemps.id
    |-- read_arrow stock_propagation_tu ρ true stock_trail_slow_receiver K.
  Proof.
    intros Hthis. iIntros "[#Href HK]". cbn [read_arrow].
    unfold stock_trail_slow_receiver, stock_trail_vector_this. iApply wp_operand_cast_noop.
    iApply wp_operand_this. rewrite Hthis.
    iDestruct (observe (valid_ptr vec) with "Href") as "#Hv".
    iDestruct (observe [| aligned_ptr_ty (Tnamed stock_trail_vector_class) vec |]
      with "Href") as %Ha.
    iSplitR; [iExact "Hv"|]. iSplitR.
    { rewrite has_type_ptr'. iFrame "Hv". iPureIntro.
      apply (proj2 (aligned_ptr_ty_erase_qualifiers _ _)). exact Ha. }
    iSplitR; [rewrite reference_to_erase; iExact "Href"|iExact "HK"].
  Qed.

  Local Lemma wp_stock_trail_slow_size ρ (vec buffer : ptr) qo qb qe qc qcap count Extra K :
    _this ρ = vec -> size_of σ Tint = Some 4%N ->
    0 <= count < stock_trail_max_size ->
    let P := stock_trail_slow_stateR vec buffer qo qb qe qc qcap count Extra in
    P ** (Forall ft, [| ft_nop stock_propagation_tu ft |] -* P -* K (Vint count) ft)
    |-- wp_operand stock_propagation_tu ρ stock_trail_slow_size K.
  Proof.
    intros Hthis Hsize Hcount P.
    assert (Hsigned : 0 <= count <= 9223372036854775807) by (unfold stock_trail_max_size in Hcount; lia).
    set (Extent := stock_trail_annotation_extentR vec buffer qo qb qe count).
    iIntros "((#Hmod & HV & HB & HE & HC & HX) & HK)".
    iDestruct (structR_reference_to with "HV") as "#Href".
    iAssert Extent with "[HV HB HE]" as "HV".
    { unfold Extent, stock_trail_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR.
      rewrite _at_sep _at_offsetR. iFrame. }
    unfold stock_trail_slow_size.
    iApply (wp_stock_vector_const_member_noargs_in stock_propagation_tu stock_trail_vector_class _ vec _ _
      (stock_libcpp_vector_size_ast stock_trail_vector_class Tint)
      Tulong (Vint count) Extent with "[$Hmod $Href $HV HC HX HK]").
    - reflexivity.
    - reflexivity.
    - exact stock_trail_size_in_tu.
    - reflexivity.
    - eexists; reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - intros. apply wp_stock_trail_slow_receiver, Hthis.
    - intros Q. apply (wp_stock_libcpp_vector_size_in stock_propagation_tu); [reflexivity|rewrite Hsize; eexists; reflexivity|exact Hsigned].
    - iIntros (ft Hft) "HV".
      iEval (unfold Extent, stock_trail_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR;
        rewrite _at_sep _at_offsetR) in "HV".
      iDestruct "HV" as "([HV HB] & HE)".
      iApply ("HK" with "[%] [$Hmod $HV $HB $HE $HC $HX]"). exact Hft.
  Qed.

  Local Lemma wp_stock_trail_slow_one ρ (P : mpred) K :
    P ** (Forall ft, [| ft_nop stock_propagation_tu ft |] -* P -* K (Vint 1) ft)
    |-- wp_operand stock_propagation_tu ρ stock_trail_slow_one K.
  Proof.
    iIntros "[HP HK]". unfold stock_trail_slow_one. iApply wp_operand_cast_integral.
    iApply (wp_op_int _ _ 1); [exact int_bound_1|].
    iExists (Vint 1). iSplitR.
    - iPureIntro. unfold conv_int. split; [apply int_bound_has_type, int_bound_1|reflexivity].
    - iApply ("HK" with "[%] HP"). apply ft_nop_id.
  Qed.

  Theorem wp_stock_trail_slow_request ρ (vec buffer : ptr) qo qb qe qc qcap count Extra K :
    _this ρ = vec -> size_of σ Tint = Some 4%N ->
    0 <= count < stock_trail_max_size ->
    let P := stock_trail_slow_stateR vec buffer qo qb qe qc qcap count Extra in
    P ** (Forall ft, [| ft_nop stock_propagation_tu ft |] -* P -* K (Vint (count + 1)) ft)
    |-- wp_operand stock_propagation_tu ρ stock_trail_slow_request K.
  Proof.
    intros Hthis Hsize Hcount P. unfold stock_trail_slow_request.
    iApply (wp_stock_heap_unsigned_binop_in stock_propagation_tu _ Badd _ _ count 1 Tulong Tulong _ P);
      [reflexivity|reflexivity|eexists; split; reflexivity| | |apply wp_stock_trail_slow_one].
    - unfold stock_trail_max_size in Hcount. eapply eval_add.
      + apply stock_limit_ulong; lia.
      + apply stock_limit_ulong; lia.
      + cbn [arith_as]. symmetry. apply to_unsigned_bits_id. cbn. lia.
      + change (has_type_prop (Vint (count + 1)) Tulong). apply stock_limit_ulong; lia.
    - intros Ke. apply wp_stock_trail_slow_size; assumption.
  Qed.

  Definition stock_trail_recommended_capacity count :=
    stock_growth_capacity count stock_trail_max_size (count + 1).

  Lemma stock_trail_recommended_capacity_bounds count :
    0 <= count < stock_trail_max_size ->
    count + 1 <= stock_trail_recommended_capacity count <= stock_trail_max_size.
  Proof. intros; apply stock_growth_capacity_bounds; lia. Qed.

  Theorem wp_stock_trail_slow_recommend_from_method ρ (vec buffer : ptr) qo qb qe qc qcap count
      (Extra : mpred) K :
    _this ρ = vec -> size_of σ Tint = Some 4%N ->
    0 <= count < stock_trail_max_size ->
    let P := stock_trail_slow_stateR vec buffer qo qb qe qc qcap count Extra in
    let Capacity := stock_trail_recommended_capacity count in
    (forall (arg : ptr) (Q : ptr -> epred),
      let Request := (arg |-> primR Tulong 1$m (Vint (count + 1)))%I in
      P ** Request ** (Forall rp : ptr, P -* Request -* rp |-> primR Tulong 1$m (Vint Capacity) -* Q rp)
      |-- wp_method stock_propagation_tu stock_trail_recommend_ast [vec; arg] Q) ->
    P ** (Forall ft, [| ft_nop stock_propagation_tu ft |] -* P -* K (Vint Capacity) ft)
    |-- wp_operand stock_propagation_tu ρ stock_trail_slow_recommend K.
  Proof.
    intros Hthis Hsize Hcount P Capacity Hmethod. iIntros "[HP HK]".
    iDestruct "HP" as "(#Hmod & HV & HB & HE & HC & HX)".
    iDestruct (structR_reference_to with "HV") as "#Href".
    unfold stock_trail_slow_recommend, stock_vector_member_call.
    iApply wp_operand_member_call; [reflexivity|]. unfold wp_mcall.
    assert (Hver : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply (wp_stock_trail_slow_receiver with "[$Href HV HB HE HC HX HK]"); [exact Hthis|].
    iSplitR; [done|]. unfold wp.WPE.Mmap.
    iIntros (pre post arg Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post arg; simpl.
    iIntros (pa). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_trail_slow_request ρ vec buffer qo qb qe qc qcap count Extra
      with "[$Hmod $HV $HB $HE $HC $HX HK]");
      [exact Hthis|exact Hsize|exact Hcount|].
    iIntros (ft Hft) "HP HA".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HA".
    unfold dispatch. iNext. unfold wp_mfptr.
    change (Tmember_func (Tconst (Tnamed stock_trail_vector_class))
      (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tulong [Tulong]))))
      with (type_of_value (Omethod stock_trail_recommend_ast)).
    iDestruct (observe [| stock_propagation_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_trail_recommend_in_tu with "Hmod") as "#Hmethod".
    iEval (unfold denoteSymbol; cbn [stock_trail_recommend_ast m_body]; rewrite _at_as_Rep) in "Hmethod".
    iDestruct (method_at_ok stock_propagation_tu Hmodel stock_trail_recommend_ast
      (_global stock_trail_recommend_name) with "Hmethod") as "Hcall".
    iApply "Hcall".
    iApply (Hmethod pa with "[HP HA HK]").
    iSplitL "HP"; [iExact "HP"|]. iFrame "HA".
    iIntros (rp) "HP HA Hret".
    assert (Hdestroy : FreeTemps.seqs_rev (early_destroy stock_propagation_tu
      (zip_with (fun '(ty, _) p => (ty, p)) [(Tulong, stock_trail_slow_request)] [pa])) =
      (FreeTemps.delete None Tulong pa >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "HA". iFrame "HA". iApply interp_intro_id.
    rewrite operand_receive.unlock. iExists (Vint Capacity).
    iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hret". iFrame "Hret".
    iApply ("HK" with "[%] HP").
    repeat apply ft_nop_seq; first [exact Hft|apply ft_nop_id].
  Qed.

  Theorem wp_stock_trail_slow_recommend ρ (vec buffer : ptr) qo qb qe qc qcap q count
      (Extra : mpred) K :
    _this ρ = vec -> size_of σ Tint = Some 4%N ->
    0 <= count < stock_trail_max_size ->
    let State := (stock_trail_recommend_symbols vec ** stock_long_limitR q ** Extra)%I in
    let P := stock_trail_slow_stateR vec buffer qo qb qe qc qcap count State in
    P ** (Forall ft, [| ft_nop stock_propagation_tu ft |] -*
      P -* K (Vint (stock_trail_recommended_capacity count)) ft)
    |-- wp_operand stock_propagation_tu ρ stock_trail_slow_recommend K.
  Proof.
    intros Hthis Hsize Hcount State P.
    apply (wp_stock_trail_slow_recommend_from_method ρ vec buffer qo qb qe qc qcap count State K);
      [exact Hthis|exact Hsize|exact Hcount|].
    intros arg Q Request.
    iIntros "((#Hmod & HV & HB & HE & HC & #Hsym & HL & HX) & HN & HQ)".
    iApply (wp_stock_trail_recommend vec arg buffer qo qb qc qcap q count (count + 1)
      (stock_trail_endR vec (buffer .[ Tint ! count ]) qe ** Extra)%I
      with "[$Hmod $HV $HB $HC $HN $Hsym $HL $HE $HX HQ]");
      [exact Hsize|lia|lia|].
    iIntros (rp) "(_ & HV & HB & HC & HN & _ & HL & HE & HX) HR".
    iApply ("HQ" with "[HV HB HE HC HL HX] HN HR").
    unfold P, stock_trail_slow_stateR, State. iFrame "#∗".
  Qed.
End SlowRecommendation.

Section TrailSplitBufferArguments.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_trail_slow_unsigned_arg ρ expr value (P : mpred) :
    (forall Ke, P **
      (Forall ft, [| ft_nop stock_propagation_tu ft |] -* P -* Ke (Vint value) ft)
      |-- wp_operand stock_propagation_tu ρ expr Ke) ->
    stock_construct_arg_in stock_propagation_tu P (fun p => (p |-> primR Tulong 1$m (Vint value))%I)
      (call.wp_arg stock_propagation_tu ρ Tulong expr).
  Proof.
    intros Hexpr Ke. iIntros "[HP HK]". iIntros (p).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (Hexpr with "[$HP HK]"). iIntros (ft Hft) "HP HA".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HA".
    iApply ("HK" with "[%] HP HA"). exact Hft.
  Qed.

  Section WithVector.
    Variables (ρ : region) (vec buffer : ptr).
    Variables qo qb qe qc qcap q : Qp.
    Variable count : Z.
    Variable Extra : mpred.

    Local Definition SlowState := stock_trail_slow_stateR vec buffer qo qb qe qc qcap count
      (stock_trail_recommend_symbols vec ** stock_long_limitR q ** Extra)%I.
    Local Definition ArgCapacity (pa : ptr) :=
      (pa |-> primR Tulong 1$m (Vint (stock_trail_recommended_capacity count)))%I.
    Local Definition ArgStart (pb : ptr) := (pb |-> primR Tulong 1$m (Vint count))%I.
    Local Definition ArgAllocator (pc : ptr) :=
      (pc |-> primR stock_trail_allocator_ref 1$m (Vref (stock_trail_allocator_ptr vec)))%I.

    (** libc++ may initialize these three constructor arguments in any
        order. The start offset is the old size and the allocation size
        is the exact result of the stock recommendation. *)
    Theorem wp_stock_trail_split_args K :
      _this ρ = vec -> size_of σ Tint = Some 4%N ->
      0 <= count < stock_trail_max_size ->
      SlowState ** (Forall (pa pb pc : ptr) ft, [| ft_nop stock_propagation_tu ft |] -*
        SlowState -* ArgCapacity pa -* ArgStart pb -* ArgAllocator pc -* K [pa; pb; pc] ft)
      |-- WPE.nd_seqs' 3 [
        call.wp_arg stock_propagation_tu ρ Tulong stock_trail_slow_recommend;
        call.wp_arg stock_propagation_tu ρ Tulong stock_trail_slow_size;
        call.wp_arg stock_propagation_tu ρ stock_trail_allocator_ref stock_trail_allocator] K.
    Proof.
      intros Hthis Hsize Hcount.
      iApply (wp_stock_construct_three_args_in stock_propagation_tu _ _ _ SlowState ArgCapacity ArgStart ArgAllocator).
      - apply wp_stock_trail_slow_unsigned_arg.
        intros Ke. apply wp_stock_trail_slow_recommend; assumption.
      - apply wp_stock_trail_slow_unsigned_arg.
        intros Ke. apply wp_stock_trail_slow_size; assumption.
      - intros Ke. iIntros "((#Hmod & HV & HB & HE & (HC & Hend) & #Hsym & HL & HX) & HK)".
        iPoseProof "Hsym" as "HsymbolCopy".
        iDestruct "HsymbolCopy" as "(_ & _ & _ & #Halloc)".
        iIntros (pc). iApply wp_initialize_intro. cbn [qual_norm].
        iApply wp_glval_lval; [reflexivity|].
        iApply (wp_stock_trail_allocator with "[HV HC HB HE Hend HL HX HK]"); [exact Hthis|].
        iSplitL "HV HC"; [unfold stock_trail_allocatorR; iFrame "#∗"|].
        iIntros "(HV & HC & _) HA".
        iApply ("HK" with "[%] [HV HB HE HC Hend HL HX] HA"); [apply ft_nop_id|].
        unfold SlowState, stock_trail_slow_stateR, stock_trail_capacityR.
        iSplitR; [iExact "Hmod"|].
        iFrame "HV HB HE HC Hend". iFrame "HL HX". iExact "Hsym".
    Qed.
  End WithVector.
End TrailSplitBufferArguments.

Definition stock_trail_split_buffer_ctor_type :=
  Tfunction (@FunctionType type CC_C Ar_Definite Tvoid
    [Tptr stock_trail_split_buffer_type; Tulong; Tulong; stock_trail_allocator_ref]).

Lemma stock_trail_split_buffer_ctor_in_tu :
  exists ctor body,
    stock_propagation_tu.(symbols) !! stock_trail_split_buffer_ctor_name = Some (Oconstructor ctor) /\
    type_of_value (Oconstructor ctor) = stock_trail_split_buffer_ctor_type /\ c_body ctor = Some body.
Proof. do 2 eexists. repeat split; vm_compute; reflexivity. Qed.

Section SplitBufferConstructorCall.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** The initializer of the first declaration in the native slow path.
      The remaining constructor contract owns the raw destination and
      produces the live split buffer. *)
  Theorem wp_stock_trail_split_init ρ (dest vec buffer : ptr) qo qb qe qc qcap q count
      (ctor : Ctor) body (Extra Frame Prepared : mpred) K :
    _this ρ = vec -> size_of σ Tint = Some 4%N ->
    0 <= count < stock_trail_max_size ->
    stock_propagation_tu.(symbols) !! stock_trail_split_buffer_ctor_name = Some (Oconstructor ctor) ->
    type_of_value (Oconstructor ctor) = stock_trail_split_buffer_ctor_type -> c_body ctor = Some body ->
    let State := stock_trail_slow_stateR vec buffer qo qb qe qc qcap count
      (stock_trail_recommend_symbols vec ** stock_long_limitR q ** Extra)%I in
    let Capacity pa := (pa |-> primR Tulong 1$m (Vint (stock_trail_recommended_capacity count)))%I in
    let Start pb := (pb |-> primR Tulong 1$m (Vint count))%I in
    let Allocator pc := (pc |-> primR stock_trail_allocator_ref 1$m (Vref (stock_trail_allocator_ptr vec)))%I in
    (forall (pa pb pc : ptr) Q,
      dest |-> tblockR stock_trail_split_buffer_type 1$m ** State ** Frame ** Capacity pa ** Start pb ** Allocator pc **
      (Forall rp : ptr, State -* Capacity pa -* Start pb -* Allocator pc -* Prepared -*
        rp |-> primR Tvoid 1$m Vvoid -* Q rp)
      |-- wp_ctor stock_propagation_tu ctor [dest; pa; pb; pc] Q) ->
    State ** Frame ** (Forall ft, [| ft_nop stock_propagation_tu ft |] -* State -* Prepared -* K ft)
    |-- wp_initialize stock_propagation_tu ρ stock_trail_split_buffer_type dest stock_trail_split_init K.
  Proof.
    intros Hthis Hsize Hcount Hsymbol Htype Hbody State Capacity Start Allocator Hctor.
    iIntros "(HS & HFrame & HK)". iDestruct "HS" as "(#Hmod & HV & HB & HE & HC & #Hsym & HL & HX)".
    iAssert State with "[HV HB HE HC HL HX]" as "HS".
    { unfold State, stock_trail_slow_stateR.
      iSplitR; [iExact "Hmod"|].
      iFrame "HV HB HE HC HL HX". iExact "Hsym". }
    iDestruct (observe [| stock_propagation_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iApply wp_initialize_intro. cbn [qual_norm]. unfold stock_trail_split_init.
    iApply wp_init_constructor; [reflexivity|].
    unfold wp_args. cbn.
    iApply (wp_stock_trail_split_args ρ vec buffer qo qb qe qc qcap q count Extra
      with "[$HS HFrame HK]"); [exact Hthis|exact Hsize|exact Hcount|].
    iIntros (pa pb pc ft Hft) "HS Hpa Hpb Hpc". iNext. iIntros "HB".
    iDestruct (denoteModule_denoteSymbol _ _ _ Hsymbol with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; rewrite Hbody _at_as_Rep) in "Hcode".
    iDestruct (ctor_at_ok stock_propagation_tu Hmodel ctor (_global stock_trail_split_buffer_ctor_name)
      with "Hcode") as "Hcall".
    iEval (rewrite Htype) in "Hcall". iApply "Hcall".
    iApply (Hctor pa pb pc with "[$HB $HS $HFrame $Hpa $Hpb $Hpc HK]").
    iIntros (rp) "HS Hpa Hpb Hpc HP HR".
    assert (Hdestroy : FreeTemps.seqs_rev (early_destroy stock_propagation_tu
      (zip_with (fun '(ty, _) p => (ty, p))
        [(Tulong, stock_trail_slow_recommend); (Tulong, stock_trail_slow_size);
         (stock_trail_allocator_ref, stock_trail_allocator)] [pa; pb; pc])) =
      (FreeTemps.delete None stock_trail_allocator_ref pc >*>
        (FreeTemps.delete None Tulong pb >*> (FreeTemps.delete None Tulong pa >*> FreeTemps.id)))%free)
      by reflexivity.
    rewrite Hdestroy -!interp_intro_seq -!interp_intro_delete.
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (unfold Allocator; rewrite primR_anyR) in "Hpc". iFrame "Hpc".
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (unfold Start; rewrite primR_anyR) in "Hpb". iFrame "Hpb".
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (unfold Capacity; rewrite primR_anyR) in "Hpa". iFrame "Hpa".
    iApply interp_intro_id. iFrame "HR".
    iApply ("HK" with "[%] HS HP"). repeat apply ft_nop_seq; first [exact Hft|apply ft_nop_id].
  Qed.
End SplitBufferConstructorCall.

Section SplitBufferDeclaration.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_trail_split_decl ρ (vec buffer : ptr) qo qb qe qc qcap q count
      (ctor : Ctor) body (Extra Frame : mpred) (Prepared : ptr -> mpred) rest (K : Kpred) :
    _this ρ = vec -> size_of σ Tint = Some 4%N ->
    0 <= count < stock_trail_max_size ->
    stock_propagation_tu.(symbols) !! stock_trail_split_buffer_ctor_name = Some (Oconstructor ctor) ->
    type_of_value (Oconstructor ctor) = stock_trail_split_buffer_ctor_type -> c_body ctor = Some body ->
    let State := stock_trail_slow_stateR vec buffer qo qb qe qc qcap count
      (stock_trail_recommend_symbols vec ** stock_long_limitR q ** Extra)%I in
    let Capacity pa := (pa |-> primR Tulong 1$m (Vint (stock_trail_recommended_capacity count)))%I in
    let Start pb := (pb |-> primR Tulong 1$m (Vint count))%I in
    let Allocator pc := (pc |-> primR stock_trail_allocator_ref 1$m (Vref (stock_trail_allocator_ptr vec)))%I in
    (forall (dest pa pb pc : ptr) Q,
      dest |-> tblockR stock_trail_split_buffer_type 1$m ** State ** Frame ** Capacity pa ** Start pb ** Allocator pc **
      (Forall rp : ptr, State -* Capacity pa -* Start pb -* Allocator pc -* Prepared dest -*
        rp |-> primR Tvoid 1$m Vvoid -* Q rp)
      |-- wp_ctor stock_propagation_tu ctor [dest; pa; pb; pc] Q) ->
    State ** Frame ** (Forall dest : ptr, State -* Prepared dest -*
      wp_block stock_propagation_tu (Rbind "__v" dest ρ) rest
        (Kfree stock_propagation_tu
          (FreeTemps.id >*> FreeTemps.delete (Some "__v"%pstring) stock_trail_split_buffer_type dest)%free K))
    |-- wp_block stock_propagation_tu ρ (stock_trail_split_decl :: rest) K.
  Proof.
    intros Hthis Hsize Hcount Hsymbol Htype Hbody State Capacity Start Allocator Hctor.
    iIntros "(HS & HFrame & HK)". rewrite wp_block_unfold. unfold stock_trail_split_decl.
    rewrite wp_decls_eq /=. iModIntro. iNext. iIntros (dest).
    iApply (wp_stock_trail_split_init _ dest vec buffer qo qb qe qc qcap q count
      ctor body Extra Frame (Prepared dest) with "[$HS $HFrame HK]");
      [exact Hthis|exact Hsize|exact Hcount|exact Hsymbol|exact Htype|exact Hbody|apply Hctor|].
    iIntros (ft Hft) "HS HP". iApply Hft. do 2 iModIntro. iNext. iModIntro.
    iApply ("HK" with "HS HP").
  Qed.
End SplitBufferDeclaration.
