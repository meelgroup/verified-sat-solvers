From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockQueueSearchProof
  StockQueueCallerProof StockScoreHeapProof StockScoreShrinkProof
  StockTrailDecisionProof StockTrailConstructProof StockTrailTransactionProof.

Open Scope Z_scope.

Definition stock_trail_const_this := Ethis (Tptr (Tconst (Tnamed stock_trail_vector_class))).
Definition stock_trail_const_begin :=
  indexed_buffer_read_on true stock_trail_vector_class Tint "__begin_".
Definition stock_trail_get_data_name : obj_name :=
  Nscoped stock_trail_vector_class (Nfunction function_qualifiers.Nc "data" []).
Definition stock_trail_get_data :=
  Ecast (Cnoop stock_trail_const_int_pointer)
    (Ecall (Ecast Cfun2ptr (Eglobal stock_trail_to_address_name stock_trail_to_address_type)) [stock_trail_const_begin]).
Definition stock_trail_get_data_ast :=
  Build_Method stock_trail_const_int_pointer stock_trail_vector_class QC [] CC_C Ar_Definite
    exception_spec.NoThrow (Some (UserDefined (Sseq [Sreturn (Some stock_trail_get_data)]))).
Definition stock_trail_get_capacity_name : obj_name :=
  Nscoped stock_trail_vector_class (Nfunction function_qualifiers.Nc "capacity" []).
Definition stock_trail_const_capacity :=
  Ecast Cl2r (Emember false
    (Emember true stock_trail_const_this (Nfirst_child "__cap_") false (Tnamed stock_trail_capacity_class))
    (field_name.Id "__cap_") false stock_trail_int_pointer).
Definition stock_trail_get_capacity :=
  Eexplicit_cast cast_style.static Tulong
    (Ecast (Cnoop Tulong) (Ecast (Cintegral Tulong)
      (Ebinop Bsub stock_trail_const_capacity stock_trail_const_begin Tlong))).
Definition stock_trail_get_capacity_ast :=
  Build_Method Tulong stock_trail_vector_class QC [] CC_C Ar_Definite exception_spec.NoThrow
    (Some (UserDefined (Sseq [Sreturn (Some stock_trail_get_capacity)]))).
Definition stock_trail_annotation_pointer := Tptr (Tconst Tvoid).
Definition stock_trail_annotation_leaf_name :=
  Ninst (Nscoped "std::__1"%cpp_name (Nfunction function_qualifiers.N "__annotate_contiguous_container"
    (replicate 4 stock_trail_annotation_pointer))) [Atype (Tnamed stock_trail_allocator_class)].

Lemma stock_trail_size_in_tu :
  stock_propagation_tu.(symbols) !! stock_libcpp_vector_size_name stock_trail_vector_class =
    Some (Omethod (stock_libcpp_vector_size_ast stock_trail_vector_class Tint)).
Proof. vm_compute. reflexivity. Qed.
Lemma stock_trail_data_in_tu :
  stock_propagation_tu.(symbols) !! stock_trail_get_data_name = Some (Omethod stock_trail_get_data_ast).
Proof. vm_compute. reflexivity. Qed.
Lemma stock_trail_capacity_method_in_tu :
  stock_propagation_tu.(symbols) !! stock_trail_get_capacity_name = Some (Omethod stock_trail_get_capacity_ast).
Proof. vm_compute. reflexivity. Qed.
Lemma stock_trail_annotation_leaf_in_tu :
  stock_propagation_tu.(symbols) !! stock_trail_annotation_leaf_name = Some (Ofunction stock_contiguous_annotation_ast).
Proof. vm_compute. reflexivity. Qed.

Section VectorCapacity.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_trail_beginR (vec buffer : ptr) q :=
    (vec ,, _field (Field stock_trail_vector_class (field_name.Id "__begin_"))
      |-> primR stock_trail_int_pointer q$m (Vptr buffer))%I.

  Local Lemma wp_stock_trail_const_capacity ρ (vec cap : ptr) qo qc qe K :
    _this ρ = vec ->
    let V := (vec |-> structR stock_trail_vector_class qo$m)%I in
    let C := stock_trail_capacityR vec cap qc qe in
    V ** C ** (V -* C -* K (Vptr cap) FreeTemps.id)
    |-- wp_operand stock_propagation_tu ρ stock_trail_const_capacity K.
  Proof.
    intros Hthis V C. iIntros "(HV & (HC & HE) & HK)".
    unfold stock_trail_const_capacity, stock_trail_const_this.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_member; [reflexivity|].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_propagation_tu ρ stock_trail_vector_class vec qo true
      with "[$HV HC HE HK]"); [exact Hthis|].
    iIntros "HV". cbn [read_decl erase_qualifiers].
    iDestruct (structR_reference_to with "HC") as "#Hc".
    iDestruct (observe (reference_to stock_trail_int_pointer _) with "HE") as "#He".
    iSplitR; [iExact "Hc"|]. iSplitR; [iExact "He"|]. iExists (Vptr cap). iSplit.
    - iExists (cQp.mk false qe). iFrame "HE".
    - iApply ("HK" with "HV [$HC $HE]").
  Qed.

  Local Lemma wp_stock_trail_capacity_diff ρ (vec buffer : ptr) qo qb qc qe count K :
    _this ρ = vec -> is_Some (size_of σ Tint) -> has_type_prop (Vint count) Tlong ->
    let V := (vec |-> structR stock_trail_vector_class qo$m)%I in
    let B := stock_trail_beginR vec buffer qb in
    let C := stock_trail_capacityR vec (buffer .[ Tint ! count ]) qc qe in
    V ** B ** C ** (V -* B -* C -* K (Vint count) (FreeTemps.id >*> FreeTemps.id)%free)
    |-- wp_operand stock_propagation_tu ρ
      (Ebinop Bsub stock_trail_const_capacity stock_trail_const_begin Tlong) K.
  Proof.
    intros Hthis Hsize Hcount V B C. iIntros "(HV & HB & [HC HE] & HK)".
    iDestruct (observe (has_type (Vptr buffer) stock_trail_int_pointer) with "HB") as "#Hbegin".
    iDestruct (observe (has_type (Vptr (buffer .[ Tint ! count ])) stock_trail_int_pointer)
      with "HE") as "#Hcap".
    iAssert C with "[$HC $HE]" as "HC".
    iApply wp_operand_binop; [reflexivity|]. iApply eval2_intro. iSplit.
    - iApply (wp_stock_trail_const_capacity with "[$HV $HC HB HK]"); [exact Hthis|].
      iIntros "HV HC".
      iApply (wp_stock_vector_endpoint_in stock_propagation_tu with "[$HV $HB HC HK]"); [reflexivity|exact Hthis|].
      iIntros "HV HB". iExists (Vint count). iSplitR.
      + iSplitR; [iApply (stock_libcpp_vector_extent_sub_in stock_propagation_tu with "[$Hcap $Hbegin]"); assumption || reflexivity|done].
      + iApply ("HK" with "HV HB HC").
    - iApply (wp_stock_vector_endpoint_in stock_propagation_tu with "[$HV $HB HC HK]"); [reflexivity|exact Hthis|].
      iIntros "HV HB".
      iApply (wp_stock_trail_const_capacity with "[$HV $HC HB HK]"); [exact Hthis|].
      iIntros "HV HC". iExists (Vint count). iSplitR.
      + iSplitR; [iApply (stock_libcpp_vector_extent_sub_in stock_propagation_tu with "[$Hcap $Hbegin]"); assumption || reflexivity|done].
      + iApply ("HK" with "HV HB HC").
  Qed.

  Theorem wp_stock_trail_get_capacity (vec buffer : ptr) qo qb qc qe count (Q : ptr -> epred) :
    is_Some (size_of σ Tint) -> 0 <= count <= 9223372036854775807 ->
    let V := (vec |-> structR stock_trail_vector_class qo$m)%I in
    let B := stock_trail_beginR vec buffer qb in
    let C := stock_trail_capacityR vec (buffer .[ Tint ! count ]) qc qe in
    V ** B ** C ** (Forall rp : ptr, V -* B -* C -* rp |-> primR Tulong 1$m (Vint count) -* Q rp)
    |-- wp_method stock_propagation_tu stock_trail_get_capacity_ast [vec] Q.
  Proof.
    intros Hsize Hcount V B C. iIntros "(HV & HB & HC & HQ)".
    assert (Hlong : has_type_prop (Vint count) Tlong).
    { rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia. }
    iApply wp_method_intro. unfold stock_trail_get_capacity_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    unfold stock_trail_get_capacity. iApply wp_operand_explicit_cast. iApply wp_operand_cast_noop.
    iApply wp_operand_cast_integral.
    iApply (wp_stock_trail_capacity_diff with "[$HV $HB $HC HQ]"); [reflexivity|exact Hsize|exact Hlong|].
    iIntros "HV HB HC". iExists (Vint count). iSplitR.
    - iPureIntro. unfold conv_int. split; [exact Hlong|].
      cbn [representation_type]. unfold to_unsigned. f_equal. symmetry. apply Z.mod_small. cbn. lia.
    - iSplitR.
      { rewrite has_type_nonptr //. iPureIntro.
        rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia. }
      iIntros "Hret". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hret".
      iApply (ft_nop_seq _ _ _ (ft_nop_id stock_propagation_tu) (ft_nop_id stock_propagation_tu)).
      iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
      iModIntro. simpl. iNext. iApply ("HQ" with "HV HB HC Hret").
  Qed.
End VectorCapacity.

Section VectorData.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_trail_get_data_expr ρ (vec buffer : ptr) qo qb K :
    _this ρ = vec ->
    let V := (vec |-> structR stock_trail_vector_class qo$m)%I in
    let B := stock_trail_beginR vec buffer qb in
    denoteModule stock_propagation_tu ** reference_to stock_trail_to_address_type (_global stock_trail_to_address_name) **
    V ** B ** (Forall ft, [| ft_nop stock_propagation_tu ft |] -* V -* B -* K (Vptr buffer) ft)
    |-- wp_operand stock_propagation_tu ρ stock_trail_get_data K.
  Proof.
    intros Hthis V B. iIntros "(#Hmod & #Hfn & HV & HB & HK)".
    iDestruct (observe (has_type (Vptr buffer) stock_trail_int_pointer) with "HB") as "#Hbuf".
    unfold stock_trail_get_data. iApply wp_operand_cast_noop.
    iApply wp_operand_call. unfold wp_call. iIntros "%Hmodel". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_fun2ptr_cpp. iApply wp_lval_global.
    cbn [read_decl erase_qualifiers]. iSplitR; [iExact "Hfn"|].
    iExists (_global stock_trail_to_address_name). iSplitR; [done|].
    iIntros (pre post e Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post e; simpl.
    iIntros (pa). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_vector_endpoint_in stock_propagation_tu with "[$HV $HB HK]"); [reflexivity|exact Hthis|].
    iIntros "HV HB Harg". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
    iNext.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_trail_to_address_in_tu with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_trail_to_address_ast f_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok stock_propagation_tu Hmodel stock_trail_to_address_ast
      (_global stock_trail_to_address_name) with "Hcode") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_trail_to_address with "[$Harg HV HB HK]").
    iIntros (rp) "Harg Hret".
    rewrite -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Harg". iFrame "Harg". iApply interp_intro_id.
    rewrite operand_receive.unlock. iExists (Vptr buffer).
    iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hret". iFrame "Hret".
    iSplitR.
    - rewrite (has_type_erase_qualifiers stock_trail_const_int_pointer). iExact "Hbuf".
    - iApply ("HK" with "[] HV HB"). iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Theorem wp_stock_trail_get_data (vec buffer : ptr) qo qb (Q : ptr -> epred) :
    let V := (vec |-> structR stock_trail_vector_class qo$m)%I in
    let B := stock_trail_beginR vec buffer qb in
    denoteModule stock_propagation_tu ** reference_to stock_trail_to_address_type (_global stock_trail_to_address_name) **
    V ** B ** (Forall rp : ptr, V -* B -* rp |-> primR stock_trail_int_pointer 1$m (Vptr buffer) -* Q rp)
    |-- wp_method stock_propagation_tu stock_trail_get_data_ast [vec] Q.
  Proof.
    intros V B. iIntros "(#Hmod & #Hfn & HV & HB & HQ)".
    iApply wp_method_intro. unfold stock_trail_get_data_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_trail_get_data_expr with "[$Hmod $Hfn $HV $HB HQ]"); [reflexivity|].
    iIntros (ft Hft) "HV HB HR". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HR".
    iApply Hft. iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. simpl. iNext. iApply ("HQ" with "HV HB HR").
  Qed.
End VectorData.

Definition stock_trail_data_call :=
  stock_vector_member_call stock_trail_const_this stock_trail_get_data_name stock_trail_const_int_pointer [] [].
Definition stock_trail_capacity_call :=
  stock_vector_member_call stock_trail_const_this stock_trail_get_capacity_name Tulong [] [].
Definition stock_trail_annotation_ptr e := Ecast (Cbitcast stock_trail_annotation_pointer) e.
Definition stock_trail_annotation_limit :=
  stock_trail_annotation_ptr
    (Ebinop Badd stock_trail_data_call stock_trail_capacity_call stock_trail_const_int_pointer).
Definition stock_trail_annotation_read field := Ecast Cl2r (Evar field stock_trail_annotation_pointer).
Definition stock_trail_annotation_storage_name : obj_name :=
  Nscoped stock_trail_vector_class (Nfunction function_qualifiers.Nc "__annotate_contiguous_container"
    [stock_trail_annotation_pointer; stock_trail_annotation_pointer]).
Definition stock_trail_annotation_args :=
  [stock_trail_annotation_ptr stock_trail_data_call; stock_trail_annotation_limit;
   stock_trail_annotation_read "__old_mid"; stock_trail_annotation_read "__new_mid"].
Definition stock_trail_annotation_storage_ast :=
  Build_Method Tvoid stock_trail_vector_class QC
    [("__old_mid", stock_trail_annotation_pointer); ("__new_mid", stock_trail_annotation_pointer)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq [Sexpr (stock_annotation_call stock_trail_annotation_leaf_name stock_trail_annotation_args)]))).

Lemma stock_trail_annotation_storage_in_tu :
  stock_propagation_tu.(symbols) !! stock_trail_annotation_storage_name = Some (Omethod stock_trail_annotation_storage_ast).
Proof. vm_compute. reflexivity. Qed.

Section AnnotationArguments.
  Context `{Σ : cpp_logic} {σ : genv}.

  Lemma wp_stock_trail_const_receiver ρ (vec : ptr) K :
    _this ρ = vec ->
    reference_to (Tnamed stock_trail_vector_class) vec ** K vec FreeTemps.id
    |-- read_arrow stock_propagation_tu ρ true stock_trail_const_this K.
  Proof.
    intros Hthis. iIntros "[#Href HK]". cbn [read_arrow]. unfold stock_trail_const_this.
    iApply wp_operand_this. rewrite Hthis.
    iDestruct (observe (valid_ptr vec) with "Href") as "#Hv".
    iSplitR; [iExact "Hv"|].
    iSplitR; [rewrite reference_to_erase; iExact "Href"|iExact "HK"].
  Qed.

  Local Lemma wp_stock_trail_data_call ρ (vec buffer : ptr) qo qb K :
    _this ρ = vec ->
    let V := (vec |-> structR stock_trail_vector_class qo$m)%I in
    let B := stock_trail_beginR vec buffer qb in
    denoteModule stock_propagation_tu ** reference_to stock_trail_to_address_type (_global stock_trail_to_address_name) **
    V ** B ** (Forall ft, [| ft_nop stock_propagation_tu ft |] -* V -* B -* K (Vptr buffer) ft)
    |-- wp_operand stock_propagation_tu ρ stock_trail_data_call K.
  Proof.
    intros Hthis V B. iIntros "(#Hmod & #Haddr & HV & HB & HK)".
    iDestruct (structR_reference_to with "HV") as "#Href".
    unfold stock_trail_data_call.
    set (P := (denoteModule stock_propagation_tu **
      reference_to stock_trail_to_address_type (_global stock_trail_to_address_name) ** V ** B)%I).
    iApply (wp_stock_vector_const_member_noargs_in stock_propagation_tu stock_trail_vector_class _ vec _ _
      stock_trail_get_data_ast stock_trail_const_int_pointer (Vptr buffer) P
      with "[$Hmod $Href $Haddr HV HB HK]").
    - reflexivity.
    - reflexivity.
    - exact stock_trail_data_in_tu.
    - reflexivity.
    - eexists; reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - intros. apply wp_stock_trail_const_receiver, Hthis.
    - intros Q. iIntros "((#Hmod & #Ha & HV & HB) & HK)".
      iApply (wp_stock_trail_get_data with "[$Hmod $Ha $HV $HB HK]").
      iIntros (rp) "HV HB HR". iApply ("HK" with "[$Hmod $Ha $HV $HB] HR").
    - iFrame "HV HB". iIntros (ft Hft) "(#_ & #_ & HV & HB)".
      iApply ("HK" with "[%] HV HB"). exact Hft.
  Qed.

  Lemma wp_stock_trail_capacity_call ρ (vec buffer : ptr) qo qb qc qe cap K :
    _this ρ = vec -> is_Some (size_of σ Tint) -> 0 <= cap <= 9223372036854775807 ->
    let V := (vec |-> structR stock_trail_vector_class qo$m)%I in
    let B := stock_trail_beginR vec buffer qb in
    let C := stock_trail_capacityR vec (buffer .[ Tint ! cap ]) qc qe in
    denoteModule stock_propagation_tu ** V ** B ** C **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* V -* B -* C -* K (Vint cap) ft)
    |-- wp_operand stock_propagation_tu ρ stock_trail_capacity_call K.
  Proof.
    intros Hthis Hsize Hcap V B C. iIntros "(#Hmod & HV & HB & HC & HK)".
    iDestruct (structR_reference_to with "HV") as "#Href". unfold stock_trail_capacity_call.
    iApply (wp_stock_vector_const_member_noargs_in stock_propagation_tu stock_trail_vector_class _ vec _ _
      stock_trail_get_capacity_ast Tulong (Vint cap) (V ** B ** C)%I
      with "[$Hmod $Href $HV $HB $HC HK]").
    - reflexivity.
    - reflexivity.
    - exact stock_trail_capacity_method_in_tu.
    - reflexivity.
    - eexists; reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - intros. apply wp_stock_trail_const_receiver, Hthis.
    - intros Q. iIntros "((HV & HB & HC) & HK)".
      iApply (wp_stock_trail_get_capacity with "[$HV $HB $HC HK]"); [exact Hsize|exact Hcap|].
      iIntros (rp) "HV HB HC HR". iApply ("HK" with "[$HV $HB $HC] HR").
    - iIntros (ft Hft) "(HV & HB & HC)". iApply ("HK" with "[%] HV HB HC"). exact Hft.
  Qed.

  Local Lemma stock_trail_annotation_type (p : ptr) :
    valid_ptr p |-- has_type (Vptr p) stock_trail_annotation_pointer.
  Proof.
    unfold stock_trail_annotation_pointer. rewrite has_type_ptr'. iIntros "$".
    iPureIntro. apply (proj2 (aligned_ptr_ty_erase_qualifiers _ _)).
    exists 1%N. split; [apply align_of_void|apply aligned_ptr_min].
  Qed.

  Local Lemma wp_stock_trail_annotation_limit ρ (vec buffer : ptr) qo qb qc qe cap K :
    _this ρ = vec -> is_Some (size_of σ Tint) -> 0 <= cap <= 9223372036854775807 ->
    let End := buffer .[ Tint ! cap ] in
    let V := (vec |-> structR stock_trail_vector_class qo$m)%I in
    let B := stock_trail_beginR vec buffer qb in
    let C := stock_trail_capacityR vec End qc qe in
    denoteModule stock_propagation_tu ** reference_to stock_trail_to_address_type (_global stock_trail_to_address_name) **
    V ** B ** C ** (Forall ft, [| ft_nop stock_propagation_tu ft |] -* V -* B -* C -* K (Vptr End) ft)
    |-- wp_operand stock_propagation_tu ρ stock_trail_annotation_limit K.
  Proof.
    intros Hthis Hsize Hcap End V B C. iIntros "(#Hmod & #Haddr & HV & HB & (HC & HE) & HK)".
    iDestruct (observe (has_type (Vptr buffer) stock_trail_int_pointer) with "HB") as "#Hb".
    iDestruct (observe (has_type (Vptr End) stock_trail_int_pointer) with "HE") as "#He".
    iDestruct (has_type_ptr_valid with "He") as "#Hv". iAssert C with "[$HC $HE]" as "HC".
    iAssert (eval_binop stock_propagation_tu Badd stock_trail_const_int_pointer Tulong
      stock_trail_const_int_pointer (Vptr buffer) (Vint cap) (Vptr End)) as "Hadd".
    { rewrite -(eval_binop_erase_all stock_propagation_tu).
      iRight. iApply (eval_ptr_int_add stock_propagation_tu int_rank.Ilong Unsigned buffer End cap Tint);
        [exact Hsize|reflexivity|].
      iFrame "Hb Hv". rewrite (has_type_nonptr (Vint cap) Tulong) //. iPureIntro.
      rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia. }
    unfold stock_trail_annotation_limit, stock_trail_annotation_ptr. iApply wp_operand_cast_bitcast.
    iApply wp_operand_binop; [reflexivity|]. iApply eval2_intro. iSplit.
    - iApply (wp_stock_trail_data_call with "[$Hmod $Haddr $HV $HB HC HK Hadd]"); [exact Hthis|].
      iIntros (ft Hft) "HV HB".
      iApply (wp_stock_trail_capacity_call with "[$Hmod $HV $HB $HC HK Hadd]"); [exact Hthis|exact Hsize|exact Hcap|].
      iIntros (ft' Hft') "HV HB HC". iExists (Vptr End). iSplitL "Hadd"; [iFrame "Hadd"; done|].
      iSplitR; [iApply stock_trail_annotation_type; iExact "Hv"|].
      iApply ("HK" with "[] HV HB HC"). iPureIntro. apply ft_nop_seq; assumption.
    - iApply (wp_stock_trail_capacity_call with "[$Hmod $HV $HB $HC HK Hadd]"); [exact Hthis|exact Hsize|exact Hcap|].
      iIntros (ft Hft) "HV HB HC".
      iApply (wp_stock_trail_data_call with "[$Hmod $Haddr $HV $HB HC HK Hadd]"); [exact Hthis|].
      iIntros (ft' Hft') "HV HB". iExists (Vptr End). iSplitL "Hadd"; [iFrame "Hadd"; done|].
      iSplitR; [iApply stock_trail_annotation_type; iExact "Hv"|].
      iApply ("HK" with "[] HV HB HC"). iPureIntro. apply ft_nop_seq; assumption.
  Qed.
End AnnotationArguments.

Definition stock_trail_annotation_leaf_type :=
  Tfunction (@FunctionType type CC_C Ar_Definite Tvoid (replicate 4 stock_trail_annotation_pointer)).

Section ContiguousAnnotation.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_trail_annotation_storage (vec buffer pold pnew old_mid new_mid : ptr)
      qo qb qc qe qold qnew cap (Q : ptr -> epred) :
    is_Some (size_of σ Tint) -> 0 <= cap <= 9223372036854775807 ->
    let V := (vec |-> structR stock_trail_vector_class qo$m)%I in
    let B := stock_trail_beginR vec buffer qb in
    let C := stock_trail_capacityR vec (buffer .[ Tint ! cap ]) qc qe in
    let O := (pold |-> primR (erase_qualifiers stock_trail_annotation_pointer) qold$m (Vptr old_mid))%I in
    let N := (pnew |-> primR (erase_qualifiers stock_trail_annotation_pointer) qnew$m (Vptr new_mid))%I in
    denoteModule stock_propagation_tu **
    reference_to stock_trail_to_address_type (_global stock_trail_to_address_name) **
    reference_to stock_trail_annotation_leaf_type (_global stock_trail_annotation_leaf_name) **
    V ** B ** C ** O ** N **
    (Forall rp : ptr, V -* B -* C -* O -* N -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_propagation_tu stock_trail_annotation_storage_ast [vec; pold; pnew] Q.
  Proof.
    intros Hsize Hcap V B C O N. iIntros "(#Hmod & #Haddr & #Hleaf & HV & HB & HC & HO & HN & HQ)".
    iApply wp_method_intro. unfold stock_trail_annotation_storage_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard. cbn [type_of valcat_of].
    set (P := (denoteModule stock_propagation_tu **
      reference_to stock_trail_to_address_type (_global stock_trail_to_address_name) ** V ** B ** C ** O ** N)%I).
    iApply (wp_stock_annotation_call_in stock_propagation_tu _ stock_trail_annotation_leaf_name stock_trail_annotation_args P
      with "[$Hmod $Hleaf HV HB HC HO HN HQ]"); [reflexivity|reflexivity|exact stock_trail_annotation_leaf_in_tu| |].
    { intros expr Hin K_a. unfold stock_trail_annotation_args in Hin. simpl in Hin.
      destruct Hin as [<- | [<- | [<- | [<- | []]]]].
      - iApply (wp_stock_annotation_initialize_ptr_in stock_propagation_tu _ _ buffer P).
        intros K_e. iIntros "((#Hmod & #Haddr & HV & HB & HC & HO & HN) & HK)".
        iDestruct (observe (has_type (Vptr buffer) stock_trail_int_pointer) with "HB") as "#Htype".
        iDestruct (has_type_ptr_valid with "Htype") as "#Hvalid".
        unfold stock_trail_annotation_ptr. iApply wp_operand_cast_bitcast.
        iApply (wp_stock_trail_data_call with "[$Hmod $Haddr $HV $HB HC HO HN HK]"); [reflexivity|].
        iIntros (ft Hft) "HV HB". iSplitR; [iApply stock_trail_annotation_type; iExact "Hvalid"|].
        iApply ("HK" with "[%] [HV HB HC HO HN]"); [exact Hft|]. unfold P. iFrame "#∗".
      - iApply (wp_stock_annotation_initialize_ptr_in stock_propagation_tu _ _ (buffer .[ Tint ! cap ]) P).
        intros K_e. iIntros "((#Hmod & #Haddr & HV & HB & HC & HO & HN) & HK)".
        iApply (wp_stock_trail_annotation_limit with "[$Hmod $Haddr $HV $HB $HC HO HN HK]");
          [reflexivity|exact Hsize|exact Hcap|].
        iIntros (ft Hft) "HV HB HC".
        iApply ("HK" with "[%] [HV HB HC HO HN]"); [exact Hft|]. unfold P. iFrame "#∗".
      - iApply (wp_stock_annotation_initialize_ptr_in stock_propagation_tu _ _ old_mid P).
        intros K_e. iIntros "((#Hmod & #Haddr & HV & HB & HC & HO & HN) & HK)".
        iApply (wp_stock_annotation_read_ptr_in stock_propagation_tu with "[$HO HV HB HC HN HK]"); [reflexivity|].
        iIntros "HO". iApply ("HK" with "[] [HV HB HC HO HN]"); [iPureIntro; apply ft_nop_id|].
        unfold P. iFrame "#∗".
      - iApply (wp_stock_annotation_initialize_ptr_in stock_propagation_tu _ _ new_mid P).
        intros K_e. iIntros "((#Hmod & #Haddr & HV & HB & HC & HO & HN) & HK)".
        iApply (wp_stock_annotation_read_ptr_in stock_propagation_tu with "[$HN HV HB HC HO HK]"); [reflexivity|].
        iIntros "HN". iApply ("HK" with "[] [HV HB HC HO HN]"); [iPureIntro; apply ft_nop_id|].
        unfold P. iFrame "#∗". }
    unfold P. iFrame "#∗".
    iIntros (ft Hft) "(#_ & #_ & HV & HB & HC & HO & HN)". iApply Hft.
    iApply wp_block_fupd_mono. iApply wp_block_nil.
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iIntros (rp) "Hret". iNext. iApply ("HQ" with "HV HB HC HO HN Hret").
  Qed.
End ContiguousAnnotation.

Definition stock_trail_size_call :=
  stock_vector_member_call stock_trail_const_this
    (stock_libcpp_vector_size_name stock_trail_vector_class) Tulong [] [].
Definition stock_trail_annotation_old_end :=
  Ebinop Badd stock_trail_data_call stock_trail_size_call stock_trail_const_int_pointer.
Definition stock_trail_annotation_new_end :=
  Ebinop Badd stock_trail_annotation_old_end (stock_trail_tx_count_arg) stock_trail_const_int_pointer.
Definition stock_trail_annotation_increase_ast :=
  Build_Method Tvoid stock_trail_vector_class QC [("__n", Tulong)]%pstring
    CC_C Ar_Definite exception_spec.NoThrow (Some (UserDefined (Sseq
      [Sexpr (stock_vector_member_call stock_trail_const_this stock_trail_annotation_storage_name Tvoid
        [stock_trail_annotation_pointer; stock_trail_annotation_pointer]
        [stock_trail_annotation_ptr stock_trail_annotation_old_end;
         stock_trail_annotation_ptr stock_trail_annotation_new_end])]))).

Lemma stock_trail_annotation_increase_in_tu :
  stock_propagation_tu.(symbols) !! stock_trail_tx_annotate_name = Some (Omethod stock_trail_annotation_increase_ast).
Proof. vm_compute. reflexivity. Qed.

Section IncreaseEndpoints.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_trail_add_const_ptr ρ base_expr offset_expr (base endpoint : ptr) offset (P : mpred) K :
    type_of base_expr = stock_trail_const_int_pointer ->
    type_of offset_expr = Tulong ->
    is_Some (size_of σ Tint) ->
    has_type_prop (Vint offset) Tulong ->
    endpoint = base .[ Tint ! offset ] ->
    (forall K_e, P ** (Forall ft, [| ft_nop stock_propagation_tu ft |] -* P -* K_e (Vptr base) ft)
      |-- wp_operand stock_propagation_tu ρ base_expr K_e) ->
    (forall K_e, P ** (Forall ft, [| ft_nop stock_propagation_tu ft |] -* P -* K_e (Vint offset) ft)
      |-- wp_operand stock_propagation_tu ρ offset_expr K_e) ->
    has_type (Vptr base) stock_trail_int_pointer ** valid_ptr endpoint ** P **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* P -* K (Vptr endpoint) ft)
    |-- wp_operand stock_propagation_tu ρ
      (Ebinop Badd base_expr offset_expr stock_trail_const_int_pointer) K.
  Proof.
    intros Hb Ho Hsize Hoffset Hend Hbase Hoff.
    iIntros "(#Hb & #Hend & HP & HK)".
    iAssert (eval_binop stock_propagation_tu Badd stock_trail_const_int_pointer Tulong
      stock_trail_const_int_pointer (Vptr base) (Vint offset) (Vptr endpoint)) as "Hadd".
    { rewrite -(eval_binop_erase_all stock_propagation_tu).
      iRight. iApply (eval_ptr_int_add stock_propagation_tu int_rank.Ilong Unsigned base endpoint offset Tint);
        [exact Hsize|exact Hend|].
      iFrame "Hb Hend". rewrite (has_type_nonptr (Vint offset) Tulong) //. }
    iApply wp_operand_binop; [reflexivity|]. iApply eval2_intro. iSplit.
    - iApply (Hbase with "[$HP HK Hadd]"). iIntros (ft Hft) "HP".
      iApply (Hoff with "[$HP HK Hadd]"). iIntros (ft' Hft') "HP".
      iExists (Vptr endpoint). iSplitL "Hadd".
      + rewrite Hb Ho. iFrame "Hadd".
      + iApply ("HK" with "[] HP"). iPureIntro. apply ft_nop_seq; assumption.
    - iApply (Hoff with "[$HP HK Hadd]"). iIntros (ft Hft) "HP".
      iApply (Hbase with "[$HP HK Hadd]"). iIntros (ft' Hft') "HP".
      iExists (Vptr endpoint). iSplitL "Hadd".
      + rewrite Hb Ho. iFrame "Hadd".
      + iApply ("HK" with "[] HP"). iPureIntro. apply ft_nop_seq; assumption.
  Qed.

  Definition stock_trail_annotation_extentR (vec buffer : ptr) qo qb qe size :=
    stock_libcpp_vector_extentR stock_trail_vector_class Tint vec buffer qo qb qe size.

  Lemma wp_stock_trail_annotation_old_end ρ (vec buffer : ptr) qo qb qe size K :
    _this ρ = vec -> is_Some (size_of σ Tint) -> 0 <= size <= 9223372036854775807 ->
    let End := buffer .[ Tint ! size ] in
    let P := stock_trail_annotation_extentR vec buffer qo qb qe size in
    denoteModule stock_propagation_tu ** reference_to stock_trail_to_address_type (_global stock_trail_to_address_name) **
    P ** (Forall ft, [| ft_nop stock_propagation_tu ft |] -* P -* K (Vptr End) ft)
    |-- wp_operand stock_propagation_tu ρ stock_trail_annotation_old_end K.
  Proof.
    intros Hthis Hsize Hbound End P. iIntros "(#Hmod & #Haddr & HP & HK)".
    iEval (unfold P, stock_trail_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR;
      rewrite _at_sep _at_offsetR) in "HP".
    iDestruct "HP" as "([HV HB] & HE)".
    iDestruct (observe (has_type (Vptr buffer) stock_trail_int_pointer) with "HB") as "#Hb".
    iDestruct (observe (has_type (Vptr End) stock_trail_int_pointer) with "HE") as "#He".
    iDestruct (has_type_ptr_valid with "He") as "#Hv".
    iAssert P with "[HV HB HE]" as "HP".
    { unfold P, stock_trail_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR.
      rewrite _at_sep _at_offsetR. iFrame. }
    set (Ready := (denoteModule stock_propagation_tu **
      reference_to stock_trail_to_address_type (_global stock_trail_to_address_name) ** P)%I).
    unfold stock_trail_annotation_old_end.
    iApply (wp_stock_trail_add_const_ptr _ stock_trail_data_call stock_trail_size_call
      buffer End size Ready with "[$Hb $Hv $Hmod $Haddr $HP HK]").
    - reflexivity.
    - reflexivity.
    - exact Hsize.
    - rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia.
    - reflexivity.
    - intros K_e. iIntros "((#Hmod & #Haddr & HV & HE) & HK)".
      iEval (unfold indexed_bufferR; rewrite _at_sep _at_offsetR) in "HV".
      iDestruct "HV" as "[HV Hbegin]".
      iApply (wp_stock_trail_data_call with "[$Hmod $Haddr $HV $Hbegin HE HK]"); [exact Hthis|].
      iIntros (ft Hft) "HV Hbegin".
      iApply ("HK" with "[%] [HV Hbegin HE]"); [exact Hft|].
      unfold Ready, P, stock_trail_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR.
      rewrite _at_sep _at_offsetR. iFrame "#∗".
    - intros K_e. iIntros "((#Hmod & #Haddr & HP) & HK)".
      iEval (unfold P, stock_trail_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR;
        rewrite _at_sep _at_offsetR) in "HP".
      iDestruct "HP" as "([HV HB] & HE)".
      iDestruct (structR_reference_to with "HV") as "#Href".
      iAssert P with "[HV HB HE]" as "HP".
      { unfold P, stock_trail_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR.
        rewrite _at_sep _at_offsetR. iFrame. }
      unfold stock_trail_size_call.
      iApply (wp_stock_vector_const_member_noargs_in stock_propagation_tu stock_trail_vector_class _ vec _ _
        (stock_libcpp_vector_size_ast stock_trail_vector_class Tint)
        Tulong (Vint size) P with "[$Hmod $Href $HP HK]").
      + reflexivity.
      + reflexivity.
      + exact stock_trail_size_in_tu.
      + reflexivity.
      + eexists; reflexivity.
      + reflexivity.
      + reflexivity.
      + reflexivity.
      + intros. apply wp_stock_trail_const_receiver, Hthis.
      + intros Q. apply (wp_stock_libcpp_vector_size_in stock_propagation_tu); [reflexivity|exact Hsize|exact Hbound].
      + iIntros (ft Hft) "HP". iApply ("HK" with "[%] [$Hmod $Haddr $HP]"). exact Hft.
    - iIntros (ft Hft) "(#_ & #_ & HP)". iApply ("HK" with "[%] HP"). exact Hft.
  Qed.

  Lemma wp_stock_trail_annotation_new_end ρ (vec buffer pn : ptr) qo qb qe qn size K :
    _this ρ = vec -> _local ρ "__n" = pn -> is_Some (size_of σ Tint) ->
    0 <= size <= 9223372036854775807 ->
    let Next := buffer .[ Tint ! (size + 1) ] in
    let P := stock_trail_annotation_extentR vec buffer qo qb qe size in
    let N := (pn |-> primR Tulong qn$m (Vint 1))%I in
    denoteModule stock_propagation_tu ** reference_to stock_trail_to_address_type (_global stock_trail_to_address_name) **
    valid_ptr Next ** P ** N **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* P -* N -* K (Vptr Next) ft)
    |-- wp_operand stock_propagation_tu ρ stock_trail_annotation_new_end K.
  Proof.
    intros Hthis Hlocal Hsize Hbound Next P N.
    iIntros "(#Hmod & #Haddr & #Hnext & HP & HN & HK)".
    iDestruct "HP" as "[HB HE]".
    iDestruct (observe (has_type (Vptr (buffer .[ Tint ! size ])) stock_trail_int_pointer)
      with "HE") as "#Hend".
    iDestruct (observe (has_type (Vint 1) Tulong) with "HN") as "#Hone".
    iAssert P with "[$HB $HE]" as "HP".
    set (Ready := (denoteModule stock_propagation_tu **
      reference_to stock_trail_to_address_type (_global stock_trail_to_address_name) ** P ** N)%I).
    unfold stock_trail_annotation_new_end.
    iApply (wp_stock_trail_add_const_ptr _ _ _ (buffer .[ Tint ! size ]) Next 1 Ready
      with "[$Hend $Hnext $Hmod $Haddr $HP $HN HK]").
    - reflexivity.
    - reflexivity.
    - exact Hsize.
    - rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia.
    - unfold Next. rewrite o_sub_sub. reflexivity.
    - intros K_e. iIntros "((#Hmod & #Haddr & HP & HN) & HK)".
      iApply (wp_stock_trail_annotation_old_end with "[$Hmod $Haddr $HP HN HK]");
        [exact Hthis|exact Hsize|exact Hbound|].
      iIntros (ft Hft) "HP". iApply ("HK" with "[%] [$Hmod $Haddr $HP $HN]"). exact Hft.
    - intros K_e. iIntros "((#Hmod & #Haddr & HP & HN) & HK)".
      unfold stock_trail_tx_count_arg. iApply wp_operand_cast_l2r_prim.
      iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_var.
      rewrite Hlocal. cbn [read_decl erase_qualifiers].
      iDestruct (observe (reference_to Tulong pn) with "HN") as "#Href".
      iSplitR; [iExact "Href"|]. iExists (Vint 1). iSplit.
      + iExists (cQp.mk false qn). iFrame "HN".
      + iApply ("HK" with "[] [$Hmod $Haddr $HP $HN]"). iPureIntro. apply ft_nop_id.
    - iIntros (ft Hft) "(#_ & #_ & HP & HN)". iApply ("HK" with "[%] HP HN"). exact Hft.
  Qed.
End IncreaseEndpoints.

Section IncreaseCall.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Definition stock_trail_increase_arg (next : bool) :=
    stock_trail_annotation_ptr (if next then stock_trail_annotation_new_end else stock_trail_annotation_old_end).

  Local Lemma wp_stock_trail_increase_arg ρ (vec buffer pn : ptr) qo qb qe qn size (next : bool) K :
    _this ρ = vec -> _local ρ "__n" = pn -> is_Some (size_of σ Tint) ->
    0 <= size <= 9223372036854775807 ->
    let End := buffer .[ Tint ! (if next then size + 1 else size) ] in
    let P := stock_trail_annotation_extentR vec buffer qo qb qe size in
    let N := (pn |-> primR Tulong qn$m (Vint 1))%I in
    denoteModule stock_propagation_tu ** reference_to stock_trail_to_address_type (_global stock_trail_to_address_name) **
    valid_ptr End ** P ** N **
    (Forall (pa : ptr) ft, [| ft_nop stock_propagation_tu ft |] -* P -* N -*
      pa |-> primR (erase_qualifiers stock_trail_annotation_pointer) 1$m (Vptr End) -* K pa ft)
    |-- call.wp_arg stock_propagation_tu ρ stock_trail_annotation_pointer (stock_trail_increase_arg next) K.
  Proof.
    intros Hthis Hlocal Hsize Hbound End P N. iIntros "(#Hmod & #Haddr & #Hv & HP & HN & HK)".
    iIntros (pa). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    unfold stock_trail_increase_arg, stock_trail_annotation_ptr. iApply wp_operand_cast_bitcast.
    destruct next; simpl.
    - iApply (wp_stock_trail_annotation_new_end with "[$Hmod $Haddr $Hv $HP $HN HK]");
        [exact Hthis|exact Hlocal|exact Hsize|exact Hbound|].
      iIntros (ft Hft) "HP HN".
      iSplitR; [iApply stock_trail_annotation_type; iExact "Hv"|].
      iIntros "Harg". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
      iApply ("HK" with "[%] HP HN Harg"). exact Hft.
    - iApply (wp_stock_trail_annotation_old_end with "[$Hmod $Haddr $HP HN HK]");
        [exact Hthis|exact Hsize|exact Hbound|].
      iIntros (ft Hft) "HP".
      iSplitR; [iApply stock_trail_annotation_type; iExact "Hv"|].
      iIntros "Harg". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
      iApply ("HK" with "[%] HP HN Harg"). exact Hft.
  Qed.

  Local Lemma wp_stock_trail_increase_args ρ (vec buffer pn : ptr) qo qb qe qn size K :
    _this ρ = vec -> _local ρ "__n" = pn -> is_Some (size_of σ Tint) ->
    0 <= size <= 9223372036854775807 ->
    let Old := buffer .[ Tint ! size ] in
    let Next := buffer .[ Tint ! (size + 1) ] in
    let P := stock_trail_annotation_extentR vec buffer qo qb qe size in
    let N := (pn |-> primR Tulong qn$m (Vint 1))%I in
    denoteModule stock_propagation_tu ** reference_to stock_trail_to_address_type (_global stock_trail_to_address_name) **
    valid_ptr Old ** valid_ptr Next ** P ** N **
    (Forall (pa pb : ptr) ft, [| ft_nop stock_propagation_tu ft |] -* P -* N -*
      pa |-> primR (erase_qualifiers stock_trail_annotation_pointer) 1$m (Vptr Old) -*
      pb |-> primR (erase_qualifiers stock_trail_annotation_pointer) 1$m (Vptr Next) -* K [pa; pb] ft)
    |-- WPE.nd_seqs' 2
      [call.wp_arg stock_propagation_tu ρ stock_trail_annotation_pointer (stock_trail_increase_arg false);
       call.wp_arg stock_propagation_tu ρ stock_trail_annotation_pointer (stock_trail_increase_arg true)] K.
  Proof.
    intros Hthis Hlocal Hsize Hbound Old Next P N.
    iIntros "(#Hmod & #Haddr & #Hold & #Hnext & HP & HN & HK)". simpl.
    iIntros (pre post argument Hargs).
    destruct pre as [|first [|second [|more ?]]]; inversion Hargs; subst post argument; simpl.
    - iApply (wp_stock_trail_increase_arg _ vec buffer pn qo qb qe qn size false
        with "[$Hmod $Haddr $Hold $HP $HN HK]"); [exact Hthis|exact Hlocal|exact Hsize|exact Hbound|].
      iIntros (pa ft Hft) "HP HN HA".
      iIntros (pre post argument Hrest).
      destruct pre as [|unused [|more ?]]; inversion Hrest; subst post argument; simpl.
      iApply (wp_stock_trail_increase_arg _ vec buffer pn qo qb qe qn size true
        with "[$Hmod $Haddr $Hnext $HP $HN HA HK]"); [exact Hthis|exact Hlocal|exact Hsize|exact Hbound|].
      iIntros (pb ft' Hft') "HP HN HB".
      iApply ("HK" with "[] HP HN HA HB"). iPureIntro. repeat apply ft_nop_seq; first [assumption|apply ft_nop_id].
    - iApply (wp_stock_trail_increase_arg _ vec buffer pn qo qb qe qn size true
        with "[$Hmod $Haddr $Hnext $HP $HN HK]"); [exact Hthis|exact Hlocal|exact Hsize|exact Hbound|].
      iIntros (pb ft Hft) "HP HN HB".
      iIntros (pre post argument Hrest).
      destruct pre as [|unused [|more ?]]; inversion Hrest; subst post argument; simpl.
      iApply (wp_stock_trail_increase_arg _ vec buffer pn qo qb qe qn size false
        with "[$Hmod $Haddr $Hold $HP $HN HB HK]"); [exact Hthis|exact Hlocal|exact Hsize|exact Hbound|].
      iIntros (pa ft' Hft') "HP HN HA".
      iApply ("HK" with "[] HP HN HA HB"). iPureIntro. repeat apply ft_nop_seq; first [assumption|apply ft_nop_id].
  Qed.

  Theorem wp_stock_trail_annotation_increase (vec buffer pn : ptr) qo qb qe qc qcap qn size cap
      (Q : ptr -> epred) :
    is_Some (size_of σ Tint) ->
    0 <= size <= 9223372036854775807 -> 0 <= cap <= 9223372036854775807 ->
    let Old := buffer .[ Tint ! size ] in
    let Next := buffer .[ Tint ! (size + 1) ] in
    let P := stock_trail_annotation_extentR vec buffer qo qb qe size in
    let C := stock_trail_capacityR vec (buffer .[ Tint ! cap ]) qc qcap in
    let N := (pn |-> primR Tulong qn$m (Vint 1))%I in
    denoteModule stock_propagation_tu **
    reference_to stock_trail_to_address_type (_global stock_trail_to_address_name) **
    reference_to stock_trail_annotation_leaf_type (_global stock_trail_annotation_leaf_name) **
    valid_ptr Old ** valid_ptr Next ** P ** C ** N **
    (Forall rp : ptr, P -* C -* N -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_propagation_tu stock_trail_annotation_increase_ast [vec; pn] Q.
  Proof.
    intros Hsize Hbound Hcap Old Next P C N.
    iIntros "(#Hmod & #Haddr & #Hleaf & #Hold & #Hnext & HP & HC & HN & HQ)".
    iEval (unfold P, stock_trail_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR;
      rewrite _at_sep _at_offsetR) in "HP".
    iDestruct "HP" as "([HV HB] & HE)".
    iDestruct (structR_reference_to with "HV") as "#Href".
    iAssert P with "[HV HB HE]" as "HP".
    { unfold P, stock_trail_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR.
      rewrite _at_sep _at_offsetR. iFrame. }
    iApply wp_method_intro. unfold stock_trail_annotation_increase_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard, stock_vector_member_call. cbn [valcat_of type_of].
    iApply wp_operand_member_call; [reflexivity|]. unfold wp_mcall.
    assert (Hver : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply (wp_stock_trail_const_receiver with "[$Href HP HC HN HQ]"); [reflexivity|].
    iSplitR; [done|].
    iApply (wp_stock_trail_increase_args with "[$Hmod $Haddr $Hold $Hnext $HP $HN HC HQ]");
      [reflexivity|reflexivity|exact Hsize|exact Hbound|].
    iIntros (pa pb ft Hft) "HP HN Ha Hb". unfold dispatch. iNext. unfold wp_mfptr.
    iDestruct (observe [| stock_propagation_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_trail_annotation_storage_in_tu with "Hmod") as "#Hmethod".
    iEval (unfold denoteSymbol; cbn [stock_trail_annotation_storage_ast m_body]; rewrite _at_as_Rep) in "Hmethod".
    iDestruct (method_at_ok stock_propagation_tu Hmodel stock_trail_annotation_storage_ast
      (_global stock_trail_annotation_storage_name) with "Hmethod") as "Hcall".
    iApply "Hcall".
    iEval (unfold P, stock_trail_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR;
      rewrite _at_sep _at_offsetR) in "HP".
    iDestruct "HP" as "([HV HB] & HE)".
    iApply (wp_stock_trail_annotation_storage vec buffer pa pb Old Next qo qb qc qcap 1 1 cap
      with "[$Hmod $Haddr $Hleaf $HV $HB $HC $Ha $Hb HE HN HQ]"); [exact Hsize|exact Hcap|].
    iIntros (rp) "HV HB HC Ha Hb Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_propagation_tu
        (zip_with (fun '(ty, _) p => (ty, p))
          [(stock_trail_annotation_pointer, stock_trail_increase_arg false);
           (stock_trail_annotation_pointer, stock_trail_increase_arg true)] [pa; pb])) =
      (FreeTemps.delete None stock_trail_annotation_pointer pb >*>
        (FreeTemps.delete None stock_trail_annotation_pointer pa >*> FreeTemps.id))%free) by reflexivity.
    rewrite Hdestroy -!interp_intro_seq -!interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Hb". iFrame "Hb".
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Ha". iFrame "Ha".
    iApply interp_intro_id. rewrite operand_receive.unlock. iExists Vvoid.
    iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    iApply (ft_nop_seq stock_propagation_tu _ _ Hft (ft_nop_id stock_propagation_tu)).
    iApply wp_block_fupd_mono. iApply wp_block_nil.
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iIntros (rv) "Hret". iNext. iApply ("HQ" with "[HV HB HE] HC HN Hret").
    unfold P, stock_trail_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR.
    rewrite _at_sep _at_offsetR. iFrame.
  Qed.
End IncreaseCall.

Section TransactionAnnotation.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_trail_annotation_symbols : mpred :=
    (reference_to stock_trail_to_address_type (_global stock_trail_to_address_name) **
     reference_to stock_trail_annotation_leaf_type (_global stock_trail_annotation_leaf_name))%I.

  Theorem wp_stock_trail_annotate_transaction ρ (tx vec buffer pn : ptr)
      qo qb qe qc qcap size cap (K : Kpred) :
    _this ρ = tx -> _local ρ "__n" = pn -> is_Some (size_of σ Tint) ->
    0 <= size <= 9223372036854775807 -> 0 <= cap <= 9223372036854775807 ->
    let P := stock_trail_annotation_extentR vec buffer qo qb qe size in
    let C := stock_trail_capacityR vec (buffer .[ Tint ! cap ]) qc qcap in
    let N := (pn |-> primR Tulong 1$m (Vint 1))%I in
    let T := (tx |-> structR stock_trail_tx_class 1$m)%I in
    let Ref := stock_trail_tx_vectorR tx vec 1 in
    denoteModule stock_propagation_tu ** stock_trail_annotation_symbols **
    valid_ptr (buffer .[ Tint ! (size + 1) ]) ** P ** C ** N ** T ** Ref **
    (P -* C -* N -* T -* Ref -* K Normal)
    |-- wp stock_propagation_tu ρ stock_trail_tx_annotate K.
  Proof.
    intros Hthis Hlocal Hsize Hsizebound Hcap P C N T Ref.
    iIntros "(#Hmod & #(Haddr & Hleaf) & #Hnext & HP & HC & HN & HT & HR & HK)".
    iEval (unfold P, stock_trail_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR;
      rewrite _at_sep _at_offsetR) in "HP".
    iDestruct "HP" as "([HV HB] & HE)".
    iDestruct (structR_reference_to with "HV") as "#Href".
    iDestruct (observe (has_type (Vptr (buffer .[ Tint ! size ])) stock_trail_int_pointer)
      with "HE") as "#Htype".
    iDestruct (has_type_ptr_valid with "Htype") as "#Hold".
    iAssert P with "[HV HB HE]" as "HP".
    { unfold P, stock_trail_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR.
      rewrite _at_sep _at_offsetR. iFrame. }
    unfold stock_trail_tx_annotate. iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of type_of].
    iApply wp_operand_member_call; [reflexivity|]. unfold wp_mcall.
    assert (Hver : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    cbn [read_arrow]. iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_cast_noop.
    iApply wp_glval_lval; [reflexivity|]. unfold stock_trail_tx_vector, stock_trail_tx_this.
    iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_propagation_tu ρ stock_trail_tx_class tx 1 false
      with "[$HT HR HP HC HN HK]"); [exact Hthis|].
    iIntros "HT". cbn [read_decl erase_qualifiers].
    iExists vec. iSplit; [iExists (cQp.mk false 1); iFrame "HR"|].
    iSplitR; [rewrite (reference_to_erase (Tconst (Tnamed stock_trail_vector_class)) vec); iExact "Href"|].
    unfold wp.WPE.Mmap. cbn.
    iIntros (pre post argument Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post argument; simpl.
    iIntros (pa). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_trail_tx_read_count with "[$HN HT HR HP HC HK]"); [exact Hlocal|].
    iIntros "HN Ha". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Ha".
    unfold dispatch. iNext. unfold wp_mfptr.
    iDestruct (observe [| stock_propagation_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_trail_annotation_increase_in_tu with "Hmod") as "#Hmethod".
    iEval (unfold denoteSymbol; cbn [stock_trail_annotation_increase_ast m_body]; rewrite _at_as_Rep) in "Hmethod".
    iDestruct (method_at_ok stock_propagation_tu Hmodel stock_trail_annotation_increase_ast (_global stock_trail_tx_annotate_name)
      with "Hmethod") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_trail_annotation_increase vec buffer pa qo qb qe qc qcap 1 size cap
      with "[$Hmod $Haddr $Hleaf $Hold $Hnext $HP $HC $Ha HN HT HR HK]");
      [exact Hsize|exact Hsizebound|exact Hcap|].
    iIntros (rp) "HP HC Ha Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_propagation_tu
        (zip_with (fun '(ty, _) p => (ty, p)) [(Tulong, stock_trail_tx_count_arg)] [pa])) =
      (FreeTemps.delete None Tulong pa >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Ha". iFrame "Ha". iApply interp_intro_id.
    rewrite operand_receive.unlock. iExists Vvoid.
    iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    assert (Htrivial : is_trivially_destructible stock_propagation_tu Tulong = true) by reflexivity.
    rewrite Htrivial.
    iApply (ft_nop_seq _ _ _
      (ft_nop_seq _ _ _ (ft_nop_id stock_propagation_tu) (ft_nop_id stock_propagation_tu))
      (ft_nop_id stock_propagation_tu)).
    iApply ("HK" with "HP HC HN HT HR").
  Qed.
End TransactionAnnotation.

Section AnnotatedAssignment.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_trail_annotation_headerR (vec buffer : ptr) qb :=
    (stock_trail_beginR vec buffer qb **
     reference_to stock_trail_annotation_leaf_type (_global stock_trail_annotation_leaf_name))%I.

  Local Lemma stock_trail_annotation_contract_from_header (tx vec arg buffer src : ptr)
      qo qb qc qcap literal index cap :
    is_Some (size_of σ Tint) -> 0 <= index < cap -> cap <= 9223372036854775807 ->
    let Slot := buffer .[ Tint ! index ] in
    let CapField := (stock_trail_capacity_address vec ,, _field (Field stock_trail_capacity_class (field_name.Id "__cap_"))
      |-> primR stock_trail_int_pointer qcap$m (Vptr (buffer .[ Tint ! cap ])))%I in
    stock_trail_tx_annotation_contract tx vec buffer qo index
      (stock_trail_append_frameR vec arg Slot src qc 1 literal **
       (CapField ** stock_trail_annotation_headerR vec buffer qb))%I.
  Proof.
    intros Hsize Hbounds Hcap Slot CapField ρ K pv pn Hthis Hv Hn. cbn zeta.
    iIntros "(#Hmod & HV & HE & Hpv & HN & (HT & HR & HP & HL) &
      ((#Hsymbols & HC & #Halloc & Harg & Hsrc & Hblock & Halign) & (Hcap & HB & #Hleaf)) & HK)".
    iDestruct "Hsymbols" as "(_ & #Htraits & #Haddr & #Hforward)".
    iDestruct (observe (has_type (Vptr (buffer .[ Tint ! (index + 1) ])) stock_trail_int_pointer)
      with "HL") as "#Hnext_type".
    iDestruct (has_type_ptr_valid with "Hnext_type") as "#Hnext".
    iApply (wp_stock_trail_annotate_transaction ρ tx vec buffer pn qo qb 1 qc qcap index cap K
      with "[$Hmod $Haddr $Hleaf $Hnext $HN $HT $HR HV HE HB HC Hcap Hpv HP HL Harg Hsrc Hblock Halign HK]");
      [exact Hthis|exact Hn|exact Hsize|lia|lia|].
    iSplitL "HV HE HB".
    { unfold stock_trail_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR.
      rewrite _at_sep _at_offsetR. iFrame. }
    iSplitL "HC Hcap"; [iFrame|].
    iIntros "(HB & HE) (HC & Hcap) HN HT HR".
    iEval (unfold indexed_bufferR; rewrite _at_sep _at_offsetR) in "HB".
    iDestruct "HB" as "[HV HB]".
    iApply ("HK" with "HV HE Hpv HN [$HT $HR $HP $HL] [HB HC Hcap Harg Hsrc Hblock Halign]").
    unfold stock_trail_append_frameR, stock_trail_construct_symbols, stock_trail_annotation_headerR.
    iFrame "#∗".
  Qed.

  Theorem wp_stock_assignment_trail_spare_annotated_in tu ρ (solver plit buffer : ptr)
      qo qv qb qc qcap literal index cap (K : Kpred) :
    sub_module stock_propagation_tu tu ->
    _this ρ = solver -> _local ρ "lit" = plit ->
    size_of σ Tint = Some 4%N -> align_of Tint = Some 4%N ->
    0 <= index < cap -> cap <= 9223372036854775807 ->
    let vec := stock_trail_vector_address solver in
    let Slot := buffer .[ Tint ! index ] in
    let Next := buffer .[ Tint ! (index + 1) ] in
    let Cap := buffer .[ Tint ! cap ] in
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let V := (vec |-> structR stock_trail_vector_class qv$m)%I in
    let Lit := (plit |-> primR Tint 1$m (Vint literal))%I in
    let C := stock_trail_capacityR vec Cap qc qcap in
    let Allocator := reference_to (Tnamed stock_trail_allocator_class) (stock_trail_allocator_ptr vec) in
    let Header := stock_trail_annotation_headerR vec buffer qb in
    Slot <> nullptr ->
    denoteModule stock_propagation_tu ** O ** V ** Lit ** ptr_ord_comparable Slot Cap N.ltb true **
    stock_trail_endR vec Slot 1 ** C ** stock_trail_construct_symbols ** Allocator **
    Slot |-> blockR 4 1$m ** Slot |-> alignedR 4 ** valid_ptr Next ** Header **
    (O -* Lit -* (V ** stock_trail_endR vec Next 1 ** C ** Allocator ** Header **
      (Exists object, stock_trail_constructedR Slot object literal)) -*
      wp_block tu ρ (skipn 26 stock_assign_body) K)
    |-- wp_block tu ρ (skipn 25 stock_assign_body) K.
  Proof.
    intros Hsub Hthis Hlit Hsize Halign Hbounds Hcap vec Slot Next Cap O V Lit C Allocator Header Hnonnull.
    iIntros "(#Hmod & HO & HV & HLit & #Hcompare & HE & HC & #Hsymbols & #Halloc & Hblock & Halign & #Hnext & HB & HK)".
    iApply (wp_stock_assignment_trail_spare_in tu ρ solver plit Cap buffer qo qv qc qcap literal index Header K
      with "[HO HV HLit HE HC Hblock Halign HB HK]");
      [exact Hsub|exact Hthis|exact Hlit|exact Hsize|exact Halign|exact Hnonnull| |].
    - intros pa tx. apply stock_trail_annotation_contract_from_header;
        [rewrite Hsize; eexists; reflexivity|exact Hbounds|exact Hcap].
    - iSplitR; [iExact "Hmod"|]. iFrame "HO HV HLit HE HC".
      iSplitR; [iExact "Hcompare"|].
      iSplitL "Hblock Halign HB".
      { iFrame "#∗". }
      iExact "HK".
  Qed.
  Theorem wp_stock_assignment_trail_spare_annotated ρ (solver plit buffer : ptr)
      qo qv qb qc qcap literal index cap (K : Kpred) :
    _this ρ = solver -> _local ρ "lit" = plit ->
    size_of σ Tint = Some 4%N -> align_of Tint = Some 4%N ->
    0 <= index < cap -> cap <= 9223372036854775807 ->
    let vec := stock_trail_vector_address solver in
    let Slot := buffer .[ Tint ! index ] in
    let Next := buffer .[ Tint ! (index + 1) ] in
    let Cap := buffer .[ Tint ! cap ] in
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let V := (vec |-> structR stock_trail_vector_class qv$m)%I in
    let Lit := (plit |-> primR Tint 1$m (Vint literal))%I in
    let C := stock_trail_capacityR vec Cap qc qcap in
    let Allocator := reference_to (Tnamed stock_trail_allocator_class) (stock_trail_allocator_ptr vec) in
    let Header := stock_trail_annotation_headerR vec buffer qb in
    Slot <> nullptr ->
    denoteModule stock_propagation_tu ** O ** V ** Lit ** ptr_ord_comparable Slot Cap N.ltb true **
    stock_trail_endR vec Slot 1 ** C ** stock_trail_construct_symbols ** Allocator **
    Slot |-> blockR 4 1$m ** Slot |-> alignedR 4 ** valid_ptr Next ** Header **
    (O -* Lit -* (V ** stock_trail_endR vec Next 1 ** C ** Allocator ** Header **
      (Exists object, stock_trail_constructedR Slot object literal)) -*
      wp_block stock_propagation_tu ρ (skipn 26 stock_assign_body) K)
    |-- wp_block stock_propagation_tu ρ (skipn 25 stock_assign_body) K.
  Proof. apply wp_stock_assignment_trail_spare_annotated_in. reflexivity. Qed.
End AnnotatedAssignment.

Definition stock_trail_growth_annotation_call old_mid new_mid :=
  stock_vector_member_call stock_trail_const_this stock_trail_annotation_storage_name Tvoid
    [stock_trail_annotation_pointer; stock_trail_annotation_pointer] [old_mid; new_mid].
Definition stock_trail_annotation_delete_name : obj_name :=
  Nscoped stock_trail_vector_class (Nfunction function_qualifiers.Nc "__annotate_delete" []).
Definition stock_trail_annotation_new_name : obj_name :=
  Nscoped stock_trail_vector_class (Nfunction function_qualifiers.Nc "__annotate_new" [Tulong]).
Definition stock_trail_annotation_current_size :=
  Ecast Cl2r (Evar "__current_size" Tulong).
Definition stock_trail_annotation_current_end :=
  stock_trail_annotation_ptr
    (Ebinop Badd stock_trail_data_call stock_trail_annotation_current_size stock_trail_const_int_pointer).
Definition stock_trail_annotation_delete_ast :=
  Build_Method Tvoid stock_trail_vector_class QC [] CC_C Ar_Definite exception_spec.NoThrow
    (Some (UserDefined (Sseq [Sexpr (stock_trail_growth_annotation_call
      (stock_trail_annotation_ptr stock_trail_annotation_old_end) stock_trail_annotation_limit)]))).
Definition stock_trail_annotation_new_ast :=
  Build_Method Tvoid stock_trail_vector_class QC [("__current_size", Tulong)]%pstring
    CC_C Ar_Definite exception_spec.NoThrow
    (Some (UserDefined (Sseq [Sexpr (stock_trail_growth_annotation_call
      stock_trail_annotation_limit stock_trail_annotation_current_end)]))).

Lemma stock_trail_annotation_delete_in_tu :
  stock_propagation_tu.(symbols) !! stock_trail_annotation_delete_name =
    Some (Omethod stock_trail_annotation_delete_ast).
Proof. vm_compute. reflexivity. Qed.

Lemma stock_trail_annotation_new_in_tu :
  stock_propagation_tu.(symbols) !! stock_trail_annotation_new_name =
    Some (Omethod stock_trail_annotation_new_ast).
Proof. vm_compute. reflexivity. Qed.

Section GrowthAnnotation.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Definition stock_trail_growth_annotation_eval ρ (P : mpred) (expr : Expr) (target : ptr) :=
    forall K, P ** (Forall ft, [| ft_nop stock_propagation_tu ft |] -* P -* K (Vptr target) ft)
    |-- wp_operand stock_propagation_tu ρ expr K.

  Local Definition stock_trail_growth_annotation_slot (slot target : ptr) :=
    (slot |-> primR (erase_qualifiers stock_trail_annotation_pointer) 1$m (Vptr target))%I.

  Local Lemma wp_stock_trail_growth_annotation_arg ρ (P : mpred) expr (target : ptr) K :
    stock_trail_growth_annotation_eval ρ P expr target ->
    P ** (Forall (slot : ptr) ft, [| ft_nop stock_propagation_tu ft |] -* P -*
      stock_trail_growth_annotation_slot slot target -* K slot ft)
    |-- call.wp_arg stock_propagation_tu ρ stock_trail_annotation_pointer expr K.
  Proof.
    intros Heval. iIntros "[HP HK]". iIntros (slot).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (Heval with "[$HP HK]"). iIntros (ft Hft) "HP Hslot".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hslot".
    iApply ("HK" with "[%] HP Hslot"). exact Hft.
  Qed.

  Local Lemma wp_stock_trail_growth_annotation_args ρ (P : mpred) old_expr new_expr (old_mid new_mid : ptr) K :
    stock_trail_growth_annotation_eval ρ P old_expr old_mid ->
    stock_trail_growth_annotation_eval ρ P new_expr new_mid ->
    P ** (Forall (pa pb : ptr) ft, [| ft_nop stock_propagation_tu ft |] -* P -*
      stock_trail_growth_annotation_slot pa old_mid -* stock_trail_growth_annotation_slot pb new_mid -* K [pa; pb] ft)
    |-- WPE.nd_seqs' 2
      [call.wp_arg stock_propagation_tu ρ stock_trail_annotation_pointer old_expr;
       call.wp_arg stock_propagation_tu ρ stock_trail_annotation_pointer new_expr] K.
  Proof.
    intros Hold Hnew. iIntros "[HP HK]". simpl.
    iIntros (pre post argument Hargs).
    destruct pre as [|first [|second [|more ?]]]; inversion Hargs; subst post argument; simpl.
    - iApply (wp_stock_trail_growth_annotation_arg ρ P old_expr old_mid with "[$HP HK]"); [exact Hold|].
      iIntros (pa ft Hft) "HP Ha". iIntros (pre post argument Hrest).
      destruct pre as [|unused [|more ?]]; inversion Hrest; subst post argument; simpl.
      iApply (wp_stock_trail_growth_annotation_arg ρ P new_expr new_mid with "[$HP Ha HK]"); [exact Hnew|].
      iIntros (pb ft' Hft') "HP Hb".
      iApply ("HK" with "[] HP Ha Hb"). iPureIntro. repeat apply ft_nop_seq; first [assumption|apply ft_nop_id].
    - iApply (wp_stock_trail_growth_annotation_arg ρ P new_expr new_mid with "[$HP HK]"); [exact Hnew|].
      iIntros (pb ft Hft) "HP Hb". iIntros (pre post argument Hrest).
      destruct pre as [|unused [|more ?]]; inversion Hrest; subst post argument; simpl.
      iApply (wp_stock_trail_growth_annotation_arg ρ P old_expr old_mid with "[$HP Hb HK]"); [exact Hold|].
      iIntros (pa ft' Hft') "HP Ha".
      iApply ("HK" with "[] HP Ha Hb"). iPureIntro. repeat apply ft_nop_seq; first [assumption|apply ft_nop_id].
  Qed.

  Local Lemma wp_stock_trail_growth_annotation_call ρ (vec buffer : ptr) qo qb qc qe cap
      old_expr new_expr (old_mid new_mid : ptr) (P : mpred) K :
    _this ρ = vec ->
    is_Some (size_of σ Tint) -> 0 <= cap <= 9223372036854775807 ->
    let V := (vec |-> structR stock_trail_vector_class qo$m)%I in
    let B := stock_trail_beginR vec buffer qb in
    let C := stock_trail_capacityR vec (buffer .[ Tint ! cap ]) qc qe in
    stock_trail_growth_annotation_eval ρ (V ** B ** C ** P) old_expr old_mid ->
    stock_trail_growth_annotation_eval ρ (V ** B ** C ** P) new_expr new_mid ->
    denoteModule stock_propagation_tu ** stock_trail_annotation_symbols **
    V ** B ** C ** P **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* V -* B -* C -* P -* K Vvoid ft)
    |-- wp_operand stock_propagation_tu ρ (stock_trail_growth_annotation_call old_expr new_expr) K.
  Proof.
    intros Hthis Hsize Hcap V B C Hold Hnew.
    iIntros "(#Hmod & [#Haddr #Hleaf] & HV & HB & HC & HP & HK)".
    iDestruct (structR_reference_to with "HV") as "#Href".
    unfold stock_trail_growth_annotation_call, stock_vector_member_call.
    iApply wp_operand_member_call; [reflexivity|]. unfold wp_mcall.
    assert (Hver : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply (wp_stock_trail_const_receiver with "[$Href HV HB HC HP HK]"); [exact Hthis|].
    iSplitR; [done|].
    iApply (wp_stock_trail_growth_annotation_args ρ (V ** B ** C ** P)%I old_expr new_expr old_mid new_mid
      with "[$HV $HB $HC $HP HK]"); [exact Hold|exact Hnew|].
    iIntros (pa pb ft Hft) "(HV & HB & HC & HP) Ha Hb". unfold dispatch. iNext. unfold wp_mfptr.
    iDestruct (observe [| stock_propagation_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_trail_annotation_storage_in_tu with "Hmod") as "#Hmethod".
    iEval (unfold denoteSymbol; cbn [stock_trail_annotation_storage_ast m_body]; rewrite _at_as_Rep) in "Hmethod".
    iDestruct (method_at_ok stock_propagation_tu Hmodel stock_trail_annotation_storage_ast
      (_global stock_trail_annotation_storage_name) with "Hmethod") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_trail_annotation_storage vec buffer pa pb old_mid new_mid qo qb qc qe 1 1 cap
      with "[$Hmod $Haddr $Hleaf $HV $HB $HC $Ha $Hb HP HK]"); [exact Hsize|exact Hcap|].
    iIntros (rp) "HV HB HC Ha Hb Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_propagation_tu
        (zip_with (fun '(ty, _) p => (ty, p))
          [(stock_trail_annotation_pointer, old_expr); (stock_trail_annotation_pointer, new_expr)] [pa; pb])) =
      (FreeTemps.delete None stock_trail_annotation_pointer pb >*>
        (FreeTemps.delete None stock_trail_annotation_pointer pa >*> FreeTemps.id))%free) by reflexivity.
    rewrite Hdestroy -!interp_intro_seq -!interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (unfold stock_trail_growth_annotation_slot; rewrite primR_anyR) in "Hb". iFrame "Hb".
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (unfold stock_trail_growth_annotation_slot; rewrite primR_anyR) in "Ha". iFrame "Ha".
    iApply interp_intro_id. rewrite operand_receive.unlock. iExists Vvoid.
    iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    iApply ("HK" with "[] HV HB HC HP").
    iPureIntro. apply ft_nop_seq; [exact Hft|apply ft_nop_id].
  Qed.

  Local Lemma wp_stock_trail_annotation_current_end ρ (vec buffer pn : ptr) qo qb qn size K :
    _this ρ = vec -> _local ρ "__current_size" = pn ->
    is_Some (size_of σ Tint) -> 0 <= size <= 9223372036854775807 ->
    let End := buffer .[ Tint ! size ] in
    let V := (vec |-> structR stock_trail_vector_class qo$m)%I in
    let B := stock_trail_beginR vec buffer qb in
    let N := (pn |-> primR Tulong qn$m (Vint size))%I in
    denoteModule stock_propagation_tu **
    reference_to stock_trail_to_address_type (_global stock_trail_to_address_name) **
    valid_ptr End ** V ** B ** N **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* V -* B -* N -* K (Vptr End) ft)
    |-- wp_operand stock_propagation_tu ρ stock_trail_annotation_current_end K.
  Proof.
    intros Hthis Hlocal Hsize Hbound End V B N.
    iIntros "(#Hmod & #Haddr & #Hv & HV & HB & HN & HK)".
    iDestruct (observe (has_type (Vptr buffer) stock_trail_int_pointer) with "HB") as "#Hb".
    set (Ready := (denoteModule stock_propagation_tu **
      reference_to stock_trail_to_address_type (_global stock_trail_to_address_name) ** V ** B ** N)%I).
    unfold stock_trail_annotation_current_end, stock_trail_annotation_ptr.
    iApply wp_operand_cast_bitcast.
    iApply (wp_stock_trail_add_const_ptr _ stock_trail_data_call stock_trail_annotation_current_size
      buffer End size Ready with "[$Hb $Hv $Hmod $Haddr $HV $HB $HN HK]").
    - reflexivity.
    - reflexivity.
    - exact Hsize.
    - rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia.
    - reflexivity.
    - intros K_e. iIntros "((#Hmod & #Haddr & HV & HB & HN) & HK)".
      iApply (wp_stock_trail_data_call with "[$Hmod $Haddr $HV $HB HN HK]"); [exact Hthis|].
      iIntros (ft Hft) "HV HB".
      iApply ("HK" with "[%] [$Hmod $Haddr $HV $HB $HN]"). exact Hft.
    - intros K_e. iIntros "((#Hmod & #Haddr & HV & HB & HN) & HK)".
      unfold stock_trail_annotation_current_size. iApply wp_operand_cast_l2r_prim.
      iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_var.
      rewrite Hlocal. cbn [read_decl erase_qualifiers].
      iDestruct (observe (reference_to Tulong pn) with "HN") as "#Href".
      iSplitR; [iExact "Href"|]. iExists (Vint size). iSplit.
      + iExists (cQp.mk false qn). iFrame "HN".
      + iApply ("HK" with "[] [$Hmod $Haddr $HV $HB $HN]"). iPureIntro. apply ft_nop_id.
    - iIntros (ft Hft) "(#_ & #_ & HV & HB & HN)".
      iSplitR; [iApply stock_trail_annotation_type; iExact "Hv"|].
      iApply ("HK" with "[%] HV HB HN"). exact Hft.
  Qed.

  Theorem wp_stock_trail_annotation_delete (vec buffer : ptr) qo qb qe qc qcap size cap
      (Q : ptr -> epred) :
    is_Some (size_of σ Tint) ->
    0 <= size <= 9223372036854775807 -> 0 <= cap <= 9223372036854775807 ->
    let Extent := stock_trail_annotation_extentR vec buffer qo qb qe size in
    let C := stock_trail_capacityR vec (buffer .[ Tint ! cap ]) qc qcap in
    denoteModule stock_propagation_tu ** stock_trail_annotation_symbols ** Extent ** C **
    (Forall rp : ptr, Extent -* C -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_propagation_tu stock_trail_annotation_delete_ast [vec] Q.
  Proof.
    intros Hsize Hbound Hcap Extent C. iIntros "(#Hmod & [#Haddr #Hleaf] & HV & HC & HQ)".
    iEval (unfold Extent, stock_trail_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR;
      rewrite _at_sep _at_offsetR) in "HV".
    iDestruct "HV" as "([HV HB] & HE)".
    set (End := (vec ,, @o_field σ (Field stock_trail_vector_class (field_name.Id "__end_")) |->
      primR stock_trail_int_pointer qe$m (Vptr (buffer .[ Tint ! size ])))%I).
    set (Resources := (denoteModule stock_propagation_tu **
      reference_to stock_trail_to_address_type (_global stock_trail_to_address_name) ** End)%I).
    iAssert Resources with "[$Hmod $Haddr $HE]" as "HP".
    iApply wp_method_intro. unfold stock_trail_annotation_delete_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard. cbn [type_of valcat_of].
    iApply (wp_stock_trail_growth_annotation_call _ vec buffer qo qb qc qcap cap _ _
      (buffer .[ Tint ! size ]) (buffer .[ Tint ! cap ]) Resources
      with "[$HV $HB $HC HP HQ]"); [reflexivity|exact Hsize|exact Hcap| | |].
    - intros K. iIntros "((HV & HB & HC & #Hmod & #Haddr & HE) & HK)".
      unfold stock_trail_annotation_ptr. iApply wp_operand_cast_bitcast.
      iAssert Extent with "[HV HB HE]" as "HP".
      { unfold Extent, stock_trail_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR.
        rewrite _at_sep _at_offsetR. iFrame. }
      iApply (wp_stock_trail_annotation_old_end with "[$Hmod $Haddr $HP HC HK]");
        [reflexivity|exact Hsize|exact Hbound|].
      iIntros (ft Hft) "HP".
      iEval (unfold Extent, stock_trail_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR;
        rewrite _at_sep _at_offsetR) in "HP".
      iDestruct "HP" as "([HV HB] & HE)".
      iDestruct (observe (has_type (Vptr (buffer .[ Tint ! size ])) stock_trail_int_pointer)
        with "HE") as "#Hend".
      iSplitR; [iApply stock_trail_annotation_type; iApply has_type_ptr_valid; iExact "Hend"|].
      iApply ("HK" with "[%] [$HV $HB $HC $Hmod $Haddr $HE]"). exact Hft.
    - intros K. iIntros "((HV & HB & HC & #Hmod & #Haddr & HE) & HK)".
      iApply (wp_stock_trail_annotation_limit with "[$Hmod $Haddr $HV $HB $HC HE HK]");
        [reflexivity|exact Hsize|exact Hcap|].
      iIntros (ft Hft) "HV HB HC".
      iApply ("HK" with "[%] [$HV $HB $HC $Hmod $Haddr $HE]"). exact Hft.
    - iSplitR "HP HQ"; [iExact "Hmod"|].
      iSplitR "HP HQ"; [iSplit; [iExact "Haddr"|iExact "Hleaf"]|].
      iSplitL "HP"; [iExact "HP"|].
      iIntros (ft Hft) "HV HB HC (_ & _ & HE)". iApply Hft.
      iApply wp_block_fupd_mono. iApply wp_block_nil.
      rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
      iIntros (rp) "Hret". iNext. iApply ("HQ" with "[HV HB HE] HC Hret").
      unfold Extent, stock_trail_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR.
      rewrite _at_sep _at_offsetR. iFrame.
  Qed.

  Theorem wp_stock_trail_annotation_new (vec buffer pn : ptr) qo qb qc qcap qn size cap
      (Q : ptr -> epred) :
    is_Some (size_of σ Tint) ->
    0 <= size <= 9223372036854775807 -> 0 <= cap <= 9223372036854775807 ->
    let V := (vec |-> structR stock_trail_vector_class qo$m)%I in
    let B := stock_trail_beginR vec buffer qb in
    let C := stock_trail_capacityR vec (buffer .[ Tint ! cap ]) qc qcap in
    let N := (pn |-> primR Tulong qn$m (Vint size))%I in
    denoteModule stock_propagation_tu ** stock_trail_annotation_symbols **
    valid_ptr (buffer .[ Tint ! size ]) ** V ** B ** C ** N **
    (Forall rp : ptr, V -* B -* C -* N -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_propagation_tu stock_trail_annotation_new_ast [vec; pn] Q.
  Proof.
    intros Hsize Hbound Hcap V B C N. iIntros "(#Hmod & [#Haddr #Hleaf] & #Hv & HV & HB & HC & HN & HQ)".
    set (Resources := (denoteModule stock_propagation_tu **
      reference_to stock_trail_to_address_type (_global stock_trail_to_address_name) **
      valid_ptr (buffer .[ Tint ! size ]) ** N)%I).
    iAssert Resources with "[$Hmod $Haddr $Hv $HN]" as "HP".
    iApply wp_method_intro. unfold stock_trail_annotation_new_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard. cbn [type_of valcat_of].
    iApply (wp_stock_trail_growth_annotation_call _ vec buffer qo qb qc qcap cap _ _
      (buffer .[ Tint ! cap ]) (buffer .[ Tint ! size ]) Resources
      with "[$HV $HB $HC HP HQ]"); [reflexivity|exact Hsize|exact Hcap| | |].
    - intros K. iIntros "((HV & HB & HC & #Hmod & #Haddr & #Hv & HN) & HK)".
      iApply (wp_stock_trail_annotation_limit with "[$Hmod $Haddr $HV $HB $HC HN HK]");
        [reflexivity|exact Hsize|exact Hcap|].
      iIntros (ft Hft) "HV HB HC". iApply ("HK" with "[%] [$HV $HB $HC $Hmod $Haddr $Hv $HN]"). exact Hft.
    - intros K. iIntros "((HV & HB & HC & #Hmod & #Haddr & #Hv & HN) & HK)".
      iApply (wp_stock_trail_annotation_current_end with "[$Hmod $Haddr $Hv $HV $HB $HN HC HK]");
        [reflexivity|reflexivity|exact Hsize|exact Hbound|].
      iIntros (ft Hft) "HV HB HN". iApply ("HK" with "[%] [$HV $HB $HC $Hmod $Haddr $Hv $HN]"). exact Hft.
    - iSplitR "HP HQ"; [iExact "Hmod"|].
      iSplitR "HP HQ"; [iSplit; [iExact "Haddr"|iExact "Hleaf"]|].
      iSplitL "HP"; [iExact "HP"|].
      iIntros (ft Hft) "HV HB HC (_ & _ & _ & HN)". iApply Hft.
      iApply wp_block_fupd_mono. iApply wp_block_nil.
      rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
      iIntros (rp) "Hret". iNext. iApply ("HQ" with "HV HB HC HN Hret").
  Qed.
End GrowthAnnotation.
