From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From skylabs.lang.cpp.logic Require Import builtins.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockTrailDecisionProof
  StockLevelMoveProof StockControlConstructProof.

Open Scope Z_scope.

Definition stock_trail_forward_name : obj_name :=
  Ninst (Nscoped "std::__1"%cpp_name (Nfunction function_qualifiers.N "forward"
    [stock_trail_const_int_ref])) [Atype stock_trail_const_int_ref].
Definition stock_trail_forward_type := Tfunction
  (@FunctionType type CC_C Ar_Definite stock_trail_const_int_ref [stock_trail_const_int_ref]).
Definition stock_trail_forward :=
  Ecall (Ecast (Cbuiltin2fun (Tptr stock_trail_forward_type))
    (Eglobal stock_trail_forward_name stock_trail_forward_type))
    [Evar "__args" stock_trail_const_int_ref].
Definition stock_trail_forward_ast :=
  Build_Func stock_trail_const_int_ref [("__t"%pstring, stock_trail_const_int_ref)]
    CC_C Ar_Definite exception_spec.NoThrow (Some (Builtin "forward")).

Lemma stock_trail_forward_in_tu :
  stock_propagation_tu.(symbols) !! stock_trail_forward_name = Some (Ofunction stock_trail_forward_ast).
Proof. vm_compute. reflexivity. Qed.

Definition stock_trail_allocator_class :=
  Ninst "std::__1::allocator"%cpp_name [Atype Tint].
Definition stock_trail_allocator_construct_name :=
  Ninst (Nscoped stock_trail_allocator_class (Nfunction function_qualifiers.N "construct"
    [stock_trail_int_pointer; stock_trail_const_int_ref]))
    [Atype Tint; Apack [Atype stock_trail_const_int_ref]].
Definition stock_trail_storage_expr :=
  Eexplicit_cast cast_style.c stock_level_storage_pointer
    (Ecast (Cnoop stock_level_storage_pointer)
      (Ecast (Cbitcast stock_level_storage_pointer)
        (Ecast Cl2r (Evar "__p" stock_trail_int_pointer)))).
Definition stock_trail_placement_initializer := Ecast Cl2r stock_trail_forward.
Definition stock_trail_placement_new :=
  Enew (stock_level_placement_new_name,
    Tfunction (@FunctionType type CC_C Ar_Definite stock_level_storage_pointer
      [Tulong; stock_level_storage_pointer]))
    [stock_trail_storage_expr] new_form.NonAllocating Tint None
    (Some stock_trail_placement_initializer).
Definition stock_trail_allocator_construct_ast :=
  Build_Method Tvoid stock_trail_allocator_class QM
    [("__p", stock_trail_int_pointer); ("__args", stock_trail_const_int_ref)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq [Sexpr stock_trail_placement_new]))).

Lemma stock_trail_allocator_construct_in_tu :
  stock_propagation_tu.(symbols) !! stock_trail_allocator_construct_name =
    Some (Omethod stock_trail_allocator_construct_ast).
Proof. vm_compute. reflexivity. Qed.

Lemma stock_trail_placement_operator_in_tu :
  stock_propagation_tu.(symbols) !! stock_level_placement_new_name = Some (Ofunction stock_placement_operator_ast).
Proof. vm_compute. reflexivity. Qed.

Section TrailForward.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_trail_forward_func (arg src : ptr) (Q : ptr -> epred) :
    stock_trail_argR arg src **
    (Forall rp : ptr, stock_trail_argR arg src -* stock_trail_argR rp src -* Q rp)
    |-- wp_func stock_propagation_tu stock_trail_forward_ast [arg] Q.
  Proof.
    iIntros "[HA HQ]". iApply wp_func_intro. unfold stock_trail_forward_ast. cbn.
    iApply wp_builtin_func_intro. cbn [read_args].
    iExists (Vref src). iSplit.
    - iExists (cQp.mk false 1). iFrame "HA".
    - iApply wp_forward; [right; reflexivity|].
      iIntros (rp) "HR". iApply ("HQ" with "HA HR").
  Qed.

  Lemma wp_stock_trail_forward ρ (arg src : ptr) K :
    _local ρ "__args" = arg ->
    let F := reference_to stock_trail_forward_type (_global stock_trail_forward_name) in
    denoteModule stock_propagation_tu ** F ** stock_trail_argR arg src **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* stock_trail_argR arg src -* K src ft)
    |-- wp_lval stock_propagation_tu ρ stock_trail_forward K.
  Proof.
    intros Hlocal F. iIntros "(#Hmod & #Hfn & HA & HK)".
    unfold stock_trail_forward. iApply wp_lval_call.
    unfold wp_call. iIntros "%Hmodel".
    cbn [stock_trail_forward_type]. unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_builtin2fun_cpp. iApply wp_lval_global.
    cbn [read_decl erase_qualifiers]. iSplitR.
    { rewrite -(reference_to_erase stock_trail_forward_type). iExact "Hfn". }
    iExists (_global stock_trail_forward_name). iSplitR; [done|].
    iIntros (pre post argument Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post argument; simpl.
    iIntros (pa). iApply wp_initialize_intro. cbn [qual_norm].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_var.
    rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iExists src. iSplit; [iExists (cQp.mk false 1); iFrame "HA"|].
    iIntros "Harg". iNext.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_trail_forward_in_tu with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_trail_forward_ast f_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok stock_propagation_tu Hmodel stock_trail_forward_ast
      (_global stock_trail_forward_name) with "Hcode") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_trail_forward_func with "[$Harg HA HK]").
    iIntros (rp) "Harg HR".
    rewrite -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (unfold stock_trail_argR; rewrite primR_anyR) in "Harg". iFrame "Harg".
    iApply interp_intro_id.
    iExists src. iFrame "HR".
    iApply ("HK" with "[] HA"). iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Theorem wp_stock_trail_placement_initializer ρ (dst arg src : ptr) q literal K :
    _local ρ "__args" = arg ->
    let F := reference_to stock_trail_forward_type (_global stock_trail_forward_name) in
    let L := (src |-> primR Tint q$m (Vint literal))%I in
    let D := (dst |-> primR Tint 1$m (Vint literal))%I in
    denoteModule stock_propagation_tu ** F ** stock_trail_argR arg src ** L **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* stock_trail_argR arg src -* L -* D -* K ft)
    |-- wp_initialize stock_propagation_tu ρ Tint dst stock_trail_placement_initializer K.
  Proof.
    intros Hlocal F L D. iIntros "(#Hmod & #Hfn & HA & HL & HK)".
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    unfold stock_trail_placement_initializer. iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_trail_forward with "[$Hmod $Hfn $HA HL HK]"); [exact Hlocal|].
    iIntros (ft Hft) "HA". iExists (Vint literal). iSplit.
    - iExists (cQp.mk false q). iFrame "HL".
    - iIntros "HD". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HD".
      iApply ("HK" with "[] HA HL HD"). done.
  Qed.
End TrailForward.

Section TrailPlacement.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_trail_placement_storage_arg ρ (arg storage : ptr) q K :
    _local ρ "__p" = arg ->
    let A := (arg |-> primR stock_trail_int_pointer q$m (Vptr storage))%I in
    A ** (Forall pa : ptr, A -* pa |-> primR stock_level_storage_pointer 1$m (Vptr storage) -* K pa FreeTemps.id)
    |-- call.wp_arg stock_propagation_tu ρ stock_level_storage_pointer stock_trail_storage_expr K.
  Proof.
    intros Hlocal A. iIntros "[HA HK]". iIntros (pa).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    unfold stock_trail_storage_expr. iApply wp_operand_explicit_cast.
    iApply wp_operand_cast_noop. iApply wp_operand_cast_bitcast.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_var. rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to stock_trail_int_pointer arg) with "HA") as "#Href".
    iDestruct (observe (has_type (Vptr storage) stock_trail_int_pointer) with "HA") as "#Htype".
    iDestruct (has_type_ptr_valid with "Htype") as "#Hvalid".
    iAssert (has_type (Vptr storage) stock_level_storage_pointer) as "#Hvoid".
    { unfold stock_level_storage_pointer. rewrite has_type_ptr'. iFrame "Hvalid".
      iPureIntro. exists 1%N. split; [apply align_of_void|apply aligned_ptr_min]. }
    iSplitR; [iExact "Href"|]. iExists (Vptr storage). iSplit.
    - iExists (cQp.mk false q). iFrame "HA".
    - iFrame "Hvoid". iIntros "HP".
      iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HP".
      iApply ("HK" with "HA HP").
  Qed.

  Local Lemma wp_stock_trail_placement_size_arg ρ K :
    (Forall pn : ptr, pn |-> primR Tulong 1$m (Vint 4) -* K pn FreeTemps.id)
    |-- call.wp_arg stock_propagation_tu ρ Tulong (Eint 4 Tulong) K.
  Proof.
    iIntros "HK". iIntros (pn).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply wp_operand_int. iSplit.
    - iPureIntro. rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia.
    - iIntros "HN". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HN".
      iApply ("HK" with "HN").
  Qed.

  Local Lemma wp_stock_trail_placement_args ρ (arg storage : ptr) q K :
    _local ρ "__p" = arg ->
    let A := (arg |-> primR stock_trail_int_pointer q$m (Vptr storage))%I in
    A ** (Forall (pn pa : ptr) ft, [| ft_nop stock_propagation_tu ft |] -* A -*
      pn |-> primR Tulong 1$m (Vint 4) -* pa |-> primR stock_level_storage_pointer 1$m (Vptr storage) -*
      K [pn; pa] ft)
    |-- WPE.nd_seqs' 2
      [call.wp_arg stock_propagation_tu ρ Tulong (Eint 4 Tulong);
       call.wp_arg stock_propagation_tu ρ stock_level_storage_pointer stock_trail_storage_expr] K.
  Proof.
    intros Hlocal A. iIntros "[HA HK]". simpl.
    iIntros (pre post arg_expr Hargs).
    destruct pre as [|first [|second [|more ?]]]; inversion Hargs; subst post arg_expr; simpl.
    - iApply wp_stock_trail_placement_size_arg. iIntros (pn) "HN".
      iIntros (pre post arg_expr Hrest).
      destruct pre as [|next [|extra ?]]; inversion Hrest; subst post arg_expr; simpl.
      iApply (wp_stock_trail_placement_storage_arg with "[$HA HN HK]"); [exact Hlocal|].
      iIntros (pa) "HA HP". iApply ("HK" with "[] HA HN HP").
      iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
    - iApply (wp_stock_trail_placement_storage_arg with "[$HA HK]"); [exact Hlocal|].
      iIntros (pa) "HA HP".
      iIntros (pre post arg_expr Hrest).
      destruct pre as [|next [|extra ?]]; inversion Hrest; subst post arg_expr; simpl.
      iApply wp_stock_trail_placement_size_arg. iIntros (pn) "HN".
      iApply ("HK" with "[] HA HN HP").
      iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.
  Theorem wp_stock_trail_placement_new ρ (pstore arg storage src : ptr) qstore q literal K :
    _local ρ "__p" = pstore -> _local ρ "__args" = arg ->
    size_of σ Tint = Some 4%N -> align_of Tint = Some 4%N -> storage <> nullptr ->
    let F := reference_to stock_trail_forward_type (_global stock_trail_forward_name) in
    let Store := (pstore |-> primR stock_trail_int_pointer qstore$m (Vptr storage))%I in
    let Source := (src |-> primR Tint q$m (Vint literal))%I in
    denoteModule stock_propagation_tu ** F ** Store ** stock_trail_argR arg src ** Source **
    storage |-> blockR 4 1$m ** storage |-> alignedR 4 **
    (Forall (object : ptr) ft, [| ft_nop stock_propagation_tu ft |] -* Store -*
      stock_trail_argR arg src -* Source -* object |-> primR Tint 1$m (Vint literal) -*
      provides_storage storage object Tint -*
      object |-> new_token.R 1 (new_token.mk Tint storage 0) -* K (Vptr object) ft)
    |-- wp_operand stock_propagation_tu ρ stock_trail_placement_new K.
  Proof.
    intros Hstore Harg Hsize Halign Hnonzero F Store Source.
    iIntros "(#Hmod & #Hfn & HS & HA & Hsrc & Hblock & Halign & HK)".
    iDestruct (observe [| stock_propagation_tu ⊧ σ |] with "Hmod") as %Hmodel.
    unfold stock_trail_placement_new. iApply wp_operand_non_allocating_new; [reflexivity|].
    iExists (4%N), (4%N). iSplitR; [done|]. iSplitR; [done|].
    unfold wp_args. cbn.
    iApply (wp_stock_trail_placement_args with "[$HS HA Hsrc Hblock Halign HK]"); [exact Hstore|].
    iIntros (pn pa ft Hft) "HS HN HP".
    iExists storage. iSplit.
    - iExists pn, pa. iSplitR; [done|]. iFrame "HP".
    - iNext.
      iDestruct (denoteModule_denoteSymbol _ _ _ stock_trail_placement_operator_in_tu with "Hmod") as "#Hcode".
      iEval (unfold denoteSymbol; cbn [stock_placement_operator_ast f_body]; rewrite _at_as_Rep) in "Hcode".
      iDestruct (code_at_ok stock_propagation_tu Hmodel stock_placement_operator_ast
        (_global stock_level_placement_new_name) with "Hcode") as "Hcall".
      iApply "Hcall".
      iApply (wp_stock_placement_operator with "[$HP HS HA Hsrc HN Hblock Halign HK]").
      iIntros (ret) "HP Hret".
      rewrite -!interp_intro_seq -!interp_intro_delete.
      iApply anyR_destroy_val_val; [reflexivity|].
      iEval (rewrite primR_anyR) in "HP". iFrame "HP".
      iApply anyR_destroy_val_val; [reflexivity|].
      iEval (rewrite primR_anyR) in "HN". iFrame "HN".
      iApply interp_intro_id.
      iFrame "Hret Hblock Halign". iSplitR; [done|].
      iIntros (object) "Hprovenance".
      unfold wp_opt_initialize. simpl.
      iApply (wp_stock_trail_placement_initializer ρ object arg src q literal
        with "[$Hmod $Hfn $HA $Hsrc HS Hprovenance HK]"); [exact Harg|].
      iIntros (ft' Hft') "HA Hsrc HD Htoken".
      iApply ("HK" with "[] HS HA Hsrc HD Hprovenance Htoken").
      iPureIntro. apply ft_nop_seq; assumption.
  Qed.
  Theorem wp_stock_trail_allocator_construct (allocator pstore arg storage src : ptr)
      qstore q literal (Q : ptr -> epred) :
    size_of σ Tint = Some 4%N -> align_of Tint = Some 4%N -> storage <> nullptr ->
    let F := reference_to stock_trail_forward_type (_global stock_trail_forward_name) in
    let Store := (pstore |-> primR stock_trail_int_pointer qstore$m (Vptr storage))%I in
    let Source := (src |-> primR Tint q$m (Vint literal))%I in
    denoteModule stock_propagation_tu ** F ** Store ** stock_trail_argR arg src ** Source **
    storage |-> blockR 4 1$m ** storage |-> alignedR 4 **
    (Forall (object rp : ptr), Store -* stock_trail_argR arg src -* Source -*
      object |-> primR Tint 1$m (Vint literal) -* provides_storage storage object Tint -*
      object |-> new_token.R 1 (new_token.mk Tint storage 0) -*
      rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_propagation_tu stock_trail_allocator_construct_ast [allocator; pstore; arg] Q.
  Proof.
    intros Hsize Halign Hnonzero F Store Source.
    iIntros "(#Hmod & #Hfn & HS & HA & Hsrc & Hblock & Halign & HQ)".
    iApply wp_method_intro. unfold stock_trail_allocator_construct_ast. cbn. iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [HS HA Hsrc Hblock Halign HQ]");
      [iIntros (rt); iApply Kmeth_to_Kcleanup|].
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of is_bf_glvalue].
    iApply (wp_stock_trail_placement_new with "[$Hmod $Hfn $HS $HA $Hsrc $Hblock $Halign HQ]");
      [reflexivity|reflexivity|exact Hsize|exact Halign|exact Hnonzero|].
    iIntros (object ft Hft) "HS HA Hsrc HD Hprovenance Htoken".
    iApply Hft. cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono. iApply wp_block_nil.
    iApply (Kmeth_void_normal Q
      (Store ** stock_trail_argR arg src ** Source ** object |-> primR Tint 1$m (Vint literal) **
       provides_storage storage object Tint ** object |-> new_token.R 1 (new_token.mk Tint storage 0))%I).
    iFrame "HS HA Hsrc HD Hprovenance Htoken".
    iIntros (rp) "(HS & HA & Hsrc & HD & Hprovenance & Htoken) Hret".
    iApply ("HQ" with "HS HA Hsrc HD Hprovenance Htoken Hret").
  Qed.
End TrailPlacement.

Definition stock_trail_allocator_ref := Tref (Tnamed stock_trail_allocator_class).
Definition stock_trail_traits_class :=
  Ninst "std::__1::allocator_traits"%cpp_name [Atype (Tnamed stock_trail_allocator_class)].
Definition stock_trail_traits_construct_name :=
  Ninst (Nscoped stock_trail_traits_class (Nfunction function_qualifiers.N "construct"
    [stock_trail_allocator_ref; stock_trail_int_pointer; stock_trail_const_int_ref]))
    [Atype Tint; Apack [Atype stock_trail_const_int_ref]; Avalue (Eint 0 Tint)].
Definition stock_trail_traits_storage := Ecast Cl2r (Evar "__p" stock_trail_int_pointer).
Definition stock_trail_traits_construct_call :=
  Emember_call false (inl (stock_trail_allocator_construct_name, Direct,
    Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [stock_trail_int_pointer; stock_trail_const_int_ref])))
    (Evar "__a" stock_trail_allocator_ref) [stock_trail_traits_storage; stock_trail_forward].
Definition stock_trail_traits_construct_ast :=
  Build_Func Tvoid [("__a", stock_trail_allocator_ref); ("__p", stock_trail_int_pointer);
      ("__args", stock_trail_const_int_ref)]%pstring CC_C Ar_Definite exception_spec.MayThrow
    (Some (Impl (Sseq [Sexpr stock_trail_traits_construct_call]))).

Lemma stock_trail_traits_construct_in_tu :
  stock_propagation_tu.(symbols) !! stock_trail_traits_construct_name = Some (Ofunction stock_trail_traits_construct_ast).
Proof. vm_compute. reflexivity. Qed.

Section TraitsConstruct.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_trail_traits_storage_arg ρ (arg storage : ptr) q K :
    _local ρ "__p" = arg ->
    let P := (arg |-> primR stock_trail_int_pointer q$m (Vptr storage))%I in
    P ** (Forall pa : ptr, P -* pa |-> primR stock_trail_int_pointer 1$m (Vptr storage) -* K pa FreeTemps.id)
    |-- call.wp_arg stock_propagation_tu ρ stock_trail_int_pointer stock_trail_traits_storage K.
  Proof.
    intros Hlocal P. iIntros "[HP HK]". iIntros (pa).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    unfold stock_trail_traits_storage.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_var. rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to stock_trail_int_pointer arg) with "HP") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vptr storage). iSplit.
    - iExists (cQp.mk false q). iFrame "HP".
    - iIntros "HA". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HA".
      iApply ("HK" with "HP HA").
  Qed.

  Local Lemma wp_stock_trail_traits_source_arg ρ (arg src : ptr) K :
    _local ρ "__args" = arg ->
    let A := stock_trail_argR arg src in
    denoteModule stock_propagation_tu **
    reference_to stock_trail_forward_type (_global stock_trail_forward_name) ** A **
    (Forall (pa : ptr) ft, [| ft_nop stock_propagation_tu ft |] -* A -*
      pa |-> primR (Tref Tint) 1$m (Vref src) -* K pa ft)
    |-- call.wp_arg stock_propagation_tu ρ stock_trail_const_int_ref stock_trail_forward K.
  Proof.
    intros Hlocal A. iIntros "(#Hmod & #Hfn & HA & HK)". iIntros (pa).
    iApply wp_initialize_intro. cbn [qual_norm].
    iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_trail_forward with "[$Hmod $Hfn $HA HK]"); [exact Hlocal|].
    iIntros (ft Hft) "HA Harg".
    iApply ("HK" with "[] HA Harg"). iPureIntro.
    exact Hft.
  Qed.

  Local Lemma wp_stock_trail_traits_args ρ (pstore psource storage src : ptr) qstore K :
    _local ρ "__p" = pstore -> _local ρ "__args" = psource ->
    let P := (pstore |-> primR stock_trail_int_pointer qstore$m (Vptr storage))%I in
    let A := stock_trail_argR psource src in
    denoteModule stock_propagation_tu **
    reference_to stock_trail_forward_type (_global stock_trail_forward_name) ** P ** A **
    (Forall (pp pa : ptr) ft, [| ft_nop stock_propagation_tu ft |] -* P -* A -*
      pp |-> primR stock_trail_int_pointer 1$m (Vptr storage) -*
      pa |-> primR (Tref Tint) 1$m (Vref src) -* K [pp; pa] ft)
    |-- WPE.nd_seqs' 2
      [call.wp_arg stock_propagation_tu ρ stock_trail_int_pointer stock_trail_traits_storage;
       call.wp_arg stock_propagation_tu ρ stock_trail_const_int_ref stock_trail_forward] K.
  Proof.
    intros Hstore Hsource P A. iIntros "(#Hmod & #Hfn & HP & HA & HK)". simpl.
    iIntros (pre post arg Hargs).
    destruct pre as [|first [|second [|more ?]]]; inversion Hargs; subst post arg; simpl.
    - iApply (wp_stock_trail_traits_storage_arg with "[$HP HA HK]"); [exact Hstore|].
      iIntros (pp) "HP Hstore".
      iIntros (pre post arg Hrest).
      destruct pre as [|next [|extra ?]]; inversion Hrest; subst post arg; simpl.
      iApply (wp_stock_trail_traits_source_arg with "[$Hmod $Hfn $HA HP Hstore HK]"); [exact Hsource|].
      iIntros (pa ft Hft) "HA Harg".
      iApply ("HK" with "[] HP HA Hstore Harg").
      iPureIntro. repeat apply ft_nop_seq; first [exact Hft|apply ft_nop_id].
    - iApply (wp_stock_trail_traits_source_arg with "[$Hmod $Hfn $HA HP HK]"); [exact Hsource|].
      iIntros (pa ft Hft) "HA Harg".
      iIntros (pre post arg Hrest).
      destruct pre as [|next [|extra ?]]; inversion Hrest; subst post arg; simpl.
      iApply (wp_stock_trail_traits_storage_arg with "[$HP HA Harg HK]"); [exact Hstore|].
      iIntros (pp) "HP Hstore".
      iApply ("HK" with "[] HP HA Hstore Harg").
      iPureIntro. repeat apply ft_nop_seq; first [exact Hft|apply ft_nop_id].
  Qed.

  Theorem wp_stock_trail_traits_construct (pref pstore psource allocator storage src : ptr)
      qref qstore q literal (Q : ptr -> epred) :
    size_of σ Tint = Some 4%N ->
    align_of Tint = Some 4%N ->
    storage <> nullptr ->
    let F := reference_to stock_trail_forward_type (_global stock_trail_forward_name) in
    let Ref := (pref |-> primR stock_trail_allocator_ref qref$m (Vref allocator))%I in
    let Store := (pstore |-> primR stock_trail_int_pointer qstore$m (Vptr storage))%I in
    let Arg := stock_trail_argR psource src in
    let Source := (src |-> primR Tint q$m (Vint literal))%I in
    let Dest object := (object |-> primR Tint 1$m (Vint literal))%I in
    denoteModule stock_propagation_tu ** F ** Ref ** Store ** Arg ** Source **
    storage |-> blockR 4 1$m ** storage |-> alignedR 4 **
    (Forall (object rp : ptr), Ref -* Store -* Arg -* Source -* Dest object -*
      provides_storage storage object Tint -*
      object |-> new_token.R 1 (new_token.mk Tint storage 0) -*
      rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_func stock_propagation_tu stock_trail_traits_construct_ast [pref; pstore; psource] Q.
  Proof.
    intros Hsize Halign Hnonzero F Ref Store Arg Source Dest.
    iIntros "(#Hmod & #Hfn & HR & HS & HA & Hsrc & Hblock & Halign & HQ)".
    iApply wp_func_intro. unfold stock_trail_traits_construct_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard, stock_trail_traits_construct_call. cbn [valcat_of type_of is_value_type].
    iApply wp_operand_member_call; [reflexivity|]. unfold wp_mcall.
    assert (Hver : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    cbn [read_arrow]. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_var. cbn [_local read_decl].
    iExists allocator. iSplit; [iExists (cQp.mk false qref); iFrame "HR"|].
    iApply (wp_stock_trail_traits_args with "[$Hmod $Hfn $HS $HA HR Hsrc Hblock Halign HQ]");
      [reflexivity|reflexivity|].
    iIntros (pp pa ft Hft) "HS HA Hpp Hpa". unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_propagation_tu stock_trail_allocator_construct_name
      stock_trail_allocator_construct_ast stock_trail_allocator_class Tvoid
      [stock_trail_int_pointer; stock_trail_const_int_ref] [allocator; pp; pa]
      with "[$Hmod HR HS HA Hpp Hpa Hsrc Hblock Halign HQ]");
      [exact stock_trail_allocator_construct_in_tu|reflexivity|eexists; reflexivity|].
    iApply (wp_stock_trail_allocator_construct allocator pp pa storage src 1 q literal
      with "[$Hmod $Hfn $Hpp $Hpa $Hsrc $Hblock $Halign HR HS HA HQ]");
      [exact Hsize|exact Halign|exact Hnonzero|].
    iIntros (object rp) "Hpp Hpa Hsrc HD Hprovenance Htoken Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_propagation_tu
        (zip_with (fun '(ty, _) p => (ty, p))
          [(stock_trail_int_pointer, stock_trail_traits_storage); (stock_trail_const_int_ref, stock_trail_forward)]
          [pp; pa])) =
      (FreeTemps.delete None stock_trail_const_int_ref pa >*>
        (FreeTemps.delete None stock_trail_int_pointer pp >*> FreeTemps.id))%free) by reflexivity.
    rewrite Hdestroy -!interp_intro_seq -!interp_intro_delete.
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (unfold stock_trail_argR; rewrite primR_anyR) in "Hpa". iFrame "Hpa".
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Hpp". iFrame "Hpp".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists Vvoid. iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    iApply (ft_nop_seq stock_propagation_tu _ _ Hft (ft_nop_id stock_propagation_tu)).
    iApply wp_block_fupd_mono. iApply wp_block_nil.
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iIntros (rv) "Hret". iNext. iApply ("HQ" with "HR HS HA Hsrc HD Hprovenance Htoken Hret").
  Qed.
End TraitsConstruct.

Definition stock_trail_tx_class : globname :=
  Nscoped stock_trail_vector_class (Nid "_ConstructTransaction").
Definition stock_trail_tx_type := Tnamed stock_trail_tx_class.
Definition stock_trail_tx_variable := Evar "__tx" stock_trail_tx_type.
Definition stock_trail_tx_position (arrow : bool) (base : Expr) :=
  Emember arrow base (field_name.Id "__pos_") false stock_trail_int_pointer.
Definition stock_trail_spare_helper_name : obj_name :=
  Ninst (Nscoped stock_trail_vector_class
    (Nfunction function_qualifiers.N "__emplace_back_assume_capacity" [stock_trail_const_int_ref]))
    [Apack [Atype stock_trail_const_int_ref]].
Definition stock_trail_tx_helper_body :=
  match stock_propagation_tu.(symbols) !! stock_trail_spare_helper_name with
  | Some (Omethod method) =>
    match method.(m_body) with
    | Some (UserDefined (Sseq body)) => body
    | _ => []
    end
  | _ => []
  end.
Definition stock_trail_tx_construct_entry := nth 2 stock_trail_tx_helper_body Sskip.
Definition stock_trail_tx_advance :=
  Sexpr (Epreinc (stock_trail_tx_position false stock_trail_tx_variable) stock_trail_int_pointer).

Lemma stock_trail_tx_construct_tail_in_tu :
  skipn 2 stock_trail_tx_helper_body = [stock_trail_tx_construct_entry; stock_trail_tx_advance].
Proof. vm_compute. reflexivity. Qed.

Definition stock_trail_to_address_name : obj_name :=
  Ninst (Nscoped "std::__1"%cpp_name
    (Nfunction function_qualifiers.N "__to_address" [stock_trail_int_pointer]))
    [Atype Tint].
Definition stock_trail_to_address_result := Ecast Cl2r (Evar "__p" stock_trail_int_pointer).
Definition stock_trail_to_address_ast :=
  Build_Func stock_trail_int_pointer [("__p", stock_trail_int_pointer)]%pstring
    CC_C Ar_Definite exception_spec.NoThrow
    (Some (Impl (Sseq [Sdecl []; Sreturn (Some stock_trail_to_address_result)]))).

Lemma stock_trail_to_address_in_tu :
  stock_propagation_tu.(symbols) !! stock_trail_to_address_name = Some (Ofunction stock_trail_to_address_ast).
Proof. vm_compute. reflexivity. Qed.

Section TrailAddress.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_trail_skip_decl ρ ss K :
    wp_block stock_propagation_tu ρ ss K |-- wp_block stock_propagation_tu ρ (Sdecl [] :: ss) K.
  Proof.
    iIntros "HK". rewrite (wp_block_unfold stock_propagation_tu ρ (Sdecl [] :: ss) K) wp_decls_eq /=.
    iModIntro. iIntros "!>". iNext.
    iModIntro. iApply (wp_block_frame with "[] HK").
    iIntros (rt) "HK". destruct rt; rewrite /Kfree /Kfree_inner /=;
      iApply (ft_nop_id stock_propagation_tu); iExact "HK".
  Qed.

  Local Lemma wp_stock_trail_to_address_result ρ (pa address : ptr) q K :
    _local ρ "__p" = pa ->
    let A := (pa |-> primR stock_trail_int_pointer q$m (Vptr address))%I in
    A ** (A -* K (Vptr address) FreeTemps.id)
    |-- wp_operand stock_propagation_tu ρ stock_trail_to_address_result K.
  Proof.
    intros Hlocal A. iIntros "[HA HK]". unfold stock_trail_to_address_result.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_var. rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to stock_trail_int_pointer pa) with "HA") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vptr address). iSplit.
    - iExists (cQp.mk false q). iFrame "HA".
    - iApply ("HK" with "HA").
  Qed.

  Lemma wp_stock_trail_to_address (pa address : ptr) q (Q : ptr -> epred) :
    let A := (pa |-> primR stock_trail_int_pointer q$m (Vptr address))%I in
    A ** (Forall rp : ptr, A -* rp |-> primR stock_trail_int_pointer 1$m (Vptr address) -* Q rp)
    |-- wp_func stock_propagation_tu stock_trail_to_address_ast [pa] Q.
  Proof.
    intros A. iIntros "[HA HQ]".
    iApply wp_func_intro. unfold stock_trail_to_address_ast. cbn. iNext. iApply wp_seq.
    iApply wp_stock_trail_skip_decl.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_trail_to_address_result with "[$HA HQ]"); [reflexivity|].
    iIntros "HA HR". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HR".
    iApply (ft_nop_id stock_propagation_tu). iNext.
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. cbn. iNext. iApply ("HQ" with "HA HR").
  Qed.
End TrailAddress.

Definition stock_trail_allocator :=
  Emember false stock_trail_cap_record (field_name.Id "__alloc_") false (Tnamed stock_trail_allocator_class).
Definition stock_trail_storage_read :=
  Ecast Cl2r (stock_trail_tx_position false stock_trail_tx_variable).
Definition stock_trail_to_address_type :=
  Tfunction (@FunctionType type CC_C Ar_Definite stock_trail_int_pointer [stock_trail_int_pointer]).
Definition stock_trail_address_call expr :=
  Ecall (Ecast Cfun2ptr (Eglobal stock_trail_to_address_name stock_trail_to_address_type)) [expr].
Definition stock_trail_storage_address := stock_trail_address_call stock_trail_storage_read.
Definition stock_trail_traits_construct_type :=
  Tfunction (@FunctionType type CC_C Ar_Definite Tvoid
    [stock_trail_allocator_ref; stock_trail_int_pointer; stock_trail_const_int_ref]).
Definition stock_trail_construct_call :=
  Ecall (Ecast Cfun2ptr (Eglobal stock_trail_traits_construct_name stock_trail_traits_construct_type))
    [stock_trail_allocator; stock_trail_storage_address; stock_trail_forward].

Lemma stock_trail_construct_call_in_tu :
  stock_trail_tx_construct_entry = Sexpr stock_trail_construct_call.
Proof. vm_compute. reflexivity. Qed.

Section SlotAndAllocator.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_trail_tx_positionR (tx position : ptr) q :=
    (tx ,, _field (Field stock_trail_tx_class (field_name.Id "__pos_"))
      |-> primR stock_trail_int_pointer q$m (Vptr position))%I.

  Definition stock_trail_allocator_ptr (vec : ptr) :=
    stock_trail_capacity_address vec ,, _field (Field stock_trail_capacity_class (field_name.Id "__alloc_")).
  Definition stock_trail_allocatorR (vec : ptr) qo qc :=
    (vec |-> structR stock_trail_vector_class qo$m **
     stock_trail_capacity_address vec |-> structR stock_trail_capacity_class qc$m **
     reference_to (Tnamed stock_trail_allocator_class) (stock_trail_allocator_ptr vec))%I.

  Lemma wp_stock_trail_allocator ρ (vec : ptr) qo qc K :
    _this ρ = vec ->
    stock_trail_allocatorR vec qo qc **
    (stock_trail_allocatorR vec qo qc -* K (stock_trail_allocator_ptr vec) FreeTemps.id)
    |-- wp_lval stock_propagation_tu ρ stock_trail_allocator K.
  Proof.
    intros Hthis. iIntros "((HO & HC & #Ha) & HK)".
    unfold stock_trail_allocator, stock_trail_cap_record, stock_trail_vector_this.
    iApply wp_lval_member; [reflexivity|].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_propagation_tu ρ stock_trail_vector_class vec qo false
      with "[$HO HC HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers].
    iDestruct (structR_reference_to with "HC") as "#Hcap".
    iSplitR; [iExact "Hcap"|]. iSplitR; [iExact "Ha"|].
    iApply ("HK" with "[$HO $HC $Ha]").
  Qed.

  Local Lemma wp_stock_trail_storage_read ρ (tx storage : ptr) qt qp K :
    _local ρ "__tx" = tx ->
    let T := (tx |-> structR stock_trail_tx_class qt$m)%I in
    let P := stock_trail_tx_positionR tx storage qp in
    T ** P ** (T -* P -* K (Vptr storage) FreeTemps.id)
    |-- wp_operand stock_propagation_tu ρ stock_trail_storage_read K.
  Proof.
    intros Hlocal T P. iIntros "(HT & HP & HK)".
    unfold stock_trail_storage_read, stock_trail_tx_position, stock_trail_tx_variable.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_member; [reflexivity|].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_var.
    rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (structR_reference_to with "HT") as "#Htx".
    iDestruct (observe (reference_to stock_trail_int_pointer _) with "HP") as "#Hpos".
    iSplitR; [iExact "Htx"|]. iSplitR; [iExact "Hpos"|]. iExists (Vptr storage). iSplit.
    - iExists (cQp.mk false qp). iFrame "HP".
    - iApply ("HK" with "HT HP").
  Qed.

  Lemma wp_stock_trail_address_call ρ expr (storage : ptr) (P : mpred) K :
    (forall Ke, P ** (P -* Ke (Vptr storage) FreeTemps.id)
      |-- wp_operand stock_propagation_tu ρ expr Ke) ->
    denoteModule stock_propagation_tu **
    reference_to stock_trail_to_address_type (_global stock_trail_to_address_name) ** P **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* P -* K (Vptr storage) ft)
    |-- wp_operand stock_propagation_tu ρ (stock_trail_address_call expr) K.
  Proof.
    intros Hread. iIntros "(#Hmod & #Hfn & HP & HK)".
    unfold stock_trail_address_call. iApply wp_operand_call.
    unfold wp_call. iIntros "%Hmodel". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_fun2ptr_cpp. iApply wp_lval_global.
    cbn [read_decl erase_qualifiers]. iSplitR; [iExact "Hfn"|].
    iExists (_global stock_trail_to_address_name). iSplitR; [done|].
    iIntros (pre post argument Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post argument; simpl.
    iIntros (pa). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (Hread with "[$HP HK]").
    iIntros "HP Harg". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
    iNext.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_trail_to_address_in_tu with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_trail_to_address_ast f_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok stock_propagation_tu Hmodel stock_trail_to_address_ast
      (_global stock_trail_to_address_name) with "Hcode") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_trail_to_address with "[$Harg HP HK]").
    iIntros (rp) "Harg Hret".
    rewrite -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Harg". iFrame "Harg".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists (Vptr storage). iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hret". iFrame "Hret".
    iApply ("HK" with "[] HP"). iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Lemma wp_stock_trail_storage_address ρ (tx storage : ptr) qt qp K :
    _local ρ "__tx" = tx ->
    let T := (tx |-> structR stock_trail_tx_class qt$m)%I in
    let P := stock_trail_tx_positionR tx storage qp in
    denoteModule stock_propagation_tu **
    reference_to stock_trail_to_address_type (_global stock_trail_to_address_name) ** T ** P **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* T -* P -* K (Vptr storage) ft)
    |-- wp_operand stock_propagation_tu ρ stock_trail_storage_address K.
  Proof.
    intros Hlocal T P. iIntros "(#Hmod & #Hfn & HT & HP & HK)".
    unfold stock_trail_storage_address.
    iApply (wp_stock_trail_address_call ρ _ storage (T ** P)%I
      with "[$Hmod $Hfn $HT $HP HK]").
    - intros Ke. iIntros "((HT & HP) & HK)".
      iApply (wp_stock_trail_storage_read with "[$HT $HP HK]"); [exact Hlocal|].
      iIntros "HT HP". iApply ("HK" with "[$HT $HP]").
    - iIntros (ft Hft) "[HT HP]". iApply ("HK" with "[%] HT HP"). exact Hft.
  Qed.
End SlotAndAllocator.

Section TrailConstructArguments.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_trail_construct_argsR (vec tx psource storage src : ptr) qo qc qt qp :=
    (stock_trail_allocatorR vec qo qc **
     tx |-> structR stock_trail_tx_class qt$m **
     stock_trail_tx_positionR tx storage qp **
     stock_trail_argR psource src)%I.

  Local Lemma wp_stock_trail_construct_args ρ (vec tx psource storage src : ptr) qo qc qt qp K :
    _this ρ = vec -> _local ρ "__tx" = tx -> _local ρ "__args" = psource ->
    let P := stock_trail_construct_argsR vec tx psource storage src qo qc qt qp in
    let A pa := (pa |-> primR stock_trail_allocator_ref 1$m (Vref (stock_trail_allocator_ptr vec)))%I in
    let B pp := (pp |-> primR stock_trail_int_pointer 1$m (Vptr storage))%I in
    let C ps := (stock_trail_argR ps src)%I in
    denoteModule stock_propagation_tu **
    reference_to stock_trail_to_address_type (_global stock_trail_to_address_name) **
    reference_to stock_trail_forward_type (_global stock_trail_forward_name) ** P **
    (Forall (pa pp ps : ptr) ft, [| ft_nop stock_propagation_tu ft |] -* P -* A pa -* B pp -* C ps -* K [pa; pp; ps] ft)
    |-- WPE.nd_seqs' 3
      [call.wp_arg stock_propagation_tu ρ stock_trail_allocator_ref stock_trail_allocator;
       call.wp_arg stock_propagation_tu ρ stock_trail_int_pointer stock_trail_storage_address;
       call.wp_arg stock_propagation_tu ρ stock_trail_const_int_ref stock_trail_forward] K.
  Proof.
    intros Hthis Htx Harg P A B C. iIntros "(#Hmod & #Haddr & #Hforward & HP & HK)".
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
      iApply (wp_stock_trail_storage_address with "[$Hmod $Haddr $HT $HP HA HS HK]"); [exact Htx|].
      iIntros (ft Hft) "HT HP Harg". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
      iApply ("HK" with "[] [$Hmod $Haddr $Hforward $HA $HT $HP $HS] Harg"). iPureIntro. exact Hft.
    - intros K_a. iIntros "((#(Hmod & Haddr & Hforward) & HA & HT & HP & HS) & HK)".
      iIntros (ps). iApply wp_initialize_intro. cbn [qual_norm]. iApply wp_glval_lval; [reflexivity|].
      iApply (wp_stock_trail_forward with "[$Hmod $Hforward $HS HA HT HP HK]"); [exact Harg|].
      iIntros (ft Hft) "HS Harg".
      iApply ("HK" with "[] [$Hmod $Haddr $Hforward $HA $HT $HP $HS] Harg"). iPureIntro. exact Hft.
    - iIntros (pa pp ps ft Hft) "[#_ HP] HA HB HC".
      iApply ("HK" with "[] HP HA HB HC"). iPureIntro. exact Hft.
  Qed.
End TrailConstructArguments.

Section TrailConstructEntry.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_trail_construct_symbols : mpred :=
    (denoteModule stock_propagation_tu **
     reference_to stock_trail_traits_construct_type (_global stock_trail_traits_construct_name) **
     reference_to stock_trail_to_address_type (_global stock_trail_to_address_name) **
     reference_to stock_trail_forward_type (_global stock_trail_forward_name))%I.

  Definition stock_trail_constructedR (storage object : ptr) literal :=
    (object |-> primR Tint 1$m (Vint literal) **
     provides_storage storage object Tint **
     object |-> new_token.R 1 (new_token.mk Tint storage 0))%I.

  Theorem wp_stock_trail_construct_entry ρ (vec tx psource storage src : ptr)
      qo qc qt qp q literal (K : Kpred) :
    _this ρ = vec -> _local ρ "__tx" = tx -> _local ρ "__args" = psource ->
    size_of σ Tint = Some 4%N ->
    align_of Tint = Some 4%N ->
    storage <> nullptr ->
    let P := stock_trail_construct_argsR vec tx psource storage src qo qc qt qp in
    let Source := (src |-> primR Tint q$m (Vint literal))%I in
    let Dest object := stock_trail_constructedR storage object literal in
    stock_trail_construct_symbols ** P ** Source **
    storage |-> blockR 4 1$m ** storage |-> alignedR 4 **
    (Forall object : ptr, P -* Source -* Dest object -* K Normal)
    |-- wp stock_propagation_tu ρ stock_trail_tx_construct_entry K.
  Proof.
    intros Hthis Htx Harg Hsize Halign Hnonzero P Source Dest.
    unfold stock_trail_construct_symbols.
    iIntros "(#(Hmod & Htraits & Haddr & Hforward) & HP & HS & Hblock & Halign & HK)".
    rewrite stock_trail_construct_call_in_tu. iApply wp_expr. iNext.
    unfold wp_discard, stock_trail_construct_call. cbn [valcat_of type_of is_value_type].
    iApply wp_operand_call. unfold wp_call. iIntros "%Hmodel". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_fun2ptr_cpp. iApply wp_lval_global.
    cbn [read_decl erase_qualifiers]. iSplitR.
    { rewrite -(reference_to_erase stock_trail_traits_construct_type). iExact "Htraits". }
    iExists (_global stock_trail_traits_construct_name). iSplitR; [done|].
    iApply (wp_stock_trail_construct_args with "[$Hmod $Haddr $Hforward $HP HS Hblock Halign HK]");
      [exact Hthis|exact Htx|exact Harg|].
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
           (stock_trail_int_pointer, stock_trail_storage_address);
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
End TrailConstructEntry.

Section TrailConstructTail.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_trail_tx_advance ρ (tx buffer : ptr) qt index (K : Kpred) :
    _local ρ "__tx" = tx -> is_Some (size_of σ Tint) ->
    let O := (tx |-> structR stock_trail_tx_class qt$m)%I in
    let Pos i := stock_trail_tx_positionR tx (buffer .[ Tint ! i ]) 1 in
    O ** Pos index ** valid_ptr (buffer .[ Tint ! (index + 1) ]) **
    (O -* Pos (index + 1) -* K Normal)
    |-- wp stock_propagation_tu ρ stock_trail_tx_advance K.
  Proof.
    intros Hlocal Hsize O Pos. iIntros "(HO & HP & #Hvalid & HK)".
    iEval (unfold Pos, stock_trail_tx_positionR) in "HP".
    iDestruct (observe (has_type (Vptr (buffer .[ Tint ! index ]))
      stock_trail_int_pointer) with "HP") as "#Htype".
    unfold stock_trail_tx_advance. iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of is_bf_glvalue].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_preinc. unfold pre_op.
    unfold stock_trail_tx_position, stock_trail_tx_variable.
    iApply wp_lval_member; [reflexivity|].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_var.
    rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (structR_reference_to with "HO") as "#Htx".
    iDestruct (observe (reference_to stock_trail_int_pointer _) with "HP") as "#Hpos".
    iSplitR; [iExact "Htx"|]. iSplitR; [iExact "Hpos"|].
    iExists (Vptr (buffer .[ Tint ! index ])),
      (Vptr (buffer .[ Tint ! (index + 1) ])). iSplit.
    - unfold inc_dec_op. cbn [stock_trail_int_pointer is_arithmetic is_pointer].
      iSplitR; [|done]. iRight.
      iApply (eval_ptr_int_add stock_propagation_tu int_rank.Iint Signed
        (buffer .[ Tint ! index ]) (buffer .[ Tint ! (index + 1) ])
        1 Tint); [exact Hsize| |].
      { change (buffer .[ Tint ! (index + 1) ] =
         (buffer .[ Tint ! index ]) .[ Tint ! 1 ]).
        rewrite o_sub_sub. reflexivity. }
      iFrame "Htype Hvalid".
      rewrite (has_type_nonptr (Vint 1) Tint) //. iPureIntro. apply int_bound_has_type, int_bound_1.
    - iFrame "HP". iIntros "HP".
      iApply (ft_nop_id stock_propagation_tu). iApply ("HK" with "HO HP").
  Qed.

  Theorem wp_stock_trail_construct_tail ρ (vec tx arg buffer src : ptr)
      qo qc qt q literal index (K : Kpred) :
    _this ρ = vec -> _local ρ "__tx" = tx -> _local ρ "__args" = arg ->
    size_of σ Tint = Some 4%N -> align_of Tint = Some 4%N ->
    let Slot := buffer .[ Tint ! index ] in
    let Next := buffer .[ Tint ! (index + 1) ] in
    let Source := (src |-> primR Tint q$m (Vint literal))%I in
    Slot <> nullptr ->
    stock_trail_construct_symbols ** stock_trail_construct_argsR vec tx arg Slot src qo qc qt 1 ** Source **
    Slot |-> blockR 4 1$m ** Slot |-> alignedR 4 ** valid_ptr Next **
    (Forall object : ptr, stock_trail_construct_argsR vec tx arg Next src qo qc qt 1 -* Source -*
      stock_trail_constructedR Slot object literal -* K Normal)
    |-- wp_block stock_propagation_tu ρ (skipn 2 stock_trail_tx_helper_body) K.
  Proof.
    intros Hthis Htx Harg Hsize Halign Slot Next Source Hnonnull.
    iIntros "(#Hsymbols & HP & HS & Hblock & Halign & #Hnext & HK)".
    rewrite stock_trail_tx_construct_tail_in_tu.
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro.
    iApply (wp_stock_trail_construct_entry ρ vec tx arg Slot src qo qc qt 1 q literal
      with "[$Hsymbols $HP $HS $Hblock $Halign HK]");
      [exact Hthis|exact Htx|exact Harg|exact Hsize|exact Halign|exact Hnonnull|].
    iIntros (object) "(HA & HT & HP & Harg) HS HD".
    cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono.
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro.
    iApply (wp_stock_trail_tx_advance ρ tx buffer qt index with "[$HT $HP $Hnext HA Harg HS HD HK]");
      [exact Htx|rewrite Hsize; eexists; reflexivity|].
    iIntros "HT HP". cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono. iApply wp_block_nil.
    iApply ("HK" with "[$HA $HT $HP $Harg] HS HD").
  Qed.
End TrailConstructTail.
