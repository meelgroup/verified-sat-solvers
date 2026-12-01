From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockQueueCallerProof
  StockControlLimitsProof StockControlConstructProof.

Open Scope Z_scope.

Definition stock_ulong_operand local := Evar local stock_ulong_const_ref.
Definition stock_ulong_less_type :=
  Tfunction (@FunctionType type CC_C Ar_Definite Tbool (replicate 2 stock_ulong_const_ref)).
Definition stock_ulong_less_const := Tconst (Tnamed stock_ulong_less_class).
Definition stock_ulong_less_call lhs rhs :=
  Eoperator_call OOCall (operator_impl.MFunc stock_ulong_less_name Direct stock_ulong_less_type)
    [Ecast (Cnoop (Tref stock_ulong_less_const)) (Evar "__comp" (Tnamed stock_ulong_less_class));
     stock_ulong_operand lhs; stock_ulong_operand rhs].
Definition stock_ulong_choose_expr (maximum : bool) :=
  Eif (if maximum then stock_ulong_less_call "__a" "__b" else stock_ulong_less_call "__b" "__a")
    (stock_ulong_operand "__b") (stock_ulong_operand "__a") stock_ulong_const_ref.
Definition stock_ulong_comp_name (maximum : bool) : obj_name :=
  Ninst (Nscoped "std::__1"%cpp_name
    (Nfunction function_qualifiers.N (if maximum then "max"%pstring else "min"%pstring)
      [stock_ulong_const_ref; stock_ulong_const_ref; Tnamed stock_ulong_less_class]))
    [Atype Tulong; Atype (Tnamed stock_ulong_less_class)].
Definition stock_ulong_comp_ast maximum :=
  Build_Func stock_ulong_const_ref [("__a", stock_ulong_const_ref); ("__b", stock_ulong_const_ref);
    ("__comp", Tnamed stock_ulong_less_class)]%pstring CC_C Ar_Definite exception_spec.MayThrow
    (Some (Impl (Sseq [Sreturn (Some (stock_ulong_choose_expr maximum))]))).

Lemma stock_ulong_comp_in_tu maximum :
  stock_decision_tu.(symbols) !! stock_ulong_comp_name maximum =
    Some (Ofunction (stock_ulong_comp_ast maximum)).
Proof. destruct maximum; vm_compute; reflexivity. Qed.

Definition stock_ulong_choose_b (maximum : bool) (a b : Z) :=
  if maximum then bool_decide (a < b) else bool_decide (b < a).

Lemma stock_ulong_choose_value maximum a b :
  (if stock_ulong_choose_b maximum a b then b else a) =
  (if maximum then Z.max a b else Z.min a b).
Proof.
  destruct maximum; unfold stock_ulong_choose_b; case_bool_decide; symmetry.
  - apply Z.max_r. lia.
  - apply Z.max_l. lia.
  - apply Z.min_r. lia.
  - apply Z.min_l. lia.
Qed.

Lemma stock_ulong_choose_first_on_tie maximum a :
  stock_ulong_choose_b maximum a a = false.
Proof. destruct maximum; apply bool_decide_false; lia. Qed.

Section NativeComparator.
  Context `{Σ : cpp_logic} {σ : genv}.
  Context (tu : translation_unit).
  Hypothesis Hver : language_version tu = lang_version.Cpp17.
  Hypothesis Hless : tu.(symbols) !! stock_ulong_less_name = Some (Omethod stock_ulong_less_ast).


  Definition stock_ulong_refR (arg value : ptr) q :=
    (arg |-> primR (Tref Tulong) q$m (Vref value))%I.

  Local Lemma wp_ulong_operand_in ρ local (arg value : ptr) q K :
    _local ρ local = arg ->
    stock_ulong_refR arg value q ** (stock_ulong_refR arg value q -* K value FreeTemps.id)
    |-- wp_lval tu ρ (stock_ulong_operand local) K.
  Proof.
    intros Hlocal. iIntros "[HA HK]". unfold stock_ulong_operand.
    iApply wp_lval_var. rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iExists value. iSplit.
    - iExists (cQp.mk false q). iFrame "HA".
    - iApply ("HK" with "HA").
  Qed.

  Definition stock_ulong_arg_in ρ local :=
    call.wp_arg tu ρ stock_ulong_const_ref (stock_ulong_operand local).

  Lemma wp_ulong_arg_in ρ local (arg value : ptr) q K :
    _local ρ local = arg ->
    stock_ulong_refR arg value q **
    (Forall temp : ptr, stock_ulong_refR arg value q -* stock_ulong_refR temp value 1 -* K temp FreeTemps.id)
    |-- stock_ulong_arg_in ρ local K.
  Proof.
    intros Hlocal. iIntros "[HA HK]". iIntros (temp).
    iApply wp_initialize_intro. cbn [qual_norm]. iApply wp_glval_lval; [reflexivity|].
    iApply (wp_ulong_operand_in with "[$HA HK]"); [exact Hlocal|].
    iIntros "HA Htemp". iApply ("HK" with "HA Htemp").
  Qed.

  Local Lemma wp_ulong_two_args_in ρ lhs rhs (la ra l r : ptr) ql qr K :
    _local ρ lhs = la -> _local ρ rhs = ra ->
    stock_ulong_refR la l ql ** stock_ulong_refR ra r qr **
    (Forall (pa pb : ptr) ft, [| ft_nop tu ft |] -*
      stock_ulong_refR la l ql -* stock_ulong_refR ra r qr -* stock_ulong_refR pa l 1 -* stock_ulong_refR pb r 1 -*
      K [pa; pb] ft)
    |-- WPE.nd_seqs' 2 [stock_ulong_arg_in ρ lhs; stock_ulong_arg_in ρ rhs] K.
  Proof.
    intros Hl Hr. iIntros "(HA & HB & HK)". simpl.
    iIntros (pre post arg Hargs).
    destruct pre as [|unused [|extra [|more ?]]]; inversion Hargs; subst post arg; simpl.
    - iApply (wp_ulong_arg_in with "[$HA HB HK]"); [exact Hl|]. iIntros (pa) "HA Hpa".
      iIntros (pre post arg Harg2).
      destruct pre as [|unused2 [|extra2 ?]]; inversion Harg2; subst post arg; simpl.
      iApply (wp_ulong_arg_in with "[$HB HA Hpa HK]"); [exact Hr|]. iIntros (pb) "HB Hpb".
      iApply ("HK" with "[%] HA HB Hpa Hpb"). repeat apply ft_nop_seq; apply ft_nop_id.
    - iApply (wp_ulong_arg_in with "[$HB HA HK]"); [exact Hr|]. iIntros (pb) "HB Hpb".
      iIntros (pre post arg Harg2).
      destruct pre as [|unused2 [|extra2 ?]]; inversion Harg2; subst post arg; simpl.
      iApply (wp_ulong_arg_in with "[$HA HB Hpb HK]"); [exact Hl|]. iIntros (pa) "HA Hpa".
      iApply ("HK" with "[%] HA HB Hpa Hpb"). repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Local Lemma wp_stock_ulong_less_call_in ρ lhs rhs (compare la ra l r : ptr)
      ql qr qal qar left right K :
    _local ρ "__comp" = compare -> _local ρ lhs = la -> _local ρ rhs = ra ->
    let L := (l |-> primR Tulong ql (Vint left))%I in
    let R := (r |-> primR Tulong qr (Vint right))%I in
    denoteModule tu ** reference_to (Tnamed stock_ulong_less_class) compare **
    stock_ulong_refR la l qal ** stock_ulong_refR ra r qar ** L ** R **
    (Forall ft, [| ft_nop tu ft |] -*
      stock_ulong_refR la l qal -* stock_ulong_refR ra r qar -* L -* R -* K (Vbool (bool_decide (left < right))) ft)
    |-- wp_operand tu ρ (stock_ulong_less_call lhs rhs) K.
  Proof using Hver Hless.
    intros Hcmp Hl Hr L R. iIntros "(#Hmod & #Hcmp & HA & HB & HL & HR & HK)".
    unfold stock_ulong_less_call. iApply wp_operand_operator_call. unfold wp_operator_call.
    rewrite Hver. iIntros "_". unfold wp_mcall. iIntros "_".
    unfold wp_args. cbn. unfold WPE.Mseq. cbn [read_arrow].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_cast_noop.
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_var.
    rewrite Hcmp. cbn [read_decl erase_qualifiers].
    iSplitR; [iExact "Hcmp"|]. iSplitR; [iApply (reference_to_erase (Tconst (Tnamed stock_ulong_less_class))); iExact "Hcmp"|].
    unfold wp.WPE.Mmap.
    iApply (wp_ulong_two_args_in with "[$HA $HB HL HR HK]"); [exact Hl|exact Hr|].
    iIntros (pa pb ft Hft) "HA HB Hpa Hpb".
    unfold dispatch. iNext. unfold wp_mfptr.
    change (Tmember_func stock_ulong_less_const (normalize_type stock_ulong_less_type))
      with (type_of_value (Omethod stock_ulong_less_ast)).
    iDestruct (observe [| tu ⊧ σ |] with "Hmod") as %Hmodel.
    iDestruct (denoteModule_denoteSymbol _ _ _ Hless with "Hmod") as "#Hmethod".
    iEval (unfold denoteSymbol; cbn [stock_ulong_less_ast m_body]; rewrite _at_as_Rep) in "Hmethod".
    iDestruct (method_at_ok tu Hmodel stock_ulong_less_ast
      (_global stock_ulong_less_name) with "Hmethod") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_ulong_less_in tu compare pa pb l r ql qr 1 1 left right
      with "[$Hpa $HL $Hpb $HR HA HB HK]").
    iIntros (rp) "(Hpa & HL & Hpb & HR) Hret".
    assert (Hdestroy : FreeTemps.seqs_rev (early_destroy tu
      (zip_with (fun '(ty, _) p => (ty, p))
        [(stock_ulong_const_ref, stock_ulong_operand lhs); (stock_ulong_const_ref, stock_ulong_operand rhs)]
        [pa; pb])) =
      (FreeTemps.delete None stock_ulong_const_ref pb >*>
        (FreeTemps.delete None stock_ulong_const_ref pa >*> FreeTemps.id))%free) by reflexivity.
    rewrite Hdestroy -!interp_intro_seq -!interp_intro_delete.
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (unfold stock_ulong_refR; rewrite primR_anyR) in "Hpb". iFrame "Hpb".
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (unfold stock_ulong_refR; rewrite primR_anyR) in "Hpa". iFrame "Hpa".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists (Vbool (bool_decide (left < right))).
    iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hret". iFrame "Hret".
    iApply ("HK" with "[%] HA HB HL HR"). apply ft_nop_seq; [exact Hft|apply ft_nop_id].
  Qed.

  Local Lemma wp_stock_ulong_choose_in ρ maximum (compare la ra l r : ptr)
      ql qr qal qar left right K :
    _local ρ "__comp" = compare -> _local ρ "__a" = la -> _local ρ "__b" = ra ->
    let L := (l |-> primR Tulong ql (Vint left))%I in
    let R := (r |-> primR Tulong qr (Vint right))%I in
    let TakeB := stock_ulong_choose_b maximum left right in
    denoteModule tu ** reference_to (Tnamed stock_ulong_less_class) compare **
    stock_ulong_refR la l qal ** stock_ulong_refR ra r qar ** L ** R **
    (Forall ft, [| ft_nop tu ft |] -*
      stock_ulong_refR la l qal -* stock_ulong_refR ra r qar -* L -* R -* K (if TakeB then r else l) ft)
    |-- wp_lval tu ρ (stock_ulong_choose_expr maximum) K.
  Proof using Hver Hless.
    intros Hcmp Hl Hr L R TakeB.
    iIntros "(#Hmod & #Hcmp & HA & HB & HL & HR & HK)".
    unfold stock_ulong_choose_expr. iApply wp_lval_condition. unfold wp_test.
    assert (Hcondition : forall Ktest,
      (denoteModule tu ** reference_to (Tnamed stock_ulong_less_class) compare **
       stock_ulong_refR la l qal ** stock_ulong_refR ra r qar ** L ** R **
       (Forall ft, [| ft_nop tu ft |] -* stock_ulong_refR la l qal -*
          stock_ulong_refR ra r qar -* L -* R -* Ktest (Vbool TakeB) ft))%I
      |-- wp_operand tu ρ
        (if maximum then stock_ulong_less_call "__a" "__b" else stock_ulong_less_call "__b" "__a") Ktest).
    { intros Ktest. destruct maximum; unfold TakeB, stock_ulong_choose_b.
      - apply wp_stock_ulong_less_call_in; assumption.
      - iIntros "(#Hmod & #Hcmp & HA & HB & HL & HR & HW)".
        iApply (wp_stock_ulong_less_call_in _ "__b" "__a" compare ra la r l qr ql qar qal right left
          with "[$Hmod $Hcmp $HB $HA $HR $HL HW]"); [exact Hcmp|exact Hr|exact Hl|].
        iIntros (ft Hft) "HB HA HR HL". iApply ("HW" with "[%] HA HB HL HR"); exact Hft. }
    iApply (Hcondition _ with "[$Hmod $Hcmp $HA $HB $HL $HR HK]").
    iIntros (ft Hft) "HA HB HL HR". cbn [is_true].
    destruct TakeB.
    - iApply (wp_ulong_operand_in with "[$HB HA HL HR HK]"); [exact Hr|].
      iIntros "HB". iApply ("HK" with "[%] HA HB HL HR").
      apply ft_nop_seq; [apply ft_nop_id|exact Hft].
    - iApply (wp_ulong_operand_in with "[$HA HB HL HR HK]"); [exact Hl|].
      iIntros "HA". iApply ("HK" with "[%] HA HB HL HR").
      apply ft_nop_seq; [apply ft_nop_id|exact Hft].
  Qed.

  (** The comparator overloads return a reference to the first operand
      on ties. They preserve both operand cells and the input references. *)
  Theorem wp_stock_ulong_comp_in maximum (compare la ra l r : ptr)
      ql qr qal qar left right (Q : ptr -> epred) :
    let P := (stock_ulong_refR la l qal ** stock_ulong_refR ra r qar **
      l |-> primR Tulong ql (Vint left) ** r |-> primR Tulong qr (Vint right))%I in
    let Selected := if stock_ulong_choose_b maximum left right then r else l in
    denoteModule tu ** reference_to (Tnamed stock_ulong_less_class) compare ** P **
    (Forall rp : ptr, P -* rp |-> primR (Tref Tulong) 1$m (Vref Selected) -* Q rp)
    |-- wp_func tu (stock_ulong_comp_ast maximum) [la; ra; compare] Q.
  Proof using Hver Hless.
    intros P Selected. iIntros "(#Hmod & #Hcmp & (HA & HB & HL & HR) & HQ)".
    iApply wp_func_intro. unfold stock_ulong_comp_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro. cbn [qual_norm].
    iApply wp_glval_lval; [destruct maximum; reflexivity|].
    iApply (wp_stock_ulong_choose_in _ maximum compare la ra l r ql qr qal qar left right
      with "[$Hmod $Hcmp $HA $HB $HL $HR HQ]"); [reflexivity|reflexivity|reflexivity|].
    iIntros (ft Hft) "HA HB HL HR Hret".
    iApply Hft. iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. simpl. iNext. iApply ("HQ" with "[$HA $HB $HL $HR] Hret").
  Qed.
End NativeComparator.

Section NativeComparatorDecision.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_ulong_comp maximum (compare la ra l r : ptr)
      ql qr qal qar left right (Q : ptr -> epred) :
    let P := (stock_ulong_refR la l qal ** stock_ulong_refR ra r qar **
      l |-> primR Tulong ql (Vint left) ** r |-> primR Tulong qr (Vint right))%I in
    let Selected := if stock_ulong_choose_b maximum left right then r else l in
    denoteModule stock_decision_tu ** reference_to (Tnamed stock_ulong_less_class) compare ** P **
    (Forall rp : ptr, P -* rp |-> primR (Tref Tulong) 1$m (Vref Selected) -* Q rp)
    |-- wp_func stock_decision_tu (stock_ulong_comp_ast maximum) [la; ra; compare] Q.
  Proof. apply wp_stock_ulong_comp_in; [reflexivity|exact stock_ulong_less_in_tu|..]. Qed.
End NativeComparatorDecision.

Definition stock_ulong_less_object := Tnamed stock_ulong_less_class.
Definition stock_ulong_less_struct :=
  Build_Struct [] [] [] [] (Nscoped stock_ulong_less_class Ndtor) true None POD 1 1.
Definition stock_ulong_less_ctor_name := Nscoped stock_ulong_less_class (Nctor []).
Definition stock_ulong_less_dtor_name := Nscoped stock_ulong_less_class Ndtor.
Definition stock_ulong_less_ctor_ast :=
  Build_Ctor stock_ulong_less_class [] CC_C Ar_Definite exception_spec.NoThrow
    (Some (CompilerProvided ([], Sseq []))).
Definition stock_ulong_less_dtor_ast :=
  Build_Dtor stock_ulong_less_class CC_C exception_spec.NoThrow
    (Some (CompilerProvided (Sseq []))).
Definition stock_ulong_less_init := Econstructor stock_ulong_less_ctor_name [] stock_ulong_less_object.

Lemma stock_ulong_less_struct_in_tu :
  stock_decision_tu.(types) !! stock_ulong_less_class = Some (Gstruct stock_ulong_less_struct).
Proof. vm_compute. reflexivity. Qed.
Lemma stock_ulong_less_ctor_in_tu :
  stock_decision_tu.(symbols) !! stock_ulong_less_ctor_name = Some (Oconstructor stock_ulong_less_ctor_ast).
Proof. vm_compute. reflexivity. Qed.
Lemma stock_ulong_less_dtor_in_tu :
  stock_decision_tu.(symbols) !! stock_ulong_less_dtor_name = Some (Odestructor stock_ulong_less_dtor_ast).
Proof. vm_compute. reflexivity. Qed.

Section EmptyComparatorLifetime.
  Context `{Σ : cpp_logic} {σ : genv}.
  Context (tu : translation_unit).
  Hypothesis Hstruct : tu.(types) !! stock_ulong_less_class = Some (Gstruct stock_ulong_less_struct).


  Local Lemma stock_ulong_less_identity_in incl path :
    tu ⊧ σ ->
    derivationsR tu incl stock_ulong_less_class path 1$m -|- emp.
  Proof using Hstruct.
    intros Hmodel.
    pose proof (sub_module_preserves_gstruct _ _ _ _ (genv_compat_submodule _ _ Hmodel)
      Hstruct) as HstructG.
    unfold derivationsR. rewrite NM.cardinal_1.
    pose proof (@NM.elements_1 _ (types _) stock_ulong_less_class (Gstruct stock_ulong_less_struct)
      (@NM.find_2 _ _ _ _ HstructG)) as Hin.
    destruct (NM.elements (types (genv_tu σ))) as [|entry more]; [inversion Hin|].
    cbn [length func.derivationsR']. rewrite Hstruct.
    assert (Hv : has_vtable stock_ulong_less_struct = false) by reflexivity.
    destruct incl; cbn [andb stock_ulong_less_struct s_bases]; rewrite ?Hv;
      change ((emp : Rep) ** emp -|- emp); apply bi.emp_sep.
  Qed.

  Local Definition stock_ulong_compareR (compare : ptr) :=
    (compare |-> structR stock_ulong_less_class 1$m)%I.

  Lemma wp_stock_ulong_less_ctor_in (compare : ptr) (Q : ptr -> epred) :
    denoteModule tu ** compare |-> tblockR stock_ulong_less_object 1$m **
    (Forall rp : ptr, stock_ulong_compareR compare -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_ctor tu stock_ulong_less_ctor_ast [compare] Q.
  Proof using Hstruct.
    iIntros "(#Hmod & HB & HQ)".
    iDestruct (observe [| tu ⊧ σ |] with "Hmod") as %Hmodel.
    iApply wp_ctor_intro. unfold stock_ulong_less_ctor_ast. cbn. rewrite Hstruct.
    iFrame "HB". iNext. iIntros "_". unfold wp_init_identity.
    rewrite (stock_ulong_less_identity_in false [] Hmodel)
      (stock_ulong_less_identity_in true [stock_ulong_less_class] Hmodel) !_at_emp.
    iSplitR; [done|]. iIntros "_". iIntros "HO".
    iApply wp_seq. iApply wp_block_nil.
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn_void /Kreturn_void_inner /=.
    iNext. iIntros (rp) "HR". iApply ("HQ" with "HO HR").
  Qed.

  Lemma wp_stock_ulong_less_dtor_in (compare : ptr) (Q : ptr -> epred) :
    denoteModule tu ** stock_ulong_compareR compare **
    (Forall rp : ptr, compare |-> tblockR stock_ulong_less_object 1$m -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_dtor tu stock_ulong_less_dtor_ast [compare] Q.
  Proof using Hstruct.
    iIntros "(#Hmod & HO & HQ)".
    iDestruct (observe [| tu ⊧ σ |] with "Hmod") as %Hmodel.
    iApply wp_dtor_intro. cbn [stock_ulong_less_dtor_ast d_body d_class]. rewrite Hstruct.
    iNext. iApply wp_seq. iApply wp_block_nil.
    rewrite /Kreturn_void /Kreturn_void_inner /KP /=.
    iFrame "HO". unfold wpd_members. cbn [stock_ulong_less_struct s_fields].
    iApply interp_intro_id. unfold wp_revert_identity.
    rewrite (stock_ulong_less_identity_in true [stock_ulong_less_class] Hmodel)
      (stock_ulong_less_identity_in false [] Hmodel) !_at_emp.
    iSplitR; [done|]. iIntros "_".
    unfold wpd_bases. cbn [stock_ulong_less_struct s_bases map FreeTemps.seqs_rev].
    iApply interp_intro_id. iIntros "Hstorage". iNext.
    iIntros (rp) "HR". iApply ("HQ" with "Hstorage HR").
  Qed.
End EmptyComparatorLifetime.

Section EmptyComparatorLifetimeDecision.
  Context `{Σ : cpp_logic} {σ : genv}.

  Lemma wp_stock_ulong_less_ctor (compare : ptr) (Q : ptr -> epred) :
    denoteModule stock_decision_tu ** compare |-> tblockR stock_ulong_less_object 1$m **
    (Forall rp : ptr, stock_ulong_compareR compare -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_ctor stock_decision_tu stock_ulong_less_ctor_ast [compare] Q.
  Proof. apply wp_stock_ulong_less_ctor_in; exact stock_ulong_less_struct_in_tu. Qed.

  Lemma wp_stock_ulong_less_dtor (compare : ptr) (Q : ptr -> epred) :
    denoteModule stock_decision_tu ** stock_ulong_compareR compare **
    (Forall rp : ptr, compare |-> tblockR stock_ulong_less_object 1$m -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_dtor stock_decision_tu stock_ulong_less_dtor_ast [compare] Q.
  Proof. apply wp_stock_ulong_less_dtor_in; exact stock_ulong_less_struct_in_tu. Qed.
End EmptyComparatorLifetimeDecision.

Definition stock_ulong_minmax_name (maximum : bool) : obj_name :=
  Ninst (Nscoped "std::__1"%cpp_name
    (Nfunction function_qualifiers.N (if maximum then "max"%pstring else "min"%pstring)
      [stock_ulong_const_ref; stock_ulong_const_ref])) [Atype Tulong].
Definition stock_ulong_comp_type :=
  Tfunction (@FunctionType type CC_C Ar_Definite stock_ulong_const_ref
    [stock_ulong_const_ref; stock_ulong_const_ref; stock_ulong_less_object]).
Definition stock_ulong_comp_call maximum :=
  Ecall (Ecast Cfun2ptr (Eglobal (stock_ulong_comp_name maximum) stock_ulong_comp_type))
    [stock_ulong_operand "__a"; stock_ulong_operand "__b"; stock_ulong_less_init].
Definition stock_ulong_minmax_ast maximum :=
  Build_Func stock_ulong_const_ref [("__a", stock_ulong_const_ref); ("__b", stock_ulong_const_ref)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow (Some (Impl (Sseq [Sreturn (Some (stock_ulong_comp_call maximum))]))).

Lemma stock_ulong_minmax_in_tu maximum :
  stock_decision_tu.(symbols) !! stock_ulong_minmax_name maximum =
    Some (Ofunction (stock_ulong_minmax_ast maximum)).
Proof. destruct maximum; vm_compute; reflexivity. Qed.

Section DefaultComparator.
  Context `{Σ : cpp_logic} {σ : genv}.
  Context (tu : translation_unit).
  Hypothesis Hver : language_version tu = lang_version.Cpp17.
  Hypothesis Hless : tu.(symbols) !! stock_ulong_less_name = Some (Omethod stock_ulong_less_ast).
  Hypothesis Hstruct : tu.(types) !! stock_ulong_less_class = Some (Gstruct stock_ulong_less_struct).
  Hypothesis Hctor : tu.(symbols) !! stock_ulong_less_ctor_name = Some (Oconstructor stock_ulong_less_ctor_ast).
  Hypothesis Hdtor : tu.(symbols) !! stock_ulong_less_dtor_name = Some (Odestructor stock_ulong_less_dtor_ast).
  Hypothesis Hcomp : forall maximum,
    tu.(symbols) !! stock_ulong_comp_name maximum = Some (Ofunction (stock_ulong_comp_ast maximum)).


  Local Lemma wp_stock_ulong_less_arg_in ρ :
    stock_construct_arg_in tu (denoteModule tu) stock_ulong_compareR
      (call.wp_arg tu ρ stock_ulong_less_object stock_ulong_less_init).
  Proof using Hctor Hstruct.
    intros K. iIntros "[#Hmod HK]". iIntros (compare).
    iDestruct (observe [| tu ⊧ σ |] with "Hmod") as %Hmodel.
    iApply wp_initialize_intro. cbn [qual_norm]. unfold stock_ulong_less_init.
    iApply wp_init_constructor; [reflexivity|].
    unfold type_of_ctor. rewrite Hctor. unfold wp_args. cbn. iNext.
    iIntros "HB".
    iDestruct (denoteModule_denoteSymbol _ _ _ Hctor with "Hmod") as "#Hctor".
    iEval (unfold denoteSymbol; cbn [stock_ulong_less_ctor_ast c_body]; rewrite _at_as_Rep) in "Hctor".
    iDestruct (ctor_at_ok tu Hmodel stock_ulong_less_ctor_ast
      (_global stock_ulong_less_ctor_name) with "Hctor") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_ulong_less_ctor_in tu Hstruct with "[$Hmod $HB HK]").
    iIntros (rp) "HO Hret". iApply interp_intro_id. iFrame "Hret".
    iApply ("HK" with "[%] Hmod HO").
    repeat apply ft_nop_seq; try (rewrite Hstruct /=); apply ft_nop_id.
  Qed.

  Local Lemma wp_stock_ulong_less_delete_in (compare : ptr) (K : epred) :
    denoteModule tu ** stock_ulong_compareR compare ** K
    |-- interp tu (FreeTemps.delete None stock_ulong_less_object compare) K.
  Proof using Hdtor Hstruct.
    iIntros "(#Hmod & HO & HK)". rewrite -interp_intro_delete destroy_val_unfold /=.
    iModIntro. iNext.
    iApply wp_destroy_named_intro_struct; [exact Hstruct|].
    iApply wp_destructor_intro. unfold wp_mfptr.
    iDestruct (observe [| tu ⊧ σ |] with "Hmod") as %Hmodel.
    iDestruct (denoteModule_denoteSymbol _ _ _ Hdtor with "Hmod") as "#Hdtor".
    iEval (unfold denoteSymbol; cbn [stock_ulong_less_dtor_ast d_body]; rewrite _at_as_Rep) in "Hdtor".
    iDestruct (dtor_at_ok tu Hmodel stock_ulong_less_dtor_ast
      (_global stock_ulong_less_dtor_name) with "Hdtor") as "Hcall".
    iApply "Hcall". iApply (wp_stock_ulong_less_dtor_in tu Hstruct with "[$Hmod $HO HK]").
    iIntros (rp) "HB HR". iExists Vvoid. iFrame.
  Qed.

  Local Lemma wp_stock_ulong_default_args_in ρ (la ra l r : ptr) qal qar K :
    _local ρ "__a" = la -> _local ρ "__b" = ra ->
    let A := stock_ulong_refR la l qal in let B := stock_ulong_refR ra r qar in
    denoteModule tu ** A ** B **
    (Forall (pa pb compare : ptr) ft, [| ft_nop tu ft |] -*
      A -* B -* stock_ulong_refR pa l 1 -* stock_ulong_refR pb r 1 -* stock_ulong_compareR compare -*
      K [pa; pb; compare] ft)
    |-- WPE.nd_seqs' 3 [stock_ulong_arg_in tu ρ "__a"; stock_ulong_arg_in tu ρ "__b";
      call.wp_arg tu ρ stock_ulong_less_object stock_ulong_less_init] K.
  Proof using Hctor Hstruct.
    intros Hl Hr A B. iIntros "(#Hmod & HA & HB & HK)".
    set (P := (denoteModule tu ** A ** B)%I).
    iApply (wp_stock_construct_three_args_in tu _ _ _ P (fun pa => stock_ulong_refR pa l 1)
      (fun pb => stock_ulong_refR pb r 1) stock_ulong_compareR with "[$Hmod $HA $HB HK]").
    - intros Karg. iIntros "((#Hmod & HA & HB) & HK)".
      iApply (wp_ulong_arg_in tu with "[$HA HB HK]"); [exact Hl|].
      iIntros (pa) "HA Hpa". iApply ("HK" with "[%] [$Hmod $HA $HB] Hpa"). apply ft_nop_id.
    - intros Karg. iIntros "((#Hmod & HA & HB) & HK)".
      iApply (wp_ulong_arg_in tu with "[$HB HA HK]"); [exact Hr|].
      iIntros (pb) "HB Hpb". iApply ("HK" with "[%] [$Hmod $HA $HB] Hpb"). apply ft_nop_id.
    - intros Karg. iIntros "((#Hmod & HA & HB) & HK)".
      iApply (wp_stock_ulong_less_arg_in with "[$Hmod HA HB HK]").
      iIntros (compare ft Hft) "_ HC".
      iApply ("HK" with "[%] [$Hmod $HA $HB] HC"). exact Hft.
    - iIntros (pa pb compare ft Hft) "(_ & HA & HB) Hpa Hpb HC".
      iApply ("HK" with "[%] HA HB Hpa Hpb HC"). exact Hft.
  Qed.

  Local Lemma wp_stock_ulong_comp_call_in ρ maximum (la ra l r : ptr) ql qr qal qar left right K :
    _local ρ "__a" = la -> _local ρ "__b" = ra ->
    let A := stock_ulong_refR la l qal in let B := stock_ulong_refR ra r qar in
    let L := (l |-> primR Tulong ql (Vint left))%I in
    let R := (r |-> primR Tulong qr (Vint right))%I in
    let Selected := if stock_ulong_choose_b maximum left right then r else l in
    denoteModule tu ** reference_to stock_ulong_comp_type (_global (stock_ulong_comp_name maximum)) **
    A ** B ** L ** R **
    (Forall ft, [| ft_nop tu ft |] -* A -* B -* L -* R -* K Selected ft)
    |-- wp_lval tu ρ (stock_ulong_comp_call maximum) K.
  Proof using Hver Hless Hstruct Hctor Hdtor Hcomp.
    intros Hl Hr A B L R Selected. iIntros "(#Hmod & #Hfn & HA & HB & HL & HR & HK)".
    unfold stock_ulong_comp_call. iApply wp_lval_call. unfold wp_call. iIntros "%Hmodel". rewrite Hver.
    unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_fun2ptr_cpp. iApply wp_lval_global.
    cbn [read_decl erase_qualifiers]. iSplitR.
    { rewrite -(reference_to_erase stock_ulong_comp_type). iExact "Hfn". }
    iExists (_global (stock_ulong_comp_name maximum)). iSplitR; [done|].
    iApply (wp_stock_ulong_default_args_in with "[$Hmod $HA $HB HL HR HK]"); [exact Hl|exact Hr|].
    iIntros (pa pb compare ft Hft) "HA HB Hpa Hpb HC". iNext.
    iDestruct (structR_reference_to with "HC") as "#Hc".
    iDestruct (denoteModule_denoteSymbol _ _ _ (Hcomp maximum) with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_ulong_comp_ast f_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok tu Hmodel (stock_ulong_comp_ast maximum)
      (_global (stock_ulong_comp_name maximum)) with "Hcode") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_ulong_comp_in tu Hver Hless maximum compare pa pb l r ql qr 1 1 left right
      with "[$Hmod $Hc $Hpa $Hpb $HL $HR HA HB HC HK]").
    iIntros (rp) "(Hpa & Hpb & HL & HR) Hret".
    assert (Hdestroy : FreeTemps.seqs_rev (early_destroy tu
      (zip_with (fun '(ty, _) p => (ty, p))
        [(stock_ulong_const_ref, stock_ulong_operand "__a"); (stock_ulong_const_ref, stock_ulong_operand "__b");
         (stock_ulong_less_object, stock_ulong_less_init)] [pa; pb; compare])) =
      (FreeTemps.delete None stock_ulong_less_object compare >*>
        (FreeTemps.delete None stock_ulong_const_ref pb >*>
          (FreeTemps.delete None stock_ulong_const_ref pa >*> FreeTemps.id)))%free).
    { unfold early_destroy. cbn. rewrite Hstruct. reflexivity. }
    rewrite Hdestroy -interp_intro_seq.
    iApply (wp_stock_ulong_less_delete_in with "[$Hmod $HC Hpb Hpa Hret HA HB HL HR HK]").
    rewrite -!interp_intro_seq -!interp_intro_delete. iSplitR; [done|].
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (unfold stock_ulong_refR; rewrite primR_anyR) in "Hpb". iFrame "Hpb".
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (unfold stock_ulong_refR; rewrite primR_anyR) in "Hpa". iFrame "Hpa".
    iApply interp_intro_id. iExists Selected. iFrame "Hret".
    iApply ("HK" with "[%] HA HB HL HR"). apply ft_nop_seq; [exact Hft|apply ft_nop_id].
  Qed.

  (** The two-argument libc++ overloads construct and destroy the
      original comparator and return the first reference on equal values. *)
  Theorem wp_stock_ulong_minmax_in maximum (la ra l r : ptr) ql qr qal qar left right (Q : ptr -> epred) :
    let A := stock_ulong_refR la l qal in let B := stock_ulong_refR ra r qar in
    let L := (l |-> primR Tulong ql (Vint left))%I in
    let R := (r |-> primR Tulong qr (Vint right))%I in
    let Selected := if stock_ulong_choose_b maximum left right then r else l in
    denoteModule tu ** reference_to stock_ulong_comp_type (_global (stock_ulong_comp_name maximum)) **
    A ** B ** L ** R **
    (Forall rp : ptr, A -* B -* L -* R -* rp |-> primR (Tref Tulong) 1$m (Vref Selected) -* Q rp)
    |-- wp_func tu (stock_ulong_minmax_ast maximum) [la; ra] Q.
  Proof using Hver Hless Hstruct Hctor Hdtor Hcomp.
    intros A B L R Selected. iIntros "(#Hmod & #Hfn & HA & HB & HL & HR & HQ)".
    iApply wp_func_intro. unfold stock_ulong_minmax_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro. cbn [qual_norm]. iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_ulong_comp_call_in _ maximum la ra l r ql qr qal qar left right
      with "[$Hmod $Hfn $HA $HB $HL $HR HQ]"); [reflexivity|reflexivity|].
    iIntros (ft Hft) "HA HB HL HR Hret".
    iApply Hft. iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. simpl. iNext. iApply ("HQ" with "HA HB HL HR Hret").
  Qed.
End DefaultComparator.

Section DefaultComparatorDecision.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_ulong_minmax maximum (la ra l r : ptr) ql qr qal qar left right (Q : ptr -> epred) :
    let A := stock_ulong_refR la l qal in let B := stock_ulong_refR ra r qar in
    let L := (l |-> primR Tulong ql (Vint left))%I in
    let R := (r |-> primR Tulong qr (Vint right))%I in
    let Selected := if stock_ulong_choose_b maximum left right then r else l in
    denoteModule stock_decision_tu ** reference_to stock_ulong_comp_type (_global (stock_ulong_comp_name maximum)) **
    A ** B ** L ** R **
    (Forall rp : ptr, A -* B -* L -* R -* rp |-> primR (Tref Tulong) 1$m (Vref Selected) -* Q rp)
    |-- wp_func stock_decision_tu (stock_ulong_minmax_ast maximum) [la; ra] Q.
  Proof. apply wp_stock_ulong_minmax_in; [reflexivity|exact stock_ulong_less_in_tu|exact stock_ulong_less_struct_in_tu|exact stock_ulong_less_ctor_in_tu|exact stock_ulong_less_dtor_in_tu|exact stock_ulong_comp_in_tu|..]. Qed.
End DefaultComparatorDecision.
