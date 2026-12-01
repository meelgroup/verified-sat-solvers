From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From skylabs.lang.cpp.logic Require Import builtins.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockQueueCallerProof StockControlVectorProof.

Open Scope Z_scope.

Definition stock_seen_type := Tnamed stock_seen_class.
Definition stock_move_arg_type (cls : globname) := Trv_ref (Tnamed cls).
Definition stock_move_arg_name := localname.anon 0.
Definition stock_move_arg cls := Evar stock_move_arg_name (stock_move_arg_type cls).
Definition stock_move_base cls :=
  Eexplicit_cast cast_style.static (stock_move_arg_type cls)
    (Ecast (Cnoop (stock_move_arg_type cls)) (stock_move_arg cls)).
Definition stock_move_member cls field ty :=
  Emember false (stock_move_base cls) (field_name.Id field) false ty.
Definition stock_move_read cls field := Ecast Cl2r (stock_move_member cls field Tint).
Definition stock_seen_move_name := Nscoped stock_seen_class (Nctor [stock_move_arg_type stock_seen_class]).
Definition stock_seen_move_ast :=
  Build_Ctor stock_seen_class [(stock_move_arg_name, stock_move_arg_type stock_seen_class)]
    CC_C Ar_Definite exception_spec.NoThrow
    (Some (CompilerProvided ([
      Build_Initializer (InitField (field_name.Id "count")) (stock_move_read stock_seen_class "count");
      Build_Initializer (InitField (field_name.Id "trail")) (stock_move_read stock_seen_class "trail")
    ], Sseq []))).
Definition stock_level_move_seen :=
  Econstructor stock_seen_move_name [stock_move_member stock_level_class "seen" stock_seen_type] stock_seen_type.
Definition stock_level_move_name := Nscoped stock_level_class (Nctor [stock_move_arg_type stock_level_class]).
Definition stock_level_move_ast :=
  Build_Ctor stock_level_class [(stock_move_arg_name, stock_move_arg_type stock_level_class)]
    CC_C Ar_Definite exception_spec.NoThrow
    (Some (CompilerProvided ([
      Build_Initializer (InitField (field_name.Id "decision")) (stock_move_read stock_level_class "decision");
      Build_Initializer (InitField (field_name.Id "trail")) (stock_move_read stock_level_class "trail");
      Build_Initializer (InitField (field_name.Id "seen")) stock_level_move_seen
    ], Sseq []))).

Lemma stock_seen_move_in_tu :
  stock_decision_tu.(symbols) !! stock_seen_move_name = Some (Oconstructor stock_seen_move_ast).
Proof. vm_compute. reflexivity. Qed.
Lemma stock_level_move_in_tu :
  stock_decision_tu.(symbols) !! stock_level_move_name = Some (Oconstructor stock_level_move_ast).
Proof. vm_compute. reflexivity. Qed.

Definition stock_seen_struct :=
  Build_Struct []
    [mkMember (field_name.Id "count") Tint false None (Build_LayoutInfo 0);
     mkMember (field_name.Id "trail") Tint false None (Build_LayoutInfo 32)]
    [] [] (Nscoped stock_seen_class Ndtor) true None POD 8 4.
Definition stock_level_struct :=
  Build_Struct []
    [mkMember (field_name.Id "decision") Tint false None (Build_LayoutInfo 0);
     mkMember (field_name.Id "trail") Tint false None (Build_LayoutInfo 32);
     mkMember (field_name.Id "seen") stock_seen_type false None (Build_LayoutInfo 64)]
    [] [] (Nscoped stock_level_class Ndtor) true None Standard 16 4.
Lemma stock_seen_struct_in_tu :
  stock_decision_tu.(types) !! stock_seen_class = Some (Gstruct stock_seen_struct).
Proof. vm_compute. reflexivity. Qed.
Lemma stock_level_struct_in_tu :
  stock_decision_tu.(types) !! stock_level_class = Some (Gstruct stock_level_struct).
Proof. vm_compute. reflexivity. Qed.

Section LevelData.
  Context `{Σ : cpp_logic} {σ : genv}.

  Lemma stock_level_identity_empty_in tu cls s incl path :
    tu ⊧ σ ->
    tu.(types) !! cls = Some (Gstruct s) ->
    s.(s_bases) = [] -> has_vtable s = false ->
    derivationsR tu incl cls path 1$m -|- emp.
  Proof.
    intros Hmodel Hlookup Hbases Hv.
    pose proof (sub_module_preserves_gstruct _ _ _ _ (genv_compat_submodule _ _ Hmodel)
      Hlookup) as Hstruct.
    unfold derivationsR. rewrite NM.cardinal_1.
    pose proof (@NM.elements_1 _ (types _) cls (Gstruct s)
      (@NM.find_2 _ _ _ _ Hstruct)) as Hin.
    destruct (NM.elements (types (genv_tu σ))) as [|entry more]; [inversion Hin|].
    cbn [length func.derivationsR']. rewrite Hlookup Hbases.
    destruct incl; cbn [andb]; rewrite ?Hv;
      change ((emp : Rep) ** emp -|- emp); apply bi.emp_sep.
  Qed.

  Lemma stock_level_identity_empty cls s incl path :
    stock_decision_tu ⊧ σ ->
    stock_decision_tu.(types) !! cls = Some (Gstruct s) ->
    s.(s_bases) = [] -> has_vtable s = false ->
    derivationsR stock_decision_tu incl cls path 1$m -|- emp.
  Proof. apply stock_level_identity_empty_in. Qed.

  Definition stock_level_int_fieldR cls (object : ptr) field q value :=
    (object ,, _field (Field cls (field_name.Id field)) |-> primR Tint q$m (Vint value))%I.
  Definition stock_seen_moveR (seen : ptr) q count trail :=
    (seen |-> structR stock_seen_class q$m **
     stock_level_int_fieldR stock_seen_class seen "count" q count **
     stock_level_int_fieldR stock_seen_class seen "trail" q trail)%I.
  Definition stock_level_moveR (level : ptr) q literal trail count min_trail :=
    (level |-> structR stock_level_class q$m **
     stock_level_int_fieldR stock_level_class level "decision" q literal **
     stock_level_int_fieldR stock_level_class level "trail" q trail **
     stock_seen_moveR (stock_seen_address level) q count min_trail)%I.

  Local Lemma wp_stock_move_base ρ cls (arg src : ptr) q K :
    _local ρ stock_move_arg_name = arg ->
    let A := (arg |-> primR (Tref (Tnamed cls)) 1$m (Vref src))%I in
    let S := (src |-> structR cls q$m)%I in
    A ** S ** (A -* S -* K src FreeTemps.id)
    |-- wp_xval stock_decision_tu ρ (stock_move_base cls) K.
  Proof.
    intros Hlocal A S. iIntros "(HA & HS & HK)". unfold stock_move_base, stock_move_arg.
    iApply wp_xval_explicit_cast. iApply wp_xval_cast_noop.
    iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_var. rewrite Hlocal. cbn [read_decl stock_move_arg_type erase_qualifiers].
    iExists src. iSplit; [iExists (cQp.mk false 1); iFrame|].
    iDestruct (structR_reference_to with "HS") as "#Href".
    iSplitR; [iExact "Href"|]. iApply ("HK" with "HA HS").
  Qed.

  Local Lemma wp_stock_move_read ρ cls (arg src : ptr) field qo q value K :
    _local ρ stock_move_arg_name = arg ->
    let A := (arg |-> primR (Tref (Tnamed cls)) 1$m (Vref src))%I in
    let S := (src |-> structR cls qo$m)%I in
    let F := stock_level_int_fieldR cls src field q value in
    A ** S ** F ** (A -* S -* F -* K (Vint value) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ (stock_move_read cls field) K.
  Proof.
    intros Hlocal A S F. iIntros "(HA & HS & HF & HK)". unfold stock_move_read, stock_move_member.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_xval; [reflexivity|].
    iApply wp_xval_member; [reflexivity|].
    iApply (wp_stock_move_base with "[$HA $HS HF HK]"); [exact Hlocal|].
    iIntros "HA HS". cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tint _) with "HF") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vint value). iSplit.
    - iExists (cQp.mk false q). iFrame "HF".
    - iApply ("HK" with "HA HS HF").
  Qed.

  Theorem wp_stock_seen_move_ctor (dst arg src : ptr) q count trail (Q : ptr -> epred) :
    let A := (arg |-> primR (Tref stock_seen_type) 1$m (Vref src))%I in
    let S := stock_seen_moveR src q count trail in
    let D := stock_seen_moveR dst 1 count trail in
    denoteModule stock_decision_tu ** dst |-> tblockR stock_seen_type 1$m ** A ** S **
    (Forall rp : ptr, A -* S -* D -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_ctor stock_decision_tu stock_seen_move_ast [dst; arg] Q.
  Proof.
    intros A S D. iIntros "(#Hmod & Hstorage & HA & (HS & HC & HT) & HQ)".
    iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iApply wp_ctor_intro. unfold stock_seen_move_ast. cbn.
    iFrame "Hstorage". iNext. iIntros "_". unfold wp_init_identity.
    rewrite (stock_level_identity_empty _ _ false [] Hmodel stock_seen_struct_in_tu eq_refl eq_refl)
      (stock_level_identity_empty _ _ true [stock_seen_class] Hmodel stock_seen_struct_in_tu eq_refl eq_refl) !_at_emp.
    iSplitR; [done|]. iIntros "_".
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_move_read with "[$HA $HS $HC HT HQ]"); [reflexivity|].
    iIntros "HA HS HC Hcount". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hcount".
    iApply (ft_nop_id stock_decision_tu).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_move_read with "[$HA $HS $HT HC Hcount HQ]"); [reflexivity|].
    iIntros "HA HS HT Htrail". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Htrail".
    iApply (ft_nop_id stock_decision_tu). iIntros "HD".
    iApply wp_seq. iApply wp_block_nil.
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn_void /Kreturn_void_inner /=.
    iNext. iIntros (rp) "Hret".
    iApply ("HQ" with "HA [$HS $HC $HT] [$HD $Hcount $Htrail] Hret").
  Qed.

  Local Lemma wp_stock_level_move_seen_init ρ (dst arg src : ptr) q count min_trail K :
    _local ρ stock_move_arg_name = arg ->
    let A := (arg |-> primR (Tref stock_level_type) 1$m (Vref src))%I in
    let O := (src |-> structR stock_level_class q$m)%I in
    let S := stock_seen_moveR (stock_seen_address src) q count min_trail in
    let D := stock_seen_moveR dst 1 count min_trail in
    denoteModule stock_decision_tu ** A ** O ** S **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* A -* O -* S -* D -* K ft)
    |-- wp_initialize stock_decision_tu ρ stock_seen_type dst stock_level_move_seen K.
  Proof.
    intros Hlocal A O S D. iIntros "(#Hmod & HA & HO & HS & HK)".
    iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iApply wp_initialize_intro. cbn [qual_norm]. unfold stock_level_move_seen.
    iApply wp_init_constructor; [reflexivity|]. unfold wp_args. cbn.
    iIntros (pre post e Hargs).
    destruct pre as [|first [|more ?]]; inversion Hargs; subst post e; simpl.
    iIntros (ps). iApply wp_initialize_intro. cbn [qual_norm].
    iApply wp_glval_xval; [reflexivity|]. unfold stock_move_member.
    iApply wp_xval_member; [reflexivity|].
    iApply (wp_stock_move_base with "[$HA $HO HS HK]"); [exact Hlocal|].
    iIntros "HA HO". cbn [read_decl erase_qualifiers].
    iDestruct "HS" as "(HS & HSC & HST)".
    iDestruct (structR_reference_to with "HS") as "#Hseen".
    iSplitR; [iExact "Hseen"|]. iIntros "Harg".
    iNext. iIntros "Hstorage".
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_seen_move_in_tu with "Hmod") as "#Hctor".
    iEval (unfold denoteSymbol; cbn [stock_seen_move_ast c_body]; rewrite _at_as_Rep) in "Hctor".
    iDestruct (ctor_at_ok stock_decision_tu Hmodel stock_seen_move_ast (_global stock_seen_move_name)
      with "Hctor") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_seen_move_ctor dst ps (stock_seen_address src) q count min_trail
      with "[$Hmod $Hstorage $Harg HA HO HS HSC HST HK]").
    iSplitL "HS HSC HST"; [iFrame|].
    iIntros (result) "Harg HS HD Hret".
    rewrite -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (rewrite primR_anyR) in "Harg". iFrame "Harg".
    iApply interp_intro_id. iFrame "Hret".
    iApply ("HK" with "[] HA HO HS HD").
    iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  (** The compiler-provided move constructs a fresh Level in the supplied
      storage, preserving all four integers and the source object. *)
  Theorem wp_stock_level_move_ctor (dst arg src : ptr) q literal trail count min_trail (Q : ptr -> epred) :
    let A := (arg |-> primR (Tref stock_level_type) 1$m (Vref src))%I in
    let S := stock_level_moveR src q literal trail count min_trail in
    let D := stock_level_moveR dst 1 literal trail count min_trail in
    denoteModule stock_decision_tu ** dst |-> tblockR stock_level_type 1$m ** A ** S **
    (Forall rp : ptr, A -* S -* D -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_ctor stock_decision_tu stock_level_move_ast [dst; arg] Q.
  Proof.
    intros A S D. iIntros "(#Hmod & Hstorage & HA & (HS & HC & HT & Hseen) & HQ)".
    iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iApply wp_ctor_intro. unfold stock_level_move_ast. cbn.
    iFrame "Hstorage". iNext. iIntros "_". unfold wp_init_identity.
    rewrite (stock_level_identity_empty _ _ false [] Hmodel stock_level_struct_in_tu eq_refl eq_refl)
      (stock_level_identity_empty _ _ true [stock_level_class] Hmodel stock_level_struct_in_tu eq_refl eq_refl) !_at_emp.
    iSplitR; [done|]. iIntros "_".
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_move_read with "[$HA $HS $HC HT Hseen HQ]"); [reflexivity|].
    iIntros "HA HS HC Hdecision". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hdecision".
    iApply (ft_nop_id stock_decision_tu).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_move_read with "[$HA $HS $HT HC Hdecision Hseen HQ]"); [reflexivity|].
    iIntros "HA HS HT Htrail". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Htrail".
    iApply (ft_nop_id stock_decision_tu).
    iApply (wp_stock_level_move_seen_init _ (stock_seen_address dst) arg src q count min_trail
      with "[$Hmod $HA $HS $Hseen HC HT Hdecision Htrail HQ]"); [reflexivity|].
    iIntros (ft Hft) "HA HS Hseen Hdest". iApply Hft.
    iIntros "HD". iApply wp_seq. iApply wp_block_nil.
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn_void /Kreturn_void_inner /=.
    iNext. iIntros (rp) "Hret".
    iApply ("HQ" with "HA [$HS $HC $HT $Hseen] [$HD $Hdecision $Htrail $Hdest] Hret").
  Qed.
End LevelData.

Definition stock_level_move_ref := stock_move_arg_type stock_level_class.
Definition stock_level_placement_initializer :=
  Econstructor stock_level_move_name [stock_control_forward] stock_level_type.
Definition stock_level_allocator_class : globname :=
  Ninst "std::__1::allocator"%cpp_name [Atype stock_level_type].
Definition stock_level_allocator_construct_name :=
  Ninst (Nscoped stock_level_allocator_class (Nfunction function_qualifiers.N "construct"
    [stock_level_pointer; stock_level_move_ref])) [Atype stock_level_type; Apack [Atype stock_level_type]].
Definition stock_level_storage_pointer := Tptr Tvoid.
Definition stock_level_placement_new_name :=
  Nglobal (Nop function_qualifiers.N (OONew false) [Tulong; stock_level_storage_pointer]).
Definition stock_level_storage_expr :=
  Eexplicit_cast cast_style.c stock_level_storage_pointer
    (Ecast (Cnoop stock_level_storage_pointer)
      (Ecast (Cbitcast stock_level_storage_pointer)
        (Ecast Cl2r (Evar "__p" stock_level_pointer)))).
Definition stock_level_placement_new :=
  Enew (stock_level_placement_new_name,
    Tfunction (@FunctionType type CC_C Ar_Definite stock_level_storage_pointer
      [Tulong; stock_level_storage_pointer]))
    [stock_level_storage_expr] new_form.NonAllocating stock_level_type None
    (Some stock_level_placement_initializer).
Definition stock_level_allocator_construct_ast :=
  Build_Method Tvoid stock_level_allocator_class QM [("__p", stock_level_pointer); ("__args", stock_level_move_ref)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq [Sexpr stock_level_placement_new]))).

Lemma stock_level_allocator_construct_in_tu :
  stock_decision_tu.(symbols) !! stock_level_allocator_construct_name = Some (Omethod stock_level_allocator_construct_ast).
Proof. vm_compute. reflexivity. Qed.

Definition stock_level_reference := Tref stock_level_type.
Definition stock_level_forward_ast :=
  Build_Func stock_level_move_ref [("__t", stock_level_reference)]%pstring
    CC_C Ar_Definite exception_spec.NoThrow (Some (Builtin "forward")).

Lemma stock_level_forward_in_tu :
  stock_decision_tu.(symbols) !! stock_control_forward_name = Some (Ofunction stock_level_forward_ast).
Proof. vm_compute. reflexivity. Qed.

Section ForwardLevel.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_level_forward_func (arg src : ptr) (Q : ptr -> epred) :
    let A := (arg |-> primR stock_level_reference 1$m (Vref src))%I in
    A ** (Forall rp : ptr, A -* rp |-> primR stock_level_reference 1$m (Vref src) -* Q rp)
    |-- wp_func stock_decision_tu stock_level_forward_ast [arg] Q.
  Proof.
    intros A. iIntros "[HA HQ]". iApply wp_func_intro. unfold stock_level_forward_ast. cbn.
    iApply wp_builtin_func_intro. cbn [read_args].
    iExists (Vref src). iSplit.
    - iExists (cQp.mk false 1). iFrame "HA".
    - iApply wp_forward; [right; reflexivity|].
      iIntros (rp) "HR". iApply ("HQ" with "HA HR").
  Qed.

  Lemma wp_stock_level_forward ρ (arg src : ptr) q K :
    _local ρ "__args" = arg ->
    let F := reference_to stock_control_forward_type (_global stock_control_forward_name) in
    let A := (arg |-> primR stock_level_reference q$m (Vref src))%I in
    denoteModule stock_decision_tu ** F ** A **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* A -* K src ft)
    |-- wp_xval stock_decision_tu ρ stock_control_forward K.
  Proof.
    intros Hlocal F A. iIntros "(#Hmod & #Hfn & HA & HK)".
    unfold stock_control_forward. iApply wp_xval_call.
    unfold wp_call. iIntros "%Hmodel".
    cbn [stock_control_forward_type]. unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_builtin2fun_cpp. iApply wp_lval_global.
    cbn [read_decl erase_qualifiers]. iSplitR; [iExact "Hfn"|].
    iExists (_global stock_control_forward_name). iSplitR; [done|].
    iIntros (pre post argument Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post argument; simpl.
    iIntros (pa). iApply wp_initialize_intro. cbn [qual_norm].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_var.
    rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iExists src. iSplit; [iExists (cQp.mk false q); iFrame "HA"|].
    iIntros "Harg". iNext.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_level_forward_in_tu with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_level_forward_ast f_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok stock_decision_tu Hmodel stock_level_forward_ast
      (_global stock_control_forward_name) with "Hcode") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_level_forward_func with "[$Harg HA HK]").
    iIntros (rp) "Harg HR".
    rewrite -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (rewrite primR_anyR) in "Harg". iFrame "Harg".
    iApply interp_intro_id.
    iExists src. iFrame "HR".
    iApply ("HK" with "[] HA"). iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.
End ForwardLevel.

Section PlacementInitialization.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** The initializer of the pinned placement-new expression, including
      the forwarding call to the live source Level. *)
  Theorem wp_stock_level_placement_initializer ρ (dst arg src : ptr) q qarg literal trail count min_trail
      (Frame : mpred) K :
    _local ρ "__args" = arg ->
    let F := reference_to stock_control_forward_type (_global stock_control_forward_name) in
    let A := (arg |-> primR stock_level_reference qarg$m (Vref src))%I in
    let S := stock_level_moveR src q literal trail count min_trail in
    let D := stock_level_moveR dst 1 literal trail count min_trail in
    denoteModule stock_decision_tu ** F ** A ** S ** Frame **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* A -* S -* D -* Frame -* K ft)
    |-- wp_initialize stock_decision_tu ρ stock_level_type dst stock_level_placement_initializer K.
  Proof.
    intros Hlocal F A S D. iIntros "(#Hmod & #Hfn & HA & HS & HF & HK)".
    iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iApply wp_initialize_intro. cbn [qual_norm]. unfold stock_level_placement_initializer.
    iApply wp_init_constructor; [reflexivity|]. unfold wp_args. cbn.
    iIntros (pre post e Hargs).
    destruct pre as [|first [|more ?]]; inversion Hargs; subst post e; simpl.
    iIntros (pa). iApply wp_initialize_intro. cbn [qual_norm].
    iApply wp_glval_xval; [reflexivity|].
    iApply (wp_stock_level_forward with "[$Hmod $Hfn $HA HS HF HK]"); [exact Hlocal|].
    iIntros (ft Hft) "HA Harg". iNext. iIntros "Hstorage".
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_level_move_in_tu with "Hmod") as "#Hctor".
    iEval (unfold denoteSymbol; cbn [stock_level_move_ast c_body]; rewrite _at_as_Rep) in "Hctor".
    iDestruct (ctor_at_ok stock_decision_tu Hmodel stock_level_move_ast (_global stock_level_move_name)
      with "Hctor") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_level_move_ctor dst pa src q literal trail count min_trail
      with "[$Hmod $Hstorage $Harg $HS HA HF HK]").
    iIntros (result) "Harg HS HD Hret".
    rewrite -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (rewrite primR_anyR) in "Harg". iFrame "Harg".
    iApply interp_intro_id. iFrame "Hret".
    iApply ("HK" with "[] HA HS HD HF").
    iPureIntro. repeat apply ft_nop_seq; first [exact Hft|apply ft_nop_id].
  Qed.
End PlacementInitialization.

Definition stock_placement_result :=
  Ecast Cl2r (Evar "__p" stock_level_storage_pointer).
Definition stock_placement_operator_ast :=
  Build_Func stock_level_storage_pointer [(localname.anon 0, Tulong); ("__p"%pstring, stock_level_storage_pointer)]
    CC_C Ar_Definite exception_spec.NoThrow (Some (Impl (Sseq [Sreturn (Some stock_placement_result)]))).

Lemma stock_placement_operator_in_tu :
  stock_decision_tu.(symbols) !! stock_level_placement_new_name = Some (Ofunction stock_placement_operator_ast).
Proof. vm_compute. reflexivity. Qed.

Section PlacementOperator.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_placement_result tu ρ (arg storage : ptr) q K :
    _local ρ "__p" = arg ->
    let A := (arg |-> primR stock_level_storage_pointer q$m (Vptr storage))%I in
    A ** (A -* K (Vptr storage) FreeTemps.id)
    |-- wp_operand tu ρ stock_placement_result K.
  Proof.
    intros Hlocal A. iIntros "[HA HK]". unfold stock_placement_result.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_var. rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to stock_level_storage_pointer arg) with "HA") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vptr storage). iSplit.
    - iExists (cQp.mk false q). iFrame "HA".
    - iApply ("HK" with "HA").
  Qed.

  Theorem wp_stock_placement_operator tu (size_arg arg storage : ptr) q (Q : ptr -> epred) :
    let A := (arg |-> primR stock_level_storage_pointer q$m (Vptr storage))%I in
    A ** (Forall rp : ptr, A -* rp |-> primR stock_level_storage_pointer 1$m (Vptr storage) -* Q rp)
    |-- wp_func tu stock_placement_operator_ast [size_arg; arg] Q.
  Proof.
    intros A. iIntros "[HA HQ]".
    iApply wp_func_intro. unfold stock_placement_operator_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_placement_result with "[$HA HQ]"); [reflexivity|].
    iIntros "HA HR". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HR".
    iApply (ft_nop_id tu). iNext.
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. cbn. iNext. iApply ("HQ" with "HA HR").
  Qed.

  Local Lemma wp_stock_placement_storage_arg ρ (arg storage : ptr) q K :
    _local ρ "__p" = arg ->
    let A := (arg |-> primR stock_level_pointer q$m (Vptr storage))%I in
    A ** (Forall pa : ptr, A -* pa |-> primR stock_level_storage_pointer 1$m (Vptr storage) -* K pa FreeTemps.id)
    |-- call.wp_arg stock_decision_tu ρ stock_level_storage_pointer stock_level_storage_expr K.
  Proof.
    intros Hlocal A. iIntros "[HA HK]". iIntros (pa).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    unfold stock_level_storage_expr. iApply wp_operand_explicit_cast.
    iApply wp_operand_cast_noop. iApply wp_operand_cast_bitcast.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_var. rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to stock_level_pointer arg) with "HA") as "#Href".
    iDestruct (observe (has_type (Vptr storage) stock_level_pointer) with "HA") as "#Htype".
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

  Local Lemma wp_stock_placement_size_arg ρ K :
    (Forall pn : ptr, pn |-> primR Tulong 1$m (Vint 16) -* K pn FreeTemps.id)
    |-- call.wp_arg stock_decision_tu ρ Tulong (Eint 16 Tulong) K.
  Proof.
    iIntros "HK". iIntros (pn).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply wp_operand_int. iSplit.
    - iPureIntro. rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia.
    - iIntros "HN". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HN".
      iApply ("HK" with "HN").
  Qed.

  Local Lemma wp_stock_placement_args ρ (arg storage : ptr) q K :
    _local ρ "__p" = arg ->
    let A := (arg |-> primR stock_level_pointer q$m (Vptr storage))%I in
    A ** (Forall (pn pa : ptr) ft, [| ft_nop stock_decision_tu ft |] -* A -*
      pn |-> primR Tulong 1$m (Vint 16) -* pa |-> primR stock_level_storage_pointer 1$m (Vptr storage) -*
      K [pn; pa] ft)
    |-- WPE.nd_seqs' 2
      [call.wp_arg stock_decision_tu ρ Tulong (Eint 16 Tulong);
       call.wp_arg stock_decision_tu ρ stock_level_storage_pointer stock_level_storage_expr] K.
  Proof.
    intros Hlocal A. iIntros "[HA HK]". simpl.
    iIntros (pre post arg_expr Hargs).
    destruct pre as [|first [|second [|more ?]]]; inversion Hargs; subst post arg_expr; simpl.
    - iApply wp_stock_placement_size_arg. iIntros (pn) "HN".
      iIntros (pre post arg_expr Hrest).
      destruct pre as [|next [|extra ?]]; inversion Hrest; subst post arg_expr; simpl.
      iApply (wp_stock_placement_storage_arg with "[$HA HN HK]"); [exact Hlocal|].
      iIntros (pa) "HA HP". iApply ("HK" with "[] HA HN HP").
      iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
    - iApply (wp_stock_placement_storage_arg with "[$HA HK]"); [exact Hlocal|].
      iIntros (pa) "HA HP".
      iIntros (pre post arg_expr Hrest).
      destruct pre as [|next [|extra ?]]; inversion Hrest; subst post arg_expr; simpl.
      iApply wp_stock_placement_size_arg. iIntros (pn) "HN".
      iApply ("HK" with "[] HA HN HP").
      iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.
End PlacementOperator.

Section PlacementStorage.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** Placement construction uses the caller's storage and returns the
      typed object and its storage provenance. *)
  Theorem wp_stock_level_placement_new ρ (pstore psource storage src : ptr)
      qstore qarg q literal trail count min_trail K :
    _local ρ "__p" = pstore -> _local ρ "__args" = psource ->
    size_of σ stock_level_type = Some 16%N ->
    align_of stock_level_type = Some 4%N ->
    storage <> nullptr ->
    let F := reference_to stock_control_forward_type (_global stock_control_forward_name) in
    let Store := (pstore |-> primR stock_level_pointer qstore$m (Vptr storage))%I in
    let Arg := (psource |-> primR stock_level_reference qarg$m (Vref src))%I in
    let Source := stock_level_moveR src q literal trail count min_trail in
    let Dest object := stock_level_moveR object 1 literal trail count min_trail in
    denoteModule stock_decision_tu ** F ** Store ** Arg ** Source **
    storage |-> blockR 16 1$m ** storage |-> alignedR 4 **
    (Forall (object : ptr) ft, [| ft_nop stock_decision_tu ft |] -* Store -* Arg -* Source -* Dest object -*
      provides_storage storage object stock_level_type -*
      object |-> new_token.R 1 (new_token.mk stock_level_type storage 0) -* K (Vptr object) ft)
    |-- wp_operand stock_decision_tu ρ stock_level_placement_new K.
  Proof.
    intros Hstore Hsource Hsize Halign Hnonzero F Store Arg Source Dest.
    iIntros "(#Hmod & #Hfn & HS & HA & Hsrc & Hblock & Halign & HK)".
    iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
    unfold stock_level_placement_new. iApply wp_operand_non_allocating_new; [reflexivity|].
    iExists (16%N), (4%N). iSplitR; [done|]. iSplitR; [done|].
    unfold wp_args. cbn.
    iApply (wp_stock_placement_args with "[$HS HA Hsrc Hblock Halign HK]"); [exact Hstore|].
    iIntros (pn pa ft Hft) "HS HN HP".
    iExists storage. iSplit.
    - iExists pn, pa. iSplitR; [done|]. iFrame "HP".
    - iNext.
      iDestruct (denoteModule_denoteSymbol _ _ _ stock_placement_operator_in_tu with "Hmod") as "#Hcode".
      iEval (unfold denoteSymbol; cbn [stock_placement_operator_ast f_body]; rewrite _at_as_Rep) in "Hcode".
      iDestruct (code_at_ok stock_decision_tu Hmodel stock_placement_operator_ast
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
      iApply (wp_stock_level_placement_initializer _ object psource src q qarg
        literal trail count min_trail (Store ** provides_storage storage object stock_level_type)%I
        with "[$Hmod $Hfn $HA $Hsrc $HS $Hprovenance HK]"); [exact Hsource|].
      iIntros (ft' Hft') "HA Hsrc HD (HS & Hprovenance) Htoken".
      iApply ("HK" with "[] HS HA Hsrc HD Hprovenance Htoken").
      iPureIntro. apply ft_nop_seq; assumption.
  Qed.

  Theorem wp_stock_level_allocator_construct (allocator pstore psource storage src : ptr)
      qstore qarg q literal trail count min_trail (Q : ptr -> epred) :
    size_of σ stock_level_type = Some 16%N ->
    align_of stock_level_type = Some 4%N ->
    storage <> nullptr ->
    let F := reference_to stock_control_forward_type (_global stock_control_forward_name) in
    let Store := (pstore |-> primR stock_level_pointer qstore$m (Vptr storage))%I in
    let Arg := (psource |-> primR stock_level_reference qarg$m (Vref src))%I in
    let Source := stock_level_moveR src q literal trail count min_trail in
    let Dest object := stock_level_moveR object 1 literal trail count min_trail in
    denoteModule stock_decision_tu ** F ** Store ** Arg ** Source **
    storage |-> blockR 16 1$m ** storage |-> alignedR 4 **
    (Forall (object rp : ptr), Store -* Arg -* Source -* Dest object -*
      provides_storage storage object stock_level_type -*
      object |-> new_token.R 1 (new_token.mk stock_level_type storage 0) -*
      rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_decision_tu stock_level_allocator_construct_ast [allocator; pstore; psource] Q.
  Proof.
    intros Hsize Halign Hnonzero F Store Arg Source Dest.
    iIntros "(#Hmod & #Hfn & HS & HA & Hsrc & Hblock & Halign & HQ)".
    iApply wp_method_intro. unfold stock_level_allocator_construct_ast. cbn. iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [HS HA Hsrc Hblock Halign HQ]");
      [iIntros (rt); iApply Kmeth_to_Kcleanup|].
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of is_bf_glvalue].
    iApply (wp_stock_level_placement_new with "[$Hmod $Hfn $HS $HA $Hsrc $Hblock $Halign HQ]");
      [reflexivity|reflexivity|exact Hsize|exact Halign|exact Hnonzero|].
    iIntros (object ft Hft) "HS HA Hsrc HD Hprovenance Htoken".
    iApply Hft. cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono. iApply wp_block_nil.
    iApply (Kmeth_void_normal Q
      (Store ** Arg ** Source ** Dest object ** provides_storage storage object stock_level_type **
       object |-> new_token.R 1 (new_token.mk stock_level_type storage 0))%I).
    iFrame "HS HA Hsrc HD Hprovenance Htoken".
    iIntros (rp) "(HS & HA & Hsrc & HD & Hprovenance & Htoken) Hret".
    iApply ("HQ" with "HS HA Hsrc HD Hprovenance Htoken Hret").
  Qed.
End PlacementStorage.

Definition stock_level_allocator_ref := Tref (Tnamed stock_level_allocator_class).
Definition stock_level_traits_class :=
  Ninst "std::__1::allocator_traits"%cpp_name [Atype (Tnamed stock_level_allocator_class)].
Definition stock_level_traits_construct_name :=
  Ninst (Nscoped stock_level_traits_class (Nfunction function_qualifiers.N "construct"
    [stock_level_allocator_ref; stock_level_pointer; stock_level_move_ref]))
    [Atype stock_level_type; Apack [Atype stock_level_type]; Avalue (Eint 0 Tint)].
Definition stock_level_traits_storage := Ecast Cl2r (Evar "__p" stock_level_pointer).
Definition stock_level_traits_construct_call :=
  Emember_call false (inl (stock_level_allocator_construct_name, Direct,
    Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [stock_level_pointer; stock_level_move_ref])))
    (Evar "__a" stock_level_allocator_ref) [stock_level_traits_storage; stock_control_forward].
Definition stock_level_traits_construct_ast :=
  Build_Func Tvoid [("__a", stock_level_allocator_ref); ("__p", stock_level_pointer);
      ("__args", stock_level_move_ref)]%pstring CC_C Ar_Definite exception_spec.MayThrow
    (Some (Impl (Sseq [Sexpr stock_level_traits_construct_call]))).

Lemma stock_level_traits_construct_in_tu :
  stock_decision_tu.(symbols) !! stock_level_traits_construct_name = Some (Ofunction stock_level_traits_construct_ast).
Proof. vm_compute. reflexivity. Qed.

Section TraitsConstruct.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_level_traits_storage_arg ρ (arg storage : ptr) q K :
    _local ρ "__p" = arg ->
    let P := (arg |-> primR stock_level_pointer q$m (Vptr storage))%I in
    P ** (Forall pa : ptr, P -* pa |-> primR stock_level_pointer 1$m (Vptr storage) -* K pa FreeTemps.id)
    |-- call.wp_arg stock_decision_tu ρ stock_level_pointer stock_level_traits_storage K.
  Proof.
    intros Hlocal P. iIntros "[HP HK]". iIntros (pa).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    unfold stock_level_traits_storage.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_var. rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to stock_level_pointer arg) with "HP") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vptr storage). iSplit.
    - iExists (cQp.mk false q). iFrame "HP".
    - iIntros "HA". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HA".
      iApply ("HK" with "HP HA").
  Qed.

  Local Lemma wp_stock_level_traits_source_arg ρ (arg src : ptr) q K :
    _local ρ "__args" = arg ->
    let A := (arg |-> primR stock_level_reference q$m (Vref src))%I in
    denoteModule stock_decision_tu **
    reference_to stock_control_forward_type (_global stock_control_forward_name) ** A **
    (Forall (pa : ptr) ft, [| ft_nop stock_decision_tu ft |] -* A -*
      pa |-> primR stock_level_reference 1$m (Vref src) -* K pa ft)
    |-- call.wp_arg stock_decision_tu ρ stock_level_move_ref stock_control_forward K.
  Proof.
    intros Hlocal A. iIntros "(#Hmod & #Hfn & HA & HK)". iIntros (pa).
    iApply wp_initialize_intro. cbn [qual_norm].
    iApply wp_glval_xval; [reflexivity|].
    iApply (wp_stock_level_forward with "[$Hmod $Hfn $HA HK]"); [exact Hlocal|].
    iIntros (ft Hft) "HA Harg".
    iApply ("HK" with "[] HA Harg"). iPureIntro.
    exact Hft.
  Qed.

  Local Lemma wp_stock_level_traits_args ρ (pstore psource storage src : ptr) qstore qarg K :
    _local ρ "__p" = pstore -> _local ρ "__args" = psource ->
    let P := (pstore |-> primR stock_level_pointer qstore$m (Vptr storage))%I in
    let A := (psource |-> primR stock_level_reference qarg$m (Vref src))%I in
    denoteModule stock_decision_tu **
    reference_to stock_control_forward_type (_global stock_control_forward_name) ** P ** A **
    (Forall (pp pa : ptr) ft, [| ft_nop stock_decision_tu ft |] -* P -* A -*
      pp |-> primR stock_level_pointer 1$m (Vptr storage) -*
      pa |-> primR stock_level_reference 1$m (Vref src) -* K [pp; pa] ft)
    |-- WPE.nd_seqs' 2
      [call.wp_arg stock_decision_tu ρ stock_level_pointer stock_level_traits_storage;
       call.wp_arg stock_decision_tu ρ stock_level_move_ref stock_control_forward] K.
  Proof.
    intros Hstore Hsource P A. iIntros "(#Hmod & #Hfn & HP & HA & HK)". simpl.
    iIntros (pre post arg Hargs).
    destruct pre as [|first [|second [|more ?]]]; inversion Hargs; subst post arg; simpl.
    - iApply (wp_stock_level_traits_storage_arg with "[$HP HA HK]"); [exact Hstore|].
      iIntros (pp) "HP Hstore".
      iIntros (pre post arg Hrest).
      destruct pre as [|next [|extra ?]]; inversion Hrest; subst post arg; simpl.
      iApply (wp_stock_level_traits_source_arg with "[$Hmod $Hfn $HA HP Hstore HK]"); [exact Hsource|].
      iIntros (pa ft Hft) "HA Harg".
      iApply ("HK" with "[] HP HA Hstore Harg").
      iPureIntro. repeat apply ft_nop_seq; first [exact Hft|apply ft_nop_id].
    - iApply (wp_stock_level_traits_source_arg with "[$Hmod $Hfn $HA HP HK]"); [exact Hsource|].
      iIntros (pa ft Hft) "HA Harg".
      iIntros (pre post arg Hrest).
      destruct pre as [|next [|extra ?]]; inversion Hrest; subst post arg; simpl.
      iApply (wp_stock_level_traits_storage_arg with "[$HP HA Harg HK]"); [exact Hstore|].
      iIntros (pp) "HP Hstore".
      iApply ("HK" with "[] HP HA Hstore Harg").
      iPureIntro. repeat apply ft_nop_seq; first [exact Hft|apply ft_nop_id].
  Qed.

  Theorem wp_stock_level_traits_construct (pref pstore psource allocator storage src : ptr)
      qref qstore qarg q literal trail count min_trail (Q : ptr -> epred) :
    size_of σ stock_level_type = Some 16%N ->
    align_of stock_level_type = Some 4%N ->
    storage <> nullptr ->
    let F := reference_to stock_control_forward_type (_global stock_control_forward_name) in
    let Ref := (pref |-> primR stock_level_allocator_ref qref$m (Vref allocator))%I in
    let Store := (pstore |-> primR stock_level_pointer qstore$m (Vptr storage))%I in
    let Arg := (psource |-> primR stock_level_reference qarg$m (Vref src))%I in
    let Source := stock_level_moveR src q literal trail count min_trail in
    let Dest object := stock_level_moveR object 1 literal trail count min_trail in
    denoteModule stock_decision_tu ** F ** Ref ** Store ** Arg ** Source **
    storage |-> blockR 16 1$m ** storage |-> alignedR 4 **
    (Forall (object rp : ptr), Ref -* Store -* Arg -* Source -* Dest object -*
      provides_storage storage object stock_level_type -*
      object |-> new_token.R 1 (new_token.mk stock_level_type storage 0) -*
      rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_func stock_decision_tu stock_level_traits_construct_ast [pref; pstore; psource] Q.
  Proof.
    intros Hsize Halign Hnonzero F Ref Store Arg Source Dest.
    iIntros "(#Hmod & #Hfn & HR & HS & HA & Hsrc & Hblock & Halign & HQ)".
    iApply wp_func_intro. unfold stock_level_traits_construct_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard, stock_level_traits_construct_call. cbn [valcat_of type_of is_value_type].
    iApply wp_operand_member_call; [reflexivity|]. unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    cbn [read_arrow]. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_var. cbn [_local read_decl].
    iExists allocator. iSplit; [iExists (cQp.mk false qref); iFrame "HR"|].
    iApply (wp_stock_level_traits_args with "[$Hmod $Hfn $HS $HA HR Hsrc Hblock Halign HQ]");
      [reflexivity|reflexivity|].
    iIntros (pp pa ft Hft) "HS HA Hpp Hpa". unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_decision_tu stock_level_allocator_construct_name
      stock_level_allocator_construct_ast stock_level_allocator_class Tvoid
      [stock_level_pointer; stock_level_move_ref] [allocator; pp; pa]
      with "[$Hmod HR HS HA Hpp Hpa Hsrc Hblock Halign HQ]");
      [exact stock_level_allocator_construct_in_tu|reflexivity|eexists; reflexivity|].
    iApply (wp_stock_level_allocator_construct allocator pp pa storage src 1 1 q literal trail count min_trail
      with "[$Hmod $Hfn $Hpp $Hpa $Hsrc $Hblock $Halign HR HS HA HQ]");
      [exact Hsize|exact Halign|exact Hnonzero|].
    iIntros (object rp) "Hpp Hpa Hsrc HD Hprovenance Htoken Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_decision_tu
        (zip_with (fun '(ty, _) p => (ty, p))
          [(stock_level_pointer, stock_level_traits_storage); (stock_level_move_ref, stock_control_forward)]
          [pp; pa])) =
      (FreeTemps.delete None stock_level_move_ref pa >*>
        (FreeTemps.delete None stock_level_pointer pp >*> FreeTemps.id))%free) by reflexivity.
    rewrite Hdestroy -!interp_intro_seq -!interp_intro_delete.
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (rewrite primR_anyR) in "Hpa". iFrame "Hpa".
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Hpp". iFrame "Hpp".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists Vvoid. iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    iApply (ft_nop_seq stock_decision_tu _ _ Hft (ft_nop_id stock_decision_tu)).
    iApply wp_block_fupd_mono. iApply wp_block_nil.
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iIntros (rv) "Hret". iNext. iApply ("HQ" with "HR HS HA Hsrc HD Hprovenance Htoken Hret").
  Qed.
End TraitsConstruct.

Definition stock_seen_ctor_name := Nscoped stock_seen_class (Nctor []).
Definition stock_seen_ctor_ast :=
  Build_Ctor stock_seen_class [] CC_C Ar_Definite exception_spec.NoThrow
    (Some (CompilerProvided ([], Sseq []))).
Definition stock_level_ctor_name := Nscoped stock_level_class (Nctor [Tint; Tint]).
Definition stock_level_ctor_read name := Ecast Cl2r (Evar name Tint).
Definition stock_level_seen_init := Econstructor stock_seen_ctor_name [] stock_seen_type.
Definition stock_level_reset_call :=
  Emember_call true (inl (stock_level_reset_name, Direct,
    Tfunction (@FunctionType type CC_C Ar_Definite Tvoid []))) stock_level_this [].
Definition stock_level_ctor_ast :=
  Build_Ctor stock_level_class [("d", Tint); ("t", Tint)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined
      ([Build_Initializer (InitField (field_name.Id "decision")) (stock_level_ctor_read "d");
        Build_Initializer (InitField (field_name.Id "trail")) (stock_level_ctor_read "t");
        Build_Initializer (InitField (field_name.Id "seen")) stock_level_seen_init],
       Sseq [Sexpr stock_level_reset_call]))).

Lemma stock_seen_ctor_in_tu :
  stock_decision_tu.(symbols) !! stock_seen_ctor_name = Some (Oconstructor stock_seen_ctor_ast).
Proof. vm_compute. reflexivity. Qed.

Lemma stock_level_ctor_in_tu :
  stock_decision_tu.(symbols) !! stock_level_ctor_name = Some (Oconstructor stock_level_ctor_ast).
Proof. vm_compute. reflexivity. Qed.

Section LevelConstruction.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Definition stock_seen_uninitializedR (level : ptr) :=
    (stock_seen_structR level 1 ** stock_seen_unsetR level "count" ** stock_seen_unsetR level "trail")%I.

  Local Lemma stock_level_uninit_any (cell : ptr) :
    cell |-> uninitR Tint 1$m |-- cell |-> anyR Tint 1$m.
  Proof. apply _at_mono, uninitR_anyR. Qed.

  Local Lemma wp_stock_seen_ctor (level : ptr) (Q : ptr -> epred) :
    denoteModule stock_decision_tu ** stock_seen_address level |-> tblockR stock_seen_type 1$m **
    (Forall rp : ptr, stock_seen_uninitializedR level -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_ctor stock_decision_tu stock_seen_ctor_ast [stock_seen_address level] Q.
  Proof.
    iIntros "(#Hmod & Hstorage & HQ)".
    iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iApply wp_ctor_intro. unfold stock_seen_ctor_ast. cbn.
    iFrame "Hstorage". iNext. iIntros "_". unfold wp_init_identity.
    rewrite (stock_level_identity_empty _ _ false [] Hmodel stock_seen_struct_in_tu eq_refl eq_refl)
      (stock_level_identity_empty _ _ true [stock_seen_class] Hmodel stock_seen_struct_in_tu eq_refl eq_refl)
      !_at_emp.
    iSplitR; [done|]. iIntros "_".
    default_initialize_unfold. iIntros "HC". iModIntro. iApply interp_intro_id.
    iIntros "HT". iModIntro. iApply interp_intro_id.
    iIntros "HS". iApply wp_seq. iApply wp_block_nil.
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn_void /Kreturn_void_inner /=.
    iNext. iIntros (rp) "HR".
    iDestruct (stock_level_uninit_any with "HC") as "HC".
    iDestruct (stock_level_uninit_any with "HT") as "HT".
    iApply ("HQ" with "[$HS $HC $HT] HR").
  Qed.

  Local Lemma wp_stock_seen_init ρ (level : ptr) K :
    denoteModule stock_decision_tu ** (stock_seen_uninitializedR level -* K)
    |-- wp_initialize stock_decision_tu ρ stock_seen_type (stock_seen_address level) stock_level_seen_init
      (fun ft => interp stock_decision_tu ft K).
  Proof.
    iIntros "(#Hmod & HK)".
    iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iApply wp_initialize_intro. cbn [qual_norm]. unfold stock_level_seen_init.
    iApply wp_init_constructor; [reflexivity|]. unfold wp_args. cbn. iNext. iIntros "HB".
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_seen_ctor_in_tu with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_seen_ctor_ast c_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (ctor_at_ok stock_decision_tu Hmodel stock_seen_ctor_ast
      (_global stock_seen_ctor_name) with "Hcode") as "Hcall".
    iApply "Hcall". iApply (wp_stock_seen_ctor with "[$Hmod $HB HK]").
    iIntros (rp) "HS Hret". iApply interp_intro_id. iFrame "Hret".
    iApply (ft_nop_id stock_decision_tu). iApply ("HK" with "HS").
  Qed.

  Local Lemma wp_stock_level_ctor_read ρ name (arg : ptr) n K :
    _local ρ name = arg ->
    let A := (arg |-> primR Tint 1$m (Vint n))%I in
    A ** (A -* K (Vint n) FreeTemps.id) |-- wp_operand stock_decision_tu ρ (stock_level_ctor_read name) K.
  Proof.
    intros Harg A. iIntros "[HA HK]". unfold stock_level_ctor_read.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_var. rewrite Harg. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tint arg) with "HA") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vint n). iSplit.
    - iExists (cQp.mk false 1). iFrame "HA".
    - iApply ("HK" with "HA").
  Qed.

  Local Lemma wp_stock_level_ctor_reset ρ (level : ptr) (K : Kpred) :
    _this ρ = level ->
    let V := (level |-> structR stock_level_class 1$m)%I in
    let S := stock_seen_uninitializedR level in
    denoteModule stock_decision_tu ** V ** S **
    (V -* stock_seen_moveR (stock_seen_address level) 1 0 2147483647 -* K Normal)
    |-- wp_block stock_decision_tu ρ [Sexpr stock_level_reset_call] K.
  Proof.
    intros Hthis V S. iIntros "(#Hmod & HV & [HS [HC HT]] & HK)".
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard, stock_level_reset_call, stock_level_this. cbn [valcat_of type_of is_value_type].
    iApply wp_operand_member_call; [reflexivity|]. unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_level_class level 1 false
      with "[$HV HS HC HT HK]"); [exact Hthis|].
    iIntros "HV". cbn [nd_seqs wp.WPE.Mmap]. unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_decision_tu stock_level_reset_name stock_level_reset_ast
      stock_level_class Tvoid [] [level] with "[$Hmod HV HS HC HT HK]");
      [exact stock_level_reset_in_tu|reflexivity|eexists; reflexivity|].
    iApply (wp_stock_level_reset level 1 1 with "[$HV $HS $HC $HT HK]").
    iIntros (rp) "(HV & HS & HC & HT) Hret".
    iApply interp_intro_id. rewrite operand_receive.unlock. iExists Vvoid.
    iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    iApply (ft_nop_seq _ _ _ (ft_nop_id stock_decision_tu) (ft_nop_id stock_decision_tu)).
    iApply wp_block_fupd_mono. iApply wp_block_nil.
    iApply ("HK" with "HV [$HS $HC $HT]").
  Qed.

  Theorem wp_stock_level_ctor (level decision_arg trail_arg : ptr) decision trail (Q : ptr -> epred) :
    let D := (decision_arg |-> primR Tint 1$m (Vint decision))%I in
    let T := (trail_arg |-> primR Tint 1$m (Vint trail))%I in
    denoteModule stock_decision_tu ** level |-> tblockR stock_level_type 1$m ** D ** T **
    (Forall rp : ptr, D -* T -* stock_level_moveR level 1 decision trail 0 2147483647 -*
      rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_ctor stock_decision_tu stock_level_ctor_ast [level; decision_arg; trail_arg] Q.
  Proof.
    intros D T. iIntros "(#Hmod & Hstorage & HD & HT & HQ)".
    iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iApply wp_ctor_intro. unfold stock_level_ctor_ast. cbn.
    iFrame "Hstorage". iNext. iIntros "_". unfold wp_init_identity.
    rewrite (stock_level_identity_empty _ _ false [] Hmodel stock_level_struct_in_tu eq_refl eq_refl)
      (stock_level_identity_empty _ _ true [stock_level_class] Hmodel stock_level_struct_in_tu eq_refl eq_refl)
      !_at_emp.
    iSplitR; [done|]. iIntros "_".
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_level_ctor_read with "[$HD HT HQ]"); [reflexivity|].
    iIntros "HD HLd". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HLd".
    iApply interp_intro_id.
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_level_ctor_read with "[$HT HD HLd HQ]"); [reflexivity|].
    iIntros "HT HLt". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HLt".
    iApply interp_intro_id.
    iApply (wp_stock_seen_init with "[$Hmod HD HT HLd HLt HQ]"). iIntros "Hseen HV".
    iApply wp_seq.
    iApply (wp_stock_level_ctor_reset with "[$Hmod $HV $Hseen HD HT HLd HLt HQ]"); [reflexivity|].
    iIntros "HV Hseen".
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn_void /Kreturn_void_inner /=.
    iNext. iIntros (rp) "HRet".
    iApply ("HQ" with "HD HT [$HV $HLd $HLt $Hseen] HRet").
  Qed.
End LevelConstruction.
