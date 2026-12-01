From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockQueueCallerProof
  StockScoreRemovalProof StockControlVectorProof StockControlAnnotationProof StockControlExtremumProof
  StockControlLimitsProof StockControlConstructProof StockLevelMoveProof StockScoreShrinkProof.

Open Scope Z_scope.

Definition stock_control_recommend_name : obj_name :=
  Nscoped stock_control_vector_class
    (Nfunction function_qualifiers.Nc "__recommend" [Tulong]).
Definition stock_control_max_size_name : obj_name :=
  Nscoped stock_control_vector_class (Nfunction function_qualifiers.Nc "max_size" []).
Definition stock_growth_read local ty := Ecast Cl2r (Evar local ty).
Definition stock_growth_request := stock_growth_read "__new_size" Tulong.
Definition stock_growth_limit := stock_growth_read "__ms" (Tconst Tulong).
Definition stock_growth_current := stock_growth_read "__cap" (Tconst Tulong).
Definition stock_growth_two := Ecast (Cintegral Tulong) (Eint 2 Tint).
Definition stock_growth_half_limit := Ebinop Bdiv stock_growth_limit stock_growth_two Tulong.
Definition stock_growth_double := Ebinop Bmul stock_growth_two stock_growth_current Tulong.
Definition stock_growth_request_exceeds := Ebinop Bgt stock_growth_request stock_growth_limit Tbool.
Definition stock_growth_at_half := Ebinop Bge stock_growth_current stock_growth_half_limit Tbool.
Definition stock_growth_return_limit := Sreturn (Some stock_growth_limit).
Definition stock_growth_length_error :=
  Sexpr (Ecall (Ecast Cfun2ptr
    (Emember_ignore true stock_control_const_this
      (Eglobal (Nscoped stock_control_vector_class
        (Nfunction function_qualifiers.N "__throw_length_error" []))
        (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid []))))) []).

Definition stock_growth_const_call name :=
  Emember_call true (inl (name, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tulong [])))
    stock_control_const_this [].
Definition stock_growth_max_ref := Tref (Tconst Tulong).
Definition stock_growth_max_name : obj_name :=
  Ninst (Nscoped "std::__1"%cpp_name
      (Nfunction function_qualifiers.N "max" [stock_growth_max_ref; stock_growth_max_ref]))
    [Atype Tulong].
Definition stock_growth_max_type :=
  Tfunction (@FunctionType type CC_C Ar_Definite stock_growth_max_ref
    [stock_growth_max_ref; stock_growth_max_ref]).
Definition stock_growth_double_temp :=
  Ematerialize_temp (Ecast (Cnoop (Tconst Tulong)) stock_growth_double) Lvalue.
Definition stock_growth_request_ref :=
  Ecast (Cnoop stock_growth_max_ref) (Evar "__new_size" Tulong).
Definition stock_growth_max_call :=
  Ecall (Ecast Cfun2ptr (Eglobal stock_growth_max_name stock_growth_max_type))
    [stock_growth_double_temp; stock_growth_request_ref].
Definition stock_growth_return_max_expr := Eandclean (Ecast Cl2r stock_growth_max_call).
Definition stock_control_recommend_ast :=
  Build_Method Tulong stock_control_vector_class QC [("__new_size", Tulong)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow (Some (UserDefined (Sseq [
      Sdecl [Dvar "__ms" (Tconst Tulong) (Some (stock_growth_const_call stock_control_max_size_name))];
      Sif None None stock_growth_request_exceeds stock_growth_length_error Sskip;
      Sdecl [Dvar "__cap" (Tconst Tulong) (Some (stock_growth_const_call stock_control_get_capacity_name))];
      Sif None None stock_growth_at_half stock_growth_return_limit Sskip;
      Sreturn (Some stock_growth_return_max_expr)]))).

Lemma stock_control_recommend_in_tu :
  stock_decision_tu.(symbols) !! stock_control_recommend_name = Some (Omethod stock_control_recommend_ast).
Proof. vm_compute. reflexivity. Qed.

Definition stock_growth_capacity cap limit requested :=
  if bool_decide (cap >= limit / 2) then limit else Z.max (2 * cap) requested.

Lemma stock_growth_capacity_bounds cap limit requested :
  0 <= cap < requested -> requested <= limit ->
  requested <= stock_growth_capacity cap limit requested <= limit.
Proof.
  intros Hcap Hr. unfold stock_growth_capacity.
  case_bool_decide; [lia|].
  assert (Hdiv : 2 * (limit / 2) <= limit) by (apply Z.mul_div_le; lia).
  lia.
Qed.

Section GrowthArithmetic.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma growth_ulong z :
    0 <= z <= 18446744073709551615 -> has_type_prop (Vint z) Tulong.
  Proof. rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia. Qed.

  Local Lemma wp_stock_growth_read_in tu ρ local ty (p : ptr) q z (P : mpred) K :
    _local ρ local = p -> (ty = Tulong \/ ty = Tconst Tulong) ->
    let A := (p |-> primR Tulong q (Vint z))%I in
    A ** P ** (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* A -* P -* K (Vint z) ft)
    |-- wp_operand tu ρ (stock_growth_read local ty) K.
  Proof.
    intros Hlocal [-> | ->] A;
      iIntros "(HA & HP & HK)";
      unfold stock_growth_read;
      iApply wp_operand_cast_l2r_prim;
      iApply wp_glval_lval; try reflexivity;
      iApply wp_lval_var; rewrite Hlocal; cbn [read_decl erase_qualifiers];
      iDestruct (observe (reference_to Tulong p) with "HA") as "#Href";
      iSplitR; try iExact "Href";
      iExists (Vint z); iSplit;
      [ iExists q; iFrame "HA"
      | iApply ("HK" with "[] HA HP"); iPureIntro; apply ft_nop_id
      | iExists q; iFrame "HA"
      | iApply ("HK" with "[] HA HP"); iPureIntro; apply ft_nop_id ].
  Qed.

  Local Lemma wp_stock_growth_two_in tu ρ (P : mpred) K :
    P ** (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* P -* K (Vint 2) ft)
    |-- wp_operand tu ρ stock_growth_two K.
  Proof.
    iIntros "[HP HK]". unfold stock_growth_two. iApply wp_operand_cast_integral.
    iApply (wp_op_int _ _ 2); [unfold int_bound; lia|].
    iExists (Vint 2). iSplitR.
    - iPureIntro. unfold conv_int. split; [apply int_bound_has_type; unfold int_bound; lia|reflexivity].
    - iApply ("HK" with "[] HP"). iPureIntro. apply ft_nop_id.
  Qed.

  Lemma wp_stock_growth_request_exceeds_in tu ρ (request_ptr limit_ptr : ptr) requested limit P K :
    _local ρ "__new_size" = request_ptr -> _local ρ "__ms" = limit_ptr ->
    0 <= requested <= 18446744073709551615 -> 0 <= limit <= 18446744073709551615 ->
    let R := (request_ptr |-> primR Tulong 1$m (Vint requested))%I in
    let L := (limit_ptr |-> primR Tulong (cQp.mk true 1) (Vint limit))%I in
    R ** L ** P **
    (Forall ft, [| ft_nop tu ft |] -* R -* L -* P -*
      K (Vbool (bool_decide (requested > limit))) ft)
    |-- wp_operand tu ρ stock_growth_request_exceeds K.
  Proof.
    intros Hreq Hlim Hrequested Hlimit R L. iIntros "(HR & HL & HP & HK)".
    unfold stock_growth_request_exceeds.
    iApply (wp_stock_heap_unsigned_binop_in tu _ Bgt _ _ requested limit Tulong Tbool _
      (R ** L ** P)%I with "[$HR $HL $HP HK]");
      [reflexivity|reflexivity|eexists; split; reflexivity| | | |].
    - eapply eval_gt; [typeclasses eauto|constructor|apply growth_ulong, Hrequested|apply growth_ulong, Hlimit].
    - intros Ke. iIntros "((HR & HL & HP) & HK)".
      iApply (wp_stock_growth_read_in tu ρ "__new_size" Tulong request_ptr (1$m) requested (L ** P)%I
        with "[$HR $HL $HP HK]"); [exact Hreq|auto|].
      iIntros (ft Hft) "HR (HL & HP)". iApply ("HK" with "[%] [$HR $HL $HP]"); exact Hft.
    - intros Ke. iIntros "((HR & HL & HP) & HK)".
      iApply (wp_stock_growth_read_in tu ρ "__ms" (Tconst Tulong) limit_ptr (cQp.mk true 1) limit (R ** P)%I
        with "[$HL $HR $HP HK]"); [exact Hlim|auto|].
      iIntros (ft Hft) "HL (HR & HP)". iApply ("HK" with "[%] [$HR $HL $HP]"); exact Hft.
    - iIntros (ft Hft) "(HR & HL & HP)". iApply ("HK" with "[%] HR HL HP"); exact Hft.
  Qed.

  Lemma wp_stock_growth_request_exceeds ρ (request_ptr limit_ptr : ptr) requested limit P K :
    _local ρ "__new_size" = request_ptr -> _local ρ "__ms" = limit_ptr ->
    0 <= requested <= 18446744073709551615 -> 0 <= limit <= 18446744073709551615 ->
    let R := (request_ptr |-> primR Tulong 1$m (Vint requested))%I in
    let L := (limit_ptr |-> primR Tulong (cQp.mk true 1) (Vint limit))%I in
    R ** L ** P **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* R -* L -* P -*
      K (Vbool (bool_decide (requested > limit))) ft)
    |-- wp_operand stock_decision_tu ρ stock_growth_request_exceeds K.
  Proof. apply wp_stock_growth_request_exceeds_in. Qed.

  Lemma wp_stock_growth_at_half_in tu ρ (cap_ptr limit_ptr : ptr) cap limit P K :
    _local ρ "__cap" = cap_ptr -> _local ρ "__ms" = limit_ptr ->
    0 <= cap <= 18446744073709551615 -> 0 <= limit <= 18446744073709551615 ->
    let C := (cap_ptr |-> primR Tulong (cQp.mk true 1) (Vint cap))%I in
    let L := (limit_ptr |-> primR Tulong (cQp.mk true 1) (Vint limit))%I in
    C ** L ** P **
    (Forall ft, [| ft_nop tu ft |] -* C -* L -* P -*
      K (Vbool (bool_decide (cap >= limit / 2))) ft)
    |-- wp_operand tu ρ stock_growth_at_half K.
  Proof.
    intros Hcap Hlim Hcount Hlimit C L. iIntros "(HC & HL & HP & HK)".
    assert (Hhalf : 0 <= limit / 2 <= 18446744073709551615).
    { split; [apply Z.div_pos|apply Z.div_le_upper_bound]; lia. }
    unfold stock_growth_at_half.
    iApply (wp_stock_heap_unsigned_binop_in tu _ Bge _ _ cap (limit / 2) Tulong Tbool _
      (C ** L ** P)%I with "[$HC $HL $HP HK]");
      [reflexivity|reflexivity|eexists; split; reflexivity| | | |].
    - eapply eval_ge; [typeclasses eauto|constructor|apply growth_ulong, Hcount|apply growth_ulong, Hhalf].
    - intros Ke. iIntros "((HC & HL & HP) & HK)".
      iApply (wp_stock_growth_read_in tu ρ "__cap" (Tconst Tulong) cap_ptr (cQp.mk true 1) cap (L ** P)%I
        with "[$HC $HL $HP HK]"); [exact Hcap|auto|].
      iIntros (ft Hft) "HC (HL & HP)". iApply ("HK" with "[%] [$HC $HL $HP]"); exact Hft.
    - intros Ke. unfold stock_growth_half_limit.
      iApply (wp_stock_heap_unsigned_binop_in tu _ Bdiv _ _ limit 2 Tulong Tulong _ (C ** L ** P)%I);
        [reflexivity|reflexivity|eexists; split; reflexivity| | |apply (wp_stock_growth_two_in tu)].
      + assert (Hquot : Z.quot limit 2 = limit / 2) by (apply Z.quot_div_nonneg; lia).
        rewrite -Hquot.
        refine (eval_div tu (ty:=Tulong) limit 2 _ _ _ _);
          [lia|apply growth_ulong, Hlimit|apply growth_ulong; lia|].
        rewrite Hquot. apply growth_ulong, Hhalf.
      + intros Klimit. iIntros "((HC & HL & HP) & HK)".
        iApply (wp_stock_growth_read_in tu ρ "__ms" (Tconst Tulong) limit_ptr (cQp.mk true 1) limit (C ** P)%I
          with "[$HL $HC $HP HK]"); [exact Hlim|right; reflexivity|].
        iIntros (ft Hft) "HL (HC & HP)". iApply ("HK" with "[%] [$HC $HL $HP]"); exact Hft.
    - iIntros (ft Hft) "(HC & HL & HP)". iApply ("HK" with "[%] HC HL HP"); exact Hft.
  Qed.

  Lemma wp_stock_growth_at_half ρ (cap_ptr limit_ptr : ptr) cap limit P K :
    _local ρ "__cap" = cap_ptr -> _local ρ "__ms" = limit_ptr ->
    0 <= cap <= 18446744073709551615 -> 0 <= limit <= 18446744073709551615 ->
    let C := (cap_ptr |-> primR Tulong (cQp.mk true 1) (Vint cap))%I in
    let L := (limit_ptr |-> primR Tulong (cQp.mk true 1) (Vint limit))%I in
    C ** L ** P **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* C -* L -* P -*
      K (Vbool (bool_decide (cap >= limit / 2))) ft)
    |-- wp_operand stock_decision_tu ρ stock_growth_at_half K.
  Proof. apply wp_stock_growth_at_half_in. Qed.

  Lemma wp_stock_growth_double_in tu ρ (cap_ptr : ptr) cap limit P K :
    _local ρ "__cap" = cap_ptr -> 0 <= cap < limit / 2 -> 0 <= limit <= 18446744073709551615 ->
    let C := (cap_ptr |-> primR Tulong (cQp.mk true 1) (Vint cap))%I in
    C ** P ** (Forall ft, [| ft_nop tu ft |] -* C -* P -* K (Vint (2 * cap)) ft)
    |-- wp_operand tu ρ stock_growth_double K.
  Proof.
    intros Hcap Hbound Hlimit C. iIntros "(HC & HP & HK)".
    assert (Hdouble : 0 <= 2 * cap <= limit).
    { pose proof (Z.mul_div_le limit 2 ltac:(lia)). lia. }
    unfold stock_growth_double.
    iApply (wp_stock_heap_unsigned_binop_in tu _ Bmul _ _ 2 cap Tulong Tulong _
      (C ** P)%I with "[$HC $HP HK]");
      [reflexivity|reflexivity|eexists; split; reflexivity| |apply (wp_stock_growth_two_in tu)| |].
    - eapply eval_mul.
      + apply growth_ulong; lia.
      + apply growth_ulong; lia.
      + cbn [arith_as]. symmetry. apply to_unsigned_bits_id. cbn. lia.
      + change (has_type_prop (Vint (2 * cap)) Tulong). apply growth_ulong; lia.
    - intros Ke. iIntros "((HC & HP) & HK)".
      iApply (wp_stock_growth_read_in tu ρ "__cap" (Tconst Tulong) cap_ptr (cQp.mk true 1) cap P
        with "[$HC $HP HK]"); [exact Hcap|auto|].
      iIntros (ft Hft) "HC HP". iApply ("HK" with "[%] [$HC $HP]"); exact Hft.
    - iIntros (ft Hft) "[HC HP]". iApply ("HK" with "[%] HC HP"); exact Hft.
  Qed.

  Lemma wp_stock_growth_double ρ (cap_ptr : ptr) cap limit P K :
    _local ρ "__cap" = cap_ptr -> 0 <= cap < limit / 2 -> 0 <= limit <= 18446744073709551615 ->
    let C := (cap_ptr |-> primR Tulong (cQp.mk true 1) (Vint cap))%I in
    C ** P ** (Forall ft, [| ft_nop stock_decision_tu ft |] -* C -* P -* K (Vint (2 * cap)) ft)
    |-- wp_operand stock_decision_tu ρ stock_growth_double K.
  Proof. apply wp_stock_growth_double_in. Qed.
End GrowthArithmetic.

Section GrowthMaximum.
  Context `{Σ : cpp_logic} {σ : genv}.
  Context (tu : translation_unit).
  Hypothesis Hver : language_version tu = lang_version.Cpp17.
  Hypothesis Hless : tu.(symbols) !! stock_ulong_less_name = Some (Omethod stock_ulong_less_ast).
  Hypothesis Hstruct : tu.(types) !! stock_ulong_less_class = Some (Gstruct stock_ulong_less_struct).
  Hypothesis Hctor : tu.(symbols) !! stock_ulong_less_ctor_name = Some (Oconstructor stock_ulong_less_ctor_ast).
  Hypothesis Hdtor : tu.(symbols) !! stock_ulong_less_dtor_name = Some (Odestructor stock_ulong_less_dtor_ast).
  Hypothesis Hcomp : forall maximum,
    tu.(symbols) !! stock_ulong_comp_name maximum = Some (Ofunction (stock_ulong_comp_ast maximum)).
  Hypothesis Hmax : tu.(symbols) !! stock_ulong_minmax_name true = Some (Ofunction (stock_ulong_minmax_ast true)).


  Definition growth_tempR (temp : ptr) value :=
    (temp |-> primR Tulong (cQp.mk true 1) (Vint value))%I.

  Definition growth_temp_cleanup_in temp value ft :=
    forall Q : epred, growth_tempR temp value ** Q |-- interp tu ft Q.

  Lemma growth_temp_cleanup_before_in temp value first rest :
    growth_temp_cleanup_in temp value first -> ft_nop tu rest ->
    growth_temp_cleanup_in temp value (first >*> rest)%free.
  Proof.
    intros Hfirst Hrest Q. rewrite -interp_intro_seq -Hfirst -Hrest. reflexivity.
  Qed.

  Lemma growth_temp_cleanup_after_in temp value first rest :
    ft_nop tu first -> growth_temp_cleanup_in temp value rest ->
    growth_temp_cleanup_in temp value (first >*> rest)%free.
  Proof.
    intros Hfirst Hrest Q. rewrite -interp_intro_seq -Hfirst. apply Hrest.
  Qed.

  Lemma growth_temp_cleanup_delete_in temp value ft :
    ft_nop tu ft ->
    growth_temp_cleanup_in temp value (FreeTemps.delete None (Tconst Tulong) temp >*> ft)%free.
  Proof.
    intros Hft. apply growth_temp_cleanup_before_in; [|exact Hft].
    intros Q. iIntros "[HT HQ]". rewrite -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (unfold growth_tempR; rewrite primR_anyR) in "HT". iFrame.
  Qed.

  Local Lemma wp_stock_growth_double_arg_in ρ (cap_ptr : ptr) cap limit K :
    _local ρ "__cap" = cap_ptr -> 0 <= cap < limit / 2 -> 0 <= limit <= 18446744073709551615 ->
    let C := growth_tempR cap_ptr cap in
    C ** (Forall (arg temp : ptr) ft, [| growth_temp_cleanup_in temp (2 * cap) ft |] -*
      C -* growth_tempR temp (2 * cap) -* stock_ulong_refR arg temp 1 -* K arg ft)
    |-- call.wp_arg tu ρ stock_growth_max_ref stock_growth_double_temp K.
  Proof.
    intros Hcap Hbound Hlimit C. iIntros "[HC HK]". iIntros (arg).
    iApply wp_initialize_intro. cbn [qual_norm]. iApply wp_glval_lval; [reflexivity|].
    unfold stock_growth_double_temp. iApply wp_lval_temp. iIntros (temp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|]. iApply wp_operand_cast_noop.
    iApply (wp_stock_growth_double_in tu ρ cap_ptr cap limit True%I with "[$HC HK]");
      [exact Hcap|exact Hbound|exact Hlimit|].
    iSplitR "HK"; [done|]. iIntros (ft Hft) "HC _".
    assert (Hdouble : 0 <= 2 * cap <= 18446744073709551615).
    { pose proof (Z.mul_div_le limit 2 ltac:(lia)). lia. }
    iSplitR.
    { rewrite has_type_nonptr //. iPureIntro. rewrite has_type_prop_drop_qualifiers. apply growth_ulong, Hdouble. }
    iIntros "HT". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HT".
    iIntros "HA". change (is_trivially_destructible tu stock_growth_max_ref) with true.
    iApply ("HK" with "[%] HC HT HA"). apply growth_temp_cleanup_delete_in, Hft.
  Qed.

  Local Lemma wp_stock_growth_request_arg_in ρ (request_ptr : ptr) requested K :
    _local ρ "__new_size" = request_ptr ->
    let R := (request_ptr |-> primR Tulong 1$m (Vint requested))%I in
    R ** (Forall arg : ptr, R -* stock_ulong_refR arg request_ptr 1 -* K arg FreeTemps.id)
    |-- call.wp_arg tu ρ stock_growth_max_ref stock_growth_request_ref K.
  Proof.
    intros Hrequest R. iIntros "[HR HK]". iIntros (arg).
    iApply wp_initialize_intro. cbn [qual_norm]. iApply wp_glval_lval; [reflexivity|].
    unfold stock_growth_request_ref. iApply wp_lval_cast_noop.
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_var.
    rewrite Hrequest. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tulong request_ptr) with "HR") as "#Href".
    iSplitR; [iExact "Href"|]. iSplitR.
    { rewrite (reference_to_erase (Tconst Tulong)). iExact "Href". }
    iIntros "HA". iApply ("HK" with "HR HA").
  Qed.

  Local Lemma wp_stock_growth_max_args_in ρ (cap_ptr request_ptr : ptr) cap limit requested K :
    _local ρ "__cap" = cap_ptr -> _local ρ "__new_size" = request_ptr ->
    0 <= cap < limit / 2 -> 0 <= limit <= 18446744073709551615 ->
    let C := growth_tempR cap_ptr cap in
    let R := (request_ptr |-> primR Tulong 1$m (Vint requested))%I in
    C ** R **
    (Forall (pa pb temp : ptr) ft, [| growth_temp_cleanup_in temp (2 * cap) ft |] -*
      C -* R -* growth_tempR temp (2 * cap) -* stock_ulong_refR pa temp 1 -* stock_ulong_refR pb request_ptr 1 -* K [pa; pb] ft)
    |-- WPE.nd_seqs' 2
      [call.wp_arg tu ρ stock_growth_max_ref stock_growth_double_temp;
       call.wp_arg tu ρ stock_growth_max_ref stock_growth_request_ref] K.
  Proof.
    intros Hcap Hreq Hbound Hlimit C R. iIntros "(HC & HR & HK)". simpl.
    iIntros (pre post arg Hargs).
    destruct pre as [|unused [|extra [|more ?]]]; inversion Hargs; subst post arg; simpl.
    - iApply (wp_stock_growth_double_arg_in with "[$HC HR HK]");
        [exact Hcap|exact Hbound|exact Hlimit|].
      iIntros (pa temp ft Hft) "HC HT Hpa".
      iIntros (pre post arg Harg2).
      destruct pre as [|unused2 [|extra2 ?]]; inversion Harg2; subst post arg; simpl.
      iApply (wp_stock_growth_request_arg_in with "[$HR HC HT Hpa HK]"); [exact Hreq|].
      iIntros (pb) "HR Hpb". iApply ("HK" with "[%] HC HR HT Hpa Hpb").
      repeat first [exact Hft
        |apply growth_temp_cleanup_before_in; [|solve [repeat apply ft_nop_seq; apply ft_nop_id]]
        |apply growth_temp_cleanup_after_in; [solve [repeat apply ft_nop_seq; apply ft_nop_id]|]].
    - iApply (wp_stock_growth_request_arg_in with "[$HR HC HK]"); [exact Hreq|].
      iIntros (pb) "HR Hpb".
      iIntros (pre post arg Harg2).
      destruct pre as [|unused2 [|extra2 ?]]; inversion Harg2; subst post arg; simpl.
      iApply (wp_stock_growth_double_arg_in with "[$HC HR Hpb HK]");
        [exact Hcap|exact Hbound|exact Hlimit|].
      iIntros (pa temp ft Hft) "HC HT Hpa". iApply ("HK" with "[%] HC HR HT Hpa Hpb").
      repeat first [exact Hft
        |apply growth_temp_cleanup_before_in; [|solve [repeat apply ft_nop_seq; apply ft_nop_id]]
        |apply growth_temp_cleanup_after_in; [solve [repeat apply ft_nop_seq; apply ft_nop_id]|]].
  Qed.

  Theorem wp_stock_growth_return_max_expr_in ρ (cap_ptr request_ptr : ptr) cap limit requested (P : mpred) K :
    _local ρ "__cap" = cap_ptr -> _local ρ "__new_size" = request_ptr ->
    0 <= cap < limit / 2 -> 0 <= limit <= 18446744073709551615 ->
    let C := growth_tempR cap_ptr cap in
    let R := (request_ptr |-> primR Tulong 1$m (Vint requested))%I in
    denoteModule tu **
    reference_to stock_growth_max_type (_global stock_growth_max_name) **
    reference_to stock_ulong_comp_type (_global (stock_ulong_comp_name true)) **
    C ** R ** P ** (C -* R -* P -* K (Vint (Z.max (2 * cap) requested)) FreeTemps.id)
    |-- wp_operand tu ρ stock_growth_return_max_expr K.
  Proof using Hver Hless Hstruct Hctor Hdtor Hcomp Hmax.
    intros Hcap Hreq Hbound Hlimit C R. iIntros "(#Hmod & #Hmax & #Hcomp & HC & HR & HP & HK)".
    unfold stock_growth_return_max_expr. iApply wp_operand_clean.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    unfold stock_growth_max_call. iApply wp_lval_call. unfold wp_call. iIntros "%Hmodel". rewrite Hver.
    unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_fun2ptr_cpp. iApply wp_lval_global.
    cbn [read_decl]. iSplitR.
    { rewrite -(reference_to_erase stock_growth_max_type). iExact "Hmax". }
    iExists (_global stock_growth_max_name). iSplitR; [done|].
    iApply (wp_stock_growth_max_args_in with "[$HC $HR HP HK]");
      [exact Hcap|exact Hreq|exact Hbound|exact Hlimit|].
    iIntros (pa pb temp ft Hft) "HC HR HT Hpa Hpb". iNext.
    change stock_growth_max_name with (stock_ulong_minmax_name true).
    iDestruct (denoteModule_denoteSymbol _ _ _ Hmax with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_ulong_minmax_ast f_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok tu Hmodel (stock_ulong_minmax_ast true)
      (_global (stock_ulong_minmax_name true)) with "Hcode") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_ulong_minmax_in tu Hver Hless Hstruct Hctor Hdtor Hcomp true pa pb temp request_ptr (cQp.mk true 1) (1$m) 1 1
      (2 * cap) requested with "[$Hmod $Hcomp $Hpa $Hpb $HT $HR HC HP HK]").
    iIntros (rp) "Hpa Hpb HT HR Hret".
    assert (Hdestroy : FreeTemps.seqs_rev (early_destroy tu
      (zip_with (fun '(ty, _) p => (ty, p))
        [(stock_growth_max_ref, stock_growth_double_temp); (stock_growth_max_ref, stock_growth_request_ref)]
        [pa; pb])) =
      (FreeTemps.delete None stock_growth_max_ref pb >*>
        (FreeTemps.delete None stock_growth_max_ref pa >*> FreeTemps.id))%free) by reflexivity.
    rewrite Hdestroy -!interp_intro_seq -!interp_intro_delete.
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (unfold stock_ulong_refR; rewrite primR_anyR) in "Hpb". iFrame "Hpb".
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (unfold stock_ulong_refR; rewrite primR_anyR) in "Hpa". iFrame "Hpa".
    iApply interp_intro_id.
    iExists (if stock_ulong_choose_b true (2 * cap) requested then request_ptr else temp). iFrame "Hret".
    pose proof (stock_ulong_choose_value true (2 * cap) requested) as Hvalue.
    destruct (stock_ulong_choose_b true (2 * cap) requested) eqn:Hchoice; simpl in Hvalue.
    - iExists (Vint requested). iSplit.
      + iExists (cQp.mk false 1). iFrame "HR".
      + rewrite -Hvalue. iApply (growth_temp_cleanup_before_in _ _ _ _ Hft (ft_nop_id tu)).
        iFrame "HT". iApply ("HK" with "HC HR HP").
    - iExists (Vint (2 * cap)). iSplit.
      + iExists (cQp.mk true 1). iFrame "HT".
      + rewrite -Hvalue. iApply (growth_temp_cleanup_before_in _ _ _ _ Hft (ft_nop_id tu)).
        iFrame "HT". iApply ("HK" with "HC HR HP").
  Qed.
End GrowthMaximum.

Section GrowthMaximumDecision.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Definition growth_temp_cleanup := growth_temp_cleanup_in stock_decision_tu.
  Local Definition growth_temp_cleanup_after := growth_temp_cleanup_after_in stock_decision_tu.
  Local Definition growth_temp_cleanup_delete := growth_temp_cleanup_delete_in stock_decision_tu.

  Theorem wp_stock_growth_return_max_expr ρ (cap_ptr request_ptr : ptr) cap limit requested (P : mpred) K :
    _local ρ "__cap" = cap_ptr -> _local ρ "__new_size" = request_ptr ->
    0 <= cap < limit / 2 -> 0 <= limit <= 18446744073709551615 ->
    let C := growth_tempR cap_ptr cap in
    let R := (request_ptr |-> primR Tulong 1$m (Vint requested))%I in
    denoteModule stock_decision_tu **
    reference_to stock_growth_max_type (_global stock_growth_max_name) **
    reference_to stock_ulong_comp_type (_global (stock_ulong_comp_name true)) **
    C ** R ** P ** (C -* R -* P -* K (Vint (Z.max (2 * cap) requested)) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ stock_growth_return_max_expr K.
  Proof.
    apply wp_stock_growth_return_max_expr_in;
      [reflexivity|exact stock_ulong_less_in_tu|exact stock_ulong_less_struct_in_tu|
       exact stock_ulong_less_ctor_in_tu|exact stock_ulong_less_dtor_in_tu|
       exact stock_ulong_comp_in_tu|apply stock_ulong_minmax_in_tu|..].
  Qed.
End GrowthMaximumDecision.


Definition stock_growth_min_name := stock_ulong_minmax_name false.
Definition stock_allocator_traits_max_type :=
  Tfunction (@FunctionType type CC_C Ar_Definite Tulong [stock_allocator_const_ref]).
Definition stock_control_const_allocator :=
  Emember false
    (Emember true stock_control_const_this (Nfirst_child "__cap_") false (Tnamed stock_control_capacity_class))
    (field_name.Id "__alloc_") false (Tnamed stock_level_allocator_class).
Definition stock_control_allocator_max_call :=
  Ecall (Ecast Cfun2ptr (Eglobal stock_allocator_traits_max_name stock_allocator_traits_max_type))
    [stock_control_const_allocator].
Definition stock_control_long_max_call :=
  Ecall (Ecast Cfun2ptr (Eglobal stock_long_limit_name stock_long_limit_type)) [].
Definition stock_control_allocation_limit := Ecast (Cnoop (Tconst Tulong)) stock_control_allocator_max_call.
Definition stock_control_difference_limit := Ecast (Cintegral (Tconst Tulong)) stock_control_long_max_call.
Definition stock_control_limit_temp e := Ematerialize_temp e Lvalue.
Definition stock_control_vector_max_expr :=
  Eandclean (Ecast Cl2r (Ecall (Ecast Cfun2ptr (Eglobal stock_growth_min_name stock_growth_max_type))
    [stock_control_limit_temp stock_control_allocation_limit;
     stock_control_limit_temp stock_control_difference_limit])).
Definition stock_control_vector_max_ast :=
  Build_Method Tulong stock_control_vector_class QC [] CC_C Ar_Definite exception_spec.NoThrow
    (Some (UserDefined (Sseq [Sreturn (Some stock_control_vector_max_expr)]))).

Lemma stock_control_vector_max_in_tu :
  stock_decision_tu.(symbols) !! stock_control_max_size_name = Some (Omethod stock_control_vector_max_ast).
Proof. vm_compute. reflexivity. Qed.

Section MaxSizeQueries.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_control_const_allocator ρ (vec : ptr) qo qc K :
    _this ρ = vec ->
    stock_control_allocatorR vec qo qc **
    (stock_control_allocatorR vec qo qc -* K (stock_control_allocator_ptr vec) FreeTemps.id)
    |-- wp_lval stock_decision_tu ρ stock_control_const_allocator K.
  Proof.
    intros Hthis. iIntros "((HV & HC & #Ha) & HK)".
    unfold stock_control_const_allocator, stock_control_const_this.
    iApply wp_lval_member; [reflexivity|].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_control_vector_class vec qo true
      with "[$HV HC HK]"); [exact Hthis|].
    iIntros "HV". cbn [read_decl erase_qualifiers].
    iDestruct (structR_reference_to with "HC") as "#Href".
    iSplitR; [iExact "Href"|]. iSplitR; [iExact "Ha"|].
    iApply ("HK" with "[$HV $HC $Ha]").
  Qed.

  Local Lemma wp_stock_control_allocator_max_call ρ (vec : ptr) qo qc K :
    _this ρ = vec -> size_of σ stock_level_type = Some 16%N ->
    let A := stock_control_allocatorR vec qo qc in
    denoteModule stock_decision_tu **
    reference_to stock_allocator_traits_max_type (_global stock_allocator_traits_max_name) ** A **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* A -* K (Vint stock_level_max_size) ft)
    |-- wp_operand stock_decision_tu ρ stock_control_allocator_max_call K.
  Proof.
    intros Hthis Hsize A. iIntros "(#Hmod & #Hfn & HA & HK)".
    unfold stock_control_allocator_max_call. iApply wp_operand_call. unfold wp_call.
    iIntros "%Hmodel". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_fun2ptr_cpp. iApply wp_lval_global.
    cbn [read_decl]. iSplitR.
    { rewrite -(reference_to_erase stock_allocator_traits_max_type). iExact "Hfn". }
    iExists (_global stock_allocator_traits_max_name). iSplitR; [done|].
    iIntros (pre post arg Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post arg; simpl.
    iIntros (pa). iApply wp_initialize_intro. cbn [qual_norm]. iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_control_const_allocator with "[$HA HK]"); [exact Hthis|].
    iIntros "HA Harg". iNext.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_allocator_traits_max_in_tu with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_allocator_traits_max_ast f_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok stock_decision_tu Hmodel stock_allocator_traits_max_ast
      (_global stock_allocator_traits_max_name) with "Hcode") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_allocator_traits_max pa (stock_control_allocator_ptr vec) 1 with "[$Hmod $Harg HA HK]");
      [exact Hsize|].
    iIntros (rp) "Harg Hret". rewrite -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (rewrite primR_anyR) in "Harg". iFrame "Harg".
    iApply interp_intro_id. rewrite operand_receive.unlock. iExists (Vint stock_level_max_size).
    iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hret". iFrame "Hret".
    iApply ("HK" with "[%] HA"). repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Local Lemma wp_stock_control_long_max_call ρ q K :
    denoteModule stock_decision_tu **
    reference_to stock_long_limit_type (_global stock_long_limit_name) **
    reference_to stock_long_limit_type (_global stock_long_limit_impl_name) ** stock_long_limitR q **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* stock_long_limitR q -* K (Vint 9223372036854775807) ft)
    |-- wp_operand stock_decision_tu ρ stock_control_long_max_call K.
  Proof.
    iIntros "(#Hmod & #Hfn & #Himpl & HL & HK)".
    unfold stock_control_long_max_call. iApply wp_operand_call. unfold wp_call.
    iIntros "%Hmodel". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_fun2ptr_cpp. iApply wp_lval_global.
    cbn [read_decl erase_qualifiers]. iSplitR; [iExact "Hfn"|].
    iExists (_global stock_long_limit_name). iSplitR; [done|]. iNext.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_long_limit_in_tu with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_long_limit_ast f_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok stock_decision_tu Hmodel (stock_long_limit_ast stock_long_limit_impl_call)
      (_global stock_long_limit_name) with "Hcode") as "Hcall".
    iApply "Hcall". iApply (wp_stock_long_limit with "[$Hmod $Himpl $HL HK]").
    iIntros (rp) "HL Hret". iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists (Vint 9223372036854775807).
    iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hret". iFrame "Hret".
    iApply ("HK" with "[%] HL"). repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.
End MaxSizeQueries.

Section VectorMaximumSize.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_control_limit_symbols : mpred :=
    (reference_to stock_allocator_traits_max_type (_global stock_allocator_traits_max_name) **
     reference_to stock_long_limit_type (_global stock_long_limit_name) **
     reference_to stock_long_limit_type (_global stock_long_limit_impl_name) **
     reference_to stock_growth_max_type (_global stock_growth_min_name) **
     reference_to stock_ulong_comp_type (_global (stock_ulong_comp_name false)))%I.

  Local Lemma wp_stock_control_limit_arg ρ expr value (P : mpred) K :
    valcat_of (stock_control_limit_temp expr) = Lvalue ->
    type_of expr = Tconst Tulong ->
    (forall Ke, P **
      (Forall ft, [| ft_nop stock_decision_tu ft |] -* P -* Ke (Vint value) ft)
      |-- wp_operand stock_decision_tu ρ expr Ke) ->
    P ** (Forall (arg temp : ptr) ft, [| growth_temp_cleanup temp value ft |] -*
      P -* growth_tempR temp value -* stock_ulong_refR arg temp 1 -* K arg ft)
    |-- call.wp_arg stock_decision_tu ρ stock_growth_max_ref (stock_control_limit_temp expr) K.
  Proof.
    intros Hcat Htype Hexpr. iIntros "[HP HK]". iIntros (arg).
    iApply wp_initialize_intro. cbn [qual_norm]. iApply wp_glval_lval; [exact Hcat|].
    unfold stock_control_limit_temp. iApply wp_lval_temp. iIntros (temp).
    rewrite Htype.
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (Hexpr with "[$HP HK]"). iIntros (ft Hft) "HP HT".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HT". iIntros "HA".
    change (is_trivially_destructible stock_decision_tu stock_growth_max_ref) with true.
    iApply ("HK" with "[%] HP HT HA"). apply growth_temp_cleanup_delete, Hft.
  Qed.

  Local Definition allocation_limit := stock_level_max_size.
  Local Definition difference_limit : Z := 9223372036854775807.

  Local Definition growth_limit_cleanup a b ft :=
    forall Q : epred, growth_tempR a allocation_limit ** growth_tempR b difference_limit ** Q
      |-- interp stock_decision_tu ft Q.

  Local Lemma wp_stock_control_limit_args ρ (vec : ptr) qo qc q K :
    _this ρ = vec -> size_of σ stock_level_type = Some 16%N ->
    let A := stock_control_allocatorR vec qo qc in
    let L := stock_long_limitR q in
    denoteModule stock_decision_tu ** stock_control_limit_symbols ** A ** L **
    (Forall (pa pb a b : ptr) ft, [| growth_limit_cleanup a b ft |] -*
      A -* L -* growth_tempR a allocation_limit -* growth_tempR b difference_limit -*
      stock_ulong_refR pa a 1 -* stock_ulong_refR pb b 1 -* K [pa; pb] ft)
    |-- WPE.nd_seqs' 2 [
      call.wp_arg stock_decision_tu ρ stock_growth_max_ref (stock_control_limit_temp stock_control_allocation_limit);
      call.wp_arg stock_decision_tu ρ stock_growth_max_ref (stock_control_limit_temp stock_control_difference_limit)] K.
  Proof.
    intros Hthis Hsize A L. iIntros "(#Hmod & (#Halloc & #Hlimit & #Himpl & _ & _) & HA & HL & HK)".
    assert (Ha : forall Ke,
      (denoteModule stock_decision_tu ** reference_to stock_allocator_traits_max_type
        (_global stock_allocator_traits_max_name) ** A)%I **
      (Forall ft, [| ft_nop stock_decision_tu ft |] -*
        (denoteModule stock_decision_tu ** reference_to stock_allocator_traits_max_type
          (_global stock_allocator_traits_max_name) ** A)%I -* Ke (Vint allocation_limit) ft)
      |-- wp_operand stock_decision_tu ρ stock_control_allocation_limit Ke).
    { intros Ke. iIntros "((#Hmod & #Halloc & HA) & HK)". unfold stock_control_allocation_limit.
      iApply wp_operand_cast_noop.
      iApply (wp_stock_control_allocator_max_call with "[$Hmod $Halloc $HA HK]");
        [exact Hthis|exact Hsize|].
      iIntros (ft Hft) "HA". iSplitR.
      { rewrite has_type_nonptr //. iPureIntro. rewrite has_type_prop_drop_qualifiers.
        apply growth_ulong. unfold stock_level_max_size. lia. }
      iApply ("HK" with "[%] [$Hmod $Halloc $HA]"). exact Hft. }
    assert (Hb : forall Ke,
      (denoteModule stock_decision_tu **
       reference_to stock_long_limit_type (_global stock_long_limit_name) **
       reference_to stock_long_limit_type (_global stock_long_limit_impl_name) ** L)%I **
      (Forall ft, [| ft_nop stock_decision_tu ft |] -*
        (denoteModule stock_decision_tu **
         reference_to stock_long_limit_type (_global stock_long_limit_name) **
         reference_to stock_long_limit_type (_global stock_long_limit_impl_name) ** L)%I -*
         Ke (Vint difference_limit) ft)
      |-- wp_operand stock_decision_tu ρ stock_control_difference_limit Ke).
    { intros Ke. iIntros "((#Hmod & #Hlimit & #Himpl & HL) & HK)".
      unfold stock_control_difference_limit. iApply wp_operand_cast_integral.
      iApply (wp_stock_control_long_max_call with "[$Hmod $Hlimit $Himpl $HL HK]").
      iIntros (ft Hft) "HL". iExists (Vint difference_limit). iSplitR.
      { iPureIntro. unfold conv_int. split.
        - rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia.
        - reflexivity. }
      iApply ("HK" with "[%] [$Hmod $Hlimit $Himpl $HL]"). exact Hft. }
    simpl. iIntros (pre post arg Hargs).
    destruct pre as [|unused [|extra [|more ?]]]; inversion Hargs; subst post arg; simpl.
    - iApply (wp_stock_control_limit_arg _ _ allocation_limit
        (denoteModule stock_decision_tu ** reference_to stock_allocator_traits_max_type
          (_global stock_allocator_traits_max_name) ** A)%I with "[$Hmod $Halloc $HA HL HK]");
        [reflexivity|reflexivity|exact Ha|].
      iIntros (pa a fa Hfa) "(_ & _ & HA) HTa Hpa".
      iIntros (pre post arg Harg2).
      destruct pre as [|unused2 [|extra2 ?]]; inversion Harg2; subst post arg; simpl.
      iApply (wp_stock_control_limit_arg _ _ difference_limit
        (denoteModule stock_decision_tu **
         reference_to stock_long_limit_type (_global stock_long_limit_name) **
         reference_to stock_long_limit_type (_global stock_long_limit_impl_name) ** L)%I
        with "[$Hmod $Hlimit $Himpl $HL HA HTa Hpa HK]"); [reflexivity|reflexivity|exact Hb|].
      iIntros (pb b fb Hfb) "(_ & _ & _ & HL) HTb Hpb".
      iApply ("HK" with "[%] HA HL HTa HTb Hpa Hpb").
      intros Q. iIntros "(HTa & HTb & HQ)". rewrite -interp_intro_seq.
      iApply (growth_temp_cleanup_after _ _ _ _ (ft_nop_id stock_decision_tu) Hfb with "[$HTb HTa HQ]").
      iSplitR; [done|]. iApply (Hfa Q with "[$HTa $HQ]").
    - iApply (wp_stock_control_limit_arg _ _ difference_limit
        (denoteModule stock_decision_tu **
         reference_to stock_long_limit_type (_global stock_long_limit_name) **
         reference_to stock_long_limit_type (_global stock_long_limit_impl_name) ** L)%I
        with "[$Hmod $Hlimit $Himpl $HL HA HK]"); [reflexivity|reflexivity|exact Hb|].
      iIntros (pb b fb Hfb) "(_ & _ & _ & HL) HTb Hpb".
      iIntros (pre post arg Harg2).
      destruct pre as [|unused2 [|extra2 ?]]; inversion Harg2; subst post arg; simpl.
      iApply (wp_stock_control_limit_arg _ _ allocation_limit
        (denoteModule stock_decision_tu ** reference_to stock_allocator_traits_max_type
          (_global stock_allocator_traits_max_name) ** A)%I with "[$Hmod $Halloc $HA HL HTb Hpb HK]");
        [reflexivity|reflexivity|exact Ha|].
      iIntros (pa a fa Hfa) "(_ & _ & HA) HTa Hpa".
      iApply ("HK" with "[%] HA HL HTa HTb Hpa Hpb").
      intros Q. iIntros "(HTa & HTb & HQ)". rewrite -interp_intro_seq.
      iApply (growth_temp_cleanup_after _ _ _ _ (ft_nop_id stock_decision_tu) Hfa with "[$HTa HTb HQ]").
      iSplitR; [done|]. iApply (Hfb Q with "[$HTb $HQ]").
  Qed.

  Local Lemma stock_limit_chooses_allocation :
    stock_ulong_choose_b false allocation_limit difference_limit = false.
  Proof. apply bool_decide_false. unfold allocation_limit, difference_limit, stock_level_max_size. lia. Qed.

  Local Lemma wp_stock_control_vector_max_expr ρ (vec : ptr) qo qc q K :
    _this ρ = vec -> size_of σ stock_level_type = Some 16%N ->
    let A := stock_control_allocatorR vec qo qc in let L := stock_long_limitR q in
    denoteModule stock_decision_tu ** stock_control_limit_symbols ** A ** L **
    (A -* L -* K (Vint stock_level_max_size) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ stock_control_vector_max_expr K.
  Proof.
    intros Hthis Hsize A L. iIntros "(#Hmod & #Hsym & HA & HL & HK)".
    iDestruct "Hsym" as "(#Halloc & #Hlimit & #Himpl & #Hmin & #Hcomp)".
    iAssert stock_control_limit_symbols with "[$Halloc $Hlimit $Himpl $Hmin $Hcomp]" as "#Hsym".
    unfold stock_control_vector_max_expr.
    iApply wp_operand_clean. iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_call. unfold wp_call. iIntros "%Hmodel". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_fun2ptr_cpp. iApply wp_lval_global.
    cbn [read_decl]. iSplitR.
    { rewrite -(reference_to_erase stock_growth_max_type). iExact "Hmin". }
    iExists (_global stock_growth_min_name). iSplitR; [done|].
    iApply (wp_stock_control_limit_args with "[$Hmod $Hsym $HA $HL HK]"); [exact Hthis|exact Hsize|].
    iIntros (pa pb a b ft Hft) "HA HL HTa HTb Hpa Hpb". iNext.
    iDestruct (denoteModule_denoteSymbol _ _ _ (stock_ulong_minmax_in_tu false) with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_ulong_minmax_ast f_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok stock_decision_tu Hmodel (stock_ulong_minmax_ast false)
      (_global stock_growth_min_name) with "Hcode") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_ulong_minmax false pa pb a b (cQp.mk true 1) (cQp.mk true 1) 1 1
      allocation_limit difference_limit with "[$Hmod $Hcomp $Hpa $Hpb $HTa $HTb HA HL HK]").
    iIntros (rp) "Hpa Hpb HTa HTb Hret".
    assert (Hdestroy : FreeTemps.seqs_rev (early_destroy stock_decision_tu
      (zip_with (fun '(ty, _) p => (ty, p))
        [(stock_growth_max_ref, stock_control_limit_temp stock_control_allocation_limit);
         (stock_growth_max_ref, stock_control_limit_temp stock_control_difference_limit)] [pa; pb])) =
      (FreeTemps.delete None stock_growth_max_ref pb >*>
        (FreeTemps.delete None stock_growth_max_ref pa >*> FreeTemps.id))%free) by reflexivity.
    rewrite Hdestroy -!interp_intro_seq -!interp_intro_delete.
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (unfold stock_ulong_refR; rewrite primR_anyR) in "Hpb". iFrame "Hpb".
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (unfold stock_ulong_refR; rewrite primR_anyR) in "Hpa". iFrame "Hpa".
    iApply interp_intro_id. iExists a. rewrite stock_limit_chooses_allocation. iFrame "Hret".
    iExists (Vint stock_level_max_size). iSplit.
    - iExists (cQp.mk true 1). iFrame "HTa".
    - rewrite -interp_intro_seq. iApply (Hft with "[$HTa $HTb HA HL HK]").
      iSplitR; [done|]. iApply interp_intro_id. iApply ("HK" with "HA HL").
  Qed.
End VectorMaximumSize.

Section GrowthReturn.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_growth_return_in tu ρ expr result (P : mpred) (K : Kpred) :
    get_return_type ρ = Tulong ->
    (forall Ke, P **
      (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* P -* Ke (Vint result) ft)
      |-- wp_operand tu ρ expr Ke) ->
    P ** (Forall rp : ptr, P -* rp |-> primR Tulong 1$m (Vint result) -* K (ReturnVal rp))
    |-- wp tu ρ (Sreturn (Some expr)) K.
  Proof.
    intros Htype Hexpr. iIntros "[HP HK]".
    iApply wp_return. rewrite Htype. iIntros (rp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (Hexpr with "[$HP HK]").
    iIntros (ft Hft) "HP Hret". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hret".
    iApply Hft. iNext. iApply ("HK" with "HP Hret").
  Qed.

  (** The last two statements of the pinned __recommend method. The
      unsaturated path uses the contract of the actual std::max return
      expression, including its argument and temporary cleanup. *)
  Theorem wp_stock_growth_return_capacity_in tu ρ (cap_ptr limit_ptr : ptr)
      cap limit requested (P : mpred) (K : Kpred) :
    get_return_type ρ = Tulong ->
    _local ρ "__cap" = cap_ptr -> _local ρ "__ms" = limit_ptr ->
    0 <= cap < requested -> requested <= limit <= 18446744073709551615 ->
    let C := (cap_ptr |-> primR Tulong (cQp.mk true 1) (Vint cap))%I in
    let L := (limit_ptr |-> primR Tulong (cQp.mk true 1) (Vint limit))%I in
    let A := (C ** L ** P)%I in
    (cap < limit / 2 -> forall Ke, A **
      (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* A -*
        Ke (Vint (Z.max (2 * cap) requested)) ft)
      |-- wp_operand tu ρ stock_growth_return_max_expr Ke) ->
    A ** (Forall rp : ptr, A -*
      rp |-> primR Tulong 1$m (Vint (stock_growth_capacity cap limit requested)) -* K (ReturnVal rp))
    |-- wp_block tu ρ
      [Sif None None stock_growth_at_half stock_growth_return_limit Sskip;
       Sreturn (Some stock_growth_return_max_expr)] K.
  Proof.
    intros Hret Hcap Hlim Hrequest Hlimit C L A Hmax.
    set (Finish := (Forall rp : ptr, A -*
      rp |-> primR Tulong 1$m (Vint (stock_growth_capacity cap limit requested)) -* K (ReturnVal rp))%I).
    iIntros "[HA HK]".
    iApply (wp_block_if _ _ _ _ _ _ _ (bool_decide (cap >= limit / 2))
      (A ** Finish)%I (A ** Finish)%I with "[$HA $HK]").
    - intros Ke. iIntros "(((HC & HL & HP) & HK) & Hcond)".
      iApply (wp_stock_growth_at_half_in tu ρ cap_ptr limit_ptr cap limit (P ** Finish)%I
        with "[$HC $HL $HP $HK Hcond]"); [exact Hcap|exact Hlim|lia|lia|].
      iIntros (ft Hft) "HC HL [HP HK]".
      iApply ("Hcond" with "[%] [$HC $HL $HP $HK]"); exact Hft.
    - intros Hhalf. unfold stock_growth_return_limit.
      iIntros "[HA HK]".
      iApply (wp_stock_growth_return_in tu ρ stock_growth_limit limit A with "[$HA HK]"); [exact Hret| |].
      + intros Ke. iIntros "((HC & HL & HP) & Hk)".
        iApply (wp_stock_growth_read_in tu ρ "__ms" (Tconst Tulong) limit_ptr (cQp.mk true 1) limit
          (C ** P)%I with "[$HL $HC $HP Hk]"); [exact Hlim|auto|].
        iIntros (ft Hft) "HL [HC HP]". iApply ("Hk" with "[%] [$HC $HL $HP]"); exact Hft.
      + iIntros (rp) "HA HR". cbn [Kseq Kseq_inner].
        unfold Finish, stock_growth_capacity. rewrite Hhalf. iApply ("HK" with "HA HR").
    - intros Hhalf. iApply wp_skip_seq.
      apply bool_decide_eq_false_1 in Hhalf.
      iIntros "[HA HK]". rewrite wp_block_unfold. iModIntro. iNext. iModIntro.
      iApply (wp_stock_growth_return_in tu ρ stock_growth_return_max_expr (Z.max (2 * cap) requested) A
        with "[$HA HK]"); [exact Hret|apply Hmax; lia|].
      iIntros (rp) "HA HR". cbn [Kseq Kseq_inner].
      assert (Heq : bool_decide (cap >= limit / 2) = false) by (apply bool_decide_false; lia).
      unfold Finish, stock_growth_capacity. rewrite Heq /Kseq /Kseq_inner /=. iModIntro. iApply ("HK" with "HA HR").
  Qed.

  Theorem wp_stock_growth_return_capacity ρ (cap_ptr limit_ptr : ptr)
      cap limit requested (P : mpred) (K : Kpred) :
    get_return_type ρ = Tulong ->
    _local ρ "__cap" = cap_ptr -> _local ρ "__ms" = limit_ptr ->
    0 <= cap < requested -> requested <= limit <= 18446744073709551615 ->
    let C := (cap_ptr |-> primR Tulong (cQp.mk true 1) (Vint cap))%I in
    let L := (limit_ptr |-> primR Tulong (cQp.mk true 1) (Vint limit))%I in
    let A := (C ** L ** P)%I in
    (cap < limit / 2 -> forall Ke, A **
      (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* A -*
        Ke (Vint (Z.max (2 * cap) requested)) ft)
      |-- wp_operand stock_decision_tu ρ stock_growth_return_max_expr Ke) ->
    A ** (Forall rp : ptr, A -*
      rp |-> primR Tulong 1$m (Vint (stock_growth_capacity cap limit requested)) -* K (ReturnVal rp))
    |-- wp_block stock_decision_tu ρ
      [Sif None None stock_growth_at_half stock_growth_return_limit Sskip;
       Sreturn (Some stock_growth_return_max_expr)] K.
  Proof. apply wp_stock_growth_return_capacity_in. Qed.
End GrowthReturn.

Section GrowthLengthGuard.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_growth_length_guard_in tu too_long ρ (request_ptr limit_ptr : ptr)
      requested limit (P : mpred) (rest : list Stmt) (K : Kpred) :
    _local ρ "__new_size" = request_ptr -> _local ρ "__ms" = limit_ptr ->
    0 <= requested <= limit -> limit <= 18446744073709551615 ->
    let R := (request_ptr |-> primR Tulong 1$m (Vint requested))%I in
    let L := (limit_ptr |-> primR Tulong (cQp.mk true 1) (Vint limit))%I in
    (R ** L ** P |-- wp_block tu ρ rest K) ->
    R ** L ** P |-- wp_block tu ρ
      (Sif None None stock_growth_request_exceeds too_long Sskip :: rest) K.
  Proof.
    intros Hreq Hlim Hbound Hlimit R L Hrest.
    iApply (wp_block_if _ _ _ _ _ _ _ false (R ** L ** P)%I (R ** L ** P)%I).
    - intros Ke. iIntros "((HR & HL & HP) & HK)".
      iApply (wp_stock_growth_request_exceeds_in tu ρ request_ptr limit_ptr requested limit P
        with "[$HR $HL $HP HK]"); [exact Hreq|exact Hlim|lia|lia|].
      iIntros (ft Hft) "HR HL HP".
      assert (Hfalse : bool_decide (requested > limit) = false) by (apply bool_decide_false; lia).
      rewrite Hfalse. iApply ("HK" with "[%] [$HR $HL $HP]"); exact Hft.
    - discriminate.
    - intros _. iApply wp_skip_seq. exact Hrest.
  Qed.

  Theorem wp_stock_growth_length_guard ρ (request_ptr limit_ptr : ptr)
      requested limit (P : mpred) (rest : list Stmt) (K : Kpred) :
    _local ρ "__new_size" = request_ptr -> _local ρ "__ms" = limit_ptr ->
    0 <= requested <= limit -> limit <= 18446744073709551615 ->
    let R := (request_ptr |-> primR Tulong 1$m (Vint requested))%I in
    let L := (limit_ptr |-> primR Tulong (cQp.mk true 1) (Vint limit))%I in
    (R ** L ** P |-- wp_block stock_decision_tu ρ rest K) ->
    R ** L ** P |-- wp_block stock_decision_tu ρ
      (Sif None None stock_growth_request_exceeds stock_growth_length_error Sskip :: rest) K.
  Proof. apply wp_stock_growth_length_guard_in. Qed.
End GrowthLengthGuard.

Section ControlMaxSizeMethod.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_control_vector_max (vec : ptr) qo qc q (Q : ptr -> epred) :
    size_of σ stock_level_type = Some 16%N ->
    let A := stock_control_allocatorR vec qo qc in let L := stock_long_limitR q in
    denoteModule stock_decision_tu ** stock_control_limit_symbols ** A ** L **
    (Forall rp : ptr, A -* L -* rp |-> primR Tulong 1$m (Vint stock_level_max_size) -* Q rp)
    |-- wp_method stock_decision_tu stock_control_vector_max_ast [vec] Q.
  Proof.
    intros Hsize A L. iIntros "(#Hmod & #Hsym & HA & HL & HQ)".
    iApply wp_method_intro. unfold stock_control_vector_max_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_control_vector_max_expr with "[$Hmod $Hsym $HA $HL HQ]");
      [reflexivity|exact Hsize|].
    iIntros "HA HL HR". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HR".
    iApply (ft_nop_id stock_decision_tu). iNext.
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. simpl. iNext. iApply ("HQ" with "HA HL HR").
  Qed.

  Lemma wp_stock_control_vector_max_call ρ (vec : ptr) qo qc q K :
    _this ρ = vec -> size_of σ stock_level_type = Some 16%N ->
    let A := stock_control_allocatorR vec qo qc in let L := stock_long_limitR q in
    denoteModule stock_decision_tu ** stock_control_limit_symbols ** A ** L **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* A -* L -* K (Vint stock_level_max_size) ft)
    |-- wp_operand stock_decision_tu ρ (stock_growth_const_call stock_control_max_size_name) K.
  Proof.
    intros Hthis Hsize A L. iIntros "(#Hmod & #Hsym & HA & HL & HK)".
    iDestruct "HA" as "(HV & HC & #Ha)".
    iDestruct (structR_reference_to with "HV") as "#Href".
    iAssert A with "[$HV $HC $Ha]" as "HA".
    unfold stock_growth_const_call.
    iApply (wp_stock_vector_const_member_noargs stock_control_vector_class _ vec _ _
      stock_control_vector_max_ast Tulong (Vint stock_level_max_size)
      (denoteModule stock_decision_tu ** stock_control_limit_symbols ** A ** L)%I
      with "[$Hmod $Href $Hsym $HA $HL HK]").
    - reflexivity.
    - exact stock_control_vector_max_in_tu.
    - reflexivity.
    - eexists; reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - intros. apply wp_stock_control_const_receiver, Hthis.
    - intros Q. iIntros "((#Hmod & #Hsym & HA & HL) & HQ)".
      iApply (wp_stock_control_vector_max with "[$Hmod $Hsym $HA $HL HQ]"); [exact Hsize|].
      iIntros (rp) "HA HL Hret". iApply ("HQ" with "[$Hmod $Hsym $HA $HL] Hret").
    - iIntros (ft Hft) "(_ & _ & HA & HL)". iApply ("HK" with "[%] HA HL"). exact Hft.
  Qed.
End ControlMaxSizeMethod.

Section RecommendCapacity.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_control_recommend_symbols (vec : ptr) :=
    (reference_to stock_growth_max_type (_global stock_growth_max_name) **
     reference_to stock_ulong_comp_type (_global (stock_ulong_comp_name true)) **
     stock_control_limit_symbols **
     reference_to (Tnamed stock_level_allocator_class) (stock_control_allocator_ptr vec))%I.

  Local Definition stock_growth_destroy local (p : ptr) :=
    (FreeTemps.id >*> FreeTemps.delete (Some local) (Tconst Tulong) p)%free.

  Lemma wp_stock_growth_bind_in tu ρ local expr value ss (P : mpred) (K : Kpred) :
    type_of expr = Tulong ->
    (forall addr Ke,
      P ** (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* P -* Ke (Vint value) ft)
      |-- wp_operand tu (Rbind local addr ρ) expr Ke) ->
    P ** (Forall addr : ptr, P -* addr |-> primR Tulong (cQp.mk true 1) (Vint value) -*
      wp_block tu (Rbind local addr ρ) ss
        (Kfree tu (stock_growth_destroy local addr) K))
    |-- wp_block tu ρ (Sdecl [Dvar local (Tconst Tulong) (Some expr)] :: ss) K.
  Proof.
    intros Htype Hinit. iIntros "[HP HK]".
    rewrite wp_block_unfold wp_decls_eq /=.
    iModIntro. iNext. iIntros (addr).
    iApply wp_initialize_unqualified_intro_val;
      [unfold can_init; rewrite Htype; reflexivity|reflexivity|reflexivity|].
    iApply (Hinit addr with "[$HP HK]").
    iIntros (ft Hft) "HP HA". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HA".
    iApply Hft. do 2 iModIntro. iNext. iModIntro.
    iApply ("HK" with "HP HA").
  Qed.

  Local Lemma wp_stock_growth_bind ρ local expr value ss (P : mpred) (K : Kpred) :
    type_of expr = Tulong ->
    (forall addr Ke,
      P ** (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* P -* Ke (Vint value) ft)
      |-- wp_operand stock_decision_tu (Rbind local addr ρ) expr Ke) ->
    P ** (Forall addr : ptr, P -* addr |-> primR Tulong (cQp.mk true 1) (Vint value) -*
      wp_block stock_decision_tu (Rbind local addr ρ) ss
        (Kfree stock_decision_tu (stock_growth_destroy local addr) K))
    |-- wp_block stock_decision_tu ρ (Sdecl [Dvar local (Tconst Tulong) (Some expr)] :: ss) K.
  Proof. apply wp_stock_growth_bind_in. Qed.

  Lemma stock_growth_cleanup_in tu local (p rp : ptr) value (K : Kpred) :
    p |-> primR Tulong (cQp.mk true 1) (Vint value) ** K (ReturnVal rp)
    |-- Kfree tu (stock_growth_destroy local p) K (ReturnVal rp).
  Proof.
    rewrite /Kfree /Kfree_inner /stock_growth_destroy /=.
    iIntros "[HA HK]". rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "HA". iFrame "HA HK".
  Qed.

  Local Lemma stock_growth_cleanup local (p rp : ptr) value (K : Kpred) :
    p |-> primR Tulong (cQp.mk true 1) (Vint value) ** K (ReturnVal rp)
    |-- Kfree stock_decision_tu (stock_growth_destroy local p) K (ReturnVal rp).
  Proof. apply stock_growth_cleanup_in. Qed.

  (** The successful libc++ growth recommendation with the native
      capacity and maximum-size reads and both return branches. *)
  Theorem wp_stock_control_recommend (vec arg buffer : ptr) qo qb qc qe q cap requested
      (Extra : mpred) (Q : ptr -> epred) :
    size_of σ stock_level_type = Some 16%N ->
    0 <= cap < requested -> requested <= stock_level_max_size ->
    let limit := stock_level_max_size in
    let ExtraState := (stock_long_limitR q ** Extra)%I in
    let V := (vec |-> structR stock_control_vector_class qo$m)%I in
    let B := stock_control_beginR vec buffer qb in
    let C := stock_control_capacityR vec (buffer .[ stock_level_type ! cap ]) qc qe in
    let N := (arg |-> primR Tulong 1$m (Vint requested))%I in
    let Symbols := stock_control_recommend_symbols vec in
    let Frame := (denoteModule stock_decision_tu ** Symbols ** V ** B ** C ** N ** ExtraState)%I in
    Frame ** (Forall rp : ptr, Frame -*
      rp |-> primR Tulong 1$m (Vint (stock_growth_capacity cap limit requested)) -* Q rp)
    |-- wp_method stock_decision_tu stock_control_recommend_ast [vec; arg] Q.
  Proof.
    intros Hsize Hgrow Hreq limit ExtraState V B C N Symbols Frame.
    assert (Hlimit : requested <= limit <= 18446744073709551615) by (unfold limit, stock_level_max_size in *; lia).
    assert (Hcap : cap <= 9223372036854775807) by (unfold stock_level_max_size in Hreq; lia).
    set (Done := (Forall rp : ptr, Frame -*
      rp |-> primR Tulong 1$m (Vint (stock_growth_capacity cap limit requested)) -* Q rp)%I).
    iIntros "[HF HD]".
    iApply wp_method_intro. unfold stock_control_recommend_ast. cbn. iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [HF HD]"); [iIntros (rt); iApply Kmeth_to_Kcleanup|].
    iApply (wp_stock_growth_bind _ "__ms" _ limit _ (Frame ** Done)%I with "[$HF $HD]");
      [reflexivity| |].
    { intros addr Ke.
      iIntros "(((#Hmod & (#Hmax & #Hcomp & #Hlimits & #Halloc) & HV & HB &
        (HC & Hend) & HN & Hglobal & HX) & HD) & HK)".
      iApply (wp_stock_control_vector_max_call _ vec qo qc q with
        "[$Hmod $Hlimits $Hglobal HV HC HB Hend HN HX HD HK]"); [reflexivity|exact Hsize|].
      iSplitL "HV HC".
      { unfold stock_control_allocatorR. iFrame "#∗". }
      iIntros (ft Hft) "(HV & HC & _) Hglobal".
      iApply ("HK" with "[%] [HV HC HB Hend HN Hglobal HX HD]"); [exact Hft|].
      unfold Frame, Symbols, stock_control_recommend_symbols, C, ExtraState. iFrame "#∗". }
    iIntros (limit_ptr) "[HF HD] HL".
    set (L := (limit_ptr |-> primR Tulong (cQp.mk true 1) (Vint limit))%I).
    iDestruct "HF" as "(#Hmod & #Hmax & HV & HB & HC & HN & HX)".
    iApply (wp_stock_growth_length_guard _ arg limit_ptr requested limit
      (denoteModule stock_decision_tu ** Symbols ** V ** B ** C ** ExtraState ** Done)%I
      with "[$HN $HL $Hmod $Hmax $HV $HB $HC $HX $HD]");
      [reflexivity|reflexivity|lia|lia|].
    iIntros "(HN & HL & #Hmod & #Hmax & HV & HB & HC & HX & HD)".
    change (stock_growth_const_call stock_control_get_capacity_name) with stock_control_capacity_call.
    iApply (wp_stock_growth_bind _ "__cap" _ cap _ (Frame ** L ** Done)%I
      with "[$Hmod $Hmax $HV $HB $HC $HN $HX $HL $HD]"); [reflexivity| |].
    { intros addr Ke. iIntros "(((#Hmod & #Hmax & HV & HB & HC & HN & HX) & HL & HD) & HK)".
      iApply (wp_stock_control_capacity_call with "[$Hmod $HV $HB $HC HN HX HL HD HK]");
        [reflexivity|rewrite Hsize; eexists; reflexivity|lia|].
      iIntros (ft Hft) "HV HB HC".
      iApply ("HK" with "[%] [HV HB HC HN HX HL HD]"); [exact Hft|].
      iFrame "#∗". }
    iIntros (cap_ptr) "(HF & HL & HD) HC".
    iApply (wp_stock_growth_return_capacity _ cap_ptr limit_ptr cap limit requested Frame
      with "[$HC $HL $HF HD]"); [reflexivity|reflexivity|reflexivity|exact Hgrow|exact Hlimit| |].
    { intros Hbelow Ke.
      iIntros "((Hcap & HL & #Hmod & (#Hmax & #Hcomp & #Hlimits & #Halloc) & HV & HB & HC & HN & HX) & HK)".
      iApply (wp_stock_growth_return_max_expr _ cap_ptr arg cap limit requested (L ** V ** B ** C ** ExtraState)%I
        with "[$Hmod $Hmax $Hcomp $Hcap $HN $HL $HV $HB $HC $HX HK]");
        [reflexivity|reflexivity|lia|lia|].
      iIntros "Hcap HN (HL & HV & HB & HC & HX)".
      iApply ("HK" with "[%] [$Hcap $HL $Hmod $Hmax $Hcomp $Hlimits $Halloc $HV $HB $HC $HN $HX]").
      apply ft_nop_id. }
    iIntros (rp) "(HC & HL & HF) HR".
    iApply (stock_growth_cleanup "__cap" cap_ptr rp cap with "[$HC HL HF HR HD]").
    iApply (stock_growth_cleanup "__ms" limit_ptr rp limit with "[$HL HF HR HD]").
    iApply Kmeth_val_ret. iApply ("HD" with "HF HR").
  Qed.
End RecommendCapacity.
