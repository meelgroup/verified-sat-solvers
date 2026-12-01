From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockQueueCallerProof
  StockScoreRemovalProof StockControlVectorProof StockLevelMoveProof.

Open Scope Z_scope.

Definition stock_allocator_max_name : obj_name :=
  Nscoped stock_level_allocator_class (Nfunction function_qualifiers.Nc "max_size" []).
Definition stock_allocator_max_numerator :=
  Eexplicit_cast cast_style.functional Tulong (Ecast (Cnoop Tulong)
    (Ecast (Cintegral Tulong) (Eunop Ubnot (Eint 0 Tint) Tint))).
Definition stock_allocator_max_denominator := Esizeof (inl stock_level_type) Tulong.
Definition stock_allocator_max_expr :=
  Ebinop Bdiv stock_allocator_max_numerator stock_allocator_max_denominator Tulong.
Definition stock_allocator_max_ast :=
  Build_Method Tulong stock_level_allocator_class QC [] CC_C Ar_Definite exception_spec.NoThrow
    (Some (UserDefined (Sseq [Sreturn (Some stock_allocator_max_expr)]))).

Lemma stock_allocator_max_in_tu :
  stock_decision_tu.(symbols) !! stock_allocator_max_name = Some (Omethod stock_allocator_max_ast).
Proof. vm_compute. reflexivity. Qed.

Definition stock_level_max_size : Z := 1152921504606846975.
Lemma stock_level_max_size_arithmetic :
  stock_level_max_size = 18446744073709551615 / 16 /\
  Z.min stock_level_max_size 9223372036854775807 = stock_level_max_size.
Proof. split; [reflexivity|apply Z.min_l; unfold stock_level_max_size; lia]. Qed.

Definition stock_allocator_const_ref := Tref (Tconst (Tnamed stock_level_allocator_class)).
Definition stock_allocator_traits_max_name : obj_name :=
  Ninst (Nscoped stock_level_traits_class
    (Nfunction function_qualifiers.N "max_size" [stock_allocator_const_ref]))
    [Atype (Tnamed stock_level_allocator_class); Avalue (Eint 0 Tint)].
Definition stock_allocator_traits_max_expr :=
  Emember_call false (inl (stock_allocator_max_name, Direct,
    Tfunction (@FunctionType type CC_C Ar_Definite Tulong [])))
    (Evar "__a" stock_allocator_const_ref) [].
Definition stock_allocator_traits_max_ast :=
  Build_Func Tulong [("__a", stock_allocator_const_ref)]%pstring CC_C Ar_Definite exception_spec.NoThrow
    (Some (Impl (Sseq [Sreturn (Some stock_allocator_traits_max_expr)]))).

Lemma stock_allocator_traits_max_in_tu :
  stock_decision_tu.(symbols) !! stock_allocator_traits_max_name =
    Some (Ofunction stock_allocator_traits_max_ast).
Proof. vm_compute. reflexivity. Qed.

Section AllocatorLimits.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma stock_limit_ulong z :
    0 <= z <= 18446744073709551615 -> has_type_prop (Vint z) Tulong.
  Proof. rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia. Qed.

  Local Lemma wp_stock_allocator_numerator ρ (P : mpred) K :
    P ** (Forall ft, [| ft_nop stock_decision_tu ft |] -* P -* K (Vint 18446744073709551615) ft)
    |-- wp_operand stock_decision_tu ρ stock_allocator_max_numerator K.
  Proof.
    iIntros "[HP HK]". unfold stock_allocator_max_numerator.
    iApply wp_operand_explicit_cast. iApply wp_operand_cast_noop. iApply wp_operand_cast_integral.
    iApply wp_operand_unop. iApply (wp_op_int _ _ 0); [exact int_bound_0|].
    iExists (Vint (-1)). iSplitR.
    { iPureIntro. apply (eval_unop_not stock_decision_tu int_rank.Iint Signed 0).
      apply int_bound_has_type. unfold int_bound. lia. }
    iExists (Vint 18446744073709551615). iSplitR.
    { iPureIntro. unfold conv_int. split; [apply int_bound_has_type; unfold int_bound; lia|reflexivity]. }
    iSplitR; [rewrite has_type_nonptr //; iPureIntro; apply stock_limit_ulong; lia|].
    iApply ("HK" with "[%] HP"). apply ft_nop_id.
  Qed.

  Lemma wp_stock_allocator_max_expr ρ (P : mpred) K :
    size_of σ stock_level_type = Some 16%N ->
    P ** (Forall ft, [| ft_nop stock_decision_tu ft |] -* P -* K (Vint stock_level_max_size) ft)
    |-- wp_operand stock_decision_tu ρ stock_allocator_max_expr K.
  Proof.
    intros Hsize. unfold stock_allocator_max_expr.
    iApply (wp_stock_heap_unsigned_binop _ Bdiv _ _ 18446744073709551615 16 Tulong Tulong _ P);
      [reflexivity|reflexivity|eexists; split; reflexivity| |apply wp_stock_allocator_numerator|].
    - change stock_level_max_size with (Z.quot 18446744073709551615 16).
      refine (eval_div stock_decision_tu (ty:=Tulong) 18446744073709551615 16 _ _ _ _);
        [lia|apply stock_limit_ulong; lia|apply stock_limit_ulong; lia|].
      change (has_type_prop (Vint stock_level_max_size) Tulong).
      apply stock_limit_ulong. unfold stock_level_max_size. lia.
    - intros Ke. iIntros "[HP HK]". unfold stock_allocator_max_denominator.
      iApply wp_operand_sizeof. iExists 16%N. iSplitR; [done|]. iSplitR.
      { iPureIntro. apply stock_limit_ulong. lia. }
      iApply ("HK" with "[%] HP"). apply ft_nop_id.
  Qed.

  (** The pinned C++17 allocator bound for the exact layout of Level. *)
  Theorem wp_stock_allocator_max (allocator : ptr) (Q : ptr -> epred) :
    size_of σ stock_level_type = Some 16%N ->
    (Forall rp : ptr, rp |-> primR Tulong 1$m (Vint stock_level_max_size) -* Q rp)
    |-- wp_method stock_decision_tu stock_allocator_max_ast [allocator] Q.
  Proof.
    intros Hsize. iIntros "HQ".
    iApply wp_method_intro. unfold stock_allocator_max_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_allocator_max_expr _ (Forall rp : ptr,
      rp |-> primR Tulong 1$m (Vint stock_level_max_size) -* Q rp)%I with "[$HQ]"); [exact Hsize|].
    iIntros (ft Hft) "HQ HR".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HR".
    iApply Hft. iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. simpl. iNext. iApply ("HQ" with "HR").
  Qed.

  Local Lemma wp_stock_allocator_traits_max_expr ρ (arg allocator : ptr) q K :
    _local ρ "__a" = arg -> size_of σ stock_level_type = Some 16%N ->
    let A := (arg |-> primR stock_level_allocator_ref q$m (Vref allocator))%I in
    denoteModule stock_decision_tu ** A **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* A -* K (Vint stock_level_max_size) ft)
    |-- wp_operand stock_decision_tu ρ stock_allocator_traits_max_expr K.
  Proof.
    intros Hlocal Hsize A. iIntros "(#Hmod & HA & HK)".
    unfold stock_allocator_traits_max_expr. iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_lval_var. rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iExists allocator. iSplit.
    - iExists (cQp.mk false q). iFrame "HA".
    - cbn [nd_seqs wp.WPE.Mmap]. unfold dispatch. iNext.
      unfold wp_mfptr.
      change (Tmember_func (Tconst (Tnamed stock_level_allocator_class))
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tulong []))))
        with (type_of_value (Omethod stock_allocator_max_ast)).
      iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
      iDestruct (denoteModule_denoteSymbol _ _ _ stock_allocator_max_in_tu with "Hmod") as "#Hmethod".
      iEval (unfold denoteSymbol; cbn [stock_allocator_max_ast m_body]; rewrite _at_as_Rep) in "Hmethod".
      iDestruct (method_at_ok stock_decision_tu Hmodel stock_allocator_max_ast
        (_global stock_allocator_max_name) with "Hmethod") as "Hcall".
      iApply "Hcall". iApply wp_stock_allocator_max; [exact Hsize|].
      iIntros (rp) "HR". iApply interp_intro_id. rewrite operand_receive.unlock.
      iExists (Vint stock_level_max_size).
      iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "HR". iFrame "HR".
      iApply ("HK" with "[%] HA"). repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  (** allocator_traits dispatches to the native allocator method on this SDK. *)
  Theorem wp_stock_allocator_traits_max (arg allocator : ptr) q (Q : ptr -> epred) :
    size_of σ stock_level_type = Some 16%N ->
    let A := (arg |-> primR stock_level_allocator_ref q$m (Vref allocator))%I in
    denoteModule stock_decision_tu ** A **
    (Forall rp : ptr, A -* rp |-> primR Tulong 1$m (Vint stock_level_max_size) -* Q rp)
    |-- wp_func stock_decision_tu stock_allocator_traits_max_ast [arg] Q.
  Proof.
    intros Hsize A. iIntros "(#Hmod & HA & HQ)".
    iApply wp_func_intro. unfold stock_allocator_traits_max_ast. cbn.
    iNext. iApply wp_seq. rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_allocator_traits_max_expr with "[$Hmod $HA HQ]"); [reflexivity|exact Hsize|].
    iIntros (ft Hft) "HA HR". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HR".
    iApply Hft. iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. simpl. iNext. iApply ("HQ" with "HA HR").
  Qed.
End AllocatorLimits.

Definition stock_ulong_less_class : globname :=
  Ninst "std::__1::__less"%cpp_name [Atype Tvoid; Atype Tvoid].
Definition stock_ulong_const_ref := Tref (Tconst Tulong).
Definition stock_ulong_less_name : obj_name :=
  Ninst (Nscoped stock_ulong_less_class
    (Nop function_qualifiers.Nc OOCall [stock_ulong_const_ref; stock_ulong_const_ref]))
    [Atype Tulong; Atype Tulong].
Definition stock_ulong_read_ref local := Ecast Cl2r (Evar local stock_ulong_const_ref).
Definition stock_ulong_less_expr :=
  Ebinop Blt (stock_ulong_read_ref "__lhs") (stock_ulong_read_ref "__rhs") Tbool.
Definition stock_ulong_less_ast :=
  Build_Method Tbool stock_ulong_less_class QC
    [("__lhs", stock_ulong_const_ref); ("__rhs", stock_ulong_const_ref)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq [Sreturn (Some stock_ulong_less_expr)]))).

Lemma stock_ulong_less_in_tu :
  stock_decision_tu.(symbols) !! stock_ulong_less_name = Some (Omethod stock_ulong_less_ast).
Proof. vm_compute. reflexivity. Qed.

Section CompareLimits.
  Context `{Σ : cpp_logic} {σ : genv}.
  Context (tu : translation_unit).

  Local Lemma wp_stock_ulong_read_ref_in ρ local (arg target : ptr) q qa number (P : mpred) K :
    _local ρ local = arg ->
    let Arg := (arg |-> primR (Tref Tulong) qa$m (Vref target))%I in
    let Cell := (target |-> primR Tulong q (Vint number))%I in
    Arg ** Cell ** P **
    (Forall ft, [| ft_nop tu ft |] -* Arg -* Cell -* P -* K (Vint number) ft)
    |-- wp_operand tu ρ (stock_ulong_read_ref local) K.
  Proof.
    intros Hlocal Arg Cell. iIntros "(HA & HC & HP & HK)".
    unfold stock_ulong_read_ref. iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_var.
    rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iExists target. iSplit.
    - iExists (cQp.mk false qa). iFrame "HA".
    - iExists (Vint number). iSplit.
      + iExists q. iFrame "HC".
      + iApply ("HK" with "[%] HA HC HP"). apply ft_nop_id.
  Qed.

  Lemma wp_stock_ulong_less_expr_in ρ (la ra l r : ptr) ql qr qal qar left right K :
    _local ρ "__lhs" = la -> _local ρ "__rhs" = ra ->
    let A := (la |-> primR (Tref Tulong) qal$m (Vref l))%I in
    let B := (ra |-> primR (Tref Tulong) qar$m (Vref r))%I in
    let L := (l |-> primR Tulong ql (Vint left))%I in
    let R := (r |-> primR Tulong qr (Vint right))%I in
    let P := (A ** L ** B ** R)%I in
    P ** (Forall ft, [| ft_nop tu ft |] -* P -* K (Vbool (bool_decide (left < right))) ft)
    |-- wp_operand tu ρ stock_ulong_less_expr K.
  Proof.
    intros Hl Hr A B L R P. iIntros "((HA & HL & HB & HR) & HK)".
    iDestruct (observe (has_type (Vint left) Tulong) with "HL") as "#Hleft".
    iDestruct (observe (has_type (Vint right) Tulong) with "HR") as "#Hright".
    iEval (rewrite has_type_nonptr //) in "Hleft". iDestruct "Hleft" as %Hleft.
    iEval (rewrite has_type_nonptr //) in "Hright". iDestruct "Hright" as %Hright.
    unfold stock_ulong_less_expr.
    iApply (wp_stock_heap_unsigned_binop_in tu _ Blt _ _ left right Tulong Tbool _ P
      with "[$HA $HL $HB $HR HK]");
      [reflexivity|reflexivity|eexists; split; reflexivity| | | |].
    - eapply eval_lt; [typeclasses eauto|constructor|exact Hleft|exact Hright].
    - intros Ke. iIntros "((HA & HL & HB & HR) & HK)".
      iApply (wp_stock_ulong_read_ref_in ρ "__lhs" la l ql qal left (B ** R)%I
        with "[$HA $HL $HB $HR HK]"); [exact Hl|].
      iIntros (ft Hft) "HA HL [HB HR]". iApply ("HK" with "[%] [$HA $HL $HB $HR]"); exact Hft.
    - intros Ke. iIntros "((HA & HL & HB & HR) & HK)".
      iApply (wp_stock_ulong_read_ref_in ρ "__rhs" ra r qr qar right (A ** L)%I
        with "[$HA $HL $HB $HR HK]"); [exact Hr|].
      iIntros (ft Hft) "HB HR [HA HL]". iApply ("HK" with "[%] [$HA $HL $HB $HR]"); exact Hft.
    - iIntros (ft Hft) "HP". iApply ("HK" with "[%] HP"); exact Hft.
  Qed.

  (** The unsigned long specialization shared by libc++ min and max. *)
  Theorem wp_stock_ulong_less_in (compare la ra l r : ptr) ql qr qal qar left right
      (Q : ptr -> epred) :
    let P := (la |-> primR (Tref Tulong) qal$m (Vref l) **
      l |-> primR Tulong ql (Vint left) **
      ra |-> primR (Tref Tulong) qar$m (Vref r) **
      r |-> primR Tulong qr (Vint right))%I in
    P ** (Forall rp : ptr, P -* rp |-> primR Tbool 1$m (Vbool (bool_decide (left < right))) -* Q rp)
    |-- wp_method tu stock_ulong_less_ast [compare; la; ra] Q.
  Proof.
    intros P. iIntros "[HP HQ]".
    iApply wp_method_intro. unfold stock_ulong_less_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_ulong_less_expr_in _ la ra l r ql qr qal qar left right with "[$HP HQ]");
      [reflexivity|reflexivity|].
    iIntros (ft Hft) "HP HR". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HR".
    iApply Hft. iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. simpl. iNext. iApply ("HQ" with "HP HR").
  Qed.
End CompareLimits.

Section CompareLimitsDecision.
  Context `{Σ : cpp_logic} {σ : genv}.

  Lemma wp_stock_ulong_less_expr ρ (la ra l r : ptr) ql qr qal qar left right K :
    _local ρ "__lhs" = la -> _local ρ "__rhs" = ra ->
    let A := (la |-> primR (Tref Tulong) qal$m (Vref l))%I in
    let B := (ra |-> primR (Tref Tulong) qar$m (Vref r))%I in
    let L := (l |-> primR Tulong ql (Vint left))%I in
    let R := (r |-> primR Tulong qr (Vint right))%I in
    let P := (A ** L ** B ** R)%I in
    P ** (Forall ft, [| ft_nop stock_decision_tu ft |] -* P -* K (Vbool (bool_decide (left < right))) ft)
    |-- wp_operand stock_decision_tu ρ stock_ulong_less_expr K.
  Proof. apply wp_stock_ulong_less_expr_in. Qed.

  Theorem wp_stock_ulong_less (compare la ra l r : ptr) ql qr qal qar left right
      (Q : ptr -> epred) :
    let P := (la |-> primR (Tref Tulong) qal$m (Vref l) **
      l |-> primR Tulong ql (Vint left) **
      ra |-> primR (Tref Tulong) qar$m (Vref r) **
      r |-> primR Tulong qr (Vint right))%I in
    P ** (Forall rp : ptr, P -* rp |-> primR Tbool 1$m (Vbool (bool_decide (left < right))) -* Q rp)
    |-- wp_method stock_decision_tu stock_ulong_less_ast [compare; la; ra] Q.
  Proof. apply wp_stock_ulong_less_in. Qed.
End CompareLimitsDecision.

Definition stock_long_limit_impl_class : globname :=
  Ninst "std::__1::__libcpp_numeric_limits"%cpp_name [Atype Tlong; Avalue (Eint 1 Tbool)].
Definition stock_long_limit_impl_name : obj_name :=
  Nscoped stock_long_limit_impl_class (Nfunction function_qualifiers.N "max" []).
Definition stock_long_limit_global : obj_name := Nscoped stock_long_limit_impl_class (Nid "__max").
Definition stock_long_limit_read :=
  Ecast Cl2r (Eglobal stock_long_limit_global (Tconst Tlong)).
Definition stock_long_limit_type := Tfunction (@FunctionType type CC_C Ar_Definite Tlong []).
Definition stock_long_limit_impl_call :=
  Ecall (Ecast Cfun2ptr (Eglobal stock_long_limit_impl_name stock_long_limit_type)) [].
Definition stock_long_limit_name : obj_name :=
  Nscoped (Ninst "std::__1::numeric_limits"%cpp_name [Atype Tlong])
    (Nfunction function_qualifiers.N "max" []).
Definition stock_long_limit_ast expr :=
  Build_Func Tlong [] CC_C Ar_Definite exception_spec.NoThrow (Some (Impl (Sseq [Sreturn (Some expr)]))).

Lemma stock_long_limit_impl_in_tu :
  stock_decision_tu.(symbols) !! stock_long_limit_impl_name =
    Some (Ofunction (stock_long_limit_ast stock_long_limit_read)).
Proof. vm_compute. reflexivity. Qed.
Lemma stock_long_limit_in_tu :
  stock_decision_tu.(symbols) !! stock_long_limit_name =
    Some (Ofunction (stock_long_limit_ast stock_long_limit_impl_call)).
Proof. vm_compute. reflexivity. Qed.

Section SignedLimits.
  Context `{Σ : cpp_logic} {σ : genv}.
  Context (tu : translation_unit).

  Definition stock_long_limitR q :=
    (_global stock_long_limit_global |-> primR Tlong (cQp.mk true q)
      (Vint 9223372036854775807))%I.

  Local Lemma wp_stock_long_limit_body_in expr (P : mpred) (Q : ptr -> epred) :
    (forall ρ Ke, P **
      (Forall ft, [| ft_nop tu ft |] -* P -* Ke (Vint 9223372036854775807) ft)
      |-- wp_operand tu ρ expr Ke) ->
    P ** (Forall rp : ptr, P -* rp |-> primR Tlong 1$m (Vint 9223372036854775807) -* Q rp)
    |-- wp_func tu (stock_long_limit_ast expr) [] Q.
  Proof.
    intros Hexpr. iIntros "[HP HQ]".
    iApply wp_func_intro. unfold stock_long_limit_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (Hexpr with "[$HP HQ]").
    iIntros (ft Hft) "HP HR". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HR".
    iApply Hft. iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. simpl. iNext. iApply ("HQ" with "HP HR").
  Qed.

  Lemma wp_stock_long_limit_impl_in q (Q : ptr -> epred) :
    stock_long_limitR q **
    (Forall rp : ptr, stock_long_limitR q -* rp |-> primR Tlong 1$m (Vint 9223372036854775807) -* Q rp)
    |-- wp_func tu (stock_long_limit_ast stock_long_limit_read) [] Q.
  Proof.
    iApply wp_stock_long_limit_body_in. intros ρ Ke. iIntros "[HL HK]".
    unfold stock_long_limit_read. iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_global.
    cbn [read_decl erase_qualifiers].
    iEval (unfold stock_long_limitR) in "HL".
    iDestruct (observe (reference_to Tlong _) with "HL") as "#Hglobal".
    iSplitR; [iExact "Hglobal"|]. iExists (Vint 9223372036854775807). iSplit.
    - iExists (cQp.mk true q). iFrame.
    - iApply ("HK" with "[%] HL"). apply ft_nop_id.
  Qed.

  (** The pinned signed limit query reads the initialized SDK constant. *)
  Theorem wp_stock_long_limit_in q (Q : ptr -> epred) :
    language_version tu = lang_version.Cpp17 ->
    tu.(symbols) !! stock_long_limit_impl_name = Some (Ofunction (stock_long_limit_ast stock_long_limit_read)) ->
    denoteModule tu **
    reference_to stock_long_limit_type (_global stock_long_limit_impl_name) **
    stock_long_limitR q **
    (Forall rp : ptr, stock_long_limitR q -* rp |-> primR Tlong 1$m (Vint 9223372036854775807) -* Q rp)
    |-- wp_func tu (stock_long_limit_ast stock_long_limit_impl_call) [] Q.
  Proof.
    intros Hver Himpl.
    set (P := (denoteModule tu **
      reference_to stock_long_limit_type (_global stock_long_limit_impl_name) ** stock_long_limitR q)%I).
    iIntros "(#Hmod & #Hfn & HL & HQ)".
    iApply (wp_stock_long_limit_body_in _ P with "[$Hmod $Hfn $HL HQ]").
    - intros ρ Ke. iIntros "((#Hmod & #Hfn & HL) & HK)".
      unfold stock_long_limit_impl_call. iApply wp_operand_call.
      unfold wp_call. iIntros "%Hmodel". rewrite Hver. unfold wp_args. cbn. unfold WPE.Mseq.
      iApply wp_operand_cast_fun2ptr_cpp. iApply wp_lval_global.
      cbn [read_decl erase_qualifiers]. iSplitR; [iExact "Hfn"|].
      iExists (_global stock_long_limit_impl_name). iSplitR; [done|]. iNext.
      iDestruct (denoteModule_denoteSymbol _ _ _ Himpl with "Hmod") as "#Hcode".
      iEval (unfold denoteSymbol; cbn [stock_long_limit_ast f_body]; rewrite _at_as_Rep) in "Hcode".
      iDestruct (code_at_ok tu Hmodel (stock_long_limit_ast stock_long_limit_read)
        (_global stock_long_limit_impl_name) with "Hcode") as "Hcall".
      iApply "Hcall". iApply (wp_stock_long_limit_impl_in with "[$HL HK]").
      iIntros (rp) "HL HR". iApply interp_intro_id.
      rewrite operand_receive.unlock. iExists (Vint 9223372036854775807).
      iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "HR". iFrame "HR".
      iApply ("HK" with "[%] [$Hmod $Hfn $HL]"). repeat apply ft_nop_seq; apply ft_nop_id.
    - iIntros (rp) "(_ & _ & HL) HR". iApply ("HQ" with "HL HR").
  Qed.
End SignedLimits.

Section SignedLimitsDecision.
  Context `{Σ : cpp_logic} {σ : genv}.

  Lemma wp_stock_long_limit_impl q (Q : ptr -> epred) :
    stock_long_limitR q **
    (Forall rp : ptr, stock_long_limitR q -* rp |-> primR Tlong 1$m (Vint 9223372036854775807) -* Q rp)
    |-- wp_func stock_decision_tu (stock_long_limit_ast stock_long_limit_read) [] Q.
  Proof. apply wp_stock_long_limit_impl_in. Qed.

  Theorem wp_stock_long_limit q (Q : ptr -> epred) :
    denoteModule stock_decision_tu **
    reference_to stock_long_limit_type (_global stock_long_limit_impl_name) **
    stock_long_limitR q **
    (Forall rp : ptr, stock_long_limitR q -* rp |-> primR Tlong 1$m (Vint 9223372036854775807) -* Q rp)
    |-- wp_func stock_decision_tu (stock_long_limit_ast stock_long_limit_impl_call) [] Q.
  Proof. apply wp_stock_long_limit_in; [reflexivity|exact stock_long_limit_impl_in_tu|..]. Qed.
End SignedLimitsDecision.
