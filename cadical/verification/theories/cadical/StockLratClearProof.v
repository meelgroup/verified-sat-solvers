From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockQueueCallerProof StockQueueSearchProof
  StockScoreHeapProof StockScoreShrinkProof StockTrailDecisionProof StockWatchLookupProof
  StockTrailConstructProof StockTrailAnnotationProof StockPhaseChoiceProof.

Open Scope Z_scope.

Definition stock_lrat_allocator_class : globname :=
  Ninst "std::__1::allocator"%cpp_name [Atype Tlonglong].
Definition stock_lrat_vector_class : globname :=
  Ninst "std::__1::vector"%cpp_name [Atype Tlonglong; Atype (Tnamed stock_lrat_allocator_class)].
Definition stock_lrat_pointer := Tptr Tlonglong.
Definition stock_lrat_this := Ethis (Tptr (Tnamed stock_lrat_vector_class)).
Definition stock_lrat_const_this := Ecast (Cnoop (Tptr (Tconst (Tnamed stock_lrat_vector_class)))) stock_lrat_this.
Definition stock_lrat_begin_read := indexed_buffer_read_on false stock_lrat_vector_class Tlonglong "__begin_".
Definition stock_lrat_size_name := stock_libcpp_vector_size_name stock_lrat_vector_class.
Definition stock_lrat_size_ast := stock_libcpp_vector_size_ast stock_lrat_vector_class Tlonglong.
Definition stock_lrat_base_name :=
  Nscoped stock_lrat_vector_class (Nfunction function_qualifiers.N "__base_destruct_at_end" [stock_lrat_pointer]).
Definition stock_lrat_annotate_name :=
  Nscoped stock_lrat_vector_class (Nfunction function_qualifiers.Nc "__annotate_shrink" [Tulong]).
Definition stock_lrat_clear_name :=
  Nscoped stock_lrat_vector_class (Nfunction function_qualifiers.N "clear" []).
Definition stock_lrat_old_size_read := Ecast Cl2r (Evar "__old_size" Tulong).
Definition stock_lrat_size_call := stock_vector_member_call stock_lrat_const_this stock_lrat_size_name Tulong [] [].
Definition stock_lrat_begin_destroy_call :=
  stock_vector_member_call stock_lrat_this stock_lrat_base_name Tvoid [stock_lrat_pointer] [stock_lrat_begin_read].
Definition stock_lrat_clear_annotate_call :=
  stock_vector_member_call stock_lrat_const_this stock_lrat_annotate_name Tvoid [Tulong] [stock_lrat_old_size_read].
Definition stock_lrat_clear_decl := Sdecl [Dvar "__old_size" Tulong (Some stock_lrat_size_call)].
Definition stock_lrat_clear_ast :=
  Build_Method Tvoid stock_lrat_vector_class QM [] CC_C Ar_Definite exception_spec.NoThrow
    (Some (UserDefined (Sseq
      [stock_lrat_clear_decl; Sexpr stock_lrat_begin_destroy_call; Sexpr stock_lrat_clear_annotate_call]))).

Lemma stock_lrat_size_in_tu :
  stock_propagation_tu.(symbols) !! stock_lrat_size_name = Some (Omethod stock_lrat_size_ast).
Proof. vm_compute. reflexivity. Qed.

Lemma stock_lrat_clear_in_tu :
  stock_propagation_tu.(symbols) !! stock_lrat_clear_name = Some (Omethod stock_lrat_clear_ast).
Proof. vm_compute. reflexivity. Qed.

Section LratClear.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_lrat_clear_extentR :=
    stock_libcpp_vector_extentR stock_lrat_vector_class Tlonglong.

  Local Lemma wp_stock_lrat_size_call ρ (vec buffer : ptr) qo qb qe count K :
    _this ρ = vec -> is_Some (size_of σ Tlonglong) -> 0 <= count <= 9223372036854775807 ->
    let V := stock_lrat_clear_extentR vec buffer qo qb qe count in
    denoteModule stock_propagation_tu ** V **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* V -* K (Vint count) ft)
    |-- wp_operand stock_propagation_tu ρ stock_lrat_size_call K.
  Proof.
    intros Hthis Hsize Hcount V. iIntros "(#HM & HV & HK)".
    iAssert (reference_to (Tnamed stock_lrat_vector_class) vec) with "[HV]" as "#Href".
    { unfold V, stock_lrat_clear_extentR, stock_libcpp_vector_extentR, indexed_bufferR.
      iEval (rewrite _at_sep) in "HV". iDestruct "HV" as "([HO _] & _)".
      iApply (structR_reference_to with "HO"). }
    unfold stock_lrat_size_call.
    iApply (wp_stock_vector_const_member_noargs_in stock_propagation_tu stock_lrat_vector_class
      ρ vec stock_lrat_const_this stock_lrat_size_name stock_lrat_size_ast Tulong (Vint count) V
      with "[$HM $Href $HV $HK]");
      [reflexivity|reflexivity|exact stock_lrat_size_in_tu|reflexivity|eexists; reflexivity|
        reflexivity|reflexivity|reflexivity| |].
    - intros Ke. iIntros "[#Href HK]". cbn [read_arrow].
      unfold stock_lrat_const_this, stock_lrat_this.
      iApply wp_operand_cast_noop. iApply wp_operand_this. rewrite Hthis.
      iDestruct (observe (valid_ptr vec) with "Href") as "#Hv".
      iDestruct (observe [| aligned_ptr_ty (Tnamed stock_lrat_vector_class) vec |] with "Href") as %Ha.
      iSplitR; [iExact "Hv"|]. iSplitR.
      { rewrite has_type_ptr'. iFrame "Hv". iPureIntro.
        apply (proj2 (aligned_ptr_ty_erase_qualifiers _ _)). exact Ha. }
      iSplitR; [rewrite reference_to_erase; iExact "Href"|iExact "HK"].
    - intros Q. apply wp_stock_libcpp_vector_size_in; [reflexivity|exact Hsize|exact Hcount].
  Qed.

  Theorem wp_stock_lrat_clear (vec buffer : ptr) qo qb qe count
      (Before Cleared After : mpred) (Q : ptr -> epred) :
    is_Some (size_of σ Tlonglong) -> 0 <= count <= 9223372036854775807 ->
    let V n := stock_lrat_clear_extentR vec buffer qo qb qe n in
    let Old ps := (ps |-> primR Tulong 1$m (Vint count))%I in
    (forall ρ K, _this ρ = vec ->
      V count ** Before **
      (Forall ft, [| ft_nop stock_propagation_tu ft |] -* V 0 -* Cleared -* K Vvoid ft)
      |-- wp_operand stock_propagation_tu ρ stock_lrat_begin_destroy_call K) ->
    (forall ρ ps K, _this ρ = vec -> _local ρ "__old_size" = ps ->
      V 0 ** Cleared ** Old ps **
      (Forall ft, [| ft_nop stock_propagation_tu ft |] -* V 0 -* After -* Old ps -* K Vvoid ft)
      |-- wp_operand stock_propagation_tu ρ stock_lrat_clear_annotate_call K) ->
    denoteModule stock_propagation_tu ** V count ** Before **
    (Forall rp : ptr, V 0 -* After -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_propagation_tu stock_lrat_clear_ast [vec] Q.
  Proof.
    intros Hsize Hcount V Old Hdestroy Hann. iIntros "(#HM & HV & HBefore & HQ)".
    iApply wp_method_intro. unfold stock_lrat_clear_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. unfold stock_lrat_clear_decl. rewrite wp_decls_eq /=.
    iModIntro. iNext. iIntros (ps).
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    iApply (wp_stock_lrat_size_call with "[$HM $HV HBefore HQ]");
      [reflexivity|exact Hsize|exact Hcount|].
    iIntros (ft Hft) "HV HOld". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HOld".
    iApply Hft. do 2 iModIntro. iNext. iModIntro.
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of type_of is_value_type].
    iApply (Hdestroy with "[$HV $HBefore HOld HQ]"); [reflexivity|].
    iIntros (ftd Hftd) "HV HCleared". iApply Hftd. iApply wp_block_fupd_mono.
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of type_of is_value_type].
    iApply (Hann with "[$HV $HCleared $HOld HQ]"); [reflexivity|reflexivity|].
    iIntros (fta Hfta) "HV HAfter HOld". iApply Hfta. iApply wp_block_fupd_mono.
    iApply wp_block_nil. rewrite /Kfree /Kfree_inner /=.
    rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (unfold Old; rewrite primR_anyR) in "HOld". iFrame "HOld".
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iIntros (rp) "Hret". iNext. iApply ("HQ" with "HV HAfter Hret").
  Qed.
End LratClear.

Definition stock_lrat_allocator_ref := Tref (Tnamed stock_lrat_allocator_class).
Definition stock_lrat_allocator_traits :=
  Ninst "std::__1::allocator_traits"%cpp_name [Atype (Tnamed stock_lrat_allocator_class)].
Definition stock_lrat_traits_destroy_name :=
  Ninst (Nscoped stock_lrat_allocator_traits
    (Nfunction function_qualifiers.N "destroy" [stock_lrat_allocator_ref; stock_lrat_pointer]))
    [Atype Tlonglong; Avalue (Eint 0 Tint)].
Definition stock_lrat_traits_destroy_type :=
  Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [stock_lrat_allocator_ref; stock_lrat_pointer]).
Definition stock_lrat_to_address_name :=
  Ninst (Nscoped "std::__1"%cpp_name
    (Nfunction function_qualifiers.N "__to_address" [stock_lrat_pointer])) [Atype Tlonglong].
Definition stock_lrat_to_address_type :=
  Tfunction (@FunctionType type CC_C Ar_Definite stock_lrat_pointer [stock_lrat_pointer]).
Definition stock_lrat_read_pointer (arg : ident) := Ecast Cl2r (Evar arg stock_lrat_pointer).
Definition stock_lrat_end_field :=
  Emember true stock_lrat_this (field_name.Id "__end_") false stock_lrat_pointer.
Definition stock_lrat_publish_end :=
  Sexpr (Eassign stock_lrat_end_field (stock_lrat_read_pointer "__new_last") stock_lrat_pointer).
Definition stock_lrat_cursor_decl :=
  Sdecl [Dvar "__soon_to_be_end" stock_lrat_pointer (Some (Ecast Cl2r stock_lrat_end_field))].
Definition stock_lrat_cursor_more :=
  Ebinop Bneq (stock_lrat_read_pointer "__new_last")
    (stock_lrat_read_pointer "__soon_to_be_end") Tbool.
Definition stock_lrat_prev :=
  Ecast Cl2r (Epredec (Evar "__soon_to_be_end" stock_lrat_pointer) stock_lrat_pointer).
Definition stock_lrat_prev_address :=
  Ecall (Ecast Cfun2ptr (Eglobal stock_lrat_to_address_name stock_lrat_to_address_type)) [stock_lrat_prev].
Definition stock_lrat_capacity_class :=
  Nscoped stock_lrat_vector_class (Nfirst_child "__cap_").
Definition stock_lrat_allocator_expr :=
  Emember false (Emember true stock_lrat_this (Nfirst_child "__cap_") false (Tnamed stock_lrat_capacity_class))
    (field_name.Id "__alloc_") false (Tnamed stock_lrat_allocator_class).
Definition stock_lrat_destroy_expr :=
  Ecall (Ecast Cfun2ptr (Eglobal stock_lrat_traits_destroy_name stock_lrat_traits_destroy_type))
    [stock_lrat_allocator_expr; stock_lrat_prev_address].
Definition stock_lrat_destroy_loop :=
  Swhile None stock_lrat_cursor_more (Sexpr stock_lrat_destroy_expr).
Definition stock_lrat_base_ast :=
  Build_Method Tvoid stock_lrat_vector_class QM [("__new_last", stock_lrat_pointer)]%pstring
    CC_C Ar_Definite exception_spec.NoThrow
    (Some (UserDefined (Sseq [stock_lrat_cursor_decl; stock_lrat_destroy_loop; stock_lrat_publish_end]))).

Lemma stock_lrat_base_in_tu :
  stock_propagation_tu.(symbols) !! stock_lrat_base_name = Some (Omethod stock_lrat_base_ast).
Proof. vm_compute. reflexivity. Qed.

Section LratClearLoop.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_lrat_read_pointer ρ arg (pa target : ptr) q K :
    _local ρ arg = pa ->
    pa |-> primR stock_lrat_pointer q$m (Vptr target) **
    (pa |-> primR stock_lrat_pointer q$m (Vptr target) -* K (Vptr target) FreeTemps.id)
    |-- wp_operand stock_propagation_tu ρ (stock_lrat_read_pointer arg) K.
  Proof.
    intros Hlocal. iIntros "[Hp HK]".
    unfold stock_lrat_read_pointer. iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_var.
    rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to stock_lrat_pointer pa) with "Hp") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vptr target). iSplit.
    - iExists (cQp.mk false q). iFrame "Hp".
    - iApply ("HK" with "Hp").
  Qed.

  Local Lemma wp_stock_lrat_cursor_more ρ (pnew cursor buffer : ptr) qnew qcursor pos sz K :
    _local ρ "__new_last" = pnew -> _local ρ "__soon_to_be_end" = cursor ->
    size_of σ Tlonglong = Some sz -> (0 < sz)%N ->
    let Last := buffer .[ Tlonglong ! 0 ] in
    let Current := buffer .[ Tlonglong ! pos ] in
    let N := (pnew |-> primR stock_lrat_pointer qnew$m (Vptr Last))%I in
    let C := (cursor |-> primR stock_lrat_pointer qcursor$m (Vptr Current))%I in
    N ** C ** (N -* C -* K (Vbool (negb (bool_decide ((0 : Z) = pos)))) (1 >*> 1)%free)
    |-- wp_operand stock_propagation_tu ρ stock_lrat_cursor_more K.
  Proof.
    intros Hnew Hcursor Hsize Hpositive Last Current N C. iIntros "(Hnew & Hcursor & HK)".
    iDestruct (observe (has_type (Vptr Last) stock_lrat_pointer) with "Hnew") as "#Hnew_type".
    iDestruct (observe (has_type (Vptr Current) stock_lrat_pointer) with "Hcursor") as "#Hcursor_type".
    iAssert (eval_binop stock_propagation_tu Bneq stock_lrat_pointer stock_lrat_pointer Tbool
      (Vptr Last) (Vptr Current) (Vbool (negb (bool_decide ((0 : Z) = pos))))) as "Hcompare".
    { iRight. iDestruct (has_type_ptr_valid with "Hnew_type") as "#Hnew_valid".
      iDestruct (has_type_ptr_valid with "Hcursor_type") as "#Hcursor_valid".
      iAssert (ptr_comparable Last Current (bool_decide ((0 : Z) = pos))) as "Hcomparable".
      { iApply (ptr_comparable_valid_idx Tlonglong _ _ buffer sz 0 pos
          Hsize Hpositive eq_refl eq_refl with "[$Hnew_valid $Hcursor_valid]"). }
      iDestruct (eval_ptr_neq stock_propagation_tu Tlonglong Last Current
        (bool_decide ((0 : Z) = pos)) with "[Hcomparable]") as "[$ _]".
      rewrite -eval_ptr_eq. iFrame "Hcomparable Hnew_type Hcursor_type". }
    unfold stock_lrat_cursor_more. iApply wp_operand_binop; [reflexivity|].
    iApply eval2_intro. iSplit.
    - iApply (wp_stock_lrat_read_pointer with "[$Hnew Hcursor HK Hcompare]"); [exact Hnew|].
      iIntros "Hnew".
      iApply (wp_stock_lrat_read_pointer with "[$Hcursor Hnew HK Hcompare]"); [exact Hcursor|].
      iIntros "Hcursor". iExists (Vbool _). iSplitR; [iFrame "Hcompare"; done|].
      iApply ("HK" with "Hnew Hcursor").
    - iApply (wp_stock_lrat_read_pointer with "[$Hcursor Hnew HK Hcompare]"); [exact Hcursor|].
      iIntros "Hcursor".
      iApply (wp_stock_lrat_read_pointer with "[$Hnew Hcursor HK Hcompare]"); [exact Hnew|].
      iIntros "Hnew". iExists (Vbool _). iSplitR; [iFrame "Hcompare"; done|].
      iApply ("HK" with "Hnew Hcursor").
  Qed.

  Theorem wp_stock_lrat_destroy_loop ρ (pnew cursor buffer : ptr) qnew sz (n : nat)
      (P : nat -> mpred) (K : Kpred) :
    _local ρ "__new_last" = pnew -> _local ρ "__soon_to_be_end" = cursor ->
    size_of σ Tlonglong = Some sz -> (0 < sz)%N ->
    let N := (pnew |-> primR stock_lrat_pointer qnew$m (Vptr (buffer .[ Tlonglong ! 0 ])))%I in
    let C k := (cursor |-> primR stock_lrat_pointer 1$m (Vptr (buffer .[ Tlonglong ! Z.of_nat k ])))%I in
    (forall k Ke, C (S k) ** P (S k) **
      (Forall ft, [| ft_nop stock_propagation_tu ft |] -* C k -* P k -* Ke Vvoid ft)
      |-- wp_operand stock_propagation_tu ρ stock_lrat_destroy_expr Ke) ->
    N ** C n ** P n ** (N -* C 0%nat -* P 0%nat -* K Normal)
    |-- wp stock_propagation_tu ρ stock_lrat_destroy_loop K.
  Proof.
    intros Hnew Hcursor Hsize Hpositive N C Hstep.
    induction n as [|n IH].
    - iIntros "(HN & HC & HP & HK)".
      unfold stock_lrat_destroy_loop. iApply wp_while_unroll.
      unfold while_unroll. iApply wp_if. cbn [pre_stmt]. iNext. unfold wp_test.
      iApply (wp_stock_lrat_cursor_more with "[$HN $HC HP HK]");
        [exact Hnew|exact Hcursor|exact Hsize|exact Hpositive|].
      iIntros "HN HC". rewrite bool_decide_eq_true_2; [|reflexivity].
      simpl. iApply (ft_nop_seq _ _ _ (ft_nop_id stock_propagation_tu) (ft_nop_id stock_propagation_tu)).
      iApply wp_break. iNext. iApply ("HK" with "HN HC HP").
    - iIntros "(HN & HC & HP & HK)".
      unfold stock_lrat_destroy_loop. iApply wp_while_unroll.
      unfold while_unroll. iApply wp_if. cbn [pre_stmt]. iNext. unfold wp_test.
      iApply (wp_stock_lrat_cursor_more with "[$HN $HC HP HK]");
        [exact Hnew|exact Hcursor|exact Hsize|exact Hpositive|].
      iIntros "HN HC". rewrite bool_decide_eq_false_2; [|lia].
      simpl. iApply (ft_nop_seq _ _ _ (ft_nop_id stock_propagation_tu) (ft_nop_id stock_propagation_tu)).
      iApply wp_expr. iNext. unfold wp_discard. cbn [valcat_of type_of].
      iApply (Hstep n with "[$HC $HP HN HK]").
      iIntros (ft Hft) "HC HP". iApply Hft.
      rewrite /Kloop /Kloop_inner /=. iNext. iApply (IH with "[$HN $HC $HP $HK]").
  Qed.
End LratClearLoop.

Section LratBaseDestruct.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_lrat_cursor_decl ρ (vec buffer : ptr) qo qb qe count ss K :
    _this ρ = vec ->
    let V := stock_lrat_clear_extentR vec buffer qo qb qe count in
    let finish := buffer .[ Tlonglong ! count ] in
    V ** (Forall cursor : ptr, V -* cursor |-> primR stock_lrat_pointer 1$m (Vptr finish) -*
      wp_block stock_propagation_tu (Rbind "__soon_to_be_end" cursor ρ) ss
        (Kfree stock_propagation_tu
          (1 >*> FreeTemps.delete (Some "__soon_to_be_end"%pstring) stock_lrat_pointer cursor)%free K))
    |-- wp_block stock_propagation_tu ρ (stock_lrat_cursor_decl :: ss) K.
  Proof.
    intros Hthis V finish. iIntros "([HV HE] & HK)".
    rewrite wp_block_unfold. unfold stock_lrat_cursor_decl. rewrite wp_decls_eq /=.
    iModIntro. iNext. iIntros (cursor).
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    iEval (unfold indexed_bufferR; rewrite _at_sep) in "HV". iDestruct "HV" as "[HO HB]".
    change (Ecast Cl2r stock_lrat_end_field) with
      (indexed_buffer_read_on false stock_lrat_vector_class Tlonglong "__end_").
    iApply (wp_stock_vector_endpoint_in stock_propagation_tu stock_lrat_vector_class Tlonglong
      _ vec finish qo qe false "__end_" with "[$HO $HE HB HK]"); [reflexivity|exact Hthis|].
    iIntros "HO HE Hcursor".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hcursor".
    iApply (ft_nop_id stock_propagation_tu). do 2 iModIntro. iNext. iModIntro.
    iApply ("HK" with "[HO HB HE] Hcursor").
    unfold V, stock_lrat_clear_extentR, stock_libcpp_vector_extentR, indexed_bufferR.
    rewrite _at_sep. iFrame.
  Qed.

  Local Lemma wp_stock_lrat_publish_end ρ (vec pnew buffer : ptr) qo qb qnew count ss K :
    _this ρ = vec -> _local ρ "__new_last" = pnew ->
    let V n := stock_lrat_clear_extentR vec buffer qo qb 1 n in
    let N := (pnew |-> primR stock_lrat_pointer qnew$m (Vptr (buffer .[ Tlonglong ! 0 ])))%I in
    V count ** N ** (V 0 -* N -* wp_block stock_propagation_tu ρ ss K)
    |-- wp_block stock_propagation_tu ρ (stock_lrat_publish_end :: ss) K.
  Proof.
    intros Hthis Hlocal V N. iIntros "([HV HE] & Hnew & HK)".
    rewrite (wp_block_unfold stock_propagation_tu ρ (stock_lrat_publish_end :: ss) K).
    iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard, stock_lrat_publish_end. cbn [valcat_of is_bf_glvalue].
    iApply wp_lval_assign.
    assert (Hver : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver /=. unfold WPE.Mseq.
    iApply (wp_stock_lrat_read_pointer with "[$Hnew HV HE HK]"); [exact Hlocal|].
    iIntros "Hnew". iEval (unfold indexed_bufferR; rewrite _at_sep) in "HV".
    iDestruct "HV" as "[HO HB]".
    unfold stock_lrat_end_field, stock_lrat_this. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_propagation_tu ρ stock_lrat_vector_class vec qo false
      with "[$HO HB HE Hnew HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to stock_lrat_pointer _) with "HE") as "#HRef".
    iSplitR; [iExact "HRef"|].
    iEval (rewrite primR_anyR) in "HE". iFrame "HE".
    iIntros "HE". iEval (rewrite tptsto_fuzzyR_intro tptsto_fuzzyR_Vxxx_primR //) in "HE".
    iApply (ft_nop_seq _ _ _ (ft_nop_id stock_propagation_tu) (ft_nop_id stock_propagation_tu)).
    iApply wp_block_fupd_mono. iApply ("HK" with "[HO HB HE] Hnew").
    unfold V, stock_lrat_clear_extentR, stock_libcpp_vector_extentR, indexed_bufferR.
    rewrite _at_sep. iFrame.
  Qed.

  Theorem wp_stock_lrat_base_destruct (vec buffer arg : ptr) qo qb qnew sz (n : nat)
      (P : nat -> mpred) (Q : ptr -> epred) :
    size_of σ Tlonglong = Some sz -> (0 < sz)%N ->
    let V k := stock_lrat_clear_extentR vec buffer qo qb 1 k in
    let N := (arg |-> primR stock_lrat_pointer qnew$m (Vptr (buffer .[ Tlonglong ! 0 ])))%I in
    let C cursor k := (cursor |-> primR stock_lrat_pointer 1$m (Vptr (buffer .[ Tlonglong ! Z.of_nat k ])))%I in
    (forall ρ cursor k Ke, _this ρ = vec -> _local ρ "__soon_to_be_end" = cursor ->
      C cursor (S k) ** P (S k) **
      (Forall ft, [| ft_nop stock_propagation_tu ft |] -* C cursor k -* P k -* Ke Vvoid ft)
      |-- wp_operand stock_propagation_tu ρ stock_lrat_destroy_expr Ke) ->
    V (Z.of_nat n) ** N ** P n **
    (Forall rp : ptr, V 0 -* N -* P 0%nat -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_propagation_tu stock_lrat_base_ast [vec; arg] Q.
  Proof.
    intros Hsize Hpositive V N C Hstep. iIntros "(HV & Hnew & HP & HQ)".
    iApply wp_method_intro. unfold stock_lrat_base_ast. cbn. iNext. iApply wp_seq.
    iApply (wp_stock_lrat_cursor_decl with "[$HV Hnew HP HQ]"); [reflexivity|].
    iIntros (cursor) "HV Hcursor".
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro.
    iApply (wp_stock_lrat_destroy_loop _ arg cursor buffer qnew sz n P
      with "[$Hnew $Hcursor $HP HV HQ]");
      [reflexivity|reflexivity|exact Hsize|exact Hpositive| |].
    { intros k Ke. apply Hstep; reflexivity. }
    iIntros "Hnew Hcursor HP". iApply wp_block_fupd_mono.
    iApply (wp_stock_lrat_publish_end with "[$HV $Hnew Hcursor HP HQ]");
      [reflexivity|reflexivity|].
    iIntros "HV Hnew". iApply wp_block_nil. rewrite /Kfree /Kfree_inner /=.
    rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Hcursor". iFrame "Hcursor".
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iIntros (rp) "Hret". iNext. iApply ("HQ" with "HV Hnew HP Hret").
  Qed.
End LratBaseDestruct.

Definition stock_lrat_chain_field :=
  Emember true (Ethis (Tptr (Tnamed stock_internal_class))) (field_name.Id "lrat_chain") false
    (Tnamed stock_lrat_vector_class).
Definition stock_assign_lrat_clear_call :=
  Emember_call false
    (inl (stock_lrat_clear_name, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [])))
    stock_lrat_chain_field [].

Lemma stock_assign_lrat_clear_in_tu :
  skipn 27 stock_assign_body = [Sexpr stock_assign_lrat_clear_call].
Proof. vm_compute. reflexivity. Qed.

Section AssignmentLratClear.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_lrat_chain_address (solver : ptr) :=
    solver ,, @o_field σ (Field stock_internal_class (field_name.Id "lrat_chain")).

  Theorem wp_stock_assign_lrat_clear ρ (solver buffer : ptr) qo qv qb qe count
      (Before After : mpred) (K : Kpred) :
    _this ρ = solver ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let vec := stock_lrat_chain_address solver in
    let V n := stock_lrat_clear_extentR vec buffer qv qb qe n in
    (forall Q : ptr -> epred, V count ** Before **
      (Forall rp : ptr, V 0 -* After -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
      |-- wp_method stock_propagation_tu stock_lrat_clear_ast [vec] Q) ->
    denoteModule stock_propagation_tu ** O ** V count ** Before ** (O -* V 0 -* After -* K Normal)
    |-- wp_block stock_propagation_tu ρ (skipn 27 stock_assign_body) K.
  Proof.
    intros Hthis O vec V Hclear. iIntros "(#HM & HO & HV & HBefore & HK)".
    iAssert (reference_to (Tnamed stock_lrat_vector_class) vec) with "[HV]" as "#Href".
    { unfold V, stock_lrat_clear_extentR, stock_libcpp_vector_extentR, indexed_bufferR.
      iEval (rewrite _at_sep) in "HV". iDestruct "HV" as "([Hvec _] & _)".
      iApply (structR_reference_to with "Hvec"). }
    rewrite stock_assign_lrat_clear_in_tu wp_block_unfold.
    iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard, stock_assign_lrat_clear_call. cbn [valcat_of is_value_type].
    iApply wp_operand_member_call; [reflexivity|]. unfold wp_mcall.
    assert (Hver : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    cbn [read_arrow]. iApply wp_glval_lval; [reflexivity|].
    unfold stock_lrat_chain_field. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_propagation_tu ρ stock_internal_class solver qo false
      with "[$HO HV HBefore HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers]. iSplitR; [iExact "Href"|].
    unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_propagation_tu stock_lrat_clear_name stock_lrat_clear_ast
      stock_lrat_vector_class Tvoid [] [vec] with "[$HM HO HV HBefore HK]");
      [exact stock_lrat_clear_in_tu|reflexivity|eexists; reflexivity|].
    iApply (Hclear with "[$HV $HBefore HO HK]").
    iIntros (rp) "HV HAfter Hret". iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists Vvoid. iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    iApply (ft_nop_seq _ _ _ (ft_nop_id stock_propagation_tu) (ft_nop_id stock_propagation_tu)).
    iApply wp_block_fupd_mono. iApply wp_block_nil.
    iApply ("HK" with "HO HV HAfter").
  Qed.
End AssignmentLratClear.

Section LratBeginDestroyCall.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_lrat_begin_destroy ρ (vec buffer : ptr) qo qb sz (n : nat)
      (P : nat -> mpred) K :
    _this ρ = vec -> size_of σ Tlonglong = Some sz -> (0 < sz)%N ->
    let V k := stock_lrat_clear_extentR vec buffer qo qb 1 k in
    let C cursor k := (cursor |-> primR stock_lrat_pointer 1$m (Vptr (buffer .[ Tlonglong ! Z.of_nat k ])))%I in
    (forall ρ' cursor k Ke, _this ρ' = vec -> _local ρ' "__soon_to_be_end" = cursor ->
      C cursor (S k) ** P (S k) **
      (Forall ft, [| ft_nop stock_propagation_tu ft |] -* C cursor k -* P k -* Ke Vvoid ft)
      |-- wp_operand stock_propagation_tu ρ' stock_lrat_destroy_expr Ke) ->
    denoteModule stock_propagation_tu ** V (Z.of_nat n) ** P n **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* V 0 -* P 0%nat -* K Vvoid ft)
    |-- wp_operand stock_propagation_tu ρ stock_lrat_begin_destroy_call K.
  Proof.
    intros Hthis Hsize Hpositive V C Hstep. iIntros "(#HM & [HV HE] & HP & HK)".
    iEval (unfold indexed_bufferR; rewrite _at_sep) in "HV". iDestruct "HV" as "[HO HB]".
    unfold stock_lrat_begin_destroy_call, stock_vector_member_call.
    iApply wp_operand_member_call; [reflexivity|]. unfold wp_mcall.
    assert (Hver : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    unfold stock_lrat_this.
    iApply (wp_this_read_arrow stock_propagation_tu ρ stock_lrat_vector_class vec qo false
      with "[$HO HB HE HP HK]"); [exact Hthis|].
    iIntros "HO" (pre post e Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post e; simpl.
    iIntros (pa). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_vector_endpoint_in stock_propagation_tu stock_lrat_vector_class Tlonglong
      ρ vec buffer qo qb false "__begin_" with "[$HO $HB HE HP HK]");
      [reflexivity|exact Hthis|].
    iIntros "HO HB Harg".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
    assert (Hbuffer : buffer .[ Tlonglong ! 0 ] = buffer).
    { apply offset_ptr_sub_0. now eexists. }
    iAssert (pa |-> primR stock_lrat_pointer 1$m (Vptr (buffer .[ Tlonglong ! 0 ])))
      with "[Harg]" as "Harg".
    { rewrite Hbuffer. iExact "Harg". }
    iAssert (V (Z.of_nat n)) with "[HO HB HE]" as "HV".
    { unfold V, stock_lrat_clear_extentR, stock_libcpp_vector_extentR, indexed_bufferR.
      rewrite _at_sep _at_offsetR. iFrame. }
    unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_propagation_tu stock_lrat_base_name stock_lrat_base_ast
      stock_lrat_vector_class Tvoid [stock_lrat_pointer] [vec; pa]
      with "[$HM HV Harg HP HK]"); [exact stock_lrat_base_in_tu|reflexivity|eexists; reflexivity|].
    iApply (wp_stock_lrat_base_destruct vec buffer pa qo qb 1 sz n P
      with "[$HV $Harg $HP HK]"); [exact Hsize|exact Hpositive|exact Hstep|].
    iIntros (rp) "HV Harg HP Hret".
    assert (Hdestroy : FreeTemps.seqs_rev (early_destroy stock_propagation_tu
      (zip_with (fun '(ty, _) p => (ty, p)) [(stock_lrat_pointer, stock_lrat_begin_read)] [pa])) =
      (FreeTemps.delete None stock_lrat_pointer pa >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Harg". iFrame "Harg".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists Vvoid. iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    iApply ("HK" with "[] HV HP"). iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Theorem wp_stock_lrat_clear_using_loop (vec buffer : ptr) qo qb sz (n : nat)
      (P : nat -> mpred) (After : mpred) (Q : ptr -> epred) :
    size_of σ Tlonglong = Some sz -> (0 < sz)%N -> Z.of_nat n <= 9223372036854775807 ->
    let V k := stock_lrat_clear_extentR vec buffer qo qb 1 k in
    let C cursor k := (cursor |-> primR stock_lrat_pointer 1$m (Vptr (buffer .[ Tlonglong ! Z.of_nat k ])))%I in
    let Old ps := (ps |-> primR Tulong 1$m (Vint (Z.of_nat n)))%I in
    (forall ρ cursor k Ke, _this ρ = vec -> _local ρ "__soon_to_be_end" = cursor ->
      C cursor (S k) ** P (S k) **
      (Forall ft, [| ft_nop stock_propagation_tu ft |] -* C cursor k -* P k -* Ke Vvoid ft)
      |-- wp_operand stock_propagation_tu ρ stock_lrat_destroy_expr Ke) ->
    (forall ρ ps K, _this ρ = vec -> _local ρ "__old_size" = ps ->
      V 0 ** P 0%nat ** Old ps **
      (Forall ft, [| ft_nop stock_propagation_tu ft |] -* V 0 -* After -* Old ps -* K Vvoid ft)
      |-- wp_operand stock_propagation_tu ρ stock_lrat_clear_annotate_call K) ->
    denoteModule stock_propagation_tu ** V (Z.of_nat n) ** P n **
    (Forall rp : ptr, V 0 -* After -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_propagation_tu stock_lrat_clear_ast [vec] Q.
  Proof.
    intros Hsize Hpositive Hcount V C Old Hstep Hann. iIntros "(#HM & HV & HP & HQ)".
    iApply (wp_stock_lrat_clear vec buffer qo qb 1 (Z.of_nat n)
      (denoteModule stock_propagation_tu ** P n)%I (P 0%nat) After Q
      with "[$HM $HV $HP $HQ]"); [now eexists|lia| |exact Hann].
    intros ρ K Hthis. iIntros "(HV & (#HM & HP) & HK)".
    iApply (wp_stock_lrat_begin_destroy ρ vec buffer qo qb sz n P with "[$HM $HV $HP $HK]");
      [exact Hthis|exact Hsize|exact Hpositive|exact Hstep].
  Qed.
End LratBeginDestroyCall.

Section AssignmentLratLoop.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_assign_lrat_clear_using_loop ρ (solver buffer : ptr) qo qv qb sz (n : nat)
      (P : nat -> mpred) (After : mpred) (K : Kpred) :
    _this ρ = solver -> size_of σ Tlonglong = Some sz -> (0 < sz)%N ->
    Z.of_nat n <= 9223372036854775807 ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let vec := stock_lrat_chain_address solver in
    let V k := stock_lrat_clear_extentR vec buffer qv qb 1 k in
    let C cursor k := (cursor |-> primR stock_lrat_pointer 1$m (Vptr (buffer .[ Tlonglong ! Z.of_nat k ])))%I in
    let Old ps := (ps |-> primR Tulong 1$m (Vint (Z.of_nat n)))%I in
    (forall ρ' cursor k Ke, _this ρ' = vec -> _local ρ' "__soon_to_be_end" = cursor ->
      C cursor (S k) ** P (S k) **
      (Forall ft, [| ft_nop stock_propagation_tu ft |] -* C cursor k -* P k -* Ke Vvoid ft)
      |-- wp_operand stock_propagation_tu ρ' stock_lrat_destroy_expr Ke) ->
    (forall ρ' ps K', _this ρ' = vec -> _local ρ' "__old_size" = ps ->
      V 0 ** P 0%nat ** Old ps **
      (Forall ft, [| ft_nop stock_propagation_tu ft |] -* V 0 -* After -* Old ps -* K' Vvoid ft)
      |-- wp_operand stock_propagation_tu ρ' stock_lrat_clear_annotate_call K') ->
    denoteModule stock_propagation_tu ** O ** V (Z.of_nat n) ** P n **
    (O -* V 0 -* After -* K Normal)
    |-- wp_block stock_propagation_tu ρ (skipn 27 stock_assign_body) K.
  Proof.
    intros Hthis Hsize Hpositive Hcount O vec V C Old Hstep Hann.
    iIntros "(#HM & HO & HV & HP & HK)".
    iApply (wp_stock_assign_lrat_clear ρ solver buffer qo qv qb 1 (Z.of_nat n)
      (denoteModule stock_propagation_tu ** P n)%I After K
      with "[$HM $HO $HV $HP $HK]"); [exact Hthis|].
    intros Q. iIntros "(HV & (#HM & HP) & HQ)".
    iApply (wp_stock_lrat_clear_using_loop vec buffer qv qb sz n P After Q with "[$HM $HV $HP $HQ]");
      [exact Hsize|exact Hpositive|exact Hcount|exact Hstep|exact Hann].
  Qed.
End AssignmentLratLoop.

Definition stock_lrat_element_destroy_name :=
  Nscoped stock_lrat_allocator_class (Nfunction function_qualifiers.N "destroy" [stock_lrat_pointer]).
Definition stock_lrat_element_destroy :=
  Epseudo_destructor true Tlonglong (stock_lrat_read_pointer "__p").
Definition stock_lrat_element_destroy_ast :=
  Build_Method Tvoid stock_lrat_allocator_class QM [("__p", stock_lrat_pointer)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow (Some (UserDefined (Sseq [Sexpr stock_lrat_element_destroy]))).
Definition stock_lrat_to_address_ast :=
  Build_Func stock_lrat_pointer [("__p", stock_lrat_pointer)]%pstring
    CC_C Ar_Definite exception_spec.NoThrow (Some (Impl (Sseq
      [Sdecl []; Sreturn (Some (stock_lrat_read_pointer "__p"))]))).

Lemma stock_lrat_element_destroy_in_tu :
  stock_propagation_tu.(symbols) !! stock_lrat_element_destroy_name = Some (Omethod stock_lrat_element_destroy_ast).
Proof. vm_compute. reflexivity. Qed.

Lemma stock_lrat_to_address_in_tu :
  stock_propagation_tu.(symbols) !! stock_lrat_to_address_name = Some (Ofunction stock_lrat_to_address_ast).
Proof. vm_compute. reflexivity. Qed.

Section LratElement.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_lrat_element_destroy (alloc pa target : ptr) q value (Q : ptr -> epred) :
    let A := (pa |-> primR stock_lrat_pointer q$m (Vptr target))%I in
    A ** target |-> primR Tlonglong 1$m (Vint value) **
    (Forall rp : ptr, A -* target |-> tblockR Tlonglong 1$m -*
      rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_propagation_tu stock_lrat_element_destroy_ast [alloc; pa] Q.
  Proof.
    intros A. iIntros "(HA & Hcell & HQ)".
    iApply wp_method_intro. unfold stock_lrat_element_destroy_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro.
    iApply wp_expr. iNext.
    unfold wp_discard, stock_lrat_element_destroy. cbn [valcat_of type_of is_value_type].
    iApply wp_operand_pseudo_destructor_arrow; [reflexivity|].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_deref.
    iApply (wp_stock_lrat_read_pointer with "[$HA Hcell HQ]"); [reflexivity|].
    iIntros "HA".
    iDestruct (observe (reference_to Tlonglong target) with "Hcell") as "#Href".
    iSplitR; [iExact "Href"|].
    iEval (rewrite primR_anyR) in "Hcell". iFrame "Hcell".
    iIntros "Hblock". iApply (ft_nop_id stock_propagation_tu).
    iApply wp_block_fupd_mono. iApply wp_block_nil.
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iIntros (rp) "Hret". iModIntro. iApply ("HQ" with "HA Hblock Hret").
  Qed.

  Local Lemma wp_stock_lrat_empty_decl ρ ss K :
    wp_block stock_propagation_tu ρ ss K |-- wp_block stock_propagation_tu ρ (Sdecl [] :: ss) K.
  Proof.
    iIntros "HK". rewrite (wp_block_unfold stock_propagation_tu ρ (Sdecl [] :: ss) K) wp_decls_eq /=.
    iModIntro. iIntros "!>". iNext. iModIntro. iApply (wp_block_frame with "[] HK").
    iIntros (rt) "HK". destruct rt; rewrite /Kfree /Kfree_inner /=;
      iApply (ft_nop_id stock_propagation_tu); iExact "HK".
  Qed.

  Theorem wp_stock_lrat_to_address (pa target : ptr) q (Q : ptr -> epred) :
    let A := (pa |-> primR stock_lrat_pointer q$m (Vptr target))%I in
    A ** (Forall rp : ptr, A -* rp |-> primR stock_lrat_pointer 1$m (Vptr target) -* Q rp)
    |-- wp_func stock_propagation_tu stock_lrat_to_address_ast [pa] Q.
  Proof.
    intros A. iIntros "[HA HQ]".
    iApply wp_func_intro. unfold stock_lrat_to_address_ast. cbn. iNext. iApply wp_seq.
    iApply wp_stock_lrat_empty_decl.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_lrat_read_pointer with "[$HA HQ]"); [reflexivity|].
    iIntros "HA Hret". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hret".
    iApply (ft_nop_id stock_propagation_tu). iNext.
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. cbn. iNext. iApply ("HQ" with "HA Hret").
  Qed.
End LratElement.

Definition stock_lrat_element_destroy_call :=
  Emember_call false
    (inl (stock_lrat_element_destroy_name, Direct,
      Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [stock_lrat_pointer])))
    (Evar "__a" stock_lrat_allocator_ref) [stock_lrat_read_pointer "__p"].
Definition stock_lrat_traits_destroy_ast :=
  Build_Func Tvoid [("__a", stock_lrat_allocator_ref); ("__p", stock_lrat_pointer)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow (Some (Impl (Sseq [Sexpr stock_lrat_element_destroy_call]))).

Lemma stock_lrat_traits_destroy_in_tu :
  stock_propagation_tu.(symbols) !! stock_lrat_traits_destroy_name = Some (Ofunction stock_lrat_traits_destroy_ast).
Proof. vm_compute. reflexivity. Qed.

Section LratAllocatorTraits.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_lrat_traits_destroy (pref pa alloc target : ptr) qr q value (Q : ptr -> epred) :
    let R := (pref |-> primR stock_lrat_allocator_ref qr$m (Vref alloc))%I in
    let A := (pa |-> primR stock_lrat_pointer q$m (Vptr target))%I in
    denoteModule stock_propagation_tu ** R ** A ** target |-> primR Tlonglong 1$m (Vint value) **
    (Forall rp : ptr, R -* A -* target |-> tblockR Tlonglong 1$m -*
      rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_func stock_propagation_tu stock_lrat_traits_destroy_ast [pref; pa] Q.
  Proof.
    cbn zeta. iIntros "(#Hmod & Href & Harg & Hcell & HQ)".
    iApply wp_func_intro. unfold stock_lrat_traits_destroy_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard, stock_lrat_element_destroy_call. cbn [valcat_of type_of is_value_type].
    iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hver : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn.
    unfold WPE.Mseq. cbn [read_arrow]. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_var. cbn [_local read_decl]. iExists alloc. iSplit.
    - iExists (cQp.mk false qr). iFrame "Href".
    - iIntros (pre post argument Hargs).
      destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post argument; simpl.
      iIntros (px). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
      iApply (wp_stock_lrat_read_pointer with "[$Harg Href Hcell HQ]"); [reflexivity|].
      iIntros "Harg Hpx". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hpx".
      unfold dispatch. iNext.
      iApply (denoteModule_wp_mfptr stock_propagation_tu stock_lrat_element_destroy_name stock_lrat_element_destroy_ast
        stock_lrat_allocator_class Tvoid [stock_lrat_pointer] [alloc; px]
        with "[$Hmod Href Harg Hpx Hcell HQ]");
        [exact stock_lrat_element_destroy_in_tu|reflexivity|eexists; reflexivity|].
      iApply (wp_stock_lrat_element_destroy with "[$Hpx $Hcell Href Harg HQ]").
      iIntros (rp) "Hpx Hblock Hret".
      assert (Hdestroy :
        FreeTemps.seqs_rev (early_destroy stock_propagation_tu
          (zip_with (fun '(ty, _) p => (ty, p)) [(stock_lrat_pointer, stock_lrat_read_pointer "__p")] [px])) =
        (FreeTemps.delete None stock_lrat_pointer px >*> FreeTemps.id)%free) by reflexivity.
      rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
      rewrite destroy_val_unfold /=. iApply anyR_wp_destroy_prim_val; [done|].
      iEval (rewrite primR_anyR) in "Hpx". iSplitL "Hpx"; [iExact "Hpx"|].
      iApply interp_intro_id. rewrite operand_receive.unlock.
      iExists Vvoid. iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
      iApply (ft_nop_seq stock_propagation_tu _ _
        (ft_nop_seq stock_propagation_tu _ _ (ft_nop_id stock_propagation_tu) (ft_nop_id stock_propagation_tu))
        (ft_nop_id stock_propagation_tu)).
      iApply wp_block_fupd_mono. iApply wp_block_nil.
      rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
      iIntros (rv) "Hret". iNext. iApply ("HQ" with "Href Harg Hblock Hret").
  Qed.

End LratAllocatorTraits.

Local Definition stock_lrat_address_call e :=
  Ecall (Ecast Cfun2ptr (Eglobal stock_lrat_to_address_name stock_lrat_to_address_type)) [e].

Section LratDestructionStep.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_lrat_capacity_address (vec : ptr) :=
    vec ,, @o_field σ (Field stock_lrat_vector_class (Nfirst_child "__cap_")).
  Definition stock_lrat_allocator_address (vec : ptr) :=
    stock_lrat_capacity_address vec ,, @o_field σ (Field stock_lrat_capacity_class (field_name.Id "__alloc_")).

  Theorem wp_stock_lrat_allocator ρ (vec : ptr) qs qc K :
    _this ρ = vec ->
    let V := (vec |-> structR stock_lrat_vector_class qs$m)%I in
    V ** stock_lrat_capacity_address vec |-> structR stock_lrat_capacity_class qc$m **
    reference_to (Tnamed stock_lrat_allocator_class) (stock_lrat_allocator_address vec) **
    (V -* stock_lrat_capacity_address vec |-> structR stock_lrat_capacity_class qc$m -*
      K (stock_lrat_allocator_address vec) FreeTemps.id)
    |-- wp_lval stock_propagation_tu ρ stock_lrat_allocator_expr K.
  Proof.
    intros Hthis. cbn zeta. iIntros "(Hvec & Hcap & #Halloc & HK)".
    unfold stock_lrat_allocator_expr, stock_lrat_this.
    iApply wp_lval_member; [reflexivity|].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_propagation_tu ρ stock_lrat_vector_class vec qs false
      with "[$Hvec Hcap HK]"); [exact Hthis|].
    iIntros "Hvec". cbn [read_decl erase_qualifiers].
    iDestruct (structR_reference_to with "Hcap") as "#Hcap_ref".
    iSplitR; [iExact "Hcap_ref"|].
    iSplitR; [iExact "Halloc"|].
    iApply ("HK" with "Hvec Hcap").
  Qed.

  Lemma stock_lrat_cursor_prev_eval (buffer : ptr) index :
    is_Some (size_of σ Tlonglong) ->
    has_type (Vptr (buffer .[ Tlonglong ! (index + 1) ])) (Tptr Tlonglong) **
    reference_to Tlonglong (buffer .[ Tlonglong ! index ])
    |-- eval_binop stock_propagation_tu Bsub (Tptr Tlonglong) Tint (Tptr Tlonglong)
      (Vptr (buffer .[ Tlonglong ! (index + 1) ])) (Vint 1) (Vptr (buffer .[ Tlonglong ! index ])).
  Proof.
    intros Hsize. iIntros "[#Hend #Hlast]". iRight.
    iApply (eval_ptr_int_sub stock_propagation_tu int_rank.Iint Signed
      (buffer .[ Tlonglong ! (index + 1) ]) (buffer .[ Tlonglong ! index ]) 1 Tlonglong);
      [exact Hsize| |].
    { change (buffer .[ Tlonglong ! index ] =
        (buffer .[ Tlonglong ! (index + 1) ]) .[ Tlonglong ! (-1) ]).
      assert (Hoffset : index + 1 + (-1) = index) by lia.
      rewrite o_sub_sub Hoffset. reflexivity. }
    iDestruct (observe (valid_ptr (buffer .[ Tlonglong ! index ])) with "Hlast") as "#Hvalid".
    iFrame "Hend Hvalid".
    rewrite (has_type_nonptr (Vint 1) Tint) //. iPureIntro. apply int_bound_has_type, int_bound_1.
  Qed.

  Theorem wp_stock_lrat_prev ρ (cursor buffer : ptr) index K :
    _local ρ "__soon_to_be_end" = cursor ->
    is_Some (size_of σ Tlonglong) ->
    let Prev := buffer .[ Tlonglong ! index ] in
    let C p := (cursor |-> primR stock_lrat_pointer 1$m (Vptr p))%I in
    C (buffer .[ Tlonglong ! (index + 1) ]) ** reference_to Tlonglong Prev **
    (C Prev -* K (Vptr Prev) FreeTemps.id)
    |-- wp_operand stock_propagation_tu ρ stock_lrat_prev K.
  Proof.
    intros Hlocal Hsize. cbn zeta. iIntros "(Hcursor & #Hprev & HK)".
    iDestruct (observe (has_type (Vptr (buffer .[ Tlonglong ! (index + 1) ])) stock_lrat_pointer)
      with "Hcursor") as "#Hend".
    unfold stock_lrat_prev. iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_predec.
    unfold pre_op. iApply wp_lval_var. rewrite Hlocal.
    cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to stock_lrat_pointer cursor) with "Hcursor") as "#Hcursor_ref".
    iSplitR; [iExact "Hcursor_ref"|].
    iExists (Vptr (buffer .[ Tlonglong ! (index + 1) ])), (Vptr (buffer .[ Tlonglong ! index ])).
    iSplit.
    - unfold inc_dec_op. cbn [stock_lrat_pointer is_arithmetic is_pointer].
      iSplitL; [iApply (stock_lrat_cursor_prev_eval with "[$Hend $Hprev]"); exact Hsize|done].
    - iFrame "Hcursor". iIntros "Hcursor".
      iExists (Vptr (buffer .[ Tlonglong ! index ])). iSplit.
      + iExists (cQp.mk false 1). iFrame.
      + iApply ("HK" with "Hcursor").
  Qed.

  Local Lemma wp_stock_lrat_address_call ρ e (result : ptr) (Before After : mpred) K :
    (forall K_e, Before ** (After -* K_e (Vptr result) FreeTemps.id)
      |-- wp_operand stock_propagation_tu ρ e K_e) ->
    denoteModule stock_propagation_tu **
    reference_to stock_lrat_to_address_type (_global stock_lrat_to_address_name) **
    Before **
    (Forall ft : FreeTemps.t, [| ft_nop stock_propagation_tu ft |] -* After -* K (Vptr result) ft)
    |-- wp_operand stock_propagation_tu ρ (stock_lrat_address_call e) K.
  Proof.
    intros Hexpr. iIntros "(#Hmod & #Hfn & Hbefore & HK)".
    unfold stock_lrat_address_call. iApply wp_operand_call.
    unfold wp_call. iIntros "%Hmodel".
    cbn [stock_lrat_to_address_type]. unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_fun2ptr_cpp. iApply wp_lval_global.
    cbn [read_decl erase_qualifiers]. iSplitR; [iExact "Hfn"|].
    iExists (_global stock_lrat_to_address_name). iSplitR; [done|].
    iIntros (pre post argument Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post argument; simpl.
    iIntros (pa). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (Hexpr with "[$Hbefore HK]").
    iIntros "Hafter Hpa". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hpa".
    iNext.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_lrat_to_address_in_tu with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok stock_propagation_tu Hmodel stock_lrat_to_address_ast
      (_global stock_lrat_to_address_name) with "Hcode") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_lrat_to_address with "[$Hpa Hafter HK]").
    iIntros (rp) "Hpa Hret".
    rewrite -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Hpa". iFrame "Hpa".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists (Vptr result).
    iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hret". iFrame "Hret".
    iApply ("HK" with "[] Hafter").
    iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  (** The cursor update and pointer conversion form a single source
      expression in the destruction loop. *)
  Theorem wp_stock_lrat_prev_address ρ (cursor buffer : ptr) index K :
    _local ρ "__soon_to_be_end" = cursor ->
    is_Some (size_of σ Tlonglong) ->
    let Prev := buffer .[ Tlonglong ! index ] in
    let C p := (cursor |-> primR stock_lrat_pointer 1$m (Vptr p))%I in
    denoteModule stock_propagation_tu **
    reference_to stock_lrat_to_address_type (_global stock_lrat_to_address_name) **
    C (buffer .[ Tlonglong ! (index + 1) ]) ** reference_to Tlonglong Prev **
    (Forall ft : FreeTemps.t, [| ft_nop stock_propagation_tu ft |] -* C Prev -* K (Vptr Prev) ft)
    |-- wp_operand stock_propagation_tu ρ stock_lrat_prev_address K.
  Proof.
    intros Hlocal Hsize. cbn zeta.
    iIntros "(#Hmod & #Hfn & Hcursor & #Hprev & HK)".
    unfold stock_lrat_prev_address.
    set (Before := (cursor |-> primR stock_lrat_pointer 1$m (Vptr (buffer .[ Tlonglong ! (index + 1) ])) **
      reference_to Tlonglong (buffer .[ Tlonglong ! index ]))%I).
    iApply (wp_stock_lrat_address_call _ _ _ Before with "[$Hmod $Hfn Hcursor Hprev $HK]").
    - intros K_e. iIntros "([Hcursor #Hprev] & HK)".
      iApply (wp_stock_lrat_prev with "[$Hcursor $Hprev $HK]"); assumption.
    - iFrame "Hcursor Hprev".
  Qed.

  Definition stock_lrat_allocatorR (vec : ptr) qs qc : mpred :=
    (vec |-> structR stock_lrat_vector_class qs$m **
     stock_lrat_capacity_address vec |-> structR stock_lrat_capacity_class qc$m **
     reference_to (Tnamed stock_lrat_allocator_class) (stock_lrat_allocator_address vec))%I.

  Local Lemma wp_stock_lrat_destroy_allocator_arg ρ (vec : ptr) qs qc K :
    _this ρ = vec ->
    let A := stock_lrat_allocatorR vec qs qc in
    let Ref pa := (pa |-> primR stock_lrat_allocator_ref 1$m
      (Vref (stock_lrat_allocator_address vec)))%I in
    A ** (Forall pa : ptr, A -* Ref pa -* K pa FreeTemps.id)
    |-- call.wp_arg stock_propagation_tu ρ stock_lrat_allocator_ref stock_lrat_allocator_expr K.
  Proof.
    intros Hthis. cbn zeta. iIntros "((Hvec & Hcap & #Halloc) & HK)".
    iIntros (pa). iApply wp_initialize_intro. cbn [qual_norm].
    iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_lrat_allocator with "[$Hvec $Hcap $Halloc HK]"); [exact Hthis|].
    iIntros "Hvec Hcap Hpa". iApply ("HK" with "[Hvec Hcap] Hpa").
    unfold stock_lrat_allocatorR. iFrame "#∗".
  Qed.

  Local Lemma wp_stock_lrat_destroy_pointer_arg ρ (cursor buffer : ptr) index K :
    _local ρ "__soon_to_be_end" = cursor ->
    is_Some (size_of σ Tlonglong) ->
    let Prev := buffer .[ Tlonglong ! index ] in
    let C p := (cursor |-> primR stock_lrat_pointer 1$m (Vptr p))%I in
    let Arg pa := (pa |-> primR stock_lrat_pointer 1$m (Vptr Prev))%I in
    denoteModule stock_propagation_tu **
    reference_to stock_lrat_to_address_type (_global stock_lrat_to_address_name) **
    C (buffer .[ Tlonglong ! (index + 1) ]) ** reference_to Tlonglong Prev **
    (Forall (pa : ptr) (ft : FreeTemps.t), [| ft_nop stock_propagation_tu ft |] -*
      C Prev -* Arg pa -* K pa ft)
    |-- call.wp_arg stock_propagation_tu ρ stock_lrat_pointer stock_lrat_prev_address K.
  Proof.
    intros Hlocal Hsize. cbn zeta. iIntros "(#Hmod & #Hfn & Hcursor & #Hprev & HK)".
    iIntros (pa). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_lrat_prev_address with "[$Hmod $Hfn $Hcursor $Hprev HK]");
      [exact Hlocal|exact Hsize|].
    iIntros (ft Hft) "Hcursor Hpa". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hpa".
    iApply ("HK" with "[%] Hcursor Hpa"). exact Hft.
  Qed.

  (** One complete loop-body execution uses the allocator embedded in
      the vector and turns the last element into uninitialized storage. *)
  Theorem wp_stock_lrat_destroy_one ρ (vec cursor buffer : ptr) qs qc index value K :
    _this ρ = vec -> _local ρ "__soon_to_be_end" = cursor ->
    is_Some (size_of σ Tlonglong) ->
    let A := stock_lrat_allocatorR vec qs qc in
    let Prev := buffer .[ Tlonglong ! index ] in
    let C p := (cursor |-> primR stock_lrat_pointer 1$m (Vptr p))%I in
    denoteModule stock_propagation_tu **
    reference_to stock_lrat_to_address_type (_global stock_lrat_to_address_name) **
    reference_to stock_lrat_traits_destroy_type (_global stock_lrat_traits_destroy_name) **
    A ** C (buffer .[ Tlonglong ! (index + 1) ]) ** Prev |-> primR Tlonglong 1$m (Vint value) **
    (Forall ft : FreeTemps.t, [| ft_nop stock_propagation_tu ft |] -*
      A -* C Prev -* Prev |-> tblockR Tlonglong 1$m -* K Vvoid ft)
    |-- wp_operand stock_propagation_tu ρ stock_lrat_destroy_expr K.
  Proof.
    intros Hthis Hlocal Hsize. cbn zeta.
    iIntros "(#Hmod & #Haddr & #Hfn & Halloc & Hcursor & Hcell & HK)".
    iDestruct (observe (reference_to Tlonglong _) with "Hcell") as "#Hprev".
    unfold stock_lrat_destroy_expr. iApply wp_operand_call.
    unfold wp_call. iIntros "%Hmodel". cbn [stock_lrat_traits_destroy_type].
    unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_fun2ptr_cpp. iApply wp_lval_global.
    cbn [read_decl erase_qualifiers]. iSplitR; [iExact "Hfn"|].
    iExists (_global stock_lrat_traits_destroy_name). iSplitR; [done|].
    set (Addr := (buffer .[ Tlonglong ! index ])).
    set (Alloc := stock_lrat_allocator_address vec).
    set (A := stock_lrat_allocatorR vec qs qc).
    set (Ref := fun p : ptr => (p |-> primR stock_lrat_allocator_ref 1$m (Vref Alloc))%I).
    set (Arg := fun p : ptr => (p |-> primR stock_lrat_pointer 1$m (Vptr Addr))%I).
    set (C := (cursor |-> primR stock_lrat_pointer 1$m (Vptr Addr))%I).
    iAssert (Forall (pr pa : ptr) (ft : FreeTemps.t),
      [| ft_nop stock_propagation_tu ft |] -* Ref pr -* Arg pa -* A -* C -*
      Addr |-> primR Tlonglong 1$m (Vint value) -*
      wp_fptr stock_lrat_traits_destroy_type (_global stock_lrat_traits_destroy_name)
        [pr; pa] (fun rp =>
          interp stock_propagation_tu
            (FreeTemps.delete None stock_lrat_pointer pa >*>
             (FreeTemps.delete None stock_lrat_allocator_ref pr >*> 1))%free
            (operand_receive Tvoid rp (fun v => K v (ft >*> 1)%free))))%I
      with "[HK]" as "Hcall".
    { iIntros (pr pa ft Hft) "Href Harg Halloc Hcursor Hcell".
      iDestruct (denoteModule_denoteSymbol _ _ _ stock_lrat_traits_destroy_in_tu with "Hmod") as "#Hcode".
      iEval (unfold denoteSymbol; cbn; rewrite _at_as_Rep) in "Hcode".
      iDestruct (code_at_ok stock_propagation_tu Hmodel stock_lrat_traits_destroy_ast
        (_global stock_lrat_traits_destroy_name) with "Hcode") as "Hcall".
      iApply "Hcall".
      iApply (wp_stock_lrat_traits_destroy with "[$Hmod $Href $Harg $Hcell Halloc Hcursor HK]").
      iIntros (rp) "Href Harg Hblock Hret".
      rewrite -interp_intro_seq -interp_intro_delete.
      iApply anyR_destroy_val_val; [reflexivity|].
      iEval (rewrite primR_anyR) in "Harg". iFrame "Harg".
      rewrite -interp_intro_seq -interp_intro_delete.
      iApply anyR_destroy_val_ref; [reflexivity|].
      iEval (rewrite primR_anyR) in "Href". iFrame "Href".
      iApply interp_intro_id. rewrite operand_receive.unlock.
      iExists Vvoid. iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
      iApply ("HK" with "[] Halloc Hcursor Hblock").
      iPureIntro. apply ft_nop_seq; [exact Hft|apply ft_nop_id]. }
    iIntros (pre post argument Hargs).
    destruct pre as [|unused [|extra [|more ?]]]; inversion Hargs; subst; simpl.
    - iApply (wp_stock_lrat_destroy_allocator_arg with "[$Halloc Hcursor Hcell Hcall]"); [first [exact Hthis | reflexivity]|].
      iIntros (pr) "Halloc Href". iIntros (pre post argument Hargs2).
      destruct pre as [|unused [|extra ?]]; inversion Hargs2; subst; simpl.
      iApply (wp_stock_lrat_destroy_pointer_arg with "[$Hmod $Haddr $Hcursor $Hprev Halloc Href Hcell Hcall]");
        [first [exact Hlocal | reflexivity]|exact Hsize|].
      iIntros (pa ft Hft) "Hcursor Harg". iNext.
      iApply ("Hcall" with "[] Href Harg Halloc Hcursor Hcell").
      iPureIntro. repeat apply ft_nop_seq; first [exact Hft|apply ft_nop_id].
    - iApply (wp_stock_lrat_destroy_pointer_arg with "[$Hmod $Haddr $Hcursor $Hprev Halloc Hcell Hcall]");
        [first [exact Hlocal | reflexivity]|exact Hsize|].
      iIntros (pa ft Hft) "Hcursor Harg". iIntros (pre post argument Hargs2).
      destruct pre as [|unused [|extra ?]]; inversion Hargs2; subst; simpl.
      iApply (wp_stock_lrat_destroy_allocator_arg with "[$Halloc Hcursor Harg Hcell Hcall]"); [first [exact Hthis | reflexivity]|].
      iIntros (pr) "Halloc Href". iNext.
      iApply ("Hcall" with "[] Href Harg Halloc Hcursor Hcell").
      iPureIntro. repeat apply ft_nop_seq; first [exact Hft|apply ft_nop_id].
  Qed.

End LratDestructionStep.

Section LratStorageTransition.
  Context `{Σ : cpp_logic} {σ : genv}.

  Fixpoint stock_lrat_liveR (buffer : ptr) (value : nat -> Z) (live : nat) : mpred :=
    match live with
    | O => emp%I
    | S k => (stock_lrat_liveR buffer value k **
        buffer .[ Tlonglong ! Z.of_nat k ] |-> primR Tlonglong 1$m (Vint (value k)))%I
    end.

  Fixpoint stock_lrat_rawR (buffer : ptr) (first count : nat) {struct count} : mpred :=
    match count with
    | O => emp%I
    | S n => (buffer .[ Tlonglong ! Z.of_nat first ] |-> tblockR Tlonglong 1$m **
        stock_lrat_rawR buffer (S first) n)%I
    end.

  (* The allocator borrows its own share of the vector header during the loop. *)
  Definition stock_lrat_clear_stateR (vec buffer : ptr) qa qc (value : nat -> Z) (start live : nat) :=
    ([| (live <= start)%nat |] **
     denoteModule stock_propagation_tu **
     reference_to stock_lrat_to_address_type (_global stock_lrat_to_address_name) **
     reference_to stock_lrat_traits_destroy_type (_global stock_lrat_traits_destroy_name) **
     stock_lrat_allocatorR vec qa qc **
     stock_lrat_liveR buffer value live ** stock_lrat_rawR buffer live (start - live))%I.

  Local Lemma wp_stock_lrat_destroy_concrete_step ρ (vec cursor buffer : ptr) qa qc
      (value : nat -> Z) (start k : nat) (K : val -> FreeTemps -> epred) :
    _this ρ = vec -> _local ρ "__soon_to_be_end" = cursor ->
    is_Some (size_of σ Tlonglong) ->
    let C live := (cursor |-> primR stock_lrat_pointer 1$m
      (Vptr (buffer .[ Tlonglong ! Z.of_nat live ])))%I in
    let P live := stock_lrat_clear_stateR vec buffer qa qc value start live in
    C (S k) ** P (S k) **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* C k -* P k -* K Vvoid ft)
    |-- wp_operand stock_propagation_tu ρ stock_lrat_destroy_expr K.
  Proof.
    intros Hthis Hcursor Hsize C P.
    iIntros "(HC & (%Hbound & #HM & #Htoaddr & #Hdestroy & HA & Hlive & Hraw) & HK)".
    iEval (cbn [stock_lrat_liveR]) in "Hlive". iDestruct "Hlive" as "[Hlive Hcell]".
    iEval (unfold C; replace (Z.of_nat (S k)) with (Z.of_nat k + 1) by lia) in "HC".
    iApply (wp_stock_lrat_destroy_one ρ vec cursor buffer qa qc (Z.of_nat k) (value k)
      with "[$HM $Htoaddr $Hdestroy $HA $HC $Hcell Hlive Hraw HK]");
      [exact Hthis|exact Hcursor|exact Hsize|].
    iIntros (ft Hft) "HA HC Hcell".
    iApply ("HK" with "[%] HC [HA Hlive Hcell Hraw]"); [exact Hft|].
    unfold P, stock_lrat_clear_stateR.
    iSplitR; [iPureIntro; lia|].
    replace (start - k)%nat with (S (start - S k))%nat by lia.
    cbn [stock_lrat_rawR]. iFrame "#∗".
  Qed.

  Theorem wp_stock_assign_lrat_clear_storage ρ (solver buffer : ptr)
      qo qv qb qa qc sz (n : nat) (value : nat -> Z)
      (After : mpred) (K : Kpred) :
    _this ρ = solver -> size_of σ Tlonglong = Some sz -> (0 < sz)%N ->
    Z.of_nat n <= 9223372036854775807 ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let vec := stock_lrat_chain_address solver in
    let V k := stock_lrat_clear_extentR vec buffer qv qb 1 k in
    let P k := stock_lrat_clear_stateR vec buffer qa qc value n k in
    let Old ps := (ps |-> primR Tulong 1$m (Vint (Z.of_nat n)))%I in
    (forall ρ' ps K', _this ρ' = vec -> _local ρ' "__old_size" = ps ->
      V 0 ** P 0%nat ** Old ps **
      (Forall ft, [| ft_nop stock_propagation_tu ft |] -* V 0 -* After -* Old ps -* K' Vvoid ft)
      |-- wp_operand stock_propagation_tu ρ' stock_lrat_clear_annotate_call K') ->
    denoteModule stock_propagation_tu ** O ** V (Z.of_nat n) ** P n **
    (O -* V 0 -* After -* K Normal)
    |-- wp_block stock_propagation_tu ρ (skipn 27 stock_assign_body) K.
  Proof.
    intros Hthis Hsize Hpositive Hcount O vec V P Old Hann.
    apply (wp_stock_assign_lrat_clear_using_loop ρ solver buffer qo qv qb sz n P After K
      Hthis Hsize Hpositive Hcount); [|exact Hann].
    intros ρ' cursor k Ke Hvec Hcursor.
    apply wp_stock_lrat_destroy_concrete_step; [exact Hvec|exact Hcursor|now eexists].
  Qed.
End LratStorageTransition.

Definition stock_lrat_contiguous_annotation_name : obj_name :=
  Ninst (Nscoped "std::__1"%cpp_name (Nfunction function_qualifiers.N
    "__annotate_contiguous_container" (replicate 4 (Tptr (Tconst Tvoid)))))
    [Atype (Tnamed stock_lrat_allocator_class)].

Lemma stock_lrat_contiguous_annotation_in_tu :
  stock_propagation_tu.(symbols) !! stock_lrat_contiguous_annotation_name =
    Some (Ofunction stock_contiguous_annotation_ast).
Proof. vm_compute. reflexivity. Qed.

Local Definition stock_lrat_void_pointer := Tptr (Tconst Tvoid).
Local Definition stock_lrat_beginR `{Σ : cpp_logic} {σ : genv} :=
  indexed_bufferR stock_lrat_vector_class Tlonglong "__begin_".
Local Definition stock_lrat_capacity_expr (obj : Expr) :=
  Emember true obj (Nfirst_child "__cap_") false (Tnamed stock_lrat_capacity_class).
Local Definition stock_lrat_const_receiver := Ethis (Tptr (Tconst (Tnamed stock_lrat_vector_class))).
Local Definition stock_lrat_const_pointer := Tptr (Tconst Tlonglong).
Definition stock_lrat_data_name : obj_name :=
  Nscoped stock_lrat_vector_class (Nfunction function_qualifiers.Nc "data" []).
Local Definition stock_lrat_data_call :=
  stock_lrat_address_call (indexed_buffer_read_on true stock_lrat_vector_class Tlonglong "__begin_").
Definition stock_lrat_data_ast : Method :=
  Build_Method stock_lrat_const_pointer stock_lrat_vector_class QC [] CC_C Ar_Definite exception_spec.NoThrow
    (Some (UserDefined (Sseq [Sreturn (Some (Ecast (Cnoop stock_lrat_const_pointer) stock_lrat_data_call))]))).

Lemma stock_lrat_data_in_tu :
  stock_propagation_tu.(symbols) !! stock_lrat_data_name = Some (Omethod stock_lrat_data_ast).
Proof. vm_compute. reflexivity. Qed.

Local Definition stock_lrat_capacity_end :=
  Ecast Cl2r (Emember false (stock_lrat_capacity_expr stock_lrat_const_receiver)
    (field_name.Id "__cap_") false stock_lrat_pointer).
Local Definition stock_lrat_capacity_value :=
  Eexplicit_cast cast_style.static Tulong (Ecast (Cnoop Tulong) (Ecast (Cintegral Tulong)
    (Ebinop Bsub stock_lrat_capacity_end
      (indexed_buffer_read_on true stock_lrat_vector_class Tlonglong "__begin_") Tlong))).
Definition stock_lrat_capacity_name : obj_name :=
  Nscoped stock_lrat_vector_class (Nfunction function_qualifiers.Nc "capacity" []).
Definition stock_lrat_capacity_ast : Method :=
  Build_Method Tulong stock_lrat_vector_class QC [] CC_C Ar_Definite exception_spec.NoThrow
    (Some (UserDefined (Sseq [Sreturn (Some stock_lrat_capacity_value)]))).

Lemma stock_lrat_capacity_in_tu :
  stock_propagation_tu.(symbols) !! stock_lrat_capacity_name = Some (Omethod stock_lrat_capacity_ast).
Proof. vm_compute. reflexivity. Qed.
Definition stock_lrat_annotate_storage_name : obj_name :=
  Nscoped stock_lrat_vector_class (Nfunction function_qualifiers.Nc "__annotate_contiguous_container"
    [stock_lrat_void_pointer; stock_lrat_void_pointer]).
Local Definition stock_lrat_annotation_data :=
  stock_vector_member_call stock_lrat_const_receiver stock_lrat_data_name stock_lrat_const_pointer [] [].
Local Definition stock_lrat_annotation_capacity :=
  stock_vector_member_call stock_lrat_const_receiver stock_lrat_capacity_name Tulong [] [].
Local Definition stock_lrat_annotation_size :=
  stock_vector_member_call stock_lrat_const_receiver stock_lrat_size_name Tulong [] [].
Local Definition stock_lrat_annotation_ptr e := Ecast (Cbitcast stock_lrat_void_pointer) e.
Local Definition stock_lrat_annotation_endpoint count :=
  stock_lrat_annotation_ptr (Ebinop Badd stock_lrat_annotation_data count stock_lrat_const_pointer).
Local Definition stock_lrat_annotation_read ty (arg : ident) := Ecast Cl2r (Evar arg ty).
Local Definition stock_lrat_annotation_storage_args :=
  [stock_lrat_annotation_ptr stock_lrat_annotation_data;
   stock_lrat_annotation_endpoint stock_lrat_annotation_capacity;
   stock_lrat_annotation_read stock_lrat_void_pointer "__old_mid";
   stock_lrat_annotation_read stock_lrat_void_pointer "__new_mid"].
Local Definition stock_lrat_annotation_storage_call :=
  stock_annotation_call stock_lrat_contiguous_annotation_name stock_lrat_annotation_storage_args.
Definition stock_lrat_annotate_storage_ast : Method :=
  Build_Method Tvoid stock_lrat_vector_class QC
    [("__old_mid", stock_lrat_void_pointer); ("__new_mid", stock_lrat_void_pointer)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow (Some (UserDefined (Sseq [Sexpr stock_lrat_annotation_storage_call]))).

Lemma stock_lrat_annotate_storage_in_tu :
  stock_propagation_tu.(symbols) !! stock_lrat_annotate_storage_name =
    Some (Omethod stock_lrat_annotate_storage_ast).
Proof. vm_compute. reflexivity. Qed.

Local Definition stock_lrat_annotate_shrink_args :=
  [stock_lrat_annotation_endpoint (stock_lrat_annotation_read Tulong "__old_size");
   stock_lrat_annotation_endpoint stock_lrat_annotation_size].
Local Definition stock_lrat_annotate_shrink_body :=
  stock_vector_member_call stock_lrat_const_receiver stock_lrat_annotate_storage_name Tvoid
    [stock_lrat_void_pointer; stock_lrat_void_pointer] stock_lrat_annotate_shrink_args.
Definition stock_lrat_annotate_shrink_ast : Method :=
  Build_Method Tvoid stock_lrat_vector_class QC [("__old_size", Tulong)]%pstring
    CC_C Ar_Definite exception_spec.NoThrow (Some (UserDefined (Sseq [Sexpr stock_lrat_annotate_shrink_body]))).

Lemma stock_lrat_annotate_shrink_in_tu :
  stock_propagation_tu.(symbols) !! stock_lrat_annotate_name = Some (Omethod stock_lrat_annotate_shrink_ast).
Proof. vm_compute. reflexivity. Qed.

Section LratAnnotationEndpoints.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Definition wp_stock_lrat_endpoint ρ vec p qs q is_const field K :=
    wp_stock_vector_endpoint_in stock_propagation_tu stock_lrat_vector_class Tlonglong
      ρ vec p qs q is_const field K eq_refl.
  Local Definition stock_lrat_extent_sub buffer count :=
    stock_libcpp_vector_extent_sub_in stock_propagation_tu Tlonglong buffer count eq_refl.

  Definition stock_lrat_capacity_endR (vec cap : ptr) qc qe : mpred :=
    (stock_lrat_capacity_address vec |-> structR stock_lrat_capacity_class qc$m **
     stock_lrat_capacity_address vec ,, @o_field σ (Field stock_lrat_capacity_class (field_name.Id "__cap_"))
       |-> primR stock_lrat_pointer qe$m (Vptr cap))%I.

  Local Lemma wp_stock_lrat_capacity_end ρ (vec cap : ptr) qs qc qe K :
    _this ρ = vec ->
    let V := (vec |-> structR stock_lrat_vector_class qs$m)%I in
    let C := stock_lrat_capacity_endR vec cap qc qe in
    V ** C ** (V -* C -* K (Vptr cap) FreeTemps.id)
    |-- wp_operand stock_propagation_tu ρ stock_lrat_capacity_end K.
  Proof.
    intros Hthis. cbn zeta. iIntros "(Hvec & [Hcap Hend] & HK)".
    unfold stock_lrat_capacity_end, stock_lrat_capacity_expr, stock_lrat_const_receiver.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_member; [reflexivity|].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_propagation_tu ρ stock_lrat_vector_class vec qs true
      with "[$Hvec Hcap Hend HK]"); [exact Hthis|].
    iIntros "Hvec". cbn [read_decl erase_qualifiers].
    iDestruct (structR_reference_to with "Hcap") as "#Hcap_ref".
    iDestruct (observe (reference_to stock_lrat_pointer _) with "Hend") as "#Hend_ref".
    iSplitR; [iExact "Hcap_ref"|]. iSplitR; [iExact "Hend_ref"|].
    iExists (Vptr cap). iSplit.
    - iExists (cQp.mk false qe). iFrame.
    - iApply ("HK" with "Hvec [Hcap Hend]"). unfold stock_lrat_capacity_endR. iFrame.
  Qed.

  Local Lemma wp_stock_lrat_capacity_sub ρ (vec buffer : ptr) qs qb qc qe count K :
    _this ρ = vec -> is_Some (size_of σ Tlonglong) -> has_type_prop (Vint count) Tlong ->
    let B := (vec |-> stock_lrat_beginR qs qb buffer)%I in
    let C := stock_lrat_capacity_endR vec (buffer .[ Tlonglong ! count ]) qc qe in
    B ** C ** (B -* C -* K (Vint count) (1 >*> 1)%free)
    |-- wp_operand stock_propagation_tu ρ (Ebinop Bsub stock_lrat_capacity_end
      (indexed_buffer_read_on true stock_lrat_vector_class Tlonglong "__begin_") Tlong) K.
  Proof.
    intros Hthis Hsize Hcount. cbn zeta.
    iIntros "(Hvec & Hcap & HK)".
    iEval (unfold stock_lrat_beginR, indexed_bufferR; rewrite _at_sep _at_offsetR) in "Hvec".
    iDestruct "Hvec" as "[Hvec Hbegin]".
    iEval (unfold stock_lrat_capacity_endR) in "Hcap". iDestruct "Hcap" as "[Hcap Hend]".
    iDestruct (observe (has_type (Vptr buffer) stock_lrat_pointer) with "Hbegin") as "#Hbegin_type".
    iDestruct (observe (has_type (Vptr (buffer .[ Tlonglong ! count ])) stock_lrat_pointer)
      with "Hend") as "#Hend_type".
    iAssert (stock_lrat_capacity_endR vec (buffer .[ Tlonglong ! count ]) qc qe)
      with "[Hcap Hend]" as "Hcap".
    { unfold stock_lrat_capacity_endR. iFrame. }
    iApply wp_operand_binop; [reflexivity|]. iApply eval2_intro. iSplit.
    - iApply (wp_stock_lrat_capacity_end with "[$Hvec $Hcap Hbegin HK]"); [exact Hthis|].
      iIntros "Hvec Hcap".
      iApply (wp_stock_lrat_endpoint ρ vec buffer qs qb true "__begin_" with "[$Hvec $Hbegin Hcap HK]"); [exact Hthis|].
      iIntros "Hvec Hbegin". iExists (Vint count). iSplitR.
      + iSplitR; [iApply (stock_lrat_extent_sub with "[$Hend_type $Hbegin_type]"); assumption|done].
      + iApply ("HK" with "[Hvec Hbegin] Hcap").
        unfold stock_lrat_beginR, indexed_bufferR. rewrite _at_sep _at_offsetR. iFrame.
    - iApply (wp_stock_lrat_endpoint ρ vec buffer qs qb true "__begin_" with "[$Hvec $Hbegin Hcap HK]"); [exact Hthis|].
      iIntros "Hvec Hbegin".
      iApply (wp_stock_lrat_capacity_end with "[$Hvec $Hcap Hbegin HK]"); [exact Hthis|].
      iIntros "Hvec Hcap". iExists (Vint count). iSplitR.
      + iSplitR; [iApply (stock_lrat_extent_sub with "[$Hend_type $Hbegin_type]"); assumption|done].
      + iApply ("HK" with "[Hvec Hbegin] Hcap").
        unfold stock_lrat_beginR, indexed_bufferR. rewrite _at_sep _at_offsetR. iFrame.
  Qed.

  Theorem wp_stock_lrat_capacity (vec buffer : ptr) qs qb qc qe count (Q : ptr -> epred) :
    is_Some (size_of σ Tlonglong) -> 0 <= count <= 9223372036854775807 ->
    let B := (vec |-> stock_lrat_beginR qs qb buffer)%I in
    let C := stock_lrat_capacity_endR vec (buffer .[ Tlonglong ! count ]) qc qe in
    B ** C ** (Forall rp : ptr, B -* C -* rp |-> primR Tulong 1$m (Vint count) -* Q rp)
    |-- wp_method stock_propagation_tu stock_lrat_capacity_ast [vec] Q.
  Proof.
    intros Hsize Hcount. cbn zeta. iIntros "(Hvec & Hcap & HQ)".
    assert (Hlong : has_type_prop (Vint count) Tlong).
    { rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia. }
    iApply wp_method_intro. unfold stock_lrat_capacity_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    unfold stock_lrat_capacity_value. iApply wp_operand_explicit_cast. iApply wp_operand_cast_noop.
    iApply wp_operand_cast_integral.
    iApply (wp_stock_lrat_capacity_sub with "[$Hvec $Hcap HQ]"); [reflexivity|exact Hsize|exact Hlong|].
    iIntros "Hvec Hcap".
    iExists (Vint count). iSplitR.
    - iPureIntro. unfold conv_int. split; [exact Hlong|].
      cbn [representation_type]. unfold to_unsigned.
      f_equal. symmetry. apply Z.mod_small. cbn. lia.
    - iSplitR.
      { rewrite has_type_nonptr //. iPureIntro.
        rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia. }
      iIntros "Hret". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hret".
      iApply (ft_nop_seq _ _ _ (ft_nop_id stock_propagation_tu) (ft_nop_id stock_propagation_tu)).
      iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
      iModIntro. simpl. iNext. iApply ("HQ" with "Hvec Hcap Hret").
  Qed.

  Theorem wp_stock_lrat_data (vec buffer : ptr) qs qb (Q : ptr -> epred) :
    let B := (vec |-> stock_lrat_beginR qs qb buffer)%I in
    denoteModule stock_propagation_tu **
    reference_to stock_lrat_to_address_type (_global stock_lrat_to_address_name) **
    B ** (Forall rp : ptr, B -* rp |-> primR (erase_qualifiers stock_lrat_const_pointer) 1$m (Vptr buffer) -* Q rp)
    |-- wp_method stock_propagation_tu stock_lrat_data_ast [vec] Q.
  Proof.
    cbn zeta. iIntros "(#Hmod & #Hfn & Hvec & HQ)".
    iEval (unfold stock_lrat_beginR, indexed_bufferR; rewrite _at_sep _at_offsetR) in "Hvec".
    iDestruct "Hvec" as "[Hstruct Hbegin]".
    iDestruct (observe (has_type (Vptr buffer) stock_lrat_pointer) with "Hbegin") as "#Htyped".
    iAssert (has_type (Vptr buffer) stock_lrat_const_pointer) as "#Hconst".
    { unfold stock_lrat_const_pointer. rewrite !has_type_ptr'.
      iDestruct "Htyped" as "[$ %Halign]". iPureIntro.
      apply (proj2 (aligned_ptr_ty_erase_qualifiers _ _)). exact Halign. }
    iApply wp_method_intro. unfold stock_lrat_data_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply wp_operand_cast_noop. unfold stock_lrat_data_call.
    set (B := (vec |-> stock_lrat_beginR qs qb buffer)%I).
    iApply (wp_stock_lrat_address_call _ _ buffer B B with "[$Hmod $Hfn Hstruct Hbegin HQ]").
    - intros K_e. iIntros "[HB HK]". unfold B.
      iApply (wp_indexed_buffer_read_on with "[$HB HK]"); [reflexivity|reflexivity|].
      iIntros "HB". iApply ("HK" with "HB").
    - iSplitL "Hstruct Hbegin".
      { unfold B, stock_lrat_beginR, indexed_bufferR. rewrite _at_sep _at_offsetR. iFrame. }
      iIntros (ft Hft) "HB". iSplitR; [iExact "Hconst"|]. iIntros "Hret".
      iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hret".
      iApply Hft. iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
      iModIntro. simpl. iNext. iApply ("HQ" with "HB Hret").
  Qed.

  Local Lemma wp_stock_lrat_const_cast ρ (vec : ptr) K :
    _this ρ = vec ->
    reference_to (Tnamed stock_lrat_vector_class) vec **
    K vec FreeTemps.id
    |-- read_arrow stock_propagation_tu ρ true stock_lrat_const_this K.
  Proof.
    intros Hthis. iIntros "[#Href HK]".
    cbn [read_arrow]. unfold stock_lrat_const_this, stock_lrat_this.
    iApply wp_operand_cast_noop. iApply wp_operand_this. rewrite Hthis.
    iDestruct (observe (valid_ptr vec) with "Href") as "#Hvalid".
    iDestruct (observe [| aligned_ptr_ty (Tnamed stock_lrat_vector_class) vec |]
      with "Href") as %Halign.
    iSplitR; [iExact "Hvalid"|].
    iSplitR.
    { rewrite has_type_ptr'. iFrame "Hvalid". iPureIntro.
      apply (proj2 (aligned_ptr_ty_erase_qualifiers _ _)). exact Halign. }
    iSplitR; [rewrite reference_to_erase; iExact "Href"|].
    iExact "HK".
  Qed.

  Local Lemma wp_stock_lrat_const_receiver ρ (vec : ptr) K :
    _this ρ = vec ->
    reference_to (Tnamed stock_lrat_vector_class) vec ** K vec FreeTemps.id
    |-- read_arrow stock_propagation_tu ρ true stock_lrat_const_receiver K.
  Proof.
    intros Hthis. iIntros "[#Href HK]".
    cbn [read_arrow]. unfold stock_lrat_const_receiver.
    iApply wp_operand_this. rewrite Hthis.
    iDestruct (observe (valid_ptr vec) with "Href") as "#Hvalid".
    iSplitR; [iExact "Hvalid"|].
    iSplitR; [rewrite reference_to_erase; iExact "Href"|].
    iExact "HK".
  Qed.

  Local Lemma wp_stock_lrat_annotation_data ρ (vec buffer : ptr) qs qb K :
    _this ρ = vec ->
    let B := (vec |-> stock_lrat_beginR qs qb buffer)%I in
    denoteModule stock_propagation_tu **
    reference_to stock_lrat_to_address_type (_global stock_lrat_to_address_name) **
    B ** (Forall ft : FreeTemps.t, [| ft_nop stock_propagation_tu ft |] -* B -* K (Vptr buffer) ft)
    |-- wp_operand stock_propagation_tu ρ stock_lrat_annotation_data K.
  Proof.
    intros Hthis B. iIntros "(#Hmod & #Haddr & HB & HK)".
    iEval (unfold B, stock_lrat_beginR, indexed_bufferR; rewrite _at_sep) in "HB".
    iDestruct "HB" as "[Hstruct Hbegin]".
    iDestruct (structR_reference_to with "Hstruct") as "#Href".
    unfold stock_lrat_annotation_data.
    set (P := (denoteModule stock_propagation_tu **
      reference_to stock_lrat_to_address_type (_global stock_lrat_to_address_name) ** B)%I).
    iApply (wp_stock_vector_const_member_noargs_in stock_propagation_tu stock_lrat_vector_class _ vec _ _ stock_lrat_data_ast stock_lrat_const_pointer (Vptr buffer) P
      with "[$Hmod $Href Hstruct Hbegin HK]").
    - reflexivity.
    - reflexivity.
    - exact stock_lrat_data_in_tu.
    - reflexivity.
    - eexists; reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - intros. apply wp_stock_lrat_const_receiver. exact Hthis.
    - intros Q. iIntros "((#Hmod & #Haddr & HB) & HK)".
      iApply (wp_stock_lrat_data with "[$Hmod $Haddr $HB HK]").
      iIntros (rp) "HB Hret". iApply ("HK" with "[HB] Hret"). unfold P. iFrame "#∗".
    - iSplitL "Hstruct Hbegin".
      + unfold P, B, stock_lrat_beginR, indexed_bufferR. rewrite _at_sep. iFrame "#∗".
      + iIntros (ft Hft) "(_ & _ & HB)". iApply ("HK" with "[%] HB"). exact Hft.
  Qed.

  Local Lemma wp_stock_lrat_annotation_capacity ρ (vec buffer : ptr) qs qb qc qe count K :
    _this ρ = vec -> is_Some (size_of σ Tlonglong) -> 0 <= count <= 9223372036854775807 ->
    let B := (vec |-> stock_lrat_beginR qs qb buffer)%I in
    let C := stock_lrat_capacity_endR vec (buffer .[ Tlonglong ! count ]) qc qe in
    denoteModule stock_propagation_tu ** B ** C **
    (Forall ft : FreeTemps.t, [| ft_nop stock_propagation_tu ft |] -* B -* C -* K (Vint count) ft)
    |-- wp_operand stock_propagation_tu ρ stock_lrat_annotation_capacity K.
  Proof.
    intros Hthis Hsize Hcount B C. iIntros "(#Hmod & HB & HC & HK)".
    iEval (unfold B, stock_lrat_beginR, indexed_bufferR; rewrite _at_sep) in "HB".
    iDestruct "HB" as "[Hstruct Hbegin]".
    iDestruct (structR_reference_to with "Hstruct") as "#Href".
    unfold stock_lrat_annotation_capacity.
    iApply (wp_stock_vector_const_member_noargs_in stock_propagation_tu stock_lrat_vector_class _ vec _ _ stock_lrat_capacity_ast Tulong (Vint count) (B ** C)%I
      with "[$Hmod $Href Hstruct Hbegin HC HK]").
    - reflexivity.
    - reflexivity.
    - exact stock_lrat_capacity_in_tu.
    - reflexivity.
    - eexists; reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - intros. apply wp_stock_lrat_const_receiver. exact Hthis.
    - intros Q. iIntros "([HB HC] & HK)". iApply (wp_stock_lrat_capacity with "[$HB $HC HK]");
        [exact Hsize|exact Hcount|].
      iIntros (rp) "HB HC Hret". iApply ("HK" with "[HB HC] Hret"). iFrame.
    - iSplitL "Hstruct Hbegin HC".
      + unfold B, stock_lrat_beginR, indexed_bufferR. rewrite _at_sep. iFrame.
      + iIntros (ft Hft) "[HB HC]". iApply ("HK" with "[%] HB HC"). exact Hft.
  Qed.

  Local Lemma wp_stock_lrat_annotation_size ρ (vec buffer : ptr) qs qb qe count K :
    _this ρ = vec -> is_Some (size_of σ Tlonglong) -> 0 <= count <= 9223372036854775807 ->
    let V := stock_lrat_clear_extentR vec buffer qs qb qe count in
    denoteModule stock_propagation_tu ** V **
    (Forall ft : FreeTemps.t, [| ft_nop stock_propagation_tu ft |] -* V -* K (Vint count) ft)
    |-- wp_operand stock_propagation_tu ρ stock_lrat_annotation_size K.
  Proof.
    intros Hthis Hsize Hcount V. iIntros "(#Hmod & Hvec & HK)".
    iEval (unfold V, stock_lrat_clear_extentR, stock_libcpp_vector_extentR, indexed_bufferR;
      rewrite _at_sep) in "Hvec".
    iDestruct "Hvec" as "([Hstruct Hbegin] & Hend)".
    iDestruct (structR_reference_to with "Hstruct") as "#Href".
    unfold stock_lrat_annotation_size.
    iApply (wp_stock_vector_const_member_noargs_in stock_propagation_tu stock_lrat_vector_class _ vec _ _ stock_lrat_size_ast _ _ V
      with "[$Hmod $Href Hstruct Hbegin Hend $HK]").
    - reflexivity.
    - reflexivity.
    - exact stock_lrat_size_in_tu.
    - reflexivity.
    - eexists; reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - intros. apply wp_stock_lrat_const_receiver. exact Hthis.
    - intros. apply wp_stock_libcpp_vector_size_in; [reflexivity|assumption..].
    - unfold V, stock_lrat_clear_extentR, stock_libcpp_vector_extentR, indexed_bufferR.
      rewrite _at_sep. iFrame.
  Qed.

  Local Lemma stock_lrat_annotation_void_type (p : ptr) :
    valid_ptr p |-- has_type (Vptr p) stock_lrat_void_pointer.
  Proof.
    unfold stock_lrat_void_pointer. rewrite has_type_ptr'. iIntros "$".
    iPureIntro. apply (proj2 (aligned_ptr_ty_erase_qualifiers _ _)).
    exists 1%N. split; [apply align_of_void|apply aligned_ptr_min].
  Qed.

  (** The release annotation still evaluates the pointer arithmetic and
      casts before handing the addresses to the no-op annotation. *)
  Lemma wp_stock_lrat_annotation_endpoint ρ (vec buffer : ptr) qs qb (P : mpred) expr count K :
    _this ρ = vec -> is_Some (size_of σ Tlonglong) -> 0 <= count <= 9223372036854775807 ->
    type_of expr = Tulong ->
    let B := (vec |-> stock_lrat_beginR qs qb buffer)%I in
    let Target := buffer .[ Tlonglong ! count ] in
    (forall K_e, B ** P **
      (Forall ft : FreeTemps.t, [| ft_nop stock_propagation_tu ft |] -* B -* P -* K_e (Vint count) ft)
      |-- wp_operand stock_propagation_tu ρ expr K_e) ->
    denoteModule stock_propagation_tu **
    reference_to stock_lrat_to_address_type (_global stock_lrat_to_address_name) **
    valid_ptr Target ** B ** P **
    (Forall ft : FreeTemps.t, [| ft_nop stock_propagation_tu ft |] -* B -* P -* K (Vptr Target) ft)
    |-- wp_operand stock_propagation_tu ρ (stock_lrat_annotation_endpoint expr) K.
  Proof.
    intros Hthis Hsize Hcount Hexpr_type B Target Hexpr.
    iIntros "(#Hmod & #Haddr & #Hvalid & HB & HP & HK)".
    iEval (unfold B, stock_lrat_beginR, indexed_bufferR; rewrite _at_sep _at_offsetR) in "HB".
    iDestruct "HB" as "[Hstruct Hbegin]".
    iDestruct (observe (has_type (Vptr buffer) stock_lrat_pointer) with "Hbegin") as "#Htyped".
    iAssert B with "[Hstruct Hbegin]" as "HB".
    { unfold B, stock_lrat_beginR, indexed_bufferR. rewrite _at_sep _at_offsetR. iFrame. }
    iAssert (eval_binop stock_propagation_tu Badd (drop_qualifiers (type_of stock_lrat_annotation_data))
      (drop_qualifiers (type_of expr)) (drop_qualifiers stock_lrat_const_pointer)
      (Vptr buffer) (Vint count) (Vptr Target)) as "Heval".
    { rewrite Hexpr_type -(eval_binop_erase_all stock_propagation_tu).
      iRight. iApply (eval_ptr_int_add stock_propagation_tu int_rank.Ilong Unsigned
        buffer Target count Tlonglong); [assumption|reflexivity|].
      iFrame "Htyped Hvalid". rewrite (has_type_nonptr (Vint count) Tulong) //.
      iPureIntro. rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia. }
    unfold stock_lrat_annotation_endpoint, stock_lrat_annotation_ptr. iApply wp_operand_cast_bitcast.
    iApply wp_operand_binop; [reflexivity|]. iApply eval2_intro. iSplit.
    - iApply (wp_stock_lrat_annotation_data with "[$Hmod $Haddr $HB HP HK Heval]"); [exact Hthis|].
      iIntros (ft Hft) "HB".
      iApply (Hexpr with "[$HB $HP HK Heval]"). iIntros (ft' Hft') "HB HP".
      iExists (Vptr Target). iSplitR.
      + iSplitL "Heval"; [iExact "Heval"|done].
      + iSplitR; [iApply stock_lrat_annotation_void_type; iExact "Hvalid"|].
        iApply ("HK" with "[] HB HP"). iPureIntro. apply ft_nop_seq; assumption.
    - iApply (Hexpr with "[$HB $HP HK Heval]"). iIntros (ft' Hft') "HB HP".
      iApply (wp_stock_lrat_annotation_data with "[$Hmod $Haddr $HB HP HK Heval]"); [exact Hthis|].
      iIntros (ft Hft) "HB".
      iExists (Vptr Target). iSplitR.
      + iSplitL "Heval"; [iExact "Heval"|done].
      + iSplitR; [iApply stock_lrat_annotation_void_type; iExact "Hvalid"|].
        iApply ("HK" with "[] HB HP"). iPureIntro. apply ft_nop_seq; assumption.
  Qed.

  Local Lemma wp_stock_lrat_annotation_storage (vec buffer pold pnew old_mid new_mid : ptr)
      qs qb qc qe qo qn capacity (Q : ptr -> epred) :
    is_Some (size_of σ Tlonglong) -> 0 <= capacity <= 9223372036854775807 ->
    let B := (vec |-> stock_lrat_beginR qs qb buffer)%I in
    let C := stock_lrat_capacity_endR vec (buffer .[ Tlonglong ! capacity ]) qc qe in
    let O := (pold |-> primR (erase_qualifiers stock_lrat_void_pointer) qo$m (Vptr old_mid))%I in
    let N := (pnew |-> primR (erase_qualifiers stock_lrat_void_pointer) qn$m (Vptr new_mid))%I in
    denoteModule stock_propagation_tu **
    reference_to stock_lrat_to_address_type (_global stock_lrat_to_address_name) **
    reference_to (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid
      (replicate 4 stock_lrat_void_pointer))) (_global stock_lrat_contiguous_annotation_name) **
    B ** C ** O ** N **
    (Forall rp : ptr, B -* C -* O -* N -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_propagation_tu stock_lrat_annotate_storage_ast [vec; pold; pnew] Q.
  Proof.
    intros Hsize Hcapacity B C O N.
    iIntros "(#Hmod & #Haddr & #Hfn & HB & HC & HO & HN & HQ)".
    iApply wp_method_intro. unfold stock_lrat_annotate_storage_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard. cbn [type_of valcat_of].
    set (P := (denoteModule stock_propagation_tu **
      reference_to stock_lrat_to_address_type (_global stock_lrat_to_address_name) ** B ** C ** O ** N)%I).
    iApply (wp_stock_annotation_call_in stock_propagation_tu _ stock_lrat_contiguous_annotation_name stock_lrat_annotation_storage_args P
      with "[$Hmod $Hfn HB HC HO HN HQ]"); [reflexivity|reflexivity|exact stock_lrat_contiguous_annotation_in_tu| |].
    { intros expr Hin K_a.
      unfold stock_lrat_annotation_storage_args in Hin. simpl in Hin.
      destruct Hin as [<- | [<- | [<- | [<- | []]]]].
      - iApply (wp_stock_annotation_initialize_ptr_in stock_propagation_tu _ _ buffer P).
        intros K_e. iIntros "((#Hmod & #Haddr & HB & HC & HO & HN) & HK)".
        iEval (unfold B, stock_lrat_beginR, indexed_bufferR; rewrite _at_sep _at_offsetR) in "HB".
        iDestruct "HB" as "[Hstruct Hbegin]".
        iDestruct (observe (has_type (Vptr buffer) stock_lrat_pointer) with "Hbegin") as "#Htyped".
        iDestruct (has_type_ptr_valid with "Htyped") as "#Hvalid".
        iAssert B with "[Hstruct Hbegin]" as "HB".
        { unfold B, stock_lrat_beginR, indexed_bufferR. rewrite _at_sep _at_offsetR. iFrame. }
        unfold stock_lrat_annotation_ptr. iApply wp_operand_cast_bitcast.
        iApply (wp_stock_lrat_annotation_data with "[$Hmod $Haddr $HB HC HO HN HK]"); [reflexivity|].
        iIntros (ft Hft) "HB". iSplitR; [iApply stock_lrat_annotation_void_type; iExact "Hvalid"|].
        iApply ("HK" with "[%] [HB HC HO HN]"); [exact Hft|]. unfold P. iFrame "#∗".
      - iApply (wp_stock_annotation_initialize_ptr_in stock_propagation_tu _ _ (buffer .[ Tlonglong ! capacity ]) P).
        intros K_e. iIntros "((#Hmod & #Haddr & HB & HC & HO & HN) & HK)".
        iEval (unfold C, stock_lrat_capacity_endR) in "HC". iDestruct "HC" as "[Hcap Hend]".
        iDestruct (observe (has_type (Vptr (buffer .[ Tlonglong ! capacity ])) stock_lrat_pointer)
          with "Hend") as "#Htyped".
        iDestruct (has_type_ptr_valid with "Htyped") as "#Hvalid".
        iAssert C with "[Hcap Hend]" as "HC". { unfold C, stock_lrat_capacity_endR. iFrame. }
        set (Capacity := (denoteModule stock_propagation_tu ** C)%I).
        iApply (wp_stock_lrat_annotation_endpoint _ _ _ _ _ Capacity _ capacity
          with "[$Hmod $Haddr $Hvalid $HB HC HO HN HK]");
          [reflexivity|exact Hsize|exact Hcapacity|reflexivity| |].
        + intros K_count. iIntros "(HB & [#Hmod HC] & HK)".
          iApply (wp_stock_lrat_annotation_capacity with "[$Hmod $HB $HC HK]");
            [reflexivity|exact Hsize|exact Hcapacity|].
          iIntros (ft Hft) "HB HC". iApply ("HK" with "[%] HB [HC]"); [exact Hft|].
          unfold Capacity. iFrame "#∗".
        + iSplitL "HC"; [unfold Capacity; iFrame "#∗"|].
          iIntros (ft Hft) "HB [_ HC]".
          iApply ("HK" with "[%] [HB HC HO HN]"); [exact Hft|]. unfold P. iFrame "#∗".
      - iApply (wp_stock_annotation_initialize_ptr_in stock_propagation_tu _ _ old_mid P).
        intros K_e. iIntros "((#Hmod & #Haddr & HB & HC & HO & HN) & HK)".
        iApply (wp_stock_annotation_read_ptr_in stock_propagation_tu with "[$HO HB HC HN HK]"); [reflexivity|].
        iIntros "HO". iApply ("HK" with "[] [HB HC HO HN]"); [iPureIntro; apply ft_nop_id|].
        unfold P. iFrame "#∗".
      - iApply (wp_stock_annotation_initialize_ptr_in stock_propagation_tu _ _ new_mid P).
        intros K_e. iIntros "((#Hmod & #Haddr & HB & HC & HO & HN) & HK)".
        iApply (wp_stock_annotation_read_ptr_in stock_propagation_tu with "[$HN HB HC HO HK]"); [reflexivity|].
        iIntros "HN". iApply ("HK" with "[] [HB HC HO HN]"); [iPureIntro; apply ft_nop_id|].
        unfold P. iFrame "#∗". }
    iSplitL "HB HC HO HN".
    { unfold P. iFrame "#∗". }
    iIntros (ft Hft) "(_ & _ & HB & HC & HO & HN)". iApply Hft.
    iApply wp_block_fupd_mono. iApply wp_block_nil.
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iIntros (rp) "Hret". iNext. iApply ("HQ" with "HB HC HO HN Hret").
  Qed.

  Local Lemma wp_stock_lrat_annotation_read_size ρ (slot : ptr) q count K :
    _local ρ "__old_size" = slot ->
    let A := (slot |-> primR Tulong q$m (Vint count))%I in
    A ** (A -* K (Vint count) FreeTemps.id)
    |-- wp_operand stock_propagation_tu ρ (stock_lrat_annotation_read Tulong "__old_size") K.
  Proof.
    intros Hlocal. cbn zeta. iIntros "[HA HK]".
    unfold stock_lrat_annotation_read. iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_var. rewrite Hlocal.
    cbn [read_decl erase_qualifiers]. iDestruct (observe (reference_to Tulong slot) with "HA") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vint count). iSplit.
    - iExists (cQp.mk false q). iFrame "HA".
    - iApply ("HK" with "HA").
  Qed.

  Local Lemma wp_stock_lrat_annotation_destroy_slots tu (ps : list ptr) (Q : mpred) :
    ([∗ list] p ∈ ps, stock_annotation_slot p) ** Q
    |-- interp tu
      (FreeTemps.seqs_rev (map (FreeTemps.delete None stock_lrat_void_pointer) ps)) Q.
  Proof.
    induction ps as [|p ps IH] using rev_ind.
    - simpl. iIntros "[_ HQ]". by iApply interp_intro_id.
    - rewrite big_sepL_app /= map_app.
      rewrite /FreeTemps.seqs_rev foldl_app /= -interp_intro_seq -interp_intro_delete.
      iIntros "((Hps & [_ Hp] & _) & HQ)".
      rewrite destroy_val_unfold /=. iApply anyR_wp_destroy_prim_val; [done|].
      iSplitL "Hp"; [iExact "Hp"|]. iApply (IH with "[$Hps $HQ]").
  Qed.

  Local Lemma wp_stock_lrat_annotate_shrink_arg ρ (vec buffer psize : ptr) qs qb qend qsize count
      (old : bool) K :
    _this ρ = vec -> _local ρ "__old_size" = psize ->
    is_Some (size_of σ Tlonglong) -> 0 <= count -> count <= 9223372036854775807 ->
    let Count := if old then count else 0 in
    let Target := buffer .[ Tlonglong ! Count ] in
    let V := stock_lrat_clear_extentR vec buffer qs qb qend 0 in
    let A := (psize |-> primR Tulong qsize$m (Vint (count)))%I in
    denoteModule stock_propagation_tu **
    reference_to stock_lrat_to_address_type (_global stock_lrat_to_address_name) **
    valid_ptr Target ** V ** A **
    (Forall (pa : ptr) (ft : FreeTemps.t), [| ft_nop stock_propagation_tu ft |] -* V -* A -*
       pa |-> primR (erase_qualifiers stock_lrat_void_pointer) 1$m (Vptr Target) -* K pa ft)
    |-- call.wp_arg stock_propagation_tu ρ stock_lrat_void_pointer
      (stock_lrat_annotation_endpoint (if old then stock_lrat_annotation_read Tulong "__old_size"
        else stock_lrat_annotation_size)) K.
  Proof.
    intros Hthis Hlocal Hsize Hnonneg Hbound Count Target V A.
    iIntros "(#Hmod & #Haddr & #Hvalid & [HB Hend] & HA & HK)".
    iIntros (pa). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    set (End := ((vec ,, @o_field σ (Field stock_lrat_vector_class (field_name.Id "__end_"))) |->
      primR stock_lrat_pointer qend$m (Vptr (buffer .[ Tlonglong ! 0 ])))%I).
    set (P := (denoteModule stock_propagation_tu ** End ** A)%I).
    iApply (wp_stock_lrat_annotation_endpoint _ vec buffer qs qb P _ Count
      with "[$Hmod $Haddr $Hvalid $HB Hend HA HK]"); [exact Hthis|exact Hsize| | | |].
    - unfold Count. destruct old; lia.
    - destruct old; reflexivity.
    - intros K_e. destruct old.
      + iIntros "(HB & (#Hmod & Hend & HA) & HK)".
        iApply (wp_stock_lrat_annotation_read_size with "[$HA HB Hend HK]"); [exact Hlocal|].
        iIntros "HA". iApply ("HK" with "[] HB [Hend HA]"); [iPureIntro; apply ft_nop_id|].
        unfold P. iFrame "#∗".
      + iIntros "(HB & (#Hmod & Hend & HA) & HK)".
        iApply (wp_stock_lrat_annotation_size _ vec buffer qs qb qend 0
          with "[$Hmod HB Hend HA HK]"); [exact Hthis|exact Hsize|lia|].
        iSplitL "HB Hend"; [unfold stock_lrat_clear_extentR; iFrame|].
        iIntros (ft Hft) "[HB Hend]". iApply ("HK" with "[%] HB [Hend HA]"); [exact Hft|].
        unfold P. iFrame "#∗".
    - iSplitL "Hend HA"; [unfold P; iFrame "#∗"|].
      iIntros (ft Hft) "HB (_ & Hend & HA) Harg".
      iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
      iApply ("HK" with "[%] [HB Hend] HA Harg"); [exact Hft|].
      unfold V, stock_lrat_clear_extentR. iFrame.
  Qed.

  Theorem wp_stock_lrat_annotate_shrink (vec buffer psize : ptr)
      qs qb qc qe qend qsize count capacity (Q : ptr -> epred) :
    is_Some (size_of σ Tlonglong) -> 0 <= count -> count <= 9223372036854775807 ->
    0 <= capacity <= 9223372036854775807 ->
    let V := stock_lrat_clear_extentR vec buffer qs qb qend 0 in
    let C := stock_lrat_capacity_endR vec (buffer .[ Tlonglong ! capacity ]) qc qe in
    let Old := (psize |-> primR Tulong qsize$m (Vint (count)))%I in
    denoteModule stock_propagation_tu **
    reference_to stock_lrat_to_address_type (_global stock_lrat_to_address_name) **
    reference_to (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid
      (replicate 4 stock_lrat_void_pointer))) (_global stock_lrat_contiguous_annotation_name) **
    valid_ptr (buffer .[ Tlonglong ! (count) ]) ** V ** C ** Old **
    (Forall rp : ptr, V -* C -* Old -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_propagation_tu stock_lrat_annotate_shrink_ast [vec; psize] Q.
  Proof.
    intros Hsize Hindex Hbound Hcapacity V C Old.
    iIntros "(#Hmod & #Haddr & #Hfn & #Hold_valid & [HB Hend] & HC & Hold & HQ)".
    iEval (unfold stock_lrat_beginR, indexed_bufferR; rewrite _at_sep) in "HB".
    iDestruct "HB" as "[Hstruct Hbegin]".
    iDestruct (structR_reference_to with "Hstruct") as "#Href".
    iDestruct (observe (has_type (Vptr (buffer .[ Tlonglong ! 0 ])) stock_lrat_pointer)
      with "Hend") as "#Hend_type".
    iDestruct (has_type_ptr_valid with "Hend_type") as "#Hnew_valid".
    iAssert V with "[Hstruct Hbegin Hend]" as "HV".
    { unfold V, stock_lrat_clear_extentR, stock_libcpp_vector_extentR, indexed_bufferR. rewrite _at_sep. iFrame. }
    iApply wp_method_intro. unfold stock_lrat_annotate_shrink_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard. cbn [type_of valcat_of].
    unfold stock_lrat_annotate_shrink_body, stock_vector_member_call. iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hver : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply (wp_stock_lrat_const_receiver with "[$Href HV HC Hold HQ]"); [reflexivity|].
    iSplitR; [done|].
    set (Ty := erase_qualifiers stock_lrat_void_pointer).
    iAssert (Forall (po pn : ptr) (ft : FreeTemps.t), [| ft_nop stock_propagation_tu ft |] -*
      V -* C -* Old -*
      po |-> primR Ty 1$m (Vptr (buffer .[ Tlonglong ! (count) ])) -*
      pn |-> primR Ty 1$m (Vptr (buffer .[ Tlonglong ! 0 ])) -*
      wp_mfptr (Tconst (Tnamed stock_lrat_vector_class))
        (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [stock_lrat_void_pointer; stock_lrat_void_pointer]))
        (_global stock_lrat_annotate_storage_name) [vec; po; pn]
        (fun rp => interp stock_propagation_tu
          (FreeTemps.delete None stock_lrat_void_pointer pn >*>
           (FreeTemps.delete None stock_lrat_void_pointer po >*> 1))%free
          (operand_receive Tvoid rp (fun v =>
            interp stock_propagation_tu (ft >*> 1)%free
              (wp_block stock_propagation_tu
                (Rbind "__old_size"%pstring psize (Remp (Some vec) None Tvoid))
                [] (|={⊤}=> Kcleanup stock_propagation_tu [] (Kreturn QM (fun x => |> Q x))))))))%I
      with "[HQ]" as "Hfinish".
    { iIntros (po pn ft Hft) "[HB Hend] HC Hold Hpo Hpn".
      unfold wp_mfptr.
      iDestruct (observe [| stock_propagation_tu ⊧ σ |] with "Hmod") as %Hmodel.
      iDestruct (denoteModule_denoteSymbol _ _ _ stock_lrat_annotate_storage_in_tu with "Hmod") as "#Hcode".
      iEval (unfold denoteSymbol; cbn; rewrite _at_as_Rep) in "Hcode".
      iDestruct (method_at_ok stock_propagation_tu Hmodel stock_lrat_annotate_storage_ast
        (_global stock_lrat_annotate_storage_name) with "Hcode") as "Hcall".
      iApply "Hcall".
      iApply (wp_stock_lrat_annotation_storage with "[$Hmod $Haddr $Hfn $HB $HC $Hpo $Hpn Hend Hold HQ]");
        [exact Hsize|exact Hcapacity|].
      iIntros (rp) "HB HC Hpo Hpn Hret".
      iApply (wp_stock_lrat_annotation_destroy_slots stock_propagation_tu [po; pn] with "[Hpo Hpn Hret HB Hend HC Hold HQ]").
      iSplitL "Hpo Hpn".
      { simpl. unfold stock_annotation_slot. iSplitL "Hpo".
        - iDestruct (observe (reference_to (erase_qualifiers stock_lrat_void_pointer) po) with "Hpo") as "#Href_po".
          rewrite (reference_to_erase stock_lrat_void_pointer).
          iSplitR "Hpo"; [iExact "Href_po"|]. iEval (rewrite primR_anyR) in "Hpo". iExact "Hpo".
        - iDestruct (observe (reference_to (erase_qualifiers stock_lrat_void_pointer) pn) with "Hpn") as "#Href_pn".
          iSplitL "Hpn"; [|done].
          rewrite (reference_to_erase stock_lrat_void_pointer).
          iSplitR "Hpn"; [iExact "Href_pn"|]. iEval (rewrite primR_anyR) in "Hpn". iFrame. }
      rewrite operand_receive.unlock. iExists Vvoid.
      iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
      iApply (ft_nop_seq stock_propagation_tu _ _ Hft (ft_nop_id stock_propagation_tu)).
      iApply wp_block_fupd_mono. iApply wp_block_nil.
      rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
      iIntros (rv) "Hret". iNext. iApply ("HQ" with "[HB Hend] HC Hold Hret").
      unfold V, stock_lrat_clear_extentR. iFrame. }
    unfold wp.WPE.Mmap. unfold stock_lrat_annotate_shrink_args. cbn -[call.wp_arg].
    iIntros (pre post arg Hargs).
    destruct pre as [|unused [|extra [|more ?]]]; inversion Hargs; subst; simpl.
    - iApply (wp_stock_lrat_annotate_shrink_arg _ vec buffer psize qs qb qend qsize count true
        with "[$Hmod $Haddr $Hold_valid $HV $Hold HC Hfinish]");
        [reflexivity|reflexivity|exact Hsize|exact Hindex|exact Hbound|].
      iIntros (po fo Hfo) "HV Hold Hpo".
      iIntros (pre post arg Hargs2).
      destruct pre as [|unused [|extra ?]]; inversion Hargs2; subst; simpl.
      iApply (wp_stock_lrat_annotate_shrink_arg _ vec buffer psize qs qb qend qsize count false
        with "[$Hmod $Haddr $Hnew_valid $HV $Hold Hpo HC Hfinish]");
        [reflexivity|reflexivity|exact Hsize|exact Hindex|exact Hbound|].
      iIntros (pn fn Hfn') "HV Hold Hpn".
      unfold dispatch. iNext.
      iApply ("Hfinish" with "[] HV HC Hold Hpo Hpn").
      iPureIntro. repeat apply ft_nop_seq; first [exact Hfo|exact Hfn'|apply ft_nop_id].
    - iApply (wp_stock_lrat_annotate_shrink_arg _ vec buffer psize qs qb qend qsize count false
        with "[$Hmod $Haddr $Hnew_valid $HV $Hold HC Hfinish]");
        [reflexivity|reflexivity|exact Hsize|exact Hindex|exact Hbound|].
      iIntros (pn fn Hfn') "HV Hold Hpn".
      iIntros (pre post arg Hargs2).
      destruct pre as [|unused [|extra ?]]; inversion Hargs2; subst; simpl.
      iApply (wp_stock_lrat_annotate_shrink_arg _ vec buffer psize qs qb qend qsize count true
        with "[$Hmod $Haddr $Hold_valid $HV $Hold Hpn HC Hfinish]");
        [reflexivity|reflexivity|exact Hsize|exact Hindex|exact Hbound|].
      iIntros (po fo Hfo) "HV Hold Hpo".
      unfold dispatch. iNext.
      iApply ("Hfinish" with "[] HV HC Hold Hpo Hpn").
      iPureIntro. repeat apply ft_nop_seq; first [exact Hfo|exact Hfn'|apply ft_nop_id].
  Qed.


  Theorem wp_stock_lrat_annotate_call ρ (vec buffer psize : ptr)
      qs qb qc qe qend qsize count capacity K :
    _this ρ = vec -> _local ρ "__old_size" = psize ->
    is_Some (size_of σ Tlonglong) -> 0 <= count -> count <= 9223372036854775807 ->
    0 <= capacity <= 9223372036854775807 ->
    let V := stock_lrat_clear_extentR vec buffer qs qb qend 0 in
    let C := stock_lrat_capacity_endR vec (buffer .[ Tlonglong ! capacity ]) qc qe in
    let Old := (psize |-> primR Tulong qsize$m (Vint (count)))%I in
    denoteModule stock_propagation_tu **
    reference_to stock_lrat_to_address_type (_global stock_lrat_to_address_name) **
    reference_to (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid
      (replicate 4 stock_lrat_void_pointer))) (_global stock_lrat_contiguous_annotation_name) **
    valid_ptr (buffer .[ Tlonglong ! (count) ]) ** V ** C ** Old **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* V -* C -* Old -* K Vvoid ft)
    |-- wp_operand stock_propagation_tu ρ stock_lrat_clear_annotate_call K.
  Proof.
    intros Hthis Hlocal Hsize Hcount Hbound Hcapacity V C Old.
    iIntros "(#Hmod & #Haddr & #Hfn & #Hold_valid & [HB Hend] & HC & Hold & HK)".
    iEval (unfold stock_lrat_beginR, indexed_bufferR; rewrite _at_sep) in "HB".
    iDestruct "HB" as "[Hstruct Hbegin]".
    iDestruct (structR_reference_to with "Hstruct") as "#Href".
    iAssert V with "[Hstruct Hbegin Hend]" as "HV".
    { unfold V, stock_lrat_clear_extentR, stock_libcpp_vector_extentR, indexed_bufferR. rewrite _at_sep. iFrame. }
    unfold stock_lrat_clear_annotate_call, stock_vector_member_call.
    iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hver : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply (wp_stock_lrat_const_cast with "[$Href HV HC Hold HK]"); [exact Hthis|].
    iSplitR; [done|]. unfold wp.WPE.Mmap. cbn -[call.wp_arg].
    iIntros (pre post arg Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post arg; simpl.
    iIntros (pa). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_lrat_annotation_read_size with "[$Hold HV HC HK]"); [exact Hlocal|].
    iIntros "Hold Harg". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
    unfold dispatch. iNext. unfold wp_mfptr.
    iDestruct (observe [| stock_propagation_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_lrat_annotate_shrink_in_tu with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn; rewrite _at_as_Rep) in "Hcode".
    iDestruct (method_at_ok stock_propagation_tu Hmodel stock_lrat_annotate_shrink_ast
      (_global stock_lrat_annotate_name) with "Hcode") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_lrat_annotate_shrink with "[$Hmod $Haddr $Hfn $Hold_valid $HV $HC $Harg Hold HK]");
      [exact Hsize|exact Hcount|exact Hbound|exact Hcapacity|].
    iIntros (rp) "HV HC Harg Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_propagation_tu
        (zip_with (fun '(ty, _) p => (ty, p))
          [(Tulong, Ecast Cl2r (Evar "__old_size" Tulong))] (pa :: skipn 0 []))) =
      (FreeTemps.delete None Tulong pa >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    rewrite destroy_val_unfold /=. iApply anyR_wp_destroy_prim_val; [done|].
    iEval (rewrite primR_anyR) in "Harg". iSplitL "Harg"; [iExact "Harg"|].
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists Vvoid. iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    iApply ("HK" with "[] HV HC Hold").
    iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Theorem wp_stock_assign_lrat_clear_complete ρ (solver buffer : ptr)
      qo qv qb qa qc qe sz (n : nat) capacity (value : nat -> Z) (K : Kpred) :
    _this ρ = solver -> size_of σ Tlonglong = Some sz -> (0 < sz)%N ->
    Z.of_nat n <= 9223372036854775807 -> 0 <= capacity <= 9223372036854775807 ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let vec := stock_lrat_chain_address solver in
    let V k := stock_lrat_clear_extentR vec buffer qv qb 1 k in
    let P k := stock_lrat_clear_stateR vec buffer qa qc value n k in
    let Cap := (stock_lrat_capacity_address vec ,,
      @o_field σ (Field stock_lrat_capacity_class (field_name.Id "__cap_"))
      |-> primR stock_lrat_pointer qe$m (Vptr (buffer .[ Tlonglong ! capacity ])))%I in
    let Annot := reference_to (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid
      (replicate 4 stock_lrat_void_pointer))) (_global stock_lrat_contiguous_annotation_name) in
    denoteModule stock_propagation_tu ** Annot ** O ** V (Z.of_nat n) ** P n ** Cap **
    (O -* V 0 -* P 0%nat -* Cap -* K Normal)
    |-- wp_block stock_propagation_tu ρ (skipn 27 stock_assign_body) K.
  Proof.
    intros Hthis Hsize Hpositive Hbound Hcap O vec V P Cap Annot.
    assert (Hsz : is_Some (size_of σ Tlonglong)) by now eexists.
    set (Frame := (Annot ** valid_ptr (buffer .[ Tlonglong ! Z.of_nat n ]) ** Cap)%I).
    set (State k := (P k ** Frame)%I).
    iIntros "(#Hmod & #Hannot & HO & HV & HP & Hcap & HK)".
    iDestruct "HV" as "[HB HE]".
    iDestruct (observe (has_type (Vptr (buffer .[ Tlonglong ! Z.of_nat n ])) stock_lrat_pointer)
      with "HE") as "#Hend_type".
    iDestruct (has_type_ptr_valid with "Hend_type") as "#Hend_valid".
    iAssert (V (Z.of_nat n)) with "[HB HE]" as "HV".
    { unfold V, stock_lrat_clear_extentR, stock_libcpp_vector_extentR. iFrame. }
    iAssert (State n) with "[HP Hcap]" as "Hstate".
    { unfold State, Frame. iFrame "∗ #". }
    iAssert (O -* V 0 -* State 0%nat -* K Normal)%I with "[HK]" as "Hnext".
    { iIntros "Hsolver Hempty [HP Hframe]".
      iEval (unfold Frame) in "Hframe".
      iDestruct "Hframe" as "(_ & _ & Hcap)".
      iApply ("HK" with "Hsolver Hempty HP Hcap"). }
    iApply (wp_stock_assign_lrat_clear_using_loop ρ solver buffer qo qv qb sz n State (State 0%nat) K
      Hthis Hsize Hpositive Hbound).
    3: { iSplitR; [iExact "Hmod"|]. iSplitL "HO"; [iExact "HO"|].
         iSplitL "HV"; [iExact "HV"|]. iSplitL "Hstate"; [iExact "Hstate"|].
         iExact "Hnext". }

    - intros ρ' cursor k Ke Hvec Hcursor.
      iIntros "(HC & [HP Hframe] & HK)".
      iApply (wp_stock_lrat_destroy_concrete_step ρ' vec cursor buffer qa qc value n k Ke
        with "[$HC $HP Hframe HK]"); [exact Hvec|exact Hcursor|exact Hsz|].
      iIntros (ft Hft) "HC HP". iApply ("HK" with "[%] HC [HP Hframe]"); [exact Hft|].
      unfold State. iFrame.
    - intros ρ' ps K' Hvec Hlocal.
      iIntros "(HV & Hstate & Hold & HK)".
      iEval (unfold State, Frame) in "Hstate".
      iDestruct "Hstate" as "(HP & #Hannotation & #Hvalid & Hcap)".
      iEval (unfold P, stock_lrat_clear_stateR) in "HP".
      iDestruct "HP" as "(%Hlive & #Hmodule & #Haddr & #Hdestroy & HA & Hlive & Hraw)".
      iEval (unfold stock_lrat_allocatorR) in "HA".
      iDestruct "HA" as "(Hobj & Hcobj & #Halloc)".
      iApply (wp_stock_lrat_annotate_call ρ' vec buffer ps qv qb qc qe 1 1
        (Z.of_nat n) capacity K' with "[$Hmodule $Haddr $Hannotation $Hvalid $HV Hcobj Hcap $Hold Hobj Hlive Hraw HK]");
        [exact Hvec|exact Hlocal|exact Hsz|lia|exact Hbound|exact Hcap|].
      unfold stock_lrat_capacity_endR. iFrame "Hcobj Hcap".
      iIntros (ft Hft) "HV [Hcobj Hcap] Hold".
      iApply ("HK" with "[%] HV [Hobj Hcobj Hcap Hlive Hraw] Hold"); [exact Hft|].
      unfold State, Frame, P, stock_lrat_clear_stateR, stock_lrat_allocatorR.
      iSplitR "Hcap"; [iSplitR; [iPureIntro; exact Hlive|iFrame "∗ #"]|iFrame "∗ #"].
  Qed.

End LratAnnotationEndpoints.

Section AssignmentWatchAndClear.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_block_extend_without_decls (src dst : translation_unit) ρ ss K :
    sub_module src dst ->
    List.Forall (fun s => match s with Sdecl _ => False | _ => True end) ss ->
    wp_block src ρ ss K |-- wp_block dst ρ ss K.
  Proof.
    intros Hsub Hstmts.
    revert K. induction Hstmts as [|s ss Hstmt Hstmts IH]; intros K.
    - rewrite !wp_block_unfold. reflexivity.
    - assert (Hstep :
        (|={⊤}▷=> wp src ρ s (Kseq (wp_block src ρ ss) (|={⊤}=> K))) |--
        (|={⊤}▷=> wp dst ρ s (Kseq (wp_block dst ρ ss) (|={⊤}=> K)))).
      { iIntros ">H !> !>". iMod "H". iModIntro.
        iApply (wp_frame with "[] H"); [exact Hsub|].
        iIntros (rt). destruct rt; simpl; try (iIntros "$").
        iApply IH. }
      rewrite !wp_block_unfold. destruct s; try exact Hstep.
      contradiction.
  Qed.

  Lemma wp_stock_assign_watch_clear_extend (tu : translation_unit) ρ K :
    sub_module stock_propagation_tu tu ->
    wp_block stock_propagation_tu ρ (skipn 26 stock_assign_body) K
    |-- wp_block tu ρ (skipn 26 stock_assign_body) K.
  Proof.
    intros Hsub. apply wp_block_extend_without_decls; [exact Hsub|].
    rewrite stock_assign_watching_in_tu stock_assign_lrat_clear_in_tu.
    repeat constructor.
  Qed.

  Theorem wp_stock_assign_watch_and_clear_in (tu : translation_unit)
      (Hsub : sub_module stock_propagation_tu tu) ρ (solver plit table watches lrat : ptr)
      qo qt qtb qte qw qbuf qv qb qa qc qe literal table_count count
      sz (n : nat) capacity (value : nat -> Z) (Extra : mpred) (K : Kpred) :
    _this ρ = solver -> _local ρ "lit" = plit -> -2147483647 <= literal <= 2147483647 ->
    size_of σ stock_watch_list_type = Some 24%N -> has_type_prop (Vint count) Tulong ->
    size_of σ Tlonglong = Some sz -> (0 < sz)%N ->
    Z.of_nat n <= 9223372036854775807 -> 0 <= capacity <= 9223372036854775807 ->
    let finish := table .[ stock_watch_list_type ! table_count ] in
    let W := stock_watchingR solver table finish qo qt qtb qte in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    let ws := table .[ stock_watch_list_type ! stock_watch_literal_index (-literal) ] in
    let L := stock_watch_list_lengthR ws qw 1 count in
    let F := (ws ,, @o_field σ (Field stock_watch_list_class (field_name.Id "buf"))
      |-> primR (Tptr stock_watch_type) qbuf$m (Vptr watches))%I in
    let Lists := (if bool_decide (table_count = 0) then emp else L ** F)%I in
    let slot := watches .[ stock_watch_type ! 0 ] in
    let Call := (reference_to stock_watch_prefetch_type (_global stock_watch_prefetch_name) **
      reference_to stock_watch_type slot)%I in
    let Ready := (if bool_decide (count = 0) then emp else Call)%I in
    let WatchState := (if bool_decide (table_count = 0) then emp else Ready)%I in
    let vec := stock_lrat_chain_address solver in
    let V k := stock_lrat_clear_extentR vec lrat qv qb 1 k in
    let P k := stock_lrat_clear_stateR vec lrat qa qc value n k in
    let Cap := (stock_lrat_capacity_address vec ,,
      @o_field σ (Field stock_lrat_capacity_class (field_name.Id "__cap_"))
      |-> primR stock_lrat_pointer qe$m (Vptr (lrat .[ Tlonglong ! capacity ])))%I in
    let Annot := reference_to (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid
      (replicate 4 (Tptr (Tconst Tvoid))))) (_global stock_lrat_contiguous_annotation_name) in
    (table_count <> 0 -> count <> 0 -> stock_watch_prefetch_contract slot) ->
    denoteModule stock_caller_tu ** denoteModule stock_propagation_tu **
    W ** I ** Lists ** WatchState ** Annot ** V (Z.of_nat n) ** P n ** Cap ** Extra **
    (W -* I -* Lists -* V 0 -* P 0%nat -* Cap -* Extra -* K Normal)
    |-- wp_block tu ρ (skipn 26 stock_assign_body) K.
  Proof.
    intros Hthis Hlit Hliteral Hwatch_size Hcount Hlrat_size Hpositive Hbound Hcap
      finish W I ws L F Lists slot Call Ready WatchState vec V P Cap Annot Hprefetch.
    set (Before := (V (Z.of_nat n) ** P n ** Cap ** Extra)%I).
    iIntros "(#Hcaller & #Hmod & HW & HI & Hlists & Hwatch & #Hannot & HV & HP & Hcap & Hextra & HK)".
    iApply (wp_stock_assign_watch_clear_extend tu ρ K Hsub).
    iApply (wp_stock_assign_watch_prefix ρ solver plit table watches qo qt qtb qte qw qbuf
      literal table_count count Before K Hthis Hlit Hliteral Hwatch_size Hcount Hprefetch).
    iSplitR; [iExact "Hcaller"|]. iSplitR; [iExact "Hmod"|].
    iSplitL "HW"; [iExact "HW"|]. iSplitL "HI"; [iExact "HI"|].
    iSplitL "Hlists"; [iExact "Hlists"|]. iSplitL "Hwatch"; [iExact "Hwatch"|].
    iSplitL "HV HP Hcap Hextra".
    { unfold Before. iSplitL "HV"; [iExact "HV"|]. iSplitL "HP"; [iExact "HP"|]. iFrame. }
    iIntros "HW HI Hlists (HV & HP & Hcap & Hextra)".
    iEval (unfold W, stock_watchingR) in "HW".
    iDestruct "HW" as "[HO HT]".
    iApply (wp_stock_assign_lrat_clear_complete ρ solver lrat qo qv qb qa qc qe sz n capacity value K
      Hthis Hlrat_size Hpositive Hbound Hcap).
    iSplitR; [iExact "Hmod"|]. iSplitR; [iExact "Hannot"|].
    iSplitL "HO"; [iExact "HO"|]. iSplitL "HV"; [iExact "HV"|].
    iSplitL "HP"; [iExact "HP"|]. iSplitL "Hcap"; [iExact "Hcap"|].
    iIntros "HO HV HP Hcap".
    iApply ("HK" with "[HO HT] HI Hlists HV HP Hcap Hextra").
    unfold W, stock_watchingR. iFrame.
  Qed.

  Definition wp_stock_assign_watch_and_clear :=
    wp_stock_assign_watch_and_clear_in stock_propagation_tu ltac:(reflexivity).

  Theorem wp_stock_assign_trail_spare_watch_and_clear ρ (solver plit trail table watches lrat : ptr)
      qo qtrail qbegin qcapacity qendcap index trail_cap qt qtb qte qw qbuf qv qb qa qc qe literal table_count count
      sz (n : nat) capacity (value : nat -> Z) (K : Kpred) :
    _this ρ = solver -> _local ρ "lit" = plit -> -2147483647 <= literal <= 2147483647 ->
    size_of σ stock_watch_list_type = Some 24%N -> has_type_prop (Vint count) Tulong ->
    size_of σ Tlonglong = Some sz -> (0 < sz)%N ->
    Z.of_nat n <= 9223372036854775807 -> 0 <= capacity <= 9223372036854775807 ->
    size_of σ Tint = Some 4%N -> align_of Tint = Some 4%N ->
    0 <= index < trail_cap -> trail_cap <= 9223372036854775807 ->
    let trail_vec := stock_trail_vector_address solver in
    let trail_slot := trail .[ Tint ! index ] in
    let trail_next := trail .[ Tint ! (index + 1) ] in
    let trail_limit := trail .[ Tint ! trail_cap ] in
    let Trail := (trail_vec |-> structR stock_trail_vector_class qtrail$m)%I in
    let TrailCap := stock_trail_capacityR trail_vec trail_limit qcapacity qendcap in
    let Allocator := reference_to (Tnamed stock_trail_allocator_class) (stock_trail_allocator_ptr trail_vec) in
    let Header := stock_trail_annotation_headerR trail_vec trail qbegin in
    let TrailAfter := (Trail ** stock_trail_endR trail_vec trail_next 1 ** TrailCap ** Allocator ** Header **
      (Exists object, stock_trail_constructedR trail_slot object literal))%I in
    let finish := table .[ stock_watch_list_type ! table_count ] in
    let W := stock_watchingR solver table finish qo qt qtb qte in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    let ws := table .[ stock_watch_list_type ! stock_watch_literal_index (-literal) ] in
    let L := stock_watch_list_lengthR ws qw 1 count in
    let F := (ws ,, @o_field σ (Field stock_watch_list_class (field_name.Id "buf"))
      |-> primR (Tptr stock_watch_type) qbuf$m (Vptr watches))%I in
    let Lists := (if bool_decide (table_count = 0) then emp else L ** F)%I in
    let slot := watches .[ stock_watch_type ! 0 ] in
    let Call := (reference_to stock_watch_prefetch_type (_global stock_watch_prefetch_name) **
      reference_to stock_watch_type slot)%I in
    let Ready := (if bool_decide (count = 0) then emp else Call)%I in
    let WatchState := (if bool_decide (table_count = 0) then emp else Ready)%I in
    let vec := stock_lrat_chain_address solver in
    let V k := stock_lrat_clear_extentR vec lrat qv qb 1 k in
    let P k := stock_lrat_clear_stateR vec lrat qa qc value n k in
    let Cap := (stock_lrat_capacity_address vec ,,
      @o_field σ (Field stock_lrat_capacity_class (field_name.Id "__cap_"))
      |-> primR stock_lrat_pointer qe$m (Vptr (lrat .[ Tlonglong ! capacity ])))%I in
    let Annot := reference_to (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid
      (replicate 4 (Tptr (Tconst Tvoid))))) (_global stock_lrat_contiguous_annotation_name) in
    trail_slot <> nullptr ->
    (table_count <> 0 -> count <> 0 -> stock_watch_prefetch_contract slot) ->
    denoteModule stock_caller_tu ** denoteModule stock_propagation_tu **
    W ** I ** Lists ** WatchState ** Annot ** V (Z.of_nat n) ** P n ** Cap **
    Trail ** ptr_ord_comparable trail_slot trail_limit N.ltb true **
    stock_trail_endR trail_vec trail_slot 1 ** TrailCap ** stock_trail_construct_symbols ** Allocator **
    trail_slot |-> blockR 4 1$m ** trail_slot |-> alignedR 4 ** valid_ptr trail_next ** Header **
    (W -* I -* Lists -* V 0 -* P 0%nat -* Cap -* TrailAfter -* K Normal)
    |-- wp_block stock_propagation_tu ρ (skipn 25 stock_assign_body) K.
  Proof.
    intros Hthis Hlit Hliteral Hwatch_size Hcount Hlrat_size Hpositive Hbound Hcap
      Htrail_size Htrail_align Htrail_bounds Htrail_limit
      trail_vec trail_slot trail_next trail_limit Trail TrailCap Allocator Header TrailAfter
      finish W I ws L F Lists slot Call Ready WatchState vec V P Cap Annot Hnonnull Hprefetch.
    iIntros "(#Hcaller & #Hmod & HW & HI & Hlists & Hwatch & #Hannot & HV & HP & Hcap &
      Htrail & #Hcompare & Hend & Htrailcap & #Hsymbols & #Halloc & Hblock & Halign & #Hnext & Hheader & HK)".
    iEval (unfold W, stock_watchingR) in "HW".
    iDestruct "HW" as "[HO HT]".
    iApply (wp_stock_assignment_trail_spare_annotated ρ solver plit trail
      qo qtrail qbegin qcapacity qendcap literal index trail_cap K
      Hthis Hlit Htrail_size Htrail_align Htrail_bounds Htrail_limit Hnonnull).
    iSplitR; [iExact "Hmod"|]. iSplitL "HO"; [iExact "HO"|].
    iSplitL "Htrail"; [iExact "Htrail"|]. iSplitL "HI"; [iExact "HI"|].
    iSplitR; [iExact "Hcompare"|]. iSplitL "Hend"; [iExact "Hend"|].
    iSplitL "Htrailcap"; [iExact "Htrailcap"|].
    iSplitR; [iExact "Hsymbols"|]. iSplitR; [iExact "Halloc"|].
    iSplitL "Hblock"; [iExact "Hblock"|]. iSplitL "Halign"; [iExact "Halign"|].
    iSplitR; [iExact "Hnext"|]. iSplitL "Hheader"; [iExact "Hheader"|].
    iIntros "HO HI Htrail".
    iAssert W with "[HO HT]" as "HW".
    { unfold W, stock_watchingR. iFrame. }
    iApply (wp_stock_assign_watch_and_clear ρ solver plit table watches lrat
      qo qt qtb qte qw qbuf qv qb qa qc qe literal table_count count sz n capacity value TrailAfter K
      Hthis Hlit Hliteral Hwatch_size Hcount Hlrat_size Hpositive Hbound Hcap Hprefetch).
    iSplitR; [iExact "Hcaller"|]. iSplitR; [iExact "Hmod"|].
    iSplitL "HW"; [iExact "HW"|]. iSplitL "HI"; [iExact "HI"|].
    iSplitL "Hlists"; [iExact "Hlists"|]. iSplitL "Hwatch"; [iExact "Hwatch"|].
    iSplitR; [iExact "Hannot"|]. iSplitL "HV"; [iExact "HV"|].
    iSplitL "HP"; [iExact "HP"|]. iSplitL "Hcap"; [iExact "Hcap"|].
    iSplitL "Htrail"; [iExact "Htrail"|]. iExact "HK".
  Qed.
End AssignmentWatchAndClear.

Section AssignmentPhaseSuffix.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_assign_value_phaseR (solver pidx values saved : ptr)
      qvalues qph qs qb qe ql literal count positive negative phase lucky : mpred :=
    let idx := Z.abs literal in
    ((solver ,, @o_field σ (Field stock_internal_class (field_name.Id "vals")) |->
      primR (Tptr Tschar) qvalues$m (Vptr values)) **
     pidx |-> primR Tint 1$c (Vint idx) ** stock_phasesR solver qph **
     stock_assign_lucky_phaseR solver ql lucky **
     stock_saved_phaseR solver saved qs qb qe count idx phase **
     stock_assignment_byteR values idx positive ** stock_assignment_byteR values (-idx) negative)%I.

  Theorem wp_stock_assign_values_phase_then_suffix ρ (solver plit pidx values saved : ptr)
      qo qvalues qph qs qb qe ql literal count pold nold old_phase (lucky : bool) (Before After : mpred) (K : Kpred) :
    _this ρ = solver -> _local ρ "lit" = plit -> _local ρ "idx" = pidx ->
    -2147483647 <= literal <= 2147483647 -> literal <> 0 -> Z.abs literal < count ->
    let idx := Z.abs literal in
    let sign := Z.sgn literal in
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let Lit := (plit |-> primR Tint 1$m (Vint literal))%I in
    let State := stock_assign_value_phaseR solver pidx values saved qvalues qph qs qb qe ql literal count in
    let PhaseAfter := State sign (-sign) (if lucky then old_phase else sign) lucky in
    (forall ρ' (K' : Kpred), _this ρ' = solver -> _local ρ' "lit" = plit ->
      O ** Lit ** Before ** (After -* K' Normal)
      |-- wp_block stock_propagation_tu ρ' (skipn 25 stock_assign_body) K') ->
    denoteModule stock_decision_tu ** denoteModule stock_propagation_tu **
    reference_to stock_sign_type (_global stock_sign_name) ** O ** Lit ** State pold nold old_phase lucky ** Before **
    (After -* PhaseAfter -* K Normal)
    |-- wp_block stock_propagation_tu ρ (skipn 20 stock_assign_body) K.
  Proof.
    intros Hthis Hlit Hidx Hbound Hnonnull Hrange idx sign O Lit State PhaseAfter Hsuffix.
    set (Values := (solver |-> indexed_bufferR stock_internal_class Tschar "vals" qo qvalues values)%I).
    iIntros "(#HD & #HM & #Hsign & HO & Hlit & Hstate & Hbefore & HK)".
    iEval (unfold State, stock_assign_value_phaseR) in "Hstate".
    iDestruct "Hstate" as "(Hval & HI & HH & HF & HS & HP & HN)".
    iAssert Values with "[HO Hval]" as "HV".
    { unfold Values, indexed_bufferR. rewrite _at_sep _at_offsetR. iFrame. }
    iApply (wp_stock_assign_values_and_phase ρ solver plit pidx values saved
      qo qvalues qph qs qb qe ql literal count pold nold old_phase lucky K
      with "[$HD $HM $Hsign $HV $Hlit $HI $HH $HF $HS $HP $HN Hbefore HK]");
      [exact Hthis|exact Hlit|exact Hidx|exact Hbound|exact Hnonnull|exact Hrange|].
    iIntros (ptmp) "HV Hlit HI HH HF HS Htmp HP HN".
    iEval (unfold Values, indexed_bufferR; rewrite _at_sep _at_offsetR) in "HV".
    iDestruct "HV" as "[HO Hval]".
    set (Done := KP (fun rt => ([| rt = Normal |] ** After)%I)).
    iApply (wp_block_frame _ _ _ Done with "[Hval HI HH HF HS Htmp HP HN HK] [HO Hlit Hbefore]").
    - iIntros (rt) "Hdone". unfold Done, KP. simpl.
      iDestruct "Hdone" as "[%Hnormal Hafter]". subst rt.
      rewrite /stock_assign_local_scope /Kfree /Kfree_inner /=.
      rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete.
      iApply anyR_destroy_val_val; [reflexivity|].
      iEval (rewrite primR_anyR) in "Htmp". iFrame "Htmp".
      iApply ("HK" with "Hafter [Hval HI HH HF HS HP HN]").
      unfold PhaseAfter, State, stock_assign_value_phaseR. iFrame.
    - iApply (Hsuffix with "[$HO $Hlit $Hbefore]"); [exact Hthis|exact Hlit|].
      iIntros "Hafter". unfold Done, KP. simpl. iFrame. done.
  Qed.
End AssignmentPhaseSuffix.

Section AssignmentPhaseSpareSuffix.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_assign_values_phase_and_spare_suffix ρ (solver plit pidx values saved trail table watches lrat : ptr)
      qo qvalues qph qsaved qsaved_begin qsaved_end ql var_count pold nold old_phase (lucky : bool)
      qtrail qbegin qcapacity qendcap index trail_cap qt qtb qte qw qbuf qv qb qa qc qe literal table_count count
      sz (n : nat) capacity (value : nat -> Z) (K : Kpred) :
    _this ρ = solver -> _local ρ "lit" = plit -> -2147483647 <= literal <= 2147483647 ->
    _local ρ "idx" = pidx -> literal <> 0 -> Z.abs literal < var_count ->
    size_of σ stock_watch_list_type = Some 24%N -> has_type_prop (Vint count) Tulong ->
    size_of σ Tlonglong = Some sz -> (0 < sz)%N ->
    Z.of_nat n <= 9223372036854775807 -> 0 <= capacity <= 9223372036854775807 ->
    size_of σ Tint = Some 4%N -> align_of Tint = Some 4%N ->
    0 <= index < trail_cap -> trail_cap <= 9223372036854775807 ->
    let trail_vec := stock_trail_vector_address solver in
    let trail_slot := trail .[ Tint ! index ] in
    let trail_next := trail .[ Tint ! (index + 1) ] in
    let trail_limit := trail .[ Tint ! trail_cap ] in
    let Trail := (trail_vec |-> structR stock_trail_vector_class qtrail$m)%I in
    let TrailCap := stock_trail_capacityR trail_vec trail_limit qcapacity qendcap in
    let Allocator := reference_to (Tnamed stock_trail_allocator_class) (stock_trail_allocator_ptr trail_vec) in
    let Header := stock_trail_annotation_headerR trail_vec trail qbegin in
    let TrailAfter := (Trail ** stock_trail_endR trail_vec trail_next 1 ** TrailCap ** Allocator ** Header **
      (Exists object, stock_trail_constructedR trail_slot object literal))%I in
    let finish := table .[ stock_watch_list_type ! table_count ] in
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let Table := stock_watch_tableR (stock_watch_table_address solver) table finish qt qtb qte in
    let W := stock_watchingR solver table finish qo qt qtb qte in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    let ws := table .[ stock_watch_list_type ! stock_watch_literal_index (-literal) ] in
    let L := stock_watch_list_lengthR ws qw 1 count in
    let F := (ws ,, @o_field σ (Field stock_watch_list_class (field_name.Id "buf"))
      |-> primR (Tptr stock_watch_type) qbuf$m (Vptr watches))%I in
    let Lists := (if bool_decide (table_count = 0) then emp else L ** F)%I in
    let slot := watches .[ stock_watch_type ! 0 ] in
    let Call := (reference_to stock_watch_prefetch_type (_global stock_watch_prefetch_name) **
      reference_to stock_watch_type slot)%I in
    let Ready := (if bool_decide (count = 0) then emp else Call)%I in
    let WatchState := (if bool_decide (table_count = 0) then emp else Ready)%I in
    let vec := stock_lrat_chain_address solver in
    let V k := stock_lrat_clear_extentR vec lrat qv qb 1 k in
    let P k := stock_lrat_clear_stateR vec lrat qa qc value n k in
    let Cap := (stock_lrat_capacity_address vec ,,
      @o_field σ (Field stock_lrat_capacity_class (field_name.Id "__cap_"))
      |-> primR stock_lrat_pointer qe$m (Vptr (lrat .[ Tlonglong ! capacity ])))%I in
    let Annot := reference_to (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid
      (replicate 4 (Tptr (Tconst Tvoid))))) (_global stock_lrat_contiguous_annotation_name) in
    trail_slot <> nullptr ->
    (table_count <> 0 -> count <> 0 -> stock_watch_prefetch_contract slot) ->
    let State := stock_assign_value_phaseR solver pidx values saved
      qvalues qph qsaved qsaved_begin qsaved_end ql literal var_count in
    let sign := Z.sgn literal in
    let SuffixBefore := (denoteModule stock_caller_tu ** denoteModule stock_propagation_tu **
      Table ** Lists ** WatchState ** Annot ** V (Z.of_nat n) ** P n ** Cap **
      Trail ** ptr_ord_comparable trail_slot trail_limit N.ltb true **
    stock_trail_endR trail_vec trail_slot 1 ** TrailCap ** stock_trail_construct_symbols ** Allocator **
    trail_slot |-> blockR 4 1$m ** trail_slot |-> alignedR 4 ** valid_ptr trail_next ** Header)%I in
    let SuffixAfter := (W ** I ** Lists ** V 0 ** P 0%nat ** Cap ** TrailAfter)%I in
    denoteModule stock_decision_tu ** denoteModule stock_propagation_tu **
    reference_to stock_sign_type (_global stock_sign_name) ** O ** I **
    State pold nold old_phase lucky ** SuffixBefore **
    (SuffixAfter -* State sign (-sign) (if lucky then old_phase else sign) lucky -* K Normal)
    |-- wp_block stock_propagation_tu ρ (skipn 20 stock_assign_body) K.
  Proof.
    intros Hthis Hlit Hliteral Hidx Hnonzero Hvar Hwatch_size Hcount Hlrat_size Hpositive Hbound Hcap
      Htrail_size Htrail_align Htrail_bounds Htrail_limit
      trail_vec trail_slot trail_next trail_limit Trail TrailCap Allocator Header TrailAfter
      finish O Table W I ws L F Lists slot Call Ready WatchState vec V P Cap Annot Hnonnull Hprefetch
      State sign SuffixBefore SuffixAfter.
    apply (wp_stock_assign_values_phase_then_suffix ρ solver plit pidx values saved
      qo qvalues qph qsaved qsaved_begin qsaved_end ql literal var_count pold nold old_phase (lucky : bool)
      SuffixBefore SuffixAfter K Hthis Hlit Hidx Hliteral Hnonzero Hvar).
    intros ρ' K' Hsolver Hlocal.
    iIntros "(HO & HI & (#Hcaller & #Hmod & HT & Hlists & Hwatch & #Hannot & HV & HP & Hcap &
      Htrail & Hcompare & HE & HC & Hsymbols & Halloc & Hblock & Halign & Hnext & Hheader) & HK)".
    iAssert W with "[HO HT]" as "HW".
    { unfold W, O, Table, stock_watchingR. iFrame. }
    iApply (wp_stock_assign_trail_spare_watch_and_clear ρ' solver plit trail table watches lrat
      qo qtrail qbegin qcapacity qendcap index trail_cap qt qtb qte qw qbuf qv qb qa qc qe literal table_count count
      sz n capacity value K'
      Hsolver Hlocal Hliteral Hwatch_size Hcount Hlrat_size Hpositive Hbound Hcap
      Htrail_size Htrail_align Htrail_bounds Htrail_limit Hnonnull Hprefetch).
    iSplitR; [iExact "Hcaller"|]. iSplitR; [iExact "Hmod"|].
    iSplitL "HW"; [iExact "HW"|]. iSplitL "HI"; [iExact "HI"|].
    iSplitL "Hlists"; [iExact "Hlists"|]. iSplitL "Hwatch"; [iExact "Hwatch"|].
    iSplitR; [iExact "Hannot"|]. iSplitL "HV"; [iExact "HV"|].
    iSplitL "HP"; [iExact "HP"|]. iSplitL "Hcap"; [iExact "Hcap"|].
    iSplitL "Htrail"; [iExact "Htrail"|].
    iSplitL "Hcompare"; [iExact "Hcompare"|]. iSplitL "HE"; [iExact "HE"|].
    iSplitL "HC"; [iExact "HC"|]. iSplitL "Hsymbols"; [iExact "Hsymbols"|].
    iSplitL "Halloc"; [iExact "Halloc"|]. iSplitL "Hblock"; [iExact "Hblock"|].
    iSplitL "Halign"; [iExact "Halign"|]. iSplitL "Hnext"; [iExact "Hnext"|].
    iSplitL "Hheader"; [iExact "Hheader"|].
    iIntros "HW HI Hlists HV HP Hcap Htrail".
    iApply "HK". unfold SuffixAfter. iFrame.
  Qed.
End AssignmentPhaseSpareSuffix.
