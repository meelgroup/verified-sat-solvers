From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From skylabs.lang.cpp.logic Require Import builtins.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockQueueCallerProof
  StockQueueSearchProof StockScoreSelectorProof StockTrailDecisionProof StockControlConstructProof.

Open Scope Z_scope.

Definition stock_watch_type := Tnamed "CaDiCaL::Watch"%cpp_name.
Definition stock_watch_list_class : globname :=
  Ninst "CaDiCaL::Vec"%cpp_name [Atype stock_watch_type].
Definition stock_watch_list_type := Tnamed stock_watch_list_class.
Definition stock_watch_table_class : globname :=
  Ninst "std::__1::vector"%cpp_name
    [Atype stock_watch_list_type;
     Atype (Tnamed (Ninst "std::__1::allocator"%cpp_name [Atype stock_watch_list_type]))].
Definition stock_watch_table_address `{σ : genv} (solver : ptr) :=
  solver ,, @o_field σ (Field stock_internal_class (field_name.Id "wtab")).
Definition stock_watch_table_field (receiver : Expr) :=
  Emember true receiver (field_name.Id "wtab") false (Tnamed stock_watch_table_class).
Definition stock_watch_table_pointer := Tptr stock_watch_list_type.
Definition stock_watch_table_endpoint_read field :=
  Ecast Cl2r (Emember true (Ethis (Tptr (Tconst (Tnamed stock_watch_table_class))))
    (field_name.Id field) false stock_watch_table_pointer).
Definition stock_watch_table_comparison :=
  Ebinop Beq (stock_watch_table_endpoint_read "__begin_")
    (stock_watch_table_endpoint_read "__end_") Tbool.
Definition stock_watch_table_empty_name : obj_name :=
  Nscoped stock_watch_table_class (Nfunction function_qualifiers.Nc "empty" []).
Definition stock_watching_name : obj_name := "CaDiCaL::Internal::watching() const"%cpp_name.
Definition stock_watch_bool_method cls exn expr :=
  Build_Method Tbool cls QC [] CC_C Ar_Definite exn
    (Some (UserDefined (Sseq [Sreturn (Some expr)]))).
Definition stock_watch_table_empty_ast :=
  stock_watch_bool_method stock_watch_table_class exception_spec.NoThrow stock_watch_table_comparison.
Definition stock_watch_bool_call arrow fn receiver :=
  Emember_call arrow
    (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tbool []))) receiver [].
Definition stock_watch_not_empty :=
  Eunop Unot (stock_watch_bool_call false stock_watch_table_empty_name
    (stock_watch_table_field (Ethis stock_assign_const_solver))) Tbool.
Definition stock_watching_ast :=
  stock_watch_bool_method stock_internal_class exception_spec.MayThrow stock_watch_not_empty.
Definition stock_assign_watching :=
  stock_watch_bool_call true stock_watching_name (Ecast (Cnoop stock_assign_const_solver) stock_decision_this).

Lemma stock_watch_table_empty_in_tu :
  stock_propagation_tu.(symbols) !! stock_watch_table_empty_name =
  Some (Omethod stock_watch_table_empty_ast).
Proof. vm_compute. reflexivity. Qed.

Lemma stock_watching_in_tu :
  stock_propagation_tu.(symbols) !! stock_watching_name = Some (Omethod stock_watching_ast).
Proof. vm_compute. reflexivity. Qed.

Definition stock_watch_table_index_name : obj_name :=
  Nscoped stock_watch_table_class (Nop function_qualifiers.N OOSubscript [Tulong]).
Definition stock_watch_table_index_ast :=
  indexed_buffer_method stock_watch_table_class stock_watch_list_type "__begin_" "__n" exception_spec.NoThrow.

Lemma stock_watch_table_index_in_tu :
  stock_propagation_tu.(symbols) !! stock_watch_table_index_name =
  Some (Omethod stock_watch_table_index_ast).
Proof. vm_compute. reflexivity. Qed.

Lemma stock_watch_vidx_in_tu :
  stock_propagation_tu.(symbols) !! stock_vidx_name = Some (Omethod stock_vidx_ast).
Proof. vm_compute. reflexivity. Qed.

Section WatchTable.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_watch_table_endR (table finish : ptr) qe :=
    (table ,, @o_field σ (Field stock_watch_table_class (field_name.Id "__end_"))
      |-> primR stock_watch_table_pointer qe$m (Vptr finish))%I.
  Definition stock_watch_tableR (table begin finish : ptr) qo qb qe :=
    (table |-> indexed_bufferR stock_watch_table_class stock_watch_list_type "__begin_" qo qb begin **
     stock_watch_table_endR table finish qe)%I.

  Theorem wp_stock_watch_table_index (table begin arg : ptr) qo qb qi index (Q : ptr -> epred) :
    let B := (table |-> indexed_bufferR stock_watch_table_class stock_watch_list_type "__begin_" qo qb begin)%I in
    let I := (arg |-> primR Tulong qi$m (Vint index))%I in
    let slot := begin .[ stock_watch_list_type ! index ] in
    B ** I ** reference_to stock_watch_list_type slot **
    (Forall rp : ptr, B -* I -* rp |-> primR (Tref stock_watch_list_type) 1$m (Vref slot) -* Q rp)
    |-- wp_method stock_propagation_tu stock_watch_table_index_ast [table; arg] Q.
  Proof. apply wp_indexed_buffer_method. reflexivity. Qed.

  Local Lemma wp_stock_watch_table_compare ρ (table begin finish : ptr) qo qb qe empty K :
    _this ρ = table ->
    let B := (table |-> indexed_bufferR stock_watch_table_class stock_watch_list_type "__begin_" qo qb begin)%I in
    let E := stock_watch_table_endR table finish qe in
    ptr_comparable begin finish empty ** B ** E **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* B -* E -* K (Vbool empty) ft)
    |-- wp_operand stock_propagation_tu ρ stock_watch_table_comparison K.
  Proof.
    intros Hthis B E. iIntros "(HCmp & HB & HE & HK)".
    iAssert (has_type (Vptr begin) stock_watch_table_pointer) as "#HBty".
    { unfold B, indexed_bufferR. iEval (rewrite _at_sep _at_offsetR) in "HB".
      iDestruct "HB" as "[_ HB]". iApply (observe with "HB"). }
    iDestruct (observe (has_type (Vptr finish) stock_watch_table_pointer) with "HE") as "#HEty".
    assert (Hcompare : (ptr_comparable begin finish empty **
      has_type (Vptr begin) stock_watch_table_pointer ** has_type (Vptr finish) stock_watch_table_pointer)%I
      |-- eval_binop stock_propagation_tu Beq stock_watch_table_pointer stock_watch_table_pointer Tbool
        (Vptr begin) (Vptr finish) (Vbool empty) ** True).
    { iIntros "H". iSplitL "H"; [|done]. iRight.
      iAssert (eval_binop_impure stock_propagation_tu Beq stock_watch_table_pointer stock_watch_table_pointer Tbool
        (Vptr begin) (Vptr finish) (Vbool empty) ** True)%I with "[H]" as "H".
      { unfold stock_watch_table_pointer. rewrite -eval_ptr_eq. iExact "H". }
      iDestruct "H" as "[$ _]". }
    unfold stock_watch_table_comparison. iApply wp_operand_binop; [reflexivity|].
    iApply eval2_intro. iSplit.
    - iApply (wp_indexed_buffer_read_on stock_propagation_tu ρ true stock_watch_table_class
        stock_watch_list_type "__begin_" with "[$HB HE HCmp HK]"); [reflexivity|exact Hthis|].
      iIntros "HB".
      iEval (unfold B, indexed_bufferR; rewrite _at_sep _at_offsetR) in "HB".
      iDestruct "HB" as "[HO HB]".
      iAssert (table |-> indexed_bufferR stock_watch_table_class stock_watch_list_type "__end_" qo qe finish)%I
        with "[HO HE]" as "HE".
      { unfold indexed_bufferR, E, stock_watch_table_endR. rewrite _at_sep _at_offsetR. iFrame. }
      iApply (wp_indexed_buffer_read_on stock_propagation_tu ρ true stock_watch_table_class
        stock_watch_list_type "__end_" with "[$HE HB HCmp HK]"); [reflexivity|exact Hthis|].
      iIntros "HE".
      iEval (unfold indexed_bufferR; rewrite _at_sep _at_offsetR) in "HE".
      iDestruct "HE" as "[HO HE]".
      iExists (Vbool empty). iSplitL "HCmp"; [iApply Hcompare; iFrame "HCmp #"|].
      iApply ("HK" with "[] [HO HB] HE").
      + iPureIntro. apply ft_nop_seq; apply ft_nop_id.
      + unfold B, indexed_bufferR. rewrite _at_sep _at_offsetR. iFrame.
    - iEval (unfold B, indexed_bufferR; rewrite _at_sep _at_offsetR) in "HB".
      iDestruct "HB" as "[HO HB]".
      iAssert (table |-> indexed_bufferR stock_watch_table_class stock_watch_list_type "__end_" qo qe finish)%I
        with "[HO HE]" as "HE".
      { unfold indexed_bufferR, E, stock_watch_table_endR. rewrite _at_sep _at_offsetR. iFrame. }
      iApply (wp_indexed_buffer_read_on stock_propagation_tu ρ true stock_watch_table_class
        stock_watch_list_type "__end_" with "[$HE HB HCmp HK]"); [reflexivity|exact Hthis|].
      iIntros "HE".
      iEval (unfold indexed_bufferR; rewrite _at_sep _at_offsetR) in "HE".
      iDestruct "HE" as "[HO HE]".
      iAssert B with "[HO HB]" as "HB".
      { unfold B, indexed_bufferR. rewrite _at_sep _at_offsetR. iFrame. }
      iApply (wp_indexed_buffer_read_on stock_propagation_tu ρ true stock_watch_table_class
        stock_watch_list_type "__begin_" with "[$HB HE HCmp HK]"); [reflexivity|exact Hthis|].
      iIntros "HB". iExists (Vbool empty). iSplitL "HCmp"; [iApply Hcompare; iFrame "HCmp #"|].
      iApply ("HK" with "[] HB HE"). iPureIntro. apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Theorem wp_stock_watch_table_empty (table begin finish : ptr) qo qb qe empty (Q : ptr -> epred) :
    let W := stock_watch_tableR table begin finish qo qb qe in
    ptr_comparable begin finish empty ** W **
    (Forall rp : ptr, W -* rp |-> primR Tbool 1$m (Vbool empty) -* Q rp)
    |-- wp_method stock_propagation_tu stock_watch_table_empty_ast [table] Q.
  Proof.
    intros W. iIntros "(HCmp & HW & HQ)".
    iApply wp_method_intro. unfold stock_watch_table_empty_ast, stock_watch_bool_method. cbn. iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [HCmp HW HQ]"); [iIntros (rt); iApply Kmeth_to_Kcleanup|].
    iApply (wp_block_return_bool _ _ _ _ _ empty (ptr_comparable begin finish empty ** W **
      (Forall rp : ptr, W -* rp |-> primR Tbool 1$m (Vbool empty) -* Q rp))%I
      with "[$HCmp $HW $HQ]"); [reflexivity|reflexivity|].
    intros Ke. iIntros "((HCmp & [HB HE] & HQ) & HK)".
    iApply (wp_stock_watch_table_compare with "[$HCmp $HB $HE HQ HK]"); [reflexivity|].
    iIntros (ft Hft) "HB HE". iApply ("HK" with "[%]"); [exact Hft|].
    iIntros (rp) "HR". iApply Kmeth_val_ret. iApply ("HQ" with "[$HB $HE] HR").
  Qed.
End WatchTable.

Section WatchCondition.
  Context `{Σ : cpp_logic} {σ : genv}.

  (* Both boolean calls borrow the receiver and consume their return slot. *)
  Local Lemma wp_stock_watch_bool_call ρ arrow fn m cls (receiver : Expr)
      (object : ptr) b (P Initial Final : mpred) K :
    arrow_aggregate_type arrow (decltype_of_expr receiver) = Some (Lvalue, QC, cls) ->
    stock_propagation_tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) = Tmember_func (Tconst (Tnamed cls))
      (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tbool []))) ->
    is_Some m.(m_body) ->
    (forall Ke, P ** (Initial -* Ke object FreeTemps.id)
      |-- read_arrow stock_propagation_tu ρ arrow receiver Ke) ->
    (forall Q, Initial **
      (Forall rp : ptr, Final -* rp |-> primR Tbool 1$m (Vbool b) -* Q rp)
      |-- wp_method stock_propagation_tu m [object] Q) ->
    denoteModule stock_propagation_tu ** P **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* Final -* K (Vbool b) ft)
    |-- wp_operand stock_propagation_tu ρ (stock_watch_bool_call arrow fn receiver) K.
  Proof.
    intros Hshape Hsym Htype [body Hbody] Hrecv Hmethod. iIntros "(#HM & HP & HK)".
    unfold stock_watch_bool_call. iApply wp_operand_member_call; [exact Hshape|].
    unfold wp_mcall.
    assert (Hver : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply (Hrecv with "[$HP HK]").
    iIntros "HI". unfold dispatch. iNext. unfold wp_mfptr.
    iDestruct (observe [| stock_propagation_tu ⊧ σ |] with "HM") as %Hmodel.
    iDestruct (denoteModule_denoteSymbol _ _ _ Hsym with "HM") as "#Hcode".
    iEval (unfold denoteSymbol; rewrite Hbody _at_as_Rep) in "Hcode".
    iDestruct (method_at_ok stock_propagation_tu Hmodel m (_global fn) with "Hcode") as "Hcall".
    iEval (rewrite Htype) in "Hcall".
    iApply "Hcall".
    iApply (Hmethod with "[$HI HK]").
    iIntros (rp) "HF HR". iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists (Vbool b).
    iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "HR". iFrame "HR".
    iApply ("HK" with "[] HF"). iPureIntro. apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Definition stock_watchingR (solver begin finish : ptr) qo qt qb qe :=
    (solver |-> structR stock_internal_class qo$m **
      stock_watch_tableR (stock_watch_table_address solver) begin finish qt qb qe)%I.

  Local Lemma wp_stock_watch_not_empty ρ (solver begin finish : ptr) qo qt qb qe empty K :
    _this ρ = solver ->
    let W := stock_watchingR solver begin finish qo qt qb qe in
    denoteModule stock_propagation_tu ** ptr_comparable begin finish empty ** W **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* W -* K (Vbool (negb empty)) ft)
    |-- wp_operand stock_propagation_tu ρ stock_watch_not_empty K.
  Proof.
    intros Hthis W. iIntros "(#HM & HCmp & HW & HK)".
    unfold stock_watch_not_empty. iApply wp_operand_unop.
    set (Receiver := stock_watch_table_address solver).
    set (O := (solver |-> structR stock_internal_class qo$m)%I).
    set (T := stock_watch_tableR Receiver begin finish qt qb qe).
    set (Initial := (ptr_comparable begin finish empty ** O ** T)%I).
    iApply (wp_stock_watch_bool_call ρ false stock_watch_table_empty_name stock_watch_table_empty_ast
      stock_watch_table_class _ Receiver empty Initial Initial W with "[$HM $HCmp $HW HK]");
      [reflexivity|exact stock_watch_table_empty_in_tu|reflexivity|eexists; reflexivity| | |].
    - intros Ke. iIntros "((HCmp & HO & HB & HE) & HK)".
      cbn [read_arrow]. iApply wp_glval_lval; [reflexivity|].
      unfold stock_watch_table_field, stock_assign_const_solver. iApply wp_lval_member; [reflexivity|].
      iDestruct (structR_reference_to with "[HB]") as "#HRef".
      { iEval (unfold indexed_bufferR; rewrite _at_sep _at_offsetR) in "HB".
        iDestruct "HB" as "[HB _]". iExact "HB". }
      iApply (wp_this_read_arrow stock_propagation_tu ρ stock_internal_class solver qo true
        with "[$HO HCmp HB HE HK]"); [exact Hthis|].
      iIntros "HO". cbn [read_decl erase_qualifiers].
      iSplitR; [iExact "HRef"|]. iApply ("HK" with "[$HCmp $HO $HB $HE]").
    - intros Q. iIntros "((HCmp & HO & HT) & HK)".
      iApply (wp_stock_watch_table_empty with "[$HCmp $HT HO HK]").
      iIntros (rp) "HT HR". iApply ("HK" with "[$HO $HT] HR").
    - iIntros (ft Hft) "HW".
      iExists (Vbool (negb empty)). iSplitR; [iPureIntro; apply eval_not_bool|].
      iApply ("HK" with "[%] HW"). exact Hft.
  Qed.

  Theorem wp_stock_watching (solver begin finish : ptr) qo qt qb qe empty (Q : ptr -> epred) :
    let W := stock_watchingR solver begin finish qo qt qb qe in
    denoteModule stock_propagation_tu ** ptr_comparable begin finish empty ** W **
    (Forall rp : ptr, W -* rp |-> primR Tbool 1$m (Vbool (negb empty)) -* Q rp)
    |-- wp_method stock_propagation_tu stock_watching_ast [solver] Q.
  Proof.
    intros W. iIntros "(#HM & HCmp & HW & HQ)".
    iApply wp_method_intro. unfold stock_watching_ast, stock_watch_bool_method. cbn. iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [HCmp HW HQ]"); [iIntros (rt); iApply Kmeth_to_Kcleanup|].
    iApply (wp_block_return_bool _ _ _ _ _ (negb empty) (denoteModule stock_propagation_tu ** ptr_comparable begin finish empty ** W **
      (Forall rp : ptr, W -* rp |-> primR Tbool 1$m (Vbool (negb empty)) -* Q rp))%I
      with "[$HM $HCmp $HW $HQ]"); [reflexivity|reflexivity|].
    intros Ke. iIntros "((#HM & HCmp & HW & HQ) & HK)".
    iApply (wp_stock_watch_not_empty with "[$HM $HCmp $HW HQ HK]"); [reflexivity|].
    iIntros (ft Hft) "HW". iApply ("HK" with "[%]"); [exact Hft|].
    iIntros (rp) "HR". iApply Kmeth_val_ret. iApply ("HQ" with "HW HR").
  Qed.

  Theorem wp_stock_assign_watching ρ (solver begin finish : ptr) qo qt qb qe empty K :
    _this ρ = solver ->
    let W := stock_watchingR solver begin finish qo qt qb qe in
    denoteModule stock_propagation_tu ** ptr_comparable begin finish empty ** W **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* W -* K (Vbool (negb empty)) ft)
    |-- wp_operand stock_propagation_tu ρ stock_assign_watching K.
  Proof.
    intros Hthis W. iIntros "(#HM & HCmp & HW & HK)".
    unfold stock_assign_watching.
    set (P := (denoteModule stock_propagation_tu ** ptr_comparable begin finish empty ** W)%I).
    iApply (wp_stock_watch_bool_call ρ true stock_watching_name stock_watching_ast
      stock_internal_class _ solver (negb empty) P P W with "[$HM $HCmp $HW $HK]");
      [reflexivity|exact stock_watching_in_tu|reflexivity|eexists; reflexivity| |].
    - intros Ke. iIntros "((#HM & HCmp & HO & HT) & HK)".
      cbn [read_arrow]. unfold stock_decision_this.
      iApply wp_operand_cast_noop. iApply wp_operand_this. rewrite Hthis.
      iDestruct (structR_reference_to with "HO") as "#Href".
      iDestruct (observe (valid_ptr solver) with "Href") as "#Hv".
      iDestruct (observe [| aligned_ptr_ty (Tnamed stock_internal_class) solver |] with "Href") as %Ha.
      iSplitR; [iExact "Hv"|]. iSplitR.
      { rewrite has_type_ptr'. iFrame "Hv". iPureIntro.
        apply (proj2 (aligned_ptr_ty_erase_qualifiers _ _)). exact Ha. }
      iSplitR; [rewrite reference_to_erase; iExact "Href"|].
      iApply ("HK" with "[$HM $HCmp $HO $HT]").
    - intros Q. iIntros "((#HM & HCmp & HW) & HK)".
      iApply (wp_stock_watching with "[$HM $HCmp $HW $HK]").
  Qed.
End WatchCondition.

Definition stock_assign_watch_body :=
  match nth_error stock_assign_body 26 with
  | Some (Sif None None _ (Sseq body) Sskip) => Sseq body
  | _ => Sskip
  end.

Lemma stock_assign_watching_in_tu :
  skipn 26 stock_assign_body =
    Sif None None stock_assign_watching stock_assign_watch_body Sskip :: skipn 27 stock_assign_body.
Proof. vm_compute. reflexivity. Qed.

Section AssignmentWatchDispatch.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_assign_watch_dispatch ρ (solver begin finish : ptr) qo qt qb qe empty
      (P : mpred) (K : Kpred) :
    _this ρ = solver ->
    let W := stock_watchingR solver begin finish qo qt qb qe in
    let Rest := wp_block stock_propagation_tu ρ (skipn 27 stock_assign_body) in
    (empty = false -> W ** P |-- wp stock_propagation_tu ρ stock_assign_watch_body (Kseq Rest K)) ->
    (empty = true -> W ** P |-- Rest K) ->
    denoteModule stock_propagation_tu ** ptr_comparable begin finish empty ** W ** P
    |-- wp_block stock_propagation_tu ρ (skipn 26 stock_assign_body) K.
  Proof.
    intros Hthis W Rest Hwatch Hskip. iIntros "(#HM & HCmp & HW & HP)".
    rewrite stock_assign_watching_in_tu.
    iApply (wp_block_if _ _ _ _ _ _ _ (negb empty)
      (denoteModule stock_propagation_tu ** ptr_comparable begin finish empty ** W ** P)%I (W ** P)%I).
    - intros Kc. iIntros "((#HM & HCmp & HW & HP) & HK)".
      iApply (wp_stock_assign_watching with "[$HM $HCmp $HW HP HK]"); [exact Hthis|].
      iIntros (ft Hft) "HW". iApply ("HK" with "[%] [$HW $HP]"). exact Hft.
    - intros. apply Hwatch. now destruct empty.
    - intros. apply wp_skip_seq, Hskip. now destruct empty.
    - iFrame "HM ∗".
  Qed.
End AssignmentWatchDispatch.

Section AssignmentWatchExtent.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_assign_watch_extent ρ (solver begin : ptr) qo qt qb qe (count : Z)
      (P : mpred) (K : Kpred) :
    _this ρ = solver -> size_of σ stock_watch_list_type = Some 24%N ->
    let finish := begin .[ stock_watch_list_type ! count ] in
    let W := stock_watchingR solver begin finish qo qt qb qe in
    let Rest := wp_block stock_propagation_tu ρ (skipn 27 stock_assign_body) in
    (count <> 0 -> W ** P |-- wp stock_propagation_tu ρ stock_assign_watch_body (Kseq Rest K)) ->
    (count = 0 -> W ** P |-- Rest K) ->
    denoteModule stock_propagation_tu ** W ** P
    |-- wp_block stock_propagation_tu ρ (skipn 26 stock_assign_body) K.
  Proof.
    intros Hthis Hsize finish W Rest Hwatch Hskip. iIntros "(#HM & HW & HP)".
    iAssert (valid_ptr begin) as "#HBvalid".
    { unfold W, stock_watchingR, stock_watch_tableR. iDestruct "HW" as "(_ & HB & _)".
      iEval (unfold indexed_bufferR; rewrite _at_sep _at_offsetR) in "HB".
      iDestruct "HB" as "[_ HB]".
      iDestruct (observe (has_type (Vptr begin) stock_watch_table_pointer) with "HB") as "#Htyped".
      iApply (has_type_ptr_valid with "Htyped"). }
    iAssert (valid_ptr finish) as "#HEvalid".
    { unfold W, stock_watchingR, stock_watch_tableR. iDestruct "HW" as "(_ & _ & HE)".
      iDestruct (observe (has_type (Vptr finish) stock_watch_table_pointer) with "HE") as "#Htyped".
      iApply (has_type_ptr_valid with "Htyped"). }
    iAssert (ptr_comparable begin finish (bool_decide ((0 : Z) = count))) with "[]" as "HCmp".
    { iApply (ptr_comparable_valid_idx stock_watch_list_type begin finish begin 24 0 count);
        [exact Hsize|lia| |reflexivity|by iFrame "#"].
      symmetry. apply offset_ptr_sub_0. eexists. exact Hsize. }
    iApply (wp_stock_assign_watch_dispatch ρ solver begin finish qo qt qb qe
      (bool_decide ((0 : Z) = count)) P K with "[$HM $HCmp $HW $HP]"); [exact Hthis| |].
    - intros Hneq. apply Hwatch. rewrite bool_decide_eq_false in Hneq. congruence.
    - intros Heq. apply Hskip. rewrite bool_decide_eq_true in Heq. congruence.
  Qed.
End AssignmentWatchExtent.

Definition stock_watch_list_length_read :=
  Ecast Cl2r (Emember true (Ethis (Tptr (Tconst stock_watch_list_type)))
    (field_name.Id "len") false Tulong).
Definition stock_watch_list_zero := Ecast (Cintegral Tulong) (Eint 0 Tint).
Definition stock_watch_list_comparison :=
  Ebinop Beq stock_watch_list_length_read stock_watch_list_zero Tbool.
Definition stock_watch_list_empty_name : obj_name :=
  Nscoped stock_watch_list_class (Nfunction function_qualifiers.Nc "empty" []).
Definition stock_watch_list_empty_ast :=
  stock_watch_bool_method stock_watch_list_class exception_spec.MayThrow stock_watch_list_comparison.

Lemma stock_watch_list_empty_in_tu :
  stock_propagation_tu.(symbols) !! stock_watch_list_empty_name =
  Some (Omethod stock_watch_list_empty_ast).
Proof. vm_compute. reflexivity. Qed.

Section WatchList.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_watch_list_lengthR (ws : ptr) qo ql count :=
    (ws |-> structR stock_watch_list_class qo$m **
     ws ,, @o_field σ (Field stock_watch_list_class (field_name.Id "len"))
       |-> primR Tulong ql$m (Vint count))%I.

  Local Lemma wp_stock_watch_list_length ρ (ws : ptr) qo ql count K :
    _this ρ = ws ->
    let L := stock_watch_list_lengthR ws qo ql count in
    L ** (L -* K (Vint count) FreeTemps.id)
    |-- wp_operand stock_propagation_tu ρ stock_watch_list_length_read K.
  Proof.
    intros Hthis L. iIntros "([HO HL] & HK)".
    unfold stock_watch_list_length_read. iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_propagation_tu ρ stock_watch_list_class ws qo true
      with "[$HO HL HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tulong _) with "HL") as "#HRef".
    iSplitR; [iExact "HRef"|]. iExists (Vint count). iSplit.
    - iExists (cQp.mk false ql). iFrame.
    - iApply ("HK" with "[$HO $HL]").
  Qed.

  Local Lemma wp_stock_watch_list_zero ρ K :
    K (Vint 0) FreeTemps.id |-- wp_operand stock_propagation_tu ρ stock_watch_list_zero K.
  Proof.
    iIntros "HK". unfold stock_watch_list_zero. iApply wp_operand_cast_integral.
    iApply (wp_op_int _ _ 0); [exact int_bound_0|].
    iExists (Vint 0). iSplitR; [|iExact "HK"].
    iPureIntro. unfold conv_int. split; [apply int_bound_has_type, int_bound_0|reflexivity].
  Qed.

  Theorem wp_stock_watch_list_empty (ws : ptr) qo ql count (Q : ptr -> epred) :
    has_type_prop (Vint count) Tulong ->
    let L := stock_watch_list_lengthR ws qo ql count in
    let empty := bool_decide (count = 0) in
    L ** (Forall rp : ptr, L -* rp |-> primR Tbool 1$m (Vbool empty) -* Q rp)
    |-- wp_method stock_propagation_tu stock_watch_list_empty_ast [ws] Q.
  Proof.
    intros Hcount L empty.
    set (Post := (Forall rp : ptr, L -* rp |-> primR Tbool 1$m (Vbool empty) -* Q rp)%I).
    iIntros "HP".
    iApply wp_method_intro. unfold stock_watch_list_empty_ast, stock_watch_bool_method. cbn. iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [HP]"); [iIntros (rt); iApply Kmeth_to_Kcleanup|].
    iApply (wp_block_return_bool _ _ _ _ _ empty (L ** Post)%I); [reflexivity|reflexivity| |iExact "HP"].
    intros Ke. iIntros "([HL HQ] & HK)".
    unfold stock_watch_list_comparison. iApply wp_operand_binop; [reflexivity|].
    iApply eval2_intro.
    assert (Hcompare : eval_binop_pure stock_propagation_tu Beq Tulong Tulong Tbool
      (Vint count) (Vint 0) (Vbool empty)).
    { apply eval_eq; [apply _|exact I|exact Hcount|].
      rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia. }
    assert (Hfinish : L ** Post **
      (Forall ft, [| ft_nop stock_propagation_tu ft |] -*
        (Forall rp : ptr, rp |-> primR Tbool 1$m (Vbool empty) -* Kmeth Q (ReturnVal rp)) -*
        Ke (Vbool empty) ft)
      |-- (Exists v, (eval_binop stock_propagation_tu Beq Tulong Tulong Tbool (Vint count) (Vint 0) v ** True)
        //\\ Ke v (FreeTemps.id >*> FreeTemps.id)%free)%I).
    { iIntros "(HL & HQ & HK)". iExists (Vbool empty). iSplit.
      - iSplit; [iLeft; done|done].
      - iApply ("HK" with "[]"); [iPureIntro; apply ft_nop_seq; apply ft_nop_id|].
        iIntros (rp) "HR". iApply Kmeth_val_ret. iApply ("HQ" with "HL HR"). }
    iSplit.
    - iApply (wp_stock_watch_list_length with "[$HL HQ HK]"); [reflexivity|].
      iIntros "HL". iApply wp_stock_watch_list_zero. iApply Hfinish. iFrame.
    - iApply wp_stock_watch_list_zero.
      iApply (wp_stock_watch_list_length with "[$HL HQ HK]"); [reflexivity|].
      iIntros "HL". iApply Hfinish. iFrame.
  Qed.
End WatchList.

Definition stock_watch_sign literal := if bool_decide (literal < 0) then 1 else 0.
Definition stock_watch_literal_index literal := stock_watch_sign literal + 2 * Z.abs literal.

Definition stock_watch_vidx_expr :=
  Emember_call true
    (inl (stock_vidx_name, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint])))
    (Ethis stock_assign_const_solver) [stock_read_local_int "lit"].
Definition stock_watch_sign_expr :=
  Ecast (Cintegral Tuint) (Ebinop Blt (stock_read_local_int "lit") (Eint 0 Tint) Tbool).
Definition stock_watch_magnitude_expr :=
  Ebinop Bmul (Eint 2 Tuint)
    (Eexplicit_cast cast_style.c Tuint
      (Ecast (Cnoop Tuint) (Ecast (Cintegral Tuint) stock_watch_vidx_expr))) Tuint.
Definition stock_vlit_expr := Ebinop Badd stock_watch_sign_expr stock_watch_magnitude_expr Tuint.
Definition stock_vlit_name : obj_name := "CaDiCaL::Internal::vlit(int) const"%cpp_name.
Definition stock_vlit_ast :=
  Build_Method Tuint stock_internal_class QC [("lit"%pstring, Tint)] CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq [Sreturn (Some stock_vlit_expr)]))).

Lemma stock_vlit_in_tu :
  stock_propagation_tu.(symbols) !! stock_vlit_name = Some (Omethod stock_vlit_ast).
Proof. vm_compute. reflexivity. Qed.

Lemma stock_watch_uint_type `{σ : genv} z :
  0 <= z < 4294967296 -> has_type_prop (Vint z) Tuint.
Proof. rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia. Qed.

Lemma stock_watch_literal_index_range literal :
  -2147483647 <= literal <= 2147483647 ->
  0 <= stock_watch_literal_index literal < 4294967296.
Proof.
  intros. unfold stock_watch_literal_index, stock_watch_sign.
  destruct (bool_decide (literal < 0)); lia.
Qed.

Section WatchLiteral.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_watch_int_call ρ callee fn m ret (receiver : Expr)
      (solver arg : ptr) qo literal result (P : mpred) K :
    _local ρ "lit" = arg ->
    arrow_aggregate_type true (decltype_of_expr receiver) = Some (Lvalue, QC, stock_internal_class) ->
    callee.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) = Tmember_func (Tconst (Tnamed stock_internal_class))
      (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite ret [Tint]))) ->
    is_Some m.(m_body) ->
    let call := Emember_call true
      (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite ret [Tint])))
      receiver [stock_read_local_int "lit"] in
    erase_qualifiers (type_of call) = ret ->
    q_const (qual_norm (fun quals _ => quals) (type_of call)) = false ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let L := (arg |-> primR Tint 1$m (Vint literal))%I in
    (forall Ke, O ** (O -* Ke solver FreeTemps.id)
      |-- read_arrow stock_propagation_tu ρ true receiver Ke) ->
    (forall (pa : ptr) (Q : ptr -> epred),
      O ** P ** pa |-> primR Tint 1$m (Vint literal) **
      (Forall rp : ptr, O -* P -* pa |-> primR Tint 1$m (Vint literal) -*
        rp |-> tptsto_fuzzyR ret 1$m (Vint result) -* Q rp)
      |-- wp_method callee m [solver; pa] Q) ->
    denoteModule callee ** O ** L ** P **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* O -* L -* P -* K (Vint result) ft)
    |-- wp_operand stock_propagation_tu ρ call K.
  Proof.
    intros Harg Hshape Hsym Htype [body Hbody] call Hret Hmutable O L Hrecv Hmethod.
    unfold call, stock_read_local_int in Hret, Hmutable.
    iIntros "(#HM & HO & HL & HP & HK)".
    unfold call, stock_read_local_int. iApply wp_operand_member_call; [exact Hshape|].
    unfold wp_mcall.
    assert (Hver : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply (Hrecv with "[$HO HL HP HK]").
    iIntros "HO" (pre post argument Hargs).
    destruct pre as [|e [|e' ?]]; inversion Hargs; subst post argument; simpl.
    iIntros (pa). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_op_local_int with "[$HL HO HP HK]"); [exact Harg|].
    iIntros "HL HA". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HA".
    unfold dispatch. iNext. unfold wp_mfptr. rewrite -Htype.
    iDestruct (observe [| callee ⊧ σ |] with "HM") as %Hmodel.
    iDestruct (denoteModule_denoteSymbol _ _ _ Hsym with "HM") as "#Hcode".
    iEval (unfold denoteSymbol; rewrite Hbody _at_as_Rep) in "Hcode".
    iDestruct (method_at_ok callee Hmodel m (_global fn) with "Hcode") as "Hcall".
    iApply "Hcall". iApply (Hmethod with "[$HO $HP $HA HL HK]").
    iIntros (rp) "HO HP HA HR".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_propagation_tu
        (zip_with (fun '(ty, _) p => (ty, p)) [(Tint, Ecast Cl2r (Evar "lit" Tint))] [pa])) =
      (FreeTemps.delete None Tint pa >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    iApply primR_destroy_val_int. iSplitL "HA"; [iExact "HA"|].
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists (Vint result). iSplitL "HR"; [rewrite Hret Hmutable; iExact "HR"|].
    iApply ("HK" with "[] HO HL HP").
    iPureIntro. rewrite -Hdestroy. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Local Lemma wp_stock_watch_vidx ρ (solver arg : ptr) qo literal K :
    _this ρ = solver -> _local ρ "lit" = arg ->
    -2147483647 <= literal <= 2147483647 ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let L := (arg |-> primR Tint 1$m (Vint literal))%I in
    denoteModule stock_caller_tu ** O ** L **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* O -* L -* K (Vint (Z.abs literal)) ft)
    |-- wp_operand stock_propagation_tu ρ stock_watch_vidx_expr K.
  Proof.
    intros Hthis Harg Hlit O L. iIntros "(#HM & HO & HL & HK)".
    unfold stock_watch_vidx_expr.
    iApply (wp_stock_watch_int_call ρ stock_caller_tu stock_vidx_name stock_vidx_ast Tint
      (Ethis stock_assign_const_solver) solver arg qo literal (Z.abs literal) True%I
      with "[$HM $HO $HL HK]"); [exact Harg|reflexivity|exact stock_vidx_in_tu|reflexivity|
        eexists; reflexivity|reflexivity|reflexivity| | |].
    - intros Ke. exact (wp_this_read_arrow stock_propagation_tu ρ stock_internal_class solver qo true Ke Hthis).
    - intros pa Q. iIntros "(HO & _ & HA & HK)".
      iApply (wp_stock_vidx with "[$HA HO HK]"); [exact Hlit|].
      iIntros (rp) "HA HR". iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "HR".
      iApply ("HK" with "HO [] HA HR"). done.
    - iSplitR; [done|]. iIntros (ft Hft) "HO HL _". iApply ("HK" with "[%] HO HL"). exact Hft.
  Qed.

  Local Lemma wp_stock_watch_sign ρ (arg : ptr) literal K :
    _local ρ "lit" = arg -> int_bound literal ->
    let L := (arg |-> primR Tint 1$m (Vint literal))%I in
    L ** (Forall ft, [| ft_nop stock_propagation_tu ft |] -* L -* K (Vint (stock_watch_sign literal)) ft)
    |-- wp_operand stock_propagation_tu ρ stock_watch_sign_expr K.
  Proof.
    intros Harg Hlit L. iIntros "[HL HK]".
    unfold stock_watch_sign_expr. iApply wp_operand_cast_integral.
    unfold stock_read_local_int. iApply wp_operand_binop; [reflexivity|].
    iApply eval2_intro.
    assert (Hcompare : eval_binop_pure stock_propagation_tu Blt Tint Tint Tbool
      (Vint literal) (Vint 0) (Vbool (bool_decide (literal < 0)))).
    { apply eval_lt; [apply _|exact I|apply int_bound_has_type, Hlit|apply int_bound_has_type, int_bound_0]. }
    assert (Hfinish : L **
      (Forall ft, [| ft_nop stock_propagation_tu ft |] -* L -* K (Vint (stock_watch_sign literal)) ft)
      |-- (Exists v, (eval_binop stock_propagation_tu Blt Tint Tint Tbool
          (Vint literal) (Vint 0) v ** True) //\\
        (Exists v', [| conv_int stock_propagation_tu Tbool Tuint v v' |] **
          K v' (FreeTemps.id >*> FreeTemps.id)%free))%I).
    { iIntros "[HL HK]". iExists (Vbool (bool_decide (literal < 0))). iSplit.
      - iSplit; [iLeft; done|done].
      - iExists (Vint (stock_watch_sign literal)). iSplitR.
        + iPureIntro. unfold conv_int, stock_watch_sign. cbn [representation_type].
          split.
          * rewrite has_type_prop_bool. eexists. reflexivity.
          * destruct (bool_decide (literal < 0)); reflexivity.
        + iApply ("HK" with "[] HL"). iPureIntro. apply ft_nop_seq; apply ft_nop_id. }
    iSplit.
    - iApply (wp_op_local_int with "[$HL HK]"); [exact Harg|].
      iIntros "HL". iApply (wp_op_int _ _ 0); [exact int_bound_0|]. iApply Hfinish. iFrame.
    - iApply (wp_op_int _ _ 0); [exact int_bound_0|].
      iApply (wp_op_local_int with "[$HL HK]"); [exact Harg|].
      iIntros "HL". iApply Hfinish. iFrame.
  Qed.

  Local Lemma wp_stock_watch_abs ρ (solver arg : ptr) qo literal K :
    _this ρ = solver -> _local ρ "lit" = arg -> -2147483647 <= literal <= 2147483647 ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let L := (arg |-> primR Tint 1$m (Vint literal))%I in
    denoteModule stock_caller_tu ** O ** L **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* O -* L -* K (Vint (Z.abs literal)) ft)
    |-- wp_operand stock_propagation_tu ρ
      (Eexplicit_cast cast_style.c Tuint
        (Ecast (Cnoop Tuint) (Ecast (Cintegral Tuint) stock_watch_vidx_expr))) K.
  Proof.
    intros Hthis Harg Hlit O L. iIntros "(#HM & HO & HL & HK)".
    iApply wp_operand_explicit_cast. iApply wp_operand_cast_noop. iApply wp_operand_cast_integral.
    iApply (wp_stock_watch_vidx with "[$HM $HO $HL HK]"); [exact Hthis|exact Harg|exact Hlit|].
    iIntros (ft Hft) "HO HL". iExists (Vint (Z.abs literal)). iSplitR.
    - iPureIntro. unfold conv_int. split; [apply int_bound_has_type; unfold int_bound; lia|].
      cbn [representation_type]. unfold to_unsigned. f_equal. symmetry. apply Z.mod_small. cbn. lia.
    - iSplitR; [rewrite has_type_nonptr //; iPureIntro; apply stock_watch_uint_type; lia|].
      iApply ("HK" with "[%] HO HL"). exact Hft.
  Qed.

  Local Lemma wp_stock_watch_magnitude ρ (solver arg : ptr) qo literal K :
    _this ρ = solver -> _local ρ "lit" = arg -> -2147483647 <= literal <= 2147483647 ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let L := (arg |-> primR Tint 1$m (Vint literal))%I in
    denoteModule stock_caller_tu ** O ** L **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* O -* L -* K (Vint (2 * Z.abs literal)) ft)
    |-- wp_operand stock_propagation_tu ρ stock_watch_magnitude_expr K.
  Proof.
    intros Hthis Harg Hlit O L. iIntros "(#HM & HO & HL & HK)".
    unfold stock_watch_magnitude_expr. iApply wp_operand_binop; [reflexivity|].
    iApply eval2_intro.
    assert (Hcompare : eval_binop_pure stock_propagation_tu Bmul Tuint Tuint Tuint
      (Vint 2) (Vint (Z.abs literal)) (Vint (2 * Z.abs literal))).
    { apply eval_mul; try (apply stock_watch_uint_type; lia).
      cbn [arith_as]. unfold trim. symmetry. apply Z.mod_small. cbn. lia. }
    iSplit.
    - iApply wp_operand_int. iSplit; [iPureIntro; apply stock_watch_uint_type; lia|].
      iApply (wp_stock_watch_abs with "[$HM $HO $HL HK]"); [exact Hthis|exact Harg|exact Hlit|].
      iIntros (ft Hft) "HO HL". iExists (Vint (2 * Z.abs literal)). iSplit.
      + iSplit; [iLeft; done|done].
      + iApply ("HK" with "[] HO HL"). iPureIntro. apply ft_nop_seq; [exact Hft|apply ft_nop_id].
    - iApply (wp_stock_watch_abs with "[$HM $HO $HL HK]"); [exact Hthis|exact Harg|exact Hlit|].
      iIntros (ft Hft) "HO HL". iApply wp_operand_int. iSplit; [iPureIntro; apply stock_watch_uint_type; lia|].
      iExists (Vint (2 * Z.abs literal)). iSplit.
      + iSplit; [iLeft; done|done].
      + iApply ("HK" with "[] HO HL"). iPureIntro. apply ft_nop_seq; [apply ft_nop_id|exact Hft].
  Qed.

  Local Lemma wp_stock_watch_vlit_expr ρ (solver arg : ptr) qo literal K :
    _this ρ = solver -> _local ρ "lit" = arg -> -2147483647 <= literal <= 2147483647 ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let L := (arg |-> primR Tint 1$m (Vint literal))%I in
    denoteModule stock_caller_tu ** O ** L **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* O -* L -* K (Vint (stock_watch_literal_index literal)) ft)
    |-- wp_operand stock_propagation_tu ρ stock_vlit_expr K.
  Proof.
    intros Hthis Harg Hlit O L. iIntros "(#HM & HO & HL & HK)".
    assert (Hs : 0 <= stock_watch_sign literal <= 1).
    { unfold stock_watch_sign. destruct (bool_decide (literal < 0)); lia. }
    assert (Hi := stock_watch_literal_index_range literal Hlit).
    assert (Ht : int_bound literal) by (unfold int_bound; lia).
    assert (Hsum : eval_binop_pure stock_propagation_tu Badd Tuint Tuint Tuint
      (Vint (stock_watch_sign literal)) (Vint (2 * Z.abs literal)) (Vint (stock_watch_literal_index literal))).
    { apply eval_add; try (apply stock_watch_uint_type; lia).
      unfold stock_watch_literal_index in *. cbn [arith_as]. unfold trim.
      symmetry. apply Z.mod_small. cbn. exact Hi. }
    unfold stock_vlit_expr. iApply wp_operand_binop; [reflexivity|]. iApply eval2_intro.
    iSplit.
    - iApply (wp_stock_watch_sign with "[$HL HO HK]"); [exact Harg|exact Ht|].
      iIntros (fs Hfs) "HL".
      iApply (wp_stock_watch_magnitude with "[$HM $HO $HL HK]"); [exact Hthis|exact Harg|exact Hlit|].
      iIntros (fa Hfa) "HO HL". iExists (Vint (stock_watch_literal_index literal)). iSplit.
      + iSplit; [iLeft; done|done].
      + iApply ("HK" with "[] HO HL"). iPureIntro. apply ft_nop_seq; assumption.
    - iApply (wp_stock_watch_magnitude with "[$HM $HO $HL HK]"); [exact Hthis|exact Harg|exact Hlit|].
      iIntros (fa Hfa) "HO HL".
      iApply (wp_stock_watch_sign with "[$HL HO HK]"); [exact Harg|exact Ht|].
      iIntros (fs Hfs) "HL". iExists (Vint (stock_watch_literal_index literal)). iSplit.
      + iSplit; [iLeft; done|done].
      + iApply ("HK" with "[] HO HL"). iPureIntro. apply ft_nop_seq; assumption.
  Qed.

  Theorem wp_stock_vlit (solver arg : ptr) qo literal (Q : ptr -> epred) :
    -2147483647 <= literal <= 2147483647 ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let L := (arg |-> primR Tint 1$m (Vint literal))%I in
    denoteModule stock_caller_tu ** O ** L **
    (Forall rp : ptr, O -* L -* rp |-> primR Tuint 1$m
      (Vint (stock_watch_literal_index literal)) -* Q rp)
    |-- wp_method stock_propagation_tu stock_vlit_ast [solver; arg] Q.
  Proof.
    intros Hlit O L. iIntros "(#HM & HO & HL & HQ)".
    iApply wp_method_intro. unfold stock_vlit_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    iApply (wp_stock_watch_vlit_expr with "[$HM $HO $HL HQ]"); [reflexivity|reflexivity|exact Hlit|].
    iIntros (ft Hft) "HO HL HR". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HR".
    iApply Hft. iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. simpl. iNext. iApply ("HQ" with "HO HL HR").
  Qed.
End WatchLiteral.

Definition stock_watches_name : obj_name := "CaDiCaL::Internal::watches(int)"%cpp_name.
Definition stock_watch_list_ref := Tref stock_watch_list_type.
Definition stock_watch_vlit_call :=
  Emember_call true
    (inl (stock_vlit_name, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tuint [Tint])))
    (Ecast (Cnoop stock_assign_const_solver) (Ethis (Tptr (Tnamed stock_internal_class))))
    [stock_read_local_int "lit"].
Definition stock_watch_unsigned_index := Ecast (Cintegral Tulong) stock_watch_vlit_call.
Definition stock_watch_table_subscript :=
  Eoperator_call OOSubscript
    (operator_impl.MFunc stock_watch_table_index_name Direct
      (Tfunction (@FunctionType type CC_C Ar_Definite stock_watch_list_ref [Tulong])))
    [stock_watch_table_field (Ethis (Tptr (Tnamed stock_internal_class))); stock_watch_unsigned_index].
Definition stock_watches_ast :=
  Build_Method stock_watch_list_ref stock_internal_class QM [("lit"%pstring, Tint)]
    CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq [Sreturn (Some stock_watch_table_subscript)]))).

Lemma stock_watches_in_tu :
  stock_propagation_tu.(symbols) !! stock_watches_name = Some (Omethod stock_watches_ast).
Proof. vm_compute. reflexivity. Qed.

Section WatchTableLookup.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_watch_vlit_call ρ (solver arg : ptr) qo literal K :
    _this ρ = solver -> _local ρ "lit" = arg ->
    -2147483647 <= literal <= 2147483647 ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let L := (arg |-> primR Tint 1$m (Vint literal))%I in
    denoteModule stock_caller_tu ** denoteModule stock_propagation_tu ** O ** L **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* O -* L -*
      K (Vint (stock_watch_literal_index literal)) ft)
    |-- wp_operand stock_propagation_tu ρ stock_watch_vlit_call K.
  Proof.
    intros Hthis Harg Hlit O L. iIntros "(#HB & #HM & HO & HL & HK)".
    unfold stock_watch_vlit_call.
    iApply (wp_stock_watch_int_call ρ stock_propagation_tu stock_vlit_name stock_vlit_ast Tuint
      _ solver arg qo literal (stock_watch_literal_index literal) (denoteModule stock_caller_tu)
      with "[$HM $HO $HL $HB HK]"); [exact Harg|reflexivity|exact stock_vlit_in_tu|reflexivity|
        eexists; reflexivity|reflexivity|reflexivity| | |].
    - intros Ke. iIntros "[HO HK]". cbn [read_arrow].
      iApply wp_operand_cast_noop. iApply wp_operand_this. rewrite Hthis.
      iDestruct (structR_reference_to with "HO") as "#Href".
      iDestruct (observe (valid_ptr solver) with "Href") as "#Hv".
      iDestruct (observe [| aligned_ptr_ty (Tnamed stock_internal_class) solver |] with "Href") as %Ha.
      iSplitR; [iExact "Hv"|]. iSplitR.
      { rewrite has_type_ptr'. iFrame "Hv". iPureIntro.
        apply (proj2 (aligned_ptr_ty_erase_qualifiers _ _)). exact Ha. }
      iSplitR; [rewrite reference_to_erase; iExact "Href"|].
      iApply ("HK" with "HO").
    - intros pa Q. iIntros "(HO & #HB & HA & HK)".
      iApply (wp_stock_vlit with "[$HB $HO $HA HK]"); [exact Hlit|].
      iIntros (rp) "HO HA HR". iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "HR".
      iApply ("HK" with "HO HB HA HR").
    - iIntros (ft Hft) "HO HL _". iApply ("HK" with "[%] HO HL"). exact Hft.
  Qed.

  Local Lemma wp_stock_watch_unsigned_index ρ (solver plit : ptr) qo literal K :
    _this ρ = solver -> _local ρ "lit" = plit -> -2147483647 <= literal <= 2147483647 ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    denoteModule stock_caller_tu ** denoteModule stock_propagation_tu ** O ** I **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* O -* I -*
      K (Vint (stock_watch_literal_index literal)) ft)
    |-- wp_operand stock_propagation_tu ρ stock_watch_unsigned_index K.
  Proof.
    intros Hthis Hlit Hbounds O I. iIntros "(#HB & #HM & HO & HI & HK)".
    unfold stock_watch_unsigned_index. iApply wp_operand_cast_integral.
    iApply (wp_stock_watch_vlit_call with "[$HB $HM $HO $HI HK]"); [exact Hthis|exact Hlit|exact Hbounds|].
    iIntros (ft Hft) "HO HI". iExists (Vint (stock_watch_literal_index literal)). iSplitR.
    - iPureIntro. unfold conv_int. split.
      + apply stock_watch_uint_type, stock_watch_literal_index_range, Hbounds.
      + cbn [representation_type]. unfold to_unsigned. f_equal. symmetry. apply Z.mod_small.
        cbn. pose proof (stock_watch_literal_index_range literal Hbounds). lia.
    - iApply ("HK" with "[%] HO HI"); exact Hft.
  Qed.

  Local Lemma wp_stock_watch_table_subscript ρ (solver plit buffer finish : ptr) qo qt qb qe literal K :
    _this ρ = solver -> _local ρ "lit" = plit -> -2147483647 <= literal <= 2147483647 ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    let T := stock_watch_tableR (stock_watch_table_address solver) buffer finish qt qb qe in
    let slot := buffer .[ stock_watch_list_type ! stock_watch_literal_index literal ] in
    denoteModule stock_caller_tu ** denoteModule stock_propagation_tu ** O ** I ** T **
    reference_to stock_watch_list_type slot **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* O -* I -* T -* K slot ft)
    |-- wp_lval stock_propagation_tu ρ stock_watch_table_subscript K.
  Proof.
    intros Hthis Hlit Hbounds O I T slot.
    iIntros "(#HB & #HM & HO & HI & HT & #Hslot & HK)".
    iAssert (reference_to (Tnamed stock_watch_table_class) (stock_watch_table_address solver))%I
      with "[HT]" as "#Htable".
    { unfold T, stock_watch_tableR. iDestruct "HT" as "[HT _]".
      unfold indexed_bufferR. rewrite _at_sep.
      iDestruct "HT" as "[HT _]". iApply (structR_reference_to with "HT"). }
    unfold stock_watch_table_subscript. iApply wp_lval_operator_call. unfold wp_operator_call.
    assert (Hversion : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hversion. iIntros "_". unfold wp_mcall. iIntros "_".
    unfold wp_args. cbn. unfold WPE.Mseq. cbn [read_arrow].
    iApply wp_glval_lval; [reflexivity|].
    unfold stock_watch_table_field. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_propagation_tu ρ stock_internal_class solver qo false
      with "[$HO HI HT HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers]. iSplitR; [iExact "Htable"|].
    iIntros (pre post e Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post e; simpl.
    iIntros (arg). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_watch_unsigned_index with "[$HB $HM $HO $HI HT HK]");
      [exact Hthis|exact Hlit|exact Hbounds|].
    iIntros (ft Hft) "HO HI Harg". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
    unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_propagation_tu stock_watch_table_index_name stock_watch_table_index_ast
      stock_watch_table_class stock_watch_list_ref [Tulong] [stock_watch_table_address solver; arg]
      with "[$HM HT Harg HO HI HK]");
      [exact stock_watch_table_index_in_tu|reflexivity|eexists; reflexivity|].
    iDestruct "HT" as "[HT Hend]".
    iApply (wp_stock_watch_table_index (stock_watch_table_address solver) buffer arg qt qb 1
      (stock_watch_literal_index literal) with "[$HT $Harg $Hslot HO HI Hend HK]").
    iIntros (rp) "HT Harg Hret".
    assert (Hdestroy : FreeTemps.seqs_rev (early_destroy stock_propagation_tu
      (zip_with (fun '(ty, _) p => (ty, p)) [(Tulong, stock_watch_unsigned_index)] [arg])) =
      (FreeTemps.delete None Tulong arg >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Harg". iFrame "Harg".
    iApply interp_intro_id. iExists slot. iFrame "Hret".
    iApply ("HK" with "[] HO HI [$HT $Hend]").
    iPureIntro. repeat apply ft_nop_seq; first [exact Hft|apply ft_nop_id].
  Qed.

  Theorem wp_stock_watches (solver plit buffer finish : ptr) qo qt qb qe literal (Q : ptr -> epred) :
    -2147483647 <= literal <= 2147483647 ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    let T := stock_watch_tableR (stock_watch_table_address solver) buffer finish qt qb qe in
    let slot := buffer .[ stock_watch_list_type ! stock_watch_literal_index literal ] in
    denoteModule stock_caller_tu ** denoteModule stock_propagation_tu ** O ** I ** T **
    reference_to stock_watch_list_type slot **
    (Forall rp : ptr, O -* I -* T -* rp |-> primR stock_watch_list_ref 1$m (Vref slot) -* Q rp)
    |-- wp_method stock_propagation_tu stock_watches_ast [solver; plit] Q.
  Proof.
    intros Hbounds O I T slot. iIntros "(#HB & #HM & HO & HI & HT & #Hslot & HQ)".
    iApply wp_method_intro. unfold stock_watches_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro. cbn [qual_norm]. iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_watch_table_subscript with "[$HB $HM $HO $HI $HT $Hslot HQ]");
      [reflexivity|reflexivity|exact Hbounds|].
    iIntros (ft Hft) "HO HI HT Hret". iApply Hft. iNext.
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. simpl. iNext. iApply ("HQ" with "HO HI HT Hret").
  Qed.
End WatchTableLookup.

Definition stock_assign_watch_literal := Eunop Uminus (stock_read_local_int "lit") Tint.
Definition stock_assign_watch_call :=
  Emember_call true
    (inl (stock_watches_name, Direct,
      Tfunction (@FunctionType type CC_C Ar_Definite stock_watch_list_ref [Tint])))
    (Ethis (Tptr (Tnamed stock_internal_class))) [stock_assign_watch_literal].
Definition stock_assign_watch_ref := Tref (Tconst stock_watch_list_type).
Definition stock_assign_watch_decl := Sdecl [Dvar "ws" stock_assign_watch_ref
  (Some (Ecast (Cnoop stock_assign_watch_ref) stock_assign_watch_call))].
Definition stock_assign_watch_tail :=
  match stock_assign_watch_body with
  | Sseq (_ :: tail) => tail
  | _ => []
  end.

Lemma stock_assign_watch_decl_in_tu :
  stock_assign_watch_body = Sseq (stock_assign_watch_decl :: stock_assign_watch_tail).
Proof. vm_compute. reflexivity. Qed.

Section AssignmentWatchBinding.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_assign_watch_call ρ (solver plit buffer finish : ptr) qo qt qb qe literal K :
    _this ρ = solver -> _local ρ "lit" = plit -> -2147483647 <= literal <= 2147483647 ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    let T := stock_watch_tableR (stock_watch_table_address solver) buffer finish qt qb qe in
    let slot := buffer .[ stock_watch_list_type ! stock_watch_literal_index (-literal) ] in
    denoteModule stock_caller_tu ** denoteModule stock_propagation_tu ** O ** I ** T **
    reference_to stock_watch_list_type slot **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* O -* I -* T -* K slot ft)
    |-- wp_lval stock_propagation_tu ρ stock_assign_watch_call K.
  Proof.
    intros Hthis Hlit Hbounds O I T slot.
    iIntros "(#HB & #HM & HO & HI & HT & #Hslot & HK)".
    unfold stock_assign_watch_call. iApply wp_lval_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hversion : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hversion. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply (wp_this_read_arrow stock_propagation_tu ρ stock_internal_class solver qo false
      with "[$HO HI HT HK]"); [exact Hthis|].
    iIntros "HO" (pre post e Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post e; simpl.
    iIntros (arg). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    unfold stock_assign_watch_literal.
    iApply (wp_op_neg_int _ _ _ literal FreeTemps.id I I with "[$HI HO HT HK]");
      [reflexivity|unfold int_bound; lia|unfold int_bound; lia| |].
    { intros Ke. apply wp_op_local_int, Hlit. }
    iIntros "HI Harg". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
    unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_propagation_tu stock_watches_name stock_watches_ast
      stock_internal_class stock_watch_list_ref [Tint] [solver; arg] with "[$HM HO HI HT Harg HK]");
      [exact stock_watches_in_tu|reflexivity|eexists; reflexivity|].
    iApply (wp_stock_watches solver arg buffer finish qo qt qb qe (-literal)
      with "[$HB $HM $HO $HT $Harg $Hslot HI HK]"); [lia|].
    iIntros (rp) "HO Harg HT Hret".
    assert (Hdestroy : FreeTemps.seqs_rev (early_destroy stock_propagation_tu
      (zip_with (fun '(ty, _) p => (ty, p)) [(Tint, stock_assign_watch_literal)] [arg])) =
      (FreeTemps.delete None Tint arg >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    iApply primR_destroy_val_int. iFrame "Harg".
    iApply interp_intro_id. iExists slot. iFrame "Hret".
    iApply ("HK" with "[] HO HI HT").
    iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Theorem wp_stock_assign_watch_bind ρ (solver plit buffer finish : ptr) qo qt qb qe qw literal count
      (P : mpred) (K : Kpred) :
    _this ρ = solver -> _local ρ "lit" = plit -> -2147483647 <= literal <= 2147483647 ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    let T := stock_watch_tableR (stock_watch_table_address solver) buffer finish qt qb qe in
    let slot := buffer .[ stock_watch_list_type ! stock_watch_literal_index (-literal) ] in
    let W := stock_watch_list_lengthR slot qw 1 count in
    denoteModule stock_caller_tu ** denoteModule stock_propagation_tu ** O ** I ** T ** W ** P **
    (Forall ref : ptr, O -* I -* T -* W -* P -* ref |-> primR stock_watch_list_ref 1$m (Vref slot) -*
      wp_block stock_propagation_tu (Rbind "ws" ref ρ) stock_assign_watch_tail
        (Kfree stock_propagation_tu
          (FreeTemps.id >*> FreeTemps.delete (Some "ws"%pstring) stock_assign_watch_ref ref)%free K))
    |-- wp stock_propagation_tu ρ stock_assign_watch_body K.
  Proof.
    intros Hthis Hlit Hbounds O I T slot W.
    iIntros "(#HB & #HM & HO & HI & HT & HW & HP & HK)".
    iAssert (reference_to stock_watch_list_type slot) with "[HW]" as "#Hslot".
    { unfold W, stock_watch_list_lengthR. iDestruct "HW" as "[HW _]".
      iApply (structR_reference_to with "HW"). }
    rewrite stock_assign_watch_decl_in_tu. iApply wp_seq.
    rewrite wp_block_unfold. unfold stock_assign_watch_decl. rewrite wp_decls_eq /=.
    iModIntro. iNext. iIntros (ref).
    cbn [qual_norm]. iApply wp_initialize_unqualified_intro.
    iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_cast_noop. iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_assign_watch_call with "[$HB $HM $HO $HI $HT $Hslot HW HP HK]");
      [exact Hthis|exact Hlit|exact Hbounds|].
    iIntros (ft Hft) "HO HI HT". iSplitR; [rewrite (reference_to_erase (Tconst stock_watch_list_type)); iExact "Hslot"|].
    iIntros "HRef". iApply Hft. do 2 iModIntro. iNext. iModIntro.
    iApply ("HK" with "HO HI HT HW HP HRef").
  Qed.
End AssignmentWatchBinding.

Definition stock_assign_ws_expr := Evar "ws" stock_assign_watch_ref.
Definition stock_assign_ws_test := Eunop Unot
  (stock_watch_bool_call false stock_watch_list_empty_name stock_assign_ws_expr) Tbool.
Definition stock_assign_first_watch_body :=
  match stock_assign_watch_tail with
  | Sif None None _ body Sskip :: _ => body
  | _ => Sskip
  end.

Lemma stock_assign_ws_test_in_tu :
  stock_assign_watch_tail =
    [Sif None None stock_assign_ws_test stock_assign_first_watch_body Sskip].
Proof. vm_compute. reflexivity. Qed.

Section AssignmentListDispatch.
  Context `{Σ : cpp_logic} {σ : genv}.
  Local Lemma wp_stock_assign_ws_receiver ρ (ref ws : ptr) K :
    _local ρ "ws" = ref ->
    let R := (ref |-> primR stock_watch_list_ref 1$m (Vref ws))%I in
    R ** (R -* K ws FreeTemps.id)
    |-- wp_lval stock_propagation_tu ρ stock_assign_ws_expr K.
  Proof.
    intros Href R. iIntros "[HR HK]".
    unfold stock_assign_ws_expr. iApply wp_lval_var. rewrite Href.
    cbn [read_decl erase_qualifiers]. iExists ws. iSplit.
    { iExists (cQp.mk false 1). iFrame "HR". }
    iApply ("HK" with "HR").
  Qed.

  Local Lemma wp_stock_assign_ws_test ρ (ref ws : ptr) qo ql count K :
    _local ρ "ws" = ref -> has_type_prop (Vint count) Tulong ->
    let R := (ref |-> primR stock_watch_list_ref 1$m (Vref ws))%I in
    let L := stock_watch_list_lengthR ws qo ql count in
    denoteModule stock_propagation_tu ** R ** L **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* R -* L -*
      K (Vbool (negb (bool_decide (count = 0)))) ft)
    |-- wp_operand stock_propagation_tu ρ stock_assign_ws_test K.
  Proof.
    intros Href Hcount R L. iIntros "(#HM & HR & HL & HK)".
    unfold stock_assign_ws_test. iApply wp_operand_unop.
    iApply (wp_stock_watch_bool_call ρ false stock_watch_list_empty_name stock_watch_list_empty_ast
      stock_watch_list_class stock_assign_ws_expr ws (bool_decide (count = 0))
      (R ** L)%I (R ** L)%I (R ** L)%I with "[$HM $HR $HL HK]");
      [reflexivity|exact stock_watch_list_empty_in_tu|reflexivity|eexists; reflexivity| | |].
    - intros Ke. iIntros "([HR HL] & HK)".
      cbn [read_arrow]. iApply wp_glval_lval; [reflexivity|].
      iApply (wp_stock_assign_ws_receiver with "[$HR HL HK]"); [exact Href|].
      iIntros "HR". iApply ("HK" with "[$HR $HL]").
    - intros Q. iIntros "([HR HL] & HK)".
      iApply (wp_stock_watch_list_empty with "[$HL HR HK]"); [exact Hcount|].
      iIntros (rp) "HL Hret". iApply ("HK" with "[$HR $HL] Hret").
    - iIntros (ft Hft) "[HR HL]".
      iExists (Vbool (negb (bool_decide (count = 0)))).
      iSplitR; [iPureIntro; apply eval_not_bool|].
      iApply ("HK" with "[%] HR HL"). exact Hft.
  Qed.

  Theorem wp_stock_assign_ws_dispatch ρ (ref ws : ptr) qo ql count (P : mpred) (K : Kpred) :
    _local ρ "ws" = ref -> has_type_prop (Vint count) Tulong ->
    let R := (ref |-> primR stock_watch_list_ref 1$m (Vref ws))%I in
    let L := stock_watch_list_lengthR ws qo ql count in
    let Rest := wp_block stock_propagation_tu ρ [] in
    (count <> 0 -> R ** L ** P |-- wp stock_propagation_tu ρ stock_assign_first_watch_body (Kseq Rest K)) ->
    (count = 0 -> R ** L ** P |-- K Normal) ->
    denoteModule stock_propagation_tu ** R ** L ** P
    |-- wp_block stock_propagation_tu ρ stock_assign_watch_tail K.
  Proof.
    intros Href Hcount R L Rest Hwatch Hskip. iIntros "(#HM & HR & HL & HP)".
    rewrite stock_assign_ws_test_in_tu.
    iApply (wp_block_if _ _ _ _ _ _ _ (negb (bool_decide (count = 0)))
      (denoteModule stock_propagation_tu ** R ** L ** P)%I (R ** L ** P)%I).
    - intros Ke. iIntros "((#HM & HR & HL & HP) & HK)".
      iApply (wp_stock_assign_ws_test with "[$HM $HR $HL HP HK]"); [exact Href|exact Hcount|].
      iIntros (ft Hft) "HR HL". iApply ("HK" with "[%] [$HR $HL $HP]"). exact Hft.
    - intros Hb. apply Hwatch. by apply negb_true_iff, bool_decide_eq_false in Hb.
    - intros Hb. iIntros "HP". iApply wp_skip_seq. iApply wp_block_nil. iApply Hskip; [|iExact "HP"].
      by apply negb_false_iff, bool_decide_eq_true in Hb.
    - iFrame "HM ∗".
  Qed.
End AssignmentListDispatch.

Definition stock_watch_element_cref := Tref (Tconst stock_watch_type).
Definition stock_watch_list_index_name : obj_name :=
  Nscoped stock_watch_list_class (Nop function_qualifiers.Nc OOSubscript [Tulong]).
Definition stock_watch_list_subscript :=
  Esubscript (indexed_buffer_read_on true stock_watch_list_class stock_watch_type "buf")
    (Ecast Cl2r (Evar "i" Tulong)) stock_watch_type.
Definition stock_watch_list_index_ast :=
  Build_Method stock_watch_element_cref stock_watch_list_class QC [("i"%pstring, Tulong)]
    CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq [release_assert;
      Sreturn (Some (Ecast (Cnoop stock_watch_element_cref) stock_watch_list_subscript))]))).

Lemma stock_watch_list_index_in_tu :
  stock_propagation_tu.(symbols) !! stock_watch_list_index_name = Some (Omethod stock_watch_list_index_ast).
Proof. vm_compute. reflexivity. Qed.

Section ConstWatchIndex.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_watch_list_index (ws buffer arg : ptr) qo qb qi index (Q : ptr -> epred) :
    let B := (ws |-> indexed_bufferR stock_watch_list_class stock_watch_type "buf" qo qb buffer)%I in
    let I := (arg |-> primR Tulong qi$m (Vint index))%I in
    let slot := buffer .[ stock_watch_type ! index ] in
    B ** I ** reference_to stock_watch_type slot **
    (Forall rp : ptr, B -* I -* rp |-> primR (Tref stock_watch_type) 1$m (Vref slot) -* Q rp)
    |-- wp_method stock_propagation_tu stock_watch_list_index_ast [ws; arg] Q.
  Proof.
    intros B I slot. iIntros "(HB & HI & #Hslot & HQ)".
    iApply wp_method_intro. unfold stock_watch_list_index_ast. cbn. iNext. iApply wp_seq.
    iApply wp_stock_release_assert.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro. cbn [qual_norm].
    iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_cast_noop. iApply wp_glval_lval; [reflexivity|].
    unfold stock_watch_list_subscript.
    iApply (wp_lval_subscript _ _ _ true Prvalue _ stock_watch_type); [reflexivity|].
    iApply eval2_intro.
    iSplit.
    - unfold wp_ptr, wp_int.
      iApply (wp_indexed_buffer_read_on stock_propagation_tu _ true stock_watch_list_class stock_watch_type "buf"
        with "[$HB HI HQ]"); [reflexivity|reflexivity|].
      iIntros "HB". iExists buffer. iSplitR; [done|].
      iApply (wp_unsigned_index_arg stock_propagation_tu _ "i" with "[$HI HB HQ]");
        [reflexivity|].
      iIntros "HI". iExists index. iSplitR; [done|].
      iSplitR; [iExact "Hslot"|].
      iSplitR; [rewrite (reference_to_erase (Tconst stock_watch_type)); iExact "Hslot"|].
      iIntros "Hret".
      iApply (ft_nop_seq _ _ _ (ft_nop_id stock_propagation_tu) (ft_nop_id stock_propagation_tu)).
      iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
      iModIntro. simpl. iNext. iApply ("HQ" with "HB HI Hret").
    - unfold wp_ptr, wp_int.
      iApply (wp_unsigned_index_arg stock_propagation_tu _ "i" with "[$HI HB HQ]");
        [reflexivity|].
      iIntros "HI". iExists index. iSplitR; [done|].
      iApply (wp_indexed_buffer_read_on stock_propagation_tu _ true stock_watch_list_class stock_watch_type "buf"
        with "[$HB HI HQ]"); [reflexivity|reflexivity|].
      iIntros "HB". iExists buffer. iSplitR; [done|].
      iSplitR; [iExact "Hslot"|].
      iSplitR; [rewrite (reference_to_erase (Tconst stock_watch_type)); iExact "Hslot"|].
      iIntros "Hret".
      iApply (ft_nop_seq _ _ _ (ft_nop_id stock_propagation_tu) (ft_nop_id stock_propagation_tu)).
      iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
      iModIntro. simpl. iNext. iApply ("HQ" with "HB HI Hret").
  Qed.
End ConstWatchIndex.

Definition stock_assign_first_watch_slot :=
  Eoperator_call OOSubscript
    (operator_impl.MFunc stock_watch_list_index_name Direct
      (Tfunction (@FunctionType type CC_C Ar_Definite stock_watch_element_cref [Tulong])))
    [stock_assign_ws_expr; stock_watch_list_zero].
Definition stock_assign_first_watch_decl :=
  Sdecl [Dvar "w" stock_watch_element_cref (Some stock_assign_first_watch_slot)].
Definition stock_assign_prefetch_tail :=
  match stock_assign_first_watch_body with
  | Sseq (_ :: rest) => rest
  | _ => []
  end.

Lemma stock_assign_first_watch_decl_in_tu :
  stock_assign_first_watch_body = Sseq (stock_assign_first_watch_decl :: stock_assign_prefetch_tail).
Proof. vm_compute. reflexivity. Qed.

Section AssignmentFirstWatch.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_assign_first_watch_slot ρ (ref ws buffer : ptr) qo qb K :
    _local ρ "ws" = ref ->
    let R := (ref |-> primR stock_watch_list_ref 1$m (Vref ws))%I in
    let B := (ws |-> indexed_bufferR stock_watch_list_class stock_watch_type "buf" qo qb buffer)%I in
    let slot := buffer .[ stock_watch_type ! 0 ] in
    denoteModule stock_propagation_tu ** R ** B ** reference_to stock_watch_type slot **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* R -* B -* K slot ft)
    |-- wp_lval stock_propagation_tu ρ stock_assign_first_watch_slot K.
  Proof.
    intros Href R B slot. iIntros "(#HM & HR & HB & #Hslot & HK)".
    unfold stock_assign_first_watch_slot. iApply wp_lval_operator_call. unfold wp_operator_call.
    assert (Hversion : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hversion. iIntros "_". unfold wp_mcall. iIntros "_".
    unfold wp_args. cbn. unfold WPE.Mseq. cbn [read_arrow].
    iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_assign_ws_receiver with "[$HR HB HK]"); [exact Href|].
    iIntros "HR" (pre post e Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post e; simpl.
    iIntros (arg). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply wp_stock_watch_list_zero.
    iIntros "Harg". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
    unfold dispatch. iNext. unfold wp_mfptr.
    iDestruct (observe [| stock_propagation_tu ⊧ σ |] with "HM") as %Hmodel.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_watch_list_index_in_tu with "HM") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_watch_list_index_ast m_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (method_at_ok stock_propagation_tu Hmodel stock_watch_list_index_ast
      (_global stock_watch_list_index_name) with "Hcode") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_watch_list_index ws buffer arg qo qb 1 0 with "[$HB $Harg $Hslot HR HK]").
    iIntros (rp) "HB Harg Hret".
    assert (Hdestroy : FreeTemps.seqs_rev (early_destroy stock_propagation_tu
      (zip_with (fun '(ty, _) p => (ty, p)) [(Tulong, stock_watch_list_zero)] [arg])) =
      (FreeTemps.delete None Tulong arg >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Harg". iFrame "Harg".
    iApply interp_intro_id. iExists slot. iFrame "Hret".
    iApply ("HK" with "[] HR HB").
    iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Theorem wp_stock_assign_first_watch_bind ρ (ref ws buffer : ptr) qo qb
      (P : mpred) (K : Kpred) :
    _local ρ "ws" = ref ->
    let R := (ref |-> primR stock_watch_list_ref 1$m (Vref ws))%I in
    let B := (ws |-> indexed_bufferR stock_watch_list_class stock_watch_type "buf" qo qb buffer)%I in
    let slot := buffer .[ stock_watch_type ! 0 ] in
    denoteModule stock_propagation_tu ** R ** B ** reference_to stock_watch_type slot ** P **
    (Forall wref : ptr, R -* B -* P -* wref |-> primR (Tref stock_watch_type) 1$m (Vref slot) -*
      wp_block stock_propagation_tu (Rbind "w" wref ρ) stock_assign_prefetch_tail
        (Kfree stock_propagation_tu
          (FreeTemps.id >*> FreeTemps.delete (Some "w"%pstring) stock_watch_element_cref wref)%free K))
    |-- wp stock_propagation_tu ρ stock_assign_first_watch_body K.
  Proof.
    intros Href R B slot. iIntros "(#HM & HR & HB & #Hslot & HP & HK)".
    rewrite stock_assign_first_watch_decl_in_tu. iApply wp_seq.
    rewrite wp_block_unfold. unfold stock_assign_first_watch_decl. rewrite wp_decls_eq /=.
    iModIntro. iNext. iIntros (wref).
    cbn [qual_norm]. iApply wp_initialize_unqualified_intro.
    iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_assign_first_watch_slot with "[$HM $HR $HB $Hslot HP HK]"); [exact Href|].
    iIntros (ft Hft) "HR HB Hret". iApply Hft. do 2 iModIntro. iNext. iModIntro.
    iApply ("HK" with "HR HB HP Hret").
  Qed.
End AssignmentFirstWatch.

Section AssignmentFirstWatchDispatch.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_assign_first_watch_dispatch ρ (ref ws buffer : ptr) qo ql qb count
      (P : mpred) (K : Kpred) :
    _local ρ "ws" = ref -> has_type_prop (Vint count) Tulong ->
    let R := (ref |-> primR stock_watch_list_ref 1$m (Vref ws))%I in
    let L := stock_watch_list_lengthR ws qo ql count in
    let F := (ws ,, @o_field σ (Field stock_watch_list_class (field_name.Id "buf"))
      |-> primR (Tptr stock_watch_type) qb$m (Vptr buffer))%I in
    let slot := buffer .[ stock_watch_type ! 0 ] in
    let Slot := (if bool_decide (count = 0) then emp else reference_to stock_watch_type slot)%I in
    (count = 0 -> R ** L ** F ** P |-- K Normal) ->
    denoteModule stock_propagation_tu ** R ** L ** F ** Slot ** P **
    (Forall wref : ptr, R -* L -* F -* P -* wref |-> primR (Tref stock_watch_type) 1$m (Vref slot) -*
      wp_block stock_propagation_tu (Rbind "w" wref ρ) stock_assign_prefetch_tail
        (Kfree stock_propagation_tu
          (FreeTemps.id >*> FreeTemps.delete (Some "w"%pstring) stock_watch_element_cref wref)%free
          (Kseq (wp_block stock_propagation_tu ρ []) K)))
    |-- wp_block stock_propagation_tu ρ stock_assign_watch_tail K.
  Proof.
    intros Href Hcount R L F slot Slot Hempty.
    set (Tail := (Forall wref : ptr, R -* L -* F -* P -* wref |-> primR (Tref stock_watch_type) 1$m (Vref slot) -*
      wp_block stock_propagation_tu (Rbind "w" wref ρ) stock_assign_prefetch_tail
        (Kfree stock_propagation_tu
          (FreeTemps.id >*> FreeTemps.delete (Some "w"%pstring) stock_watch_element_cref wref)%free
          (Kseq (wp_block stock_propagation_tu ρ []) K)))%I).
    iIntros "(#HM & HR & HL & HF & HSlot & HP & HT)".
    iApply (wp_stock_assign_ws_dispatch ρ ref ws qo ql count
      (denoteModule stock_propagation_tu ** F ** Slot ** P ** Tail)%I K
      with "[$HM $HR $HL $HF $HSlot $HP $HT]"); [exact Href|exact Hcount| |].
    - intros Hnonempty. iIntros "(HR & HL & #HM & HF & HSlot & HP & HT)".
      iEval (unfold Slot; rewrite (bool_decide_false _ Hnonempty)) in "HSlot".
      iDestruct "HSlot" as "#HSlot".
      iEval (unfold L, stock_watch_list_lengthR) in "HL". iDestruct "HL" as "[HO HL]".
      set (B := (ws |-> indexed_bufferR stock_watch_list_class stock_watch_type "buf" qo qb buffer)%I).
      iAssert B with "[HO HF]" as "HB".
      { unfold B, indexed_bufferR. rewrite _at_sep _at_offsetR. iFrame. }
      let Len := constr:((ws ,, @o_field σ (Field stock_watch_list_class (field_name.Id "len"))
        |-> primR Tulong ql$m (Vint count))%I) in
      iApply (wp_stock_assign_first_watch_bind ρ ref ws buffer qo qb (Len ** P)%I
        with "[$HM $HR $HB $HSlot $HL $HP HT]"); [exact Href|].
      iIntros (wref) "HR HB [HL HP] Hw".
      iEval (unfold B, indexed_bufferR; rewrite _at_sep _at_offsetR) in "HB".
      iDestruct "HB" as "[HO HF]".
      iApply ("HT" with "HR [HO HL] HF HP Hw"). unfold L, stock_watch_list_lengthR. iFrame.
    - intros Hzero. iIntros "(HR & HL & _ & HF & _ & HP & _)".
      iApply Hempty; [exact Hzero|iFrame].
  Qed.
End AssignmentFirstWatchDispatch.

Definition stock_watch_prefetch_pointer := Tptr (Tconst Tvoid).
Definition stock_watch_prefetch_name := Nglobal (Nid "__builtin_prefetch").
Definition stock_watch_prefetch_type :=
  Tfunction (@FunctionType type CC_C Ar_Variadic Tvoid [stock_watch_prefetch_pointer]).
Definition stock_watch_prefetch_address :=
  Ecast (Cbitcast stock_watch_prefetch_pointer) (Eaddrof (Evar "w" stock_watch_element_cref)).
Definition stock_watch_prefetch_call :=
  Ecall (Ecast (Cbuiltin2fun (Tptr stock_watch_prefetch_type)) (Eglobal stock_watch_prefetch_name stock_watch_prefetch_type))
    [stock_watch_prefetch_address; Eint 0 Tint; Eint 1 Tint].

Lemma stock_watch_prefetch_call_in_tu :
  stock_assign_prefetch_tail = [Sexpr stock_watch_prefetch_call].
Proof. vm_compute. reflexivity. Qed.

Definition stock_watch_prefetch_ast :=
  Build_Func Tvoid [(localname.anon 0, stock_watch_prefetch_pointer)]
    CC_C Ar_Variadic exception_spec.NoThrow (Some (Builtin "__builtin_prefetch")).

Lemma stock_watch_prefetch_builtin_in_tu :
  stock_propagation_tu.(symbols) !! stock_watch_prefetch_name = Some (Ofunction stock_watch_prefetch_ast).
Proof. vm_compute. reflexivity. Qed.

Section StockPrefetchAddress.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_watch_prefetch_address ρ (wref slot : ptr) K :
    _local ρ "w" = wref ->
    let R := (wref |-> primR (Tref stock_watch_type) 1$m (Vref slot))%I in
    R ** reference_to stock_watch_type slot ** (R -* K (Vptr slot) FreeTemps.id)
    |-- wp_operand stock_propagation_tu ρ stock_watch_prefetch_address K.
  Proof.
    intros Href R. iIntros "(HR & #Hslot & HK)".
    unfold stock_watch_prefetch_address. iApply wp_operand_cast_bitcast.
    iApply wp_operand_addrof. iApply wp_lval_var. rewrite Href.
    cbn [read_decl erase_qualifiers]. iExists slot. iSplit.
    { iExists (cQp.mk false 1). iFrame "HR". }
    iSplitR.
    { unfold stock_watch_prefetch_pointer. rewrite has_type_ptr'.
      iDestruct (observe (valid_ptr slot) with "Hslot") as "#Hvalid".
      iFrame "Hvalid". iPureIntro.
      apply (proj2 (aligned_ptr_ty_erase_qualifiers _ _)).
      exists 1%N. split; [apply align_of_void|apply aligned_ptr_min]. }
    iApply ("HK" with "HR").
  Qed.
End StockPrefetchAddress.

Section WatchPrefetchCall.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_watch_prefetch_pack (z o : ptr) := [(Tint, z); (Tint, o)].

  Local Lemma stock_watch_prefetch_reader_rejects_pack pa pack (Q : list val -> epred) :
    read_args [stock_watch_prefetch_pointer] [pa; pack] Q |-- False.
  Proof.
    cbn [read_args].
    iIntros "(%v & [_ Herror])".
    iExact "Herror".
  Qed.

  Lemma stock_watch_prefetch_builtin_rejects_pack pa pack (Q : ptr -> epred) :
    wp_builtin_func "__builtin_prefetch" stock_watch_prefetch_type [pa; pack] Q
    |-- |={top}=> False.
  Proof.
    iIntros "H".
    iDestruct (wp_builtin_func_elim with "H") as ">H".
    iApply (stock_watch_prefetch_reader_rejects_pack with "H").
  Qed.

  Definition stock_watch_prefetch_argsR (pa z o pack slot : ptr) :=
    (pa |-> primR (Tptr Tvoid) 1$m (Vptr slot) **
     z |-> primR Tint 1$m (Vint 0) ** o |-> primR Tint 1$m (Vint 1) **
     pack |-> varargsR (stock_watch_prefetch_pack z o))%I.

  (* The builtin receives one fixed cell and the ABI pack for the two flags. *)
  Definition stock_watch_prefetch_contract (slot : ptr) : Prop :=
    forall pa z o pack (Q : ptr -> epred),
      stock_watch_prefetch_argsR pa z o pack slot **
      (Forall rp : ptr, stock_watch_prefetch_argsR pa z o pack slot -*
        rp |-> primR Tvoid 1$m Vvoid -* Q rp)
      |-- wp_fptr (normalize_type stock_watch_prefetch_type)
        (_global stock_watch_prefetch_name) [pa; pack] Q.

  Local Lemma wp_stock_watch_prefetch_args ρ (wref slot : ptr) K :
    _local ρ "w" = wref ->
    let R := (wref |-> primR (Tref stock_watch_type) 1$m (Vref slot))%I in
    let A p := (p |-> primR (Tptr Tvoid) 1$m (Vptr slot))%I in
    let Zarg p := (p |-> primR Tint 1$m (Vint 0))%I in
    let Oarg p := (p |-> primR Tint 1$m (Vint 1))%I in
    reference_to stock_watch_type slot ** R **
    (Forall (pa zp op : ptr) ft, [| ft_nop stock_propagation_tu ft |] -*
      R -* A pa -* Zarg zp -* Oarg op -* K [pa; zp; op] ft)
    |-- WPE.nd_seqs' 3
      [call.wp_arg stock_propagation_tu ρ stock_watch_prefetch_pointer stock_watch_prefetch_address;
       call.wp_arg stock_propagation_tu ρ Tint (Eint 0 Tint);
       call.wp_arg stock_propagation_tu ρ Tint (Eint 1 Tint)] K.
  Proof.
    intros Href R A Zarg Oarg. iIntros "(#Hslot & HR & HK)".
    set (P := (reference_to stock_watch_type slot ** R)%I).
    iApply (wp_stock_construct_three_args_in stock_propagation_tu _ _ _ P A Zarg Oarg
      with "[$Hslot $HR HK]").
    - intros Ka. iIntros "([#Hslot HR] & HK)" (pa).
      iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
      iApply (wp_stock_watch_prefetch_address with "[$HR $Hslot HK]"); [exact Href|].
      iIntros "HR HA". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HA".
      iApply ("HK" with "[] [$Hslot $HR] HA"). iPureIntro. apply ft_nop_id.
    - intros Ka. iIntros "([#Hslot HR] & HK)" (pz).
      iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
      iApply (wp_op_int _ _ 0); [exact int_bound_0|].
      iIntros "HA". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HA".
      iApply ("HK" with "[] [$Hslot $HR] HA"). iPureIntro. apply ft_nop_id.
    - intros Ka. iIntros "([#Hslot HR] & HK)" (po).
      iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
      iApply (wp_op_int _ _ 1); [exact int_bound_1|].
      iIntros "HA". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HA".
      iApply ("HK" with "[] [$Hslot $HR] HA"). iPureIntro. apply ft_nop_id.
    - iIntros (pa zp op ft Hft) "[_ HR] HA HZ HO".
      iApply ("HK" with "[%] HR HA HZ HO"). exact Hft.
  Qed.

  Theorem wp_stock_watch_prefetch_call ρ (wref slot : ptr) K :
    _local ρ "w" = wref -> stock_watch_prefetch_contract slot ->
    let R := (wref |-> primR (Tref stock_watch_type) 1$m (Vref slot))%I in
    reference_to stock_watch_prefetch_type (_global stock_watch_prefetch_name) **
    reference_to stock_watch_type slot ** R **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* R -* K Vvoid ft)
    |-- wp_operand stock_propagation_tu ρ stock_watch_prefetch_call K.
  Proof.
    intros Href Hbuiltin R. iIntros "(#Hfun & #Hslot & HR & HK)".
    unfold stock_watch_prefetch_call. iApply wp_operand_call. unfold wp_call.
    iIntros "_". unfold wp_args. cbn. rewrite (bool_decide_true _ eq_refl).
    change (evaluation_order.since_cpp17 lang_version.Cpp17) with true.
    unfold WPE.eval. cbn. unfold wp.WPE.Mbind at 1.
    iApply (@wp_operand_cast_builtin2fun_cpp _ _ _ _ stock_propagation_tu ρ CC_C Ar_Variadic Tvoid
      [stock_watch_prefetch_pointer] stock_watch_prefetch_name _). iApply wp_lval_global.
    cbn [read_decl]. iSplitR; [rewrite -(reference_to_erase stock_watch_prefetch_type); iExact "Hfun"|].
    iExists (_global stock_watch_prefetch_name). iSplitR; [done|].
    iApply (wp_stock_watch_prefetch_args with "[$Hslot $HR HK]"); [exact Href|].
    iIntros (pa zp op ft Hft) "HR HA HZ HO". iIntros (pack) "Hpack". iNext.
    iApply (Hbuiltin pa zp op pack with "[$HA $HZ $HO $Hpack HR HK]").
    iIntros (rp) "(HA & HZ & HO & Hpack) Hret".
    rewrite -!interp_intro_seq -!interp_intro_delete_va -!interp_intro_delete.
    iFrame "Hpack".
    iApply primR_destroy_val_int. iFrame "HO".
    iApply primR_destroy_val_int. iFrame "HZ".
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "HA". iFrame "HA".
    iApply interp_intro_id. rewrite operand_receive.unlock. iExists Vvoid.
    iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    iApply ("HK" with "[%] HR"). repeat apply ft_nop_seq; try exact Hft; apply ft_nop_id.
  Qed.

  Theorem wp_stock_watch_prefetch_statement ρ (wref slot : ptr) (P : mpred) (K : Kpred) :
    _local ρ "w" = wref -> stock_watch_prefetch_contract slot ->
    let R := (wref |-> primR (Tref stock_watch_type) 1$m (Vref slot))%I in
    reference_to stock_watch_prefetch_type (_global stock_watch_prefetch_name) **
    reference_to stock_watch_type slot ** R ** P ** (R -* P -* K Normal)
    |-- wp_block stock_propagation_tu ρ stock_assign_prefetch_tail K.
  Proof.
    intros Href Hcall R. iIntros "(#Hfun & #Hslot & HR & HP & HK)".
    rewrite stock_watch_prefetch_call_in_tu wp_block_unfold.
    iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of type_of is_value_type].
    iApply (wp_stock_watch_prefetch_call with "[$Hfun $Hslot $HR HP HK]"); [exact Href|exact Hcall|].
    iIntros (ft Hft) "HR". iApply Hft.
    iApply wp_block_fupd_mono. iApply wp_block_nil. iApply ("HK" with "HR HP").
  Qed.
End WatchPrefetchCall.

Section WatchPrefetchBranch.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_assign_prefetch_branch ρ (ref ws buffer : ptr) qo ql qb count
      (P : mpred) (K : Kpred) :
    _local ρ "ws" = ref -> has_type_prop (Vint count) Tulong ->
    let R := (ref |-> primR stock_watch_list_ref 1$m (Vref ws))%I in
    let L := stock_watch_list_lengthR ws qo ql count in
    let F := (ws ,, @o_field σ (Field stock_watch_list_class (field_name.Id "buf"))
      |-> primR (Tptr stock_watch_type) qb$m (Vptr buffer))%I in
    let slot := buffer .[ stock_watch_type ! 0 ] in
    let Call := (reference_to stock_watch_prefetch_type (_global stock_watch_prefetch_name) **
      reference_to stock_watch_type slot)%I in
    let Ready := (if bool_decide (count = 0) then emp else Call)%I in
    (count <> 0 -> stock_watch_prefetch_contract slot) ->
    denoteModule stock_propagation_tu ** R ** L ** F ** Ready ** P ** (R -* L -* F -* P -* K Normal)
    |-- wp_block stock_propagation_tu ρ stock_assign_watch_tail K.
  Proof.
    intros Href Hcount R L F slot Call Ready Hcontract.
    set (Post := (R -* L -* F -* P -* K Normal)%I).
    iIntros "(#HM & HR & HL & HF & HReady & HP & HK)".
    destruct (decide (count = 0)) as [Hzero|Hnonempty].
    - iApply (wp_stock_assign_ws_dispatch ρ ref ws qo ql count (F ** P ** Post)%I K
        with "[$HM $HR $HL $HF $HP $HK]"); [exact Href|exact Hcount| |].
      + intros Hnot. contradiction.
      + intros _. iIntros "(HR & HL & HF & HP & HK)". iApply ("HK" with "HR HL HF HP").
    - iEval (unfold Ready, Call; rewrite (bool_decide_false _ Hnonempty)) in "HReady".
      iDestruct "HReady" as "[#Hfun #Hslot]".
      iApply (wp_stock_assign_first_watch_dispatch ρ ref ws buffer qo ql qb count (Call ** P ** Post)%I K
        with "[$HM $HR $HL $HF $HP $HK]"); [exact Href|exact Hcount| |].
      + intros Hcontra. contradiction.
      + iSplitR.
        { rewrite (bool_decide_false _ Hnonempty). iExact "Hslot". }
        iSplitR; [unfold Call; iFrame "#"|].
        iIntros (wref) "HR HL HF [(#Hfn & #Hs) [HP HK]] Hw".
        iApply (wp_stock_watch_prefetch_statement (Rbind "w" wref ρ) wref slot (R ** L ** F ** P)%I _
          with "[$Hfn $Hs $Hw $HR $HL $HF $HP HK]");
          [reflexivity|exact (Hcontract Hnonempty)|].
        iIntros "Hw (HR & HL & HF & HP)". rewrite /Kfree /Kfree_inner /=.
        rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete.
        iApply anyR_destroy_val_ref; [reflexivity|].
        iEval (rewrite primR_anyR) in "Hw". iFrame "Hw".
        iApply wp_block_nil. iApply ("HK" with "HR HL HF HP").
  Qed.
End WatchPrefetchBranch.

Section AssignmentWatchPrefetchBody.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_assign_watch_prefetch_body ρ (solver plit table finish buffer : ptr)
      qo qt qb qe qw qbuf literal count (P : mpred) (K : Kpred) :
    _this ρ = solver -> _local ρ "lit" = plit -> -2147483647 <= literal <= 2147483647 ->
    has_type_prop (Vint count) Tulong ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    let T := stock_watch_tableR (stock_watch_table_address solver) table finish qt qb qe in
    let ws := table .[ stock_watch_list_type ! stock_watch_literal_index (-literal) ] in
    let L := stock_watch_list_lengthR ws qw 1 count in
    let F := (ws ,, @o_field σ (Field stock_watch_list_class (field_name.Id "buf"))
      |-> primR (Tptr stock_watch_type) qbuf$m (Vptr buffer))%I in
    let slot := buffer .[ stock_watch_type ! 0 ] in
    let Call := (reference_to stock_watch_prefetch_type (_global stock_watch_prefetch_name) **
      reference_to stock_watch_type slot)%I in
    let Ready := (if bool_decide (count = 0) then emp else Call)%I in
    (count <> 0 -> stock_watch_prefetch_contract slot) ->
    denoteModule stock_caller_tu ** denoteModule stock_propagation_tu ** O ** I ** T ** L ** F ** Ready ** P **
    (O -* I -* T -* L -* F -* P -* K Normal)
    |-- wp stock_propagation_tu ρ stock_assign_watch_body K.
  Proof.
    intros Hthis Hlit Hbounds Hcount O I T ws L F slot Call Ready Hcontract.
    set (Post := (O -* I -* T -* L -* F -* P -* K Normal)%I).
    iIntros "(#HB & #HM & HO & HI & HT & HL & HF & HReady & HP & HK)".
    iApply (wp_stock_assign_watch_bind ρ solver plit table finish qo qt qb qe qw literal count
      (F ** Ready ** P ** Post)%I K with "[$HB $HM $HO $HI $HT $HL $HF $HReady $HP $HK]");
      [exact Hthis|exact Hlit|exact Hbounds|].
    iIntros (ref) "HO HI HT HL (HF & HReady & HP & HK) HR".
    iApply (wp_stock_assign_prefetch_branch (Rbind "ws" ref ρ) ref ws buffer qw 1 qbuf count
      (O ** I ** T ** P)%I _ with "[$HM $HR $HL $HF $HReady $HO $HI $HT $HP HK]");
      [reflexivity|exact Hcount|exact Hcontract|].
    iIntros "HR HL HF (HO & HI & HT & HP)". rewrite /Kfree /Kfree_inner /=.
    rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete.
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (rewrite primR_anyR) in "HR". iFrame "HR".
    iApply ("HK" with "HO HI HT HL HF HP").
  Qed.
End AssignmentWatchPrefetchBody.

Section StockAssignmentWatchPrefix.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_assign_watch_prefix ρ (solver plit table buffer : ptr)
      qo qt qb qe qw qbuf literal table_count count (P : mpred) (K : Kpred) :
    _this ρ = solver -> _local ρ "lit" = plit -> -2147483647 <= literal <= 2147483647 ->
    size_of σ stock_watch_list_type = Some 24%N -> has_type_prop (Vint count) Tulong ->
    let finish := table .[ stock_watch_list_type ! table_count ] in
    let W := stock_watchingR solver table finish qo qt qb qe in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    let ws := table .[ stock_watch_list_type ! stock_watch_literal_index (-literal) ] in
    let L := stock_watch_list_lengthR ws qw 1 count in
    let F := (ws ,, @o_field σ (Field stock_watch_list_class (field_name.Id "buf"))
      |-> primR (Tptr stock_watch_type) qbuf$m (Vptr buffer))%I in
    let Lists := (if bool_decide (table_count = 0) then emp else L ** F)%I in
    let slot := buffer .[ stock_watch_type ! 0 ] in
    let Call := (reference_to stock_watch_prefetch_type (_global stock_watch_prefetch_name) **
      reference_to stock_watch_type slot)%I in
    let Ready := (if bool_decide (count = 0) then emp else Call)%I in
    let State := (if bool_decide (table_count = 0) then emp else Ready)%I in
    let Rest := wp_block stock_propagation_tu ρ (skipn 27 stock_assign_body) in
    (table_count <> 0 -> count <> 0 -> stock_watch_prefetch_contract slot) ->
    denoteModule stock_caller_tu ** denoteModule stock_propagation_tu ** W ** I ** Lists ** State ** P **
    (W -* I -* Lists -* P -* Rest K)
    |-- wp_block stock_propagation_tu ρ (skipn 26 stock_assign_body) K.
  Proof.
    intros Hthis Hlit Hbounds Hsize Hcount finish W I ws L F Lists slot Call Ready State Rest Hcontract.
    set (Post := (W -* I -* Lists -* P -* Rest K)%I).
    iIntros "(#HB & #HM & HW & HI & HLists & HState & HP & HK)".
    iApply (wp_stock_assign_watch_extent ρ solver table qo qt qb qe table_count
      (denoteModule stock_caller_tu ** denoteModule stock_propagation_tu ** I ** Lists ** State ** P ** Post)%I K
      with "[$HM $HW $HB $HI $HLists $HState $HP $HK]"); [exact Hthis|exact Hsize| |].
    - intros Htable. iIntros "([HO HT] & #HB & #HM & HI & HLists & HState & HP & HK)".
      iEval (unfold Lists; rewrite (bool_decide_false _ Htable)) in "HLists".
      iDestruct "HLists" as "[HL HF]".
      iEval (unfold State, Ready, Call; rewrite (bool_decide_false _ Htable)) in "HState".
      iApply (wp_stock_assign_watch_prefetch_body ρ solver plit table finish buffer qo qt qb qe qw qbuf literal count
        P (Kseq Rest K) with "[$HB $HM $HO $HI $HT $HL $HF $HState $HP HK]");
        [exact Hthis|exact Hlit|exact Hbounds|exact Hcount|apply Hcontract, Htable|].
      iIntros "HO HI HT HL HF HP". cbn [Kseq Kseq_inner].
      iApply ("HK" with "[$HO $HT] HI [HL HF] HP").
      unfold Lists. rewrite (bool_decide_false _ Htable). iFrame.
    - intros _. iIntros "(HW & _ & _ & HI & HLists & _ & HP & HK)".
      iApply ("HK" with "HW HI HLists HP").
  Qed.
End StockAssignmentWatchPrefix.
