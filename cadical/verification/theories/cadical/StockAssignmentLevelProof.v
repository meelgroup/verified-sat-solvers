From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From CaDiCaLVerif.cadical Require Import BrickTac StockQueueCallerProof VarWatchProof
  StockQueueSearchProof StockScoreHeapProof StockTrailDecisionProof StockUnitLearningProof StockPhaseChoiceProof
  StockTrailConstructProof StockTrailAnnotationProof StockWatchLookupProof StockLratClearProof.
From CaDiCaLVerif.ast Require Import cadical_stock_assignment_level_cpp.

Open Scope Z_scope.

(* Both fragments are extracted from propagate.cpp with the same release flags.
   The inclusion checks validate the declarations shared by the fragments. *)
Definition stock_reason_level_tu : translation_unit :=
  let stock := stock_propagation_tu in
  let reason := cadical_stock_assignment_level_cpp.source in
  {| symbols := fold_left (fun acc entry => <[entry.1 := entry.2]> acc)
       (namemap.NM.elements reason.(symbols)) stock.(symbols);
     types := fold_left (fun acc entry => <[entry.1 := entry.2]> acc)
       (namemap.NM.elements reason.(types)) stock.(types);
     namespace_aliases := stock.(namespace_aliases);
     initializer := stock.(initializer);
     asserts := stock.(asserts);
     abi := stock.(abi);
     msymbols := stock.(msymbols);
     mtypes := stock.(mtypes);
     maliases := stock.(maliases);
     minstances := stock.(minstances);
     dropped_symbols := stock.(dropped_symbols) |}.

Lemma stock_propagation_sub_reason : sub_module stock_propagation_tu stock_reason_level_tu.
Proof. apply sub_module_mismatch.sound. vm_compute. reflexivity. Qed.

Lemma stock_reason_ast_sub_reason : sub_module cadical_stock_assignment_level_cpp.source stock_reason_level_tu.
Proof. apply sub_module_mismatch.sound. vm_compute. reflexivity. Qed.
Definition stock_reason_clause_class : globname := "CaDiCaL::Clause"%cpp_name.
Definition stock_reason_level_name :=
  Nscoped stock_internal_class
    (Nfunction function_qualifiers.N "assignment_level" [Tint; Tptr (Tnamed stock_reason_clause_class)]).

Lemma stock_reason_level_lookup_in_combined :
  stock_reason_level_tu.(symbols) !! stock_reason_level_name =
    cadical_stock_assignment_level_cpp.source.(symbols) !! stock_reason_level_name.
Proof. vm_compute. reflexivity. Qed.

Definition stock_reason_level_read name := Ecast Cl2r (Evar name Tint).
Definition stock_reason_level_compare :=
  Ebinop Bgt (stock_reason_level_read "tmp") (stock_reason_level_read "res") Tbool.
Definition stock_reason_level_store :=
  Sexpr (Eassign (Evar "res" Tint) (stock_reason_level_read "tmp") Tint).
Definition stock_reason_level_update :=
  Sif None None stock_reason_level_compare stock_reason_level_store Sskip.

Definition stock_reason_level_scan_body : list Stmt :=
  match cadical_stock_assignment_level_cpp.source.(symbols) !! stock_reason_level_name with
  | Some (Omethod m) =>
    match m.(m_body) with
    | Some (UserDefined (Sseq [ _; _;
        Sseq [ _; _; _; Sfor _ _ _ _ (Sseq [ _; Sseq body ]) ]; _ ])) => body
    | _ => []
    end
  | _ => []
  end.

Lemma stock_reason_level_update_in_tu :
  nth_error stock_reason_level_scan_body 3 = Some stock_reason_level_update.
Proof. vm_compute. reflexivity. Qed.

Section ReasonLevelUpdate.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_reason_level_compare ρ (tmp res : ptr) candidate previous K :
    _local ρ "tmp" = tmp -> _local ρ "res" = res ->
    int_bound candidate -> int_bound previous ->
    let T := (tmp |-> primR Tint 1$m (Vint candidate))%I in
    let R := (res |-> primR Tint 1$m (Vint previous))%I in
    T ** R **
    (Forall ft, [| ft_nop stock_reason_level_tu ft |] -* T -* R -*
      K (Vbool (bool_decide (candidate > previous))) ft)
    |-- wp_operand stock_reason_level_tu ρ stock_reason_level_compare K.
  Proof.
    intros Htmp Hres Hcandidate Hprevious T R.
    assert (Hop : eval_binop_pure stock_reason_level_tu Bgt Tint Tint Tbool
      (Vint candidate) (Vint previous) (Vbool (bool_decide (candidate > previous)))).
    { eapply eval_gt; [typeclasses eauto|constructor|apply int_bound_has_type, Hcandidate|
       apply int_bound_has_type, Hprevious]. }
    iIntros "(HT & HR & HK)".
    unfold stock_reason_level_compare, stock_reason_level_read.
    iApply wp_operand_binop; [reflexivity|].
    iApply eval2_intro. iSplit.
    - iApply (wp_op_local_int with "[$HT HR HK]"); [exact Htmp|]. iIntros "HT".
      iApply (wp_op_local_int with "[$HR HT HK]"); [exact Hres|]. iIntros "HR".
      iExists (Vbool (bool_decide (candidate > previous))). iSplitR.
      + iSplitR; [iLeft; iPureIntro; exact Hop|done].
      + iApply ("HK" with "[] HT HR"). iPureIntro. apply ft_nop_seq; apply ft_nop_id.
    - iApply (wp_op_local_int with "[$HR HT HK]"); [exact Hres|]. iIntros "HR".
      iApply (wp_op_local_int with "[$HT HR HK]"); [exact Htmp|]. iIntros "HT".
      iExists (Vbool (bool_decide (candidate > previous))). iSplitR.
      + iSplitR; [iLeft; iPureIntro; exact Hop|done].
      + iApply ("HK" with "[] HT HR"). iPureIntro. apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Theorem wp_stock_reason_level_update ρ (tmp res : ptr) candidate previous rest (K : Kpred) :
    _local ρ "tmp" = tmp -> _local ρ "res" = res ->
    int_bound candidate -> int_bound previous ->
    let T := (tmp |-> primR Tint 1$m (Vint candidate))%I in
    let R z := (res |-> primR Tint 1$m (Vint z))%I in
    T ** R previous **
    (T -* R (Z.max previous candidate) -* wp_block stock_reason_level_tu ρ rest K)
    |-- wp_block stock_reason_level_tu ρ (stock_reason_level_update :: rest) K.
  Proof.
    intros Htmp Hres Hcandidate Hprevious T R.
    set (Post := (T -* R (Z.max previous candidate) -* wp_block stock_reason_level_tu ρ rest K)%I).
    set (P := (T ** R previous ** Post)%I).
    unfold stock_reason_level_update.
    iApply (wp_block_if _ _ _ _ _ _ _ (bool_decide (candidate > previous)) P P).
    - intros Ke. iIntros "((HT & HR & HP) & HK)".
      iApply (wp_stock_reason_level_compare with "[$HT $HR HP HK]");
        [exact Htmp|exact Hres|exact Hcandidate|exact Hprevious|].
      iIntros (ft Hft) "HT HR". iApply ("HK" with "[%] [$HT $HR $HP]"). exact Hft.
    - intros Hgt. apply bool_decide_eq_true_1 in Hgt.
      iIntros "(HT & HR & HK)".
      unfold stock_reason_level_store, stock_reason_level_read.
      iApply wp_expr. iNext. unfold wp_discard. cbn [valcat_of is_bf_glvalue].
      iApply wp_lval_assign. cbn. unfold WPE.Mseq.
      iApply (wp_op_local_int with "[$HT HR HK]"); [exact Htmp|].
      iIntros "HT". iApply wp_lval_var. rewrite Hres. cbn [read_decl erase_qualifiers].
      iDestruct (observe (reference_to Tint res) with "HR") as "#Href".
      iSplitR; [iExact "Href"|].
      iEval (unfold R; rewrite primR_anyR) in "HR". iFrame "HR".
      iIntros "HR". iDestruct (tptstoR_primR_int with "HR") as "HR".
      iApply (ft_nop_seq _ _ _ (ft_nop_id _) (ft_nop_id _)).
      cbn [Kseq Kseq_inner].
      iEval (unfold Post; replace (Z.max previous candidate) with candidate by lia) in "HK".
      iApply ("HK" with "HT HR").
    - intros Hle. apply bool_decide_eq_false_1 in Hle.
      iApply wp_skip_seq. iIntros "(HT & HR & HK)".
      iEval (unfold Post; replace (Z.max previous candidate) with previous by lia) in "HK".
      iApply ("HK" with "HT HR").
  Qed.
End ReasonLevelUpdate.

Definition stock_reason_level_other_read :=
  Ecast Cl2r (Evar "other" (Tref (Tconst Tint))).
Definition stock_reason_level_self_test :=
  Ebinop Beq stock_reason_level_other_read (stock_reason_level_read "lit") Tbool.
Definition stock_reason_level_self_guard :=
  Sif None None stock_reason_level_self_test Scontinue Sskip.

Lemma stock_reason_level_self_guard_in_tu :
  hd_error stock_reason_level_scan_body = Some stock_reason_level_self_guard.
Proof. vm_compute. reflexivity. Qed.

Section ReasonLevelSkip.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_reason_level_other_read ρ (other cell : ptr) q value K :
    _local ρ "other" = other ->
    let R := (other |-> primR (Tref Tint) 1$m (Vref cell))%I in
    let C := (cell |-> primR Tint q (Vint value))%I in
    R ** C ** (R -* C -* K (Vint value) FreeTemps.id)
    |-- wp_operand stock_reason_level_tu ρ stock_reason_level_other_read K.
  Proof.
    intros Hother R C. iIntros "(HR & HC & HK)".
    unfold stock_reason_level_other_read. iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_var.
    rewrite Hother. cbn [read_decl erase_qualifiers].
    iExists cell. iSplit.
    - iExists (cQp.mk false 1). iFrame "HR".
    - iExists (Vint value). iSplit.
      + iExists q. iFrame "HC".
      + iApply ("HK" with "HR HC").
  Qed.

  Theorem wp_stock_reason_level_self_guard ρ (other cell plit : ptr) q value literal rest (K : Kpred) :
    _local ρ "other" = other -> _local ρ "lit" = plit ->
    int_bound value -> int_bound literal ->
    let R := (other |-> primR (Tref Tint) 1$m (Vref cell))%I in
    let C := (cell |-> primR Tint q (Vint value))%I in
    let L := (plit |-> primR Tint 1$m (Vint literal))%I in
    let Match := bool_decide (value = literal) in
    R ** C ** L **
    (R -* C -* L -* if Match then K Continue else wp_block stock_reason_level_tu ρ rest K)
    |-- wp_block stock_reason_level_tu ρ (stock_reason_level_self_guard :: rest) K.
  Proof.
    intros Hother Hlit Hvalue Hliteral R C L Match.
    set (Post := (R -* C -* L -* if Match then K Continue else wp_block stock_reason_level_tu ρ rest K)%I).
    set (P := (R ** C ** L ** Post)%I).
    assert (Hop : eval_binop_pure stock_reason_level_tu Beq Tint Tint Tbool
      (Vint value) (Vint literal) (Vbool Match)).
    { unfold Match. eapply eval_eq; [typeclasses eauto|constructor|apply int_bound_has_type, Hvalue|
       apply int_bound_has_type, Hliteral]. }
    unfold stock_reason_level_self_guard.
    iApply (wp_block_if _ _ _ _ _ _ _ Match P P).
    - intros Ke. iIntros "((HR & HC & HL & HP) & HK)".
      unfold stock_reason_level_self_test, stock_reason_level_read.
      iApply wp_operand_binop; [reflexivity|].
      iApply eval2_intro. iSplit.
      + iApply (wp_stock_reason_level_other_read with "[$HR $HC HL HP HK]"); [exact Hother|].
        iIntros "HR HC". iApply (wp_op_local_int with "[$HL HR HC HP HK]"); [exact Hlit|].
        iIntros "HL". iExists (Vbool Match). iSplitR.
        * iSplitR; [iLeft; iPureIntro; exact Hop|done].
        * iApply ("HK" with "[] [$HR $HC $HL $HP]"). iPureIntro. apply ft_nop_seq; apply ft_nop_id.
      + iApply (wp_op_local_int with "[$HL HR HC HP HK]"); [exact Hlit|].
        iIntros "HL". iApply (wp_stock_reason_level_other_read with "[$HR $HC HL HP HK]"); [exact Hother|].
        iIntros "HR HC". iExists (Vbool Match). iSplitR.
        * iSplitR; [iLeft; iPureIntro; exact Hop|done].
        * iApply ("HK" with "[] [$HR $HC $HL $HP]"). iPureIntro. apply ft_nop_seq; apply ft_nop_id.
    - intros Hmatch. iIntros "(HR & HC & HL & HK)".
      iApply wp_continue. iNext. cbn [Kseq Kseq_inner].
      iEval (unfold Post; rewrite Hmatch) in "HK". iApply ("HK" with "HR HC HL").
    - intros Hmatch. iApply wp_skip_seq. iIntros "(HR & HC & HL & HK)".
      iEval (unfold Post; rewrite Hmatch) in "HK". iApply ("HK" with "HR HC HL").
  Qed.
End ReasonLevelSkip.

Definition stock_reason_clause_begin_name :=
  Nscoped stock_reason_clause_class (Nfunction function_qualifiers.N "begin" []).
Definition stock_reason_clause_end_name :=
  Nscoped stock_reason_clause_class (Nfunction function_qualifiers.N "end" []).
Definition stock_reason_clause_literals :=
  indexed_buffer_read_on false stock_reason_clause_class Tint "literals".
Definition stock_reason_clause_size :=
  Ecast Cl2r
    (Emember true (Ethis (Tptr (Tnamed stock_reason_clause_class))) (field_name.Id "size") false Tint).
Definition stock_reason_clause_limit :=
  Ebinop Badd stock_reason_clause_literals stock_reason_clause_size (Tptr Tint).
Definition stock_reason_clause_iterator expr :=
  Build_Method (Tptr Tint) stock_reason_clause_class QM []
    CC_C Ar_Definite exception_spec.MayThrow (Some (UserDefined (Sseq [Sreturn (Some expr)]))).

Lemma stock_reason_clause_begin_in_tu :
  stock_reason_level_tu.(symbols) !! stock_reason_clause_begin_name =
    Some (Omethod (stock_reason_clause_iterator stock_reason_clause_literals)).
Proof. vm_compute. reflexivity. Qed.

Lemma stock_reason_clause_end_in_tu :
  stock_reason_level_tu.(symbols) !! stock_reason_clause_end_name =
    Some (Omethod (stock_reason_clause_iterator stock_reason_clause_limit)).
Proof. vm_compute. reflexivity. Qed.

Section ReasonClauseBounds.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_reason_clause_headerR (clause buffer : ptr) qo qb :=
    (clause |-> indexed_bufferR stock_reason_clause_class Tint "literals" qo qb buffer)%I.
  Definition stock_reason_clause_countR (clause : ptr) qn count :=
    (clause ,, @o_field σ (Field stock_reason_clause_class (field_name.Id "size"))
     |-> primR Tint qn$m (Vint count))%I.

  Local Lemma wp_stock_reason_clause_limit ρ (clause buffer : ptr) qo qb qn count K :
    _this ρ = clause -> is_Some (size_of σ Tint) ->
    let B := stock_reason_clause_headerR clause buffer qo qb in
    let N := stock_reason_clause_countR clause qn count in
    let End := buffer .[ Tint ! count ] in
    B ** N ** valid_ptr End **
    (Forall ft, [| ft_nop stock_reason_level_tu ft |] -* B -* N -* K (Vptr End) ft)
    |-- wp_operand stock_reason_level_tu ρ stock_reason_clause_limit K.
  Proof.
    intros Hthis Hsize B N End.
    iIntros "(HB & HN & #Hend & HK)".
    iEval (unfold B, stock_reason_clause_headerR, indexed_bufferR; rewrite _at_sep _at_offsetR) in "HB".
    iDestruct "HB" as "[HO HB]".
    iDestruct (observe (has_type (Vptr buffer) (Tptr Tint)) with "HB") as "#Hbuffer".
    iDestruct (observe (has_type (Vint count) Tint) with "HN") as "#Hcount".
    iAssert (Forall ft, [| ft_nop stock_reason_level_tu ft |] -*
      clause |-> structR stock_reason_clause_class qo$m -*
      (clause ,, @o_field σ (Field stock_reason_clause_class (field_name.Id "literals")))
        |-> primR (Tptr Tint) qb$m (Vptr buffer) -* N -* K (Vptr End) ft)%I
      with "[HK]" as "Hdone".
    { iIntros (ft Hft) "HO HB HN". iApply ("HK" with "[%] [HO HB] HN"); [exact Hft|].
      unfold B, stock_reason_clause_headerR, indexed_bufferR. rewrite _at_sep _at_offsetR. iFrame. }
    unfold stock_reason_clause_limit, stock_reason_clause_size.
    iApply wp_operand_binop; [reflexivity|]. iApply eval2_intro. iSplit.
    - iApply (wp_stock_vector_endpoint_in with "[$HO $HB HN Hdone]"); [reflexivity|exact Hthis|].
      iIntros "HO HB".
      iApply (wp_op_field_int _ _ stock_reason_clause_class "size" false with "[$HN $HO HB Hdone]"); [exact Hthis|].
      iIntros "HN HO". iExists (Vptr End). iSplitR.
      + iSplitR; [|done]. iRight.
        iApply (eval_ptr_int_add stock_reason_level_tu int_rank.Iint Signed buffer End count Tint);
          [exact Hsize|reflexivity|].
        iFrame "Hbuffer Hcount Hend".
      + iApply ("Hdone" with "[] HO HB HN"). iPureIntro. apply ft_nop_seq; apply ft_nop_id.
    - iApply (wp_op_field_int _ _ stock_reason_clause_class "size" false with "[$HN $HO HB Hdone]"); [exact Hthis|].
      iIntros "HN HO".
      iApply (wp_stock_vector_endpoint_in with "[$HO $HB HN Hdone]"); [reflexivity|exact Hthis|].
      iIntros "HO HB". iExists (Vptr End). iSplitR.
      + iSplitR; [|done]. iRight.
        iApply (eval_ptr_int_add stock_reason_level_tu int_rank.Iint Signed buffer End count Tint);
          [exact Hsize|reflexivity|].
        iFrame "Hbuffer Hcount Hend".
      + iApply ("Hdone" with "[] HO HB HN"). iPureIntro. apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Local Lemma wp_stock_reason_clause_iterator (clause value : ptr) expr (P : mpred) (Q : ptr -> epred) :
    (forall ρ K, _this ρ = clause ->
      P ** (Forall ft, [| ft_nop stock_reason_level_tu ft |] -* P -* K (Vptr value) ft)
      |-- wp_operand stock_reason_level_tu ρ expr K) ->
    P ** (Forall rp : ptr, P -* rp |-> primR (Tptr Tint) 1$m (Vptr value) -* Q rp)
    |-- wp_method stock_reason_level_tu (stock_reason_clause_iterator expr) [clause] Q.
  Proof.
    intros Hexpr. iIntros "[HP HQ]".
    iApply wp_method_intro. unfold stock_reason_clause_iterator. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (Hexpr with "[$HP HQ]"); [reflexivity|].
    iIntros (ft Hft) "HP Hret".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hret".
    iApply Hft. iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. simpl. iNext. iApply ("HQ" with "HP Hret").
  Qed.

  Theorem wp_stock_reason_clause_begin (clause buffer : ptr) qo qb (Q : ptr -> epred) :
    let B := stock_reason_clause_headerR clause buffer qo qb in
    B ** (Forall rp : ptr, B -* rp |-> primR (Tptr Tint) 1$m (Vptr buffer) -* Q rp)
    |-- wp_method stock_reason_level_tu (stock_reason_clause_iterator stock_reason_clause_literals) [clause] Q.
  Proof.
    intros B. apply wp_stock_reason_clause_iterator.
    intros ρ K Hthis. iIntros "[HB HK]".
    unfold stock_reason_clause_literals, B, stock_reason_clause_headerR.
    iApply (wp_indexed_buffer_read_on with "[$HB HK]"); [reflexivity|exact Hthis|].
    iIntros "HB". iApply ("HK" with "[] HB"). iPureIntro. apply ft_nop_id.
  Qed.

  Theorem wp_stock_reason_clause_end (clause buffer : ptr) qo qb qn count (Q : ptr -> epred) :
    is_Some (size_of σ Tint) ->
    let B := stock_reason_clause_headerR clause buffer qo qb in
    let N := stock_reason_clause_countR clause qn count in
    let End := buffer .[ Tint ! count ] in
    B ** N ** valid_ptr End **
    (Forall rp : ptr, B -* N -* rp |-> primR (Tptr Tint) 1$m (Vptr End) -* Q rp)
    |-- wp_method stock_reason_level_tu (stock_reason_clause_iterator stock_reason_clause_limit) [clause] Q.
  Proof.
    intros Hsize B N End.
    iIntros "(HB & HN & #Hend & HQ)".
    iApply (wp_stock_reason_clause_iterator clause End _ (B ** N ** valid_ptr End)%I Q with "[HB HN HQ]").
    - intros ρ K Hthis. iIntros "((HB & HN & #Hend) & HK)".
      iApply (wp_stock_reason_clause_limit with "[$HB $HN $Hend HK]");
        [exact Hthis|exact Hsize|].
      iIntros (ft Hft) "HB HN". iApply ("HK" with "[%] [$HB $HN $Hend]"). exact Hft.
    - iSplitL "HB HN"; [iSplitL "HB"; [iExact "HB"|]; iSplitL "HN"; [iExact "HN"|iExact "Hend"]|].
      iIntros (rp) "(HB & HN & _) Hret". iApply ("HQ" with "HB HN Hret").
  Qed.
End ReasonClauseBounds.

Definition stock_reason_clause_ref := Tref (Tnamed stock_reason_clause_class).
Definition stock_reason_range_receiver := Evar "__range1" stock_reason_clause_ref.
Definition stock_reason_iterator_call name :=
  Emember_call false (inl (name, Direct, Tfunction (@FunctionType type CC_C Ar_Definite (Tptr Tint) [])))
    stock_reason_range_receiver [].
Definition stock_reason_iterator_decl local name :=
  Sdecl [Dvar local (Tptr Tint) (Some (stock_reason_iterator_call name))].

Lemma stock_reason_iterator_decls_in_tu :
  (match cadical_stock_assignment_level_cpp.source.(symbols) !! stock_reason_level_name with
   | Some (Omethod m) =>
     match m.(m_body) with
     | Some (UserDefined (Sseq [ _; _; Sseq (_ :: init); _ ])) => firstn 2 init
     | _ => []
     end
   | _ => []
   end) =
   [stock_reason_iterator_decl "__begin1" stock_reason_clause_begin_name;
    stock_reason_iterator_decl "__end1" stock_reason_clause_end_name].
Proof. vm_compute. reflexivity. Qed.

Section InitializeReasonIterators.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_reason_iterator_call ρ (range clause value : ptr) name expr (P : mpred) K :
    _local ρ "__range1" = range ->
    stock_reason_level_tu.(symbols) !! name = Some (Omethod (stock_reason_clause_iterator expr)) ->
    (forall Q, P **
      (Forall rp : ptr, P -* rp |-> primR (Tptr Tint) 1$m (Vptr value) -* Q rp)
      |-- wp_method stock_reason_level_tu (stock_reason_clause_iterator expr) [clause] Q) ->
    let R := (range |-> primR stock_reason_clause_ref 1$m (Vref clause))%I in
    denoteModule stock_reason_level_tu ** R ** P **
    (Forall ft, [| ft_nop stock_reason_level_tu ft |] -* R -* P -* K (Vptr value) ft)
    |-- wp_operand stock_reason_level_tu ρ (stock_reason_iterator_call name) K.
  Proof.
    intros Hrange Hsym Hmethod R.
    iIntros "(#Hmod & HR & HP & HK)".
    unfold stock_reason_iterator_call. iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hver : language_version stock_reason_level_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    cbn [read_arrow]. iApply wp_glval_lval; [reflexivity|].
    unfold stock_reason_range_receiver. iApply wp_lval_var. rewrite Hrange.
    cbn [read_decl erase_qualifiers]. iExists clause. iSplit.
    { iExists (cQp.mk false 1). iFrame "HR". }
    cbn [nd_seqs wp.WPE.Mmap]. unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_reason_level_tu name (stock_reason_clause_iterator expr)
      stock_reason_clause_class (Tptr Tint) [] [clause] with "[$Hmod HP HR HK]");
      [exact Hsym|reflexivity|eexists; reflexivity|].
    iApply (Hmethod with "[$HP HR HK]").
    iIntros (rp) "HP Hret". iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists (Vptr value). iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hret". iFrame "Hret".
    iApply ("HK" with "[] HR HP"). iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Local Lemma wp_stock_reason_iterator_decl ρ (range clause value : ptr) local name expr
      (P : mpred) rest (K : Kpred) :
    (forall cursor, _local (Rbind local cursor ρ) "__range1" = range) ->
    stock_reason_level_tu.(symbols) !! name = Some (Omethod (stock_reason_clause_iterator expr)) ->
    (forall Q, P **
      (Forall rp : ptr, P -* rp |-> primR (Tptr Tint) 1$m (Vptr value) -* Q rp)
      |-- wp_method stock_reason_level_tu (stock_reason_clause_iterator expr) [clause] Q) ->
    let R := (range |-> primR stock_reason_clause_ref 1$m (Vref clause))%I in
    denoteModule stock_reason_level_tu ** R ** P **
    (Forall cursor : ptr, R -* P -* cursor |-> primR (Tptr Tint) 1$m (Vptr value) -*
      wp_block stock_reason_level_tu (Rbind local cursor ρ) rest
        (Kfree stock_reason_level_tu
          (FreeTemps.id >*> FreeTemps.delete (Some local) (Tptr Tint) cursor)%free K))
    |-- wp_block stock_reason_level_tu ρ (stock_reason_iterator_decl local name :: rest) K.
  Proof.
    intros Hrange Hsym Hmethod R.
    iIntros "(#Hmod & HR & HP & HK)".
    rewrite wp_block_unfold. unfold stock_reason_iterator_decl. rewrite wp_decls_eq /=.
    iModIntro. iNext. iIntros (cursor).
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    iApply (wp_stock_reason_iterator_call (Rbind local cursor ρ) range clause value name expr P);
      [apply Hrange|exact Hsym|exact Hmethod|].
    iSplitR; [iExact "Hmod"|]. iSplitL "HR"; [iExact "HR"|].
    iSplitL "HP"; [iExact "HP"|].
    iIntros (ft Hft) "HR HP Hcursor".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hcursor".
    iApply Hft. do 2 iModIntro. iNext. iModIntro. iApply ("HK" with "HR HP Hcursor").
  Qed.

  Theorem wp_stock_reason_iterator_decls ρ (range clause buffer : ptr) qo qb qn count rest (K : Kpred) :
    _local ρ "__range1" = range -> is_Some (size_of σ Tint) ->
    let B := stock_reason_clause_headerR clause buffer qo qb in
    let N := stock_reason_clause_countR clause qn count in
    let End := buffer .[ Tint ! count ] in
    let R := (range |-> primR stock_reason_clause_ref 1$m (Vref clause))%I in
    denoteModule stock_reason_level_tu ** R ** B ** N ** valid_ptr End **
    (Forall begin_cursor end_cursor : ptr, R -* B -* N -*
      begin_cursor |-> primR (Tptr Tint) 1$m (Vptr buffer) -*
      end_cursor |-> primR (Tptr Tint) 1$m (Vptr End) -*
      wp_block stock_reason_level_tu (Rbind "__end1" end_cursor (Rbind "__begin1" begin_cursor ρ)) rest
        (Kfree stock_reason_level_tu
          (FreeTemps.id >*> FreeTemps.delete (Some "__end1"%pstring) (Tptr Tint) end_cursor)%free
          (Kfree stock_reason_level_tu
            (FreeTemps.id >*> FreeTemps.delete (Some "__begin1"%pstring) (Tptr Tint) begin_cursor)%free K)))
    |-- wp_block stock_reason_level_tu ρ
        (stock_reason_iterator_decl "__begin1" stock_reason_clause_begin_name ::
         stock_reason_iterator_decl "__end1" stock_reason_clause_end_name :: rest) K.
  Proof.
    intros Hrange Hsize B N End R.
    iIntros "(#Hmod & HR & HB & HN & #Hend & HK)".
    iApply (wp_stock_reason_iterator_decl ρ range clause buffer "__begin1"
      stock_reason_clause_begin_name stock_reason_clause_literals B with "[$Hmod $HR $HB HN HK]");
      [intros; exact Hrange|exact stock_reason_clause_begin_in_tu|apply wp_stock_reason_clause_begin|].
    iIntros (begin_cursor) "HR HB Hbegin".
    iApply (wp_stock_reason_iterator_decl _ range clause End "__end1"
      stock_reason_clause_end_name stock_reason_clause_limit (B ** N ** valid_ptr End)%I
      with "[$Hmod $HR HB HN Hbegin HK]");
      [intros; exact Hrange|exact stock_reason_clause_end_in_tu| |].
    - intros Q. iIntros "((HB & HN & #Hend) & HK)".
      iApply (wp_stock_reason_clause_end with "[$HB $HN $Hend HK]");
        [exact Hsize|].
      iIntros (rp) "HB HN Hret". iApply ("HK" with "[$HB $HN $Hend] Hret").
    - iSplitL "HB HN".
      { iSplitL "HB"; [iExact "HB"|]. iSplitL "HN"; [iExact "HN"|iExact "Hend"]. }
      iIntros (end_cursor) "HR (HB & HN & _) Hlast".
      iApply ("HK" with "HR HB HN Hbegin Hlast").
  Qed.
End InitializeReasonIterators.

Definition stock_reason_range_initializer :=
  Ederef (Ecast Cl2r (Evar "reason" (Tptr (Tnamed stock_reason_clause_class))))
    (Tnamed stock_reason_clause_class).
Definition stock_reason_range_decl :=
  Sdecl [Dvar "__range1" stock_reason_clause_ref (Some stock_reason_range_initializer)].

Lemma stock_reason_range_decls_in_tu :
  (match cadical_stock_assignment_level_cpp.source.(symbols) !! stock_reason_level_name with
   | Some (Omethod m) =>
     match m.(m_body) with
     | Some (UserDefined (Sseq [ _; _; Sseq init; _ ])) => firstn 3 init
     | _ => []
     end
   | _ => []
   end) =
   [stock_reason_range_decl;
    stock_reason_iterator_decl "__begin1" stock_reason_clause_begin_name;
    stock_reason_iterator_decl "__end1" stock_reason_clause_end_name].
Proof. vm_compute. reflexivity. Qed.

Section BindReasonRange.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_reason_range_initializer ρ (reason clause : ptr) K :
    _local ρ "reason" = reason ->
    let Arg := (reason |-> primR (Tptr (Tnamed stock_reason_clause_class)) 1$m (Vptr clause))%I in
    Arg ** reference_to (Tnamed stock_reason_clause_class) clause ** (Arg -* K clause FreeTemps.id)
    |-- wp_lval stock_reason_level_tu ρ stock_reason_range_initializer K.
  Proof.
    intros Hreason Arg. iIntros "(Harg & #Hclause & HK)".
    unfold stock_reason_range_initializer. iApply wp_lval_deref.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_var. rewrite Hreason. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to (Tptr (Tnamed stock_reason_clause_class)) reason) with "Harg") as "#Href".
    iSplitR; [iExact "Href"|].
    iExists (Vptr clause). iSplit.
    { iExists (cQp.mk false 1). iSplitL "Harg"; [iExact "Harg"|done]. }
    iSplitR; [iExact "Hclause"|]. iApply ("HK" with "Harg").
  Qed.

  Theorem wp_stock_reason_range_decls ρ (reason clause buffer : ptr) qo qb qn count rest (K : Kpred) :
    _local ρ "reason" = reason -> is_Some (size_of σ Tint) ->
    let Arg := (reason |-> primR (Tptr (Tnamed stock_reason_clause_class)) 1$m (Vptr clause))%I in
    let B := stock_reason_clause_headerR clause buffer qo qb in
    let N := stock_reason_clause_countR clause qn count in
    let End := buffer .[ Tint ! count ] in
    let R range := (range |-> primR stock_reason_clause_ref 1$m (Vref clause))%I in
    denoteModule stock_reason_level_tu ** Arg ** B ** N ** valid_ptr End **
    (Forall range begin_cursor end_cursor : ptr, Arg -* R range -* B -* N -*
      begin_cursor |-> primR (Tptr Tint) 1$m (Vptr buffer) -*
      end_cursor |-> primR (Tptr Tint) 1$m (Vptr End) -*
      wp_block stock_reason_level_tu
        (Rbind "__end1" end_cursor (Rbind "__begin1" begin_cursor (Rbind "__range1" range ρ))) rest
        (Kfree stock_reason_level_tu
          (FreeTemps.id >*> FreeTemps.delete (Some "__end1"%pstring) (Tptr Tint) end_cursor)%free
          (Kfree stock_reason_level_tu
            (FreeTemps.id >*> FreeTemps.delete (Some "__begin1"%pstring) (Tptr Tint) begin_cursor)%free
            (Kfree stock_reason_level_tu
              (FreeTemps.id >*> FreeTemps.delete (Some "__range1"%pstring) stock_reason_clause_ref range)%free K))))
    |-- wp_block stock_reason_level_tu ρ
      (stock_reason_range_decl :: stock_reason_iterator_decl "__begin1" stock_reason_clause_begin_name ::
        stock_reason_iterator_decl "__end1" stock_reason_clause_end_name :: rest) K.
  Proof.
    intros Hreason Hsize Arg B N End R.
    iIntros "(#Hmod & Harg & HB & HN & #Hend & HK)".
    iAssert (reference_to (Tnamed stock_reason_clause_class) clause) with "[HB]" as "#Hclause".
    { unfold B, stock_reason_clause_headerR, indexed_bufferR. iEval (rewrite _at_sep) in "HB".
      iDestruct "HB" as "[HO _]". iApply (structR_reference_to with "HO"). }
    rewrite wp_block_unfold. unfold stock_reason_range_decl. rewrite wp_decls_eq /=.
    iModIntro. iNext. iIntros (range).
    cbn [qual_norm]. iApply wp_initialize_unqualified_intro.
    iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_reason_range_initializer with "[$Harg $Hclause HB HN HK]"); [exact Hreason|].
    iIntros "Harg Hrange". iApply (ft_nop_id stock_reason_level_tu).
    do 2 iModIntro. iNext. iModIntro.
    iApply (wp_stock_reason_iterator_decls _ range clause buffer qo qb qn count
      with "[$Hmod $Hrange $HB $HN $Hend Harg HK]");
      [reflexivity|exact Hsize|].
    iIntros (begin_cursor end_cursor) "Hrange HB HN Hbegin Hlast".
    iApply ("HK" with "Harg Hrange HB HN Hbegin Hlast").
  Qed.
End BindReasonRange.

Definition stock_reason_cursor_read name := Ecast Cl2r (Evar name (Tptr Tint)).
Definition stock_reason_cursor_test :=
  Ebinop Bneq (stock_reason_cursor_read "__begin1") (stock_reason_cursor_read "__end1") Tbool.
Definition stock_reason_cursor_increment := Epreinc (Evar "__begin1" (Tptr Tint)) (Tptr Tint).
Definition stock_reason_scan_statement :=
  match cadical_stock_assignment_level_cpp.source.(symbols) !! stock_reason_level_name with
  | Some (Omethod m) =>
    match m.(m_body) with
    | Some (UserDefined (Sseq [ _; _; Sseq [ _; _; _; loop ]; _ ])) => loop
    | _ => Sskip
    end
  | _ => Sskip
  end.
Definition stock_reason_scan_iteration :=
  match stock_reason_scan_statement with Sfor _ _ _ _ body => body | _ => Sskip end.

Lemma stock_reason_scan_structure :
  stock_reason_scan_statement =
    Sfor None None (Some stock_reason_cursor_test) (Some stock_reason_cursor_increment)
      stock_reason_scan_iteration.
Proof. vm_compute. reflexivity. Qed.

Section ReasonIteratorControl.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_reason_cursorR (cursor buffer : ptr) q index :=
    (cursor |-> primR (Tptr Tint) q$m (Vptr (buffer .[ Tint ! index ])))%I.

  Local Lemma wp_stock_reason_cursor_read ρ local (cursor buffer : ptr) q index K :
    _local ρ local = cursor ->
    let C := stock_reason_cursorR cursor buffer q index in
    C ** (C -* K (Vptr (buffer .[ Tint ! index ])) FreeTemps.id)
    |-- wp_operand stock_reason_level_tu ρ (stock_reason_cursor_read local) K.
  Proof.
    intros Hlocal C. iIntros "[HC HK]".
    unfold stock_reason_cursor_read. iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_var. rewrite Hlocal.
    cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to (Tptr Tint) cursor) with "HC") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vptr (buffer .[ Tint ! index ])). iSplit.
    - iExists (cQp.mk false q). iFrame "HC".
    - iApply ("HK" with "HC").
  Qed.

  Theorem wp_stock_reason_cursor_test ρ (begin_cursor end_cursor buffer : ptr) qb qe index count sz K :
    _local ρ "__begin1" = begin_cursor -> _local ρ "__end1" = end_cursor ->
    size_of σ Tint = Some sz -> (0 < sz)%N ->
    let B := stock_reason_cursorR begin_cursor buffer qb index in
    let E := stock_reason_cursorR end_cursor buffer qe count in
    let More := negb (bool_decide (index = count)) in
    B ** E ** (B -* E -* K (Vbool More) (FreeTemps.id >*> FreeTemps.id)%free)
    |-- wp_operand stock_reason_level_tu ρ stock_reason_cursor_test K.
  Proof.
    intros Hbegin Hend Hsize Hsz B E More. iIntros "(HB & HE & HK)".
    set (Begin := buffer .[ Tint ! index ]).
    set (End := buffer .[ Tint ! count ]).
    iDestruct (observe (has_type (Vptr Begin) (Tptr Tint)) with "HB") as "#Hbegin".
    iDestruct (observe (has_type (Vptr End) (Tptr Tint)) with "HE") as "#Hend".
    iAssert (eval_binop stock_reason_level_tu Bneq (Tptr Tint) (Tptr Tint) Tbool
      (Vptr Begin) (Vptr End) (Vbool More)) as "Htest".
    { iRight.
      iDestruct (has_type_ptr_valid with "Hbegin") as "#Hbegin_valid".
      iDestruct (has_type_ptr_valid with "Hend") as "#Hend_valid".
      iAssert (ptr_comparable Begin End (bool_decide (index = count))) as "Hcompare".
      { iApply (ptr_comparable_valid_idx Tint _ _ buffer sz index count
          Hsize Hsz eq_refl eq_refl with "[$Hbegin_valid $Hend_valid]"). }
      unfold More.
      iDestruct (eval_ptr_neq stock_reason_level_tu Tint Begin End (bool_decide (index = count))
        with "[Hcompare]") as "[$ _]".
      rewrite -eval_ptr_eq. iFrame "Hcompare Hbegin Hend". }
    unfold stock_reason_cursor_test. iApply wp_operand_binop; [reflexivity|].
    iApply eval2_intro. iSplit.
    - iApply (wp_stock_reason_cursor_read with "[$HB HE HK Htest]"); [exact Hbegin|].
      iIntros "HB". iApply (wp_stock_reason_cursor_read with "[$HE HB HK Htest]"); [exact Hend|].
      iIntros "HE". iExists (Vbool More). iSplitR; [iFrame "Htest"; done|].
      iApply ("HK" with "HB HE").
    - iApply (wp_stock_reason_cursor_read with "[$HE HB HK Htest]"); [exact Hend|].
      iIntros "HE". iApply (wp_stock_reason_cursor_read with "[$HB HE HK Htest]"); [exact Hbegin|].
      iIntros "HB". iExists (Vbool More). iSplitR; [iFrame "Htest"; done|].
      iApply ("HK" with "HB HE").
  Qed.

  Theorem wp_stock_reason_cursor_increment ρ (begin_cursor buffer : ptr) index K :
    _local ρ "__begin1" = begin_cursor -> is_Some (size_of σ Tint) ->
    let B i := stock_reason_cursorR begin_cursor buffer 1 i in
    let Next := buffer .[ Tint ! (index + 1) ] in
    B index ** valid_ptr Next ** (B (index + 1) -* K FreeTemps.id)
    |-- wp_discard stock_reason_level_tu ρ stock_reason_cursor_increment K.
  Proof.
    intros Hlocal Hsize B Next. iIntros "(HB & #Hnext & HK)".
    set (Old := buffer .[ Tint ! index ]).
    iDestruct (observe (has_type (Vptr Old) (Tptr Tint)) with "HB") as "#Htype".
    unfold stock_reason_cursor_increment, wp_discard. cbn [valcat_of is_bf_glvalue].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_preinc. unfold pre_op.
    iApply wp_lval_var. rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to (Tptr Tint) begin_cursor) with "HB") as "#Href".
    iSplitR; [iExact "Href"|].
    iExists (Vptr Old), (Vptr Next). iSplit.
    - unfold inc_dec_op. cbn [is_arithmetic is_pointer].
      iSplitR; [|done]. iRight.
      iApply (eval_ptr_int_add stock_reason_level_tu int_rank.Iint Signed Old Next 1 Tint);
        [exact Hsize| |].
      { unfold Old, Next. rewrite o_sub_sub. reflexivity. }
      iFrame "Htype Hnext".
      rewrite (has_type_nonptr (Vint 1) Tint) //. iPureIntro. apply int_bound_has_type, int_bound_1.
    - iFrame "HB". iIntros "HB". iApply ("HK" with "HB").
  Qed.
End ReasonIteratorControl.

Section FiniteReasonScan.
  Context `{Σ : cpp_logic} {σ : genv}.

  (* The body returns with the same cursor on both normal and continue paths.
     The increment and end test belong to the native for statement. *)
  Theorem wp_stock_reason_scan_finite ρ (begin_cursor end_cursor buffer : ptr)
      qe sz (start count : nat) (P : nat -> mpred) (K : Kpred) :
    _local ρ "__begin1" = begin_cursor -> _local ρ "__end1" = end_cursor ->
    size_of σ Tint = Some sz -> (0 < sz)%N -> (start <= count)%nat ->
    let B k := stock_reason_cursorR begin_cursor buffer 1 (Z.of_nat k) in
    let E := stock_reason_cursorR end_cursor buffer qe (Z.of_nat count) in
    (forall (k : nat) (Kbody : Kpred), (k < count)%nat ->
      B k ** P k **
      (Forall rt, [| rt = Normal \/ rt = Continue |] -* B k -* P (S k) -* Kbody rt)
      |-- wp stock_reason_level_tu ρ stock_reason_scan_iteration Kbody) ->
    (□ (Forall k : nat, [| (k <= count)%nat |] -* valid_ptr (buffer .[ Tint ! Z.of_nat k ]))) **
    B start ** E ** P start ** (B count -* E -* P count -* K Normal)
    |-- wp stock_reason_level_tu ρ stock_reason_scan_statement K.
  Proof.
    intros Hbegin Hend Hsize Hpositive Hrange B E Hiteration.
    assert (Hsized : is_Some (size_of σ Tint)) by now eexists.
    remember (count - start)%nat as remaining eqn:Hremaining.
    revert start Hrange Hremaining.
    induction remaining as [|remaining IH]; intros start Hrange Hremaining.
    - assert (start = count) by lia. subst start.
      iIntros "(#Hvalid & HB & HE & HP & HK)".
      rewrite stock_reason_scan_structure. iApply wp_for_unroll.
      cbn [for_unroll for_body_unroll]. iApply wp_if. cbn [pre_stmt]. iNext. unfold wp_test.
      iApply (wp_stock_reason_cursor_test ρ begin_cursor end_cursor buffer 1 qe
        (Z.of_nat count) (Z.of_nat count) sz with "[$HB $HE HP HK]");
        [exact Hbegin|exact Hend|exact Hsize|exact Hpositive|].
      iIntros "HB HE". rewrite bool_decide_true; [|reflexivity].
      iApply (ft_nop_seq _ _ _ (ft_nop_id _) (ft_nop_id _)).
      iApply wp_break. iNext. cbn [Kpost Kpost_inner Kloop Kloop_inner KP].
      iApply ("HK" with "HB HE HP").
    - assert (Hstep : (start < count)%nat) by lia.
      assert (Hnext : (S start <= count)%nat) by lia.
      assert (Hconv : Z.of_nat (S start) = Z.of_nat start + 1) by lia.
      iIntros "(#Hvalid & HB & HE & HP & HK)".
      rewrite stock_reason_scan_structure. iApply wp_for_unroll.
      cbn [for_unroll for_body_unroll]. iApply wp_if. cbn [pre_stmt]. iNext. unfold wp_test.
      iApply (wp_stock_reason_cursor_test ρ begin_cursor end_cursor buffer 1 qe
        (Z.of_nat start) (Z.of_nat count) sz with "[$HB $HE HP HK]");
        [exact Hbegin|exact Hend|exact Hsize|exact Hpositive|].
      iIntros "HB HE". rewrite bool_decide_false; [|lia].
      iApply (ft_nop_seq _ _ _ (ft_nop_id _) (ft_nop_id _)).
      iApply (Hiteration start _ Hstep with "[$HB $HP HE HK]").
      iIntros (rt [-> | ->]) "HB HP"; cbn [Kpost Kpost_inner KP].
      all: iDestruct ("Hvalid" $! (S start) with "[%]") as "#Hnext"; [exact Hnext|].
      all: iEval (rewrite Hconv) in "Hnext".
      all: iApply (wp_stock_reason_cursor_increment ρ begin_cursor buffer (Z.of_nat start)
        with "[$HB $Hnext HE HP HK]"); [exact Hbegin|exact Hsized|].
      all: iIntros "HB"; iEval (rewrite -Hconv) in "HB".
      all: iApply interp_intro_id; rewrite /Kloop /Kloop_inner /=; iNext;
        rewrite -stock_reason_scan_structure.
      all: iApply (IH (S start) Hnext with "[$Hvalid $HB $HE $HP $HK]"); lia.
  Qed.
End FiniteReasonScan.

Definition stock_reason_scope :=
  [stock_reason_range_decl;
   stock_reason_iterator_decl "__begin1" stock_reason_clause_begin_name;
   stock_reason_iterator_decl "__end1" stock_reason_clause_end_name;
   stock_reason_scan_statement].

Lemma stock_reason_scope_in_tu :
  (match cadical_stock_assignment_level_cpp.source.(symbols) !! stock_reason_level_name with
   | Some (Omethod m) =>
     match m.(m_body) with Some (UserDefined (Sseq ss)) => nth_error ss 2 | _ => None end
   | _ => None
   end) = Some (Sseq stock_reason_scope).
Proof. vm_compute. reflexivity. Qed.

Section ScopedReasonScan.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_reason_scope ρ (reason clause buffer : ptr) qo qb qn sz (count : nat)
      (P : nat -> mpred) (K : Kpred) :
    _local ρ "reason" = reason -> size_of σ Tint = Some sz -> (0 < sz)%N ->
    (forall (range begin_cursor end_cursor : ptr) (k : nat) (Kbody : Kpred),
      (k < count)%nat ->
      let ρ' := Rbind "__end1" end_cursor (Rbind "__begin1" begin_cursor (Rbind "__range1" range ρ)) in
      let B := stock_reason_cursorR begin_cursor buffer 1 (Z.of_nat k) in
      B ** P k ** (Forall rt, [| rt = Normal \/ rt = Continue |] -* B -* P (S k) -* Kbody rt)
      |-- wp stock_reason_level_tu ρ' stock_reason_scan_iteration Kbody) ->
    let Arg := (reason |-> primR (Tptr (Tnamed stock_reason_clause_class)) 1$m (Vptr clause))%I in
    let B := stock_reason_clause_headerR clause buffer qo qb in
    let N := stock_reason_clause_countR clause qn (Z.of_nat count) in
    denoteModule stock_reason_level_tu ** Arg ** B ** N **
    (□ (Forall k : nat, [| (k <= count)%nat |] -* valid_ptr (buffer .[ Tint ! Z.of_nat k ]))) **
    P 0%nat ** (Arg -* B -* N -* P count -* K Normal)
    |-- wp stock_reason_level_tu ρ (Sseq stock_reason_scope) K.
  Proof.
    intros Hreason Hsize Hpositive Hiteration Arg B N.
    assert (Hsized : is_Some (size_of σ Tint)) by now eexists.
    assert (Hoffset : buffer .[ Tint ! 0 ] = buffer) by now apply offset_ptr_sub_0.
    iIntros "(#Hmod & Harg & HB & HN & #Hvalid & HP & HK)".
    iDestruct ("Hvalid" $! count with "[%]") as "#Hlast"; [lia|].
    unfold stock_reason_scope. iApply wp_seq.
    iApply (wp_stock_reason_range_decls ρ reason clause buffer qo qb qn (Z.of_nat count)
      with "[$Hmod $Harg $HB $HN $Hlast HP HK]");
      [exact Hreason|exact Hsized|].
    iIntros (range begin_cursor end_cursor) "Harg Hrange HB HN Hbegin Hend".
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro.
    iAssert (stock_reason_cursorR begin_cursor buffer 1 (Z.of_nat 0)) with "[Hbegin]" as "Hbegin".
    { unfold stock_reason_cursorR. rewrite Hoffset. iExact "Hbegin". }
    iApply (wp_stock_reason_scan_finite _ begin_cursor end_cursor buffer 1 sz 0%nat count P
      with "[$Hvalid $Hbegin $Hend $HP Harg Hrange HB HN HK]");
      [reflexivity|reflexivity|exact Hsize|exact Hpositive|lia| |].
    - intros k Kbody Hk. exact (Hiteration range begin_cursor end_cursor k Kbody Hk).
    - iIntros "Hbegin Hend HP".
      rewrite /Kseq /Kseq_inner /=. rewrite wp_block_unfold. iModIntro. iNext. do 2 iModIntro.
      rewrite /Kfree /Kfree_inner /=.
      rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete.
      iApply anyR_destroy_val_val; [reflexivity|].
      iEval (unfold stock_reason_cursorR; rewrite primR_anyR) in "Hend". iFrame "Hend".
      rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete.
      iApply anyR_destroy_val_val; [reflexivity|].
      iEval (unfold stock_reason_cursorR; rewrite primR_anyR) in "Hbegin". iFrame "Hbegin".
      rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete.
      iApply anyR_destroy_val_ref; [reflexivity|].
      iEval (rewrite primR_anyR) in "Hrange". iFrame "Hrange".
      iApply ("HK" with "Harg HB HN HP").
  Qed.
End ScopedReasonScan.

Section ReasonArrayBounds.
  Context `{Σ : cpp_logic} {σ : genv}.

  Lemma stock_reason_array_bounds {A : Type} (buffer : ptr) (R : A -> Rep) (contents : list A) :
    Observe
      (□ (Forall k : nat, [| (k <= length contents)%nat |] -*
        valid_ptr (buffer .[ Tint ! Z.of_nat k ])))%I
      (buffer |-> arrayR Tint R contents).
  Proof.
    assert (Hbounds : Observe
      (Forall (k : nat) (_ : (k <= length contents)%nat),
        valid_ptr (buffer .[ Tint ! Z.of_nat k ]))%I
      (buffer |-> arrayR Tint R contents)).
    { apply observe_intro_persistent; [typeclasses eauto|].
      iIntros "HA" (k Hk).
      pose proof (_at_arrayR_valid_obs R Tint k contents buffer Hk).
      iDestruct (observe (buffer .[ Tint ! Z.of_nat k ] |-> validR) with "HA") as "Hv".
      iEval (rewrite _at_validR) in "Hv". iExact "Hv". }
    apply observe_intro_persistent; [typeclasses eauto|].
    iIntros "HA".
    iDestruct (observe (Forall (k : nat) (_ : (k <= length contents)%nat),
      valid_ptr (buffer .[ Tint ! Z.of_nat k ])) with "HA") as "#Hbounds".
    iModIntro. iIntros (k) "%Hk". iApply ("Hbounds" $! k Hk).
  Qed.
End ReasonArrayBounds.

Definition stock_reason_other_ref := Tref (Tconst Tint).
Definition stock_reason_other_initializer :=
  Ecast (Cnoop stock_reason_other_ref)
    (Ederef (stock_reason_cursor_read "__begin1") Tint).
Definition stock_reason_other_decl :=
  Sdecl [Dvar "other" stock_reason_other_ref (Some stock_reason_other_initializer)].

Lemma stock_reason_iteration_structure :
  stock_reason_scan_iteration = Sseq [stock_reason_other_decl; Sseq stock_reason_level_scan_body].
Proof. vm_compute. reflexivity. Qed.

Section BindReasonLiteral.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_reason_other_initializer ρ (begin_cursor buffer : ptr) index K :
    _local ρ "__begin1" = begin_cursor ->
    let B := stock_reason_cursorR begin_cursor buffer 1 index in
    let Cell := buffer .[ Tint ! index ] in
    B ** reference_to Tint Cell ** (B -* K Cell FreeTemps.id)
    |-- wp_lval stock_reason_level_tu ρ stock_reason_other_initializer K.
  Proof.
    intros Hbegin B Cell. iIntros "(HB & #Hcell & HK)".
    unfold stock_reason_other_initializer. iApply wp_lval_cast_noop.
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_deref.
    iApply (wp_stock_reason_cursor_read with "[$HB HK]"); [exact Hbegin|].
    iIntros "HB". iSplitR; [iExact "Hcell"|].
    iSplitR; [rewrite (reference_to_erase (Tconst Tint)); iExact "Hcell"|].
    iApply ("HK" with "HB").
  Qed.

  Theorem wp_stock_reason_other_decl ρ (begin_cursor buffer : ptr) index
      (P : mpred) rest (K : Kpred) :
    _local ρ "__begin1" = begin_cursor ->
    let B := stock_reason_cursorR begin_cursor buffer 1 index in
    let Cell := buffer .[ Tint ! index ] in
    B ** reference_to Tint Cell ** P **
    (Forall other : ptr, B -* P -* other |-> primR (Tref Tint) 1$m (Vref Cell) -*
      wp_block stock_reason_level_tu (Rbind "other" other ρ) rest
        (Kfree stock_reason_level_tu
          (FreeTemps.id >*> FreeTemps.delete (Some "other"%pstring) stock_reason_other_ref other)%free K))
    |-- wp_block stock_reason_level_tu ρ (stock_reason_other_decl :: rest) K.
  Proof.
    intros Hbegin B Cell. iIntros "(HB & #Hcell & HP & HK)".
    rewrite wp_block_unfold. unfold stock_reason_other_decl. rewrite wp_decls_eq /=.
    iModIntro. iNext. iIntros (other).
    cbn [qual_norm]. iApply wp_initialize_unqualified_intro.
    iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_reason_other_initializer with "[$HB $Hcell HP HK]"); [exact Hbegin|].
    iIntros "HB HO". iApply (ft_nop_id stock_reason_level_tu).
    do 2 iModIntro. iNext. iModIntro. iApply ("HK" with "HB HP HO").
  Qed.
End BindReasonLiteral.

Definition stock_reason_var_call :=
  Emember_call true
    (inl (stock_internal_var_name, Direct,
      Tfunction (@FunctionType type CC_C Ar_Definite stock_var_ref [Tint])))
    (Ethis (Tptr (Tnamed stock_internal_class))) [stock_reason_level_other_read].
Definition stock_reason_var_level :=
  Ecast Cl2r (Emember false stock_reason_var_call (field_name.Id "level") false Tint).
Definition stock_reason_tmp_decl := Sdecl [Dvar "tmp" Tint (Some stock_reason_var_level)].

Lemma stock_reason_tmp_decl_in_tu :
  nth_error stock_reason_level_scan_body 2 = Some stock_reason_tmp_decl.
Proof. vm_compute. reflexivity. Qed.

Lemma stock_reason_var_in_tu :
  stock_reason_level_tu.(symbols) !! stock_internal_var_name = Some (Omethod stock_internal_var_ast).
Proof. vm_compute. reflexivity. Qed.

Section ReadReasonVariableLevel.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_reason_var_fieldR (slot : ptr) q level :=
    (slot ,, @o_field σ (Field stock_var_class (field_name.Id "level"))
      |-> primR Tint q$m (Vint level))%I.

  Definition stock_reason_var_method (solver slot : ptr) qo literal (Vars : mpred) : Prop :=
    forall (arg : ptr) (Q : ptr -> epred),
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let L := (arg |-> primR Tint 1$m (Vint literal))%I in
    O ** Vars ** L **
    (Forall rp : ptr, O -* Vars -* L -* rp |-> primR stock_var_ref 1$m (Vref slot) -* Q rp)
    |-- wp_method stock_reason_level_tu stock_internal_var_ast [solver; arg] Q.

  Local Lemma wp_stock_reason_var_call ρ (solver other cell slot : ptr) qo qliteral literal
      (Vars : mpred) K :
    _this ρ = solver -> _local ρ "other" = other ->
    stock_reason_var_method solver slot qo literal Vars ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let A := (other |-> primR (Tref Tint) 1$m (Vref cell))%I in
    let C := (cell |-> primR Tint qliteral (Vint literal))%I in
    denoteModule stock_reason_level_tu ** O ** A ** C ** Vars **
    (Forall ft, [| ft_nop stock_reason_level_tu ft |] -* O -* A -* C -* Vars -* K slot ft)
    |-- wp_lval stock_reason_level_tu ρ stock_reason_var_call K.
  Proof.
    intros Hthis Hother Hmethod O A C.
    iIntros "(#HM & HO & HA & HC & HV & HK)".
    unfold stock_reason_var_call. iApply wp_lval_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hversion : language_version stock_reason_level_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hversion. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply (wp_this_read_arrow stock_reason_level_tu ρ stock_internal_class solver qo false
      with "[$HO HA HC HV HK]"); [exact Hthis|].
    iIntros "HO" (pre post e Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post e; simpl.
    iIntros (arg). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_reason_level_other_read with "[$HA $HC HO HV HK]"); [exact Hother|].
    iIntros "HA HC Harg". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
    unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_reason_level_tu stock_internal_var_name stock_internal_var_ast
      stock_internal_class stock_var_ref [Tint] [solver; arg] with "[$HM HO HA HC HV Harg HK]");
      [exact stock_reason_var_in_tu|reflexivity|eexists; reflexivity|].
    iApply (Hmethod arg with "[$HO $HV $Harg HA HC HK]").
    iIntros (rp) "HO HV Harg Hret".
    assert (Hdestroy : FreeTemps.seqs_rev (early_destroy stock_reason_level_tu
      (zip_with (fun '(ty, _) p => (ty, p)) [(Tint, stock_reason_level_other_read)] [arg])) =
      (FreeTemps.delete None Tint arg >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    iApply primR_destroy_val_int. iFrame "Harg".
    iApply interp_intro_id. iExists slot. iFrame "Hret".
    iApply ("HK" with "[] HO HA HC HV").
    iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Local Lemma wp_stock_reason_var_level ρ (solver other cell slot : ptr) qo qc qlvl literal level
      (Vars : mpred) K :
    _this ρ = solver -> _local ρ "other" = other ->
    stock_reason_var_method solver slot qo literal Vars ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let A := (other |-> primR (Tref Tint) 1$m (Vref cell))%I in
    let C := (cell |-> primR Tint qc (Vint literal))%I in
    let L := stock_reason_var_fieldR slot qlvl level in
    denoteModule stock_reason_level_tu ** O ** A ** C ** Vars ** L **
    (Forall ft, [| ft_nop stock_reason_level_tu ft |] -* O -* A -* C -* Vars -* L -* K (Vint level) ft)
    |-- wp_operand stock_reason_level_tu ρ stock_reason_var_level K.
  Proof.
    intros Hthis Hother Hmethod O A C L.
    iIntros "(#HM & HO & HA & HC & HV & HL & HK)".
    unfold stock_reason_var_level. iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_member; [reflexivity|].
    cbn [read_arrow]. iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_reason_var_call ρ solver other cell slot qo qc literal Vars
      with "[$HM $HO $HA $HC $HV HL HK]");
      [exact Hthis|exact Hother|exact Hmethod|].
    iIntros (ft Hft) "HO HA HC HV".
    cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tint _) with "HL") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vint level). iSplit.
    - iExists (cQp.mk false qlvl). iFrame "HL".
    - iApply ("HK" with "[%] HO HA HC HV HL"). exact Hft.
  Qed.

  Theorem wp_stock_reason_tmp_decl ρ (solver other cell slot : ptr) qo qc qlvl literal level
      (Vars Extra : mpred) rest (K : Kpred) :
    _this ρ = solver -> _local ρ "other" = other ->
    stock_reason_var_method solver slot qo literal Vars ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let A := (other |-> primR (Tref Tint) 1$m (Vref cell))%I in
    let C := (cell |-> primR Tint qc (Vint literal))%I in
    let L := stock_reason_var_fieldR slot qlvl level in
    denoteModule stock_reason_level_tu ** O ** A ** C ** Vars ** L ** Extra **
    (Forall tmp : ptr, O -* A -* C -* Vars -* L -* Extra -* tmp |-> primR Tint 1$m (Vint level) -*
      wp_block stock_reason_level_tu (Rbind "tmp" tmp ρ) rest
        (Kfree stock_reason_level_tu
          (FreeTemps.id >*> FreeTemps.delete (Some "tmp"%pstring) Tint tmp)%free K))
    |-- wp_block stock_reason_level_tu ρ (stock_reason_tmp_decl :: rest) K.
  Proof.
    intros Hthis Hother Hmethod O A C L.
    iIntros "(#HM & HO & HA & HC & HV & HL & HX & HK)".
    rewrite wp_block_unfold. unfold stock_reason_tmp_decl. rewrite wp_decls_eq /=.
    iModIntro. iNext. iIntros (tmp).
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    iApply (wp_stock_reason_var_level (Rbind "tmp" tmp ρ) solver other cell slot qo qc qlvl literal level Vars
      with "[$HM $HO $HA $HC $HV $HL HX HK]");
      [exact Hthis|exact Hother|exact Hmethod|].
    iIntros (ft Hft) "HO HA HC HV HL Htmp".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Htmp".
    iApply Hft. do 2 iModIntro. iNext. iModIntro.
    iApply ("HK" with "HO HA HC HV HL HX Htmp").
  Qed.
End ReadReasonVariableLevel.

Section NativeReasonVariableLookup.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_reason_var_resources (solver buffer slot : ptr) qv qb qe count :=
    (denoteModule stock_caller_tu ** denoteModule stock_reason_level_tu **
     stock_var_tableR solver buffer qv qb qe count ** reference_to stock_var_type slot)%I.

  Lemma stock_reason_var_method_native (solver buffer : ptr) qo qv qb qe count literal :
    -2147483647 <= literal <= 2147483647 -> Z.abs literal < count ->
    let slot := buffer .[ stock_var_type ! Z.abs literal ] in
    stock_reason_var_method solver slot qo literal
      (stock_reason_var_resources solver buffer slot qv qb qe count).
  Proof.
    intros Hliteral Hcount slot pa Q O L.
    iIntros "(HO & (#HC & #HM & HV & #Hslot) & HA & HQ)".
    iDestruct (denoteModule_weaken _ _ stock_propagation_sub_reason with "HM") as "#HP".
    iApply (wp_method_frame stock_propagation_tu stock_reason_level_tu stock_internal_var_ast [solver; pa] Q Q
      with "[] [HO HV HA HQ]");
      [exact stock_propagation_sub_reason|iIntros (rp) "$"|].
    iApply (wp_stock_internal_var solver pa buffer qo qv qb qe literal count
      with "[$HC $HP $HO $HA $HV $Hslot HQ]"); [exact Hliteral|exact Hcount|].
    iIntros (rp) "HO HA HV Hret".
    iApply ("HQ" with "HO [HV] HA Hret").
    unfold stock_reason_var_resources. iFrame "∗ #".
  Qed.
End NativeReasonVariableLookup.

Lemma stock_reason_level_body_in_tu :
  stock_reason_level_scan_body =
    [stock_reason_level_self_guard; release_assert; stock_reason_tmp_decl; stock_reason_level_update].
Proof. vm_compute. reflexivity. Qed.

Section ReasonIterationBody.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_reason_level_body ρ (solver other cell plit res slot : ptr)
      qo qc qlvl value literal level previous (Vars : mpred) (K : Kpred) :
    _this ρ = solver -> _local ρ "other" = other -> _local ρ "lit" = plit -> _local ρ "res" = res ->
    int_bound value -> int_bound literal -> int_bound level -> int_bound previous ->
    stock_reason_var_method solver slot qo value Vars ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let A := (other |-> primR (Tref Tint) 1$m (Vref cell))%I in
    let C := (cell |-> primR Tint qc (Vint value))%I in
    let L := (plit |-> primR Tint 1$m (Vint literal))%I in
    let F := stock_reason_var_fieldR slot qlvl level in
    let R z := (res |-> primR Tint 1$m (Vint z))%I in
    let Match := bool_decide (value = literal) in
    denoteModule stock_reason_level_tu ** O ** A ** C ** L ** Vars ** F ** R previous **
    (O -* A -* C -* L -* Vars -* F -* R (if Match then previous else Z.max previous level) -*
      K (if Match then Continue else Normal))
    |-- wp_block stock_reason_level_tu ρ stock_reason_level_scan_body K.
  Proof.
    intros Hthis Hother Hlit Hres Hvalue Hliteral Hlevel Hprevious Hmethod O A C L F R Match.
    iIntros "(#HM & HO & HA & HC & HL & HV & HF & HR & HK)".
    rewrite stock_reason_level_body_in_tu.
    iApply (wp_stock_reason_level_self_guard ρ other cell plit qc value literal
      with "[$HA $HC $HL HO HV HF HR HK]");
      [exact Hother|exact Hlit|exact Hvalue|exact Hliteral|].
    iIntros "HA HC HL".
    fold Match. destruct Match.
    - iApply ("HK" with "HO HA HC HL HV HF HR").
    - iApply wp_stock_release_assert.
      set (Post := (O -* A -* C -* L -* Vars -* F -* R (Z.max previous level) -* K Normal)%I).
      set (Extra := (L ** R previous ** Post)%I).
      iApply (wp_stock_reason_tmp_decl ρ solver other cell slot qo qc qlvl value level
        Vars Extra with "[$HM $HO $HA $HC $HV $HF HL HR HK]");
        [exact Hthis|exact Hother|exact Hmethod|].
      iSplitL "HL HR HK"; [unfold Extra, Post; iFrame|].
      iIntros (tmp) "HO HA HC HV HF (HL & HR & HK) HT".
      iApply (wp_stock_reason_level_update _ tmp res level previous
        with "[$HT $HR HO HA HC HL HV HF HK]"); [reflexivity|exact Hres|exact Hlevel|exact Hprevious|].
      iIntros "HT HR". iApply wp_block_nil.
      rewrite /Kfree /Kfree_inner /=.
      rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete.
      iApply anyR_destroy_val_val; [reflexivity|].
      iEval (rewrite primR_anyR) in "HT". iFrame "HT".
      iApply ("HK" with "HO HA HC HL HV HF HR").
  Qed.

  Theorem wp_stock_reason_scan_iteration_native ρ (solver begin_cursor buffer plit res table : ptr)
      qo qc qlvl qv qb qe index count value literal level previous (K : Kpred) :
    _this ρ = solver -> _local ρ "__begin1" = begin_cursor ->
    _local ρ "lit" = plit -> _local ρ "res" = res ->
    -2147483647 <= value <= 2147483647 -> Z.abs value < count ->
    int_bound literal -> int_bound level -> int_bound previous ->
    let Slot := table .[ stock_var_type ! Z.abs value ] in
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let B := stock_reason_cursorR begin_cursor buffer 1 index in
    let Cell := buffer .[ Tint ! index ] in
    let C := (Cell |-> primR Tint qc (Vint value))%I in
    let L := (plit |-> primR Tint 1$m (Vint literal))%I in
    let F := stock_reason_var_fieldR Slot qlvl level in
    let V := stock_reason_var_resources solver table Slot qv qb qe count in
    let R z := (res |-> primR Tint 1$m (Vint z))%I in
    let Match := bool_decide (value = literal) in
    O ** B ** C ** L ** V ** F ** R previous **
    (O -* B -* C -* L -* V -* F -* R (if Match then previous else Z.max previous level) -*
      K (if Match then Continue else Normal))
    |-- wp stock_reason_level_tu ρ stock_reason_scan_iteration K.
  Proof.
    intros Hthis Hbegin Hlit Hres Hvalue Hcount Hliteral Hlevel Hprevious Slot O B Cell C L F V R Match.
    assert (Hmethod : stock_reason_var_method solver Slot qo value V).
    { apply stock_reason_var_method_native; assumption. }
    assert (Hbound : int_bound value) by (unfold int_bound; lia).
    iIntros "(HO & HB & HC & HL & HV & HF & HR & HK)".
    iDestruct (observe (reference_to Tint Cell) with "HC") as "#Hcell".
    iDestruct "HV" as "(#HCmod & #HM & Htable & #Hslot)".
    iAssert V with "[Htable]" as "HV".
    { unfold V, stock_reason_var_resources. iFrame "∗ #". }
    rewrite stock_reason_iteration_structure. iApply wp_seq.
    set (Post := (O -* B -* C -* L -* V -* F -* R (if Match then previous else Z.max previous level) -*
      K (if Match then Continue else Normal))%I).
    set (P := (O ** C ** L ** V ** F ** R previous ** Post)%I).
    iApply (wp_stock_reason_other_decl ρ begin_cursor buffer index P
      with "[$HB $Hcell HO HC HL HV HF HR HK]"); [exact Hbegin|].
    iSplitL "HO HC HL HV HF HR HK".
    { unfold P, Post. iFrame. }
    iIntros (other) "HB (HO & HC & HL & HV & HF & HR & HK) HA".
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro. iApply wp_seq.
    iApply (wp_stock_reason_level_body (Rbind "other" other ρ)
      solver other Cell plit res Slot qo qc qlvl value literal level previous V _
      Hthis eq_refl Hlit Hres Hbound Hliteral Hlevel Hprevious Hmethod).
    iSplitR; [iExact "HM"|]. iSplitL "HO"; [iExact "HO"|].
    iSplitL "HA"; [iExact "HA"|]. iSplitL "HC"; [iExact "HC"|].
    iSplitL "HL"; [iExact "HL"|]. iSplitL "HV"; [iExact "HV"|].
    iSplitL "HF"; [iExact "HF"|]. iSplitL "HR"; [iExact "HR"|].
    iIntros "HO HA HC HL HV HF HR".
    destruct (bool_decide (value = literal)) eqn:Hmatch.
    - rewrite /Kseq /Kseq_inner /Kfree /Kfree_inner /=. iModIntro. rewrite /KP /=.
      rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete.
      iApply anyR_destroy_val_ref; [reflexivity|].
      iEval (rewrite primR_anyR) in "HA". iFrame "HA".
      iApply ("HK" with "HO HB HC HL HV HF HR").
    - rewrite /Kseq /Kseq_inner /=. rewrite wp_block_unfold.
      iModIntro. iNext. do 2 iModIntro.
      rewrite /Kfree /Kfree_inner /=.
      rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete.
      iApply anyR_destroy_val_ref; [reflexivity|].
      iEval (rewrite primR_anyR) in "HA". iFrame "HA".
      iApply ("HK" with "HO HB HC HL HV HF HR").
  Qed.
End ReasonIterationBody.

Definition stock_reason_literal_level (levels : list Z) (lit : Z) :=
  default 0 (levels !! Z.to_nat (Z.abs lit)).

Definition stock_reason_max_step literal levels previous other :=
  if bool_decide (other = literal) then previous
  else Z.max previous (stock_reason_literal_level levels other).

Definition stock_reason_max_prefix literal levels lits initial count :=
  fold_left (stock_reason_max_step literal levels) (take count lits) initial.

Lemma stock_reason_max_prefix_succ literal levels lits initial k v :
  lits !! k = Some v ->
  stock_reason_max_prefix literal levels lits initial (S k) =
  stock_reason_max_step literal levels (stock_reason_max_prefix literal levels lits initial k) v.
Proof.
  intros Hv. unfold stock_reason_max_prefix.
  rewrite (take_S_r _ _ _ Hv) fold_left_app. reflexivity.
Qed.

Local Lemma stock_reason_literal_level_bound levels value :
  List.Forall int_bound levels -> int_bound (stock_reason_literal_level levels value).
Proof.
  intros Hlevels. unfold stock_reason_literal_level.
  generalize (Z.to_nat (Z.abs value)). induction Hlevels; destruct n; simpl; auto using int_bound_0.
Qed.

Lemma stock_reason_max_prefix_bound literal levels lits initial k :
  List.Forall int_bound levels -> int_bound initial ->
  int_bound (stock_reason_max_prefix literal levels lits initial k).
Proof.
  intros Hlevels. unfold stock_reason_max_prefix.
  generalize (take k lits). intros prefix. revert initial.
  induction prefix as [|v prefix IH]; intros initial Hinitial; simpl; [exact Hinitial|].
  apply IH. unfold stock_reason_max_step. destruct (bool_decide (v = literal)); [exact Hinitial|].
  pose proof (stock_reason_literal_level_bound levels v Hlevels).
  unfold int_bound in *. lia.
Qed.

Lemma stock_reason_max_full literal levels lits initial :
  stock_reason_max_prefix literal levels lits initial (length lits) =
  fold_left Z.max
    (map (stock_reason_literal_level levels)
      (List.filter (fun v => negb (bool_decide (v = literal))) lits)) initial.
Proof.
  unfold stock_reason_max_prefix. rewrite firstn_all.
  revert initial. induction lits as [|v lits IH]; intros initial; [reflexivity|].
  simpl. unfold stock_reason_max_step at 2.
  destruct (bool_decide (v = literal)); simpl; apply IH.
Qed.

Section ReasonArrayScan.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma stock_reason_array_cell {A : Type} ty (R : A -> Rep)
      (base : ptr) (values : list A) (k : nat) value :
    values !! k = Some value ->
    let Array := (base |-> arrayR ty R values)%I in
    let Cell := (base .[ ty ! Z.of_nat k ] |-> R value)%I in
    Array |-- Cell ** (Cell -* Array).
  Proof.
    intros Hlookup Array Cell.
    unfold Array, Cell. rewrite (arrayR_cell R ty values k value (Z.of_nat k) eq_refl Hlookup).
    rewrite !_at_sep !_at_offsetR.
    iIntros "(Hpre & Htype & Hcell & Hpost)".
    iFrame "Hcell". iIntros "Hcell". iFrame.
  Qed.

  Definition stock_reason_level_cell qvar qlvl (level : Z) : Rep :=
    (structR stock_var_class qvar$m **
     _field (Field stock_var_class (field_name.Id "level")) |-> primR Tint qlvl$m (Vint level))%I.

  Theorem wp_stock_reason_scope_arrays ρ
      (solver reason clause buffer plit res table : ptr)
      qo qc qb qn qv qvb qve qvar qlvl qlit sz literal initial (lits levels : list Z) (K : Kpred) :
    _this ρ = solver -> _local ρ "reason" = reason -> _local ρ "lit" = plit -> _local ρ "res" = res ->
    size_of σ Tint = Some sz -> (0 < sz)%N ->
    int_bound literal -> int_bound initial -> List.Forall int_bound levels ->
    (forall k v, lits !! k = Some v -> -2147483647 <= v <= 2147483647 /\ Z.abs v < Z.of_nat (length levels)) ->
    let Arg := (reason |-> primR (Tptr (Tnamed stock_reason_clause_class)) 1$m (Vptr clause))%I in
    let Header := stock_reason_clause_headerR clause buffer qc qb in
    let Count := stock_reason_clause_countR clause qn (Z.of_nat (length lits)) in
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let L := (plit |-> primR Tint 1$m (Vint literal))%I in
    let LitCell v := primR Tint qlit (Vint v) in
    let A := (buffer |-> arrayR Tint LitCell lits)%I in
    let Levels := (table |-> arrayR stock_var_type (stock_reason_level_cell qvar qlvl) levels)%I in
    let Table := stock_var_tableR solver table qv qvb qve (Z.of_nat (length levels)) in
    let Acc k := (res |-> primR Tint 1$m (Vint (stock_reason_max_prefix literal levels lits initial k)))%I in
    denoteModule stock_caller_tu ** denoteModule stock_reason_level_tu **
    Arg ** Header ** Count ** O ** L ** A ** Levels ** Table ** Acc 0%nat **
    (Arg -* Header -* Count -* O -* L -* A -* Levels -* Table -* Acc (length lits) -* K Normal)
    |-- wp stock_reason_level_tu ρ (Sseq stock_reason_scope) K.
  Proof.
    intros Hthis Hreason Hlit Hres Hsize Hpositive Hliteral Hinitial Hlevels Hvalues
      Arg Header Count O L LitCell A Levels Table Acc.
    set (P k := (denoteModule stock_caller_tu ** denoteModule stock_reason_level_tu **
      O ** L ** A ** Levels ** Table ** Acc k)%I).
    iIntros "(#HC & #HM & Harg & Hheader & Hcount & HO & HL & HA & Hlevels & Htable & Hacc & HK)".
    pose proof (stock_reason_array_bounds buffer LitCell lits) as Hvalid_array.
    iDestruct (observe (□ (Forall k : nat, [| (k <= length lits)%nat |] -*
      valid_ptr (buffer .[ Tint ! Z.of_nat k ]))) with "HA") as "#Hbounds".
    iApply (wp_stock_reason_scope ρ reason clause buffer qc qb qn sz (length lits) P K
      Hreason Hsize Hpositive).
    2: {
      iSplitR; [iExact "HM"|]. iSplitL "Harg"; [iExact "Harg"|].
      iSplitL "Hheader"; [iExact "Hheader"|]. iSplitL "Hcount"; [iExact "Hcount"|].
      iSplitR; [iExact "Hbounds"|].
      iSplitL "HO HL HA Hlevels Htable Hacc".
      { unfold P. iFrame "∗ #". }
      iIntros "Harg Hheader Hcount (_ & _ & HO & HL & HA & Hlevels & Htable & Hacc)".
      iApply ("HK" with "Harg Hheader Hcount HO HL HA Hlevels Htable Hacc").
    }
    intros range begin_cursor end_cursor k Kbody Hk.
    set (ρbody := Rbind "__end1" end_cursor (Rbind "__begin1" begin_cursor (Rbind "__range1" range ρ))).
    destruct (lits !! k) as [value|] eqn:Hget; [|apply lookup_ge_None in Hget; lia].
    pose proof (Hvalues k value Hget) as [Hvalue Hindex].
    set (idx := Z.to_nat (Z.abs value)).
    assert (Hidx : Z.of_nat idx = Z.abs value) by (unfold idx; rewrite Z2Nat.id; lia).
    assert (Hlt : (idx < length levels)%nat) by lia.
    destruct (levels !! idx) as [level|] eqn:Hgetlevel;
      [|apply lookup_ge_None in Hgetlevel; lia].
    assert (Hread : stock_reason_literal_level levels value = level).
    { unfold stock_reason_literal_level. fold idx. now rewrite Hgetlevel. }
    assert (Hlevel : int_bound level) by (rewrite -Hread; now apply stock_reason_literal_level_bound).
    assert (Hprevious : int_bound (stock_reason_max_prefix literal levels lits initial k))
      by (now apply stock_reason_max_prefix_bound).
    iIntros "(HB & (#HC & #HM & HO & HL & HA & Hlevels & Htable & Hacc) & HK)".
    iDestruct (stock_reason_array_cell Tint LitCell buffer lits k value Hget with "HA") as "[Hcell Hclose]".
    iDestruct (stock_reason_array_cell stock_var_type (stock_reason_level_cell qvar qlvl)
      table levels idx level Hgetlevel with "Hlevels") as "[Hvar Hclosevar]".
    iEval (rewrite Hidx; unfold stock_reason_level_cell; rewrite _at_sep _at_offsetR) in "Hvar".
    iDestruct "Hvar" as "[Hvar Hfield]".
    iDestruct (structR_reference_to with "Hvar") as "#Hslot".
    iApply (wp_stock_reason_scan_iteration_native ρbody solver begin_cursor buffer plit res table
      qo qlit qlvl qv qvb qve (Z.of_nat k) (Z.of_nat (length levels)) value literal level
      (stock_reason_max_prefix literal levels lits initial k) Kbody);
      [exact Hthis|reflexivity|exact Hlit|exact Hres|exact Hvalue|exact Hindex|exact Hliteral|
       exact Hlevel|exact Hprevious|].
    iSplitL "HO"; [iExact "HO"|]. iSplitL "HB"; [iExact "HB"|].
    iSplitL "Hcell"; [iExact "Hcell"|]. iSplitL "HL"; [iExact "HL"|].
    iSplitL "Htable".
    { unfold stock_reason_var_resources. iFrame "∗ #". }
    iSplitL "Hfield"; [iExact "Hfield"|]. iSplitL "Hacc"; [iExact "Hacc"|].
    iIntros "HO HB Hcell HL (_ & _ & Htable & _) Hfield Hacc".
    iDestruct ("Hclose" with "Hcell") as "HA".
    iDestruct ("Hclosevar" with "[Hvar Hfield]") as "Hlevels".
    { rewrite Hidx. unfold stock_reason_level_cell, stock_reason_var_fieldR.
      rewrite _at_sep _at_offsetR. iFrame. }
    iApply ("HK" with "[%] HB [HO HL HA Hlevels Htable Hacc]").
    - destruct (bool_decide (value = literal)); auto.
    - unfold P. iFrame "∗ #". unfold Acc.
      rewrite (stock_reason_max_prefix_succ _ _ _ _ _ _ Hget) /stock_reason_max_step Hread.
      iExact "Hacc".
  Qed.
End ReasonArrayScan.

Definition stock_reason_max_decl := Sdecl [Dvar "res" Tint (Some (Eint 0 Tint))].
Definition stock_reason_max_return := Sreturn (Some (stock_reason_level_read "res")).
Definition stock_reason_scan_tail :=
  [stock_reason_max_decl; Sseq stock_reason_scope; stock_reason_max_return].

Lemma stock_reason_scan_tail_in_tu :
  (match cadical_stock_assignment_level_cpp.source.(symbols) !! stock_reason_level_name with
   | Some (Omethod m) =>
     match m.(m_body) with Some (UserDefined (Sseq ss)) => skipn 1 ss | _ => [] end
   | _ => []
   end) = stock_reason_scan_tail.
Proof. vm_compute. reflexivity. Qed.

Section ReasonScanReturn.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_reason_max_return ρ (res : ptr) value (K : Kpred) :
    _local ρ "res" = res -> get_return_type ρ = Tint ->
    let R := (res |-> primR Tint 1$m (Vint value))%I in
    R ** (Forall rp : ptr, R -* rp |-> primR Tint 1$m (Vint value) -* K (ReturnVal rp))
    |-- wp_block stock_reason_level_tu ρ [stock_reason_max_return] K.
  Proof.
    intros Hres Htype R. iIntros "[HR HK]".
    unfold stock_reason_max_return, stock_reason_level_read.
    rewrite wp_block_unfold. iApply wp_return. rewrite Htype.
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    iApply (wp_op_local_int with "[$HR HK]"); [exact Hres|].
    iIntros "HR Hret". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hret".
    iApply (ft_nop_id stock_reason_level_tu). iNext.
    rewrite /Kseq /Kseq_inner /=. iModIntro. iApply ("HK" with "HR Hret").
  Qed.

  Theorem wp_stock_reason_scan_tail ρ (solver reason clause buffer plit table : ptr)
      qo qc qb qn qv qvb qve qvar qlvl qlit sz literal (lits levels : list Z) (K : Kpred) :
    _this ρ = solver -> _local ρ "reason" = reason -> _local ρ "lit" = plit ->
    get_return_type ρ = Tint -> size_of σ Tint = Some sz -> (0 < sz)%N ->
    int_bound literal -> List.Forall int_bound levels ->
    (forall k v, lits !! k = Some v -> -2147483647 <= v <= 2147483647 /\ Z.abs v < Z.of_nat (length levels)) ->
    let Arg := (reason |-> primR (Tptr (Tnamed stock_reason_clause_class)) 1$m (Vptr clause))%I in
    let Header := stock_reason_clause_headerR clause buffer qc qb in
    let Count := stock_reason_clause_countR clause qn (Z.of_nat (length lits)) in
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let L := (plit |-> primR Tint 1$m (Vint literal))%I in
    let A := (buffer |-> arrayR Tint (fun v => primR Tint qlit (Vint v)) lits)%I in
    let Levels := (table |-> arrayR stock_var_type (stock_reason_level_cell qvar qlvl) levels)%I in
    let Table := stock_var_tableR solver table qv qvb qve (Z.of_nat (length levels)) in
    let result := stock_reason_max_prefix literal levels lits 0 (length lits) in
    denoteModule stock_caller_tu ** denoteModule stock_reason_level_tu **
    Arg ** Header ** Count ** O ** L ** A ** Levels ** Table **
    (Forall rp : ptr, Arg -* Header -* Count -* O -* L -* A -* Levels -* Table -*
      rp |-> primR Tint 1$m (Vint result) -* K (ReturnVal rp))
    |-- wp_block stock_reason_level_tu ρ stock_reason_scan_tail K.
  Proof.
    intros Hthis Hreason Hlit Htype Hsize Hpositive Hliteral Hlevels Hvalues
      Arg Header Count O L A Levels Table result.
    iIntros "(#HC & #HM & Harg & Hheader & Hcount & HO & HL & HA & Hlevels & Htable & HK)".
    unfold stock_reason_scan_tail. rewrite wp_block_unfold wp_decls_eq /=.
    iModIntro. iNext. iIntros (res).
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    iApply wp_op_int; [exact int_bound_0|]. iIntros "Hacc".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hacc".
    iApply (ft_nop_id stock_reason_level_tu).
    do 2 iModIntro. iNext. iModIntro.
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro.
    iApply (wp_stock_reason_scope_arrays (Rbind "res" res ρ)
      solver reason clause buffer plit res table qo qc qb qn qv qvb qve qvar qlvl qlit sz literal 0
      lits levels with "[$HC $HM $Harg $Hheader $Hcount $HO $HL $HA $Hlevels $Htable $Hacc HK]");
      [exact Hthis|exact Hreason|exact Hlit|reflexivity|exact Hsize|exact Hpositive|exact Hliteral|
       exact int_bound_0|exact Hlevels|exact Hvalues|].
    iIntros "Harg Hheader Hcount HO HL HA Hlevels Htable Hacc".
    rewrite /Kseq /Kseq_inner /=.
    iApply wp_block_fupd_mono.
    iApply (wp_stock_reason_max_return with "[$Hacc Harg Hheader Hcount HO HL HA Hlevels Htable HK]");
      [reflexivity|exact Htype|].
    iIntros (rp) "Hacc Hret".
    rewrite /Kfree /Kfree_inner /= -interp_intro_seq -interp_intro_id -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Hacc". iFrame "Hacc".
    iApply ("HK" with "Harg Hheader Hcount HO HL HA Hlevels Htable Hret").
  Qed.
End ReasonScanReturn.

Definition stock_reason_null_test :=
  Eunop Unot (Ecast Cptr2bool stock_assign_current_reason) Tbool.
Definition stock_reason_entry_test :=
  Eseqor stock_reason_null_test stock_assign_from_external.
Definition stock_reason_current_level :=
  Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed stock_internal_class)))
    (field_name.Id "level") false Tint).
Definition stock_reason_entry :=
  Sif None None stock_reason_entry_test (Sreturn (Some stock_reason_current_level)) Sskip.
Definition stock_reason_level_ast :=
  Build_Method Tint stock_internal_class QM [("lit", Tint); ("reason", stock_clause_ptr)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq (stock_reason_entry :: stock_reason_scan_tail)))).

Lemma stock_reason_level_in_tu :
  stock_reason_level_tu.(symbols) !! stock_reason_level_name = Some (Omethod stock_reason_level_ast).
Proof. rewrite stock_reason_level_lookup_in_combined. vm_compute. reflexivity. Qed.

Section ReasonEntryTest.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_reason_argR (arg reason : ptr) :=
    (arg |-> primR stock_clause_ptr 1$m (Vptr reason))%I.

  Local Lemma wp_stock_reason_entry_read ρ (arg reason : ptr) K :
    _local ρ "reason" = arg ->
    stock_reason_argR arg reason **
    (stock_reason_argR arg reason -* K (Vptr reason) FreeTemps.id)
    |-- wp_operand stock_reason_level_tu ρ stock_assign_current_reason K.
  Proof.
    intros Harg. iIntros "[HR HK]".
    unfold stock_assign_current_reason. iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_var.
    rewrite Harg. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to stock_clause_ptr arg) with "HR") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vptr reason). iSplit.
    - iExists (cQp.mk false 1). iFrame "HR".
    - iApply ("HK" with "HR").
  Qed.

  Theorem wp_stock_reason_entry_test ρ (solver arg reason external : ptr) qo qe equal K :
    _this ρ = solver -> _local ρ "reason" = arg ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let R := stock_reason_argR arg reason in
    let E := stock_assign_external_reasonR solver qe external in
    let IsNull := bool_decide (reason = nullptr) in
    let Cmp := (if IsNull then emp else ptr_comparable reason external equal)%I in
    O ** R ** E ** Cmp **
    (Forall ft, [| ft_nop stock_reason_level_tu ft |] -* O -* R -* E -*
      K (Vbool (IsNull || equal)) ft)
    |-- wp_operand stock_reason_level_tu ρ stock_reason_entry_test K.
  Proof.
    intros Hthis Harg O R E IsNull Cmp.
    iIntros "(HO & HR & HE & Hcmp & HK)".
    unfold stock_reason_entry_test. iApply wp_operand_seqor.
    unfold stock_reason_null_test. iApply wp_operand_unop. iApply wp_operand_cast_ptr2bool.
    iApply (wp_stock_reason_entry_read with "[$HR HO HE Hcmp HK]"); [exact Harg|].
    iIntros "HR".
    unfold IsNull, Cmp. destruct (decide (reason = nullptr)) as [Hnull|Hnonnull].
    - rewrite (bool_decide_false (reason <> nullptr) (fun H => H Hnull)).
      iEval (unfold IsNull; rewrite (bool_decide_true _ Hnull)) in "HK".
      iExists (Vbool true). iSplitR; [iPureIntro; apply eval_not_bool|].
      iApply ("HK" with "[] HO HR HE"). iPureIntro. apply ft_nop_id.
    - rewrite (bool_decide_true (reason <> nullptr) Hnonnull).
      iEval (unfold IsNull; rewrite (bool_decide_false _ Hnonnull)) in "HK".
      iEval (unfold Cmp, IsNull; rewrite (bool_decide_false _ Hnonnull)) in "Hcmp".
      iExists (Vbool false). iSplitR; [iPureIntro; apply eval_not_bool|].
      cbn [is_true orb].
      iApply (wp_operand_frame _ stock_propagation_tu stock_reason_level_tu ρ stock_assign_from_external
        (fun v ft => ([| v = Vbool equal |] ** [| ft_nop stock_propagation_tu ft |] ** O ** R ** E)%I) _
        stock_propagation_sub_reason with "[HK] [Hcmp HO HR HE]").
      + iIntros (v ft) "(%Hv & %Hft & HO & HR & HE)". subst v.
        assert (Hlift : ft_nop stock_reason_level_tu ft).
        { intros Goal. iIntros "HG".
          iApply (interp_frame_strong stock_propagation_tu stock_reason_level_tu ft Goal Goal
            with "[] [HG]"); [exact stock_propagation_sub_reason|iIntros "$"|now iApply Hft]. }
        destruct equal; cbn [is_true].
        all: iApply ("HK" with "[%] HO HR HE"); apply ft_nop_seq; [exact Hlift|apply ft_nop_id].
      + iApply (wp_stock_assign_from_external ρ solver arg reason external qo qe equal
          with "[$Hcmp $HO $HR $HE]"); [exact Hthis|exact Harg|].
        iIntros (ft Hft) "HO HR HE". iFrame. iPureIntro. auto.
  Qed.
End ReasonEntryTest.

Section ReasonLevelMethod.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_reason_current_return ρ (solver : ptr) qo level (K : Kpred) :
    _this ρ = solver -> get_return_type ρ = Tint ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let L := stock_trail_levelR solver level in
    O ** L ** (Forall rp : ptr, O -* L -* rp |-> primR Tint 1$m (Vint level) -* K (ReturnVal rp))
    |-- wp stock_reason_level_tu ρ (Sreturn (Some stock_reason_current_level)) K.
  Proof.
    intros Hthis Htype O L. iIntros "(HO & HL & HK)".
    iApply wp_return. rewrite Htype.
    iIntros (rp).
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    unfold stock_reason_current_level.
    iApply (wp_op_field_int _ _ stock_internal_class "level" false solver 1 qo level
      with "[$HL $HO HK]"); [exact Hthis|].
    iIntros "HL HO Hret". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hret".
    iApply (ft_nop_id stock_reason_level_tu). iNext.
    iApply ("HK" with "HO HL Hret").
  Qed.

  Local Lemma wp_stock_reason_level_with_scan (solver plit arg reason external : ptr)
      qo qe equal level literal scanned (Scan : mpred) (Q : ptr -> epred) :
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let R := stock_reason_argR arg reason in
    let E := stock_assign_external_reasonR solver qe external in
    let L := stock_trail_levelR solver level in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    let IsNull := bool_decide (reason = nullptr) in
    let Fallback := (IsNull || equal)%bool in
    let Cmp := (if IsNull then emp else ptr_comparable reason external equal)%I in
    (Fallback = false -> forall ρ (K : Kpred), _this ρ = solver -> _local ρ "reason" = arg ->
      _local ρ "lit" = plit -> get_return_type ρ = Tint ->
      O ** R ** I ** Scan ** (Forall rp : ptr, O -* R -* I -* Scan -*
        rp |-> primR Tint 1$m (Vint scanned) -* K (ReturnVal rp))
      |-- wp_block stock_reason_level_tu ρ stock_reason_scan_tail K) ->
    O ** R ** E ** L ** I ** Cmp ** Scan **
    (Forall rp : ptr, O -* R -* E -* L -* I -* Scan -*
      rp |-> primR Tint 1$m (Vint (if Fallback then level else scanned)) -* Q rp)
    |-- wp_method stock_reason_level_tu stock_reason_level_ast [solver; plit; arg] Q.
  Proof.
    intros O R E L I IsNull Fallback Cmp Hscan.
    set (Post := (Forall rp : ptr, O -* R -* E -* L -* I -* Scan -*
      rp |-> primR Tint 1$m (Vint (if Fallback then level else scanned)) -* Q rp)%I).
    set (P := (O ** R ** E ** L ** I ** Scan ** Post)%I).
    iIntros "(HO & HR & HE & HL & HI & Hcmp & HS & HQ)".
    iApply wp_method_intro. unfold stock_reason_level_ast. cbn -[stock_reason_scan_tail stock_reason_entry].
    iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [HO HR HE HL HI Hcmp HS HQ]");
      [iIntros (rt); iApply Kmeth_to_Kcleanup|].
    unfold stock_reason_entry.
    iApply (wp_block_if stock_reason_level_tu _ _ _ _ stock_reason_scan_tail (Kmeth Q)
      Fallback (Cmp ** P)%I P).
    - intros Ke. iIntros "((Hcmp & HO & HR & HE & HL & HI & HS & HQ) & HK)".
      iApply (wp_stock_reason_entry_test with "[$HO $HR $HE $Hcmp HL HI HS HQ HK]");
        [reflexivity|reflexivity|].
      iIntros (ft Hft) "HO HR HE".
      iApply ("HK" with "[%] [HO HR HE HL HI HS HQ]"); [exact Hft|].
      unfold P. iFrame.
    - intros Hfallback. iIntros "(HO & HR & HE & HL & HI & HS & HQ)".
      iApply (wp_stock_reason_current_return with "[$HO $HL HR HE HI HS HQ]");
        [reflexivity|reflexivity|].
      iIntros (rp) "HO HL Hret".
      iEval (unfold Post; rewrite Hfallback) in "HQ".
      rewrite /Kseq /Kseq_inner /=. iApply Kmeth_val_ret.
      iApply ("HQ" with "HO HR HE HL HI HS Hret").
    - intros Hfallback. iApply wp_skip_seq.
      iIntros "(HO & HR & HE & HL & HI & HS & HQ)".
      iApply (Hscan Hfallback with "[$HO $HR $HI $HS HE HL HQ]");
        [reflexivity|reflexivity|reflexivity|reflexivity|].
      iIntros (rp) "HO HR HI HS Hret".
      iEval (unfold Post; rewrite Hfallback) in "HQ".
      iApply Kmeth_val_ret. iApply ("HQ" with "HO HR HE HL HI HS Hret").
    - unfold P. iFrame.
  Qed.
End ReasonLevelMethod.

Section NativeAssignmentLevel.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_reason_clause_dataR
      (solver reason buffer table : ptr) qc qb qn qv qvb qve qvar qlvl qlit (lits levels : list Z) :=
    (denoteModule stock_caller_tu ** denoteModule stock_reason_level_tu **
     stock_reason_clause_headerR reason buffer qc qb **
     stock_reason_clause_countR reason qn (Z.of_nat (length lits)) **
     buffer |-> arrayR Tint (fun v => primR Tint qlit (Vint v)) lits **
     table |-> arrayR stock_var_type (stock_reason_level_cell qvar qlvl) levels **
     stock_var_tableR solver table qv qvb qve (Z.of_nat (length levels)))%I.

  Theorem wp_stock_assignment_level_native (solver plit arg reason external buffer table : ptr)
      qo qe qc qb qn qv qvb qve qvar qlvl qlit sz equal level literal (lits levels : list Z) (Q : ptr -> epred) :
    let IsNull := bool_decide (reason = nullptr) in
    let Fallback := (IsNull || equal)%bool in
    (Fallback = false ->
      size_of σ Tint = Some sz /\ (0 < sz)%N /\ int_bound literal /\ List.Forall int_bound levels /\
      (forall k v, lits !! k = Some v -> -2147483647 <= v <= 2147483647 /\ Z.abs v < Z.of_nat (length levels))) ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let R := stock_reason_argR arg reason in
    let E := stock_assign_external_reasonR solver qe external in
    let L := stock_trail_levelR solver level in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    let Cmp := (if IsNull then emp else ptr_comparable reason external equal)%I in
    let Scan := (if Fallback then emp else
      stock_reason_clause_dataR solver reason buffer table qc qb qn qv qvb qve qvar qlvl qlit lits levels)%I in
    let Result := if Fallback then level else stock_reason_max_prefix literal levels lits 0 (length lits) in
    O ** R ** E ** L ** I ** Cmp ** Scan **
    (Forall rp : ptr, O -* R -* E -* L -* I -* Scan -* rp |-> primR Tint 1$m (Vint Result) -* Q rp)
    |-- wp_method stock_reason_level_tu stock_reason_level_ast [solver; plit; arg] Q.
  Proof.
    intros IsNull Fallback Hbounds O R E L I Cmp Scan Result.
    apply (wp_stock_reason_level_with_scan solver plit arg reason external qo qe equal level literal
      (stock_reason_max_prefix literal levels lits 0 (length lits)) Scan Q).
    intros Hfallback ρ K Hthis Hreason Hlit Htype.
    change (Fallback = false) in Hfallback.
    destruct (Hbounds Hfallback) as (Hsize & Hpositive & Hliteral & Hlevels & Hindex).
    iIntros "(HO & HR & HI & HS & HK)".
    iEval (unfold Scan; rewrite Hfallback) in "HS".
    iDestruct "HS" as "(#HC & #HM & HB & HN & HA & Hlevels & HV)".
    iApply (wp_stock_reason_scan_tail ρ solver arg reason buffer plit table qo qc qb qn qv qvb qve
      qvar qlvl qlit sz literal lits levels K
      with "[$HC $HM $HR $HB $HN $HO $HI $HA $Hlevels $HV HK]");
      [exact Hthis|exact Hreason|exact Hlit|exact Htype|exact Hsize|exact Hpositive|exact Hliteral|
       exact Hlevels|exact Hindex|].
    iIntros (rp) "HR HB HN HO HI HA Hlevels HV Hret".
    iApply ("HK" with "HO HR HI [HB HN HA Hlevels HV] Hret").
    unfold Scan, stock_reason_clause_dataR. rewrite Hfallback. iFrame "∗ #".
  Qed.
End NativeAssignmentLevel.

Section AssignmentLevelCall.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_level_literal_argument ρ (plit : ptr) literal K :
    _local ρ "lit" = plit ->
    let I (p : ptr) : mpred := (p |-> primR Tint 1$m (Vint literal))%I in
    I plit ** (Forall p, I plit -* I p -* K p FreeTemps.id)
    |-- call.wp_arg stock_reason_level_tu ρ Tint (stock_read_local_int "lit") K.
  Proof.
    intros Hlit I. iIntros "[HI HK]".
    cbn [call.wp_arg]. iIntros (p).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    unfold stock_read_local_int. iApply (wp_op_local_int with "[$HI HK]"); [exact Hlit|].
    iIntros "HI HA". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HA".
    iApply ("HK" with "HI HA").
  Qed.

  Local Lemma wp_stock_level_reason_argument ρ (pr reason : ptr) K :
    _local ρ "reason" = pr ->
    let R (p : ptr) : mpred := stock_reason_argR p reason in
    R pr ** (Forall p, R pr -* R p -* K p FreeTemps.id)
    |-- call.wp_arg stock_reason_level_tu ρ stock_clause_ptr stock_assign_current_reason K.
  Proof.
    intros Hreason R. iIntros "[HR HK]".
    cbn [call.wp_arg]. iIntros (p).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_reason_entry_read with "[$HR HK]"); [exact Hreason|].
    iIntros "HR HB". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HB".
    iApply ("HK" with "HR HB").
  Qed.

  Local Lemma wp_stock_level_arguments ρ (plit pr reason : ptr) literal K :
    _local ρ "lit" = plit -> _local ρ "reason" = pr ->
    let I (p : ptr) : mpred := (p |-> primR Tint 1$m (Vint literal))%I in
    let R (p : ptr) : mpred := stock_reason_argR p reason in
    I plit ** R pr ** (Forall a b ft, [| ft_nop stock_reason_level_tu ft |] -*
      I plit -* R pr -* I a -* R b -* K [a; b] ft)
    |-- WPE.nd_seqs' 2
      [call.wp_arg stock_reason_level_tu ρ Tint (stock_read_local_int "lit");
       call.wp_arg stock_reason_level_tu ρ stock_clause_ptr stock_assign_current_reason] K.
  Proof.
    intros Hlit Hreason I R. iIntros "(HI & HR & HK)". simpl.
    iIntros (pre post arg Hargs).
    destruct pre as [|dummy [|extra [|more ?]]]; inversion Hargs; subst post arg; simpl.
    - iApply (wp_stock_level_literal_argument with "[$HI HR HK]"); [exact Hlit|].
      iIntros (a) "HI HA". iIntros (pre post arg Hargs2).
      destruct pre as [|nested [|rest ?]]; inversion Hargs2; subst post arg; simpl.
      iApply (wp_stock_level_reason_argument with "[$HR HI HA HK]"); [exact Hreason|].
      iIntros (b) "HR HB". iApply ("HK" with "[] HI HR HA HB").
      iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
    - iApply (wp_stock_level_reason_argument with "[$HR HI HK]"); [exact Hreason|].
      iIntros (b) "HR HB". iIntros (pre post arg Hargs2).
      destruct pre as [|nested [|rest ?]]; inversion Hargs2; subst post arg; simpl.
      iApply (wp_stock_level_literal_argument with "[$HI HR HB HK]"); [exact Hlit|].
      iIntros (a) "HI HA". iApply ("HK" with "[] HI HR HA HB").
      iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Local Lemma wp_stock_assignment_level_call_with
      ρ (solver plit pr reason : ptr) qo literal result (Before After : mpred) K :
    _this ρ = solver -> _local ρ "lit" = plit -> _local ρ "reason" = pr ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let I (p : ptr) : mpred := (p |-> primR Tint 1$m (Vint literal))%I in
    let R (p : ptr) : mpred := stock_reason_argR p reason in
    (forall a b (Q : ptr -> epred), O ** I a ** R b ** Before **
      (Forall rp : ptr, O -* I a -* R b -* After -* rp |-> primR Tint 1$m (Vint result) -* Q rp)
      |-- wp_method stock_reason_level_tu stock_reason_level_ast [solver; a; b] Q) ->
    denoteModule stock_reason_level_tu ** O ** I plit ** R pr ** Before **
    (Forall ft, [| ft_nop stock_reason_level_tu ft |] -* O -* I plit -* R pr -* After -* K (Vint result) ft)
    |-- wp_operand stock_reason_level_tu ρ stock_assign_level_from_reason K.
  Proof.
    intros Hthis Hlit Hreason O I R Hmethod.
    iIntros "(#HM & HO & HI & HR & HP & HK)".
    unfold stock_assign_level_from_reason. iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hver : language_version stock_reason_level_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply (wp_this_read_arrow stock_reason_level_tu ρ stock_internal_class solver qo false
      with "[$HO HI HR HP HK]"); [exact Hthis|].
    iIntros "HO".
    iApply (wp_stock_level_arguments with "[$HI $HR HO HP HK]"); [exact Hlit|exact Hreason|].
    iIntros (a b ft Hft) "HI HR HA HB". unfold dispatch. cbn. iNext.
    iApply (denoteModule_wp_mfptr stock_reason_level_tu stock_reason_level_name stock_reason_level_ast
      stock_internal_class Tint [Tint; stock_clause_ptr] [solver; a; b]
      with "[$HM HO HI HR HA HB HP HK]");
      [exact stock_reason_level_in_tu|reflexivity|eexists; reflexivity|].
    iApply (Hmethod with "[$HO $HA $HB $HP HI HR HK]").
    iIntros (rp) "HO HA HB HP Hret".
    rewrite -!interp_intro_seq -!interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (unfold R, stock_reason_argR; rewrite primR_anyR) in "HB". iFrame "HB".
    iApply primR_destroy_val_int. iFrame "HA".
    iApply interp_intro_id. rewrite operand_receive.unlock. iExists (Vint result).
    iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hret". iFrame "Hret".
    iApply ("HK" with "[%] HO HI HR HP").
    exact (ft_nop_seq stock_reason_level_tu _ _ Hft (ft_nop_id _)).
  Qed.
End AssignmentLevelCall.

Section NativeAssignmentLevelCall.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_assignment_level_call ρ (solver plit pr reason external buffer table : ptr)
      qo qe qc qb qn qv qvb qve qvar qlvl qlit sz equal level literal (lits levels : list Z) K :
    _this ρ = solver -> _local ρ "lit" = plit -> _local ρ "reason" = pr ->
    let IsNull := bool_decide (reason = nullptr) in
    let Fallback := (IsNull || equal)%bool in
    (Fallback = false ->
      size_of σ Tint = Some sz /\ (0 < sz)%N /\ int_bound literal /\ List.Forall int_bound levels /\
      (forall k v, lits !! k = Some v -> -2147483647 <= v <= 2147483647 /\ Z.abs v < Z.of_nat (length levels))) ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    let R := stock_reason_argR pr reason in
    let E := stock_assign_external_reasonR solver qe external in
    let L := stock_trail_levelR solver level in
    let Cmp := (if IsNull then emp else ptr_comparable reason external equal)%I in
    let Scan := (if Fallback then emp else
      stock_reason_clause_dataR solver reason buffer table qc qb qn qv qvb qve qvar qlvl qlit lits levels)%I in
    let Result := if Fallback then level else stock_reason_max_prefix literal levels lits 0 (length lits) in
    denoteModule stock_reason_level_tu ** O ** I ** R ** E ** L ** Cmp ** Scan **
    (Forall ft, [| ft_nop stock_reason_level_tu ft |] -* O -* I -* R -* E -* L -* Scan -* K (Vint Result) ft)
    |-- wp_operand stock_reason_level_tu ρ stock_assign_level_from_reason K.
  Proof.
    intros Hthis Hlit Hreason IsNull Fallback Hbounds O I R E L Cmp Scan Result.
    iIntros "(#HM & HO & HI & HR & HE & HL & Hcmp & HS & HK)".
    iApply (wp_stock_assignment_level_call_with ρ solver plit pr reason qo literal Result
      (E ** L ** Cmp ** Scan)%I (E ** L ** Scan)%I K
      Hthis Hlit Hreason with "[$HM $HO $HI $HR $HE $HL $Hcmp $HS HK]").
    - intros a b Q. iIntros "(HO & HI & HR & (HE & HL & Hcmp & HS) & HK)".
      iApply (wp_stock_assignment_level_native solver a b reason external buffer table
        qo qe qc qb qn qv qvb qve qvar qlvl qlit sz equal level literal lits levels Q Hbounds
        with "[$HO $HR $HE $HL $HI $Hcmp $HS HK]").
      iIntros (rp) "HO HR HE HL HI HS Hret".
      iApply ("HK" with "HO HI HR [$HE $HL $HS] Hret").
    - iIntros (ft Hft) "HO HI HR (HE & HL & HS)".
      iApply ("HK" with "[%] HO HI HR HE HL HS"); exact Hft.
  Qed.
End NativeAssignmentLevelCall.

Definition stock_assign_store_reason_level :=
  Sexpr (Eassign stock_assign_lit_level stock_assign_level_from_reason Tint).

Lemma stock_assign_store_reason_level_in_tu :
  stock_reason_level_tu.(symbols) !! stock_search_assign_name = Some (Omethod stock_search_assign_ast) /\
  exists no_reason decision,
    nth_error stock_assign_body 10 = Some
      (Sif None None stock_assign_has_no_reason no_reason
        (Sif None None stock_assign_is_decision decision stock_assign_store_reason_level)).
Proof.
  split; [vm_compute; reflexivity|].
  change (exists no_reason decision,
    nth_error (skipn 8 stock_assign_body) 2 = Some
      (Sif None None stock_assign_has_no_reason no_reason
        (Sif None None stock_assign_is_decision decision stock_assign_store_reason_level))).
  rewrite stock_assign_reason_prefix_in_tu. do 2 eexists. reflexivity.
Qed.

Section StoreAssignmentLevel.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_assign_store_level_with ρ (pl : ptr) rhs result (Before After : mpred) (K : Kpred) :
    _local ρ "lit_level" = pl ->
    (forall Ke, Before ** (Forall ft, [| ft_nop stock_reason_level_tu ft |] -* After -* Ke (Vint result) ft)
      |-- wp_operand stock_reason_level_tu ρ rhs Ke) ->
    Before ** pl |-> uninitR Tint 1$m **
    (After -* pl |-> primR Tint 1$m (Vint result) -* K Normal)
    |-- wp stock_reason_level_tu ρ (Sexpr (Eassign stock_assign_lit_level rhs Tint)) K.
  Proof.
    intros Hlocal Hcall. iIntros "(HP & Hinit & HK)".
    iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of is_bf_glvalue].
    iApply wp_lval_assign.
    assert (Hver : language_version stock_reason_level_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver /=. unfold WPE.Mseq.
    iApply (Hcall with "[$HP Hinit HK]").
    iIntros (ft Hft) "HP".
    unfold stock_assign_lit_level. iApply wp_lval_var.
    rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (observe (type_ptr Tint pl) with "Hinit") as "#HT".
    iAssert (reference_to Tint pl) as "#Href".
    { iApply (reference_to_intro with "[] []").
      - iApply (type_ptr_strict_valid with "HT").
      - rewrite has_type_ptr'. iSplitR.
        + iApply strict_valid_valid. iApply (type_ptr_strict_valid with "HT").
        + iApply (type_ptr_aligned_pure with "HT"). }
    iEval (rewrite uninitR_anyR) in "Hinit". iSplitR; [iExact "Href"|]. iFrame "Hinit".
    iIntros "Hnew". iDestruct (tptstoR_primR_int with "Hnew") as "Hnew".
    iApply (ft_nop_seq stock_reason_level_tu _ _ (ft_nop_id _) Hft).
    iApply ("HK" with "HP Hnew").
  Qed.

  Theorem wp_stock_assign_store_reason_level ρ (solver plit pr pl reason external buffer table : ptr)
      qo qe qc qb qn qv qvb qve qvar qlvl qlit sz equal level literal (lits levels : list Z) (K : Kpred) :
    _this ρ = solver -> _local ρ "lit" = plit -> _local ρ "reason" = pr -> _local ρ "lit_level" = pl ->
    let IsNull := bool_decide (reason = nullptr) in
    let Fallback := (IsNull || equal)%bool in
    (Fallback = false ->
      size_of σ Tint = Some sz /\ (0 < sz)%N /\ int_bound literal /\ List.Forall int_bound levels /\
      (forall k v, lits !! k = Some v -> -2147483647 <= v <= 2147483647 /\ Z.abs v < Z.of_nat (length levels))) ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    let R := stock_reason_argR pr reason in
    let E := stock_assign_external_reasonR solver qe external in
    let L := stock_trail_levelR solver level in
    let Cmp := (if IsNull then emp else ptr_comparable reason external equal)%I in
    let Scan := (if Fallback then emp else
      stock_reason_clause_dataR solver reason buffer table qc qb qn qv qvb qve qvar qlvl qlit lits levels)%I in
    let Result := if Fallback then level else stock_reason_max_prefix literal levels lits 0 (length lits) in
    denoteModule stock_reason_level_tu ** O ** I ** R ** E ** L ** Cmp ** Scan ** pl |-> uninitR Tint 1$m **
    (O -* I -* R -* E -* L -* Scan -* pl |-> primR Tint 1$m (Vint Result) -* K Normal)
    |-- wp stock_reason_level_tu ρ stock_assign_store_reason_level K.
  Proof.
    intros Hthis Hlit Hreason Hlocal IsNull Fallback Hbounds O I R E L Cmp Scan Result.
    set (Before := (denoteModule stock_reason_level_tu ** O ** I ** R ** E ** L ** Cmp ** Scan)%I).
    set (After := (O ** I ** R ** E ** L ** Scan)%I).
    iIntros "(#HM & HO & HI & HR & HE & HL & Hcmp & HS & Hinit & HK)".
    iApply (wp_stock_assign_store_level_with ρ pl stock_assign_level_from_reason Result Before After K Hlocal
      with "[HO HI HR HE HL Hcmp HS Hinit HK]").
    - intros Ke. iIntros "((#HM & HO & HI & HR & HE & HL & Hcmp & HS) & HK)".
      iApply (wp_stock_assignment_level_call ρ solver plit pr reason external buffer table
        qo qe qc qb qn qv qvb qve qvar qlvl qlit sz equal level literal lits levels Ke
        Hthis Hlit Hreason Hbounds with "[$HM $HO $HI $HR $HE $HL $Hcmp $HS HK]").
      iIntros (ft Hft) "HO HI HR HE HL HS".
      iApply ("HK" with "[%] [$HO $HI $HR $HE $HL $HS]"); exact Hft.
    - iSplitL "HO HI HR HE HL Hcmp HS"; [unfold Before; iFrame "∗ #"|].
      iFrame "Hinit". iIntros "(HO & HI & HR & HE & HL & HS) Hnew".
      iApply ("HK" with "HO HI HR HE HL HS Hnew").
  Qed.
End StoreAssignmentLevel.

Section AssignmentReasonTests.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_assign_null_test ρ (pr reason : ptr) K :
    _local ρ "reason" = pr ->
    let R := stock_reason_argR pr reason in
    R ** (Forall ft, [| ft_nop stock_reason_level_tu ft |] -* R -*
      K (Vbool (bool_decide (reason = nullptr))) ft)
    |-- wp_operand stock_reason_level_tu ρ stock_assign_has_no_reason K.
  Proof.
    intros Hlocal R. iIntros "[HR HK]".
    unfold stock_assign_has_no_reason. iApply wp_operand_unop. iApply wp_operand_cast_ptr2bool.
    iApply (wp_stock_reason_entry_read with "[$HR HK]"); [exact Hlocal|].
    iIntros "HR". destruct (decide (reason = nullptr)) as [Hnull|Hnonnull].
    - rewrite (bool_decide_false (reason <> nullptr) (fun H => H Hnull)).
      iEval (rewrite (bool_decide_true _ Hnull)) in "HK".
      iExists (Vbool true). iSplitR; [iPureIntro; apply eval_not_bool|].
      iApply ("HK" with "[] HR"). iPureIntro. apply ft_nop_id.
    - rewrite (bool_decide_true (reason <> nullptr) Hnonnull).
      iEval (rewrite (bool_decide_false _ Hnonnull)) in "HK".
      iExists (Vbool false). iSplitR; [iPureIntro; apply eval_not_bool|].
      iApply ("HK" with "[] HR"). iPureIntro. apply ft_nop_id.
  Qed.

  Local Lemma wp_stock_assign_compare_decision ρ (pr reason decision : ptr) qr equal K :
    _local ρ "reason" = pr ->
    let R := stock_reason_argR pr reason in
    let G := stock_decision_reasonR qr decision in
    ptr_comparable reason decision equal ** R ** G **
    (Forall ft, [| ft_nop stock_reason_level_tu ft |] -* R -* G -* K (Vbool equal) ft)
    |-- wp_operand stock_reason_level_tu ρ stock_assign_is_decision K.
  Proof.
    intros Hlocal R G. iIntros "(Hcmp & HR & HG & HK)".
    iDestruct (observe (has_type (Vptr reason) stock_clause_ptr) with "HR") as "#HTR".
    iDestruct (observe (has_type (Vptr decision) stock_clause_ptr) with "HG") as "#HTG".
    assert (Hcmp : (ptr_comparable reason decision equal ** has_type (Vptr reason) stock_clause_ptr **
      has_type (Vptr decision) stock_clause_ptr)%I |--
      eval_binop stock_reason_level_tu Beq stock_clause_ptr stock_clause_ptr Tbool
        (Vptr reason) (Vptr decision) (Vbool equal) ** True).
    { iIntros "H". iSplitL "H"; [|done]. iRight.
      iAssert (eval_binop_impure stock_reason_level_tu Beq stock_clause_ptr stock_clause_ptr Tbool
        (Vptr reason) (Vptr decision) (Vbool equal) ** True)%I with "[H]" as "H".
      { unfold stock_clause_ptr. rewrite -eval_ptr_eq. iExact "H". }
      iDestruct "H" as "[$ _]". }
    assert (Hread : forall Ke,
      G ** (G -* Ke (Vptr decision) FreeTemps.id)
      |-- wp_operand stock_reason_level_tu ρ (Ecast Cl2r (Eglobal stock_decision_reason_name stock_clause_ptr)) Ke).
    { intros Ke. iIntros "[HG HK]".
      iApply (wp_operand_frame _ stock_propagation_tu stock_reason_level_tu ρ _
        (fun v ft => ([| v = Vptr decision |] ** [| ft = FreeTemps.id |] ** G)%I) Ke
        stock_propagation_sub_reason with "[HK] [HG]").
      - iIntros (v ft) "(%Hv & %Hft & HG)". subst v ft. iApply ("HK" with "HG").
      - iApply (wp_stock_decision_reason with "[$HG]").
        iIntros "HG". iFrame. by iSplit. }
    unfold stock_assign_is_decision. iApply wp_operand_binop; [reflexivity|].
    iApply eval2_intro. iSplit.
    - iApply (wp_stock_reason_entry_read with "[$HR Hcmp HG HK]"); [exact Hlocal|].
      iIntros "HR". iApply (Hread with "[$HG Hcmp HR HK]"). iIntros "HG".
      iExists (Vbool equal). iSplitL "Hcmp".
      + iApply Hcmp. iFrame "Hcmp #".
      + iApply ("HK" with "[] HR HG"). iPureIntro. apply ft_nop_seq; apply ft_nop_id.
    - iApply (Hread with "[$HG Hcmp HR HK]"). iIntros "HG".
      iApply (wp_stock_reason_entry_read with "[$HR Hcmp HG HK]"); [exact Hlocal|].
      iIntros "HR". iExists (Vbool equal). iSplitL "Hcmp".
      + iApply Hcmp. iFrame "Hcmp #".
      + iApply ("HK" with "[] HR HG"). iPureIntro. apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Local Lemma wp_stock_assign_clear_reason_slot ρ (pr reason : ptr) (K : Kpred) :
    _local ρ "reason" = pr ->
    stock_reason_argR pr reason ** (stock_reason_argR pr nullptr -* K Normal)
    |-- wp stock_reason_level_tu ρ (Sexpr stock_assign_clear_reason) K.
  Proof.
    intros Hlocal. iIntros "[HR HK]".
    unfold stock_assign_clear_reason. iApply wp_expr. iNext. unfold wp_discard.
    cbn [valcat_of is_bf_glvalue]. iApply wp_lval_assign.
    assert (Hver : language_version stock_reason_level_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver /=. unfold WPE.Mseq.
    iApply wp_operand_cast_null; [reflexivity|].
    cbn [wp_discard valcat_of type_of is_value_type].
    iApply (wp_op_int _ _ 0); [exact int_bound_0|].
    iApply wp_lval_var. rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to stock_clause_ptr pr) with "HR") as "#Href".
    iSplitR; [iExact "Href"|].
    iEval (unfold stock_reason_argR; rewrite primR_anyR) in "HR". iFrame "HR".
    iIntros "HR". iEval (rewrite tptsto_fuzzyR_intro tptsto_fuzzyR_Vxxx_primR //) in "HR".
    iApply (ft_nop_seq stock_reason_level_tu _ _ (ft_nop_id _) (ft_nop_id _)).
    iApply ("HK" with "HR").
  Qed.

  Theorem wp_stock_assign_normalize_reason ρ (pr pl reason : ptr) level (K : Kpred) :
    _local ρ "lit_level" = pl -> _local ρ "reason" = pr ->
    let L := (pl |-> primR Tint 1$m (Vint level))%I in
    let R p := stock_reason_argR pr p in
    L ** R reason ** (L -* R (if Z.eqb level 0 then nullptr else reason) -*
      wp_block stock_reason_level_tu ρ (skipn 12 stock_assign_body) K)
    |-- wp_block stock_reason_level_tu ρ (stock_assign_zero_level :: skipn 12 stock_assign_body) K.
  Proof.
    intros Hlit Hreason L R. unfold stock_assign_zero_level.
    set (zero := Z.eqb level 0).
    set (P := (L ** R reason ** (L -* R (if zero then nullptr else reason) -*
      wp_block stock_reason_level_tu ρ (skipn 12 stock_assign_body) K))%I).
    iApply (wp_block_if _ _ _ _ _ _ _ zero P P).
    - intros Ke. iIntros "((HL & HR & Hrest) & HK)".
      iApply wp_operand_unop. iApply wp_operand_cast_int2bool.
      unfold stock_assign_lit_level.
      iApply (wp_op_local_int with "[$HL HR Hrest HK]"); [exact Hlit|].
      iIntros "HL". iExists (Vbool zero). iSplitR.
      + iPureIntro. unfold zero. destruct (Z.eqb_spec level 0) as [->|Hnonzero].
        * rewrite (bool_decide_false (0 <> 0) ltac:(lia)). apply eval_not_bool.
        * rewrite (bool_decide_true (level <> 0) Hnonzero). apply eval_not_bool.
      + iApply ("HK" with "[] [$HL $HR $Hrest]"). iPureIntro. apply ft_nop_id.
    - intros Hz. iIntros "(HL & HR & Hrest)".
      iApply (wp_stock_assign_clear_reason_slot with "[$HR HL Hrest]"); [exact Hreason|].
      iIntros "HR". rewrite /Kseq /Kseq_inner /=.
      iEval (rewrite Hz) in "Hrest". iApply ("Hrest" with "HL HR").
    - intros Hnz. iApply wp_skip_seq. iIntros "(HL & HR & Hrest)".
      iEval (rewrite Hnz) in "Hrest". iApply ("Hrest" with "HL HR").
  Qed.
End AssignmentReasonTests.

Section AssignChooseLevel.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_assign_select_reason ρ (pl pr reason sentinel : ptr) qr decision
      result (Before After : mpred) (K : Kpred) :
    _local ρ "lit_level" = pl -> _local ρ "reason" = pr ->
    let R p := stock_reason_argR pr p in
    let G := stock_decision_reasonR qr sentinel in
    let Null := bool_decide (reason = nullptr) in
    let Cmp := (if Null then emp else ptr_comparable reason sentinel decision)%I in
    let Level := if Null then 0 else result in
    let NewReason := if Null || decision then nullptr else reason in
    (Null = true -> Before |-- After) ->
    (Null = false -> forall (K' : Kpred),
      R reason ** pl |-> uninitR Tint 1$m ** Before **
      (R NewReason -* pl |-> primR Tint 1$m (Vint result) -* After -* K' Normal)
      |-- wp stock_reason_level_tu ρ
        (if decision then stock_assign_decision_body else stock_assign_store_reason_level) K') ->
    R reason ** G ** Cmp ** pl |-> uninitR Tint 1$m ** Before **
    (R NewReason -* G -* pl |-> primR Tint 1$m (Vint Level) -* After -* K Normal)
    |-- wp stock_reason_level_tu ρ stock_assign_choose_level K.
  Proof.
    intros Hlit Hreason R G Null Cmp Level NewReason Hnull Hnonnull.
    iIntros "(HR & HG & Hcmp & Hinit & HP & HK)".
    unfold stock_assign_choose_level. iApply wp_if. cbn [pre_stmt]. iNext. unfold wp_test.
    iApply (wp_stock_assign_null_test with "[$HR HG Hcmp Hinit HP HK]"); [exact Hreason|].
    iIntros (ft Hft) "HR". iApply Hft.
    destruct Null eqn:Hn; unfold Null in Hn; rewrite Hn; cbn.
    - iEval (cbn [Level NewReason orb]) in "HK".
      assert (Heq : reason = nullptr) by (apply (proj1 (bool_decide_eq_true _)); exact Hn).
      iApply (wp_stock_assign_store_level_with ρ pl (Eint 0 Tint) 0 Before After K Hlit
        with "[$HP $Hinit HR HG HK]").
      + intros Ke. iIntros "[HP HK]". iApply (wp_op_int _ _ 0); [exact int_bound_0|].
        iApply ("HK" with "[] [HP]"); [iPureIntro; apply ft_nop_id|].
        iApply (Hnull eq_refl with "HP").
      + iIntros "HP HL". rewrite -Heq. iApply ("HK" with "HR HG HL HP").
    - iEval (cbn [Cmp]) in "Hcmp".
      iApply wp_if. cbn [pre_stmt]. iNext. unfold wp_test.
      iApply (wp_stock_assign_compare_decision with "[$Hcmp $HR $HG Hinit HP HK]"); [exact Hreason|].
      iIntros (ft' Hft') "HR HG". iApply Hft'.
      iEval (cbn [Level]) in "HK".
      destruct decision; cbn [is_true];
        iApply (Hnonnull eq_refl K with "[$HR $Hinit $HP HG HK]");
        iIntros "HR HL HP"; iApply ("HK" with "HR HG HL HP").
  Qed.
End AssignChooseLevel.

Section NativeAssignmentReasonChoice.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_choose_decision_level ρ (solver pl pr reason : ptr) qo level (K : Kpred) :
    _this ρ = solver -> _local ρ "lit_level" = pl -> _local ρ "reason" = pr ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let L := stock_trail_levelR solver level in
    let R p := stock_reason_argR pr p in
    O ** L ** R reason ** pl |-> uninitR Tint 1$m **
    (O -* L -* R nullptr -* pl |-> primR Tint 1$m (Vint level) -* K Normal)
    |-- wp stock_reason_level_tu ρ stock_assign_decision_body K.
  Proof.
    intros Hthis Hlit Hreason O L R. iIntros "(HO & HL & HR & Hinit & HK)".
    iApply (wp_frame stock_propagation_tu stock_reason_level_tu ρ _ K K
      stock_propagation_sub_reason with "[] [HO HL HR Hinit HK]").
    - iIntros (rt) "$".
    - iApply (wp_stock_assign_decision_body with "[$HO $HL $HR $Hinit HK]");
        [exact Hthis|exact Hlit|exact Hreason|].
      iExact "HK".
  Qed.

  Theorem wp_stock_assign_reason_choices ρ (solver plit pr pl reason sentinel external buffer table : ptr)
      qo qd qe qc qb qn qv qvb qve qvar qlvl qlit sz decision equal current literal (lits levels : list Z) (K : Kpred) :
    _this ρ = solver -> _local ρ "lit" = plit -> _local ρ "reason" = pr -> _local ρ "lit_level" = pl ->
    let Null := bool_decide (reason = nullptr) in
    let SkipCall := (Null || decision)%bool in
    let SkipScan := (SkipCall || equal)%bool in
    (SkipScan = false ->
      size_of σ Tint = Some sz /\ (0 < sz)%N /\ int_bound literal /\ List.Forall int_bound levels /\
      (forall k v, lits !! k = Some v -> -2147483647 <= v <= 2147483647 /\ Z.abs v < Z.of_nat (length levels))) ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    let R p := stock_reason_argR pr p in
    let G := stock_decision_reasonR qd sentinel in
    let E := stock_assign_external_reasonR solver qe external in
    let L := stock_trail_levelR solver current in
    let CmpDecision := (if Null then emp else ptr_comparable reason sentinel decision)%I in
    let CmpExternal := (if SkipCall then emp else ptr_comparable reason external equal)%I in
    let Scan := (if SkipScan then emp else
      stock_reason_clause_dataR solver reason buffer table qc qb qn qv qvb qve qvar qlvl qlit lits levels)%I in
    let Level := if Null then 0 else if decision || equal then current else
      stock_reason_max_prefix literal levels lits 0 (length lits) in
    let ChosenReason := if SkipCall then nullptr else reason in
    denoteModule stock_reason_level_tu ** O ** I ** R reason ** G ** E ** L ** CmpDecision ** CmpExternal ** Scan **
    pl |-> uninitR Tint 1$m **
    (O -* I -* R ChosenReason -* G -* E -* L -* Scan -* pl |-> primR Tint 1$m (Vint Level) -* K Normal)
    |-- wp stock_reason_level_tu ρ stock_assign_choose_level K.
  Proof.
    intros Hthis Hlit Hreason Hlocal Null SkipCall SkipScan Hbounds O I R G E L CmpDecision CmpExternal Scan Level ChosenReason.
    set (Data := (denoteModule stock_reason_level_tu ** O ** I ** E ** L ** Scan)%I).
    set (Before := (Data ** CmpExternal)%I).
    set (Result := if decision || equal then current else stock_reason_max_prefix literal levels lits 0 (length lits)).
    iIntros "(#HM & HO & HI & HR & HG & HE & HL & Hdecision & Hexternal & HS & Hinit & HK)".
    iApply (wp_stock_assign_select_reason ρ pl pr reason sentinel qd decision Result Before Data K Hlocal Hreason
      with "[HO HI HR HG HE HL Hdecision Hexternal HS Hinit HK]").
    - intros Hnull. iIntros "[HP _]". iExact "HP".
    - intros Hnonnull K'. change (Null = false) in Hnonnull.
      assert (Hnotnull : bool_decide (reason = nullptr) = false) by exact Hnonnull.
      destruct decision eqn:Hd.
      + iIntros "(HR & Hinit & ((#HM & HO & HI & HE & HL & HS) & _) & HK)".
        iApply (wp_stock_choose_decision_level with "[$HO $HL $HR $Hinit HI HE HS HK]");
          [exact Hthis|exact Hlocal|exact Hreason|].
        iIntros "HO HL HR Hnew". iEval (rewrite Hnotnull /=; unfold Result) in "HK".
        iApply ("HK" with "HR Hnew [HO HI HE HL HS]").
        unfold Data. iFrame "∗ #".
      + iIntros "(HR & Hinit & ((#HM & HO & HI & HE & HL & HS) & Hexternal) & HK)".
        iEval (unfold CmpExternal, SkipCall; rewrite Hnonnull /=) in "Hexternal".
        assert (Hskip : SkipScan = equal) by (unfold SkipScan, SkipCall; now rewrite Hnonnull).
        assert (Hcallbounds : Null || equal = false ->
          size_of σ Tint = Some sz /\ (0 < sz)%N /\ int_bound literal /\ List.Forall int_bound levels /\
          (forall k v, lits !! k = Some v -> -2147483647 <= v <= 2147483647 /\ Z.abs v < Z.of_nat (length levels))).
        { rewrite Hnonnull /=. intros Hscan. apply Hbounds. now rewrite Hskip. }
        iApply (wp_stock_assign_store_reason_level ρ solver plit pr pl reason external buffer table
          qo qe qc qb qn qv qvb qve qvar qlvl qlit sz equal current literal lits levels K'
          Hthis Hlit Hreason Hlocal Hcallbounds with "[$HM $HO $HI $HR $HE $HL Hexternal HS $Hinit HK]").
        iSplitL "Hexternal"; [rewrite Hnotnull /=; iExact "Hexternal"|].
        iSplitL "HS".
        { rewrite Hnotnull /= -Hskip. iExact "HS". }
        iIntros "HO HI HR HE HL HS Hnew".
        iEval (rewrite Hnotnull /=) in "HS".
        iApply ("HK" with "[HR] [Hnew] [HO HI HE HL HS]").
        { rewrite Hnotnull /=. iExact "HR". }
        { iEval (rewrite Hnotnull /=) in "Hnew". iExact "Hnew". }
        unfold Data, Scan. rewrite Hskip. iFrame "∗ #".
    - iFrame "HR HG Hdecision Hinit". iSplitL "HO HI HE HL Hexternal HS".
      + unfold Before, Data. iFrame "∗ #".
      + iIntros "HR HG Hnew (_ & HO & HI & HE & HL & HS)".
        iApply ("HK" with "HO HI HR HG HE HL HS Hnew").
  Qed.
End NativeAssignmentReasonChoice.

Section SearchAssignReasonPrefix.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_search_assign_reason_prefix ρ (solver plit pr reason sentinel external buffer table : ptr)
      qo qd qe qc qb qn qv qvb qve qvar qlvl qlit sz decision equal current literal (lits levels : list Z) (K : Kpred) :
    _this ρ = solver -> _local ρ "lit" = plit -> _local ρ "reason" = pr ->
    let Null := bool_decide (reason = nullptr) in
    let SkipCall := (Null || decision)%bool in
    let SkipScan := (SkipCall || equal)%bool in
    (SkipScan = false ->
      size_of σ Tint = Some sz /\ (0 < sz)%N /\ int_bound literal /\ List.Forall int_bound levels /\
      (forall k v, lits !! k = Some v -> -2147483647 <= v <= 2147483647 /\ Z.abs v < Z.of_nat (length levels))) ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    let R p := stock_reason_argR pr p in
    let G := stock_decision_reasonR qd sentinel in
    let E := stock_assign_external_reasonR solver qe external in
    let L := stock_trail_levelR solver current in
    let CmpDecision := (if Null then emp else ptr_comparable reason sentinel decision)%I in
    let CmpExternal := (if SkipCall then emp else ptr_comparable reason external equal)%I in
    let Scan := (if SkipScan then emp else
      stock_reason_clause_dataR solver reason buffer table qc qb qn qv qvb qve qvar qlvl qlit lits levels)%I in
    let Level := if Null then 0 else if decision || equal then current else
      stock_reason_max_prefix literal levels lits 0 (length lits) in
    let StoredReason := if Z.eqb Level 0 || SkipCall then nullptr else reason in
    denoteModule stock_reason_level_tu ** O ** I ** R reason ** G ** E ** L ** CmpDecision ** CmpExternal ** Scan **
    (Forall pl : ptr, O -* I -* R StoredReason -* G -* E -* L -* Scan -* pl |-> primR Tint 1$m (Vint Level) -*
      wp_block stock_reason_level_tu (Rbind "lit_level" pl ρ) (skipn 12 stock_assign_body)
        (Kfree stock_reason_level_tu (FreeTemps.id >*> FreeTemps.delete (Some "lit_level"%pstring) Tint pl)%free K))
    |-- wp_block stock_reason_level_tu ρ (skipn 8 stock_assign_body) K.
  Proof.
    intros Hthis Hlit Hreason Null SkipCall SkipScan Hbounds O I R G E L CmpDecision CmpExternal Scan Level StoredReason.
    iIntros "(#HM & HO & HI & HR & HG & HE & HL & Hdecision & Hexternal & HS & HK)".
    rewrite stock_assign_reason_prefix_in_tu wp_block_unfold wp_decls_eq /=.
    iModIntro. iNext. iIntros (pl).
    iApply default_initialize_intro. cbn. iIntros "Hinit".
    iApply interp_intro_id. do 2 iModIntro. iNext. iModIntro.
    iApply wp_stock_release_assert.
    set (ρ' := Rbind "lit_level" pl ρ).
    set (K' := Kfree stock_reason_level_tu
      (FreeTemps.id >*> FreeTemps.delete (Some "lit_level"%pstring) Tint pl)%free K).
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro.
    iApply (wp_stock_assign_reason_choices ρ' solver plit pr pl reason sentinel external buffer table
      qo qd qe qc qb qn qv qvb qve qvar qlvl qlit sz decision equal current literal lits levels
      _
      Hthis Hlit Hreason eq_refl Hbounds
      with "[$HM $HO $HI $HR $HG $HE $HL $Hdecision $Hexternal $HS $Hinit HK]").
    iIntros "HO HI HR HG HE HL HS Hassigned". rewrite /Kseq /Kseq_inner /=.
    iApply wp_block_fupd_mono.
    iApply (wp_stock_assign_normalize_reason ρ' pr pl _ Level K'
      with "[$Hassigned $HR HO HI HG HE HL HS HK]"); [reflexivity|exact Hreason|].
    iIntros "Hassigned HR".
    assert (Hstore : StoredReason = (if Z.eqb Level 0 then nullptr else if SkipCall then nullptr else reason))
      by (unfold StoredReason; destruct (Z.eqb Level 0); reflexivity).
    iEval (rewrite Hstore) in "HK".
    iApply ("HK" $! pl with "HO HI HR HG HE HL HS Hassigned").
  Qed.
End SearchAssignReasonPrefix.

Section AssignmentEntryInReasonModule.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_reason_mode_call ρ (solver : ptr) qo qp (K : Kpred) :
    _this ρ = solver ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let P := stock_mode_proxyR solver qp in
    denoteModule stock_propagation_tu ** O ** P ** (O -* P -* K Normal)
    |-- wp stock_reason_level_tu ρ stock_assume_mode K.
  Proof.
    intros Hthis O P. iIntros "HP".
    iApply (wp_frame stock_propagation_tu stock_reason_level_tu ρ _ K K
      stock_propagation_sub_reason with "[] [HP]").
    - iIntros (rt) "$".
    - iApply (wp_stock_search_mode_call with "HP"); exact Hthis.
  Qed.

  Local Lemma wp_stock_reason_vidx ρ (solver plit : ptr) qo literal K :
    _this ρ = solver -> _local ρ "lit" = plit -> -2147483647 <= literal <= 2147483647 ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    denoteModule stock_caller_tu ** O ** I **
    (Forall ft, [| ft_nop stock_reason_level_tu ft |] -* O -* I -* K (Vint (Z.abs literal)) ft)
    |-- wp_operand stock_reason_level_tu ρ stock_assign_vidx_call K.
  Proof.
    intros Hthis Hlit Hbounds O I. iIntros "(#HM & HO & HI & HK)".
    unfold stock_assign_vidx_call, stock_read_local_int.
    iApply (wp_stock_const_int_call stock_reason_level_tu ρ solver plit qo 1 literal "lit"
      stock_vidx_name stock_vidx_ast Tint (Z.abs literal) True%I with "[$HM $HO $HI HK]");
      [reflexivity|exact Hthis|exact Hlit|apply stock_vidx_in_tu|reflexivity|eexists; reflexivity|
       reflexivity|reflexivity| |].
    - intros arg Q. iIntros "(HO & _ & HA & HK)".
      iApply (wp_stock_vidx solver arg 1 literal with "[$HA HO HK]"); [exact Hbounds|].
      iIntros (rp) "HA Hret". iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hret".
      iApply ("HK" with "HO [] HA Hret"). done.
    - iIntros (ft Hft) "HO _ HI". iApply ("HK" with "[%] HO HI"); exact Hft.
  Qed.

  Local Lemma wp_stock_reason_external_test ρ (solver pr reason external : ptr) qo qe equal K :
    _this ρ = solver -> _local ρ "reason" = pr ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let R := stock_reason_argR pr reason in
    let E := stock_assign_external_reasonR solver qe external in
    ptr_comparable reason external equal ** O ** R ** E **
    (Forall ft, [| ft_nop stock_reason_level_tu ft |] -* O -* R -* E -* K (Vbool equal) ft)
    |-- wp_operand stock_reason_level_tu ρ stock_assign_from_external K.
  Proof.
    intros Hthis Hlocal O R E. iIntros "(Hcmp & HO & HR & HE & HK)".
    iApply (wp_operand_frame _ stock_propagation_tu stock_reason_level_tu ρ stock_assign_from_external
      (fun v ft => ([| v = Vbool equal |] ** [| ft_nop stock_propagation_tu ft |] ** O ** R ** E)%I) _
      stock_propagation_sub_reason with "[HK] [Hcmp HO HR HE]").
    - iIntros (v ft) "(%Hv & %Hft & HO & HR & HE)". subst v.
      iApply ("HK" with "[%] HO HR HE").
      intros Goal. iIntros "HG".
      iApply (interp_frame_strong stock_propagation_tu stock_reason_level_tu ft Goal Goal
        with "[] [HG]"); [exact stock_propagation_sub_reason|iIntros "$"|now iApply Hft].
    - iApply (wp_stock_assign_from_external ρ solver pr reason external qo qe equal
        with "[$Hcmp $HO $HR $HE]"); [exact Hthis|exact Hlocal|].
      iIntros (ft Hft) "HO HR HE". iFrame. iPureIntro. auto.
  Qed.

  Lemma wp_stock_reason_assign_mode_prefix ρ (solver : ptr) qo qp level rest (K : Kpred) :
    _this ρ = solver ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let Proxy := stock_mode_proxyR solver qp in
    let Level := stock_trail_levelR solver level in
    denoteModule stock_propagation_tu ** O ** Proxy ** Level **
    (O -* Proxy -* Level -* wp_block stock_reason_level_tu ρ rest K)
    |-- wp_block stock_reason_level_tu ρ (stock_assign_mode_guard :: Sskip :: release_assert :: rest) K.
  Proof.
    intros Hthis O Proxy Level.
    set (State := (denoteModule stock_propagation_tu ** O ** Proxy ** Level **
      (O -* Proxy -* Level -* wp_block stock_reason_level_tu ρ rest K))%I).
    assert (Htail : wp_block stock_reason_level_tu ρ rest K |--
      wp_block stock_reason_level_tu ρ (Sskip :: release_assert :: rest) K).
    { iIntros "Hrest".
      rewrite (wp_block_unfold stock_reason_level_tu ρ (Sskip :: release_assert :: rest) K).
      iModIntro. iNext. iModIntro. iApply wp_skip_seq.
      iApply wp_block_fupd_mono. iApply wp_stock_release_assert. iExact "Hrest". }
    change (State |-- wp_block stock_reason_level_tu ρ
      (Sif None None stock_assign_level_test stock_assume_mode Sskip :: Sskip :: release_assert :: rest) K).
    apply (wp_block_if stock_reason_level_tu ρ stock_assign_level_test stock_assume_mode Sskip
      (Sskip :: release_assert :: rest) K (bool_decide (level <> 0)) State State).
    - intros Ktest. iIntros "((#Hmod & HO & HP & HL & Hrest) & HK)".
      unfold stock_assign_level_test. iApply wp_operand_cast_int2bool.
      iApply (wp_op_field_int stock_reason_level_tu ρ stock_internal_class "level"
        false solver 1 qo level with "[$HO $HL HP Hrest HK]"); [exact Hthis|].
      iIntros "HL HO". iApply ("HK" with "[] [$Hmod $HO $HP $HL $Hrest]").
      iPureIntro. apply ft_nop_id.
    - intros _. iIntros "(#Hmod & HO & HP & HL & Hrest)".
      iApply (wp_stock_reason_mode_call ρ solver qo qp with "[$Hmod $HO $HP HL Hrest]"); [exact Hthis|].
      iIntros "HO HP". iApply Htail.
      iApply ("Hrest" with "HO HP HL").
    - intros _. iIntros "(_ & HO & HP & HL & Hrest)".
      iApply wp_skip_seq. iApply Htail.
      iApply ("Hrest" with "HO HP HL").
  Qed.

  Theorem wp_stock_reason_search_assign_after_mode (solver a r : ptr) qo qp level
      (P : mpred) (Q : ptr -> epred) :
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let Proxy := stock_mode_proxyR solver qp in
    let Level := stock_trail_levelR solver level in
    (forall ρ, _this ρ = solver -> _local ρ "lit" = a -> _local ρ "reason" = r ->
      denoteModule stock_propagation_tu ** O ** Proxy ** Level ** P
      |-- wp_block stock_reason_level_tu ρ (skipn 3 stock_assign_body) (Kmeth Q)) ->
    denoteModule stock_propagation_tu ** O ** Proxy ** Level ** P
    |-- wp_method stock_reason_level_tu stock_search_assign_ast [solver; a; r] Q.
  Proof.
    (* The suffix is checked with the actual method exit continuation. *)
    intros O Proxy Level Hsuffix. iIntros "(#Hmod & HO & HP & HL & Hstate)".
    iApply wp_method_intro. unfold stock_search_assign_ast. cbn -[stock_assign_body]. iNext. iApply wp_seq.
    rewrite stock_assign_mode_prefix_in_tu.
    iApply (wp_block_frame with "[] [HO HP HL Hstate]"); [iIntros (rt); iApply Kmeth_to_Kcleanup|].
    iApply (wp_stock_reason_assign_mode_prefix with "[$Hmod $HO $HP $HL Hstate]"); [reflexivity|].
    iIntros "HO HP HL". iApply (Hsuffix with "[$Hmod $HO $HP $HL $Hstate]"); reflexivity.
  Qed.
  Definition stock_reason_assign_local_scope name ty (slot : ptr) (K : Kpred) :=
    Kfree stock_reason_level_tu (FreeTemps.id >*> FreeTemps.delete (Some name) (Tconst ty) slot)%free K.

  Theorem wp_stock_reason_assign_bind_locals ρ (solver plit pr reason external : ptr) qo qe literal equal (K : Kpred) :
    _this ρ = solver -> _local ρ "lit" = plit -> _local ρ "reason" = pr ->
    -2147483647 <= literal <= 2147483647 ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    let R := (pr |-> primR stock_clause_ptr 1$m (Vptr reason))%I in
    let E := stock_assign_external_reasonR solver qe external in
    denoteModule stock_caller_tu ** ptr_comparable reason external equal ** O ** I ** R ** E **
    (Forall (idx from_external : ptr), O -* I -* R -* E -*
      idx |-> primR Tint 1$c (Vint (Z.abs literal)) -*
      from_external |-> primR Tbool 1$c (Vbool equal) -*
      wp_block stock_reason_level_tu (Rbind "from_external" from_external (Rbind "idx" idx ρ))
        (skipn 7 stock_assign_body)
        (stock_reason_assign_local_scope "from_external" Tbool from_external
          (stock_reason_assign_local_scope "idx" Tint idx K)))
    |-- wp_block stock_reason_level_tu ρ (skipn 3 stock_assign_body) K.
  Proof.
    intros Hthis Hlit Hreason Hbounds O I R E.
    iIntros "(#Hmod & Hcmp & HO & HI & HR & HE & HK)".
    rewrite stock_assign_locals_in_tu wp_block_unfold.
    unfold stock_assign_index_decl. rewrite wp_decls_eq /=.
    iModIntro. iNext. iIntros (idx).
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    iApply (wp_stock_reason_vidx with "[$Hmod $HO $HI Hcmp HR HE HK]");
      [exact Hthis|exact Hlit|exact Hbounds|].
    iIntros (ft Hft) "HO HI Hidx". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hidx".
    iApply Hft. do 2 iModIntro. iNext. iModIntro.
    rewrite wp_block_unfold. unfold stock_assign_external_decl. rewrite wp_decls_eq /=.
    iModIntro. iNext. iIntros (from_external).
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    iApply (wp_stock_reason_external_test _ solver pr reason external qo qe equal with "[$Hcmp $HO $HR $HE HI Hidx HK]");
      [exact Hthis|exact Hreason|].
    iIntros (ft' Hft') "HO HR HE Hext".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hext".
    iApply Hft'. do 2 iModIntro. iNext. iModIntro.
    iApply wp_stock_release_assert. iApply wp_stock_release_assert.
    iApply ("HK" with "HO HI HR HE Hidx Hext").
  Qed.

End AssignmentEntryInReasonModule.

Section AssignmentVarInReasonModule.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_reason_assign_var_call ρ (solver pidx buffer : ptr) qo qv qb qe index count K :
    _this ρ = solver -> _local ρ "idx" = pidx -> 0 <= index <= 2147483647 -> index < count ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let I := (pidx |-> primR Tint 1$c (Vint index))%I in
    let V := stock_var_tableR solver buffer qv qb qe count in
    let slot := buffer .[ stock_var_type ! index ] in
    denoteModule stock_caller_tu ** denoteModule stock_propagation_tu ** O ** I ** V **
    reference_to stock_var_type slot **
    (Forall ft, [| ft_nop stock_reason_level_tu ft |] -* O -* I -* V -* K slot ft)
    |-- wp_lval stock_reason_level_tu ρ stock_assign_var_call K.
  Proof.
    intros Hthis Hidx Hbounds Hcount O I V slot.
    iIntros "(#HB & #HM & HO & HI & HV & #Hslot & HK)".
    iApply (wp_lval_frame σ stock_propagation_tu stock_reason_level_tu ρ stock_assign_var_call
      (fun p ft => ([| p = slot |] ** [| ft_nop stock_propagation_tu ft |] ** O ** I ** V)%I) K
      stock_propagation_sub_reason with "[HK] [HO HI HV]").
    - iIntros (p ft) "(%Hp & %Hft & HO & HI & HV)". subst p.
      iApply ("HK" with "[%] HO HI HV").
      intros Goal. iIntros "HG".
      iApply (interp_frame_strong stock_propagation_tu stock_reason_level_tu ft Goal Goal
        with "[] [HG]"); [exact stock_propagation_sub_reason|iIntros "$"|now iApply Hft].
    - iApply (wp_stock_assign_var_call with "[$HB $HM $HO $HI $HV $Hslot]");
        [exact Hthis|exact Hidx|exact Hbounds|exact Hcount|].
      iIntros (ft Hft) "HO HI HV". iFrame. iPureIntro. auto.
  Qed.

  Theorem wp_stock_reason_assign_bind_var ρ (solver pidx buffer : ptr) qo qv qb qe index count (K : Kpred) :
    _this ρ = solver -> _local ρ "idx" = pidx -> 0 <= index <= 2147483647 -> index < count ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let I := (pidx |-> primR Tint 1$c (Vint index))%I in
    let V := stock_var_tableR solver buffer qv qb qe count in
    let slot := buffer .[ stock_var_type ! index ] in
    denoteModule stock_caller_tu ** denoteModule stock_propagation_tu ** O ** I ** V ** reference_to stock_var_type slot **
    (Forall ref : ptr, O -* I -* V -* ref |-> primR stock_var_ref 1$m (Vref slot) -*
      wp_block stock_reason_level_tu (Rbind "v" ref ρ) (skipn 8 stock_assign_body)
        (Kfree stock_reason_level_tu (FreeTemps.id >*> FreeTemps.delete (Some "v"%pstring) stock_var_ref ref)%free K))
    |-- wp_block stock_reason_level_tu ρ (skipn 7 stock_assign_body) K.
  Proof.
    intros Hthis Hidx Hbounds Hcount O I V slot.
    iIntros "(#HB & #HM & HO & HI & HV & #Hslot & HK)".
    rewrite stock_assign_var_decl_in_tu wp_block_unfold.
    unfold stock_assign_var_decl. rewrite wp_decls_eq /=.
    iModIntro. iNext. iIntros (ref).
    cbn [qual_norm]. iApply wp_initialize_unqualified_intro.
    iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_reason_assign_var_call with "[$HB $HM $HO $HI $HV $Hslot HK]");
      [exact Hthis|exact Hidx|exact Hbounds|exact Hcount|].
    iIntros (ft Hft) "HO HI HV Href".
    iApply Hft. do 2 iModIntro. iNext. iModIntro.
    iApply ("HK" with "HO HI HV Href").
  Qed.
End AssignmentVarInReasonModule.

Section AssignmentThroughVarBinding.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_reason_search_assign_through_var (solver plit pr reason external table : ptr)
      qo qp qe qv qb qend level literal count equal (Before : mpred) (Q : ptr -> epred) :
    -2147483647 <= literal <= 2147483647 -> Z.abs literal < count ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let Proxy := stock_mode_proxyR solver qp in
    let L := stock_trail_levelR solver level in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    let R := stock_reason_argR pr reason in
    let E := stock_assign_external_reasonR solver qe external in
    let V := stock_var_tableR solver table qv qb qend count in
    let Slot := table .[ stock_var_type ! Z.abs literal ] in
    (forall ρ (idx from_external ref : ptr),
      _this ρ = solver -> _local ρ "lit" = plit -> _local ρ "reason" = pr ->
      denoteModule stock_reason_level_tu ** O ** Proxy ** L ** I ** R ** E ** V **
      idx |-> primR Tint 1$c (Vint (Z.abs literal)) **
      from_external |-> primR Tbool 1$c (Vbool equal) **
      ref |-> primR stock_var_ref 1$m (Vref Slot) ** Before
      |-- wp_block stock_reason_level_tu
        (Rbind "v" ref (Rbind "from_external" from_external (Rbind "idx" idx ρ)))
        (skipn 8 stock_assign_body)
        (Kfree stock_reason_level_tu (FreeTemps.id >*> FreeTemps.delete (Some "v"%pstring) stock_var_ref ref)%free
          (stock_reason_assign_local_scope "from_external" Tbool from_external
            (stock_reason_assign_local_scope "idx" Tint idx (Kmeth Q))))) ->
    denoteModule stock_reason_level_tu ** denoteModule stock_caller_tu **
    O ** Proxy ** L ** I ** R ** E ** V ** ptr_comparable reason external equal **
    reference_to stock_var_type Slot ** Before
    |-- wp_method stock_reason_level_tu stock_search_assign_ast [solver; plit; pr] Q.
  Proof.
    intros Hliteral Hcount O Proxy L I R E V Slot Htail.
    set (Inputs := (denoteModule stock_reason_level_tu ** denoteModule stock_caller_tu **
      I ** R ** E ** V ** ptr_comparable reason external equal ** reference_to stock_var_type Slot ** Before)%I).
    iIntros "(#HM & #HC & HO & Hproxy & HL & HI & HR & HE & HV & Hcmp & #Hslot & Hbefore)".
    iDestruct (denoteModule_weaken _ _ stock_propagation_sub_reason with "HM") as "#Hp".
    iApply (wp_stock_reason_search_assign_after_mode solver plit pr qo qp level Inputs Q
      with "[$Hp $HO $Hproxy $HL HI HR HE HV Hcmp Hbefore]").
    - intros ρ Hthis Hlit Hreason.
      iIntros "(#Hp & HO & Hproxy & HL & (#HM & #HC & HI & HR & HE & HV & Hcmp & #Hslot & Hbefore))".
      iApply (wp_stock_reason_assign_bind_locals ρ solver plit pr reason external qo qe literal equal
        with "[$HC $Hcmp $HO $HI $HR $HE Hproxy HL HV Hbefore]"); [exact Hthis|exact Hlit|exact Hreason|exact Hliteral|].
      iIntros (idx from_external) "HO HI HR HE Hidx Hext".
      iApply (wp_stock_reason_assign_bind_var _ solver idx table qo qv qb qend (Z.abs literal) count
        with "[$HC $Hp $HO $Hidx $HV $Hslot Hproxy HL HI HR HE Hext Hbefore]");
        [exact Hthis|reflexivity|lia|exact Hcount|].
      iIntros (ref) "HO Hidx HV Href".
      iApply (Htail ρ idx from_external ref Hthis Hlit Hreason
        with "[$HM $HO $Hproxy $HL $HI $HR $HE $HV $Hidx $Hext $Href $Hbefore]").
    - unfold Inputs. iFrame "∗ #".
  Qed.
End AssignmentThroughVarBinding.

Section AssignmentExitScope.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_reason_assign_exit_scope (idx from_external ref pl : ptr) (K : Kpred) :=
    Kfree stock_reason_level_tu (FreeTemps.id >*> FreeTemps.delete (Some "lit_level"%pstring) Tint pl)%free
      (Kfree stock_reason_level_tu (FreeTemps.id >*> FreeTemps.delete (Some "v"%pstring) stock_var_ref ref)%free
        (stock_reason_assign_local_scope "from_external" Tbool from_external
          (stock_reason_assign_local_scope "idx" Tint idx K))).

  Lemma stock_reason_assign_finish_scope (idx from_external ref pl tmp slot : ptr)
      index level sign (K : Kpred) :
    tmp |-> primR Tschar 1$c (Vint sign) **
    pl |-> primR Tint 1$m (Vint level) **
    ref |-> primR stock_var_ref 1$m (Vref slot) **
    from_external |-> primR Tbool 1$c (Vbool false) **
    idx |-> primR Tint 1$c (Vint index) **
    K Normal
    |-- stock_reason_assign_local_scope "tmp" Tschar tmp
      (stock_reason_assign_exit_scope idx from_external ref pl K) Normal.
  Proof.
    iIntros "(Htmp & Hpl & Href & Hext & Hidx & HK)".
    unfold stock_reason_assign_exit_scope, stock_reason_assign_local_scope.
    rewrite /Kfree /Kfree_inner /=.
    rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Htmp". iFrame "Htmp".
    rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Hpl". iFrame "Hpl".
    rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete.
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (rewrite primR_anyR) in "Href". iFrame "Href".
    rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Hext". iFrame "Hext".
    rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Hidx". iFrame "Hidx".
    iExact "HK".
  Qed.
End AssignmentExitScope.

Section NativeAssignmentThroughReason.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_search_assign_through_reason (solver plit pr reason sentinel external buffer table : ptr)
      qo qp qd qe qc qb qn qtab qbegin qend qv qvb qve qvar qlvl qlit
      sz decision equal current literal (lits levels : list Z) (Before : mpred) (Q : ptr -> epred) :
    -2147483647 <= literal <= 2147483647 -> Z.abs literal < Z.of_nat (length levels) ->
    let Null := bool_decide (reason = nullptr) in
    let SkipCall := (Null || decision)%bool in
    let SkipScan := (SkipCall || equal)%bool in
    (SkipScan = false ->
      size_of σ Tint = Some sz /\ (0 < sz)%N /\ int_bound literal /\ List.Forall int_bound levels /\
      (forall k v, lits !! k = Some v -> -2147483647 <= v <= 2147483647 /\ Z.abs v < Z.of_nat (length levels))) ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let Proxy := stock_mode_proxyR solver qp in
    let L := stock_trail_levelR solver current in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    let R p := stock_reason_argR pr p in
    let E := stock_assign_external_reasonR solver qe external in
    let G := stock_decision_reasonR qd sentinel in
    let V := stock_var_tableR solver table qtab qbegin qend (Z.of_nat (length levels)) in
    let Slot := table .[ stock_var_type ! Z.abs literal ] in
    let CmpDecision := (if Null then emp else ptr_comparable reason sentinel decision)%I in
    let CmpExternal := (if SkipCall then emp else ptr_comparable reason external equal)%I in
    let Scan := (if SkipScan then emp else
      stock_reason_clause_dataR solver reason buffer table qc qb qn qv qvb qve qvar qlvl qlit lits levels)%I in
    let Level := if Null then 0 else if decision || equal then current else
      stock_reason_max_prefix literal levels lits 0 (length lits) in
    let StoredReason := if Z.eqb Level 0 || SkipCall then nullptr else reason in
    (forall ρ (idx from_external ref pl : ptr),
      _this ρ = solver -> _local ρ "lit" = plit -> _local ρ "reason" = pr ->
      denoteModule stock_reason_level_tu ** O ** Proxy ** L ** I ** R StoredReason ** E ** V ** G ** Scan **
      idx |-> primR Tint 1$c (Vint (Z.abs literal)) **
      from_external |-> primR Tbool 1$c (Vbool equal) **
      ref |-> primR stock_var_ref 1$m (Vref Slot) **
      pl |-> primR Tint 1$m (Vint Level) ** Before
      |-- wp_block stock_reason_level_tu
        (Rbind "lit_level" pl (Rbind "v" ref (Rbind "from_external" from_external (Rbind "idx" idx ρ))))
        (skipn 12 stock_assign_body)
        (stock_reason_assign_exit_scope idx from_external ref pl (Kmeth Q))) ->
    denoteModule stock_reason_level_tu ** denoteModule stock_caller_tu **
    O ** Proxy ** L ** I ** R reason ** E ** V ** ptr_comparable reason external equal **
    reference_to stock_var_type Slot ** G ** CmpDecision ** CmpExternal ** Scan ** Before
    |-- wp_method stock_reason_level_tu stock_search_assign_ast [solver; plit; pr] Q.
  Proof.
    intros Hliteral Hcount Null SkipCall SkipScan Hbounds O Proxy L I R E G V Slot CmpDecision CmpExternal Scan
      Level StoredReason Htail.
    iIntros "(#HM & #HC & HO & Hproxy & HL & HI & HR & HE & HV & Hcmp & #Hslot & HG & Hdecision & Hexternal & HS & Hbefore)".
    iApply (wp_stock_reason_search_assign_through_var solver plit pr reason external table
      qo qp qe qtab qbegin qend current literal (Z.of_nat (length levels)) equal
      (G ** CmpDecision ** CmpExternal ** Scan ** Before)%I Q Hliteral Hcount
      with "[$HM $HC $HO $Hproxy $HL $HI $HR $HE $HV $Hcmp $Hslot $HG $Hdecision $Hexternal $HS $Hbefore]").
    intros ρ idx from_external ref Hthis Hlit Hreason.
    iIntros "(#HM & HO & Hproxy & HL & HI & HR & HE & HV & Hidx & Hext & Href & HG & Hdecision & Hexternal & HS & Hbefore)".
    iApply (wp_stock_search_assign_reason_prefix (Rbind "v" ref (Rbind "from_external" from_external (Rbind "idx" idx ρ)))
      solver plit pr reason sentinel external buffer table
      qo qd qe qc qb qn qv qvb qve qvar qlvl qlit sz decision equal current literal lits levels _
      Hthis Hlit Hreason Hbounds
      with "[$HM $HO $HI $HR $HG $HE $HL $Hdecision $Hexternal $HS Hproxy HV Hidx Hext Href Hbefore]").
    iIntros (pl) "HO HI HR HG HE HL HS Hpl".
    iApply (Htail ρ idx from_external ref pl Hthis Hlit Hreason
      with "[$HM $HO $Hproxy $HL $HI $HR $HE $HV $HG $HS $Hidx $Hext $Href $Hpl $Hbefore]").
  Qed.
End NativeAssignmentThroughReason.

Section NativeAssignmentRecord.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_reason_get_trail_size ρ (solver buffer : ptr) qo qs qb qe count K :
    _this ρ = solver -> is_Some (size_of σ Tint) -> 0 <= count <= 2147483647 ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let V := stock_trail_extentR solver buffer qs qb qe count in
    denoteModule stock_decision_tu ** denoteModule stock_propagation_tu ** O ** V **
    (Forall ft, [| ft_nop stock_reason_level_tu ft |] -* O -* V -* K (Vint count) ft)
    |-- wp_operand stock_reason_level_tu ρ stock_get_trail_size_call K.
  Proof.
    intros Hthis Hsize Hcount O V.
    iIntros "(#HD & #HM & HO & HV & HK)".
    iApply (wp_operand_frame _ stock_propagation_tu stock_reason_level_tu ρ stock_get_trail_size_call
      (fun v ft => ([| v = Vint count |] ** [| ft_nop stock_propagation_tu ft |] ** O ** V)%I) K
      stock_propagation_sub_reason with "[HK] [HO HV]").
    - iIntros (v ft) "(%Hv & %Hft & HO & HV)". subst v.
      iApply ("HK" with "[%] HO HV").
      intros Goal. iIntros "HG".
      iApply (interp_frame_strong stock_propagation_tu stock_reason_level_tu ft Goal Goal
        with "[] [HG]"); [exact stock_propagation_sub_reason|iIntros "$"|now iApply Hft].
    - iApply (wp_stock_get_trail_size_call with "[$HD $HM $HO $HV]"); [exact Hthis|exact Hsize|exact Hcount|].
      iIntros (ft Hft) "HO HV". iFrame. iPureIntro. auto.
  Qed.

  Theorem wp_stock_reason_publish_var ρ (solver ref pl pr slot buffer reason old_reason : ptr)
      qo qs qb qe previous level old_trail count (K : Kpred) :
    _this ρ = solver -> _local ρ "v" = ref -> _local ρ "lit_level" = pl -> _local ρ "reason" = pr ->
    is_Some (size_of σ Tint) -> 0 <= count <= 2147483647 ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let Trail := stock_trail_extentR solver buffer qs qb qe count in
    let Ref := (ref |-> primR stock_var_ref 1$m (Vref slot))%I in
    let Lv := (pl |-> primR Tint 1$m (Vint level))%I in
    let Reason := stock_reason_argR pr reason in
    denoteModule stock_decision_tu ** denoteModule stock_reason_level_tu ** O ** Trail ** Ref ** Lv ** Reason **
    stock_var_levelR slot previous ** stock_var_trailR slot old_trail ** stock_var_reasonR slot old_reason **
    (O -* Trail -* Ref -* Lv -* Reason -* stock_var_levelR slot level -* stock_var_trailR slot count -*
      stock_var_reasonR slot reason -* wp_block stock_reason_level_tu ρ (skipn 17 stock_assign_body) K)
    |-- wp_block stock_reason_level_tu ρ (skipn 12 stock_assign_body) K.
  Proof.
    intros Hthis Href Hlit Hreason Hsize Hcount O Trail Ref Lv Reason.
    iIntros "(#HD & #HM & HO & Htrail & HR & HL & Hreason & Hlev & Hpos & Hold & HK)".
    iDestruct (denoteModule_weaken _ _ stock_propagation_sub_reason with "HM") as "#HP".
    rewrite stock_assign_var_level_in_tu.
    iApply (wp_stock_assign_write_var_in stock_reason_level_tu ρ ref slot "level" Tint
      (Ecast Cl2r stock_assign_lit_level) (Vint previous) (Vint level) Lv
      with "[$HR $HL $Hlev HO Htrail Hreason Hpos Hold HK]");
      [reflexivity|exact Href|now left|reflexivity| |].
    { intros Ke. iIntros "[HL HK]". unfold stock_assign_lit_level.
      iApply (wp_op_local_int with "[$HL HK]"); [exact Hlit|].
      iIntros "HL". iApply ("HK" with "[] HL"). iPureIntro. apply ft_nop_id. }
    iIntros "HR HL Hlev".
    rewrite stock_assign_var_trail_reason_in_tu.
    set (SizeState := (denoteModule stock_decision_tu ** denoteModule stock_propagation_tu ** O ** Trail)%I).
    iApply (wp_stock_assign_write_var_in stock_reason_level_tu ρ ref slot "trail" Tint stock_get_trail_size_call
      (Vint old_trail) (Vint count) SizeState with "[$HR $Hpos HO Htrail HL Hreason Hlev Hold HK]");
      [reflexivity|exact Href|now left|reflexivity| |].
    { intros Ke. iIntros "((#HD & #HP & HO & Htrail) & HK)".
      iApply (wp_stock_reason_get_trail_size with "[$HD $HP $HO $Htrail HK]");
        [exact Hthis|exact Hsize|exact Hcount|].
      iIntros (ft Hft) "HO Htrail". iApply ("HK" with "[%] [$HD $HP $HO $Htrail]"); exact Hft. }
    iSplitL "HO Htrail"; [unfold SizeState; iFrame "∗ #"|].
    iIntros "HR (_ & _ & HO & Htrail) Hpos".
    iApply (wp_stock_assign_write_var_in stock_reason_level_tu ρ ref slot "reason" stock_clause_ptr
      stock_assign_current_reason (Vptr old_reason) (Vptr reason) Reason
      with "[$HR $Hreason $Hold HO Htrail HL Hlev Hpos HK]");
      [reflexivity|exact Href|now right|reflexivity| |].
    { intros Ke. iIntros "[HR HK]".
      iApply (wp_stock_reason_entry_read with "[$HR HK]"); [exact Hreason|].
      iIntros "HR". iApply ("HK" with "[] HR"). iPureIntro. apply ft_nop_id. }
    iIntros "HR Hreason Hstored". iApply wp_stock_release_assert. iApply wp_stock_release_assert.
    iApply ("HK" with "HO Htrail HR HL Hreason Hlev Hpos Hstored").
  Qed.
End NativeAssignmentRecord.

Section PublishLevelArray.
  Context `{Σ : cpp_logic} {σ : genv}.

  Lemma stock_reason_array_cell_update {A : Type} ty (Rep : A -> Rep) (table : ptr) (levels : list A) k old :
    levels !! k = Some old ->
    let Cell n := (table .[ ty ! Z.of_nat k ] |-> Rep n)%I in
    table |-> arrayR ty (Rep) levels |--
    Cell old ** (Forall updated : A, Cell updated -*
      table |-> arrayR ty (Rep) (<[k := updated]> levels)).
  Proof.
    intros Hlookup Cell.
    unfold Cell.
    rewrite (arrayR_cell Rep ty levels k old (Z.of_nat k) eq_refl Hlookup).
    rewrite !_at_sep !_at_offsetR.
    iIntros "(Hpre & Htype & Hcell & Htail)".

    iSplitL "Hcell"; [iExact "Hcell"|].
    iIntros (updated) "Hcell".
    assert (Hk : (k < length levels)%nat) by (apply lookup_lt_Some in Hlookup; exact Hlookup).
    assert (Hupdated : (<[k := updated]> levels) !! k = Some updated)
      by (apply list_lookup_insert_eq; exact Hk).
    rewrite (arrayR_cell Rep ty (<[k := updated]> levels) k updated (Z.of_nat k) eq_refl Hupdated).
    rewrite take_insert_ge; [|lia].
    assert (Hdrop : drop (S k) (<[k := updated]> levels) = drop (S k) levels).
    { clear Hlookup Hk Hupdated. revert levels. induction k as [|k IH]; intros [|x xs]; cbn; auto. }
    rewrite Hdrop !_at_sep !_at_offsetR. iFrame.
  Qed.

  Theorem wp_stock_reason_publish_var_in_array ρ (solver ref pl pr table buffer reason old_reason : ptr)
      qo qs qb qe qvar k levels previous level old_trail count (K : Kpred) :
    _this ρ = solver -> _local ρ "v" = ref -> _local ρ "lit_level" = pl -> _local ρ "reason" = pr ->
    is_Some (size_of σ Tint) -> 0 <= count <= 2147483647 ->
    levels !! k = Some previous ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let Trail := stock_trail_extentR solver buffer qs qb qe count in
    let Slot := table .[ stock_var_type ! Z.of_nat k ] in
    let Ref := (ref |-> primR stock_var_ref 1$m (Vref Slot))%I in
    let Lv := (pl |-> primR Tint 1$m (Vint level))%I in
    let Reason := stock_reason_argR pr reason in
    let Levels xs := (table |-> arrayR stock_var_type (stock_reason_level_cell qvar (cQp.mk false 1)) xs)%I in
    denoteModule stock_decision_tu ** denoteModule stock_reason_level_tu ** O ** Trail ** Ref ** Lv ** Reason **
    Levels levels ** stock_var_trailR Slot old_trail ** stock_var_reasonR Slot old_reason **
    (O -* Trail -* Ref -* Lv -* Reason -* Levels (<[k := level]> levels) -* stock_var_trailR Slot count -*
      stock_var_reasonR Slot reason -* wp_block stock_reason_level_tu ρ (skipn 17 stock_assign_body) K)
    |-- wp_block stock_reason_level_tu ρ (skipn 12 stock_assign_body) K.
  Proof.
    intros Hthis Href Hlit Hreason Hsize Hcount Hlookup O Trail Slot Ref Lv Reason Levels.
    iIntros "(#HD & #HM & HO & Htrail & HR & HL & Hreason & HA & Hpos & Hold & HK)".
    iDestruct (stock_reason_array_cell_update stock_var_type (stock_reason_level_cell qvar (cQp.mk false 1))
      table levels k previous Hlookup with "HA")
      as "[Hcell Hclose]".
    iEval (unfold stock_reason_level_cell; rewrite _at_sep _at_offsetR) in "Hcell".
    iDestruct "Hcell" as "[Hrecord Hlev]".
    iApply (wp_stock_reason_publish_var ρ solver ref pl pr Slot buffer reason old_reason
      qo qs qb qe previous level old_trail count K
      Hthis Href Hlit Hreason Hsize Hcount
      with "[$HD $HM $HO $Htrail $HR $HL $Hreason $Hlev $Hpos $Hold Hrecord Hclose HK]").
    iIntros "HO Htrail HR HL Hreason Hlev Hpos Hstored".
    iDestruct ("Hclose" $! level with "[Hrecord Hlev]") as "HA".
    { unfold stock_reason_level_cell, stock_var_levelR, stock_var_fieldR.
      rewrite _at_sep _at_offsetR. iFrame. }
    iApply ("HK" with "HO Htrail HR HL Hreason HA Hpos Hstored").
  Qed.
End PublishLevelArray.

Section PublishPropagatedRecord.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_reason_publish_var_with_clause ρ
      (solver ref pl pr clause buffer table trail old_reason : ptr)
      qo qs qtb qte qc qb qn qv qvb qve qvar qlit k lits levels previous level old_trail count (K : Kpred) :
    _this ρ = solver -> _local ρ "v" = ref -> _local ρ "lit_level" = pl -> _local ρ "reason" = pr ->
    is_Some (size_of σ Tint) -> 0 <= count <= 2147483647 ->
    levels !! k = Some previous ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let Trail := stock_trail_extentR solver trail qs qtb qte count in
    let Slot := table .[ stock_var_type ! Z.of_nat k ] in
    let Ref := (ref |-> primR stock_var_ref 1$m (Vref Slot))%I in
    let Lv := (pl |-> primR Tint 1$m (Vint level))%I in
    let Reason := stock_reason_argR pr (if Z.eqb level 0 then nullptr else clause) in
    let Data xs := stock_reason_clause_dataR solver clause buffer table qc qb qn qv qvb qve qvar (cQp.mk false 1) qlit lits xs in
    denoteModule stock_decision_tu ** O ** Trail ** Ref ** Lv ** Reason **
    Data levels ** stock_var_trailR Slot old_trail ** stock_var_reasonR Slot old_reason **
    (O -* Trail -* Ref -* Lv -* Reason -* Data (<[k := level]> levels) -* stock_var_trailR Slot count -*
      stock_var_reasonR Slot (if Z.eqb level 0 then nullptr else clause) -*
      wp_block stock_reason_level_tu ρ (skipn 17 stock_assign_body) K)
    |-- wp_block stock_reason_level_tu ρ (skipn 12 stock_assign_body) K.
  Proof.
    intros Hthis Href Hlit Hreason Hsize Hcount Hk O Trail Slot Ref Lv Reason Data.
    iIntros "(#HD & HO & Htrail & HR & HL & Hreason & Hdata & Hpos & Hold & HK)".
    iDestruct "Hdata" as "(#HC & #HM & Hclause & Hlen & Hlits & HA & Htable)".
    iApply (wp_stock_reason_publish_var_in_array with
      "[$HD $HM $HO $Htrail $HR $HL $Hreason $HA $Hpos $Hold Hclause Hlen Hlits Htable HK]");
      [exact Hthis|exact Href|exact Hlit|exact Hreason|exact Hsize|exact Hcount|exact Hk|].
    iIntros "HO Htrail HR HL Hreason HA Hpos Hstored".
    iApply ("HK" with "HO Htrail HR HL Hreason [Hclause Hlen Hlits HA Htable] Hpos Hstored").
    unfold Data, stock_reason_clause_dataR. rewrite length_insert. iFrame "∗ #".
  Qed.
End PublishPropagatedRecord.

Section PropagatedAssignmentThroughRecord.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_search_assign_clause_through_record
      (solver plit pr clause sentinel external buffer table trail old_reason : ptr)
      qo qp qd qe qc qb qn qtab qbegin qend qv qvb qve qvar qlit qs qtb qte
      sz current literal (lits levels : list Z) previous old_trail count
      (Before : mpred) (Q : ptr -> epred) :
    clause <> nullptr -> -2147483647 <= literal <= 2147483647 ->
    levels !! Z.to_nat (Z.abs literal) = Some previous ->
    size_of σ Tint = Some sz -> (0 < sz)%N -> List.Forall int_bound levels ->
    (forall k v, lits !! k = Some v -> -2147483647 <= v <= 2147483647 /\ Z.abs v < Z.of_nat (length levels)) ->
    0 <= count <= 2147483647 ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let Proxy := stock_mode_proxyR solver qp in
    let L := stock_trail_levelR solver current in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    let R p := stock_reason_argR pr p in
    let E := stock_assign_external_reasonR solver qe external in
    let G := stock_decision_reasonR qd sentinel in
    let V := stock_var_tableR solver table qtab qbegin qend (Z.of_nat (length levels)) in
    let Slot := table .[ stock_var_type ! Z.abs literal ] in
    let Data xs := stock_reason_clause_dataR solver clause buffer table qc qb qn qv qvb qve
      qvar (cQp.mk false 1) qlit lits xs in
    let Trail := stock_trail_extentR solver trail qs qtb qte count in
    let Level := stock_reason_max_prefix literal levels lits 0 (length lits) in
    let Reason := if Z.eqb Level 0 then nullptr else clause in
    (forall ρ (idx from_external ref pl : ptr),
      _this ρ = solver -> _local ρ "lit" = plit -> _local ρ "reason" = pr ->
      denoteModule stock_reason_level_tu ** O ** Proxy ** L ** I ** R Reason ** E ** V ** G **
      Data (<[Z.to_nat (Z.abs literal) := Level]> levels) ** Trail **
      stock_var_trailR Slot count ** stock_var_reasonR Slot Reason **
      idx |-> primR Tint 1$c (Vint (Z.abs literal)) **
      from_external |-> primR Tbool 1$c (Vbool false) **
      ref |-> primR stock_var_ref 1$m (Vref Slot) **
      pl |-> primR Tint 1$m (Vint Level) ** Before
      |-- wp_block stock_reason_level_tu
        (Rbind "lit_level" pl (Rbind "v" ref (Rbind "from_external" from_external (Rbind "idx" idx ρ))))
        (skipn 17 stock_assign_body) (stock_reason_assign_exit_scope idx from_external ref pl (Kmeth Q))) ->
    denoteModule stock_reason_level_tu ** denoteModule stock_caller_tu ** denoteModule stock_decision_tu **
    O ** Proxy ** L ** I ** R clause ** E ** V **
    ptr_comparable clause external false ** ptr_comparable clause external false **
    ptr_comparable clause sentinel false ** reference_to stock_var_type Slot ** G ** Data levels **
    Trail ** stock_var_trailR Slot old_trail ** stock_var_reasonR Slot old_reason ** Before
    |-- wp_method stock_reason_level_tu stock_search_assign_ast [solver; plit; pr] Q.
  Proof.
    intros Hnonnull Hliteral Hlookup Hsize Hpositive Hlevels Hindex Hcount
      O Proxy L I R E G V Slot Data Trail Level Reason Hafter.
    set (Extras := (denoteModule stock_decision_tu ** Trail **
      stock_var_trailR Slot old_trail ** stock_var_reasonR Slot old_reason ** Before)%I).
    assert (Hidx : Z.of_nat (Z.to_nat (Z.abs literal)) = Z.abs literal) by lia.
    assert (Hindex_in_range : Z.abs literal < Z.of_nat (length levels)).
    { apply lookup_lt_Some in Hlookup. lia. }
    assert (Hnull : bool_decide (clause = nullptr) = false) by (apply bool_decide_false; exact Hnonnull).
    assert (Hbounds : size_of σ Tint = Some sz /\ (0 < sz)%N /\ int_bound literal /\ List.Forall int_bound levels /\
       (forall k v, lits !! k = Some v -> -2147483647 <= v <= 2147483647 /\ Z.abs v < Z.of_nat (length levels))).
    { assert (Hlitbound : int_bound literal) by (unfold int_bound; lia). auto. }
    iIntros "(#HM & #HC & #HD & HO & Hproxy & HL & HI & HR & HE & HV & Hcmp & Hext & Hdec & #Hslot & HG & Hdata & Htrail & Hpos & Hold & Hbefore)".
    iApply (wp_stock_search_assign_through_reason solver plit pr clause sentinel external buffer table
      qo qp qd qe qc qb qn qtab qbegin qend qv qvb qve qvar (cQp.mk false 1) qlit
      sz false false current literal lits levels Extras Q Hliteral Hindex_in_range (fun _ => Hbounds)
      with "[$HM $HC $HO $Hproxy $HL $HI $HR $HE $HV $Hcmp $Hslot $HG Hext Hdec Hdata Htrail Hpos Hold Hbefore]").
    - intros ρ idx from_external ref pl Hthis Hlit Hreason.
      rewrite Hnull /= Bool.orb_false_r.
      iIntros "(#HM & HO & Hproxy & HL & HI & HR & HE & HV & HG & Hdata & Hidx & Hext & Href & Hpl &
        (#HD & Htrail & Hpos & Hold & Hbefore))".
      iApply (wp_stock_reason_publish_var_with_clause
        (Rbind "lit_level" pl (Rbind "v" ref (Rbind "from_external" from_external (Rbind "idx" idx ρ))))
        solver ref pl pr clause buffer table trail old_reason
        qo qs qtb qte qc qb qn qv qvb qve qvar qlit (Z.to_nat (Z.abs literal)) lits levels
        previous Level old_trail count _
        Hthis eq_refl eq_refl Hreason (ex_intro _ sz Hsize) Hcount Hlookup
        with "[$HD $HO $Htrail $Hpl $HR $Hdata Href Hpos Hold Hproxy HL HI HE HV HG Hidx Hext Hbefore]").
      rewrite Hidx.
      iFrame "Href Hpos Hold".
      iIntros "HO Htrail Href Hpl HR Hdata Hpos Hstored".
      iApply (Hafter ρ idx from_external ref pl Hthis Hlit Hreason with
        "[$HM $HO $Hproxy $HL $HI $HR $HE $HV $HG $Htrail $Hpos $Hstored $Hidx $Hext $Href $Hpl $Hbefore Hdata]").
      iDestruct "Hdata" as "(#HC & _ & Hd & Hlen & Hlits & HA & Htable)". iFrame "∗ #".
    - rewrite Hnull /=. unfold Extras. iFrame "∗ #".
  Qed.
End PropagatedAssignmentThroughRecord.

Section PropagatedAssignmentThroughCounter.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_search_assign_clause_through_counter
      (solver plit pr clause sentinel external buffer table trail old_reason : ptr)
      qo qp qd qe qc qb qn qtab qbegin qend qv qvb qve qvar qlit qs qtb qte
      sz current literal (lits levels : list Z) previous old_trail count
      (Before Learned : mpred) (Q : ptr -> epred) :
    clause <> nullptr -> -2147483647 <= literal <= 2147483647 ->
    levels !! Z.to_nat (Z.abs literal) = Some previous ->
    size_of σ Tint = Some sz -> (0 < sz)%N -> List.Forall int_bound levels ->
    (forall k v, lits !! k = Some v -> -2147483647 <= v <= 2147483647 /\ Z.abs v < Z.of_nat (length levels)) ->
    0 <= count <= 2147483647 ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let Proxy := stock_mode_proxyR solver qp in
    let L := stock_trail_levelR solver current in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    let R p := stock_reason_argR pr p in
    let E := stock_assign_external_reasonR solver qe external in
    let G := stock_decision_reasonR qd sentinel in
    let V := stock_var_tableR solver table qtab qbegin qend (Z.of_nat (length levels)) in
    let Slot := table .[ stock_var_type ! Z.abs literal ] in
    let Data xs := stock_reason_clause_dataR solver clause buffer table qc qb qn qv qvb qve
      qvar (cQp.mk false 1) qlit lits xs in
    let Trail := stock_trail_extentR solver trail qs qtb qte count in
    let Level := stock_reason_max_prefix literal levels lits 0 (length lits) in
    let Reason := if Z.eqb Level 0 then nullptr else clause in
    (Level = 0 -> forall ρ (Ku : Kpred), _this ρ = solver -> _local ρ "lit" = plit ->
      O ** I ** Before ** (O -* I -* Learned -* Ku Normal)
      |-- wp stock_reason_level_tu ρ stock_assign_learn_unit_call Ku) ->
    (forall ρ (idx from_external ref pl : ptr),
      _this ρ = solver -> _local ρ "lit" = plit -> _local ρ "reason" = pr ->
      denoteModule stock_reason_level_tu ** O ** Proxy ** L ** I ** R Reason ** E ** V ** G **
      Data (<[Z.to_nat (Z.abs literal) := Level]> levels) ** Trail **
      stock_var_trailR Slot count ** stock_var_reasonR Slot Reason **
      idx |-> primR Tint 1$c (Vint (Z.abs literal)) **
      from_external |-> primR Tbool 1$c (Vbool false) **
      ref |-> primR stock_var_ref 1$m (Vref Slot) **
      pl |-> primR Tint 1$m (Vint Level) **
      stock_num_assignedR solver (count + 1) ** (if Z.eqb Level 0 then Learned else Before)
      |-- wp_block stock_reason_level_tu
        (Rbind "lit_level" pl (Rbind "v" ref (Rbind "from_external" from_external (Rbind "idx" idx ρ))))
        (skipn 20 stock_assign_body) (stock_reason_assign_exit_scope idx from_external ref pl (Kmeth Q))) ->
    denoteModule stock_reason_level_tu ** denoteModule stock_caller_tu ** denoteModule stock_decision_tu **
    O ** Proxy ** L ** I ** R clause ** E ** V **
    ptr_comparable clause external false ** ptr_comparable clause external false **
    ptr_comparable clause sentinel false ** reference_to stock_var_type Slot ** G ** Data levels **
    Trail ** stock_var_trailR Slot old_trail ** stock_var_reasonR Slot old_reason ** stock_num_assignedR solver count ** Before
    |-- wp_method stock_reason_level_tu stock_search_assign_ast [solver; plit; pr] Q.
  Proof.
    intros Hnonnull Hliteral Hlookup Hsize Hpositive Hlevels Hindex Hcount
      O Proxy L I R E G V Slot Data Trail Level Reason Hlearn Hafter.
    set (CounterState := (stock_num_assignedR solver count ** Before)%I).
    iIntros "(#HM & #HC & #HD & HO & Hproxy & HL & HI & HR & HE & HV & Hcmp & Hext & Hdec & #Hslot &
      HG & Hdata & Htrail & Hpos & Hold & Hcount & Hbefore)".
    iApply (wp_stock_search_assign_clause_through_record solver plit pr clause sentinel external buffer table trail old_reason
      qo qp qd qe qc qb qn qtab qbegin qend qv qvb qve qvar qlit qs qtb qte sz current literal lits levels previous
      old_trail count CounterState Q Hnonnull Hliteral Hlookup Hsize Hpositive Hlevels Hindex Hcount
      with "[$HM $HC $HD $HO $Hproxy $HL $HI $HR $HE $HV $Hcmp $Hext $Hdec $Hslot $HG Hdata $Htrail $Hpos $Hold
             $Hcount $Hbefore]").
    2: { iDestruct "Hdata" as "(#HC' & _ & Hd & Hlen & Hlits & HA & Htable)"; iFrame "∗ #". }
    intros ρ idx from_external ref pl Hthis Hlit Hreason.
      set (K := stock_reason_assign_exit_scope idx from_external ref pl (Kmeth Q)).
    set (Region := Rbind "lit_level" pl (Rbind "v" ref (Rbind "from_external" from_external (Rbind "idx" idx ρ)))).
    iIntros "(#HM & HO & Hproxy & HL & HI & HR & HE & HV & HG & Hdata & Htrail & Hpos & Hstored &
      Hidx & Hext & Href & Hpl & Hcount & Hbefore)".
    iApply (wp_stock_assign_counter_and_unit_in stock_reason_level_tu Region solver pl from_external qo count Level
      false (I ** Before)%I (I ** Learned)%I K stock_propagation_sub_reason Hthis eq_refl eq_refl ltac:(lia)
      with "[$HO $Hpl $Hext $Hcount $HI $Hbefore Hproxy HL HR HE HV HG Hdata Htrail Hpos Hstored Hidx Href]").
    - intros Hlearns Ku.
      assert (Hzero : Level = 0) by (apply Z.eqb_eq; now rewrite Bool.andb_true_r in Hlearns).
      iIntros "(HO & (HI & HB) & HK)".
      iApply (Hlearn Hzero Region Ku Hthis Hlit with "[$HO $HI $HB HK]").
      iIntros "HO HI HB". iApply ("HK" with "HO [$HI $HB]").
    - iIntros "HO Hpl Hext Hcount Hunit". iEval (rewrite Bool.andb_true_r) in "Hunit".
      iAssert (I ** (if Z.eqb Level 0 then Learned else Before))%I with "[Hunit]" as "[HI Hbefore]".
      { destruct (Z.eqb Level 0); iExact "Hunit". }
      iApply (Hafter ρ idx from_external ref pl Hthis Hlit Hreason with
        "[$HM $HO $Hproxy $HL $HI $HR $HE $HV $HG $Htrail $Hpos $Hstored $Hidx $Hext $Href $Hpl
          $Hcount $Hbefore Hdata]").
      iDestruct "Hdata" as "(#HC' & _ & Hd & Hlen & Hlits & HA & Htable)". iFrame "∗ #".
  Qed.
End PropagatedAssignmentThroughCounter.

Section PropagatedAssignmentBytes.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_reason_assign_values_and_phase ρ (solver plit pidx values saved : ptr)
      qo qv qph qs qb qe ql literal count pold nold old_phase lucky (K : Kpred) :
    _this ρ = solver -> _local ρ "lit" = plit -> _local ρ "idx" = pidx ->
    -2147483647 <= literal <= 2147483647 -> literal <> 0 -> Z.abs literal < count ->
    let idx := Z.abs literal in
    let sign := Z.sgn literal in
    let V := (solver |-> indexed_bufferR stock_internal_class Tschar "vals" qo qv values)%I in
    let L := (plit |-> primR Tint 1$m (Vint literal))%I in
    let I := (pidx |-> primR Tint 1$c (Vint idx))%I in
    let H := stock_phasesR solver qph in
    let F := stock_assign_lucky_phaseR solver ql lucky in
    let S value := stock_saved_phaseR solver saved qs qb qe count idx value in
    denoteModule stock_decision_tu ** denoteModule stock_reason_level_tu **
    reference_to stock_sign_type (_global stock_sign_name) ** V ** L ** I ** H ** F ** S old_phase **
    stock_assignment_byteR values idx pold ** stock_assignment_byteR values (-idx) nold **
    (Forall ptmp : ptr, V -* L -* I -* H -* F -* S (if lucky then old_phase else sign) -*
      ptmp |-> primR Tschar 1$c (Vint sign) -*
      stock_assignment_byteR values idx sign -* stock_assignment_byteR values (-idx) (-sign) -*
      wp_block stock_reason_level_tu (Rbind "tmp" ptmp ρ) (skipn 25 stock_assign_body)
        (stock_reason_assign_local_scope "tmp" Tschar ptmp K))
    |-- wp_block stock_reason_level_tu ρ (skipn 20 stock_assign_body) K.
  Proof.
    intros Hthis Hlit Hidx Hbound Hnonnull Hrange idx sign V L I H F S.
    iIntros "(#HD & #HM & #Hsign & HV & HL & HI & Hph & HF & HS & HP & HN & HK)".
    iDestruct (denoteModule_weaken _ _ stock_propagation_sub_reason with "HM") as "#HPmod".
    iApply (wp_stock_assign_sign_decl_in stock_reason_level_tu
      with "[$HPmod $Hsign $HL HV HI Hph HF HS HP HN HK]");
      [exact stock_propagation_sub_reason|exact Hlit|unfold int_bound; lia|].
    iIntros (ptmp) "HL HB".
    iApply (wp_stock_assign_set_val_in stock_reason_level_tu
      with "[$HPmod $HV $HI $HB $HP $HN HL Hph HF HS HK]");
      [exact stock_propagation_sub_reason|exact Hthis|exact Hidx|reflexivity|unfold idx; lia| |].
    { unfold sign. destruct (Z.lt_trichotomy literal 0) as [Hneg|[Hzero|Hpos]];
      [rewrite Z.sgn_neg|rewrite Hzero|rewrite Z.sgn_pos]; lia. }
    iIntros "HV HI HB HP HN".
    iEval (unfold V, indexed_bufferR; rewrite _at_sep) in "HV".
    iDestruct "HV" as "[HO Hvals]".
    iApply (wp_stock_assign_phase_branch_in stock_reason_level_tu with "[$HD $HO $Hph $HI $HB $HF $HS Hvals HL HP HN HK]");
      [exact stock_propagation_sub_reason|exact Hthis|exact Hidx|reflexivity|unfold idx; lia|unfold int_bound, idx; lia|].
    iIntros "HO Hph HI HB HF HS".
    iApply ("HK" with "[HO Hvals] HL HI Hph HF HS HB HP HN").
    unfold V, indexed_bufferR. rewrite _at_sep. iFrame.
  Qed.
End PropagatedAssignmentBytes.

Section PropagatedAssignmentThroughPhase.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_search_assign_clause_through_phase
      (solver plit pr clause sentinel external buffer table trail old_reason values saved : ptr)
      qo qp qd qe qc qb qn qtab qbegin qend qv qvb qve qvar qlit qs qtb qte qvalues qph qsaved qsb qse qlucky
      sz current literal (lits levels : list Z) previous old_trail count saved_count old_pos old_neg old_phase lucky
      (Before Learned : mpred) (Q : ptr -> epred) :
    clause <> nullptr -> -2147483647 <= literal <= 2147483647 ->
    levels !! Z.to_nat (Z.abs literal) = Some previous ->
    size_of σ Tint = Some sz -> (0 < sz)%N -> List.Forall int_bound levels ->
    (forall k v, lits !! k = Some v -> -2147483647 <= v <= 2147483647 /\ Z.abs v < Z.of_nat (length levels)) ->
    0 <= count <= 2147483647 -> literal <> 0 -> Z.abs literal < saved_count ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let Proxy := stock_mode_proxyR solver qp in
    let L := stock_trail_levelR solver current in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    let R p := stock_reason_argR pr p in
    let E := stock_assign_external_reasonR solver qe external in
    let G := stock_decision_reasonR qd sentinel in
    let V := stock_var_tableR solver table qtab qbegin qend (Z.of_nat (length levels)) in
    let Slot := table .[ stock_var_type ! Z.abs literal ] in
    let Data xs := stock_reason_clause_dataR solver clause buffer table qc qb qn qv qvb qve
      qvar (cQp.mk false 1) qlit lits xs in
    let Trail := stock_trail_extentR solver trail qs qtb qte count in
    let Level := stock_reason_max_prefix literal levels lits 0 (length lits) in
    let Reason := if Z.eqb Level 0 then nullptr else clause in
    let Index := Z.abs literal in
    let Sign := Z.sgn literal in
    let ValuePtr := (solver ,, _field (Field stock_internal_class (field_name.Id "vals"))
      |-> primR (Tptr Tschar) qvalues$m (Vptr values))%I in
    let Phases := stock_phasesR solver qph in
    let Lucky := stock_assign_lucky_phaseR solver qlucky lucky in
    let Saved value := stock_saved_phaseR solver saved qsaved qsb qse saved_count Index value in
    (Level = 0 -> forall ρ (Ku : Kpred), _this ρ = solver -> _local ρ "lit" = plit ->
      O ** I ** Before ** (O -* I -* Learned -* Ku Normal)
      |-- wp stock_reason_level_tu ρ stock_assign_learn_unit_call Ku) ->
    (forall ρ (idx from_external ref pl tmp : ptr),
      _this ρ = solver -> _local ρ "lit" = plit -> _local ρ "reason" = pr ->
      denoteModule stock_reason_level_tu ** O ** Proxy ** L ** I ** R Reason ** E ** V ** G **
      Data (<[Z.to_nat (Z.abs literal) := Level]> levels) ** Trail **
      stock_var_trailR Slot count ** stock_var_reasonR Slot Reason **
      idx |-> primR Tint 1$c (Vint (Z.abs literal)) **
      from_external |-> primR Tbool 1$c (Vbool false) **
      ref |-> primR stock_var_ref 1$m (Vref Slot) **
      pl |-> primR Tint 1$m (Vint Level) **
      tmp |-> primR Tschar 1$c (Vint Sign) **
      ValuePtr ** Phases ** Lucky ** Saved (if lucky then old_phase else Sign) **
      stock_assignment_byteR values Index Sign ** stock_assignment_byteR values (-Index) (-Sign) **
      stock_num_assignedR solver (count + 1) ** (if Z.eqb Level 0 then Learned else Before)
      |-- wp_block stock_reason_level_tu
        (Rbind "tmp" tmp (Rbind "lit_level" pl (Rbind "v" ref (Rbind "from_external" from_external (Rbind "idx" idx ρ)))))
        (skipn 25 stock_assign_body) (stock_reason_assign_local_scope "tmp" Tschar tmp
          (stock_reason_assign_exit_scope idx from_external ref pl (Kmeth Q)))) ->
    denoteModule stock_reason_level_tu ** denoteModule stock_caller_tu ** denoteModule stock_decision_tu **
    O ** Proxy ** L ** I ** R clause ** E ** V **
    ptr_comparable clause external false ** ptr_comparable clause external false **
    ptr_comparable clause sentinel false ** reference_to stock_var_type Slot ** G ** Data levels **
    Trail ** stock_var_trailR Slot old_trail ** stock_var_reasonR Slot old_reason ** stock_num_assignedR solver count **
    reference_to stock_sign_type (_global stock_sign_name) ** ValuePtr ** Phases ** Lucky ** Saved old_phase **
    stock_assignment_byteR values Index old_pos ** stock_assignment_byteR values (-Index) old_neg ** Before
    |-- wp_method stock_reason_level_tu stock_search_assign_ast [solver; plit; pr] Q.
  Proof.
    intros Hnonnull Hliteral Hlookup Hsize Hpositive Hlevels Hindex Hcount Hnonzero Hsaved
      O Proxy L I R E G V Slot Data Trail Level Reason Index Sign ValuePtr Phases Lucky Saved Hlearn Hafter.
    set (Cells := (denoteModule stock_decision_tu ** reference_to stock_sign_type (_global stock_sign_name) ** ValuePtr ** Phases ** Lucky **
      Saved old_phase ** stock_assignment_byteR values Index old_pos ** stock_assignment_byteR values (-Index) old_neg)%I).
    set (Initial := (Cells ** Before)%I).
    set (LearnedState := (Cells ** Learned)%I).
    iIntros "(#HM & #HC & #HD & HO & Hproxy & HL & HI & HR & HE & HV & Hcmp & Hext & Hdec & #Hslot &
      HG & Hdata & Htrail & Hpos & Hold & Hcount & #Hsign & Hvalues & Hph & Hluck & Hsaved & Hplus & Hminus & Hbefore)".
    iApply (wp_stock_search_assign_clause_through_counter solver plit pr clause sentinel external buffer table trail old_reason
      qo qp qd qe qc qb qn qtab qbegin qend qv qvb qve qvar qlit qs qtb qte sz current literal lits levels previous
      old_trail count Initial LearnedState Q Hnonnull Hliteral Hlookup Hsize Hpositive Hlevels Hindex Hcount
      with "[$HM $HC $HD $HO $Hproxy $HL $HI $HR $HE $HV $Hcmp $Hext $Hdec $Hslot $HG Hdata $Htrail $Hpos $Hold
        $Hcount Hvalues Hph Hluck Hsaved Hplus Hminus Hbefore]").
    - intros Hz ρ Ku Hthis Hlit. iIntros "(HO & HI & (Hcells & HB) & HK)".
      iApply (Hlearn Hz ρ Ku Hthis Hlit with "[$HO $HI $HB Hcells HK]").
      iIntros "HO HI HB". iApply ("HK" with "HO HI [$Hcells $HB]").
    - intros ρ idx from_external ref pl Hthis Hlit Hreason.
      set (K := stock_reason_assign_exit_scope idx from_external ref pl (Kmeth Q)).
      set (Region := Rbind "lit_level" pl (Rbind "v" ref (Rbind "from_external" from_external (Rbind "idx" idx ρ)))).
      iIntros "(#HM & HO & Hproxy & HL & HI & HR & HE & HV & HG & Hdata & Htrail & Hpos & Hstored &
        Hidx & Hext & Href & Hpl & Hcount & Hunit)".
      iAssert (Cells ** (if Z.eqb Level 0 then Learned else Before))%I with "[Hunit]" as "[Hcells Hunit]".
      { unfold Level in *; destruct (Z.eqb (stock_reason_max_prefix literal levels lits 0 (length lits)) 0); iExact "Hunit". }
      iDestruct "Hcells" as "(#HD & #Hsign & Hvalues & Hph & Hluck & Hsaved & Hplus & Hminus)".
      iApply (wp_stock_reason_assign_values_and_phase Region solver plit idx values saved
        qo qvalues qph qsaved qsb qse qlucky literal saved_count old_pos old_neg old_phase lucky K
        Hthis Hlit eq_refl Hliteral Hnonzero Hsaved
        with "[$HD $HM $Hsign $HI $Hidx $Hph $Hluck $Hsaved $Hplus $Hminus
          HO Hvalues Hproxy HL HR HE HV HG Hdata Htrail Hpos Hstored Hext Href Hpl Hcount Hunit]").
      iSplitL "HO Hvalues"; [unfold indexed_bufferR, ValuePtr; rewrite _at_sep _at_offsetR; iFrame|].
      iIntros (tmp) "Hvals HI Hidx Hph Hluck Hsaved Htmp Hplus Hminus".
      iEval (unfold indexed_bufferR; rewrite _at_sep _at_offsetR) in "Hvals".
      iDestruct "Hvals" as "[HO Hvalues]".
      iApply (Hafter ρ idx from_external ref pl tmp Hthis Hlit Hreason with
        "[$HM $HO $Hproxy $HL $HI $HR $HE $HV $HG $Htrail $Hpos $Hstored $Hidx $Hext $Href $Hpl
          $Htmp $Hvalues $Hph $Hluck $Hsaved $Hplus $Hminus $Hcount $Hunit Hdata]").
      iDestruct "Hdata" as "(#HC' & _ & Hd & Hlen & Hlits & HA & Htable)". iFrame "∗ #".
    - iDestruct "Hdata" as "(#HC' & _ & Hd & Hlen & Hlits & HA & Htable)".
      unfold Initial, Cells. iFrame "∗ #".
  Qed.
End PropagatedAssignmentThroughPhase.

Section ClauseAssignmentTrailSpare.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_reason_trail_append_spare ρ (solver plit buffer : ptr)
      qo qv qb qc qcap literal index capacity (K : Kpred) :
    _this ρ = solver -> _local ρ "lit" = plit ->
    size_of σ Tint = Some 4%N -> align_of Tint = Some 4%N ->
    0 <= index < capacity -> capacity <= 9223372036854775807 ->
    let Vec := stock_trail_vector_address solver in
    let Slot := buffer .[ Tint ! index ] in
    let Next := buffer .[ Tint ! (index + 1) ] in
    let Cap := buffer .[ Tint ! capacity ] in
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    let Trail n := stock_trail_extentR solver buffer qv qb 1 n in
    let Capacity := stock_trail_capacityR Vec Cap qc qcap in
    let Allocator := reference_to (Tnamed stock_trail_allocator_class) (stock_trail_allocator_ptr Vec) in
    let Annotation := reference_to stock_trail_annotation_leaf_type (_global stock_trail_annotation_leaf_name) in
    Slot <> nullptr ->
    denoteModule stock_reason_level_tu ** O ** I ** Trail index ** Capacity **
    ptr_ord_comparable Slot Cap N.ltb true ** stock_trail_construct_symbols ** Allocator **
    Slot |-> blockR 4 1$m ** Slot |-> alignedR 4 ** valid_ptr Next ** Annotation **
    (O -* I -* Trail (index + 1) -* Capacity -* Allocator -* Annotation -*
      (Exists object, stock_trail_constructedR Slot object literal) -*
      wp_block stock_reason_level_tu ρ (skipn 26 stock_assign_body) K)
    |-- wp_block stock_reason_level_tu ρ (skipn 25 stock_assign_body) K.
  Proof.
    intros Hthis Hlit Hsize Halign Hbounds Hlimit Vec Slot Next Cap O I Trail Capacity Allocator Annotation Hnonnull.
    iIntros "(#HM & HO & HI & Htrail & Hcap & #Hcompare & #Hsymbol & #Halloc & Hblock & Halign & #Hnext & #Hannot & HK)".
    iDestruct (denoteModule_weaken _ _ stock_propagation_sub_reason with "HM") as "#HP".
    iEval (unfold Trail, stock_trail_extentR, stock_libcpp_vector_extentR, indexed_bufferR; rewrite _at_sep _at_offsetR) in "Htrail".
    iDestruct "Htrail" as "([HV Hbegin] & Hend)".
    iApply (wp_stock_assignment_trail_spare_annotated_in stock_reason_level_tu ρ solver plit buffer
      qo qv qb qc qcap literal index capacity K stock_propagation_sub_reason Hthis Hlit Hsize Halign Hbounds Hlimit
      Hnonnull with "[HO HV HI Hend Hcap Hblock Halign Hbegin HK]").
    iSplitR; [iExact "HP"|]. iFrame "HO HV HI".
    iSplitR; [iExact "Hcompare"|]. iFrame "Hend Hcap".
    iSplitR; [iExact "Hsymbol"|]. iSplitR; [iExact "Halloc"|].
    iFrame "Hblock Halign". iSplitR; [iExact "Hnext"|].
    iSplitL "Hbegin"; [unfold stock_trail_annotation_headerR, stock_trail_beginR; iFrame "∗ #"|].
    iIntros "HO HI (HV & Hend & Hcap & #Halloc' & (Hbegin & #Hannot') & Hentry)".
    iApply ("HK" with "HO HI [HV Hbegin Hend] Hcap Halloc' Hannot' Hentry").
    unfold Trail, stock_trail_extentR, stock_libcpp_vector_extentR, indexed_bufferR, stock_trail_beginR, stock_trail_endR.
    rewrite _at_sep _at_offsetR. iFrame.
  Qed.
End ClauseAssignmentTrailSpare.

Section PropagatedAssignmentThroughSpareAppend.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_search_assign_clause_through_spare_append
      (solver plit pr clause sentinel external buffer table trail old_reason values saved : ptr)
      qo qp qd qe qc qb qn qtab qbegin qend qv qvb qve qvar qlit qs qtb qcapacity qendcap qvalues qph qsaved qsb qse qlucky
      sz current literal (lits levels : list Z) previous old_trail count saved_count old_pos old_neg old_phase lucky trail_capacity
      (Before Learned : mpred) (Q : ptr -> epred) :
    clause <> nullptr -> -2147483647 <= literal <= 2147483647 ->
    levels !! Z.to_nat (Z.abs literal) = Some previous ->
    size_of σ Tint = Some sz -> (0 < sz)%N -> List.Forall int_bound levels ->
    (forall k v, lits !! k = Some v -> -2147483647 <= v <= 2147483647 /\ Z.abs v < Z.of_nat (length levels)) ->
    0 <= count <= 2147483647 -> literal <> 0 -> Z.abs literal < saved_count ->
    sz = 4%N -> align_of Tint = Some 4%N ->
    count < trail_capacity -> trail_capacity <= 9223372036854775807 ->
    trail .[ Tint ! count ] <> nullptr ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let Proxy := stock_mode_proxyR solver qp in
    let L := stock_trail_levelR solver current in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    let R p := stock_reason_argR pr p in
    let E := stock_assign_external_reasonR solver qe external in
    let G := stock_decision_reasonR qd sentinel in
    let V := stock_var_tableR solver table qtab qbegin qend (Z.of_nat (length levels)) in
    let Slot := table .[ stock_var_type ! Z.abs literal ] in
    let Data xs := stock_reason_clause_dataR solver clause buffer table qc qb qn qv qvb qve
      qvar (cQp.mk false 1) qlit lits xs in
    let Trail n := stock_trail_extentR solver trail qs qtb 1 n in
    let Vec := stock_trail_vector_address solver in
    let TrailSlot := trail .[ Tint ! count ] in
    let Next := trail .[ Tint ! (count + 1) ] in
    let Cap := trail .[ Tint ! trail_capacity ] in
    let CapState := stock_trail_capacityR Vec Cap qcapacity qendcap in
    let Alloc := reference_to (Tnamed stock_trail_allocator_class) (stock_trail_allocator_ptr Vec) in
    let Annot := reference_to stock_trail_annotation_leaf_type (_global stock_trail_annotation_leaf_name) in
    let Level := stock_reason_max_prefix literal levels lits 0 (length lits) in
    let Reason := if Z.eqb Level 0 then nullptr else clause in
    let Index := Z.abs literal in
    let Sign := Z.sgn literal in
    let ValuePtr := (solver ,, _field (Field stock_internal_class (field_name.Id "vals"))
      |-> primR (Tptr Tschar) qvalues$m (Vptr values))%I in
    let Phases := stock_phasesR solver qph in
    let Lucky := stock_assign_lucky_phaseR solver qlucky lucky in
    let Saved value := stock_saved_phaseR solver saved qsaved qsb qse saved_count Index value in
    (Level = 0 -> forall ρ (Ku : Kpred), _this ρ = solver -> _local ρ "lit" = plit ->
      O ** I ** Before ** (O -* I -* Learned -* Ku Normal)
      |-- wp stock_reason_level_tu ρ stock_assign_learn_unit_call Ku) ->
    (forall ρ (idx from_external ref pl tmp : ptr),
      _this ρ = solver -> _local ρ "lit" = plit -> _local ρ "reason" = pr ->
      denoteModule stock_reason_level_tu ** O ** Proxy ** L ** I ** R Reason ** E ** V ** G **
      Data (<[Z.to_nat (Z.abs literal) := Level]> levels) ** Trail (count + 1) **
      CapState ** Alloc ** Annot ** (Exists object, stock_trail_constructedR TrailSlot object literal) **
      stock_var_trailR Slot count ** stock_var_reasonR Slot Reason **
      idx |-> primR Tint 1$c (Vint (Z.abs literal)) **
      from_external |-> primR Tbool 1$c (Vbool false) **
      ref |-> primR stock_var_ref 1$m (Vref Slot) **
      pl |-> primR Tint 1$m (Vint Level) **
      tmp |-> primR Tschar 1$c (Vint Sign) **
      ValuePtr ** Phases ** Lucky ** Saved (if lucky then old_phase else Sign) **
      stock_assignment_byteR values Index Sign ** stock_assignment_byteR values (-Index) (-Sign) **
      stock_num_assignedR solver (count + 1) ** (if Z.eqb Level 0 then Learned else Before)
      |-- wp_block stock_reason_level_tu
        (Rbind "tmp" tmp (Rbind "lit_level" pl (Rbind "v" ref (Rbind "from_external" from_external (Rbind "idx" idx ρ)))))
        (skipn 26 stock_assign_body) (stock_reason_assign_local_scope "tmp" Tschar tmp
          (stock_reason_assign_exit_scope idx from_external ref pl (Kmeth Q)))) ->
    denoteModule stock_reason_level_tu ** denoteModule stock_caller_tu ** denoteModule stock_decision_tu **
    O ** Proxy ** L ** I ** R clause ** E ** V **
    ptr_comparable clause external false ** ptr_comparable clause external false **
    ptr_comparable clause sentinel false ** reference_to stock_var_type Slot ** G ** Data levels **
    Trail count ** CapState ** Alloc ** Annot ** stock_trail_construct_symbols **
    ptr_ord_comparable TrailSlot Cap N.ltb true ** TrailSlot |-> blockR 4 1$m ** TrailSlot |-> alignedR 4 ** valid_ptr Next **
    stock_var_trailR Slot old_trail ** stock_var_reasonR Slot old_reason ** stock_num_assignedR solver count **
    reference_to stock_sign_type (_global stock_sign_name) ** ValuePtr ** Phases ** Lucky ** Saved old_phase **
    stock_assignment_byteR values Index old_pos ** stock_assignment_byteR values (-Index) old_neg ** Before
    |-- wp_method stock_reason_level_tu stock_search_assign_ast [solver; plit; pr] Q.
  Proof.
    intros Hnonnull Hliteral Hlookup Hsize Hpositive Hlevels Hindex Hcount Hnonzero Hsaved Hsz Halign Hspare Hcapacity Hslot_nonnull
      O Proxy L I R E G V Slot Data Trail Vec TrailSlot Next Cap CapState Alloc Annot Level Reason Index Sign
      ValuePtr Phases Lucky Saved Hlearn Hafter.
    set (Append := (CapState ** Alloc ** Annot ** stock_trail_construct_symbols **
      ptr_ord_comparable TrailSlot Cap N.ltb true ** TrailSlot |-> blockR 4 1$m ** TrailSlot |-> alignedR 4 ** valid_ptr Next)%I).
    iIntros "(#HM & #HC & #HD & HO & Hproxy & HL & HI & HR & HE & HV & Hcmp & Hext & Hdec & #Hslot &
      HG & Hdata & Htrail & Hcap & #Halloc & #Hannot & #Hsymbols & #Hcompare & Hblock & Hal & #Hnext & Hpos &
      Hold & Hcount & #Hsign & Hvals & Hph & Hluck & Hsaved & Hplus & Hminus & Hbefore)".
    iApply (wp_stock_search_assign_clause_through_phase solver plit pr clause sentinel external buffer table trail old_reason values saved
      qo qp qd qe qc qb qn qtab qbegin qend qv qvb qve qvar qlit qs qtb 1 qvalues qph qsaved qsb qse qlucky
      sz current literal lits levels previous old_trail count saved_count old_pos old_neg old_phase lucky
      (Append ** Before)%I (Append ** Learned)%I Q Hnonnull Hliteral Hlookup Hsize Hpositive Hlevels Hindex Hcount Hnonzero Hsaved
      with "[$HM $HC $HD $HO $Hproxy $HL $HI $HR $HE $HV $Hcmp $Hext $Hdec $Hslot $HG $Htrail $Hpos $Hold
        $Hcount $Hsign $Hvals $Hph $Hluck $Hsaved $Hplus $Hminus Hdata Hcap Hblock Hal Hbefore]").
    - intros Hz ρ Ku Hthis Hlit. iIntros "(HO & HI & (Happ & HB) & HK)".
      iApply (Hlearn Hz ρ Ku Hthis Hlit with "[$HO $HI $HB Happ HK]").
      iIntros "HO HI HB". iApply ("HK" with "HO HI [$Happ $HB]").
    - intros ρ idx from_external ref pl tmp Hthis Hlit Hreason.
      set (K := stock_reason_assign_exit_scope idx from_external ref pl (Kmeth Q)).
      set (Region := Rbind "tmp" tmp (Rbind "lit_level" pl (Rbind "v" ref (Rbind "from_external" from_external (Rbind "idx" idx ρ))))).
      iIntros "(#HM & HO & Hproxy & HL & HI & HR & HE & HV & HG & Hdata & Htrail & Hpos & Hstored &
        Hidx & Hext & Href & Hpl & Htmp & Hvals & Hph & Hluck & Hsaved & Hplus & Hminus & Hcount & Hunit)".
      iAssert (Append ** (if Z.eqb Level 0 then Learned else Before))%I with "[Hunit]" as "[Happ Hunit]".
      { unfold Level in *; destruct (Z.eqb (stock_reason_max_prefix literal levels lits 0 (length lits)) 0); iExact "Hunit". }
      iDestruct "Happ" as "(Hcap & #Halloc & #Hannot & #Hsymbols & #Hcompare & Hblock & Hal & #Hnext)".
      iApply (wp_stock_reason_trail_append_spare Region solver plit trail qo qs qtb qcapacity qendcap literal count trail_capacity
        (stock_reason_assign_local_scope "tmp" Tschar tmp K)
        Hthis Hlit (eq_trans Hsize (f_equal Some Hsz)) Halign ltac:(lia) Hcapacity Hslot_nonnull).
      iSplitR; [iExact "HM"|]. iFrame "HO HI Htrail Hcap".
      iSplitR; [iExact "Hcompare"|]. iSplitR; [iExact "Hsymbols"|]. iSplitR; [iExact "Halloc"|].
      iFrame "Hblock Hal". iSplitR; [iExact "Hnext"|]. iSplitR; [iExact "Hannot"|].
      iIntros "HO HI Htrail Hcap #HallocDone #HannotDone Hentry".
      iApply (Hafter ρ idx from_external ref pl tmp Hthis Hlit Hreason with
        "[$HM $HO $Hproxy $HL $HI $HR $HE $HV $HG $Htrail $Hpos $Hstored $Hidx $Hext $Href $Hpl
          $Htmp $Hvals $Hph $Hluck $Hsaved $Hplus $Hminus $Hcount $Hunit $Hcap $HallocDone $HannotDone $Hentry Hdata]").
      iDestruct "Hdata" as "(#HC' & _ & Hd & Hlen & Hlits & HA & Htable)". iFrame "∗ #".
    - iDestruct "Hdata" as "(#HC' & _ & Hd & Hlen & Hlits & HA & Htable)".
      iFrame "Hd Hlen Hlits HA Htable".
      unfold Append. iFrame "∗ #".
  Qed.
End PropagatedAssignmentThroughSpareAppend.

Section CompletePropagatedAssignment.
  Context `{Σ : cpp_logic} {σ : genv}.

  Context (solver clause sentinel external buffer table trail old_reason values saved : ptr)
    (qo qp qd qe qc qb qn qtab qbegin qend qv qvb qve qvar qlit qs qtb qcapacity qendcap qvalues qph qsaved qsb qse qlucky : cQp.t)
    (current literal : Z) (lits levels : list Z) (old_trail count saved_count old_pos old_neg old_phase : Z)
    (lucky : bool) (trail_capacity : Z) (watch_table watches lrat : ptr)
    (qwt qwtb qwte qw qbuf qlv qlb qla qlc qle : cQp.t) (table_count watch_count : Z)
    (lrat_count : nat) (lrat_capacity : Z) (value : nat -> Z) (Before Learned : mpred).

  Let O := (solver |-> structR stock_internal_class qo$m)%I.
  Let Proxy := stock_mode_proxyR solver qp.
  Let L := stock_trail_levelR solver current.
  Let E := stock_assign_external_reasonR solver qe external.
  Let G := stock_decision_reasonR qd sentinel.
  Let V := stock_var_tableR solver table qtab qbegin qend (Z.of_nat (length levels)).
  Let Slot := table .[ stock_var_type ! Z.abs literal ].
  Let Data xs := stock_reason_clause_dataR solver clause buffer table qc qb qn qv qvb qve
      qvar (cQp.mk false 1) qlit lits xs.
  Let Trail n := stock_trail_extentR solver trail qs qtb 1 n.
  Let Vec := stock_trail_vector_address solver.
  Let TrailSlot := trail .[ Tint ! count ].
  Let Next := trail .[ Tint ! (count + 1) ].
  Let Cap := trail .[ Tint ! trail_capacity ].
  Let CapState := stock_trail_capacityR Vec Cap qcapacity qendcap.
  Let Alloc := reference_to (Tnamed stock_trail_allocator_class) (stock_trail_allocator_ptr Vec).
  Let Annot := reference_to stock_trail_annotation_leaf_type (_global stock_trail_annotation_leaf_name).
  Let Level := stock_reason_max_prefix literal levels lits 0 (length lits).
  Let Reason := if Z.eqb Level 0 then nullptr else clause.
  Let Index := Z.abs literal.
  Let Sign := Z.sgn literal.
  Let ValuePtr := (solver ,, _field (Field stock_internal_class (field_name.Id "vals"))
      |-> primR (Tptr Tschar) qvalues$m (Vptr values))%I.
  Let Phases := stock_phasesR solver qph.
  Let Lucky := stock_assign_lucky_phaseR solver qlucky lucky.
  Let Saved value := stock_saved_phaseR solver saved qsaved qsb qse saved_count Index value.
  Let finish := watch_table .[ stock_watch_list_type ! table_count ].
  Let WatchTable := stock_watch_tableR (stock_watch_table_address solver) watch_table finish qwt qwtb qwte.
  Let ws := watch_table .[ stock_watch_list_type ! stock_watch_literal_index (-literal) ].
  Let WatchList := (if bool_decide (table_count = 0) then emp else
      stock_watch_list_lengthR ws qw 1 watch_count **
      ws ,, @o_field σ (Field stock_watch_list_class (field_name.Id "buf"))
        |-> primR (Tptr stock_watch_type) qbuf$m (Vptr watches))%I.
  Let slot := watches .[ stock_watch_type ! 0 ].
  Let WatchReady := (if bool_decide (table_count = 0) then emp else
      if bool_decide (watch_count = 0) then emp else
      reference_to stock_watch_prefetch_type (_global stock_watch_prefetch_name) **
      reference_to stock_watch_type slot)%I.
  Let lvec := stock_lrat_chain_address solver.
  Let LV k := stock_lrat_clear_extentR lvec lrat qlv qlb 1 k.
  Let LP k := stock_lrat_clear_stateR lvec lrat qla qlc value lrat_count k.
  Let LCap := (stock_lrat_capacity_address lvec ,,
      @o_field σ (Field stock_lrat_capacity_class (field_name.Id "__cap_"))
      |-> primR stock_lrat_pointer qle$m (Vptr (lrat .[ Tlonglong ! lrat_capacity ])))%I.
  Let LAnnot := reference_to (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid
      (replicate 4 (Tptr (Tconst Tvoid))))) (_global stock_lrat_contiguous_annotation_name).

  Definition stock_search_assign_clause_spare_before : mpred :=
    (denoteModule stock_caller_tu ** denoteModule stock_decision_tu **
    Proxy ** L ** E ** V **
    ptr_comparable clause external false ** ptr_comparable clause external false **
    ptr_comparable clause sentinel false ** reference_to stock_var_type Slot ** G ** Data levels **
    Trail count ** CapState ** Alloc ** Annot ** stock_trail_construct_symbols **
    ptr_ord_comparable TrailSlot Cap N.ltb true ** TrailSlot |-> blockR 4 1$m ** TrailSlot |-> alignedR 4 ** valid_ptr Next **
    stock_var_trailR Slot old_trail ** stock_var_reasonR Slot old_reason ** stock_num_assignedR solver count **
    reference_to stock_sign_type (_global stock_sign_name) ** ValuePtr ** Phases ** Lucky ** Saved old_phase **
    stock_assignment_byteR values Index old_pos ** stock_assignment_byteR values (-Index) old_neg ** Before **
    WatchTable ** WatchList ** WatchReady ** LAnnot ** LV (Z.of_nat lrat_count) ** LP lrat_count ** LCap)%I.

  Definition stock_search_assign_clause_spare_after : mpred :=
    (WatchTable ** WatchList ** LV 0 ** LP 0%nat ** LCap ** Proxy ** L ** E ** V ** G **
      Data (<[Z.to_nat (Z.abs literal) := Level]> levels) ** Trail (count + 1) **
      CapState ** Alloc ** Annot ** (Exists object, stock_trail_constructedR TrailSlot object literal) **
      stock_var_trailR Slot count ** stock_var_reasonR Slot Reason **
      ValuePtr ** Phases ** Lucky ** Saved (if lucky then old_phase else Sign) **
      stock_assignment_byteR values Index Sign ** stock_assignment_byteR values (-Index) (-Sign) **
      stock_num_assignedR solver (count + 1) **
      (if Z.eqb Level 0 then Learned else Before))%I.

  Theorem wp_stock_search_assign_clause_spare_complete
      (plit pr : ptr) (sz : N) (previous : Z) (lrat_size : N) (Q : ptr -> epred) :
    clause <> nullptr -> -2147483647 <= literal <= 2147483647 ->
    levels !! Z.to_nat (Z.abs literal) = Some previous ->
    size_of σ Tint = Some sz -> (0 < sz)%N -> List.Forall int_bound levels ->
    (forall k v, lits !! k = Some v -> -2147483647 <= v <= 2147483647 /\ Z.abs v < Z.of_nat (length levels)) ->
    0 <= count <= 2147483647 -> literal <> 0 -> Z.abs literal < saved_count ->
    sz = 4%N -> align_of Tint = Some 4%N ->
    count < trail_capacity -> trail_capacity <= 9223372036854775807 ->
    trail .[ Tint ! count ] <> nullptr ->
    size_of σ stock_watch_list_type = Some 24%N -> has_type_prop (Vint watch_count) Tulong ->
    size_of σ Tlonglong = Some lrat_size -> (0 < lrat_size)%N ->
    Z.of_nat lrat_count <= 9223372036854775807 -> 0 <= lrat_capacity <= 9223372036854775807 ->
    (table_count <> 0 -> watch_count <> 0 -> stock_watch_prefetch_contract slot) ->
    (Level = 0 -> forall ρ plit (Ku : Kpred), _this ρ = solver -> _local ρ "lit" = plit ->
      let I := (plit |-> primR Tint 1$m (Vint literal))%I in
      O ** I ** Before ** (O -* I -* Learned -* Ku Normal)
      |-- wp stock_reason_level_tu ρ stock_assign_learn_unit_call Ku) ->
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    let R p := stock_reason_argR pr p in
    denoteModule stock_reason_level_tu ** O ** I ** R clause ** stock_search_assign_clause_spare_before **
    (Forall rp : ptr, O -* I -* pr |-> anyR stock_clause_ptr 1$m -*
      stock_search_assign_clause_spare_after -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_reason_level_tu stock_search_assign_ast [solver; plit; pr] Q.
  Proof.
    intros Hnonnull Hliteral Hlookup Hsize Hpositive Hlevels Hindex Hcount Hnonzero Hsaved Hsz Halign Hspare Hcapacity Hslot_nonnull
      Hwatch_size Hwatch_count Hlrat_size Hlrat_positive Hlrat_bound Hlrat_capacity
      Hprefetch Hlearn I R.
    set (Post := (O ** I ** R Reason ** stock_search_assign_clause_spare_after)%I).
    set (Tail := (denoteModule stock_caller_tu ** WatchTable ** WatchList ** WatchReady **
      LAnnot ** LV (Z.of_nat lrat_count) ** LP lrat_count ** LCap **
      (Forall rp : ptr, Post -* rp |-> primR Tvoid 1$m Vvoid -* Q rp))%I).
    iIntros "(#HM & HO & HI & HR & Hstate & Hreturn)".
    iAssert (Forall rp : ptr, Post -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)%I
      with "[Hreturn]" as "HQ".
    { iIntros (rp) "(HO & HI & HR & Hstate) Hret".
      iEval (unfold R, stock_reason_argR; rewrite primR_anyR) in "HR".
      iApply ("Hreturn" with "HO HI HR Hstate Hret"). }
    iEval (unfold stock_search_assign_clause_spare_before) in "Hstate".
    iDestruct "Hstate" as "(#HC & #HD & Hproxy & HL & HE & HV & Hcmp & Hext & Hdec & #Hslot &
      HG & Hdata & Htrail & Hcap & #Halloc & #Hannot & #Hsymbols & #Hcompare & Hblock & Hal & #Hnext & Hpos &
      Hold & Hcount & #Hsign & Hvals & Hph & Hluck & Hsaved & Hplus & Hminus & Hbefore &
      Htable & Hwatch & Hready & #Hlannot & Hlv & Hlp & Hlcap)".
    iApply (wp_stock_search_assign_clause_through_spare_append
      solver plit pr clause sentinel external buffer table trail old_reason values saved
      qo qp qd qe qc qb qn qtab qbegin qend qv qvb qve qvar qlit qs qtb qcapacity qendcap qvalues qph qsaved qsb qse qlucky
      sz current literal lits levels previous old_trail count saved_count old_pos old_neg old_phase lucky trail_capacity
      (Tail ** Before)%I (Tail ** Learned)%I Q Hnonnull Hliteral Hlookup Hsize Hpositive Hlevels Hindex Hcount Hnonzero Hsaved
      Hsz Halign Hspare Hcapacity Hslot_nonnull).
    - intros Hz ρ Ku Hthis Hlit. iIntros "(HO & HI & (HT & HB) & HK)".
      iApply (Hlearn Hz ρ plit Ku Hthis Hlit with "[$HO $HI $HB HT HK]").
      iIntros "HO HI HB". iApply ("HK" with "HO HI [$HT $HB]").
    - intros ρ idx from_external ref pl tmp Hthis Hlit _.
      iIntros "(#HM & HO & Hproxy & HL & HI & HR & HE & HV & HG & Hdata & Htrail &
        Hcap & #Halloc & #Hannot & Hentry & Hpos & Hstored & Hidx & Hext & Href & Hpl &
        Htmp & Hvals & Hph & Hluck & Hsaved & Hplus & Hminus & Hcount & Hstate)".
      assert (Hsplit : forall learns : bool, (if learns then Tail ** Learned else Tail ** Before)%I
        |-- (Tail ** (if learns then Learned else Before))%I) by (intros []; reflexivity).
      iDestruct (Hsplit (Z.eqb Level 0) with "Hstate") as "[HT Hstate]".
      iDestruct "HT" as "(#HC & Htable & Hwatch & Hready & #Hlannot & Hlv & Hlp & Hlcap & HQ)".
      iDestruct (denoteModule_weaken _ _ stock_propagation_sub_reason with "HM") as "#HP".
      set (Region := Rbind "tmp" tmp (Rbind "lit_level" pl (Rbind "v" ref (Rbind "from_external" from_external (Rbind "idx" idx ρ))))).
      iApply (wp_stock_assign_watch_and_clear_in stock_reason_level_tu stock_propagation_sub_reason
        Region solver plit watch_table watches lrat qo qwt qwtb qwte qw qbuf qlv qlb qla qlc qle
        literal table_count watch_count lrat_size lrat_count lrat_capacity value emp _
        Hthis Hlit Hliteral Hwatch_size Hwatch_count Hlrat_size Hlrat_positive Hlrat_bound Hlrat_capacity Hprefetch).
      iSplitR; [iExact "HC"|]. iSplitR; [iExact "HP"|].
      iSplitL "HO Htable"; [unfold stock_watchingR; iFrame|].
      iSplitL "HI"; [iExact "HI"|]. iSplitL "Hwatch"; [iExact "Hwatch"|].
      iSplitL "Hready"; [iExact "Hready"|]. iSplitR; [iExact "Hlannot"|].
      iSplitL "Hlv"; [iExact "Hlv"|]. iSplitL "Hlp"; [iExact "Hlp"|].
      iSplitL "Hlcap"; [iExact "Hlcap"|]. iSplitR; [done|].
      iIntros "[HO Htable] HI Hwatch Hlv Hlp Hlcap _".
      iApply stock_reason_assign_finish_scope.
      iFrame "Htmp Hpl Href Hext Hidx".
      iApply (Kmeth_void_normal Q Post with "[-]").
      iSplitR "HQ"; [unfold Post, stock_search_assign_clause_spare_after; iFrame "∗ #"|iExact "HQ"].
    - iDestruct "Hdata" as "(#HC' & _ & Hd & Hlen & Hlits & HA & Htable_data)".
      unfold Tail. iFrame "∗ #".
  Qed.
End CompletePropagatedAssignment.
