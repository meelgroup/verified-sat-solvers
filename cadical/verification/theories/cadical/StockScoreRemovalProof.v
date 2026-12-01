From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockQueueSearchProof
  StockQueueCallerProof StockScoreHeapProof StockScoreShrinkProof StockScoreExchangeProof StockScoreOrderProof.

Open Scope Z_scope.

Definition stock_heap_pop_name : obj_name :=
  Nscoped stock_score_heap_class (Nfunction function_qualifiers.N "pop_front" []).
Local Definition stock_heap_pop_this :=
  Ethis (Tptr (Tnamed stock_score_heap_class)).
Local Definition stock_heap_pop_array :=
  Emember true stock_heap_pop_this (field_name.Id "array") false (Tnamed stock_score_vector_class).
Definition stock_heap_pop_vector :=
  Emember_call false
    (inl (stock_vector_pop_back_name, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [])))
    stock_heap_pop_array [].

Section HeapRemoval.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** The heap POP calls the native vector on the embedded array. The
      position map and the rest of the array can be framed through the call. *)
  Theorem wp_stock_heap_pop_vector ρ (heap buffer : ptr) qh qs qb qc qe index capacity sz value ss K :
    _this ρ = heap ->
    size_of σ Tuint = Some sz -> (0 < sz)%N -> 0 <= index ->
    index + 1 <= 9223372036854775807 -> 0 <= capacity <= 9223372036854775807 ->
    let Heap := (heap |-> structR stock_score_heap_class qh$m)%I in
    let Vec := stock_score_array_address heap in
    let Last := buffer .[ Tuint ! index ] in
    let V n := stock_score_vector_extentR Vec buffer qs qb 1 n in
    let Cap := stock_vector_capacity_endR Vec (buffer .[ Tuint ! capacity ]) qc qe in
    stock_vector_pop_symbols Vec ** Heap ** V (index + 1) ** Cap **
    Last |-> primR Tuint 1$m (Vint value) **
    (Heap -* V index -* Cap -* Last |-> tblockR Tuint 1$m -* wp_block stock_decision_tu ρ ss K)
    |-- wp_block stock_decision_tu ρ (Sexpr stock_heap_pop_vector :: ss) K.
  Proof.
    intros Hthis Hsize Hpositive Hindex Hbound Hcapacity Heap Vec Last V Cap.
    iIntros "(Hsymbols & Hheap & HV & Hcap & Hcell & HK)".
    iDestruct "Hsymbols" as "(#Hmod & #Haddr & #Hdestroy & #Halloc & #Hannotate)".
    rewrite (wp_block_unfold stock_decision_tu ρ (Sexpr stock_heap_pop_vector :: ss) K).
    iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard, stock_heap_pop_vector. cbn [valcat_of type_of is_value_type].
    iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq. cbn [read_arrow].
    iApply wp_glval_lval; [reflexivity|].
    unfold stock_heap_pop_array, stock_heap_pop_this. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_score_heap_class heap qh false
      with "[$Hheap HV Hcap Hcell HK]"); [exact Hthis|].
    iIntros "Hheap". cbn [read_decl erase_qualifiers].
    iEval (unfold V, stock_score_vector_extentR, stock_score_vectorR, indexed_bufferR;
      rewrite _at_sep) in "HV".
    iDestruct "HV" as "([HV Hbegin] & Hend)".
    iDestruct (structR_reference_to with "HV") as "#Href".
    iSplitR; [iExact "Href"|].
    unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_decision_tu stock_vector_pop_back_name stock_vector_pop_back_ast
      stock_score_vector_class Tvoid [] [Vec] with "[$Hmod Hheap HV Hbegin Hend Hcap Hcell HK]");
      [exact stock_vector_pop_back_in_tu|reflexivity|eexists; reflexivity|].
    iApply (wp_stock_native_vector_pop_back Vec buffer qs qb qc qe index capacity sz value
      with "[$Hcap $Hcell Hheap HV Hbegin Hend HK]");
      [exact Hsize|exact Hpositive|exact Hindex|exact Hbound|exact Hcapacity|].
    iSplitR.
    { unfold stock_vector_pop_symbols. iFrame "#". }
    iSplitL "HV Hbegin Hend".
    { unfold stock_score_vector_extentR, stock_score_vectorR, indexed_bufferR. rewrite _at_sep. iFrame. }
    iIntros (rp) "HV Hcap Hblock Hret".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists Vvoid. iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    iApply (ft_nop_seq stock_decision_tu _ _ (ft_nop_id stock_decision_tu) (ft_nop_id stock_decision_tu)).
    iApply wp_block_fupd_mono. iApply ("HK" with "Hheap HV Hcap Hblock").
  Qed.

  Definition stock_heap_check_name : obj_name :=
    Nscoped stock_score_heap_class (Nfunction function_qualifiers.N "check" []).
  Definition stock_heap_check_ast : Method :=
    Build_Method Tvoid stock_score_heap_class QM [] CC_C Ar_Definite exception_spec.MayThrow
      (Some (UserDefined (Sseq []))).

  Lemma stock_heap_check_in_tu :
    stock_decision_tu.(symbols) !! stock_heap_check_name = Some (Omethod stock_heap_check_ast).
  Proof. vm_compute. reflexivity. Qed.

  Lemma wp_stock_heap_check (heap : ptr) (Q : ptr -> epred) :
    (Forall rp : ptr, rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_decision_tu stock_heap_check_ast [heap] Q.
  Proof.
    iIntros "HQ".
    iApply wp_method_intro. unfold stock_heap_check_ast. cbn. iNext. iApply wp_seq.
    iApply wp_block_nil. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iIntros (rp) "Hret". iNext. iApply ("HQ" with "Hret").
  Qed.
End HeapRemoval.

Definition stock_heap_invalid_name : obj_name := "CaDiCaL::invalid_heap_position"%cpp_name.
Local Definition stock_heap_invalid_read :=
  Ecast Cl2r (Eglobal stock_heap_invalid_name (Tconst Tuint)).
Definition stock_heap_mark_removed :=
  Eassign (stock_score_heap_index_call "res") stock_heap_invalid_read Tuint.

Section HeapMarkRemoval.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_heap_invalid_read ρ K :
    let G := (_global stock_heap_invalid_name |-> primR Tuint 1$c (Vint 4294967295))%I in
    G ** (G -* K (Vint 4294967295) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ stock_heap_invalid_read K.
  Proof.
    cbn zeta. iIntros "[HG HK]".
    unfold stock_heap_invalid_read. iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_global.
    cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tuint (_global stock_heap_invalid_name)) with "HG") as "#Href".
    iSplitR; [iExact "Href"|].
    iExists (Vint 4294967295). iSplit.
    - iExists (cQp.mk true 1). iFrame "HG".
    - iApply ("HK" with "HG").
  Qed.

  (** Mark the removed variable's existing position slot with the native
      sentinel. In-range access leaves the position vector at the same size. *)
  Theorem wp_stock_heap_mark_removed ρ (heap pres buffer : ptr) qh qr qs qb qe
      removed count previous ss K :
    _this ρ = heap -> _local ρ "res" = pres -> is_Some (size_of σ Tuint) ->
    0 <= removed <= 4294967295 -> removed < count <= 9223372036854775807 ->
    let Heap := (heap |-> structR stock_score_heap_class qh$m)%I in
    let Result := (pres |-> primR Tuint qr$m (Vint removed))%I in
    let V := stock_score_vector_extentR (stock_score_positions_address heap) buffer qs qb qe count in
    let Slot := buffer .[ Tuint ! removed ] in
    let G := (_global stock_heap_invalid_name |-> primR Tuint 1$c (Vint 4294967295))%I in
    denoteModule stock_decision_tu ** Heap ** Result ** V ** G **
    Slot |-> primR Tuint 1$m (Vint previous) **
    (Heap -* Result -* V -* G -* Slot |-> primR Tuint 1$m (Vint 4294967295) -*
      wp_block stock_decision_tu ρ ss K)
    |-- wp_block stock_decision_tu ρ (Sexpr stock_heap_mark_removed :: ss) K.
  Proof.
    intros Hthis Hres Hsize Hind Hcount. cbn zeta.
    iIntros "(#Hmod & Hheap & Hres & HV & HG & Hslot & HK)".
    rewrite (wp_block_unfold stock_decision_tu ρ (Sexpr stock_heap_mark_removed :: ss) K).
    iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard, stock_heap_mark_removed. cbn [valcat_of is_bf_glvalue].
    iApply wp_lval_assign.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver /=. unfold WPE.Mseq.
    iApply (wp_stock_heap_invalid_read with "[$HG Hheap Hres HV Hslot HK]").
    iIntros "HG".
    iDestruct (observe (reference_to Tuint _) with "Hslot") as "#Hslot_ref".
    iApply (wp_stock_score_heap_index_call with "[$Hmod $Hheap $Hres $HV $Hslot_ref HG Hslot HK]");
      [exact Hthis|exact Hres|exact Hsize|exact Hind|exact Hcount|].
    iIntros (ft Hft) "Hheap Hres HV".
    iEval (rewrite primR_anyR) in "Hslot". iFrame "Hslot".
    iIntros "Hslot". iEval (rewrite tptsto_fuzzyR_intro tptsto_fuzzyR_Vxxx_primR //) in "Hslot".
    iApply (ft_nop_seq _ _ _ Hft (ft_nop_id stock_decision_tu)).
    iApply wp_block_fupd_mono. iApply ("HK" with "Hheap Hres HV HG Hslot").
  Qed.
End HeapMarkRemoval.

Local Definition stock_heap_pop_zero := Ecast (Cintegral Tulong) (Eint 0 Tint).
Local Definition stock_heap_read_array (offset : Expr) :=
  Ecast Cl2r (Eoperator_call OOSubscript
    (operator_impl.MFunc stock_score_vector_mutable_index_name Direct
      (Tfunction (@FunctionType type CC_C Ar_Definite (Tref Tuint) [Tulong])))
    [stock_heap_pop_array; offset]).
Local Definition stock_heap_pop_root := stock_heap_read_array stock_heap_pop_zero.
Local Definition stock_heap_pop_back :=
  Ecast Cl2r (Emember_call false
    (inl (stock_score_vector_back_name, Direct,
      Tfunction (@FunctionType type CC_C Ar_Definite (Tref Tuint) [])))
    stock_heap_pop_array []).
Definition stock_heap_pop_locals :=
  Sdecl [Dvar "res" Tuint (Some stock_heap_pop_root); Dvar "last" Tuint (Some stock_heap_pop_back)].

Section HeapPopLocals.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_heap_pop_zero ρ K :
    K (Vint 0) FreeTemps.id |-- wp_operand stock_decision_tu ρ stock_heap_pop_zero K.
  Proof.
    iIntros "HK". unfold stock_heap_pop_zero.
    iApply wp_operand_cast_integral.
    iApply (wp_op_int _ _ 0); [exact int_bound_0|].
    iExists (Vint 0). iSplitR; [|iExact "HK"].
    iPureIntro. unfold conv_int. split; [apply int_bound_has_type, int_bound_0|reflexivity].
  Qed.

  Local Lemma wp_stock_heap_read_array ρ (heap buffer : ptr) qh qs qb qcell index value
      offset (P : mpred) K :
    _this ρ = heap ->
    let H := (heap |-> structR stock_score_heap_class qh$m)%I in
    let V := (stock_score_array_address heap |-> stock_score_vectorR qs qb buffer)%I in
    let C := (buffer .[ Tuint ! index ] |-> primR Tuint qcell$m (Vint value))%I in
    (forall K_e, H ** P **
      (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* H -* P -* K_e (Vint index) ft)
      |-- wp_operand stock_decision_tu ρ offset K_e) ->
    denoteModule stock_decision_tu ** H ** V ** C ** P **
    (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* H -* V -* C -* P -* K (Vint value) ft)
    |-- wp_operand stock_decision_tu ρ (stock_heap_read_array offset) K.
  Proof.
    intros Hthis H V C Hindex. iIntros "(#Hmod & Hheap & HV & Hcell & HP & HK)".
    unfold stock_heap_read_array.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_operator_call. unfold wp_operator_call.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_mcall. iIntros "_".
    unfold wp_args. cbn. unfold WPE.Mseq. cbn [read_arrow].
    iApply wp_glval_lval; [reflexivity|].
    unfold stock_heap_pop_array. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_score_heap_class heap qh false
      with "[$Hheap HV Hcell HP HK]"); [exact Hthis|].
    iIntros "Hheap". cbn [read_decl erase_qualifiers].
    iEval (unfold V, stock_score_vectorR, indexed_bufferR; rewrite _at_sep) in "HV".
    iDestruct "HV" as "[Hstruct Hbegin]".
    iDestruct (structR_reference_to with "Hstruct") as "#Href".
    iAssert ((stock_score_array_address heap) |-> stock_score_vectorR qs qb buffer)%I
      with "[Hstruct Hbegin]" as "HV".
    { unfold stock_score_vectorR, indexed_bufferR. rewrite _at_sep. iFrame. }
    iSplitR; [iExact "Href"|].
    iIntros (pre post argument Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post argument; simpl.
    iIntros (pa). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (Hindex with "[$Hheap $HP HV Hcell HK]").
    iIntros (ft Hft) "Hheap HP Harg".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
    unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_decision_tu stock_score_vector_mutable_index_name
      stock_score_vector_mutable_index_ast stock_score_vector_class (Tref Tuint) [Tulong]
      [stock_score_array_address heap; pa] with "[$Hmod HV Harg Hheap Hcell HP HK]");
      [exact stock_score_vector_mutable_index_in_tu|reflexivity|eexists; reflexivity|].
    iDestruct (observe (reference_to Tuint (buffer .[ Tuint ! index ])) with "Hcell") as "#Hslot".
    iApply (wp_stock_score_vector_mutable_index with "[$HV $Harg $Hslot Hheap Hcell HP HK]").
    iIntros (rp) "HV Harg Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_decision_tu
        (zip_with (fun '(ty, _) p => (ty, p)) [(Tulong, offset)] [pa])) =
      (FreeTemps.delete None Tulong pa >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    rewrite destroy_val_unfold /=. iApply anyR_wp_destroy_prim_val; [done|].
    iEval (rewrite primR_anyR) in "Harg". iSplitL "Harg"; [iExact "Harg"|].
    iApply interp_intro_id.
    iExists (buffer .[ Tuint ! index ]). iFrame "Hret".
    iExists (Vint value). iSplit.
    - iExists (cQp.mk false qcell). iFrame "Hcell".
    - iApply ("HK" with "[] Hheap HV Hcell HP").
      iPureIntro. repeat apply ft_nop_seq; first [exact Hft|apply ft_nop_id].
  Qed.

  Local Lemma wp_stock_heap_pop_root ρ (heap buffer : ptr) qh qs qb qcell root K :
    _this ρ = heap ->
    let H := stock_score_heap_rootR heap buffer qh qs qb qcell root in
    denoteModule stock_decision_tu ** H **
    (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* H -* K (Vint root) ft)
    |-- wp_operand stock_decision_tu ρ stock_heap_pop_root K.
  Proof.
    intros Hthis H. iIntros "(#Hmod & (Hheap & HV & Hcell) & HK)".
    unfold stock_heap_pop_root.
    iApply (wp_stock_heap_read_array _ heap buffer qh qs qb qcell 0 root _ emp%I
      with "[$Hmod $Hheap $HV $Hcell HK]"); [exact Hthis| |].
    - intros K_e. iIntros "(Hheap & _ & HK)". iApply wp_stock_heap_pop_zero.
      iApply ("HK" with "[] Hheap []"); [iPureIntro; apply ft_nop_id|done].
    - iSplitR; [done|]. iIntros (ft Hft) "Hheap HV Hcell _".
      iApply ("HK" with "[%] [Hheap HV Hcell]"); [exact Hft|].
      unfold H, stock_score_heap_rootR. iFrame.
  Qed.

  Local Lemma wp_stock_heap_pop_back_read ρ (heap buffer : ptr) qh qs qb qe qcell index value K :
    _this ρ = heap -> is_Some (size_of σ Tuint) ->
    let H := (heap |-> structR stock_score_heap_class qh$m)%I in
    let V := stock_score_vector_extentR (stock_score_array_address heap) buffer qs qb qe (index + 1) in
    let Cell := (buffer .[ Tuint ! index ] |-> primR Tuint qcell$m (Vint value))%I in
    denoteModule stock_decision_tu ** H ** V ** Cell **
    (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* H -* V -* Cell -* K (Vint value) ft)
    |-- wp_operand stock_decision_tu ρ stock_heap_pop_back K.
  Proof.
    intros Hthis Hsize H V Cell. iIntros "(#Hmod & Hheap & HV & Hcell & HK)".
    unfold stock_heap_pop_back. iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq. cbn [read_arrow].
    iApply wp_glval_lval; [reflexivity|]. unfold stock_heap_pop_array.
    iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_score_heap_class heap qh false
      with "[$Hheap HV Hcell HK]"); [exact Hthis|].
    iIntros "Hheap". cbn [read_decl erase_qualifiers].
    iEval (unfold V, stock_score_vector_extentR, stock_score_vectorR, indexed_bufferR; rewrite _at_sep) in "HV".
    iDestruct "HV" as "([Hstruct Hbegin] & Hend)".
    iDestruct (structR_reference_to with "Hstruct") as "#Href".
    iDestruct (observe (reference_to Tuint (buffer .[ Tuint ! index ])) with "Hcell") as "#Hslot".
    iSplitR; [iExact "Href"|]. unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_decision_tu stock_score_vector_back_name stock_score_vector_back_ast
      stock_score_vector_class (Tref Tuint) [] [stock_score_array_address heap]
      with "[$Hmod Hstruct Hbegin Hend Hheap Hcell HK]");
      [exact stock_score_vector_back_in_tu|reflexivity|eexists; reflexivity|].
    iApply (wp_stock_score_vector_back with "[$Hslot Hstruct Hbegin Hend Hheap Hcell HK]"); [exact Hsize|].
    iSplitL "Hstruct Hbegin Hend".
    { unfold stock_score_vector_extentR, stock_score_vectorR, indexed_bufferR. rewrite _at_sep. iFrame. }
    iIntros (rp) "HV Hret". iApply interp_intro_id.
    iExists (buffer .[ Tuint ! index ]). iFrame "Hret".
    iExists (Vint value). iSplit.
    - iExists (cQp.mk false qcell). iFrame "Hcell".
    - iApply ("HK" with "[] Hheap HV Hcell").
      iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.
End HeapPopLocals.

Section HeapPopDeclarations.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_heap_pop_declare ρ root last (P : mpred) ss K :
    (forall result K_e, P **
      (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* P -* K_e (Vint root) ft)
      |-- wp_operand stock_decision_tu (Rbind "res" result ρ) stock_heap_pop_root K_e) ->
    (forall result plast K_e, P **
      (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* P -* K_e (Vint last) ft)
      |-- wp_operand stock_decision_tu (Rbind "last" plast (Rbind "res" result ρ)) stock_heap_pop_back K_e) ->
    P **
    (Forall (result plast : ptr),
      P -* result |-> primR Tuint 1$m (Vint root) -* plast |-> primR Tuint 1$m (Vint last) -*
      wp_block stock_decision_tu (Rbind "last" plast (Rbind "res" result ρ)) ss
        (Kfree stock_decision_tu
          ((1 >*> FreeTemps.delete (Some "last"%pstring) Tuint plast) >*>
            FreeTemps.delete (Some "res"%pstring) Tuint result)%free K))
    |-- wp_block stock_decision_tu ρ (stock_heap_pop_locals :: ss) K.
  Proof.
    intros Hroot Hlast. iIntros "[HP HK]".
    rewrite wp_block_unfold /stock_heap_pop_locals wp_decls_eq /=.
    iModIntro. iNext. iIntros (result).
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    iApply (Hroot result with "[$HP HK]").
    iIntros (ft_root Hft_root) "HP Hresult".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hresult".
    iApply Hft_root. iModIntro. iNext.
    iIntros (plast). iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    iApply (Hlast result plast with "[$HP Hresult HK]").
    iIntros (ft_last Hft_last) "HP Hlast".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hlast".
    iApply Hft_last. do 2 iModIntro. iNext. iModIntro.
    iApply ("HK" with "HP Hresult Hlast").
  Qed.

  (** A one-element heap reads the same slot through both native calls.
      The two declarations need just one share of that slot. *)
  Lemma wp_stock_heap_pop_singleton_declare ρ (heap buffer : ptr) qh qs qb qe qcell value ss K :
    _this ρ = heap -> is_Some (size_of σ Tuint) ->
    let H := stock_score_heap_rootR heap buffer qh qs qb qcell value in
    let End := ((stock_score_array_address heap ,, @o_field σ
      (Field stock_score_vector_class (field_name.Id "__end_"))) |->
      primR (Tptr Tuint) qe$m (Vptr (buffer .[ Tuint ! 1 ])))%I in
    denoteModule stock_decision_tu ** H ** End **
    (Forall (result plast : ptr),
      H -* End -* result |-> primR Tuint 1$m (Vint value) -* plast |-> primR Tuint 1$m (Vint value) -*
      wp_block stock_decision_tu (Rbind "last" plast (Rbind "res" result ρ)) ss
        (Kfree stock_decision_tu
          ((1 >*> FreeTemps.delete (Some "last"%pstring) Tuint plast) >*>
            FreeTemps.delete (Some "res"%pstring) Tuint result)%free K))
    |-- wp_block stock_decision_tu ρ (stock_heap_pop_locals :: ss) K.
  Proof.
    intros Hthis Hsize H End. cbn zeta.
    iIntros "(#Hmod & Hheap & Hend & HK)".
    set (P := (denoteModule stock_decision_tu ** H ** End)%I).
    iApply (wp_stock_heap_pop_declare _ value value P with "[Hheap Hend HK]").
    - intros result K_e. iIntros "((#Hmod & Hheap & Hend) & HK)".
      iApply (wp_stock_heap_pop_root with "[$Hmod $Hheap Hend HK]"); [exact Hthis|].
      iIntros (ft Hft) "Hheap". iApply ("HK" with "[%] [Hheap Hend]"); [exact Hft|].
      unfold P. iFrame "#∗".
    - intros result plast K_e. iIntros "((#Hmod & (Hheap & HV & Hcell) & Hend) & HK)".
      iApply (wp_stock_heap_pop_back_read _ heap buffer qh qs qb qe qcell 0 value
        with "[$Hmod $Hheap $Hcell HV Hend HK]"); [exact Hthis|exact Hsize|].
      iSplitL "HV Hend"; [unfold stock_score_vector_extentR, End; iFrame|].
      iIntros (ft Hft) "Hheap [HV Hend] Hcell".
      iApply ("HK" with "[%] [Hheap HV Hcell Hend]"); [exact Hft|].
      unfold P, H, stock_score_heap_rootR. iFrame "#∗".
    - iSplitL "Hheap Hend"; [unfold P; iFrame "#∗"|].
      iIntros (result plast) "(_ & Hheap & Hend) Hr Hl".
      iApply ("HK" with "Hheap Hend Hr Hl").
  Qed.
End HeapPopDeclarations.

Local Definition stock_heap_pop_const_this :=
  Ecast (Cnoop (Tptr (Tconst (Tnamed stock_score_heap_class)))) stock_heap_pop_this.
Local Definition stock_heap_pop_size :=
  Emember_call true
    (inl (stock_score_heap_size_name, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tulong [])))
    stock_heap_pop_const_this [].
Local Definition stock_heap_pop_one := Ecast (Cintegral Tulong) (Eint 1 Tint).
Definition stock_heap_pop_needs_work := Ebinop Bgt stock_heap_pop_size stock_heap_pop_one Tbool.

Section HeapPopGuard.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_heap_pop_size ρ (heap buffer : ptr) qh qs qb qe count K :
    _this ρ = heap -> is_Some (size_of σ Tuint) -> 0 <= count <= 9223372036854775807 ->
    let H := (heap |-> structR stock_score_heap_class qh$m)%I in
    let V := stock_score_vector_extentR (stock_score_array_address heap) buffer qs qb qe count in
    denoteModule stock_decision_tu ** H ** V **
    (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* H -* V -* K (Vint count) ft)
    |-- wp_operand stock_decision_tu ρ stock_heap_pop_size K.
  Proof.
    intros Hthis Hsize Hcount H V. iIntros "(#Hmod & Hheap & HV & HK)".
    unfold stock_heap_pop_size. iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq. cbn [read_arrow].
    unfold stock_heap_pop_const_this, stock_heap_pop_this.
    iApply wp_operand_cast_noop. iApply wp_operand_this. rewrite Hthis.
    iDestruct (structR_reference_to with "Hheap") as "#Href".
    iDestruct (observe (valid_ptr heap) with "Href") as "#Hvalid".
    iDestruct (observe [| aligned_ptr_ty (Tnamed stock_score_heap_class) heap |] with "Href") as %Halign.
    iSplitR; [iExact "Hvalid"|].
    iSplitR.
    { rewrite has_type_ptr'. iFrame "Hvalid". iPureIntro.
      apply (proj2 (aligned_ptr_ty_erase_qualifiers _ _)). exact Halign. }
    iSplitR; [rewrite reference_to_erase; iExact "Href"|].
    unfold dispatch. iNext. unfold wp_mfptr.
    iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_score_heap_size_in_tu with "Hmod") as "#Hmethod".
    iEval (unfold denoteSymbol; cbn; rewrite _at_as_Rep) in "Hmethod".
    iDestruct (method_at_ok stock_decision_tu Hmodel stock_score_heap_size_ast
      (_global stock_score_heap_size_name) with "Hmethod") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_score_heap_size with "[$Hmod $Hheap $HV HK]"); [exact Hsize|exact Hcount|].
    iIntros (rp) "Hheap HV Hret". iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists (Vint count). iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hret". iFrame "Hret".
    iApply ("HK" with "[] Hheap HV"). iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Local Lemma wp_stock_heap_pop_one ρ K :
    K (Vint 1) FreeTemps.id |-- wp_operand stock_decision_tu ρ stock_heap_pop_one K.
  Proof.
    iIntros "HK". unfold stock_heap_pop_one. iApply wp_operand_cast_integral.
    iApply (wp_op_int _ _ 1); [exact int_bound_1|].
    iExists (Vint 1). iSplitR; [|iExact "HK"].
    iPureIntro. unfold conv_int. split; [apply int_bound_has_type, int_bound_1|reflexivity].
  Qed.

  Theorem wp_stock_heap_pop_needs_work ρ (heap buffer : ptr) qh qs qb qe count K :
    _this ρ = heap -> is_Some (size_of σ Tuint) -> 0 <= count <= 9223372036854775807 ->
    let H := (heap |-> structR stock_score_heap_class qh$m)%I in
    let V := stock_score_vector_extentR (stock_score_array_address heap) buffer qs qb qe count in
    denoteModule stock_decision_tu ** H ** V **
    (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* H -* V -*
      K (Vbool (bool_decide (count > 1))) ft)
    |-- wp_operand stock_decision_tu ρ stock_heap_pop_needs_work K.
  Proof.
    intros Hthis Hsize Hcount H V.
    assert (Horder : eval_binop_pure stock_decision_tu Bgt Tulong Tulong Tbool
      (Vint count) (Vint 1) (Vbool (bool_decide (count > 1)))).
    { eapply eval_gt; [typeclasses eauto|exact I| |];
        rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=; lia. }
    iIntros "(#Hmod & Hheap & HV & HK)".
    unfold stock_heap_pop_needs_work. iApply wp_operand_binop; [reflexivity|].
    iApply eval2_intro. iSplit.
    - iApply (wp_stock_heap_pop_size with "[$Hmod $Hheap $HV HK]"); [exact Hthis|exact Hsize|exact Hcount|].
      iIntros (ft Hft) "Hheap HV". iApply wp_stock_heap_pop_one.
      iExists (Vbool (bool_decide (count > 1))). iSplitR.
      + iSplitR; [iLeft; iPureIntro; exact Horder|done].
      + iApply ("HK" with "[] Hheap HV"). iPureIntro. apply ft_nop_seq; [apply ft_nop_id|exact Hft].
    - iApply wp_stock_heap_pop_one.
      iApply (wp_stock_heap_pop_size with "[$Hmod $Hheap $HV HK]"); [exact Hthis|exact Hsize|exact Hcount|].
      iIntros (ft Hft) "Hheap HV". iExists (Vbool (bool_decide (count > 1))). iSplitR.
      + iSplitR; [iLeft; iPureIntro; exact Horder|done].
      + iApply ("HK" with "[] Hheap HV"). iPureIntro. apply ft_nop_seq; [exact Hft|apply ft_nop_id].
  Qed.
End HeapPopGuard.

Local Definition stock_heap_pop_uint_local arg := Ecast Cl2r (Evar arg Tuint).
Local Definition stock_heap_pop_call name args exprs :=
  Emember_call true
    (inl (name, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid args)))
    stock_heap_pop_this exprs.
Local Definition stock_heap_exchange_stmt arg_a arg_b :=
  Sexpr (stock_heap_pop_call stock_score_heap_exchange_name [Tuint; Tuint]
    [stock_heap_pop_uint_local arg_a; stock_heap_pop_uint_local arg_b]).
Local Definition stock_heap_pop_exchange_body := stock_heap_exchange_stmt "res" "last".
Local Definition stock_heap_pop_down_name : obj_name :=
  Nscoped stock_score_heap_class (Nfunction function_qualifiers.N "down" [Tuint]).
Local Definition stock_heap_pop_repair_body :=
  Sexpr (stock_heap_pop_call stock_heap_pop_down_name [Tuint] [stock_heap_pop_uint_local "last"]).
Local Definition stock_heap_pop_exchange_guard :=
  Sif None None stock_heap_pop_needs_work stock_heap_pop_exchange_body Sskip.
Local Definition stock_heap_pop_repair_guard :=
  Sif None None stock_heap_pop_needs_work stock_heap_pop_repair_body Sskip.
Local Definition stock_heap_pop_check_stmt := Sexpr (stock_heap_pop_call stock_heap_check_name [] []).
Local Definition stock_heap_pop_return := Sreturn (Some (stock_heap_pop_uint_local "res")).
Definition stock_heap_pop_ast : Method :=
  Build_Method Tuint stock_score_heap_class QM [] CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq
      [release_assert; stock_heap_pop_locals; stock_heap_pop_exchange_guard;
       Sexpr stock_heap_mark_removed; Sexpr stock_heap_pop_vector;
       stock_heap_pop_repair_guard; stock_heap_pop_check_stmt; stock_heap_pop_return]))).

Lemma stock_heap_pop_in_tu :
  stock_decision_tu.(symbols) !! stock_heap_pop_name = Some (Omethod stock_heap_pop_ast).
Proof. vm_compute. reflexivity. Qed.

Section HeapPopControl.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_heap_pop_skip ρ (heap buffer : ptr) qh qs qb qe count arm ss K :
    _this ρ = heap -> is_Some (size_of σ Tuint) -> 0 <= count <= 1 ->
    let H := (heap |-> structR stock_score_heap_class qh$m)%I in
    let V := stock_score_vector_extentR (stock_score_array_address heap) buffer qs qb qe count in
    denoteModule stock_decision_tu ** H ** V **
    (H -* V -* wp_block stock_decision_tu ρ ss K)
    |-- wp_block stock_decision_tu ρ
      (Sif None None stock_heap_pop_needs_work arm Sskip :: ss) K.
  Proof.
    intros Hthis Hsize Hcount H V.
    set (P := (denoteModule stock_decision_tu ** H ** V **
      (H -* V -* wp_block stock_decision_tu ρ ss K))%I).
    iApply (wp_block_if stock_decision_tu _ _ _ _ _ _ false P P).
    - intros K_e. iIntros "((#Hmod & Hheap & HV & HP) & HK)".
      iApply (wp_stock_heap_pop_needs_work _ heap buffer qh qs qb qe count
        with "[$Hmod $Hheap $HV HP HK]");
        [exact Hthis|exact Hsize|lia|].
      iIntros (ft Hft) "Hheap HV". rewrite bool_decide_false; [|lia].
      iApply ("HK" with "[%] [Hheap HV HP]"); [exact Hft|].
      unfold P. iFrame "#∗".
    - discriminate.
    - intros _. iApply wp_skip_seq. iIntros "(_ & Hheap & HV & HK)".
      iApply ("HK" with "Hheap HV").
  Qed.

  Local Lemma wp_stock_heap_pop_check_stmt ρ (heap : ptr) qh ss K :
    _this ρ = heap ->
    let H := (heap |-> structR stock_score_heap_class qh$m)%I in
    denoteModule stock_decision_tu ** H ** (H -* wp_block stock_decision_tu ρ ss K)
    |-- wp_block stock_decision_tu ρ (stock_heap_pop_check_stmt :: ss) K.
  Proof.
    intros Hthis H. iIntros "(#Hmod & Hheap & HK)".
    rewrite (wp_block_unfold stock_decision_tu ρ (stock_heap_pop_check_stmt :: ss) K).
    iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard, stock_heap_pop_check_stmt, stock_heap_pop_call.
    cbn [valcat_of type_of is_value_type].
    iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    unfold stock_heap_pop_this.
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_score_heap_class heap qh false
      with "[$Hheap HK]"); [exact Hthis|].
    iIntros "Hheap". unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_decision_tu stock_heap_check_name stock_heap_check_ast
      stock_score_heap_class Tvoid [] [heap] with "[$Hmod Hheap HK]");
      [exact stock_heap_check_in_tu|reflexivity|eexists; reflexivity|].
    iApply wp_stock_heap_check. iIntros (rp) "Hret".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists Vvoid. iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    iApply (ft_nop_seq stock_decision_tu _ _ (ft_nop_id stock_decision_tu) (ft_nop_id stock_decision_tu)).
    iApply wp_block_fupd_mono. iApply ("HK" with "Hheap").
  Qed.

  Local Lemma wp_stock_heap_pop_read_local ρ name (pa : ptr) q value K :
    _local ρ name = pa ->
    let A := (pa |-> primR Tuint q$m (Vint value))%I in
    A ** (A -* K (Vint value) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ (stock_heap_pop_uint_local name) K.
  Proof.
    intros Hlocal. cbn zeta. iIntros "[HA HK]".
    unfold stock_heap_pop_uint_local. iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_var. rewrite Hlocal.
    cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tuint pa) with "HA") as "#Href".
    iSplitR; [iExact "Href"|].
    iExists (Vint value). iSplit.
    - iExists (cQp.mk false q). iFrame "HA".
    - iApply ("HK" with "HA").
  Qed.
End HeapPopControl.

Section HeapPopSingleton.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** With one entry, both size tests skip their bodies. The native pop
      still writes the position sentinel, destroys the slot and returns
      the removed variable. *)
  Theorem wp_stock_heap_pop_singleton (heap buffer positions : ptr) qh qs qb qc qe qps qpb qpe
      value count capacity sz (Q : ptr -> epred) :
    size_of σ Tuint = Some sz -> (0 < sz)%N -> 0 <= value <= 4294967295 ->
    value < count <= 9223372036854775807 -> 0 <= capacity <= 9223372036854775807 ->
    let H := (heap |-> structR stock_score_heap_class qh$m)%I in
    let Vec := stock_score_array_address heap in
    let V n := stock_score_vector_extentR Vec buffer qs qb 1 n in
    let Cap := stock_vector_capacity_endR Vec (buffer .[ Tuint ! capacity ]) qc qe in
    let Pos := stock_score_vector_extentR (stock_score_positions_address heap) positions qps qpb qpe count in
    let Cell := buffer .[ Tuint ! 0 ] in
    let Slot z := (positions .[ Tuint ! value ] |-> primR Tuint 1$m (Vint z))%I in
    let G := (_global stock_heap_invalid_name |-> primR Tuint 1$c (Vint 4294967295))%I in
    stock_vector_pop_symbols Vec ** H ** V 1 ** Cap ** Pos ** G **
    Cell |-> primR Tuint 1$m (Vint value) ** Slot 0 **
    (Forall rp : ptr, H -* V 0 -* Cap -* Pos -* G -* Cell |-> tblockR Tuint 1$m -*
      Slot 4294967295 -* rp |-> primR Tuint 1$m (Vint value) -* Q rp)
    |-- wp_method stock_decision_tu stock_heap_pop_ast [heap] Q.
  Proof.
    intros Hsize Hpositive Hvalue Hcount Hcapacity H Vec V Cap Pos Cell Slot G.
    iIntros "(Hsymbols & Hheap & [HV Hend] & Hcap & Hpos & HG & Hcell & Hslot & HQ)".
    iDestruct "Hsymbols" as "(#Hmod & #Haddr & #Hdestroy & #Halloc & #Hannotate)".
    assert (Hknown : is_Some (size_of σ Tuint)) by (rewrite Hsize; eauto).
    iApply wp_method_intro. unfold stock_heap_pop_ast. cbn. iNext. iApply wp_seq.
    iApply wp_stock_release_assert.
    iApply (wp_stock_heap_pop_singleton_declare _ heap buffer qh qs qb 1 1 value
      with "[$Hmod $Hend Hheap HV Hcell Hcap Hpos HG Hslot HQ]"); [reflexivity|exact Hknown|].
    iSplitL "Hheap HV Hcell"; [unfold stock_score_heap_rootR; iFrame|].
    iIntros (result plast) "(Hheap & HV & Hcell) Hend Hr Hl".
    unfold stock_heap_pop_exchange_guard.
    iApply (wp_stock_heap_pop_skip _ heap buffer qh qs qb 1 1
      with "[$Hmod $Hheap HV Hend Hcell Hcap Hpos HG Hslot Hr Hl HQ]");
      [reflexivity|exact Hknown|lia|].
    iSplitL "HV Hend"; [unfold stock_score_vector_extentR; iFrame|].
    iIntros "Hheap HV".
    iApply (wp_stock_heap_mark_removed _ heap result positions qh 1 qps qpb qpe value count 0
      with "[$Hmod $Hheap $Hr $Hpos $HG $Hslot HV Hcell Hcap Hl HQ]");
      [reflexivity|reflexivity|exact Hknown|exact Hvalue|exact Hcount|].
    iIntros "Hheap Hr Hpos HG Hslot".
    iApply (wp_stock_heap_pop_vector _ heap buffer qh qs qb qc qe 0 capacity sz value
      with "[$Hheap $HV $Hcap $Hcell Hr Hpos HG Hslot Hl HQ]");
      [reflexivity|exact Hsize|exact Hpositive|lia|lia|exact Hcapacity|].
    iSplitR; [unfold stock_vector_pop_symbols; iFrame "#"|].
    iIntros "Hheap HV Hcap Hblock".
    unfold stock_heap_pop_repair_guard.
    iApply (wp_stock_heap_pop_skip _ heap buffer qh qs qb 1 0
      with "[$Hmod $Hheap $HV Hcap Hblock Hr Hl Hpos HG Hslot HQ]");
      [reflexivity|exact Hknown|lia|].
    iIntros "Hheap HV".
    iApply (wp_stock_heap_pop_check_stmt with "[$Hmod $Hheap HV Hcap Hblock Hr Hl Hpos HG Hslot HQ]");
      [reflexivity|].
    iIntros "Hheap". rewrite wp_block_unfold. unfold stock_heap_pop_return.
    iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_heap_pop_read_local with "[$Hr Hheap HV Hcap Hblock Hl Hpos HG Hslot HQ]");
      [reflexivity|].
    iIntros "Hr Hret". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hret".
    iApply (ft_nop_id stock_decision_tu). iNext.
    rewrite /Kseq /Kseq_inner /Kfree /Kfree_inner /=.
    iModIntro. cbn. rewrite -!interp_intro_seq -interp_intro_id -!interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Hl". iFrame "Hl".
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Hr". iFrame "Hr".
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. iApply ("HQ" with "Hheap HV Hcap Hpos HG Hblock Hslot Hret").
  Qed.
End HeapPopSingleton.

Section HeapPopEndpoints.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** For a larger heap, each declaration reads its own live slot and
      preserves both cells, including the vector extent. *)
  Lemma wp_stock_heap_pop_distinct_declare ρ (heap buffer : ptr) qh qs qb qe qr ql
      index root last ss K :
    _this ρ = heap -> is_Some (size_of σ Tuint) -> 0 < index ->
    let H := stock_score_heap_rootR heap buffer qh qs qb qr root in
    let End := ((stock_score_array_address heap ,, @o_field σ
      (Field stock_score_vector_class (field_name.Id "__end_"))) |->
      primR (Tptr Tuint) qe$m (Vptr (buffer .[ Tuint ! (index + 1) ])))%I in
    let Last := (buffer .[ Tuint ! index ] |-> primR Tuint ql$m (Vint last))%I in
    denoteModule stock_decision_tu ** H ** End ** Last **
    (Forall (result plast : ptr),
      H -* End -* Last -* result |-> primR Tuint 1$m (Vint root) -* plast |-> primR Tuint 1$m (Vint last) -*
      wp_block stock_decision_tu (Rbind "last" plast (Rbind "res" result ρ)) ss
        (Kfree stock_decision_tu
          ((1 >*> FreeTemps.delete (Some "last"%pstring) Tuint plast) >*>
            FreeTemps.delete (Some "res"%pstring) Tuint result)%free K))
    |-- wp_block stock_decision_tu ρ (stock_heap_pop_locals :: ss) K.
  Proof.
    intros Hthis Hsize Hindex H End Last.
    iIntros "(#Hmod & Hheap & Hend & Hlast & HK)".
    set (P := (denoteModule stock_decision_tu ** H ** End ** Last)%I).
    iApply (wp_stock_heap_pop_declare _ root last P with "[Hheap Hend Hlast HK]").
    - intros result K_e. iIntros "((#Hmod & Hheap & Hend & Hlast) & HK)".
      iApply (wp_stock_heap_pop_root with "[$Hmod $Hheap Hend Hlast HK]"); [exact Hthis|].
      iIntros (ft Hft) "Hheap".
      iApply ("HK" with "[%] [Hheap Hend Hlast]"); [exact Hft|]. unfold P. iFrame "#∗".
    - intros result plast K_e. iIntros "((#Hmod & (Hheap & HV & Hroot) & Hend & Hlast) & HK)".
      iApply (wp_stock_heap_pop_back_read _ heap buffer qh qs qb qe ql index last
        with "[$Hmod $Hheap $Hlast HV Hend Hroot HK]"); [exact Hthis|exact Hsize|].
      iSplitL "HV Hend"; [unfold stock_score_vector_extentR, End; iFrame|].
      iIntros (ft Hft) "Hheap [HV Hend] Hlast".
      iApply ("HK" with "[%] [Hheap HV Hroot Hend Hlast]"); [exact Hft|].
      unfold P, H, stock_score_heap_rootR. iFrame "#∗".
    - iSplitL "Hheap Hend Hlast"; [unfold P; iFrame "#∗"|].
      iIntros (result plast) "(_ & Hheap & Hend & Hlast) Hr Hl".
      iApply ("HK" with "Hheap Hend Hlast Hr Hl").
  Qed.
End HeapPopEndpoints.

Section HeapPopExchange.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Definition stock_pop_init_arg ρ name := call.wp_arg stock_decision_tu ρ Tuint (stock_heap_pop_uint_local name).

  Local Lemma wp_stock_pop_init_arg ρ name (local : ptr) q value K :
    _local ρ name = local ->
    let L := (local |-> primR Tuint q$m (Vint value))%I in
    L ** (Forall p : ptr, L -* p |-> primR Tuint 1$m (Vint value) -* K p FreeTemps.id)
    |-- stock_pop_init_arg ρ name K.
  Proof.
    intros Hlocal. cbn zeta. iIntros "[HL HK]".
    iIntros (p). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_heap_pop_read_local with "[$HL HK]"); [exact Hlocal|].
    iIntros "HL Hp". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hp".
    iApply ("HK" with "HL Hp").
  Qed.

  Local Lemma wp_stock_heap_two_uint_args ρ arg_a arg_b (pres plast : ptr) root last K :
    _local ρ arg_a = pres -> _local ρ arg_b = plast ->
    let A := (pres |-> primR Tuint 1$m (Vint root))%I in
    let B := (plast |-> primR Tuint 1$m (Vint last))%I in
    A ** B ** (Forall (pa pb : ptr) (ft : FreeTemps.t), [| ft_nop stock_decision_tu ft |] -*
      A -* B -* pa |-> primR Tuint 1$m (Vint root) -* pb |-> primR Tuint 1$m (Vint last) -* K [pa; pb] ft)
    |-- WPE.nd_seqs' 2 [stock_pop_init_arg ρ arg_a; stock_pop_init_arg ρ arg_b] K.
  Proof.
    intros Ha Hb. cbn zeta. iIntros "(HA & HB & HK)". simpl.
    iIntros (pre post arg Hargs).
    destruct pre as [|unused [|extra [|more ?]]]; inversion Hargs; subst post arg; simpl.
    - iApply (wp_stock_pop_init_arg with "[$HA HB HK]"); [exact Ha|].
      iIntros (pa) "HA Hpa".
      iIntros (pre post arg Hargs2).
      destruct pre as [|unused2 [|extra2 ?]]; inversion Hargs2; subst post arg; simpl.
      iApply (wp_stock_pop_init_arg with "[$HB HA Hpa HK]"); [exact Hb|].
      iIntros (pb) "HB Hpb". iApply ("HK" with "[] HA HB Hpa Hpb").
      iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
    - iApply (wp_stock_pop_init_arg with "[$HB HA HK]"); [exact Hb|].
      iIntros (pb) "HB Hpb".
      iIntros (pre post arg Hargs2).
      destruct pre as [|unused2 [|extra2 ?]]; inversion Hargs2; subst post arg; simpl.
      iApply (wp_stock_pop_init_arg with "[$HA HB Hpb HK]"); [exact Ha|].
      iIntros (pa) "HA Hpa". iApply ("HK" with "[] HA HB Hpa Hpb").
      iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Local Lemma wp_stock_heap_exchange_on_this ρ (heap pres plast : ptr) arg_a arg_b root last (P R : mpred) ss K :
    _this ρ = heap -> _local ρ arg_a = pres -> _local ρ arg_b = plast ->
    let Arg (pa pb : ptr) :=
      (pa |-> primR Tuint 1$m (Vint root) ** pb |-> primR Tuint 1$m (Vint last))%I in
    (forall pa pb (Q : ptr -> epred),
        P ** Arg pa pb **
        (Forall rp : ptr, R -* Arg pa pb -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
        |-- wp_method stock_decision_tu stock_score_heap_exchange_ast [heap; pa; pb] Q) ->
    denoteModule stock_decision_tu ** reference_to (Tnamed stock_score_heap_class) heap **
    Arg pres plast ** P **
    (Arg pres plast -* R -* wp_block stock_decision_tu ρ ss K)
    |-- wp stock_decision_tu ρ (stock_heap_exchange_stmt arg_a arg_b) (Kseq (wp_block stock_decision_tu ρ ss) K).
  Proof.
    intros Hthis Hres Hlast Arg Hmethod.
    iIntros "(#Hmod & #Href & [Hr Hl] & HP & HK)".
    iApply wp_expr. iNext.
    unfold wp_discard, stock_heap_exchange_stmt, stock_heap_pop_call. cbn [valcat_of type_of is_value_type].
    iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq. cbn [read_arrow].
    unfold stock_heap_pop_this. iApply wp_operand_this. rewrite Hthis.
    iDestruct (observe (valid_ptr heap) with "Href") as "#Hvalid".
    iSplitR; [iExact "Hvalid"|]. iSplitR; [iExact "Href"|].
    unfold wp.WPE.Mmap.
    iApply (wp_stock_heap_two_uint_args _ arg_a arg_b with "[$Hr $Hl HP HK]"); [exact Hres|exact Hlast|].
    iIntros (pa pb ft Hft) "Hr Hl Hpa Hpb".
    unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_decision_tu stock_score_heap_exchange_name stock_score_heap_exchange_ast
      stock_score_heap_class Tvoid [Tuint; Tuint] [heap; pa; pb] with "[$Hmod HP Hpa Hpb Hr Hl HK]");
      [exact stock_score_heap_exchange_in_tu|reflexivity|eexists; reflexivity|].
    iApply (Hmethod with "[$HP Hpa Hpb Hr Hl HK]").
    iSplitL "Hpa Hpb"; [unfold Arg; iFrame|].
    iIntros (rp) "HR [Hpa Hpb] Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_decision_tu
        (zip_with (fun '(ty, _) p => (ty, p))
          [(Tuint, stock_heap_pop_uint_local arg_a); (Tuint, stock_heap_pop_uint_local arg_b)] [pa; pb])) =
      (FreeTemps.delete None Tuint pb >*> (FreeTemps.delete None Tuint pa >*> FreeTemps.id))%free)
      by reflexivity.
    rewrite Hdestroy -!interp_intro_seq -!interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Hpb". iFrame "Hpb".
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Hpa". iFrame "Hpa".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists Vvoid. iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    iApply (ft_nop_seq stock_decision_tu _ _ Hft (ft_nop_id stock_decision_tu)).
    iApply ("HK" with "[Hr Hl] HR"). unfold Arg. iFrame.
  Qed.
End HeapPopExchange.

Section HeapPopExchangeGuard.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** The native branch for two or more entries swaps the first and last
      items along with their inverse-map positions. *)
  Theorem wp_stock_heap_pop_exchange_guard ρ (heap pres plast array positions : ptr)
      qh qs qb qe qps qpb qpe items slots j root last ss K :
    _this ρ = heap -> _local ρ "res" = pres -> _local ρ "last" = plast ->
    is_Some (size_of σ Tuint) ->
    (0 < j)%nat -> length items = S j ->
    Z.of_nat (length items) <= 4294967295 -> Z.of_nat (length slots) <= 4294967296 ->
    stock_score_inverse items slots -> items !! 0%nat = Some root -> items !! j = Some last ->
    let H := stock_score_heap_tablesR heap array positions qh qs qb qe qps qpb qpe in
    let A := (pres |-> primR Tuint 1$m (Vint root) ** plast |-> primR Tuint 1$m (Vint last))%I in
    let items' := stock_score_swap items 0 j root last in
    let slots' := stock_score_swap slots (Z.to_nat root) (Z.to_nat last) 0 (Z.of_nat j) in
    stock_swap_entry ** H items slots ** A **
    ([| stock_score_inverse items' slots' |] -* H items' slots' -* A -*
      wp_block stock_decision_tu ρ ss K)
    |-- wp_block stock_decision_tu ρ (stock_heap_pop_exchange_guard :: ss) K.
  Proof.
    intros Hthis Hres Hlast Hsize Hj Hilen Hlen Hslen Hinv Hroot Hlastval H A items' slots'.
    set (Exchange := (stock_swap_entry ** H items slots)%I).
    set (Exchanged := ([| stock_score_inverse items' slots' |] ** H items' slots')%I).
    set (P := (Exchange ** A **
      ([| stock_score_inverse items' slots' |] -* H items' slots' -* A -*
        wp_block stock_decision_tu ρ ss K))%I).
    unfold stock_heap_pop_exchange_guard.
    iIntros "(Hsym & Htable & HA & HK)".
    iApply (wp_block_if stock_decision_tu _ _ _ _ _ _ true P P with "[Hsym Htable HA HK]").
    - intros K_e. iIntros "(((Hsym & (Hheap & HV & Hpos & Hitems & Hslots)) & HA & HP) & HK)".
      iDestruct "Hsym" as "([#Hmod #Hmove] & #Hswap)".
      iApply (wp_stock_heap_pop_needs_work _ heap array qh qs qb qe (Z.of_nat (length items))
        with "[$Hmod $Hheap $HV Hpos Hitems Hslots HA HP HK]");
        [exact Hthis|exact Hsize|lia|].
      iIntros (ft Hft) "Hheap HV".
      rewrite bool_decide_eq_true_2; [|lia].
      iApply ("HK" with "[%] [Hheap HV Hpos Hitems Hslots HA HP]"); [exact Hft|].
      unfold P, Exchange, stock_swap_entry, stock_score_heap_tablesR. iFrame "#∗".
    - intros _. iIntros "((Hsym & Htable) & HA & HK)".
      iDestruct "Hsym" as "([#Hmod #Hmove] & #Hswap)".
      iDestruct "Htable" as "(Hheap & HV & Hpos & Hitems & Hslots)".
      iDestruct (structR_reference_to with "Hheap") as "#Href".
      iApply (wp_stock_heap_exchange_on_this _ heap pres plast "res" "last" root last Exchange Exchanged
        with "[$Hmod $Href $HA Hheap HV Hpos Hitems Hslots HK]");
        [exact Hthis|exact Hres|exact Hlast| |].
      + intros pa pb Q. iIntros "([Hsym Htable] & Hargs & HK)".
        iApply (wp_stock_score_heap_exchange_tables heap pa pb array positions qh qs qb qe qps qpb qpe
          items slots 0%nat j root last Q with "[$Hsym $Htable $Hargs HK]");
          [exact Hsize|exact Hlen|exact Hslen|exact Hinv|lia|exact Hroot|exact Hlastval|].
        iIntros (rp Hinverse) "Htable Hargs Hret".
        iApply ("HK" with "[Htable] Hargs Hret"). unfold Exchanged, items', slots'. iFrame. done.
      + iSplitL "Hheap HV Hpos Hitems Hslots".
        { unfold Exchange, stock_swap_entry, stock_score_heap_tablesR. iFrame "#∗". }
        iIntros "HA [%Hinverse Htable]". iApply ("HK" with "[%] Htable HA"). exact Hinverse.
    - discriminate.
    - unfold P, Exchange. iFrame.
  Qed.
End HeapPopExchangeGuard.

Section HeapPopDrop.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** After the exchange, the exact sentinel store and vector pop
      preserve the inverse relation for the shortened heap. *)
  Theorem wp_stock_heap_pop_drop_tail ρ (heap pres array positions : ptr)
      qh qs qb qc qe qps qpb qpe (items slots : list Z) root capacity sz ss K :
    _this ρ = heap -> _local ρ "res" = pres ->
    size_of σ Tuint = Some sz -> (0 < sz)%N ->
    Z.of_nat (length items) + 1 <= 4294967295 -> Z.of_nat (length slots) <= 4294967296 ->
    0 <= capacity <= 9223372036854775807 ->
    stock_score_inverse (items ++ [root]) slots ->
    let Vec := stock_score_array_address heap in
    let H := stock_score_heap_tablesR heap array positions qh qs qb 1 qps qpb qpe in
    let Cap := stock_vector_capacity_endR Vec (array .[ Tuint ! capacity ]) qc qe in
    let Res := (pres |-> primR Tuint 1$m (Vint root))%I in
    let G := (_global stock_heap_invalid_name |-> primR Tuint 1$c (Vint 4294967295))%I in
    let Last := array .[ Tuint ! Z.of_nat (length items) ] in
    let slots' := <[Z.to_nat root := 4294967295]> slots in
    stock_vector_pop_symbols Vec ** H (items ++ [root]) slots ** Cap ** Res ** G **
    ([| stock_score_inverse items slots' |] -* H items slots' -* Cap -* Res -* G -*
      Last |-> tblockR Tuint 1$m -* wp_block stock_decision_tu ρ ss K)
    |-- wp_block stock_decision_tu ρ
      (Sexpr stock_heap_mark_removed :: Sexpr stock_heap_pop_vector :: ss) K.
  Proof.
    intros Hthis Hres Hsize Hpositive Hlen Hslen Hcapacity Hinv Vec H Cap Res G Last slots'.
    assert (Hknown : is_Some (size_of σ Tuint)) by (rewrite Hsize; eauto).
    assert (Hlast : (items ++ [root]) !! length items = Some root).
    { rewrite lookup_app_r; [|lia]. replace (length items - length items)%nat with 0%nat by lia.
      reflexivity. }
    destruct Hinv as [Hforward Hback].
    destruct (Hforward _ _ Hlast) as [Hroot Hslot].
    pose proof (lookup_lt_Some _ _ _ Hslot) as Hslot_bound.
    iIntros "(Hsymbols & (Hheap & HV & Hpos & Harray & Hslots) & Hcap & Hres & HG & HK)".
    iDestruct "Hsymbols" as "(#Hmod & #Haddr & #Hdestroy & #Halloc & #Hannotation)".
    iDestruct (stock_score_array_cell with "Hslots") as "[Hslot Hrebuild_slots]"; [exact Hslot|].
    iEval (rewrite Z2Nat.id; [|lia]) in "Hslot".
    iEval (rewrite Z2Nat.id; [|lia]) in "Hrebuild_slots".
    iApply (wp_stock_heap_mark_removed _ heap pres positions qh 1 qps qpb qpe root
      (Z.of_nat (length slots)) (Z.of_nat (length items))
      with "[$Hmod $Hheap $Hres $Hpos $HG $Hslot HV Harray Hcap HK Hrebuild_slots]");
      [exact Hthis|exact Hres|exact Hknown|lia|lia|].
    iIntros "Hheap Hres Hpos HG Hslot".
    iDestruct ("Hrebuild_slots" $! 4294967295 with "Hslot") as "Hslots".
    iEval (rewrite arrayR_snoc !_at_sep !_at_offsetR _at_sep) in "Harray".
    iDestruct "Harray" as "(Harray & Htyped & Hlast)".
    iEval (rewrite length_app /= Nat2Z.inj_add /=) in "HV".
    iApply (wp_stock_heap_pop_vector _ heap array qh qs qb qc qe (Z.of_nat (length items)) capacity sz root
      with "[$Hheap $HV $Hcap $Hlast Hres Hpos HG Harray Hslots HK]");
      [exact Hthis|exact Hsize|exact Hpositive|lia|lia|exact Hcapacity|].
    iSplitR; [unfold stock_vector_pop_symbols; iFrame "#"|].
    iIntros "Hheap HV Hcap Hblock".
    iApply ("HK" with "[] [Hheap HV Hpos Harray Hslots] Hcap Hres HG Hblock").
    - iPureIntro. unfold slots'. apply stock_score_mark_pop_inverse. split; assumption.
    - unfold H, stock_score_heap_tablesR, slots'. rewrite length_insert. iFrame.
  Qed.
End HeapPopDrop.

Local Lemma stock_heap_pop_exchange_shape (middle : list Z) root last :
  stock_score_swap ((root :: middle) ++ [last]) 0 (length (root :: middle)) root last =
  (last :: middle) ++ [root].
Proof.
  unfold stock_score_swap.
  rewrite insert_app_r_alt; [|lia].
  replace (length (root :: middle) - length (root :: middle))%nat with 0%nat by lia.
  reflexivity.
Qed.

Section HeapPopPrefix.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** For heaps with at least two entries, compose the reads, exchange,
      sentinel store, and vector pop up to the native repair guard. *)
  Theorem wp_stock_heap_pop_prefix ρ (heap array positions : ptr)
      qh qs qb qc qe qps qpb qpe (middle slots : list Z) root last capacity sz ss K :
    _this ρ = heap -> size_of σ Tuint = Some sz -> (0 < sz)%N ->
    Z.of_nat (length middle) + 2 <= 4294967295 -> Z.of_nat (length slots) <= 4294967296 ->
    0 <= capacity <= 9223372036854775807 ->
    let Before := (root :: middle) ++ [last] in
    let Index := length (root :: middle) in
    let Exchanged := stock_score_swap slots (Z.to_nat root) (Z.to_nat last) 0 (Z.of_nat Index) in
    let After := last :: middle in
    let Slots := <[Z.to_nat root := 4294967295]> Exchanged in
    let Vec := stock_score_array_address heap in
    let H := stock_score_heap_tablesR heap array positions qh qs qb 1 qps qpb qpe in
    let Cap := stock_vector_capacity_endR Vec (array .[ Tuint ! capacity ]) qc qe in
    let G := (_global stock_heap_invalid_name |-> primR Tuint 1$c (Vint 4294967295))%I in
    stock_score_inverse Before slots ->
    stock_swap_entry ** stock_vector_pop_symbols Vec ** H Before slots ** Cap ** G **
    (Forall (pres plast : ptr), [| stock_score_inverse After Slots |] -*
      H After Slots -* Cap -* G -* array .[ Tuint ! Z.of_nat Index ] |-> tblockR Tuint 1$m -*
      pres |-> primR Tuint 1$m (Vint root) -* plast |-> primR Tuint 1$m (Vint last) -*
      wp_block stock_decision_tu (Rbind "last" plast (Rbind "res" pres ρ)) ss
        (Kfree stock_decision_tu
          ((1 >*> FreeTemps.delete (Some "last"%pstring) Tuint plast) >*>
            FreeTemps.delete (Some "res"%pstring) Tuint pres)%free K))
    |-- wp_block stock_decision_tu ρ
      (stock_heap_pop_locals :: stock_heap_pop_exchange_guard ::
        Sexpr stock_heap_mark_removed :: Sexpr stock_heap_pop_vector :: ss) K.
  Proof.
    intros Hthis Hsize Hpositive Hlen Hslen Hcapacity Before Index Exchanged After Slots Vec H Cap G Hinv.
    assert (Hknown : is_Some (size_of σ Tuint)) by (rewrite Hsize; eauto).
    assert (Hlength : length Before = S Index).
    { unfold Before, Index. rewrite length_app /=. lia. }
    assert (Hfirst : Before !! 0%nat = Some root) by reflexivity.
    assert (Hlast : Before !! Index = Some last).
    { unfold Before, Index. rewrite lookup_app_r; [|lia].
      replace (length (root :: middle) - length (root :: middle))%nat with 0%nat by lia. reflexivity. }
    assert (Hprefix : (root :: middle) !! 0%nat = Some root) by reflexivity.
    iIntros "(Hswap & Hsymbols & (Hheap & [HV Hend] & Hpos & Harray & Hslots) & Hcap & HG & HK)".
    iDestruct "Hsymbols" as "(#Hmod & #Haddr & #Hdestroy & #Halloc & #Hann)".
    iEval (unfold Before; rewrite arrayR_snoc !_at_sep !_at_offsetR _at_sep) in "Harray".
    iDestruct "Harray" as "(Harray & Htyped & Hlast)".
    iDestruct (stock_score_array_cell with "Harray") as "[Hroot Hbuild]"; [exact Hprefix|].
    iEval (rewrite Hlength Nat2Z.inj_succ -Z.add_1_r) in "Hend".
    iApply (wp_stock_heap_pop_distinct_declare _ heap array qh qs qb 1 1 1
      (Z.of_nat Index) root last
      with "[$Hmod $Hend $Hlast Hheap HV Hroot Htyped Hbuild Hpos Hslots Hswap Hcap HG HK]");
      [exact Hthis|exact Hknown|unfold Index; simpl; lia|].
    iSplitL "Hheap HV Hroot"; [unfold stock_score_heap_rootR, score_cell; iFrame|].
    iIntros (pres plast) "(Hheap & HV & Hroot) Hend Hlast Hr Hl".
    iDestruct ("Hbuild" $! root with "Hroot") as "Harray".
    iEval (rewrite (list_insert_id _ _ _ Hprefix)) in "Harray".
    iApply (wp_stock_heap_pop_exchange_guard _ heap pres plast array positions qh qs qb 1 qps qpb qpe
      Before slots Index root last with "[$Hswap Hheap HV Hend Hpos Harray Htyped Hlast Hslots Hr Hl Hcap HG HK]");
      [exact Hthis|reflexivity|reflexivity|exact Hknown|unfold Index; simpl; lia|exact Hlength|
       unfold Before in *; rewrite length_app /=; lia|exact Hslen|exact Hinv|exact Hfirst|exact Hlast|].
    iSplitL "Hheap HV Hend Hpos Harray Htyped Hlast Hslots".
    { unfold H, stock_score_heap_tablesR, stock_score_vector_extentR.
      rewrite Hlength Nat2Z.inj_succ -Z.add_1_r.
      iFrame "Hheap HV Hend Hpos Hslots".
      unfold Before. rewrite arrayR_snoc !_at_sep !_at_offsetR _at_sep. unfold score_cell. iFrame. }
    iSplitL "Hr Hl"; [iFrame|].
    iIntros (Hafter) "Htable [Hr Hl]".
    assert (Hshape : stock_score_swap Before 0 Index root last = After ++ [root]).
    { unfold Before, Index, After. apply stock_heap_pop_exchange_shape. }
    rewrite Hshape in Hafter. iEval (rewrite Hshape) in "Htable".
    iApply (wp_stock_heap_pop_drop_tail _ heap pres array positions qh qs qb qc qe qps qpb qpe
      After Exchanged root capacity sz with "[$Htable $Hcap $Hr $HG Hl HK]");
      [exact Hthis|reflexivity|exact Hsize|exact Hpositive|unfold After; simpl; lia|
       unfold Exchanged, stock_score_swap; rewrite !length_insert; exact Hslen|
       exact Hcapacity|exact Hafter|].
    iSplitR; [unfold stock_vector_pop_symbols; iFrame "#"|].
    iIntros (Hremoved) "Htable Hcap Hr HG Hblock".
    iApply ("HK" with "[%] Htable Hcap HG Hblock Hr Hl"). exact Hremoved.
  Qed.
End HeapPopPrefix.

Section HeapPopTwo.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** With two entries, the native exchange runs, then the second test
      sees one remaining entry and skips sift-down. *)
  Theorem wp_stock_heap_pop_two (heap array positions : ptr)
      qh qs qb qc qe qps qpb qpe (slots : list Z) root last capacity sz
      (Q : ptr -> epred) :
    size_of σ Tuint = Some sz -> (0 < sz)%N -> Z.of_nat (length slots) <= 4294967296 ->
    0 <= capacity <= 9223372036854775807 ->
    let V := stock_score_array_address heap in
    let H := stock_score_heap_tablesR heap array positions qh qs qb 1 qps qpb qpe in
    let Cap := stock_vector_capacity_endR V (array .[ Tuint ! capacity ]) qc qe in
    let G := (_global stock_heap_invalid_name |-> primR Tuint 1$c (Vint 4294967295))%I in
    let Slots := <[Z.to_nat root := 4294967295]>
      (stock_score_swap slots (Z.to_nat root) (Z.to_nat last) 0 1) in
    stock_score_inverse [root; last] slots ->
    stock_swap_entry ** stock_vector_pop_symbols V ** H [root; last] slots ** Cap ** G **
    (Forall rp : ptr, [| stock_score_inverse [last] Slots |] -* H [last] Slots -* Cap -* G -*
      array .[ Tuint ! 1 ] |-> tblockR Tuint 1$m -* rp |-> primR Tuint 1$m (Vint root) -* Q rp)
    |-- wp_method stock_decision_tu stock_heap_pop_ast [heap] Q.
  Proof.
    intros Hsize Hpositive Hslen Hcapacity V H Cap G Slots Hinv.
    assert (Hknown : is_Some (size_of σ Tuint)) by (rewrite Hsize; eauto).
    iIntros "(Hswap & Hsymbols & Htable & Hcap & HG & HQ)".
    iAssert (denoteModule stock_decision_tu) as "#Hmod".
    { iDestruct "Hsymbols" as "(#Hmod & _)". iExact "Hmod". }
    iApply wp_method_intro. unfold stock_heap_pop_ast. cbn. iNext. iApply wp_seq.
    iApply wp_stock_release_assert.
    iApply (wp_stock_heap_pop_prefix _ heap array positions qh qs qb qc qe qps qpb qpe []
      slots root last capacity sz with "[$Hswap $Hsymbols $Htable $Hcap $HG HQ]");
      [reflexivity|exact Hsize|exact Hpositive|simpl; lia|exact Hslen|exact Hcapacity|exact Hinv|].
    iIntros (pres plast Hinverse) "(Hheap & HV & Hpos & Harray & Hslots)".
    iIntros "Hcap HG Hblock Hr Hl".
    unfold stock_heap_pop_repair_guard.
    iApply (wp_stock_heap_pop_skip _ heap array qh qs qb 1 1
      with "[$Hmod $Hheap $HV Hpos Harray Hslots Hcap HG Hblock Hr Hl HQ]");
      [reflexivity|exact Hknown|lia|].
    iIntros "Hheap HV".
    iApply (wp_stock_heap_pop_check_stmt with "[$Hmod $Hheap HV Hpos Harray Hslots Hcap HG Hblock Hr Hl HQ]");
      [reflexivity|].
    iIntros "Hheap". rewrite wp_block_unfold. unfold stock_heap_pop_return.
    iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_heap_pop_read_local with "[$Hr Hheap HV Hpos Harray Hslots Hcap HG Hblock Hl HQ]");
      [reflexivity|].
    iIntros "Hr Hret". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hret".
    iApply (ft_nop_id stock_decision_tu). iNext.
    rewrite /Kseq /Kseq_inner /Kfree /Kfree_inner /=.
    iModIntro. cbn. rewrite -!interp_intro_seq -interp_intro_id -!interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Hl". iFrame "Hl".
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Hr". iFrame "Hr".
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. iApply ("HQ" with "[%] [Hheap HV Hpos Harray Hslots] Hcap HG Hblock Hret").
    - exact Hinverse.
    - unfold H, stock_score_heap_tablesR. iFrame.
  Qed.
End HeapPopTwo.

Definition stock_heap_has_left_name : obj_name :=
  Nscoped stock_score_heap_class (Nfunction function_qualifiers.N "has_left" [Tuint]).
Definition stock_heap_has_right_name : obj_name :=
  Nscoped stock_score_heap_class (Nfunction function_qualifiers.N "has_right" [Tuint]).
Local Definition stock_heap_ulong_lit z := Ecast (Cintegral Tulong) (Eint z Tint).
Local Definition stock_heap_child_position :=
  Ecast (Cintegral Tulong) (Ecast Cl2r (stock_score_heap_index_call "e")).
Local Definition stock_heap_child_twice :=
  Ebinop Bmul
    (Eexplicit_cast cast_style.c Tulong (Ecast (Cnoop Tulong) (stock_heap_ulong_lit 2)))
    stock_heap_child_position Tulong.
Local Definition stock_heap_child_offset k :=
  Ebinop Badd stock_heap_child_twice (stock_heap_ulong_lit k) Tulong.
Local Definition stock_heap_has_child_expr k :=
  Ebinop Blt (stock_heap_child_offset k) stock_heap_pop_size Tbool.
Definition stock_heap_has_child_ast k : Method :=
  Build_Method Tbool stock_score_heap_class QM [("e", Tuint)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq [Sreturn (Some (stock_heap_has_child_expr k))]))).

Lemma stock_heap_has_left_in_tu :
  stock_decision_tu.(symbols) !! stock_heap_has_left_name = Some (Omethod (stock_heap_has_child_ast 1)).
Proof. vm_compute. reflexivity. Qed.

Lemma stock_heap_has_right_in_tu :
  stock_decision_tu.(symbols) !! stock_heap_has_right_name = Some (Omethod (stock_heap_has_child_ast 2)).
Proof. vm_compute. reflexivity. Qed.

Section HeapChildTest.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_heap_ulong_lit ρ z K :
    int_bound z -> 0 <= z ->
    K (Vint z) FreeTemps.id |-- wp_operand stock_decision_tu ρ (stock_heap_ulong_lit z) K.
  Proof.
    intros Hz Hnonneg. iIntros "HK". unfold stock_heap_ulong_lit.
    iApply wp_operand_cast_integral. iApply (wp_op_int _ _ z); [exact Hz|].
    iExists (Vint z). iSplitR; [|iExact "HK"].
    iPureIntro. unfold conv_int. split; [apply int_bound_has_type; assumption|].
    cbn [representation_type]. unfold to_unsigned.
    f_equal. symmetry. apply Z.mod_small. cbn. unfold int_bound in Hz. lia.
  Qed.

  Local Lemma stock_heap_has_ulong z :
    0 <= z <= 9223372036854775807 -> has_type_prop (Vint z) Tulong.
  Proof. rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia. Qed.

  Local Lemma wp_stock_heap_child_position_read ρ (heap pe positions : ptr) qh qi qs qb qe qcell
      elem count pos K :
    _this ρ = heap -> _local ρ "e" = pe -> is_Some (size_of σ Tuint) ->
    0 <= elem <= 4294967295 -> elem < count <= 9223372036854775807 -> 0 <= pos <= 4294967295 ->
    let H := (heap |-> structR stock_score_heap_class qh$m)%I in
    let I := (pe |-> primR Tuint qi$m (Vint elem))%I in
    let V := stock_score_vector_extentR (stock_score_positions_address heap) positions qs qb qe count in
    let C := (positions .[ Tuint ! elem ] |-> primR Tuint qcell$m (Vint pos))%I in
    denoteModule stock_decision_tu ** H ** I ** V ** C **
    (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* H -* I -* V -* C -* K (Vint pos) ft)
    |-- wp_operand stock_decision_tu ρ (Ecast Cl2r (stock_score_heap_index_call "e")) K.
  Proof.
    intros Hthis Hlocal Hsize Helem Hcount Hpos. cbn zeta.
    iIntros "(#Hmod & Hheap & He & HV & Hcell & HK)".
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iDestruct (observe (reference_to Tuint _) with "Hcell") as "#Href".
    iApply (wp_stock_score_heap_index_call with "[$Hmod $Hheap $He $HV $Href Hcell HK]");
      [exact Hthis|exact Hlocal|exact Hsize|exact Helem|exact Hcount|].
    iIntros (ft Hft) "Hheap He HV". iExists (Vint pos). iSplit.
    - iExists (cQp.mk false qcell). iFrame "Hcell".
    - iApply ("HK" with "[%] Hheap He HV Hcell"). exact Hft.
  Qed.

  Local Lemma wp_stock_heap_child_position ρ (heap pe positions : ptr) qh qi qs qb qe qcell
      elem count pos K :
    _this ρ = heap -> _local ρ "e" = pe -> is_Some (size_of σ Tuint) ->
    0 <= elem <= 4294967295 -> elem < count <= 9223372036854775807 -> 0 <= pos <= 4294967295 ->
    let H := (heap |-> structR stock_score_heap_class qh$m)%I in
    let I := (pe |-> primR Tuint qi$m (Vint elem))%I in
    let V := stock_score_vector_extentR (stock_score_positions_address heap) positions qs qb qe count in
    let C := (positions .[ Tuint ! elem ] |-> primR Tuint qcell$m (Vint pos))%I in
    denoteModule stock_decision_tu ** H ** I ** V ** C **
    (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* H -* I -* V -* C -* K (Vint pos) ft)
    |-- wp_operand stock_decision_tu ρ stock_heap_child_position K.
  Proof.
    intros Hthis Hlocal Hsize Helem Hcount Hpos. cbn zeta.
    iIntros "(#Hmod & Hheap & He & HV & Hcell & HK)".
    unfold stock_heap_child_position. iApply wp_operand_cast_integral.
    iApply (wp_stock_heap_child_position_read with "[$Hmod $Hheap $He $HV $Hcell HK]");
      [exact Hthis|exact Hlocal|exact Hsize|exact Helem|exact Hcount|exact Hpos|].
    iIntros (ft Hft) "Hheap He HV Hcell". iExists (Vint pos). iSplitR.
    - iPureIntro. unfold conv_int. split.
      + rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia.
      + cbn [representation_type]. unfold to_unsigned.
        f_equal. symmetry. apply Z.mod_small. cbn. lia.
    - iApply ("HK" with "[%] Hheap He HV Hcell"). exact Hft.
  Qed.

  Lemma wp_stock_heap_unsigned_binop_in tu ρ op lhs rhs a b ty ret result (P : mpred) K :
    drop_qualifiers (type_of lhs) = ty -> drop_qualifiers (type_of rhs) = ty ->
    (exists oper, to_operator op = Some oper /\
      evaluation_order.order_of (language_version tu) oper = evaluation_order.nd) ->
    eval_binop_pure tu op ty ty (drop_qualifiers ret) (Vint a) (Vint b) result ->
    (forall K_a, P **
      (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* P -* K_a (Vint a) ft)
      |-- wp_operand tu ρ lhs K_a) ->
    (forall K_b, P **
      (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* P -* K_b (Vint b) ft)
      |-- wp_operand tu ρ rhs K_b) ->
    P ** (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* P -* K result ft)
    |-- wp_operand tu ρ (Ebinop op lhs rhs ret) K.
  Proof.
    intros Hlhs Hrhs (oper & Hoper & Horder) Hop Ha Hb. iIntros "[HP HK]".
    iApply wp_operand_binop; [exact Hoper|]. rewrite Horder. iApply eval2_intro. iSplit.
    - iApply (Ha with "[$HP HK]"). iIntros (fa Hfa) "HP".
      iApply (Hb with "[$HP HK]"). iIntros (fb Hfb) "HP".
      iExists result. iSplitR.
      + rewrite Hlhs Hrhs. iSplitR; [iLeft; iPureIntro; exact Hop|done].
      + iApply ("HK" with "[] HP"). iPureIntro. apply ft_nop_seq; assumption.
    - iApply (Hb with "[$HP HK]"). iIntros (fb Hfb) "HP".
      iApply (Ha with "[$HP HK]"). iIntros (fa Hfa) "HP".
      iExists result. iSplitR.
      + rewrite Hlhs Hrhs. iSplitR; [iLeft; iPureIntro; exact Hop|done].
      + iApply ("HK" with "[] HP"). iPureIntro. apply ft_nop_seq; assumption.
  Qed.

  Lemma wp_stock_heap_unsigned_binop ρ op lhs rhs a b ty ret result (P : mpred) K :
    drop_qualifiers (type_of lhs) = ty -> drop_qualifiers (type_of rhs) = ty ->
    (exists oper, to_operator op = Some oper /\
      evaluation_order.order_of (language_version stock_decision_tu) oper = evaluation_order.nd) ->
    eval_binop_pure stock_decision_tu op ty ty (drop_qualifiers ret) (Vint a) (Vint b) result ->
    (forall K_a, P **
      (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* P -* K_a (Vint a) ft)
      |-- wp_operand stock_decision_tu ρ lhs K_a) ->
    (forall K_b, P **
      (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* P -* K_b (Vint b) ft)
      |-- wp_operand stock_decision_tu ρ rhs K_b) ->
    P ** (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* P -* K result ft)
    |-- wp_operand stock_decision_tu ρ (Ebinop op lhs rhs ret) K.
  Proof. apply wp_stock_heap_unsigned_binop_in. Qed.

  Local Lemma wp_stock_heap_has_child_expr ρ (heap pe array positions : ptr)
      qh qi qs qb qe qps qpb qpe qcell elem count npos pos k K :
    _this ρ = heap -> _local ρ "e" = pe -> is_Some (size_of σ Tuint) ->
    0 <= elem <= 4294967295 -> elem < npos <= 9223372036854775807 ->
    0 <= pos <= 4294967295 -> 0 <= count <= 9223372036854775807 -> 1 <= k <= 2 ->
    let H := (heap |-> structR stock_score_heap_class qh$m)%I in
    let I := (pe |-> primR Tuint qi$m (Vint elem))%I in
    let A := stock_score_vector_extentR (stock_score_array_address heap) array qs qb qe count in
    let V := stock_score_vector_extentR (stock_score_positions_address heap) positions qps qpb qpe npos in
    let C := (positions .[ Tuint ! elem ] |-> primR Tuint qcell$m (Vint pos))%I in
    let P := (denoteModule stock_decision_tu ** H ** I ** A ** V ** C)%I in
    P ** (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* P -*
      K (Vbool (bool_decide (2 * pos + k < count))) ft)
    |-- wp_operand stock_decision_tu ρ (stock_heap_has_child_expr k) K.
  Proof.
    intros Hthis Hlocal Hsize Helem Hnpos Hpos Hcount Hk H I A V C P.
    unfold stock_heap_has_child_expr.
    iApply (wp_stock_heap_unsigned_binop _ Blt _ _ (2 * pos + k) count Tulong _ _ P);
      [reflexivity|reflexivity|eexists; split; reflexivity| | |].
    - eapply eval_lt; [typeclasses eauto|constructor|apply stock_heap_has_ulong; lia|apply stock_heap_has_ulong; lia].
    - intros K_o. unfold stock_heap_child_offset.
      iApply (wp_stock_heap_unsigned_binop _ Badd _ _ (2 * pos) k Tulong _ (Vint (2 * pos + k)) P);
        [reflexivity|reflexivity|eexists; split; reflexivity| | |].
      + eapply eval_add; try (apply stock_heap_has_ulong; lia).
        cbn [arith_as]. symmetry. apply to_unsigned_bits_id. cbn. lia.
      + intros K_d. unfold stock_heap_child_twice.
        iApply (wp_stock_heap_unsigned_binop _ Bmul _ _ 2 pos Tulong _ (Vint (2 * pos)) P);
          [reflexivity|reflexivity|eexists; split; reflexivity| | |].
        * eapply eval_mul; try (apply stock_heap_has_ulong; lia).
          cbn [arith_as]. symmetry. apply to_unsigned_bits_id. cbn. lia.
        * intros K_lit. iIntros "[HP HK]".
          iApply wp_operand_explicit_cast. iApply wp_operand_cast_noop.
          iApply wp_stock_heap_ulong_lit; [exact int_bound_2|lia|].
          iSplitR; [rewrite has_type_nonptr //; iPureIntro; apply stock_heap_has_ulong; lia|].
          iApply ("HK" with "[] HP"). iPureIntro. apply ft_nop_id.
        * intros K_idx. iIntros "((#Hmod & Hheap & He & HA & HV & Hcell) & HK)".
          iApply (wp_stock_heap_child_position with "[$Hmod $Hheap $He $HV $Hcell HA HK]");
            [exact Hthis|exact Hlocal|exact Hsize|exact Helem|exact Hnpos|exact Hpos|].
          iIntros (ft Hft) "Hheap He HV Hcell".
          iApply ("HK" with "[%] [Hheap He HA HV Hcell]"); [exact Hft|]. unfold P. iFrame "#∗".
      + intros K_lit. iIntros "[HP HK]". iApply wp_stock_heap_ulong_lit.
        * unfold int_bound. lia.
        * lia.
        * iApply ("HK" with "[] HP"). iPureIntro. apply ft_nop_id.
    - intros K_count. iIntros "((#Hmod & Hheap & He & HA & HV & Hcell) & HK)".
      iApply (wp_stock_heap_pop_size with "[$Hmod $Hheap $HA He HV Hcell HK]");
        [exact Hthis|exact Hsize|exact Hcount|].
      iIntros (ft Hft) "Hheap HA".
      iApply ("HK" with "[%] [Hheap He HA HV Hcell]"); [exact Hft|]. unfold P. iFrame "#∗".
  Qed.
  (** The size tests use the native unsigned-long arithmetic. Even a
      32-bit position at its maximum gives an in-range 64-bit child offset. *)
  Theorem wp_stock_heap_has_child (heap pe array positions : ptr)
      qh qi qs qb qe qps qpb qpe qcell elem count npos pos k (Q : ptr -> epred) :
    is_Some (size_of σ Tuint) -> 0 <= elem <= 4294967295 ->
    elem < npos <= 9223372036854775807 -> 0 <= pos <= 4294967295 ->
    0 <= count <= 9223372036854775807 -> 1 <= k <= 2 ->
    let H := (heap |-> structR stock_score_heap_class qh$m)%I in
    let I := (pe |-> primR Tuint qi$m (Vint elem))%I in
    let A := stock_score_vector_extentR (stock_score_array_address heap) array qs qb qe count in
    let V := stock_score_vector_extentR (stock_score_positions_address heap) positions qps qpb qpe npos in
    let C := (positions .[ Tuint ! elem ] |-> primR Tuint qcell$m (Vint pos))%I in
    denoteModule stock_decision_tu ** H ** I ** A ** V ** C **
    (Forall rp : ptr, H -* I -* A -* V -* C -*
      rp |-> primR Tbool 1$m (Vbool (bool_decide (2 * pos + k < count))) -* Q rp)
    |-- wp_method stock_decision_tu (stock_heap_has_child_ast k) [heap; pe] Q.
  Proof.
    intros Hsize Helem Hnpos Hpos Hcount Hk H I A V C.
    iIntros "(#Hmod & Hheap & He & HA & HV & Hcell & HQ)".
    iApply wp_method_intro. unfold stock_heap_has_child_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_heap_has_child_expr with "[$Hmod $Hheap $He $HA $HV $Hcell HQ]");
      [reflexivity|reflexivity|exact Hsize|exact Helem|exact Hnpos|exact Hpos|exact Hcount|exact Hk|].
    iIntros (ft Hft) "(_ & Hheap & He & HA & HV & Hcell) Hret".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hret".
    iApply Hft. iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. cbn. iNext. iApply ("HQ" with "Hheap He HA HV Hcell Hret").
  Qed.
End HeapChildTest.

Definition stock_heap_left_name : obj_name :=
  Nscoped stock_score_heap_class (Nfunction function_qualifiers.N "left" [Tuint]).
Definition stock_heap_right_name : obj_name :=
  Nscoped stock_score_heap_class (Nfunction function_qualifiers.N "right" [Tuint]).
Local Definition stock_heap_uint_lit z := Ecast (Cintegral Tuint) (Eint z Tint).
Local Definition stock_heap_child_slot k :=
  Ecast (Cintegral Tulong)
    (Ebinop Badd
      (Ebinop Bmul (stock_heap_uint_lit 2) (Ecast Cl2r (stock_score_heap_index_call "e")) Tuint)
      (stock_heap_uint_lit k) Tuint).
Definition stock_heap_child_ast k : Method :=
  Build_Method Tuint stock_score_heap_class QM [("e", Tuint)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq [release_assert; Sreturn (Some (stock_heap_read_array (stock_heap_child_slot k)))]))).

Lemma stock_heap_left_in_tu :
  stock_decision_tu.(symbols) !! stock_heap_left_name = Some (Omethod (stock_heap_child_ast 1)).
Proof. vm_compute. reflexivity. Qed.

Lemma stock_heap_right_in_tu :
  stock_decision_tu.(symbols) !! stock_heap_right_name = Some (Omethod (stock_heap_child_ast 2)).
Proof. vm_compute. reflexivity. Qed.

Section HeapChildRead.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_heap_uint_lit ρ z K :
    int_bound z -> 0 <= z ->
    K (Vint z) FreeTemps.id |-- wp_operand stock_decision_tu ρ (stock_heap_uint_lit z) K.
  Proof.
    intros Hz Hnonneg. iIntros "HK". unfold stock_heap_uint_lit.
    iApply wp_operand_cast_integral. iApply (wp_op_int _ _ z); [exact Hz|].
    iExists (Vint z). iSplitR; [|iExact "HK"].
    iPureIntro. unfold conv_int. split; [apply int_bound_has_type; assumption|].
    cbn [representation_type]. unfold to_unsigned.
    f_equal. symmetry. apply Z.mod_small. cbn. unfold int_bound in Hz. lia.
  Qed.

  Local Lemma stock_heap_has_uint z :
    0 <= z <= 4294967295 -> has_type_prop (Vint z) Tuint.
  Proof. rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia. Qed.

  Local Lemma wp_stock_heap_child_slot ρ (heap pe positions : ptr)
      qh qi qs qb qe qcell elem npos pos k K :
    _this ρ = heap -> _local ρ "e" = pe -> is_Some (size_of σ Tuint) ->
    0 <= elem <= 4294967295 -> elem < npos <= 9223372036854775807 ->
    0 <= pos -> 2 * pos + k <= 4294967295 -> 1 <= k <= 2 ->
    let H := (heap |-> structR stock_score_heap_class qh$m)%I in
    let I := (pe |-> primR Tuint qi$m (Vint elem))%I in
    let V := stock_score_vector_extentR (stock_score_positions_address heap) positions qs qb qe npos in
    let C := (positions .[ Tuint ! elem ] |-> primR Tuint qcell$m (Vint pos))%I in
    let P := (denoteModule stock_decision_tu ** H ** I ** V ** C)%I in
    P ** (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* P -* K (Vint (2 * pos + k)) ft)
    |-- wp_operand stock_decision_tu ρ (stock_heap_child_slot k) K.
  Proof.
    intros Hthis Hlocal Hsize Helem Hnpos Hpos Hbound Hk H I V C P.
    unfold stock_heap_child_slot. iIntros "[HP HK]". iApply wp_operand_cast_integral.
    iApply (wp_stock_heap_unsigned_binop _ Badd _ _ (2 * pos) k Tuint _ (Vint (2 * pos + k)) P
      with "[$HP HK]"); [reflexivity|reflexivity|eexists; split; reflexivity| | | |].
    - eapply eval_add; try (apply stock_heap_has_uint; lia).
      cbn [arith_as]. symmetry. apply to_unsigned_bits_id. cbn. lia.
    - intros K_d.
      iApply (wp_stock_heap_unsigned_binop _ Bmul _ _ 2 pos Tuint _ (Vint (2 * pos)) P);
        [reflexivity|reflexivity|eexists; split; reflexivity| | |].
      + eapply eval_mul; try (apply stock_heap_has_uint; lia).
        cbn [arith_as]. symmetry. apply to_unsigned_bits_id. cbn. lia.
      + intros K_lit. iIntros "[HP HK]". iApply wp_stock_heap_uint_lit; [exact int_bound_2|lia|].
        iApply ("HK" with "[] HP"). iPureIntro. apply ft_nop_id.
      + intros K_idx. iIntros "((#Hmod & Hheap & He & HV & Hcell) & HK)".
        iApply (wp_stock_heap_child_position_read with "[$Hmod $Hheap $He $HV $Hcell HK]");
          [exact Hthis|exact Hlocal|exact Hsize|exact Helem|exact Hnpos|lia|].
        iIntros (ft Hft) "Hheap He HV Hcell".
        iApply ("HK" with "[%] [Hheap He HV Hcell]"); [exact Hft|]. unfold P. iFrame "#∗".
    - intros K_lit. iIntros "[HP HK]". iApply wp_stock_heap_uint_lit.
      + unfold int_bound. lia.
      + lia.
      + iApply ("HK" with "[] HP"). iPureIntro. apply ft_nop_id.
    - iIntros (ft Hft) "HP". iExists (Vint (2 * pos + k)). iSplitR.
      + iPureIntro. unfold conv_int. split; [apply stock_heap_has_uint; lia|].
        cbn [representation_type]. unfold to_unsigned.
        f_equal. symmetry. apply Z.mod_small. cbn. lia.
      + iApply ("HK" with "[%] HP"). exact Hft.
  Qed.

  (** A successful child test and the heap's unsigned size bound imply
      the 32-bit offset in left/right agrees with the tested 64-bit offset. *)
  Theorem wp_stock_heap_child (heap pe array positions : ptr)
      qh qi qs qb qps qpb qpe qcell qc elem count npos pos k child (Q : ptr -> epred) :
    is_Some (size_of σ Tuint) -> 0 <= elem <= 4294967295 ->
    elem < npos <= 9223372036854775807 ->
    0 <= pos -> 2 * pos + k < count -> count <= 4294967295 -> 1 <= k <= 2 ->
    let H := (heap |-> structR stock_score_heap_class qh$m)%I in
    let I := (pe |-> primR Tuint qi$m (Vint elem))%I in
    let A := (stock_score_array_address heap |-> stock_score_vectorR qs qb array)%I in
    let V := stock_score_vector_extentR (stock_score_positions_address heap) positions qps qpb qpe npos in
    let C := (positions .[ Tuint ! elem ] |-> primR Tuint qcell$m (Vint pos))%I in
    let Child := (array .[ Tuint ! (2 * pos + k) ] |-> primR Tuint qc$m (Vint child))%I in
    denoteModule stock_decision_tu ** H ** I ** A ** V ** C ** Child **
    (Forall rp : ptr, H -* I -* A -* V -* C -* Child -* rp |-> primR Tuint 1$m (Vint child) -* Q rp)
    |-- wp_method stock_decision_tu (stock_heap_child_ast k) [heap; pe] Q.
  Proof.
    intros Hsize Helem Hnpos Hpos Hexists Hcount Hk H I A V C Child.
    iIntros "(#Hmod & Hheap & He & HA & HV & Hcell & Hchild & HQ)".
    iApply wp_method_intro. unfold stock_heap_child_ast. cbn. iNext. iApply wp_seq.
    iApply wp_stock_release_assert.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    set (P := (denoteModule stock_decision_tu ** I ** V ** C)%I).
    iApply (wp_stock_heap_read_array _ heap array qh qs qb qc (2 * pos + k) child _ P
      with "[$Hmod $Hheap $HA $Hchild He HV Hcell HQ]"); [reflexivity| |].
    - intros K_e. iIntros "(Hheap & (#Hmod & He & HV & Hcell) & HK)".
      iApply (wp_stock_heap_child_slot with "[$Hmod $Hheap $He $HV $Hcell HK]");
        [reflexivity|reflexivity|exact Hsize|exact Helem|exact Hnpos|exact Hpos|lia|exact Hk|].
      iIntros (ft Hft) "(_ & Hheap & He & HV & Hcell)".
      iApply ("HK" with "[%] Hheap [He HV Hcell]"); [exact Hft|]. unfold P. iFrame "#∗".
    - iSplitL "He HV Hcell"; [unfold P; iFrame "#∗"|].
      iIntros (ft Hft) "Hheap HA Hchild (_ & He & HV & Hcell) Hret".
      iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hret".
      iApply Hft. iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
      iModIntro. cbn. iNext. iApply ("HQ" with "Hheap He HA HV Hcell Hchild Hret").
  Qed.
End HeapChildRead.

Local Definition stock_heap_sift_order :=
  Emember true stock_heap_pop_this (field_name.Id "less") false (Tnamed stock_score_order_class).
Definition stock_heap_sift_less arg_a arg_b :=
  Eoperator_call OOCall (operator_impl.MFunc stock_score_order_name Direct
    (Tfunction (@FunctionType type CC_C Ar_Definite Tbool [Tuint; Tuint])))
    [stock_heap_sift_order; stock_heap_pop_uint_local arg_a; stock_heap_pop_uint_local arg_b].
Local Definition stock_heap_uint_call name ret local :=
  Emember_call true
    (inl (name, Direct, Tfunction (@FunctionType type CC_C Ar_Definite ret [Tuint])))
    stock_heap_pop_this [stock_heap_pop_uint_local local].
Local Definition stock_heap_child_call name ret := stock_heap_uint_call name ret "e".
Local Definition stock_heap_sift_choose_right :=
  Sif None None (stock_heap_child_call stock_heap_has_right_name Tbool)
    (Sseq [Sdecl [Dvar "r" Tuint (Some (stock_heap_child_call stock_heap_right_name Tuint))];
      Sif None None (stock_heap_sift_less "c" "r")
        (Sexpr (Eassign (Evar "c" Tuint) (stock_heap_pop_uint_local "r") Tuint)) Sskip]) Sskip.
Local Definition stock_heap_sift_step :=
  Sseq [Sdecl [Dvar "c" Tuint (Some (stock_heap_child_call stock_heap_left_name Tuint))];
    stock_heap_sift_choose_right;
    Sif None None (Eunop Unot (stock_heap_sift_less "e" "c") Tbool) Sbreak Sskip;
    stock_heap_exchange_stmt "e" "c"].
Definition stock_heap_down_ast : Method :=
  Build_Method Tvoid stock_score_heap_class QM [("e", Tuint)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow (Some (UserDefined
      (Sseq [Swhile None (stock_heap_child_call stock_heap_has_left_name Tbool) stock_heap_sift_step]))).

Lemma stock_heap_down_in_tu :
  stock_decision_tu.(symbols) !! stock_heap_pop_down_name = Some (Omethod stock_heap_down_ast).
Proof. vm_compute. reflexivity. Qed.

Section HeapSiftCompare.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_heap_order_address (heap : ptr) :=
    heap ,, @o_field σ (Field stock_score_heap_class (field_name.Id "less")).

  (** Use the comparator stored in the heap when evaluating either
      comparison in the native sift-down body. *)
  Theorem wp_stock_heap_sift_less ρ (heap internal scores_buf pa pb : ptr)
      qh qo qi qs qbegin qptr arg_a arg_b a b scores s t K :
    _this ρ = heap -> _local ρ arg_a = pa -> _local ρ arg_b = pb ->
    0 <= a <= 4294967295 -> 0 <= b <= 4294967295 ->
    scores !! Z.to_nat a = Some s -> scores !! Z.to_nat b = Some t ->
    let H := (heap |-> structR stock_score_heap_class qh$m)%I in
    let S := stock_score_stabR (stock_heap_order_address heap) internal scores_buf qo qi qs qbegin qptr in
    let Scores := (scores_buf |-> arrayR Tdouble stock_score_double_cell scores)%I in
    let A := (pa |-> primR Tuint 1$m (Vint a))%I in
    let B := (pb |-> primR Tuint 1$m (Vint b))%I in
    denoteModule stock_decision_tu ** H ** S ** Scores ** A ** B **
    (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* H -* S -* Scores -* A -* B -*
      K (Vbool (stock_score_less a b s t)) ft)
    |-- wp_operand stock_decision_tu ρ (stock_heap_sift_less arg_a arg_b) K.
  Proof.
    intros Hthis Ha_local Hb_local Ha Hb Hsa Hsb H S Scores A B.
    iIntros "(#Hmod & Hheap & HS & Hscores & HA & HB & HK)".
    unfold stock_heap_sift_less. iApply wp_operand_operator_call. unfold wp_operator_call.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_mcall. iIntros "_".
    unfold wp_args. cbn. unfold WPE.Mseq. cbn [read_arrow].
    iApply wp_glval_lval; [reflexivity|]. unfold stock_heap_sift_order, stock_heap_pop_this.
    iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_score_heap_class heap qh false
      with "[$Hheap HS Hscores HA HB HK]"); [exact Hthis|].
    iIntros "Hheap". cbn [read_decl erase_qualifiers].
    iDestruct "HS" as "(Horder & Hptr & Hint & HV)".
    iDestruct (structR_reference_to with "Horder") as "#Href".
    iSplitR; [iExact "Href"|]. unfold wp.WPE.Mmap.
    iApply (wp_stock_heap_two_uint_args _ arg_a arg_b with "[$HA $HB Hheap Horder Hptr Hint HV Hscores HK]");
      [exact Ha_local|exact Hb_local|].
    iIntros (pa' pb' ft Hft) "HA HB Hpa Hpb".
    unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_decision_tu stock_score_order_name stock_score_order_ast
      stock_score_order_class Tbool [Tuint; Tuint] [stock_heap_order_address heap; pa'; pb']
      with "[$Hmod Horder Hptr Hint HV Hscores Hpa Hpb Hheap HA HB HK]");
      [exact stock_score_order_in_tu|reflexivity|eexists; reflexivity|].
    iApply (wp_stock_score_order with "[$Hmod $Hscores $Hpa $Hpb Horder Hptr Hint HV Hheap HA HB HK]");
      [exact Ha|exact Hb|exact Hsa|exact Hsb|].
    iSplitL "Horder Hptr Hint HV"; [unfold S, stock_score_stabR; iFrame|].
    iIntros (rp) "HS Hscores Hpa Hpb Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_decision_tu
        (zip_with (fun '(ty, _) p => (ty, p))
          [(Tuint, stock_heap_pop_uint_local arg_a); (Tuint, stock_heap_pop_uint_local arg_b)] [pa'; pb'])) =
      (FreeTemps.delete None Tuint pb' >*> (FreeTemps.delete None Tuint pa' >*> FreeTemps.id))%free)
      by reflexivity.
    rewrite Hdestroy -!interp_intro_seq -!interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Hpb". iFrame "Hpb".
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Hpa". iFrame "Hpa".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists (Vbool (stock_score_less a b s t)).
    iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hret". iFrame "Hret".
    iApply ("HK" with "[] Hheap HS Hscores HA HB").
    iPureIntro. apply ft_nop_seq; [exact Hft|apply ft_nop_id].
  Qed.
End HeapSiftCompare.

Section HeapSiftCalls.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_heap_one_uint_call ρ (heap pe : ptr) local elem name m ret result (P R : mpred) K :
    _this ρ = heap -> _local ρ local = pe ->
    stock_decision_tu.(symbols) !! name = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed stock_score_heap_class)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite ret [Tuint]))) ->
    is_Some m.(m_body) ->
    (~~ is_raw_or_undef result \/ (ret = Tvoid /\ result = Vvoid)) ->
    type_of (stock_heap_uint_call name ret local) = ret ->
    q_const (qual_norm (fun cv _ => cv) ret) = false ->
    (forall (arg : ptr) (Q : ptr -> epred), P ** arg |-> primR Tuint 1$m (Vint elem) **
      (Forall rp : ptr, R -* arg |-> primR Tuint 1$m (Vint elem) -*
        rp |-> primR (erase_qualifiers ret) 1$m result -* Q rp)
      |-- wp_method stock_decision_tu m [heap; arg] Q) ->
    denoteModule stock_decision_tu ** reference_to (Tnamed stock_score_heap_class) heap **
    pe |-> primR Tuint 1$m (Vint elem) ** P **
    (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -*
      pe |-> primR Tuint 1$m (Vint elem) -* R -* K result ft)
    |-- wp_operand stock_decision_tu ρ (stock_heap_uint_call name ret local) K.
  Proof.
    intros Hthis Hlocal Hsym Hsig Hbody Hvalue Htype Hqual Hmethod.
    iIntros "(#Hmod & #Href & HE & HP & HK)".
    unfold stock_heap_uint_call. iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq. cbn [read_arrow].
    unfold stock_heap_pop_this. iApply wp_operand_this. rewrite Hthis.
    iDestruct (observe (valid_ptr heap) with "Href") as "#Hvalid".
    iSplitR; [iExact "Hvalid"|]. iSplitR; [iExact "Href"|].
    unfold wp.WPE.Mmap. cbn -[call.wp_arg].
    iIntros (pre post argument Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post argument; simpl.
    iApply (wp_stock_pop_init_arg _ local with "[$HE HP HK]"); [exact Hlocal|].
    iIntros (arg) "HE Harg". unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_decision_tu name m stock_score_heap_class
      ret [Tuint] [heap; arg] with "[$Hmod HP HE Harg HK]"); [exact Hsym|exact Hsig|exact Hbody|].
    iApply (Hmethod with "[$HP $Harg HE HK]").
    iIntros (rp) "HP Harg Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_decision_tu
        (zip_with (fun '(ty, _) p => (ty, p))
          [(Tuint, stock_heap_pop_uint_local local)] (arg :: skipn 0 []))) =
      (FreeTemps.delete None Tuint arg >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    rewrite destroy_val_unfold /=. iApply anyR_wp_destroy_prim_val; [done|].
    iEval (rewrite primR_anyR) in "Harg". iSplitL "Harg"; [iExact "Harg"|].
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists result. unfold stock_heap_uint_call in Htype. rewrite Htype Hqual.
    destruct Hvalue as [Hvalue | [-> ->]];
      [iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hret" |
       iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret"].
    all: iFrame "Hret"; iApply ("HK" with "[] HE HP").
    all: iPureIntro; repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Local Definition stock_heap_sift_test_name (right : bool) :=
    if right then stock_heap_has_right_name else stock_heap_has_left_name.
  Local Definition stock_heap_sift_read_name (right : bool) :=
    if right then stock_heap_right_name else stock_heap_left_name.
  Local Definition stock_heap_child_delta (right : bool) : Z := if right then 2 else 1.

  (** Calling either native child test reads the position map and array
      extent through the method body and preserves both vectors. *)
  Theorem wp_stock_heap_sift_test ρ (heap pe array positions : ptr)
      qh qs qb qe qps qpb qpe (items slots : list Z) elem pos right K :
    _this ρ = heap -> _local ρ "e" = pe -> is_Some (size_of σ Tuint) ->
    0 <= elem <= 4294967295 -> 0 <= pos <= 4294967295 ->
    Z.of_nat (length items) <= 4294967295 -> Z.of_nat (length slots) <= 4294967296 ->
    slots !! Z.to_nat elem = Some pos ->
    let delta := stock_heap_child_delta right in
    let H := stock_score_heap_tablesR heap array positions qh qs qb qe qps qpb qpe items slots in
    let E := (pe |-> primR Tuint 1$m (Vint elem))%I in
    denoteModule stock_decision_tu ** H ** E **
    (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* H -* E -*
      K (Vbool (bool_decide (2 * pos + delta < Z.of_nat (length items)))) ft)
    |-- wp_operand stock_decision_tu ρ (stock_heap_child_call (stock_heap_sift_test_name right) Tbool) K.
  Proof.
    intros Hthis Hlocal Hsize Helem Hpos Hlen Hslen Hlookup delta H E.
    iIntros "(#Hmod & Htable & HE & HK)".
    iDestruct "Htable" as "(Hheap & HA & HV & Hitems & Hslots)".
    iDestruct (structR_reference_to with "Hheap") as "#Href".
    set (P := (denoteModule stock_decision_tu ** H)%I).
    iApply (wp_stock_heap_one_uint_call _ heap pe "e" elem _ (stock_heap_has_child_ast delta)
      Tbool (Vbool (bool_decide (2 * pos + delta < Z.of_nat (length items)))) P P
      with "[$Hmod $Href $HE Hheap HA HV Hitems Hslots HK]");
      [exact Hthis|exact Hlocal| |reflexivity|eexists; reflexivity|left; reflexivity|reflexivity|reflexivity| |].
    - destruct right; [exact stock_heap_has_right_in_tu|exact stock_heap_has_left_in_tu].
    - intros arg Q. iIntros "((#Hmod & Hheap & HA & HV & Hitems & Hslots) & Harg & HK)".
      iDestruct (stock_score_array_cell with "Hslots") as "[Hcell Hbuild]"; [exact Hlookup|].
      iEval (rewrite Z2Nat.id; [|lia]) in "Hcell".
      iEval (rewrite Z2Nat.id; [|lia]) in "Hbuild".
      pose proof (lookup_lt_Some _ _ _ Hlookup) as Hrange.
      iApply (wp_stock_heap_has_child heap arg array positions qh 1 qs qb qe qps qpb qpe 1
        elem (Z.of_nat (length items)) (Z.of_nat (length slots)) pos delta Q
        with "[$Hmod $Hheap $Harg $HA $HV $Hcell Hitems Hbuild HK]");
        [exact Hsize|exact Helem|lia|exact Hpos|lia|unfold delta, stock_heap_child_delta; destruct right; lia|].
      iIntros (rp) "Hheap Harg HA HV Hcell Hret".
      iDestruct ("Hbuild" $! pos with "Hcell") as "Hslots".
      iEval (rewrite (list_insert_id _ _ _ Hlookup)) in "Hslots".
      iApply ("HK" with "[Hheap HA HV Hitems Hslots] Harg Hret").
      unfold P, H, stock_score_heap_tablesR. iFrame "#∗".
    - iSplitL "Hheap HA HV Hitems Hslots".
      { unfold P, H, stock_score_heap_tablesR. iFrame "#∗". }
      iIntros (ft Hft) "HE [_ Htable]". iApply ("HK" with "[%] Htable HE"). exact Hft.
  Qed.

  (** Following a successful child test, the native read returns the
      item stored at that child and preserves the same table pair. *)
  Theorem wp_stock_heap_sift_child ρ (heap pe array positions : ptr)
      qh qs qb qe qps qpb qpe (items slots : list Z) elem pos child right K :
    _this ρ = heap -> _local ρ "e" = pe -> is_Some (size_of σ Tuint) ->
    0 <= elem <= 4294967295 -> 0 <= pos ->
    Z.of_nat (length items) <= 4294967295 -> Z.of_nat (length slots) <= 4294967296 ->
    slots !! Z.to_nat elem = Some pos ->
    let delta := stock_heap_child_delta right in
    items !! Z.to_nat (2 * pos + delta) = Some child ->
    let H := stock_score_heap_tablesR heap array positions qh qs qb qe qps qpb qpe items slots in
    let E := (pe |-> primR Tuint 1$m (Vint elem))%I in
    denoteModule stock_decision_tu ** H ** E **
    (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* H -* E -* K (Vint child) ft)
    |-- wp_operand stock_decision_tu ρ (stock_heap_child_call (stock_heap_sift_read_name right) Tuint) K.
  Proof.
    intros Hthis Hlocal Hsize Helem Hpos Hlen Hslen Hlookup delta Hchild H E.
    assert (Hdelta : 1 <= delta <= 2) by (unfold delta, stock_heap_child_delta; destruct right; lia).
    pose proof (lookup_lt_Some _ _ _ Hchild) as Hchild_range.
    pose proof (lookup_lt_Some _ _ _ Hlookup) as Hslot_range.
    iIntros "(#Hmod & Htable & HE & HK)".
    iDestruct "Htable" as "(Hheap & HV & Hpos_vec & Hitems & Hslots)".
    iDestruct (structR_reference_to with "Hheap") as "#Href".
    set (P := (denoteModule stock_decision_tu ** H)%I).
    iApply (wp_stock_heap_one_uint_call _ heap pe "e" elem _ (stock_heap_child_ast delta) Tuint (Vint child) P P
      with "[$Hmod $Href $HE Hheap HV Hpos_vec Hitems Hslots HK]");
      [exact Hthis|exact Hlocal| |reflexivity|eexists; reflexivity|left; reflexivity|reflexivity|reflexivity| |].
    - destruct right; [exact stock_heap_right_in_tu|exact stock_heap_left_in_tu].
    - intros arg Q. iIntros "((#Hmod & Hheap & [HA Hend] & HV & Hitems & Hslots) & Harg & HK)".
      iDestruct (stock_score_array_cell with "Hslots") as "[Hcell Hbuild_slots]"; [exact Hlookup|].
      iDestruct (stock_score_array_cell with "Hitems") as "[Hchild Hbuild_items]"; [exact Hchild|].
      iEval (rewrite Z2Nat.id; [|lia]) in "Hcell".
      iEval (rewrite Z2Nat.id; [|lia]) in "Hbuild_slots".
      iEval (rewrite Z2Nat.id; [|lia]) in "Hchild".
      iEval (rewrite Z2Nat.id; [|lia]) in "Hbuild_items".
      iApply (wp_stock_heap_child heap arg array positions qh 1 qs qb qps qpb qpe 1 1
        elem (Z.of_nat (length items)) (Z.of_nat (length slots)) pos delta child Q
        with "[$Hmod $Hheap $Harg $HA $HV $Hcell $Hchild Hend Hbuild_slots Hbuild_items HK]");
        [exact Hsize|exact Helem|lia|exact Hpos|lia|exact Hlen|exact Hdelta|].
      iIntros (rp) "Hheap Harg HA HV Hcell Hchild Hret".
      iDestruct ("Hbuild_slots" $! pos with "Hcell") as "Hslots".
      iDestruct ("Hbuild_items" $! child with "Hchild") as "Hitems".
      iEval (rewrite (list_insert_id _ _ _ Hlookup)) in "Hslots".
      iEval (rewrite (list_insert_id _ _ _ Hchild)) in "Hitems".
      iApply ("HK" with "[Hheap HA Hend HV Hitems Hslots] Harg Hret").
      unfold P, H, stock_score_heap_tablesR, stock_score_vector_extentR. iFrame "#∗".
    - iSplitL "Hheap HV Hpos_vec Hitems Hslots".
      { unfold P, H, stock_score_heap_tablesR. iFrame "#∗". }
      iIntros (ft Hft) "HE [_ Htable]". iApply ("HK" with "[%] Htable HE"). exact Hft.
  Qed.
End HeapSiftCalls.

Section HeapSiftExchange.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** The exact exchange in the loop moves the same variable to the
      selected child position, preserving the length and inverse map. *)
  Theorem wp_stock_heap_sift_exchange ρ (heap pe pc array positions : ptr)
      qh qs qb qe qps qpb qpe (items slots : list Z) i j elem child ss K :
    _this ρ = heap -> _local ρ "e" = pe -> _local ρ "c" = pc ->
    is_Some (size_of σ Tuint) ->
    Z.of_nat (length items) <= 4294967295 -> Z.of_nat (length slots) <= 4294967296 ->
    (i < j)%nat ->
    stock_score_inverse items slots -> items !! i = Some elem -> items !! j = Some child ->
    let H := stock_score_heap_tablesR heap array positions qh qs qb qe qps qpb qpe in
    let A := (pe |-> primR Tuint 1$m (Vint elem) ** pc |-> primR Tuint 1$m (Vint child))%I in
    let items' := stock_score_swap items i j elem child in
    let slots' := stock_score_swap slots (Z.to_nat elem) (Z.to_nat child) (Z.of_nat i) (Z.of_nat j) in
    stock_swap_entry ** H items slots ** A **
    ([| stock_score_inverse items' slots' |] -*
      [| slots' !! Z.to_nat elem = Some (Z.of_nat j) |] -* H items' slots' -* A -*
      wp_block stock_decision_tu ρ ss K)
    |-- wp_block stock_decision_tu ρ (stock_heap_exchange_stmt "e" "c" :: ss) K.
  Proof.
    intros Hthis He Hc Hsize Hlen Hslen Hij Hinv Hi Hj H A items' slots'.
    set (P := (stock_swap_entry ** H items slots)%I).
    set (R := ([| stock_score_inverse items' slots' |] ** H items' slots')%I).
    assert (Hitem' : items' !! j = Some elem).
    { unfold items', stock_score_swap. rewrite list_lookup_insert_ne; [|lia].
      apply list_lookup_insert_eq. eapply lookup_lt_Some; exact Hj. }
    iIntros "(Hsym & (Hheap & HV & Hpos & Hitems & Hslots) & HA & HK)".
    iDestruct "Hsym" as "([#Hmod #Hmove] & #Hswap)".
    iDestruct (structR_reference_to with "Hheap") as "#Href".
    rewrite (wp_block_unfold stock_decision_tu ρ (stock_heap_exchange_stmt "e" "c" :: ss) K).
    iModIntro. iNext. iModIntro.
    iAssert (wp stock_decision_tu ρ (stock_heap_exchange_stmt "e" "c")
      (Kseq (wp_block stock_decision_tu ρ ss) K))
      with "[Hheap HV Hpos Hitems Hslots HA HK]" as "Hbody".
    { iApply (wp_stock_heap_exchange_on_this _ heap pe pc "e" "c" elem child P R
        with "[$Hmod $Href $HA Hheap HV Hpos Hitems Hslots HK]");
        [exact Hthis|exact He|exact Hc| |].
      + intros pa pb Q. iIntros "([Hsym Htable] & Hargs & HK)".
        iApply (wp_stock_score_heap_exchange_tables heap pa pb array positions qh qs qb qe qps qpb qpe
          items slots i j elem child Q with "[$Hsym $Htable $Hargs HK]");
          [exact Hsize|exact Hlen|exact Hslen|exact Hinv|lia|exact Hi|exact Hj|].
        iIntros (rp Hinverse) "Htable Hargs Hret".
        iApply ("HK" with "[Htable] Hargs Hret"). unfold R, items', slots'. iFrame. done.
      + iSplitL "Hheap HV Hpos Hitems Hslots".
        { unfold P, stock_swap_entry, stock_score_heap_tablesR. iFrame "#∗". }
        iIntros "HA [%Hinverse Htable]".
        iApply ("HK" with "[%] [] Htable HA"); [exact Hinverse|].
        iPureIntro. destruct Hinverse as [Hforward _]. exact (proj2 (Hforward _ _ Hitem')). }
    iApply (wp_frame with "[] Hbody"); [reflexivity|].
    iIntros (rt). destruct rt; simpl;
      [iIntros "Hrest"; iApply (wp_block_fupd_mono with "Hrest") | by iIntros "$"..].
  Qed.
End HeapSiftExchange.

Section HeapSiftLeaf.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** At a leaf, the complete native method returns immediately after
      checking the left child. Both heap vectors stay intact. *)
  Theorem wp_stock_heap_down_leaf (heap pe array positions : ptr)
      qh qs qb qe qps qpb qpe (items slots : list Z) elem pos (Q : ptr -> epred) :
    is_Some (size_of σ Tuint) -> 0 <= elem <= 4294967295 -> 0 <= pos <= 4294967295 ->
    Z.of_nat (length items) <= 4294967295 -> Z.of_nat (length slots) <= 4294967296 ->
    slots !! Z.to_nat elem = Some pos -> Z.of_nat (length items) <= 2 * pos + 1 ->
    let H := stock_score_heap_tablesR heap array positions qh qs qb qe qps qpb qpe items slots in
    let E := (pe |-> primR Tuint 1$m (Vint elem))%I in
    denoteModule stock_decision_tu ** H ** E **
    (Forall rp : ptr, H -* E -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_decision_tu stock_heap_down_ast [heap; pe] Q.
  Proof.
    intros Hsize Helem Hpos Hlen Hslen Hlookup Hleaf H E.
    iIntros "(#Hmod & Htable & HE & HQ)".
    iApply wp_method_intro. unfold stock_heap_down_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro.
    iApply wp_while_unroll. unfold while_unroll. iApply wp_if.
    cbn [pre_stmt]. iNext. unfold wp_test.
    iApply (wp_stock_heap_sift_test _ heap pe array positions qh qs qb qe qps qpb qpe
      items slots elem pos false with "[$Hmod $Htable $HE HQ]");
      [reflexivity|reflexivity|exact Hsize|exact Helem|exact Hpos|exact Hlen|exact Hslen|exact Hlookup|].
    iIntros (ft Hft) "Htable HE".
    rewrite /stock_heap_child_delta bool_decide_false; [|lia].
    simpl. iApply Hft.
    iApply wp_break. iNext.
    iApply wp_block_fupd_mono. iApply wp_block_nil.
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iIntros (rp) "Hret". iNext. iApply ("HQ" with "Htable HE Hret").
  Qed.
End HeapSiftLeaf.

Section HeapSiftCandidate.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_heap_sift_copy_candidate ρ (pc pr : ptr) left right (K : Kpred) :
    _local ρ "c" = pc -> _local ρ "r" = pr ->
    pc |-> primR Tuint 1$m (Vint left) ** pr |-> primR Tuint 1$m (Vint right) **
    (pc |-> primR Tuint 1$m (Vint right) -* pr |-> primR Tuint 1$m (Vint right) -* K Normal)
    |-- wp stock_decision_tu ρ (Sexpr (Eassign (Evar "c" Tuint) (stock_heap_pop_uint_local "r") Tuint)) K.
  Proof.
    intros Hc Hr. iIntros "(HC & HR & HK)".
    iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of is_bf_glvalue]. iApply wp_lval_assign.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver /=. unfold WPE.Mseq.
    iApply (wp_stock_heap_pop_read_local with "[$HR HC HK]"); [exact Hr|].
    iIntros "HR". iApply wp_lval_var. rewrite Hc. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tuint pc) with "HC") as "#Href".
    iSplitR; [iExact "Href"|].
    iEval (rewrite primR_anyR) in "HC". iFrame "HC".
    iIntros "HC". iEval (rewrite tptsto_fuzzyR_intro tptsto_fuzzyR_Vxxx_primR //) in "HC".
    iApply (ft_nop_seq _ _ _ (ft_nop_id stock_decision_tu) (ft_nop_id stock_decision_tu)).
    iApply ("HK" with "HC HR").
  Qed.

  (** When both children exist, the native comparison selects the
      right child only if it outranks the left child. *)
  Theorem wp_stock_heap_sift_select_right ρ (heap internal scores_buf pc pr : ptr)
      qh qo qi qs qbegin qptr left right scores s t ss K :
    _this ρ = heap -> _local ρ "c" = pc -> _local ρ "r" = pr ->
    0 <= left <= 4294967295 -> 0 <= right <= 4294967295 ->
    scores !! Z.to_nat left = Some s -> scores !! Z.to_nat right = Some t ->
    let choose_right := stock_score_less left right s t in
    let candidate := if choose_right then right else left in
    let H := (heap |-> structR stock_score_heap_class qh$m)%I in
    let S := stock_score_stabR (stock_heap_order_address heap) internal scores_buf qo qi qs qbegin qptr in
    let Scores := (scores_buf |-> arrayR Tdouble stock_score_double_cell scores)%I in
    let C value := (pc |-> primR Tuint 1$m (Vint value))%I in
    let R := (pr |-> primR Tuint 1$m (Vint right))%I in
    denoteModule stock_decision_tu ** H ** S ** Scores ** C left ** R **
    (H -* S -* Scores -* C candidate -* R -* wp_block stock_decision_tu ρ ss K)
    |-- wp_block stock_decision_tu ρ
      (Sif None None (stock_heap_sift_less "c" "r")
        (Sexpr (Eassign (Evar "c" Tuint) (stock_heap_pop_uint_local "r") Tuint)) Sskip :: ss) K.
  Proof.
    intros Hthis HC HR Hleft Hright Hs Ht choose_right candidate H S Scores C R.
    set (P := (denoteModule stock_decision_tu ** H ** S ** Scores ** C left ** R **
      (H -* S -* Scores -* C candidate -* R -* wp_block stock_decision_tu ρ ss K))%I).
    iApply (wp_block_if stock_decision_tu _ _ _ _ _ _ choose_right P P).
    - intros K_e. iIntros "((#Hmod & Hheap & HS & Hscores & HC & HR & HP) & HK)".
      iApply (wp_stock_heap_sift_less with "[$Hmod $Hheap $HS $Hscores $HC $HR HP HK]");
        [exact Hthis|exact HC|exact HR|exact Hleft|exact Hright|exact Hs|exact Ht|].
      iIntros (ft Hft) "Hheap HS Hscores HC HR".
      iApply ("HK" with "[%] [Hheap HS Hscores HC HR HP]"); [exact Hft|].
      unfold P. iFrame "#∗".
    - intros Hchoose. iIntros "(_ & Hheap & HS & Hscores & HC & HR & HK)".
      iApply (wp_stock_heap_sift_copy_candidate with "[$HC $HR Hheap HS Hscores HK]"); [exact HC|exact HR|].
      iIntros "HC HR". unfold Kseq, Kseq_inner. simpl.
      iApply ("HK" with "Hheap HS Hscores [HC] HR").
      unfold candidate, C. rewrite Hchoose. iExact "HC".
    - intros Hchoose. iApply wp_skip_seq. iIntros "(_ & Hheap & HS & Hscores & HC & HR & HK)".
      iApply ("HK" with "Hheap HS Hscores [HC] HR").
      unfold candidate, C. rewrite Hchoose. iExact "HC".
  Qed.
End HeapSiftCandidate.

Section HeapSiftBreak.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** The exact break guard stops the iteration when the selected child
      does not outrank the moving variable. Otherwise it reaches exchange. *)
  Theorem wp_stock_heap_sift_break_guard ρ (heap internal scores_buf pe pc : ptr)
      qh qo qi qs qbegin qptr elem child scores s t ss (K : Kpred) :
    _this ρ = heap -> _local ρ "e" = pe -> _local ρ "c" = pc ->
    0 <= elem <= 4294967295 -> 0 <= child <= 4294967295 ->
    scores !! Z.to_nat elem = Some s -> scores !! Z.to_nat child = Some t ->
    let move := stock_score_less elem child s t in
    let H := (heap |-> structR stock_score_heap_class qh$m)%I in
    let S := stock_score_stabR (stock_heap_order_address heap) internal scores_buf qo qi qs qbegin qptr in
    let Scores := (scores_buf |-> arrayR Tdouble stock_score_double_cell scores)%I in
    let E := (pe |-> primR Tuint 1$m (Vint elem))%I in
    let C := (pc |-> primR Tuint 1$m (Vint child))%I in
    denoteModule stock_decision_tu ** H ** S ** Scores ** E ** C **
    (H -* S -* Scores -* E -* C -* if move then wp_block stock_decision_tu ρ ss K else K Break)
    |-- wp_block stock_decision_tu ρ
      (Sif None None (Eunop Unot (stock_heap_sift_less "e" "c") Tbool) Sbreak Sskip :: ss) K.
  Proof.
    intros Hthis HE HC Helem Hchild Hs Ht move H S Scores E C.
    set (P := (denoteModule stock_decision_tu ** H ** S ** Scores ** E ** C **
      (H -* S -* Scores -* E -* C -* if move then wp_block stock_decision_tu ρ ss K else K Break))%I).
    iApply (wp_block_if stock_decision_tu _ _ _ _ _ _ (negb move) P P).
    - intros K_e. iIntros "((#Hmod & Hheap & HS & Hscores & HE & HC & HP) & HK)".
      iApply wp_operand_unop.
      iApply (wp_stock_heap_sift_less with "[$Hmod $Hheap $HS $Hscores $HE $HC HP HK]");
        [exact Hthis|exact HE|exact HC|exact Helem|exact Hchild|exact Hs|exact Ht|].
      iIntros (ft Hft) "Hheap HS Hscores HE HC".
      iExists (Vbool (negb move)). iSplitR.
      + iPureIntro. apply eval_not_bool.
      + iApply ("HK" with "[%] [Hheap HS Hscores HE HC HP]"); [exact Hft|].
        unfold P. iFrame "#∗".
    - intros Hbreak. destruct move; [discriminate|].
      iIntros "(_ & Hheap & HS & Hscores & HE & HC & HK)".
      iApply wp_break. iNext. unfold Kseq, Kseq_inner. simpl.
      iApply ("HK" with "Hheap HS Hscores HE HC").
    - intros Hskip. destruct move; [|discriminate].
      iApply wp_skip_seq. iIntros "(_ & Hheap & HS & Hscores & HE & HC & HK)".
      iApply ("HK" with "Hheap HS Hscores HE HC").
  Qed.
End HeapSiftBreak.

Section HeapSiftChildDeclaration.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Definition stock_heap_sift_child_decl (right : bool) :=
    Sdecl [Dvar (if right then "r"%pstring else "c"%pstring) Tuint
      (Some (stock_heap_child_call (stock_heap_sift_read_name right) Tuint))].

  Local Lemma wp_stock_heap_sift_child_decl ρ (heap pe array positions : ptr)
      qh qs qb qe qps qpb qpe (items slots : list Z) elem pos child right ss K :
    _this ρ = heap -> _local ρ "e" = pe -> is_Some (size_of σ Tuint) ->
    0 <= elem <= 4294967295 -> 0 <= pos ->
    Z.of_nat (length items) <= 4294967295 -> Z.of_nat (length slots) <= 4294967296 ->
    slots !! Z.to_nat elem = Some pos ->
    items !! Z.to_nat (2 * pos + stock_heap_child_delta right) = Some child ->
    let H := stock_score_heap_tablesR heap array positions qh qs qb qe qps qpb qpe items slots in
    let E := (pe |-> primR Tuint 1$m (Vint elem))%I in
    let Name := if right then "r"%pstring else "c"%pstring in
    denoteModule stock_decision_tu ** H ** E **
    (Forall cell : ptr, H -* E -* cell |-> primR Tuint 1$m (Vint child) -*
      wp_block stock_decision_tu (Rbind Name cell ρ) ss
        (Kfree stock_decision_tu (1 >*> FreeTemps.delete (Some Name) Tuint cell)%free K))
    |-- wp_block stock_decision_tu ρ (stock_heap_sift_child_decl right :: ss) K.
  Proof.
    intros Hthis HE Hsize Helem Hpos Hlen Hslen Hslot Hchild H E Name.
    iIntros "(#Hmod & Htable & HE & HK)".
    rewrite wp_block_unfold. unfold stock_heap_sift_child_decl. rewrite wp_decls_eq /=.
    iModIntro. iNext. iIntros (cell).
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    iApply (wp_stock_heap_sift_child with "[$Hmod $Htable $HE HK]");
      [exact Hthis| |exact Hsize|exact Helem|exact Hpos|exact Hlen|exact Hslen|exact Hslot|exact Hchild|].
    { destruct right; exact HE. }
    iIntros (ft Hft) "Htable HE Hchild".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hchild".
    iApply Hft. do 2 iModIntro. iNext. iModIntro.
    iApply ("HK" with "Htable HE Hchild").
  Qed.

  Definition stock_heap_sift_pick (left : Z) (score : stock_score_double)
      (right : option (Z * stock_score_double)) : Z :=
    match right with
    | Some (candidate, right_score) =>
        if stock_score_less left candidate score right_score then candidate else left
    | None => left
    end.

  (** The native right-child guard reads the right slot only when it
      exists and preserves the heap and score tables throughout. *)
  Theorem wp_stock_heap_sift_choose_right ρ (heap internal scores_buf pe pc array positions : ptr)
      qh qo qi qstab qbegin qptr qs qb qe qps qpb qpe
      (items slots : list Z) scores elem pos left left_score right ss (K : Kpred) :
    _this ρ = heap -> _local ρ "e" = pe -> _local ρ "c" = pc ->
    is_Some (size_of σ Tuint) ->
    0 <= elem <= 4294967295 -> 0 <= pos <= 4294967295 -> 0 <= left <= 4294967295 ->
    Z.of_nat (length items) <= 4294967295 -> Z.of_nat (length slots) <= 4294967296 ->
    slots !! Z.to_nat elem = Some pos ->
    scores !! Z.to_nat left = Some left_score ->
    (match right with
    | Some (r, right_score) =>
        items !! Z.to_nat (2 * pos + 2) = Some r /\
        0 <= r <= 4294967295 /\ scores !! Z.to_nat r = Some right_score
    | None => Z.of_nat (length items) <= 2 * pos + 2
    end) ->
    let H := stock_score_heap_tablesR heap array positions qh qs qb qe qps qpb qpe items slots in
    let S := stock_score_stabR (stock_heap_order_address heap) internal scores_buf qo qi qstab qbegin qptr in
    let Scores := (scores_buf |-> arrayR Tdouble stock_score_double_cell scores)%I in
    let E := (pe |-> primR Tuint 1$m (Vint elem))%I in
    let C v := (pc |-> primR Tuint 1$m (Vint v))%I in
    denoteModule stock_decision_tu ** H ** S ** Scores ** E ** C left **
    (H -* S -* Scores -* E -* C (stock_heap_sift_pick left left_score right) -*
      wp_block stock_decision_tu ρ ss K)
    |-- wp_block stock_decision_tu ρ (stock_heap_sift_choose_right :: ss) K.
  Proof.
    intros Hthis HE HC Hsize Helem Hpos Hleft Hlen Hslen Hslot Hscore Hright H S Scores E C.
    set (exists_right := bool_decide (2 * pos + 2 < Z.of_nat (length items))).
    set (P := (denoteModule stock_decision_tu ** H ** S ** Scores ** E ** C left **
      (H -* S -* Scores -* E -* C (stock_heap_sift_pick left left_score right) -*
        wp_block stock_decision_tu ρ ss K))%I).
    unfold stock_heap_sift_choose_right.
    iApply (wp_block_if stock_decision_tu _ _ _ _ _ _ exists_right P P).
    - intros K_e. iIntros "((#Hmod & Htable & HS & Hscores & HE & HC & HP) & HK)".
      iApply (wp_stock_heap_sift_test _ heap pe array positions qh qs qb qe qps qpb qpe
        items slots elem pos true with "[$Hmod $Htable $HE HS Hscores HC HP HK]");
        [exact Hthis|exact HE|exact Hsize|exact Helem|exact Hpos|exact Hlen|exact Hslen|exact Hslot|].
      iIntros (ft Hft) "Htable HE".
      iApply ("HK" with "[%] [Htable HS Hscores HE HC HP]"); [exact Hft|]. unfold P. iFrame "#∗".
    - intros Hright_true. apply bool_decide_eq_true_1 in Hright_true.
      destruct right as [[r right_score]|]; [|lia].
      destruct Hright as (Hright_item & Hright_range & Hright_score).
      iIntros "(#Hmod & Htable & HS & Hscores & HE & HC & HK)". iApply wp_seq.
      iApply (wp_stock_heap_sift_child_decl _ heap pe array positions qh qs qb qe qps qpb qpe
        items slots elem pos r true with "[$Hmod $Htable $HE HS Hscores HC HK]");
        [exact Hthis|exact HE|exact Hsize|exact Helem|lia|exact Hlen|exact Hslen|exact Hslot|exact Hright_item|].
      iIntros (pr) "Htable HE HR".
      iDestruct "Htable" as "(Hheap & Har & Hpos & Hitems & Hslots)".
      iApply (wp_stock_heap_sift_select_right _ heap internal scores_buf pc pr
        qh qo qi qstab qbegin qptr left r scores left_score right_score
        with "[$Hmod $Hheap $HS $Hscores $HC $HR Har Hpos Hitems Hslots HE HK]");
        [exact Hthis|exact HC|reflexivity|exact Hleft|exact Hright_range|exact Hscore|exact Hright_score|].
      iIntros "Hheap HS Hscores HC HR". iApply wp_block_nil.
      rewrite /Kfree /Kfree_inner /=.
      rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete.
      iApply anyR_destroy_val_val; [reflexivity|].
      iEval (rewrite primR_anyR) in "HR". iFrame "HR".
      unfold Kseq, Kseq_inner. simpl.
      iApply ("HK" with "[Hheap Har Hpos Hitems Hslots] HS Hscores HE HC").
      unfold H, stock_score_heap_tablesR. iFrame.
    - intros Hright_false. apply bool_decide_eq_false_1 in Hright_false.
      destruct right as [[r sr]|].
      { destruct Hright as (Hitem & _ & _).
        pose proof (lookup_lt_Some _ _ _ Hitem) as Hlt. lia. }
      iApply wp_skip_seq. iIntros "(_ & Htable & HS & Hscores & HE & HC & HK)".
      iApply ("HK" with "Htable HS Hscores HE HC").
  Qed.
End HeapSiftChildDeclaration.

Definition stock_heap_sift_index (pos : nat) (left : Z) (score : stock_score_double)
    (right : option (Z * stock_score_double)) : nat :=
  Z.to_nat (2 * Z.of_nat pos +
    match right with
    | Some (r, sr) => if stock_score_less left r score sr then 2 else 1
    | None => 1
    end).

Lemma stock_heap_sift_pick_index (items : list Z) i left left_score right :
  items !! Z.to_nat (2 * Z.of_nat i + 1) = Some left ->
  (match right with
   | Some (r, _) => items !! Z.to_nat (2 * Z.of_nat i + 2) = Some r
   | None => True
   end) ->
  let j := stock_heap_sift_index i left left_score right in
  (i < j)%nat /\ items !! j = Some (stock_heap_sift_pick left left_score right).
Proof.
  intros Hleft Hright. unfold stock_heap_sift_index, stock_heap_sift_pick.
  destruct right as [[r sr]|]; cbn zeta.
  - destruct (stock_score_less left r left_score sr); split;
      [lia|exact Hright|lia|exact Hleft].
  - split; [lia|exact Hleft].
Qed.

Section HeapSiftIteration.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** One execution of the exact sift-down body chooses a child, then
      either breaks or exchanges that child with the moving variable. *)
  Theorem wp_stock_heap_sift_iteration ρ
      (heap internal scores_buf pe array positions : ptr)
      qh qo qi qstab qbegin qptr qs qb qe qps qpb qpe
      (items slots : list Z) scores i elem left left_score right elem_score child_score (K : Kpred) :
    _this ρ = heap -> _local ρ "e" = pe -> is_Some (size_of σ Tuint) ->
    Z.of_nat (length items) <= 4294967295 -> Z.of_nat (length slots) <= 4294967296 ->
    stock_score_inverse items slots ->
    items !! i = Some elem ->
    items !! Z.to_nat (2 * Z.of_nat i + 1) = Some left ->
    scores !! Z.to_nat left = Some left_score ->
    scores !! Z.to_nat elem = Some elem_score ->
    (match right with
    | Some (r, sr) => items !! Z.to_nat (2 * Z.of_nat i + 2) = Some r /\
        0 <= r <= 4294967295 /\ scores !! Z.to_nat r = Some sr
    | None => Z.of_nat (length items) <= 2 * Z.of_nat i + 2
    end) ->
    let child := stock_heap_sift_pick left left_score right in
    scores !! Z.to_nat child = Some child_score ->
    let j := stock_heap_sift_index i left left_score right in
    let move := stock_score_less elem child elem_score child_score in
    let H := stock_score_heap_tablesR heap array positions qh qs qb qe qps qpb qpe in
    let S := stock_score_stabR (stock_heap_order_address heap) internal scores_buf qo qi qstab qbegin qptr in
    let Scores := (scores_buf |-> arrayR Tdouble stock_score_double_cell scores)%I in
    let E := (pe |-> primR Tuint 1$m (Vint elem))%I in
    let items' := if move then stock_score_swap items i j elem child else items in
    let slots' := if move then stock_score_swap slots (Z.to_nat elem) (Z.to_nat child) (Z.of_nat i) (Z.of_nat j) else slots in
    stock_swap_entry ** H items slots ** S ** Scores ** E **
    ([| stock_score_inverse items' slots' |] -*
      [| slots' !! Z.to_nat elem = Some (Z.of_nat (if move then j else i)) |] -*
      H items' slots' -* S -* Scores -* E -* K (if move then Normal else Break))
    |-- wp stock_decision_tu ρ stock_heap_sift_step K.
  Proof.
    intros Hthis HE Hsize Hlen Hslen Hinv Hi Hleft Hleft_score Helem_score Hright child Hchild_score
      j move H S Scores E items' slots'.
    assert (Hright_lookup : match right with
      | Some (r, _) => items !! Z.to_nat (2 * Z.of_nat i + 2) = Some r
      | None => True
      end).
    { destruct right as [[r sr]|]; [exact (proj1 Hright)|constructor]. }
    destruct (stock_heap_sift_pick_index items i left left_score right Hleft Hright_lookup) as [Hij Hj].
    destruct Hinv as [Hforward Hback].
    destruct (Hforward _ _ Hi) as [Helem Hslot].
    destruct (Hforward _ _ Hleft) as [Hleft_range Hleft_slot].
    destruct (Hforward _ _ Hj) as [Hchild_range Hchild_slot].
    pose proof (lookup_lt_Some _ _ _ Hi) as Hipos.
    pose proof (lookup_lt_Some _ _ _ Hslot) as Hvalid_elem.
    pose proof (lookup_lt_Some _ _ _ Hleft_slot) as Hvalid_left.
    pose proof (lookup_lt_Some _ _ _ Hchild_slot) as Hvalid_child.
    iIntros "(Hsym & Htable & HS & Hscores & HE & HQ)".
    iDestruct "Hsym" as "([#Hmod #Hmove] & #Hswap)".
    unfold stock_heap_sift_step. iApply wp_seq.
    iApply (wp_stock_heap_sift_child_decl _ heap pe array positions qh qs qb qe qps qpb qpe
      items slots elem (Z.of_nat i) left false with "[$Hmod $Htable $HE HS Hscores HQ]");
      [exact Hthis|exact HE|exact Hsize|lia|lia|exact Hlen|exact Hslen|exact Hslot|exact Hleft|].
    iIntros (pc) "Htable HE HC".
    iApply (wp_stock_heap_sift_choose_right _ heap internal scores_buf pe pc array positions
      qh qo qi qstab qbegin qptr qs qb qe qps qpb qpe items slots scores elem (Z.of_nat i)
      left left_score right with "[$Hmod $Htable $HS $Hscores $HE $HC HQ]");
      [exact Hthis|exact HE|reflexivity|exact Hsize|lia|lia|lia|exact Hlen|exact Hslen|
       exact Hslot|exact Hleft_score|exact Hright|].
    iIntros "(Hheap & HA & HV & Hitems & Hslots) HS Hscores HE HC".
    iApply (wp_stock_heap_sift_break_guard _ heap internal scores_buf pe pc qh qo qi qstab qbegin qptr
      elem child scores elem_score child_score with "[$Hmod $Hheap $HS $Hscores $HE $HC HA HV Hitems Hslots HQ]");
      [exact Hthis|exact HE|reflexivity|lia|lia|exact Helem_score|exact Hchild_score|].
    iIntros "Hheap HS Hscores HE HC".
    destruct move eqn:Hdecision; unfold move in Hdecision; rewrite Hdecision.
    - iApply (wp_stock_heap_sift_exchange _ heap pe pc array positions qh qs qb qe qps qpb qpe
        items slots i j elem child with "[Hheap HA HV Hitems Hslots HE HC HS Hscores HQ]");
        [exact Hthis|exact HE|reflexivity|exact Hsize|exact Hlen|exact Hslen|exact Hij|
         split; assumption|exact Hi|exact Hj|].
      iSplitR; [unfold stock_swap_entry; iFrame "#"|].
      iSplitL "Hheap HA HV Hitems Hslots".
      { unfold H, stock_score_heap_tablesR. iFrame. }
      iSplitL "HE HC"; [iFrame|].
      iIntros (Hinverse Hnew) "Htable [HE HC]".
      iApply wp_block_nil. rewrite /Kfree /Kfree_inner /=.
      rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete.
      iApply anyR_destroy_val_val; [reflexivity|].
      iEval (rewrite primR_anyR) in "HC". iFrame "HC".
      iApply ("HQ" with "[%] [%] Htable HS Hscores HE"); assumption.
    - rewrite /Kfree /Kfree_inner /=.
      rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete.
      iApply anyR_destroy_val_val; [reflexivity|].
      iEval (rewrite primR_anyR) in "HC". iFrame "HC".
      iApply ("HQ" with "[] [%] [Hheap HA HV Hitems Hslots] HS Hscores HE").
      + iPureIntro. split; assumption.
      + exact Hslot.
      + unfold H, stock_score_heap_tablesR. iFrame.
  Qed.
End HeapSiftIteration.

Definition stock_heap_scored_items (scores : list stock_score_double) (items : list Z) : Prop :=
  forall i elem, items !! i = Some elem -> is_Some (scores !! Z.to_nat elem).

Local Lemma stock_heap_scored_swap scores items i j a b :
  stock_heap_scored_items scores items ->
  i <> j -> items !! i = Some a -> items !! j = Some b ->
  stock_heap_scored_items scores (stock_score_swap items i j a b).
Proof.
  intros Hscores Hneq Hi Hj k elem Hlookup.
  rewrite (stock_score_swap_lookup _ _ _ _ _ _ Hneq Hi Hj) in Hlookup.
  destruct (decide (k = i)); [injection Hlookup as <-; eauto|].
  destruct (decide (k = j)); [injection Hlookup as <-; eauto|eauto].
Qed.

Local Lemma stock_heap_sift_slot_bound (items slots : list Z) i elem :
  stock_score_inverse items slots -> items !! i = Some elem ->
  Z.of_nat (length slots) <= 4294967296 ->
  0 <= elem <= 4294967295 /\ slots !! Z.to_nat elem = Some (Z.of_nat i).
Proof.
  intros [Hforward _] Hlookup Hlen.
  destruct (Hforward _ _ Hlookup) as [Helem Hposition].
  pose proof (lookup_lt_Some _ _ _ Hposition). split; [lia|exact Hposition].
Qed.

Definition stock_heap_sift_left_index (i : nat) := Z.to_nat (2 * Z.of_nat i + 1).
Definition stock_heap_sift_right_index (i : nat) := Z.to_nat (2 * Z.of_nat i + 2).
Local Definition stock_heap_sift_right (scores : list stock_score_double) (items : list Z) i : option (Z * stock_score_double) :=
  match items !! stock_heap_sift_right_index i with
  | Some r => (fun s => (r, s)) <$> (scores !! Z.to_nat r)
  | None => None
  end.

Definition stock_heap_sift_next (scores : list stock_score_double)
    (items slots : list Z) (elem : Z) (i : nat) : option (list Z * list Z * nat) :=
  match items !! stock_heap_sift_left_index i with
  | None => None
  | Some left_child =>
      match scores !! Z.to_nat left_child, scores !! Z.to_nat elem with
      | Some left_score, Some elem_score =>
          let right := stock_heap_sift_right scores items i in
          let child := stock_heap_sift_pick left_child left_score right in
          match scores !! Z.to_nat child with
          | Some child_score =>
              if stock_score_less elem child elem_score child_score then
                let j := stock_heap_sift_index i left_child left_score right in
                Some (stock_score_swap items i j elem child,
                      stock_score_swap slots (Z.to_nat elem) (Z.to_nat child) (Z.of_nat i) (Z.of_nat j), j)
              else None
          | None => None
          end
      | _, _ => None
      end
  end.

(** Fuel bounds the number of remaining positions. On a valid heap the
    execution ends at a leaf or when the selected child does not outrank
    the moving variable. *)
Fixpoint stock_heap_sift_run (fuel : nat) (scores : list stock_score_double)
    (items slots : list Z) (elem : Z) (i : nat) : list Z * list Z :=
  match fuel with
  | O => (items, slots)
  | S remaining =>
      match stock_heap_sift_next scores items slots elem i with
      | Some (items', slots', j) => stock_heap_sift_run remaining scores items' slots' elem j
      | None => (items, slots)
      end
  end.

Local Lemma stock_heap_sift_right_valid scores items slots i :
  stock_score_inverse items slots -> stock_heap_scored_items scores items ->
  Z.of_nat (length slots) <= 4294967296 ->
  match stock_heap_sift_right scores items i with
  | Some (r, sr) => items !! Z.to_nat (2 * Z.of_nat i + 2) = Some r /\
      0 <= r <= 4294967295 /\ scores !! Z.to_nat r = Some sr
  | None => Z.of_nat (length items) <= 2 * Z.of_nat i + 2
  end.
Proof.
  intros Hinv Hscores Hlen. unfold stock_heap_sift_right.
  destruct (items !! stock_heap_sift_right_index i) as [r|] eqn:Hr.
  - destruct (Hscores _ _ Hr) as [sr Hscore]. rewrite Hscore. simpl.
    split; [exact Hr|]. split; [|exact Hscore].
    exact (proj1 (stock_heap_sift_slot_bound _ _ _ _ Hinv Hr Hlen)).
  - apply lookup_ge_None in Hr. unfold stock_heap_sift_right_index in Hr. lia.
Qed.

Section HeapSiftLoop.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_heap_sift_loop ρ
      (heap internal scores_buf pe array positions : ptr)
      qh qo qi qstab qbegin qptr qs qb qe qps qpb qpe scores elem (K : Kpred) :
    _this ρ = heap -> _local ρ "e" = pe -> is_Some (size_of σ Tuint) ->
    forall fuel items slots i,
    (length items - i <= fuel)%nat ->
    Z.of_nat (length items) <= 4294967295 -> Z.of_nat (length slots) <= 4294967296 ->
    stock_score_inverse items slots -> stock_heap_scored_items scores items ->
    items !! i = Some elem ->
    let H := stock_score_heap_tablesR heap array positions qh qs qb qe qps qpb qpe in
    let S := stock_score_stabR (stock_heap_order_address heap) internal scores_buf qo qi qstab qbegin qptr in
    let Scores := (scores_buf |-> arrayR Tdouble stock_score_double_cell scores)%I in
    let E := (pe |-> primR Tuint 1$m (Vint elem))%I in
    let final := stock_heap_sift_run fuel scores items slots elem i in
    let final_items := fst final in
    let final_slots := snd final in
    stock_swap_entry ** H items slots ** S ** Scores ** E **
    ([| stock_score_inverse final_items final_slots |] -*
      [| stock_heap_scored_items scores final_items |] -*
      [| length final_items = length items /\ length final_slots = length slots |] -*
      H final_items final_slots -* S -* Scores -* E -* K Normal)
    |-- wp stock_decision_tu ρ (Swhile None (stock_heap_child_call stock_heap_has_left_name Tbool)
      stock_heap_sift_step) K.
  Proof.
    intros Hthis HE Hsize fuel. induction fuel as [|fuel IH].
    - intros items slots i Hfuel _ _ _ _ Hi. exfalso.
      pose proof (lookup_lt_Some _ _ _ Hi). lia.
    - intros items slots i Hfuel Hlen Hslen Hinv Hscored Hi H S Scores E. cbn zeta.
      destruct (stock_heap_sift_slot_bound _ _ _ _ Hinv Hi Hslen) as [Helem Hslot].
      pose proof (lookup_lt_Some _ _ _ Hi) as Hipos.
      iIntros "(Hsym & Htable & HS & Hscores & HE & HQ)".
      iDestruct "Hsym" as "([#Hmod #Hmove] & #Hswap)".
      iApply wp_while_unroll. unfold while_unroll. iApply wp_if.
      cbn [pre_stmt]. iNext. unfold wp_test.
      iApply (wp_stock_heap_sift_test _ heap pe array positions qh qs qb qe qps qpb qpe
        items slots elem (Z.of_nat i) false with "[$Hmod $Htable $HE HS Hscores HQ]");
        [exact Hthis|exact HE|exact Hsize|exact Helem|lia|exact Hlen|exact Hslen|exact Hslot|].
      iIntros (ft Hft) "Htable HE".
      destruct (items !! stock_heap_sift_left_index i) as [left|] eqn:Hleft.
      + pose proof (lookup_lt_Some _ _ _ Hleft) as Hleft_pos.
        unfold stock_heap_sift_left_index in Hleft_pos.
        rewrite /stock_heap_child_delta bool_decide_eq_true_2; [|lia].
        simpl. iApply Hft.
        destruct (Hscored _ _ Hleft) as [left_score Hleft_score].
        destruct (Hscored _ _ Hi) as [elem_score Helem_score].
        set (right := stock_heap_sift_right scores items i).
        pose proof (stock_heap_sift_right_valid scores items slots i Hinv Hscored Hslen) as Hright.
        change (match right with
          | Some (r, sr) => items !! Z.to_nat (2 * Z.of_nat i + 2) = Some r /\
              0 <= r <= 4294967295 /\ scores !! Z.to_nat r = Some sr
          | None => Z.of_nat (length items) <= 2 * Z.of_nat i + 2
          end) in Hright.
        assert (Hright_lookup : match right with
          | Some (r, _) => items !! Z.to_nat (2 * Z.of_nat i + 2) = Some r
          | None => True
          end) by (destruct right as [[r sr]|]; [exact (proj1 Hright)|constructor]).
        set (child := stock_heap_sift_pick left left_score right).
        set (j := stock_heap_sift_index i left left_score right).
        destruct (stock_heap_sift_pick_index items i left left_score right Hleft Hright_lookup)
          as [Hij Hj].
        destruct (Hscored _ _ Hj) as [child_score Hchild_score].
        iApply (wp_stock_heap_sift_iteration ρ heap internal scores_buf pe array positions
          qh qo qi qstab qbegin qptr qs qb qe qps qpb qpe items slots scores i elem left left_score right
          elem_score child_score with "[$Htable $HS $Hscores $HE HQ]");
          [exact Hthis|exact HE|exact Hsize|exact Hlen|exact Hslen|exact Hinv|exact Hi|exact Hleft|
           exact Hleft_score|exact Helem_score|exact Hright|exact Hchild_score|].
        iSplitR; [unfold stock_swap_entry; iFrame "#"|].
        iIntros (Hout Hposition) "Htable HS Hscores HE".
        set (move := stock_score_less elem (stock_heap_sift_pick left left_score right)
          elem_score child_score) in *.
        assert (Hnext : stock_heap_sift_next scores items slots elem i =
          if move then Some (stock_score_swap items i j elem child,
            stock_score_swap slots (Z.to_nat elem) (Z.to_nat child) (Z.of_nat i) (Z.of_nat j), j)
          else None).
        { unfold stock_heap_sift_next.
          rewrite Hleft Hleft_score Helem_score -/right -/child Hchild_score -/move.
          destruct move; reflexivity. }
        iEval (rewrite Hnext) in "HQ".
        destruct move eqn:Hdecision; cbn in Hout, Hposition.
        * rewrite /Kloop /Kloop_inner /=. iNext.
          set (items' := stock_score_swap items i j elem child) in *.
          set (slots' := stock_score_swap slots (Z.to_nat elem) (Z.to_nat child) (Z.of_nat i) (Z.of_nat j)) in *.
          assert (Hlength : length items' = length items) by (unfold items', stock_score_swap; rewrite !length_insert; reflexivity).
          assert (Hslength : length slots' = length slots) by (unfold slots', stock_score_swap; rewrite !length_insert; reflexivity).
          assert (Hjpos : items' !! j = Some elem).
          { unfold items'. rewrite (stock_score_swap_lookup items i j j elem child (Nat.lt_neq _ _ Hij) Hi Hj).
            rewrite decide_False; [rewrite decide_True; reflexivity|lia]. }
          iApply (IH items' slots' j with "[$Htable $HS $Hscores $HE HQ]");
            [rewrite Hlength; lia|now rewrite Hlength|now rewrite Hslength|exact Hout|
             eapply stock_heap_scored_swap; [exact Hscored|lia|exact Hi|exact Hj]|exact Hjpos|].
          iSplitR; [unfold stock_swap_entry; iFrame "#"|].
          destruct (stock_heap_sift_run fuel scores items' slots' elem j) as [out_items out_slots].
          iIntros (Hout_inv Hout_scores Hout_length) "Htable HS Hscores HE".
          destruct Hout_length as [Hout_items Hout_slots].
          iApply ("HQ" with "[%] [%] [] Htable HS Hscores HE"); [exact Hout_inv|exact Hout_scores|].
          iPureIntro. split; congruence.
        * rewrite /Kloop /Kloop_inner /=.
          iApply ("HQ" with "[%] [%] [] Htable HS Hscores HE");
            [exact Hout|exact Hscored|iPureIntro; auto].
      + apply lookup_ge_None in Hleft as Hleft_absent.
        unfold stock_heap_sift_left_index in Hleft_absent.
        rewrite /stock_heap_child_delta bool_decide_false; [|lia].
        simpl. iApply Hft. iApply wp_break. iNext.
        assert (Hnext : stock_heap_sift_next scores items slots elem i = None).
        { unfold stock_heap_sift_next. now rewrite Hleft. }
        iEval (rewrite Hnext) in "HQ".
        iApply ("HQ" with "[%] [%] [] Htable HS Hscores HE");
          [exact Hinv|exact Hscored|iPureIntro; auto].
  Qed.
End HeapSiftLoop.

Definition stock_heap_sift_result scores items slots elem i :=
  stock_heap_sift_run (length items - i)%nat scores items slots elem i.

Section HeapSiftMethod.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** The native down method implements the deterministic child-selection
      run and preserves the score table and inverse map. *)
  Theorem wp_stock_heap_down (heap internal scores_buf pe array positions : ptr)
      qh qo qi qstab qbegin qptr qs qb qe qps qpb qpe scores elem items slots i
      (Q : ptr -> epred) :
    is_Some (size_of σ Tuint) ->
    Z.of_nat (length items) <= 4294967295 -> Z.of_nat (length slots) <= 4294967296 ->
    stock_score_inverse items slots -> stock_heap_scored_items scores items ->
    items !! i = Some elem ->
    let H := stock_score_heap_tablesR heap array positions qh qs qb qe qps qpb qpe in
    let S := stock_score_stabR (stock_heap_order_address heap) internal scores_buf qo qi qstab qbegin qptr in
    let Scores := (scores_buf |-> arrayR Tdouble stock_score_double_cell scores)%I in
    let E := (pe |-> primR Tuint 1$m (Vint elem))%I in
    let final := stock_heap_sift_result scores items slots elem i in
    let final_items := fst final in
    let final_slots := snd final in
    stock_swap_entry ** H items slots ** S ** Scores ** E **
    (Forall rp : ptr, [| stock_score_inverse final_items final_slots |] -*
      [| stock_heap_scored_items scores final_items |] -*
      [| length final_items = length items /\ length final_slots = length slots |] -*
      H final_items final_slots -* S -* Scores -* E -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_decision_tu stock_heap_down_ast [heap; pe] Q.
  Proof.
    intros Hsize Hlen Hslen Hinv Hscored Hi H S Scores E. cbn zeta.
    iIntros "(Hsym & Htable & HS & Hscores & HE & HQ)".
    iApply wp_method_intro. unfold stock_heap_down_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro.
    iApply (wp_stock_heap_sift_loop _ heap internal scores_buf pe array positions
      qh qo qi qstab qbegin qptr qs qb qe qps qpb qpe scores elem _
      with "[$Hsym $Htable $HS $Hscores $HE HQ]");
      [reflexivity|reflexivity|exact Hsize|apply Nat.le_refl|exact Hlen|exact Hslen|
       exact Hinv|exact Hscored|exact Hi|].
    iIntros (Hfinal Hfinal_scores Hfinal_len) "Htable HS Hscores HE".
    iApply wp_block_fupd_mono. iApply wp_block_nil.
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iIntros (rp) "Hret". iNext.
    iApply ("HQ" with "[%] [%] [%] Htable HS Hscores HE Hret"); assumption.
  Qed.
End HeapSiftMethod.

Local Lemma stock_heap_sift_result_singleton scores elem slots :
  stock_heap_sift_result scores [elem] slots elem 0 = ([elem], slots).
Proof. reflexivity. Qed.

Section HeapPopRepair.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** The exact post-pop guard either calls down on the replacement
      root or skips it when the heap has only that root. *)
  Theorem wp_stock_heap_pop_repair ρ (heap internal scores_buf plast array positions : ptr)
      qh qo qi qstab qbegin qptr qs qb qe qps qpb qpe scores last items slots ss (K : Kpred) :
    _this ρ = heap -> _local ρ "last" = plast -> is_Some (size_of σ Tuint) ->
    Z.of_nat (length items) <= 4294967295 -> Z.of_nat (length slots) <= 4294967296 ->
    stock_score_inverse items slots -> stock_heap_scored_items scores items ->
    items !! 0%nat = Some last ->
    let H := stock_score_heap_tablesR heap array positions qh qs qb qe qps qpb qpe in
    let S := stock_score_stabR (stock_heap_order_address heap) internal scores_buf qo qi qstab qbegin qptr in
    let Scores := (scores_buf |-> arrayR Tdouble stock_score_double_cell scores)%I in
    let Last := (plast |-> primR Tuint 1$m (Vint last))%I in
    let final := stock_heap_sift_result scores items slots last 0%nat in
    let final_items := fst final in
    let final_slots := snd final in
    stock_swap_entry ** H items slots ** S ** Scores ** Last **
    ([| stock_score_inverse final_items final_slots |] -*
      [| stock_heap_scored_items scores final_items |] -*
      [| length final_items = length items /\ length final_slots = length slots |] -*
      H final_items final_slots -* S -* Scores -* Last -* wp_block stock_decision_tu ρ ss K)
    |-- wp_block stock_decision_tu ρ (stock_heap_pop_repair_guard :: ss) K.
  Proof.
    intros Hthis Hlast Hsize Hlen Hslen Hinv Hscored Hi H S Scores Last final final_items final_slots.
    set (P := (stock_swap_entry ** H items slots ** S ** Scores ** Last **
      ([| stock_score_inverse final_items final_slots |] -*
        [| stock_heap_scored_items scores final_items |] -*
        [| length final_items = length items /\ length final_slots = length slots |] -*
        H final_items final_slots -* S -* Scores -* Last -* wp_block stock_decision_tu ρ ss K))%I).
    unfold stock_heap_pop_repair_guard.
    iApply (wp_block_if stock_decision_tu _ _ _ _ _ _ (bool_decide (Z.of_nat (length items) > 1)) P P).
    - intros K_e. iIntros "((Hsym & (Hheap & HA & HV & Hitems & Hslots) & HS & Hscores & Hlast & HQ) & HK)".
      iDestruct "Hsym" as "([#Hmod #Hmove] & #Hswap)".
      iApply (wp_stock_heap_pop_needs_work _ heap array qh qs qb qe (Z.of_nat (length items))
        with "[$Hmod $Hheap $HA HV Hitems Hslots HS Hscores Hlast HQ HK]");
        [exact Hthis|exact Hsize|lia|].
      iIntros (ft Hft) "Hheap HA".
      iApply ("HK" with "[%] [Hheap HA HV Hitems Hslots HS Hscores Hlast HQ]"); [exact Hft|].
      unfold P, stock_swap_entry, H, stock_score_heap_tablesR. iFrame "#∗".
    - intros _. iIntros "(Hsym & (Hheap & HA & HV & Hitems & Hslots) & HS & Hscores & Hlast & HQ)".
      iDestruct "Hsym" as "([#Hmod #Hmove] & #Hswap)".
      iDestruct (structR_reference_to with "Hheap") as "#Href".
      iApply wp_expr. iNext. unfold wp_discard. cbn [type_of valcat_of is_value_type].
      set (Before := (stock_swap_entry ** H items slots ** S ** Scores)%I).
      set (After := ([| stock_score_inverse final_items final_slots |] **
        [| stock_heap_scored_items scores final_items |] **
        [| length final_items = length items /\ length final_slots = length slots |] **
        H final_items final_slots ** S ** Scores)%I).
      iApply (wp_stock_heap_one_uint_call _ heap plast "last" last stock_heap_pop_down_name stock_heap_down_ast
        Tvoid Vvoid Before After with "[$Hmod $Href $Hlast Hheap HA HV Hitems Hslots HS Hscores HQ]");
        [exact Hthis|exact Hlast|exact stock_heap_down_in_tu|reflexivity|eexists; reflexivity|
         right; split; reflexivity|reflexivity|reflexivity| |].
      + intros arg Q. iIntros "((Hsym & Htable & HS & Hscores) & Harg & HK)".
        iApply (wp_stock_heap_down heap internal scores_buf arg array positions
          qh qo qi qstab qbegin qptr qs qb qe qps qpb qpe scores last items slots 0%nat Q
          with "[$Hsym $Htable $HS $Hscores $Harg HK]");
          [exact Hsize|exact Hlen|exact Hslen|exact Hinv|exact Hscored|exact Hi|].
        iIntros (rp Hout Hout_scores Hlength) "Htable HS Hscores Harg Hret".
        iApply ("HK" with "[Htable HS Hscores] Harg Hret").
        unfold After. iFrame. done.
      + iSplitL "Hheap HA HV Hitems Hslots HS Hscores".
        { unfold Before, stock_swap_entry, H, stock_score_heap_tablesR. iFrame "#∗". }
        iIntros (ft Hft) "Hlast (%Hout & %Hout_scores & %Hlength & Htable & HS & Hscores)".
        iApply Hft. unfold Kseq, Kseq_inner. simpl.
        iApply ("HQ" with "[%] [%] [%] Htable HS Hscores Hlast"); assumption.
    - intros Hskip. apply bool_decide_eq_false_1 in Hskip.
      destruct items as [|elem [|extra rest]]; [discriminate| |simpl in Hskip; lia].
      injection Hi as <-.
      iApply wp_skip_seq. iIntros "(_ & Htable & HS & Hscores & Hlast & HQ)".
      iApply ("HQ" with "[%] [%] [] Htable HS Hscores Hlast");
        [exact Hinv|exact Hscored|iPureIntro; auto].
  Qed.
End HeapPopRepair.

Local Lemma stock_heap_scored_pop scores middle root last :
  stock_heap_scored_items scores ((root :: middle) ++ [last]) ->
  stock_heap_scored_items scores (last :: middle).
Proof.
  intros Hscored [|i] v Hv.
  - change (Some last = Some v) in Hv. injection Hv as <-.
    apply (Hscored (length (root :: middle))).
    rewrite lookup_app_r; [|lia].
    replace (length (root :: middle) - length (root :: middle))%nat with 0%nat by lia.
    reflexivity.
  - apply (Hscored (S i)). rewrite lookup_app_l; [exact Hv|].
    pose proof (lookup_lt_Some _ _ _ Hv). simpl in *. lia.
Qed.

Section HeapPopMany.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** For every heap with at least two entries, the complete native pop
      returns the old root and installs the exact sift result. The score
      table and the array capacity are preserved. *)
  Theorem wp_stock_heap_pop_many (heap internal scores_buf array positions : ptr)
      qh qo qi qstab qbegin qptr qs qb qc qe qps qpb qpe
      (scores : list stock_score_double) (middle slots : list Z) root last capacity sz
      (Q : ptr -> epred) :
    size_of σ Tuint = Some sz -> (0 < sz)%N ->
    Z.of_nat (length middle) + 2 <= 4294967295 -> Z.of_nat (length slots) <= 4294967296 ->
    0 <= capacity <= 9223372036854775807 ->
    let Before := (root :: middle) ++ [last] in
    stock_score_inverse Before slots -> stock_heap_scored_items scores Before ->
    let Index := length (root :: middle) in
    let Exchanged := stock_score_swap slots (Z.to_nat root) (Z.to_nat last) 0 (Z.of_nat Index) in
    let After := last :: middle in
    let Slots := <[Z.to_nat root := 4294967295]> Exchanged in
    let Final := stock_heap_sift_result scores After Slots last 0%nat in
    let FI := fst Final in
    let FS := snd Final in
    let V := stock_score_array_address heap in
    let H := stock_score_heap_tablesR heap array positions qh qs qb 1 qps qpb qpe in
    let S := stock_score_stabR (stock_heap_order_address heap) internal scores_buf qo qi qstab qbegin qptr in
    let Scores := (scores_buf |-> arrayR Tdouble stock_score_double_cell scores)%I in
    let Cap := stock_vector_capacity_endR V (array .[ Tuint ! capacity ]) qc qe in
    let G := (_global stock_heap_invalid_name |-> primR Tuint 1$c (Vint 4294967295))%I in
    stock_swap_entry ** stock_vector_pop_symbols V ** H Before slots ** S ** Scores ** Cap ** G **
    (Forall rp : ptr, [| stock_score_inverse FI FS |] -*
      [| stock_heap_scored_items scores FI |] -*
      [| length FI = length After /\ length FS = length slots |] -*
      H FI FS -* S -* Scores -* Cap -* G -* array .[ Tuint ! Z.of_nat Index ] |-> tblockR Tuint 1$m -*
      rp |-> primR Tuint 1$m (Vint root) -* Q rp)
    |-- wp_method stock_decision_tu stock_heap_pop_ast [heap] Q.
  Proof.
    intros Hsize Hpositive Hlen Hslen Hcapacity Before Hinv Hscored Index Exchanged After Slots Final
      FI FS V H S Scores Cap G.
    assert (Hknown : is_Some (size_of σ Tuint)) by (rewrite Hsize; eauto).
    assert (Hslen' : length Slots = length slots)
      by (unfold Slots, Exchanged, stock_score_swap; rewrite !length_insert; reflexivity).
    iIntros "(Hsym & Hsymbols & Htable & HS & Hscores & Hcap & HG & HQ)".
    iDestruct "Hsym" as "([#Hmod #Hmove] & #Hswap)".
    iApply wp_method_intro. unfold stock_heap_pop_ast. cbn. iNext. iApply wp_seq.
    iApply wp_stock_release_assert.
    iApply (wp_stock_heap_pop_prefix _ heap array positions qh qs qb qc qe qps qpb qpe
      middle slots root last capacity sz
      with "[$Hsymbols $Htable $Hcap $HG HS Hscores HQ]");
      [reflexivity|exact Hsize|exact Hpositive|exact Hlen|exact Hslen|exact Hcapacity|exact Hinv|].
    iSplitR; [unfold stock_swap_entry; iFrame "#"|].
    iIntros (pres plast Hinverse) "Htable Hcap HG Hblock Hres Hlast".
    iApply (wp_stock_heap_pop_repair _ heap internal scores_buf plast array positions
      qh qo qi qstab qbegin qptr qs qb 1 qps qpb qpe scores last After Slots
      with "[$Htable $HS $Hscores $Hlast Hcap HG Hblock Hres HQ]");
      [reflexivity|reflexivity|exact Hknown|unfold After; simpl; lia|rewrite Hslen'; exact Hslen|
       exact Hinverse|eapply stock_heap_scored_pop; exact Hscored|reflexivity|].
    iSplitR; [unfold stock_swap_entry; iFrame "#"|].
    iIntros (Hfinal Hfinal_scores Hfinal_length) "(Hheap & HA & HV & Hitems & Hslots) HS Hscores Hlast".
    iApply (wp_stock_heap_pop_check_stmt with "[$Hmod $Hheap HA HV Hitems Hslots HS Hscores Hcap HG Hblock Hres Hlast HQ]");
      [reflexivity|].
    iIntros "Hheap". rewrite wp_block_unfold. unfold stock_heap_pop_return.
    iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_heap_pop_read_local with "[$Hres Hheap HA HV Hitems Hslots HS Hscores Hcap HG Hblock Hlast HQ]");
      [reflexivity|].
    iIntros "Hres Hret". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hret".
    iApply (ft_nop_id stock_decision_tu). iNext.
    rewrite /Kseq /Kseq_inner /Kfree /Kfree_inner /=.
    iModIntro. cbn. rewrite -!interp_intro_seq -interp_intro_id -!interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Hlast". iFrame "Hlast".
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Hres". iFrame "Hres".
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. iApply ("HQ" with "[%] [%] [] [Hheap HA HV Hitems Hslots] HS Hscores Hcap HG Hblock Hret");
      [exact Hfinal|exact Hfinal_scores| |].
    - iPureIntro. destruct Hfinal_length as [Hitems_count Hslots_count].
      split; [exact Hitems_count|]. transitivity (length Slots); assumption.
    - unfold H, stock_score_heap_tablesR. iFrame.
  Qed.
End HeapPopMany.

Definition stock_heap_pop_result (scores : list stock_score_double) (root : Z)
    (rest slots : list Z) : list Z * list Z :=
  match rest with
  | [] => ([], <[Z.to_nat root := 4294967295]> slots)
  | _ :: _ =>
      let replacement := List.last rest root in
      let remaining := replacement :: removelast rest in
      let swapped := stock_score_swap slots (Z.to_nat root) (Z.to_nat replacement) 0 (Z.of_nat (length rest)) in
      stock_heap_sift_result scores remaining (<[Z.to_nat root := 4294967295]> swapped) replacement 0%nat
  end.

Local Lemma stock_heap_pop_result_snoc scores root middle replacement slots :
  stock_heap_pop_result scores root (middle ++ [replacement]) slots =
  stock_heap_sift_result scores (replacement :: middle)
    (<[Z.to_nat root := 4294967295]>
      (stock_score_swap slots (Z.to_nat root) (Z.to_nat replacement) 0 (Z.of_nat (length (root :: middle)))))
    replacement 0%nat.
Proof.
  unfold stock_heap_pop_result.
  assert (Hne : middle ++ [replacement] <> []) by (destruct middle; discriminate).
  destruct (middle ++ [replacement]) as [|head rest] eqn:Htail; [contradiction|].
  rewrite -Htail last_last removelast_last length_app /=.
  replace (length middle + 1)%nat with (S (length middle)) by lia. reflexivity.
Qed.

Section HeapPopAll.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** A single contract for the native pop on any nonempty score heap.
      Its result is ready to be reused by the selector's pruning loop. *)
  Theorem wp_stock_heap_pop_nonempty (heap internal scores_buf array positions : ptr)
      qh qo qi qstab qbegin qptr qs qb qc qe qps qpb qpe
      (scores : list stock_score_double) (rest slots : list Z) root capacity sz
      (Q : ptr -> epred) :
    size_of σ Tuint = Some sz -> (0 < sz)%N ->
    Z.of_nat (length (root :: rest)) <= 4294967295 -> Z.of_nat (length slots) <= 4294967296 ->
    0 <= capacity <= 9223372036854775807 ->
    stock_score_inverse (root :: rest) slots -> stock_heap_scored_items scores (root :: rest) ->
    let Final := stock_heap_pop_result scores root rest slots in
    let FI := fst Final in
    let FS := snd Final in
    let V := stock_score_array_address heap in
    let H := stock_score_heap_tablesR heap array positions qh qs qb 1 qps qpb qpe in
    let S := stock_score_stabR (stock_heap_order_address heap) internal scores_buf qo qi qstab qbegin qptr in
    let Scores := (scores_buf |-> arrayR Tdouble stock_score_double_cell scores)%I in
    let Cap := stock_vector_capacity_endR V (array .[ Tuint ! capacity ]) qc qe in
    let G := (_global stock_heap_invalid_name |-> primR Tuint 1$c (Vint 4294967295))%I in
    stock_swap_entry ** stock_vector_pop_symbols V ** H (root :: rest) slots ** S ** Scores ** Cap ** G **
    (Forall rp : ptr, [| stock_score_inverse FI FS |] -*
      [| stock_heap_scored_items scores FI |] -*
      [| length FI = length rest /\ length FS = length slots |] -*
      H FI FS -* S -* Scores -* Cap -* G -* array .[ Tuint ! Z.of_nat (length rest) ] |-> tblockR Tuint 1$m -*
      rp |-> primR Tuint 1$m (Vint root) -* Q rp)
    |-- wp_method stock_decision_tu stock_heap_pop_ast [heap] Q.
  Proof.
    induction rest as [|replacement middle _] using rev_ind.
    - intros Hsize Hpositive Hlen Hslen Hcapacity Hinv Hscored. cbn zeta.
      assert (Hfirst : [root] !! 0%nat = Some root) by reflexivity.
      destruct (stock_heap_sift_slot_bound _ _ _ _ Hinv Hfirst Hslen) as [Hroot Hslot].
      pose proof (lookup_lt_Some _ _ _ Hslot) as Hroot_pos.
      iIntros "(_ & Hsym & (Hheap & HA & HV & Hitems & Hslots) & HS & Hscores & Hcap & HG & HQ)".
      iDestruct (stock_score_array_cell with "Hslots") as "[Hslot Hbuild]"; [exact Hslot|].
      iEval (rewrite Z2Nat.id; [|lia]) in "Hslot".
      iEval (rewrite Z2Nat.id; [|lia]) in "Hbuild".
      iEval (change [root] with ([] ++ [root]); rewrite arrayR_snoc !_at_sep !_at_offsetR _at_sep) in "Hitems".
      iDestruct "Hitems" as "(Hempty & Htyped & Hroot)".
      iApply (wp_stock_heap_pop_singleton heap array positions qh qs qb qc qe qps qpb qpe root
        (Z.of_nat (length slots)) capacity sz Q
        with "[$Hsym $Hheap $HA $Hcap $HV $HG $Hroot $Hslot Hempty Hbuild HS Hscores HQ]");
        [exact Hsize|exact Hpositive|exact Hroot|lia|exact Hcapacity|].
      iIntros (rp) "Hheap HA Hcap HV HG Hblock Hslot Hret".
      iDestruct ("Hbuild" $! 4294967295 with "Hslot") as "Hslots".
      iApply ("HQ" with "[] [] [] [Hheap HA HV Hempty Hslots] HS Hscores Hcap HG Hblock Hret").
      + iPureIntro. apply (stock_score_mark_pop_inverse [] slots root Hinv).
      + iPureIntro. intros i elem Hbad. destruct i; discriminate.
      + iPureIntro. simpl. rewrite length_insert. auto.
      + unfold stock_score_heap_tablesR. simpl. rewrite length_insert. iFrame.
    - intros Hsize Hpositive Hlen Hslen Hcapacity Hinv Hscored. cbn zeta.
      rewrite stock_heap_pop_result_snoc.
      iIntros "(Hswap & Hsym & Htable & HS & Hscores & Hcap & HG & HQ)".
      iApply (wp_stock_heap_pop_many heap internal scores_buf array positions
        qh qo qi qstab qbegin qptr qs qb qc qe qps qpb qpe scores middle slots root replacement capacity sz Q
        with "[$Hswap $Hsym $Htable $HS $Hscores $Hcap $HG HQ]");
        [exact Hsize|exact Hpositive|simpl in Hlen; rewrite length_app /= in Hlen; lia|
         exact Hslen|exact Hcapacity|exact Hinv|exact Hscored|].
      iIntros (rp Hinverse Hcoverage Hlength) "Htable HS Hscores Hcap HG Hblock Hret".
      iApply ("HQ" with "[%] [%] [] Htable HS Hscores Hcap HG [Hblock] Hret");
        [exact Hinverse|exact Hcoverage| |].
      + iPureIntro. destruct Hlength as [Hi Hs]. split; [rewrite Hi length_app /=; lia|exact Hs].
      + rewrite length_app /=. replace (length middle + 1)%nat with (S (length middle)) by lia.
        iExact "Hblock".
  Qed.
End HeapPopAll.

Local Lemma stock_score_swap_members (items : list Z) i j a b x :
  i <> j -> items !! i = Some a -> items !! j = Some b ->
  x ∈ stock_score_swap items i j a b <-> x ∈ items.
Proof.
  intros Hneq Hi Hj. rewrite !list_elem_of_lookup. split.
  - intros [k Hk]. rewrite (stock_score_swap_lookup _ _ _ _ _ _ Hneq Hi Hj) in Hk.
    destruct (decide (k = i)); [injection Hk as <-; eauto|].
    destruct (decide (k = j)); [injection Hk as <-; eauto|eauto].
  - intros [k Hk].
    destruct (decide (k = i)) as [->|Hki].
    { rewrite Hi in Hk. injection Hk as <-. exists j.
      rewrite (stock_score_swap_lookup _ _ _ _ _ _ Hneq Hi Hj) decide_False; [|congruence].
      rewrite decide_True; reflexivity. }
    destruct (decide (k = j)) as [->|Hkj].
    { rewrite Hj in Hk. injection Hk as <-. exists i.
      rewrite (stock_score_swap_lookup _ _ _ _ _ _ Hneq Hi Hj) decide_True; reflexivity. }
    exists k. now rewrite (stock_score_swap_lookup _ _ _ _ _ _ Hneq Hi Hj) !decide_False.
Qed.

Local Lemma stock_heap_sift_next_items scores items slots elem i items' slots' j :
  stock_heap_sift_next scores items slots elem i = Some (items', slots', j) ->
  exists child, (i < j)%nat /\ items !! j = Some child /\ items' = stock_score_swap items i j elem child.
Proof.
  unfold stock_heap_sift_next.
  destruct (items !! stock_heap_sift_left_index i) as [l|] eqn:Hl; [|discriminate].
  destruct (scores !! Z.to_nat l) as [sl|]; [|discriminate].
  destruct (scores !! Z.to_nat elem) as [se|]; [|discriminate].
  set (right := stock_heap_sift_right scores items i).
  set (child := stock_heap_sift_pick l sl right).
  destruct (scores !! Z.to_nat child) as [sc|]; [|discriminate].
  destruct (stock_score_less elem child se sc); [|discriminate].
  intros Hstep. injection Hstep as <- _ <-.
  assert (Hright : match right with
    | Some (r, _) => items !! Z.to_nat (2 * Z.of_nat i + 2) = Some r
    | None => True
    end).
  { unfold right, stock_heap_sift_right.
    destruct (items !! stock_heap_sift_right_index i) as [r|] eqn:Hr; [|constructor].
    destruct (scores !! Z.to_nat r); [exact Hr|constructor]. }
  destruct (stock_heap_sift_pick_index items i l sl right Hl Hright) as [Hij Hj].
  exists child. auto.
Qed.

Lemma stock_heap_sift_run_members fuel scores items slots elem i x :
  items !! i = Some elem ->
  x ∈ (stock_heap_sift_run fuel scores items slots elem i).1 <-> x ∈ items.
Proof.
  revert items slots i. induction fuel as [|fuel IH]; intros items slots i Hi; [reflexivity|].
  cbn [stock_heap_sift_run].
  destruct (stock_heap_sift_next scores items slots elem i) as [[[items' slots'] j]|] eqn:Hnext; [|reflexivity].
  destruct (stock_heap_sift_next_items _ _ _ _ _ _ _ _ Hnext) as [child [Hij [Hj ->]]].
  rewrite IH.
  - apply stock_score_swap_members; [lia|exact Hi|exact Hj].
  - rewrite (stock_score_swap_lookup items i j j elem child (Nat.lt_neq _ _ Hij) Hi Hj).
    rewrite decide_False; [rewrite decide_True; reflexivity|lia].
Qed.

(** Pruning a root cannot discard a different heap entry, regardless
    of the number of native sift exchanges. *)
Lemma stock_heap_pop_keeps_other_members scores root rest slots elem :
  elem <> root ->
  elem ∈ (stock_heap_pop_result scores root rest slots).1 <-> elem ∈ (root :: rest).
Proof.
  intros Hneq. induction rest as [|replacement middle _] using rev_ind.
  - simpl. set_solver.
  - rewrite stock_heap_pop_result_snoc. unfold stock_heap_sift_result.
    rewrite stock_heap_sift_run_members; [set_solver|reflexivity].
Qed.

Lemma stock_heap_pop_members_subset scores root rest slots elem :
  elem ∈ (stock_heap_pop_result scores root rest slots).1 ->
  elem ∈ (root :: rest).
Proof.
  induction rest as [|replacement middle _] using rev_ind.
  - simpl. set_solver.
  - rewrite stock_heap_pop_result_snoc. unfold stock_heap_sift_result.
    rewrite stock_heap_sift_run_members; [set_solver|reflexivity].
Qed.
