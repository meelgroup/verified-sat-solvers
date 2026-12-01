From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockQueueCallerProof
  StockQueueSearchProof StockScoreHeapProof.

Open Scope Z_scope.

Definition stock_level_class : globname := "CaDiCaL::Level"%cpp_name.
Definition stock_seen_class : globname := Nscoped stock_level_class (Nfirst_decl "seen").
Definition stock_level_this := Ethis (Tptr (Tnamed stock_level_class)).
Definition stock_level_seen :=
  Emember true stock_level_this (field_name.Id "seen") false (Tnamed stock_seen_class).
Definition stock_seen_cell field := Emember false stock_level_seen (field_name.Id field) false Tint.
Definition stock_seen_set field value := Sexpr (Eassign (stock_seen_cell field) (Eint value Tint) Tint).
Definition stock_level_reset_name : obj_name := "CaDiCaL::Level::reset()"%cpp_name.
Definition stock_level_reset_ast :=
  Build_Method Tvoid stock_level_class QM [] CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq [stock_seen_set "count" 0; stock_seen_set "trail" 2147483647]))).

Lemma stock_level_reset_in_tu :
  stock_decision_tu.(symbols) !! stock_level_reset_name = Some (Omethod stock_level_reset_ast).
Proof. vm_compute. reflexivity. Qed.

Section Reset.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_seen_address (level : ptr) :=
    level ,, _field (Field stock_level_class (field_name.Id "seen")).
  Definition stock_seen_field_address (level : ptr) field :=
    stock_seen_address level ,, _field (Field stock_seen_class (field_name.Id field)).
  Definition stock_seen_structR (level : ptr) q :=
    (stock_seen_address level |-> structR stock_seen_class q$m)%I.
  Definition stock_seen_unsetR (level : ptr) field :=
    (stock_seen_field_address level field |-> anyR Tint 1$m)%I.
  Definition stock_seen_intR (level : ptr) field value :=
    (stock_seen_field_address level field |-> primR Tint 1$m (Vint value))%I.

  Local Lemma wp_stock_seen_set ρ (level : ptr) qo qs field value rest (K : Kpred) :
    _this ρ = level -> int_bound value ->
    let O := (level |-> structR stock_level_class qo$m)%I in
    let S := stock_seen_structR level qs in
    O ** S ** stock_seen_unsetR level field **
    (O -* S -* stock_seen_intR level field value -* wp_block stock_decision_tu ρ rest K)
    |-- wp_block stock_decision_tu ρ (stock_seen_set field value :: rest) K.
  Proof.
    intros Hthis Hvalue O S. iIntros "(HO & HS & HM & HK)".
    rewrite (wp_block_unfold stock_decision_tu ρ (stock_seen_set field value :: rest) K).
    iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard, stock_seen_set. cbn [valcat_of is_bf_glvalue].
    iApply wp_lval_assign.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver /=. unfold WPE.Mseq.
    iApply (wp_op_int _ _ value); [exact Hvalue|].
    unfold stock_seen_cell, stock_level_seen, stock_level_this.
    iApply wp_lval_member; [reflexivity|]. cbn [read_arrow].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_level_class level qo false
      with "[$HO HS HM HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers].
    iDestruct (structR_reference_to with "HS") as "#Hseen".
    iSplitR; [iExact "Hseen"|].
    iEval (unfold stock_seen_unsetR) in "HM".
    assert (Hopen : forall (p : ptr), p |-> anyR Tint 1$m |--
        (Exists previous : val, p |-> tptstoR Tint 1$m previous)%I).
    { intros p. rewrite -_at_exists. apply _at_mono, anyR_tptstoR_val. done. }
    assert (Hclose : forall (p : ptr) previous, p |-> tptstoR Tint 1$m previous |-- p |-> anyR Tint 1$m).
    { intros p previous. apply _at_mono, tptstoR_anyR_val. }
    iDestruct (Hopen with "HM") as (previous) "HM".
    iDestruct (observe (reference_to Tint (stock_seen_field_address level field)) with "HM") as "#Hfield".
    iSplitR; [iExact "Hfield"|].
    iDestruct (Hclose with "HM") as "HM". iFrame "HM".
    iIntros "HM". iDestruct (tptstoR_primR_int with "HM") as "HM".
    iApply (ft_nop_seq _ _ _ (ft_nop_id stock_decision_tu) (ft_nop_id stock_decision_tu)).
    cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono.
    iApply ("HK" with "HO HS HM").
  Qed.

  (** The reset works for the fresh, indeterminate fields of a new Level
      as well as for an initialized entry reused during analysis. *)
  Theorem wp_stock_level_reset (level : ptr) qo qs (Q : ptr -> epred) :
    let O := (level |-> structR stock_level_class qo$m)%I in
    let S := stock_seen_structR level qs in
    let Result := (O ** S ** stock_seen_intR level "count" 0 **
      stock_seen_intR level "trail" 2147483647)%I in
    O ** S ** stock_seen_unsetR level "count" ** stock_seen_unsetR level "trail" **
    (Forall rp : ptr, Result -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_decision_tu stock_level_reset_ast [level] Q.
  Proof.
    intros O S Result. iIntros "(HO & HS & HC & HT & HQ)".
    iApply wp_method_intro. unfold stock_level_reset_ast. cbn. iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [HO HS HC HT HQ]"); [iIntros (rt); iApply Kmeth_to_Kcleanup|].
    iApply (wp_stock_seen_set with "[$HO $HS $HC HT HQ]"); [reflexivity|exact int_bound_0|].
    iIntros "HO HS HC".
    iApply (wp_stock_seen_set with "[$HO $HS $HT HC HQ]"); [reflexivity|unfold int_bound; lia|].
    iIntros "HO HS HT". iApply wp_block_nil. iApply (Kmeth_void_normal Q Result).
    unfold Result. iFrame.
  Qed.
End Reset.

Definition stock_level_type := Tnamed stock_level_class.
Definition stock_level_pointer := Tptr stock_level_type.
Definition stock_control_vector_class : globname :=
  Ninst "std::__1::vector"%cpp_name
    [Atype stock_level_type; Atype (Tnamed (Ninst "std::__1::allocator"%cpp_name [Atype stock_level_type]))].
Definition stock_control_capacity_class : globname :=
  Nscoped stock_control_vector_class (Nfirst_child "__cap_").
Definition stock_control_this := Ethis (Tptr (Tnamed stock_control_vector_class)).
Definition stock_control_capacity_record :=
  Emember true stock_control_this (Nfirst_child "__cap_") false (Tnamed stock_control_capacity_class).
Definition stock_control_capacity_read :=
  Ecast Cl2r (Emember false stock_control_capacity_record (field_name.Id "__cap_") false stock_level_pointer).
Definition stock_control_end_read := Ecast Cl2r (Evar "__end" stock_level_pointer).
Definition stock_control_has_capacity := Ebinop Blt stock_control_end_read stock_control_capacity_read Tbool.

Section Capacity.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_control_capacity_address (vec : ptr) :=
    vec ,, _field (Field stock_control_vector_class (Nfirst_child "__cap_")).
  Definition stock_control_capacityR (vec cap : ptr) qc qe :=
    (stock_control_capacity_address vec |-> structR stock_control_capacity_class qc$m **
     stock_control_capacity_address vec ,, _field (Field stock_control_capacity_class (field_name.Id "__cap_"))
       |-> primR stock_level_pointer qe$m (Vptr cap))%I.

  Local Lemma wp_stock_control_capacity_read ρ (vec cap : ptr) qo qc qe K :
    _this ρ = vec ->
    let O := (vec |-> structR stock_control_vector_class qo$m)%I in
    let C := stock_control_capacityR vec cap qc qe in
    O ** C ** (O -* C -* K (Vptr cap) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ stock_control_capacity_read K.
  Proof.
    intros Hthis O C. iIntros "(HO & [HC HE] & HK)".
    unfold stock_control_capacity_read, stock_control_capacity_record, stock_control_this.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_member; [reflexivity|].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_control_vector_class vec qo false
      with "[$HO HC HE HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers].
    iDestruct (structR_reference_to with "HC") as "#Hrc".
    iDestruct (observe (reference_to stock_level_pointer _) with "HE") as "#Hre".
    iSplitR; [iExact "Hrc"|]. iSplitR; [iExact "Hre"|].
    iExists (Vptr cap). iSplit.
    - iExists (cQp.mk false qe). iFrame "HE".
    - iApply ("HK" with "HO [$HC $HE]").
  Qed.

  Local Lemma wp_stock_control_end_read ρ (pend last : ptr) q K :
    _local ρ "__end" = pend ->
    let E := (pend |-> primR stock_level_pointer q$m (Vptr last))%I in
    E ** (E -* K (Vptr last) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ stock_control_end_read K.
  Proof.
    intros Hlocal E. iIntros "[HE HK]".
    unfold stock_control_end_read. iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_var.
    rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to stock_level_pointer pend) with "HE") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vptr last). iSplit.
    - iExists (cQp.mk false q). iFrame "HE".
    - iApply ("HK" with "HE").
  Qed.

  Theorem wp_stock_control_has_capacity ρ (vec pend last cap : ptr) qo qc qe qlocal spare K :
    _this ρ = vec -> _local ρ "__end" = pend ->
    let O := (vec |-> structR stock_control_vector_class qo$m)%I in
    let C := stock_control_capacityR vec cap qc qe in
    let E := (pend |-> primR stock_level_pointer qlocal$m (Vptr last))%I in
    ptr_ord_comparable last cap N.ltb spare ** O ** C ** E **
    (O -* C -* E -* K (Vbool spare) (FreeTemps.id >*> FreeTemps.id)%free)
    |-- wp_operand stock_decision_tu ρ stock_control_has_capacity K.
  Proof.
    intros Hthis Hlocal O C E. iIntros "(#Hcmp & HO & HC & HE & HK)".
    iDestruct "HC" as "[HC HEcap]".
    iDestruct (observe (has_type (Vptr cap) stock_level_pointer) with "HEcap") as "#Hcap".
    iDestruct (observe (has_type (Vptr last) stock_level_pointer) with "HE") as "#Hlast".
    iAssert (C)%I with "[$HC $HEcap]" as "HC".
    assert (Hcmp : (ptr_ord_comparable last cap N.ltb spare **
        has_type (Vptr last) stock_level_pointer ** has_type (Vptr cap) stock_level_pointer)%I
        |-- eval_binop stock_decision_tu Blt stock_level_pointer stock_level_pointer Tbool
          (Vptr last) (Vptr cap) (Vbool spare) ** True).
    { iIntros "H". iSplitL "H"; [|done]. iRight.
      iDestruct (eval_ptr_lt stock_decision_tu stock_level_type last cap spare with "H") as "[$ _]". }
    unfold stock_control_has_capacity. iApply wp_operand_binop; [reflexivity|].
    iApply eval2_intro. iSplit.
    - iApply (wp_stock_control_end_read with "[$HE HO HC HK]"); [exact Hlocal|].
      iIntros "HE".
      iApply (wp_stock_control_capacity_read with "[$HO $HC HE HK]"); [exact Hthis|].
      iIntros "HO HC". iExists (Vbool spare). iSplitR.
      + iApply Hcmp. iFrame "#".
      + iApply ("HK" with "HO HC HE").
    - iApply (wp_stock_control_capacity_read with "[$HO $HC HE HK]"); [exact Hthis|].
      iIntros "HO HC".
      iApply (wp_stock_control_end_read with "[$HE HO HC HK]"); [exact Hlocal|].
      iIntros "HE". iExists (Vbool spare). iSplitR.
      + iApply Hcmp. iFrame "#".
      + iApply ("HK" with "HO HC HE").
  Qed.
End Capacity.

Definition stock_control_specialization member : obj_name :=
  Ninst (Nscoped stock_control_vector_class
    (Nfunction function_qualifiers.N member [Trv_ref stock_level_type]))
    [Apack [Atype stock_level_type]].
Definition stock_control_emplace_name := stock_control_specialization "emplace_back".
Definition stock_control_forward_name : obj_name :=
  Ninst (Nscoped "std::__1"%cpp_name (Nfunction function_qualifiers.N "forward"
    [Tref (stock_level_type)]))
    [Atype stock_level_type].
Definition stock_control_forward_type :=
  Tfunction (@FunctionType type CC_C Ar_Definite (Trv_ref stock_level_type) [Tref stock_level_type]).
Definition stock_control_forward :=
  Ecall (Ecast (Cbuiltin2fun (Tptr stock_control_forward_type))
    (Eglobal stock_control_forward_name stock_control_forward_type))
    [Evar "__args" (Trv_ref stock_level_type)].
Definition stock_control_append_call member ret :=
  Emember_call true (inl (stock_control_specialization member, Direct,
    Tfunction (@FunctionType type CC_C Ar_Definite ret [Trv_ref stock_level_type])))
    stock_control_this [stock_control_forward].
Definition stock_control_append_in_place :=
  Sseq [Sexpr (stock_control_append_call "__emplace_back_assume_capacity" Tvoid);
    Sexpr (Epreinc (Evar "__end" stock_level_pointer) stock_level_pointer)].
Definition stock_control_append_grow :=
  Sseq [Sexpr (Eassign (Evar "__end" stock_level_pointer)
    (stock_control_append_call "__emplace_back_slow_path" stock_level_pointer) stock_level_pointer)].
Definition stock_control_append_if :=
  Sif None None stock_control_has_capacity stock_control_append_in_place stock_control_append_grow.

Section AppendDispatch.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_control_append_if ρ (vec pend last cap : ptr) qo qc qe qlocal spare
      (P : mpred) rest (K : Kpred) :
    _this ρ = vec -> _local ρ "__end" = pend ->
    let O := (vec |-> structR stock_control_vector_class qo$m)%I in
    let C := stock_control_capacityR vec cap qc qe in
    let E := (pend |-> primR stock_level_pointer qlocal$m (Vptr last))%I in
    let Ready := (O ** C ** E ** P)%I in
    (spare = true -> Ready |-- wp stock_decision_tu ρ stock_control_append_in_place
      (Kseq (wp_block stock_decision_tu ρ rest) K)) ->
    (spare = false -> Ready |-- wp stock_decision_tu ρ stock_control_append_grow
      (Kseq (wp_block stock_decision_tu ρ rest) K)) ->
    ptr_ord_comparable last cap N.ltb spare ** Ready
    |-- wp_block stock_decision_tu ρ (stock_control_append_if :: rest) K.
  Proof.
    intros Hthis Hlocal O C E Ready Hspare Hgrow.
    unfold stock_control_append_if.
    apply (wp_block_if stock_decision_tu ρ stock_control_has_capacity
      stock_control_append_in_place stock_control_append_grow rest K spare
      (ptr_ord_comparable last cap N.ltb spare ** Ready)%I Ready);
      [|exact Hspare|exact Hgrow].
    intros K_test. iIntros "((#Hcmp & HO & HC & HE & HP) & HK)".
    iApply (wp_stock_control_has_capacity with "[$Hcmp $HO $HC $HE HP HK]");
      [exact Hthis|exact Hlocal|].
    iIntros "HO HC HE". iApply ("HK" with "[] [$HO $HC $HE $HP]").
    iPureIntro. apply ft_nop_seq; apply ft_nop_id.
  Qed.
End AppendDispatch.

Definition stock_control_end_field :=
  Emember true stock_control_this (field_name.Id "__end_") false stock_level_pointer.
Definition stock_control_cursor_decl :=
  Sdecl [Dvar "__end" stock_level_pointer (Some (Ecast Cl2r stock_control_end_field))].
Definition stock_control_publish_end :=
  Sexpr (Eassign stock_control_end_field stock_control_end_read stock_level_pointer).

Section EndCursor.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_control_endR (vec last : ptr) q :=
    (vec ,, _field (Field stock_control_vector_class (field_name.Id "__end_"))
      |-> primR stock_level_pointer q$m (Vptr last))%I.

  Lemma wp_stock_control_cursor_decl ρ (vec last : ptr) qo qe rest (K : Kpred) :
    _this ρ = vec ->
    let O := (vec |-> structR stock_control_vector_class qo$m)%I in
    let E := stock_control_endR vec last qe in
    O ** E ** (Forall pend : ptr, O -* E -* pend |-> primR stock_level_pointer 1$m (Vptr last) -*
      wp_block stock_decision_tu (Rbind "__end" pend ρ) rest
        (Kfree stock_decision_tu
          (FreeTemps.id >*> FreeTemps.delete (Some "__end"%pstring) stock_level_pointer pend)%free K))
    |-- wp_block stock_decision_tu ρ (stock_control_cursor_decl :: rest) K.
  Proof.
    intros Hthis O E. iIntros "(HO & HE & HK)".
    rewrite (wp_block_unfold stock_decision_tu ρ (stock_control_cursor_decl :: rest) K).
    unfold stock_control_cursor_decl. rewrite wp_decls_eq /=.
    iModIntro. iNext. iIntros (pend).
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    change (Ecast Cl2r stock_control_end_field) with
      (indexed_buffer_read_on false stock_control_vector_class stock_level_type "__end_").
    iApply (wp_stock_vector_endpoint stock_control_vector_class stock_level_type _ vec last qo qe false "__end_"
      with "[$HO $HE HK]"); [reflexivity|exact Hthis|].
    iIntros "HO HE HP". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HP".
    iApply (ft_nop_id stock_decision_tu). do 2 iModIntro. iNext. iModIntro.
    iApply ("HK" with "HO HE HP").
  Qed.

  Lemma wp_stock_control_publish_end ρ (vec pend old last : ptr) qo qlocal rest (K : Kpred) :
    _this ρ = vec -> _local ρ "__end" = pend ->
    let O := (vec |-> structR stock_control_vector_class qo$m)%I in
    let E := (pend |-> primR stock_level_pointer qlocal$m (Vptr last))%I in
    O ** E ** stock_control_endR vec old 1 **
    (O -* E -* stock_control_endR vec last 1 -* wp_block stock_decision_tu ρ rest K)
    |-- wp_block stock_decision_tu ρ (stock_control_publish_end :: rest) K.
  Proof.
    intros Hthis Hlocal O E. iIntros "(HO & HE & HM & HK)".
    rewrite (wp_block_unfold stock_decision_tu ρ (stock_control_publish_end :: rest) K).
    iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard, stock_control_publish_end. cbn [valcat_of is_bf_glvalue].
    iApply wp_lval_assign.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver /=. unfold WPE.Mseq.
    iApply (wp_stock_control_end_read with "[$HE HO HM HK]"); [exact Hlocal|].
    iIntros "HE". unfold stock_control_end_field, stock_control_this.
    iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_control_vector_class vec qo false
      with "[$HO HE HM HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers].
    iEval (unfold stock_control_endR) in "HM".
    iDestruct (observe (reference_to stock_level_pointer _) with "HM") as "#Href".
    iSplitR; [iExact "Href"|].
    iEval (rewrite primR_anyR) in "HM". iFrame "HM".
    iIntros "HM". iEval (rewrite tptsto_fuzzyR_intro tptsto_fuzzyR_Vxxx_primR //) in "HM".
    iApply (ft_nop_seq _ _ _ (ft_nop_id stock_decision_tu) (ft_nop_id stock_decision_tu)).
    iApply wp_block_fupd_mono. iApply ("HK" with "HO HE HM").
  Qed.
End EndCursor.

Definition stock_control_last_pointer :=
  Ebinop Bsub stock_control_end_read (Eint 1 Tint) stock_level_pointer.
Definition stock_control_last_ref := Ederef stock_control_last_pointer stock_level_type.

Section LastElement.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma stock_control_last_eval (buffer : ptr) index :
    is_Some (size_of σ stock_level_type) ->
    has_type (Vptr (buffer .[ stock_level_type ! (index + 1) ])) stock_level_pointer **
    reference_to stock_level_type (buffer .[ stock_level_type ! index ])
    |-- eval_binop stock_decision_tu Bsub stock_level_pointer Tint stock_level_pointer
      (Vptr (buffer .[ stock_level_type ! (index + 1) ])) (Vint 1)
      (Vptr (buffer .[ stock_level_type ! index ])).
  Proof.
    intros Hsize. iIntros "[#Hend #Hentry]". iRight.
    iApply (eval_ptr_int_sub stock_decision_tu int_rank.Iint Signed
      (buffer .[ stock_level_type ! (index + 1) ]) (buffer .[ stock_level_type ! index ])
      1 stock_level_type); [exact Hsize| |].
    { change (buffer .[ stock_level_type ! index ] =
        (buffer .[ stock_level_type ! (index + 1) ]) .[ stock_level_type ! (-1) ]).
      assert (Hindex : index + 1 + (-1) = index) by lia.
      rewrite o_sub_sub Hindex. reflexivity. }
    iDestruct (observe (valid_ptr (buffer .[ stock_level_type ! index ])) with "Hentry") as "#Hvalid".
    iFrame "Hend Hvalid".
    rewrite (has_type_nonptr (Vint 1) Tint) //. iPureIntro. apply int_bound_has_type, int_bound_1.
  Qed.

  Lemma wp_stock_control_last_pointer ρ (pend buffer : ptr) q index K :
    _local ρ "__end" = pend -> is_Some (size_of σ stock_level_type) ->
    let E := (pend |-> primR stock_level_pointer q$m
      (Vptr (buffer .[ stock_level_type ! (index + 1) ])))%I in
    let slot := buffer .[ stock_level_type ! index ] in
    E ** reference_to stock_level_type slot **
    (E -* K (Vptr slot) (FreeTemps.id >*> FreeTemps.id)%free)
    |-- wp_operand stock_decision_tu ρ stock_control_last_pointer K.
  Proof.
    intros Hlocal Hsize E slot. iIntros "(HE & #Hslot & HK)".
    iDestruct (observe (has_type (Vptr (buffer .[ stock_level_type ! (index + 1) ]))
      stock_level_pointer) with "HE") as "#Htype".
    unfold stock_control_last_pointer. iApply wp_operand_binop; [reflexivity|].
    iApply eval2_intro. iSplit.
    - iApply (wp_stock_control_end_read with "[$HE HK]"); [exact Hlocal|].
      iIntros "HE". iApply (wp_op_int _ _ 1); [exact int_bound_1|].
      iExists (Vptr slot). iSplitR.
      + iSplitR; [iApply (stock_control_last_eval with "[$Htype $Hslot]"); exact Hsize|done].
      + iApply ("HK" with "HE").
    - iApply (wp_op_int _ _ 1); [exact int_bound_1|].
      iApply (wp_stock_control_end_read with "[$HE HK]"); [exact Hlocal|].
      iIntros "HE". iExists (Vptr slot). iSplitR.
      + iSplitR; [iApply (stock_control_last_eval with "[$Htype $Hslot]"); exact Hsize|done].
      + iApply ("HK" with "HE").
  Qed.
End LastElement.

Definition stock_control_emplace_ast :=
  Build_Method (Tref stock_level_type) stock_control_vector_class QM
    [("__args", Trv_ref stock_level_type)]%pstring CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq [stock_control_cursor_decl; stock_control_append_if;
      stock_control_publish_end; Sreturn (Some stock_control_last_ref)]))).

Lemma stock_control_emplace_in_tu :
  stock_decision_tu.(symbols) !! stock_control_emplace_name = Some (Omethod stock_control_emplace_ast).
Proof. vm_compute. reflexivity. Qed.

Section Emplace.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_control_cursorR (pend last : ptr) :=
    (pend |-> primR stock_level_pointer 1$m (Vptr last))%I.

  Local Lemma wp_stock_control_return_last ρ (pend buffer : ptr) index (Q : ptr -> epred) :
    _local ρ "__end" = pend -> get_return_type ρ = Tref stock_level_type ->
    is_Some (size_of σ stock_level_type) ->
    let E := stock_control_cursorR pend (buffer .[ stock_level_type ! (index + 1) ]) in
    let slot := buffer .[ stock_level_type ! index ] in
    E ** reference_to stock_level_type slot **
    (Forall rp : ptr, rp |-> primR (Tref stock_level_type) 1$m (Vref slot) -* Q rp)
    |-- wp_block stock_decision_tu ρ [Sreturn (Some stock_control_last_ref)]
      (Kfree stock_decision_tu
        (FreeTemps.id >*> FreeTemps.delete (Some "__end"%pstring) stock_level_pointer pend)%free (Kmeth Q)).
  Proof.
    intros Hlocal Hret Hsize E slot. iIntros "(HE & #Hslot & HQ)".
    rewrite wp_block_unfold. iApply wp_return. rewrite Hret.
    cbn [Kseq]. iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro. cbn [qual_norm].
    unfold stock_control_last_ref. iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_deref.
    iApply (wp_stock_control_last_pointer with "[$HE $Hslot HQ]"); [exact Hlocal|exact Hsize|].
    iIntros "HE". iSplitR; [iExact "Hslot"|]. iIntros "HR".
    iApply (ft_nop_seq _ _ _ (ft_nop_id stock_decision_tu) (ft_nop_id stock_decision_tu)).
    iNext. unfold Kfree, Kfree_inner, KP. simpl. iModIntro.
    lazymatch goal with
    | |- ?entails _ =>
      change (entails (interp stock_decision_tu
        (FreeTemps.id >*> FreeTemps.delete (Some "__end"%pstring) stock_level_pointer pend)%free
        (Kmeth Q (ReturnVal rp))))
    end.
    rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (unfold E, stock_control_cursorR; rewrite primR_anyR) in "HE". iFrame "HE".
    iApply Kmeth_val_ret. iApply ("HQ" with "HR").
  Qed.

  Definition stock_control_branch_state (vec pend : ptr) qo (After : ptr -> mpred) :=
    (Exists (buffer previous : ptr) (index : Z),
      vec |-> structR stock_control_vector_class qo$m **
      stock_control_endR vec previous 1 **
      stock_control_cursorR pend (buffer .[ stock_level_type ! (index + 1) ]) **
      reference_to stock_level_type (buffer .[ stock_level_type ! index ]) **
      After (buffer .[ stock_level_type ! index ]))%I.

  (** The SDK method around the two native append helpers. The helper
      contract supplies the live new element and the cursor it produces. *)
  Theorem wp_stock_control_emplace (vec arg last cap : ptr) qo qc qe (spare : bool)
      (Before : mpred) (After : ptr -> mpred) (Q : ptr -> epred) :
    is_Some (size_of σ stock_level_type) ->
    let O := (vec |-> structR stock_control_vector_class qo$m)%I in
    let C := stock_control_capacityR vec cap qc qe in
    let End := stock_control_endR vec last 1 in
    (forall ρ (pend : ptr) (K : Kpred),
      _this ρ = vec -> _local ρ "__args" = arg -> _local ρ "__end" = pend ->
      O ** C ** End ** stock_control_cursorR pend last ** Before **
      (stock_control_branch_state vec pend qo After -* K Normal)
      |-- wp stock_decision_tu ρ
        (if spare then stock_control_append_in_place else stock_control_append_grow) K) ->
    ptr_ord_comparable last cap N.ltb spare ** O ** C ** End ** Before **
    (Forall (slot new_end rp : ptr), [| new_end = slot .[ stock_level_type ! 1 ] |] -*
      O -* stock_control_endR vec new_end 1 -* After slot -*
      rp |-> primR (Tref stock_level_type) 1$m (Vref slot) -* Q rp)
    |-- wp_method stock_decision_tu stock_control_emplace_ast [vec; arg] Q.
  Proof.
    intros Hsize O C End Happend.
    set (Post := (Forall (slot new_end rp : ptr), [| new_end = slot .[ stock_level_type ! 1 ] |] -*
      O -* stock_control_endR vec new_end 1 -* After slot -*
      rp |-> primR (Tref stock_level_type) 1$m (Vref slot) -* Q rp)%I).
    iIntros "(#Hcmp & HO & HC & HE & HB & HQ)".
    iApply wp_method_intro. unfold stock_control_emplace_ast. cbn. iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [HO HC HE HB HQ]"); [iIntros (rt); iApply Kmeth_to_Kcleanup|].
    iApply (wp_stock_control_cursor_decl with "[$HO $HE HC HB HQ]"); [reflexivity|].
    iIntros (pend) "HO HE Hcursor".
    iApply (wp_stock_control_append_if _ vec pend last cap qo qc qe 1 spare
      (End ** Before ** Post)%I
      with "[$Hcmp $HO $HC $Hcursor $HE $HB $HQ]"); [reflexivity|reflexivity| |].
    all: intros Hspare; iIntros "(HO & HC & Hcursor & HE & HB & HQ)".
    all: rewrite Hspare in Happend.
    all: iApply (Happend with "[$HO $HC $HE $Hcursor $HB HQ]"); [reflexivity|reflexivity|reflexivity|].
    all: iIntros "(%buffer & %previous & %index & HO & HE & Hcursor & #Hslot & HA)".
    all: cbn [Kseq Kseq_inner].
    all: iApply (wp_stock_control_publish_end with "[$HO $Hcursor $HE HA HQ]"); [reflexivity|reflexivity|].
    all: iIntros "HO Hcursor HE"; iApply (wp_stock_control_return_last with "[$Hcursor $Hslot HO HE HA HQ]");
      [reflexivity|reflexivity|exact Hsize|].
    all: iIntros (rp) "HR"; iApply ("HQ" with "[] HO HE HA HR"); iPureIntro; rewrite o_sub_sub; reflexivity.
  Qed.
End Emplace.
