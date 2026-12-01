From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockQueueSearchProof StockQueueCallerProof
  StockScoreHeapProof StockControlVectorProof StockLevelMoveProof StockControlSlowAppendProof.

Open Scope Z_scope.

Definition stock_split_buffer_this := Ethis (Tptr stock_split_buffer_type).
Definition stock_split_buffer_field id :=
  Emember true stock_split_buffer_this (field_name.Id id) false stock_level_pointer.
Definition stock_split_buffer_cap_class : globname :=
  Nscoped stock_split_buffer_class (Nfirst_child "__cap_").
Definition stock_split_buffer_cap_record :=
  Emember true stock_split_buffer_this (Nfirst_child "__cap_") false (Tnamed stock_split_buffer_cap_class).
Definition stock_split_buffer_cap_field :=
  Emember false stock_split_buffer_cap_record (field_name.Id "__cap_") false stock_level_pointer.
Definition stock_split_buffer_offset local :=
  Ebinop Badd (Ecast Cl2r (stock_split_buffer_field "__first_")) (Ecast Cl2r (Evar local Tulong))
    stock_level_pointer.
Definition stock_split_buffer_end_assign :=
  Eassign (stock_split_buffer_field "__end_") (stock_split_buffer_offset "__start") stock_level_pointer.
Definition stock_split_buffer_set_begin_end :=
  Sexpr (Eassign (stock_split_buffer_field "__begin_") (Ecast Cl2r stock_split_buffer_end_assign)
    stock_level_pointer).
Definition stock_split_buffer_set_cap :=
  Sexpr (Eassign stock_split_buffer_cap_field (stock_split_buffer_offset "__cap") stock_level_pointer).
Definition stock_split_buffer_finish := [stock_split_buffer_set_begin_end; stock_split_buffer_set_cap].

Lemma stock_split_buffer_finish_in_tu :
  (match stock_decision_tu.(symbols) !! stock_split_buffer_ctor_name with
   | Some (Oconstructor ctor) =>
      match ctor.(c_body) with
      | Some (UserDefined (_, Sseq (_ :: rest))) => Some rest
      | _ => None
      end
   | _ => None
   end) = Some stock_split_buffer_finish.
Proof. vm_compute. reflexivity. Qed.

Section SplitBufferFields.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_split_field_ptr (split : ptr) id :=
    split ,, _field (Field stock_split_buffer_class (field_name.Id id)).
  Definition stock_split_cap_record_ptr (split : ptr) :=
    split ,, _field (Field stock_split_buffer_class (Nfirst_child "__cap_")).
  Definition stock_split_cap_ptr (split : ptr) :=
    stock_split_cap_record_ptr split ,, _field (Field stock_split_buffer_cap_class (field_name.Id "__cap_")).

  Local Definition stock_split_structR (split : ptr) qs :=
    (split |-> structR stock_split_buffer_class qs$m)%I.
  Local Definition stock_split_cap_structR (split : ptr) qc :=
    (stock_split_cap_record_ptr split |-> structR stock_split_buffer_cap_class qc$m)%I.
  Local Definition stock_split_ptrR (field value : ptr) :=
    (field |-> primR stock_level_pointer 1$m (Vptr value))%I.
  Local Definition stock_split_rawR (field : ptr) :=
    (field |-> anyR stock_level_pointer 1$m)%I.

  Local Lemma wp_stock_split_direct_lval ρ (split : ptr) field qs K :
    _this ρ = split ->
    let O := stock_split_structR split qs in
    let F := stock_split_field_ptr split field in
    O ** reference_to stock_level_pointer F ** (O -* K F FreeTemps.id)
    |-- wp_lval stock_decision_tu ρ (stock_split_buffer_field field) K.
  Proof.
    intros Hthis O F. iIntros "(HO & #HF & HK)".
    unfold stock_split_buffer_field, stock_split_buffer_this.
    iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_split_buffer_class split qs false
      with "[$HO HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers].
    iSplitR; [iExact "HF"|]. iApply ("HK" with "HO").
  Qed.

  Local Lemma wp_stock_split_cap_lval ρ (split : ptr) qs qc K :
    _this ρ = split ->
    let O := stock_split_structR split qs in
    let C := stock_split_cap_structR split qc in
    let F := stock_split_cap_ptr split in
    O ** C ** reference_to stock_level_pointer F ** (O -* C -* K F FreeTemps.id)
    |-- wp_lval stock_decision_tu ρ stock_split_buffer_cap_field K.
  Proof.
    intros Hthis O C F. iIntros "(HO & HC & #HF & HK)".
    unfold stock_split_buffer_cap_field, stock_split_buffer_cap_record, stock_split_buffer_this.
    iApply wp_lval_member; [reflexivity|]. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_split_buffer_class split qs false
      with "[$HO HC HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers].
    iDestruct (structR_reference_to with "HC") as "#Hcap".
    iSplitR; [iExact "Hcap"|]. iSplitR; [iExact "HF"|].
    iApply ("HK" with "HO HC").
  Qed.

  Local Lemma wp_stock_split_offset_arg ρ local (arg : ptr) offset K :
    _local ρ local = arg ->
    let A := (arg |-> primR Tulong 1$m (Vint offset))%I in
    A ** (A -* K (Vint offset) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ (Ecast Cl2r (Evar local Tulong)) K.
  Proof.
    intros Hlocal A. iIntros "[HA HK]".
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_var. rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tulong arg) with "HA") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vint offset). iSplit.
    - iExists (cQp.mk false 1). iFrame "HA".
    - iApply ("HK" with "HA").
  Qed.

  Local Lemma wp_stock_split_offset ρ local (split buffer arg : ptr) qs offset K :
    _this ρ = split -> _local ρ local = arg -> is_Some (size_of σ stock_level_type) ->
    let O := stock_split_structR split qs in
    let A := (arg |-> primR Tulong 1$m (Vint offset))%I in
    let F := stock_split_ptrR (stock_split_field_ptr split "__first_") buffer in
    let Value := buffer .[ stock_level_type ! offset ] in
    O ** F ** A ** valid_ptr Value **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* O -* F -* A -* K (Vptr Value) ft)
    |-- wp_operand stock_decision_tu ρ (stock_split_buffer_offset local) K.
  Proof.
    intros Hthis Hlocal Hsize O A F Value.
    iIntros "(HO & HF & HA & #Hv & HK)".
    iDestruct (observe (has_type (Vptr buffer) stock_level_pointer) with "HF") as "#Hb".
    iDestruct (observe (has_type (Vint offset) Tulong) with "HA") as "#Hi".
    unfold stock_split_buffer_offset.
    change (Ecast Cl2r (stock_split_buffer_field "__first_")) with
      (indexed_buffer_read_on false stock_split_buffer_class stock_level_type "__first_").
    iApply wp_operand_binop; [reflexivity|]. iApply eval2_intro. iSplit.
    - iApply (wp_stock_vector_endpoint with "[$HO $HF HA HK]"); [reflexivity|exact Hthis|].
      iIntros "HO HF".
      iApply (wp_stock_split_offset_arg with "[$HA HO HF HK]"); [exact Hlocal|].
      iIntros "HA".
      iExists (Vptr Value). iSplitR.
      + iSplitR; [|done]. iRight.
        iApply (eval_ptr_int_add stock_decision_tu int_rank.Ilong Unsigned buffer Value offset stock_level_type);
          [exact Hsize|reflexivity|iFrame "#"].
      + iApply ("HK" with "[%] HO HF HA"). repeat apply ft_nop_seq; apply ft_nop_id.
    - iApply (wp_stock_split_offset_arg with "[$HA HO HF HK]"); [exact Hlocal|].
      iIntros "HA". iApply (wp_stock_vector_endpoint with "[$HO $HF HA HK]"); [reflexivity|exact Hthis|].
      iIntros "HO HF".
      iExists (Vptr Value). iSplitR.
      + iSplitR; [|done]. iRight.
        iApply (eval_ptr_int_add stock_decision_tu int_rank.Ilong Unsigned buffer Value offset stock_level_type);
          [exact Hsize|reflexivity|iFrame "#"].
      + iApply ("HK" with "[%] HO HF HA"). repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Local Lemma wp_stock_split_pointer_store ρ lhs rhs (field value : ptr) (P S : mpred) K :
    (forall Ke, P ** (Forall ft, [| ft_nop stock_decision_tu ft |] -* S -* Ke (Vptr value) ft)
      |-- wp_operand stock_decision_tu ρ rhs Ke) ->
    (forall Ke, S ** reference_to stock_level_pointer field ** (S -* Ke field FreeTemps.id)
      |-- wp_lval stock_decision_tu ρ lhs Ke) ->
    P ** stock_split_rawR field **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* S -* stock_split_ptrR field value -* K field ft)
    |-- wp_lval stock_decision_tu ρ (Eassign lhs rhs stock_level_pointer) K.
  Proof.
    intros Hr Hl. iIntros "(HP & HF & HK)".
    iApply wp_lval_assign.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver /=. unfold WPE.Mseq.
    iApply (Hr with "[$HP HF HK]"). iIntros (ft Hft) "HS".
    assert (Hobs : Observe (reference_to stock_level_pointer field) (stock_split_rawR field)).
    { eapply observe_intro_persistent; [typeclasses eauto|].
      assert (Hany : stock_split_rawR field
        |-- (Exists v : val, field |-> tptstoR stock_level_pointer 1$m v)%I).
      { unfold stock_split_rawR. rewrite -_at_exists. apply _at_mono, anyR_tptstoR_val. done. }
      iIntros "HF". iDestruct (Hany with "HF") as (v) "HF".
      iDestruct (observe (reference_to stock_level_pointer field) with "HF") as "#Htyped". iExact "Htyped". }
    iDestruct (observe (reference_to stock_level_pointer field) with "HF") as "#Href".
    iApply (Hl with "[$HS $Href HF HK]"). iIntros "HS".
    iFrame "HF". iIntros "HF".
    iEval (rewrite tptsto_fuzzyR_intro tptsto_fuzzyR_Vxxx_primR //) in "HF".
    iApply ("HK" with "[%] HS HF"). repeat apply ft_nop_seq; first [assumption|apply ft_nop_id].
  Qed.
End SplitBufferFields.

Section PublishSplitBuffer.
  Context `{Σ : cpp_logic} {σ : genv}.

  Section WithBuffer.
    Variables (ρ : region) (split buffer start_arg cap_arg : ptr) (qs qc : Qp) (start capacity : Z).

    Local Definition O := stock_split_structR split qs.
    Local Definition C := stock_split_cap_structR split qc.
    Local Definition First := stock_split_ptrR (stock_split_field_ptr split "__first_") buffer.
    Local Definition Start := (start_arg |-> primR Tulong 1$m (Vint start))%I.
    Local Definition Count := (cap_arg |-> primR Tulong 1$m (Vint capacity))%I.
    Local Definition Begin := stock_split_field_ptr split "__begin_".
    Local Definition End := stock_split_field_ptr split "__end_".
    Local Definition Limit := stock_split_cap_ptr split.
    Local Definition Position := buffer .[ stock_level_type ! start ].
    Local Definition Cap := buffer .[ stock_level_type ! capacity ].

    Local Lemma wp_stock_split_end_value K :
      _this ρ = split -> _local ρ "__start" = start_arg -> is_Some (size_of σ stock_level_type) ->
      O ** First ** Start ** stock_split_rawR End ** valid_ptr Position **
      (Forall ft, [| ft_nop stock_decision_tu ft |] -* O -* First -* Start -*
        stock_split_ptrR End Position -* K (Vptr Position) ft)
      |-- wp_operand stock_decision_tu ρ (Ecast Cl2r stock_split_buffer_end_assign) K.
    Proof.
      intros Hthis Hstart Hsize.
      iIntros "(HO & HF & HA & HE & #Hv & HK)".
      iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
      unfold stock_split_buffer_end_assign.
      iApply (wp_stock_split_pointer_store _ _ _ End Position (O ** First ** Start ** valid_ptr Position)%I
        (O ** First ** Start)%I with "[$HO $HF $HA $Hv $HE HK]").
      - intros Ke. iIntros "((HO & HF & HA & #Hv) & HK)".
        iApply (wp_stock_split_offset _ "__start" split buffer start_arg qs start
          with "[$HO $HF $HA $Hv HK]"); [exact Hthis|exact Hstart|exact Hsize|].
        iIntros (ft Hft) "HO HF HA". iApply ("HK" with "[%] [$HO $HF $HA]"). exact Hft.
      - intros Ke. iIntros "((HO & HF & HA) & #Href & HK)".
        iApply (wp_stock_split_direct_lval _ split "__end_" qs with "[$HO $Href HF HA HK]"); [exact Hthis|].
        iIntros "HO". iApply ("HK" with "[$HO $HF $HA]").
      - iIntros (ft Hft) "(HO & HF & HA) HE".
        iExists (Vptr Position). iSplit.
        + iExists (cQp.mk false 1). iFrame "HE".
        + iApply ("HK" with "[%] HO HF HA HE"). exact Hft.
    Qed.

    Local Lemma wp_stock_split_begin_end rest (K : Kpred) :
      _this ρ = split -> _local ρ "__start" = start_arg -> is_Some (size_of σ stock_level_type) ->
      O ** First ** Start ** stock_split_rawR Begin ** stock_split_rawR End ** valid_ptr Position **
      (O -* First -* Start -* stock_split_ptrR Begin Position -* stock_split_ptrR End Position -*
        wp_block stock_decision_tu ρ rest K)
      |-- wp_block stock_decision_tu ρ (stock_split_buffer_set_begin_end :: rest) K.
    Proof.
      intros Hthis Hstart Hsize. iIntros "(HO & HF & HA & HB & HE & #Hv & HK)".
      rewrite (wp_block_unfold stock_decision_tu ρ (stock_split_buffer_set_begin_end :: rest) K).
      iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
      unfold wp_discard, stock_split_buffer_set_begin_end. cbn [valcat_of is_bf_glvalue].
      iApply (wp_stock_split_pointer_store _ _ _ Begin Position
        (O ** First ** Start ** stock_split_rawR End ** valid_ptr Position)%I
        (O ** First ** Start ** stock_split_ptrR End Position)%I with "[$HO $HF $HA $HE $Hv $HB HK]").
      - intros Ke. iIntros "((HO & HF & HA & HE & #Hv) & HK)".
        iApply (wp_stock_split_end_value with "[$HO $HF $HA $HE $Hv HK]");
          [exact Hthis|exact Hstart|exact Hsize|].
        iIntros (ft Hft) "HO HF HA HE". iApply ("HK" with "[%] [$HO $HF $HA $HE]"). exact Hft.
      - intros Ke. iIntros "((HO & HF & HA & HE) & #Href & HK)".
        iApply (wp_stock_split_direct_lval _ split "__begin_" qs with "[$HO $Href HF HA HE HK]"); [exact Hthis|].
        iIntros "HO". iApply ("HK" with "[$HO $HF $HA $HE]").
      - iIntros (ft Hft) "(HO & HF & HA & HE) HB". iApply Hft.
        cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono. iApply ("HK" with "HO HF HA HB HE").
    Qed.

    Local Lemma wp_stock_split_capacity rest (K : Kpred) :
      _this ρ = split -> _local ρ "__cap" = cap_arg -> is_Some (size_of σ stock_level_type) ->
      O ** C ** First ** Count ** stock_split_rawR Limit ** valid_ptr Cap **
      (O -* C -* First -* Count -* stock_split_ptrR Limit Cap -* wp_block stock_decision_tu ρ rest K)
      |-- wp_block stock_decision_tu ρ (stock_split_buffer_set_cap :: rest) K.
    Proof.
      intros Hthis Hcap Hsize. iIntros "(HO & HC & HF & HA & HL & #Hv & HK)".
      rewrite (wp_block_unfold stock_decision_tu ρ (stock_split_buffer_set_cap :: rest) K).
      iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
      unfold wp_discard, stock_split_buffer_set_cap. cbn [valcat_of is_bf_glvalue].
      iApply (wp_stock_split_pointer_store _ _ _ Limit Cap (O ** C ** First ** Count ** valid_ptr Cap)%I
        (O ** C ** First ** Count)%I with "[$HO $HC $HF $HA $Hv $HL HK]").
      - intros Ke. iIntros "((HO & HC & HF & HA & #Hv) & HK)".
        iApply (wp_stock_split_offset _ "__cap" split buffer cap_arg qs capacity
          with "[$HO $HF $HA $Hv HC HK]"); [exact Hthis|exact Hcap|exact Hsize|].
        iIntros (ft Hft) "HO HF HA". iApply ("HK" with "[%] [$HO $HC $HF $HA]"). exact Hft.
      - intros Ke. iIntros "((HO & HC & HF & HA) & #Href & HK)".
        iApply (wp_stock_split_cap_lval _ split qs qc with "[$HO $HC $Href HF HA HK]"); [exact Hthis|].
        iIntros "HO HC". iApply ("HK" with "[$HO $HC $HF $HA]").
      - iIntros (ft Hft) "(HO & HC & HF & HA) HL". iApply Hft.
        cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono. iApply ("HK" with "HO HC HF HA HL").
    Qed.

    (** The final two statements of the native split-buffer constructor.
        Both offsets are relative to the returned allocation, and the
        newly constructed buffer has an empty live range at [start]. *)
    Theorem wp_stock_split_finish (K : Kpred) :
      _this ρ = split -> _local ρ "__start" = start_arg -> _local ρ "__cap" = cap_arg ->
      is_Some (size_of σ stock_level_type) ->
      O ** C ** First ** Start ** Count **
      stock_split_rawR Begin ** stock_split_rawR End ** stock_split_rawR Limit **
      valid_ptr Position ** valid_ptr Cap **
      (O -* C -* First -* Start -* Count -* stock_split_ptrR Begin Position -* stock_split_ptrR End Position -*
        stock_split_ptrR Limit Cap -* K Normal)
      |-- wp_block stock_decision_tu ρ stock_split_buffer_finish K.
    Proof.
      intros Hthis Hstart Hcap Hsize.
      iIntros "(HO & HC & HF & HA & HQ & HB & HE & HL & #Hv & #Hcap & HK)".
      unfold stock_split_buffer_finish.
      iApply (wp_stock_split_begin_end with "[$HO $HF $HA $HB $HE $Hv HC HQ HL HK]");
        [exact Hthis|exact Hstart|exact Hsize|].
      iIntros "HO HF HA HB HE".
      iApply (wp_stock_split_capacity with "[$HO $HC $HF $HQ $HL $Hcap HA HB HE HK]");
        [exact Hthis|exact Hcap|exact Hsize|].
      iIntros "HO HC HF HQ HL". iApply wp_block_nil.
      iApply ("HK" with "HO HC HF HA HQ HB HE HL").
    Qed.
  End WithBuffer.
End PublishSplitBuffer.

Definition stock_split_allocation_class : globname :=
  Ninst "std::__1::__allocation_result"%cpp_name [Atype stock_level_pointer].
Definition stock_split_allocation_type := Tnamed stock_split_allocation_class.
Definition stock_split_allocation_read id ty :=
  Ecast Cl2r (Emember false (Evar "__allocation" stock_split_allocation_type) (field_name.Id id) false ty).
Definition stock_split_install_first :=
  Sexpr (Eassign (stock_split_buffer_field "__first_")
    (stock_split_allocation_read "ptr" stock_level_pointer) stock_level_pointer).
Definition stock_split_install_count :=
  Sexpr (Eassign (Evar "__cap" Tulong) (stock_split_allocation_read "count" Tulong) Tulong).
Definition stock_split_install_allocation := [stock_split_install_first; stock_split_install_count].

Lemma stock_split_install_allocation_in_tu :
  (match stock_decision_tu.(symbols) !! stock_split_buffer_ctor_name with
   | Some (Oconstructor ctor) =>
      match ctor.(c_body) with
      | Some (UserDefined (_, Sseq (Sif None None _ _ (Sseq (_ :: install)) :: _))) => Some install
      | _ => None
      end
   | _ => None
   end) = Some stock_split_install_allocation.
Proof. vm_compute. reflexivity. Qed.

Section InstallAllocationResult.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_split_allocation_field (result : ptr) field :=
    result ,, _field (Field stock_split_allocation_class (field_name.Id field)).

  Definition stock_split_allocation_resultR (result buffer : ptr) actual :=
    (result |-> structR stock_split_allocation_class 1$m **
     stock_split_allocation_field result "ptr" |-> primR stock_level_pointer 1$m (Vptr buffer) **
     stock_split_allocation_field result "count" |-> primR Tulong 1$m (Vint actual))%I.

  Local Lemma wp_stock_split_allocation_read ρ (result : ptr) field ty info K :
    _local ρ "__allocation" = result -> (ty = stock_level_pointer \/ ty = Tulong) ->
    let O := (result |-> structR stock_split_allocation_class 1$m)%I in
    let F := (stock_split_allocation_field result field |-> primR ty 1$m info)%I in
    O ** F ** (O -* F -* K info FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ (stock_split_allocation_read field ty) K.
  Proof.
    intros Hlocal [-> | ->] O F.
    all: iIntros "(HO & HF & HK)"; unfold stock_split_allocation_read;
      iApply wp_operand_cast_l2r_prim; iApply wp_glval_lval; [reflexivity|];
      iApply wp_lval_member; [reflexivity|]; iApply wp_glval_lval; [reflexivity|];
      iApply wp_lval_var; rewrite Hlocal; cbn [read_decl erase_qualifiers];
      iDestruct (structR_reference_to with "HO") as "#Href";
      iDestruct (observe (reference_to _ _) with "HF") as "#Fref";
      iSplitR; [iExact "Href"|]; iSplitR; [iExact "Fref"|];
      iExists info; iSplit;
      [iExists (cQp.mk false 1); iFrame "HF"|iApply ("HK" with "HO HF")].
  Qed.

  Local Lemma wp_stock_split_install_first ρ (split result buffer : ptr) qs actual rest K :
    _this ρ = split -> _local ρ "__allocation" = result ->
    let O := stock_split_structR split qs in
    let R := stock_split_allocation_resultR result buffer actual in
    let First := stock_split_field_ptr split "__first_" in
    O ** R ** stock_split_rawR First **
    (O -* R -* stock_split_ptrR First buffer -* wp_block stock_decision_tu ρ rest K)
    |-- wp_block stock_decision_tu ρ (stock_split_install_first :: rest) K.
  Proof.
    intros Hthis Hresult O R First. iIntros "(HO & HR & HF & HK)".
    rewrite (wp_block_unfold stock_decision_tu ρ (stock_split_install_first :: rest) K).
    iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard, stock_split_install_first. cbn [valcat_of is_bf_glvalue].
    iApply (wp_stock_split_pointer_store _ _ _ First buffer (O ** R)%I (O ** R)%I with "[$HO $HR $HF HK]").
    - intros Ke. iIntros "((HO & HA & HP & Hcount) & HK)".
      iApply (wp_stock_split_allocation_read _ result "ptr" stock_level_pointer (Vptr buffer)
        with "[$HA $HP HO Hcount HK]"); [exact Hresult|auto|].
      iIntros "HA HP". iApply ("HK" with "[%] [$HO $HA $HP $Hcount]"). apply ft_nop_id.
    - intros Ke. iIntros "((HO & HR) & #Href & HK)".
      iApply (wp_stock_split_direct_lval _ split "__first_" qs with "[$HO $Href HR HK]"); [exact Hthis|].
      iIntros "HO". iApply ("HK" with "[$HO $HR]").
    - iIntros (ft Hft) "[HO HR] HF". iApply Hft.
      cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono. iApply ("HK" with "HO HR HF").
  Qed.

  Local Lemma wp_stock_split_install_count ρ (result buffer cap_arg : ptr) request actual rest K :
    _local ρ "__allocation" = result -> _local ρ "__cap" = cap_arg ->
    let R := stock_split_allocation_resultR result buffer actual in
    let Before := (cap_arg |-> primR Tulong 1$m (Vint request))%I in
    let After := (cap_arg |-> primR Tulong 1$m (Vint actual))%I in
    R ** Before ** (R -* After -* wp_block stock_decision_tu ρ rest K)
    |-- wp_block stock_decision_tu ρ (stock_split_install_count :: rest) K.
  Proof.
    intros Hresult Hcap R Before After. iIntros "((HA & HP & Hcount) & Hcap & HK)".
    rewrite (wp_block_unfold stock_decision_tu ρ (stock_split_install_count :: rest) K).
    iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard, stock_split_install_count. cbn [valcat_of is_bf_glvalue].
    iApply wp_lval_assign.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver /=. unfold WPE.Mseq.
    iApply (wp_stock_split_allocation_read _ result "count" Tulong (Vint actual)
      with "[$HA $Hcount HP Hcap HK]"); [exact Hresult|auto|].
    iIntros "HA Hcount".
    iApply wp_lval_var. rewrite Hcap. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tulong cap_arg) with "Hcap") as "#Href".
    iSplitR; [iExact "Href"|].
    iEval (unfold Before; rewrite primR_anyR) in "Hcap". iFrame "Hcap".
    iIntros "Hcap". iEval (rewrite tptsto_fuzzyR_intro tptsto_fuzzyR_Vxxx_primR //) in "Hcap".
    iApply (ft_nop_seq _ _ _ (ft_nop_id stock_decision_tu) (ft_nop_id stock_decision_tu)).
    cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono.
    iApply ("HK" with "[$HA $HP $Hcount] Hcap").
  Qed.

  (** Copy both fields of the native allocation result into the state
      consumed by the constructor's pointer-offset assignments. *)
  Theorem wp_stock_split_install_allocation ρ (split result buffer cap_arg : ptr) qs request actual (K : Kpred) :
    _this ρ = split -> _local ρ "__allocation" = result -> _local ρ "__cap" = cap_arg ->
    let O := stock_split_structR split qs in
    let R := stock_split_allocation_resultR result buffer actual in
    let First := stock_split_field_ptr split "__first_" in
    O ** R ** stock_split_rawR First ** cap_arg |-> primR Tulong 1$m (Vint request) **
    (O -* R -* stock_split_ptrR First buffer -* cap_arg |-> primR Tulong 1$m (Vint actual) -* K Normal)
    |-- wp_block stock_decision_tu ρ stock_split_install_allocation K.
  Proof.
    intros Hthis Hresult Hcap O R First. iIntros "(HO & HR & HF & HA & HK)".
    unfold stock_split_install_allocation.
    iApply (wp_stock_split_install_first with "[$HO $HR $HF HA HK]"); [exact Hthis|exact Hresult|].
    iIntros "HO HR HF".
    iApply (wp_stock_split_install_count with "[$HR $HA HO HF HK]"); [exact Hresult|exact Hcap|].
    iIntros "HR HA". iApply wp_block_nil. iApply ("HK" with "HO HR HF HA").
  Qed.
End InstallAllocationResult.

Definition stock_split_allocation_dtor_name := Nscoped stock_split_allocation_class Ndtor.
Definition stock_split_allocation_dtor :=
  Build_Dtor stock_split_allocation_class CC_C exception_spec.NoThrow (Some Defaulted).
Definition stock_split_allocation_layout :=
  Build_Struct [] [
    mkMember (field_name.Id "ptr") stock_level_pointer false None (Build_LayoutInfo 0);
    mkMember (field_name.Id "count") Tulong false None (Build_LayoutInfo 64)]
    [] [] stock_split_allocation_dtor_name true None POD 16 8.

Lemma stock_split_allocation_layout_in_tu :
  stock_decision_tu.(types) !! stock_split_allocation_class = Some (Gstruct stock_split_allocation_layout).
Proof. vm_compute. reflexivity. Qed.

Lemma stock_split_allocation_dtor_in_tu :
  stock_decision_tu.(symbols) !! stock_split_allocation_dtor_name =
    Some (Odestructor stock_split_allocation_dtor).
Proof. vm_compute. reflexivity. Qed.

Section AllocationResultScope.
  Context `{Σ : cpp_logic} {σ : genv}.

  Lemma stock_split_allocation_identity incl path :
    stock_decision_tu ⊧ σ ->
    derivationsR stock_decision_tu incl stock_split_allocation_class path 1$m -|- emp.
  Proof.
    intros Hmodel.
    pose proof (sub_module_preserves_gstruct _ _ _ _ (genv_compat_submodule _ _ Hmodel)
      stock_split_allocation_layout_in_tu) as Hstruct.
    unfold derivationsR. rewrite NM.cardinal_1.
    pose proof (@NM.elements_1 _ (types _) stock_split_allocation_class (Gstruct stock_split_allocation_layout)
      (@NM.find_2 _ _ _ _ Hstruct)) as Hin.
    destruct (NM.elements (types (genv_tu σ))) as [|entry more]; [inversion Hin|].
    cbn [length func.derivationsR']. rewrite stock_split_allocation_layout_in_tu.
    assert (Hv : has_vtable stock_split_allocation_layout = false) by reflexivity.
    destruct incl; cbn [andb stock_split_allocation_layout s_bases]; rewrite ?Hv;
      change ((emp : Rep) ** emp -|- emp); apply bi.emp_sep.
  Qed.

  Theorem wp_stock_split_allocation_dtor (result buffer : ptr) actual (Q : ptr -> epred) :
    denoteModule stock_decision_tu ** stock_split_allocation_resultR result buffer actual **
    (Forall rp : ptr, result |-> tblockR stock_split_allocation_type 1$m -*
      rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_dtor stock_decision_tu stock_split_allocation_dtor [result] Q.
  Proof.
    iIntros "(#Hmod & (HO & HP & HC) & HQ)".
    iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iApply wp_dtor_intro. cbn [stock_split_allocation_dtor d_body d_class].
    iNext. rewrite /Kreturn_void /Kreturn_void_inner /KP /=.
    iFrame "HO". unfold wpd_members. cbn [stock_split_allocation_layout s_fields].
    rewrite -!interp_intro_seq -!interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "HC". iFrame "HC".
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "HP". iFrame "HP".
    iApply interp_intro_id. unfold wp_revert_identity.
    rewrite (stock_split_allocation_identity true [stock_split_allocation_class] Hmodel)
      (stock_split_allocation_identity false [] Hmodel) !_at_emp.
    iSplitR; [done|]. iIntros "_".
    unfold wpd_bases. cbn [stock_split_allocation_layout s_bases map FreeTemps.seqs_rev].
    iApply interp_intro_id. iIntros "Hstorage". iNext.
    iIntros (rp) "HR". iApply ("HQ" with "Hstorage HR").
  Qed.

  Lemma wp_stock_split_allocation_scope (result buffer : ptr) actual (K : epred) :
    denoteModule stock_decision_tu ** stock_split_allocation_resultR result buffer actual ** K
    |-- interp stock_decision_tu (FreeTemps.delete (Some "__allocation"%pstring)
       stock_split_allocation_type result) K.
  Proof.
    iIntros "(#Hmod & HO & HK)". rewrite -interp_intro_delete destroy_val_unfold /=.
    iModIntro. iNext.
    iApply wp_destroy_named_intro_struct; [exact stock_split_allocation_layout_in_tu|].
    iApply wp_destructor_intro. unfold wp_mfptr.
    iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_split_allocation_dtor_in_tu with "Hmod") as "#Hdtor".
    iEval (unfold denoteSymbol; cbn [stock_split_allocation_dtor d_body]; rewrite _at_as_Rep) in "Hdtor".
    iDestruct (dtor_at_ok stock_decision_tu Hmodel stock_split_allocation_dtor
      (_global stock_split_allocation_dtor_name) with "Hdtor") as "Hcall".
    iApply "Hcall". iApply (wp_stock_split_allocation_dtor with "[$Hmod $HO HK]").
    iIntros (rp) "HB HR". iExists Vvoid. iFrame.
  Qed.
End AllocationResultScope.
