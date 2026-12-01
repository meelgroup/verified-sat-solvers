From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockQueueCallerProof
  StockQueueSearchProof StockScoreHeapProof StockScoreShrinkProof StockScoreExchangeProof StockLevelRelocationProof
  StockTrailDecisionProof StockTrailConstructProof StockTrailAnnotationProof StockTrailGrowthProof
  StockTrailAllocatorProof StockTrailRelocationProof.

Open Scope Z_scope.

Definition stock_trail_swap_vector_field (field : option ident) :=
  match field with
  | Some name => Emember true stock_trail_vector_this (field_name.Id name) false stock_trail_int_pointer
  | None => Emember false stock_trail_cap_record (field_name.Id "__cap_") false stock_trail_int_pointer
  end.
Definition stock_trail_swap_buffer_field (field : option ident) :=
  match field with
  | Some name => stock_trail_swap_split_field name
  | None => Emember false
      (Emember false (Evar "__v" stock_trail_split_ref) (Nfirst_child "__cap_") false
        (Tnamed stock_trail_split_buffer_cap_class)) (field_name.Id "__cap_") false stock_trail_int_pointer
  end.
Definition stock_trail_swap_field_stmt field :=
  Sexpr (stock_scalar_swap_call SwapIntPointer
    (stock_trail_swap_vector_field field) (stock_trail_swap_buffer_field field)).

Lemma stock_trail_swap_fields_in_tu :
  (match stock_propagation_tu.(symbols) !! stock_trail_swap_name with
   | Some (Omethod m) =>
     match m_body m with Some (UserDefined (Sseq ss)) => Some (take 3 (drop 5 ss)) | _ => None end
   | _ => None
   end) = Some (map stock_trail_swap_field_stmt [Some "__begin_"%pstring; Some "__end_"%pstring; None]).
Proof. vm_compute. reflexivity. Qed.

Section SwapFields.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_trail_swap_vector_slot (vec : ptr) (field : option ident) :=
    match field with
    | Some name => vec ,, _field (Field stock_trail_vector_class (field_name.Id name))
    | None => stock_trail_capacity_address vec ,, _field
        (Field stock_trail_capacity_class (field_name.Id "__cap_"))
    end.
  Definition stock_trail_swap_buffer_slot (split : ptr) (field : option ident) :=
    match field with
    | Some name => stock_trail_split_field_ptr split name
    | None => stock_trail_split_cap_ptr split
    end.
  Definition stock_trail_swap_slotR (slot value : ptr) :=
    (slot |-> primR stock_trail_int_pointer 1$m (Vptr value))%I.
  Definition stock_trail_swap_headerR (vec arg split : ptr) qo qc qa qs qr :=
    (vec |-> structR stock_trail_vector_class qo$m **
     stock_trail_capacity_address vec |-> structR stock_trail_capacity_class qc$m **
     stock_trail_swap_split_argR arg split qa **
     split |-> structR stock_trail_split_buffer_class qs$m **
     stock_trail_split_cap_record_ptr split |-> structR stock_trail_split_buffer_cap_class qr$m)%I.

  Local Lemma wp_stock_trail_swap_vector_field ρ (vec : ptr) qo qc field K :
    _this ρ = vec ->
    let V := (vec |-> structR stock_trail_vector_class qo$m)%I in
    let C := (stock_trail_capacity_address vec |-> structR stock_trail_capacity_class qc$m)%I in
    let p := stock_trail_swap_vector_slot vec field in
    V ** C ** reference_to stock_trail_int_pointer p ** (V -* C -* K p FreeTemps.id)
    |-- wp_lval stock_propagation_tu ρ (stock_trail_swap_vector_field field) K.
  Proof.
    intros Hthis V C p. iIntros "(HV & HC & #Href & HK)". destruct field as [name|].
    - unfold stock_trail_swap_vector_field, stock_trail_vector_this. iApply wp_lval_member; [reflexivity|].
      iApply (wp_this_read_arrow stock_propagation_tu ρ stock_trail_vector_class vec qo false
        with "[$HV HC HK]"); [exact Hthis|].
      iIntros "HV". cbn [read_decl erase_qualifiers].
      iSplitR; [iExact "Href"|]. iApply ("HK" with "HV HC").
    - unfold stock_trail_swap_vector_field, stock_trail_cap_record, stock_trail_vector_this.
      iApply wp_lval_member; [reflexivity|]. iApply wp_glval_lval; [reflexivity|].
      iApply wp_lval_member; [reflexivity|].
      iApply (wp_this_read_arrow stock_propagation_tu ρ stock_trail_vector_class vec qo false
        with "[$HV HC HK]"); [exact Hthis|].
      iIntros "HV". cbn [read_decl erase_qualifiers].
      iDestruct (structR_reference_to with "HC") as "#Hcap".
      iSplitR; [iExact "Hcap"|]. iSplitR; [iExact "Href"|].
      iApply ("HK" with "HV HC").
  Qed.

  Local Lemma wp_stock_trail_swap_buffer_field ρ (arg split : ptr) qa qr field K :
    _local ρ "__v" = arg ->
    let A := stock_trail_swap_split_argR arg split qa in
    let C := (stock_trail_split_cap_record_ptr split |-> structR stock_trail_split_buffer_cap_class qr$m)%I in
    let p := stock_trail_swap_buffer_slot split field in
    A ** C ** reference_to stock_trail_int_pointer p ** (A -* C -* K p FreeTemps.id)
    |-- wp_lval stock_propagation_tu ρ (stock_trail_swap_buffer_field field) K.
  Proof.
    intros Hlocal A C p. iIntros "(HA & HC & #Href & HK)". destruct field as [name|].
    - unfold stock_trail_swap_buffer_field, stock_trail_swap_split_field.
      iApply wp_lval_member; [reflexivity|]. iApply wp_glval_lval; [reflexivity|].
      iApply (wp_stock_trail_swap_split_var with "[$HA HC HK]"); [exact Hlocal|].
      iIntros "HA". cbn [read_decl erase_qualifiers].
      iSplitR; [iExact "Href"|]. iApply ("HK" with "HA HC").
    - unfold stock_trail_swap_buffer_field.
      iApply wp_lval_member; [reflexivity|]. iApply wp_glval_lval; [reflexivity|].
      iApply wp_lval_member; [reflexivity|]. iApply wp_glval_lval; [reflexivity|].
      iApply (wp_stock_trail_swap_split_var with "[$HA HC HK]"); [exact Hlocal|].
      iIntros "HA". cbn [read_decl erase_qualifiers].
      iDestruct (structR_reference_to with "HC") as "#Hcap".
      iSplitR; [iExact "Hcap"|]. iSplitR; [iExact "Href"|].
      iApply ("HK" with "HA HC").
  Qed.

  Local Lemma wp_stock_trail_swap_field_stmt ρ (vec arg split a b : ptr) qo qc qa qs qr field rest K :
    _this ρ = vec -> _local ρ "__v" = arg ->
    let H := stock_trail_swap_headerR vec arg split qo qc qa qs qr in
    let V := stock_trail_swap_vector_slot vec field in
    let S := stock_trail_swap_buffer_slot split field in
    stock_scalar_swap_entry SwapIntPointer ** H ** stock_trail_swap_slotR V a ** stock_trail_swap_slotR S b **
    (H -* stock_trail_swap_slotR V b -* stock_trail_swap_slotR S a -* wp_block stock_propagation_tu ρ rest K)
    |-- wp_block stock_propagation_tu ρ (stock_trail_swap_field_stmt field :: rest) K.
  Proof.
    intros Hthis Hlocal H V S. iIntros "(#HS & HH & HV & HB & HK)".
    iDestruct (observe (reference_to stock_trail_int_pointer V) with "HV") as "#HVref".
    iDestruct (observe (reference_to stock_trail_int_pointer S) with "HB") as "#HSref".
    set (P := (H ** reference_to stock_trail_int_pointer V ** reference_to stock_trail_int_pointer S)%I).
    set (Done := (H -* stock_trail_swap_slotR V b -* stock_trail_swap_slotR S a -*
      wp_block stock_propagation_tu ρ rest K)%I).
    unfold stock_trail_swap_field_stmt.
    iApply (wp_block_expr_prval_val _ _ _ _ _ Vvoid
      (stock_scalar_swap_entry SwapIntPointer ** P ** stock_trail_swap_slotR V a **
        stock_trail_swap_slotR S b ** Done)%I
      (P ** stock_trail_swap_slotR V b ** stock_trail_swap_slotR S a ** Done)%I
      with "[$HS $HH $HVref $HSref $HV $HB $HK]"); [destruct field; reflexivity|destruct field; reflexivity| |].
    - intros Ke. iIntros "((#HS & HP & HV & HB & HD) & HK)".
      iApply (wp_stock_scalar_swap_call SwapIntPointer _ _ _ V S (Vptr a) (Vptr b) P
        with "[$HS $HP $HV $HB HD HK]"); [destruct field; reflexivity|destruct field; reflexivity| | |done|done|].
      + intros Karg. iIntros "(((HV & HC & HA & Hsplit & HR) & #HVref & #HSref) & HK)".
        iApply (wp_stock_trail_swap_vector_field with "[$HV $HC $HVref HA Hsplit HR HK]"); [exact Hthis|].
        iIntros "HV HC". iApply ("HK" with "[%] [$HV $HC $HA $Hsplit $HR $HVref $HSref]").
        apply ft_nop_id.
      + intros Karg. iIntros "(((HV & HC & HA & Hsplit & HR) & #HVref & #HSref) & HK)".
        iApply (wp_stock_trail_swap_buffer_field with "[$HA $HR $HSref HV HC Hsplit HK]"); [exact Hlocal|].
        iIntros "HA HR". iApply ("HK" with "[%] [$HV $HC $HA $Hsplit $HR $HVref $HSref]").
        apply ft_nop_id.
      + iIntros (ft Hft) "HP HV HB". iApply ("HK" with "[%] [$HP $HV $HB $HD]"). exact Hft.
    - iIntros "((HH & _ & _) & HV & HB & HD)". iApply ("HD" with "HH HV HB").
  Qed.

  Definition stock_trail_swap_boundsR (slot : ptr -> option ident -> ptr) (object begin finish limit : ptr) :=
    (stock_trail_swap_slotR (slot object (Some "__begin_"%pstring)) begin **
     stock_trail_swap_slotR (slot object (Some "__end_"%pstring)) finish **
     stock_trail_swap_slotR (slot object None) limit)%I.

  (** The three consecutive native swaps install the new bounds in the
      vector and put the old bounds in the split buffer. *)
  Theorem wp_stock_trail_swap_bounds ρ (vec arg split old_begin old_end old_cap
      new_begin new_end new_cap : ptr) qo qc qa qs qr rest K :
    _this ρ = vec -> _local ρ "__v" = arg ->
    let H := stock_trail_swap_headerR vec arg split qo qc qa qs qr in
    let V := stock_trail_swap_boundsR stock_trail_swap_vector_slot vec in
    let S := stock_trail_swap_boundsR stock_trail_swap_buffer_slot split in
    stock_scalar_swap_entry SwapIntPointer ** H ** V old_begin old_end old_cap ** S new_begin new_end new_cap **
    (H -* V new_begin new_end new_cap -* S old_begin old_end old_cap -* wp_block stock_propagation_tu ρ rest K)
    |-- wp_block stock_propagation_tu ρ
      ((map stock_trail_swap_field_stmt [Some "__begin_"%pstring; Some "__end_"%pstring; None]) ++ rest) K.
  Proof.
    intros Hthis Hlocal H V S. iIntros "(#HS & HH & (HVb & HVe & HVc) & (HSb & HSe & HSc) & HK)".
    iApply (wp_stock_trail_swap_field_stmt _ vec arg split old_begin new_begin qo qc qa qs qr
      (Some "__begin_"%pstring) with "[$HS $HH $HVb $HSb HVe HVc HSe HSc HK]"); [exact Hthis|exact Hlocal|].
    iIntros "HH HVb HSb".
    iApply (wp_stock_trail_swap_field_stmt _ vec arg split old_end new_end qo qc qa qs qr
      (Some "__end_"%pstring) with "[$HS $HH $HVe $HSe HVb HVc HSb HSc HK]"); [exact Hthis|exact Hlocal|].
    iIntros "HH HVe HSe".
    iApply (wp_stock_trail_swap_field_stmt _ vec arg split old_cap new_cap qo qc qa qs qr None
      with "[$HS $HH $HVc $HSc HVb HVe HSb HSe HK]"); [exact Hthis|exact Hlocal|].
    iIntros "HH HVc HSc". iApply ("HK" with "HH [$HVb $HVe $HVc] [$HSb $HSe $HSc]").
  Qed.
End SwapFields.

Definition stock_trail_swap_set_split_begin :=
  Sexpr (Eassign (stock_trail_swap_buffer_field (Some "__begin_"%pstring))
    (stock_trail_relocate_pointer "__new_begin") stock_trail_int_pointer).
Definition stock_trail_swap_empty_old_range :=
  Sexpr (Eassign (stock_trail_swap_vector_field (Some "__end_"%pstring))
    (Ecast Cl2r (stock_trail_swap_vector_field (Some "__begin_"%pstring))) stock_trail_int_pointer).
Definition stock_trail_swap_set_split_first :=
  Sexpr (Eassign (stock_trail_swap_buffer_field (Some "__first_"%pstring))
    (Ecast Cl2r (stock_trail_swap_buffer_field (Some "__begin_"%pstring))) stock_trail_int_pointer).
Definition stock_trail_swap_publish :=
  [stock_trail_swap_set_split_begin; stock_trail_swap_empty_old_range] ++
  map stock_trail_swap_field_stmt [Some "__begin_"%pstring; Some "__end_"%pstring; None] ++
  [stock_trail_swap_set_split_first].

Lemma stock_trail_swap_publish_in_tu :
  (match stock_propagation_tu.(symbols) !! stock_trail_swap_name with
   | Some (Omethod m) =>
     match m_body m with Some (UserDefined (Sseq ss)) => Some (take 6 (drop 3 ss)) | _ => None end
   | _ => None
   end) = Some stock_trail_swap_publish.
Proof. vm_compute. reflexivity. Qed.

Section PublishBounds.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_trail_read_pointer ρ expr (slot value : ptr) (P : mpred) K :
    valcat_of expr = Lvalue -> type_of expr = stock_trail_int_pointer ->
    (forall Ke, P ** reference_to stock_trail_int_pointer slot ** (P -* Ke slot FreeTemps.id)
      |-- wp_lval stock_propagation_tu ρ expr Ke) ->
    P ** stock_trail_swap_slotR slot value **
    (P -* stock_trail_swap_slotR slot value -* K (Vptr value) FreeTemps.id)
    |-- wp_operand stock_propagation_tu ρ (Ecast Cl2r expr) K.
  Proof.
    intros Hcat Htype Hexpr. iIntros "(HP & HF & HK)".
    iDestruct (observe (reference_to stock_trail_int_pointer slot) with "HF") as "#Href".
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [exact Hcat|].
    iApply (Hexpr with "[$HP $Href HF HK]"). iIntros "HP".
    rewrite Htype. iExists (Vptr value). iSplit.
    - iExists (cQp.mk false 1). iFrame "HF".
    - iApply ("HK" with "HP HF").
  Qed.

  Local Lemma wp_stock_trail_assign_pointer ρ lhs rhs (slot before after : ptr) (P : mpred) rest K :
    valcat_of (Eassign lhs rhs stock_trail_int_pointer) = Lvalue ->
    (forall Ke, P ** (P -* Ke (Vptr after) FreeTemps.id)
      |-- wp_operand stock_propagation_tu ρ rhs Ke) ->
    (forall Ke, P ** reference_to stock_trail_int_pointer slot ** (P -* Ke slot FreeTemps.id)
      |-- wp_lval stock_propagation_tu ρ lhs Ke) ->
    P ** stock_trail_swap_slotR slot before **
    (P -* stock_trail_swap_slotR slot after -* wp_block stock_propagation_tu ρ rest K)
    |-- wp_block stock_propagation_tu ρ (Sexpr (Eassign lhs rhs stock_trail_int_pointer) :: rest) K.
  Proof.
    intros Hcat Hrhs Hlhs. iIntros "(HP & HF & HK)".
    rewrite (wp_block_unfold stock_propagation_tu ρ (Sexpr (Eassign lhs rhs stock_trail_int_pointer) :: rest) K).
    iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard. rewrite Hcat. cbn [is_bf_glvalue].
    iApply wp_lval_assign.
    assert (Hver : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver /=. unfold WPE.Mseq.
    iDestruct (observe (reference_to stock_trail_int_pointer slot) with "HF") as "#Href".
    iApply (Hrhs with "[$HP HF HK]"). iIntros "HP".
    iApply (Hlhs with "[$HP $Href HF HK]"). iIntros "HP".
    iEval (unfold stock_trail_swap_slotR; rewrite primR_anyR) in "HF". iFrame "HF".
    iIntros "HF". iEval (rewrite tptsto_fuzzyR_intro tptsto_fuzzyR_Vxxx_primR //) in "HF".
    iApply (ft_nop_seq _ _ _ (ft_nop_id stock_propagation_tu) (ft_nop_id stock_propagation_tu)).
    iApply wp_block_fupd_mono. iApply ("HK" with "HP HF").
  Qed.

  Local Lemma wp_stock_trail_set_split_begin ρ (arg split cursor previous dest : ptr) qa qr rest K :
    _local ρ "__v" = arg -> _local ρ "__new_begin" = cursor ->
    let A := stock_trail_swap_split_argR arg split qa in
    let C := (stock_trail_split_cap_record_ptr split |-> structR stock_trail_split_buffer_cap_class qr$m)%I in
    let D := stock_trail_swap_slotR cursor dest in
    let F := stock_trail_swap_buffer_slot split (Some "__begin_"%pstring) in
    A ** C ** D ** stock_trail_swap_slotR F previous **
    (A -* C -* D -* stock_trail_swap_slotR F dest -* wp_block stock_propagation_tu ρ rest K)
    |-- wp_block stock_propagation_tu ρ (stock_trail_swap_set_split_begin :: rest) K.
  Proof.
    intros Hlocal Hcursor A C D F. iIntros "(HA & HC & HD & HF & HK)".
    unfold stock_trail_swap_set_split_begin.
    iApply (wp_stock_trail_assign_pointer _ _ _ F previous dest (A ** C ** D)%I
      with "[$HA $HC $HD $HF HK]"); [reflexivity| | |].
    - intros Ke. iIntros "((HA & HC & HD) & HK)".
      iApply (wp_stock_trail_relocate_pointer with "[$HD HA HC HK]"); [exact Hcursor|].
      iIntros "HD". iApply ("HK" with "[$HA $HC $HD]").
    - intros Ke. iIntros "((HA & HC & HD) & #Href & HK)".
      iApply (wp_stock_trail_swap_buffer_field with "[$HA $HC $Href HD HK]"); [exact Hlocal|].
      iIntros "HA HC". iApply ("HK" with "[$HA $HC $HD]").
    - iIntros "(HA & HC & HD) HF". iApply ("HK" with "HA HC HD HF").
  Qed.

  Local Lemma wp_stock_trail_empty_old_range ρ (vec begin finish : ptr) qo qc rest K :
    _this ρ = vec ->
    let V := (vec |-> structR stock_trail_vector_class qo$m)%I in
    let C := (stock_trail_capacity_address vec |-> structR stock_trail_capacity_class qc$m)%I in
    let B := stock_trail_swap_vector_slot vec (Some "__begin_"%pstring) in
    let E := stock_trail_swap_vector_slot vec (Some "__end_"%pstring) in
    V ** C ** stock_trail_swap_slotR B begin ** stock_trail_swap_slotR E finish **
    (V -* C -* stock_trail_swap_slotR B begin -* stock_trail_swap_slotR E begin -*
      wp_block stock_propagation_tu ρ rest K)
    |-- wp_block stock_propagation_tu ρ (stock_trail_swap_empty_old_range :: rest) K.
  Proof.
    intros Hthis V C B E. iIntros "(HV & HC & HB & HE & HK)".
    unfold stock_trail_swap_empty_old_range.
    iApply (wp_stock_trail_assign_pointer _ _ _ E finish begin (V ** C ** stock_trail_swap_slotR B begin)%I
      with "[$HV $HC $HB $HE HK]"); [reflexivity| | |].
    - intros Ke. iIntros "((HV & HC & HB) & HK)".
      iApply (wp_stock_trail_read_pointer _ _ B begin (V ** C)%I with "[$HV $HC $HB HK]");
        [reflexivity|reflexivity| |].
      + intros Karg. iIntros "((HV & HC) & #Href & HK)".
        iApply (wp_stock_trail_swap_vector_field with "[$HV $HC $Href HK]"); [exact Hthis|].
        iIntros "HV HC". iApply ("HK" with "[$HV $HC]").
      + iIntros "[HV HC] HB". iApply ("HK" with "[$HV $HC $HB]").
    - intros Ke. iIntros "((HV & HC & HB) & #Href & HK)".
      iApply (wp_stock_trail_swap_vector_field with "[$HV $HC $Href HB HK]"); [exact Hthis|].
      iIntros "HV HC". iApply ("HK" with "[$HV $HC $HB]").
    - iIntros "(HV & HC & HB) HE". iApply ("HK" with "HV HC HB HE").
  Qed.

  Local Lemma wp_stock_trail_set_split_first ρ (arg split previous begin : ptr) qa qr rest K :
    _local ρ "__v" = arg ->
    let A := stock_trail_swap_split_argR arg split qa in
    let C := (stock_trail_split_cap_record_ptr split |-> structR stock_trail_split_buffer_cap_class qr$m)%I in
    let B := stock_trail_swap_buffer_slot split (Some "__begin_"%pstring) in
    let F := stock_trail_swap_buffer_slot split (Some "__first_"%pstring) in
    A ** C ** stock_trail_swap_slotR B begin ** stock_trail_swap_slotR F previous **
    (A -* C -* stock_trail_swap_slotR B begin -* stock_trail_swap_slotR F begin -*
      wp_block stock_propagation_tu ρ rest K)
    |-- wp_block stock_propagation_tu ρ (stock_trail_swap_set_split_first :: rest) K.
  Proof.
    intros Hlocal A C B F. iIntros "(HA & HC & HB & HF & HK)".
    unfold stock_trail_swap_set_split_first.
    iApply (wp_stock_trail_assign_pointer _ _ _ F previous begin (A ** C ** stock_trail_swap_slotR B begin)%I
      with "[$HA $HC $HB $HF HK]"); [reflexivity| | |].
    - intros Ke. iIntros "((HA & HC & HB) & HK)".
      iApply (wp_stock_trail_read_pointer _ _ B begin (A ** C)%I with "[$HA $HC $HB HK]");
        [reflexivity|reflexivity| |].
      + intros Karg. iIntros "((HA & HC) & #Href & HK)".
        iApply (wp_stock_trail_swap_buffer_field with "[$HA $HC $Href HK]"); [exact Hlocal|].
        iIntros "HA HC". iApply ("HK" with "[$HA $HC]").
      + iIntros "[HA HC] HB". iApply ("HK" with "[$HA $HC $HB]").
    - intros Ke. iIntros "((HA & HC & HB) & #Href & HK)".
      iApply (wp_stock_trail_swap_buffer_field with "[$HA $HC $Href HB HK]"); [exact Hlocal|].
      iIntros "HA HC". iApply ("HK" with "[$HA $HC $HB]").
    - iIntros "(HA & HC & HB) HF". iApply ("HK" with "HA HC HB HF").
  Qed.

  (** Publish the new vector bounds and leave the old allocation's
      bounds in the split buffer with an empty element range. *)
  Theorem wp_stock_trail_swap_publish ρ (vec arg split cursor source old_end old_cap
      dest new_end new_cap split_begin split_first : ptr) qo qc qa qs qr rest K :
    _this ρ = vec -> _local ρ "__v" = arg -> _local ρ "__new_begin" = cursor ->
    let H := stock_trail_swap_headerR vec arg split qo qc qa qs qr in
    let V := stock_trail_swap_boundsR stock_trail_swap_vector_slot vec in
    let S := stock_trail_swap_boundsR stock_trail_swap_buffer_slot split in
    let F := stock_trail_swap_buffer_slot split (Some "__first_"%pstring) in
    let D := stock_trail_swap_slotR cursor dest in
    stock_scalar_swap_entry SwapIntPointer ** H ** V source old_end old_cap **
    S split_begin new_end new_cap ** stock_trail_swap_slotR F split_first ** D **
    (H -* V dest new_end new_cap -* S source source old_cap -* stock_trail_swap_slotR F source -* D -*
      wp_block stock_propagation_tu ρ rest K)
    |-- wp_block stock_propagation_tu ρ (stock_trail_swap_publish ++ rest) K.
  Proof.
    intros Hthis Hlocal Hcursor H V S F D.
    iIntros "(#Hswap & (HV & HC & HA & HS & HR) & (HVb & HVe & HVc) & (HSb & HSe & HSc) & HF & HD & HK)".
    unfold stock_trail_swap_publish. cbn [app].
    iApply (wp_stock_trail_set_split_begin _ arg split cursor split_begin dest qa qr
      with "[$HA $HR $HD $HSb HV HC HS HVb HVe HVc HSe HSc HF HK]"); [exact Hlocal|exact Hcursor|].
    iIntros "HA HR HD HSb".
    iApply (wp_stock_trail_empty_old_range _ vec source old_end qo qc
      with "[$HV $HC $HVb $HVe HA HS HR HVc HSb HSe HSc HF HD HK]"); [exact Hthis|].
    iIntros "HV HC HVb HVe".
    iApply (wp_stock_trail_swap_bounds _ vec arg split source source old_cap dest new_end new_cap qo qc qa qs qr
      with "[$Hswap $HV $HC $HA $HS $HR $HVb $HVe $HVc $HSb $HSe $HSc HF HD HK]"); [exact Hthis|exact Hlocal|].
    iIntros "(HV & HC & HA & HS & HR) HVbounds (HSb & HSe & HSc)".
    iApply (wp_stock_trail_set_split_first _ arg split split_first source qa qr
      with "[$HA $HR $HSb $HF HV HC HS HVbounds HSe HSc HD HK]"); [exact Hlocal|].
    iIntros "HA HR HSb HF". iApply ("HK" with "[$HV $HC $HA $HS $HR] HVbounds [$HSb $HSe $HSc] HF HD").
  Qed.
End PublishBounds.

Definition stock_trail_swap_copy_and_publish :=
  stock_trail_swap_new_begin_decl :: Sexpr stock_trail_swap_relocate :: stock_trail_swap_publish.

Lemma stock_trail_swap_copy_and_publish_in_tu :
  (match stock_propagation_tu.(symbols) !! stock_trail_swap_name with
   | Some (Omethod m) =>
     match m_body m with Some (UserDefined (Sseq ss)) => Some (take 8 (drop 1 ss)) | _ => None end
   | _ => None
   end) = Some stock_trail_swap_copy_and_publish.
Proof. vm_compute. reflexivity. Qed.

Section CopyAndPublish.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** After the leading annotation, relocate the old elements and
      publish the new bounds. All three split-buffer pointers used for
      the old element range now equal its original allocation base. *)
  Theorem wp_stock_trail_swap_copy_and_publish ρ
      (vec arg split source old_cap dest new_end new_cap split_first : ptr)
      qo qc qa qs qr count qrel qmove qdestroy (Before After : mpred) rest K :
    _this ρ = vec -> _local ρ "__v" = arg ->
    size_of σ Tint = Some 4%N -> 0 <= count <= stock_trail_max_size ->
    stock_trail_consteval_false ->
    stock_level_memcpy_success dest source (4 * count) Before After ->
    let E := stock_libcpp_vector_extentR stock_trail_vector_class Tint vec source qo 1 1 count in
    let D := stock_trail_swap_destinationR arg split dest qa qs 1 count in
    let C := (stock_trail_capacity_address vec |-> structR stock_trail_capacity_class qc$m **
      reference_to (Tnamed stock_trail_allocator_class) (stock_trail_allocator_ptr vec))%I in
    let H := stock_trail_swap_headerR vec arg split qo qc qa qs qr in
    let V := stock_trail_swap_boundsR stock_trail_swap_vector_slot vec in
    let S := stock_trail_swap_boundsR stock_trail_swap_buffer_slot split in
    let F := stock_trail_swap_buffer_slot split (Some "__first_"%pstring) in
    let Traits := stock_trail_relocate_traitsR qrel qmove qdestroy in
    E ** D ** C ** Traits ** valid_ptr dest ** stock_trail_swap_relocate_symbols **
    stock_scalar_swap_entry SwapIntPointer ** Before **
    stock_trail_swap_slotR (stock_trail_swap_vector_slot vec None) old_cap **
    stock_trail_split_cap_record_ptr split |-> structR stock_trail_split_buffer_cap_class qr$m **
    stock_trail_swap_split_fieldR split new_end "__end_" 1 **
    stock_trail_swap_slotR (stock_trail_swap_buffer_slot split None) new_cap **
    stock_trail_swap_slotR F split_first **
    (Forall cursor : ptr, H -* V dest new_end new_cap -* S source source old_cap -*
      stock_trail_swap_slotR F source -* stock_trail_swap_slotR cursor dest -* Traits -* After -*
      wp_block stock_propagation_tu (Rbind "__new_begin" cursor ρ) rest
        (Kfree stock_propagation_tu (FreeTemps.id >*>
          FreeTemps.delete (Some "__new_begin"%pstring) stock_trail_int_pointer cursor)%free K))
    |-- wp_block stock_propagation_tu ρ (stock_trail_swap_copy_and_publish ++ rest) K.
  Proof.
    intros Hthis Harg Hsize Hcount Hruntime Hcopy E D C H V S F Traits.
    iIntros "(HE & HD & HC & HT & #Hvalid & #Hrel & #Hswap & HB & HVc & HR & HSe & HSc & HF & HK)".
    unfold stock_trail_swap_copy_and_publish. cbn [app].
    iApply (wp_stock_trail_swap_relocate_prefix _ vec arg split source dest qo qc 1 1 qa qs 1
      count qrel qmove qdestroy Before After with "[$HE $HD $HC $HT $Hvalid $Hrel $HB HVc HR HSe HSc HF HK]");
      [exact Hthis|exact Harg|exact Hsize|exact Hcount|exact Hruntime|exact Hcopy|].
    iIntros (cursor) "((HV & HC & #Ha) & HVb & HVe & Hcursor) (HA & HS & HSb) HT HAfter".
    iApply (wp_stock_trail_swap_publish _ vec arg split cursor source _ old_cap dest new_end new_cap
      _ split_first qo qc qa qs qr with
      "[$Hswap $HV $HC $HA $HS $HR $HVb $HVe $HVc $HSb $HSe $HSc $HF $Hcursor HT HAfter HK]");
      [exact Hthis|exact Harg|reflexivity|].
    iIntros "HH HV HS HF Hcursor".
    iApply ("HK" with "HH HV HS HF Hcursor HT HAfter").
  Qed.
End CopyAndPublish.

Definition stock_trail_swap_annotate_delete :=
  stock_vector_member_call stock_trail_slow_receiver stock_trail_annotation_delete_name Tvoid [] [].
Definition stock_trail_swap_annotate_new :=
  stock_vector_member_call stock_trail_slow_receiver stock_trail_annotation_new_name Tvoid
    [Tulong] [stock_trail_slow_size].
Definition stock_trail_swap_ast :=
  Build_Method Tvoid stock_trail_vector_class QM [("__v", stock_trail_split_ref)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow (Some (UserDefined (Sseq
      (Sexpr stock_trail_swap_annotate_delete :: stock_trail_swap_copy_and_publish ++
       [Sexpr stock_trail_swap_annotate_new])))).

Lemma stock_trail_swap_in_tu :
  stock_propagation_tu.(symbols) !! stock_trail_swap_name = Some (Omethod stock_trail_swap_ast).
Proof. vm_compute. reflexivity. Qed.

Section SwapAnnotations.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_trail_swap_annotate_delete ρ (vec buffer : ptr) qo qb qe qc qcap size cap K :
    _this ρ = vec -> is_Some (size_of σ Tint) ->
    0 <= size <= 9223372036854775807 -> 0 <= cap <= 9223372036854775807 ->
    let E := stock_trail_annotation_extentR vec buffer qo qb qe size in
    let C := stock_trail_capacityR vec (buffer .[ Tint ! cap ]) qc qcap in
    denoteModule stock_propagation_tu ** stock_trail_annotation_symbols ** E ** C **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* E -* C -* K Vvoid ft)
    |-- wp_operand stock_propagation_tu ρ stock_trail_swap_annotate_delete K.
  Proof.
    intros Hthis Hsize Hbound Hcap E C.
    iIntros "(#Hmod & [#Haddr #Hleaf] & HE & HC & HK)".
    iEval (unfold E, stock_trail_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR;
      rewrite _at_sep _at_offsetR) in "HE".
    iDestruct "HE" as "([HV HB] & HE)".
    iDestruct (structR_reference_to with "HV") as "#Href".
    iAssert E with "[HV HB HE]" as "HE".
    { unfold E, stock_trail_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR.
      rewrite _at_sep _at_offsetR. iFrame. }
    unfold stock_trail_swap_annotate_delete, stock_vector_member_call.
    iApply wp_operand_member_call; [reflexivity|]. unfold wp_mcall.
    assert (Hver : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply (wp_stock_trail_slow_receiver with "[$Href HE HC HK]"); [exact Hthis|].
    iSplitR; [done|].
    cbn [nd_seqs wp.WPE.Mmap]. unfold dispatch. iNext. unfold wp_mfptr.
    iDestruct (observe [| stock_propagation_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_trail_annotation_delete_in_tu with "Hmod") as "#Hmethod".
    iEval (unfold denoteSymbol; cbn [stock_trail_annotation_delete_ast m_body]; rewrite _at_as_Rep) in "Hmethod".
    iDestruct (method_at_ok stock_propagation_tu Hmodel stock_trail_annotation_delete_ast
      (_global stock_trail_annotation_delete_name) with "Hmethod") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_trail_annotation_delete with "[$Hmod $Haddr $Hleaf $HE $HC HK]");
      [exact Hsize|exact Hbound|exact Hcap|].
    iIntros (rp) "HE HC Hret". iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists Vvoid. iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    iApply ("HK" with "[] HE HC").
    iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Local Lemma wp_stock_trail_swap_size ρ (vec buffer : ptr) qo qb qe size K :
    _this ρ = vec -> is_Some (size_of σ Tint) ->
    0 <= size <= 9223372036854775807 ->
    let E := stock_trail_annotation_extentR vec buffer qo qb qe size in
    denoteModule stock_propagation_tu ** E **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* E -* K (Vint size) ft)
    |-- wp_operand stock_propagation_tu ρ stock_trail_slow_size K.
  Proof.
    intros Hthis Hsize Hbound E. iIntros "(#Hmod & HE & HK)".
    iEval (unfold E, stock_trail_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR;
      rewrite _at_sep _at_offsetR) in "HE".
    iDestruct "HE" as "([HV HB] & HE)".
    iDestruct (structR_reference_to with "HV") as "#Href".
    iAssert E with "[HV HB HE]" as "HE".
    { unfold E, stock_trail_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR.
      rewrite _at_sep _at_offsetR. iFrame. }
    unfold stock_trail_slow_size.
    iApply (wp_stock_vector_const_member_noargs_in stock_propagation_tu stock_trail_vector_class _ vec _ _
      (stock_libcpp_vector_size_ast stock_trail_vector_class Tint)
      Tulong (Vint size) E with "[$Hmod $Href $HE HK]").
    - reflexivity.
    - reflexivity.
    - exact stock_trail_size_in_tu.
    - reflexivity.
    - eexists. reflexivity.
    - done.
    - reflexivity.
    - reflexivity.
    - intros. apply wp_stock_trail_slow_receiver, Hthis.
    - intros Q. apply (wp_stock_libcpp_vector_size_in stock_propagation_tu); [reflexivity|exact Hsize|exact Hbound].
    - iIntros (ft Hft) "HE". iApply ("HK" with "[%] HE"). exact Hft.
  Qed.

  Local Lemma wp_stock_trail_swap_annotate_new ρ (vec buffer : ptr) qo qb qe qc qcap size cap K :
    _this ρ = vec -> is_Some (size_of σ Tint) ->
    0 <= size <= 9223372036854775807 -> 0 <= cap <= 9223372036854775807 ->
    let E := stock_trail_annotation_extentR vec buffer qo qb qe size in
    let C := stock_trail_capacityR vec (buffer .[ Tint ! cap ]) qc qcap in
    denoteModule stock_propagation_tu ** stock_trail_annotation_symbols ** E ** C **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* E -* C -* K Vvoid ft)
    |-- wp_operand stock_propagation_tu ρ stock_trail_swap_annotate_new K.
  Proof.
    intros Hthis Hsize Hbound Hcap E C.
    iIntros "(#Hmod & [#Haddr #Hleaf] & HE & HC & HK)".
    iEval (unfold E, stock_trail_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR;
      rewrite _at_sep _at_offsetR) in "HE".
    iDestruct "HE" as "([HV HB] & HE)".
    iDestruct (structR_reference_to with "HV") as "#Href".
    iDestruct (observe (has_type (Vptr (buffer .[ Tint ! size ])) stock_trail_int_pointer)
      with "HE") as "#Hend".
    iDestruct (has_type_ptr_valid with "Hend") as "#Hv".
    iAssert E with "[HV HB HE]" as "HE".
    { unfold E, stock_trail_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR.
      rewrite _at_sep _at_offsetR. iFrame. }
    unfold stock_trail_swap_annotate_new, stock_vector_member_call.
    iApply wp_operand_member_call; [reflexivity|]. unfold wp_mcall.
    assert (Hver : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply (wp_stock_trail_slow_receiver with "[$Href HE HC HK]"); [exact Hthis|].
    iSplitR; [done|]. iIntros (pre post arg Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post arg; simpl.
    iIntros (ps). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_trail_swap_size with "[$Hmod $HE HC HK]");
      [exact Hthis|exact Hsize|exact Hbound|].
    iIntros (ft Hft) "HE Harg". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
    unfold dispatch. iNext. unfold wp_mfptr.
    iDestruct (observe [| stock_propagation_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_trail_annotation_new_in_tu with "Hmod") as "#Hmethod".
    iEval (unfold denoteSymbol; cbn [stock_trail_annotation_new_ast m_body]; rewrite _at_as_Rep) in "Hmethod".
    iDestruct (method_at_ok stock_propagation_tu Hmodel stock_trail_annotation_new_ast
      (_global stock_trail_annotation_new_name) with "Hmethod") as "Hcall".
    iApply "Hcall".
    iEval (unfold E, stock_trail_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR;
      rewrite _at_sep _at_offsetR) in "HE".
    iDestruct "HE" as "([HV HB] & HE)".
    iApply (wp_stock_trail_annotation_new with "[$Hmod $Haddr $Hleaf $Hv $HV $HB $HC $Harg HE HK]");
      [exact Hsize|exact Hbound|exact Hcap|].
    iIntros (rp) "HV HB HC Harg Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_propagation_tu
        (zip_with (fun '(ty, _) p => (ty, p)) [(Tulong, stock_trail_slow_size)] [ps])) =
      (FreeTemps.delete None Tulong ps >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Harg". iFrame "Harg".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists Vvoid. iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    iApply ("HK" with "[] [HV HB HE] HC").
    - iPureIntro. repeat apply ft_nop_seq; first [exact Hft|apply ft_nop_id].
    - unfold E, stock_trail_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR.
      rewrite _at_sep _at_offsetR. iFrame.
  Qed.
End SwapAnnotations.

Section SwapMethod.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_trail_swap (vec arg split source dest split_first : ptr)
      qo qc qa qs qr old_size old_capacity new_size new_capacity qrel qmove qdestroy
      (Before After : mpred) (Q : ptr -> epred) :
    size_of σ Tint = Some 4%N ->
    0 <= old_size <= stock_trail_max_size ->
    0 <= old_capacity <= 9223372036854775807 ->
    0 <= new_size <= 9223372036854775807 ->
    0 <= new_capacity <= 9223372036854775807 ->
    stock_trail_consteval_false ->
    stock_level_memcpy_success dest source (4 * old_size) Before After ->
    let old_cap := source .[ Tint ! old_capacity ] in
    let new_end := dest .[ Tint ! new_size ] in
    let new_cap := dest .[ Tint ! new_capacity ] in
    let E := stock_trail_annotation_extentR vec source qo 1 1 old_size in
    let D := stock_trail_swap_destinationR arg split dest qa qs 1 old_size in
    let H := stock_trail_swap_headerR vec arg split qo qc qa qs qr in
    let V := stock_trail_swap_boundsR stock_trail_swap_vector_slot vec in
    let S := stock_trail_swap_boundsR stock_trail_swap_buffer_slot split in
    let F := stock_trail_swap_buffer_slot split (Some "__first_"%pstring) in
    let Alloc := reference_to (Tnamed stock_trail_allocator_class) (stock_trail_allocator_ptr vec) in
    let Traits := stock_trail_relocate_traitsR qrel qmove qdestroy in
    let OldCap := stock_trail_capacityR vec old_cap qc 1 in
    denoteModule stock_propagation_tu ** stock_trail_annotation_symbols **
    stock_trail_swap_relocate_symbols ** stock_scalar_swap_entry SwapIntPointer **
    valid_ptr dest ** Alloc ** E ** D ** OldCap ** Traits ** Before **
    stock_trail_split_cap_record_ptr split |-> structR stock_trail_split_buffer_cap_class qr$m **
    stock_trail_swap_split_fieldR split new_end "__end_" 1 **
    stock_trail_swap_slotR (stock_trail_swap_buffer_slot split None) new_cap **
    stock_trail_swap_slotR F split_first **
    (Forall rp : ptr, H -* V dest new_end new_cap -* S source source old_cap -*
      stock_trail_swap_slotR F source -* Traits -* After -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_propagation_tu stock_trail_swap_ast [vec; arg] Q.
  Proof.
    intros Hsize Hold Holdcap Hnew Hnewcap Hruntime Hcopy old_cap new_end new_cap E D H V S F Alloc Traits OldCap.
    assert (Hsz : is_Some (size_of σ Tint)) by (rewrite Hsize; eexists; reflexivity).
    assert (Hold' : 0 <= old_size <= 9223372036854775807) by (unfold stock_trail_max_size in Hold; lia).
    iIntros "(#Hmod & #Hannot & #Hrel & #Hswap & #Hdest & #Halloc & HE & HD & HC & HT & HBefore & HR & HSE & HSC & HF & HQ)".
    iApply wp_method_intro. unfold stock_trail_swap_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of type_of].
    iApply (wp_stock_trail_swap_annotate_delete with "[$Hmod $Hannot $HE $HC HD HT HBefore HR HSE HSC HF HQ]");
      [reflexivity|exact Hsz|exact Hold'|exact Holdcap|].
    iIntros (ft Hft) "HE [HC HVc]". iApply Hft. cbn [Kseq].
    iApply (wp_stock_trail_swap_copy_and_publish _ vec arg split source old_cap dest new_end new_cap split_first
      qo qc qa qs qr old_size qrel qmove qdestroy Before After
      with "[$HE $HD $HC $HT $Hdest $Hrel $Hswap $HBefore $HVc $HR $HSE $HSC $HF HQ]");
      [reflexivity|reflexivity|exact Hsize|exact Hold|exact Hruntime|exact Hcopy|].
    iSplitR "HQ"; [iExact "Halloc"|].
    iIntros (cursor) "(HV & HC & HA & HS & HR) (HVb & HVe & HVc) HSbounds HF Hcursor HT HAfter".
    set (NewExtent := stock_trail_annotation_extentR vec dest qo 1 1 new_size).
    set (NewCap := stock_trail_capacityR vec new_cap qc 1).
    iAssert NewExtent with "[HV HVb HVe]" as "HE".
    { unfold NewExtent, new_end, V, stock_trail_swap_slotR, stock_trail_swap_vector_slot,
        stock_trail_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR in *.
      rewrite _at_sep _at_offsetR. iFrame. }
    iAssert NewCap with "[$HC $HVc]" as "HC".
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of type_of].
    iApply (wp_stock_trail_swap_annotate_new with "[$Hmod $Hannot $HE $HC HA HS HR HSbounds HF Hcursor HT HAfter HQ]");
      [reflexivity|exact Hsz|exact Hnew|exact Hnewcap|].
    iIntros (ft' Hft') "HE [HC HVc]". iApply Hft'.
    iApply wp_block_fupd_mono. iApply wp_block_nil.
    rewrite /Kfree /Kfree_inner /= -interp_intro_seq -interp_intro_id -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (unfold stock_trail_swap_slotR; rewrite primR_anyR) in "Hcursor". iFrame "Hcursor".
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. unfold KP. simpl.
    iIntros (rp) "Hret". iNext.
    iEval (unfold NewExtent, stock_trail_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR;
      rewrite _at_sep _at_offsetR) in "HE".
    iDestruct "HE" as "([HV HVb] & HVe)".
    iApply ("HQ" with "[$HV $HC $HA $HS $HR] [$HVb $HVe $HVc] HSbounds HF HT HAfter Hret").
  Qed.
End SwapMethod.

Definition stock_trail_slow_swap :=
  stock_vector_member_call stock_trail_vector_this stock_trail_swap_name Tvoid [stock_trail_split_ref]
    [Evar "__v" stock_trail_split_buffer_type].

Lemma stock_trail_slow_swap_in_tu :
  (match stock_propagation_tu.(symbols) !! stock_trail_slow_name with
   | Some (Omethod m) =>
     match m_body m with Some (UserDefined (Sseq ss)) => nth_error ss 3 | _ => None end
   | _ => None
   end) = Some (Sexpr stock_trail_slow_swap).
Proof. vm_compute. reflexivity. Qed.

Section SlowAppendSwap.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_trail_slow_swap_arg ρ (split : ptr) qs K :
    _local ρ "__v" = split ->
    let S := (split |-> structR stock_trail_split_buffer_class qs$m)%I in
    S ** (Forall arg : ptr, S -* stock_trail_swap_split_argR arg split 1 -* K arg FreeTemps.id)
    |-- call.wp_arg stock_propagation_tu ρ stock_trail_split_ref (Evar "__v" stock_trail_split_buffer_type) K.
  Proof.
    intros Hlocal S. iIntros "[HS HK]". iIntros (arg).
    iApply wp_initialize_intro. cbn [qual_norm]. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_var. rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (structR_reference_to with "HS") as "#Href".
    iSplitR; [iExact "Href"|]. iIntros "HA".
    change (is_trivially_destructible stock_propagation_tu stock_trail_split_ref) with true.
    iApply ("HK" with "HS HA").
  Qed.

  Definition stock_trail_slow_swap_inputR (vec split source dest split_first : ptr)
      qo qc qs qr old_size old_capacity new_size new_capacity qrel qmove qdestroy (Before : mpred) :=
    (denoteModule stock_propagation_tu ** stock_trail_annotation_symbols **
     stock_trail_swap_relocate_symbols ** stock_scalar_swap_entry SwapIntPointer **
     valid_ptr dest ** reference_to (Tnamed stock_trail_allocator_class) (stock_trail_allocator_ptr vec) **
     stock_trail_annotation_extentR vec source qo 1 1 old_size **
     stock_trail_capacityR vec (source .[ Tint ! old_capacity ]) qc 1 **
     stock_trail_relocate_traitsR qrel qmove qdestroy ** Before **
     split |-> structR stock_trail_split_buffer_class qs$m **
     stock_trail_split_cap_record_ptr split |-> structR stock_trail_split_buffer_cap_class qr$m **
     stock_trail_swap_split_fieldR split (dest .[ Tint ! old_size ]) "__begin_" 1 **
     stock_trail_swap_split_fieldR split (dest .[ Tint ! new_size ]) "__end_" 1 **
     stock_trail_swap_slotR (stock_trail_swap_buffer_slot split None) (dest .[ Tint ! new_capacity ]) **
     stock_trail_swap_slotR (stock_trail_swap_buffer_slot split (Some "__first_"%pstring)) split_first)%I.

  Definition stock_trail_slow_swap_resultR (vec split source dest : ptr)
      qo qc qs qr old_capacity new_size new_capacity qrel qmove qdestroy (After : mpred) :=
    (vec |-> structR stock_trail_vector_class qo$m **
     stock_trail_capacity_address vec |-> structR stock_trail_capacity_class qc$m **
     split |-> structR stock_trail_split_buffer_class qs$m **
     stock_trail_split_cap_record_ptr split |-> structR stock_trail_split_buffer_cap_class qr$m **
     stock_trail_swap_boundsR stock_trail_swap_vector_slot vec dest
       (dest .[ Tint ! new_size ]) (dest .[ Tint ! new_capacity ]) **
     stock_trail_swap_boundsR stock_trail_swap_buffer_slot split source source
       (source .[ Tint ! old_capacity ]) **
     stock_trail_swap_slotR (stock_trail_swap_buffer_slot split (Some "__first_"%pstring)) source **
     stock_trail_relocate_traitsR qrel qmove qdestroy ** After)%I.

  Theorem wp_stock_trail_slow_swap ρ (vec split source dest split_first : ptr)
      qo qc qs qr old_size old_capacity new_size new_capacity qrel qmove qdestroy
      (Before After : mpred) K :
    _this ρ = vec -> _local ρ "__v" = split ->
    size_of σ Tint = Some 4%N ->
    0 <= old_size <= stock_trail_max_size ->
    0 <= old_capacity <= 9223372036854775807 ->
    0 <= new_size <= 9223372036854775807 ->
    0 <= new_capacity <= 9223372036854775807 ->
    stock_trail_consteval_false ->
    stock_level_memcpy_success dest source (4 * old_size) Before After ->
    stock_trail_slow_swap_inputR vec split source dest split_first qo qc qs qr
      old_size old_capacity new_size new_capacity qrel qmove qdestroy Before **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -*
      stock_trail_slow_swap_resultR vec split source dest qo qc qs qr
        old_capacity new_size new_capacity qrel qmove qdestroy After -* K Vvoid ft)
    |-- wp_operand stock_propagation_tu ρ stock_trail_slow_swap K.
  Proof.
    intros Hthis Hlocal Hsize Hold Holdcap Hnew Hnewcap Hruntime Hcopy.
    unfold stock_trail_slow_swap_inputR.
    iIntros "((#Hmod & #Hannot & #Hrel & #Hswap & #Hdest & #Halloc & HE & HC & HT & HBefore &
      HS & HSC & HB & HSE & HSP & HF) & HK)".
    set (E := stock_trail_annotation_extentR vec source qo 1 1 old_size).
    iEval (unfold E, stock_trail_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR;
      rewrite _at_sep _at_offsetR) in "HE".
    iDestruct "HE" as "([HV HVb] & HVe)".
    unfold stock_trail_slow_swap, stock_vector_member_call.
    iApply wp_operand_member_call; [reflexivity|]. unfold wp_mcall.
    assert (Hver : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply (wp_this_read_arrow stock_propagation_tu ρ stock_trail_vector_class vec qo false
      with "[$HV HVb HVe HC HT HBefore HS HSC HB HSE HSP HF HK]"); [exact Hthis|].
    iIntros "HV". iIntros (pre post e He).
    destruct pre as [|unused [|extra ?]]; inversion He; subst post e; simpl.
    iApply (wp_stock_trail_slow_swap_arg with "[$HS HV HVb HVe HC HT HBefore HSC HB HSE HSP HF HK]");
      [exact Hlocal|].
    iIntros (arg) "HS HA". unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_propagation_tu stock_trail_swap_name stock_trail_swap_ast
      stock_trail_vector_class Tvoid [stock_trail_split_ref] [vec; arg]
      with "[$Hmod HV HVb HVe HC HT HBefore HS HA HSC HB HSE HSP HF HK]");
      [exact stock_trail_swap_in_tu|reflexivity|eexists; reflexivity|].
    iAssert E with "[HV HVb HVe]" as "HE".
    { unfold E, stock_trail_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR.
      rewrite _at_sep _at_offsetR. iFrame. }
    iApply (wp_stock_trail_swap vec arg split source dest split_first qo qc 1 qs qr
      old_size old_capacity new_size new_capacity qrel qmove qdestroy Before After
      with "[$HE $HA $HS $HB $HC $HT $HBefore $HSC $HSE $HSP $HF HK]");
      [exact Hsize|exact Hold|exact Holdcap|exact Hnew|exact Hnewcap|exact Hruntime|exact Hcopy|].
    iSplitR "HK"; [iExact "Hmod"|].
    iSplitR "HK"; [iExact "Hannot"|].
    iSplitR "HK"; [iExact "Hrel"|].
    iSplitR "HK"; [iExact "Hswap"|].
    iSplitR "HK"; [iExact "Hdest"|].
    iSplitR "HK"; [iExact "Halloc"|].
    iIntros (rp) "(HV & HC & HA & HS & HR) HVec HSbounds HF HT HAfter Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_propagation_tu
        (zip_with (fun '(ty, _) p => (ty, p))
          [(stock_trail_split_ref, Evar "__v" stock_trail_split_buffer_type)] [arg])) =
      (FreeTemps.delete None stock_trail_split_ref arg >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (unfold stock_trail_swap_split_argR; rewrite primR_anyR) in "HA". iFrame "HA".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists Vvoid. iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    iApply ("HK" with "[] [HV HC HS HR HVec HSbounds HF HT HAfter]").
    - iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
    - unfold stock_trail_slow_swap_resultR. iFrame.
  Qed.
End SlowAppendSwap.

Definition stock_trail_slow_return :=
  Sreturn (Some (indexed_buffer_read_on false stock_trail_vector_class Tint "__end_")).
Definition stock_trail_slow_epilogue := [Sexpr stock_trail_slow_swap; stock_trail_slow_return].

Lemma stock_trail_slow_epilogue_in_tu :
  (match stock_propagation_tu.(symbols) !! stock_trail_slow_name with
   | Some (Omethod m) =>
     match m_body m with Some (UserDefined (Sseq ss)) => Some (drop 3 ss) | _ => None end
   | _ => None
   end) = Some stock_trail_slow_epilogue.
Proof. vm_compute. reflexivity. Qed.

Section SlowAppendEpilogue.
  Context `{Σ : cpp_logic} {σ : genv}.

  Lemma wp_stock_trail_slow_return ρ (vec finish : ptr) qo qe (K : Kpred) :
    _this ρ = vec -> get_return_type ρ = stock_trail_int_pointer ->
    let V := (vec |-> structR stock_trail_vector_class qo$m)%I in
    let E := stock_trail_endR vec finish qe in
    V ** E ** (Forall rp : ptr, V -* E -* rp |-> primR stock_trail_int_pointer 1$m (Vptr finish) -* K (ReturnVal rp))
    |-- wp_block stock_propagation_tu ρ [stock_trail_slow_return] K.
  Proof.
    intros Hthis Hret V E. iIntros "(HV & HE & HK)".
    rewrite (wp_block_unfold stock_propagation_tu ρ [stock_trail_slow_return] K).
    iModIntro. iNext. iModIntro.
    unfold stock_trail_slow_return. iApply wp_return. rewrite Hret. iIntros (rp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_vector_endpoint_in stock_propagation_tu stock_trail_vector_class Tint
      ρ vec finish qo qe false "__end_" with "[$HV $HE HK]"); [reflexivity|exact Hthis|].
    iIntros "HV HE Hvalue".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hvalue".
    iApply interp_intro_id. iNext.
    rewrite /Kseq /Kseq_inner /KP /=. iModIntro.
    iApply ("HK" with "HV HE Hvalue").
  Qed.

  (** The value returned by the native slow append is its published end.
      The continuation retains ownership of the temporary split buffer. *)
  Theorem wp_stock_trail_slow_swap_and_return ρ (vec split source dest split_first : ptr)
      qo qc qs qr old_size old_capacity new_size new_capacity qrel qmove qdestroy
      (Before After : mpred) (K : Kpred) :
    _this ρ = vec -> _local ρ "__v" = split -> get_return_type ρ = stock_trail_int_pointer ->
    size_of σ Tint = Some 4%N ->
    0 <= old_size <= stock_trail_max_size ->
    0 <= old_capacity <= 9223372036854775807 ->
    0 <= new_size <= 9223372036854775807 ->
    0 <= new_capacity <= 9223372036854775807 ->
    stock_trail_consteval_false ->
    stock_level_memcpy_success dest source (4 * old_size) Before After ->
    let Published := stock_trail_slow_swap_resultR vec split source dest qo qc qs qr
      old_capacity new_size new_capacity qrel qmove qdestroy After in
    stock_trail_slow_swap_inputR vec split source dest split_first qo qc qs qr
      old_size old_capacity new_size new_capacity qrel qmove qdestroy Before **
    (Forall rp : ptr, Published -*
      rp |-> primR stock_trail_int_pointer 1$m (Vptr (dest .[ Tint ! new_size ])) -* K (ReturnVal rp))
    |-- wp_block stock_propagation_tu ρ stock_trail_slow_epilogue K.
  Proof.
    intros Hthis Hlocal Hret Hsize Hold Hcap Hnew Hnewcap Hruntime Hcopy Published.
    set (Done := (Forall rp : ptr, Published -*
      rp |-> primR stock_trail_int_pointer 1$m (Vptr (dest .[ Tint ! new_size ])) -* K (ReturnVal rp))%I).
    set (Input := stock_trail_slow_swap_inputR vec split source dest split_first qo qc qs qr
      old_size old_capacity new_size new_capacity qrel qmove qdestroy Before).
    iIntros "[HI HD]". unfold stock_trail_slow_epilogue.
    iApply (wp_block_expr_prval_val _ _ _ _ _ Vvoid (Input ** Done)%I (Published ** Done)%I
      with "[$HI $HD]"); [reflexivity|reflexivity| |].
    - intros Ke. iIntros "((HI & HD) & HK)".
      iApply (wp_stock_trail_slow_swap with "[$HI HD HK]");
        [exact Hthis|exact Hlocal|exact Hsize|exact Hold|exact Hcap|exact Hnew|exact Hnewcap|exact Hruntime|exact Hcopy|].
      iIntros (ft Hft) "HP". iApply ("HK" with "[%] [$HP $HD]"). exact Hft.
    - iIntros "[HP HD]".
      iDestruct "HP" as "(HV & HC & HS & HSC & (HB & HE & HCap) & HOld & HFirst & HT & HF)".
      iApply (wp_stock_trail_slow_return with "[$HV $HE HC HS HSC HB HCap HOld HFirst HT HF HD]");
        [exact Hthis|exact Hret|].
      iIntros (rp) "HV HE Hvalue".
      iApply ("HD" with "[$HV $HC $HS $HSC $HB $HE $HCap $HOld $HFirst $HT $HF] Hvalue").
  Qed.
End SlowAppendEpilogue.
