From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockQueueCallerProof
  StockControlVectorProof StockControlTransactionProof StockLevelMoveProof
  StockControlConstructProof StockControlAnnotationProof.

Open Scope Z_scope.

Definition stock_control_append_helper := stock_control_append_call "__emplace_back_assume_capacity" Tvoid.
Definition stock_control_advance_cursor :=
  Sexpr (Epreinc (Evar "__end" stock_level_pointer) stock_level_pointer).

Section PreparedSpareSlot.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_control_new_slotR (slot : ptr) :=
    (slot |-> blockR 16 1$m ** slot |-> alignedR 4)%I.

  Lemma stock_control_raw_slot_ref (slot : ptr) :
    align_of stock_level_type = Some 4%N ->
    stock_control_new_slotR slot |-- reference_to stock_level_type slot.
  Proof.
    intros Halign. unfold stock_control_new_slotR. iIntros "[Hblock Hal]".
    iEval (rewrite blockR_eq /blockR_def _at_sep; cbn [N.to_nat seq big_sepL]) in "Hblock".
    iDestruct "Hblock" as "(_ & Hbyte & _)".
    iEval (rewrite _at_offsetR /= offset_ptr_sub_0 //) in "Hbyte".
    assert (Hbyte : slot |-> anyR Tbyte 1$m |-- (Exists v : val, slot |-> tptstoR Tbyte 1$m v)%I).
    { rewrite -_at_exists. apply _at_mono, anyR_tptstoR_val. done. }
    iDestruct (Hbyte with "Hbyte") as (v) "Hbyte".
    iDestruct (observe (reference_to Tbyte slot) with "Hbyte") as "#Hb".
    iDestruct (reference_to_elim with "Hb") as "(_ & _ & #Hv & #Hs)".
    iApply (reference_to_intro with "Hs").
    rewrite has_type_ptr'. iFrame "Hv".
    iEval (rewrite _at_alignedR) in "Hal". iDestruct "Hal" as %Ha.
    iPureIntro. exists 4%N. split; assumption.
  Qed.

  Local Lemma wp_stock_control_advance_cursor ρ (pend buffer : ptr) index (K : Kpred) :
    _local ρ "__end" = pend -> is_Some (size_of σ stock_level_type) ->
    let Old := buffer .[ stock_level_type ! index ] in
    let Next := buffer .[ stock_level_type ! (index + 1) ] in
    stock_control_cursorR pend Old ** valid_ptr Next **
    (stock_control_cursorR pend Next -* K Normal)
    |-- wp stock_decision_tu ρ stock_control_advance_cursor K.
  Proof.
    intros Hlocal Hsize Old Next. iIntros "(HE & #Hv & HK)".
    iEval (unfold stock_control_cursorR) in "HE".
    iDestruct (observe (has_type (Vptr Old) stock_level_pointer) with "HE") as "#Htype".
    unfold stock_control_advance_cursor. iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of is_bf_glvalue].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_preinc. unfold pre_op.
    iApply wp_lval_var. rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to stock_level_pointer pend) with "HE") as "#Hend".
    iSplitR; [iExact "Hend"|].
    iExists (Vptr Old), (Vptr Next). iSplit.
    - unfold inc_dec_op. cbn [stock_level_pointer is_arithmetic is_pointer].
      iSplitR; [|done]. iRight.
      iApply (eval_ptr_int_add stock_decision_tu int_rank.Iint Signed Old Next 1 stock_level_type);
        [exact Hsize| |].
      { unfold Old, Next. rewrite o_sub_sub. reflexivity. }
      iFrame "Htype Hv".
      rewrite (has_type_nonptr (Vint 1) Tint) //. iPureIntro. apply int_bound_has_type, int_bound_1.
    - iFrame "HE". iIntros "HE". iApply (ft_nop_id stock_decision_tu).
      iApply ("HK" with "HE").
  Qed.

  Local Lemma wp_stock_control_append_helper ρ (vec arg buffer src : ptr)
      qo qc qb qcap qarg q index cap literal trail count min_trail (K : Kpred) :
    _this ρ = vec -> _local ρ "__args" = arg ->
    size_of σ stock_level_type = Some 16%N -> align_of stock_level_type = Some 4%N ->
    (0 <= index < cap /\ cap <= 9223372036854775807) ->
    let Slot := buffer .[ stock_level_type ! index ] in
    let Next := buffer .[ stock_level_type ! (index + 1) ] in
    let V := (vec |-> structR stock_control_vector_class qo$m)%I in
    let F := stock_control_construct_frameR vec arg src qc qarg q literal trail count min_trail in
    let H := stock_control_annotation_headerR vec buffer qb qcap index cap in
    Slot <> nullptr ->
    V ** stock_control_endR vec Slot 1 ** F ** H ** stock_control_new_slotR Slot **
    (Forall object : ptr, V -* stock_control_endR vec Next 1 -* F -* H -*
      stock_level_constructedR Slot object literal trail count min_trail -* K Normal)
    |-- wp stock_decision_tu ρ (Sexpr stock_control_append_helper) K.
  Proof.
    intros Hthis Harg Hsize Halign Hbounds Slot Next V F H Hnonnull.
    iIntros "(HV & HE & (#Hsymbols & HC & #Halloc & HA & HS) & HH & (Hblock & Halign) & HK)".
    iDestruct "Hsymbols" as "(#Hmod & #Htraits & #Haddr & #Hforward)".
    unfold stock_control_append_helper, stock_control_append_call. iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of type_of].
    iApply wp_operand_member_call; [reflexivity|]. unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    unfold stock_control_this.
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_control_vector_class vec qo false
      with "[$HV HE HC HA HS HH Hblock Halign HK]"); [exact Hthis|].
    iIntros "HV". iIntros (pre post e Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post e; simpl.
    iIntros (pa). iApply wp_initialize_intro. cbn [qual_norm].
    iApply wp_glval_xval; [reflexivity|].
    iApply (wp_stock_level_forward with "[$Hmod $Hforward $HA HV HE HC HS HH Hblock Halign HK]"); [exact Harg|].
    iIntros (ft Hft) "HA Hpa". unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_decision_tu stock_control_tx_helper_name stock_control_tx_helper_ast
      stock_control_vector_class Tvoid [stock_level_move_ref] [vec; pa]
      with "[$Hmod HV HE HC HA HS HH Hblock Halign Hpa HK]");
      [exact stock_control_tx_helper_in_tu|reflexivity|eexists; reflexivity|].
    iApply (wp_stock_control_append_prepared vec pa buffer src qo qc qb qcap 1 q index cap
      literal trail count min_trail with "[$HV $HE $HH $Hblock $Halign HC HS Hpa HA HK]");
      [exact Hsize|exact Halign|exact Hbounds|exact Hnonnull|].
    iSplitL "HC HS Hpa".
    { unfold stock_control_construct_frameR, stock_control_construct_symbols. iFrame "#∗". }
    iIntros (object rp) "HV HE (_ & HC & _ & Hpa & HS) HH HD Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_decision_tu
        (zip_with (fun '(ty, _) p => (ty, p)) [(stock_level_move_ref, stock_control_forward)] [pa])) =
      (FreeTemps.delete None stock_level_move_ref pa >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (rewrite primR_anyR) in "Hpa". iFrame "Hpa". iApply interp_intro_id.
    rewrite operand_receive.unlock. iExists Vvoid.
    iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    change (is_trivially_destructible stock_decision_tu (Trv_ref (Tnamed stock_level_class))) with true.
    iApply (ft_nop_seq _ _ _ (ft_nop_seq _ _ _ (ft_nop_id stock_decision_tu) Hft)
      (ft_nop_id stock_decision_tu)).
    iApply ("HK" with "HV HE [HC HA HS] HH HD").
    unfold F, stock_control_construct_frameR, stock_control_construct_symbols. iFrame "#∗".
  Qed.
End PreparedSpareSlot.

Section SpareAppend.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_control_append_spare_branch ρ (vec pend arg buffer src : ptr)
      qo qc qb qcap qarg q index cap literal trail count min_trail (K : Kpred) :
    _this ρ = vec -> _local ρ "__args" = arg -> _local ρ "__end" = pend ->
    size_of σ stock_level_type = Some 16%N -> align_of stock_level_type = Some 4%N ->
    (0 <= index < cap /\ cap <= 9223372036854775807) ->
    let Slot := buffer .[ stock_level_type ! index ] in
    let Next := buffer .[ stock_level_type ! (index + 1) ] in
    let V := (vec |-> structR stock_control_vector_class qo$m)%I in
    let F := stock_control_construct_frameR vec arg src qc qarg q literal trail count min_trail in
    let H := stock_control_annotation_headerR vec buffer qb qcap index cap in
    Slot <> nullptr ->
    V ** stock_control_endR vec Slot 1 ** F ** H ** stock_control_new_slotR Slot **
    stock_control_cursorR pend Slot **
    (Forall object : ptr, V -* stock_control_endR vec Next 1 -* F -* H -*
      stock_level_constructedR Slot object literal trail count min_trail -*
      stock_control_cursorR pend Next -* reference_to stock_level_type Slot -* K Normal)
    |-- wp stock_decision_tu ρ stock_control_append_in_place K.
  Proof.
    intros Hthis Harg Hend Hsize Halign Hbounds Slot Next V F H Hnonnull.
    iIntros "(HV & HE & HF & HH & Hraw & Hcursor & HK)".
    assert (Href : Observe (reference_to stock_level_type Slot) (stock_control_new_slotR Slot)).
    { eapply observe_intro_persistent; [typeclasses eauto|].
      apply stock_control_raw_slot_ref, Halign. }
    iDestruct (observe (reference_to stock_level_type Slot) with "Hraw") as "#Hslot".
    iDestruct "HH" as "(HB & HC & #Hleaf & #Hnext)".
    iAssert H with "[$HB $HC $Hleaf $Hnext]" as "HH".
    unfold stock_control_append_in_place. fold stock_control_append_helper stock_control_advance_cursor.
    iApply wp_seq.
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro.
    iApply (wp_stock_control_append_helper with "[$HV $HE $HF $HH $Hraw Hcursor HK]");
      [exact Hthis|exact Harg|exact Hsize|exact Halign|exact Hbounds|exact Hnonnull|].
    iIntros (object) "HV HE HF HH HD". cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono.
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro.
    iApply (wp_stock_control_advance_cursor _ pend buffer index with "[$Hcursor $Hnext HV HE HF HH HD HK]");
      [exact Hend|rewrite Hsize; eexists; reflexivity|].
    iIntros "Hcursor". cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono. iApply wp_block_nil.
    iApply ("HK" with "HV HE HF HH HD Hcursor Hslot").
  Qed.

  Local Lemma stock_control_spare_compare (buffer : ptr) (address : N) (index cap : Z) :
    size_of σ stock_level_type = Some 16%N ->
    ptr_vaddr buffer = Some address -> index < cap ->
    let Slot := buffer .[ stock_level_type ! index ] in
    let Cap := buffer .[ stock_level_type ! cap ] in
    valid_ptr Slot ** valid_ptr Cap |-- ptr_ord_comparable Slot Cap N.ltb true.
  Proof.
    intros Hsize Hbase Hlt Slot Cap. iIntros "[#Hs #Hc]".
    iDestruct (offset_pinned_ptr_pure (p:=buffer) (o:=o_sub σ stock_level_type index)
      (eval_o_sub' 16 Hsize) Hbase with "Hs") as %[Hs Hslot].
    iDestruct (offset_pinned_ptr_pure (p:=buffer) (o:=o_sub σ stock_level_type cap)
      (eval_o_sub' 16 Hsize) Hbase with "Hc") as %[Hc Hcap].
    iApply (ptr_ord_comparable_off_off _ _ buffer); [reflexivity|reflexivity| |iFrame "#"].
    intros va vb Hva Hvb. unfold Slot, Cap in Hva, Hvb.
    rewrite Hslot in Hva. rewrite Hcap in Hvb. injection Hva as <-. injection Hvb as <-.
    apply N.ltb_lt, Z2N.inj_lt; lia.
  Qed.

  (** The native emplace_back spare-capacity path, including the final
      write to the vector end and the returned reference to the new slot. *)
  Theorem wp_stock_control_emplace_spare (vec arg buffer src : ptr) (address : N)
      qo qc qb qcap qarg q index cap literal trail count min_trail (Q : ptr -> epred) :
    size_of σ stock_level_type = Some 16%N -> align_of stock_level_type = Some 4%N ->
    (0 <= index < cap /\ cap <= 9223372036854775807) ->
    let Slot := buffer .[ stock_level_type ! index ] in
    let Next := buffer .[ stock_level_type ! (index + 1) ] in
    let Cap := buffer .[ stock_level_type ! cap ] in
    let V := (vec |-> structR stock_control_vector_class qo$m)%I in
    let F := stock_control_construct_frameR vec arg src qc qarg q literal trail count min_trail in
    let H := stock_control_annotation_headerR vec buffer qb qcap index cap in
    Slot <> nullptr ->
    ptr_vaddr buffer = Some address ->
    V ** stock_control_endR vec Slot 1 ** F ** H ** stock_control_new_slotR Slot **
    (Forall (object rp : ptr), V -* stock_control_endR vec Next 1 -* F -* H -*
      stock_level_constructedR Slot object literal trail count min_trail -*
      rp |-> primR (Tref stock_level_type) 1$m (Vref Slot) -* Q rp)
    |-- wp_method stock_decision_tu stock_control_emplace_ast [vec; arg] Q.
  Proof.
    intros Hsize Halign Hbounds Slot Next Cap V F H Hnonnull Hbase.
    set (Before := (stock_control_construct_symbols **
      reference_to (Tnamed stock_level_allocator_class) (stock_control_allocator_ptr vec) **
      arg |-> primR stock_level_reference qarg$m (Vref src) **
      stock_level_moveR src q literal trail count min_trail **
      stock_control_beginR vec buffer qb **
      reference_to stock_level_annotation_leaf_type (_global stock_level_annotation_leaf_name) **
      valid_ptr Next ** stock_control_new_slotR Slot)%I).
    set (After slot := ([| slot = Slot |] ** F ** H **
      (Exists object : ptr, stock_level_constructedR Slot object literal trail count min_trail))%I).
    iIntros "(HV & HE & HF & (HB & HCend & #Hleaf & #Hnext) & Hraw & HQ)".
    iEval (unfold stock_control_endR) in "HE".
    iDestruct (observe (has_type (Vptr Slot) stock_level_pointer) with "HE") as "#Hslot".
    iDestruct (observe (has_type (Vptr Cap) stock_level_pointer) with "HCend") as "#Hcap".
    iDestruct (has_type_ptr_valid with "Hslot") as "#Hvs".
    iDestruct (has_type_ptr_valid with "Hcap") as "#Hvc".
    iAssert (ptr_ord_comparable Slot Cap N.ltb true) with "[]" as "#Hcmp".
    { iApply (stock_control_spare_compare buffer address index cap with "[$Hvs $Hvc]");
        [exact Hsize|exact Hbase|lia]. }
    iDestruct "HF" as "(#Hsymbols & HC & #Halloc & HA & HS)".
    iAssert (stock_control_capacityR vec Cap qc qcap) with "[$HC $HCend]" as "HC".
    iApply (wp_stock_control_emplace vec arg Slot Cap qo qc qcap true Before After Q
      with "[$Hcmp $HV $HC $HE HA HS HB Hraw HQ]");
      [rewrite Hsize; eexists; reflexivity| |].
    - intros ρ pend K Hthis Harg Hend.
      iIntros "(HV & (HC & HCend) & HE & Hcursor & (#Hsymbols & #Halloc & HA & HS &
        HB & #Hleaf & #Hnext & Hraw) & HK)".
      iApply (wp_stock_control_append_spare_branch ρ vec pend arg buffer src qo qc qb qcap qarg q
        index cap literal trail count min_trail K with "[$HV $HE $Hraw $Hcursor HC HCend HA HS HB HK]");
        [exact Hthis|exact Harg|exact Hend|exact Hsize|exact Halign|exact Hbounds|exact Hnonnull|].
      iSplitL "HC HA HS".
      { unfold F, stock_control_construct_frameR. iFrame "#∗". }
      iSplitL "HB HCend".
      { unfold H, stock_control_annotation_headerR. iFrame "#∗". }
      iIntros (object) "HV HE HF HH HD Hcursor #Hslot".
      iApply "HK". iExists buffer, Next, index.
      iFrame "HV HE Hcursor Hslot".
      unfold After. iFrame "HF HH". iSplitR; [done|]. iExists object. iExact "HD".
    - iSplitL "HA HS HB Hraw".
      { unfold Before. iFrame "#∗". }
      iIntros (slot endptr rp Heq) "HV HE (%Hslot & HF & HH & (%object & HD)) HR".
      subst slot. rewrite /Slot o_sub_sub in Heq. subst endptr.
      iApply ("HQ" with "HV HE HF HH HD HR").
  Qed.
End SpareAppend.
