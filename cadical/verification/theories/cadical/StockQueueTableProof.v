From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.iris.extra.bi Require Import big_op.
From skylabs.lang.cpp Require Import logic notations.
From CaDiCaLVerif.ast Require Import cadical_core_cpp.
From CaDiCaLVerif.cadical Require Import BrickTac QueueProof StockQueueLinkProof StockQueueSearchProof.
From CaDiCaLVerif.spec Require Import QueueModel StockQueueOrder.

Open Scope Z_scope.

Section LinkTable.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition queue_table_cellR (buffer : ptr) (index : nat) (link : QueueModel.LinkState) : mpred :=
    buffer .[ link_type ! Z.of_nat index ] |-> type_ptrR link_type **
    buffer .[ link_type ! Z.of_nat index ] |-> queue_linkR link.

  (** A table whose listed slots have been separated for a native update.
      The offsets of the remaining cells stay tied to the original indices. *)
  Definition queue_table_exceptR (buffer : ptr) (table : list QueueModel.LinkState)
      (removed : list nat) : mpred :=
    buffer .[ link_type ! Z.of_nat (length table) ] |-> validR **
    [| is_Some (size_of σ link_type) |] **
    ([∗ list] index ↦ link ∈ table,
      if decide (index ∈ removed) then emp else queue_table_cellR buffer index link).

  Lemma queue_table_full (buffer : ptr) table :
    buffer |-> arrayR link_type queue_linkR table -|- queue_table_exceptR buffer table [].
  Proof.
    unfold queue_table_exceptR, queue_table_cellR.
    rewrite arrayR_eq /arrayR_def arrR_eq /arrR_def length_fmap.
    rewrite !_at_sep _at_offsetR _at_only_provable _at_big_sepL big_sepL_fmap.
    do 2 f_equiv. apply big_sepL_proper.
    intros index link _. try (rewrite decide_False; [|set_solver]).
    by rewrite _at_offsetR _at_sep.
  Qed.

  Local Lemma queue_table_remove_cellR buffer (table : list QueueModel.LinkState) removed index value :
    table !! index = Some value ->
    index ∉ removed ->
    ([∗ list] j ↦ link ∈ table,
      if decide (j ∈ removed) then emp else queue_table_cellR buffer j link) -|-
      queue_table_cellR buffer index value **
      ([∗ list] j ↦ link ∈ table,
        if decide (j ∈ index :: removed) then emp else queue_table_cellR buffer j link).
  Proof.
    intros Hlookup Hnew.
    rewrite (big_sepL_delete _ _ _ _ Hlookup) decide_False //.
    f_equiv. apply big_sepL_proper.
    intros j link _.
    destruct (decide (j = index)), (decide (j ∈ removed)), (decide (j ∈ index :: removed));
      try reflexivity; exfalso; set_solver.
  Qed.

  Lemma queue_table_take_cell buffer table removed index value :
    table !! index = Some value ->
    index ∉ removed ->
    queue_table_exceptR buffer table removed |--
    queue_table_cellR buffer index value ** queue_table_exceptR buffer table (index :: removed).
  Proof.
    intros Hlookup Hnew. unfold queue_table_exceptR.
    rewrite (queue_table_remove_cellR buffer table removed index value Hlookup Hnew).
    iIntros "(Hend & Hsize & Hcell & Htable)". iFrame.
  Qed.

  Lemma queue_table_put_cell buffer table removed index old value :
    table !! index = Some old ->
    index ∉ removed ->
    queue_table_cellR buffer index value ** queue_table_exceptR buffer table (index :: removed) |--
    queue_table_exceptR buffer (<[index := value]> table) removed.
  Proof.
    intros Hlookup Hnew.
    assert (Hupdated : <[index := value]> table !! index = Some value)
      by (apply list_lookup_insert_eq; eapply lookup_lt_Some; exact Hlookup).
    unfold queue_table_exceptR. rewrite length_insert.
    rewrite (queue_table_remove_cellR buffer (<[index := value]> table) removed index value Hupdated Hnew).
    iIntros "(Hcell & Hend & Hsize & Htable)". iFrame.
    iApply (big_sepL_gen_mono with "Htable"); [now rewrite length_insert|].
    intros j before after Hbefore Hafter.
    destruct (decide (j ∈ index :: removed)) as [Hskip|Hkeep]; [done|].
    assert (Hdifferent : j <> index) by set_solver.
    rewrite list_lookup_insert_ne in Hafter; [|congruence].
    replace after with before by congruence. done.
  Qed.

  Local Lemma queue_table_take_cell_Z (buffer : ptr) table removed index link :
    0 <= index ->
    table !! Z.to_nat index = Some link ->
    Z.to_nat index ∉ removed ->
    queue_table_exceptR buffer table removed |--
    buffer .[ link_type ! index ] |-> type_ptrR link_type **
    buffer .[ link_type ! index ] |-> queue_linkR link **
    queue_table_exceptR buffer table (Z.to_nat index :: removed).
  Proof.
    intros Hpos Hlookup Hnew. iIntros "Htable".
    iDestruct (queue_table_take_cell _ _ _ _ _ Hlookup Hnew with "Htable") as "[Hcell Htable]".
    iEval (unfold queue_table_cellR; rewrite Z2Nat.id //) in "Hcell". iFrame.
  Qed.

  Local Lemma queue_table_put_cell_Z (buffer : ptr) table removed index old value :
    0 <= index ->
    table !! Z.to_nat index = Some old ->
    Z.to_nat index ∉ removed ->
    buffer .[ link_type ! index ] |-> type_ptrR link_type **
    buffer .[ link_type ! index ] |-> queue_linkR value **
    queue_table_exceptR buffer table (Z.to_nat index :: removed) |--
    queue_table_exceptR buffer (<[Z.to_nat index := value]> table) removed.
  Proof.
    intros Hpos Hlookup Hnew.
    iIntros "(Htype & Hcell & Htable)".
    iApply (queue_table_put_cell _ _ _ _ _ _ Hlookup Hnew with "[Htype Hcell $Htable]").
    unfold queue_table_cellR. rewrite Z2Nat.id //. iFrame.
  Qed.

  Definition enqueue_table (state : QueueModel.QueueState) (table : list QueueModel.LinkState)
      (index : Z) (tail : QueueModel.LinkState) :=
    let last := QueueModel.q_last state in
    <[Z.to_nat index := QueueModel.mkLink last 0]>
      (if Z.eqb last 0 then table
       else <[Z.to_nat last := QueueModel.mkLink (QueueModel.lk_prev tail) index]> table).

  Definition queue_table_lookup (table : list QueueModel.LinkState) (index : Z) : QueueModel.LinkState :=
    default (QueueModel.mkLink 0 0) (table !! Z.to_nat index).

  Lemma enqueue_table_matches_model state table index node tail v :
    0 <= index ->
    0 <= QueueModel.q_last state ->
    0 <= v ->
    table !! Z.to_nat index = Some node ->
    (QueueModel.q_last state <> 0 -> index <> QueueModel.q_last state) ->
    (QueueModel.q_last state <> 0 -> table !! Z.to_nat (QueueModel.q_last state) = Some tail) ->
    queue_table_lookup (enqueue_table state table index tail) v =
    QueueModel.enqueue_links state (queue_table_lookup table) index v.
  Proof.
    intros Hindex Hlast Hv Hnode Hdistinct Htail.
    unfold enqueue_table, QueueModel.enqueue_links, QueueModel.upd_link.
    set (last := QueueModel.q_last state) in *.
    destruct (Z.eqb_spec last 0) as [Hzero|Hnonzero].
    - unfold queue_table_lookup.
      destruct (Z.eqb_spec v index) as [->|Hneq].
      + rewrite list_lookup_insert_eq; [reflexivity|eapply lookup_lt_Some; exact Hnode].
      + rewrite list_lookup_insert_ne; [reflexivity|lia].
    - assert (Hdifferent : index <> last) by now apply Hdistinct.
      pose proof (Htail Hnonzero) as Hlookup.
      unfold queue_table_lookup.
      destruct (Z.eqb_spec v last) as [->|Hneq_tail].
      + rewrite list_lookup_insert_ne; [|lia].
        rewrite list_lookup_insert_eq; [|eapply lookup_lt_Some; exact Hlookup].
        now rewrite Hlookup.
      + destruct (Z.eqb_spec v index) as [->|Hneq_index].
        * rewrite list_lookup_insert_eq; [reflexivity|].
          rewrite length_insert. eapply lookup_lt_Some. exact Hnode.
        * rewrite !list_lookup_insert_ne; [reflexivity|lia|lia].
  Qed.

  (** The touched-cell contract lifted to the entire vector. No other
      index, the vector's buffer identity, or the vector layout changes. *)
  Theorem wp_stock_queue_enqueue_table (queue links vec buffer pi : ptr) (qs qf : Qp)
      (state : QueueModel.QueueState) (table : list QueueModel.LinkState)
      (node tail : QueueModel.LinkState) (index : Z) (Q : ptr -> epred) :
    0 <= index -> int_bound index ->
    0 <= QueueModel.q_last state -> int_bound (QueueModel.q_last state) ->
    (QueueModel.q_last state <> 0 -> index <> QueueModel.q_last state) ->
    table !! Z.to_nat index = Some node ->
    (QueueModel.q_last state <> 0 -> table !! Z.to_nat (QueueModel.q_last state) = Some tail) ->
    queue |-> cadical_queueR 1 state **
    buffer |-> arrayR link_type queue_linkR table **
    enqueue_argsR links vec buffer pi qs qf index **
    (Forall rp : ptr,
      queue |-> cadical_queueR 1 (QueueModel.enqueue_queue state index) -*
      buffer |-> arrayR link_type queue_linkR (enqueue_table state table index tail) -*
      enqueue_argsR links vec buffer pi qs qf index -*
      rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method cadical_core_cpp.source queue_enqueue_ast [queue; links; pi] Q.
  Proof.
    intros Hindex Hibound Hlast Hlbound Hdistinct Hlookup Htail_lookup.
    iIntros "(Hqueue & Htable & Hargs & HQ)".
    iEval (rewrite queue_table_full) in "Htable".
    iDestruct (queue_table_take_cell_Z _ _ [] _ _ Hindex Hlookup ltac:(set_solver) with "Htable")
      as "(Htype & Hnode & Htable)".
    set (last := QueueModel.q_last state) in *.
    destruct (Z.eqb_spec last 0) as [Hzero|Hnonzero].
    - iApply (wp_stock_queue_enqueue queue links vec buffer pi qs qf state node index 0 Q
        with "[$Hqueue $Hnode $Hargs Htype Htable HQ]");
        [exact Hindex|exact Hibound|exact Hlast|exact Hlbound|].
      iSplitR "Htype Htable HQ". { unfold enqueue_tailR. rewrite -/last Hzero. done. }
      iIntros (rp) "Hqueue Hnode _ Hargs Hrp".
      iDestruct (queue_table_put_cell_Z _ _ [] _ _ _ Hindex Hlookup ltac:(set_solver)
        with "[$Htype $Hnode $Htable]") as "Htable".
      iApply ("HQ" with "Hqueue [Htable] Hargs Hrp").
      unfold enqueue_table. rewrite queue_table_full -/last Hzero. iExact "Htable".
    - assert (Hd : Z.to_nat last <> Z.to_nat index).
      { apply Hdistinct in Hnonzero as Hneq. lia. }
      pose proof (Htail_lookup Hnonzero) as Htail_lookup'.
      iDestruct (queue_table_take_cell_Z _ _ [Z.to_nat index] _ _ Hlast Htail_lookup'
        ltac:(set_solver) with "Htable") as "(Htailtype & Htail & Htable)".
      iEval (unfold queue_linkR; rewrite !_at_sep !_at_offsetR) in "Htail".
      iDestruct "Htail" as "(Htailstruct & Htailprev & Htailnext)".
      iApply (wp_stock_queue_enqueue queue links vec buffer pi qs qf state node index (QueueModel.lk_next tail) Q
        with "[$Hqueue $Hnode $Hargs Htype Htailtype Htailstruct Htailprev Htailnext Htable HQ]");
        [exact Hindex|exact Hibound|exact Hlast|exact Hlbound|].
      iSplitL "Htailstruct Htailnext".
      { unfold enqueue_tailR. rewrite -/last (proj2 (Z.eqb_neq _ _) Hnonzero). iFrame. }
      iIntros (rp) "Hqueue Hnode Htail Hargs Hrp".
      iEval (unfold enqueue_tailR; rewrite -/last (proj2 (Z.eqb_neq _ _) Hnonzero)) in "Htail".
      iDestruct "Htail" as "[Htailstruct Htailnext]".
      set (updated_tail := QueueModel.mkLink (QueueModel.lk_prev tail) index).
      iAssert (buffer .[ link_type ! last ] |-> queue_linkR updated_tail)%I
        with "[Htailstruct Htailprev Htailnext]" as "Htail".
      { unfold updated_tail, queue_linkR. rewrite !_at_sep !_at_offsetR. simpl. iFrame. }
      iDestruct (queue_table_put_cell_Z _ _ [Z.to_nat index] _ _ _ Hlast Htail_lookup'
        ltac:(set_solver) with "[$Htailtype $Htail $Htable]") as "Htable".
      assert (Hlookup' : <[Z.to_nat last := updated_tail]> table !! Z.to_nat index = Some node)
        by (rewrite list_lookup_insert_ne; [exact Hlookup|congruence]).
      iDestruct (queue_table_put_cell_Z _ _ [] _ _ _ Hindex Hlookup' ltac:(set_solver)
        with "[$Htype $Hnode $Htable]") as "Htable".
      iApply ("HQ" with "Hqueue [Htable] Hargs Hrp").
      unfold enqueue_table. rewrite queue_table_full -/last (proj2 (Z.eqb_neq _ _) Hnonzero).
      iExact "Htable".
  Qed.

  Definition queue_table_remove_if (index : Z) (removed : list nat) : list nat :=
    if Z.eqb index 0 then removed else Z.to_nat index :: removed.

  Definition queue_table_store_if (index : Z) link (table : list QueueModel.LinkState) :=
    if Z.eqb index 0 then table else <[Z.to_nat index := link]> table.

  Local Definition queue_table_cell_if (buffer : ptr) (index : Z) (link : QueueModel.LinkState) : mpred :=
    if Z.eqb index 0 then emp%I else
      buffer .[ link_type ! index ] |-> type_ptrR link_type **
      buffer .[ link_type ! index ] |-> queue_linkR link.

  Local Lemma queue_table_take_if buffer table removed index link :
    0 <= index ->
    (index <> 0 -> table !! Z.to_nat index = Some link) ->
    (index <> 0 -> Z.to_nat index ∉ removed) ->
    queue_table_exceptR buffer table removed |--
    queue_table_cell_if buffer index link **
    queue_table_exceptR buffer table (queue_table_remove_if index removed).
  Proof.
    intros Hpos Hlookup Hnew. unfold queue_table_cell_if, queue_table_remove_if.
    destruct (Z.eqb_spec index 0) as [->|Hnonzero].
    - by rewrite left_id.
    - iIntros "Htable".
      iDestruct (queue_table_take_cell_Z _ _ _ _ _ Hpos (Hlookup Hnonzero) (Hnew Hnonzero)
        with "Htable") as "(Htype & Hcell & Htable)". iFrame.
  Qed.

  Local Lemma queue_table_put_if buffer table removed index old link :
    0 <= index ->
    (index <> 0 -> table !! Z.to_nat index = Some old) ->
    (index <> 0 -> Z.to_nat index ∉ removed) ->
    queue_table_cell_if buffer index link **
    queue_table_exceptR buffer table (queue_table_remove_if index removed) |--
    queue_table_exceptR buffer (queue_table_store_if index link table) removed.
  Proof.
    intros Hpos Hlookup Hnew. unfold queue_table_cell_if, queue_table_remove_if, queue_table_store_if.
    destruct (Z.eqb_spec index 0) as [->|Hnonzero].
    - by rewrite left_id.
    - iIntros "((Htype & Hcell) & Htable)".
      iApply (queue_table_put_cell_Z _ _ _ _ old _ Hpos (Hlookup Hnonzero) (Hnew Hnonzero)
        with "[$Htype $Hcell $Htable]").
  Qed.

  Lemma lookup_store_if_other table changed value index :
    0 <= changed -> 0 <= index -> changed <> index ->
    queue_table_store_if changed value table !! Z.to_nat index = table !! Z.to_nat index.
  Proof.
    intros Hchanged Hindex Hneq. unfold queue_table_store_if.
    destruct (changed =? 0)%Z; [reflexivity|]. apply list_lookup_insert_ne. lia.
  Qed.

  Local Definition neighbour_member (write_prev : bool) : ident :=
    if write_prev then "prev"%pstring else "next"%pstring.
  Local Definition neighbour_value (write_prev : bool) (link : QueueModel.LinkState) :=
    if write_prev then QueueModel.lk_prev link else QueueModel.lk_next link.
  Local Definition neighbour_after (write_prev : bool) (link : QueueModel.LinkState) (value : Z) :=
    if write_prev then QueueModel.mkLink value (QueueModel.lk_next link)
    else QueueModel.mkLink (QueueModel.lk_prev link) value.

  Local Lemma queue_table_neighbor_access buffer position link value write_prev :
    queue_table_cell_if buffer position link |--
    dequeue_neighborR buffer (neighbour_member write_prev) position (neighbour_value write_prev link) **
    (dequeue_neighborR buffer (neighbour_member write_prev) position value -*
      queue_table_cell_if buffer position (neighbour_after write_prev link value)).
  Proof.
    unfold queue_table_cell_if, dequeue_neighborR.
    destruct (position =? 0)%Z; [iIntros "_"; iSplit; done|].
    unfold queue_linkR. rewrite !_at_sep !_at_offsetR.
    iIntros "(Htype & Hstruct & Hprev & Hnext)".
    destruct write_prev; cbn [neighbour_member neighbour_value neighbour_after];
      [iFrame "Hstruct Hprev"; iIntros "[Hstruct Hprev]"
      |iFrame "Hstruct Hnext"; iIntros "[Hstruct Hnext]"];
      simpl; iFrame.
  Qed.

  Definition dequeue_table (table : list QueueModel.LinkState) (node older newer : QueueModel.LinkState) :=
    queue_table_store_if (QueueModel.lk_prev node) (neighbour_after false older (QueueModel.lk_next node))
      (queue_table_store_if (QueueModel.lk_next node) (neighbour_after true newer (QueueModel.lk_prev node)) table).

  Theorem wp_stock_queue_dequeue_table (queue links vec buffer pi : ptr) (qs qf : Qp)
      (state : QueueModel.QueueState) (table : list QueueModel.LinkState)
      (node older newer : QueueModel.LinkState) (index : Z) (Q : ptr -> epred) :
    let prev := QueueModel.lk_prev node in
    let next := QueueModel.lk_next node in
    0 < index -> int_bound index ->
    0 <= prev -> int_bound prev ->
    0 <= next -> int_bound next ->
    prev <> index -> next <> index ->
    (prev <> 0 -> next <> 0 -> prev <> next) ->
    table !! Z.to_nat index = Some node ->
    (prev <> 0 -> table !! Z.to_nat prev = Some older) ->
    (next <> 0 -> table !! Z.to_nat next = Some newer) ->
    queue |-> cadical_queueR 1 state **
    buffer |-> arrayR link_type queue_linkR table **
    enqueue_argsR links vec buffer pi qs qf index **
    (Forall rp : ptr,
      queue |-> cadical_queueR 1 (dequeue_queue state node) -*
      buffer |-> arrayR link_type queue_linkR (dequeue_table table node older newer) -*
      enqueue_argsR links vec buffer pi qs qf index -*
      rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method cadical_core_cpp.source queue_dequeue_ast [queue; links; pi] Q.
  Proof.
    cbn zeta. set (prev := QueueModel.lk_prev node). set (next := QueueModel.lk_next node).
    intros Hindex Hibound Hprev Hprevbound Hnext Hnextbound Hpi Hni Hpn Hlookup Holder Hnewer.
    assert (Hig : 0 <= index) by lia.
    assert (Hpi' : Z.to_nat prev <> Z.to_nat index) by lia.
    assert (Hni' : Z.to_nat next <> Z.to_nat index) by lia.
    set (missing := [Z.to_nat index]).
    assert (Hprev_absent : prev <> 0 -> Z.to_nat prev ∉ missing) by (unfold missing; set_solver).
    assert (Hnext_absent : next <> 0 -> Z.to_nat next ∉ queue_table_remove_if prev missing).
    { intros Hnonzero. unfold queue_table_remove_if, missing.
      destruct (Z.eqb_spec prev 0) as [->|Hprev_nz]; [set_solver|].
      assert (Z.to_nat prev <> Z.to_nat next) by (specialize (Hpn Hprev_nz Hnonzero); lia).
      set_solver. }
    iIntros "(Hqueue & Htable & Hargs & HQ)".
    iEval (rewrite queue_table_full) in "Htable".
    iDestruct (queue_table_take_cell_Z _ _ [] _ _ Hig Hlookup ltac:(set_solver) with "Htable")
      as "(Htype & Hnode & Htable)".
    iDestruct (queue_table_take_if _ _ missing prev _ Hprev Holder Hprev_absent with "Htable")
      as "[Holder Htable]".
    iDestruct (queue_table_take_if _ _ _ next _ Hnext Hnewer Hnext_absent with "Htable")
      as "[Hnewer Htable]".
    iDestruct (queue_table_neighbor_access _ _ _ next false with "Holder") as "[Holder Hclose_old]".
    iDestruct (queue_table_neighbor_access _ _ _ prev true with "Hnewer") as "[Hnewer Hclose_new]".
    iApply (wp_stock_queue_dequeue queue links vec buffer pi qs qf state node index
        (QueueModel.lk_next older) (QueueModel.lk_prev newer) Q
      with "[$Hqueue $Hnode $Holder $Hnewer $Hargs Htype Hclose_old Hclose_new Htable HQ]");
      [exact Hig|exact Hibound|exact Hprev|exact Hprevbound|exact Hnext|exact Hnextbound|].
    iIntros (rp) "Hqueue Hnode Holder Hnewer Hargs Hrp".
    iDestruct ("Hclose_new" with "Hnewer") as "Hnew".
    iDestruct ("Hclose_old" with "Holder") as "Hold".
    set (updated_newer := queue_table_store_if next (neighbour_after true newer prev) table).
    iDestruct (queue_table_put_if _ _ (queue_table_remove_if prev missing) next _ _
      Hnext Hnewer Hnext_absent with "[$Hnew $Htable]") as "Htable".
    assert (Hprev_lookup : prev <> 0 -> updated_newer !! Z.to_nat prev = Some older).
    { intros Hnonzero. unfold updated_newer.
      rewrite lookup_store_if_other; [now apply Holder|exact Hnext|exact Hprev|].
      intro E. apply (Hpn Hnonzero ltac:(congruence)). congruence. }
    iDestruct (queue_table_put_if _ updated_newer missing prev _ _
      Hprev Hprev_lookup Hprev_absent with "[$Hold $Htable]") as "Htable".
    assert (Hnode_lookup : dequeue_table table node older newer !! Z.to_nat index = Some node).
    { unfold dequeue_table. fold prev next.
      rewrite !lookup_store_if_other; assumption. }
    iDestruct (queue_table_put_cell_Z _ (dequeue_table table node older newer) [] _ _ _
      Hig Hnode_lookup ltac:(set_solver) with "[$Htype $Hnode $Htable]") as "Htable".
    iEval (rewrite (list_insert_id _ _ _ Hnode_lookup)) in "Htable".
    iApply ("HQ" with "Hqueue [Htable] Hargs Hrp").
    rewrite queue_table_full. iExact "Htable".
  Qed.

  Local Lemma table_store_if_lookup table position old value index :
    0 <= position -> 0 <= index ->
    (position <> 0 -> table !! Z.to_nat position = Some old) ->
    queue_table_lookup (queue_table_store_if position value table) index =
    if Z.eqb position 0 then queue_table_lookup table index
    else QueueModel.upd_link (queue_table_lookup table) position value index.
  Proof.
    intros Hposition Hindex Hlookup. unfold queue_table_store_if, QueueModel.upd_link.
    destruct (Z.eqb_spec position 0) as [Hzero|Hnonzero]; [reflexivity|].
    unfold queue_table_lookup.
    destruct (Z.eqb_spec index position) as [->|Hneq].
    - rewrite list_lookup_insert_eq; [reflexivity|].
      eapply lookup_lt_Some. now apply Hlookup.
    - rewrite list_lookup_insert_ne; [reflexivity|lia].
  Qed.

  Lemma dequeue_table_matches_model table index node older newer v :
    let prev := QueueModel.lk_prev node in
    let next := QueueModel.lk_next node in
    0 <= prev -> 0 <= next -> 0 <= v ->
    (prev <> 0 -> next <> 0 -> prev <> next) ->
    table !! Z.to_nat index = Some node ->
    (prev <> 0 -> table !! Z.to_nat prev = Some older) ->
    (next <> 0 -> table !! Z.to_nat next = Some newer) ->
    queue_table_lookup (dequeue_table table node older newer) v =
    dequeue_links (queue_table_lookup table) index v.
  Proof.
    cbn zeta. set (prev := QueueModel.lk_prev node). set (next := QueueModel.lk_next node).
    intros Hprev Hnext Hv Hd Hnode Holder Hnewer.
    assert (Hsource : queue_table_lookup table index = node) by (unfold queue_table_lookup; now rewrite Hnode).
    unfold dequeue_table, dequeue_links. rewrite Hsource. fold prev next.
    assert (Hprev_lookup : prev <> 0 ->
      queue_table_store_if next (neighbour_after true newer prev) table !! Z.to_nat prev = Some older).
    { intros Hnonzero. rewrite lookup_store_if_other; [now apply Holder|exact Hnext|exact Hprev|].
      intro E. apply (Hd Hnonzero ltac:(congruence)). congruence. }
    rewrite (table_store_if_lookup _ _ older _ _ Hprev Hv Hprev_lookup).
    unfold QueueModel.upd_link at 1.
    rewrite (table_store_if_lookup _ _ newer _ _ Hnext Hv Hnewer).
    destruct (Z.eqb_spec prev 0) as [Hzero|Hprev_nz];
      destruct (Z.eqb_spec next 0) as [Hzero'|Hnext_nz]; simpl.
    - reflexivity.
    - assert (Hlookup : queue_table_lookup table next = newer)
        by (unfold queue_table_lookup; now rewrite (Hnewer Hnext_nz)).
      now rewrite Hlookup.
    - assert (Hlookup : queue_table_lookup table prev = older)
        by (unfold queue_table_lookup; now rewrite (Holder Hprev_nz)).
      now rewrite Hlookup.
    - assert (Hneq : prev <> next) by auto.
      assert (Hlookup_old : queue_table_lookup table prev = older)
        by (unfold queue_table_lookup; now rewrite (Holder Hprev_nz)).
      assert (Hlookup_new : queue_table_lookup table next = newer)
        by (unfold queue_table_lookup; now rewrite (Hnewer Hnext_nz)).
      unfold QueueModel.upd_link.
      rewrite Hlookup_old (proj2 (Z.eqb_neq next prev) ltac:(congruence)) Hlookup_new.
      destruct (Z.eqb_spec v prev), (Z.eqb_spec v next); try congruence.
  Qed.

  Lemma dequeue_table_length table node older newer :
    length (dequeue_table table node older newer) = length table.
  Proof.
    unfold dequeue_table, queue_table_store_if.
    destruct (QueueModel.lk_prev node =? 0)%Z, (QueueModel.lk_next node =? 0)%Z;
      now rewrite ?length_insert.
  Qed.

  Definition bump_table state table index node older newer :=
    if Z.eqb (QueueModel.lk_next node) 0 then table else
      let removed := dequeue_table table node older newer in
      let anchors := dequeue_queue state node in
      enqueue_table anchors removed index (queue_table_lookup removed (QueueModel.q_last anchors)).

  Lemma bump_table_matches_model state table index node older newer v :
    let last := QueueModel.q_last state in
    let prev := QueueModel.lk_prev node in
    let next := QueueModel.lk_next node in
    0 <= index -> 0 <= last -> 0 <= prev -> 0 <= next -> 0 <= v ->
    prev <> index -> next <> index ->
    (next <> 0 -> index <> last) ->
    (prev <> 0 -> next <> 0 -> prev <> next) ->
    table !! Z.to_nat index = Some node ->
    (prev <> 0 -> table !! Z.to_nat prev = Some older) ->
    (next <> 0 -> table !! Z.to_nat next = Some newer) ->
    (next <> 0 -> last <> 0 -> is_Some (table !! Z.to_nat last)) ->
    queue_table_lookup (bump_table state table index node older newer) v =
    move_to_front_links state (queue_table_lookup table) index v.
  Proof.
    cbn zeta.
    intros Hindex Hlast Hprev Hnext Hv Hpi Hni Hnot_tail Hd Hnode Holder Hnewer Htail.
    assert (Hsource : queue_table_lookup table index = node)
      by (unfold queue_table_lookup; now rewrite Hnode).
    unfold bump_table, move_to_front_links. rewrite Hsource.
    destruct (Z.eqb_spec (QueueModel.lk_next node) 0) as [Htail_idx|Hnon_tail]; [reflexivity|].
    set (removed := dequeue_table table node older newer).
    set (anchors := dequeue_queue state node).
    assert (Hlast' : QueueModel.q_last anchors = QueueModel.q_last state).
    { unfold anchors, dequeue_queue. simpl. rewrite (proj2 (Z.eqb_neq _ _) Hnon_tail). reflexivity. }
    assert (Hnode' : removed !! Z.to_nat index = Some node).
    { unfold removed, dequeue_table. rewrite !lookup_store_if_other; assumption. }
    assert (Htail' : QueueModel.q_last anchors <> 0 ->
      removed !! Z.to_nat (QueueModel.q_last anchors) =
        Some (queue_table_lookup removed (QueueModel.q_last anchors))).
    { rewrite Hlast'. intros Hnz.
      destruct (Htail Hnon_tail Hnz) as [tail Hsome].
      assert (Hlt : (Z.to_nat (QueueModel.q_last state) < length removed)%nat).
      { unfold removed. rewrite dequeue_table_length. eapply lookup_lt_Some. exact Hsome. }
      apply lookup_lt_is_Some_2 in Hlt as [tail' Hsome'].
      unfold queue_table_lookup. now rewrite Hsome'. }
    rewrite (enqueue_table_matches_model anchors removed index node
      (queue_table_lookup removed (QueueModel.q_last anchors)) v Hindex ltac:(now rewrite Hlast')
      Hv Hnode' ltac:(intros; rewrite Hlast'; now apply Hnot_tail) Htail').
    assert (Hprojection : forall w, 0 <= w ->
      queue_table_lookup removed w = dequeue_links (queue_table_lookup table) index w).
    { intros w Hw. apply dequeue_table_matches_model; assumption. }
    unfold QueueModel.enqueue_links, QueueModel.upd_link.
    fold anchors.
    destruct (QueueModel.q_last anchors =? 0)%Z; rewrite ?Hprojection;
      try exact Hv; try (rewrite Hlast'; exact Hlast); reflexivity.
  Qed.
End LinkTable.
