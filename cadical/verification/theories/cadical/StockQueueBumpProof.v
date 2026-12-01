From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import logic notations.
From Stdlib Require Import Sorting.Sorted.
From CaDiCaLVerif.ast Require Import cadical_core_cpp.
From CaDiCaLVerif.cadical Require Import BrickTac QueueProof VarWatchProof StockQueueSearchProof
  StockQueueCursorProof StockQueueLinkProof StockQueueTableProof.
From CaDiCaLVerif.spec Require Import QueueModel StockQueueOrder.

Open Scope Z_scope.

Definition queue_mutation_fn_type :=
  Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [links_reference; Tint]).
Definition queue_mutation_call (fn : obj_name) (object links index : Expr) : Expr :=
  Emember_call false (inl (fn, Direct, queue_mutation_fn_type)) object [links; index].

Section MutationCall.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** The stock member calls have a glvalue receiver, a link-vector
      reference and an integer argument. The evaluations preserve Args. *)
  Record queue_mutation_evaluations (tu : translation_unit) (ρ : region)
      (object link_arg index_arg : Expr) (queue vec : ptr) (index : Z) (Args : mpred) : Prop := {
    queue_object_type : arrow_aggregate_type false (decltype_of_expr object) = Some (Lvalue, QM, queue_cls);
    queue_object_eval : forall K,
      Args ** (Args -* K queue FreeTemps.id)
      |-- read_arrow tu ρ false object K;
    queue_links_eval : forall K,
      Args ** (Forall p : ptr, Args -*
        p |-> primR links_reference 1$m (Vref vec) -* K p FreeTemps.id)
      |-- Forall p : ptr, wp_initialize tu ρ links_reference p link_arg (K p);
    queue_index_eval : forall K,
      Args ** (Forall p : ptr, Args -*
        p |-> primR Tint 1$m (Vint index) -* K p FreeTemps.id)
      |-- Forall p : ptr, wp_initialize tu ρ Tint p index_arg (K p);
  }.

  Local Definition queue_method_contract (m : Method) (queue vec : ptr) (index : Z)
      (P Post : mpred) :=
    forall (arg_l arg_i : ptr) (Qm : ptr -> epred),
       arg_l |-> primR links_reference 1$m (Vref vec) **
       arg_i |-> primR Tint 1$m (Vint index) **
       P **
       (Forall rp : ptr,
         arg_l |-> primR links_reference 1$m (Vref vec) -*
         arg_i |-> primR Tint 1$m (Vint index) -*
         Post -* rp |-> primR Tvoid 1$m Vvoid -* Qm rp)
       |-- wp_method cadical_core_cpp.source m [queue; arg_l; arg_i] Qm.

  Local Lemma wp_queue_mutation_operand tu ρ object link_arg index_arg
      (queue vec : ptr) index fn m (Args P Post : mpred) (K : val -> FreeTemps.t -> epred) :
    language_version tu = lang_version.Cpp17 ->
    queue_mutation_evaluations tu ρ object link_arg index_arg queue vec index Args ->
    cadical_core_cpp.source.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) = Tmember_func (Tnamed queue_cls) (normalize_type queue_mutation_fn_type) ->
    is_Some m.(m_body) ->
    queue_method_contract m queue vec index P Post ->
    denoteModule cadical_core_cpp.source ** Args ** P **
    (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* Args -* Post -* K Vvoid ft)
    |-- wp_operand tu ρ (queue_mutation_call fn object link_arg index_arg) K.
  Proof.
    intros Hver [Hobj_type Hobj Hlinks Hindex] Hsym Hty Hbody Hmethod.
    iIntros "(#Hmod & Hargs & HP & HK)".
    unfold queue_mutation_call. iApply wp_operand_member_call; [exact Hobj_type|].
    unfold wp_mcall. rewrite Hver. iIntros "_".
    unfold wp_args. cbn. unfold WPE.Mseq.
    iApply (Hobj with "[$Hargs HP HK]").
    iIntros "Hargs". unfold WPE.nd_seqs. cbn [length WPE.nd_seqs'].
    assert (Hcont : forall (arg_l arg_i : ptr),
      denoteModule cadical_core_cpp.source ** Args **
      arg_l |-> primR links_reference 1$m (Vref vec) **
      arg_i |-> primR Tint 1$m (Vint index) ** P **
      (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* Args -* Post -* K Vvoid ft)
      |-- |> wp_mfptr (Tnamed queue_cls) (normalize_type queue_mutation_fn_type)
        (_global fn) [queue; arg_l; arg_i]
        (fun rp => interp tu
          (FreeTemps.delete None Tint arg_i >*>
           (FreeTemps.delete None links_reference arg_l >*> FreeTemps.id))%free
          (operand_receive Tvoid rp (fun v =>
            K v (((FreeTemps.id >*> FreeTemps.id) >*> FreeTemps.id) >*> FreeTemps.id)%free)))).
    { intros arg_l arg_i.
      iIntros "(#Hmod & Hargs & Hal & Hai & HP & HK)". iNext.
      iApply (denoteModule_wp_mfptr _ _ m _ _ [links_reference; Tint]
        with "[$Hmod Hargs Hal Hai HP HK]"); [exact Hsym|exact Hty|exact Hbody|].
      iApply (Hmethod with "[$Hal $Hai $HP Hargs HK]").
      iIntros (rp) "Hal Hai Hpost Hresult".
      rewrite -interp_intro_seq -interp_intro_delete.
      iApply primR_destroy_val_int. iSplitL "Hai"; [iExact "Hai"|].
      rewrite -interp_intro_seq -interp_intro_delete.
      iApply anyR_destroy_val_ref; [reflexivity|].
      iEval (rewrite primR_anyR) in "Hal". iSplitL "Hal"; [iExact "Hal"|].
      iApply interp_intro_id. rewrite operand_receive.unlock.
      iExists Vvoid. iDestruct (rk_primR_fuzzy RKVoid rp with "Hresult") as "Hresult".
      iFrame "Hresult". iApply ("HK" with "[] Hargs Hpost").
      iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id. }
    assert (Htriv : is_trivially_destructible tu Tint = true) by reflexivity.
    iIntros (pre post argument Hargs).
    destruct pre as [|e0 [|e1 [|e2 ?]]]; inversion Hargs; subst post argument; simpl.
    - iApply (Hlinks with "[$Hargs HP HK]").
      iIntros (arg_l) "Hargs Hal".
      iIntros (pre' post' argument' Hargs').
      destruct pre' as [|e [|e' ?]]; inversion Hargs'; subst post' argument'; simpl.
      iApply (Hindex with "[$Hargs Hal HP HK]").
      iIntros (arg_i) "Hargs Hai".
      unfold wp.WPE.Mmap, wp.WPE.Mret; cbn [skipn].
      rewrite Htriv. unfold dispatch.
      iApply (Hcont with "[$Hmod $Hargs $Hal $Hai $HP $HK]").
    - iApply (Hindex with "[$Hargs HP HK]").
      iIntros (arg_i) "Hargs Hai".
      iIntros (pre' post' argument' Hargs').
      destruct pre' as [|e [|e' ?]]; inversion Hargs'; subst post' argument'; simpl.
      iApply (Hlinks with "[$Hargs Hai HP HK]").
      iIntros (arg_l) "Hargs Hal".
      unfold wp.WPE.Mmap, wp.WPE.Mret; cbn [skipn].
      rewrite ?Htriv. unfold dispatch.
      iApply (Hcont with "[$Hmod $Hargs $Hal $Hai $HP $HK]").
  Qed.

  Local Lemma wp_queue_mutation_statement tu ρ object link_arg index_arg (queue vec : ptr)
      index fn m (Args P Post : mpred) ss K :
    language_version tu = lang_version.Cpp17 ->
    queue_mutation_evaluations tu ρ object link_arg index_arg queue vec index Args ->
    cadical_core_cpp.source.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) = Tmember_func (Tnamed queue_cls) (normalize_type queue_mutation_fn_type) ->
    is_Some m.(m_body) ->
    queue_method_contract m queue vec index P Post ->
    denoteModule cadical_core_cpp.source ** Args ** P **
    (Args -* Post -* wp_block tu ρ ss K)
    |-- wp_block tu ρ (Sexpr (queue_mutation_call fn object link_arg index_arg) :: ss) K.
  Proof.
    intros Hver Heval Hsym Hty Hbody Hwp.
    iIntros "(#Hmod & Hargs & HP & HK)".
    rewrite (wp_block_unfold tu ρ (Sexpr (queue_mutation_call fn object link_arg index_arg) :: ss) K).
    iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard. simpl.
    iApply (wp_queue_mutation_operand tu ρ object link_arg index_arg queue vec index fn m Args P Post
      with "[$Hmod $Hargs $HP HK]");
      [exact Hver|exact Heval|exact Hsym|exact Hty|exact Hbody|exact Hwp|].
    iIntros (ft Hft) "Hargs Hpost".
    iApply Hft. cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono.
    iApply ("HK" with "Hargs Hpost").
  Qed.

  Definition move_stateR (queue vec buffer : ptr) (qs qf : Qp)
      (state : QueueModel.QueueState) (table : list QueueModel.LinkState) : mpred :=
    queue |-> cadical_queueR 1 state ** buffer |-> arrayR link_type queue_linkR table **
    vec |-> link_vec_bufferR qs qf buffer.

  Theorem wp_stock_move_statements tu ρ object link_arg index_arg
      (queue vec buffer : ptr) (qs qf : Qp)
      (state : QueueModel.QueueState) (table : list QueueModel.LinkState)
      (node older newer : QueueModel.LinkState) (index : Z) (Args : mpred) ss K :
    let prev := QueueModel.lk_prev node in
    let next := QueueModel.lk_next node in
    let last := QueueModel.q_last state in
    language_version tu = lang_version.Cpp17 ->
    queue_mutation_evaluations tu ρ object link_arg index_arg queue vec index Args ->
    0 < index -> int_bound index ->
    0 <= prev -> int_bound prev ->
    0 < next -> int_bound next ->
    0 <= last -> int_bound last ->
    prev <> index -> next <> index -> index <> last ->
    (prev <> 0 -> prev <> next) ->
    table !! Z.to_nat index = Some node ->
    (prev <> 0 -> table !! Z.to_nat prev = Some older) ->
    table !! Z.to_nat next = Some newer ->
    (last <> 0 -> is_Some (table !! Z.to_nat last)) ->
    denoteModule cadical_core_cpp.source **
    Args **
    move_stateR queue vec buffer qs qf state table **
    (Args -*
      move_stateR queue vec buffer qs qf
        (move_to_front_queue state (queue_table_lookup table) index)
        (bump_table state table index node older newer) -*
      wp_block tu ρ ss K)
    |-- wp_block tu ρ
      (Sexpr (queue_mutation_call queue_dequeue_name object link_arg index_arg) ::
       Sexpr (queue_mutation_call queue_enqueue_name object link_arg index_arg) :: ss) K.
  Proof.
    cbn zeta.
    intros Hver Heval Hindex Hibound Hprev Hpbound Hnext Hnbound Hlast Hlbound Hpi Hni Hil Hpn
      Hnode Holder Hnewer Htail.
    set (anchors := dequeue_queue state node).
    set (removed := dequeue_table table node older newer).
    set (ltail := queue_table_lookup removed (QueueModel.q_last anchors)).
    assert (Hnot_tail : (QueueModel.lk_next node =? 0)%Z = false) by (apply Z.eqb_neq; lia).
    assert (Hlast' : QueueModel.q_last anchors = QueueModel.q_last state).
    { unfold anchors, dequeue_queue. simpl. now rewrite Hnot_tail. }
    assert (Hnode' : removed !! Z.to_nat index = Some node).
    { unfold removed, dequeue_table. rewrite !lookup_store_if_other; lia || assumption. }
    assert (Htail' : QueueModel.q_last anchors <> 0 ->
      removed !! Z.to_nat (QueueModel.q_last anchors) = Some ltail).
    { unfold ltail. rewrite Hlast'. intros Hnz.
      destruct (Htail Hnz) as [tail Hsome].
      assert (Hlt : (Z.to_nat (QueueModel.q_last state) < length removed)%nat).
      { unfold removed. rewrite dequeue_table_length. eapply lookup_lt_Some. exact Hsome. }
      apply lookup_lt_is_Some_2 in Hlt as [tail' Hsome'].
      unfold queue_table_lookup. now rewrite Hsome'. }
    assert (Hanchors : move_to_front_queue state (queue_table_lookup table) index =
      QueueModel.enqueue_queue anchors index).
    { unfold move_to_front_queue, queue_table_lookup. rewrite Hnode /= Hnot_tail. reflexivity. }
    assert (Htable : bump_table state table index node older newer = enqueue_table anchors removed index ltail).
    { unfold bump_table. now rewrite Hnot_tail. }
    iIntros "(#Hmod & Hargs & (Hqueue & Harray & Hvec) & HQ)".
    iApply (wp_queue_mutation_statement tu ρ object link_arg index_arg queue vec index queue_dequeue_name queue_dequeue_ast
      Args (move_stateR queue vec buffer qs qf state table) (move_stateR queue vec buffer qs qf anchors removed)
      with "[$Hmod $Hargs Hqueue Harray Hvec HQ]");
      [exact Hver|exact Heval|exact queue_dequeue_in_tu|reflexivity|eexists; reflexivity| |].
    - intros arg_l arg_i Qm. iIntros "(Hl & Hi & (Hq & Ha & Hv) & HK)".
      iApply (wp_stock_queue_dequeue_table queue arg_l vec buffer arg_i qs qf state table node older newer index Qm
        with "[$Hq $Ha Hl Hi Hv HK]");
        [exact Hindex|exact Hibound|exact Hprev|exact Hpbound|lia|exact Hnbound
        |exact Hpi|exact Hni|auto|exact Hnode|exact Holder|auto|].
      iSplitL "Hl Hi Hv"; [unfold enqueue_argsR; iFrame|].
      iIntros (result) "Hq Ha (Hl & Hv & Hi) Hr".
      iApply ("HK" with "Hl Hi [Hq Ha Hv] Hr"). unfold move_stateR. iFrame.
    - iSplitL "Hqueue Harray Hvec"; [unfold move_stateR; iFrame|].
      iIntros "Hargs Hremoved".
      iApply (wp_queue_mutation_statement tu ρ object link_arg index_arg queue vec index queue_enqueue_name queue_enqueue_ast
        Args (move_stateR queue vec buffer qs qf anchors removed)
        (move_stateR queue vec buffer qs qf (QueueModel.enqueue_queue anchors index)
          (enqueue_table anchors removed index ltail))
        with "[$Hmod $Hargs $Hremoved HQ]");
        [exact Hver|exact Heval|exact queue_enqueue_in_tu|reflexivity|eexists; reflexivity| |].
      + intros arg_l arg_i Qm. iIntros "(Hl & Hi & (Hq & Ha & Hv) & HK)".
        iApply (wp_stock_queue_enqueue_table queue arg_l vec buffer arg_i qs qf anchors removed node ltail index Qm
          with "[$Hq $Ha Hl Hi Hv HK]");
          [lia|exact Hibound|now rewrite Hlast'|now rewrite Hlast'|now rewrite Hlast'
          |exact Hnode'|exact Htail'|].
        iSplitL "Hl Hi Hv"; [unfold enqueue_argsR; iFrame|].
        iIntros (result) "Hq Ha (Hl & Hv & Hi) Hr".
        iApply ("HK" with "Hl Hi [Hq Ha Hv] Hr"). unfold move_stateR. iFrame.
      + iIntros "Hargs Hmoved".
        iEval (rewrite Hanchors Htable) in "HQ".
        iApply ("HQ" with "Hargs Hmoved").
  Qed.

End MutationCall.

(** The modeled stock move preserves the cursor invariant for the real
    link-table updates when the caller executes the non-tail branch. *)
Theorem stock_queue_table_bump_preserves_invariants
    n state table stamp assigned prefix near index suffix fresh is_assigned :
  let links := queue_table_lookup table in
  let node := links index in
  let prev := QueueModel.lk_prev node in
  let next := QueueModel.lk_next node in
  let last := QueueModel.q_last state in
  let old_order := prefix ++ near :: index :: suffix in
  let new_order := index :: prefix ++ near :: suffix in
  let updated := bump_table state table index node (links prev) (links next) in
  let new_stamp := stock_queue_bump_stamp stamp index fresh in
  let new_queue := stock_queue_bump_cursor state links index fresh is_assigned in
  QueueModel.queue_wf n state links ->
  List.Forall (fun v => 1 <= v <= n) old_order ->
  QueueModel.predecessor_path links last old_order ->
  StronglySorted (fun a b => stamp b < stamp a) old_order ->
  stock_queue_cursor_covers stamp assigned state old_order ->
  (forall v, In v old_order -> stamp v < fresh) ->
  QueueModel.q_bumped state < fresh ->
  (is_assigned = true -> assigned index) ->
  (Z.to_nat n < length table)%nat ->
  QueueModel.predecessor_path (queue_table_lookup updated)
    (QueueModel.q_last new_queue) new_order /\
  StronglySorted (fun a b => new_stamp b < new_stamp a) new_order /\
  List.NoDup new_order /\
  stock_queue_cursor_covers new_stamp assigned new_queue new_order.
Proof.
  cbn zeta.
  set (links := queue_table_lookup table).
  set (node := links index).
  set (prev := QueueModel.lk_prev node).
  set (next := QueueModel.lk_next node).
  set (last := QueueModel.q_last state).
  set (old_order := prefix ++ near :: index :: suffix).
  set (new_order := index :: prefix ++ near :: suffix).
  intros Hwf Hranges Hpath Hsorted Hcursor Hfresh Hstamp Hassigned Hlength.
  destruct (stock_queue_bump_preserves_invariants n state links stamp assigned
    prefix near index suffix fresh is_assigned Hwf Hranges Hpath Hsorted Hcursor
    Hfresh Hstamp Hassigned) as (Hmoved & Htime & Hnodup & Hcover).
  split; [|auto].
  eapply predecessor_path_same_links; [exact Hmoved|].
  assert (Hlookup : forall v, 0 <= v <= n -> table !! Z.to_nat v = Some (links v)).
  { intros v Hrange.
    assert (Hin : (Z.to_nat v < length table)%nat) by
      (apply (Nat.le_lt_trans _ (Z.to_nat n) _); [apply Z2Nat.inj_le; lia|exact Hlength]).
    apply lookup_lt_is_Some_2 in Hin as [l Hl].
    unfold links, queue_table_lookup. now rewrite Hl. }
  assert (Hnext : next = near) by
    (apply (predecessor_path_next_points_back n state links prefix near index suffix);
     assumption).
  pose proof (QueueModel.qwf_last_range _ _ _ Hwf) as Hlast.
  rewrite List.Forall_forall in Hranges.
  assert (Hindex : 1 <= index <= n) by
    (apply Hranges; unfold old_order; apply in_or_app; right; simpl; auto).
  assert (Hnear : 1 <= near <= n) by
    (apply Hranges; unfold old_order; apply in_or_app; right; simpl; auto).
  assert (Htail : index <> last).
  { intros Heq. assert (Hnz : last <> 0) by lia.
    pose proof (QueueModel.qwf_last_next _ _ _ Hwf Hnz) as Hzero.
    change (QueueModel.lk_next (links last) = 0) in Hzero.
    unfold next, node in Hnext. rewrite Heq Hzero in Hnext. lia. }
  pose proof (predecessor_path_at_suffix links (prefix ++ [near]) index suffix last)
    as Hsuffix.
  assert (Hidx_path : QueueModel.predecessor_path links index (index :: suffix)).
  { apply Hsuffix. rewrite -app_assoc. exact Hpath. }
  pose proof (predecessor_path_at_suffix links prefix near (index :: suffix) last Hpath) as Hnear_path.
  pose proof (predecessor_path_nodup _ _ _ Hnear_path) as Hdistinct.
  inversion Hdistinct as [|? ? Hnear_fresh Hid_distinct].
  inversion Hid_distinct as [|? ? Hindex_fresh _].
  assert (Hprev : prev = 0 \/ In prev suffix).
  { destruct Hidx_path as (_ & _ & Hsuffix_path).
    destruct suffix as [|older suffix]; simpl in Hsuffix_path.
    - left. exact Hsuffix_path.
    - right. destruct Hsuffix_path as (Heq & _). simpl. auto. }
  assert (Hprev_range : 0 <= prev <= n).
  { destruct Hprev as [-> | Hp]; [lia|].
    assert (1 <= prev <= n); [|lia].
    apply Hranges.
    unfold old_order. apply in_or_app. right. simpl. auto. }
  assert (Hpi : prev <> index).
  { destruct Hprev as [-> | Hp]; [lia|]. intros Heq. apply Hindex_fresh. now rewrite -Heq. }
  assert (Hpn : prev <> 0 -> next <> 0 -> prev <> next).
  { rewrite Hnext. intros Hnz _ Heq. apply Hnear_fresh.
    destruct Hprev as [-> | Hp]; [contradiction|]. right. now rewrite -Heq. }
  intros v Hv.
  assert (Hv_range : 1 <= v <= n).
  { apply Hranges.
    unfold new_order in Hv. unfold old_order.
    simpl in Hv. destruct Hv as [<-|Hv]; [apply in_or_app; right; simpl; auto|].
    apply in_app_iff in Hv as [Hp|[<-|Hs]]; apply in_or_app; simpl; auto. }
  assert (Hni : next <> index).
  { rewrite Hnext. intros Heq. apply Hnear_fresh. simpl. auto. }
  f_equal.
  change (0 <= last <= n) in Hlast.
  apply (bump_table_matches_model state table index node (links prev) (links next) v).
  - lia.
  - lia.
  - lia.
  - change (0 <= next). rewrite Hnext. lia.
  - lia.
  - exact Hpi.
  - exact Hni.
  - intros _. exact Htail.
  - exact Hpn.
  - apply Hlookup. lia.
  - intros _. now apply Hlookup.
  - intros _. apply Hlookup. change (0 <= next <= n). rewrite Hnext. lia.
  - intros _ _. exists (links last). now apply Hlookup.
Qed.
