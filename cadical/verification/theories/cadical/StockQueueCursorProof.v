From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import logic notations.
From Stdlib Require Import Sorting.Sorted.
From CaDiCaLVerif.ast Require Import cadical_core_cpp.
From CaDiCaLVerif.cadical Require Import BrickTac QueueProof StockQueueSearchProof VarWatchProof.
From CaDiCaLVerif.spec Require Import QueueModel StockQueueOrder.

Open Scope Z_scope.


Lemma stock_queue_layout :
  is_Some (queue_tu.(types) !! queue_cls) /\
  queue_tu.(types) !! queue_cls = cadical_core_cpp.source.(types) !! queue_cls.
Proof. vm_compute. split; [eexists |]; reflexivity. Qed.

Definition queue_with_cursor (q : QueueModel.QueueState) (cursor stamp : Z) :=
  QueueModel.mkQueue (QueueModel.q_first q) (QueueModel.q_last q) cursor stamp.

Definition queue_link_at (links : list QueueModel.LinkState) (v : Z) :=
  default (QueueModel.mkLink 0 0) (links !! Z.to_nat v).

Definition queue_assigned (values : list Z) (v : Z) : Prop :=
  exists value, values !! Z.to_nat v = Some value /\ value <> 0.

Local Lemma stock_queue_suffix_search values links order :
  forall cursor,
    QueueModel.predecessor_path (queue_link_at links) cursor order ->
    List.Forall (fun v => is_Some (values !! Z.to_nat v) /\ is_Some (links !! Z.to_nat v)) order ->
    (exists v, In v order /\ values !! Z.to_nat v = Some 0) ->
    exists skipped chosen older,
      order = skipped ++ chosen :: older /\
      List.Forall (queue_assigned values) skipped /\
      values !! Z.to_nat chosen = Some 0 /\
      stock_queue_path values links cursor (length skipped) chosen.
Proof.
  induction order as [|v order IH]; intros cursor Hpath Hcells [live [Hin Hzero]].
  - inversion Hin.
  - destruct Hpath as (-> & Hpos & Hchain).
    apply Forall_cons_iff in Hcells as [[[value Hvalue] [link Hlink]] Hcells].
    destruct (Z.eq_dec value 0) as [-> | Hnonzero].
    + exists [], v, order. simpl. repeat split; try constructor; assumption.
    + assert (Hlive : In live order).
      { destruct Hin as [<- | Hin]; [congruence | exact Hin]. }
      unfold queue_link_at in Hchain. rewrite Hlink /= in Hchain.
      destruct (IH _ Hchain Hcells (ex_intro _ live (conj Hlive Hzero)))
        as (skipped & chosen & older & Horder & Hassigned & Hchosen & Hwalk).
      exists (v :: skipped), chosen, older. split; [simpl; now rewrite Horder |].
      split.
      { constructor; [exists value; auto | exact Hassigned]. }
      split; [exact Hchosen|].
      simpl. split; [exact Hpos|]. exists value, link. auto.
Qed.

(** The cached cursor can lag behind assignments. When the caller has an
    unassigned candidate, the cursor invariant gives the finite path needed
    by the C++ walk and shows that its result has the highest queue priority
    among all unassigned variables. *)
Theorem stock_queue_cursor_selects_highest
    q values links newer older :
  QueueModel.predecessor_path (queue_link_at links) (QueueModel.q_last q)
    (newer ++ QueueModel.q_unassigned q :: older) ->
  List.Forall (fun v => is_Some (values !! Z.to_nat v) /\ is_Some (links !! Z.to_nat v))
    (newer ++ QueueModel.q_unassigned q :: older) ->
  List.Forall (queue_assigned values) newer ->
  (exists v, In v (newer ++ QueueModel.q_unassigned q :: older) /\
             values !! Z.to_nat v = Some 0) ->
  exists skipped chosen following,
    QueueModel.q_unassigned q :: older = skipped ++ chosen :: following /\
    List.Forall (queue_assigned values) (newer ++ skipped) /\
    values !! Z.to_nat chosen = Some 0 /\
    stock_queue_path values links (QueueModel.q_unassigned q) (length skipped) chosen.
Proof.
  intros Hpath Hcells Hnewer (v & Hin & Hlive).
  apply predecessor_path_at_suffix in Hpath.
  apply Forall_app in Hcells as [_ Hcells].
  assert (Hv : In v (QueueModel.q_unassigned q :: older)).
  { apply in_app_iff in Hin as [Hin | Hin]; [|exact Hin].
    rewrite Forall_forall in Hnewer.
    destruct (Hnewer _ (proj2 (list_elem_of_In _ _) Hin)) as (value & Hvalue & Hnonzero). congruence. }
  destruct (stock_queue_suffix_search _ _ _ _ Hpath Hcells (ex_intro _ v (conj Hv Hlive)))
    as (skipped & chosen & following & Horder & Hskip & Hchosen & Hwalk).
  exists skipped, chosen, following. split; [exact Horder|].
  split; [apply Forall_app; auto|auto].
Qed.

Definition stock_queue_cursor_covers (stamp : Z -> Z) (assigned : Z -> Prop)
    (q : QueueModel.QueueState) (order : list Z) : Prop :=
  exists newer older,
    order = newer ++ QueueModel.q_unassigned q :: older /\
    List.Forall (fun v => QueueModel.q_bumped q < stamp v) newer /\
    (forall v, In v order -> QueueModel.q_bumped q < stamp v -> assigned v).

Definition stock_queue_backtrack_cursor (stamp : Z -> Z) (v : Z)
    (q : QueueModel.QueueState) : QueueModel.QueueState :=
  if Z.ltb (QueueModel.q_bumped q) (stamp v)
  then queue_with_cursor q v (stamp v)
  else q.

Local Lemma stock_queue_stamp_split (stamp : Z -> Z) newer cursor older :
  StronglySorted (fun a b => stamp b < stamp a) (newer ++ cursor :: older) ->
  List.Forall (fun v => stamp cursor < stamp v) newer /\
  List.Forall (fun v => stamp v < stamp cursor) older.
Proof.
  induction newer as [|v newer IH]; intros Horder; simpl in Horder.
  - inversion Horder; subst. split; [constructor|assumption].
  - inversion Horder as [|? ? Htail Hhead]; subst.
    destruct (IH Htail) as [Hnewer Holder].
    split; [|exact Holder]. constructor; [|exact Hnewer].
    rewrite List.Forall_forall in Hhead. apply Hhead.
    apply in_or_app. right. now left.
Qed.

(** A full scan starting at the tail also works with a cached timestamp
    above every retained stamp, as can happen after compaction. *)
Lemma stock_queue_tail_cursor_covers stamp assigned q order :
  (exists rest, order = QueueModel.q_unassigned q :: rest) ->
  (forall v, In v order -> stamp v <= QueueModel.q_bumped q) ->
  stock_queue_cursor_covers stamp assigned q order.
Proof.
  intros [rest Horder] Hbound. exists [], rest. simpl.
  split; [exact Horder|]. split; [constructor|].
  intros v Hv Hstamp. specialize (Hbound _ Hv). lia.
Qed.

(** A successful search can advance the cache to its chosen variable.
    Timestamp order also characterizes that variable as the highest-priority
    unassigned candidate, including the variables skipped by the cache. *)
Theorem stock_queue_search_preserves_cursor q stamp values links order :
  StronglySorted (fun a b => stamp b < stamp a) order ->
  QueueModel.predecessor_path (queue_link_at links) (QueueModel.q_last q) order ->
  List.Forall (fun v => is_Some (values !! Z.to_nat v) /\ is_Some (links !! Z.to_nat v)) order ->
  stock_queue_cursor_covers stamp (queue_assigned values) q order ->
  (exists v, In v order /\ values !! Z.to_nat v = Some 0) ->
  exists skipped chosen,
    stock_queue_path values links (QueueModel.q_unassigned q) skipped chosen /\
    values !! Z.to_nat chosen = Some 0 /\
    stock_queue_cursor_covers stamp (queue_assigned values) (queue_with_cursor q chosen (stamp chosen)) order /\
    (forall v, In v order -> values !! Z.to_nat v = Some 0 -> stamp v <= stamp chosen).
Proof.
  intros Hsorted Hpath Hcells (newer & older & -> & Hcache & Hhigher) Hlive.
  assert (Hassigned : List.Forall (queue_assigned values) newer).
  { rewrite List.Forall_forall in Hcache. apply List.Forall_forall.
    intros v Hv. apply Hhigher; [apply in_or_app; now left|].
    now apply Hcache. }
  destruct (stock_queue_cursor_selects_highest q values links newer older Hpath Hcells Hassigned Hlive)
    as (skipped & chosen & following & Hsplit & Hskip & Hzero & Hwalk).
  assert (Horder : newer ++ QueueModel.q_unassigned q :: older = (newer ++ skipped) ++ chosen :: following).
  { rewrite <- app_assoc. now rewrite Hsplit. }
  assert (Htop : forall v, In v (newer ++ QueueModel.q_unassigned q :: older) ->
    stamp chosen < stamp v -> queue_assigned values v).
  { rewrite Horder in Hsorted. pose proof (stock_queue_stamp_split _ _ _ _ Hsorted) as [_ Hlower].
    intros v Hv Habove. rewrite Horder in Hv.
    apply in_app_iff in Hv as [Hv|[<-|Hv]].
    - rewrite List.Forall_forall in Hskip. now apply Hskip.
    - lia.
    - rewrite List.Forall_forall in Hlower. specialize (Hlower _ Hv). lia. }
  exists (length skipped), chosen.
  split; [exact Hwalk|]. split; [exact Hzero|]. split.
  - exists (newer ++ skipped), following. split; [exact Horder|].
    split; [|exact Htop]. cbn.
    rewrite Horder in Hsorted. now apply (proj1 (stock_queue_stamp_split _ _ _ _ Hsorted)).
  - intros v Hv Hnonassigned.
    destruct (Z_le_gt_dec (stamp v) (stamp chosen)) as [Hle|Hgt]; [exact Hle|].
    destruct (Htop v Hv ltac:(lia)) as (value & Hval & Hnonzero). congruence.
Qed.

(** The comparison in [Internal::unassign] only moves the cursor forward
    when the newly unassigned variable has higher VMTF priority. This keeps
    every variable before the resulting cursor assigned. *)
Theorem stock_queue_backtrack_preserves_cursor stamp assigned assigned' q order v :
  StronglySorted (fun a b => stamp b < stamp a) order ->
  stock_queue_cursor_covers stamp assigned q order ->
  In v order ->
  (forall w, w <> v -> assigned w -> assigned' w) ->
  stock_queue_cursor_covers stamp assigned' (stock_queue_backtrack_cursor stamp v q) order.
Proof.
  intros Hsorted (newer & older & Horder & Hcache & Hhigher) Hin Hunchanged.
  unfold stock_queue_backtrack_cursor.
  destruct (Z.ltb (QueueModel.q_bumped q) (stamp v)) eqn:Hcmp.
  - apply Z.ltb_lt in Hcmp. apply in_split in Hin as (before & after & Hsplit).
    exists before, after. split; [exact Hsplit|]. split.
    { cbn. rewrite Hsplit in Hsorted. now apply (proj1 (stock_queue_stamp_split _ _ _ _ Hsorted)). }
    intros w Hw Hstamp. cbn in Hstamp. apply Hunchanged.
    + intro Heq. subst w. lia.
    + apply Hhigher; [exact Hw|lia].
  - apply Z.ltb_ge in Hcmp. exists newer, older. split; [exact Horder|]. split; [exact Hcache|].
    intros w Hw Hstamp. apply Hunchanged.
    + intro Heq. subst w. lia.
    + now apply Hhigher.
Qed.

Definition stock_queue_bump_stamp (stamp : Z -> Z) (idx fresh : Z) :=
  fun v => if Z.eqb v idx then fresh else stamp v.

Definition stock_queue_bump_cursor (q : QueueModel.QueueState)
    (links : Z -> QueueModel.LinkState) (idx fresh : Z) (is_assigned : bool) :=
  if Z.eqb (QueueModel.lk_next (links idx)) 0 then q
  else
    let moved := move_to_front_queue q links idx in
    if is_assigned then moved else queue_with_cursor moved idx fresh.

Local Lemma in_after_front_move (idx : Z) before after v :
  In v (idx :: before ++ after) <-> In v (before ++ idx :: after).
Proof. simpl. repeat rewrite in_app_iff. simpl. tauto. Qed.

(** An assigned variable can be bumped while it is the cached cursor.
    Its new timestamp is higher, but the cached timestamp remains a lower
    bound. The threshold invariant accounts for this stock behavior. *)
Theorem stock_queue_bump_preserves_cursor stamp assigned q links before after idx fresh is_assigned :
  QueueModel.lk_next (links idx) <> 0 ->
  StronglySorted (fun a b => stamp b < stamp a) (before ++ idx :: after) ->
  StronglySorted (fun a b => stock_queue_bump_stamp stamp idx fresh b <
                             stock_queue_bump_stamp stamp idx fresh a)
    (idx :: before ++ after) ->
  stock_queue_cursor_covers stamp assigned q (before ++ idx :: after) ->
  (forall v, In v (before ++ idx :: after) -> stamp v < fresh) ->
  QueueModel.q_bumped q < fresh ->
  (is_assigned = true -> assigned idx) ->
  stock_queue_cursor_covers (stock_queue_bump_stamp stamp idx fresh) assigned
    (stock_queue_bump_cursor q links idx fresh is_assigned) (idx :: before ++ after).
Proof.
  intros Hnext Hold_sorted Hnew_sorted (newer & older & Horder & Hcache & Hhigher)
    Hfresh Hfresh_cache Hassigned.
  pose proof (move_to_front_keeps_cursor q links idx) as [Hcur Hstamp].
  unfold stock_queue_bump_cursor. apply Z.eqb_neq in Hnext. rewrite Hnext.
  destruct is_assigned.
  - assert (Hin : In (QueueModel.q_unassigned q) (idx :: before ++ after)).
    { apply in_after_front_move. rewrite Horder. apply in_or_app. right. now left. }
    apply in_split in Hin as (left & right & Hsplit).
    exists left, right. rewrite Hcur Hstamp. split; [exact Hsplit|]. split.
    + rewrite Hsplit in Hnew_sorted.
      pose proof (stock_queue_stamp_split _ _ _ _ Hnew_sorted) as [Hnewer _].
      rewrite Horder in Hold_sorted.
      pose proof (stock_queue_stamp_split _ _ _ _ Hold_sorted) as [_ Holder].
      rewrite List.Forall_forall in Hnewer.
      rewrite List.Forall_forall in Holder.
      rewrite List.Forall_forall in Hcache.
      apply List.Forall_forall. intros v Hv.
      specialize (Hnewer v Hv).
      assert (Hold : In v (before ++ idx :: after)).
      { apply in_after_front_move. rewrite Hsplit. apply in_or_app. now left. }
      unfold stock_queue_bump_stamp in Hnewer.
      unfold stock_queue_bump_stamp.
      destruct (Z.eqb v idx) eqn:Hv_idx; [exact Hfresh_cache|].
      destruct (Z.eqb (QueueModel.q_unassigned q) idx) eqn:Hcur_idx.
      * specialize (Hfresh v Hold). lia.
      * rewrite Horder in Hold. apply in_app_iff in Hold as [Hold|[<-|Hold]].
        -- now apply Hcache.
        -- lia.
        -- specialize (Holder v Hold). lia.
    + intros v Hv Habove. unfold stock_queue_bump_stamp in Habove.
      destruct (Z.eqb_spec v idx) as [-> | Hv_idx].
      * now apply Hassigned.
      * apply Hhigher; [now apply in_after_front_move|exact Habove].
  - exists [], (before ++ after). cbn. split; [reflexivity|].
    split; [constructor|]. unfold stock_queue_bump_stamp.
    intros v Hv Habove. destruct (Z.eqb_spec v idx) as [-> | Hv_idx]; [lia|].
    apply in_after_front_move in Hv. specialize (Hfresh v Hv). lia.
Qed.

Local Lemma strongly_sorted_drop_middle {A : Type} (R : A -> A -> Prop) before idx after :
  StronglySorted R (before ++ idx :: after) ->
  StronglySorted R (before ++ after).
Proof.
  induction before as [|v before IH]; simpl; intros Hsorted.
  - now apply StronglySorted_inv in Hsorted as [Hsorted _].
  - apply StronglySorted_inv in Hsorted as [Htail Hhead].
    constructor; [now apply IH|].
    rewrite List.Forall_forall in Hhead. apply List.Forall_forall.
    intros w Hw. apply Hhead.
    apply in_app_iff in Hw as [Hw|Hw]; apply in_or_app; [now left|right; now right].
Qed.

Local Lemma strongly_sorted_stamp_congr (stamp stamp' : Z -> Z) order :
  StronglySorted (fun a b => stamp b < stamp a) order ->
  (forall v, In v order -> stamp' v = stamp v) ->
  StronglySorted (fun a b => stamp' b < stamp' a) order.
Proof.
  induction order as [|v order IH]; intros Hsorted Hsame; [constructor|].
  apply StronglySorted_inv in Hsorted as [Htail Hhead].
  constructor.
  - apply IH; [exact Htail|]. intros w Hw. apply Hsame. now right.
  - rewrite List.Forall_forall in Hhead. apply List.Forall_forall.
    intros w Hw.
    rewrite (Hsame v (or_introl eq_refl)) (Hsame w (or_intror Hw)).
    now apply Hhead.
Qed.

Theorem stock_queue_bump_preserves_timestamp_order (stamp : Z -> Z) before after idx fresh :
  StronglySorted (fun a b => stamp b < stamp a) (before ++ idx :: after) ->
  List.NoDup (before ++ idx :: after) ->
  (forall v, In v (before ++ idx :: after) -> stamp v < fresh) ->
  StronglySorted (fun a b => stock_queue_bump_stamp stamp idx fresh b <
                             stock_queue_bump_stamp stamp idx fresh a)
    (idx :: before ++ after).
Proof.
  intros Hsorted Hnodup Hfresh.
  pose proof (NoDup_remove_2 _ _ _ Hnodup) as Habsent.
  assert (Hsame : forall v, In v (before ++ after) -> stock_queue_bump_stamp stamp idx fresh v = stamp v).
  { intros v Hv. unfold stock_queue_bump_stamp. destruct (Z.eqb_spec v idx) as [->|]; [tauto|reflexivity]. }
  constructor.
  - apply (strongly_sorted_stamp_congr stamp); [now apply (strongly_sorted_drop_middle _ _ idx)|exact Hsame].
  - apply List.Forall_forall. intros v Hv. rewrite (Hsame v Hv).
    unfold stock_queue_bump_stamp. rewrite Z.eqb_refl.
    apply Hfresh. apply in_after_front_move. now right.
Qed.

(** The nontrivial conflict-bump case preserves the linked traversal, strict
    timestamp order, and the cache invariant in the same post-state. *)
Theorem stock_queue_bump_preserves_invariants
    n q links stamp assigned prefix near idx suffix fresh is_assigned :
  let old_order := prefix ++ near :: idx :: suffix in
  let new_order := idx :: prefix ++ near :: suffix in
  let new_stamp := stock_queue_bump_stamp stamp idx fresh in
  let new_queue := stock_queue_bump_cursor q links idx fresh is_assigned in
  QueueModel.queue_wf n q links ->
  List.Forall (fun v => 1 <= v <= n) old_order ->
  QueueModel.predecessor_path links (QueueModel.q_last q) old_order ->
  StronglySorted (fun a b => stamp b < stamp a) old_order ->
  stock_queue_cursor_covers stamp assigned q old_order ->
  (forall v, In v old_order -> stamp v < fresh) ->
  QueueModel.q_bumped q < fresh ->
  (is_assigned = true -> assigned idx) ->
  QueueModel.predecessor_path (move_to_front_links q links idx)
    (QueueModel.q_last new_queue) new_order /\
  StronglySorted (fun a b => new_stamp b < new_stamp a) new_order /\
  List.NoDup new_order /\
  stock_queue_cursor_covers new_stamp assigned new_queue new_order.
Proof.
  cbn zeta. intros Hwf Hranges Hpath Hsorted Hcache Hfresh Hfresh_cache Hassigned.
  pose proof (predecessor_path_nodup _ _ _ Hpath) as Hnodup.
  pose proof (predecessor_path_next_points_back _ _ _ _ _ _ _ Hwf Hranges Hpath) as Hnext.
  assert (Hnear : near <> 0).
  { revert Hpath. generalize (QueueModel.q_last q). clear.
    induction prefix as [|v prefix IH]; intros cursor Hpath; simpl in Hpath.
    - lia.
    - apply (IH (QueueModel.lk_prev (links v))). tauto. }
  assert (Hbranch : Z.eqb (QueueModel.lk_next (links idx)) 0 = false).
  { rewrite Hnext. now apply Z.eqb_neq. }
  split.
  { unfold stock_queue_bump_cursor. rewrite Hbranch.
    destruct is_assigned; apply bump_queue_preserves_predecessor_order; assumption. }
  assert (Horder : prefix ++ near :: idx :: suffix = (prefix ++ [near]) ++ idx :: suffix).
  { now rewrite <- app_assoc. }
  assert (Hnew_order : prefix ++ near :: suffix = (prefix ++ [near]) ++ suffix).
  { now rewrite <- app_assoc. }
  rewrite Horder in Hnodup.
  assert (Hnew_sorted : StronglySorted (fun a b =>
    stock_queue_bump_stamp stamp idx fresh b < stock_queue_bump_stamp stamp idx fresh a)
    (idx :: (prefix ++ [near]) ++ suffix)).
  { apply stock_queue_bump_preserves_timestamp_order.
    - now rewrite <- Horder.
    - exact Hnodup.
    - now rewrite <- Horder. }
  split; [now rewrite Hnew_order|].
  split.
  { rewrite Hnew_order. constructor.
    - now apply (NoDup_remove_2 _ _ _ Hnodup).
    - now apply (NoDup_remove_1 _ _ _ Hnodup). }
  rewrite Hnew_order. apply stock_queue_bump_preserves_cursor.
  - now rewrite Hnext.
  - now rewrite <- Horder.
  - exact Hnew_sorted.
  - now rewrite <- Horder.
  - now rewrite <- Horder.
  - exact Hfresh_cache.
  - exact Hassigned.
Qed.
