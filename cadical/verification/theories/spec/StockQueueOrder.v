From Stdlib Require Import List ZArith Lia.
From CaDiCaLVerif.spec Require Import QueueModel.

Import ListNotations QueueModel.
Open Scope Z_scope.

(** The pointer updates of [Queue::dequeue]. The removed node's own link
    can remain stale until [Queue::enqueue] overwrites it. *)
Definition dequeue_queue (q : QueueState) (link : LinkState) : QueueState :=
  mkQueue (if Z.eqb (lk_prev link) 0 then lk_next link else q_first q)
          (if Z.eqb (lk_next link) 0 then lk_prev link else q_last q)
          (q_unassigned q) (q_bumped q).

Definition dequeue_links (links : Z -> LinkState) (idx : Z) : Z -> LinkState :=
  let older := lk_prev (links idx) in
  let newer := lk_next (links idx) in
  let first_write :=
    if Z.eqb older 0 then links
    else upd_link links older (mkLink (lk_prev (links older)) newer) in
  if Z.eqb newer 0 then first_write
  else upd_link first_write newer (mkLink older (lk_next (first_write newer))).

Lemma dequeue_touched_links links idx :
  let older := lk_prev (links idx) in
  let newer := lk_next (links idx) in
  older <> idx ->
  newer <> idx ->
  ((older <> newer) \/ (older = 0)) ->
  let result := dequeue_links links idx in
  result idx = links idx /\
  (older <> 0 -> result older = mkLink (lk_prev (links older)) newer) /\
  (newer <> 0 -> result newer = mkLink older (lk_next (links newer))) /\
  (forall v, v <> older -> v <> newer -> result v = links v).
Proof.
  cbn zeta. intros Holder_idx Hnewer_idx Hdistinct.
  unfold dequeue_links, upd_link.
  set (older := lk_prev (links idx)) in *.
  set (newer := lk_next (links idx)) in *.
  destruct (Z.eqb_spec newer 0) as [Hnewer | Hnewer];
    destruct (Z.eqb_spec older 0) as [Holder | Holder].
  - repeat split; congruence.
  - rewrite (proj2 (Z.eqb_neq idx older) ltac:(congruence)), Z.eqb_refl.
    repeat split; try congruence.
    intros v Hnot_old _. now rewrite (proj2 (Z.eqb_neq v older) Hnot_old).
  - rewrite (proj2 (Z.eqb_neq idx newer) ltac:(congruence)), Z.eqb_refl.
    repeat split; try congruence.
    intros v _ Hnot_new. now rewrite (proj2 (Z.eqb_neq v newer) Hnot_new).
  - assert (Hneq : older <> newer) by tauto.
    rewrite (proj2 (Z.eqb_neq idx newer) ltac:(congruence)).
    rewrite (proj2 (Z.eqb_neq idx older) ltac:(congruence)).
    rewrite (proj2 (Z.eqb_neq older newer) Hneq), !Z.eqb_refl.
    rewrite (proj2 (Z.eqb_neq newer older) ltac:(congruence)).
    repeat split; try reflexivity.
    intros v Hnot_old Hnot_new.
    now rewrite (proj2 (Z.eqb_neq v newer) Hnot_new), (proj2 (Z.eqb_neq v older) Hnot_old).
Qed.

Definition move_to_front_queue (q : QueueState) (links : Z -> LinkState) (idx : Z) : QueueState :=
  if Z.eqb (lk_next (links idx)) 0 then q
  else enqueue_queue (dequeue_queue q (links idx)) idx.

Definition move_to_front_links (q : QueueState) (links : Z -> LinkState) (idx : Z) : Z -> LinkState :=
  if Z.eqb (lk_next (links idx)) 0 then links
  else enqueue_links (dequeue_queue q (links idx)) (dequeue_links links idx) idx.

Local Lemma dequeue_predecessor links idx v :
  lk_prev (dequeue_links links idx v) =
  if (negb (Z.eqb (lk_next (links idx)) 0) && Z.eqb v (lk_next (links idx)))%bool
  then lk_prev (links idx)
  else lk_prev (links v).
Proof.
  unfold dequeue_links.
  set (older := lk_prev (links idx)).
  set (newer := lk_next (links idx)).
  set (first_write := if Z.eqb older 0 then links
    else upd_link links older (mkLink (lk_prev (links older)) newer)).
  assert (Hprev : lk_prev (first_write v) = lk_prev (links v)).
  { unfold first_write, upd_link. destruct (Z.eqb older 0).
    - reflexivity.
    - destruct (Z.eqb_spec v older) as [->|]; reflexivity. }
  destruct (Z.eqb newer 0); simpl; [exact Hprev|].
  unfold upd_link. destruct (Z.eqb v newer); simpl; [reflexivity|exact Hprev].
Qed.

Lemma predecessor_path_same_links links links' order :
  forall cursor,
    predecessor_path links cursor order ->
    (forall v, In v order -> lk_prev (links' v) = lk_prev (links v)) ->
    predecessor_path links' cursor order.
Proof.
  induction order as [| v order IH]; intros cursor Hpath Hsame.
  - exact Hpath.
  - simpl in Hpath |- *. destruct Hpath as (-> & Hpos & Hpath).
    split; [reflexivity|]. split; [exact Hpos|].
    rewrite Hsame by now left. apply IH; [exact Hpath|].
    intros x Hx. apply Hsame. now right.
Qed.

Local Lemma predecessor_path_remove_below links links' prefix near idx suffix :
  forall cursor,
    predecessor_path links cursor (prefix ++ near :: idx :: suffix) ->
    ~ In near (prefix ++ suffix) ->
    (forall v, v <> near -> lk_prev (links' v) = lk_prev (links v)) ->
    lk_prev (links' near) = lk_prev (links idx) ->
    predecessor_path links' cursor (prefix ++ near :: suffix).
Proof.
  induction prefix as [| v prefix IH]; intros cursor Hpath Hfresh Hsame Hnear.
  - simpl in Hpath |- *. destruct Hpath as (-> & Hpos & _ & _ & Hpath).
    split; [reflexivity|]. split; [exact Hpos|]. rewrite Hnear.
    apply (predecessor_path_same_links links); [exact Hpath|].
    intros v Hv. apply Hsame. intro Heq. subst v. contradiction.
  - simpl in Hpath, Hfresh |- *. destruct Hpath as (-> & Hpos & Hpath).
    split; [reflexivity|]. split; [exact Hpos|].
    rewrite Hsame by tauto. apply IH; tauto.
Qed.

Local Lemma predecessor_path_positive links cursor order :
  predecessor_path links cursor order -> Forall (fun v => 0 < v) order.
Proof.
  revert cursor. induction order as [|v order IH]; intros cursor Hpath; [constructor|].
  destruct Hpath as (_ & Hpos & Hpath). constructor; [exact Hpos|eauto].
Qed.

Local Lemma predecessor_path_unique links :
  forall order other cursor,
    predecessor_path links cursor order ->
    predecessor_path links cursor other ->
    order = other.
Proof.
  induction order as [|v order IH]; intros [|w other] cursor Hpath Hother;
    simpl in Hpath, Hother.
  - reflexivity.
  - lia.
  - lia.
  - destruct Hpath as (-> & _ & Hpath). destruct Hother as (Heq & _ & Hother).
    subst w. f_equal. eauto.
Qed.

Lemma predecessor_path_at_suffix links prefix v suffix cursor :
  predecessor_path links cursor (prefix ++ v :: suffix) ->
  predecessor_path links v (v :: suffix).
Proof.
  revert cursor. induction prefix as [|x prefix IH]; intros cursor Hpath;
    simpl in Hpath.
  - destruct Hpath as (-> & Hpos & Hpath). now repeat split.
  - destruct Hpath as (_ & _ & Hpath). eauto.
Qed.

Lemma predecessor_path_nodup links order cursor :
  predecessor_path links cursor order -> NoDup order.
Proof.
  revert cursor. induction order as [|v order IH]; intros cursor Hpath; [constructor|].
  destruct Hpath as (-> & Hpos & Hpath). constructor; [|eauto].
  intro Hin. destruct (in_split _ _ Hin) as (before & after & ->).
  assert (Hfull : predecessor_path links v (v :: before ++ v :: after)).
  { simpl. auto. }
  pose proof (predecessor_path_at_suffix _ _ _ _ _ Hpath) as Hsuffix.
  pose proof (predecessor_path_unique _ _ _ _ Hfull Hsuffix) as Heq.
  apply (f_equal (@length Z)) in Heq. simpl in Heq. rewrite length_app in Heq. simpl in Heq. lia.
Qed.

Lemma predecessor_path_next_points_back n q links prefix near idx suffix :
  queue_wf n q links ->
  Forall (fun v => 1 <= v <= n) (prefix ++ near :: idx :: suffix) ->
  predecessor_path links (q_last q) (prefix ++ near :: idx :: suffix) ->
  lk_next (links idx) = near.
Proof.
  intros Hwf Hranges Hpath.
  apply Forall_app in Hranges as [_ Hranges].
  apply Forall_cons_iff in Hranges as [Hnear Hranges].
  apply Forall_cons_iff in Hranges as [Hidx _].
  apply predecessor_path_at_suffix in Hpath.
  apply (proj2 (qwf_next_sym n q links Hwf idx near Hidx Hnear)).
  simpl in Hpath. tauto.
Qed.

(** The case exercised by [Internal::bump_queue] when the variable is
    below the tail. The rest of the priority order is preserved exactly. *)
Theorem bump_queue_preserves_predecessor_order q links prefix near idx suffix :
  predecessor_path links (q_last q) (prefix ++ near :: idx :: suffix) ->
  NoDup (prefix ++ near :: idx :: suffix) ->
  lk_next (links idx) = near ->
  predecessor_path (move_to_front_links q links idx)
    (q_last (move_to_front_queue q links idx)) (idx :: prefix ++ near :: suffix).
Proof.
  intros Hpath Hdistinct Hnext.
  pose proof (predecessor_path_positive _ _ _ Hpath) as Hpositive.
  apply Forall_app in Hpositive as [_ Hpositive].
  apply Forall_cons_iff in Hpositive as [Hnear_pos Hremaining].
  apply Forall_cons_iff in Hremaining as [Hidx_pos _].
  assert (Hnear_fresh : ~ In near (prefix ++ suffix)).
  { apply NoDup_remove_2 in Hdistinct.
    intro Hbad. apply Hdistinct.
    apply in_app_iff in Hbad as [Hleft | Hright]; apply in_app_iff; [now left|].
    right. now right. }
  assert (Hidx_fresh : ~ In idx (prefix ++ near :: suffix)).
  { replace (prefix ++ near :: idx :: suffix) with ((prefix ++ [near]) ++ idx :: suffix)
      in Hdistinct by (rewrite <- app_assoc; reflexivity).
    apply NoDup_remove_2 in Hdistinct. rewrite <- app_assoc in Hdistinct. exact Hdistinct. }
  assert (Htail : q_last q <> idx).
  { destruct prefix as [|v prefix].
    - simpl in Hpath. destruct Hpath as (-> & _ & _).
      intro Heq. subst near. apply Hidx_fresh. now left.
    - simpl in Hpath. destruct Hpath as (-> & _ & _).
      intro Heq. subst v. apply Hidx_fresh. now left. }
  assert (Hnonzero : Z.eqb (lk_next (links idx)) 0 = false)
    by (rewrite Hnext; apply Z.eqb_neq; lia).
  assert (Hlast : q_last (dequeue_queue q (links idx)) = q_last q)
    by (unfold dequeue_queue; simpl; rewrite Hnonzero; reflexivity).
  unfold move_to_front_queue, move_to_front_links. rewrite Hnonzero.
  apply enqueue_extends_predecessor_path.
  - rewrite Hlast.
    apply (predecessor_path_remove_below links _ _ _ _ _ _ Hpath Hnear_fresh).
    + intros v Hv. rewrite dequeue_predecessor, Hnonzero, Hnext. simpl.
      rewrite (proj2 (Z.eqb_neq v near) Hv). reflexivity.
    + rewrite dequeue_predecessor, Hnonzero, Hnext, Z.eqb_refl. reflexivity.
  - exact Hidx_pos.
  - rewrite Hlast. congruence.
  - exact Hidx_fresh.
Qed.

Lemma bump_queue_tail_unchanged q links :
  lk_next (links (q_last q)) = 0 ->
  move_to_front_queue q links (q_last q) = q /\
  move_to_front_links q links (q_last q) = links.
Proof.
  intros H. unfold move_to_front_queue, move_to_front_links. rewrite H. auto.
Qed.

Lemma move_to_front_keeps_cursor q links idx :
  q_unassigned (move_to_front_queue q links idx) = q_unassigned q /\
  q_bumped (move_to_front_queue q links idx) = q_bumped q.
Proof.
  unfold move_to_front_queue. destruct (Z.eqb (lk_next (links idx)) 0);
    split; reflexivity.
Qed.
