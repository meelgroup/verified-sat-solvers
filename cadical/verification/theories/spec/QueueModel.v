(*
 * Layer 0: Abstract VMTF Decision Queue Model (CaDiCaL::Queue / Link)
 *
 * Pure mathematical invariants for the doubly-linked decision queue.
 *)
From Stdlib Require Import List ZArith Lia.

Import ListNotations.

Open Scope Z_scope.

Module QueueModel.

  Record LinkState : Set := mkLink {
    lk_prev : Z;
    lk_next : Z;
  }.

  Record QueueState : Set := mkQueue {
    q_first      : Z;
    q_last       : Z;
    q_unassigned : Z;
    q_bumped     : Z;
  }.

  Definition empty_queue : QueueState := {|
    q_first      := 0;
    q_last       := 0;
    q_unassigned := 0;
    q_bumped     := 0;
  |}.

  (** Well-formed doubly-linked VMTF queue over variable indices [1..n]. *)
  Record queue_wf (n : Z) (q : QueueState) (links : Z -> LinkState) : Prop := {
    qwf_first_range : 0 <= q.(q_first) <= n;
    qwf_last_range  : 0 <= q.(q_last) <= n;
    qwf_empty_iff   : q.(q_first) = 0 <-> q.(q_last) = 0;
    qwf_first_prev  : q.(q_first) <> 0 -> (links q.(q_first)).(lk_prev) = 0;
    qwf_last_next   : q.(q_last) <> 0 -> (links q.(q_last)).(lk_next) = 0;
    qwf_next_sym    : forall x y, 1 <= x <= n -> 1 <= y <= n ->
                        (links x).(lk_next) = y <-> (links y).(lk_prev) = x;
  }.

  Lemma empty_queue_wf n :
    0 <= n ->
    queue_wf n empty_queue (fun _ => mkLink 0 0).
  Proof.
    intros Hn. constructor; simpl; try lia; try tauto; try discriminate.
  Qed.

  (** Functional model of [Queue::enqueue] on a fresh unlinked index [idx]. *)
  Definition upd_link (links : Z -> LinkState) (k : Z) (v : LinkState) : Z -> LinkState :=
    fun x => if Z.eqb x k then v else links x.

  Definition enqueue_queue (q : QueueState) (idx : Z) : QueueState := {|
    q_first      := if Z.eqb q.(q_last) 0 then idx else q.(q_first);
    q_last       := idx;
    q_unassigned := q.(q_unassigned);
    q_bumped     := q.(q_bumped);
  |}.

  Definition enqueue_links (q : QueueState) (links : Z -> LinkState) (idx : Z) : Z -> LinkState :=
    let l1 := upd_link links idx (mkLink q.(q_last) 0) in
    if Z.eqb q.(q_last) 0 then l1
    else upd_link l1 q.(q_last) (mkLink (links q.(q_last)).(lk_prev) idx).

  Lemma enqueue_preserves_wf n q links idx :
    queue_wf n q links ->
    1 <= idx <= n ->
    idx <> q.(q_first) ->
    idx <> q.(q_last) ->
    (links idx).(lk_prev) = 0 ->
    (links idx).(lk_next) = 0 ->
    (forall x, 1 <= x <= n -> (links x).(lk_next) <> idx /\ (links x).(lk_prev) <> idx) ->
    queue_wf n (enqueue_queue q idx) (enqueue_links q links idx).
  Proof.
    intros Hwf Hidx Hnf Hnl Hip Hin Hfresh.
    destruct Hwf.
    unfold enqueue_queue, enqueue_links, upd_link.
    destruct (Z.eqb_spec (q_last q) 0) as [Hlast0 | Hlastnz].
    - assert (Hfirst0 : q_first q = 0) by (apply qwf_empty_iff0; exact Hlast0).
      constructor; simpl; try lia.
      + intros _. rewrite Z.eqb_refl. simpl. exact Hlast0.
      + intros _. rewrite Z.eqb_refl. reflexivity.
      + intros x y Hx Hy.
        destruct (Z.eqb_spec x idx) as [->|Hxi]; destruct (Z.eqb_spec y idx) as [->|Hyi]; simpl.
        * split; lia.
        * split; [lia|intros Hyx; destruct (Hfresh y Hy) as [_ Hp]; congruence].
        * split; [intros Hxy; destruct (Hfresh x Hx) as [Hn _]; congruence|lia].
        * apply qwf_next_sym0; assumption.
    - assert (Hfirstnz : q_first q <> 0) by (intros H0; apply Hlastnz; apply qwf_empty_iff0; exact H0).
      constructor; simpl; try lia.
      + intros _.
        destruct (Z.eqb_spec (q_first q) (q_last q)) as [Heq|Hne]; simpl.
        * rewrite <- Heq. apply qwf_first_prev0; exact Hfirstnz.
        * destruct (Z.eqb_spec (q_first q) idx) as [Heq2|Hne2]; [lia|].
          apply qwf_first_prev0; exact Hfirstnz.
      + intros _.
        destruct (Z.eqb_spec idx (q_last q)) as [Heq|Hne]; [lia|].
        rewrite Z.eqb_refl. reflexivity.
      + intros x y Hx Hy.
        destruct (Z.eqb_spec x (q_last q)) as [Hxl|Hxl];
        destruct (Z.eqb_spec y (q_last q)) as [Hyl|Hyl];
        destruct (Z.eqb_spec x idx) as [Hxi|Hxi];
        destruct (Z.eqb_spec y idx) as [Hyi|Hyi]; simpl in *; try lia; subst.
        all: try (split; intros _; reflexivity).
        all: try (split; [lia|intros Hp; pose proof (qwf_last_next0 Hlastnz);
                  pose proof (proj2 (qwf_next_sym0 (q_last q) (q_last q) ltac:(lia) ltac:(lia)) Hp); lia]).
        all: try (split; [lia|intros Hp; pose proof (qwf_last_next0 Hlastnz);
                  pose proof (proj2 (qwf_next_sym0 (q_last q) y ltac:(lia) ltac:(lia)) Hp); lia]).
        all: try (split; [lia|intros Hp; destruct (Hfresh (q_last q) ltac:(lia)) as [_ Hpf]; congruence]).
        all: try (split; [lia|intros Hp; destruct (Hfresh y ltac:(lia)) as [_ Hpf]; congruence]).
        all: try (split; [intros Hn; destruct (Hfresh x ltac:(lia)) as [Hnf' _]; congruence|lia]).
        all: try (apply qwf_next_sym0; assumption).
  Qed.

  (** The backward chain beginning at [cursor], with zero as its sentinel.
      This is a global invariant in addition to the local link symmetry in
      [queue_wf]. In particular a nonempty path cannot reach zero early. *)
  Fixpoint predecessor_path (links : Z -> LinkState) (cursor : Z)
      (vars : list Z) : Prop :=
    match vars with
    | [] => cursor = 0
    | v :: rest =>
        cursor = v /\ 0 < v /\ predecessor_path links (lk_prev (links v)) rest
    end.

  Lemma enqueue_keeps_other_predecessors q links idx v :
    v <> idx ->
    lk_prev (enqueue_links q links idx v) = lk_prev (links v).
  Proof.
    intros Hdistinct. unfold enqueue_links, upd_link.
    destruct (Z.eqb (q_last q) 0).
    - rewrite (proj2 (Z.eqb_neq v idx) Hdistinct). reflexivity.
    - destruct (Z.eqb_spec v (q_last q)) as [-> | Htail]; simpl; [reflexivity |].
      rewrite (proj2 (Z.eqb_neq v idx) Hdistinct). reflexivity.
  Qed.

  Lemma enqueue_preserves_predecessor_path q links idx vars :
    forall cursor,
      predecessor_path links cursor vars ->
      ~ In idx vars ->
      predecessor_path (enqueue_links q links idx) cursor vars.
  Proof.
    induction vars as [| v vars IH]; intros cursor Hpath Hfresh; [exact Hpath |].
    destruct Hpath as (-> & Hpositive & Hpath).
    simpl in Hfresh.
    assert (Hdistinct : v <> idx) by tauto.
    simpl. split; [reflexivity |]. split; [exact Hpositive |].
    rewrite enqueue_keeps_other_predecessors by exact Hdistinct.
    apply IH; tauto.
  Qed.

  Lemma enqueue_extends_predecessor_path q links idx vars :
    predecessor_path links (q_last q) vars ->
    0 < idx ->
    idx <> q_last q ->
    ~ In idx vars ->
    predecessor_path (enqueue_links q links idx) (q_last (enqueue_queue q idx)) (idx :: vars).
  Proof.
    intros Hpath Hpositive Hdistinct Hfresh.
    assert (Hprev : lk_prev (enqueue_links q links idx idx) = q_last q).
    { unfold enqueue_links, upd_link.
      destruct (Z.eqb (q_last q) 0).
      - rewrite Z.eqb_refl. reflexivity.
      - rewrite (proj2 (Z.eqb_neq idx (q_last q)) Hdistinct), Z.eqb_refl.
        reflexivity. }
    simpl. split; [reflexivity |]. split; [exact Hpositive |].
    rewrite Hprev.
    apply enqueue_preserves_predecessor_path; assumption.
  Qed.

  (** Functional model of the backward walk in
      [Internal::next_decision_variable_on_queue]. Fuel is the size of the
      available chain and bounds the proof, with no C++ counterpart. *)
  Fixpoint search_predecessors (fuel : nat) (links : Z -> LinkState)
      (value : Z -> Z) (cursor : Z) : option (Z * nat) :=
    match fuel with
    | O => None
    | S remaining =>
        if Z.eqb (value cursor) 0 then Some (cursor, O)
        else
          match search_predecessors remaining links value (lk_prev (links cursor)) with
          | None => None
          | Some (v, skipped) => Some (v, S skipped)
          end
    end.

  Lemma search_predecessors_first_unassigned links value assigned chosen suffix :
    forall cursor fuel,
      predecessor_path links cursor (assigned ++ chosen :: suffix) ->
      Forall (fun v => value v <> 0) assigned ->
      value chosen = 0 ->
      (length assigned < fuel)%nat ->
      0 < chosen /\
      search_predecessors fuel links value cursor = Some (chosen, length assigned).
  Proof.
    induction assigned as [| v assigned IH]; intros cursor fuel Hpath Hassigned Hchosen Hfuel;
      destruct fuel as [| fuel]; try (simpl in Hfuel; lia).
    - destruct Hpath as (-> & Hpositive & _).
      split; [exact Hpositive |]. simpl. rewrite Hchosen. reflexivity.
    - destruct Hpath as (-> & _ & Hrest).
      apply Forall_cons_iff in Hassigned as [Hv Hassigned].
      simpl in Hfuel.
      destruct (IH _ fuel Hrest Hassigned Hchosen ltac:(lia)) as [Hpositive Hsearch].
      split; [exact Hpositive |].
      simpl. apply Z.eqb_neq in Hv. rewrite Hv, Hsearch. reflexivity.
  Qed.

  Corollary queue_cursor_first_unassigned q links value assigned chosen suffix :
    predecessor_path links (q_unassigned q) (assigned ++ chosen :: suffix) ->
    Forall (fun v => value v <> 0) assigned ->
    value chosen = 0 ->
    0 < chosen /\
    search_predecessors (length (assigned ++ chosen :: suffix)) links value (q_unassigned q) =
      Some (chosen, length assigned).
  Proof.
    intros Hpath Hassigned Hchosen.
    eapply search_predecessors_first_unassigned; [exact Hpath | exact Hassigned | exact Hchosen |].
    rewrite length_app. simpl. lia.
  Qed.

End QueueModel.
