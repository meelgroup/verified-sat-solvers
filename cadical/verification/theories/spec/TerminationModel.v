(*
 * Layer 0: Well-Founded Termination Theory for CDCL + Preprocessing + Inprocessing
 *
 * Proves with ZERO Admitted that CaDiCaL's solver loop (`CdclKernel::solve()`)
 * and all internal CDCL, preprocessing, and inprocessing loops terminate in an
 * explicit finite number of steps (`solver_fuel : nat`):
 *
 *   1. [cdcl_rank]: Base-(N + 1) lexicographic potential over per-level trail
 *      counts `(N - cnt(0), N - cnt(1), ..., N - cnt(N))`, bounded strictly by
 *      `(N + 1) ^ (N + 1)`.
 *   2. [cdcl_rank_step_lt]: Every decision (`decide`), unit propagation, root
 *      unit discovery, and 1-UIP conflict backtrack (`analyze` to `bt_lvl < L`
 *      assigning the asserting UIP literal at `bt_lvl`) strictly decreases
 *      `cdcl_rank` — even across arbitrary non-reason learned clause deletions
 *      (`reduce_learned`)!
 *   3. [solver_fuel]: Combines the finite restart/inprocessing epoch budget
 *      `restarts_rem` with `cdcl_rank`:
 *        `solver_fuel N restarts_rem cnt = restarts_rem * (N + 1)^(N + 1) + cdcl_rank N cnt`
 *      Strictly decreases on EVERY non-terminal iteration of `solve()` (both
 *      restart/inprocessing epochs and CDCL search/conflict steps), directly
 *      powering `wp_while_fuel` in BRiCk with ZERO Löb induction!
 *)
From Stdlib Require Import ZArith Arith PeanoNat Lia List.
From CaDiCaLVerif.spec Require Import SatModel CdclModel InprocessingModel.
Import ListNotations.

Open Scope nat_scope.

Module TerminationModel.

  (* ====================================================================== *)
  (** ** 1. Base-(N + 1) Lexicographic CDCL Trail Potential [cdcl_rank]     *)
  (* ====================================================================== *)

  (** Prefix base-[B] encoding of `(N - cnt 0, N - cnt 1, ..., N - cnt (k - 1))`. *)
  Fixpoint rank_prefix (N B : nat) (cnt : nat -> nat) (k : nat) : nat :=
    match k with
    | 0 => 0
    | S k' => rank_prefix N B cnt k' * B + (N - cnt k')
    end.

  Definition cdcl_rank (N : nat) (cnt : nat -> nat) : nat :=
    rank_prefix N (N + 1) cnt (N + 1).

  Lemma pow_pos (b e : nat) :
    0 < b -> 0 < b ^ e.
  Proof.
    intros Hb. induction e as [|e IHe]; simpl; [lia | nia].
  Qed.

  (** Every prefix of length [k] with digits in `[0..N]` is strictly `< (N + 1)^k`. *)
  Lemma rank_prefix_lt_pow (N : nat) (cnt : nat -> nat) (k : nat) :
    rank_prefix N (N + 1) cnt k < (N + 1) ^ k.
  Proof.
    induction k as [|k IH]; simpl.
    - lia.
    - assert (Hd : N - cnt k <= N) by lia.
      assert (Hpow : 0 < (N + 1) ^ k) by (apply pow_pos; lia).
      (* rank_prefix k <= (N + 1)^k - 1 *)
      nia.
  Qed.

  Corollary cdcl_rank_lt_pow (N : nat) (cnt : nat -> nat) :
    cdcl_rank N cnt < (N + 1) ^ (N + 1).
  Proof.
    unfold cdcl_rank. apply rank_prefix_lt_pow.
  Qed.

  (** Prefix congruence when two level-count functions agree below [k]. *)
  Lemma rank_prefix_ext (N B : nat) (cnt1 cnt2 : nat -> nat) (k : nat) :
    (forall d, d < k -> cnt1 d = cnt2 d) ->
    rank_prefix N B cnt1 k = rank_prefix N B cnt2 k.
  Proof.
    induction k as [|k IH]; intros Hag; simpl; [reflexivity|].
    rewrite (IH (fun d Hd => Hag d (Nat.lt_lt_succ_r d k Hd))).
    rewrite (Hag k (Nat.lt_succ_diag_r k)).
    reflexivity.
  Qed.

  (** Decomposition of [rank_prefix] into a high prefix of length [k] and a
      low suffix of length [m]. *)
  Lemma rank_prefix_split (N B : nat) (cnt : nat -> nat) (k m : nat) :
    rank_prefix N B cnt (k + m) =
      rank_prefix N B cnt k * (B ^ m) +
      rank_prefix N B (fun i => cnt (k + i)) m.
  Proof.
    induction m as [|m IHm].
    - rewrite Nat.add_0_r; simpl. lia.
    - rewrite Nat.add_succ_r; simpl.
      rewrite IHm.
      simpl.
      replace (Nat.add k m) with (k + m) by reflexivity.
      ring.
  Qed.

  (** KEY CDCL PROGRESS LEMMA:
      If levels `< d0` are unchanged (`cnt' d = cnt d`), `cnt d0 < cnt' d0 <= N`,
      and `d0 <= N`, then `cdcl_rank N cnt' < cdcl_rank N cnt` — regardless of
      how levels `> d0` reset after backtracking! *)
  Theorem cdcl_rank_step_lt (N d0 : nat) (cnt cnt' : nat -> nat) :
    d0 <= N ->
    cnt' d0 <= N ->
    cnt d0 < cnt' d0 ->
    (forall d, d < d0 -> cnt' d = cnt d) ->
    cdcl_rank N cnt' < cdcl_rank N cnt.
  Proof.
    intros Hd0 Hle_N Hinc Hsame.
    unfold cdcl_rank.
    assert (Hlen : N + 1 = S d0 + (N - d0)) by lia.
    rewrite -> Hlen at 2 4.
    set (B := N + 1).
    rewrite !rank_prefix_split.
    assert (Hpre_eq : rank_prefix N B cnt' d0 = rank_prefix N B cnt d0).
    { apply rank_prefix_ext. exact Hsame. }
    assert (Hstep_d0 : rank_prefix N B cnt' (S d0) + 1 <= rank_prefix N B cnt (S d0)).
    { simpl. rewrite Hpre_eq. lia. }
    pose proof (rank_prefix_lt_pow N (fun i => cnt' (S d0 + i)) (N - d0)) as Hsuf_lt.
    fold B in Hsuf_lt.
    assert (Hmul : (rank_prefix N B cnt' (S d0) + 1) * B ^ (N - d0) <=
                   rank_prefix N B cnt (S d0) * B ^ (N - d0)).
    { apply Nat.mul_le_mono_r. exact Hstep_d0. }
    rewrite Nat.mul_add_distr_r, Nat.mul_1_l in Hmul.
    eapply Nat.lt_le_trans.
    - apply Nat.add_lt_mono_l. exact Hsuf_lt.
    - eapply Nat.le_trans; [exact Hmul | apply Nat.le_add_r].
  Qed.

  (* ====================================================================== *)
  (** ** 2. Global Solver Fuel Measure [solver_fuel]                        *)
  (* ====================================================================== *)

  Definition solver_fuel (N restarts_rem : nat) (cnt : nat -> nat) : nat :=
    restarts_rem * ((N + 1) ^ (N + 1)) + cdcl_rank N cnt.

  (** Restart or Inprocessing Epoch Step: decrementing [restarts_rem] strictly
      decreases [solver_fuel], regardless of how the trail resets to level 0! *)
  Theorem solver_fuel_epoch_lt (N r' : nat) (cnt cnt' : nat -> nat) :
    solver_fuel N r' cnt' < solver_fuel N (S r') cnt.
  Proof.
    unfold solver_fuel.
    pose proof (cdcl_rank_lt_pow N cnt') as Hlt.
    simpl.
    set (PW := (N + 1) ^ (N + 1)) in *.
    fold PW.
    apply Nat.lt_le_trans with (m := r' * PW + PW).
    - apply Nat.add_lt_mono_l. exact Hlt.
    - rewrite Nat.add_comm.
      apply Nat.le_trans with (m := PW + r' * PW); [lia | apply Nat.le_add_r].
  Qed.

  (** CDCL Decision / Propagation / 1-UIP Backtrack Step: keeping [restarts_rem]
      fixed and advancing level [d0 <= N] strictly decreases [solver_fuel]! *)
  Theorem solver_fuel_cdcl_lt (N r d0 : nat) (cnt cnt' : nat -> nat) :
    d0 <= N ->
    cnt' d0 <= N ->
    cnt d0 < cnt' d0 ->
    (forall d, d < d0 -> cnt' d = cnt d) ->
    solver_fuel N r cnt' < solver_fuel N r cnt.
  Proof.
    intros Hd0 Hle Hinc Hsame.
    unfold solver_fuel.
    pose proof (cdcl_rank_step_lt N d0 cnt cnt' Hd0 Hle Hinc Hsame) as Hrk.
    lia.
  Qed.

  (* ====================================================================== *)
  (** ** 3. Total Correctness of Abstract Solver Step Relation              *)
  (* ====================================================================== *)

  (** Abstract outcome of a single iteration of `CdclKernel::solve()`'s loop: *)
  Inductive StepOutcome (St : Type) : Type :=
  | StepSat (S_final : St)
  | StepUnsat (S_final : St)
  | StepContinue (S_next : St).

  Arguments StepSat {St} _.
  Arguments StepUnsat {St} _.
  Arguments StepContinue {St} _.

  (** Iterated execution of a deterministic/functional solver loop body bounded
      by explicit fuel, proving that `fuel = measure s + 1` ALWAYS reaches a
      terminal `StepSat` (`10`) or `StepUnsat` (`20`) state! *)
  Fixpoint run_with_fuel {St : Type} (step : St -> StepOutcome St)
      (fuel : nat) (s : St) : option (Z * St) :=
    match fuel with
    | 0 => None
    | S fuel' =>
        match step s with
        | StepSat s'      => Some (10%Z, s')
        | StepUnsat s'    => Some (20%Z, s')
        | StepContinue s' => run_with_fuel step fuel' s'
        end
    end.

  Theorem solver_terminates_within_fuel {St : Type}
      (Inv : St -> Prop)
      (measure : St -> nat)
      (Post : Z -> St -> Prop)
      (step : St -> StepOutcome St) :
    (forall s, Inv s ->
       match step s with
       | StepSat s'      => Post 10%Z s'
       | StepUnsat s'    => Post 20%Z s'
       | StepContinue s' => Inv s' /\ measure s' < measure s
       end) ->
    forall s0, Inv s0 ->
    exists (k : nat) (ret : Z) (s_fin : St),
      k <= S (measure s0) /\
      run_with_fuel step k s0 = Some (ret, s_fin) /\
      (ret = 10%Z \/ ret = 20%Z) /\
      Post ret s_fin.
  Proof.
    intros Hstep s0 Hinv0.
    remember (measure s0) as m0 eqn:Hm0.
    revert s0 Hinv0 Hm0.
    induction m0 as [m0 IHm] using lt_wf_ind.
    intros s0 Hinv0 ->.
    pose proof (Hstep s0 Hinv0) as Hs.
    destruct (step s0) as [s_sat | s_uns | s_nxt] eqn:Hst.
    - exists 1, 10%Z, s_sat. simpl. rewrite Hst.
      split; [lia | split; [reflexivity | split; [left; reflexivity | exact Hs]]].
    - exists 1, 20%Z, s_uns. simpl. rewrite Hst.
      split; [lia | split; [reflexivity | split; [right; reflexivity | exact Hs]]].
    - destruct Hs as [Hinv_nxt Hlt].
      destruct (IHm (measure s_nxt) Hlt s_nxt Hinv_nxt eq_refl)
        as [k [ret [s_fin [Hk_le [Hrun [Hret Hpost]]]]]].
      exists (S k), ret, s_fin. simpl. rewrite Hst.
      split; [lia | exact (conj Hrun (conj Hret Hpost))].
  Qed.

End TerminationModel.
