(*
 * Layer 0: Reusable Bit-Packing Algebra for 32-bit Packed Flag Words
 *
 * Used by both CaDiCaL::Flags and CaDiCaL::Clause, and parameterized so
 * any CaDiCaL variant that changes bit offsets or adds/removes flags
 * gets all get/set/non-interference/copy lemmas automatically.
 *)
From Stdlib Require Import ZArith Bool Lia.

Open Scope Z_scope.

Module BitLayout.

  (** Single-bit operations on a 32-bit unsigned word (0 <= w < 2^32). *)
  Definition word32 (w : Z) : Prop := 0 <= w < 2 ^ 32.

  Definition get_bit (w : Z) (pos : Z) : bool :=
    Z.testbit w pos.

  Definition set_bit_val (w : Z) (pos : Z) (v : bool) : Z :=
    if v then Z.lor w (Z.shiftl 1 pos)
    else Z.land w (Z.lnot (Z.shiftl 1 pos)).

  (** Multi-bit field operations at offset [shift] of width [width]. *)
  Definition field_mask (width : Z) : Z := Z.ones width.

  Definition get_field (w shift width : Z) : Z :=
    Z.land (Z.shiftr w shift) (field_mask width).

  Definition set_field (w shift width v : Z) : Z :=
    let mask := field_mask width in
    Z.lor (Z.land w (Z.lnot (Z.shiftl mask shift)))
          (Z.shiftl (Z.land v mask) shift).

  Definition or_field (w shift width v : Z) : Z :=
    Z.lor w (Z.shiftl (Z.land v (field_mask width)) shift).

  Definition clear_field (w shift width v : Z) : Z :=
    Z.land w (Z.lnot (Z.shiftl (Z.land v (field_mask width)) shift)).

  (** Helper: bits of 1 and of (1 << pos). *)
  Lemma testbit_1 k : Z.testbit 1 k = Z.eqb k 0.
  Proof.
    destruct (Z.ltb_spec k 0).
    - rewrite Z.testbit_neg_r; [|lia].
      destruct (Z.eqb_spec k 0); [lia|reflexivity].
    - destruct (Z.eqb_spec k 0) as [->|Hne]; [reflexivity|].
      apply Z.bits_above_log2; [lia|simpl; lia].
  Qed.

  Lemma testbit_shiftl_1 pos i :
    0 <= pos -> 0 <= i ->
    Z.testbit (Z.shiftl 1 pos) i = Z.eqb i pos.
  Proof.
    intros Hp Hi. rewrite Z.shiftl_spec; [|lia].
    rewrite testbit_1.
    destruct (Z.eqb_spec (i - pos) 0); destruct (Z.eqb_spec i pos); lia || reflexivity.
  Qed.

  (** Fundamental bit-level specification lemmas. *)
  Lemma testbit_set_bit_same w pos v :
    0 <= pos ->
    Z.testbit (set_bit_val w pos v) pos = v.
  Proof.
    intros Hpos. unfold set_bit_val. destruct v.
    - rewrite Z.lor_spec, testbit_shiftl_1; [|lia|lia].
      rewrite Z.eqb_refl, orb_true_r. reflexivity.
    - rewrite Z.land_spec, Z.lnot_spec; [|lia].
      rewrite testbit_shiftl_1; [|lia|lia].
      rewrite Z.eqb_refl, andb_false_r. reflexivity.
  Qed.

  Lemma testbit_set_bit_other w pos1 pos2 v :
    0 <= pos1 -> 0 <= pos2 -> pos1 <> pos2 ->
    Z.testbit (set_bit_val w pos1 v) pos2 = Z.testbit w pos2.
  Proof.
    intros Hp1 Hp2 Hneq. unfold set_bit_val. destruct v.
    - rewrite Z.lor_spec, testbit_shiftl_1; [|lia|lia].
      destruct (Z.eqb_spec pos2 pos1); [lia|apply orb_false_r].
    - rewrite Z.land_spec, Z.lnot_spec; [|lia].
      rewrite testbit_shiftl_1; [|lia|lia].
      destruct (Z.eqb_spec pos2 pos1); [lia|simpl; apply andb_true_r].
  Qed.

  Lemma set_bit_preserves_word32 w pos v :
    word32 w -> 0 <= pos < 32 -> word32 (set_bit_val w pos v).
  Proof.
    intros [Hw0 Hw1] [Hp0 Hp1]. unfold word32, set_bit_val.
    assert (Hsh_nn : 0 <= Z.shiftl 1 pos).
    { rewrite Z.shiftl_mul_pow2; [|lia].
      pose proof (Z.pow_pos_nonneg 2 pos ltac:(lia) Hp0). lia. }
    assert (Hw_hi : forall i, 32 <= i -> Z.testbit w i = false).
    { intros i Hi. apply Z.bits_above_log2; [lia|].
      destruct (Z.eq_dec w 0); [subst; simpl; lia|].
      pose proof (proj1 (Z.log2_lt_pow2 w 32 ltac:(lia)) Hw1). lia. }
    destruct v.
    - assert (Hnn : 0 <= Z.lor w (Z.shiftl 1 pos)) by (apply Z.lor_nonneg; split; lia).
      split; [exact Hnn|].
      apply Z.bits_inj_iff in Hw_hi || idtac.
      destruct (Z.eq_dec (Z.lor w (Z.shiftl 1 pos)) 0) as [->|Hnz]; [vm_compute; reflexivity|].
      apply Z.log2_lt_pow2; [lia|].
      destruct (Z.ltb_spec (Z.log2 (Z.lor w (Z.shiftl 1 pos))) 32); [lia|].
      exfalso.
      pose proof (Z.bit_log2 (Z.lor w (Z.shiftl 1 pos)) ltac:(lia)) as Hbit.
      rewrite Z.lor_spec in Hbit.
      rewrite Hw_hi in Hbit; [|lia].
      rewrite testbit_shiftl_1 in Hbit; [|lia|lia].
      destruct (Z.eqb_spec (Z.log2 (Z.lor w (Z.shiftl 1 pos))) pos); [lia|discriminate].
    - assert (Hnn : 0 <= Z.land w (Z.lnot (Z.shiftl 1 pos))) by (apply Z.land_nonneg; left; lia).
      split; [exact Hnn|].
      destruct (Z.eq_dec (Z.land w (Z.lnot (Z.shiftl 1 pos))) 0) as [->|Hnz]; [vm_compute; reflexivity|].
      apply Z.log2_lt_pow2; [lia|].
      destruct (Z.ltb_spec (Z.log2 (Z.land w (Z.lnot (Z.shiftl 1 pos)))) 32); [lia|].
      exfalso.
      pose proof (Z.bit_log2 (Z.land w (Z.lnot (Z.shiftl 1 pos))) ltac:(lia)) as Hbit.
      rewrite Z.land_spec in Hbit.
      rewrite Hw_hi in Hbit; [|lia].
      discriminate.
  Qed.

  (** Field read-after-write and non-interference. *)
  Lemma get_set_field_same w shift width v :
    0 <= shift -> 0 <= width -> 0 <= v < 2 ^ width ->
    get_field (set_field w shift width v) shift width = v.
  Proof.
    intros Hs Hw [Hv0 Hv1].
    unfold get_field, set_field, field_mask.
    apply Z.bits_inj'. intros i Hi.
    rewrite Z.land_spec, Z.shiftr_spec; [|lia].
    rewrite Z.lor_spec, Z.land_spec, Z.lnot_spec; [|lia].
    rewrite !Z.shiftl_spec; [|lia|lia].
    replace (i + shift - shift) with i by lia.
    destruct (Z.ltb_spec i width).
    - rewrite Z.ones_spec_low; [|lia].
      rewrite andb_true_r, andb_false_r, orb_false_l.
      rewrite Z.land_spec, Z.ones_spec_low; [|lia].
      apply andb_true_r.
    - rewrite Z.ones_spec_high; [|lia].
      rewrite andb_false_r.
      symmetry.
      destruct (Z.eq_dec v 0) as [->|Hnz]; [apply Z.bits_0|].
      apply Z.bits_above_log2; [lia|].
      pose proof (proj1 (Z.log2_lt_pow2 v width ltac:(lia)) Hv1). lia.
  Qed.

  Lemma testbit_set_field_outside w shift width v pos :
    0 <= shift -> 0 <= width -> 0 <= pos ->
    (pos < shift \/ shift + width <= pos) ->
    Z.testbit (set_field w shift width v) pos = Z.testbit w pos.
  Proof.
    intros Hs Hw Hp Hout.
    unfold set_field, field_mask.
    rewrite Z.lor_spec, Z.land_spec, Z.lnot_spec; [|lia].
    rewrite !Z.shiftl_spec; try lia.
    destruct Hout as [Hlt | Hge].
    - rewrite (Z.testbit_neg_r (Z.ones width) (pos - shift)); [|lia].
      rewrite (Z.testbit_neg_r (Z.land v (Z.ones width)) (pos - shift)); [|lia].
      simpl. rewrite andb_true_r, orb_false_r. reflexivity.
    - rewrite Z.ones_spec_high; [|lia].
      rewrite Z.land_spec, Z.ones_spec_high; [|lia].
      rewrite andb_false_r. simpl.
      rewrite andb_true_r, orb_false_r. reflexivity.
  Qed.

  (** Single-word masked copy (used by [Flags::copy]):
      copies every bit in [mask] from [src] into [dst], leaving all other bits untouched. *)
  Definition copy_masked (dst src mask : Z) : Z :=
    Z.lor (Z.land dst (Z.lnot mask)) (Z.land src mask).

  Lemma testbit_copy_masked dst src mask pos :
    0 <= pos ->
    Z.testbit (copy_masked dst src mask) pos =
    if Z.testbit mask pos then Z.testbit src pos else Z.testbit dst pos.
  Proof.
    intros Hp. unfold copy_masked.
    rewrite Z.lor_spec, !Z.land_spec, Z.lnot_spec; [|lia].
    destruct (Z.testbit mask pos); simpl.
    - rewrite andb_false_r, andb_true_r, orb_false_l. reflexivity.
    - rewrite andb_true_r, andb_false_r, orb_false_r. reflexivity.
  Qed.

  (** Unsigned bitmask test matches C++ `(w & (1u << pos)) != 0`. *)
  Lemma land_single_bit_nz w pos :
    0 <= pos ->
    Z.b2z (Z.testbit w pos) <> 0 <-> Z.land w (Z.shiftl 1 pos) <> 0.
  Proof.
    intros Hp. split; intros H H0.
    - apply H.
      assert (Htb : Z.testbit (Z.land w (Z.shiftl 1 pos)) pos = false)
        by (rewrite H0; apply Z.bits_0).
      rewrite Z.land_spec, testbit_shiftl_1 in Htb; [|lia|lia].
      rewrite Z.eqb_refl, andb_true_r in Htb.
      rewrite Htb. reflexivity.
    - apply H. apply Z.bits_inj_0. intros i.
      destruct (Z.ltb_spec i 0); [apply Z.testbit_neg_r; lia|].
      rewrite Z.land_spec, testbit_shiftl_1; [|lia|lia].
      destruct (Z.eqb_spec i pos) as [->|Hne].
      + destruct (Z.testbit w pos) eqn:E; [simpl in H0; lia|reflexivity].
      + apply andb_false_r.
  Qed.

End BitLayout.
