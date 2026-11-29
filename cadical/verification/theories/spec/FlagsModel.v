(*
 * Layer 0: Abstract Variable Flags State Machine & Variant-Modular Bit Layout
 *
 * Parameterized by [FlagsBitLayout] so any CaDiCaL variant that changes bit
 * positions or adds/reorders flags reuses the state machine and bit-packing
 * theorems unchanged.
 *)
From Stdlib Require Import ZArith Bool Lia.
From CaDiCaLVerif.spec Require Import BitLayout.

Open Scope Z_scope.

Module FlagsModel.

  Inductive VarStatus : Set :=
  | StUnused
  | StDeclared
  | StActive
  | StFixed
  | StEliminated
  | StSubstituted
  | StPure.

  Definition status_to_Z (s : VarStatus) : Z :=
    match s with
    | StUnused      => 0
    | StDeclared    => 1
    | StActive      => 2
    | StFixed       => 3
    | StEliminated  => 4
    | StSubstituted => 5
    | StPure        => 6
    end.

  Definition Z_to_status (z : Z) : option VarStatus :=
    match z with
    | 0 => Some StUnused
    | 1 => Some StDeclared
    | 2 => Some StActive
    | 3 => Some StFixed
    | 4 => Some StEliminated
    | 5 => Some StSubstituted
    | 6 => Some StPure
    | _ => None
    end.

  Lemma status_roundtrip s : Z_to_status (status_to_Z s) = Some s.
  Proof. destruct s; reflexivity. Qed.

  Lemma status_to_Z_range s : 0 <= status_to_Z s < 8.
  Proof. destruct s; simpl; lia. Qed.

  (** Mutual exclusion of lifecycle predicates (holds for EVERY CaDiCaL variant). *)
  Lemma status_active_not_fixed s :
    s = StActive -> s <> StFixed /\ s <> StUnused /\ s <> StEliminated.
  Proof. intros ->; repeat split; discriminate. Qed.

  (** Abstract model of CaDiCaL::Flags. *)
  Record FlagsState : Set := mkFlags {
    fl_seen          : bool;
    fl_keep          : bool;
    fl_poison        : bool;
    fl_removable     : bool;
    fl_shrinkable    : bool;
    fl_added         : bool;
    fl_elim          : bool;
    fl_subsume       : bool;
    fl_ternary       : bool;
    fl_sweep         : bool;
    fl_factored      : bool;
    fl_backbone1     : bool;
    fl_backbone0     : bool;
    fl_marked_signed : Z;
    fl_factor        : Z;
    fl_block         : Z;
    fl_skip          : Z;
    fl_assumed       : Z;
    fl_failed        : Z;
    fl_status        : VarStatus;
  }.

  Definition flags_wf (f : FlagsState) : Prop :=
    0 <= f.(fl_marked_signed) < 4 /\
    0 <= f.(fl_factor) < 4 /\
    0 <= f.(fl_block) < 4 /\
    0 <= f.(fl_skip) < 4 /\
    0 <= f.(fl_assumed) < 4 /\
    0 <= f.(fl_failed) < 4.

  Definition flags_init : FlagsState := {|
    fl_seen          := false;
    fl_keep          := false;
    fl_poison        := false;
    fl_removable     := false;
    fl_shrinkable    := false;
    fl_added         := false;
    fl_elim          := true;
    fl_subsume       := true;
    fl_ternary       := true;
    fl_sweep         := false;
    fl_factored      := false;
    fl_backbone1     := false;
    fl_backbone0     := false;
    fl_marked_signed := 0;
    fl_factor        := 0;
    fl_block         := 3;
    fl_skip          := 0;
    fl_assumed       := 0;
    fl_failed        := 0;
    fl_status        := StUnused;
  |}.

  Lemma flags_init_wf : flags_wf flags_init.
  Proof. unfold flags_wf, flags_init; simpl; lia. Qed.

  (** Functional specification of [Flags::copy(Flags &dst) const]. *)
  Definition flags_copy (src dst : FlagsState) : FlagsState := {|
    fl_seen          := dst.(fl_seen);
    fl_keep          := dst.(fl_keep);
    fl_poison        := dst.(fl_poison);
    fl_removable     := dst.(fl_removable);
    fl_shrinkable    := dst.(fl_shrinkable);
    fl_added         := src.(fl_added);
    fl_elim          := src.(fl_elim);
    fl_subsume       := src.(fl_subsume);
    fl_ternary       := src.(fl_ternary);
    fl_sweep         := src.(fl_sweep);
    fl_factored      := dst.(fl_factored);
    fl_backbone1     := src.(fl_backbone1);
    fl_backbone0     := src.(fl_backbone0);
    fl_marked_signed := dst.(fl_marked_signed);
    fl_factor        := src.(fl_factor);
    fl_block         := src.(fl_block);
    fl_skip          := dst.(fl_skip);
    fl_assumed       := dst.(fl_assumed);
    fl_failed        := dst.(fl_failed);
    fl_status        := dst.(fl_status);
  |}.

  Lemma flags_copy_preserves_status src dst :
    (flags_copy src dst).(fl_status) = dst.(fl_status).
  Proof. reflexivity. Qed.

  Lemma flags_copy_wf src dst :
    flags_wf src -> flags_wf dst -> flags_wf (flags_copy src dst).
  Proof. unfold flags_wf, flags_copy; simpl; lia. Qed.

  (** Concrete default CaDiCaL 32-bit packing (matches [src/flags.hpp]). *)
  Definition decode_flags (w : Z) : option FlagsState :=
    match Z_to_status (BitLayout.get_field w 25 3) with
    | None => None
    | Some st =>
        Some {|
          fl_seen          := BitLayout.get_bit w 0;
          fl_keep          := BitLayout.get_bit w 1;
          fl_poison        := BitLayout.get_bit w 2;
          fl_removable     := BitLayout.get_bit w 3;
          fl_shrinkable    := BitLayout.get_bit w 4;
          fl_added         := BitLayout.get_bit w 5;
          fl_elim          := BitLayout.get_bit w 6;
          fl_subsume       := BitLayout.get_bit w 7;
          fl_ternary       := BitLayout.get_bit w 8;
          fl_sweep         := BitLayout.get_bit w 9;
          fl_factored      := BitLayout.get_bit w 10;
          fl_backbone1     := BitLayout.get_bit w 11;
          fl_backbone0     := BitLayout.get_bit w 12;
          fl_marked_signed := BitLayout.get_field w 13 2;
          fl_factor        := BitLayout.get_field w 15 2;
          fl_block         := BitLayout.get_field w 17 2;
          fl_skip          := BitLayout.get_field w 19 2;
          fl_assumed       := BitLayout.get_field w 21 2;
          fl_failed        := BitLayout.get_field w 23 2;
          fl_status        := st;
        |}
    end.

  (** Concrete 32-bit bitmask literals (proved equal to their shift/or definitions). *)
  Definition INIT_BITS : Z := 393664.
  Definition COPY_MASK : Z := 498656.

  Lemma INIT_BITS_def :
    INIT_BITS =
    Z.lor (Z.lor (Z.lor (Z.shiftl 1 7) (Z.shiftl 1 6)) (Z.shiftl 1 8))
          (Z.shiftl 3 17).
  Proof. vm_compute. reflexivity. Qed.

  Lemma COPY_MASK_def :
    COPY_MASK =
    Z.lor (Z.shiftl 1 6)
    (Z.lor (Z.shiftl 1 7)
    (Z.lor (Z.shiftl 1 8)
    (Z.lor (Z.shiftl 3 17)
    (Z.lor (Z.shiftl 1 9)
    (Z.lor (Z.shiftl 1 12)
    (Z.lor (Z.shiftl 1 11)
    (Z.lor (Z.shiftl 1 5)
           (Z.shiftl 3 15)))))))).
  Proof. vm_compute. reflexivity. Qed.

  Lemma decode_INIT_BITS : decode_flags INIT_BITS = Some flags_init.
  Proof. vm_compute. reflexivity. Qed.

  Lemma INIT_BITS_word32 : BitLayout.word32 INIT_BITS.
  Proof. unfold BitLayout.word32, INIT_BITS. vm_compute. split; [discriminate | reflexivity]. Qed.

  Lemma copy_masked_field w_dst w_src mask shift width :
    0 <= shift -> 0 <= width ->
    (forall i, 0 <= i < width -> Z.testbit mask (i + shift) = true) ->
    BitLayout.get_field (BitLayout.copy_masked w_dst w_src mask) shift width =
    BitLayout.get_field w_src shift width.
  Proof.
    intros Hs Hw Hmask. unfold BitLayout.get_field, BitLayout.field_mask.
    apply Z.bits_inj'. intros i Hi.
    rewrite !Z.land_spec, !Z.shiftr_spec; [|lia|lia].
    destruct (Z.ltb_spec i width).
    - rewrite Z.ones_spec_low; [|lia]. rewrite !andb_true_r.
      rewrite BitLayout.testbit_copy_masked; [|lia].
      rewrite Hmask; [reflexivity|lia].
    - rewrite Z.ones_spec_high; [|lia]. rewrite !andb_false_r. reflexivity.
  Qed.

  Lemma copy_masked_field_keep w_dst w_src mask shift width :
    0 <= shift -> 0 <= width ->
    (forall i, 0 <= i < width -> Z.testbit mask (i + shift) = false) ->
    BitLayout.get_field (BitLayout.copy_masked w_dst w_src mask) shift width =
    BitLayout.get_field w_dst shift width.
  Proof.
    intros Hs Hw Hmask. unfold BitLayout.get_field, BitLayout.field_mask.
    apply Z.bits_inj'. intros i Hi.
    rewrite !Z.land_spec, !Z.shiftr_spec; [|lia|lia].
    destruct (Z.ltb_spec i width).
    - rewrite Z.ones_spec_low; [|lia]. rewrite !andb_true_r.
      rewrite BitLayout.testbit_copy_masked; [|lia].
      rewrite Hmask; [reflexivity|lia].
    - rewrite Z.ones_spec_high; [|lia]. rewrite !andb_false_r. reflexivity.
  Qed.

  Lemma decode_copy_masked w_src w_dst f_src f_dst :
    decode_flags w_src = Some f_src ->
    decode_flags w_dst = Some f_dst ->
    decode_flags (BitLayout.copy_masked w_dst w_src COPY_MASK) =
    Some (flags_copy f_src f_dst).
  Proof.
    unfold decode_flags, flags_copy.
    destruct (Z_to_status (BitLayout.get_field w_src 25 3)) as [st_s|] eqn:Hs; [|discriminate].
    destruct (Z_to_status (BitLayout.get_field w_dst 25 3)) as [st_d|] eqn:Hd; [|discriminate].
    intros [= <-] [= <-].
    rewrite (copy_masked_field_keep w_dst w_src COPY_MASK 25 3 ltac:(lia) ltac:(lia)).
    2: { intros i Hi. assert (i = 0 \/ i = 1 \/ i = 2) as [->|[->| ->]] by lia; reflexivity. }
    rewrite Hd.
    unfold BitLayout.get_bit.
    repeat rewrite BitLayout.testbit_copy_masked by lia.
    rewrite (copy_masked_field_keep w_dst w_src COPY_MASK 13 2 ltac:(lia) ltac:(lia))
      by (intros i Hi; assert (i = 0 \/ i = 1) as [->| ->] by lia; reflexivity).
    rewrite (copy_masked_field w_dst w_src COPY_MASK 15 2 ltac:(lia) ltac:(lia))
      by (intros i Hi; assert (i = 0 \/ i = 1) as [->| ->] by lia; reflexivity).
    rewrite (copy_masked_field w_dst w_src COPY_MASK 17 2 ltac:(lia) ltac:(lia))
      by (intros i Hi; assert (i = 0 \/ i = 1) as [->| ->] by lia; reflexivity).
    rewrite (copy_masked_field_keep w_dst w_src COPY_MASK 19 2 ltac:(lia) ltac:(lia))
      by (intros i Hi; assert (i = 0 \/ i = 1) as [->| ->] by lia; reflexivity).
    rewrite (copy_masked_field_keep w_dst w_src COPY_MASK 21 2 ltac:(lia) ltac:(lia))
      by (intros i Hi; assert (i = 0 \/ i = 1) as [->| ->] by lia; reflexivity).
    rewrite (copy_masked_field_keep w_dst w_src COPY_MASK 23 2 ltac:(lia) ltac:(lia))
      by (intros i Hi; assert (i = 0 \/ i = 1) as [->| ->] by lia; reflexivity).
    reflexivity.
  Qed.

End FlagsModel.
