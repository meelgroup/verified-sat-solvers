(*
 * Layer 0: Abstract Clause Model & Bit-Packed Flag Invariants
 *
 * Completely decoupled from C++ memory layout so CaDiCaL variants with extra
 * clause flags or alternative literal storage reuse the model unchanged.
 *)
From Stdlib Require Import ZArith List Bool Lia.
From CaDiCaLVerif.spec Require Import SatModel BitLayout.
Import ListNotations.

Open Scope Z_scope.

Module ClauseModel.

  Record ClauseState : Set := mkClause {
    cl_id           : Z;
    cl_used         : Z;
    cl_conditioned  : bool;
    cl_covered      : bool;
    cl_enqueued     : bool;
    cl_frozen       : bool;
    cl_garbage      : bool;
    cl_gate         : bool;
    cl_hyper        : bool;
    cl_instantiated : bool;
    cl_moved        : bool;
    cl_reason       : bool;
    cl_redundant    : bool;
    cl_transred     : bool;
    cl_subsume      : bool;
    cl_swept        : bool;
    cl_flushed      : bool;
    cl_vivified     : bool;
    cl_vivify       : bool;
    cl_glue         : Z;
    cl_size         : Z;
    cl_pos          : Z;
    cl_lits         : list SatModel.lit;
  }.

  Definition clause_wf (c : ClauseState) : Prop :=
    2 <= c.(cl_size) /\
    0 <= c.(cl_used) < 32 /\
    Z.of_nat (length c.(cl_lits)) = c.(cl_size) /\
    Forall SatModel.valid_lit c.(cl_lits).

  (** Abstract GC eligibility predicate: garbage AND not protected as a reason. *)
  Definition clause_collect (c : ClauseState) : bool :=
    negb c.(cl_reason) && c.(cl_garbage).

  Lemma clause_collect_reason_protected c :
    c.(cl_reason) = true -> clause_collect c = false.
  Proof. intros H. unfold clause_collect. rewrite H. reflexivity. Qed.

  Lemma clause_collect_non_garbage c :
    c.(cl_garbage) = false -> clause_collect c = false.
  Proof. intros H. unfold clause_collect. rewrite H, andb_false_r. reflexivity. Qed.

  Lemma clause_collect_iff c :
    clause_collect c = true <-> c.(cl_reason) = false /\ c.(cl_garbage) = true.
  Proof.
    unfold clause_collect. destruct (cl_reason c), (cl_garbage c); simpl; intuition discriminate.
  Qed.

  (** Concrete CaDiCaL bit-mask constants (matching [src/clause.hpp]). *)
  Definition GARBAGE_BIT   : Z := Z.shiftl 1 9.
  Definition REASON_BIT    : Z := Z.shiftl 1 14.
  Definition REDUNDANT_BIT : Z := Z.shiftl 1 15.

  Definition decode_clause_flags (w : Z) (id glue size pos : Z) (lits : list Z) : ClauseState := {|
    cl_id           := id;
    cl_used         := BitLayout.get_field w 0 5;
    cl_conditioned  := BitLayout.get_bit w 5;
    cl_covered      := BitLayout.get_bit w 6;
    cl_enqueued     := BitLayout.get_bit w 7;
    cl_frozen       := BitLayout.get_bit w 8;
    cl_garbage      := BitLayout.get_bit w 9;
    cl_gate         := BitLayout.get_bit w 10;
    cl_hyper        := BitLayout.get_bit w 11;
    cl_instantiated := BitLayout.get_bit w 12;
    cl_moved        := BitLayout.get_bit w 13;
    cl_reason       := BitLayout.get_bit w 14;
    cl_redundant    := BitLayout.get_bit w 15;
    cl_transred     := BitLayout.get_bit w 16;
    cl_subsume      := BitLayout.get_bit w 17;
    cl_swept        := BitLayout.get_bit w 18;
    cl_flushed      := BitLayout.get_bit w 19;
    cl_vivified     := BitLayout.get_bit w 20;
    cl_vivify       := BitLayout.get_bit w 21;
    cl_glue         := glue;
    cl_size         := size;
    cl_pos          := pos;
    cl_lits         := lits;
  |}.

  (** Core equivalence between the single-instruction C++ bitmask check
      [(flags & (REASON_BIT | GARBAGE_BIT)) == GARBAGE_BIT] and [clause_collect]. *)
  Lemma bitmask_collect_spec w id glue size pos lits :
    Z.eqb (Z.land w (Z.lor REASON_BIT GARBAGE_BIT)) GARBAGE_BIT =
    clause_collect (decode_clause_flags w id glue size pos lits).
  Proof.
    unfold clause_collect, decode_clause_flags, BitLayout.get_bit.
    cbn [cl_reason cl_garbage].
    destruct (Z.testbit w 14) eqn:Hr; destruct (Z.testbit w 9) eqn:Hg; cbn [negb andb].
    - apply Z.eqb_neq. intros Heq.
      assert (H14 : Z.testbit (Z.land w (Z.lor REASON_BIT GARBAGE_BIT)) 14 =
                    Z.testbit GARBAGE_BIT 14) by (rewrite Heq; reflexivity).
      rewrite Z.land_spec, Hr in H14. vm_compute in H14. discriminate.
    - apply Z.eqb_neq. intros Heq.
      assert (H9 : Z.testbit (Z.land w (Z.lor REASON_BIT GARBAGE_BIT)) 9 =
                   Z.testbit GARBAGE_BIT 9) by (rewrite Heq; reflexivity).
      rewrite Z.land_spec, Hg in H9. vm_compute in H9. discriminate.
    - apply Z.eqb_eq. apply Z.bits_inj'. intros i Hi.
      rewrite Z.land_spec.
      destruct (Z.eq_dec i 9) as [->|H9]; [rewrite Hg; reflexivity|].
      destruct (Z.eq_dec i 14) as [->|H14]; [rewrite Hr; reflexivity|].
      assert (Hmask : Z.testbit (Z.lor REASON_BIT GARBAGE_BIT) i = false).
      { unfold REASON_BIT, GARBAGE_BIT.
        rewrite Z.lor_spec, !BitLayout.testbit_shiftl_1; [|lia|lia|lia|lia].
        destruct (Z.eqb_spec i 14); [lia|].
        destruct (Z.eqb_spec i 9); [lia|reflexivity]. }
      assert (Hg0 : Z.testbit GARBAGE_BIT i = false).
      { unfold GARBAGE_BIT. rewrite BitLayout.testbit_shiftl_1; [|lia|lia].
        destruct (Z.eqb_spec i 9); [lia|reflexivity]. }
      rewrite Hmask, Hg0, andb_false_r. reflexivity.
    - apply Z.eqb_neq. intros Heq.
      assert (H9 : Z.testbit (Z.land w (Z.lor REASON_BIT GARBAGE_BIT)) 9 =
                   Z.testbit GARBAGE_BIT 9) by (rewrite Heq; reflexivity).
      rewrite Z.land_spec, Hg in H9. vm_compute in H9. discriminate.
  Qed.

End ClauseModel.
