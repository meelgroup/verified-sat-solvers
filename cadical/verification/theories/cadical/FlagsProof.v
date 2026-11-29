(*
 * Layer 3: Concrete CaDiCaL Flags Representation Instance and BRiCk Proofs
 *
 * Instantiates Layer 1 [FlagsRep] for the refactored 32-bit bit-packed
 * [CaDiCaL::Flags] struct in [cadical_core_cpp.source], and proves the full
 * BRiCk separation-logic weakest precondition for [CaDiCaL::Flags::get_bit].
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.notations.
From CaDiCaLVerif.spec Require Import BitLayout FlagsModel.
From CaDiCaLVerif.iface Require Import CoreIfaces.
From CaDiCaLVerif.ast Require Import cadical_core_cpp.
From CaDiCaLVerif.cadical Require Import VarWatchProof.

Open Scope Z_scope.

Section CaDiCaLFlags.
  Context `{Σ : cpp_logic} {σ : genv}.

  #[local] Abbreviation _field := (@o_field σ).

  Definition flags_cls : globname := "CaDiCaL::Flags"%cpp_name.

  (** Concrete BRiCk representation predicate for [CaDiCaL::Flags] owning
      its single 32-bit packed word [bits]. *)
  Definition cadical_flagsR (q : Qp) (f : FlagsModel.FlagsState) : Rep :=
    Exists w : Z,
      _field (Field flags_cls (field_name.Id "bits")) |-> primR Tuint q$m (Vint w) **
      structR flags_cls q$m **
      [| FlagsModel.decode_flags w = Some f /\ FlagsModel.flags_wf f |].

  Lemma cadical_flagsR_wf (p : ptr) q f :
    p |-> cadical_flagsR q f |-- [| FlagsModel.flags_wf f |].
  Proof.
    unfold cadical_flagsR. rewrite _at_exists.
    iDestruct 1 as (w) "H".
    iEval (rewrite !_at_sep _at_only_provable) in "H".
    iDestruct "H" as "(_ & _ & [_ %Hwf])".
    iPureIntro. exact Hwf.
  Qed.

  Lemma cadical_flagsR_timeless (p : ptr) q f :
    Timeless (p |-> cadical_flagsR q f).
  Proof.
    unfold cadical_flagsR. rewrite _at_exists.
    apply bi.exist_timeless => w.
    rewrite !_at_sep !_at_offsetR _at_only_provable. apply _.
  Qed.

  #[global] Instance cadical_flags_rep : FlagsRep := {|
    flags_ty        := flags_cls;
    flagsR          := cadical_flagsR;
    flagsR_wf       := cadical_flagsR_wf;
    flagsR_timeless := cadical_flagsR_timeless;
  |}.

  (** Machine-checked AST identities against [cadical_core_cpp.source]. *)
  Definition flags_get_bit_name : obj_name :=
    "CaDiCaL::Flags::get_bit(unsigned int) const"%cpp_name.

  Definition flags_get_bit_ast : Method :=
    Build_Method Tbool flags_cls QC [("mask"%pstring, Tuint)] CC_C Ar_Definite exception_spec.MayThrow
      (Some (UserDefined (Sseq [
        Sreturn (Some (Ebinop Bneq
          (Ebinop Band
            (Ecast Cl2r (Emember true (Ethis (Tptr (Tconst (Tnamed flags_cls))))
                                 (field_name.Id "bits") false Tuint))
            (Ecast Cl2r (Evar "mask"%pstring Tuint)) Tuint)
          (Ecast (Cintegral Tuint) (Eint 0%Z Tint)) Tbool))]))).

  Lemma flags_get_bit_in_tu :
    cadical_core_cpp.source.(symbols) !! flags_get_bit_name = Some (Omethod flags_get_bit_ast).
  Proof. vm_compute. reflexivity. Qed.

  (** Pure bitmask helper: [(w & (1 << k)) != 0] iff [BitLayout.get_bit w k = true]. *)
  Lemma land_shiftl_1_neq_0 w k :
    0 <= k ->
    bool_decide (Z.land w (Z.shiftl 1 k) <> 0) = BitLayout.get_bit w k.
  Proof.
    intros Hk. unfold BitLayout.get_bit.
    destruct (Z.testbit w k) eqn:Hbit.
    - apply bool_decide_eq_true. intros H0.
      assert (Htb : Z.testbit (Z.land w (Z.shiftl 1 k)) k = Z.testbit 0 k)
        by (rewrite H0; reflexivity).
      rewrite Z.land_spec Z.bits_0 in Htb.
      rewrite BitLayout.testbit_shiftl_1 in Htb; [|lia|lia].
      rewrite Z.eqb_refl Hbit in Htb.
      discriminate.
    - apply bool_decide_eq_false. intros Hne. apply Hne.
      apply Z.bits_inj'. intros i Hi.
      rewrite Z.land_spec Z.bits_0.
      rewrite BitLayout.testbit_shiftl_1; [|lia|lia].
      destruct (Z.eqb_spec i k) as [->|Hne'].
      + rewrite Hbit. reflexivity.
      + rewrite andb_false_r. reflexivity.
  Qed.

  (** Concrete BRiCk proof of [CaDiCaL::Flags::get_bit(unsigned mask) const]:
      for any single-bit mask [1 << k] (0 <= k < 32), calling [get_bit(1 << k)]
      returns [Vbool (BitLayout.get_bit w k)] without mutating [this]. *)
  Theorem wp_flags_get_bit (tu : translation_unit) (this mask_p : ptr) (q qm : Qp)
      (w k : Z) (Q : ptr -> epred) :
    0 <= k < 32 ->
    has_type_prop (Vint w) Tuint ->
    this ,, _field (Field flags_cls (field_name.Id "bits")) |-> primR Tuint q$m (Vint w) **
    this |-> structR flags_cls q$m **
    mask_p |-> primR Tuint qm$m (Vint (Z.shiftl 1 k)) **
    (Forall p : ptr,
       this ,, _field (Field flags_cls (field_name.Id "bits")) |-> primR Tuint q$m (Vint w) -*
       this |-> structR flags_cls q$m -*
       mask_p |-> primR Tuint qm$m (Vint (Z.shiftl 1 k)) -*
       p |-> primR Tbool 1$m (Vbool (BitLayout.get_bit w k)) -*
       Q p)
    |-- wp_method tu flags_get_bit_ast [this; mask_p] Q.
  Proof.
    intros Hk Hw.
    assert (Hmask : has_type_prop (Vint (Z.shiftl 1 k)) Tuint).
    { rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=.
      rewrite Z.shiftl_1_l. split; [apply Z.pow_nonneg; lia|].
      assert (2 ^ k < 2 ^ 32) by (apply Z.pow_lt_mono_r; lia).
      change (2 ^ 32) with 4294967296 in H. lia. }
    assert (H0i : has_type_prop (Vint 0) Tint) by
      (rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=; lia).
    assert (H0u : has_type_prop (Vint 0) Tuint) by
      (rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=; lia).
    assert (Hland_ty : has_type_prop (Vint (Z.land w (Z.shiftl 1 k))) Tuint).
    { rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=.
      rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /= in Hw.
      rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /= in Hmask.
      split.
      - apply Z.land_nonneg. left. lia.
      - assert (Z.land w (Z.shiftl 1 k) <= Z.shiftl 1 k).
        { destruct (Z.testbit w k) eqn:Hbit.
          - assert (Z.land w (Z.shiftl 1 k) = Z.shiftl 1 k).
            { apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec. rewrite BitLayout.testbit_shiftl_1; [|lia|lia].
              destruct (Z.eqb_spec i k) as [->|]; [rewrite Hbit; reflexivity | rewrite andb_false_r; reflexivity]. }
            lia.
          - assert (Z.land w (Z.shiftl 1 k) = 0).
            { apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec Z.bits_0. rewrite BitLayout.testbit_shiftl_1; [|lia|lia].
              destruct (Z.eqb_spec i k) as [->|]; [rewrite Hbit; reflexivity | rewrite andb_false_r; reflexivity]. }
            lia. }
        lia. }
    iIntros "(Hbits & Hst & Hmask & HQ)".
    iApply wp_method_intro.
    unfold flags_get_bit_ast. cbn.
    iNext.
    iApply wp_seq.
    rewrite wp_block_unfold.
    iApply wp_return.
    cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro.
    iIntros (res).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    cbn [qual_norm drop_qualifiers].
    iApply wp_operand_binop; [reflexivity|].
    cbn [drop_qualifiers type_of].
    assert (Hread_bits :
      forall (K : val -> FreeTemps.t -> mpred),
        this ,, _field (Field flags_cls (field_name.Id "bits")) |-> primR Tuint q$m (Vint w) **
        this |-> structR flags_cls q$m **
        (this ,, _field (Field flags_cls (field_name.Id "bits")) |-> primR Tuint q$m (Vint w) -*
         this |-> structR flags_cls q$m -* K (Vint w) FreeTemps.id)
        |-- wp_operand tu (Rbind "mask"%pstring mask_p (Remp (Some this) None Tbool))
              (Ecast Cl2r (Emember true (Ethis (Tptr (Tconst (Tnamed flags_cls))))
                                   (field_name.Id "bits") false Tuint)) K).
    { intros K. iIntros "(Hbits & Hst & HK)".
      iApply wp_operand_cast_l2r_prim.
      iApply wp_glval_lval; [reflexivity|].
      iApply wp_lval_member; [reflexivity|].
      cbn [read_arrow].
      iApply wp_operand_this.
      iDestruct (observe (this |-> validR) with "Hst") as "#Hv".
      iEval (rewrite _at_validR) in "Hv".
      iSplitR; [iExact "Hv"|].
      iDestruct (structR_reference_to with "Hst") as "#Href_st".
      iSplitR; [iExact "Href_st"|].
      cbn [read_decl].
      iDestruct (observe (reference_to Tuint (this ,, _field (Field flags_cls (field_name.Id "bits")))) with "Hbits") as "#Href_b".
      iSplitR; [iExact "Href_b"|].
      iExists (Vint w).
      iSplit.
      - iExists (cQp.mk false q). iSplitL "Hbits"; [iExact "Hbits" | done].
      - iApply ("HK" with "Hbits Hst"). }
    assert (Hread_mask :
      forall (K : val -> FreeTemps.t -> mpred),
        mask_p |-> primR Tuint qm$m (Vint (Z.shiftl 1 k)) **
        (mask_p |-> primR Tuint qm$m (Vint (Z.shiftl 1 k)) -*
         K (Vint (Z.shiftl 1 k)) FreeTemps.id)
        |-- wp_operand tu (Rbind "mask"%pstring mask_p (Remp (Some this) None Tbool))
              (Ecast Cl2r (Evar "mask"%pstring Tuint)) K).
    { intros K. iIntros "[Hmask HK]".
      iApply wp_operand_cast_l2r_prim.
      iApply wp_glval_lval; [reflexivity|].
      iApply wp_lval_var.
      cbn [_local read_decl].
      iDestruct (observe (reference_to Tuint mask_p) with "Hmask") as "#Href_m".
      iSplitR; [iExact "Href_m"|].
      iExists (Vint (Z.shiftl 1 k)).
      iSplit.
      - iExists (cQp.mk false qm). iSplitL "Hmask"; [iExact "Hmask" | done].
      - iApply ("HK" with "Hmask"). }
    assert (Hband :
      forall (K : val -> FreeTemps.t -> mpred),
        this ,, _field (Field flags_cls (field_name.Id "bits")) |-> primR Tuint q$m (Vint w) **
        this |-> structR flags_cls q$m **
        mask_p |-> primR Tuint qm$m (Vint (Z.shiftl 1 k)) **
        (this ,, _field (Field flags_cls (field_name.Id "bits")) |-> primR Tuint q$m (Vint w) -*
         this |-> structR flags_cls q$m -*
         mask_p |-> primR Tuint qm$m (Vint (Z.shiftl 1 k)) -*
         K (Vint (Z.land w (Z.shiftl 1 k))) (FreeTemps.id >*> FreeTemps.id)%free)
        |-- wp_operand tu (Rbind "mask"%pstring mask_p (Remp (Some this) None Tbool))
              (Ebinop Band
                (Ecast Cl2r (Emember true (Ethis (Tptr (Tconst (Tnamed flags_cls))))
                                     (field_name.Id "bits") false Tuint))
                (Ecast Cl2r (Evar "mask"%pstring Tuint)) Tuint) K).
    { intros K. iIntros "(Hbits & Hst & Hmask & HK)".
      iApply wp_operand_binop; [reflexivity|].
      cbn [drop_qualifiers type_of].
      iApply eval2_intro.
      iSplit.
      - iApply (Hread_bits with "[$Hbits $Hst Hmask HK]"). iIntros "Hbits Hst".
        iApply (Hread_mask with "[$Hmask Hbits Hst HK]"). iIntros "Hmask".
        iExists (Vint (Z.land w (Z.shiftl 1 k))).
        iSplit.
        + iSplit; [iLeft; iPureIntro; eapply eval_and; [apply _ | exact Hw | exact Hmask] | done].
        + iApply ("HK" with "Hbits Hst Hmask").
      - iApply (Hread_mask with "[$Hmask Hbits Hst HK]"). iIntros "Hmask".
        iApply (Hread_bits with "[$Hbits $Hst Hmask HK]"). iIntros "Hbits Hst".
        iExists (Vint (Z.land w (Z.shiftl 1 k))).
        iSplit.
        + iSplit; [iLeft; iPureIntro; eapply eval_and; [apply _ | exact Hw | exact Hmask] | done].
        + iApply ("HK" with "Hbits Hst Hmask"). }
    assert (Hzero :
      forall (K : val -> FreeTemps.t -> mpred),
        K (Vint 0) FreeTemps.id
        |-- wp_operand tu (Rbind "mask"%pstring mask_p (Remp (Some this) None Tbool))
              (Ecast (Cintegral Tuint) (Eint 0 Tint)) K).
    { intros K. iIntros "HK".
      iApply wp_operand_cast_integral.
      iApply wp_operand_int. iSplit; [iPureIntro; exact H0i|].
      iExists (Vint 0). iSplitR; [|iExact "HK"].
      iPureIntro. unfold conv_int; cbn [representation_type]; split; [exact H0i|reflexivity]. }
    assert (Hfin :
      forall ft, (ft ≡ FreeTemps.id) ->
        this ,, _field (Field flags_cls (field_name.Id "bits")) |-> primR Tuint q$m (Vint w) **
        this |-> structR flags_cls q$m **
        mask_p |-> primR Tuint qm$m (Vint (Z.shiftl 1 k)) **
        (Forall p : ptr,
           this ,, _field (Field flags_cls (field_name.Id "bits")) |-> primR Tuint q$m (Vint w) -*
           this |-> structR flags_cls q$m -*
           mask_p |-> primR Tuint qm$m (Vint (Z.shiftl 1 k)) -*
           p |-> primR Tbool 1$m (Vbool (BitLayout.get_bit w k)) -*
           Q p)
        |-- Exists v' : val,
            (eval_binop tu Bneq Tuint Tuint Tbool (Vint (Z.land w (Z.shiftl 1 k))) (Vint 0) v' ** True) //\\
            (res |-> tptsto_fuzzyR Tbool 1$m v' -*
             interp tu ft (|> ((|={top}=> Kcleanup tu [] (Kreturn QM (fun x => |> Q x))) (ReturnVal res))))).
    { intros ft Hft. iIntros "(Hbits & Hst & Hmask & HQ)".
      iExists (Vbool (BitLayout.get_bit w k)).
      iSplit.
      - iSplit; [|done]. iLeft. iPureIntro.
        rewrite <- (land_shiftl_1_neq_0 w k ltac:(lia)).
        eapply eval_neq; [apply _ | exact I | exact Hland_ty | exact H0u].
      - iIntros "Hres". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hres".
        rewrite Hft !interp_unfold. iModIntro. iNext. iModIntro.
        rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
        iNext. iApply ("HQ" with "Hbits Hst Hmask Hres"). }
    iApply eval2_intro.
    iSplit.
    - iApply (Hband with "[$Hbits $Hst $Hmask HQ]"). iIntros "Hbits Hst Hmask".
      iApply Hzero.
      simpl. iApply (Hfin (FreeTemps.id >*> (FreeTemps.id >*> FreeTemps.id))%free
                ltac:(by rewrite !left_id) with "[$Hbits $Hst $Hmask $HQ]").
    - iApply Hzero.
      iApply (Hband with "[$Hbits $Hst $Hmask HQ]"). iIntros "Hbits Hst Hmask".
      simpl. iApply (Hfin ((FreeTemps.id >*> FreeTemps.id) >*> FreeTemps.id)%free
                ltac:(by rewrite !left_id) with "[$Hbits $Hst $Hmask $HQ]").
  Qed.

  (** High-level corollary at the Layer 1 [FlagsRep] abstraction level:
      [Flags::get_bit(1 << 0)] returns [f.(FlagsModel.fl_seen)] directly from
      [this |-> flagsR q f], hiding the underlying 32-bit packing word [w]. *)
  Corollary wp_flags_get_bit_seen (tu : translation_unit) (this mask_p : ptr) (q qm : Qp)
      (f : FlagsModel.FlagsState) (Q : ptr -> epred) :
    this |-> flagsR q f **
    mask_p |-> primR Tuint qm$m (Vint 1) **
    (Forall p : ptr,
       this |-> flagsR q f -*
       mask_p |-> primR Tuint qm$m (Vint 1) -*
       p |-> primR Tbool 1$m (Vbool f.(FlagsModel.fl_seen)) -*
       Q p)
    |-- wp_method tu flags_get_bit_ast [this; mask_p] Q.
  Proof.
    iIntros "(Hf & Hmask & HQ)".
    iEval (unfold flagsR, cadical_flags_rep, cadical_flagsR; rewrite _at_exists) in "Hf".
    iDestruct "Hf" as (w) "Hf".
    iEval (rewrite !_at_sep !_at_offsetR _at_only_provable) in "Hf".
    iDestruct "Hf" as "(Hbits & Hst & [%Hdec %Hwf])".
    iDestruct (observe (has_type (Vint w) Tuint) with "Hbits") as "#Hty".
    rewrite has_type_has_type_prop. iDestruct "Hty" as %Hw.
    assert (Hseen : BitLayout.get_bit w 0 = f.(FlagsModel.fl_seen)).
    { unfold FlagsModel.decode_flags in Hdec.
      destruct (FlagsModel.Z_to_status (BitLayout.get_field w 25 3)); [|discriminate].
      injection Hdec as <-. reflexivity. }
    rewrite <- Hseen.
    change 1 with (Z.shiftl 1 0).
    iApply (wp_flags_get_bit tu this mask_p q qm w 0 Q ltac:(lia) Hw with "[$Hbits $Hst $Hmask HQ]").
    iIntros (p) "Hbits Hst Hmask Hres".
    iApply ("HQ" with "[Hbits Hst] Hmask Hres").
    unfold flagsR, cadical_flags_rep, cadical_flagsR.
    rewrite _at_exists. iExists w.
    rewrite !_at_sep !_at_offsetR _at_only_provable.
    iFrame. iPureIntro. split; assumption.
  Qed.

End CaDiCaLFlags.
