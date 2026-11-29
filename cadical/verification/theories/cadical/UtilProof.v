(*
 * Layer 3: Concrete CaDiCaL Scalar Utility BRiCk Proofs
 *
 * Verifies [CaDiCaL::bign(int)] and [CaDiCaL::sign(int)] directly against
 * the [cpp2v]-generated AST in [cadical_core_cpp.source], connecting C++
 * literal sign operations directly to [SatModel.lit_sign].
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.notations.
From CaDiCaLVerif.spec Require Import SatModel.
From CaDiCaLVerif.ast Require Import cadical_core_cpp.
From CaDiCaLVerif.cadical Require Import VarWatchProof.

Open Scope Z_scope.

Section CaDiCaLUtil.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** Exact [cpp2v] AST of [CaDiCaL::sign(int)] and [CaDiCaL::bign(int)]. *)
  Definition sign_name : obj_name := "CaDiCaL::sign(int)"%cpp_name.
  Definition bign_name : obj_name := "CaDiCaL::bign(int)"%cpp_name.

  Definition sign_ast : Func :=
    Build_Func Tschar [("lit"%pstring, Tint)] CC_C Ar_Definite exception_spec.MayThrow
      (Some (Impl (Sseq [
        Sreturn (Some (Ecast (Cintegral Tschar)
          (Ebinop Bsub
            (Ecast (Cintegral Tint)
              (Ebinop Bgt (Ecast Cl2r (Evar "lit"%pstring Tint)) (Eint 0%Z Tint) Tbool))
            (Ecast (Cintegral Tint)
              (Ebinop Blt (Ecast Cl2r (Evar "lit"%pstring Tint)) (Eint 0%Z Tint) Tbool))
            Tint)))]))).

  Definition bign_ast : Func :=
    Build_Func Tuint [("lit"%pstring, Tint)] CC_C Ar_Definite exception_spec.MayThrow
      (Some (Impl (Sseq [
        Sreturn (Some (Ecast (Cintegral Tuint)
          (Ebinop Badd (Eint 1%Z Tint)
            (Ecast (Cintegral Tint)
              (Ebinop Blt (Ecast Cl2r (Evar "lit"%pstring Tint)) (Eint 0%Z Tint) Tbool))
            Tint)))]))).

  (** Machine-checked AST identities against [cadical_core_cpp.source]. *)
  Lemma sign_in_tu :
    cadical_core_cpp.source.(symbols) !! sign_name = Some (Ofunction sign_ast).
  Proof. vm_compute. reflexivity. Qed.

  Lemma bign_in_tu :
    cadical_core_cpp.source.(symbols) !! bign_name = Some (Ofunction bign_ast).
  Proof. vm_compute. reflexivity. Qed.

  (** Helper: reading an [int] local variable ["lit"] in BRiCk. *)
  Lemma wp_read_int_var (tu : translation_unit) (ρ : region) (p : ptr) (q : Qp) (v : Z) Q :
    _local ρ "lit"%pstring = p ->
    p |-> primR Tint q$m (Vint v) **
    (p |-> primR Tint q$m (Vint v) -* Q (Vint v) FreeTemps.id)
    |-- wp_operand tu ρ (Ecast Cl2r (Evar "lit"%pstring Tint)) Q.
  Proof.
    intros Hloc. iIntros "[Hp HQ]".
    iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_var.
    rewrite Hloc. cbn [read_decl].
    iDestruct (observe (reference_to Tint p) with "Hp") as "#Href".
    iSplitR; [iExact "Href"|].
    iExists (Vint v).
    iSplit.
    - iExists (cQp.mk false q). iSplitL "Hp"; [iExact "Hp" | done].
    - iApply ("HQ" with "Hp").
  Qed.

  (** Helper: [bool -> int] integral promotion maps [Vbool b] to [Vint (if b then 1 else 0)]. *)
  Lemma conv_bool_to_int (tu : translation_unit) (b : bool) :
    conv_int tu Tbool Tint (Vbool b) (Vint (if b then 1 else 0)).
  Proof.
    unfold conv_int. cbn [representation_type].
    split.
    - rewrite has_type_prop_bool. exists b. reflexivity.
    - destruct b; reflexivity.
  Qed.

  (** Helper: [int -> uint] conversion for small non-negative integers. *)
  Lemma conv_small_int_to_uint (tu : translation_unit) (z : Z) :
    0 <= z < 4 ->
    conv_int tu Tint Tuint (Vint z) (Vint z).
  Proof.
    intros Hz. unfold conv_int. cbn [representation_type].
    split.
    - rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia.
    - f_equal. unfold to_unsigned. rewrite /bitsize.bitsN /=.
      rewrite Z.mod_small; [reflexivity | lia].
  Qed.

  (** Helper: [int -> signed char] conversion for [-1, 0, 1]. *)
  Lemma conv_sign_to_schar (tu : translation_unit) (z : Z) :
    -1 <= z <= 1 ->
    conv_int tu Tint Tschar (Vint z) (Vint z).
  Proof.
    intros Hz. unfold conv_int. cbn [representation_type].
    split.
    - rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia.
    - destruct (lang_version.le lang_version.Cpp20 (language_version tu)).
      + f_equal. unfold to_signed.
        rewrite /bitsize.min_val /bitsize.max_val /bitsize.bitsN /=.
        assert (z = -1 \/ z = 0 \/ z = 1) as [->|[->| ->]] by lia; reflexivity.
      + split; [|reflexivity].
        rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia.
  Qed.

  (** Concrete BRiCk proof of [CaDiCaL::bign(int lit)]:
      returns [1] for [lit >= 0] and [2] for [lit < 0]. *)
  Theorem wp_bign (tu : translation_unit) (lit_p : ptr) (q : Qp) (lit : Z)
      (Q : ptr -> epred) :
    has_type_prop (Vint lit) Tint ->
    lit_p |-> primR Tint q$m (Vint lit) **
    (Forall p : ptr,
       lit_p |-> primR Tint q$m (Vint lit) -*
       p |-> primR Tuint 1$m (Vint (if lit <? 0 then 2 else 1)) -*
       Q p)
    |-- wp_func tu bign_ast [lit_p] Q.
  Proof.
    intros Hty.
    iIntros "[Hlit HQ]".
    iApply wp_func_intro.
    unfold bign_ast. cbn.
    iNext.
    iApply wp_seq.
    rewrite wp_block_unfold.
    iApply wp_return.
    cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro.
    iIntros (res).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    cbn [qual_norm drop_qualifiers].
    iApply wp_operand_cast_integral.
    iApply wp_operand_binop; [reflexivity|].
    cbn [drop_qualifiers type_of].
    assert (Hb : has_type_prop (Vint 0) Tint) by
      (rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=; lia).
    assert (H1 : has_type_prop (Vint 1) Tint) by
      (rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=; lia).
    assert (Hblt :
      forall (K : val -> FreeTemps.t -> mpred),
        lit_p |-> primR Tint q$m (Vint lit) **
        (lit_p |-> primR Tint q$m (Vint lit) -*
         K (Vint (if lit <? 0 then 1 else 0)) (FreeTemps.id >*> FreeTemps.id)%free)
        |-- wp_operand tu (Rbind "lit"%pstring lit_p (Remp None None Tuint))
              (Ecast (Cintegral Tint)
                (Ebinop Blt (Ecast Cl2r (Evar "lit"%pstring Tint)) (Eint 0 Tint) Tbool)) K).
    { intros K. iIntros "[Hlit HK]".
      iApply wp_operand_cast_integral.
      iApply wp_operand_binop; [reflexivity|].
      cbn [drop_qualifiers type_of].
      iApply eval2_intro.
      assert (Hlt_fin :
        forall ft,
          lit_p |-> primR Tint q$m (Vint lit) **
          (lit_p |-> primR Tint q$m (Vint lit) -*
           K (Vint (if lit <? 0 then 1 else 0)) ft)
          |-- Exists v' : val,
              (eval_binop tu Blt Tint Tint Tbool (Vint lit) (Vint 0) v' ** True) //\\
              (Exists v'' : val,
                [| conv_int tu Tbool Tint v' v'' |] ** K v'' ft)).
      { intros ft. iIntros "[Hlit HK]".
        iExists (Vbool (bool_decide (lit < 0))).
        iSplit.
        - iSplit; [iLeft; iPureIntro; eapply eval_lt; [apply _ | exact I | exact Hty | exact Hb] | done].
        - iExists (Vint (if lit <? 0 then 1 else 0)).
          iSplitR.
          + iPureIntro.
            replace (if lit <? 0 then 1 else 0) with (if bool_decide (lit < 0) then 1 else 0)
              by (destruct (Z.ltb_spec lit 0); case_bool_decide; lia || reflexivity).
            apply conv_bool_to_int.
          + iApply ("HK" with "Hlit"). }
      iSplit.
      - iApply (wp_read_int_var with "[$Hlit HK]"); [reflexivity|].
        iIntros "Hlit".
        iApply wp_operand_int. iSplit; [iPureIntro; exact Hb|].
        simpl. iApply (Hlt_fin with "[$Hlit $HK]").
      - iApply wp_operand_int. iSplit; [iPureIntro; exact Hb|].
        iApply (wp_read_int_var with "[$Hlit HK]"); [reflexivity|].
        iIntros "Hlit".
        simpl. iApply (Hlt_fin with "[$Hlit $HK]"). }
    assert (Hfin :
      forall ft, (ft ≡ FreeTemps.id) ->
        lit_p |-> primR Tint q$m (Vint lit) **
        (Forall p : ptr,
           lit_p |-> primR Tint q$m (Vint lit) -*
           p |-> primR Tuint 1$m (Vint (if lit <? 0 then 2 else 1)) -*
           Q p)
        |-- Exists v' : val,
            (eval_binop tu Badd Tint Tint Tint (Vint 1) (Vint (if lit <? 0 then 1 else 0)) v' ** True) //\\
            (Exists v'' : val,
              [| conv_int tu Tint Tuint v' v'' |] **
              (res |-> tptsto_fuzzyR Tuint 1$m v'' -*
               interp tu ft (|> ((|={top}=> Kcleanup tu [] (Kreturn QM (fun x => |> Q x))) (ReturnVal res)))))).
    { intros ft Hft. iIntros "[Hlit HQ]".
      iExists (Vint (1 + (if lit <? 0 then 1 else 0))).
      iSplit.
      - iSplit; [|done]. iLeft. iPureIntro.
        eapply eval_add; [exact H1 |
          rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=; destruct (lit <? 0); lia |
          reflexivity |
          rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=; destruct (lit <? 0); lia].
      - iExists (Vint (if lit <? 0 then 2 else 1)).
        iSplitR.
        + iPureIntro.
          replace (1 + (if lit <? 0 then 1 else 0)) with (if lit <? 0 then 2 else 1)
            by (destruct (lit <? 0); lia).
          apply conv_small_int_to_uint. destruct (lit <? 0); lia.
        + iIntros "Hres". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hres".
          rewrite Hft !interp_unfold. iModIntro. iNext. iModIntro.
          rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
          iNext. iApply ("HQ" with "Hlit Hres"). }
    iApply eval2_intro.
    iSplit.
    - iApply wp_operand_int. iSplit; [iPureIntro; exact H1|].
      iApply (Hblt with "[$Hlit HQ]"). iIntros "Hlit".
      simpl. iApply (Hfin ((FreeTemps.id >*> FreeTemps.id) >*> FreeTemps.id)%free
                ltac:(by rewrite !left_id) with "[$Hlit $HQ]").
    - iApply (Hblt with "[$Hlit HQ]"). iIntros "Hlit".
      iApply wp_operand_int. iSplit; [iPureIntro; exact H1|].
      simpl. iApply (Hfin (FreeTemps.id >*> (FreeTemps.id >*> FreeTemps.id))%free
                ltac:(by rewrite !left_id) with "[$Hlit $HQ]").
  Qed.

  (** Concrete BRiCk proof of [CaDiCaL::sign(int lit)]:
      returns [SatModel.lit_sign lit] (1 for lit > 0, -1 for lit < 0, 0 for 0)
      as [signed char], directly bridging the C++ implementation to Layer 0. *)
  Theorem wp_sign (tu : translation_unit) (lit_p : ptr) (q : Qp) (lit : Z)
      (Q : ptr -> epred) :
    has_type_prop (Vint lit) Tint ->
    lit_p |-> primR Tint q$m (Vint lit) **
    (Forall p : ptr,
       lit_p |-> primR Tint q$m (Vint lit) -*
       p |-> primR Tschar 1$m (Vint (SatModel.lit_sign lit)) -*
       Q p)
    |-- wp_func tu sign_ast [lit_p] Q.
  Proof.
    intros Hty.
    iIntros "[Hlit HQ]".
    iApply wp_func_intro.
    unfold sign_ast. cbn.
    iNext.
    iApply wp_seq.
    rewrite wp_block_unfold.
    iApply wp_return.
    cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro.
    iIntros (res).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    cbn [qual_norm drop_qualifiers].
    iApply wp_operand_cast_integral.
    iApply wp_operand_binop; [reflexivity|].
    cbn [drop_qualifiers type_of].
    assert (H0 : has_type_prop (Vint 0) Tint) by
      (rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=; lia).
    assert (Hgt :
      forall (K : val -> FreeTemps.t -> mpred),
        lit_p |-> primR Tint q$m (Vint lit) **
        (lit_p |-> primR Tint q$m (Vint lit) -*
         K (Vint (if 0 <? lit then 1 else 0)) (FreeTemps.id >*> FreeTemps.id)%free)
        |-- wp_operand tu (Rbind "lit"%pstring lit_p (Remp None None Tschar))
              (Ecast (Cintegral Tint)
                (Ebinop Bgt (Ecast Cl2r (Evar "lit"%pstring Tint)) (Eint 0 Tint) Tbool)) K).
    { intros K. iIntros "[Hlit HK]".
      iApply wp_operand_cast_integral.
      iApply wp_operand_binop; [reflexivity|].
      cbn [drop_qualifiers type_of].
      iApply eval2_intro.
      assert (Hgt_fin :
        forall ft,
          lit_p |-> primR Tint q$m (Vint lit) **
          (lit_p |-> primR Tint q$m (Vint lit) -*
           K (Vint (if 0 <? lit then 1 else 0)) ft)
          |-- Exists v' : val,
              (eval_binop tu Bgt Tint Tint Tbool (Vint lit) (Vint 0) v' ** True) //\\
              (Exists v'' : val,
                [| conv_int tu Tbool Tint v' v'' |] ** K v'' ft)).
      { intros ft. iIntros "[Hlit HK]".
        iExists (Vbool (bool_decide (lit > 0))).
        iSplit.
        - iSplit; [iLeft; iPureIntro; eapply eval_gt; [apply _ | exact I | exact Hty | exact H0] | done].
        - iExists (Vint (if 0 <? lit then 1 else 0)).
          iSplitR.
          + iPureIntro.
            replace (if 0 <? lit then 1 else 0) with (if bool_decide (lit > 0) then 1 else 0)
              by (destruct (Z.ltb_spec 0 lit); case_bool_decide; lia || reflexivity).
            apply conv_bool_to_int.
          + iApply ("HK" with "Hlit"). }
      iSplit.
      - iApply (wp_read_int_var with "[$Hlit HK]"); [reflexivity|].
        iIntros "Hlit". iApply wp_operand_int. iSplit; [iPureIntro; exact H0|].
        simpl. iApply (Hgt_fin with "[$Hlit $HK]").
      - iApply wp_operand_int. iSplit; [iPureIntro; exact H0|].
        iApply (wp_read_int_var with "[$Hlit HK]"); [reflexivity|].
        iIntros "Hlit". simpl. iApply (Hgt_fin with "[$Hlit $HK]"). }
    assert (Hlt :
      forall (K : val -> FreeTemps.t -> mpred),
        lit_p |-> primR Tint q$m (Vint lit) **
        (lit_p |-> primR Tint q$m (Vint lit) -*
         K (Vint (if lit <? 0 then 1 else 0)) (FreeTemps.id >*> FreeTemps.id)%free)
        |-- wp_operand tu (Rbind "lit"%pstring lit_p (Remp None None Tschar))
              (Ecast (Cintegral Tint)
                (Ebinop Blt (Ecast Cl2r (Evar "lit"%pstring Tint)) (Eint 0 Tint) Tbool)) K).
    { intros K. iIntros "[Hlit HK]".
      iApply wp_operand_cast_integral.
      iApply wp_operand_binop; [reflexivity|].
      cbn [drop_qualifiers type_of].
      iApply eval2_intro.
      assert (Hlt_fin :
        forall ft,
          lit_p |-> primR Tint q$m (Vint lit) **
          (lit_p |-> primR Tint q$m (Vint lit) -*
           K (Vint (if lit <? 0 then 1 else 0)) ft)
          |-- Exists v' : val,
              (eval_binop tu Blt Tint Tint Tbool (Vint lit) (Vint 0) v' ** True) //\\
              (Exists v'' : val,
                [| conv_int tu Tbool Tint v' v'' |] ** K v'' ft)).
      { intros ft. iIntros "[Hlit HK]".
        iExists (Vbool (bool_decide (lit < 0))).
        iSplit.
        - iSplit; [iLeft; iPureIntro; eapply eval_lt; [apply _ | exact I | exact Hty | exact H0] | done].
        - iExists (Vint (if lit <? 0 then 1 else 0)).
          iSplitR.
          + iPureIntro.
            replace (if lit <? 0 then 1 else 0) with (if bool_decide (lit < 0) then 1 else 0)
              by (destruct (Z.ltb_spec lit 0); case_bool_decide; lia || reflexivity).
            apply conv_bool_to_int.
          + iApply ("HK" with "Hlit"). }
      iSplit.
      - iApply (wp_read_int_var with "[$Hlit HK]"); [reflexivity|].
        iIntros "Hlit". iApply wp_operand_int. iSplit; [iPureIntro; exact H0|].
        simpl. iApply (Hlt_fin with "[$Hlit $HK]").
      - iApply wp_operand_int. iSplit; [iPureIntro; exact H0|].
        iApply (wp_read_int_var with "[$Hlit HK]"); [reflexivity|].
        iIntros "Hlit". simpl. iApply (Hlt_fin with "[$Hlit $HK]"). }
    assert (Hfin :
      forall ft, (ft ≡ FreeTemps.id) ->
        lit_p |-> primR Tint q$m (Vint lit) **
        (Forall p : ptr,
           lit_p |-> primR Tint q$m (Vint lit) -*
           p |-> primR Tschar 1$m (Vint (SatModel.lit_sign lit)) -*
           Q p)
        |-- Exists v' : val,
            (eval_binop tu Bsub Tint Tint Tint
              (Vint (if 0 <? lit then 1 else 0))
              (Vint (if lit <? 0 then 1 else 0)) v' ** True) //\\
            (Exists v'' : val,
              [| conv_int tu Tint Tschar v' v'' |] **
              (res |-> tptsto_fuzzyR Tschar 1$m v'' -*
               interp tu ft (|> ((|={top}=> Kcleanup tu [] (Kreturn QM (fun x => |> Q x))) (ReturnVal res)))))).
    { intros ft Hft. iIntros "[Hlit HQ]".
      iExists (Vint ((if 0 <? lit then 1 else 0) - (if lit <? 0 then 1 else 0))).
      iSplit.
      - iSplit; [|done]. iLeft. iPureIntro.
        eapply eval_sub; [
          rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=; destruct (0 <? lit); lia |
          rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=; destruct (lit <? 0); lia |
          reflexivity |
          rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=; destruct (0 <? lit), (lit <? 0); lia].
      - iExists (Vint (SatModel.lit_sign lit)).
        iSplitR.
        + iPureIntro.
          rewrite <- SatModel.lit_sign_spec.
          apply conv_sign_to_schar.
          unfold SatModel.lit_sign. destruct (0 <? lit), (lit <? 0); lia.
        + iIntros "Hres". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hres".
          rewrite Hft !interp_unfold. iModIntro. iNext. iModIntro.
          rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
          iNext. iApply ("HQ" with "Hlit Hres"). }
    iApply eval2_intro.
    iSplit.
    - iApply (Hgt with "[$Hlit HQ]"). iIntros "Hlit".
      iApply (Hlt with "[$Hlit HQ]"). iIntros "Hlit".
      simpl. iApply (Hfin ((FreeTemps.id >*> FreeTemps.id) >*> (FreeTemps.id >*> FreeTemps.id))%free
                ltac:(by rewrite !left_id) with "[$Hlit $HQ]").
    - iApply (Hlt with "[$Hlit HQ]"). iIntros "Hlit".
      iApply (Hgt with "[$Hlit HQ]"). iIntros "Hlit".
      simpl. iApply (Hfin ((FreeTemps.id >*> FreeTemps.id) >*> (FreeTemps.id >*> FreeTemps.id))%free
                ltac:(by rewrite !left_id) with "[$Hlit $HQ]").
  Qed.

End CaDiCaLUtil.
