From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockQueueSearchProof
  StockQueueCallerProof StockScoreSelectorProof StockDecisionDispatchProof StockSatisfiedProof StockRandomSequenceProof.

Open Scope Z_scope.

Definition stock_rng_class : globname := "CaDiCaL::Random"%cpp_name.
Definition stock_rng_this := Ethis (Tptr (Tnamed stock_rng_class)).
Definition stock_rng_state :=
  Emember true stock_rng_this (field_name.Id "state") false Tulonglong.
Definition stock_rng_word := 18446744073709551616.
Definition stock_rng_wrap value := value mod stock_rng_word.
Definition stock_rng_multiplier := 6364136223846793005.
Definition stock_rng_increment := 1442695040888963407.
Definition stock_rng_after_mul state := stock_rng_wrap (state * stock_rng_multiplier).
Definition stock_rng_next state := stock_rng_wrap (stock_rng_after_mul state + stock_rng_increment).

Local Definition stock_rng_affine x := x * stock_rng_multiplier + stock_rng_increment.
Local Definition stock_rng_period k := Z.of_nat (2 ^ k)%nat.

Local Lemma stock_rng_period_succ k : stock_rng_period (S k) = 2 * stock_rng_period k.
Proof. unfold stock_rng_period. rewrite Nat.pow_succ_r; [|lia]. rewrite Nat2Z.inj_mul. reflexivity. Qed.

(** After 2^k steps, the unwrapped generator is affine with multiplier
    congruent to 1 modulo 2^(k+2) and increment an odd multiple of 2^k. *)
Local Lemma stock_rng_affine_power k :
  exists u v, forall x,
    Nat.iter (2 ^ k) stock_rng_affine x =
      (1 + 4 * stock_rng_period k * u) * x + stock_rng_period k * (2 * v + 1).
Proof.
  induction k as [|k (u & v & H)].
  - exists ((stock_rng_multiplier - 1) / 4), ((stock_rng_increment - 1) / 2).
    intros x. change (x * stock_rng_multiplier + stock_rng_increment =
      stock_rng_multiplier * x + stock_rng_increment).
    now rewrite (Z.mul_comm x stock_rng_multiplier).
  - set (p := stock_rng_period k).
    exists (u + 2 * p * u * u), (v + p * u * (2 * v + 1)).
    intros x. rewrite Nat.pow_succ_r; [|lia].
    replace (2 * 2 ^ k)%nat with (2 ^ k + 2 ^ k)%nat by lia.
    rewrite Nat.iter_add !H stock_rng_period_succ. fold p. ring.
Qed.

(** Every residue modulo 2^k occurs among the first 2^k iterates.
    The next block toggles bit k while preserving the lower bits. *)
Local Lemma stock_rng_affine_reaches k start target :
  exists n d, (n < 2 ^ k)%nat /\
    Nat.iter n stock_rng_affine start = target + stock_rng_period k * d.
Proof.
  induction k as [|k (n & d & Hn & Hstep)].
  - exists 0%nat, (start - target). split; [simpl; lia|]. change (start = target + 1 * (start - target)). ring.
  - destruct (stock_rng_affine_power k) as (u & v & Hpow).
    pose proof (Z.div_mod d 2 ltac:(lia)) as Hdiv.
    pose proof (Z.mod_pos_bound d 2 ltac:(lia)) as Hrem.
    set (p := stock_rng_period k) in *.
    rewrite stock_rng_period_succ. fold p.
    rewrite Nat.pow_succ_r; [|lia].
    destruct (decide (d mod 2 = 0)) as [Heven | Hodd].
    + exists n, (d / 2). split; [lia|].
      rewrite Hstep. replace d with (2 * (d / 2)) at 1 by lia. ring.
    + set (x := Nat.iter n stock_rng_affine start) in *.
      exists (2 ^ k + n)%nat, (d / 2 + 2 * u * x + v + 1).
      split; [lia|].
      rewrite Nat.iter_add. fold x. rewrite Hpow. fold p.
      assert (Hd : d = 2 * (d / 2) + 1) by lia.
      replace ((1 + 4 * p * u) * x + p * (2 * v + 1))
        with (x + p * (4 * u * x + 2 * v + 1)) by ring.
      rewrite {1}Hstep {1}Hd. ring.
Qed.

Local Lemma stock_rng_mod_affine x :
  stock_rng_next (stock_rng_wrap x) = stock_rng_wrap (stock_rng_affine x).
Proof.
  assert (Hw : stock_rng_word <> 0) by (unfold stock_rng_word; lia).
  unfold stock_rng_next, stock_rng_after_mul, stock_rng_wrap, stock_rng_affine.
  rewrite Z.mul_mod_idemp_l; [|exact Hw]. now apply Z.add_mod_idemp_l.
Qed.

Local Lemma stock_rng_iter_wrap n x :
  Nat.iter n stock_rng_next (stock_rng_wrap x) =
  stock_rng_wrap (Nat.iter n stock_rng_affine x).
Proof. induction n; simpl; [reflexivity|]. rewrite IHn. apply stock_rng_mod_affine. Qed.

Theorem stock_rng_reaches_word start target :
  0 <= start < stock_rng_word -> 0 <= target < stock_rng_word ->
  exists n, Z.of_nat n < stock_rng_word /\ Nat.iter n stock_rng_next start = target.
Proof.
  intros Hstart Htarget.
  assert (Hperiod : stock_rng_period 64 = stock_rng_word).
  { unfold stock_rng_period. rewrite Nat2Z.inj_pow. reflexivity. }
  destruct (stock_rng_affine_reaches 64 start target) as (n & d & Hn & Hiter).
  exists n. split.
  - rewrite -Hperiod. unfold stock_rng_period. now apply Nat2Z.inj_lt.
  - replace start with (stock_rng_wrap start) at 1
      by (unfold stock_rng_wrap; now apply Z.mod_small).
    rewrite stock_rng_iter_wrap Hiter Hperiod. unfold stock_rng_wrap.
    rewrite (Z.mul_comm stock_rng_word d) Z.mod_add; [now apply Z.mod_small|].
    discriminate.
Qed.

Definition stock_rng_literal value := Ecast (Cintegral Tulonglong) (Eint value Tulong).
Definition stock_rng_next_mul :=
  Sexpr (Eassign_op Bmul stock_rng_state (stock_rng_literal stock_rng_multiplier) Tulonglong).
Definition stock_rng_next_add :=
  Sexpr (Eassign_op Badd stock_rng_state (stock_rng_literal stock_rng_increment) Tulonglong).
Definition stock_rng_read := Ecast Cl2r stock_rng_state.
Definition stock_rng_next_name : obj_name := "CaDiCaL::Random::next()"%cpp_name.
Definition stock_rng_next_ast : Method :=
  Build_Method Tulonglong stock_rng_class QM [] CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq [
      stock_rng_next_mul; stock_rng_next_add; release_assert; Sreturn (Some stock_rng_read)]))).

Lemma stock_rng_next_in_tu :
  stock_decision_tu.(symbols) !! stock_rng_next_name = Some (Omethod stock_rng_next_ast).
Proof. vm_compute. reflexivity. Qed.

Lemma stock_rng_wrap_range value : 0 <= stock_rng_wrap value < stock_rng_word.
Proof. unfold stock_rng_wrap, stock_rng_word. apply Z.mod_pos_bound. lia. Qed.

Section RandomWord.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_rng_address (rng : ptr) :=
    rng ,, @o_field σ (Field stock_rng_class (field_name.Id "state")).
  Definition stock_rngR (rng : ptr) q state : mpred :=
    (rng |-> structR stock_rng_class q$m **
     stock_rng_address rng |-> primR Tulonglong 1$m (Vint state))%I.

  Local Lemma stock_rng_has_word value :
    0 <= value < stock_rng_word -> has_type_prop (Vint value) Tulonglong.
  Proof. unfold stock_rng_word. rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia. Qed.

  Local Lemma stock_rng_conv_word tu from value :
    (from = Tulonglong \/ from = Tulong) ->
    has_type_prop (Vint value) from -> 0 <= value < stock_rng_word ->
    conv_int tu from Tulonglong (Vint value) (Vint value).
  Proof.
    intros [-> | ->] Hty Hbound; unfold conv_int; split; try exact Hty;
      cbn [representation_type]; unfold to_unsigned;
      f_equal; symmetry; apply Z.mod_small; exact Hbound.
  Qed.

  Local Lemma wp_stock_rng_literal ρ value K :
    0 <= value < stock_rng_word ->
    K (Vint value) FreeTemps.id |-- wp_operand stock_decision_tu ρ (stock_rng_literal value) K.
  Proof.
    intros Hbound. iIntros "HK". unfold stock_rng_literal.
    iApply wp_operand_cast_integral. iApply wp_operand_int.
    assert (Htype : has_type_prop (Vint value) Tulong).
    { unfold stock_rng_word in Hbound. rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia. }
    iSplitR; [done|]. iExists (Vint value). iSplitR.
    - iPureIntro. apply stock_rng_conv_word; [now right|exact Htype|exact Hbound].
    - iExact "HK".
  Qed.

  Local Lemma wp_stock_rng_cell ρ (rng : ptr) q state K :
    _this ρ = rng ->
    stock_rngR rng q state **
    (stock_rngR rng q state -* K (stock_rng_address rng) FreeTemps.id)
    |-- wp_lval stock_decision_tu ρ stock_rng_state K.
  Proof.
    intros Hthis. iIntros "([HR HC] & HK)".
    unfold stock_rng_state, stock_rng_this. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_rng_class rng q false
      with "[$HR HC HK]"); [exact Hthis|].
    iIntros "HR". cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tulonglong _) with "HC") as "#Href".
    iSplitR; [iExact "Href"|]. iApply ("HK" with "[$HR $HC]").
  Qed.

  Lemma wp_stock_rng_read ρ (rng : ptr) q state K :
    _this ρ = rng ->
    stock_rngR rng q state ** (stock_rngR rng q state -* K (Vint state) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ stock_rng_read K.
  Proof.
    intros Hthis. iIntros "[HR HK]". unfold stock_rng_read.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_rng_cell with "[$HR HK]"); [exact Hthis|].
    iIntros "[HR HC]". iExists (Vint state). iSplit.
    - iExists (cQp.mk false 1). iFrame "HC".
    - iApply ("HK" with "[$HR $HC]").
  Qed.

  Local Lemma wp_stock_rng_update ρ (rng : ptr) q op expr state rhs result (P : mpred) K :
    _this ρ = rng -> (op = Bmul \/ op = Badd) -> type_of expr = Tulonglong ->
    0 <= state < stock_rng_word -> 0 <= result < stock_rng_word ->
    eval_binop_pure stock_decision_tu op Tulonglong Tulonglong Tulonglong
      (Vint state) (Vint rhs) (Vint result) ->
    (forall K_e, P ** (P -* K_e (Vint rhs) FreeTemps.id)
      |-- wp_operand stock_decision_tu ρ expr K_e) ->
    stock_rngR rng q state ** P **
    (stock_rngR rng q result -* P -* K (stock_rng_address rng) (FreeTemps.id >*> FreeTemps.id)%free)
    |-- wp_lval stock_decision_tu ρ (Eassign_op op stock_rng_state expr Tulonglong) K.
  Proof.
    intros Hthis [-> | ->] Htype Hstate Hresult Hop Hread; iIntros "(HR & HP & HK)".
    all: iApply wp_lval_bop_assign; [reflexivity|].
    all: rewrite Htype; cbn [evaluation_order.order_of evaluation_order.since_cpp17 WPE.eval2];
      unfold WPE.Mseq.
    all: iApply (Hread with "[$HP HR HK]"); iIntros "HP".
    all: iApply (wp_stock_rng_cell with "[$HR HP HK]"); [exact Hthis|].
    all: iIntros "[HR HC]"; iExists (Vint state), (Vint state), (Vint result), (Vint result); iSplit.
    all: try solve [
      iSplitR; [iPureIntro; left; apply stock_rng_conv_word; [now left|apply stock_rng_has_word; exact Hstate|exact Hstate]|];
      iSplitR; [done|]; iSplitR; [iLeft; iPureIntro; exact Hop|];
      iSplitR; [iPureIntro; left; apply stock_rng_conv_word; [now left|apply stock_rng_has_word; exact Hresult|exact Hresult]|done]].
    all: iFrame "HC"; iIntros "HC"; iApply ("HK" with "[$HR $HC] HP").
  Qed.

  Local Lemma wp_stock_rng_literal_update ρ (rng : ptr) q op state rhs result ss (K : Kpred) :
    _this ρ = rng -> (op = Bmul \/ op = Badd) ->
    0 <= state < stock_rng_word -> 0 <= rhs < stock_rng_word -> 0 <= result < stock_rng_word ->
    eval_binop_pure stock_decision_tu op Tulonglong Tulonglong Tulonglong
      (Vint state) (Vint rhs) (Vint result) ->
    stock_rngR rng q state ** (stock_rngR rng q result -* wp_block stock_decision_tu ρ ss K)
    |-- wp_block stock_decision_tu ρ
      (Sexpr (Eassign_op op stock_rng_state (stock_rng_literal rhs) Tulonglong) :: ss) K.
  Proof.
    intros Hthis Hop Hstate Hrhs Hres Heval. iIntros "[HR HK]".
    rewrite (wp_block_unfold stock_decision_tu ρ (_ :: ss) K).
    iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of is_bf_glvalue]. iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_rng_update _ _ _ _ _ _ rhs result emp%I with "[$HR HK]");
      [exact Hthis|exact Hop|reflexivity|exact Hstate|exact Hres|exact Heval| |].
    - intros K_e. iIntros "[_ HK]". iApply wp_stock_rng_literal; [exact Hrhs|].
      iApply "HK". done.
    - iSplitR; [done|]. iIntros "HR _".
      iApply (ft_nop_seq _ _ _ (ft_nop_id stock_decision_tu) (ft_nop_id stock_decision_tu)).
      iApply wp_block_fupd_mono. iApply ("HK" with "HR").
  Qed.

  Theorem wp_stock_rng_next (rng : ptr) q state (Q : ptr -> epred) :
    0 <= state < stock_rng_word ->
    stock_rngR rng q state **
    (Forall (rp : ptr), stock_rngR rng q (stock_rng_next state) -*
      rp |-> primR Tulonglong 1$m (Vint (stock_rng_next state)) -* Q rp)
    |-- wp_method stock_decision_tu stock_rng_next_ast [rng] Q.
  Proof.
    intros Hstate. iIntros "[HR HQ]". iApply wp_method_intro.
    unfold stock_rng_next_ast. cbn. iNext. iApply wp_seq.
    unfold stock_rng_next_mul, stock_rng_next_add.
    iApply (wp_stock_rng_literal_update with "[$HR HQ]");
      [reflexivity|now left|exact Hstate|unfold stock_rng_word, stock_rng_multiplier; lia|apply stock_rng_wrap_range| |].
    - eapply eval_mul.
      + now apply stock_rng_has_word.
      + apply stock_rng_has_word. unfold stock_rng_word, stock_rng_multiplier. lia.
      + reflexivity.
      + apply stock_rng_has_word, stock_rng_wrap_range.
    - iIntros "HR".
      iApply (wp_stock_rng_literal_update with "[$HR HQ]");
        [reflexivity|now right|apply stock_rng_wrap_range|unfold stock_rng_word, stock_rng_increment; lia|
         apply stock_rng_wrap_range| |].
      + eapply eval_add.
        * apply stock_rng_has_word, stock_rng_wrap_range.
        * apply stock_rng_has_word. unfold stock_rng_word, stock_rng_increment. lia.
        * reflexivity.
        * apply stock_rng_has_word, stock_rng_wrap_range.
      + iIntros "HR". iApply wp_stock_release_assert.
        rewrite wp_block_unfold. iModIntro. iNext. iModIntro.
        iApply wp_return. cbn [get_return_type Kseq].
        iIntros (rp). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
        iApply (wp_stock_rng_read with "[$HR HQ]"); [reflexivity|].
        iIntros "HR Hret". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hret".
        iApply (ft_nop_id stock_decision_tu). iNext.
        rewrite /Kseq /Kseq_inner /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
        iModIntro. unfold KP. simpl. iNext. iApply ("HQ" with "HR Hret").
  Qed.
End RandomWord.

Definition stock_rng_local := Evar "random" (Tnamed stock_rng_class).
Definition stock_rng_next_call :=
  Emember_call false (inl (stock_rng_next_name, Direct,
    Tfunction (@FunctionType type CC_C Ar_Definite Tulonglong []))) stock_rng_local [].
Definition stock_rng_max_var :=
  Ecast (Cintegral Tulonglong) (stock_satisfied_int_field "max_var").
Definition stock_rng_one := Ecast (Cintegral Tulonglong) (Eint 1 Tint).
Definition stock_rng_candidate_rem := Ebinop Bmod stock_rng_next_call stock_rng_max_var Tulonglong.
Definition stock_rng_candidate_expr :=
  Ecast (Cintegral Tint) (Ebinop Badd stock_rng_one stock_rng_candidate_rem Tulonglong).
Definition stock_rng_candidate_decl := Sdecl [Dvar "idx" Tint (Some stock_rng_candidate_expr)].
Definition stock_rng_candidate state max_var := 1 + stock_rng_next state mod max_var.

Lemma stock_rng_candidate_in_tu :
  match nth_error stock_random_after_sequence 4 with
  | Some (Sfor None None None None (Sseq (decl :: _))) => Some decl
  | _ => None
  end = Some stock_rng_candidate_decl.
Proof. vm_compute. reflexivity. Qed.

Lemma stock_rng_candidate_range state max_var :
  0 < max_var -> 1 <= stock_rng_candidate state max_var <= max_var.
Proof.
  intros Hmax. unfold stock_rng_candidate.
  pose proof (Z.mod_pos_bound (stock_rng_next state) max_var Hmax). lia.
Qed.

Section Candidate.
  Context `{Σ : cpp_logic} {σ : genv}.

  Lemma wp_stock_rng_next_call ρ (rng : ptr) q state K :
    _local ρ "random" = rng -> 0 <= state < stock_rng_word ->
    denoteModule stock_decision_tu ** stock_rngR rng q state **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* stock_rngR rng q (stock_rng_next state) -*
      K (Vint (stock_rng_next state)) ft)
    |-- wp_operand stock_decision_tu ρ stock_rng_next_call K.
  Proof.
    intros Hlocal Hstate. iIntros "(#Hmod & HR & HK)".
    unfold stock_rng_next_call. iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    cbn [read_arrow]. iApply wp_glval_lval; [reflexivity|].
    unfold stock_rng_local. iApply wp_lval_var. rewrite Hlocal.
    cbn [read_decl erase_qualifiers].
    iDestruct "HR" as "[HR HC]".
    iDestruct (structR_reference_to with "HR") as "#Href".
    iSplitR; [iExact "Href"|]. unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_decision_tu stock_rng_next_name stock_rng_next_ast
      stock_rng_class Tulonglong [] [rng] with "[$Hmod HR HC HK]");
      [exact stock_rng_next_in_tu|reflexivity|eexists; reflexivity|].
    iApply (wp_stock_rng_next with "[HR HC HK]"); [exact Hstate|].
    iFrame "HR HC". iIntros (rp) "HR Hret".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists (Vint (stock_rng_next state)). iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hret".
    iFrame "Hret". iApply ("HK" with "[] HR"). iPureIntro. apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Local Lemma wp_stock_rng_max_var ρ (this : ptr) qo qm max_var K :
    _this ρ = this -> 0 < max_var <= 2147483647 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let M := stock_satisfied_intR this "max_var" qm max_var in
    O ** M ** (O -* M -* K (Vint max_var) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ stock_rng_max_var K.
  Proof.
    intros Hthis Hmax O M. iIntros "(HO & HM & HK)".
    unfold stock_rng_max_var, stock_satisfied_int_field, stock_decision_this.
    iApply wp_operand_cast_integral.
    iApply (wp_op_field_int stock_decision_tu ρ stock_internal_class "max_var" false
      this qm qo max_var with "[$HM $HO HK]"); [exact Hthis|].
    iIntros "HM HO". iExists (Vint max_var). iSplitR.
    - iPureIntro. unfold conv_int. split; [apply int_bound_has_type; unfold int_bound; lia|].
      cbn [representation_type]. unfold to_unsigned.
      f_equal. symmetry. apply Z.mod_small. cbn. lia.
    - iApply ("HK" with "HO HM").
  Qed.

  Local Lemma wp_stock_rng_candidate_rem ρ (this rng : ptr) qo qm qr state max_var K :
    _this ρ = this -> _local ρ "random" = rng ->
    0 <= state < stock_rng_word -> 0 < max_var <= 2147483647 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let M := stock_satisfied_intR this "max_var" qm max_var in
    let R n := stock_rngR rng qr n in
    denoteModule stock_decision_tu ** O ** M ** R state **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* O -* M -* R (stock_rng_next state) -*
      K (Vint (stock_rng_next state mod max_var)) ft)
    |-- wp_operand stock_decision_tu ρ stock_rng_candidate_rem K.
  Proof.
    intros Hthis Hlocal Hstate Hmax O M R.
    iIntros "(#Hmod & HO & HM & HR & HK)".
    assert (Hnext : 0 <= stock_rng_next state < stock_rng_word) by apply stock_rng_wrap_range.
    assert (Hop : eval_binop_pure stock_decision_tu Bmod Tulonglong Tulonglong Tulonglong
      (Vint (stock_rng_next state)) (Vint max_var) (Vint (stock_rng_next state mod max_var))).
    { rewrite -Z.rem_mod_nonneg; try lia.
      eapply eval_mod; try (typeclasses eauto); try lia.
      - apply stock_rng_has_word. exact Hnext.
      - apply stock_rng_has_word. unfold stock_rng_word. lia.
      - apply stock_rng_has_word.
        assert (0 <= Z.quot (stock_rng_next state) max_var) by (apply Z.quot_pos; lia).
        assert (Z.quot (stock_rng_next state) max_var <= stock_rng_next state)
          by (apply Z.quot_le_upper_bound; nia).
        lia. }
    unfold stock_rng_candidate_rem. iApply wp_operand_binop; [reflexivity|].
    iApply eval2_intro. iSplit.
    - iApply (wp_stock_rng_next_call with "[$Hmod $HR HO HM HK]"); [exact Hlocal|exact Hstate|].
      iIntros (ft Hft) "HR".
      iApply (wp_stock_rng_max_var with "[$HO $HM HR HK]"); [exact Hthis|exact Hmax|].
      iIntros "HO HM". iExists (Vint (stock_rng_next state mod max_var)). iSplitR.
      + iSplitR; [iLeft; iPureIntro; exact Hop|done].
      + iApply ("HK" with "[] HO HM HR"). iPureIntro. apply ft_nop_seq; [apply ft_nop_id|exact Hft].
    - iApply (wp_stock_rng_max_var with "[$HO $HM HR HK]"); [exact Hthis|exact Hmax|].
      iIntros "HO HM".
      iApply (wp_stock_rng_next_call with "[$Hmod $HR HO HM HK]"); [exact Hlocal|exact Hstate|].
      iIntros (ft Hft) "HR". iExists (Vint (stock_rng_next state mod max_var)). iSplitR.
      + iSplitR; [iLeft; iPureIntro; exact Hop|done].
      + iApply ("HK" with "[] HO HM HR"). iPureIntro. apply ft_nop_seq; [exact Hft|apply ft_nop_id].
  Qed.
  Local Lemma wp_stock_rng_one ρ K :
    K (Vint 1) FreeTemps.id |-- wp_operand stock_decision_tu ρ stock_rng_one K.
  Proof.
    iIntros "HK". unfold stock_rng_one. iApply wp_operand_cast_integral.
    iApply (wp_op_int _ _ 1); [exact int_bound_1|].
    iExists (Vint 1). iSplitR; [|iExact "HK"].
    iPureIntro. unfold conv_int. split; [apply int_bound_has_type, int_bound_1|reflexivity].
  Qed.

  Theorem wp_stock_rng_candidate_expr ρ (this rng : ptr) qo qm qr state max_var K :
    _this ρ = this -> _local ρ "random" = rng ->
    0 <= state < stock_rng_word -> 0 < max_var <= 2147483647 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let M := stock_satisfied_intR this "max_var" qm max_var in
    let R n := stock_rngR rng qr n in
    denoteModule stock_decision_tu ** O ** M ** R state **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* O -* M -* R (stock_rng_next state) -*
      K (Vint (stock_rng_candidate state max_var)) ft)
    |-- wp_operand stock_decision_tu ρ stock_rng_candidate_expr K.
  Proof.
    intros Hthis Hlocal Hstate Hmax O M R.
    iIntros "(#Hmod & HO & HM & HR & HK)".
    set (idx := stock_rng_candidate state max_var).
    assert (Hidx : 1 <= idx <= max_var) by (apply stock_rng_candidate_range; lia).
    assert (Hrem := Z.mod_pos_bound (stock_rng_next state) max_var (ltac:(lia))).
    assert (Hop : eval_binop_pure stock_decision_tu Badd Tulonglong Tulonglong Tulonglong
      (Vint 1) (Vint (stock_rng_next state mod max_var)) (Vint idx)).
    { eapply eval_add.
      - apply stock_rng_has_word. unfold stock_rng_word. lia.
      - apply stock_rng_has_word. unfold stock_rng_word. lia.
      - cbn [arith_as]. unfold idx, stock_rng_candidate.
        symmetry. apply to_unsigned_bits_id. cbn. lia.
      - apply stock_rng_has_word. unfold stock_rng_word. lia. }
    assert (Hcast : conv_int stock_decision_tu Tulonglong Tint (Vint idx) (Vint idx)).
    { unfold conv_int. split.
      - apply stock_rng_has_word. unfold stock_rng_word. lia.
      - split; [apply int_bound_has_type; unfold int_bound; lia|reflexivity]. }
    unfold stock_rng_candidate_expr. iApply wp_operand_cast_integral.
    iApply wp_operand_binop; [reflexivity|]. iApply eval2_intro. iSplit.
    - iApply wp_stock_rng_one.
      iApply (wp_stock_rng_candidate_rem with "[$Hmod $HO $HM $HR HK]");
        [exact Hthis|exact Hlocal|exact Hstate|exact Hmax|].
      iIntros (ft Hft) "HO HM HR". iExists (Vint idx). iSplitR.
      + iSplitR; [iLeft; iPureIntro; exact Hop|done].
      + iExists (Vint idx). iSplitR; [iPureIntro; exact Hcast|].
        iApply ("HK" with "[] HO HM HR"). iPureIntro. apply ft_nop_seq; [exact Hft|apply ft_nop_id].
    - iApply (wp_stock_rng_candidate_rem with "[$Hmod $HO $HM $HR HK]");
        [exact Hthis|exact Hlocal|exact Hstate|exact Hmax|].
      iIntros (ft Hft) "HO HM HR". iApply wp_stock_rng_one.
      iExists (Vint idx). iSplitR.
      + iSplitR; [iLeft; iPureIntro; exact Hop|done].
      + iExists (Vint idx). iSplitR; [iPureIntro; exact Hcast|].
        iApply ("HK" with "[] HO HM HR"). iPureIntro. apply ft_nop_seq; [apply ft_nop_id|exact Hft].
  Qed.
End Candidate.

Definition stock_rng_arg := Ecast Cl2r (Evar "a" Tulonglong).
Definition stock_rng_seed_sum := Eassign_op Badd stock_rng_state stock_rng_arg Tulonglong.
Definition stock_rng_seed_zero := Eunop Unot (Ecast Cint2bool (Ecast Cl2r stock_rng_seed_sum)) Tbool.
Definition stock_rng_seed_reset := Sexpr (Eassign stock_rng_state stock_rng_one Tulonglong).
Definition stock_rng_seed_gate := Sif None None stock_rng_seed_zero stock_rng_seed_reset Sskip.
Definition stock_rng_next_self := Emember_call true (inl (stock_rng_next_name, Direct,
  Tfunction (@FunctionType type CC_C Ar_Definite Tulonglong []))) stock_rng_this [].
Definition stock_rng_add_name : obj_name := "CaDiCaL::Random::add(unsigned long long)"%cpp_name.
Definition stock_rng_add_ast : Method :=
  Build_Method Tvoid stock_rng_class QM [("a", Tulonglong)]%pstring CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq [stock_rng_seed_gate; Sexpr stock_rng_next_self]))).

Lemma stock_rng_add_in_tu :
  stock_decision_tu.(symbols) !! stock_rng_add_name = Some (Omethod stock_rng_add_ast).
Proof. vm_compute. reflexivity. Qed.

Definition stock_rng_seed_adjusted state offset :=
  let shifted := stock_rng_wrap (state + offset) in
  if Z.eqb shifted 0 then 1 else shifted.
Definition stock_rng_skip state offset := stock_rng_next (stock_rng_seed_adjusted state offset).

Section SeedAdjust.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_rng_arg ρ (pa : ptr) q offset K :
    _local ρ "a" = pa ->
    let A := (pa |-> primR Tulonglong q$m (Vint offset))%I in
    A ** (A -* K (Vint offset) FreeTemps.id) |-- wp_operand stock_decision_tu ρ stock_rng_arg K.
  Proof.
    intros Hlocal A. iIntros "[HA HK]". unfold stock_rng_arg.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_var. rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tulonglong pa) with "HA") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vint offset). iSplit.
    - iExists (cQp.mk false q). iFrame "HA".
    - iApply ("HK" with "HA").
  Qed.

  Lemma wp_stock_rng_seed_zero ρ (rng pa : ptr) qr qa state offset K :
    _this ρ = rng -> _local ρ "a" = pa ->
    0 <= state < stock_rng_word -> 0 <= offset < stock_rng_word ->
    let A := (pa |-> primR Tulonglong qa$m (Vint offset))%I in
    let sum := stock_rng_wrap (state + offset) in
    stock_rngR rng qr state ** A **
    (stock_rngR rng qr sum -* A -* K (Vbool (Z.eqb sum 0)) (FreeTemps.id >*> FreeTemps.id)%free)
    |-- wp_operand stock_decision_tu ρ stock_rng_seed_zero K.
  Proof.
    intros Hthis Hlocal Hstate Hoff A sum.
    iIntros "(HR & HA & HK)". unfold stock_rng_seed_zero, stock_rng_seed_sum.
    iApply wp_operand_unop. iApply wp_operand_cast_int2bool.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_rng_update _ rng qr Badd stock_rng_arg state offset sum A
      with "[$HR $HA HK]");
      [exact Hthis|now right|reflexivity|exact Hstate|apply stock_rng_wrap_range| | |].
    - eapply eval_add; [now apply stock_rng_has_word|now apply stock_rng_has_word|
        reflexivity|apply stock_rng_has_word, stock_rng_wrap_range].
    - intros K_a. apply wp_stock_rng_arg. exact Hlocal.
    - iIntros "[HR HC] HA". iExists (Vint sum). iSplit.
      + iExists (cQp.mk false 1). iFrame "HC".
      + iExists (Vbool (Z.eqb sum 0)). iSplitR.
        * iPureIntro. replace (Z.eqb sum 0) with (negb (bool_decide (sum <> 0))).
          -- apply eval_not_bool.
          -- destruct (Z.eqb_spec sum 0); [rewrite bool_decide_false|rewrite bool_decide_true]; intuition.
        * iApply ("HK" with "[$HR $HC] HA").
  Qed.

  Local Lemma wp_stock_rng_seed_reset ρ (rng : ptr) qr state (K : Kpred) :
    _this ρ = rng ->
    stock_rngR rng qr state ** (stock_rngR rng qr 1 -* K Normal)
    |-- wp stock_decision_tu ρ stock_rng_seed_reset K.
  Proof.
    intros Hthis. iIntros "[HR HK]". unfold stock_rng_seed_reset.
    iApply wp_expr. iNext. unfold wp_discard. cbn [valcat_of is_bf_glvalue].
    iApply wp_lval_assign.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver /=. unfold WPE.Mseq.
    iApply wp_stock_rng_one. iApply (wp_stock_rng_cell with "[$HR HK]"); [exact Hthis|].
    iIntros "[HR HC]". iEval (rewrite primR_anyR) in "HC". iFrame "HC". iIntros "HC".
    iEval (rewrite tptsto_fuzzyR_intro tptsto_fuzzyR_Vxxx_primR //) in "HC".
    iApply (ft_nop_seq _ _ _ (ft_nop_id stock_decision_tu) (ft_nop_id stock_decision_tu)).
    iApply ("HK" with "[$HR $HC]").
  Qed.

  Lemma wp_stock_rng_seed_gate ρ (rng pa : ptr) qr qa state offset rest (K : Kpred) :
    _this ρ = rng -> _local ρ "a" = pa ->
    0 <= state < stock_rng_word -> 0 <= offset < stock_rng_word ->
    let A := (pa |-> primR Tulonglong qa$m (Vint offset))%I in
    stock_rngR rng qr state ** A **
    (stock_rngR rng qr (stock_rng_seed_adjusted state offset) -* A -* wp_block stock_decision_tu ρ rest K)
    |-- wp_block stock_decision_tu ρ (stock_rng_seed_gate :: rest) K.
  Proof.
    intros Hthis Hlocal Hstate Hoff A.
    set (sum := stock_rng_wrap (state + offset)).
    set (Post := (stock_rngR rng qr (stock_rng_seed_adjusted state offset) -* A -*
      wp_block stock_decision_tu ρ rest K)%I).
    set (Pre := (stock_rngR rng qr state ** A ** Post)%I).
    set (After := (stock_rngR rng qr sum ** A ** Post)%I).
    unfold stock_rng_seed_gate.
    iApply (wp_block_if stock_decision_tu ρ _ _ _ rest K (Z.eqb sum 0) Pre After).
    - intros K_test. iIntros "((HR & HA & HF) & HK)".
      iApply (wp_stock_rng_seed_zero with "[$HR $HA HF HK]");
        [exact Hthis|exact Hlocal|exact Hstate|exact Hoff|].
      iIntros "HR HA". iApply ("HK" with "[] [$HR $HA $HF]").
      iPureIntro. apply ft_nop_seq; apply ft_nop_id.
    - intros Hzero. iIntros "(HR & HA & HF)".
      iApply (wp_stock_rng_seed_reset with "[$HR HA HF]"); [exact Hthis|].
      iIntros "HR". iApply ("HF" with "[HR] HA").
      unfold stock_rng_seed_adjusted. now rewrite -/sum Hzero.
    - intros Hnonzero. iApply wp_skip_seq. iIntros "(HR & HA & HF)".
      iApply ("HF" with "[HR] HA").
      unfold stock_rng_seed_adjusted. now rewrite -/sum Hnonzero.
  Qed.
  Local Lemma wp_stock_rng_next_self_stmt ρ (rng : ptr) qr state rest (K : Kpred) :
    _this ρ = rng -> 0 <= state < stock_rng_word ->
    denoteModule stock_decision_tu ** stock_rngR rng qr state **
    (stock_rngR rng qr (stock_rng_next state) -* wp_block stock_decision_tu ρ rest K)
    |-- wp_block stock_decision_tu ρ (Sexpr stock_rng_next_self :: rest) K.
  Proof.
    intros Hthis Hstate. iIntros "(#Hmod & HR & HK)".
    rewrite (wp_block_unfold stock_decision_tu ρ (Sexpr stock_rng_next_self :: rest) K).
    iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard, stock_rng_next_self. cbn [valcat_of type_of].
    iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    unfold stock_rng_this. iDestruct "HR" as "[HR HC]".
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_rng_class rng qr false
      with "[$HR HC HK]"); [exact Hthis|].
    iIntros "HR". unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_decision_tu stock_rng_next_name stock_rng_next_ast
      stock_rng_class Tulonglong [] [rng] with "[$Hmod HR HC HK]");
      [exact stock_rng_next_in_tu|reflexivity|eexists; reflexivity|].
    iApply (wp_stock_rng_next with "[HR HC HK]"); [exact Hstate|].
    iFrame "HR HC". iIntros (rp) "HR Hret".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists (Vint (stock_rng_next state)). iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hret".
    iFrame "Hret". iApply (ft_nop_seq _ _ _ (ft_nop_id stock_decision_tu) (ft_nop_id stock_decision_tu)).
    iApply wp_block_fupd_mono. iApply ("HK" with "HR").
  Qed.

  Theorem wp_stock_rng_add (rng pa : ptr) qr qa state offset (Q : ptr -> epred) :
    0 <= state < stock_rng_word -> 0 <= offset < stock_rng_word ->
    let A := (pa |-> primR Tulonglong qa$m (Vint offset))%I in
    denoteModule stock_decision_tu ** stock_rngR rng qr state ** A **
    (Forall (rp : ptr), stock_rngR rng qr (stock_rng_skip state offset) -* A -*
      rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_decision_tu stock_rng_add_ast [rng; pa] Q.
  Proof.
    intros Hstate Hoff A.
    assert (Hadjust : 0 <= stock_rng_seed_adjusted state offset < stock_rng_word).
    { unfold stock_rng_seed_adjusted. destruct (Z.eqb (stock_rng_wrap (state + offset)) 0).
      - unfold stock_rng_word. lia.
      - apply stock_rng_wrap_range. }
    iIntros "(#Hmod & HR & HA & HQ)". iApply wp_method_intro.
    unfold stock_rng_add_ast. cbn. iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [HR HA HQ]"); [iIntros (rt); iApply Kmeth_to_Kcleanup|].
    iApply (wp_stock_rng_seed_gate with "[$HR $HA HQ]");
      [reflexivity|reflexivity|exact Hstate|exact Hoff|].
    iIntros "HR HA".
    iApply (wp_stock_rng_next_self_stmt with "[$Hmod $HR HA HQ]"); [reflexivity|exact Hadjust|].
    iIntros "HR". iApply wp_block_nil.
    iApply (Kmeth_void_normal Q (stock_rngR rng qr (stock_rng_skip state offset) ** A)%I).
    iFrame "HR HA". iIntros (rp) "[HR HA] Hret". iApply ("HQ" with "HR HA Hret").
  Qed.
End SeedAdjust.

Definition stock_rng_add_call :=
  Emember_call true (inl (stock_rng_add_name, Direct,
    Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tulonglong]))) stock_rng_this [stock_rng_arg].
Definition stock_rng_plus_equal_name : obj_name :=
  Nscoped stock_rng_class (Nop function_qualifiers.N OOPlusEqual [Tulonglong]).
Definition stock_rng_plus_equal_ast : Method :=
  Build_Method Tvoid stock_rng_class QM [("a", Tulonglong)]%pstring CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq [Sexpr stock_rng_add_call]))).
Lemma stock_rng_plus_equal_in_tu :
  stock_decision_tu.(symbols) !! stock_rng_plus_equal_name = Some (Omethod stock_rng_plus_equal_ast).
Proof. vm_compute. reflexivity. Qed.

Section SeedOperator.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_rng_add_stmt ρ (rng pa : ptr) qr qa state offset rest (K : Kpred) :
    _this ρ = rng -> _local ρ "a" = pa ->
    0 <= state < stock_rng_word -> 0 <= offset < stock_rng_word ->
    let A := (pa |-> primR Tulonglong qa$m (Vint offset))%I in
    denoteModule stock_decision_tu ** stock_rngR rng qr state ** A **
    (stock_rngR rng qr (stock_rng_skip state offset) -* A -* wp_block stock_decision_tu ρ rest K)
    |-- wp_block stock_decision_tu ρ (Sexpr stock_rng_add_call :: rest) K.
  Proof.
    intros Hthis Hlocal Hstate Hoff A. iIntros "(#Hmod & [HR HC] & HA & HK)".
    rewrite (wp_block_unfold stock_decision_tu ρ (Sexpr stock_rng_add_call :: rest) K).
    iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard, stock_rng_add_call. cbn [valcat_of type_of].
    iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    unfold stock_rng_this.
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_rng_class rng qr false
      with "[$HR HC HA HK]"); [exact Hthis|].
    iIntros "HR". iIntros (pre post e Hargs).
    destruct pre as [|dummy [|extra ?]]; inversion Hargs; subst post e; simpl.
    iIntros (pb). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_rng_arg with "[$HA HR HC HK]"); [exact Hlocal|].
    iIntros "HA HB". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HB".
    unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_decision_tu stock_rng_add_name stock_rng_add_ast
      stock_rng_class Tvoid [Tulonglong] [rng; pb] with "[$Hmod HR HC HA HB HK]");
      [exact stock_rng_add_in_tu|reflexivity|eexists; reflexivity|].
    iApply (wp_stock_rng_add with "[$Hmod $HB HR HC HA HK]"); [exact Hstate|exact Hoff|].
    iSplitL "HR HC"; [iFrame|].
    iIntros (rp) "HR HB Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_decision_tu
        (zip_with (fun '(ty, _) p => (ty, p)) [(Tulonglong, stock_rng_arg)] [pb])) =
      (FreeTemps.delete None Tulonglong pb >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "HB". iFrame "HB".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists Vvoid. iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    assert (Htrivial : is_trivially_destructible stock_decision_tu Tulonglong = true) by reflexivity.
    rewrite Htrivial.
    iApply (ft_nop_seq stock_decision_tu _ _
      (ft_nop_seq stock_decision_tu _ _ (ft_nop_id stock_decision_tu) (ft_nop_id stock_decision_tu))
      (ft_nop_id stock_decision_tu)).
    iApply wp_block_fupd_mono. iApply ("HK" with "HR HA").
  Qed.

  Theorem wp_stock_rng_plus_equal (rng pa : ptr) qr qa state offset (Q : ptr -> epred) :
    0 <= state < stock_rng_word -> 0 <= offset < stock_rng_word ->
    let A := (pa |-> primR Tulonglong qa$m (Vint offset))%I in
    denoteModule stock_decision_tu ** stock_rngR rng qr state ** A **
    (Forall (rp : ptr), stock_rngR rng qr (stock_rng_skip state offset) -* A -*
      rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_decision_tu stock_rng_plus_equal_ast [rng; pa] Q.
  Proof.
    intros Hstate Hoff A. iIntros "(#Hmod & HR & HA & HQ)".
    iApply wp_method_intro. unfold stock_rng_plus_equal_ast. cbn. iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [HR HA HQ]"); [iIntros (rt); iApply Kmeth_to_Kcleanup|].
    iApply (wp_stock_rng_add_stmt with "[$Hmod $HR $HA HQ]");
      [reflexivity|reflexivity|exact Hstate|exact Hoff|].
    iIntros "HR HA". iApply wp_block_nil.
    iApply (Kmeth_void_normal Q (stock_rngR rng qr (stock_rng_skip state offset) ** A)%I).
    iFrame "HR HA". iIntros (rp) "[HR HA] Hret". iApply ("HQ" with "HR HA Hret").
  Qed.
End SeedOperator.

Section CandidateDeclaration.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_rng_candidate_decl ρ (this rng : ptr) qo qm qr state max_var rest (K : Kpred) :
    _this ρ = this -> _local ρ "random" = rng ->
    0 <= state < stock_rng_word -> 0 < max_var <= 2147483647 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let M := stock_satisfied_intR this "max_var" qm max_var in
    let R n := stock_rngR rng qr n in
    denoteModule stock_decision_tu ** O ** M ** R state **
    (Forall (pi : ptr), O -* M -* R (stock_rng_next state) -*
      pi |-> primR Tint 1$m (Vint (stock_rng_candidate state max_var)) -*
      wp_block stock_decision_tu (Rbind "idx" pi ρ) rest (Kdel_int pi K))
    |-- wp_block stock_decision_tu ρ (stock_rng_candidate_decl :: rest) K.
  Proof.
    intros Hthis Hlocal Hstate Hmax O M R.
    set (P := (denoteModule stock_decision_tu ** O ** M ** R state **
      (Forall (pi : ptr), O -* M -* R (stock_rng_next state) -*
        pi |-> primR Tint 1$m (Vint (stock_rng_candidate state max_var)) -*
        wp_block stock_decision_tu (Rbind "idx" pi ρ) rest (Kdel_int pi K)))%I).
    unfold stock_rng_candidate_decl.
    iApply (wp_block_decl_int stock_decision_tu ρ "idx" stock_rng_candidate_expr rest K P);
      [reflexivity|].
    intros pi K_init. unfold P. iIntros "((#Hmod & HO & HM & HR & HK) & Hnext)".
    iApply (wp_stock_rng_candidate_expr with "[$Hmod $HO $HM $HR HK Hnext]");
      [exact Hthis|exact Hlocal|exact Hstate|exact Hmax|].
    iIntros (ft Hft) "HO HM HR".
    iApply ("Hnext" with "[%] [HO HM HR HK]"); [exact Hft|].
    iIntros "Hi". iApply ("HK" with "HO HM HR Hi").
  Qed.
End CandidateDeclaration.

Definition stock_rng_seed_read := Ecast Cl2r (Evar "seed" Tulonglong).
Definition stock_rng_ctor_name : obj_name := Nscoped stock_rng_class (Nctor [Tulonglong]).
Definition stock_rng_ctor_ast : Ctor :=
  Build_Ctor stock_rng_class [("seed", Tulonglong)]%pstring CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined ([Build_Initializer (InitField (field_name.Id "state")) stock_rng_seed_read], Sseq []))).

Lemma stock_rng_ctor_in_tu :
  stock_decision_tu.(symbols) !! stock_rng_ctor_name = Some (Oconstructor stock_rng_ctor_ast).
Proof. vm_compute. reflexivity. Qed.

Section SeedConstructor.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_rng_seed_read ρ (pa : ptr) q seed K :
    _local ρ "seed" = pa ->
    let A := (pa |-> primR Tulonglong q$m (Vint seed))%I in
    A ** (A -* K (Vint seed) FreeTemps.id) |-- wp_operand stock_decision_tu ρ stock_rng_seed_read K.
  Proof.
    intros Hlocal A. iIntros "[HA HK]". unfold stock_rng_seed_read.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_var. rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tulonglong pa) with "HA") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vint seed). iSplit.
    - iExists (cQp.mk false q). iFrame "HA".
    - iApply ("HK" with "HA").
  Qed.

  Theorem wp_stock_rng_ctor (rng pa : ptr) q seed (Q : ptr -> epred) :
    let A := (pa |-> primR Tulonglong q$m (Vint seed))%I in
    let Before := (rng |-> derivationsR stock_decision_tu false stock_rng_class [] 1$m)%I in
    let After := (rng |-> derivationsR stock_decision_tu true stock_rng_class [stock_rng_class] 1$m)%I in
    rng |-> tblockR (Tnamed stock_rng_class) 1$m ** Before ** A **
    (Forall (rp : ptr), stock_rngR rng 1 seed -* After -* A -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_ctor stock_decision_tu stock_rng_ctor_ast [rng; pa] Q.
  Proof.
    intros A Before After. iIntros "(HB & Hbefore & HA & HQ)".
    iApply wp_ctor_intro. unfold stock_rng_ctor_ast. cbn.
    iFrame "HB". iNext. iIntros "_".
    unfold wp_init_identity. iFrame "Hbefore". iIntros "Hafter".
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_rng_seed_read with "[$HA Hafter HQ]"); [reflexivity|].
    iIntros "HA HC". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HC".
    iApply (ft_nop_id stock_decision_tu). iIntros "HR".
    iApply wp_seq. iApply wp_block_nil.
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn_void /Kreturn_void_inner /=.
    iNext. iIntros (rp) "Hret".
    iApply ("HQ" with "[$HR $HC] Hafter HA Hret").
  Qed.
End SeedConstructor.

Definition stock_random_decisions := stock_internal_nested_long "stats" "decisions" stock_satisfied_stats_class.
Definition stock_random_offset := Ecast (Cintegral Tulonglong) stock_random_decisions.
Definition stock_random_offset_call :=
  Eoperator_call OOPlusEqual (operator_impl.MFunc stock_rng_plus_equal_name Direct
    (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tulonglong])))
    [stock_rng_local; stock_random_offset].
Definition stock_random_offset_stmt := Sexpr stock_random_offset_call.

Lemma stock_random_offset_stmt_in_tu :
  nth_error stock_random_after_sequence 2 = Some stock_random_offset_stmt.
Proof. vm_compute. reflexivity. Qed.

Section OffsetAtCallSite.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_random_decisionsR (this : ptr) qs qd decisions :=
    stock_internal_nested_longR this "stats" "decisions" stock_satisfied_stats_class qs qd decisions.

  Local Lemma wp_stock_random_offset ρ (this : ptr) qo qs qd decisions K :
    _this ρ = this -> 0 <= decisions <= 9223372036854775807 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let D := stock_random_decisionsR this qs qd decisions in
    O ** D ** (O -* D -* K (Vint decisions) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ stock_random_offset K.
  Proof.
    intros Hthis Hdecisions O D. iIntros "(HO & HD & HK)".
    unfold stock_random_offset, stock_random_decisions.
    iApply wp_operand_cast_integral.
    iApply (wp_stock_internal_nested_long with "[$HO $HD HK]"); [exact Hthis|].
    iIntros "HO HD". iExists (Vint decisions). iSplitR.
    - iPureIntro. unfold conv_int. split.
      + apply stock_longlong_type. lia.
      + cbn [representation_type]. unfold to_unsigned.
        f_equal. symmetry. apply Z.mod_small. cbn. lia.
    - iApply ("HK" with "HO HD").
  Qed.

  Theorem wp_stock_random_offset_stmt ρ (this rng : ptr) qo qr qs qd state decisions rest (K : Kpred) :
    _this ρ = this -> _local ρ "random" = rng ->
    0 <= state < stock_rng_word -> 0 <= decisions <= 9223372036854775807 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let D := stock_random_decisionsR this qs qd decisions in
    denoteModule stock_decision_tu ** O ** D ** stock_rngR rng qr state **
    (O -* D -* stock_rngR rng qr (stock_rng_skip state decisions) -* wp_block stock_decision_tu ρ rest K)
    |-- wp_block stock_decision_tu ρ (stock_random_offset_stmt :: rest) K.
  Proof.
    intros Hthis Hlocal Hstate Hdecisions O D.
    iIntros "(#Hmod & HO & HD & [HR HC] & HK)".
    rewrite (wp_block_unfold stock_decision_tu ρ (stock_random_offset_stmt :: rest) K).
    iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard, stock_random_offset_stmt, stock_random_offset_call.
    cbn [valcat_of type_of]. iApply wp_operand_operator_call. unfold wp_operator_call.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_mcall. iIntros "_". unfold wp_args. cbn.
    cbn [evaluation_order.since_cpp17 WPE.eval rev app WPE.seqs].
    unfold wp.WPE.Mmap, wp.WPE.Mbind, wp.WPE.Mret.
    cbn [call.wp_arg].
    iIntros (pa). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_random_offset with "[$HO $HD HR HC HK]"); [exact Hthis|exact Hdecisions|].
    iIntros "HO HD HA". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HA".
    cbn [read_arrow]. iApply wp_glval_lval; [reflexivity|].
    unfold stock_rng_local. iApply wp_lval_var. rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (structR_reference_to with "HR") as "#Href".
    iSplitR; [iExact "Href"|].
    unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_decision_tu stock_rng_plus_equal_name stock_rng_plus_equal_ast
      stock_rng_class Tvoid [Tulonglong] [rng; pa] with "[$Hmod HO HD HR HC HA HK]");
      [exact stock_rng_plus_equal_in_tu|reflexivity|eexists; reflexivity|].
    iApply (wp_stock_rng_plus_equal rng pa qr 1 state decisions with "[$Hmod $HA HR HC HO HD HK]");
      [exact Hstate|unfold stock_rng_word; lia|].
    iSplitL "HR HC"; [iFrame|].
    iIntros (rp) "HR HA Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_decision_tu
        (zip_with (fun '(ty, _) p => (ty, p)) [(Tulonglong, stock_random_offset)] [pa])) =
      (FreeTemps.delete None Tulonglong pa >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "HA". iFrame "HA".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists Vvoid. iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    assert (Htrivial : is_trivially_destructible stock_decision_tu Tulonglong = true) by reflexivity.
    rewrite Htrivial.
    iApply (ft_nop_seq stock_decision_tu _ _
      (ft_nop_seq stock_decision_tu _ _ (ft_nop_id stock_decision_tu) (ft_nop_id stock_decision_tu))
      (ft_nop_id stock_decision_tu)).
    iApply wp_block_fupd_mono. iApply ("HK" with "HO HD HR").
  Qed.
End OffsetAtCallSite.

Local Definition stock_random_seed_options_class : globname := "CaDiCaL::Options"%cpp_name.
Local Definition stock_random_proxy_type := Tptr (Tnamed stock_internal_class).
Local Definition stock_random_proxy :=
  Ecast Cl2r (Emember true stock_decision_this (field_name.Id "internal") false stock_random_proxy_type).
Local Definition stock_random_seed_field :=
  Emember false
    (Emember true stock_random_proxy (field_name.Id "opts") false (Tnamed stock_random_seed_options_class))
    (field_name.Id "seed") false Tint.
Definition stock_random_seed_expr := Ecast (Cintegral Tulonglong) (Ecast Cl2r stock_random_seed_field).
Definition stock_random_init := Econstructor stock_rng_ctor_name [stock_random_seed_expr] (Tnamed stock_rng_class).
Definition stock_random_seed_decl := Sdecl [Dvar "random" (Tnamed stock_rng_class) (Some stock_random_init)].

Lemma stock_random_seed_decl_in_tu :
  nth_error stock_random_after_sequence 1 = Some stock_random_seed_decl.
Proof. vm_compute. reflexivity. Qed.

Local Definition stock_rng_struct :=
  Build_Struct [] [mkMember (field_name.Id "state") Tulonglong false None (Build_LayoutInfo 0)]
    [] [] (Nscoped stock_rng_class Ndtor) true None Standard 8 8.
Local Lemma stock_rng_struct_in_tu :
  stock_decision_tu.(types) !! stock_rng_class = Some (Gstruct stock_rng_struct).
Proof. vm_compute. reflexivity. Qed.

Section SeedAtCallSite.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma stock_rng_identity_empty incl path :
    stock_decision_tu ⊧ σ ->
    derivationsR stock_decision_tu incl stock_rng_class path 1$m -|- emp.
  Proof.
    intros Hmodel.
    pose proof (sub_module_preserves_gstruct _ _ _ _ (genv_compat_submodule _ _ Hmodel)
      stock_rng_struct_in_tu) as Hstruct.
    unfold derivationsR. rewrite NM.cardinal_1.
    pose proof (@NM.elements_1 _ (types _) stock_rng_class (Gstruct stock_rng_struct)
      (@NM.find_2 _ _ _ _ Hstruct)) as Hin.
    destruct (NM.elements (types (genv_tu σ))) as [|entry more]; [inversion Hin|].
    cbn [length func.derivationsR']. rewrite stock_rng_struct_in_tu.
    assert (Hv : has_vtable stock_rng_struct = false) by reflexivity.
    destruct incl; cbn [andb stock_rng_struct s_bases]; rewrite ?Hv;
      change ((emp : Rep) ** emp -|- emp); apply bi.emp_sep.
  Qed.

  Local Definition stock_random_seed_options_addr (this : ptr) :=
    this ,, @o_field σ (Field stock_internal_class (field_name.Id "opts")).
  Definition stock_random_seedR (this : ptr) qp qo qs seed : mpred :=
    (this ,, @o_field σ (Field stock_internal_class (field_name.Id "internal")) |->
       primR stock_random_proxy_type qp$m (Vptr this) **
     stock_random_seed_options_addr this |-> structR stock_random_seed_options_class qo$m **
     stock_random_seed_options_addr this ,,
       @o_field σ (Field stock_random_seed_options_class (field_name.Id "seed")) |->
       primR Tint qs$m (Vint seed))%I.

  Theorem wp_stock_random_seed_expr ρ (this : ptr) qi qp qo qs seed K :
    _this ρ = this -> int_bound seed ->
    let O := (this |-> structR stock_internal_class qi$m)%I in
    let S := stock_random_seedR this qp qo qs seed in
    O ** S ** (O -* S -* K (Vint (stock_rng_wrap seed)) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ stock_random_seed_expr K.
  Proof.
    intros Hthis Hseed O S. iIntros "(HO & (HP & Hopts & Hseed) & HK)".
    iDestruct (structR_reference_to with "HO") as "#Horef".
    iDestruct (structR_reference_to with "Hopts") as "#Hoptsref".
    unfold stock_random_seed_expr, stock_random_seed_field.
    iApply wp_operand_cast_integral.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_member; [reflexivity|]. cbn [read_arrow].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_member; [reflexivity|].
    unfold stock_random_proxy. cbn [read_arrow].
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_member; [reflexivity|]. unfold stock_decision_this.
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_internal_class this qi false
      with "[$HO HP Hopts Hseed HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to stock_random_proxy_type _) with "HP") as "#HPref".
    iSplitR; [iExact "HPref"|]. iExists (Vptr this). iSplit.
    - iExists (cQp.mk false qp). iFrame "HP".
    - iSplitR; [iExact "Horef"|]. cbn [read_decl erase_qualifiers].
      iSplitR; [iExact "Hoptsref"|]. cbn [read_decl erase_qualifiers].
      iDestruct (observe (reference_to Tint _) with "Hseed") as "#Hseedref".
      iSplitR; [iExact "Hseedref"|]. iExists (Vint seed). iSplit.
      + iExists (cQp.mk false qs). iFrame "Hseed".
      + iExists (Vint (stock_rng_wrap seed)). iSplitR.
        * iPureIntro. unfold conv_int. split; [now apply int_bound_has_type|reflexivity].
        * iApply ("HK" with "HO [$HP $Hopts $Hseed]").
  Qed.
  Theorem wp_stock_random_seed_init ρ (this rng : ptr) qi qp qo qs seed K :
    _this ρ = this -> int_bound seed ->
    let O := (this |-> structR stock_internal_class qi$m)%I in
    let S := stock_random_seedR this qp qo qs seed in
    denoteModule stock_decision_tu ** O ** S **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* O -* S -*
      stock_rngR rng 1 (stock_rng_wrap seed) -* K ft)
    |-- wp_initialize stock_decision_tu ρ
          (Tnamed stock_rng_class) rng stock_random_init K.
  Proof.
    intros Hthis Hseed O S. iIntros "(#Hmod & HO & HS & HK)".
    iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iApply wp_initialize_intro. cbn [qual_norm]. unfold stock_random_init.
    iApply wp_init_constructor; [reflexivity|].
    unfold wp_args. cbn.
    iIntros (pre post e Hargs).
    destruct pre as [|dummy [|extra ?]]; inversion Hargs; subst post e; simpl.
    iIntros (pa). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_random_seed_expr with "[$HO $HS HK]"); [exact Hthis|exact Hseed|].
    iIntros "HO HS HA". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HA".
    iNext. iIntros "Hstorage".
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_rng_ctor_in_tu with "Hmod") as "#Hctor".
    iEval (unfold denoteSymbol; cbn [stock_rng_ctor_ast c_body]; rewrite _at_as_Rep) in "Hctor".
    iDestruct (ctor_at_ok stock_decision_tu Hmodel stock_rng_ctor_ast (_global stock_rng_ctor_name)
      with "Hctor") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_rng_ctor rng pa 1 (stock_rng_wrap seed) with "[$Hstorage $HA HO HS HK]").
    rewrite (stock_rng_identity_empty false [] Hmodel) _at_emp. iSplitR; [done|].
    iIntros (result) "HR _ HA Hret".
    rewrite -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "HA". iFrame "HA".
    iApply interp_intro_id. iFrame "Hret".
    iApply ("HK" with "[] HO HS HR").
    iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.
End SeedAtCallSite.

Definition stock_random_count_stmt := Sexpr (Epreinc (stock_random_stats_cell "decision_random") Tlonglong).

Lemma stock_random_count_stmt_in_tu :
  nth_error stock_random_after_sequence 3 = Some stock_random_count_stmt.
Proof. vm_compute. reflexivity. Qed.

Section RandomCount.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_random_countR (this : ptr) qs count :=
    stock_internal_nested_longR this "stats" "decision_random" stock_satisfied_stats_class qs 1 count.

  Theorem wp_stock_random_count_stmt ρ (this : ptr) qo qs count rest (K : Kpred) :
    _this ρ = this -> 0 <= count < 9223372036854775807 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let C n := stock_random_countR this qs n in
    O ** C count **
    (O -* C (count + 1) -* wp_block stock_decision_tu ρ rest K)
    |-- wp_block stock_decision_tu ρ (stock_random_count_stmt :: rest) K.
  Proof.
    intros Hthis Hcount O C. iIntros "(HO & HC & HK)".
    rewrite (wp_block_unfold stock_decision_tu ρ (stock_random_count_stmt :: rest) K).
    iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard, stock_random_count_stmt. cbn [valcat_of is_bf_glvalue].
    iApply (wp_stock_random_stats_preinc with "[$HO $HC HK]"); [exact Hthis|exact Hcount|].
    iIntros "HO HC". iApply (ft_nop_id stock_decision_tu).
    iApply wp_block_fupd_mono. iApply ("HK" with "HO HC").
  Qed.
End RandomCount.

Section SeedDeclaration.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_rng_scope rng (K : Kpred) : Kpred :=
    Kfree stock_decision_tu
      (FreeTemps.id >*> FreeTemps.delete (Some "random"%pstring) (Tnamed stock_rng_class) rng)%free K.

  Theorem wp_stock_random_seed_decl ρ (this : ptr) qi qp qo qs seed rest (K : Kpred) :
    _this ρ = this -> int_bound seed ->
    let O := (this |-> structR stock_internal_class qi$m)%I in
    let S := stock_random_seedR this qp qo qs seed in
    denoteModule stock_decision_tu ** O ** S **
    (Forall (rng : ptr), O -* S -* stock_rngR rng 1 (stock_rng_wrap seed) -*
      wp_block stock_decision_tu (Rbind "random" rng ρ) rest (stock_rng_scope rng K))
    |-- wp_block stock_decision_tu ρ (stock_random_seed_decl :: rest) K.
  Proof.
    intros Hthis Hseed O S. iIntros "(#Hmod & HO & HS & HK)".
    rewrite (wp_block_unfold stock_decision_tu ρ (stock_random_seed_decl :: rest) K).
    unfold stock_random_seed_decl. rewrite wp_decls_eq /=.
    iModIntro. iNext. iIntros (rng).
    iApply (wp_stock_random_seed_init with "[$Hmod $HO $HS HK]"); [exact Hthis|exact Hseed|].
    iIntros (ft Hft) "HO HS HR". iApply Hft.
    do 2 iModIntro. iNext. iModIntro.
    iApply ("HK" with "HO HS HR").
  Qed.

  Theorem wp_stock_random_setup ρ (this : ptr) qi qp qo qs qd qc qcounter seed decisions count rest (K : Kpred) :
    _this ρ = this -> int_bound seed ->
    0 <= decisions <= 9223372036854775807 -> 0 <= count < 9223372036854775807 ->
    let O := (this |-> structR stock_internal_class qi$m)%I in
    let S := stock_random_seedR this qp qo qs seed in
    let D := stock_random_decisionsR this qd qc decisions in
    let C n := stock_random_countR this qcounter n in
    let R rng := stock_rngR rng 1 (stock_rng_skip (stock_rng_wrap seed) decisions) in
    denoteModule stock_decision_tu ** O ** S ** D ** C count **
    (Forall (rng : ptr), O -* S -* D -* C (count + 1) -* R rng -*
      wp_block stock_decision_tu (Rbind "random" rng ρ) rest (stock_rng_scope rng K))
    |-- wp_block stock_decision_tu ρ
          (stock_random_seed_decl :: stock_random_offset_stmt :: stock_random_count_stmt :: rest) K.
  Proof.
    intros Hthis Hseed Hdecisions Hcount O S D C R.
    iIntros "(#Hmod & HO & HS & HD & HC & HK)".
    iApply (wp_stock_random_seed_decl with "[$Hmod $HO $HS HD HC HK]"); [exact Hthis|exact Hseed|].
    iIntros (rng) "HO HS HR".
    iApply (wp_stock_random_offset_stmt with "[$Hmod $HO $HD $HR HS HC HK]");
      [exact Hthis|reflexivity|apply stock_rng_wrap_range|exact Hdecisions|].
    iIntros "HO HD HR".
    iApply (wp_stock_random_count_stmt with "[$HO $HC HS HD HR HK]"); [exact Hthis|exact Hcount|].
    iIntros "HO HC". iApply ("HK" with "HO HS HD HC HR").
  Qed.
End SeedDeclaration.

Definition stock_rng_dtor_name : obj_name := Nscoped stock_rng_class Ndtor.
Definition stock_rng_dtor_ast : Dtor :=
  Build_Dtor stock_rng_class CC_C exception_spec.NoThrow (Some (CompilerProvided (Sseq []))).

Lemma stock_rng_dtor_in_tu :
  stock_decision_tu.(symbols) !! stock_rng_dtor_name = Some (Odestructor stock_rng_dtor_ast).
Proof. vm_compute. reflexivity. Qed.

Section RandomDestruction.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_rng_dtor (rng : ptr) state (Q : ptr -> epred) :
    denoteModule stock_decision_tu ** stock_rngR rng 1 state **
    (Forall (rp : ptr), rng |-> tblockR (Tnamed stock_rng_class) 1$m -*
      rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_dtor stock_decision_tu stock_rng_dtor_ast [rng] Q.
  Proof.
    iIntros "(#Hmod & [HR HM] & HQ)".
    iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iApply wp_dtor_intro. cbn [stock_rng_dtor_ast d_body d_class].
    iNext.
    iApply wp_seq. iApply wp_block_nil.
    rewrite /Kreturn_void /Kreturn_void_inner /KP /=.
    iFrame "HR".
    unfold wpd_members. cbn [stock_rng_struct s_fields].
    rewrite -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "HM". iFrame "HM".
    iApply interp_intro_id.
    unfold wp_revert_identity.
    rewrite (stock_rng_identity_empty true [stock_rng_class] Hmodel)
      (stock_rng_identity_empty false [] Hmodel) !_at_emp.
    iSplitR; [done|]. iIntros "_".
    unfold wpd_bases. cbn [stock_rng_struct s_bases map FreeTemps.seqs_rev].
    iApply interp_intro_id. iIntros "Hstorage". iNext.
    iIntros (rp) "Hret". iApply ("HQ" with "Hstorage Hret").
  Qed.
  Theorem wp_stock_rng_scope_return (rng rp : ptr) state (K : Kpred) :
    denoteModule stock_decision_tu ** stock_rngR rng 1 state ** K (ReturnVal rp)
    |-- stock_rng_scope rng K (ReturnVal rp).
  Proof.
    iIntros "(#Hmod & HR & HK)".
    unfold stock_rng_scope, Kfree, KP. simpl.
    rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete.
    rewrite destroy_val_unfold /=. iModIntro. iNext.
    iApply wp_destroy_named_intro_struct; [exact stock_rng_struct_in_tu|].
    iApply wp_destructor_intro. unfold wp_mfptr.
    iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_rng_dtor_in_tu with "Hmod") as "#Hdtor".
    iEval (unfold denoteSymbol; cbn [stock_rng_dtor_ast d_body]; rewrite _at_as_Rep) in "Hdtor".
    iDestruct (dtor_at_ok stock_decision_tu Hmodel stock_rng_dtor_ast
      (_global stock_rng_dtor_name) with "Hdtor") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_rng_dtor with "[$Hmod $HR HK]").
    iIntros (result) "Hstorage Hret". iExists Vvoid. iFrame.
  Qed.
End RandomDestruction.
