From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From skylabs.lang.cpp.parser.plugin Require Import cpp2v.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockQueueSearchProof StockQueueCallerProof
  FlagsProof StockScoreRemovalProof StockScoreSelectorProof StockSatisfiedProof StockRandomSequenceProof StockRandomGeneratorProof.

Open Scope Z_scope.

Definition stock_random_idx := Ecast Cl2r (Evar "idx" Tint).
Definition stock_random_assigned_test :=
  Ecast Cint2bool
    (Emember_call true
      (inl (stock_val_name, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tschar [Tint])))
      (Ecast (Cnoop (Tptr (Tconst (Tnamed stock_internal_class)))) stock_decision_this)
      [stock_random_idx]).
Definition stock_random_assigned_branch := Sif None None stock_random_assigned_test Scontinue Sskip.
Definition stock_random_candidate_tail : list Stmt :=
  match nth_error stock_random_after_sequence 4 with
  | Some (Sfor None None None None (Sseq (_ :: _ :: _ :: tail))) => tail
  | _ => []
  end.
Definition stock_random_candidate_body :=
  Sseq (stock_rng_candidate_decl :: stock_evsids_release_log ::
    stock_random_assigned_branch :: stock_random_candidate_tail).

Lemma stock_random_candidate_body_in_tu :
  match nth_error stock_random_after_sequence 4 with
  | Some (Sfor None None None None body) => Some body
  | _ => None
  end = Some stock_random_candidate_body.
Proof. vm_compute. reflexivity. Qed.

Section CandidateAssignments.
  Context `{Σ : cpp_logic} {σ : genv}.

  Lemma wp_stock_random_assigned_test ρ (this pi values : ptr) qo qf qi qv idx value K :
    _this ρ = this -> _local ρ "idx" = pi ->
    let V := (this |-> indexed_bufferR stock_internal_class Tschar "vals" qo qf values)%I in
    let I := (pi |-> primR Tint qi$m (Vint idx))%I in
    let C := (values .[ Tschar ! idx ] |-> primR Tschar qv (Vint value))%I in
    denoteModule stock_caller_tu ** V ** I ** C **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* V -* I -* C -*
      K (Vbool (bool_decide (value <> 0))) ft)
    |-- wp_operand stock_decision_tu ρ stock_random_assigned_test K.
  Proof.
    intros Hthis Hidx V I C. iIntros "(#Hmod & HV & HI & HC & HK)".
    unfold stock_random_assigned_test, stock_random_idx.
    iApply wp_operand_cast_int2bool.
    iApply (wp_stock_val_call with "[$Hmod $HV $HI $HC HK]");
      [reflexivity|exact Hthis|exact Hidx|].
    iIntros (ft Hft) "HV HI HC".
    iApply ("HK" with "[%] HV HI HC"); exact Hft.
  Qed.

  Lemma wp_stock_random_assigned_branch ρ (this pi values : ptr) qo qf qi idx value
      (assignments : list Z) rest (K : Kpred) :
    _this ρ = this -> _local ρ "idx" = pi -> 0 <= idx ->
    assignments !! Z.to_nat idx = Some value ->
    let V := (this |-> indexed_bufferR stock_internal_class Tschar "vals" qo qf values)%I in
    let I := (pi |-> primR Tint qi$m (Vint idx))%I in
    let A := (values |-> arrayR Tschar stock_evsids_assignment_cell assignments)%I in
    denoteModule stock_caller_tu ** V ** I ** A **
    (V -* I -* A -* if bool_decide (value <> 0) then K Continue else wp_block stock_decision_tu ρ rest K)%I
    |-- wp_block stock_decision_tu ρ (stock_random_assigned_branch :: rest) K.
  Proof.
    intros Hthis Hidx Hnonneg Hlookup V I A.
    set (Post := (V -* I -* A -*
      if bool_decide (value <> 0) then K Continue else wp_block stock_decision_tu ρ rest K)%I).
    set (P := (denoteModule stock_caller_tu ** V ** I ** A ** Post)%I).
    unfold stock_random_assigned_branch.
    iApply (wp_block_if stock_decision_tu ρ _ _ _ rest K (bool_decide (value <> 0)) P P).
    - intros K_test. unfold P. iIntros "((#Hmod & HV & HI & HA & HF) & HK)".
      iDestruct (stock_evsids_assignment_at with "HA") as "[HC Hclose]"; [exact Hlookup|].
      iEval (rewrite Z2Nat.id; [|exact Hnonneg]) in "HC".
      iEval (rewrite Z2Nat.id; [|exact Hnonneg]) in "Hclose".
      iApply (wp_stock_random_assigned_test with "[$Hmod $HV $HI $HC HF HK Hclose]");
        [exact Hthis|exact Hidx|].
      iIntros (ft Hft) "HV HI HC". iDestruct ("Hclose" with "HC") as "HA".
      iApply ("HK" with "[%] [$Hmod $HV $HI $HA $HF]"); exact Hft.
    - intros Htaken. iIntros "(_ & HV & HI & HA & HF)".
      iApply wp_continue. iNext. simpl.
      iEval (unfold Post; rewrite Htaken) in "HF".
      iApply ("HF" with "HV HI HA").
    - intros Hskip. iApply wp_skip_seq. iIntros "(_ & HV & HI & HA & HF)".
      iEval (unfold Post; rewrite Hskip) in "HF".
      iApply ("HF" with "HV HI HA").
  Qed.
End CandidateAssignments.

Section CandidateIteration.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_random_candidate_prefix ρ (this rng values : ptr) qo qm qr qf
      state max_var (assignments : list Z) value (K : Kpred) :
    _this ρ = this -> _local ρ "random" = rng ->
    0 <= state < stock_rng_word -> 0 < max_var <= 2147483647 ->
    let idx := stock_rng_candidate state max_var in
    assignments !! Z.to_nat idx = Some value ->
    let V := (this |-> indexed_bufferR stock_internal_class Tschar "vals" qo qf values)%I in
    let A := (values |-> arrayR Tschar stock_evsids_assignment_cell assignments)%I in
    let M := stock_satisfied_intR this "max_var" qm max_var in
    let R n := stock_rngR rng qr n in
    denoteModule stock_decision_tu ** denoteModule stock_caller_tu ** V ** A ** M ** R state **
    (Forall (pi : ptr), V -* A -* M -* R (stock_rng_next state) -*
      if bool_decide (value <> 0) then K Continue
      else pi |-> primR Tint 1$m (Vint idx) -*
        wp_block stock_decision_tu (Rbind "idx" pi ρ) stock_random_candidate_tail (Kdel_int pi K))%I
    |-- wp stock_decision_tu ρ stock_random_candidate_body K.
  Proof.
    intros Hthis Hlocal Hstate Hmax idx Hlookup V A M R.
    assert (Hidx : 0 <= idx) by (pose proof (stock_rng_candidate_range state max_var (ltac:(lia))); lia).
    iIntros "(#Hdecision & #Hcaller & HV & HA & HM & HR & HK)".
    iEval (unfold V, indexed_bufferR; rewrite _at_sep) in "HV".
    iDestruct "HV" as "[HO Hptr]".
    unfold stock_random_candidate_body. iApply wp_seq.
    iApply (wp_stock_rng_candidate_decl with "[$Hdecision $HO $HM $HR Hptr HA HK]");
      [exact Hthis|exact Hlocal|exact Hstate|exact Hmax|].
    iIntros (pi) "HO HM HR HI".
    iAssert V with "[HO Hptr]" as "HV".
    { unfold V, indexed_bufferR. rewrite _at_sep. iFrame. }
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro.
    iApply wp_stock_evsids_release_log. simpl. iApply wp_block_fupd_mono.
    iApply (wp_stock_random_assigned_branch with "[$Hcaller $HV $HI $HA HM HR HK]");
      [exact Hthis|reflexivity|exact Hidx|exact Hlookup|].
    iIntros "HV HI HA". destruct (bool_decide (value <> 0)).
    - unfold Kdel_int, KP; simpl.
      iSplitR; [done|].
      iSplitL "HI"; [iExists idx; iExact "HI"|].
      iApply ("HK" $! pi with "HV HA HM HR").
    - iApply ("HK" $! pi with "HV HA HM HR HI").
  Qed.
End CandidateIteration.

Definition stock_flags_get_field_name : obj_name :=
  "CaDiCaL::Flags::get_field(unsigned int, unsigned int) const"%cpp_name.
Definition stock_flags_bits :=
  Ecast Cl2r (Emember true (Ethis (Tptr (Tconst (Tnamed flags_cls))))
    (field_name.Id "bits") false Tuint).
Definition stock_flags_uint_local name := Ecast Cl2r (Evar name Tuint).
Definition stock_flags_shift :=
  Ebinop Bshr stock_flags_bits (stock_flags_uint_local "shift") Tuint.
Definition stock_flags_extract :=
  Ebinop Band stock_flags_shift (stock_flags_uint_local "mask") Tuint.
Definition stock_flags_get_field_ast : Method :=
  Build_Method Tuint flags_cls QC [("shift", Tuint); ("mask", Tuint)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow (Some (UserDefined (Sseq [Sreturn (Some stock_flags_extract)]))).

Lemma stock_flags_get_field_in_tu :
  stock_decision_tu.(symbols) !! stock_flags_get_field_name = Some (Omethod stock_flags_get_field_ast).
Proof. vm_compute. reflexivity. Qed.

Section FlagsExtract.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_flags_wordR (flags : ptr) q qb bits : mpred :=
    (flags |-> structR flags_cls q$m **
     flags ,, @o_field σ (Field flags_cls (field_name.Id "bits")) |->
       primR Tuint qb$m (Vint bits))%I.

  Local Lemma wp_stock_flags_bits ρ (flags : ptr) q qb bits K :
    _this ρ = flags ->
    stock_flags_wordR flags q qb bits **
    (stock_flags_wordR flags q qb bits -* K (Vint bits) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ stock_flags_bits K.
  Proof.
    intros Hthis. iIntros "([HS HB] & HK)". unfold stock_flags_bits.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_decision_tu ρ flags_cls flags q true
      with "[$HS HB HK]"); [exact Hthis|].
    iIntros "HS". cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tuint _) with "HB") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vint bits). iSplit.
    - iExists (cQp.mk false qb). iFrame "HB".
    - iApply ("HK" with "[$HS $HB]").
  Qed.

  Local Lemma wp_stock_flags_uint_local ρ name (p : ptr) q value K :
    _local ρ name = p ->
    let A := (p |-> primR Tuint q$m (Vint value))%I in
    A ** (A -* K (Vint value) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ (stock_flags_uint_local name) K.
  Proof.
    intros Hlocal A. iIntros "[HA HK]". unfold stock_flags_uint_local.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_var. rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tuint p) with "HA") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vint value). iSplit.
    - iExists (cQp.mk false q). iFrame "HA".
    - iApply ("HK" with "HA").
  Qed.

  Local Lemma stock_flags_uint value :
    0 <= value <= 4294967295 -> has_type_prop (Vint value) Tuint.
  Proof. rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia. Qed.

  Local Lemma stock_flags_shift_bounds bits shift :
    0 <= bits <= 4294967295 -> 0 <= shift -> 0 <= Z.shiftr bits shift <= bits.
  Proof.
    intros Hbits Hshift. rewrite Z.shiftr_div_pow2; [|lia].
    assert (Hpow : 0 < 2 ^ shift) by (apply Z.pow_pos_nonneg; lia).
    split; [apply Z.div_pos; lia|].
    apply Z.div_le_upper_bound; nia.
  Qed.

  Theorem wp_stock_flags_extract ρ (flags ps pm : ptr) q qb qs qm bits shift mask K :
    _this ρ = flags -> _local ρ "shift" = ps -> _local ρ "mask" = pm ->
    0 <= bits <= 4294967295 -> 0 <= shift < 32 -> 0 <= mask <= 4294967295 ->
    let B := stock_flags_wordR flags q qb bits in
    let S := (ps |-> primR Tuint qs$m (Vint shift))%I in
    let M := (pm |-> primR Tuint qm$m (Vint mask))%I in
    B ** S ** M **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* B -* S -* M -*
      K (Vint (Z.land (Z.shiftr bits shift) mask)) ft)
    |-- wp_operand stock_decision_tu ρ stock_flags_extract K.
  Proof.
    intros Hthis Hshift_local Hmask_local Hbits Hshift Hmask B S M.
    assert (Hright : 0 <= Z.shiftr bits shift <= 4294967295)
      by (pose proof (stock_flags_shift_bounds bits shift Hbits (ltac:(lia))); lia).
    assert (Htrim : trim 32 (Z.shiftr bits shift) = Z.shiftr bits shift)
      by (apply to_unsigned_bits_id; cbn; lia).
    set (P := (B ** S ** M)%I).
    iIntros "(HB & HS & HM & HK)". unfold stock_flags_extract.
    iApply (wp_stock_heap_unsigned_binop _ Band _ _ (Z.shiftr bits shift) mask Tuint _ _ P
      with "[$HB $HS $HM HK]");
      [reflexivity|reflexivity|eexists; split; reflexivity| | | |].
    - eapply eval_and; [typeclasses eauto|now apply stock_flags_uint|now apply stock_flags_uint].
    - intros K_b. unfold stock_flags_shift, P.
      iIntros "((HB & HS & HM) & HK)".
      assert (Hshr : eval_binop_pure stock_decision_tu Bshr Tuint Tuint Tuint
        (Vint bits) (Vint shift) (Vint (Z.shiftr bits shift))).
      { rewrite -Htrim. eapply eval_shr with (w := int_rank.Iint) (sgn := Unsigned);
          [typeclasses eauto|reflexivity|exact Hshift|change (0 <= bits); lia|
           now apply stock_flags_uint|apply stock_flags_uint; lia|
           rewrite Htrim; now apply stock_flags_uint]. }
      iApply wp_operand_binop; [reflexivity|].
      cbn [evaluation_order.order_of evaluation_order.since_cpp17 WPE.eval2]. unfold WPE.Mseq.
      iApply (wp_stock_flags_bits with "[$HB HS HM HK]"); [exact Hthis|].
      iIntros "HB".
      iApply (wp_stock_flags_uint_local with "[$HS HB HM HK]"); [exact Hshift_local|].
      iIntros "HS". iExists (Vint (Z.shiftr bits shift)). iSplitR.
      + iSplitR; [iLeft; iPureIntro; exact Hshr|done].
      + iApply ("HK" with "[] [$HB $HS $HM]").
        iPureIntro. apply ft_nop_seq; apply ft_nop_id.
    - intros K_m. unfold P. iIntros "((HB & HS & HM) & HK)".
      iApply (wp_stock_flags_uint_local with "[$HM HB HS HK]"); [exact Hmask_local|].
      iIntros "HM". iApply ("HK" with "[] [$HB $HS $HM]"). iPureIntro. apply ft_nop_id.
    - iIntros (ft Hft) "(HB & HS & HM)".
      iApply ("HK" with "[%] HB HS HM"); exact Hft.
  Qed.

  Theorem wp_stock_flags_get_field (flags ps pm : ptr) q qb qs qm bits shift mask (Q : ptr -> epred) :
    0 <= bits <= 4294967295 -> 0 <= shift < 32 -> 0 <= mask <= 4294967295 ->
    let B := stock_flags_wordR flags q qb bits in
    let S := (ps |-> primR Tuint qs$m (Vint shift))%I in
    let M := (pm |-> primR Tuint qm$m (Vint mask))%I in
    B ** S ** M **
    (Forall (rp : ptr), B -* S -* M -* rp |-> primR Tuint 1$m (Vint (Z.land (Z.shiftr bits shift) mask)) -* Q rp)
    |-- wp_method stock_decision_tu stock_flags_get_field_ast [flags; ps; pm] Q.
  Proof.
    intros Hbits Hshift Hmask B S M. iIntros "(HB & HS & HM & HQ)".
    iApply wp_method_intro. unfold stock_flags_get_field_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_flags_extract with "[$HB $HS $HM HQ]");
      [reflexivity|reflexivity|reflexivity|exact Hbits|exact Hshift|exact Hmask|].
    iIntros (ft Hft) "HB HS HM Hret". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hret".
    iApply Hft. iNext.
    rewrite /Kseq /Kseq_inner /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. unfold KP. simpl. iNext. iApply ("HQ" with "HB HS HM Hret").
  Qed.
End FlagsExtract.

Definition stock_flags_status_name : obj_name := "CaDiCaL::Flags::status() const"%cpp_name.
Definition stock_flags_unused_name : obj_name := "CaDiCaL::Flags::unused() const"%cpp_name.
Definition stock_internal_flags_name : obj_name := "CaDiCaL::Internal::flags(int)"%cpp_name.
Definition stock_random_flags_object :=
  Emember_call true
    (inl (stock_internal_flags_name, Direct,
      Tfunction (@FunctionType type CC_C Ar_Definite (Tref (Tnamed flags_cls)) [Tint])))
    stock_decision_this [stock_random_idx].
Definition stock_random_unused_test :=
  Emember_call false
    (inl (stock_flags_unused_name, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tbool [])))
    (Ecast (Cnoop (Tref (Tconst (Tnamed flags_cls)))) stock_random_flags_object) [].
Definition stock_random_unused_branch :=
  Sif None None stock_random_unused_test Scontinue Sskip.
Definition stock_random_return := Sreturn (Some stock_random_idx).

Lemma stock_random_candidate_tail_in_tu :
  stock_random_candidate_tail = [stock_random_unused_branch; stock_random_return].
Proof. vm_compute. reflexivity. Qed.

Section UnassignedTail.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** Control after the assignment check, parameterized by the contract
      of the exact flags expression. The allocated index is destroyed
      on both continue and return. *)
  Theorem wp_stock_random_candidate_unassigned ρ (pi : ptr) idx unused (P : mpred) (K : Kpred) :
    _local ρ "idx" = pi -> get_return_type ρ = Tint ->
    let I := (pi |-> primR Tint 1$m (Vint idx))%I in
    (forall K_test, P ** I **
      (Forall ft, [| ft_nop stock_decision_tu ft |] -* P -* I -* K_test (Vbool unused) ft)
      |-- wp_operand stock_decision_tu ρ stock_random_unused_test K_test) ->
    P ** I **
    (P -* if unused then K Continue
      else Forall (rp : ptr), rp |-> primR Tint 1$m (Vint idx) -* K (ReturnVal rp))%I
    |-- wp_block stock_decision_tu ρ stock_random_candidate_tail (Kdel_int pi K).
  Proof.
    intros Hidx Hret I Htest.
    set (Post := (P -* if unused then K Continue
      else Forall (rp : ptr), rp |-> primR Tint 1$m (Vint idx) -* K (ReturnVal rp))%I).
    set (Pre := (P ** I ** Post)%I).
    rewrite stock_random_candidate_tail_in_tu. unfold stock_random_unused_branch.
    iApply (wp_block_if stock_decision_tu ρ _ _ _ _ _ unused Pre Pre).
    - intros K_test. iIntros "((HP & HI & HF) & HK)".
      iApply (Htest with "[$HP $HI HF HK]").
      iIntros (ft Hft) "HP HI". iApply ("HK" with "[%] [$HP $HI $HF]"); exact Hft.
    - intros Hunused. iIntros "(HP & HI & HF)".
      iEval (unfold Post; rewrite Hunused) in "HF".
      iApply wp_continue. iNext. unfold Kseq, Kseq_inner, Kdel_int, KP. simpl.
      iSplitR; [done|]. iSplitL "HI"; [iExists idx; iExact "HI"|].
      iApply ("HF" with "HP").
    - intros Hused. iApply wp_skip_seq. iIntros "(HP & HI & HF)".
      iEval (unfold Post; rewrite Hused) in "HF". unfold stock_random_return.
      iApply (wp_block_return_int stock_decision_tu ρ _ [] _ idx (P ** I **
        (P -* Forall (rp : ptr), rp |-> primR Tint 1$m (Vint idx) -* K (ReturnVal rp)))%I);
        [exact Hret|reflexivity| |iFrame].
      intros K_ret. iIntros "((HP & HI & HF) & HK)". unfold stock_random_idx.
      iApply (wp_op_local_int with "[$HI HP HF HK]"); [exact Hidx|].
      iIntros "HI". iApply ("HK" with "[] [HI HP HF]").
      + iPureIntro. apply ft_nop_id.
      + iIntros (rp) "Hret". unfold Kdel_int, KP. simpl.
        iSplitR; [done|]. iSplitL "HI"; [iExists idx; iExact "HI"|].
        iApply ("HF" with "HP Hret").
      + subst unused. iExact "HF".
  Qed.
End UnassignedTail.

Fixpoint stock_random_search fuel state max_var assignments (unused : Z -> bool)
    : option (Z * Z) :=
  match fuel with
  | O => None
  | S fuel' =>
    let idx := stock_rng_candidate state max_var in
    let next := stock_rng_next state in
    match (assignments : list Z) !! Z.to_nat idx with
    | None => None
    | Some value =>
      if bool_decide (value <> 0) || unused idx
      then stock_random_search fuel' next max_var assignments unused
      else Some (idx, next)
    end
  end.

Lemma stock_random_search_accepts fuel state max_var assignments unused chosen final :
  0 < max_var ->
  stock_random_search fuel state max_var assignments unused = Some (chosen, final) ->
  1 <= chosen <= max_var /\
  assignments !! Z.to_nat chosen = Some 0 /\ unused chosen = false /\
  0 <= final < stock_rng_word.
Proof.
  intros Hmax. revert state.
  induction fuel as [|fuel IH]; intros state Hrun; [discriminate|].
  cbn [stock_random_search] in Hrun.
  destruct (assignments !! Z.to_nat (stock_rng_candidate state max_var)) as [value|] eqn:Hvalue;
    [|discriminate].
  destruct (bool_decide (value <> 0)) eqn:Hassigned; [exact (IH (stock_rng_next state) Hrun)|].
  destruct (unused (stock_rng_candidate state max_var)) eqn:Hunused; [exact (IH (stock_rng_next state) Hrun)|].
  injection Hrun as <- <-.
  apply bool_decide_eq_false in Hassigned.
  assert (value = 0) by tauto. subst value.
  split; [apply stock_rng_candidate_range; exact Hmax|].
  split; [exact Hvalue|]. split; [exact Hunused|].
  apply stock_rng_wrap_range.
Qed.

Local Lemma stock_random_search_reaches_step n state max_var assignments unused :
  0 < max_var ->
  (forall idx, 1 <= idx <= max_var -> exists value, assignments !! Z.to_nat idx = Some value) ->
  let idx := stock_rng_candidate (Nat.iter n stock_rng_next state) max_var in
  assignments !! Z.to_nat idx = Some 0 -> unused idx = false ->
  exists chosen final, stock_random_search (S n) state max_var assignments unused = Some (chosen, final).
Proof.
  intros Hmax Hcomplete. revert state.
  induction n as [|n IH]; intros state idx Hzero Hused.
  - exists idx, (stock_rng_next state).
    cbn [stock_random_search]. cbn [Nat.iter] in idx.
    rewrite -/idx Hzero Hused bool_decide_false; [reflexivity|tauto].
  - cbn [stock_random_search].
    set (first := stock_rng_candidate state max_var).
    destruct (Hcomplete first (stock_rng_candidate_range state max_var Hmax)) as (value & Hvalue).
    rewrite Hvalue. destruct (bool_decide (value <> 0) || unused first); [|eauto].
    apply IH; unfold idx in *; rewrite Nat.iter_succ_r in Hzero, Hused; assumption.
Qed.

Theorem stock_random_search_succeeds state max_var assignments unused :
  0 < max_var <= 2147483647 ->
  (forall idx, 1 <= idx <= max_var -> exists value, assignments !! Z.to_nat idx = Some value) ->
  (exists idx, 1 <= idx <= max_var /\ assignments !! Z.to_nat idx = Some 0 /\ unused idx = false) ->
  exists fuel chosen final, Z.of_nat fuel <= stock_rng_word /\
    stock_random_search fuel state max_var assignments unused = Some (chosen, final).
Proof.
  intros Hmax Hcomplete (idx & Hidx & Hzero & Hused).
  assert (Hword : 0 <= idx - 1 < stock_rng_word) by (unfold stock_rng_word; lia).
  destruct (stock_rng_reaches_word (stock_rng_next state) (idx - 1)
    (stock_rng_wrap_range _) Hword) as (n & Hn & Hdraw).
  assert (Hcandidate : stock_rng_candidate (Nat.iter n stock_rng_next state) max_var = idx).
  { unfold stock_rng_candidate.
    rewrite -[stock_rng_next (Nat.iter n stock_rng_next state)]/(Nat.iter (S n) stock_rng_next state).
    rewrite Nat.iter_succ_r Hdraw Z.mod_small; lia. }
  destruct (stock_random_search_reaches_step n state max_var assignments unused
    ltac:(lia) Hcomplete ltac:(rewrite Hcandidate; exact Hzero)
    ltac:(rewrite Hcandidate; exact Hused)) as (chosen & final & Hrun).
  exists (S n), chosen, final. split; [rewrite Nat2Z.inj_succ; lia|exact Hrun].
Qed.

Section RandomLoop.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** A finite successful trace of the deterministic generator suffices
      for the native loop. The flags premise is required only on the
      exact unassigned-candidate expression. *)
  Theorem wp_stock_random_search_loop ρ (this rng values : ptr) qo qm qr qf
      state max_var (assignments : list Z) (unused : Z -> bool) fuel chosen final
      (Flags : mpred) (K : Kpred) :
    _this ρ = this -> _local ρ "random" = rng -> get_return_type ρ = Tint ->
    0 < max_var <= 2147483647 ->
    0 <= state < stock_rng_word ->
    stock_random_search fuel state max_var assignments unused = Some (chosen, final) ->
    let V := (this |-> indexed_bufferR stock_internal_class Tschar "vals" qo qf values)%I in
    let A := (values |-> arrayR Tschar stock_evsids_assignment_cell assignments)%I in
    let M := stock_satisfied_intR this "max_var" qm max_var in
    let R n := stock_rngR rng qr n in
    (forall ρ' (pi : ptr) idx K_test, _this ρ' = this -> _local ρ' "idx" = pi ->
      1 <= idx <= max_var -> assignments !! Z.to_nat idx = Some 0 ->
      let I := (pi |-> primR Tint 1$m (Vint idx))%I in
      V ** Flags ** I **
      (Forall ft, [| ft_nop stock_decision_tu ft |] -* V -* Flags -* I -* K_test (Vbool (unused idx)) ft)
      |-- wp_operand stock_decision_tu ρ' stock_random_unused_test K_test) ->
    denoteModule stock_decision_tu ** denoteModule stock_caller_tu ** V ** A ** M ** R state ** Flags **
    (Forall (rp : ptr), V -* A -* M -* R final -* Flags -*
      rp |-> primR Tint 1$m (Vint chosen) -* K (ReturnVal rp))
    |-- wp stock_decision_tu ρ (Sfor None None None None stock_random_candidate_body) K.
  Proof.
    intros Hthis Hlocal Hret Hmax. revert state.
    induction fuel as [|fuel IH]; intros state Hstate Hrun V A M R Hflags; [discriminate|].
    cbn [stock_random_search] in Hrun.
    set (idx := stock_rng_candidate state max_var) in *.
    set (next := stock_rng_next state) in *.
    destruct (assignments !! Z.to_nat idx) as [value|] eqn:Hlookup; [|discriminate].
    pose proof (stock_rng_candidate_range state max_var (ltac:(lia))) as Hidx.
    assert (Hnext : 0 <= next < stock_rng_word) by (unfold next; apply stock_rng_wrap_range).
    iIntros "(#Hdecision & #Hcaller & HV & HA & HM & HR & HF & HK)".
    iApply wp_for_unroll. cbn [for_unroll for_body_unroll].
    iApply (wp_stock_random_candidate_prefix with "[$Hdecision $Hcaller $HV $HA $HM $HR HF HK]");
      [exact Hthis|exact Hlocal|exact Hstate|exact Hmax|exact Hlookup|].
    iIntros (pi) "HV HA HM HR". destruct (bool_decide (value <> 0)) eqn:Hassigned.
    - simpl in Hrun |- *. iNext.
      iApply (IH next Hnext Hrun with "[$Hdecision $Hcaller $HV $HA $HM $HR $HF $HK]"); exact Hflags.
    - apply bool_decide_eq_false in Hassigned. assert (value = 0) by tauto. subst value.
      iIntros "HI".
      set (P := (V ** A ** M ** R next ** Flags)%I).
      iApply (wp_stock_random_candidate_unassigned _ pi idx (unused idx) P
        with "[$HV $HA $HM $HR $HF $HI HK]"); [reflexivity|exact Hret| |].
      { intros K_test. unfold P. iIntros "((HV & HA & HM & HR & HF) & HI & HK)".
        iApply (Hflags _ pi idx K_test with "[$HV $HF $HI HA HM HR HK]");
          [exact Hthis|reflexivity|exact Hidx|exact Hlookup|].
        iIntros (ft Hft) "HV HF HI".
        iApply ("HK" with "[%] [$HV $HA $HM $HR $HF] HI"); exact Hft. }
      iIntros "(HV & HA & HM & HR & HF)".
      destruct (unused idx).
      + simpl in Hrun |- *. iNext.
        iApply (IH next Hnext Hrun with "[$Hdecision $Hcaller $HV $HA $HM $HR $HF $HK]"); exact Hflags.
      + injection Hrun as <- <-.
        iIntros (rp) "Hret".
        iApply ("HK" with "HV HA HM HR HF Hret").
  Qed.
End RandomLoop.

Definition stock_flags_type := Tnamed flags_cls.
Definition stock_flags_vector_class : globname :=
  Ninst "std::__1::vector"%cpp_name
    [Atype stock_flags_type; Atype (Tnamed (Ninst "std::__1::allocator"%cpp_name [Atype stock_flags_type]))].
Definition stock_flags_vector_index_name : obj_name :=
  Nscoped stock_flags_vector_class (Nop function_qualifiers.N OOSubscript [Tulong]).
Definition stock_flags_vector_index_ast :=
  indexed_buffer_method stock_flags_vector_class stock_flags_type "__begin_" "__n" exception_spec.NoThrow.
Definition stock_flags_vector_index object index :=
  Eoperator_call OOSubscript
    (operator_impl.MFunc stock_flags_vector_index_name Direct
      (Tfunction (@FunctionType type CC_C Ar_Definite (Tref stock_flags_type) [Tulong])))
    [object; index].
Lemma stock_flags_vector_index_in_tu :
  stock_decision_tu.(symbols) !! stock_flags_vector_index_name = Some (Omethod stock_flags_vector_index_ast).
Proof. vm_compute. reflexivity. Qed.
Definition stock_flags_vidx_call :=
  Emember_call true
    (inl (stock_vidx_name, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint])))
    (Ecast (Cnoop (Tptr (Tconst (Tnamed stock_internal_class)))) stock_decision_this)
    [Ecast Cl2r (Evar "lit" Tint)].
Definition stock_flags_vector_field :=
  Emember true stock_decision_this (field_name.Id "ftab") false (Tnamed stock_flags_vector_class).
Definition stock_flags_lookup :=
  stock_flags_vector_index stock_flags_vector_field (Ecast (Cintegral Tulong) stock_flags_vidx_call).
Definition stock_internal_flags_ast : Method :=
  Build_Method (Tref stock_flags_type) stock_internal_class QM [("lit", Tint)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow (Some (UserDefined (Sseq [Sreturn (Some stock_flags_lookup)]))).
Lemma stock_internal_flags_in_tu :
  stock_decision_tu.(symbols) !! stock_internal_flags_name = Some (Omethod stock_internal_flags_ast).
Proof. vm_compute. reflexivity. Qed.

Section FlagsLookup.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_flags_vector_address (this : ptr) :=
    this ,, @o_field σ (Field stock_internal_class (field_name.Id "ftab")).
  Definition stock_flags_vectorR (this buffer : ptr) qs qb : mpred :=
    (stock_flags_vector_address this |->
      indexed_bufferR stock_flags_vector_class stock_flags_type "__begin_" qs qb buffer)%I.

  Local Lemma wp_stock_flags_vidx ρ (this pl : ptr) qo ql lit K :
    _this ρ = this -> _local ρ "lit" = pl -> -2147483647 <= lit <= 2147483647 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let L := (pl |-> primR Tint ql$m (Vint lit))%I in
    denoteModule stock_caller_tu ** O ** L **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* O -* L -* K (Vint (Z.abs lit)) ft)
    |-- wp_operand stock_decision_tu ρ stock_flags_vidx_call K.
  Proof.
    intros Hthis Hlocal Hlit O L. iIntros "(#Hmod & HO & HL & HK)".
    unfold stock_flags_vidx_call, stock_decision_this.
    iApply (wp_stock_const_int_call stock_decision_tu ρ this pl qo ql lit "lit"
      stock_vidx_name stock_vidx_ast Tint (Z.abs lit) True%I
      with "[$Hmod $HO $HL HK]");
      [reflexivity|exact Hthis|exact Hlocal|exact stock_vidx_in_tu|reflexivity|eexists; reflexivity|
       reflexivity|reflexivity| |].
    - intros pa Q. iIntros "(HO & _ & Harg & HK)".
      iApply (wp_stock_vidx this pa 1 lit with "[$Harg HO HK]"); [exact Hlit|].
      iIntros (rp) "Harg Hret". iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hret".
      iApply ("HK" with "HO [] Harg Hret"). done.
    - iIntros (ft Hft) "HO _ HL". iApply ("HK" with "[%] HO HL"); exact Hft.
  Qed.

  Theorem wp_stock_internal_flags (this pl buffer : ptr) qo qs qb ql lit (Q : ptr -> epred) :
    -2147483647 <= lit <= 2147483647 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let L := (pl |-> primR Tint ql$m (Vint lit))%I in
    let V := stock_flags_vectorR this buffer qs qb in
    let result := buffer .[ stock_flags_type ! Z.abs lit ] in
    denoteModule stock_decision_tu ** denoteModule stock_caller_tu ** O ** L ** V **
    reference_to stock_flags_type result **
    (Forall (rp : ptr), O -* L -* V -* rp |-> primR (Tref stock_flags_type) 1$m (Vref result) -* Q rp)
    |-- wp_method stock_decision_tu stock_internal_flags_ast [this; pl] Q.
  Proof.
    intros Hlit O L V result. iIntros "(#Hmod & #Hcaller & HO & HL & HV & #Hslot & HQ)".
    iDestruct (structR_reference_to with "HO") as "#Href".
    iApply wp_method_intro. unfold stock_internal_flags_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro. cbn [qual_norm].
    iApply wp_glval_lval; [reflexivity|].
    unfold stock_flags_lookup, stock_flags_vector_index. iApply wp_lval_operator_call.
    unfold wp_operator_call.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_mcall. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    cbn [read_arrow]. iApply wp_glval_lval; [reflexivity|].
    unfold stock_flags_vector_field.
    iEval (unfold V, stock_flags_vectorR, indexed_bufferR; rewrite !_at_sep) in "HV".
    iDestruct "HV" as "[Hvec Hbuf]".
    iDestruct (structR_reference_to with "Hvec") as "#Hvecref".
    iApply (wp_stock_embedded_references with "[$Href $Hvecref Hvec Hbuf HO HL HQ]"); [reflexivity|].
    iSplitR; [done|].
    iIntros (pre post expr Hargs).
    destruct pre as [|dummy [|extra ?]]; inversion Hargs; subst; simpl.
    iIntros (pi). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply wp_operand_cast_integral.
    iApply (wp_stock_flags_vidx with "[$Hcaller $HO $HL Hvec Hbuf HQ]");
      [reflexivity|reflexivity|exact Hlit|].
    iIntros (ft Hft) "HO HL". iExists (Vint (Z.abs lit)). iSplitR.
    { iPureIntro. unfold conv_int. split.
      - apply int_bound_has_type. unfold int_bound. lia.
      - cbn [representation_type]. unfold to_unsigned.
        f_equal. symmetry. apply Z.mod_small. cbn. lia. }
    iIntros "Harg". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
    unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_decision_tu stock_flags_vector_index_name
      stock_flags_vector_index_ast stock_flags_vector_class (Tref stock_flags_type) [Tulong]
      [stock_flags_vector_address this;pi] with "[$Hmod Hvec Hbuf Harg HO HL HQ]");
      [exact stock_flags_vector_index_in_tu|reflexivity|eexists; reflexivity|].
    unfold stock_flags_vector_index_ast.
    iApply (wp_indexed_buffer_method with "[$Harg $Hslot Hvec Hbuf HO HL HQ]"); [reflexivity|].
    iSplitL "Hvec Hbuf"; [unfold indexed_bufferR; rewrite !_at_sep; iFrame|].
    iIntros (r) "HV Harg Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_decision_tu
        (zip_with (fun '(ty, _) p => (ty, p)) [(Tulong, Ecast (Cintegral Tulong) stock_flags_vidx_call)] [pi])) =
      (FreeTemps.delete None Tulong pi >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Harg". iFrame "Harg".
    iApply interp_intro_id. iExists result. iFrame "Hret".
    iIntros "Hresult".
    assert (Htrivial : is_trivially_destructible stock_decision_tu Tulong = true) by reflexivity.
    rewrite Htrivial.
    iApply (ft_nop_seq _ _ _ (ft_nop_seq _ _ _ (ft_nop_id stock_decision_tu) Hft) (ft_nop_id stock_decision_tu)).
    iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. unfold KP. simpl. iNext. iApply ("HQ" with "HO HL HV Hresult").
  Qed.
End FlagsLookup.

Definition stock_flags_const_this := Ethis (Tptr (Tconst stock_flags_type)).
Definition stock_flags_status_call :=
  Emember_call true (inl (stock_flags_status_name, Direct,
    Tfunction (@FunctionType type CC_C Ar_Definite Tuint []))) stock_flags_const_this [].
Definition stock_flags_unused_enum := Nscoped flags_cls (skylabs.lang.cpp.parser.Nenum_by_enumerator "UNUSED").
Definition stock_flags_unused_literal := Ecast (Cintegral Tuint) (Eenum_const stock_flags_unused_enum "UNUSED").
Definition stock_flags_unused_expr := Ebinop Beq stock_flags_status_call stock_flags_unused_literal Tbool.
Definition stock_flags_unused_ast : Method :=
  Build_Method Tbool flags_cls QC [] CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq [Sreturn (Some stock_flags_unused_expr)]))).

Lemma stock_flags_unused_in_tu :
  stock_decision_tu.(symbols) !! stock_flags_unused_name = Some (Omethod stock_flags_unused_ast).
Proof. vm_compute. reflexivity. Qed.

Section FlagsUnused.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_flags_unused_literal ρ K :
    stock_decision_tu ⊧ σ ->
    K (Vint 0) FreeTemps.id |-- wp_operand stock_decision_tu ρ stock_flags_unused_literal K.
  Proof.
    intros Hmodel. iIntros "HK".
    unfold stock_flags_unused_literal.
    iApply wp_operand_cast_integral. iApply wp_operand_enum_const; [vm_compute; reflexivity|].
    iApply wp_operand_cast_integral. iApply wp_operand_int. iSplitR.
    { iPureIntro. apply stock_flags_uint. lia. }
    iExists (Vint 0). iSplitR.
    { iPureIntro. unfold conv_int. split; [apply stock_flags_uint; lia|].
      cbn [representation_type]. reflexivity. }
    iApply (ft_nop_id stock_decision_tu). iExists (Vint 0). iSplitR; [|iExact "HK"].
    iPureIntro. unfold conv_int. split; [|reflexivity].
    change (has_type_prop (Vint 0) (Tenum stock_flags_unused_enum)).
    apply has_type_prop_enum.
    exists stock_decision_tu, Tuint, ["UNUSED"; "DECLARED"; "ACTIVE"; "FIXED"; "ELIMINATED"; "SUBSTITUTED"; "PURE"]%pstring.
    split; [exact Hmodel|]. split; [vm_compute; reflexivity|].
    split; [reflexivity|apply stock_flags_uint; lia].
  Qed.

  Theorem wp_stock_flags_unused (flags : ptr) status (P : mpred) (Q : ptr -> epred) :
    0 <= status <= 4294967295 ->
    (forall K_e,
      P ** (Forall ft, [| ft_nop stock_decision_tu ft |] -* P -* K_e (Vint status) ft)
      |-- wp_operand stock_decision_tu (Remp (Some flags) None Tbool) stock_flags_status_call K_e) ->
    denoteModule stock_decision_tu ** P ** (Forall (rp : ptr), P -* rp |-> primR Tbool 1$m (Vbool (bool_decide (status = 0))) -* Q rp)
    |-- wp_method stock_decision_tu stock_flags_unused_ast [flags] Q.
  Proof.
    intros Hstatus Hread. iIntros "(#Hmod & HP & HQ)".
    iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iApply wp_method_intro. unfold stock_flags_unused_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    unfold stock_flags_unused_expr.
    iApply (wp_stock_heap_unsigned_binop _ Beq _ _ status 0 Tuint _ _ P with "[$HP HQ]");
      [reflexivity|reflexivity|eexists; split; reflexivity| |exact Hread| |].
    - eapply eval_eq; [typeclasses eauto|constructor|now apply stock_flags_uint|apply stock_flags_uint; lia].
    - intros K_e. iIntros "[HP HK]".
      iApply (wp_stock_flags_unused_literal _ K_e Hmodel).
      iApply ("HK" $! FreeTemps.id with "[] HP"). iPureIntro. apply ft_nop_id.
    - iIntros (ft Hft) "HP Hret". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hret".
      iApply Hft. iNext. rewrite /Kseq /Kseq_inner /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
      iModIntro. unfold KP. simpl. iNext. iApply ("HQ" with "HP Hret").
  Qed.
End FlagsUnused.

Definition stock_flags_status_shift : obj_name := Nscoped flags_cls (Nid "STATUS_SHIFT").
Definition stock_flags_status_mask : obj_name := Nscoped flags_cls (Nid "MASK3").
Definition stock_flags_const_uint name := Ecast Cl2r (Eglobal name (Tconst Tuint)).
Definition stock_flags_status_field_call :=
  Emember_call true (inl (stock_flags_get_field_name, Direct,
    Tfunction (@FunctionType type CC_C Ar_Definite Tuint [Tuint; Tuint])))
    stock_flags_const_this [stock_flags_const_uint stock_flags_status_shift;
                            stock_flags_const_uint stock_flags_status_mask].
Definition stock_flags_status_ast : Method :=
  Build_Method Tuint flags_cls QC [] CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq [Sreturn (Some stock_flags_status_field_call)]))).
Lemma stock_flags_status_in_tu :
  stock_decision_tu.(symbols) !! stock_flags_status_name = Some (Omethod stock_flags_status_ast).
Proof. vm_compute. reflexivity. Qed.
Lemma stock_flags_status_constants_in_tu :
  stock_decision_tu.(symbols) !! stock_flags_status_shift =
    Some (Ovar (Tconst Tuint) (global_init.Init (Eint 25 Tuint))) /\
  stock_decision_tu.(symbols) !! stock_flags_status_mask =
    Some (Ovar (Tconst Tuint) (global_init.Init (Eint 7 Tuint))).
Proof. vm_compute. split; reflexivity. Qed.

Definition stock_flags_status_word bits := Z.land (Z.shiftr bits 25) 7.

Lemma stock_flags_status_word_bound bits : 0 <= stock_flags_status_word bits < 8.
Proof.
  unfold stock_flags_status_word. replace 7 with (Z.ones 3) by reflexivity.
  rewrite Z.land_ones; [apply Z.mod_pos_bound|]; lia.
Qed.

Section FlagsStatus.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_flags_constants : mpred :=
    (_global stock_flags_status_shift |-> primR Tuint 1$c (Vint 25) **
     _global stock_flags_status_mask |-> primR Tuint 1$c (Vint 7))%I.

  Local Lemma wp_stock_flags_constant_arg ρ name z (K : ptr -> FreeTemps.t -> epred) :
    let C := (_global name |-> primR Tuint 1$c (Vint z))%I in
    C ** (Forall (p : ptr), C -* p |-> primR Tuint 1$m (Vint z) -* K p FreeTemps.id)
    |-- call.wp_arg stock_decision_tu ρ Tuint (stock_flags_const_uint name) K.
  Proof.
    intros C. iIntros "[HC HK]". cbn [call.wp_arg]. iIntros (pa).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    unfold stock_flags_const_uint.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_global. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tuint _) with "HC") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vint z). iSplit.
    - iExists (cQp.mk true 1). iFrame "HC".
    - iIntros "HA". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HA".
      iApply ("HK" with "HC HA").
  Qed.

  Local Lemma wp_stock_flags_status_args ρ K :
    stock_flags_constants **
    (Forall (ps pm : ptr) ft, [| ft_nop stock_decision_tu ft |] -* stock_flags_constants -*
      ps |-> primR Tuint 1$m (Vint 25) -* pm |-> primR Tuint 1$m (Vint 7) -* K [ps; pm] ft)
    |-- WPE.nd_seqs' 2
      [call.wp_arg stock_decision_tu ρ Tuint (stock_flags_const_uint stock_flags_status_shift);
       call.wp_arg stock_decision_tu ρ Tuint (stock_flags_const_uint stock_flags_status_mask)] K.
  Proof.
    iIntros "([HS HM] & HK)". simpl.
    iIntros (pre post arg Hargs).
    destruct pre as [|dummy [|extra [|more ?]]]; inversion Hargs; subst; simpl.
    - iApply (wp_stock_flags_constant_arg with "[$HS HM HK]").
      iIntros (ps) "HS Hps".
      iIntros (pre post arg Hargs2).
      destruct pre as [|dummy [|extra ?]]; inversion Hargs2; subst; simpl.
      iApply (wp_stock_flags_constant_arg with "[$HM HS Hps HK]").
      iIntros (pm) "HM Hpm". iApply ("HK" with "[] [$HS $HM] Hps Hpm").
      iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
    - iApply (wp_stock_flags_constant_arg with "[$HM HS HK]").
      iIntros (pm) "HM Hpm".
      iIntros (pre post arg Hargs2).
      destruct pre as [|dummy [|extra ?]]; inversion Hargs2; subst; simpl.
      iApply (wp_stock_flags_constant_arg with "[$HS HM Hpm HK]").
      iIntros (ps) "HS Hps". iApply ("HK" with "[] [$HS $HM] Hps Hpm").
      iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Theorem wp_stock_flags_status (flags : ptr) q qb bits (Q : ptr -> epred) :
    0 <= bits <= 4294967295 ->
    let B := stock_flags_wordR flags q qb bits in
    denoteModule stock_decision_tu ** B ** stock_flags_constants **
    (Forall (rp : ptr), B -* stock_flags_constants -*
      rp |-> primR Tuint 1$m (Vint (stock_flags_status_word bits)) -* Q rp)
    |-- wp_method stock_decision_tu stock_flags_status_ast [flags] Q.
  Proof.
    intros Hbits B. iIntros "(#Hmod & [HO HB] & HC & HQ)".
    iApply wp_method_intro. unfold stock_flags_status_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    unfold stock_flags_status_field_call. iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    unfold stock_flags_const_this, stock_flags_type.
    iApply (wp_this_read_arrow stock_decision_tu _ flags_cls flags q true
      with "[$HO HB HC HQ]"); [reflexivity|].
    iIntros "HO". iApply (wp_stock_flags_status_args with "[$HC HO HB HQ]").
    iIntros (ps pm ft Hft) "HC HS HM". unfold dispatch. cbn. iNext.
    unfold wp_mfptr.
    iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_flags_get_field_in_tu with "Hmod") as "#Hmethod".
    iEval (unfold denoteSymbol; cbn [stock_flags_get_field_ast m_body]; rewrite _at_as_Rep) in "Hmethod".
    iDestruct (method_at_ok stock_decision_tu Hmodel stock_flags_get_field_ast
      (_global stock_flags_get_field_name) with "Hmethod") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_flags_get_field flags ps pm q qb 1 1 bits 25 7
      with "[$HS $HM HO HB HC HQ]"); [exact Hbits|lia|lia|].
    iSplitL "HO HB"; [iFrame|].
    iIntros (result) "HB HS HM Hresult".
    rewrite -!interp_intro_seq -!interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "HM". iFrame "HM".
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "HS". iFrame "HS".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists (Vint (stock_flags_status_word bits)).
    iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hresult". iFrame "Hresult".
    iIntros "Hret". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hret".
    iApply (ft_nop_seq _ _ _ Hft (ft_nop_id stock_decision_tu)).
    iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. unfold KP. simpl. iNext. iApply ("HQ" with "HB HC Hret").
  Qed.
End FlagsStatus.

Section PackedFlagsUnused.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_flags_status_call ρ (flags : ptr) q qb bits K :
    _this ρ = flags -> 0 <= bits <= 4294967295 ->
    let B := stock_flags_wordR flags q qb bits in
    denoteModule stock_decision_tu ** B ** stock_flags_constants **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* B -* stock_flags_constants -*
      K (Vint (stock_flags_status_word bits)) ft)
    |-- wp_operand stock_decision_tu ρ stock_flags_status_call K.
  Proof.
    intros Hthis Hbits B. iIntros "(#Hmod & [HO HB] & HC & HK)".
    unfold stock_flags_status_call. iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    unfold stock_flags_const_this, stock_flags_type.
    iApply (wp_this_read_arrow stock_decision_tu ρ flags_cls flags q true
      with "[$HO HB HC HK]"); [exact Hthis|].
    iIntros "HO". unfold dispatch. iNext.
    unfold wp_mfptr.
    iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_flags_status_in_tu with "Hmod") as "#Hmethod".
    iEval (unfold denoteSymbol; cbn [stock_flags_status_ast m_body]; rewrite _at_as_Rep) in "Hmethod".
    iDestruct (method_at_ok stock_decision_tu Hmodel stock_flags_status_ast
      (_global stock_flags_status_name) with "Hmethod") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_flags_status flags q qb bits with "[$Hmod $HC HO HB HK]"); [exact Hbits|].
    iSplitL "HO HB"; [iFrame|].
    iIntros (result) "HB HC Hresult".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists (Vint (stock_flags_status_word bits)).
    iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hresult". iFrame "Hresult".
    iApply ("HK" with "[] HB HC").
    iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Theorem wp_stock_packed_flags_unused (flags : ptr) q qb bits (Q : ptr -> epred) :
    0 <= bits <= 4294967295 ->
    let B := stock_flags_wordR flags q qb bits in
    denoteModule stock_decision_tu ** B ** stock_flags_constants **
    (Forall (rp : ptr), B -* stock_flags_constants -*
      rp |-> primR Tbool 1$m (Vbool (bool_decide (stock_flags_status_word bits = 0))) -* Q rp)
    |-- wp_method stock_decision_tu stock_flags_unused_ast [flags] Q.
  Proof.
    intros Hbits B.
    pose proof (stock_flags_status_word_bound bits) as Hstatus.
    iIntros "(#Hmod & HB & HC & HQ)".
    iApply (wp_stock_flags_unused flags (stock_flags_status_word bits)
      (denoteModule stock_decision_tu ** B ** stock_flags_constants)%I
      with "[$Hmod HQ HB HC]"); [lia| |].
    - intros K. iIntros "((#Hmod & HB & HC) & HK)".
      iApply (wp_stock_flags_status_call with "[$Hmod $HB $HC HK]"); [reflexivity|exact Hbits|].
      iIntros (ft Hft) "HB HC". iApply ("HK" with "[%] [$Hmod $HB $HC]"). exact Hft.
    - iSplitL "HB HC"; [iFrame "#∗"|].
      iIntros (rp) "(_ & HB & HC) Hret". iApply ("HQ" with "HB HC Hret").
  Qed.
End PackedFlagsUnused.

Section RandomFlagsCall.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_random_flags_object ρ (this pi buffer : ptr) qo qi qs qb idx K :
    _this ρ = this -> _local ρ "idx" = pi -> 0 < idx <= 2147483647 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let I := (pi |-> primR Tint qi$m (Vint idx))%I in
    let V := stock_flags_vectorR this buffer qs qb in
    let slot := buffer .[ stock_flags_type ! idx ] in
    denoteModule stock_decision_tu ** denoteModule stock_caller_tu ** O ** I ** V **
    reference_to stock_flags_type slot **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* O -* I -* V -* K slot ft)
    |-- wp_lval stock_decision_tu ρ stock_random_flags_object K.
  Proof.
    intros Hthis Hlocal Hidx O I V slot.
    iIntros "(#Hmod & #Hcaller & HO & HI & HV & #Hslot & HK)".
    unfold stock_random_flags_object. iApply wp_lval_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    unfold stock_decision_this.
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_internal_class this qo false
      with "[$HO HI HV HK]"); [exact Hthis|].
    iIntros "HO". iIntros (pre post e Hargs).
    destruct pre as [|dummy [|extra ?]]; inversion Hargs; subst post e; simpl.
    iIntros (pa). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    unfold stock_random_idx. iApply (wp_op_local_int with "[$HI HO HV HK]"); [exact Hlocal|].
    iIntros "HI HA". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HA".
    unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_decision_tu stock_internal_flags_name stock_internal_flags_ast
      stock_internal_class (Tref stock_flags_type) [Tint] [this; pa]
      with "[$Hmod HO HI HV HA HK]"); [exact stock_internal_flags_in_tu|reflexivity|eexists; reflexivity|].
    assert (Habs : Z.abs idx = idx) by (apply Z.abs_eq; lia).
    iApply (wp_stock_internal_flags this pa buffer qo qs qb 1 idx
      with "[$Hmod $Hcaller $HO $HA $HV HI HK]"); [lia|].
    rewrite Habs. iSplitR; [iExact "Hslot"|].
    iIntros (rp) "HO HA HV Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_decision_tu
        (zip_with (fun '(ty, _) p => (ty, p)) [(Tint, stock_random_idx)] [pa])) =
      (FreeTemps.delete None Tint pa >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    iApply primR_destroy_val_int. iSplitL "HA"; [iExact "HA"|].
    iApply interp_intro_id. iExists slot. iFrame "Hret".
    iApply ("HK" with "[] HO HI HV").
    iPureIntro. rewrite -Hdestroy. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Theorem wp_stock_random_unused_test ρ (this pi buffer : ptr) qo qi qs qb q qr idx bits K :
    _this ρ = this -> _local ρ "idx" = pi ->
    0 < idx <= 2147483647 -> 0 <= bits <= 4294967295 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let I := (pi |-> primR Tint qi$m (Vint idx))%I in
    let V := stock_flags_vectorR this buffer qs qb in
    let slot := buffer .[ stock_flags_type ! idx ] in
    let B := stock_flags_wordR slot q qr bits in
    denoteModule stock_decision_tu ** denoteModule stock_caller_tu ** O ** I ** V ** B **
    stock_flags_constants **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* O -* I -* V -* B -* stock_flags_constants -*
      K (Vbool (bool_decide (stock_flags_status_word bits = 0))) ft)
    |-- wp_operand stock_decision_tu ρ stock_random_unused_test K.
  Proof.
    intros Hthis Hlocal Hidx Hbits O I V slot B.
    iIntros "(#Hmod & #Hcaller & HO & HI & HV & HB & HC & HK)".
    iAssert (reference_to stock_flags_type slot) as "#Hslot".
    { iDestruct "HB" as "[HO' _]". iApply (structR_reference_to with "HO'"). }
    unfold stock_random_unused_test. iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    cbn [read_arrow]. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_cast_noop. iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_random_flags_object with "[$Hmod $Hcaller $HO $HI $HV $Hslot HB HC HK]");
      [exact Hthis|exact Hlocal|exact Hidx|].
    iIntros (ft Hft) "HO HI HV".
    iSplitR; [rewrite (reference_to_erase (Tconst stock_flags_type)); iExact "Hslot"|].
    unfold dispatch. cbn. iNext.
    unfold wp_mfptr.
    iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_flags_unused_in_tu with "Hmod") as "#Hmethod".
    iEval (unfold denoteSymbol; cbn [stock_flags_unused_ast m_body]; rewrite _at_as_Rep) in "Hmethod".
    iDestruct (method_at_ok stock_decision_tu Hmodel stock_flags_unused_ast
      (_global stock_flags_unused_name) with "Hmethod") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_packed_flags_unused slot q qr bits with "[$Hmod $HB $HC HO HI HV HK]");
      [exact Hbits|].
    iIntros (result) "HB HC Hresult".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists (Vbool (bool_decide (stock_flags_status_word bits = 0))).
    iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hresult". iFrame "Hresult".
    iApply ("HK" with "[] HO HI HV HB HC").
    iPureIntro. repeat apply ft_nop_seq; first [exact Hft|apply ft_nop_id].
  Qed.
End RandomFlagsCall.

Section PackedRandomLoop.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_flags_cell q qb bits : Rep :=
    structR flags_cls q$m **
     _field (Field flags_cls (field_name.Id "bits")) |-> primR Tuint qb$m (Vint bits).

  Local Lemma stock_flags_array_at (buffer : ptr) q qb (words : list Z) index bits :
    words !! index = Some bits ->
    let A := (buffer |-> arrayR stock_flags_type (stock_flags_cell q qb) words)%I in
    let B := stock_flags_wordR (buffer .[ stock_flags_type ! Z.of_nat index ]) q qb bits in
    A |-- B ** (B -* A).
  Proof.
    intros Hlookup A B.
    assert (Hlen : length (take index words) = index).
    { rewrite firstn_length. apply Nat.min_l. eapply lookup_lt_Some in Hlookup; lia. }
    pose proof (take_drop_middle _ _ _ Hlookup) as Hsplit.
    unfold A, B, stock_flags_wordR.
    rewrite -Hsplit arrayR_app !_at_sep !_at_offsetR Hlen arrayR_cons !_at_sep !_at_offsetR.
    iIntros "(Hprefix & Htype & Hcell & Htail)".
    iFrame "Hcell". iIntros "Hcell". iFrame.
  Qed.

  Definition stock_flags_tableR (this buffer : ptr) qs qb q qw (words : list Z) : mpred :=
    (stock_flags_vectorR this buffer qs qb **
     buffer |-> arrayR stock_flags_type (stock_flags_cell q qw) words **
     stock_flags_constants)%I.

  Definition stock_flags_index_unused (words : list Z) (idx : Z) : bool :=
    match words !! Z.to_nat idx with
    | Some bits => bool_decide (stock_flags_status_word bits = 0)
    | None => false
    end.

  Theorem wp_stock_packed_random_search_loop ρ (this rng values buffer : ptr)
      qo qm qr qf qs qb q qw state max_var (assignments words : list Z) fuel chosen final (K : Kpred) :
    _this ρ = this -> _local ρ "random" = rng -> get_return_type ρ = Tint ->
    0 < max_var <= 2147483647 ->
    0 <= state < stock_rng_word ->
    (forall idx, 1 <= idx <= max_var -> assignments !! Z.to_nat idx = Some 0 ->
      exists bits, words !! Z.to_nat idx = Some bits /\ 0 <= bits <= 4294967295) ->
    stock_random_search fuel state max_var assignments (stock_flags_index_unused words) = Some (chosen, final) ->
    let V := (this |-> indexed_bufferR stock_internal_class Tschar "vals" qo qf values)%I in
    let A := (values |-> arrayR Tschar stock_evsids_assignment_cell assignments)%I in
    let M := stock_satisfied_intR this "max_var" qm max_var in
    let R n := stock_rngR rng qr n in
    let F := stock_flags_tableR this buffer qs qb q qw words in
    denoteModule stock_decision_tu ** denoteModule stock_caller_tu ** V ** A ** M ** R state ** F **
    (Forall (rp : ptr), V -* A -* M -* R final -* F -*
      rp |-> primR Tint 1$m (Vint chosen) -* K (ReturnVal rp))
    |-- wp stock_decision_tu ρ (Sfor None None None None stock_random_candidate_body) K.
  Proof.
    intros Hthis Hrng Hret Hmax Hstate Hwords Hrun V A M R F.
    iIntros "(#Hdecision & #Hcaller & HV & HA & HM & HR & HF & HK)".
    iApply (wp_stock_random_search_loop ρ this rng values qo qm qr qf
      state max_var assignments (stock_flags_index_unused words) fuel chosen final
      (denoteModule stock_decision_tu ** denoteModule stock_caller_tu ** F)%I K
      with "[$Hdecision $Hcaller $HV $HA $HM $HR HF HK]");
      [exact Hthis|exact Hrng|exact Hret|exact Hmax|exact Hstate|exact Hrun| |].
    - intros ρ' pi idx K_test Hthis' Hidx' Hidx Hzero.
      destruct (Hwords idx Hidx Hzero) as (bits & Hword & Hbits).
      unfold stock_flags_index_unused. rewrite Hword.
      iIntros "(HV & (#Hdecision & #Hcaller & HF) & HI & HK)".
      iEval (unfold V, indexed_bufferR; rewrite _at_sep) in "HV".
      iDestruct "HV" as "[HO Hvalues]".
      iEval (unfold F, stock_flags_tableR) in "HF".
      iDestruct "HF" as "(Hvec & HA & HC)".
      iDestruct (stock_flags_array_at with "HA") as "[HB Hclose]"; [exact Hword|].
      assert (Hidxn : Z.of_nat (Z.to_nat idx) = idx) by (apply Z2Nat.id; lia).
      iEval (rewrite Hidxn) in "HB". iEval (rewrite Hidxn) in "Hclose".
      iApply (wp_stock_random_unused_test with "[$Hdecision $Hcaller $HO $HI $Hvec $HB $HC Hvalues Hclose HK]");
        [exact Hthis'|exact Hidx'|lia|exact Hbits|].
      iIntros (ft Hft) "HO HI Hvec HB HC".
      iDestruct ("Hclose" with "HB") as "HA".
      iApply ("HK" with "[%] [HO Hvalues] [$Hdecision $Hcaller $Hvec $HA $HC] HI"); [exact Hft|].
      unfold V, indexed_bufferR. rewrite _at_sep. iFrame.
    - iSplitL "HF"; [iFrame "#∗"|].
      iIntros (rp) "HV HA HM HR (_ & _ & HF) Hret".
      iApply ("HK" with "HV HA HM HR HF Hret").
  Qed.

  (** A live eligible variable and complete assignment table suffice.
      The fuel is a proof witness for the original unbounded C++ loop. *)
  Theorem wp_stock_packed_random_search_from_eligible ρ (this rng values buffer : ptr)
      qo qm qr qf qs qb q qw state max_var (assignments words : list Z) (K : Kpred) :
    _this ρ = this -> _local ρ "random" = rng -> get_return_type ρ = Tint ->
    0 < max_var <= 2147483647 ->
    0 <= state < stock_rng_word ->
    (forall idx, 1 <= idx <= max_var ->
      exists value, assignments !! Z.to_nat idx = Some value) ->
    (forall idx, 1 <= idx <= max_var -> assignments !! Z.to_nat idx = Some 0 ->
      exists bits, words !! Z.to_nat idx = Some bits /\ 0 <= bits <= 4294967295) ->
    (exists idx, 1 <= idx <= max_var /\ assignments !! Z.to_nat idx = Some 0 /\
      stock_flags_index_unused words idx = false) ->
    let V := (this |-> indexed_bufferR stock_internal_class Tschar "vals" qo qf values)%I in
    let A := (values |-> arrayR Tschar stock_evsids_assignment_cell assignments)%I in
    let M := stock_satisfied_intR this "max_var" qm max_var in
    let R n := stock_rngR rng qr n in
    let F := stock_flags_tableR this buffer qs qb q qw words in
    denoteModule stock_decision_tu ** denoteModule stock_caller_tu ** V ** A ** M ** R state ** F **
    (Forall (fuel : nat) (chosen final : Z) (rp : ptr),
      [| Z.of_nat fuel <= stock_rng_word /\
         stock_random_search fuel state max_var assignments (stock_flags_index_unused words) =
           Some (chosen, final) /\
         1 <= chosen <= max_var /\ assignments !! Z.to_nat chosen = Some 0 /\
         stock_flags_index_unused words chosen = false |] -*
      V -* A -* M -* R final -* F -* rp |-> primR Tint 1$m (Vint chosen) -* K (ReturnVal rp))
    |-- wp stock_decision_tu ρ (Sfor None None None None stock_random_candidate_body) K.
  Proof.
    intros Hthis Hrng Hret Hmax Hstate Hcomplete Hwords Heligible V A M R F.
    destruct (stock_random_search_succeeds state max_var assignments (stock_flags_index_unused words)
      Hmax Hcomplete Heligible) as (fuel & chosen & final & Hfuel & Hsearch).
    destruct (stock_random_search_accepts fuel state max_var assignments (stock_flags_index_unused words)
      chosen final ltac:(lia) Hsearch) as (Hchosen & Hzero & Hused & _).
    iIntros "(#Hdecision & #Hcaller & HV & HA & HM & HR & HF & HK)".
    iApply (wp_stock_packed_random_search_loop ρ this rng values buffer qo qm qr qf qs qb q qw
      state max_var assignments words fuel chosen final K
      with "[$Hdecision $Hcaller $HV $HA $HM $HR $HF HK]");
      [exact Hthis|exact Hrng|exact Hret|exact Hmax|exact Hstate|exact Hwords|exact Hsearch|].
    iIntros (rp) "HV HA HM HR HF Hret".
    iApply ("HK" $! fuel chosen final rp with "[] HV HA HM HR HF Hret").
    iPureIntro. exact (conj Hfuel (conj Hsearch (conj Hchosen (conj Hzero Hused)))).
  Qed.
End PackedRandomLoop.

Definition stock_random_candidate_loop := Sfor None None None None stock_random_candidate_body.
Definition stock_random_after_loop := skipn 5 stock_random_after_sequence.

Lemma stock_random_setup_and_loop_in_tu :
  stock_random_after_sequence =
    stock_evsids_release_log :: stock_random_seed_decl :: stock_random_offset_stmt ::
    stock_random_count_stmt :: stock_random_candidate_loop :: stock_random_after_loop.
Proof. vm_compute. reflexivity. Qed.

Section RandomSeededLoop.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** From the stock post-scheduling block, seed the local generator,
      account for the decision, and return the first eligible index. *)
  Theorem wp_stock_random_after_sequence ρ (this values buffer : ptr)
      qi qp qo qs qd qc qcounter qf qm qv qb q qw seed decisions count max_var
      (assignments words : list Z) (K : Kpred) :
    _this ρ = this -> get_return_type ρ = Tint ->
    int_bound seed ->
    0 <= decisions <= 9223372036854775807 -> 0 <= count < 9223372036854775807 ->
    0 < max_var <= 2147483647 ->
    (forall idx, 1 <= idx <= max_var ->
      exists value, assignments !! Z.to_nat idx = Some value) ->
    (forall idx, 1 <= idx <= max_var -> assignments !! Z.to_nat idx = Some 0 ->
      exists bits, words !! Z.to_nat idx = Some bits /\ 0 <= bits <= 4294967295) ->
    (exists idx, 1 <= idx <= max_var /\ assignments !! Z.to_nat idx = Some 0 /\
      stock_flags_index_unused words idx = false) ->
    let V := (this |-> indexed_bufferR stock_internal_class Tschar "vals" qi qf values)%I in
    let A := (values |-> arrayR Tschar stock_evsids_assignment_cell assignments)%I in
    let M := stock_satisfied_intR this "max_var" qm max_var in
    let F := stock_flags_tableR this buffer qv qb q qw words in
    let S := stock_random_seedR this qp qo qs seed in
    let D := stock_random_decisionsR this qd qc decisions in
    let C n := stock_random_countR this qcounter n in
    let state := stock_rng_skip (stock_rng_wrap seed) decisions in
    denoteModule stock_decision_tu ** denoteModule stock_caller_tu ** V ** A ** M ** F ** S ** D ** C count **
    (Forall (fuel : nat) (chosen final : Z) (rp : ptr),
      [| Z.of_nat fuel <= stock_rng_word /\
         stock_random_search fuel state max_var assignments (stock_flags_index_unused words) =
           Some (chosen, final) /\
         1 <= chosen <= max_var /\ assignments !! Z.to_nat chosen = Some 0 /\
         stock_flags_index_unused words chosen = false |] -*
      V -* A -* M -* F -* S -* D -* C (count + 1) -*
      rp |-> primR Tint 1$m (Vint chosen) -* K (ReturnVal rp))
    |-- wp_block stock_decision_tu ρ stock_random_after_sequence K.
  Proof.
    intros Hthis Hret Hseed Hdecisions Hcount Hmax Hcomplete Hwords Heligible V A M F S D C state.
    iIntros "(#Hmod & #Hcaller & HV & HA & HM & HF & HS & HD & HC & HK)".
    rewrite stock_random_setup_and_loop_in_tu wp_block_unfold.
    iModIntro. iNext. iModIntro. iApply wp_stock_evsids_release_log. simpl.
    iApply wp_block_fupd_mono.
    iEval (unfold V, indexed_bufferR; rewrite _at_sep) in "HV".
    iDestruct "HV" as "[HO Hvalues]".
    iApply (wp_stock_random_setup with "[$Hmod $HO $HS $HD $HC Hvalues HA HM HF HK]");
      [exact Hthis|exact Hseed|exact Hdecisions|exact Hcount|].
    iIntros (rng) "HO HS HD HC HR".
    iAssert V with "[HO Hvalues]" as "HV".
    { unfold V, indexed_bufferR. rewrite _at_sep. iFrame. }
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro.
    unfold stock_random_candidate_loop.
    iApply (wp_stock_packed_random_search_from_eligible _ this rng values buffer
      qi qm 1 qf qv qb q qw state max_var assignments words _
      with "[$Hmod $Hcaller $HV $HA $HM $HR $HF HS HD HC HK]");
      [exact Hthis|reflexivity|exact Hret|exact Hmax|apply stock_rng_wrap_range|
       exact Hcomplete|exact Hwords|exact Heligible|].
    iIntros (fuel chosen final rp Hrun) "HV HA HM HR HF Hret".
    unfold Kseq, Kseq_inner, KP. simpl.
    iModIntro. iApply (wp_stock_rng_scope_return rng rp final K with "[$Hmod $HR HV HA HM HF HS HD HC HK Hret]").
    iApply ("HK" $! fuel chosen final rp with "[%] HV HA HM HF HS HD HC Hret"). exact Hrun.
  Qed.
End RandomSeededLoop.
