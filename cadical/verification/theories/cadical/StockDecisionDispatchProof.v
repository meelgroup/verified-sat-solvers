From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockQueueCallerProof
  StockQueueSearchProof StockScoreHeapProof StockScoreSelectorProof.

Open Scope Z_scope.

Definition stock_decision_dispatch_name : obj_name :=
  "CaDiCaL::Internal::next_decision_variable()"%cpp_name.
Definition stock_random_decision_name : obj_name :=
  "CaDiCaL::Internal::next_random_decision()"%cpp_name.

Definition stock_random_decision_call := stock_decision_int_call stock_random_decision_name.
Definition stock_queue_decision_call := stock_decision_int_call stock_selector_name.
Definition stock_choose_scores_call :=
  Emember_call true
    (inl (stock_use_scores_name, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tbool [])))
    (Ecast (Cnoop (Tptr (Tconst (Tnamed stock_internal_class)))) stock_decision_this) [].
Local Definition dispatch_result := Ecast Cl2r (Evar "res" Tint).
Local Definition dispatch_random_test := Ecast Cint2bool dispatch_result.
Local Definition dispatch_random_return :=
  Sseq [stock_evsids_release_log; Sreturn (Some dispatch_result)].
Local Definition dispatch_random_branch := Sif None None dispatch_random_test dispatch_random_return Sskip.
Local Definition dispatch_score_branch :=
  Sif None None stock_choose_scores_call
    (Sreturn (Some stock_evsids_selector_call)) (Sreturn (Some stock_queue_decision_call)).
Definition stock_decision_dispatch_ast : Method :=
  Build_Method Tint stock_internal_class QM [] CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq [
      Sdecl [Dvar "res" Tint (Some stock_random_decision_call)];
      dispatch_random_branch; dispatch_score_branch]))).

Lemma stock_decision_dispatch_in_tu :
  stock_decision_tu.(symbols) !! stock_decision_dispatch_name = Some (Omethod stock_decision_dispatch_ast).
Proof. vm_compute. reflexivity. Qed.

Section Dispatch.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_dispatch_return ρ (pres : ptr) old expr ss (P : mpred) (Final : Z -> mpred) (Q : ptr -> epred) :
    get_return_type ρ = Tint -> type_of expr = Tint ->
    (forall K,
      P ** (Forall value ft, [| ft_nop stock_decision_tu ft |] -* Final value -* K (Vint value) ft)
      |-- wp_operand stock_decision_tu ρ expr K) ->
    P ** pres |-> primR Tint 1$m (Vint old) **
    (Forall (rp : ptr) value, Final value -* rp |-> primR Tint 1$m (Vint value) -* Q rp)
    |-- wp stock_decision_tu ρ (Sreturn (Some expr))
         (Kseq (wp_block stock_decision_tu ρ ss) (|={⊤}=> Kdel_int pres (Kmeth Q))%I).
  Proof.
    intros Hret Hty Hexpr. iIntros "(HP & Hres & HQ)".
    iApply wp_return. rewrite Hret. iIntros (rp).
    iApply wp_initialize_unqualified_intro_val; [unfold can_init; rewrite Hty; reflexivity|reflexivity|reflexivity|].
    simpl. iApply (Hexpr with "[$HP Hres HQ]").
    iIntros (value ft Hft) "Hfinal Hret".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hret".
    iApply Hft. iNext. cbn [Kseq Kseq_inner].
    iModIntro. unfold Kdel_int, KP. simpl.
    iSplitR; [done|].
    iSplitL "Hres"; [iExists old; iExact "Hres"|].
    iApply Kmeth_val_ret. iApply ("HQ" with "Hfinal Hret").
  Qed.

  (** Routing and early return for the exact caller. The call obligations
      retain each callee's own state and describe what the next call receives. *)
  Theorem wp_stock_decision_dispatch (this : ptr) (P : mpred)
      (Random : Z -> mpred) (Choice : bool -> mpred) (Final : Z -> mpred) (Q : ptr -> epred) :
    (forall ρ K, _this ρ = this ->
      P ** (Forall value ft, [| ft_nop stock_decision_tu ft |] -* Random value -* K (Vint value) ft)
      |-- wp_operand stock_decision_tu ρ stock_random_decision_call K) ->
    (forall value, value <> 0 -> Random value |-- Final value) ->
    (forall ρ K, _this ρ = this ->
      Random 0 ** (Forall use_scores ft, [| ft_nop stock_decision_tu ft |] -* Choice use_scores -* K (Vbool use_scores) ft)
      |-- wp_operand stock_decision_tu ρ stock_choose_scores_call K) ->
    (forall ρ K, _this ρ = this ->
      Choice true ** (Forall value ft, [| ft_nop stock_decision_tu ft |] -* Final value -* K (Vint value) ft)
      |-- wp_operand stock_decision_tu ρ stock_evsids_selector_call K) ->
    (forall ρ K, _this ρ = this ->
      Choice false ** (Forall value ft, [| ft_nop stock_decision_tu ft |] -* Final value -* K (Vint value) ft)
      |-- wp_operand stock_decision_tu ρ stock_queue_decision_call K) ->
    P ** (Forall (rp : ptr) value, Final value -* rp |-> primR Tint 1$m (Vint value) -* Q rp)
    |-- wp_method stock_decision_tu stock_decision_dispatch_ast [this] Q.
  Proof.
    intros Hrandom Hnonzero Hchoose Hscores Hqueue.
    set (Post := (Forall (rp : ptr) value, Final value -* rp |-> primR Tint 1$m (Vint value) -* Q rp)%I).
    iIntros "HP". iApply wp_method_intro.
    unfold stock_decision_dispatch_ast. cbn. iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [HP]"); [iIntros (rt); iApply Kmeth_to_Kcleanup|].
    iApply (wp_block_decl_int stock_decision_tu _ "res" stock_random_decision_call _ _ (P ** Post)%I);
      [reflexivity| |iExact "HP"].
    intros pres K_op. iIntros "((HP & HQ) & Hnext)".
    iApply (Hrandom with "[$HP HQ Hnext]"); [reflexivity|].
    iIntros (value ft Hft) "Hrandom".
    iApply ("Hnext" with "[%] [HQ Hrandom]"); [exact Hft|].
    iIntros "Hres".
    set (Local := (pres |-> primR Tint 1$m (Vint value))%I).
    unfold dispatch_random_branch.
    iApply (wp_block_if stock_decision_tu _ _ _ _ _ _
      (bool_decide (value <> 0)) (Local ** Random value ** Post)%I (Local ** Random value ** Post)%I);
      [| | |iFrame].
    - intros K_test. iIntros "((Hres & Hrandom & HQ) & Htest)".
      unfold dispatch_random_test, dispatch_result. iApply wp_operand_cast_int2bool.
      iApply (wp_op_local_int with "[$Hres Hrandom HQ Htest]"); [reflexivity|].
      iIntros "Hres". iApply ("Htest" with "[] [$Hres $Hrandom $HQ]").
      iPureIntro. apply ft_nop_id.
    - intros Htaken. apply bool_decide_eq_true in Htaken.
      iIntros "(Hres & Hrandom & HQ)".
      iApply wp_seq. rewrite wp_block_unfold. iModIntro. iNext. iModIntro.
      iApply wp_stock_evsids_release_log. simpl.
      iApply (wp_block_return_int stock_decision_tu _ dispatch_result [] _ value
        (Local ** Random value ** Post)%I);
        [reflexivity|reflexivity| |iFrame].
      intros K_ret. iIntros "((Hres & Hrandom & HQ) & HK)".
      unfold dispatch_result.
      iApply (wp_op_local_int with "[$Hres Hrandom HQ HK]"); [reflexivity|].
      iIntros "Hres". iApply ("HK" with "[] [Hres Hrandom HQ]").
      + iPureIntro. apply ft_nop_id.
      + iIntros (rp) "Hret". unfold Kseq, Kseq_inner, Kdel_int, KP. simpl.
        iModIntro. iSplitR; [done|].
        iSplitL "Hres"; [iExists value; iExact "Hres"|].
        iApply Kmeth_val_ret. iApply ("HQ" with "[Hrandom] Hret").
        iApply (Hnonzero with "Hrandom"); exact Htaken.
    - intros Hskip. apply bool_decide_eq_false in Hskip.
      assert (value = 0) by tauto. subst value.
      iApply wp_skip_seq. iIntros "(Hres & Hrandom & HQ)".
      unfold dispatch_score_branch.
      rewrite wp_block_unfold. iModIntro. iNext. iModIntro.
      iApply wp_if. cbn [pre_stmt]. iNext. unfold wp_test.
      iApply (Hchoose with "[$Hrandom Hres HQ]"); [reflexivity|].
      iIntros (use_scores test_ft Htest_ft) "Hchoice".
      cbn [is_true]. iApply Htest_ft.
      destruct use_scores.
      + rewrite bool_decide_true; [|lia]. iApply (wp_dispatch_return _ pres 0 _ [] (Choice true) Final Q
          with "[$Hchoice $Hres $HQ]"); [reflexivity|reflexivity|].
        intros K_ret. apply Hscores. reflexivity.
      + rewrite bool_decide_false; [|lia]. iApply (wp_dispatch_return _ pres 0 _ [] (Choice false) Final Q
          with "[$Hchoice $Hres $HQ]"); [reflexivity|reflexivity|].
        intros K_ret. apply Hqueue. reflexivity.
  Qed.
End Dispatch.

Section DispatchCalls.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition dispatch_stableR (this : ptr) qt stable : mpred :=
    (this ,, @o_field σ (Field stock_internal_class (field_name.Id "stable")) |->
      primR Tbool qt$m (Vbool stable))%I.

  Lemma wp_stock_choose_scores_call ρ (this : ptr) qs qo qv qt score stable
      (K : val -> FreeTemps.t -> mpred) :
    _this ρ = this ->
    let O := (this |-> structR stock_internal_class qs$m)%I in
    let S := stock_score_optionR this qo qv score in
    let T := dispatch_stableR this qt stable in
    denoteModule stock_decision_tu ** O ** S ** T **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* O -* S -* T -*
      K (Vbool (andb (bool_decide (score <> 0)) stable)) ft)
    |-- wp_operand stock_decision_tu ρ stock_choose_scores_call K.
  Proof.
    intros Hthis O S T. iIntros "(#Hmod & HO & HS & HT & HK)".
    unfold stock_choose_scores_call. iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq. cbn [read_arrow].
    unfold stock_decision_this. iApply wp_operand_cast_noop. iApply wp_operand_this. rewrite Hthis.
    iDestruct (structR_reference_to with "HO") as "#Href".
    iDestruct (observe (valid_ptr this) with "Href") as "#Hvalid".
    iDestruct (observe [| aligned_ptr_ty (Tnamed stock_internal_class) this |] with "Href") as %Halign.
    iSplitR; [iExact "Hvalid"|].
    iSplitR.
    { rewrite has_type_ptr'. iFrame "Hvalid". iPureIntro.
      apply (proj2 (aligned_ptr_ty_erase_qualifiers _ _)). exact Halign. }
    iSplitR; [rewrite reference_to_erase; iExact "Href"|].
    unfold dispatch. iNext. unfold wp_mfptr.
    iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_use_scores_in_tu with "Hmod") as "#Hmethod".
    iEval (unfold denoteSymbol; cbn [stock_use_scores_ast m_body]; rewrite _at_as_Rep) in "Hmethod".
    iDestruct (method_at_ok stock_decision_tu Hmodel stock_use_scores_ast
      (_global stock_use_scores_name) with "Hmethod") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_use_scores with "[$HO $HS $HT HK]").
    iIntros (rp) "HO HS HT Hresult".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists (Vbool (andb (bool_decide (score <> 0)) stable)).
    iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hresult".
    iFrame "Hresult". iApply ("HK" with "[] HO HS HT").
    iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.
End DispatchCalls.

Section DispatchComposition.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_decision_int_post (R : Z -> mpred) (rp : ptr) : mpred :=
    (Exists value : Z, rp |-> primR Tint 1$m (Vint value) ** R value)%I.

  Lemma wp_dispatch_int_operand ρ (this : ptr) q name method
      (P : mpred) (R : Z -> mpred) K :
    _this ρ = this ->
    stock_decision_tu.(symbols) !! name = Some (Omethod method) ->
    type_of_value (Omethod method) =
      Tmember_func (Tnamed stock_internal_class)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tint []))) ->
    is_Some method.(m_body) ->
    let O := (this |-> structR stock_internal_class q$m)%I in
    (O ** P |-- wp_method stock_decision_tu method [this] (stock_decision_int_post R)) ->
    denoteModule stock_decision_tu ** O ** P **
    (Forall value ft, [| ft_nop stock_decision_tu ft |] -* R value -* K (Vint value) ft)
    |-- wp_operand stock_decision_tu ρ (stock_decision_int_call name) K.
  Proof.
    intros Hthis Hsym Hty Hbody O Hmethod.
    iIntros "(#Hmod & HO & HP & HK)".
    iApply (wp_stock_decision_int_call _ this q name method with "[$Hmod $HO HP HK]");
      [exact Hthis|exact Hsym|exact Hty|exact Hbody|].
    iIntros "HO".
    iApply (wp_method_frame with "[HK] [HO HP]"); [reflexivity| |iApply Hmethod; iFrame].
    iIntros (rp) "(%value & Hret & HR)".
    iExists value. iFrame "Hret".
    iIntros (ft Hft). iApply ("HK" with "[%] HR"); exact Hft.
  Qed.

  (** Composition at method entry points. The fallback uses the actual
      [use_scores] implementation and carries its unchanged fields into
      the selected callee. The random method obligation is for the method
      at the pinned stock symbol. *)
  Theorem wp_stock_decision_dispatch_methods (this : ptr) qs qo qv qt score stable
      random_method (Input : mpred) (Random : Z -> mpred) (Select : mpred)
      (Final : Z -> mpred) (Q : ptr -> epred) :
    stock_decision_tu.(symbols) !! stock_random_decision_name = Some (Omethod random_method) ->
    type_of_value (Omethod random_method) =
      Tmember_func (Tnamed stock_internal_class)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tint []))) ->
    is_Some random_method.(m_body) ->
    let O := (this |-> structR stock_internal_class qs$m)%I in
    let S := stock_score_optionR this qo qv score in
    let T := dispatch_stableR this qt stable in
    let use_scores := andb (bool_decide (score <> 0)) stable in
    (O ** Input |-- wp_method stock_decision_tu random_method [this] (stock_decision_int_post Random)) ->
    (forall value, value <> 0 -> Random value |-- Final value) ->
    (Random 0 |-- O ** S ** T ** Select) ->
    (use_scores = true ->
      O ** S ** T ** Select |-- wp_method stock_decision_tu stock_score_selector_ast
        [this] (stock_decision_int_post Final)) ->
    (use_scores = false ->
      O ** S ** T ** Select |-- wp_method stock_decision_tu stock_selector_ast
        [this] (stock_decision_int_post Final)) ->
    denoteModule stock_decision_tu ** O ** Input **
    (Forall (rp : ptr) value, Final value -* rp |-> primR Tint 1$m (Vint value) -* Q rp)
    |-- wp_method stock_decision_tu stock_decision_dispatch_ast [this] Q.
  Proof.
    intros Hrand_sym Hrand_ty Hrand_body O S T use_scores
      Hrandom Hnonzero Hzero Hscores Hqueue.
    iIntros "(#Hmod & HO & HP & HQ)".
    let M := constr:(denoteModule stock_decision_tu) in
    iApply (wp_stock_decision_dispatch this (M ** O ** Input)%I
      (fun value => (M ** Random value)%I)
      (fun use => (M ** [| use_scores = use |] ** O ** S ** T ** Select)%I) Final Q
      with "[$Hmod $HO $HP $HQ]").
    - intros ρ K Hthis. iIntros "((#Hmod & HO & HP) & HK)".
      unfold stock_random_decision_call.
      iApply (wp_dispatch_int_operand _ this qs stock_random_decision_name random_method
        Input Random with "[$Hmod $HO $HP HK]");
        [exact Hthis|exact Hrand_sym|exact Hrand_ty|exact Hrand_body|exact Hrandom|].
      iIntros (value ft Hft) "Hrandom".
      iApply ("HK" with "[%] [$Hmod $Hrandom]"); exact Hft.
    - intros value Hvalue. iIntros "(_ & HR)". iApply (Hnonzero with "HR"); exact Hvalue.
    - intros ρ K Hthis. iIntros "((#Hmod & HR) & HK)".
      iDestruct (Hzero with "HR") as "(HO & HS & HT & Hselect)".
      iApply (wp_stock_choose_scores_call with "[$Hmod $HO $HS $HT Hselect HK]"); [exact Hthis|].
      iIntros (ft Hft) "HO HS HT".
      iApply ("HK" with "[%] [HO HS HT Hselect]"); [exact Hft|].
      iFrame "#∗". done.
    - intros ρ K Hthis. iIntros "((#Hmod & %Htaken & HO & HS & HT & Hselect) & HK)".
      unfold stock_evsids_selector_call.
      iApply (wp_dispatch_int_operand _ this qs stock_evsids_selector_name stock_score_selector_ast
        (S ** T ** Select)%I Final with "[$Hmod $HO $HS $HT $Hselect $HK]");
        [exact Hthis|exact stock_score_selector_in_tu|reflexivity|eexists; reflexivity|].
      exact (Hscores Htaken).
    - intros ρ K Hthis. iIntros "((#Hmod & %Hskip & HO & HS & HT & Hselect) & HK)".
      unfold stock_queue_decision_call.
      iApply (wp_dispatch_int_operand _ this qs stock_selector_name stock_selector_ast
        (S ** T ** Select)%I Final with "[$Hmod $HO $HS $HT $Hselect $HK]");
        [exact Hthis|exact stock_selector_in_tu|reflexivity|eexists; reflexivity|].
      exact (Hqueue Hskip).
  Qed.
End DispatchComposition.

Local Definition stock_random_options_class : globname := "CaDiCaL::Options"%cpp_name.
Local Definition stock_random_opts :=
  Emember true stock_decision_this (field_name.Id "opts") false (Tnamed stock_random_options_class).
Definition stock_random_option_off (field : ident) :=
  Eunop Unot (Ecast Cint2bool
    (Ecast Cl2r (Emember false stock_random_opts (field_name.Id field) false Tint))) Tbool.
Local Definition stock_random_early_exit (cond : Expr) :=
  Sif None None cond (Sreturn (Some (Eint 0 Tint))) Sskip.
Local Definition stock_random_disabled := stock_random_early_exit (stock_random_option_off "randec").

Local Definition stock_random_stable :=
  Ecast Cl2r (Emember true stock_decision_this (field_name.Id "stable") false Tbool).
Local Definition stock_random_mode_off (stable_mode : bool) :=
  Eseqand (if stable_mode then stock_random_stable else Eunop Unot stock_random_stable Tbool)
    (stock_random_option_off (if stable_mode then "randecstable"%pstring else "randecfocused"%pstring)).
Local Definition stock_random_mode_exit stable_mode :=
  stock_random_early_exit (stock_random_mode_off stable_mode).

Local Definition stock_random_decision_rest : list Stmt :=
  match stock_decision_tu.(symbols) !! stock_random_decision_name with
  | Some (Omethod method) =>
    match method.(m_body) with
    | Some (UserDefined (Sseq (_ :: _ :: _ :: _ :: rest))) => rest
    | _ => []
    end
  | _ => []
  end.
Definition stock_random_decision_ast : Method :=
  Build_Method Tint stock_internal_class QM [] CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq (release_assert :: stock_random_disabled ::
      stock_random_mode_exit true :: stock_random_mode_exit false :: stock_random_decision_rest)))).

Lemma stock_random_decision_in_tu :
  stock_decision_tu.(symbols) !! stock_random_decision_name = Some (Omethod stock_random_decision_ast).
Proof. vm_compute. reflexivity. Qed.

Section RandomDisabled.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Definition stock_random_opts_address (this : ptr) :=
    this ,, @o_field σ (Field stock_internal_class (field_name.Id "opts")).
  Definition stock_random_flagR (this : ptr) qo qf (field : ident) flag : mpred :=
    (stock_random_opts_address this |-> structR stock_random_options_class qo$m **
     stock_random_opts_address this ,,
       @o_field σ (Field stock_random_options_class (field_name.Id field)) |->
       primR Tint qf$m (Vint flag))%I.

  Lemma wp_stock_random_option_off ρ (this : ptr) qs qo qf field flag K :
    _this ρ = this ->
    let O := (this |-> structR stock_internal_class qs$m)%I in
    let F := stock_random_flagR this qo qf field flag in
    O ** F ** (O -* F -* K (Vbool (Z.eqb flag 0)) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ (stock_random_option_off field) K.
  Proof.
    intros Hthis O F. iIntros "(HO & [Hopts Hflag] & HK)".
    unfold stock_random_option_off, stock_random_opts, stock_decision_this.
    iApply wp_operand_unop. iApply wp_operand_cast_int2bool.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_member; [reflexivity|]. cbn [read_arrow].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_internal_class this qs false
      with "[$HO Hopts Hflag HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers].
    iDestruct (structR_reference_to with "Hopts") as "#Hoptsref".
    iSplitR; [iExact "Hoptsref"|]. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tint _) with "Hflag") as "#Hflagref".
    iSplitR; [iExact "Hflagref"|].
    iExists (Vint flag). iSplit.
    - iExists (cQp.mk false qf). iFrame "Hflag".
    - iExists (Vbool (Z.eqb flag 0)). iSplitR.
      + iPureIntro.
        replace (Z.eqb flag 0) with (negb (bool_decide (flag <> 0))).
        * apply eval_not_bool.
        * destruct (Z.eqb_spec flag 0); [rewrite bool_decide_false|rewrite bool_decide_true]; intuition.
      + iApply ("HK" with "HO [$Hopts $Hflag]").
  Qed.

  (** With random decisions disabled, the stock method returns zero before
      reading the mode, limits, assignments, or random generator state. *)
  Theorem wp_stock_random_decision_disabled (this : ptr) qs qo qf (Q : ptr -> epred) :
    let O := (this |-> structR stock_internal_class qs$m)%I in
    let F := stock_random_flagR this qo qf "randec" 0 in
    O ** F ** (Forall (rp : ptr), O -* F -* rp |-> primR Tint 1$m (Vint 0) -* Q rp)
    |-- wp_method stock_decision_tu stock_random_decision_ast [this] Q.
  Proof.
    intros O F.
    set (P := (O ** F ** (Forall (rp : ptr), O -* F -* rp |-> primR Tint 1$m (Vint 0) -* Q rp))%I).
    iIntros "HP". iApply wp_method_intro.
    unfold stock_random_decision_ast. cbn [m_body m_params bind_vars]. iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [HP]"); [iIntros (rt); iApply Kmeth_to_Kcleanup|].
    iApply wp_stock_release_assert.
    unfold stock_random_disabled, stock_random_early_exit.
    iApply (wp_block_if stock_decision_tu _ _ _ _ _ _ true P P);
      [| |discriminate|iExact "HP"].
    - intros K. iIntros "((HO & HF & HQ) & HK)".
      iApply (wp_stock_random_option_off with "[$HO $HF HQ HK]"); [reflexivity|].
      iIntros "HO HF". iApply ("HK" with "[] [$HO $HF $HQ]").
      iPureIntro. apply ft_nop_id.
    - intros _. iIntros "(HO & HF & HQ)".
      iApply wp_return. cbn [get_return_type Kseq].
      iIntros (rp).
      iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
      iApply (wp_op_int _ _ 0); [exact int_bound_0|].
      iIntros "Hresult". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hresult".
      iApply (ft_nop_id stock_decision_tu). iNext.
      rewrite /Kseq /Kseq_inner /=.
      iApply Kmeth_val_ret. iApply ("HQ" with "HO HF Hresult").
  Qed.
  Local Lemma wp_stock_random_mode_off ρ (this : ptr) qs qo qf qt (mode stable : bool) flag K :
    _this ρ = this ->
    let O := (this |-> structR stock_internal_class qs$m)%I in
    let F := stock_random_flagR this qo qf (if mode then "randecstable"%pstring else "randecfocused"%pstring) flag in
    let T := dispatch_stableR this qt stable in
    O ** F ** T **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* O -* F -* T -*
      K (Vbool (andb (Bool.eqb mode stable) (Z.eqb flag 0))) ft)
    |-- wp_operand stock_decision_tu ρ (stock_random_mode_off mode) K.
  Proof.
    intros Hthis O F T. iIntros "(HO & HF & HT & HK)".
    unfold stock_random_mode_off. iApply wp_operand_seqand. unfold wp_test.
    iAssert (Forall b : bool,
      [| b = Bool.eqb mode stable |] -* O -* T -*
      (if b then
        wp_operand stock_decision_tu ρ
          (stock_random_option_off (if mode then "randecstable"%pstring else "randecfocused"%pstring))
          (fun v ft => match is_true v with
            | Some c => K (Vbool c) (ft >*> FreeTemps.id)%free
            | None => errors.Errors.ERROR (is_true_None v)
            end)
       else K (Vbool false) FreeTemps.id))%I with "[HF HK]" as "Hdone".
    { iIntros (b ->) "HO HT".
      destruct (Bool.eqb mode stable).
      - iApply (wp_stock_random_option_off with "[$HO $HF HT HK]"); [exact Hthis|].
        iIntros "HO HF". destruct (Z.eqb flag 0);
          simpl;
          iApply ("HK" with "[] HO HF HT"); iPureIntro; apply ft_nop_seq; apply ft_nop_id.
      - iApply ("HK" with "[] HO HF HT"). iPureIntro. apply ft_nop_id. }
    destruct mode; cbn [Bool.eqb]; unfold stock_random_stable, stock_decision_this.
    - iApply (wp_op_field_bool stock_decision_tu ρ stock_internal_class "stable" false
        this qt qs stable with "[$HT $HO Hdone]"); [exact Hthis|].
      iIntros "HT HO".
      destruct stable; simpl; [iApply ("Hdone" $! true with "[] HO HT")|iApply ("Hdone" $! false with "[] HO HT")]; done.
    - iApply wp_operand_unop.
      iApply (wp_op_field_bool stock_decision_tu ρ stock_internal_class "stable" false
        this qt qs stable with "[$HT $HO Hdone]"); [exact Hthis|].
      iIntros "HT HO". iExists (Vbool (negb stable)). iSplitR.
      + iPureIntro. apply eval_not_bool.
      + destruct stable; simpl; [iApply ("Hdone" $! false with "[] HO HT")|iApply ("Hdone" $! true with "[] HO HT")]; done.
  Qed.
  Lemma wp_stock_random_gate ρ test taken rest (P : mpred) (Q : ptr -> epred) :
    get_return_type ρ = Tint ->
    (forall K, P ** (Forall ft, [| ft_nop stock_decision_tu ft |] -* P -* K (Vbool taken) ft)
      |-- wp_operand stock_decision_tu ρ test K) ->
    P ** (P -* if taken then
      Forall (rp : ptr), rp |-> primR Tint 1$m (Vint 0) -* Q rp
      else wp_block stock_decision_tu ρ rest (Kmeth Q))%I
    |-- wp_block stock_decision_tu ρ (stock_random_early_exit test :: rest) (Kmeth Q).
  Proof.
    intros Hret Htest. unfold stock_random_early_exit.
    set (Pre := (P ** (P -* if taken then
      Forall (rp : ptr), rp |-> primR Tint 1$m (Vint 0) -* Q rp
      else wp_block stock_decision_tu ρ rest (Kmeth Q)))%I).
    iApply (wp_block_if stock_decision_tu ρ _ _ _ rest (Kmeth Q) taken Pre Pre).
    - intros K. iIntros "((HP & Hafter) & HK)".
      iApply (Htest with "[$HP Hafter HK]").
      iIntros (ft Hft) "HP". iApply ("HK" with "[%] [$HP $Hafter]"); exact Hft.
    - intros ->. iIntros "(HP & Hafter)".
      iApply wp_return. rewrite Hret. iIntros (rp).
      iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
      iApply (wp_op_int _ _ 0); [exact int_bound_0|].
      iIntros "Hresult". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hresult".
      iApply (ft_nop_id stock_decision_tu). iNext.
      rewrite /Kseq /Kseq_inner /=.
      iApply Kmeth_val_ret. iApply ("Hafter" with "HP Hresult").
    - intros ->. iApply wp_skip_seq. iIntros "(HP & Hafter)". iApply ("Hafter" with "HP").
  Qed.

  Definition stock_random_mode_enabled general stable_flag focused_flag (stable : bool) :=
    negb (Z.eqb general 0) && negb (Z.eqb (if stable then stable_flag else focused_flag) 0).

  (** The stock options reject random selection before the conflict limit and
      candidate search. Otherwise the continuation starts at the exact suffix. *)
  Theorem wp_stock_random_mode_gate (this : ptr) qs qt qg qgflag qstable qsflag qfocused qfflag
      general stable_flag focused_flag stable (Q : ptr -> epred) :
    let O := (this |-> structR stock_internal_class qs$m)%I in
    let T := dispatch_stableR this qt stable in
    let G := stock_random_flagR this qg qgflag "randec" general in
    let A := stock_random_flagR this qstable qsflag "randecstable" stable_flag in
    let B := stock_random_flagR this qfocused qfflag "randecfocused" focused_flag in
    let P := (O ** T ** G ** A ** B)%I in
    let ρ := Remp (Some this) None Tint in
    P ** (P -* if stock_random_mode_enabled general stable_flag focused_flag stable then
      wp_block stock_decision_tu ρ stock_random_decision_rest (Kmeth Q)
      else Forall (rp : ptr), rp |-> primR Tint 1$m (Vint 0) -* Q rp)%I
    |-- wp_method stock_decision_tu stock_random_decision_ast [this] Q.
  Proof.
    intros O T G A B P ρ.
    iIntros "(HP & HQ)". iApply wp_method_intro.
    unfold stock_random_decision_ast. cbn [m_body m_params bind_vars]. iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [HP HQ]"); [iIntros (rt); iApply Kmeth_to_Kcleanup|].
    iApply wp_stock_release_assert.
    unfold stock_random_disabled, stock_random_mode_exit.
    iApply (wp_stock_random_gate _ _ (Z.eqb general 0) _ P Q with "[$HP HQ]");
      [reflexivity| |].
    { intros K. unfold P. iIntros "((HO & HT & HG & HA & HB) & HK)".
      iApply (wp_stock_random_option_off with "[$HO $HG HT HA HB HK]"); [reflexivity|].
      iIntros "HO HG". iApply ("HK" with "[] [$HO $HT $HG $HA $HB]").
      iPureIntro. apply ft_nop_id. }
    iIntros "HP". unfold stock_random_mode_enabled.
    destruct (Z.eqb general 0) eqn:Hgeneral; [iApply ("HQ" with "HP")|].
    iApply (wp_stock_random_gate _ _ (andb stable (Z.eqb stable_flag 0)) _ P Q
      with "[$HP HQ]"); [reflexivity| |].
    { intros K. unfold P. iIntros "((HO & HT & HG & HA & HB) & HK)".
      destruct stable; iApply (wp_stock_random_mode_off _ this qs qstable qsflag qt true _ stable_flag
        with "[$HO $HA $HT HG HB HK]"); try reflexivity;
      iIntros (ft Hft) "HO HA HT"; iApply ("HK" with "[%] [$HO $HT $HG $HA $HB]"); exact Hft. }
    iIntros "HP".
    destruct (andb stable (Z.eqb stable_flag 0)) eqn:Hstable.
    { destruct stable; cbn in Hstable |- *; [|discriminate].
      rewrite Hstable. iApply ("HQ" with "HP"). }
    iApply (wp_stock_random_gate _ _ (andb (negb stable) (Z.eqb focused_flag 0)) _ P Q
      with "[$HP HQ]"); [reflexivity| |].
    { intros K. unfold P. iIntros "((HO & HT & HG & HA & HB) & HK)".
      destruct stable; iApply (wp_stock_random_mode_off _ this qs qfocused qfflag qt false _ focused_flag
        with "[$HO $HB $HT HG HA HK]"); try reflexivity;
      iIntros (ft Hft) "HO HB HT"; iApply ("HK" with "[%] [$HO $HT $HG $HA $HB]"); exact Hft. }
    iIntros "HP".
    assert (Hmode : andb (negb stable) (Z.eqb focused_flag 0) =
      Z.eqb (if stable then stable_flag else focused_flag) 0).
    { destruct stable; [symmetry; exact Hstable|reflexivity]. }
    rewrite Hmode.
    destruct (Z.eqb (if stable then stable_flag else focused_flag) 0);
      iApply ("HQ" with "HP").
  Qed.
End RandomDisabled.

Local Definition stock_random_stats_class : globname := "CaDiCaL::Stats"%cpp_name.
Local Definition stock_random_limit_class : globname := "CaDiCaL::Limit"%cpp_name.
Definition stock_internal_nested_long parent member (cls : globname) :=
  Ecast Cl2r (Emember false
    (Emember true stock_decision_this (field_name.Id parent) false (Tnamed cls))
    (field_name.Id member) false Tlonglong).
Local Definition stock_random_conflicts := stock_internal_nested_long "stats" "conflicts" stock_random_stats_class.
Local Definition stock_random_limit := stock_internal_nested_long "lim" "random_decision" stock_random_limit_class.
Local Definition stock_random_wait := Ebinop Blt stock_random_conflicts stock_random_limit Tbool.
Definition stock_random_decision_after_limit := tl stock_random_decision_rest.

Lemma stock_random_conflict_gate_in_tu :
  stock_random_decision_rest = stock_random_early_exit stock_random_wait :: stock_random_decision_after_limit.
Proof. vm_compute. reflexivity. Qed.

Section RandomConflictLimit.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_internal_nested_longR (this : ptr) parent member cls qobj qval value : mpred :=
    let child := this ,, @o_field σ (Field stock_internal_class (field_name.Id parent)) in
    (child |-> structR cls qobj$m **
     child ,, @o_field σ (Field cls (field_name.Id member)) |-> primR Tlonglong qval$m (Vint value))%I.

  Definition stock_random_conflictsR (this : ptr) qo qv conflicts :=
    stock_internal_nested_longR this "stats" "conflicts" stock_random_stats_class qo qv conflicts.
  Definition stock_random_limitR (this : ptr) qo qv limit :=
    stock_internal_nested_longR this "lim" "random_decision" stock_random_limit_class qo qv limit.

  Lemma wp_stock_internal_nested_long ρ (this : ptr) qs parent member cls qo qv value K :
    _this ρ = this ->
    let O := (this |-> structR stock_internal_class qs$m)%I in
    let F := stock_internal_nested_longR this parent member cls qo qv value in
    O ** F ** (O -* F -* K (Vint value) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ (stock_internal_nested_long parent member cls) K.
  Proof.
    intros Hthis O F. iIntros "(HO & [Hchild Hfield] & HK)".
    unfold stock_internal_nested_long, stock_decision_this.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_member; [reflexivity|]. cbn [read_arrow].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_internal_class this qs false
      with "[$HO Hchild Hfield HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers].
    iDestruct (structR_reference_to with "Hchild") as "#Hchildref".
    iSplitR; [iExact "Hchildref"|]. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tlonglong _) with "Hfield") as "#Hfieldref".
    iSplitR; [iExact "Hfieldref"|].
    iExists (Vint value). iSplit.
    - iExists (cQp.mk false qv). iFrame "Hfield".
    - iApply ("HK" with "HO [$Hchild $Hfield]").
  Qed.

  Theorem wp_stock_random_conflict_gate ρ (this : ptr) qs qstats qc qlim ql conflicts limit (Q : ptr -> epred) :
    _this ρ = this -> get_return_type ρ = Tint ->
    -9223372036854775808 <= conflicts <= 9223372036854775807 ->
    -9223372036854775808 <= limit <= 9223372036854775807 ->
    let O := (this |-> structR stock_internal_class qs$m)%I in
    let C := stock_random_conflictsR this qstats qc conflicts in
    let L := stock_random_limitR this qlim ql limit in
    let P := (O ** C ** L)%I in
    P ** (P -* if Z.ltb conflicts limit then
      Forall (rp : ptr), rp |-> primR Tint 1$m (Vint 0) -* Q rp
      else wp_block stock_decision_tu ρ stock_random_decision_after_limit (Kmeth Q))%I
    |-- wp_block stock_decision_tu ρ stock_random_decision_rest (Kmeth Q).
  Proof.
    intros Hthis Hret Hc Hl O C L P. rewrite stock_random_conflict_gate_in_tu.
    apply wp_stock_random_gate; [exact Hret|].
    intros K. unfold P. iIntros "((HO & HC & HL) & HK)".
    assert (Hop : eval_binop_pure stock_decision_tu Blt Tlonglong Tlonglong Tbool
      (Vint conflicts) (Vint limit) (Vbool (Z.ltb conflicts limit))).
    { replace (Z.ltb conflicts limit) with (bool_decide (conflicts < limit)).
      - eapply eval_lt; [typeclasses eauto|constructor|apply stock_longlong_type; exact Hc|apply stock_longlong_type; exact Hl].
      - destruct (Z.ltb_spec conflicts limit); [apply bool_decide_true|apply bool_decide_false]; lia. }
    unfold stock_random_wait. iApply wp_operand_binop; [reflexivity|].
    iApply eval2_intro. iSplit.
    - iApply (wp_stock_internal_nested_long with "[$HO $HC HL HK]"); [exact Hthis|].
      iIntros "HO HC".
      iApply (wp_stock_internal_nested_long with "[$HO $HL HC HK]"); [exact Hthis|].
      iIntros "HO HL".
      iExists (Vbool (Z.ltb conflicts limit)). iSplitR.
      + iSplitR; [iLeft; iPureIntro; exact Hop|done].
      + iApply ("HK" with "[] [$HO $HC $HL]"). iPureIntro. apply ft_nop_seq; apply ft_nop_id.
    - iApply (wp_stock_internal_nested_long with "[$HO $HL HC HK]"); [exact Hthis|].
      iIntros "HO HL".
      iApply (wp_stock_internal_nested_long with "[$HO $HC HL HK]"); [exact Hthis|].
      iIntros "HO HC".
      iExists (Vbool (Z.ltb conflicts limit)). iSplitR.
      + iSplitR; [iLeft; iPureIntro; exact Hop|done].
      + iApply ("HK" with "[] [$HO $HC $HL]"). iPureIntro. apply ft_nop_seq; apply ft_nop_id.
  Qed.
  (** The mode and conflict gates compose before the call to satisfied().
      Both early-return paths preserve the input fields. *)
  Theorem wp_stock_random_options_and_limit (this : ptr)
      qs qt qg qgflag qstable qsflag qfocused qfflag qstats qc qlim ql
      general stable_flag focused_flag stable conflicts limit (Q : ptr -> epred) :
    -9223372036854775808 <= conflicts <= 9223372036854775807 ->
    -9223372036854775808 <= limit <= 9223372036854775807 ->
    let ρ := Remp (Some this) None Tint in
    let O := (this |-> structR stock_internal_class qs$m)%I in
    let T := dispatch_stableR this qt stable in
    let G := stock_random_flagR this qg qgflag "randec" general in
    let A := stock_random_flagR this qstable qsflag "randecstable" stable_flag in
    let B := stock_random_flagR this qfocused qfflag "randecfocused" focused_flag in
    let C := stock_random_conflictsR this qstats qc conflicts in
    let L := stock_random_limitR this qlim ql limit in
    let P := (O ** T ** G ** A ** B ** C ** L)%I in
    P ** (P -* if stock_random_mode_enabled general stable_flag focused_flag stable && negb (Z.ltb conflicts limit) then
      wp_block stock_decision_tu ρ stock_random_decision_after_limit (Kmeth Q)
      else Forall (rp : ptr), rp |-> primR Tint 1$m (Vint 0) -* Q rp)%I
    |-- wp_method stock_decision_tu stock_random_decision_ast [this] Q.
  Proof.
    intros Hconflicts Hlimit ρ O T G A B C L P. unfold P.
    iIntros "((HO & HT & HG & HA & HB & HC & HL) & HQ)".
    iApply (wp_stock_random_mode_gate this qs qt qg qgflag qstable qsflag qfocused qfflag
      general stable_flag focused_flag stable Q with "[$HO $HT $HG $HA $HB HC HL HQ]").
    iIntros "(HO & HT & HG & HA & HB)".
    destruct (stock_random_mode_enabled general stable_flag focused_flag stable);
      [|iApply ("HQ" with "[$HO $HT $HG $HA $HB $HC $HL]")].
    iApply (wp_stock_random_conflict_gate ρ this qs qstats qc qlim ql conflicts limit Q
      with "[$HO $HC $HL HT HG HA HB HQ]");
      [reflexivity|reflexivity|exact Hconflicts|exact Hlimit|].
    iIntros "(HO & HC & HL)".
    destruct (Z.ltb conflicts limit); iApply ("HQ" with "[$HO $HT $HG $HA $HB $HC $HL]").
  Qed.
End RandomConflictLimit.

Section DispatchWithoutRandom.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_decision_dispatch_without_random (this : ptr) qs qo qv qt qr qflag score stable
      (Select : mpred) (Final : Z -> mpred) (Q : ptr -> epred) :
    let O := (this |-> structR stock_internal_class qs$m)%I in
    let S := stock_score_optionR this qo qv score in
    let T := dispatch_stableR this qt stable in
    let F := stock_random_flagR this qr qflag "randec" 0 in
    let use_scores := andb (bool_decide (score <> 0)) stable in
    (use_scores = true ->
      O ** S ** T ** F ** Select |-- wp_method stock_decision_tu stock_score_selector_ast
        [this] (stock_decision_int_post Final)) ->
    (use_scores = false ->
      O ** S ** T ** F ** Select |-- wp_method stock_decision_tu stock_selector_ast
        [this] (stock_decision_int_post Final)) ->
    denoteModule stock_decision_tu ** O ** S ** T ** F ** Select **
    (Forall (rp : ptr) value, Final value -* rp |-> primR Tint 1$m (Vint value) -* Q rp)
    |-- wp_method stock_decision_tu stock_decision_dispatch_ast [this] Q.
  Proof.
    intros O S T F use_scores Hscores Hqueue.
    set (After := fun value => ([| value = 0 |] ** O ** S ** T ** F ** Select)%I).
    iIntros "(#Hmod & HO & HS & HT & HF & Hselect & HQ)".
    iApply (wp_stock_decision_dispatch_methods this qs qo qv qt score stable stock_random_decision_ast
      (S ** T ** F ** Select)%I After (F ** Select)%I Final Q with "[$Hmod $HO $HS $HT $HF $Hselect $HQ]");
      [exact stock_random_decision_in_tu|reflexivity|eexists; reflexivity| | | |exact Hscores|exact Hqueue].
    - iIntros "(HO & HS & HT & HF & Hselect)".
      iApply (wp_stock_random_decision_disabled with "[$HO $HF HS HT Hselect]").
      iIntros (rp) "HO HF Hret". iExists 0. unfold After. iFrame. done.
    - intros value Hnonzero. iIntros "(%Hzero & _)". contradiction.
    - iIntros "(_ & $ & $ & $ & $ & $)".
  Qed.
End DispatchWithoutRandom.
