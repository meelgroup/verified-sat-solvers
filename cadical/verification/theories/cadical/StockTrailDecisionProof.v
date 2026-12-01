From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From CaDiCaLVerif.ast Require Import cadical_stock_queue_caller_cpp.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockQueueCallerProof
  StockQueueSearchProof StockScoreSelectorProof StockScoreHeapProof StockDecideCallProof
  StockLevelMoveProof StockControlVectorProof StockControlPushProof StockSplitCleanupProof
  StockControlConstructProof StockControlAnnotationProof StockControlAppendProof
  StockPhaseChoiceProof.

Open Scope Z_scope.

Definition stock_propagation_tu := cadical_stock_queue_caller_cpp.Propagation.source.
Definition stock_external_tu := cadical_stock_queue_caller_cpp.External.source.

Local Definition stock_method_statements (tu : translation_unit) (name : obj_name) :=
  match tu.(symbols) !! name with
  | Some (Omethod method) =>
    match method.(m_body) with
    | Some (UserDefined (Sseq body)) => body
    | _ => []
    end
  | _ => []
  end.

Definition stock_ask_decision_name : obj_name := "CaDiCaL::Internal::ask_decision()"%cpp_name.
Definition stock_notify_decision_name : obj_name := "CaDiCaL::Internal::notify_decision()"%cpp_name.
Definition stock_external_flag field :=
  Ecast Cl2r (Emember true stock_decision_this (field_name.Id field) false Tbool).
Definition stock_external_disabled :=
  Eseqor (Eseqor (Eunop Unot (stock_external_flag "external_prop") Tbool)
    (stock_external_flag "external_prop_is_lazy")) (stock_external_flag "private_steps").

Definition stock_external_quick_return ret :=
  Sif None None stock_external_disabled (Sreturn ret) Sskip.

Definition stock_external_method name ty ret : Method :=
  Build_Method ty stock_internal_class QM [] CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq (stock_external_quick_return ret ::
      tl (stock_method_statements stock_external_tu name))))).

Definition stock_ask_decision_ast :=
  stock_external_method stock_ask_decision_name Tint (Some (Eint 0 Tint)).
Definition stock_notify_decision_ast :=
  stock_external_method stock_notify_decision_name Tvoid None.

Lemma stock_ask_decision_in_tu :
  stock_external_tu.(symbols) !! stock_ask_decision_name = Some (Omethod stock_ask_decision_ast).
Proof. vm_compute. reflexivity. Qed.

Lemma stock_notify_decision_in_tu :
  stock_external_tu.(symbols) !! stock_notify_decision_name = Some (Omethod stock_notify_decision_ast).
Proof. vm_compute. reflexivity. Qed.

Section NoExternalPropagation.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_external_disabledR (this : ptr) q :=
    (this ,, _field (Field stock_internal_class (field_name.Id "external_prop"))
      |-> primR Tbool q$m (Vbool false))%I.

  Local Lemma wp_stock_external_disabled ρ (this : ptr) qo qf K :
    _this ρ = this ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let F := stock_external_disabledR this qf in
    O ** F ** (O -* F -* K (Vbool true) FreeTemps.id)
    |-- wp_operand stock_external_tu ρ stock_external_disabled K.
  Proof.
    intros Hthis O F. iIntros "(HO & HF & HK)".
    unfold stock_external_disabled, stock_external_flag, stock_decision_this.
    do 2 iApply wp_operand_seqor. iApply wp_operand_unop.
    iApply (wp_op_field_bool stock_external_tu ρ stock_internal_class "external_prop" false
      with "[$HF $HO HK]"); [exact Hthis|].
    iIntros "HF HO". iExists (Vbool true).
    iSplitR; [iPureIntro; apply eval_not_bool|].
    iApply ("HK" with "HO HF").
  Qed.

  Local Lemma wp_stock_external_quick_return ρ (this : ptr) qo qf ret rest (P : mpred) (K : Kpred) :
    _this ρ = this ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let F := stock_external_disabledR this qf in
    (O ** F ** P |-- wp stock_external_tu ρ (Sreturn ret)
       (Kseq (wp_block stock_external_tu ρ rest) K)) ->
    O ** F ** P |-- wp_block stock_external_tu ρ (stock_external_quick_return ret :: rest) K.
  Proof.
    intros Hthis O F Hret. unfold stock_external_quick_return.
    apply (wp_block_if stock_external_tu ρ stock_external_disabled (Sreturn ret) Sskip
      rest K true (O ** F ** P)%I (O ** F ** P)%I).
    - intros K_e. iIntros "((HO & HF & HP) & HK)".
      iApply (wp_stock_external_disabled with "[$HO $HF HP HK]"); [exact Hthis|].
      iIntros "HO HF". iApply ("HK" with "[] [$HO $HF $HP]"). iPureIntro. apply ft_nop_id.
    - intros _. exact Hret.
    - discriminate.
  Qed.
  Theorem wp_stock_ask_decision_disabled (this : ptr) qo qf (Q : ptr -> epred) :
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let F := stock_external_disabledR this qf in
    O ** F ** (Forall rp : ptr, O -* F -* rp |-> primR Tint 1$m (Vint 0) -* Q rp)
    |-- wp_method stock_external_tu stock_ask_decision_ast [this] Q.
  Proof.
    intros O F. iIntros "HP". iApply wp_method_intro.
    unfold stock_ask_decision_ast, stock_external_method. cbn. iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [HP]"); [iIntros (rt); iApply Kmeth_to_Kcleanup|].
    iApply (wp_stock_external_quick_return _ this qo qf _ _ _ _ with "HP"); [reflexivity|].
    iIntros "(HO & HF & HQ)".
    iApply wp_return. simpl. iIntros (rp).
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    iApply (wp_op_int _ _ 0); [exact int_bound_0|].
    iIntros "Hret". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hret".
    iApply (ft_nop_id stock_external_tu). iNext. cbn [Kseq Kseq_inner].
    iApply Kmeth_val_ret. iApply ("HQ" with "HO HF Hret").
  Qed.

  Theorem wp_stock_notify_decision_disabled (this : ptr) qo qf (Q : ptr -> epred) :
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let F := stock_external_disabledR this qf in
    O ** F ** (Forall rp : ptr, O -* F -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_external_tu stock_notify_decision_ast [this] Q.
  Proof.
    intros O F. iIntros "HP". iApply wp_method_intro.
    unfold stock_notify_decision_ast, stock_external_method. cbn. iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [HP]"); [iIntros (rt); iApply Kmeth_to_Kcleanup|].
    iApply (wp_stock_external_quick_return _ this qo qf _ _ _ _ with "HP"); [reflexivity|].
    iIntros "(HO & HF & HQ)".
    iApply wp_return_void; [reflexivity|].
    iNext. cbn [Kseq Kseq_inner]. iApply (Kmeth_void_ret Q (O ** F)%I).
    iFrame "HO HF". iIntros (rp) "[HO HF] Hret". iApply ("HQ" with "HO HF Hret").
  Qed.
End NoExternalPropagation.

Definition stock_new_trail_level_name : obj_name := "CaDiCaL::Internal::new_trail_level(int)"%cpp_name.
Definition stock_search_assume_name : obj_name := "CaDiCaL::Internal::search_assume_decision(int)"%cpp_name.
Definition stock_clause_ptr := Tptr (Tnamed "CaDiCaL::Clause"%cpp_name).
Definition stock_search_assign_name : obj_name :=
  "CaDiCaL::Internal::search_assign(int, CaDiCaL::Clause *)"%cpp_name.
Definition stock_decision_reason_name : obj_name := "CaDiCaL::Internal::decision_reason"%cpp_name.
Definition stock_read_local_int local := Ecast Cl2r (Evar local Tint).
Definition stock_trail_void_call name types args :=
  Sexpr (Emember_call true
    (inl (name, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid types)))
    stock_decision_this args).
Definition stock_assign_selected := stock_trail_void_call stock_search_assume_name [Tint]
  [stock_read_local_int "decision"].

Lemma stock_assign_selected_in_tu :
  nth_error (rev stock_decide_ordinary_branch) 0 = Some stock_assign_selected.
Proof. vm_compute. reflexivity. Qed.

Definition stock_trail_level_inc :=
  Sexpr (Epostinc (Emember true stock_decision_this (field_name.Id "level") false Tint) Tint).
Definition stock_control_push :=
  default Sskip (nth_error (stock_method_statements stock_decision_tu stock_new_trail_level_name) 1).
Definition stock_new_trail_level_ast : Method :=
  Build_Method Tvoid stock_internal_class QM [("lit"%pstring, Tint)] CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq [stock_trail_level_inc; stock_control_push]))).

Lemma stock_new_trail_level_in_tu :
  stock_decision_tu.(symbols) !! stock_new_trail_level_name = Some (Omethod stock_new_trail_level_ast).
Proof. vm_compute. reflexivity. Qed.

Definition stock_assume_mode :=
  default Sskip (hd_error (stock_method_statements stock_propagation_tu stock_search_assume_name)).
Definition stock_assume_new_level :=
  stock_trail_void_call stock_new_trail_level_name [Tint] [stock_read_local_int "lit"].
Definition stock_assume_notify := stock_trail_void_call stock_notify_decision_name [] [].
Definition stock_assume_assign :=
  stock_trail_void_call stock_search_assign_name [Tint; stock_clause_ptr]
    [stock_read_local_int "lit"; Ecast Cl2r (Eglobal stock_decision_reason_name stock_clause_ptr)].
Definition stock_assign_body := stock_method_statements stock_propagation_tu stock_search_assign_name.
Definition stock_search_assign_ast : Method :=
  Build_Method Tvoid stock_internal_class QM
    [("lit"%pstring, Tint); ("reason"%pstring, stock_clause_ptr)]
    CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq stock_assign_body))).

Lemma stock_search_assign_in_tu :
  stock_propagation_tu.(symbols) !! stock_search_assign_name = Some (Omethod stock_search_assign_ast).
Proof. vm_compute. reflexivity. Qed.

Definition stock_search_assume_ast : Method :=
  Build_Method Tvoid stock_internal_class QM [("lit"%pstring, Tint)] CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq [stock_assume_mode; Sskip; release_assert;
      stock_assume_new_level; stock_assume_notify; stock_evsids_release_log; stock_assume_assign]))).

Lemma stock_search_assume_in_tu :
  stock_propagation_tu.(symbols) !! stock_search_assume_name = Some (Omethod stock_search_assume_ast).
Proof. vm_compute. reflexivity. Qed.

Section TrailLevel.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_trail_levelR (this : ptr) level :=
    (this ,, _field (Field stock_internal_class (field_name.Id "level"))
      |-> primR Tint 1$m (Vint level))%I.

  Local Lemma stock_trail_conv_int level :
    int_bound level -> conv_int stock_decision_tu Tint Tint (Vint level) (Vint level).
  Proof.
    intros H. apply int_bound_has_type in H.
    change (has_type_prop (Vint level) Tint /\ (has_type_prop (Vint level) Tint /\ Vint level = Vint level)).
    auto.
  Qed.

  Lemma wp_stock_trail_level_inc ρ (this : ptr) qo level (K : Kpred) :
    _this ρ = this -> 0 <= level < 2147483647 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    O ** stock_trail_levelR this level **
      (O -* stock_trail_levelR this (level + 1) -* K Normal)
    |-- wp stock_decision_tu ρ stock_trail_level_inc K.
  Proof.
    intros Hthis Hlevel O. iIntros "(HO & HL & HK)".
    unfold stock_trail_level_inc. iApply wp_expr. iNext.
    unfold wp_discard, stock_decision_this. cbn [valcat_of is_bf_glvalue].
    iApply wp_operand_postinc. unfold post_op.
    iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_internal_class this qo false
      with "[$HO HL HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tint _) with "HL") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vint level), (Vint (level + 1)). iSplit.
    - iSplit; [|done]. unfold inc_dec_op. cbn [type_of erase_qualifiers is_arithmetic promote_integral].
      iExists (Vint level), (Vint (level + 1)). iSplit.
      { iPureIntro. apply stock_trail_conv_int. unfold int_bound. lia. }
      iSplit.
      { iLeft. iPureIntro. eapply eval_add; try reflexivity; apply int_bound_has_type; unfold int_bound; lia. }
      iPureIntro. apply stock_trail_conv_int. unfold int_bound. lia.
    - iFrame "HL". iIntros "HL". iApply (ft_nop_id stock_decision_tu).
      iApply ("HK" with "HO HL").
  Qed.
  Theorem wp_stock_new_trail_level (this plit : ptr) qo level literal
      (Before After : mpred) (Q : ptr -> epred) :
    0 <= level < 2147483647 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let L := stock_trail_levelR this (level + 1) in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    (forall ρ (K : Kpred), _this ρ = this -> _local ρ "lit" = plit ->
      O ** L ** I ** Before ** (O -* L -* I -* After -* K Normal)
      |-- wp stock_decision_tu ρ stock_control_push K) ->
    O ** stock_trail_levelR this level ** I ** Before **
    (Forall rp : ptr, O -* L -* I -* After -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_decision_tu stock_new_trail_level_ast [this; plit] Q.
  Proof.
    intros Hlevel O L I Hpush. iIntros "(HO & HL & HI & HB & HQ)".
    iApply wp_method_intro. unfold stock_new_trail_level_ast. cbn. iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [HO HL HI HB HQ]"); [iIntros (rt); iApply Kmeth_to_Kcleanup|].
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro.
    iApply (wp_stock_trail_level_inc with "[$HO $HL HI HB HQ]"); [reflexivity|exact Hlevel|].
    iIntros "HO HL". cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono.
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro.
    iApply (Hpush with "[$HO $HL $HI $HB HQ]"); [reflexivity|reflexivity|].
    iIntros "HO HL HI HA". cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono.
    iApply wp_block_nil. iApply (Kmeth_void_normal Q (O ** L ** I ** After)%I).
    iFrame "HO HL HI HA". iIntros (rp) "(HO & HL & HI & HA) HR".
    iApply ("HQ" with "HO HL HI HA HR").
  Qed.
End TrailLevel.

Section AssumeDecision.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_decision_reasonR q (reason : ptr) :=
    (_global stock_decision_reason_name |-> primR stock_clause_ptr q$m (Vptr reason))%I.

  Lemma wp_stock_decision_reason ρ q (reason : ptr) K :
    stock_decision_reasonR q reason ** (stock_decision_reasonR q reason -* K (Vptr reason) FreeTemps.id)
    |-- wp_operand stock_propagation_tu ρ
      (Ecast Cl2r (Eglobal stock_decision_reason_name stock_clause_ptr)) K.
  Proof.
    unfold stock_decision_reasonR. iIntros "[HR HK]".
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_global. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to stock_clause_ptr _) with "HR") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vptr reason). iSplit.
    - iExists (cQp.mk false q). iFrame "HR".
    - iApply ("HK" with "HR").
  Qed.

  Local Lemma wp_stock_propagation_log ρ (K : Kpred) :
    K Normal |-- wp stock_propagation_tu ρ stock_evsids_release_log K.
  Proof.
    iIntros "HK". unfold stock_evsids_release_log. iApply wp_do_unroll.
    unfold do_unroll. iApply wp_seq. iApply wp_block_nil.
    unfold wp_test. iApply wp_operand_cast_int2bool.
    iApply (wp_op_int _ _ 0); [exact int_bound_0|].
    iApply (ft_nop_id stock_propagation_tu). iExact "HK".
  Qed.

  Local Lemma wp_stock_propagation_cons ρ expr rest (K : Kpred) (P R : mpred) :
    (forall (K_stmt : Kpred), P ** (R -* K_stmt Normal) |-- wp stock_propagation_tu ρ (Sexpr expr) K_stmt) ->
    P ** (R -* wp_block stock_propagation_tu ρ rest K)
    |-- wp_block stock_propagation_tu ρ (Sexpr expr :: rest) K.
  Proof.
    intros Hstmt. iIntros "[HP HK]".
    rewrite (wp_block_unfold stock_propagation_tu ρ (Sexpr expr :: rest) K).
    iModIntro. iNext. iModIntro. iApply (Hstmt with "[$HP HK]").
    iIntros "HR". cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono.
    iApply ("HK" with "HR").
  Qed.

  (** The actual decision path, with a separate proof obligation for each
      call. The local literal is available at every call, including the
      final assignment with the global decision reason. *)
  Theorem wp_stock_search_assume_decision (this plit : ptr) literal
      (Before Checked Opened Notified After : mpred) (Q : ptr -> epred) :
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    (forall ρ (K : Kpred), _this ρ = this -> _local ρ "lit" = plit ->
      I ** Before ** (I -* Checked -* K Normal)
      |-- wp stock_propagation_tu ρ stock_assume_mode K) ->
    (forall ρ (K : Kpred), _this ρ = this -> _local ρ "lit" = plit ->
      I ** Checked ** (I -* Opened -* K Normal)
      |-- wp stock_propagation_tu ρ stock_assume_new_level K) ->
    (forall ρ (K : Kpred), _this ρ = this -> _local ρ "lit" = plit ->
      I ** Opened ** (I -* Notified -* K Normal)
      |-- wp stock_propagation_tu ρ stock_assume_notify K) ->
    (forall ρ (K : Kpred), _this ρ = this -> _local ρ "lit" = plit ->
      I ** Notified ** (I -* After -* K Normal)
      |-- wp stock_propagation_tu ρ stock_assume_assign K) ->
    I ** Before ** (Forall rp : ptr, I -* After -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_propagation_tu stock_search_assume_ast [this; plit] Q.
  Proof.
    intros I Hmode Hlevel Hnotify Hassign. iIntros "(HI & HB & HQ)".
    iApply wp_method_intro. unfold stock_search_assume_ast. cbn. iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [HI HB HQ]"); [iIntros (rt); iApply Kmeth_to_Kcleanup|].
    iApply (wp_stock_propagation_cons _ _ _ _ (I ** Before)%I (I ** Checked)%I with "[$HI $HB HQ]").
    { intros K. iIntros "((HI & HB) & HK)". iApply (Hmode with "[$HI $HB HK]"); [reflexivity|reflexivity|].
      iIntros "HI HC". iApply ("HK" with "[$HI $HC]"). }
    iIntros "[HI HC]". rewrite wp_block_unfold. iModIntro. iNext. iModIntro.
    iApply wp_skip_seq. iApply wp_block_fupd_mono. iApply wp_stock_release_assert.
    iApply (wp_stock_propagation_cons _ _ _ _ (I ** Checked)%I (I ** Opened)%I with "[$HI $HC HQ]").
    { intros K. iIntros "((HI & HC) & HK)". iApply (Hlevel with "[$HI $HC HK]"); [reflexivity|reflexivity|].
      iIntros "HI HL". iApply ("HK" with "[$HI $HL]"). }
    iIntros "[HI HL]".
    iApply (wp_stock_propagation_cons _ _ _ _ (I ** Opened)%I (I ** Notified)%I with "[$HI $HL HQ]").
    { intros K. iIntros "((HI & HL) & HK)". iApply (Hnotify with "[$HI $HL HK]"); [reflexivity|reflexivity|].
      iIntros "HI HN". iApply ("HK" with "[$HI $HN]"). }
    iIntros "[HI HN]". rewrite wp_block_unfold. iModIntro. iNext. iModIntro.
    iApply wp_stock_propagation_log. cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono.
    iApply (wp_stock_propagation_cons _ _ _ _ (I ** Notified)%I (I ** After)%I with "[$HI $HN HQ]").
    { intros K. iIntros "((HI & HN) & HK)". iApply (Hassign with "[$HI $HN HK]"); [reflexivity|reflexivity|].
      iIntros "HI HA". iApply ("HK" with "[$HI $HA]"). }
    iIntros "[HI HA]". iApply wp_block_nil. iApply (Kmeth_void_normal Q (I ** After)%I).
    iFrame "HI HA". iIntros (rp) "[HI HA] HR". iApply ("HQ" with "HI HA HR").
  Qed.
End AssumeDecision.

Definition stock_decide_handoff := [stock_decide_if; release_assert; stock_assign_selected].

Lemma stock_decide_handoff_in_tu :
  rev (firstn 3 (rev stock_decide_ordinary_branch)) = stock_decide_handoff.
Proof. vm_compute. reflexivity. Qed.

Section DecideHandoff.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** Whether the literal came from the native selectors or the propagator,
      the same stock call consumes it. The assignment contract supplies
      the live solver state required for that literal. *)
  Theorem wp_stock_decide_handoff ρ (pd : ptr) proposed
      (Before : mpred) (Ready After : Z -> mpred) (K : Kpred) :
    _local ρ "decision" = pd ->
    let D literal := (pd |-> primR Tint 1$m (Vint literal))%I in
    (proposed = 0 -> forall (K_pick : Kpred),
      D proposed ** Before **
      (Forall literal : Z, D literal -* Ready literal -* K_pick Normal)
      |-- wp_block stock_decision_tu ρ stock_decide_pick K_pick) ->
    (proposed <> 0 -> Before |-- Ready proposed) ->
    (forall literal (K_assign : Kpred),
      D literal ** Ready literal ** (D literal -* After literal -* K_assign Normal)
      |-- wp stock_decision_tu ρ stock_assign_selected K_assign) ->
    D proposed ** Before ** (Forall literal : Z, D literal -* After literal -* K Normal)
    |-- wp_block stock_decision_tu ρ stock_decide_handoff K.
  Proof.
    intros Hlocal D Hpick Hproposed Hassign.
    set (Post := (Forall literal : Z, D literal -* After literal -* K Normal)%I).
    assert (Hhandoff : forall literal, D literal ** Ready literal ** Post
        |-- wp_block stock_decision_tu ρ [release_assert; stock_assign_selected] K).
    { intros literal. iIntros "(HD & HV & HK)". iApply wp_stock_release_assert.
      rewrite wp_block_unfold. iModIntro. iNext. iModIntro.
      iApply (Hassign with "[$HD $HV HK]").
      iIntros "HD HA". cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono.
      iApply wp_block_nil. iApply ("HK" with "HD HA"). }
    unfold stock_decide_handoff.
    apply (wp_stock_decide_if ρ pd proposed (Before ** Post)%I [release_assert; stock_assign_selected] K Hlocal).
    - intros Hz. iIntros "(HD & HB & HK)". iApply (Hpick Hz with "[$HD $HB HK]").
      iIntros (literal) "HD HV". cbn [Kseq Kseq_inner].
      iApply (Hhandoff with "[$HD $HV $HK]").
    - intros Hz. iIntros "(HD & HB & HK)".
      iDestruct (Hproposed Hz with "HB") as "HV". iApply (Hhandoff with "[$HD $HV $HK]").
  Qed.
End DecideHandoff.

Definition stock_trail_vector_class : globname :=
  Ninst "std::__1::vector"%cpp_name
    [Atype Tint; Atype (Tnamed (Ninst "std::__1::allocator"%cpp_name [Atype Tint]))].
Definition stock_trail_vector_field :=
  Emember true stock_decision_this (field_name.Id "trail") false (Tnamed stock_trail_vector_class).
Definition stock_trail_vector_receiver :=
  Ecast (Cnoop (Tref (Tconst (Tnamed stock_trail_vector_class)))) stock_trail_vector_field.
Definition stock_trail_size_pos :=
  Ecast (Cintegral Tint) (stock_libcpp_vector_size_call stock_trail_vector_class stock_trail_vector_receiver).

Lemma stock_trail_vector_size_in_tu :
  stock_decision_tu.(symbols) !! stock_libcpp_vector_size_name stock_trail_vector_class =
    Some (Omethod (stock_libcpp_vector_size_ast stock_trail_vector_class Tint)).
Proof. vm_compute. reflexivity. Qed.

Lemma stock_trail_size_pos_in_tu :
  (match stock_control_push with
   | Sexpr (Eandclean (Emember_call _ _ _
       [Ematerialize_temp (Econstructor _ [_; size] _) _])) => Some size
   | _ => None
   end) = Some stock_trail_size_pos.
Proof. vm_compute. reflexivity. Qed.

Section TrailPosition.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_trail_vector_address (solver : ptr) :=
    solver ,, _field (Field stock_internal_class (field_name.Id "trail")).

  Definition stock_trail_extentR (solver buffer : ptr) qs qb qe count :=
    stock_libcpp_vector_extentR stock_trail_vector_class Tint
      (stock_trail_vector_address solver) buffer qs qb qe count.

  Theorem wp_stock_trail_size_pos ρ (solver buffer : ptr) qo qs qb qe count K :
    _this ρ = solver -> is_Some (size_of σ Tint) -> 0 <= count <= 2147483647 ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let V := stock_trail_extentR solver buffer qs qb qe count in
    denoteModule stock_decision_tu ** O ** V **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* O -* V -* K (Vint count) ft)
    |-- wp_operand stock_decision_tu ρ stock_trail_size_pos K.
  Proof.
    intros Hthis Hsize Hcount O V. iIntros "(#Hmod & HO & HV & HK)".
    unfold stock_trail_size_pos. iApply wp_operand_cast_integral.
    iApply (wp_stock_libcpp_vector_size_call stock_trail_vector_class Tint ρ stock_trail_vector_receiver
      (stock_trail_vector_address solver) buffer qs qb qe count O
      with "[$Hmod $HO $HV HK]");
      [reflexivity|exact stock_trail_vector_size_in_tu|reflexivity|exact Hsize|lia| |].
    - intros K_o. iIntros "(HO & HV & HK)".
      cbn [read_arrow]. iApply wp_glval_lval; [reflexivity|].
      unfold stock_trail_vector_receiver. iApply wp_lval_cast_noop.
      iApply wp_glval_lval; [reflexivity|]. unfold stock_trail_vector_field.
      iApply wp_lval_member; [reflexivity|].
      iApply (wp_this_read_arrow stock_decision_tu ρ stock_internal_class solver qo false
        with "[$HO HV HK]"); [exact Hthis|].
      iIntros "HO". cbn [read_decl erase_qualifiers].
      iEval (unfold V, stock_trail_extentR, stock_libcpp_vector_extentR, indexed_bufferR;
        rewrite _at_sep _at_offsetR) in "HV".
      iDestruct "HV" as "([HV HB] & HE)".
      iDestruct (structR_reference_to with "HV") as "#Href".
      iSplitR; [iExact "Href"|].
      iSplitR; [rewrite (reference_to_erase (Tconst (Tnamed stock_trail_vector_class))); iExact "Href"|].
      iApply ("HK" with "HO [HV HB HE]").
      unfold V, stock_trail_extentR, stock_libcpp_vector_extentR, indexed_bufferR.
      rewrite _at_sep _at_offsetR. iFrame.
    - iIntros (ft Hft) "HO HV". iExists (Vint count). iSplitR.
      + iPureIntro. unfold conv_int. split.
        * rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia.
        * split; [apply int_bound_has_type; unfold int_bound; lia|reflexivity].
      + iApply ("HK" with "[%] HO HV"). exact Hft.
  Qed.
End TrailPosition.

Definition stock_trail_level_init :=
  Econstructor stock_level_ctor_name [stock_read_local_int "lit"; stock_trail_size_pos] stock_level_type.

Lemma stock_trail_level_init_in_tu :
  (match stock_control_push with
   | Sexpr (Eandclean (Emember_call _ _ _ [Ematerialize_temp init _])) => Some init
   | _ => None
   end) = Some stock_trail_level_init.
Proof. vm_compute. reflexivity. Qed.

Section TrailLevelArguments.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Definition stock_trail_int_argR (slot : ptr) value :=
    (slot |-> primR Tint 1$m (Vint value))%I.

  Local Lemma wp_stock_trail_int_arg ρ e value (P : mpred) K :
    (forall Ke, P ** (Forall ft, [| ft_nop stock_decision_tu ft |] -* P -* Ke (Vint value) ft)
      |-- wp_operand stock_decision_tu ρ e Ke) ->
    P ** (Forall (slot : ptr) ft, [| ft_nop stock_decision_tu ft |] -* P -*
      stock_trail_int_argR slot value -* K slot ft)
    |-- call.wp_arg stock_decision_tu ρ Tint e K.
  Proof.
    intros Harg. iIntros "[HP HK]". iIntros (slot).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (Harg with "[$HP HK]"). iIntros (ft Hft) "HP Hslot".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hslot".
    iApply ("HK" with "[%] HP Hslot"). exact Hft.
  Qed.

  Local Lemma wp_stock_trail_two_int_args ρ e1 e2 v1 v2 (P : mpred) K :
    (forall Ke, P ** (Forall ft, [| ft_nop stock_decision_tu ft |] -* P -* Ke (Vint v1) ft)
      |-- wp_operand stock_decision_tu ρ e1 Ke) ->
    (forall Ke, P ** (Forall ft, [| ft_nop stock_decision_tu ft |] -* P -* Ke (Vint v2) ft)
      |-- wp_operand stock_decision_tu ρ e2 Ke) ->
    P ** (Forall (p1 p2 : ptr) ft, [| ft_nop stock_decision_tu ft |] -* P -*
      stock_trail_int_argR p1 v1 -* stock_trail_int_argR p2 v2 -* K [p1; p2] ft)
    |-- WPE.nd_seqs' 2 [call.wp_arg stock_decision_tu ρ Tint e1; call.wp_arg stock_decision_tu ρ Tint e2] K.
  Proof.
    intros H1 H2. iIntros "[HP HK]". simpl.
    iIntros (pre post arg Hargs).
    destruct pre as [|first [|second [|more ?]]]; inversion Hargs; subst post arg; simpl.
    - iApply (wp_stock_trail_int_arg ρ e1 v1 P with "[$HP HK]"); [exact H1|].
      iIntros (p1 ft1 Hft1) "HP H1". iIntros (pre post arg Hrest).
      destruct pre as [|unused [|more ?]]; inversion Hrest; subst post arg; simpl.
      iApply (wp_stock_trail_int_arg ρ e2 v2 P with "[$HP H1 HK]"); [exact H2|].
      iIntros (p2 ft2 Hft2) "HP H2".
      iApply ("HK" with "[] HP H1 H2"). iPureIntro. repeat apply ft_nop_seq; first [assumption|apply ft_nop_id].
    - iApply (wp_stock_trail_int_arg ρ e2 v2 P with "[$HP HK]"); [exact H2|].
      iIntros (p2 ft2 Hft2) "HP H2". iIntros (pre post arg Hrest).
      destruct pre as [|unused [|more ?]]; inversion Hrest; subst post arg; simpl.
      iApply (wp_stock_trail_int_arg ρ e1 v1 P with "[$HP H2 HK]"); [exact H1|].
      iIntros (p1 ft1 Hft1) "HP H1".
      iApply ("HK" with "[] HP H1 H2"). iPureIntro. repeat apply ft_nop_seq; first [assumption|apply ft_nop_id].
  Qed.

  Theorem wp_stock_trail_level_init ρ (solver plit buffer object : ptr) qo qs qb qe literal count K :
    _this ρ = solver -> _local ρ "lit" = plit ->
    is_Some (size_of σ Tint) -> 0 <= count <= 2147483647 ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let V := stock_trail_extentR solver buffer qs qb qe count in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    denoteModule stock_decision_tu ** O ** V ** I **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* O -* V -* I -*
      stock_level_moveR object 1 literal count 0 2147483647 -* K ft)
    |-- wp_initialize stock_decision_tu ρ stock_level_type object stock_trail_level_init K.
  Proof.
    intros Hthis Hlit Hsize Hcount O V I.
    iIntros "(#Hmod & HO & HV & HI & HK)".
    iApply wp_initialize_intro. cbn [qual_norm]. unfold stock_trail_level_init.
    iApply wp_init_constructor; [reflexivity|]. unfold wp_args. cbn.
    set (P := (denoteModule stock_decision_tu ** O ** V ** I)%I).
    iApply (wp_stock_trail_two_int_args _ _ _ literal count P with "[$Hmod $HO $HV $HI HK]").
    - intros Ke. iIntros "((#Hmod & HO & HV & HI) & HK)".
      unfold stock_read_local_int. iApply wp_operand_cast_l2r_prim.
      iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_var.
      rewrite Hlit. cbn [read_decl erase_qualifiers].
      iDestruct (observe (reference_to Tint plit) with "HI") as "#Href".
      iSplitR; [iExact "Href"|]. iExists (Vint literal). iSplit.
      + iExists (cQp.mk false 1). iFrame "HI".
      + iApply ("HK" with "[] [$Hmod $HO $HV $HI]"). iPureIntro. apply ft_nop_id.
    - intros Ke. iIntros "((#Hmod & HO & HV & HI) & HK)".
      iApply (wp_stock_trail_size_pos with "[$Hmod $HO $HV HI HK]"); [exact Hthis|exact Hsize|exact Hcount|].
      iIntros (ft Hft) "HO HV". iApply ("HK" with "[%] [$Hmod $HO $HV $HI]"). exact Hft.
    - iIntros (pd pt ft Hft) "(_ & HO & HV & HI) HD HT". iNext. iIntros "Hraw".
      iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
      iDestruct (denoteModule_denoteSymbol _ _ _ stock_level_ctor_in_tu with "Hmod") as "#Hcode".
      iEval (unfold denoteSymbol; cbn [stock_level_ctor_ast c_body]; rewrite _at_as_Rep) in "Hcode".
      iDestruct (ctor_at_ok stock_decision_tu Hmodel stock_level_ctor_ast
        (_global stock_level_ctor_name) with "Hcode") as "Hcall".
      iApply "Hcall". iApply (wp_stock_level_ctor with "[$Hmod $Hraw $HD $HT HO HV HI HK]").
      iIntros (rp) "HD HT Hlevel Hret".
      assert (Hdestroy :
        FreeTemps.seqs_rev (early_destroy stock_decision_tu
          (zip_with (fun '(ty, _) p => (ty, p)) [(Tint, stock_read_local_int "lit"); (Tint, stock_trail_size_pos)]
            [pd; pt])) =
        (FreeTemps.delete None Tint pt >*> (FreeTemps.delete None Tint pd >*> FreeTemps.id))%free)
        by reflexivity.
      rewrite Hdestroy -!interp_intro_seq -!interp_intro_delete.
      iApply anyR_destroy_val_val; [reflexivity|].
      iEval (rewrite primR_anyR) in "HT". iFrame "HT".
      iApply anyR_destroy_val_val; [reflexivity|].
      iEval (rewrite primR_anyR) in "HD". iFrame "HD".
      iApply interp_intro_id. iFrame "Hret".
      iApply ("HK" with "[] HO HV HI Hlevel"). iPureIntro. repeat apply ft_nop_seq; first [exact Hft|apply ft_nop_id].
  Qed.
End TrailLevelArguments.

Definition stock_trail_level_temp := Ematerialize_temp stock_trail_level_init Xvalue.

Lemma stock_trail_level_temp_in_tu :
  (match stock_control_push with
   | Sexpr (Eandclean (Emember_call _ _ _ [temp])) => Some temp
   | _ => None
   end) = Some stock_trail_level_temp.
Proof. vm_compute. reflexivity. Qed.

Section TrailLevelTemporary.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_trail_level_temp ρ (solver plit buffer : ptr) qo qs qb qe literal count K :
    _this ρ = solver -> _local ρ "lit" = plit ->
    is_Some (size_of σ Tint) -> 0 <= count <= 2147483647 ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let V := stock_trail_extentR solver buffer qs qb qe count in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    denoteModule stock_decision_tu ** O ** V ** I **
    (Forall (object : ptr) ft, [| ft_nop stock_decision_tu ft |] -* O -* V -* I -*
      stock_level_moveR object 1 literal count 0 2147483647 -*
      K object (FreeTemps.delete None stock_level_type object >*> ft)%free)
    |-- wp_xval stock_decision_tu ρ stock_trail_level_temp K.
  Proof.
    intros Hthis Hlit Hsize Hcount O V I. iIntros "(#Hmod & HO & HV & HI & HK)".
    unfold stock_trail_level_temp. iApply wp_xval_temp. iIntros (object).
    iApply (wp_stock_trail_level_init with "[$Hmod $HO $HV $HI HK]");
      [exact Hthis|exact Hlit|exact Hsize|exact Hcount|].
    iIntros (ft Hft) "HO HV HI Hlevel".
    iApply ("HK" with "[%] HO HV HI Hlevel"). exact Hft.
  Qed.
End TrailLevelTemporary.

Definition stock_level_trivial_dtor cls :=
  Build_Dtor cls CC_C exception_spec.NoThrow (Some (CompilerProvided (Sseq []))).

Lemma stock_seen_dtor_in_tu :
  stock_decision_tu.(symbols) !! Nscoped stock_seen_class Ndtor =
    Some (Odestructor (stock_level_trivial_dtor stock_seen_class)).
Proof. vm_compute. reflexivity. Qed.

Lemma stock_level_dtor_in_tu :
  stock_decision_tu.(symbols) !! Nscoped stock_level_class Ndtor =
    Some (Odestructor (stock_level_trivial_dtor stock_level_class)).
Proof. vm_compute. reflexivity. Qed.

Section LevelScopeEnd.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_seen_dtor (seen : ptr) count trail (Q : ptr -> epred) :
    denoteModule stock_decision_tu ** stock_seen_moveR seen 1 count trail **
    (Forall rp : ptr, seen |-> tblockR stock_seen_type 1$m -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_dtor stock_decision_tu (stock_level_trivial_dtor stock_seen_class) [seen] Q.
  Proof.
    iIntros "(#Hmod & (HO & HC & HT) & HQ)".
    iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iApply wp_dtor_intro. cbn [stock_level_trivial_dtor d_body d_class]. iNext.
    iApply wp_seq. iApply wp_block_nil.
    rewrite /Kreturn_void /Kreturn_void_inner /KP /=.
    iFrame "HO". unfold wpd_members. cbn [stock_seen_struct s_fields].
    rewrite -!interp_intro_seq -!interp_intro_delete -!interp_intro_id.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (unfold stock_level_int_fieldR; rewrite primR_anyR) in "HT". iFrame "HT".
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (unfold stock_level_int_fieldR; rewrite primR_anyR) in "HC". iFrame "HC".
    unfold wp_revert_identity.
    rewrite (stock_level_identity_empty _ _ true [stock_seen_class] Hmodel stock_seen_struct_in_tu eq_refl eq_refl)
      (stock_level_identity_empty _ _ false [] Hmodel stock_seen_struct_in_tu eq_refl eq_refl) !_at_emp.
    iSplitR; [done|]. iIntros "_".
    unfold wpd_bases. cbn [stock_seen_struct s_bases map FreeTemps.seqs_rev].
    iApply interp_intro_id. iIntros "Hstorage". iNext.
    iIntros (rp) "Hret". iApply ("HQ" with "Hstorage Hret").
  Qed.

  Local Lemma wp_stock_seen_scope_end (seen : ptr) count trail (K : epred) :
    denoteModule stock_decision_tu ** stock_seen_moveR seen 1 count trail ** K
    |-- interp stock_decision_tu (FreeTemps.delete None stock_seen_type seen) K.
  Proof.
    iIntros "(#Hmod & HS & HK)".
    iApply (wp_stock_named_scope_end stock_seen_class stock_seen_struct
      (stock_level_trivial_dtor stock_seen_class) None seen
      (denoteModule stock_decision_tu ** stock_seen_moveR seen 1 count trail)%I K
      with "[$Hmod $HS $HK]").
    - exact stock_seen_struct_in_tu.
    - exact stock_seen_dtor_in_tu.
    - reflexivity.
    - reflexivity.
    - eexists; reflexivity.
    - intros Q. iIntros "((#Hmod & HS) & HK)". iApply (wp_stock_seen_dtor with "[$Hmod $HS $HK]").
  Qed.

  Local Lemma wp_stock_level_dtor (level : ptr) literal trail count min_trail (Q : ptr -> epred) :
    denoteModule stock_decision_tu ** stock_level_moveR level 1 literal trail count min_trail **
    (Forall rp : ptr, level |-> tblockR stock_level_type 1$m -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_dtor stock_decision_tu (stock_level_trivial_dtor stock_level_class) [level] Q.
  Proof.
    iIntros "(#Hmod & (HO & HD & HT & HS) & HQ)".
    iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iApply wp_dtor_intro. cbn [stock_level_trivial_dtor d_body d_class]. iNext.
    iApply wp_seq. iApply wp_block_nil.
    rewrite /Kreturn_void /Kreturn_void_inner /KP /=.
    iFrame "HO". unfold wpd_members. cbn [stock_level_struct s_fields].
    rewrite -!interp_intro_seq.
    iApply (wp_stock_seen_scope_end with "[$Hmod $HS HD HT HQ]").
    rewrite -!interp_intro_delete -!interp_intro_id. iSplitR; [done|].
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (unfold stock_level_int_fieldR; rewrite primR_anyR) in "HT". iFrame "HT".
    try (iSplitR; [done|]).
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (unfold stock_level_int_fieldR; rewrite primR_anyR) in "HD". iFrame "HD".
    unfold wp_revert_identity.
    rewrite (stock_level_identity_empty _ _ true [stock_level_class] Hmodel stock_level_struct_in_tu eq_refl eq_refl)
      (stock_level_identity_empty _ _ false [] Hmodel stock_level_struct_in_tu eq_refl eq_refl) !_at_emp.
    iSplitR; [done|]. iIntros "_".
    unfold wpd_bases. cbn [stock_level_struct s_bases map FreeTemps.seqs_rev].
    iApply interp_intro_id. iIntros "Hstorage". iNext.
    iIntros (rp) "Hret". iApply ("HQ" with "Hstorage Hret").
  Qed.

  Theorem wp_stock_level_scope_end (level : ptr) literal trail count min_trail (K : epred) :
    denoteModule stock_decision_tu ** stock_level_moveR level 1 literal trail count min_trail ** K
    |-- interp stock_decision_tu (FreeTemps.delete None stock_level_type level) K.
  Proof.
    iIntros "(#Hmod & HL & HK)".
    iApply (wp_stock_named_scope_end stock_level_class stock_level_struct
      (stock_level_trivial_dtor stock_level_class) None level
      (denoteModule stock_decision_tu ** stock_level_moveR level 1 literal trail count min_trail)%I K
      with "[$Hmod $HL $HK]").
    - exact stock_level_struct_in_tu.
    - exact stock_level_dtor_in_tu.
    - reflexivity.
    - reflexivity.
    - eexists; reflexivity.
    - intros Q. iIntros "((#Hmod & HL) & HK)". iApply (wp_stock_level_dtor with "[$Hmod $HL $HK]").
  Qed.
End LevelScopeEnd.

Definition stock_trail_control_field :=
  Emember true stock_decision_this (field_name.Id "control") false (Tnamed stock_control_vector_class).
Definition stock_trail_push_call :=
  Emember_call false (inl (stock_control_push_name, Direct,
    Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [stock_level_move_ref])))
    stock_trail_control_field [stock_trail_level_temp].

Lemma stock_trail_push_call_in_tu :
  stock_control_push = Sexpr (Eandclean stock_trail_push_call).
Proof. vm_compute. reflexivity. Qed.

Section TrailControlAppend.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_trail_control_address (solver : ptr) :=
    solver ,, _field (Field stock_internal_class (field_name.Id "control")).

  Theorem wp_stock_trail_push ρ (solver plit buffer : ptr) qo qs qb qe qc literal count
      (P Result : mpred) (K : Kpred) :
    _this ρ = solver -> _local ρ "lit" = plit ->
    is_Some (size_of σ Tint) -> 0 <= count <= 2147483647 ->
    let control := stock_trail_control_address solver in
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let V := stock_trail_extentR solver buffer qs qb qe count in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    let C := (control |-> structR stock_control_vector_class qc$m)%I in
    let Ref pa level := (pa |-> primR stock_level_reference 1$m (Vref level))%I in
    let Temporary level := stock_level_moveR level 1 literal count 0 2147483647 in
    (forall (pa level : ptr) Q,
      C ** Ref pa level ** Temporary level ** P **
      (Forall rp : ptr, Ref pa level -* Temporary level -* Result -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
      |-- wp_method stock_decision_tu stock_control_push_ast [control; pa] Q) ->
    denoteModule stock_decision_tu ** O ** V ** I ** C ** P **
    (O -* V -* I -* Result -* K Normal)
    |-- wp stock_decision_tu ρ stock_control_push K.
  Proof.
    intros Hthis Hlit Hsize Hcount control O V I C Ref Temporary Hpush.
    iIntros "(#Hmod & HO & HV & HI & HC & HP & HK)".
    rewrite stock_trail_push_call_in_tu. iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of type_of is_value_type]. iApply wp_operand_clean.
    unfold stock_trail_push_call. iApply wp_operand_member_call; [reflexivity|]. unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    cbn [read_arrow]. iApply wp_glval_lval; [reflexivity|].
    unfold stock_trail_control_field, stock_decision_this. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_internal_class solver qo false
      with "[$HO HV HI HC HP HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers].
    iDestruct (structR_reference_to with "HC") as "#Href".
    iSplitR; [iExact "Href"|].
    iIntros (pre post e Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post e; simpl.
    iIntros (pa). iApply wp_initialize_intro. cbn [qual_norm]. iApply wp_glval_xval; [reflexivity|].
    iApply (wp_stock_trail_level_temp with "[$Hmod $HO $HV $HI HC HP HK]");
      [exact Hthis|exact Hlit|exact Hsize|exact Hcount|].
    iIntros (object ft Hft) "HO HV HI Hlevel Hpa". unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_decision_tu stock_control_push_name stock_control_push_ast
      stock_control_vector_class Tvoid [stock_level_move_ref] [control; pa]
      with "[$Hmod HO HV HI HC HP Hlevel Hpa HK]");
      [exact stock_control_push_in_tu|reflexivity|eexists; reflexivity|].
    iApply (Hpush with "[$HC $Hpa $Hlevel $HP HO HV HI HK]").
    iIntros (rp) "Hpa Hlevel HResult Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_decision_tu
        (zip_with (fun '(ty, _) p => (ty, p)) [(stock_level_move_ref, stock_trail_level_temp)] [pa])) =
      (FreeTemps.delete None stock_level_move_ref pa >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (unfold Ref; rewrite primR_anyR) in "Hpa". iFrame "Hpa".
    iApply interp_intro_id. rewrite operand_receive.unlock. iExists Vvoid.
    iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    change (is_trivially_destructible stock_decision_tu (Trv_ref (Tnamed stock_level_class))) with true.
    rewrite -!interp_intro_seq -!interp_intro_id.
    iApply (wp_stock_level_scope_end with "[$Hmod $Hlevel HO HV HI HResult HK]").
    iSplitR; [done|]. iApply Hft. iApply ("HK" with "HO HV HI HResult").
  Qed.
End TrailControlAppend.

Section StockTrailLevel.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_new_trail_level_native (solver plit buffer : ptr) qo qs qb qe qc level literal count
      (P Result : mpred) (Q : ptr -> epred) :
    0 <= level < 2147483647 -> is_Some (size_of σ Tint) -> 0 <= count <= 2147483647 ->
    let control := stock_trail_control_address solver in
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let V := stock_trail_extentR solver buffer qs qb qe count in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    let C := (control |-> structR stock_control_vector_class qc$m)%I in
    let Ref pa src := (pa |-> primR stock_level_reference 1$m (Vref src))%I in
    let Temporary src := stock_level_moveR src 1 literal count 0 2147483647 in
    (forall (pa src : ptr) Qpush,
      C ** Ref pa src ** Temporary src ** P **
      (Forall rp : ptr, Ref pa src -* Temporary src -* Result -* rp |-> primR Tvoid 1$m Vvoid -* Qpush rp)
      |-- wp_method stock_decision_tu stock_control_push_ast [control; pa] Qpush) ->
    denoteModule stock_decision_tu ** O ** stock_trail_levelR solver level ** V ** I ** C ** P **
    (Forall rp : ptr, O -* stock_trail_levelR solver (level + 1) -* V -* I -* Result -*
      rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_decision_tu stock_new_trail_level_ast [solver; plit] Q.
  Proof.
    intros Hlevel Hsize Hcount control O V I C Ref Temporary Hpush.
    iIntros "(#Hmod & HO & HL & HV & HI & HC & HP & HQ)".
    set (Before := (denoteModule stock_decision_tu ** V ** C ** P)%I).
    iApply (wp_stock_new_trail_level solver plit qo level literal Before (V ** Result)%I Q
      with "[$HO $HL $HI HV HC HP HQ]"); [exact Hlevel| |].
    - intros ρ K Hthis Hlit. iIntros "(HO & HL & HI & (#Hmod & HV & HC & HP) & HK)".
      iApply (wp_stock_trail_push ρ solver plit buffer qo qs qb qe qc literal count P Result K
        with "[$Hmod $HO $HV $HI $HC $HP HL HK]");
        [exact Hthis|exact Hlit|exact Hsize|exact Hcount|exact Hpush|].
      iIntros "HO HV HI HR". iApply ("HK" with "HO HL HI [$HV $HR]").
    - iSplitL "HV HC HP".
      { unfold Before. iFrame "#∗". }
      iIntros (rp) "HO HL HI [HV HR] HRet". iApply ("HQ" with "HO HL HV HI HR HRet").
  Qed.
End StockTrailLevel.

Section SpareTrailLevel.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_new_trail_level_spare (solver plit trail_buffer control_buffer : ptr)
      (address : N) qo qs qb qe qc qcap qbegin qlimit level literal trail_size index capacity (Q : ptr -> epred) :
    0 <= level < 2147483647 -> is_Some (size_of σ Tint) -> 0 <= trail_size <= 2147483647 ->
    size_of σ stock_level_type = Some 16%N -> align_of stock_level_type = Some 4%N ->
    0 <= index < capacity /\ capacity <= 9223372036854775807 ->
    ptr_vaddr control_buffer = Some address ->
    let control := stock_trail_control_address solver in
    let slot := control_buffer .[ stock_level_type ! index ] in
    let next := control_buffer .[ stock_level_type ! (index + 1) ] in
    slot <> nullptr ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let V := stock_trail_extentR solver trail_buffer qs qb qe trail_size in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    let C := (control |-> structR stock_control_vector_class qc$m)%I in
    let Cap := (stock_control_capacity_address control |-> structR stock_control_capacity_class qcap$m)%I in
    let H := stock_control_annotation_headerR control control_buffer qbegin qlimit index capacity in
    denoteModule stock_decision_tu ** O ** stock_trail_levelR solver level ** V ** I ** C ** Cap **
    stock_control_endR control slot 1 ** H ** stock_control_new_slotR slot **
    reference_to stock_control_move_type (_global stock_control_move_name) **
    stock_control_construct_symbols **
    reference_to (Tnamed stock_level_allocator_class) (stock_control_allocator_ptr control) **
    (Forall (object rp : ptr), O -* stock_trail_levelR solver (level + 1) -* V -* I -* C -* Cap -*
      stock_control_endR control next 1 -* H -* stock_level_constructedR slot object literal trail_size 0 2147483647 -*
      rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_decision_tu stock_new_trail_level_ast [solver; plit] Q.
  Proof.
    intros Hlevel Htsize Htrail Hsize Halign Hbounds Haddress control slot next Hnonnull O V I C Cap H.
    set (P := (Cap ** stock_control_endR control slot 1 ** H ** stock_control_new_slotR slot **
      reference_to stock_control_move_type (_global stock_control_move_name) ** stock_control_construct_symbols **
      reference_to (Tnamed stock_level_allocator_class) (stock_control_allocator_ptr control))%I).
    set (R := (Exists object : ptr, C ** Cap ** stock_control_endR control next 1 ** H **
      stock_level_constructedR slot object literal trail_size 0 2147483647)%I).
    iIntros "(#Hmod & HO & HLevel & HV & HI & HC & HCap & HE & HH & HR & #Hmove & #Hsym & #Halloc & HQ)".
    iAssert P with "[HCap HE HH HR]" as "HP".
    { unfold P. iFrame "HCap HE HH HR Hmove". iSplitR; [iExact "Hsym"|iExact "Halloc"]. }
    iApply (wp_stock_new_trail_level_native solver plit trail_buffer qo qs qb qe qc level literal trail_size P R Q
      with "[$HO $HLevel $HV $HI $HC HP HQ]"); [exact Hlevel|exact Htsize|exact Htrail| |].
    - intros pa src Qpush. iIntros "(HC & Hpa & Hsrc & (HCap & HE & HH & Hraw & #Hmove & #Hsym & #Halloc) & HK)".
      iApply (wp_stock_control_push_spare control pa control_buffer src address qc qcap qbegin qlimit 1 1
        index capacity literal trail_size 0 2147483647 Qpush
        with "[$Hmove $HC $HE $HH $Hraw HCap Hpa Hsrc HK]");
        [exact Hsize|exact Halign|exact Hbounds|exact Hnonnull|exact Haddress|].
      iSplitL "HCap Hpa Hsrc".
      { unfold stock_control_construct_frameR. iSplitR; [iExact "Hsym"|]. iFrame "Halloc ∗". }
      iIntros (object rp) "HC HE (_ & HCap & _ & Hpa & Hsrc) HH Hentry HRet".
      iApply ("HK" with "Hpa Hsrc [HC HCap HE HH Hentry] HRet").
      unfold R. iExists object. iFrame.
    - iSplitR; [iExact "Hmod"|]. iSplitL "HP"; [iExact "HP"|].
      iIntros (rp) "HO HL HV HI HR HRet".
      iDestruct "HR" as (object) "(HC & HCap & HE & HH & Hentry)".
      iApply ("HQ" with "HO HL HV HI HC HCap HE HH Hentry HRet").
  Qed.
End SpareTrailLevel.

Definition stock_mode_name := Nscoped stock_internal_class (Nid "Mode").
Definition stock_mode_type := Tenum stock_mode_name.
Definition stock_mode_require_name :=
  Nscoped stock_internal_class (Nfunction function_qualifiers.Nc "require_mode" [stock_mode_type]).
(** With the pinned release flags, the assert expands to a discarded
    zero and the method discards its parameter without reading the mode. *)
Definition stock_mode_require_body :=
  Ecomma (Eexplicit_cast cast_style.c Tvoid (Ecast C2void (Eint 0 Tint)))
    (Eexplicit_cast cast_style.c Tvoid (Ecast C2void (Evar "m" stock_mode_type))).
Definition stock_mode_require_ast :=
  Build_Method Tvoid stock_internal_class QC [("m"%pstring, stock_mode_type)]
    CC_C Ar_Definite exception_spec.MayThrow (Some (UserDefined (Sseq [Sexpr stock_mode_require_body]))).
Definition stock_mode_receiver :=
  Ecast (Cnoop (Tptr (Tconst (Tnamed stock_internal_class))))
    (Ecast Cl2r (Emember true stock_decision_this (field_name.Id "internal") false
      (Tptr (Tnamed stock_internal_class)))).
Definition stock_search_mode_call :=
  Emember_call true
    (inl (stock_mode_require_name, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [stock_mode_type])))
    stock_mode_receiver [Eenum_const stock_mode_name "SEARCH"].

Lemma stock_mode_require_in_tu :
  stock_propagation_tu.(symbols) !! stock_mode_require_name = Some (Omethod stock_mode_require_ast).
Proof. vm_compute. reflexivity. Qed.

Lemma stock_search_mode_call_in_tu : stock_assume_mode = Sexpr stock_search_mode_call.
Proof. vm_compute. reflexivity. Qed.

Lemma stock_search_enum_in_tu :
  stock_propagation_tu.(types) !! Nenum_const stock_mode_name "SEARCH" =
  Some (Gconstant stock_mode_type (Some (Ecast (Cintegral stock_mode_type) (Eint 1024 Tuint)))).
Proof. vm_compute. reflexivity. Qed.

Definition stock_assign_level_test :=
  Ecast Cint2bool (Ecast Cl2r (Emember true stock_decision_this (field_name.Id "level") false Tint)).
Definition stock_assign_mode_guard := Sif None None stock_assign_level_test stock_assume_mode Sskip.
Lemma stock_assign_mode_prefix_in_tu :
  stock_assign_body = stock_assign_mode_guard :: Sskip :: release_assert :: skipn 3 stock_assign_body.
Proof. vm_compute. reflexivity. Qed.

Section StockReleaseMode.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_mode_proxyR (solver : ptr) q :=
    (solver ,, _field (Field stock_internal_class (field_name.Id "internal"))
      |-> primR (Tptr (Tnamed stock_internal_class)) q$m (Vptr solver))%I.

  Local Lemma wp_stock_mode_require (solver arg : ptr) value (Q : ptr -> epred) :
    let M := (arg |-> primR stock_mode_type 1$m (Vint value))%I in
    M ** (Forall rp : ptr, M -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_propagation_tu stock_mode_require_ast [solver; arg] Q.
  Proof.
    intros M. iIntros "[HM HQ]".
    iApply wp_method_intro. unfold stock_mode_require_ast. cbn. iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [HM HQ]"); [iIntros (rt); iApply Kmeth_to_Kcleanup|].
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro.
    iApply wp_expr. iNext. unfold wp_discard, stock_mode_require_body.
    cbn [valcat_of type_of is_value_type]. iApply wp_operand_comma.
    cbn [wp_discard valcat_of type_of is_value_type].
    iApply wp_operand_explicit_cast. iApply wp_operand_cast_tovoid.
    iApply (wp_op_int _ _ 0); [exact int_bound_0|].
    iApply wp_operand_explicit_cast. iApply wp_operand_cast_tovoid.
    cbn [wp_discard valcat_of is_bf_glvalue]. iApply wp_lval_var.
    cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to stock_mode_type arg) with "HM") as "#Href".
    iSplitR; [iExact "Href"|].
    iApply (ft_nop_seq stock_propagation_tu _ _ (ft_nop_id _) (ft_nop_id _)).
    cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono. iApply wp_block_nil.
    iApply (Kmeth_void_normal Q M). iFrame.
  Qed.

  Local Lemma wp_stock_search_mode_enum ρ K :
    K (Vint 1024) FreeTemps.id
    |-- wp_operand stock_propagation_tu ρ (Eenum_const stock_mode_name "SEARCH") K.
  Proof.
    assert (Huint : has_type_prop (Vint 1024) Tuint).
    { rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia. }
    iIntros "HK".
    iApply wp_operand_enum_const; [exact stock_search_enum_in_tu|].
    iApply wp_operand_cast_integral. iApply wp_operand_int. iSplitR.
    { iPureIntro. exact Huint. }
    iExists (Vint 1024). iSplitR.
    { iPureIntro. unfold conv_int. split; [exact Huint|].
      cbn [representation_type]. reflexivity. }
    iApply interp_intro_id. iExact "HK".
  Qed.

  Local Lemma wp_stock_mode_receiver ρ (solver : ptr) qo qp K :
    _this ρ = solver ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let P := stock_mode_proxyR solver qp in
    O ** P ** (O -* P -* K solver FreeTemps.id)
    |-- read_arrow stock_propagation_tu ρ true stock_mode_receiver K.
  Proof.
    intros Hthis O P. iIntros "(HO & HP & HK)".
    iDestruct (structR_reference_to with "HO") as "#Href".
    cbn [read_arrow]. unfold stock_mode_receiver, stock_decision_this.
    iApply wp_operand_cast_noop. iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_propagation_tu ρ stock_internal_class solver qo false
      with "[$HO HP HK]"); [exact Hthis|].
    iIntros "HO". unfold P, stock_mode_proxyR. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to (Tptr (Tnamed stock_internal_class)) _) with "HP") as "#Hcell".
    iSplitR; [iExact "Hcell"|]. iExists (Vptr solver). iSplit.
    { iExists (cQp.mk false qp). iFrame "HP". }
    iDestruct (observe (valid_ptr solver) with "Href") as "#Hv".
    iDestruct (observe [| aligned_ptr_ty (Tnamed stock_internal_class) solver |]
      with "Href") as %Ha.
    iSplitR.
    { rewrite has_type_ptr'. iFrame "Hv". iPureIntro.
      apply (proj2 (aligned_ptr_ty_erase_qualifiers _ _)). exact Ha. }
    iSplitR; [rewrite reference_to_erase; iExact "Href"|].
    iApply ("HK" with "HO HP").
  Qed.

  Theorem wp_stock_search_mode_call ρ (solver : ptr) qo qp (K : Kpred) :
    _this ρ = solver ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let P := stock_mode_proxyR solver qp in
    denoteModule stock_propagation_tu ** O ** P ** (O -* P -* K Normal)
    |-- wp stock_propagation_tu ρ stock_assume_mode K.
  Proof.
    intros Hthis O P. iIntros "(#Hmod & HO & HP & HK)".
    rewrite stock_search_mode_call_in_tu. unfold stock_search_mode_call.
    iApply wp_expr. iNext. unfold wp_discard. cbn [valcat_of type_of is_value_type].
    iApply wp_operand_member_call; [reflexivity|]. unfold wp_mcall.
    assert (Hver : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply (wp_stock_mode_receiver with "[$HO $HP HK]"); [exact Hthis|].
    iIntros "HO HP". iIntros (pre post e Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post e; simpl.
    iIntros (arg). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply wp_stock_search_mode_enum. iIntros "Harg".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
    unfold dispatch. iNext. unfold wp_mfptr.
    iDestruct (observe [| stock_propagation_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_mode_require_in_tu with "Hmod") as "#Hmethod".
    iEval (unfold denoteSymbol; cbn [stock_mode_require_ast m_body]; rewrite _at_as_Rep) in "Hmethod".
    iDestruct (method_at_ok stock_propagation_tu Hmodel stock_mode_require_ast
      (_global stock_mode_require_name) with "Hmethod") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_mode_require with "[$Harg HO HP HK]").
    iIntros (rp) "Harg Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_propagation_tu
        (zip_with (fun '(ty, _) p => (ty, p))
          [(stock_mode_type, Eenum_const stock_mode_name "SEARCH")] [arg])) =
      (FreeTemps.delete None stock_mode_type arg >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Harg". iFrame "Harg".
    iApply interp_intro_id. rewrite operand_receive.unlock. iExists Vvoid.
    iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    iApply (ft_nop_seq stock_propagation_tu _ _
      (ft_nop_seq _ _ _ (ft_nop_id _) (ft_nop_id _)) (ft_nop_id _)).
    iApply ("HK" with "HO HP").
  Qed.

  Lemma wp_stock_assign_mode_prefix ρ (solver : ptr) qo qp level rest (K : Kpred) :
    _this ρ = solver ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let Proxy := stock_mode_proxyR solver qp in
    let Level := stock_trail_levelR solver level in
    denoteModule stock_propagation_tu ** O ** Proxy ** Level **
    (O -* Proxy -* Level -* wp_block stock_propagation_tu ρ rest K)
    |-- wp_block stock_propagation_tu ρ (stock_assign_mode_guard :: Sskip :: release_assert :: rest) K.
  Proof.
    intros Hthis O Proxy Level.
    set (State := (denoteModule stock_propagation_tu ** O ** Proxy ** Level **
      (O -* Proxy -* Level -* wp_block stock_propagation_tu ρ rest K))%I).
    assert (Htail : wp_block stock_propagation_tu ρ rest K |--
      wp_block stock_propagation_tu ρ (Sskip :: release_assert :: rest) K).
    { iIntros "Hrest".
      rewrite (wp_block_unfold stock_propagation_tu ρ (Sskip :: release_assert :: rest) K).
      iModIntro. iNext. iModIntro. iApply wp_skip_seq.
      iApply wp_block_fupd_mono. iApply wp_stock_release_assert. iExact "Hrest". }
    change (State |-- wp_block stock_propagation_tu ρ
      (Sif None None stock_assign_level_test stock_assume_mode Sskip :: Sskip :: release_assert :: rest) K).
    apply (wp_block_if stock_propagation_tu ρ stock_assign_level_test stock_assume_mode Sskip
      (Sskip :: release_assert :: rest) K (bool_decide (level <> 0)) State State).
    - intros Ktest. iIntros "((#Hmod & HO & HP & HL & Hrest) & HK)".
      unfold stock_assign_level_test. iApply wp_operand_cast_int2bool.
      iApply (wp_op_field_int stock_propagation_tu ρ stock_internal_class "level"
        false solver 1 qo level with "[$HO $HL HP Hrest HK]"); [exact Hthis|].
      iIntros "HL HO". iApply ("HK" with "[] [$Hmod $HO $HP $HL $Hrest]").
      iPureIntro. apply ft_nop_id.
    - intros _. iIntros "(#Hmod & HO & HP & HL & Hrest)".
      iApply (wp_stock_search_mode_call ρ solver qo qp with "[$Hmod $HO $HP HL Hrest]"); [exact Hthis|].
      iIntros "HO HP". iApply Htail.
      iApply ("Hrest" with "HO HP HL").
    - intros _. iIntros "(_ & HO & HP & HL & Hrest)".
      iApply wp_skip_seq. iApply Htail.
      iApply ("Hrest" with "HO HP HL").
  Qed.

  Theorem wp_stock_search_assign_after_mode (solver a r : ptr) qo qp level
      (P : mpred) (Q : ptr -> epred) :
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let Proxy := stock_mode_proxyR solver qp in
    let Level := stock_trail_levelR solver level in
    (forall ρ, _this ρ = solver -> _local ρ "lit" = a -> _local ρ "reason" = r ->
      denoteModule stock_propagation_tu ** O ** Proxy ** Level ** P
      |-- wp_block stock_propagation_tu ρ (skipn 3 stock_assign_body) (Kmeth Q)) ->
    denoteModule stock_propagation_tu ** O ** Proxy ** Level ** P
    |-- wp_method stock_propagation_tu stock_search_assign_ast [solver; a; r] Q.
  Proof.
    (* The suffix is checked with the actual method exit continuation. *)
    intros O Proxy Level Hsuffix. iIntros "(#Hmod & HO & HP & HL & Hstate)".
    iApply wp_method_intro. unfold stock_search_assign_ast. cbn -[stock_assign_body]. iNext. iApply wp_seq.
    rewrite stock_assign_mode_prefix_in_tu.
    iApply (wp_block_frame with "[] [HO HP HL Hstate]"); [iIntros (rt); iApply Kmeth_to_Kcleanup|].
    iApply (wp_stock_assign_mode_prefix with "[$Hmod $HO $HP $HL Hstate]"); [reflexivity|].
    iIntros "HO HP HL". iApply (Hsuffix with "[$Hmod $HO $HP $HL $Hstate]"); reflexivity.
  Qed.
End StockReleaseMode.

Section StockTrailLevelCalls.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Definition stock_assign_reason_expr :=
    Ecast Cl2r (Eglobal stock_decision_reason_name stock_clause_ptr).

  Local Lemma wp_stock_assign_literal_arg ρ (plit : ptr) literal K :
    _local ρ "lit" = plit ->
    let Lit := (plit |-> primR Tint 1$m (Vint literal))%I in
    Lit ** (Forall arg : ptr, Lit -* arg |-> primR Tint 1$m (Vint literal) -* K arg FreeTemps.id)
    |-- call.wp_arg stock_propagation_tu ρ Tint (stock_read_local_int "lit") K.
  Proof.
    intros Hlit Lit. iIntros "[HI HK]". cbn [call.wp_arg]. iIntros (arg).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    unfold stock_read_local_int. iApply (wp_op_local_int with "[$HI HK]"); [exact Hlit|].
    iIntros "HI Harg". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
    iApply ("HK" with "HI Harg").
  Qed.

  Local Lemma wp_stock_assign_reason_arg ρ qr (reason : ptr) K :
    let Reason := stock_decision_reasonR qr reason in
    Reason ** (Forall arg : ptr, Reason -* arg |-> primR stock_clause_ptr 1$m (Vptr reason) -* K arg FreeTemps.id)
    |-- call.wp_arg stock_propagation_tu ρ stock_clause_ptr stock_assign_reason_expr K.
  Proof.
    intros Reason. iIntros "[HR HK]". cbn [call.wp_arg]. iIntros (arg).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    unfold stock_assign_reason_expr. iApply (wp_stock_decision_reason with "[$HR HK]").
    iIntros "HR Harg". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
    iApply ("HK" with "HR Harg").
  Qed.

  Local Lemma wp_stock_assign_args ρ (plit : ptr) qr literal (reason : ptr) K :
    _local ρ "lit" = plit ->
    let Lit := (plit |-> primR Tint 1$m (Vint literal))%I in
    let Reason := stock_decision_reasonR qr reason in
    Lit ** Reason ** (Forall (a r : ptr) ft, [| ft_nop stock_propagation_tu ft |] -*
      Lit -* Reason -* a |-> primR Tint 1$m (Vint literal) -*
      r |-> primR stock_clause_ptr 1$m (Vptr reason) -* K [a; r] ft)
    |-- WPE.nd_seqs' 2 [call.wp_arg stock_propagation_tu ρ Tint (stock_read_local_int "lit");
      call.wp_arg stock_propagation_tu ρ stock_clause_ptr stock_assign_reason_expr] K.
  Proof.
    intros Hlit Lit Reason. iIntros "(HI & HR & HK)". simpl.
    iIntros (pre post arg Hargs).
    destruct pre as [|dummy [|extra [|more ?]]]; inversion Hargs; subst post arg; simpl.
    - iApply (wp_stock_assign_literal_arg with "[$HI HR HK]"); [exact Hlit|].
      iIntros (a) "HI HA". iIntros (pre post arg Hargs2).
      destruct pre as [|nested [|rest ?]]; inversion Hargs2; subst post arg; simpl.
      iApply (wp_stock_assign_reason_arg with "[$HR HI HA HK]").
      iIntros (r) "HR HB". iApply ("HK" with "[] HI HR HA HB").
      iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
    - iApply (wp_stock_assign_reason_arg with "[$HR HI HK]").
      iIntros (r) "HR HB". iIntros (pre post arg Hargs2).
      destruct pre as [|nested [|rest ?]]; inversion Hargs2; subst post arg; simpl.
      iApply (wp_stock_assign_literal_arg with "[$HI HR HB HK]"); [exact Hlit|].
      iIntros (a) "HI HA". iApply ("HK" with "[] HI HR HA HB").
      iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Theorem wp_stock_assume_assign ρ (solver plit : ptr) qo qr literal (reason : ptr)
      (Opened After : mpred) (K : Kpred) :
    _this ρ = solver -> _local ρ "lit" = plit ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let Lit (p : ptr) : mpred := (p |-> primR Tint 1$m (Vint literal))%I in
    let Reason := stock_decision_reasonR qr reason in
    (forall (a r : ptr) (Q : ptr -> epred),
      denoteModule stock_propagation_tu ** O ** Lit a **
      r |-> primR stock_clause_ptr 1$m (Vptr reason) ** Reason ** Opened **
      (Forall rp : ptr, O -* Lit a -* r |-> anyR stock_clause_ptr 1$m -* Reason -* After -*
        rp |-> primR Tvoid 1$m Vvoid -* Q rp)
      |-- wp_method stock_propagation_tu stock_search_assign_ast [solver; a; r] Q) ->
    denoteModule stock_propagation_tu ** O ** Lit plit ** Reason ** Opened **
    (O -* Lit plit -* Reason -* After -* K Normal)
    |-- wp stock_propagation_tu ρ stock_assume_assign K.
  Proof.
    intros Hthis Hlit O Lit Reason Hmethod. iIntros "(#Hmod & HO & HI & HR & Hopened & HK)".
    unfold stock_assume_assign, stock_trail_void_call. iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of type_of is_value_type].
    iApply wp_operand_member_call; [reflexivity|]. unfold wp_mcall.
    assert (Hver : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply (wp_this_read_arrow stock_propagation_tu ρ stock_internal_class solver qo false
      with "[$HO HI HR Hopened HK]"); [exact Hthis|].
    iIntros "HO".
    iApply (wp_stock_assign_args with "[$HI $HR HO Hopened HK]"); [exact Hlit|].
    iIntros (a r ft Hft) "HI HR HA HB".
    unfold dispatch. cbn. iNext.
    iApply (denoteModule_wp_mfptr stock_propagation_tu stock_search_assign_name stock_search_assign_ast
      stock_internal_class Tvoid [Tint; stock_clause_ptr] [solver; a; r]
      with "[$Hmod HO HI HR HA HB Hopened HK]");
      [exact stock_search_assign_in_tu|reflexivity|eexists; reflexivity|].
    iApply (Hmethod with "[$Hmod $HO $HA $HB $HR $Hopened HI HK]").
    iIntros (rp) "HO HA HB HR Hafter Hret".
    rewrite -!interp_intro_seq -!interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|]. iFrame "HB".
    iApply (ak_destroy_val stock_propagation_tu (AKInt literal) a). iFrame "HA".
    iApply interp_intro_id. rewrite operand_receive.unlock. iExists Vvoid.
    iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    iApply (ft_nop_seq stock_propagation_tu _ _ Hft (ft_nop_id _)).
    iApply ("HK" with "HO HI HR Hafter").
  Qed.

  Theorem wp_stock_assume_new_level ρ (solver plit : ptr) qo literal
      (Before Opened : mpred) (K : Kpred) :
    _this ρ = solver -> _local ρ "lit" = plit ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let Lit (p : ptr) : mpred := (p |-> primR Tint 1$m (Vint literal))%I in
    (forall (arg : ptr) (Q : ptr -> epred),
      O ** Lit arg ** Before **
      (Forall rp : ptr, O -* Lit arg -* Opened -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
      |-- wp_method stock_decision_tu stock_new_trail_level_ast [solver; arg] Q) ->
    denoteModule stock_decision_tu ** O ** Lit plit ** Before **
    (O -* Lit plit -* Opened -* K Normal)
    |-- wp stock_propagation_tu ρ stock_assume_new_level K.
  Proof.
    intros Hthis Hlit O Lit Hmethod. iIntros "(#Hmod & HO & Hlit & Hbefore & HK)".
    unfold stock_assume_new_level, stock_trail_void_call. iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of type_of is_value_type].
    iApply wp_operand_member_call; [reflexivity|]. unfold wp_mcall.
    assert (Hver : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply (wp_this_read_arrow stock_propagation_tu ρ stock_internal_class solver qo false
      with "[$HO Hlit Hbefore HK]"); [exact Hthis|].
    iIntros "HO". iIntros (pre post e Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post e; simpl.
    iIntros (arg). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    unfold stock_read_local_int. iApply (wp_op_local_int with "[$Hlit HO Hbefore HK]"); [exact Hlit|].
    iIntros "Hlit Harg". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
    unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_decision_tu stock_new_trail_level_name
      stock_new_trail_level_ast stock_internal_class Tvoid [Tint] [solver; arg]
      with "[$Hmod HO Harg Hbefore Hlit HK]");
      [exact stock_new_trail_level_in_tu|reflexivity|eexists; reflexivity|].
    iApply (Hmethod with "[$HO $Harg $Hbefore Hlit HK]").
    iIntros (rp) "HO Harg Hopened Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_propagation_tu
        (zip_with (fun '(ty, _) p => (ty, p)) [(Tint, stock_read_local_int "lit")] [arg])) =
      (FreeTemps.delete None Tint arg >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    iApply (ak_destroy_val stock_propagation_tu (AKInt literal) arg). iFrame "Harg".
    iApply interp_intro_id. rewrite operand_receive.unlock. iExists Vvoid.
    iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    iApply (ft_nop_seq stock_propagation_tu _ _
      (ft_nop_seq _ _ _ (ft_nop_id _) (ft_nop_id _)) (ft_nop_id _)).
    iApply ("HK" with "HO Hlit Hopened").
  Qed.

  Theorem wp_stock_assume_notify_disabled ρ (solver : ptr) qo qf (K : Kpred) :
    _this ρ = solver ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let F := stock_external_disabledR solver qf in
    denoteModule stock_external_tu ** O ** F ** (O -* F -* K Normal)
    |-- wp stock_propagation_tu ρ stock_assume_notify K.
  Proof.
    intros Hthis O F. iIntros "(#Hmod & HO & HF & HK)".
    unfold stock_assume_notify, stock_trail_void_call. iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of type_of is_value_type].
    iApply wp_operand_member_call; [reflexivity|]. unfold wp_mcall.
    assert (Hver : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". simpl.
    iApply (wp_this_read_arrow stock_propagation_tu ρ stock_internal_class solver qo false
      with "[$HO HF HK]"); [exact Hthis|].
    iIntros "HO". simpl. iNext.
    iApply (denoteModule_wp_mfptr stock_external_tu stock_notify_decision_name
      stock_notify_decision_ast stock_internal_class Tvoid [] [solver]
      with "[$Hmod HO HF HK]"); [exact stock_notify_decision_in_tu|reflexivity|eexists; reflexivity|].
    iApply (wp_stock_notify_decision_disabled with "[$HO $HF HK]").
    iIntros (rp) "HO HF Hret". iApply interp_intro_id.
    rewrite operand_receive.unlock. iExists Vvoid.
    iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    iApply (ft_nop_seq stock_propagation_tu _ _ (ft_nop_id _) (ft_nop_id _)).
    iApply ("HK" with "HO HF").
  Qed.

  Definition stock_decision_assignment_suffix (solver : ptr) qo qp qr level literal (reason : ptr)
      (Opened After : mpred) : Prop :=
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let Proxy := stock_mode_proxyR solver qp in
    let Reason := stock_decision_reasonR qr reason in
    let Level := stock_trail_levelR solver level in
    let Lit (p : ptr) : mpred := (p |-> primR Tint 1$m (Vint literal))%I in
    forall ρ (a r : ptr) (Qassign : ptr -> epred),
      _this ρ = solver -> _local ρ "lit" = a -> _local ρ "reason" = r ->
      denoteModule stock_propagation_tu ** O ** Proxy ** Level **
      Lit a ** r |-> primR stock_clause_ptr 1$m (Vptr reason) ** Reason ** Opened **
      (Forall rp : ptr, O -* Lit a -* r |-> anyR stock_clause_ptr 1$m -* Reason -* (Proxy ** Level ** After) -*
        rp |-> primR Tvoid 1$m Vvoid -* Qassign rp)
      |-- wp_block stock_propagation_tu ρ (skipn 3 stock_assign_body) (Kmeth Qassign).

  Theorem wp_stock_search_assume_decision_without_external (solver plit : ptr) qo qp qf qr level literal (reason : ptr)
      (Before Opened After : mpred) (Q : ptr -> epred) :
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let Proxy := stock_mode_proxyR solver qp in
    let F := stock_external_disabledR solver qf in
    let Reason := stock_decision_reasonR qr reason in
    let Level := stock_trail_levelR solver level in
    let Lit (p : ptr) : mpred := (p |-> primR Tint 1$m (Vint literal))%I in
    (forall (arg : ptr) (Qlevel : ptr -> epred),
      O ** Lit arg ** Before **
      (Forall rp : ptr, O -* Lit arg -* (Level ** Opened) -* rp |-> primR Tvoid 1$m Vvoid -* Qlevel rp)
      |-- wp_method stock_decision_tu stock_new_trail_level_ast [solver; arg] Qlevel) ->
    stock_decision_assignment_suffix solver qo qp qr level literal reason Opened After ->
    denoteModule stock_decision_tu ** denoteModule stock_external_tu ** denoteModule stock_propagation_tu **
    Lit plit ** O ** Proxy ** F ** Reason ** Before **
    (Forall rp : ptr, Lit plit -* O -* Proxy -* F -* Reason -* Level -* After -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_propagation_tu stock_search_assume_ast [solver; plit] Q.
  Proof.
    intros O Proxy F Reason Level Lit Hlevel Hassign.
    set (State P := (denoteModule stock_decision_tu ** denoteModule stock_external_tu **
      denoteModule stock_propagation_tu ** O ** Proxy ** F ** Reason ** P)%I).
    iIntros "(#HD & #HE & #HM & HI & HO & HP & HF & HReason & HB & HQ)".
    iApply (wp_stock_search_assume_decision solver plit literal
      (State Before) (State Before) (State (Level ** Opened)%I) (State (Level ** Opened)%I)
      (State (Level ** After)%I) Q
      with "[$HI HO HP HF HReason HB HQ]").
    - intros ρ K Hthis _. iIntros "(HI & (#HD & #HE & #HM & HO & HP & HF & HReason & HB) & HK)".
      iApply (wp_stock_search_mode_call ρ solver qo qp K with "[$HM $HO $HP HI HF HReason HB HK]");
        [exact Hthis|].
      iIntros "HO HP". iApply ("HK" with "HI [$HD $HE $HM $HO $HP $HF $HReason $HB]").
    - intros ρ K Hthis Hlit. iIntros "(HI & (#HD & #HE & #HM & HO & HP & HF & HReason & HB) & HK)".
      iApply (wp_stock_assume_new_level ρ solver plit qo literal Before (Level ** Opened)%I K
        with "[$HD $HO $HI $HB HP HF HReason HK]"); [exact Hthis|exact Hlit|exact Hlevel|].
      iIntros "HO HI HR". iApply ("HK" with "HI [$HD $HE $HM $HO $HP $HF $HReason $HR]").
    - intros ρ K Hthis _. iIntros "(HI & (#HD & #HE & #HM & HO & HP & HF & HReason & HR) & HK)".
      iApply (wp_stock_assume_notify_disabled ρ solver qo qf K with "[$HE $HO $HF HI HP HReason HR HK]");
        [exact Hthis|].
      iIntros "HO HF". iApply ("HK" with "HI [$HD $HE $HM $HO $HP $HF $HReason $HR]").
    - intros ρ K Hthis Hlit. iIntros "(HI & (#HD & #HE & #HM & HO & HP & HF & HReason & HR) & HK)".
      iApply (wp_stock_assume_assign ρ solver plit qo qr literal reason
        (Proxy ** Level ** Opened)%I (Proxy ** Level ** After)%I K
        with "[$HM $HO $HI $HReason $HP $HR HF HK]"); [exact Hthis|exact Hlit| |].
      { intros a r Qassign. iIntros "(#HM & HO & HA & HB & HReason & (HP & HL & Hopened) & Hreturn)".
        set (Rest := (Lit a ** r |-> primR stock_clause_ptr 1$m (Vptr reason) ** Reason ** Opened **
          (Forall rp : ptr, O -* Lit a -* r |-> anyR stock_clause_ptr 1$m -* Reason -*
            (Proxy ** Level ** After) -* rp |-> primR Tvoid 1$m Vvoid -* Qassign rp))%I).
        iApply (wp_stock_search_assign_after_mode solver a r qo qp level Rest Qassign
          with "[$HM $HO $HP $HL HA HB HReason Hopened Hreturn]").
        - intros ρ' Hthis' Hlit' Hreason'.
          apply Hassign; assumption.
        - unfold Rest. iFrame. }
      iIntros "HO HI HReason [HP HA]". iApply ("HK" with "HI [$HD $HE $HM $HO $HP $HF $HReason $HA]").
    - iSplitL "HO HP HF HReason HB"; [unfold State; iFrame "#∗"|].
      iIntros (rp) "HI (_ & _ & _ & HO & HP & HF & HReason & HL & HA) Hret".
      iApply ("HQ" with "HI HO HP HF HReason HL HA Hret").
  Qed.
End StockTrailLevelCalls.

Section SpareDecisionLevel.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_search_assume_decision_spare (solver plit trail_buffer control_buffer reason : ptr)
      (address : N) qo qp qf qr qs qb qe qc qcap qbegin qlimit level literal trail_size index capacity
      (After : mpred) (Q : ptr -> epred) :
    0 <= level < 2147483647 -> is_Some (size_of σ Tint) -> 0 <= trail_size <= 2147483647 ->
    size_of σ stock_level_type = Some 16%N -> align_of stock_level_type = Some 4%N ->
    0 <= index < capacity /\ capacity <= 9223372036854775807 ->
    ptr_vaddr control_buffer = Some address ->
    let control := stock_trail_control_address solver in
    let slot := control_buffer .[ stock_level_type ! index ] in
    let next := control_buffer .[ stock_level_type ! (index + 1) ] in
    slot <> nullptr ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let V := stock_trail_extentR solver trail_buffer qs qb qe trail_size in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    let C := (control |-> structR stock_control_vector_class qc$m)%I in
    let Cap := (stock_control_capacity_address control |-> structR stock_control_capacity_class qcap$m)%I in
    let H := stock_control_annotation_headerR control control_buffer qbegin qlimit index capacity in
    let Before := (denoteModule stock_decision_tu ** stock_trail_levelR solver level ** V ** C ** Cap **
      stock_control_endR control slot 1 ** H ** stock_control_new_slotR slot **
      reference_to stock_control_move_type (_global stock_control_move_name) ** stock_control_construct_symbols **
      reference_to (Tnamed stock_level_allocator_class) (stock_control_allocator_ptr control))%I in
    let Opened := (Exists object : ptr, V ** C ** Cap ** stock_control_endR control next 1 ** H **
      stock_level_constructedR slot object literal trail_size 0 2147483647)%I in
    let Proxy := stock_mode_proxyR solver qp in
    let F := stock_external_disabledR solver qf in
    let Reason := stock_decision_reasonR qr reason in
    stock_decision_assignment_suffix solver qo qp qr (level + 1) literal reason Opened After ->
    denoteModule stock_decision_tu ** denoteModule stock_external_tu ** denoteModule stock_propagation_tu **
    I ** O ** Proxy ** F ** Reason ** Before **
    (Forall rp : ptr, I -* O -* Proxy -* F -* Reason -* stock_trail_levelR solver (level + 1) -* After -*
      rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_propagation_tu stock_search_assume_ast [solver; plit] Q.
  Proof.
    intros Hlevel Htsize Htrail Hsize Halign Hbounds Haddress control slot next Hnonnull O V I C Cap H
      Before Opened Proxy F Reason Hassign.
    apply (wp_stock_search_assume_decision_without_external solver plit qo qp qf qr
      (level + 1) literal reason Before Opened After Q); [|exact Hassign].
    intros arg Qlevel.
    iIntros "(HO & HI & (#Hmod & HL & HV & HC & HCap & HE & HH & Hraw & #Hmove & #Hconstruct & #Halloc) & HK)".
    iApply (wp_stock_new_trail_level_spare solver arg trail_buffer control_buffer address qo qs qb qe qc qcap
      qbegin qlimit level literal trail_size index capacity Qlevel
      with "[$HO $HL $HV $HI $HC $HCap $HE $HH $Hraw $Hmove Hmod Hconstruct Halloc HK]");
      [exact Hlevel|exact Htsize|exact Htrail|exact Hsize|exact Halign|exact Hbounds|exact Haddress|exact Hnonnull|].
    iSplitR; [iExact "Hmod"|].
    iSplitR; [iExact "Hconstruct"|]. iFrame "Halloc".
    iIntros (object rp) "HO HL HV HI HC HCap HE HH HEntry HRet".
    iApply ("HK" with "HO HI [HL HV HC HCap HE HH HEntry] HRet").
    iFrame "HL". unfold Opened. iExists object. iFrame.
  Qed.
End SpareDecisionLevel.

Definition stock_assign_vidx_call :=
  Emember_call true
    (inl (stock_vidx_name, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint])))
    (Ecast (Cnoop (Tptr (Tconst (Tnamed stock_internal_class)))) stock_decision_this)
    [stock_read_local_int "lit"].
Definition stock_assign_external_field :=
  Emember true stock_decision_this (field_name.Id "external_reason") false stock_clause_ptr.
Definition stock_assign_current_reason := Ecast Cl2r (Evar "reason" stock_clause_ptr).
Definition stock_assign_from_external :=
  Ebinop Beq stock_assign_current_reason (Ecast Cl2r stock_assign_external_field) Tbool.
Definition stock_assign_index_decl :=
  Sdecl [Dvar "idx" (Tconst Tint) (Some stock_assign_vidx_call)].
Definition stock_assign_external_decl :=
  Sdecl [Dvar "from_external" (Tconst Tbool) (Some stock_assign_from_external)].

Lemma stock_assign_locals_in_tu :
  skipn 3 stock_assign_body =
    stock_assign_index_decl :: stock_assign_external_decl :: release_assert :: release_assert ::
      skipn 7 stock_assign_body.
Proof. vm_compute. reflexivity. Qed.

Section AssignmentLocals.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_assign_external_reasonR (solver : ptr) q (external : ptr) :=
    (solver ,, _field (Field stock_internal_class (field_name.Id "external_reason"))
      |-> primR stock_clause_ptr q$m (Vptr external))%I.

  Local Lemma wp_stock_assign_vidx ρ (solver plit : ptr) qo literal K :
    _this ρ = solver -> _local ρ "lit" = plit -> -2147483647 <= literal <= 2147483647 ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    denoteModule stock_caller_tu ** O ** I **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* O -* I -* K (Vint (Z.abs literal)) ft)
    |-- wp_operand stock_propagation_tu ρ stock_assign_vidx_call K.
  Proof.
    intros Hthis Hlit Hbounds O I. iIntros "(#Hmod & HO & HI & HK)".
    unfold stock_assign_vidx_call, stock_read_local_int.
    iApply (wp_stock_const_int_call stock_propagation_tu ρ solver plit qo 1 literal "lit"
      stock_vidx_name stock_vidx_ast Tint (Z.abs literal) True%I with "[$Hmod $HO $HI HK]");
      [reflexivity|exact Hthis|exact Hlit|apply stock_vidx_in_tu|reflexivity|eexists; reflexivity|
       reflexivity|reflexivity| |].
    - intros arg Q. iIntros "(HO & _ & HA & HK)".
      iApply (wp_stock_vidx solver arg 1 literal with "[$HA HO HK]"); [exact Hbounds|].
      iIntros (rp) "HA Hret". iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hret".
      iApply ("HK" with "HO [] HA Hret"). done.
    - iIntros (ft Hft) "HO _ HI". iApply ("HK" with "[%] HO HI"); exact Hft.
  Qed.

  Local Lemma wp_stock_assign_read_reason ρ (pr reason : ptr) K :
    _local ρ "reason" = pr ->
    let R := (pr |-> primR stock_clause_ptr 1$m (Vptr reason))%I in
    R ** (R -* K (Vptr reason) FreeTemps.id)
    |-- wp_operand stock_propagation_tu ρ stock_assign_current_reason K.
  Proof.
    intros Hlocal R. iIntros "[HR HK]". unfold stock_assign_current_reason.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_var. rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to stock_clause_ptr pr) with "HR") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vptr reason). iSplit.
    - iExists (cQp.mk false 1). iFrame "HR".
    - iApply ("HK" with "HR").
  Qed.

  Local Lemma wp_stock_assign_read_external ρ (solver external : ptr) qo qe K :
    _this ρ = solver ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let E := stock_assign_external_reasonR solver qe external in
    O ** E ** (O -* E -* K (Vptr external) FreeTemps.id)
    |-- wp_operand stock_propagation_tu ρ (Ecast Cl2r stock_assign_external_field) K.
  Proof.
    intros Hthis O E. iIntros "(HO & HE & HK)". unfold stock_assign_external_field, stock_decision_this.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_propagation_tu ρ stock_internal_class solver qo false
      with "[$HO HE HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to stock_clause_ptr _) with "HE") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vptr external). iSplit.
    - iExists (cQp.mk false qe). iFrame "HE".
    - iApply ("HK" with "HO HE").
  Qed.

  Lemma wp_stock_assign_from_external ρ (solver pr reason external : ptr) qo qe equal K :
    _this ρ = solver -> _local ρ "reason" = pr ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let R := (pr |-> primR stock_clause_ptr 1$m (Vptr reason))%I in
    let E := stock_assign_external_reasonR solver qe external in
    ptr_comparable reason external equal ** O ** R ** E **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* O -* R -* E -* K (Vbool equal) ft)
    |-- wp_operand stock_propagation_tu ρ stock_assign_from_external K.
  Proof.
    intros Hthis Hlocal O R E. iIntros "(Hcmp & HO & HR & HE & HK)".
    iDestruct (observe (has_type (Vptr reason) stock_clause_ptr) with "HR") as "#HRType".
    iDestruct (observe (has_type (Vptr external) stock_clause_ptr) with "HE") as "#HEType".
    assert (Hcmp : (ptr_comparable reason external equal ** has_type (Vptr reason) stock_clause_ptr **
      has_type (Vptr external) stock_clause_ptr)%I |--
      eval_binop stock_propagation_tu Beq stock_clause_ptr stock_clause_ptr Tbool
        (Vptr reason) (Vptr external) (Vbool equal) ** True).
    { iIntros "H". iSplitL "H"; [|done]. iRight.
      iAssert (eval_binop_impure stock_propagation_tu Beq stock_clause_ptr stock_clause_ptr Tbool
        (Vptr reason) (Vptr external) (Vbool equal) ** True)%I with "[H]" as "H".
      { unfold stock_clause_ptr. rewrite -eval_ptr_eq. iExact "H". }
      iDestruct "H" as "[$ _]". }
    unfold stock_assign_from_external. iApply wp_operand_binop; [reflexivity|].
    iApply eval2_intro. iSplit.
    - iApply (wp_stock_assign_read_reason with "[$HR Hcmp HO HE HK]"); [exact Hlocal|].
      iIntros "HR". iApply (wp_stock_assign_read_external with "[$HO $HE Hcmp HR HK]"); [exact Hthis|].
      iIntros "HO HE". iExists (Vbool equal). iSplitL "Hcmp".
      + iApply Hcmp. iFrame "Hcmp #".
      + iApply ("HK" with "[] HO HR HE").
        iPureIntro. apply ft_nop_seq; apply ft_nop_id.
    - iApply (wp_stock_assign_read_external with "[$HO $HE Hcmp HR HK]"); [exact Hthis|].
      iIntros "HO HE". iApply (wp_stock_assign_read_reason with "[$HR Hcmp HO HE HK]"); [exact Hlocal|].
      iIntros "HR". iExists (Vbool equal). iSplitL "Hcmp".
      + iApply Hcmp. iFrame "Hcmp #".
      + iApply ("HK" with "[] HO HR HE").
        iPureIntro. apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Definition stock_assign_local_scope name ty (slot : ptr) (K : Kpred) :=
    Kfree stock_propagation_tu (FreeTemps.id >*> FreeTemps.delete (Some name) (Tconst ty) slot)%free K.

  Theorem wp_stock_assign_bind_locals ρ (solver plit pr reason external : ptr) qo qe literal equal (K : Kpred) :
    _this ρ = solver -> _local ρ "lit" = plit -> _local ρ "reason" = pr ->
    -2147483647 <= literal <= 2147483647 ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    let R := (pr |-> primR stock_clause_ptr 1$m (Vptr reason))%I in
    let E := stock_assign_external_reasonR solver qe external in
    denoteModule stock_caller_tu ** ptr_comparable reason external equal ** O ** I ** R ** E **
    (Forall (idx from_external : ptr), O -* I -* R -* E -*
      idx |-> primR Tint 1$c (Vint (Z.abs literal)) -*
      from_external |-> primR Tbool 1$c (Vbool equal) -*
      wp_block stock_propagation_tu (Rbind "from_external" from_external (Rbind "idx" idx ρ))
        (skipn 7 stock_assign_body)
        (stock_assign_local_scope "from_external" Tbool from_external
          (stock_assign_local_scope "idx" Tint idx K)))
    |-- wp_block stock_propagation_tu ρ (skipn 3 stock_assign_body) K.
  Proof.
    intros Hthis Hlit Hreason Hbounds O I R E.
    iIntros "(#Hmod & Hcmp & HO & HI & HR & HE & HK)".
    rewrite stock_assign_locals_in_tu wp_block_unfold.
    unfold stock_assign_index_decl. rewrite wp_decls_eq /=.
    iModIntro. iNext. iIntros (idx).
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    iApply (wp_stock_assign_vidx with "[$Hmod $HO $HI Hcmp HR HE HK]");
      [exact Hthis|exact Hlit|exact Hbounds|].
    iIntros (ft Hft) "HO HI Hidx". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hidx".
    iApply Hft. do 2 iModIntro. iNext. iModIntro.
    rewrite wp_block_unfold. unfold stock_assign_external_decl. rewrite wp_decls_eq /=.
    iModIntro. iNext. iIntros (from_external).
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    iApply (wp_stock_assign_from_external with "[$Hcmp $HO $HR $HE HI Hidx HK]");
      [exact Hthis|exact Hreason|].
    iIntros (ft' Hft') "HO HR HE Hext".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hext".
    iApply Hft'. do 2 iModIntro. iNext. iModIntro.
    iApply wp_stock_release_assert. iApply wp_stock_release_assert.
    iApply ("HK" with "HO HI HR HE Hidx Hext").
  Qed.

  Theorem stock_decision_assignment_suffix_after_locals (solver reason external : ptr)
      qo qp qr qe level literal equal (Opened After : mpred) :
    -2147483647 <= literal <= 2147483647 ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let Proxy := stock_mode_proxyR solver qp in
    let Level := stock_trail_levelR solver level in
    let Reason := stock_decision_reasonR qr reason in
    let E := stock_assign_external_reasonR solver qe external in
    let Lit (p : ptr) : mpred := (p |-> primR Tint 1$m (Vint literal))%I in
    (forall ρ (a r idx from_external : ptr) (Q : ptr -> epred),
      _this ρ = solver -> _local ρ "lit" = a -> _local ρ "reason" = r ->
      denoteModule stock_propagation_tu ** O ** Proxy ** Level ** Lit a **
      r |-> primR stock_clause_ptr 1$m (Vptr reason) ** Reason ** E ** Opened **
      idx |-> primR Tint 1$c (Vint (Z.abs literal)) **
      from_external |-> primR Tbool 1$c (Vbool equal) **
      (Forall rp : ptr, O -* Lit a -* r |-> anyR stock_clause_ptr 1$m -* Reason -*
        (Proxy ** Level ** After) -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
      |-- wp_block stock_propagation_tu (Rbind "from_external" from_external (Rbind "idx" idx ρ))
        (skipn 7 stock_assign_body)
        (stock_assign_local_scope "from_external" Tbool from_external
          (stock_assign_local_scope "idx" Tint idx (Kmeth Q)))) ->
    stock_decision_assignment_suffix solver qo qp qr level literal reason
      (denoteModule stock_caller_tu ** ptr_comparable reason external equal ** E ** Opened)%I After.
  Proof.
    intros Hbounds O Proxy Level Reason E Lit Hrest.
    intros ρ a r Q Hthis Hlit Hreason.
    iIntros "(#HM & HO & HP & HL & HI & HR & HG & (#HC & Hcmp & HE & Hopened) & HK)".
    iApply (wp_stock_assign_bind_locals with "[$HC $Hcmp $HO $HI $HR $HE HP HL HG Hopened HK]");
      [exact Hthis|exact Hlit|exact Hreason|exact Hbounds|].
    iIntros (idx from_external) "HO HI HR HE Hidx Hext".
    iApply (Hrest ρ a r idx from_external Q Hthis Hlit Hreason
      with "[$HM $HO $HP $HL $HI $HR $HG $HE $Hopened $Hidx $Hext $HK]").
  Qed.
End AssignmentLocals.

Definition stock_var_class : globname := "CaDiCaL::Var"%cpp_name.
Definition stock_var_type := Tnamed stock_var_class.
Definition stock_var_ref := Tref stock_var_type.
Definition stock_var_vector_class : globname :=
  Ninst "std::__1::vector"%cpp_name
    [Atype stock_var_type; Atype (Tnamed (Ninst "std::__1::allocator"%cpp_name [Atype stock_var_type]))].
Definition stock_var_vector_index_name : obj_name :=
  Nscoped stock_var_vector_class (Nop function_qualifiers.N OOSubscript [Tulong]).
Definition stock_var_vector_index_ast :=
  indexed_buffer_method stock_var_vector_class stock_var_type "__begin_" "__n" exception_spec.NoThrow.
Definition stock_var_table_field :=
  Emember true stock_decision_this (field_name.Id "vtab") false (Tnamed stock_var_vector_class).
Definition stock_var_unsigned_index := Ecast (Cintegral Tulong) stock_assign_vidx_call.
Definition stock_var_table_subscript :=
  Eoperator_call OOSubscript
    (operator_impl.MFunc stock_var_vector_index_name Direct
      (Tfunction (@FunctionType type CC_C Ar_Definite stock_var_ref [Tulong])))
    [stock_var_table_field; stock_var_unsigned_index].
Definition stock_internal_var_name : obj_name := "CaDiCaL::Internal::var(int)"%cpp_name.
Definition stock_internal_var_ast :=
  Build_Method stock_var_ref stock_internal_class QM [("lit"%pstring, Tint)]
    CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq [Sreturn (Some stock_var_table_subscript)]))).
Definition stock_assign_var_call :=
  Emember_call true
    (inl (stock_internal_var_name, Direct, Tfunction (@FunctionType type CC_C Ar_Definite stock_var_ref [Tint])))
    stock_decision_this [Ecast Cl2r (Evar "idx" (Tconst Tint))].
Definition stock_assign_var_decl := Sdecl [Dvar "v" stock_var_ref (Some stock_assign_var_call)].

Lemma stock_var_vector_index_in_tu :
  stock_propagation_tu.(symbols) !! stock_var_vector_index_name = Some (Omethod stock_var_vector_index_ast).
Proof. vm_compute. reflexivity. Qed.

Lemma stock_internal_var_in_tu :
  stock_propagation_tu.(symbols) !! stock_internal_var_name = Some (Omethod stock_internal_var_ast).
Proof. vm_compute. reflexivity. Qed.

Lemma stock_assign_var_decl_in_tu :
  skipn 7 stock_assign_body = stock_assign_var_decl :: skipn 8 stock_assign_body.
Proof. vm_compute. reflexivity. Qed.

Section AssignmentVariable.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_var_table_address (solver : ptr) :=
    solver ,, _field (Field stock_internal_class (field_name.Id "vtab")).
  Definition stock_var_tableR (solver buffer : ptr) qv qb qe count :=
    stock_libcpp_vector_extentR stock_var_vector_class stock_var_type
      (stock_var_table_address solver) buffer qv qb qe count.

  Local Lemma wp_stock_var_table_field ρ (solver : ptr) qo K :
    _this ρ = solver ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let addr := stock_var_table_address solver in
    O ** reference_to (Tnamed stock_var_vector_class) addr ** (O -* K addr FreeTemps.id)
    |-- wp_lval stock_propagation_tu ρ stock_var_table_field K.
  Proof.
    intros Hthis O addr. iIntros "(HO & #Href & HK)".
    unfold stock_var_table_field, stock_decision_this. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_propagation_tu ρ stock_internal_class solver qo false
      with "[$HO HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers]. iSplitR; [iExact "Href"|].
    iApply ("HK" with "HO").
  Qed.

  Local Lemma wp_stock_var_unsigned_index ρ (solver plit : ptr) qo literal K :
    _this ρ = solver -> _local ρ "lit" = plit -> -2147483647 <= literal <= 2147483647 ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    denoteModule stock_caller_tu ** O ** I **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* O -* I -* K (Vint (Z.abs literal)) ft)
    |-- wp_operand stock_propagation_tu ρ stock_var_unsigned_index K.
  Proof.
    intros Hthis Hlit Hbounds O I. iIntros "(#HB & HO & HI & HK)".
    unfold stock_var_unsigned_index. iApply wp_operand_cast_integral.
    iApply (wp_stock_assign_vidx with "[$HB $HO $HI HK]"); [exact Hthis|exact Hlit|exact Hbounds|].
    iIntros (ft Hft) "HO HI". iExists (Vint (Z.abs literal)). iSplitR.
    - iPureIntro. unfold conv_int. split.
      + rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia.
      + cbn [representation_type]. unfold to_unsigned. f_equal. symmetry. apply Z.mod_small. cbn. lia.
    - iApply ("HK" with "[%] HO HI"); exact Hft.
  Qed.

  Local Lemma wp_stock_var_table_subscript ρ (solver plit buffer : ptr) qo qv qb qe literal count K :
    _this ρ = solver -> _local ρ "lit" = plit -> -2147483647 <= literal <= 2147483647 ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    let V := stock_var_tableR solver buffer qv qb qe count in
    let slot := buffer .[ stock_var_type ! Z.abs literal ] in
    denoteModule stock_caller_tu ** denoteModule stock_propagation_tu ** O ** I ** V **
    reference_to stock_var_type slot **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* O -* I -* V -* K slot ft)
    |-- wp_lval stock_propagation_tu ρ stock_var_table_subscript K.
  Proof.
    intros Hthis Hlit Hbounds O I V slot.
    iIntros "(#HB & #HM & HO & HI & HV & #Hslot & HK)".
    iAssert (reference_to (Tnamed stock_var_vector_class) (stock_var_table_address solver))%I
      with "[HV]" as "#HvecRef".
    { unfold V, stock_var_tableR, stock_libcpp_vector_extentR.
      iDestruct "HV" as "[HV _]". unfold indexed_bufferR. rewrite _at_sep.
      iDestruct "HV" as "[HV _]". iApply (structR_reference_to with "HV"). }
    unfold stock_var_table_subscript. iApply wp_lval_operator_call. unfold wp_operator_call.
    assert (Hversion : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hversion. iIntros "_". unfold wp_mcall. iIntros "_".
    unfold wp_args. cbn. unfold WPE.Mseq. cbn [read_arrow].
    iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_var_table_field with "[$HO $HvecRef HI HV HK]"); [exact Hthis|].
    iIntros "HO". iIntros (pre post e Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post e; simpl.
    iIntros (arg). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_var_unsigned_index with "[$HB $HO $HI HV HK]"); [exact Hthis|exact Hlit|exact Hbounds|].
    iIntros (ft Hft) "HO HI Harg". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
    unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_propagation_tu stock_var_vector_index_name stock_var_vector_index_ast
      stock_var_vector_class stock_var_ref [Tulong] [stock_var_table_address solver; arg]
      with "[$HM HV Harg HO HI HK]");
      [exact stock_var_vector_index_in_tu|reflexivity|eexists; reflexivity|].
    iDestruct "HV" as "[HV Hend]".
    iApply (wp_indexed_buffer_method stock_propagation_tu stock_var_vector_class stock_var_type
      "__begin_" "__n" exception_spec.NoThrow _ buffer arg qv qb 1 (Z.abs literal)
      with "[$HV $Harg $Hslot HO HI Hend HK]"); [reflexivity|].
    iIntros (rp) "HV Harg Hret".
    assert (Hdestroy : FreeTemps.seqs_rev (early_destroy stock_propagation_tu
      (zip_with (fun '(ty, _) p => (ty, p)) [(Tulong, stock_var_unsigned_index)] [arg])) =
      (FreeTemps.delete None Tulong arg >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Harg". iFrame "Harg".
    iApply interp_intro_id. iExists slot. iFrame "Hret".
    iApply ("HK" with "[] HO HI [$HV $Hend]").
    iPureIntro. repeat apply ft_nop_seq; first [exact Hft|apply ft_nop_id].
  Qed.

  Theorem wp_stock_internal_var (solver plit buffer : ptr) qo qv qb qe literal count (Q : ptr -> epred) :
    -2147483647 <= literal <= 2147483647 ->
    Z.abs literal < count ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    let V := stock_var_tableR solver buffer qv qb qe count in
    let slot := buffer .[ stock_var_type ! Z.abs literal ] in
    denoteModule stock_caller_tu ** denoteModule stock_propagation_tu ** O ** I ** V **
    reference_to stock_var_type slot **
    (Forall rp : ptr, O -* I -* V -* rp |-> primR stock_var_ref 1$m (Vref slot) -* Q rp)
    |-- wp_method stock_propagation_tu stock_internal_var_ast [solver; plit] Q.
  Proof.
    intros Hbounds Hcount O I V slot. iIntros "(#HB & #HM & HO & HI & HV & #Hslot & HQ)".
    iApply wp_method_intro. unfold stock_internal_var_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro. cbn [qual_norm]. iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_var_table_subscript with "[$HB $HM $HO $HI $HV $Hslot HQ]");
      [reflexivity|reflexivity|exact Hbounds|].
    iIntros (ft Hft) "HO HI HV Hret". iApply Hft. iNext.
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. simpl. iNext. iApply ("HQ" with "HO HI HV Hret").
  Qed.

  Local Lemma wp_stock_assign_read_idx ρ (pidx : ptr) index K :
    _local ρ "idx" = pidx ->
    let I := (pidx |-> primR Tint 1$c (Vint index))%I in
    I ** (I -* K (Vint index) FreeTemps.id)
    |-- wp_operand stock_propagation_tu ρ (Ecast Cl2r (Evar "idx" (Tconst Tint))) K.
  Proof.
    intros Hlocal I. iIntros "[HI HK]".
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_var. rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tint pidx) with "HI") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vint index). iSplit.
    - iExists (cQp.mk true 1). iFrame "HI".
    - iApply ("HK" with "HI").
  Qed.

  Lemma wp_stock_assign_var_call ρ (solver pidx buffer : ptr) qo qv qb qe index count K :
    _this ρ = solver -> _local ρ "idx" = pidx -> 0 <= index <= 2147483647 -> index < count ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let I := (pidx |-> primR Tint 1$c (Vint index))%I in
    let V := stock_var_tableR solver buffer qv qb qe count in
    let slot := buffer .[ stock_var_type ! index ] in
    denoteModule stock_caller_tu ** denoteModule stock_propagation_tu ** O ** I ** V **
    reference_to stock_var_type slot **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* O -* I -* V -* K slot ft)
    |-- wp_lval stock_propagation_tu ρ stock_assign_var_call K.
  Proof.
    intros Hthis Hidx Hbounds Hcount O I V slot.
    assert (Habs : Z.abs index = index) by (apply Z.abs_eq; lia).
    iIntros "(#HB & #HM & HO & HI & HV & #Hslot & HK)".
    unfold stock_assign_var_call. iApply wp_lval_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hversion : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hversion. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply (wp_this_read_arrow stock_propagation_tu ρ stock_internal_class solver qo false
      with "[$HO HI HV HK]"); [exact Hthis|].
    iIntros "HO". iIntros (pre post e Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post e; simpl.
    iIntros (arg). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_assign_read_idx with "[$HI HO HV HK]"); [exact Hidx|].
    iIntros "HI Harg". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
    unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_propagation_tu stock_internal_var_name stock_internal_var_ast
      stock_internal_class stock_var_ref [Tint] [solver; arg] with "[$HM HO HI HV Harg HK]");
      [exact stock_internal_var_in_tu|reflexivity|eexists; reflexivity|].
    iApply (wp_stock_internal_var solver arg buffer qo qv qb qe index count
      with "[$HB $HM $HO $HV $Harg HI HK]"); [lia|now rewrite Habs|].
    rewrite Habs. iSplitR; [iExact "Hslot"|].
    iIntros (rp) "HO Harg HV Hret".
    assert (Hdestroy : FreeTemps.seqs_rev (early_destroy stock_propagation_tu
      (zip_with (fun '(ty, _) p => (ty, p)) [(Tint, Ecast Cl2r (Evar "idx" (Tconst Tint)))] [arg])) =
      (FreeTemps.delete None Tint arg >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    iApply primR_destroy_val_int. iFrame "Harg".
    iApply interp_intro_id. iExists slot. iFrame "Hret".
    iApply ("HK" with "[] HO HI HV").
    iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Theorem wp_stock_assign_bind_var ρ (solver pidx buffer : ptr) qo qv qb qe qvar index count (K : Kpred) :
    _this ρ = solver -> _local ρ "idx" = pidx -> 0 <= index <= 2147483647 -> index < count ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let I := (pidx |-> primR Tint 1$c (Vint index))%I in
    let V := stock_var_tableR solver buffer qv qb qe count in
    let slot := buffer .[ stock_var_type ! index ] in
    let Var := (slot |-> structR stock_var_class qvar$m)%I in
    denoteModule stock_caller_tu ** denoteModule stock_propagation_tu ** O ** I ** V ** Var **
    (Forall ref : ptr, O -* I -* V -* Var -* ref |-> primR stock_var_ref 1$m (Vref slot) -*
      wp_block stock_propagation_tu (Rbind "v" ref ρ) (skipn 8 stock_assign_body)
        (Kfree stock_propagation_tu (FreeTemps.id >*> FreeTemps.delete (Some "v"%pstring) stock_var_ref ref)%free K))
    |-- wp_block stock_propagation_tu ρ (skipn 7 stock_assign_body) K.
  Proof.
    intros Hthis Hidx Hbounds Hcount O I V slot Var.
    iIntros "(#HB & #HM & HO & HI & HV & Hvar & HK)".
    iDestruct (structR_reference_to with "Hvar") as "#Hslot".
    rewrite stock_assign_var_decl_in_tu wp_block_unfold.
    unfold stock_assign_var_decl. rewrite wp_decls_eq /=.
    iModIntro. iNext. iIntros (ref).
    cbn [qual_norm]. iApply wp_initialize_unqualified_intro.
    iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_assign_var_call with "[$HB $HM $HO $HI $HV $Hslot Hvar HK]");
      [exact Hthis|exact Hidx|exact Hbounds|exact Hcount|].
    iIntros (ft Hft) "HO HI HV Href".
    iApply Hft. do 2 iModIntro. iNext. iModIntro.
    iApply ("HK" with "HO HI HV Hvar Href").
  Qed.
End AssignmentVariable.

Definition stock_assign_has_no_reason := Eunop Unot
  (Ecast Cptr2bool stock_assign_current_reason) Tbool.
Definition stock_assign_is_decision := Ebinop Beq stock_assign_current_reason
  (Ecast Cl2r (Eglobal stock_decision_reason_name stock_clause_ptr)) Tbool.
Definition stock_assign_lit_level := Evar "lit_level" Tint.
Definition stock_assign_copy_level := Eassign stock_assign_lit_level
  (Ecast Cl2r (Emember true stock_decision_this (field_name.Id "level") false Tint)) Tint.
Definition stock_assign_clear_reason := Eassign (Evar "reason" stock_clause_ptr)
  (Ecast (Cnull2ptr stock_clause_ptr) (Eint 0 Tint)) stock_clause_ptr.
Definition stock_assign_level_from_reason :=
  Emember_call true
    (inl ("CaDiCaL::Internal::assignment_level(int, CaDiCaL::Clause *)"%cpp_name,
      Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint; stock_clause_ptr])))
    stock_decision_this [stock_read_local_int "lit"; stock_assign_current_reason].
Definition stock_assign_decision_body := Sexpr (Ecomma stock_assign_copy_level stock_assign_clear_reason).
Definition stock_assign_choose_level :=
  Sif None None stock_assign_has_no_reason (Sexpr (Eassign stock_assign_lit_level (Eint 0 Tint) Tint))
    (Sif None None stock_assign_is_decision stock_assign_decision_body
      (Sexpr (Eassign stock_assign_lit_level stock_assign_level_from_reason Tint))).
Definition stock_assign_zero_level :=
  Sif None None (Eunop Unot (Ecast Cint2bool (Ecast Cl2r stock_assign_lit_level)) Tbool)
    (Sexpr stock_assign_clear_reason) Sskip.

Lemma stock_assign_reason_prefix_in_tu :
  skipn 8 stock_assign_body = Sdecl [Dvar "lit_level" Tint None] :: release_assert ::
    stock_assign_choose_level :: stock_assign_zero_level :: skipn 12 stock_assign_body.
Proof. vm_compute. reflexivity. Qed.

Section AssignmentReason.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_assign_decision_test ρ (pr reason : ptr) qr K :
    _local ρ "reason" = pr ->
    let R := (pr |-> primR stock_clause_ptr 1$m (Vptr reason))%I in
    let G := stock_decision_reasonR qr reason in
    R ** G **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* R -* G -* K (Vbool true) ft)
    |-- wp_operand stock_propagation_tu ρ stock_assign_is_decision K.
  Proof.
    intros Hlocal R G. iIntros "(HR & HG & HK)".
    iDestruct (observe (has_type (Vptr reason) stock_clause_ptr) with "HR") as "#HT".
    assert (Heq : has_type (Vptr reason) stock_clause_ptr |--
      eval_binop stock_propagation_tu Beq stock_clause_ptr stock_clause_ptr Tbool
        (Vptr reason) (Vptr reason) (Vbool true) ** True).
    { iIntros "#HT". iSplitR; [|done]. iRight.
      iAssert (eval_binop_impure stock_propagation_tu Beq stock_clause_ptr stock_clause_ptr Tbool
        (Vptr reason) (Vptr reason) (Vbool true) ** True)%I as "H".
      { unfold stock_clause_ptr. rewrite -eval_ptr_eq. iFrame "HT".
        iApply self_ptr_comparable. iApply (has_type_ptr_valid with "HT"). }
      iDestruct "H" as "[$ _]". }
    unfold stock_assign_is_decision. iApply wp_operand_binop; [reflexivity|].
    iApply eval2_intro. iSplit.
    - iApply (wp_stock_assign_read_reason with "[$HR HG HK]"); [exact Hlocal|].
      iIntros "HR". iApply (wp_stock_decision_reason with "[$HG HR HK]"). iIntros "HG".
      iExists (Vbool true). iSplitR; [iApply Heq; iExact "HT"|].
      iApply ("HK" with "[] HR HG"). iPureIntro. apply ft_nop_seq; apply ft_nop_id.
    - iApply (wp_stock_decision_reason with "[$HG HR HK]"). iIntros "HG".
      iApply (wp_stock_assign_read_reason with "[$HR HG HK]"); [exact Hlocal|]. iIntros "HR".
      iExists (Vbool true). iSplitR; [iApply Heq; iExact "HT"|].
      iApply ("HK" with "[] HR HG"). iPureIntro. apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Lemma wp_stock_assign_decision_body ρ (solver pl pr reason : ptr) qo level (K : Kpred) :
    _this ρ = solver -> _local ρ "lit_level" = pl -> _local ρ "reason" = pr ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let L := stock_trail_levelR solver level in
    let R p := (pr |-> primR stock_clause_ptr 1$m (Vptr p))%I in
    O ** L ** R reason ** pl |-> uninitR Tint 1$m **
    (O -* L -* R nullptr -* pl |-> primR Tint 1$m (Vint level) -* K Normal)
    |-- wp stock_propagation_tu ρ stock_assign_decision_body K.
  Proof.
    intros Hthis Hlit Hreason O L R. iIntros "(HO & HL & HR & Hinit & HK)".
    unfold stock_assign_decision_body. iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of is_bf_glvalue]. iApply wp_lval_comma.
    cbn [wp_discard valcat_of is_bf_glvalue]. unfold stock_assign_copy_level, stock_assign_lit_level.
    assert (Hversion : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    iApply wp_lval_assign. rewrite Hversion /=. unfold WPE.Mseq.
    iApply (wp_op_field_int stock_propagation_tu ρ stock_internal_class "level" false solver 1 qo level
      with "[$HL $HO HR Hinit HK]"); [exact Hthis|].
    iIntros "HL HO". iApply wp_lval_var. rewrite Hlit. cbn [read_decl erase_qualifiers].
    iDestruct (observe (type_ptr Tint pl) with "Hinit") as "#HT".
    iAssert (reference_to Tint pl) as "#Href".
    { iApply (reference_to_intro with "[] []").
      - iApply (type_ptr_strict_valid with "HT").
      - rewrite has_type_ptr'. iSplitR.
        + iApply strict_valid_valid. iApply (type_ptr_strict_valid with "HT").
        + iApply (type_ptr_aligned_pure with "HT"). }
    iEval (rewrite uninitR_anyR) in "Hinit".
    iSplitR; [iExact "Href"|]. iFrame "Hinit".
    iIntros "Hnew". iDestruct (tptstoR_primR_int with "Hnew") as "Hnew".
    unfold stock_assign_clear_reason. iApply wp_lval_assign. rewrite Hversion /=. unfold WPE.Mseq.
    iApply wp_operand_cast_null; [reflexivity|].
    cbn [wp_discard valcat_of type_of is_value_type].
    iApply (wp_op_int _ _ 0); [exact int_bound_0|].
    iApply wp_lval_var. rewrite Hreason. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to stock_clause_ptr pr) with "HR") as "#HRref".
    iSplitR; [iExact "HRref"|]. iEval (unfold R; rewrite primR_anyR) in "HR". iFrame "HR".
    iIntros "HR". iEval (rewrite tptsto_fuzzyR_intro tptsto_fuzzyR_Vxxx_primR //) in "HR".
    iAssert (R nullptr)%I with "[$HR]" as "HR".
    assert (Hft : ft_nop stock_propagation_tu
      ((FreeTemps.id >*> FreeTemps.id) >*> (FreeTemps.id >*> FreeTemps.id))%free).
    { repeat apply ft_nop_seq; apply ft_nop_id. }
    iApply Hft. iApply ("HK" with "HO HL HR Hnew").
  Qed.

  Local Lemma wp_stock_assign_positive_level ρ (pl : ptr) level (K : Kpred) :
    _local ρ "lit_level" = pl -> 0 < level ->
    let L := (pl |-> primR Tint 1$m (Vint level))%I in
    L ** (L -* wp_block stock_propagation_tu ρ (skipn 12 stock_assign_body) K)
    |-- wp_block stock_propagation_tu ρ (stock_assign_zero_level :: skipn 12 stock_assign_body) K.
  Proof.
    intros Hlocal Hpositive L.
    unfold stock_assign_zero_level.
    set (P := (L ** (L -* wp_block stock_propagation_tu ρ (skipn 12 stock_assign_body) K))%I).
    eapply (wp_block_if _ _ _ _ _ _ _ false P P).
    - intros Ktest. iIntros "((HL & Hrest) & HK)".
      iApply wp_operand_unop. iApply wp_operand_cast_int2bool.
      unfold stock_assign_lit_level. iApply (wp_op_local_int with "[$HL Hrest HK]"); [exact Hlocal|].
      iIntros "HL". rewrite bool_decide_true; [|lia].
      iExists (Vbool false). iSplitR; [iPureIntro; apply eval_not_bool|].
      iApply ("HK" with "[] [$HL $Hrest]"). iPureIntro. apply ft_nop_id.
    - discriminate.
    - intros _. iApply wp_skip_seq. iIntros "[HL Hrest]". iApply ("Hrest" with "HL").
  Qed.

  Theorem wp_stock_assign_decision_reason ρ (solver pr reason : ptr) qo qr level (K : Kpred) :
    _this ρ = solver -> _local ρ "reason" = pr -> reason <> nullptr -> 0 < level ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let L := stock_trail_levelR solver level in
    let R p := (pr |-> primR stock_clause_ptr 1$m (Vptr p))%I in
    let G := stock_decision_reasonR qr reason in
    O ** L ** R reason ** G **
    (Forall pl : ptr, O -* L -* R nullptr -* G -* pl |-> primR Tint 1$m (Vint level) -*
      wp_block stock_propagation_tu (Rbind "lit_level" pl ρ) (skipn 12 stock_assign_body)
        (Kfree stock_propagation_tu (FreeTemps.id >*> FreeTemps.delete (Some "lit_level"%pstring) Tint pl)%free K))
    |-- wp_block stock_propagation_tu ρ (skipn 8 stock_assign_body) K.
  Proof.
    intros Hthis Hreason Hnonnull Hpositive O L R G. iIntros "(HO & HL & HR & HG & HK)".
    rewrite stock_assign_reason_prefix_in_tu wp_block_unfold wp_decls_eq /=.
    iModIntro. iNext. iIntros (pl).
    iApply default_initialize_intro. cbn. iIntros "Hinit".
    iApply interp_intro_id. do 2 iModIntro. iNext. iModIntro.
    iApply wp_stock_release_assert.
    set (ρ' := Rbind "lit_level" pl ρ).
    set (K' := Kfree stock_propagation_tu
      (FreeTemps.id >*> FreeTemps.delete (Some "lit_level"%pstring) Tint pl)%free K).
    set (P := (O ** L ** R reason ** G ** pl |-> uninitR Tint 1$m **
      (O -* L -* R nullptr -* G -* pl |-> primR Tint 1$m (Vint level) -*
        wp_block stock_propagation_tu ρ' (skipn 12 stock_assign_body) K'))%I).
    unfold stock_assign_choose_level.
    iApply (wp_block_if _ ρ' _ _ _ _ K' false P P).
    - intros Ktest. iIntros "((HO & HL & HR & HG & Hinit & Hrest) & HK)".
      unfold stock_assign_has_no_reason. iApply wp_operand_unop. iApply wp_operand_cast_ptr2bool.
      iApply (wp_stock_assign_read_reason with "[$HR HO HL HG Hinit Hrest HK]"); [exact Hreason|].
      iIntros "HR". rewrite bool_decide_true; [|exact Hnonnull].
      iExists (Vbool false). iSplitR; [iPureIntro; apply eval_not_bool|].
      iApply ("HK" with "[] [$HO $HL $HR $HG $Hinit $Hrest]"). iPureIntro. apply ft_nop_id.
    - discriminate.
    - intros _. iIntros "(HO & HL & HR & HG & Hinit & Hrest)".
      iApply wp_if. cbn [pre_stmt]. iNext. unfold wp_test.
      iApply (wp_stock_assign_decision_test with "[$HR $HG HO HL Hinit Hrest]"); [exact Hreason|].
      iIntros (ft Hft) "HR HG". iApply Hft.
      iApply (wp_stock_assign_decision_body with "[$HO $HL $HR $Hinit HG Hrest]");
        [exact Hthis|reflexivity|exact Hreason|].
      iIntros "HO HL HR Hlocal".
      iApply (wp_stock_assign_positive_level ρ' pl level K' with "[$Hlocal HO HL HR HG Hrest]");
        [reflexivity|exact Hpositive|].
      iIntros "Hlocal". iApply ("Hrest" with "HO HL HR HG Hlocal").
    - unfold P. iFrame. iApply ("HK" $! pl).
  Qed.

  Local Definition stock_assign_var_level_field :=
    Emember false (Evar "v" stock_var_ref) (field_name.Id "level") false Tint.
  Local Definition stock_assign_var_level_write :=
    Sexpr (Eassign stock_assign_var_level_field (Ecast Cl2r stock_assign_lit_level) Tint).

  Lemma stock_assign_var_level_in_tu :
    skipn 12 stock_assign_body = stock_assign_var_level_write :: skipn 13 stock_assign_body.
  Proof. vm_compute. reflexivity. Qed.

  Definition stock_assign_var_field name ty :=
    Emember false (Evar "v" stock_var_ref) (field_name.Id name) false ty.

  Definition stock_var_fieldR (slot : ptr) name ty value :=
    (slot ,, _field (Field stock_var_class (field_name.Id name)) |-> primR ty 1$m value)%I.

  Lemma wp_stock_assign_write_var_in tu ρ (ref slot : ptr) name ty rhs before after
      (P : mpred) (rest : list Stmt) (K : Kpred) :
    language_version tu = lang_version.Cpp17 ->
    _local ρ "v" = ref -> (ty = Tint \/ ty = stock_clause_ptr) -> ~~ is_raw_or_undef after ->
    let R := (ref |-> primR stock_var_ref 1$m (Vref slot))%I in
    (forall K_e, P ** (Forall ft, [| ft_nop tu ft |] -* P -* K_e after ft)
      |-- wp_operand tu ρ rhs K_e) ->
    R ** P ** stock_var_fieldR slot name ty before **
    (R -* P -* stock_var_fieldR slot name ty after -* wp_block tu ρ rest K)
    |-- wp_block tu ρ (Sexpr (Eassign (stock_assign_var_field name ty) rhs ty) :: rest) K.
  Proof.
    intros Hver Href Hty Hvalue R Hrhs. iIntros "(HR & HP & HF & HK)".
    assert (Herase : erase_qualifiers ty = ty).
    { destruct Hty as [Hty | Hty]; subst ty; reflexivity. }
    assert (Hdecl : forall (p : ptr) (K_l : ptr -> mpred),
      read_decl p ty K_l = (reference_to ty p ** K_l p)%I).
    { intros p K_l. destruct Hty as [Hty | Hty]; subst ty; reflexivity. }
    rewrite (wp_block_unfold tu ρ (Sexpr (Eassign (stock_assign_var_field name ty) rhs ty) :: rest) K).
    iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of is_bf_glvalue].
    iApply wp_lval_assign.
    rewrite Hver /=. unfold WPE.Mseq.
    iApply (Hrhs with "[$HP HR HF HK]").
    iIntros (ft Hft) "HP". unfold stock_assign_var_field. iApply wp_lval_member; [reflexivity|].
    cbn [read_arrow]. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_var. rewrite Href. cbn [read_decl erase_qualifiers].
    iExists slot. iSplit.
    { iExists (cQp.mk false 1). iFrame "HR". }
    rewrite Hdecl Herase.
    iDestruct (observe (reference_to ty _) with "HF") as "#Hfield".
    iSplitR; [iExact "Hfield"|].
    iEval (unfold stock_var_fieldR; rewrite primR_anyR) in "HF". iFrame "HF".
    iIntros "HF". iEval (rewrite tptsto_fuzzyR_intro (tptsto_fuzzyR_Vxxx_primR _ _ _ Hvalue)) in "HF".
    iApply (ft_nop_seq tu _ _ (ft_nop_id _) Hft).
    cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono. iApply ("HK" with "HR HP HF").
  Qed.

  Lemma wp_stock_assign_write_var ρ (ref slot : ptr) name ty rhs before after
      (P : mpred) (rest : list Stmt) (K : Kpred) :
    _local ρ "v" = ref -> (ty = Tint \/ ty = stock_clause_ptr) -> ~~ is_raw_or_undef after ->
    let R := (ref |-> primR stock_var_ref 1$m (Vref slot))%I in
    (forall K_e, P ** (Forall ft, [| ft_nop stock_propagation_tu ft |] -* P -* K_e after ft)
      |-- wp_operand stock_propagation_tu ρ rhs K_e) ->
    R ** P ** stock_var_fieldR slot name ty before **
    (R -* P -* stock_var_fieldR slot name ty after -* wp_block stock_propagation_tu ρ rest K)
    |-- wp_block stock_propagation_tu ρ (Sexpr (Eassign (stock_assign_var_field name ty) rhs ty) :: rest) K.
  Proof. apply wp_stock_assign_write_var_in. reflexivity. Qed.

  Definition stock_var_levelR (slot : ptr) level :=
    stock_var_fieldR slot "level" Tint (Vint level).

  Lemma wp_stock_assign_var_level ρ (ref pl slot : ptr) previous level (K : Kpred) :
    _local ρ "v" = ref -> _local ρ "lit_level" = pl ->
    let R := (ref |-> primR stock_var_ref 1$m (Vref slot))%I in
    let L := (pl |-> primR Tint 1$m (Vint level))%I in
    R ** L ** stock_var_levelR slot previous **
    (R -* L -* stock_var_levelR slot level -* wp_block stock_propagation_tu ρ (skipn 13 stock_assign_body) K)
    |-- wp_block stock_propagation_tu ρ (skipn 12 stock_assign_body) K.
  Proof.
    intros Href Hlit R L. iIntros "(HR & HL & HF & HK)".
    rewrite stock_assign_var_level_in_tu.
    iApply (wp_stock_assign_write_var ρ ref slot "level" Tint (Ecast Cl2r stock_assign_lit_level)
      (Vint previous) (Vint level) L with "[$HR $HL $HF $HK]"); [exact Href|now left|reflexivity|].
    intros K_e. iIntros "[HL HK]". unfold stock_assign_lit_level.
    iApply (wp_op_local_int with "[$HL HK]"); [exact Hlit|].
    iIntros "HL". iApply ("HK" with "[] HL"). iPureIntro. apply ft_nop_id.
  Qed.

End AssignmentReason.

Definition stock_get_trail_size_name : obj_name := "CaDiCaL::Internal::get_trail_size() const"%cpp_name.
Definition stock_assign_const_solver := Tptr (Tconst (Tnamed stock_internal_class)).
Definition stock_const_trail_field :=
  Emember true (Ethis stock_assign_const_solver) (field_name.Id "trail") false (Tnamed stock_trail_vector_class).
Definition stock_get_trail_size_expr := Eexplicit_cast cast_style.static Tint
  (Ecast (Cnoop Tint) (Ecast (Cintegral Tint)
    (stock_libcpp_vector_size_call stock_trail_vector_class stock_const_trail_field))).
Definition stock_get_trail_size_ast := Build_Method Tint stock_internal_class QC nil
  CC_C Ar_Definite exception_spec.MayThrow
  (Some (UserDefined (Sseq [release_assert; Sreturn (Some stock_get_trail_size_expr)]))).
Definition stock_get_trail_size_call :=
  Emember_call true
    (inl (stock_get_trail_size_name, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [])))
    (Ecast (Cnoop stock_assign_const_solver) stock_decision_this) [].

Lemma stock_get_trail_size_in_tu :
  stock_propagation_tu.(symbols) !! stock_get_trail_size_name = Some (Omethod stock_get_trail_size_ast).
Proof. vm_compute. reflexivity. Qed.

Section AssignmentTrailSize.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_get_trail_size_expr ρ (solver buffer : ptr) qo qs qb qe count K :
    _this ρ = solver -> is_Some (size_of σ Tint) -> 0 <= count <= 2147483647 ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let V := stock_trail_extentR solver buffer qs qb qe count in
    denoteModule stock_decision_tu ** O ** V **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* O -* V -* K (Vint count) ft)
    |-- wp_operand stock_propagation_tu ρ stock_get_trail_size_expr K.
  Proof.
    intros Hthis Hsize Hcount O V. iIntros "(#Hmod & HO & HV & HK)".
    assert (Htype : has_type_prop (Vint count) Tint) by
      (apply int_bound_has_type; unfold int_bound; lia).
    unfold stock_get_trail_size_expr. iApply wp_operand_explicit_cast. iApply wp_operand_cast_noop.
    iApply wp_operand_cast_integral.
    iApply (wp_stock_libcpp_vector_size_call_from stock_propagation_tu eq_refl
      stock_trail_vector_class Tint ρ stock_const_trail_field (stock_trail_vector_address solver)
      buffer qs qb qe count O with "[$Hmod $HO $HV HK]");
      [reflexivity|exact stock_trail_vector_size_in_tu|reflexivity|exact Hsize|lia| |].
    - intros K_o. iIntros "(HO & HV & HK)".
      cbn [read_arrow]. iApply wp_glval_lval; [reflexivity|].
      unfold stock_const_trail_field, stock_assign_const_solver. iApply wp_lval_member; [reflexivity|].
      iApply (wp_this_read_arrow stock_propagation_tu ρ stock_internal_class solver qo true
        with "[$HO HV HK]"); [exact Hthis|].
      iIntros "HO". cbn [read_decl erase_qualifiers].
      iDestruct "HV" as "[HV HE]".
      iEval (unfold indexed_bufferR; rewrite _at_sep _at_offsetR) in "HV".
      iDestruct "HV" as "[HV HB]".
      iDestruct (structR_reference_to with "HV") as "#Href".
      iSplitR; [iExact "Href"|].
      iApply ("HK" with "HO [HV HB HE]").
      unfold V, stock_trail_extentR, stock_libcpp_vector_extentR, indexed_bufferR.
      rewrite _at_sep _at_offsetR. iFrame.
    - iIntros (ft Hft) "HO HV". iExists (Vint count). iSplitR.
      + iPureIntro. unfold conv_int. split.
        * rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia.
        * split; [exact Htype|reflexivity].
      + iSplitR.
        { rewrite has_type_nonptr //; iPureIntro; exact Htype. }
        iApply ("HK" with "[%] HO HV"); exact Hft.
  Qed.

  Theorem wp_stock_get_trail_size (solver buffer : ptr) qo qs qb qe count (Q : ptr -> epred) :
    is_Some (size_of σ Tint) -> 0 <= count <= 2147483647 ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let V := stock_trail_extentR solver buffer qs qb qe count in
    denoteModule stock_decision_tu ** O ** V **
    (Forall rp : ptr, O -* V -* rp |-> primR Tint 1$m (Vint count) -* Q rp)
    |-- wp_method stock_propagation_tu stock_get_trail_size_ast [solver] Q.
  Proof.
    intros Hsize Hcount O V. iIntros "(#HD & HO & HV & HQ)".
    iApply wp_method_intro. unfold stock_get_trail_size_ast. cbn. iNext. iApply wp_seq.
    iApply wp_stock_release_assert.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    iApply (wp_stock_get_trail_size_expr with "[$HD $HO $HV HQ]"); [reflexivity|exact Hsize|exact Hcount|].
    iIntros (ft Hft) "HO HV Hret". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hret".
    iApply Hft. iNext.
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. simpl. iNext. iApply ("HQ" with "HO HV Hret").
  Qed.

  Lemma wp_stock_get_trail_size_call ρ (solver buffer : ptr) qo qs qb qe count K :
    _this ρ = solver -> is_Some (size_of σ Tint) -> 0 <= count <= 2147483647 ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let V := stock_trail_extentR solver buffer qs qb qe count in
    denoteModule stock_decision_tu ** denoteModule stock_propagation_tu ** O ** V **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* O -* V -* K (Vint count) ft)
    |-- wp_operand stock_propagation_tu ρ stock_get_trail_size_call K.
  Proof.
    intros Hthis Hsize Hcount O V. iIntros "(#HD & #HP & HO & HV & HK)".
    unfold stock_get_trail_size_call. iApply wp_operand_member_call; [reflexivity|]. unfold wp_mcall.
    assert (Hver : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq. cbn [read_arrow].
    unfold stock_decision_this. iApply wp_operand_cast_noop. iApply wp_operand_this. rewrite Hthis.
    iDestruct (structR_reference_to with "HO") as "#Href".
    iDestruct (observe (valid_ptr solver) with "Href") as "#Hv".
    iDestruct (observe [| aligned_ptr_ty (Tnamed stock_internal_class) solver |] with "Href") as %Ha.
    iSplitR; [iExact "Hv"|]. iSplitR.
    { rewrite has_type_ptr'. iFrame "Hv". iPureIntro.
      apply (proj2 (aligned_ptr_ty_erase_qualifiers _ _)). exact Ha. }
    iSplitR; [rewrite reference_to_erase; iExact "Href"|].
    unfold dispatch. iNext. unfold wp_mfptr.
    iDestruct (observe [| stock_propagation_tu ⊧ σ |] with "HP") as %Hmodel.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_get_trail_size_in_tu with "HP") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_get_trail_size_ast m_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (method_at_ok stock_propagation_tu Hmodel stock_get_trail_size_ast
      (_global stock_get_trail_size_name) with "Hcode") as "Hcall".
    iApply "Hcall". iApply (wp_stock_get_trail_size with "[$HD $HO $HV HK]"); [exact Hsize|exact Hcount|].
    iIntros (rp) "HO HV Hret". iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists (Vint count). iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hret". iFrame "Hret".
    iApply ("HK" with "[] HO HV"). iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.
End AssignmentTrailSize.

Definition stock_assign_var_trail_write :=
  Sexpr (Eassign (stock_assign_var_field "trail" Tint) stock_get_trail_size_call Tint).
Definition stock_assign_var_reason_write :=
  Sexpr (Eassign (stock_assign_var_field "reason" stock_clause_ptr) stock_assign_current_reason stock_clause_ptr).

Lemma stock_assign_var_trail_reason_in_tu :
  skipn 13 stock_assign_body = stock_assign_var_trail_write :: stock_assign_var_reason_write ::
    release_assert :: release_assert :: skipn 17 stock_assign_body.
Proof. vm_compute. reflexivity. Qed.

Section AssignmentRecord.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_var_trailR (slot : ptr) count := stock_var_fieldR slot "trail" Tint (Vint count).
  Definition stock_var_reasonR (slot reason : ptr) := stock_var_fieldR slot "reason" stock_clause_ptr (Vptr reason).

  Theorem wp_stock_assign_var_trail_reason ρ (solver ref pr slot buffer reason old_reason : ptr)
      qo qs qb qe old_trail count (K : Kpred) :
    _this ρ = solver -> _local ρ "v" = ref -> _local ρ "reason" = pr ->
    is_Some (size_of σ Tint) -> 0 <= count <= 2147483647 ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let V := stock_trail_extentR solver buffer qs qb qe count in
    let R := (ref |-> primR stock_var_ref 1$m (Vref slot))%I in
    let Reason := (pr |-> primR stock_clause_ptr 1$m (Vptr reason))%I in
    denoteModule stock_decision_tu ** denoteModule stock_propagation_tu ** O ** V ** R ** Reason **
    stock_var_trailR slot old_trail ** stock_var_reasonR slot old_reason **
    (O -* V -* R -* Reason -* stock_var_trailR slot count -* stock_var_reasonR slot reason -*
      wp_block stock_propagation_tu ρ (skipn 17 stock_assign_body) K)
    |-- wp_block stock_propagation_tu ρ (skipn 13 stock_assign_body) K.
  Proof.
    intros Hthis Href Hreason Hsize Hcount O V R Reason.
    iIntros "(#HD & #HP & HO & HV & HR & Hreason & HT & HF & HK)".
    rewrite stock_assign_var_trail_reason_in_tu.
    set (P := (denoteModule stock_decision_tu ** denoteModule stock_propagation_tu ** O ** V)%I).
    iApply (wp_stock_assign_write_var ρ ref slot "trail" Tint stock_get_trail_size_call
      (Vint old_trail) (Vint count) P with "[$HR $HT HD HP HO HV Hreason HF HK]");
      [exact Href|now left|reflexivity| |].
    { intros K_e. iIntros "((#HD & #HP & HO & HV) & HK)".
      iApply (wp_stock_get_trail_size_call with "[$HD $HP $HO $HV HK]");
        [exact Hthis|exact Hsize|exact Hcount|].
      iIntros (ft Hft) "HO HV". iApply ("HK" with "[%] [$HD $HP $HO $HV]"); exact Hft. }
    iSplitL "HO HV"; [unfold P; iFrame "#∗"|].
    iIntros "HR (_ & _ & HO & HV) HT".
    iApply (wp_stock_assign_write_var ρ ref slot "reason" stock_clause_ptr stock_assign_current_reason
      (Vptr old_reason) (Vptr reason) Reason with "[$HR $Hreason $HF HO HV HT HK]");
      [exact Href|now right|reflexivity| |].
    { intros K_e. iIntros "[HR HK]".
      iApply (wp_stock_assign_read_reason with "[$HR HK]"); [exact Hreason|].
      iIntros "HR". iApply ("HK" with "[] HR"). iPureIntro. apply ft_nop_id. }
    iIntros "HR Hreason HF". iApply wp_stock_release_assert. iApply wp_stock_release_assert.
    iApply ("HK" with "HO HV HR Hreason HT HF").
  Qed.
End AssignmentRecord.

Definition stock_assign_num_assigned_field :=
  Emember true stock_decision_this (field_name.Id "num_assigned") false Tulong.
Definition stock_assign_num_assigned_inc := Epostinc stock_assign_num_assigned_field Tulong.
Definition stock_assign_learn_unit_test :=
  Eseqand (Eunop Unot (Ecast Cint2bool (Ecast Cl2r stock_assign_lit_level)) Tbool)
    (Eunop Unot (Ecast Cl2r (Evar "from_external" (Tconst Tbool))) Tbool).
Definition stock_assign_learn_unit_call :=
  stock_trail_void_call "CaDiCaL::Internal::learn_unit_clause(int)"%cpp_name [Tint] [stock_read_local_int "lit"].
Definition stock_assign_learn_unit_branch :=
  Sif None None stock_assign_learn_unit_test stock_assign_learn_unit_call Sskip.

Lemma stock_assign_counter_in_tu :
  skipn 17 stock_assign_body = Sexpr stock_assign_num_assigned_inc :: stock_assign_learn_unit_branch ::
    release_assert :: skipn 20 stock_assign_body.
Proof. vm_compute. reflexivity. Qed.

Section AssignmentCounter.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_num_assignedR (solver : ptr) count :=
    (solver ,, _field (Field stock_internal_class (field_name.Id "num_assigned"))
      |-> primR Tulong 1$m (Vint count))%I.

  Local Lemma stock_assign_ulong_type n :
    0 <= n <= 18446744073709551615 -> has_type_prop (Vint n) Tulong.
  Proof. rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia. Qed.

  Local Lemma stock_assign_ulong_conv n :
    0 <= n <= 18446744073709551615 ->
    conv_int stock_propagation_tu Tulong Tulong (Vint n) (Vint n).
  Proof.
    intros H. unfold conv_int. split; [apply stock_assign_ulong_type; exact H|].
    cbn [representation_type]. f_equal. symmetry. apply to_unsigned_bits_id. cbn. lia.
  Qed.

  Lemma wp_stock_assign_counter_inc ρ (solver : ptr) qo count (K : Kpred) :
    _this ρ = solver -> 0 <= count < 18446744073709551615 ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    O ** stock_num_assignedR solver count ** (O -* stock_num_assignedR solver (count + 1) -* K Normal)
    |-- wp stock_propagation_tu ρ (Sexpr stock_assign_num_assigned_inc) K.
  Proof.
    intros Hthis Hcount O. iIntros "(HO & Hcount & HK)".
    unfold stock_assign_num_assigned_inc. iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of is_bf_glvalue]. iApply wp_operand_postinc. unfold post_op.
    unfold stock_assign_num_assigned_field, stock_decision_this.
    iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_propagation_tu ρ stock_internal_class solver qo false
      with "[$HO Hcount HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tulong _) with "Hcount") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vint count), (Vint (count + 1)). iSplit.
    - iSplit; [|done]. unfold inc_dec_op. cbn [type_of erase_qualifiers is_arithmetic promote_integral].
      iExists (Vint count), (Vint (count + 1)). iSplit.
      { iPureIntro. apply stock_assign_ulong_conv. lia. }
      iSplit.
      { iLeft. iPureIntro. eapply eval_add.
        - apply stock_assign_ulong_type. lia.
        - apply stock_assign_ulong_type. lia.
        - cbn [arith_as]. symmetry. apply to_unsigned_bits_id. cbn. lia.
        - apply stock_assign_ulong_type. lia. }
      iPureIntro. apply stock_assign_ulong_conv. lia.
    - iFrame "Hcount". iIntros "Hcount". iApply (ft_nop_id stock_propagation_tu).
      iApply ("HK" with "HO Hcount").
  Qed.

  Local Lemma wp_stock_assign_skip_unit ρ (pl : ptr) level (K : Kpred) :
    _local ρ "lit_level" = pl -> 0 < level ->
    let L := (pl |-> primR Tint 1$m (Vint level))%I in
    L ** (L -* wp_block stock_propagation_tu ρ (skipn 20 stock_assign_body) K)
    |-- wp_block stock_propagation_tu ρ (stock_assign_learn_unit_branch :: release_assert :: skipn 20 stock_assign_body) K.
  Proof.
    intros Hlocal Hlevel L. unfold stock_assign_learn_unit_branch.
    set (P := (L ** (L -* wp_block stock_propagation_tu ρ (skipn 20 stock_assign_body) K))%I).
    iApply (wp_block_if _ _ _ _ _ _ _ false P P).
    - intros Ktest. iIntros "((HL & Hrest) & HK)".
      unfold stock_assign_learn_unit_test. iApply wp_operand_seqand. unfold wp_test.
      iApply wp_operand_unop. iApply wp_operand_cast_int2bool. unfold stock_assign_lit_level.
      iApply (wp_op_local_int with "[$HL Hrest HK]"); [exact Hlocal|].
      iIntros "HL". rewrite bool_decide_true; [|lia].
      iExists (Vbool false). iSplitR; [iPureIntro; apply eval_not_bool|].
      iApply ("HK" with "[] [$HL $Hrest]"). iPureIntro. apply ft_nop_id.
    - discriminate.
    - intros _. iApply wp_skip_seq. iIntros "[HL Hrest]". iApply wp_stock_release_assert.
      iApply ("Hrest" with "HL").
  Qed.

  Theorem wp_stock_assign_decision_count ρ (solver pl : ptr) qo count level (K : Kpred) :
    _this ρ = solver -> _local ρ "lit_level" = pl -> 0 < level ->
    0 <= count < 18446744073709551615 ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let L := (pl |-> primR Tint 1$m (Vint level))%I in
    O ** L ** stock_num_assignedR solver count **
    (O -* L -* stock_num_assignedR solver (count + 1) -* wp_block stock_propagation_tu ρ (skipn 20 stock_assign_body) K)
    |-- wp_block stock_propagation_tu ρ (skipn 17 stock_assign_body) K.
  Proof.
    intros Hthis Hlocal Hlevel Hcount O L. iIntros "(HO & HL & Hcount & HK)".
    rewrite stock_assign_counter_in_tu.
    iApply (wp_stock_propagation_cons _ _ _ _ (O ** stock_num_assignedR solver count)%I
      (O ** stock_num_assignedR solver (count + 1))%I with "[$HO $Hcount HL HK]").
    { intros Kexpr. iIntros "((HO & Hcount) & HK)".
      iApply (wp_stock_assign_counter_inc with "[$HO $Hcount HK]"); [exact Hthis|exact Hcount|].
      iIntros "HO Hcount". iApply ("HK" with "[$HO $Hcount]"). }
    iIntros "[HO Hcount]".
    iApply (wp_stock_assign_skip_unit with "[$HL HO Hcount HK]"); [exact Hlocal|exact Hlevel|].
    iIntros "HL". iApply ("HK" with "HO HL Hcount").
  Qed.

  Theorem wp_stock_assign_decision_record ρ (solver pidx pr buffer trail_buffer reason old_reason : ptr)
      qo qv qb qe qvar qr qs qtb qte index count previous level old_trail trail_size (K : Kpred) :
    _this ρ = solver -> _local ρ "idx" = pidx -> _local ρ "reason" = pr ->
    0 <= index <= 2147483647 -> index < count -> reason <> nullptr -> 0 < level ->
    is_Some (size_of σ Tint) -> 0 <= trail_size <= 2147483647 ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let I := (pidx |-> primR Tint 1$c (Vint index))%I in
    let V := stock_var_tableR solver buffer qv qb qe count in
    let slot := buffer .[ stock_var_type ! index ] in
    let Var := (slot |-> structR stock_var_class qvar$m)%I in
    let L := stock_trail_levelR solver level in
    let Trail := stock_trail_extentR solver trail_buffer qs qtb qte trail_size in
    let R p := (pr |-> primR stock_clause_ptr 1$m (Vptr p))%I in
    let G := stock_decision_reasonR qr reason in
    denoteModule stock_caller_tu ** denoteModule stock_decision_tu ** denoteModule stock_propagation_tu **
    O ** I ** V ** Var ** L ** R reason ** G ** Trail ** stock_num_assignedR solver trail_size **
    stock_var_levelR slot previous ** stock_var_trailR slot old_trail ** stock_var_reasonR slot old_reason **
    (Forall (ref pl : ptr), O -* I -* V -* Var -* L -* R nullptr -* G -* Trail -*
      stock_num_assignedR solver (trail_size + 1) -*
      stock_var_levelR slot level -* stock_var_trailR slot trail_size -* stock_var_reasonR slot nullptr -*
      ref |-> primR stock_var_ref 1$m (Vref slot) -* pl |-> primR Tint 1$m (Vint level) -*
      wp_block stock_propagation_tu (Rbind "lit_level" pl (Rbind "v" ref ρ)) (skipn 20 stock_assign_body)
        (Kfree stock_propagation_tu (FreeTemps.id >*> FreeTemps.delete (Some "lit_level"%pstring) Tint pl)%free
          (Kfree stock_propagation_tu (FreeTemps.id >*> FreeTemps.delete (Some "v"%pstring) stock_var_ref ref)%free K)))
    |-- wp_block stock_propagation_tu ρ (skipn 7 stock_assign_body) K.
  Proof.
    intros Hthis Hidx Hreason Hbounds Hcount Hnonnull Hpositive Hsize Htrail O I V slot Var L Trail R G.
    iIntros "(#HB & #HD & #HM & HO & HI & HV & Hvar & HL & HR & HG & Htrail & Hcount & HF & HT & Hprev & HK)".
    iApply (wp_stock_assign_bind_var with "[$HB $HM $HO $HI $HV $Hvar HL HR HG Htrail Hcount HF HT Hprev HK]");
      [exact Hthis|exact Hidx|exact Hbounds|exact Hcount|].
    iIntros (ref) "HO HI HV Hvar Href".
    iApply (wp_stock_assign_decision_reason with "[$HO $HL $HR $HG HI HV Hvar Href Htrail Hcount HF HT Hprev HK]");
      [exact Hthis|exact Hreason|exact Hnonnull|exact Hpositive|].
    iIntros (pl) "HO HL HR HG Hlocal".
    iApply (wp_stock_assign_var_level with "[$Href $Hlocal $HF HO HI HV Hvar HL HR HG Htrail Hcount HT Hprev HK]");
      [reflexivity|reflexivity|].
    iIntros "Href Hlocal HF".
    iApply (wp_stock_assign_var_trail_reason with "[$HD $HM $HO $Htrail $Href $HR $HT $Hprev HI HV Hvar HL HG Hcount HF Hlocal HK]");
      [exact Hthis|reflexivity|exact Hreason|exact Hsize|exact Htrail|].
    iIntros "HO HTrail Href HR HT Hprev".
    iApply (wp_stock_assign_decision_count with "[$HO $Hlocal $Hcount HI HV Hvar HL HR HG HTrail HF HT Hprev Href HK]");
      [exact Hthis|reflexivity|exact Hpositive|lia|].
    iIntros "HO Hlocal Hcount".
    iApply ("HK" with "HO HI HV Hvar HL HR HG HTrail Hcount HF HT Hprev Href Hlocal").
  Qed.
End AssignmentCounter.

Definition stock_sign_name : obj_name := "CaDiCaL::sign(int)"%cpp_name.
Definition stock_sign_type := Tfunction (@FunctionType type CC_C Ar_Definite Tschar [Tint]).
Definition stock_sign_cmp op :=
  Ecast (Cintegral Tint) (Ebinop op (stock_read_local_int "lit") (Eint 0 Tint) Tbool).
Definition stock_sign_expr :=
  Ecast (Cintegral Tschar) (Ebinop Bsub (stock_sign_cmp Bgt) (stock_sign_cmp Blt) Tint).
Definition stock_sign_ast :=
  Build_Func Tschar [("lit"%pstring, Tint)] CC_C Ar_Definite exception_spec.MayThrow
    (Some (Impl (Sseq [Sreturn (Some stock_sign_expr)]))).
Definition stock_assign_sign_call :=
  Ecall (Ecast Cfun2ptr (Eglobal stock_sign_name stock_sign_type)) [stock_read_local_int "lit"].
Definition stock_assign_sign_decl := Sdecl [Dvar "tmp" (Tconst Tschar) (Some stock_assign_sign_call)].

Lemma stock_sign_in_tu :
  stock_propagation_tu.(symbols) !! stock_sign_name = Some (Ofunction stock_sign_ast).
Proof. vm_compute. reflexivity. Qed.

Lemma stock_assign_sign_decl_in_tu :
  skipn 20 stock_assign_body = stock_assign_sign_decl :: skipn 21 stock_assign_body.
Proof. vm_compute. reflexivity. Qed.

Section AssignmentSign.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_sign_cmp ρ (p : ptr) literal op test K :
    _local ρ "lit" = p -> int_bound literal -> cmp_op_bool op literal 0 = Some test ->
    let L := (p |-> primR Tint 1$m (Vint literal))%I in
    L ** (Forall ft, [| ft_nop stock_propagation_tu ft |] -* L -* K (Vbool test) ft)
    |-- wp_operand stock_propagation_tu ρ (stock_sign_cmp op) K.
  Proof.
    intros Hlocal Hlit Hcmp L. iIntros "[HL HK]".
    unfold stock_sign_cmp. iApply wp_operand_cast_integral.
    iApply (wp_op_cmp_int _ _ op _ _ literal 0 test L with "[$HL HK]");
      [reflexivity|reflexivity|exact Hlit|exact int_bound_0|exact Hcmp| | |].
    - intros K_e. iIntros "[HL HK]". unfold stock_read_local_int.
      iApply (wp_op_local_int with "[$HL HK]"); [exact Hlocal|].
      iIntros "HL". iApply ("HK" with "[] HL"). iPureIntro. apply ft_nop_id.
    - intros K_e. iIntros "[HL HK]". iApply (wp_op_int _ _ 0); [exact int_bound_0|].
      iApply ("HK" with "[] HL"). iPureIntro. apply ft_nop_id.
    - iIntros (ft Hft) "HL". iExists (Vbool test). iSplitR.
      { iPureIntro.
        assert (Htype : type_of (Ebinop op (stock_read_local_int "lit") (Eint 0 Tint) Tbool) = Tbool)
          by (destruct op; try discriminate; reflexivity).
        rewrite Htype. split; [apply has_type_prop_bool; by exists test|].
        destruct test; reflexivity. }
      iApply ("HK" with "[%] HL"); exact Hft.
  Qed.

  Local Lemma stock_sign_value literal :
    (if bool_decide (literal > 0) then 1 else 0) - (if bool_decide (literal < 0) then 1 else 0) =
    Z.sgn literal.
  Proof.
    destruct (Z.lt_trichotomy literal 0) as [H | [H | H]].
    - rewrite bool_decide_false; [|lia]. rewrite bool_decide_true; [|lia].
      rewrite Z.sgn_neg; lia.
    - subst. reflexivity.
    - rewrite bool_decide_true; [|lia]. rewrite bool_decide_false; [|lia]. rewrite Z.sgn_pos; lia.
  Qed.

  Local Lemma wp_stock_sign_expr ρ (p : ptr) literal K :
    _local ρ "lit" = p -> int_bound literal ->
    let L := (p |-> primR Tint 1$m (Vint literal))%I in
    L ** (Forall ft, [| ft_nop stock_propagation_tu ft |] -* L -* K (Vint (Z.sgn literal)) ft)
    |-- wp_operand stock_propagation_tu ρ stock_sign_expr K.
  Proof.
    intros Hlocal Hlit L. iIntros "[HL HK]". unfold stock_sign_expr.
    iApply wp_operand_cast_integral.
    set (pos := bool_decide (literal > 0)).
    set (neg := bool_decide (literal < 0)).
    assert (Hresult : (if pos then 1 else 0) - (if neg then 1 else 0) = Z.sgn literal)
      by apply stock_sign_value.
    assert (Hsign : -1 <= Z.sgn literal <= 1) by
      (rewrite -Hresult; destruct pos, neg; lia).
    iApply (wp_op_bin_int _ _ Bsub _ _ (if pos then 1 else 0) (if neg then 1 else 0)
      (Z.sgn literal) L with "[$HL HK]"); [reflexivity|reflexivity| | | | | | |].
    - destruct pos; [exact int_bound_1|exact int_bound_0].
    - destruct neg; [exact int_bound_1|exact int_bound_0].
    - unfold int_bound; lia.
    - symmetry. exact Hresult.
    - intros K_e. apply wp_stock_sign_cmp; [exact Hlocal|exact Hlit|reflexivity].
    - intros K_e. apply wp_stock_sign_cmp; [exact Hlocal|exact Hlit|reflexivity].
    - iIntros (ft Hft) "HL". iExists (Vint (Z.sgn literal)). iSplitR.
      { iPureIntro. unfold conv_int. split.
        - apply int_bound_has_type. unfold int_bound. lia.
        - split; [|reflexivity].
          rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia. }
      iApply ("HK" with "[%] HL"); exact Hft.
  Qed.

  Theorem wp_stock_sign (p : ptr) literal (Q : ptr -> epred) :
    int_bound literal ->
    let L := (p |-> primR Tint 1$m (Vint literal))%I in
    L ** (Forall rp : ptr, L -* rp |-> primR Tschar 1$m (Vint (Z.sgn literal)) -* Q rp)
    |-- wp_func stock_propagation_tu stock_sign_ast [p] Q.
  Proof.
    intros Hlit L. iIntros "[HL HQ]".
    iApply wp_func_intro. unfold stock_sign_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    iApply (wp_stock_sign_expr with "[$HL HQ]"); [reflexivity|exact Hlit|].
    iIntros (ft Hft) "HL Hret". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hret".
    iApply Hft. iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. simpl. iNext. iApply ("HQ" with "HL Hret").
  Qed.

  Local Lemma wp_stock_assign_sign_call ρ (plit : ptr) literal K :
    _local ρ "lit" = plit -> int_bound literal ->
    let L := (plit |-> primR Tint 1$m (Vint literal))%I in
    denoteModule stock_propagation_tu ** reference_to stock_sign_type (_global stock_sign_name) ** L **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* L -* K (Vint (Z.sgn literal)) ft)
    |-- wp_operand stock_propagation_tu ρ stock_assign_sign_call K.
  Proof.
    intros Hlocal Hlit L. iIntros "(#HM & #Hfn & HL & HK)".
    unfold stock_assign_sign_call. iApply wp_operand_call. unfold wp_call.
    iIntros "%Hmodel". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_fun2ptr_cpp. iApply wp_lval_global. cbn [read_decl erase_qualifiers].
    iSplitR; [iExact "Hfn"|]. iExists (_global stock_sign_name). iSplitR; [done|].
    iIntros (pre post e Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post e; simpl.
    iIntros (arg). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    unfold stock_read_local_int. iApply (wp_op_local_int with "[$HL HK]"); [exact Hlocal|].
    iIntros "HL Harg". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg". iNext.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_sign_in_tu with "HM") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_sign_ast f_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok stock_propagation_tu Hmodel stock_sign_ast (_global stock_sign_name)
      with "Hcode") as "Hcall".
    iApply "Hcall". iApply (wp_stock_sign with "[$Harg HL HK]"); [exact Hlit|].
    iIntros (rp) "Harg Hret".
    rewrite -!interp_intro_seq -!interp_intro_delete.
    iApply primR_destroy_val_int. iFrame "Harg".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists (Vint (Z.sgn literal)). iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hret".
    iFrame "Hret". iApply ("HK" with "[] HL"). iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Lemma wp_stock_assign_sign_decl_in tu ρ (plit : ptr) literal (K : Kpred) :
    sub_module stock_propagation_tu tu ->
    _local ρ "lit" = plit -> int_bound literal ->
    let L := (plit |-> primR Tint 1$m (Vint literal))%I in
    denoteModule stock_propagation_tu ** reference_to stock_sign_type (_global stock_sign_name) ** L **
    (Forall ptmp : ptr, L -* ptmp |-> primR Tschar 1$c (Vint (Z.sgn literal)) -*
      wp_block tu (Rbind "tmp" ptmp ρ) (skipn 21 stock_assign_body)
        (Kfree tu (FreeTemps.id >*> FreeTemps.delete (Some "tmp"%pstring) (Tconst Tschar) ptmp)%free K))
    |-- wp_block tu ρ (skipn 20 stock_assign_body) K.
  Proof.
    intros Hsub Hlocal Hlit L. iIntros "(#HM & #Hfn & HL & HK)".
    rewrite stock_assign_sign_decl_in_tu
      (wp_block_unfold tu ρ (stock_assign_sign_decl :: skipn 21 stock_assign_body) K).
    unfold stock_assign_sign_decl. rewrite wp_decls_eq /=.
    iModIntro. iNext. iIntros (ptmp).
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    iApply (wp_operand_frame _ stock_propagation_tu tu (Rbind "tmp" ptmp ρ) stock_assign_sign_call
      (fun v ft => ([| v = Vint (Z.sgn literal) |] ** [| ft_nop stock_propagation_tu ft |] ** L)%I) _
      Hsub with "[HK] [HL]").
    - iIntros (v ft) "(%Hv & %Hft & HL)". subst v.
      iIntros "Htmp". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Htmp".
      assert (Hlift : ft_nop tu ft).
      { intros Goal. iIntros "HG".
        iApply (interp_frame_strong stock_propagation_tu tu ft Goal Goal
          with "[] [HG]"); [exact Hsub|iIntros "$"|now iApply Hft]. }
      iApply Hlift. do 2 iModIntro. iNext. iModIntro.
      iApply ("HK" with "HL Htmp").
    - iApply (wp_stock_assign_sign_call with "[$HM $Hfn $HL]"); [exact Hlocal|exact Hlit|].
      iIntros (ft Hft) "HL". iFrame. iPureIntro. auto.
  Qed.

  Theorem wp_stock_assign_sign_decl ρ (plit : ptr) literal (K : Kpred) :
    _local ρ "lit" = plit -> int_bound literal ->
    let L := (plit |-> primR Tint 1$m (Vint literal))%I in
    denoteModule stock_propagation_tu ** reference_to stock_sign_type (_global stock_sign_name) ** L **
    (Forall ptmp : ptr, L -* ptmp |-> primR Tschar 1$c (Vint (Z.sgn literal)) -*
      wp_block stock_propagation_tu (Rbind "tmp" ptmp ρ) (skipn 21 stock_assign_body)
        (stock_assign_local_scope "tmp" Tschar ptmp K))
    |-- wp_block stock_propagation_tu ρ (skipn 20 stock_assign_body) K.
  Proof. apply wp_stock_assign_sign_decl_in. reflexivity. Qed.

End AssignmentSign.

Definition stock_set_val_name : obj_name := "CaDiCaL::Internal::set_val(int, signed char)"%cpp_name.
Definition stock_set_val_read := Ecast Cl2r (Evar "val" Tschar).
Definition stock_set_val_index (negative : bool) :=
  if negative then Eunop Uminus (stock_read_local_int "lit") Tint else stock_read_local_int "lit".
Definition stock_set_val_byte (negative : bool) :=
  if negative then Ecast (Cintegral Tschar) (Eunop Uminus (Ecast (Cintegral Tint) stock_set_val_read) Tint)
  else stock_set_val_read.
Definition stock_set_val_slot (negative : bool) :=
  Esubscript (indexed_buffer_read stock_internal_class Tschar "vals") (stock_set_val_index negative) Tschar.
Definition stock_set_val_store (negative : bool) :=
  Sexpr (Eassign (stock_set_val_slot negative) (stock_set_val_byte negative) Tschar).
Definition stock_set_val_ast :=
  Build_Method Tvoid stock_internal_class QM [("lit"%pstring, Tint); ("val"%pstring, Tschar)]
    CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq (repeat release_assert 5 ++ [stock_set_val_store false; stock_set_val_store true])))).

Lemma stock_set_val_in_tu :
  stock_propagation_tu.(symbols) !! stock_set_val_name = Some (Omethod stock_set_val_ast).
Proof. vm_compute. reflexivity. Qed.

Section AssignmentByteStores.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_assignment_byteR (values : ptr) index value :=
    (values .[ Tschar ! index ] |-> primR Tschar 1$m (Vint value))%I.

  Local Lemma wp_stock_local_schar ρ name (p : ptr) q (constant : bool) value K :
    _local ρ name = p ->
    let C := (p |-> primR Tschar (cQp.mk constant q) (Vint value))%I in
    C ** (C -* K (Vint value) FreeTemps.id)
    |-- wp_operand stock_propagation_tu ρ (Ecast Cl2r (Evar name (if constant then Tconst Tschar else Tschar))) K.
  Proof.
    intros Hlocal C. iIntros "[HC HK]".
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [destruct constant; reflexivity|].
    iApply wp_lval_var. rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tschar p) with "HC") as "#Href".
    destruct constant; cbn [read_decl erase_qualifiers];
      (iSplitR; [iExact "Href"|]; iExists (Vint value); iSplit;
       [iExists (cQp.mk _ q); iFrame "HC"|iApply ("HK" with "HC")]).
  Qed.

  Local Definition stock_set_val_signed (negative : bool) value := if negative then -value else value.

  Local Lemma wp_stock_set_val_index ρ (pl : ptr) literal negative K :
    _local ρ "lit" = pl -> -2147483647 <= literal <= 2147483647 ->
    let L := (pl |-> primR Tint 1$m (Vint literal))%I in
    L ** (L -* K (Vint (stock_set_val_signed negative literal)) FreeTemps.id)
    |-- wp_operand stock_propagation_tu ρ (stock_set_val_index negative) K.
  Proof.
    intros Hlocal Hbound L. destruct negative; simpl; unfold stock_read_local_int.
    - iApply (wp_op_neg_int _ _ _ literal _ L L);
        [reflexivity|unfold int_bound; lia|unfold int_bound; lia|].
      intros K_e. now apply wp_op_local_int.
    - now apply wp_op_local_int.
  Qed.

  Local Lemma wp_stock_set_val_byte ρ (pv : ptr) value negative K :
    _local ρ "val" = pv -> -1 <= value <= 1 ->
    let B := (pv |-> primR Tschar 1$m (Vint value))%I in
    B ** (B -* K (Vint (stock_set_val_signed negative value)) FreeTemps.id)
    |-- wp_operand stock_propagation_tu ρ (stock_set_val_byte negative) K.
  Proof.
    intros Hlocal Hbound B. destruct negative; simpl; unfold stock_set_val_read.
    - iIntros "[HB HK]". iApply wp_operand_cast_integral.
      iApply (wp_op_neg_int _ _ _ value _ B B with "[$HB HK]");
        [reflexivity|unfold int_bound; lia|unfold int_bound; lia| |].
      + intros K_e. iIntros "[HB HK]". iApply wp_operand_cast_integral.
        iApply (wp_stock_local_schar ρ "val" pv 1 false value with "[$HB HK]"); [exact Hlocal|].
        iIntros "HB". iExists (Vint value). iSplitR.
        { iPureIntro. split.
          - rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia.
          - split; [apply int_bound_has_type; unfold int_bound; lia|reflexivity]. }
        iApply ("HK" with "HB").
      + iIntros "HB". iExists (Vint (-value)). iSplitR.
        { iPureIntro. split; [apply int_bound_has_type; unfold int_bound; lia|].
          split; [|reflexivity].
          rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia. }
        iApply ("HK" with "HB").
    - apply (wp_stock_local_schar ρ "val" pv 1 false value); exact Hlocal.
  Qed.

  Local Lemma wp_stock_set_val_slot ρ (solver values pl : ptr) qo qv literal negative K :
    _this ρ = solver -> _local ρ "lit" = pl -> -2147483647 <= literal <= 2147483647 ->
    let V := (solver |-> indexed_bufferR stock_internal_class Tschar "vals" qo qv values)%I in
    let L := (pl |-> primR Tint 1$m (Vint literal))%I in
    let addr := values .[ Tschar ! stock_set_val_signed negative literal ] in
    V ** L ** reference_to Tschar addr **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* V -* L -* K addr ft)
    |-- wp_lval stock_propagation_tu ρ (stock_set_val_slot negative) K.
  Proof.
    intros Hthis Hlocal Hbound V L addr. iIntros "(HV & HL & #Href & HK)".
    unfold stock_set_val_slot. iApply (wp_lval_subscript _ _ _ true Prvalue _ Tschar);
      [destruct negative; reflexivity|].
    iApply eval2_intro. iSplit; unfold wp_ptr, wp_int.
    - iApply (wp_indexed_buffer_read with "[$HV HL HK]"); [reflexivity|exact Hthis|].
      iIntros "HV". iExists values. iSplitR; [done|].
      iApply (wp_stock_set_val_index with "[$HL HV HK]"); [exact Hlocal|exact Hbound|].
      iIntros "HL". iExists (stock_set_val_signed negative literal). iSplitR; [done|].
      iSplitR; [iExact "Href"|]. iApply ("HK" with "[] HV HL").
      iPureIntro. apply ft_nop_seq; apply ft_nop_id.
    - iApply (wp_stock_set_val_index with "[$HL HV HK]"); [exact Hlocal|exact Hbound|].
      iIntros "HL". iExists (stock_set_val_signed negative literal). iSplitR; [done|].
      iApply (wp_indexed_buffer_read with "[$HV HL HK]"); [reflexivity|exact Hthis|].
      iIntros "HV". iExists values. iSplitR; [done|].
      iSplitR; [iExact "Href"|]. iApply ("HK" with "[] HV HL").
      iPureIntro. apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Local Lemma wp_stock_set_val_store ρ (solver values pl pv : ptr) qo qv literal value old negative rest K :
    _this ρ = solver -> _local ρ "lit" = pl -> _local ρ "val" = pv ->
    -2147483647 <= literal <= 2147483647 -> -1 <= value <= 1 ->
    let V := (solver |-> indexed_bufferR stock_internal_class Tschar "vals" qo qv values)%I in
    let L := (pl |-> primR Tint 1$m (Vint literal))%I in
    let B := (pv |-> primR Tschar 1$m (Vint value))%I in
    let index := stock_set_val_signed negative literal in
    V ** L ** B ** stock_assignment_byteR values index old **
    (V -* L -* B -* stock_assignment_byteR values index (stock_set_val_signed negative value) -*
      wp_block stock_propagation_tu ρ rest K)
    |-- wp_block stock_propagation_tu ρ (stock_set_val_store negative :: rest) K.
  Proof.
    intros Hthis Hlit Hval Hbound Hvalue V L B index. iIntros "(HV & HL & HB & HC & HK)".
    rewrite (wp_block_unfold stock_propagation_tu ρ (stock_set_val_store negative :: rest) K).
    iModIntro. iNext. iModIntro. unfold stock_set_val_store.
    iApply wp_expr. iNext. unfold wp_discard. cbn [valcat_of is_bf_glvalue].
    iApply wp_lval_assign.
    assert (Hver : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver /=. unfold WPE.Mseq.
    iApply (wp_stock_set_val_byte with "[$HB HV HL HC HK]"); [exact Hval|exact Hvalue|].
    iIntros "HB".
    iDestruct (observe (reference_to Tschar _) with "HC") as "#Href".
    iApply (wp_stock_set_val_slot with "[$HV $HL $Href HC HB HK]"); [exact Hthis|exact Hlit|exact Hbound|].
    iIntros (ft Hft) "HV HL".
    iEval (unfold stock_assignment_byteR; rewrite primR_anyR) in "HC". iFrame "HC".
    iIntros "HC". iEval (rewrite tptsto_fuzzyR_intro tptsto_fuzzyR_Vxxx_primR //) in "HC".
    iApply (ft_nop_seq stock_propagation_tu _ _ Hft (ft_nop_id _)).
    cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono. iApply ("HK" with "HV HL HB HC").
  Qed.

  Theorem wp_stock_set_val (solver values pl pv : ptr) qo qv literal value pold nold (Q : ptr -> epred) :
    -2147483647 <= literal <= 2147483647 -> literal <> 0 -> -1 <= value <= 1 ->
    let V := (solver |-> indexed_bufferR stock_internal_class Tschar "vals" qo qv values)%I in
    let L := (pl |-> primR Tint 1$m (Vint literal))%I in
    let B := (pv |-> primR Tschar 1$m (Vint value))%I in
    V ** L ** B ** stock_assignment_byteR values literal pold ** stock_assignment_byteR values (-literal) nold **
    (Forall rp : ptr, V -* L -* B -* stock_assignment_byteR values literal value -*
      stock_assignment_byteR values (-literal) (-value) -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_propagation_tu stock_set_val_ast [solver; pl; pv] Q.
  Proof.
    intros Hliteral _ Hvalue V L B. iIntros "(HV & HL & HB & HP & HN & HQ)".
    iApply wp_method_intro. unfold stock_set_val_ast. cbn. iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [HV HL HB HP HN HQ]"); [iIntros (rt); iApply Kmeth_to_Kcleanup|].
    do 5 iApply wp_stock_release_assert.
    iApply (wp_stock_set_val_store _ solver values pl pv qo qv literal value pold false
      with "[$HV $HL $HB $HP HN HQ]"); [reflexivity|reflexivity|reflexivity|exact Hliteral|exact Hvalue|].
    iIntros "HV HL HB HP".
    iApply (wp_stock_set_val_store _ solver values pl pv qo qv literal value nold true
      with "[$HV $HL $HB $HN HP HQ]"); [reflexivity|reflexivity|reflexivity|exact Hliteral|exact Hvalue|].
    iIntros "HV HL HB HN". iApply wp_block_nil.
    iApply (Kmeth_void_normal Q
      (V ** L ** B ** stock_assignment_byteR values literal value ** stock_assignment_byteR values (-literal) (-value))%I).
    iFrame "HV HL HB HP HN".
    iIntros (rp) "(HV & HL & HB & HP & HN) Hret". iApply ("HQ" with "HV HL HB HP HN Hret").
  Qed.
End AssignmentByteStores.

Definition stock_set_val_call_idx := Ecast Cl2r (Evar "idx" (Tconst Tint)).
Definition stock_set_val_call_tmp := Ecast Cl2r (Evar "tmp" (Tconst Tschar)).
Definition stock_assign_set_val :=
  stock_trail_void_call stock_set_val_name [Tint; Tschar] [stock_set_val_call_idx; stock_set_val_call_tmp].

Lemma stock_assign_set_val_in_tu :
  skipn 21 stock_assign_body = stock_assign_set_val :: release_assert :: release_assert :: skipn 24 stock_assign_body.
Proof. vm_compute. reflexivity. Qed.

Section AssignmentSetValCall.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_set_val_idx_arg ρ (pidx : ptr) index K :
    _local ρ "idx" = pidx ->
    let I := (pidx |-> primR Tint 1$c (Vint index))%I in
    I ** (Forall arg : ptr, I -* arg |-> primR Tint 1$m (Vint index) -* K arg FreeTemps.id)
    |-- call.wp_arg stock_propagation_tu ρ Tint stock_set_val_call_idx K.
  Proof.
    intros Hlocal I. iIntros "[HI HK]". cbn [call.wp_arg]. iIntros (arg).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    unfold stock_set_val_call_idx. iApply (wp_stock_assign_read_idx with "[$HI HK]"); [exact Hlocal|].
    iIntros "HI HA". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HA".
    iApply ("HK" with "HI HA").
  Qed.

  Local Lemma wp_stock_set_val_tmp_arg ρ (ptmp : ptr) value K :
    _local ρ "tmp" = ptmp ->
    let B := (ptmp |-> primR Tschar 1$c (Vint value))%I in
    B ** (Forall arg : ptr, B -* arg |-> primR Tschar 1$m (Vint value) -* K arg FreeTemps.id)
    |-- call.wp_arg stock_propagation_tu ρ Tschar stock_set_val_call_tmp K.
  Proof.
    intros Hlocal B. iIntros "[HB HK]". cbn [call.wp_arg]. iIntros (arg).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    unfold stock_set_val_call_tmp.
    iApply (wp_stock_local_schar ρ "tmp" ptmp 1 true value with "[$HB HK]"); [exact Hlocal|].
    iIntros "HB HA". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HA".
    iApply ("HK" with "HB HA").
  Qed.

  Local Lemma wp_stock_set_val_args ρ (pidx ptmp : ptr) index value K :
    _local ρ "idx" = pidx -> _local ρ "tmp" = ptmp ->
    let I := (pidx |-> primR Tint 1$c (Vint index))%I in
    let B := (ptmp |-> primR Tschar 1$c (Vint value))%I in
    I ** B ** (Forall (ai av : ptr) ft, [| ft_nop stock_propagation_tu ft |] -*
      I -* B -* ai |-> primR Tint 1$m (Vint index) -*
      av |-> primR Tschar 1$m (Vint value) -* K [ai; av] ft)
    |-- WPE.nd_seqs' 2 [call.wp_arg stock_propagation_tu ρ Tint stock_set_val_call_idx;
      call.wp_arg stock_propagation_tu ρ Tschar stock_set_val_call_tmp] K.
  Proof.
    intros Hidx Htmp I B. iIntros "(HI & HB & HK)". simpl.
    iIntros (pre post arg Hargs).
    destruct pre as [|dummy [|extra [|more ?]]]; inversion Hargs; subst post arg; simpl.
    - iApply (wp_stock_set_val_idx_arg with "[$HI HB HK]"); [exact Hidx|].
      iIntros (ai) "HI HA". iIntros (pre post arg Horder).
      destruct pre as [|nested [|rest ?]]; inversion Horder; subst post arg; simpl.
      iApply (wp_stock_set_val_tmp_arg with "[$HB HI HA HK]"); [exact Htmp|].
      iIntros (av) "HB HV". iApply ("HK" with "[] HI HB HA HV").
      iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
    - iApply (wp_stock_set_val_tmp_arg with "[$HB HI HK]"); [exact Htmp|].
      iIntros (av) "HB HV". iIntros (pre post arg Horder).
      destruct pre as [|nested [|rest ?]]; inversion Horder; subst post arg; simpl.
      iApply (wp_stock_set_val_idx_arg with "[$HI HB HV HK]"); [exact Hidx|].
      iIntros (ai) "HI HA". iApply ("HK" with "[] HI HB HA HV").
      iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Local Lemma wp_stock_assign_set_val_statement ρ (solver pidx ptmp values : ptr) qo qv index value pold nold (K : Kpred) :
    _this ρ = solver -> _local ρ "idx" = pidx -> _local ρ "tmp" = ptmp ->
    0 < index <= 2147483647 -> -1 <= value <= 1 ->
    let V := (solver |-> indexed_bufferR stock_internal_class Tschar "vals" qo qv values)%I in
    let I := (pidx |-> primR Tint 1$c (Vint index))%I in
    let B := (ptmp |-> primR Tschar 1$c (Vint value))%I in
    denoteModule stock_propagation_tu ** V ** I ** B **
    stock_assignment_byteR values index pold ** stock_assignment_byteR values (-index) nold **
    (V -* I -* B -* stock_assignment_byteR values index value -* stock_assignment_byteR values (-index) (-value) -*
      K Normal)
    |-- wp stock_propagation_tu ρ stock_assign_set_val K.
  Proof.
    intros Hthis Hidx Htmp Hindex Hvalue V I B.
    iIntros "(#HM & HV & HI & HB & Hpos & Hneg & HK)".
    unfold stock_assign_set_val, stock_trail_void_call.
    iApply wp_expr. iNext. unfold wp_discard. cbn [valcat_of type_of is_value_type].
    iApply wp_operand_member_call; [reflexivity|]. unfold wp_mcall.
    assert (Hversion : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hversion. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    iEval (unfold V, indexed_bufferR; rewrite _at_sep) in "HV".
    iDestruct "HV" as "[HO HV]".
    iApply (wp_this_read_arrow stock_propagation_tu ρ stock_internal_class solver qo false
      with "[$HO HV HI HB Hpos Hneg HK]"); [exact Hthis|].
    iIntros "HO".
    iApply (wp_stock_set_val_args with "[$HI $HB HO HV Hpos Hneg HK]"); [exact Hidx|exact Htmp|].
    iIntros (ai av ft Hft) "HI HB HA HVarg". unfold dispatch. cbn. iNext.
    iApply (denoteModule_wp_mfptr stock_propagation_tu stock_set_val_name stock_set_val_ast
      stock_internal_class Tvoid [Tint; Tschar] [solver; ai; av] with "[$HM HO HV HA HVarg HI HB Hpos Hneg HK]");
      [exact stock_set_val_in_tu|reflexivity|eexists; reflexivity|].
    iApply (wp_stock_set_val solver values ai av qo qv index value pold nold
      with "[$HA $HVarg $Hpos $Hneg HO HV HI HB HK]"); [lia|lia|exact Hvalue|].
    iSplitL "HO HV"; [unfold indexed_bufferR; rewrite _at_sep; iFrame|].
    iIntros (rp) "HV HA HVarg Hpos Hneg Hret".
    rewrite -!interp_intro_seq -!interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "HVarg". iFrame "HVarg".
    iApply primR_destroy_val_int. iFrame "HA".
    iApply interp_intro_id. rewrite operand_receive.unlock. iExists Vvoid.
    iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    iApply (ft_nop_seq stock_propagation_tu _ _ Hft (ft_nop_id _)).
    iApply ("HK" with "HV HI HB Hpos Hneg").
  Qed.

  Lemma wp_stock_assign_set_val_in tu ρ (solver pidx ptmp values : ptr) qo qv index value pold nold (K : Kpred) :
    sub_module stock_propagation_tu tu ->
    _this ρ = solver -> _local ρ "idx" = pidx -> _local ρ "tmp" = ptmp ->
    0 < index <= 2147483647 -> -1 <= value <= 1 ->
    let V := (solver |-> indexed_bufferR stock_internal_class Tschar "vals" qo qv values)%I in
    let I := (pidx |-> primR Tint 1$c (Vint index))%I in
    let B := (ptmp |-> primR Tschar 1$c (Vint value))%I in
    denoteModule stock_propagation_tu ** V ** I ** B **
    stock_assignment_byteR values index pold ** stock_assignment_byteR values (-index) nold **
    (V -* I -* B -* stock_assignment_byteR values index value -* stock_assignment_byteR values (-index) (-value) -*
      wp_block tu ρ (skipn 24 stock_assign_body) K)
    |-- wp_block tu ρ (skipn 21 stock_assign_body) K.
  Proof.
    intros Hsub Hthis Hidx Htmp Hindex Hvalue V I B.
    iIntros "(#HM & HV & HI & HB & Hpos & Hneg & HK)".
    rewrite stock_assign_set_val_in_tu
      (wp_block_unfold tu ρ (stock_assign_set_val :: release_assert :: release_assert :: skipn 24 stock_assign_body) K).
    iModIntro. iNext. iModIntro.
    iApply (wp_frame stock_propagation_tu tu ρ stock_assign_set_val _ _ Hsub with "[] [HV HI HB Hpos Hneg HK]").
    { iIntros (rt) "$". }
    iApply (wp_stock_assign_set_val_statement with "[$HM $HV $HI $HB $Hpos $Hneg HK]");
      [exact Hthis|exact Hidx|exact Htmp|exact Hindex|exact Hvalue|].
    iIntros "HV HI HB Hpos Hneg".
    cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono.
    iApply wp_stock_release_assert. iApply wp_stock_release_assert.
    iApply ("HK" with "HV HI HB Hpos Hneg").
  Qed.

  Theorem wp_stock_assign_set_val ρ (solver pidx ptmp values : ptr) qo qv index value pold nold (K : Kpred) :
    _this ρ = solver -> _local ρ "idx" = pidx -> _local ρ "tmp" = ptmp ->
    0 < index <= 2147483647 -> -1 <= value <= 1 ->
    let V := (solver |-> indexed_bufferR stock_internal_class Tschar "vals" qo qv values)%I in
    let I := (pidx |-> primR Tint 1$c (Vint index))%I in
    let B := (ptmp |-> primR Tschar 1$c (Vint value))%I in
    denoteModule stock_propagation_tu ** V ** I ** B **
    stock_assignment_byteR values index pold ** stock_assignment_byteR values (-index) nold **
    (V -* I -* B -* stock_assignment_byteR values index value -* stock_assignment_byteR values (-index) (-value) -*
      wp_block stock_propagation_tu ρ (skipn 24 stock_assign_body) K)
    |-- wp_block stock_propagation_tu ρ (skipn 21 stock_assign_body) K.
  Proof. apply wp_stock_assign_set_val_in. reflexivity. Qed.

  Theorem wp_stock_assign_sign_and_set_val ρ (solver plit pidx values : ptr) qo qv literal pold nold (K : Kpred) :
    _this ρ = solver -> _local ρ "lit" = plit -> _local ρ "idx" = pidx ->
    -2147483647 <= literal <= 2147483647 -> literal <> 0 ->
    let index := Z.abs literal in
    let sign := Z.sgn literal in
    let V := (solver |-> indexed_bufferR stock_internal_class Tschar "vals" qo qv values)%I in
    let L := (plit |-> primR Tint 1$m (Vint literal))%I in
    let I := (pidx |-> primR Tint 1$c (Vint index))%I in
    denoteModule stock_propagation_tu ** reference_to stock_sign_type (_global stock_sign_name) ** V ** L ** I **
    stock_assignment_byteR values index pold ** stock_assignment_byteR values (-index) nold **
    (Forall ptmp : ptr, V -* L -* I -* ptmp |-> primR Tschar 1$c (Vint sign) -*
      stock_assignment_byteR values index sign -* stock_assignment_byteR values (-index) (-sign) -*
      wp_block stock_propagation_tu (Rbind "tmp" ptmp ρ) (skipn 24 stock_assign_body)
        (stock_assign_local_scope "tmp" Tschar ptmp K))
    |-- wp_block stock_propagation_tu ρ (skipn 20 stock_assign_body) K.
  Proof.
    intros Hthis Hlit Hidx Hbounds Hnonzero index sign V L I.
    iIntros "(#HM & #HF & HV & HL & HI & Hpos & Hneg & HK)".
    iApply (wp_stock_assign_sign_decl with "[$HM $HF $HL HV HI Hpos Hneg HK]");
      [exact Hlit|unfold int_bound; lia|].
    iIntros (ptmp) "HL HB".
    iApply (wp_stock_assign_set_val with "[$HM $HV $HI $HB $Hpos $Hneg HL HK]");
      [exact Hthis|exact Hidx|reflexivity|unfold index; lia| |].
    { unfold sign. rewrite -stock_sign_value. repeat case_bool_decide; lia. }
    iIntros "HV HI HB Hpos Hneg". iApply ("HK" with "HV HL HI HB Hpos Hneg").
  Qed.
End AssignmentSetValCall.

Definition stock_assign_lucky_phase :=
  Ecast Cl2r (Emember true stock_decision_this (field_name.Id "searching_lucky_phases") false Tbool).
Definition stock_assign_save_phase :=
  Sexpr (Eassign (stock_phase_slot_at "saved" stock_set_val_call_idx) stock_set_val_call_tmp Tschar).
Definition stock_assign_phase_branch :=
  Sif None None (Eunop Unot stock_assign_lucky_phase Tbool) stock_assign_save_phase Sskip.

Lemma stock_assign_phase_branch_in_tu :
  skipn 24 stock_assign_body = stock_assign_phase_branch :: skipn 25 stock_assign_body.
Proof. vm_compute. reflexivity. Qed.

Section AssignmentPhaseSave.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_assign_lucky_phaseR (solver : ptr) q lucky :=
    (solver ,, _field (Field stock_internal_class (field_name.Id "searching_lucky_phases"))
      |-> primR Tbool q$m (Vbool lucky))%I.

  Definition stock_saved_phaseR (solver buffer : ptr) qs qb qe count idx value :=
    (stock_libcpp_vector_extentR stock_phase_vector_class Tschar
      (stock_phase_vector_address solver "saved") buffer qs qb qe count **
      stock_assignment_byteR buffer idx value)%I.

  Local Lemma wp_stock_assign_save_phase ρ (solver pidx ptmp buffer : ptr)
      qo qph qs qb qe count idx old value (K : Kpred) :
    _this ρ = solver -> _local ρ "idx" = pidx -> _local ρ "tmp" = ptmp ->
    0 <= idx < count -> int_bound idx ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let H := stock_phasesR solver qph in
    let I := (pidx |-> primR Tint 1$c (Vint idx))%I in
    let B := (ptmp |-> primR Tschar 1$c (Vint value))%I in
    let S old := stock_saved_phaseR solver buffer qs qb qe count idx old in
    denoteModule stock_decision_tu ** O ** H ** I ** B ** S old **
    (O -* H -* I -* B -* S value -* K Normal)
    |-- wp stock_propagation_tu ρ stock_assign_save_phase K.
  Proof.
    intros Hthis Hidx Htmp Hrange Hbound O H I B S.
    iIntros "(#HD & HO & Hph & HI & HB & ([HV HE] & HC) & HK)".
    unfold stock_assign_save_phase. iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of is_bf_glvalue].
    iApply wp_lval_assign.
    assert (Hver : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver /=. unfold WPE.Mseq.
    unfold stock_set_val_call_tmp.
    iApply (wp_stock_local_schar ρ "tmp" ptmp 1 true value with "[$HB HO Hph HI HV HE HC HK]"); [exact Htmp|].
    iIntros "HB".
    iDestruct (observe (reference_to Tschar _) with "HC") as "#Href".
    iApply (wp_stock_phase_slot_at stock_propagation_tu eq_refl _ solver buffer "saved"
      qo qph qs qb idx stock_set_val_call_idx I with "[$HD $HO $Hph $HV $HI $Href HB HC HE HK]");
      [exact Hthis|lia|exact Hbound|reflexivity| |].
    { intros K_e. iIntros "[HI HK]". unfold stock_set_val_call_idx.
      iApply (wp_stock_assign_read_idx with "[$HI HK]"); [exact Hidx|].
      iIntros "HI". iApply ("HK" with "[] HI"). iPureIntro. apply ft_nop_id. }
    iIntros (ft Hft) "HO Hph HV HI".
    iEval (unfold stock_assignment_byteR; rewrite primR_anyR) in "HC". iFrame "HC".
    iIntros "HC". iEval (rewrite tptsto_fuzzyR_intro tptsto_fuzzyR_Vxxx_primR //) in "HC".
    iApply (ft_nop_seq stock_propagation_tu _ _ Hft (ft_nop_id _)).
    iApply ("HK" with "HO Hph HI HB [$HV $HE $HC]").
  Qed.

  Lemma wp_stock_assign_phase_branch_in tu ρ (solver pidx ptmp buffer : ptr)
      qo qph qs qb qe ql count idx old value lucky (K : Kpred) :
    sub_module stock_propagation_tu tu ->
    _this ρ = solver -> _local ρ "idx" = pidx -> _local ρ "tmp" = ptmp ->
    0 <= idx < count -> int_bound idx ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let H := stock_phasesR solver qph in
    let I := (pidx |-> primR Tint 1$c (Vint idx))%I in
    let B := (ptmp |-> primR Tschar 1$c (Vint value))%I in
    let F := stock_assign_lucky_phaseR solver ql lucky in
    let S old := stock_saved_phaseR solver buffer qs qb qe count idx old in
    denoteModule stock_decision_tu ** O ** H ** I ** B ** F ** S old **
    (O -* H -* I -* B -* F -* S (if lucky then old else value) -*
      wp_block tu ρ (skipn 25 stock_assign_body) K)
    |-- wp_block tu ρ (skipn 24 stock_assign_body) K.
  Proof.
    intros Hsub Hthis Hidx Htmp Hrange Hbound O H I B F S.
    rewrite stock_assign_phase_branch_in_tu. unfold stock_assign_phase_branch.
    set (P := (denoteModule stock_decision_tu ** O ** H ** I ** B ** F ** S old **
      (O -* H -* I -* B -* F -* S (if lucky then old else value) -*
        wp_block tu ρ (skipn 25 stock_assign_body) K))%I).
    iApply (wp_block_if _ _ _ _ _ _ _ (negb lucky) P P).
    - intros K_e. iIntros "((#HD & HO & Hph & HI & HB & HF & HS & HK) & Htest)".
      iApply wp_operand_unop. unfold stock_assign_lucky_phase, stock_decision_this.
      iApply (wp_op_field_bool tu ρ stock_internal_class "searching_lucky_phases" false
        with "[$HO $HF Hph HI HB HS HK Htest]"); [exact Hthis|].
      iIntros "HF HO". iExists (Vbool (negb lucky)). iSplitR; [iPureIntro; apply eval_not_bool|].
      iApply ("Htest" with "[] [$HD $HO $Hph $HI $HB $HF $HS $HK]"). iPureIntro. apply ft_nop_id.
    - intros Hlucky. apply negb_true_iff in Hlucky.
      iIntros "(#HD & HO & Hph & HI & HB & HF & HS & HK)".
      iApply (wp_frame stock_propagation_tu tu ρ stock_assign_save_phase _ _ Hsub
        with "[] [HO Hph HI HB HF HS HK]").
      { iIntros (rt) "$". }
      iApply (wp_stock_assign_save_phase with "[$HD $HO $Hph $HI $HB $HS HF HK]");
        [exact Hthis|exact Hidx|exact Htmp|exact Hrange|exact Hbound|].
      iIntros "HO Hph HI HB HS". rewrite Hlucky.
      iApply ("HK" with "HO Hph HI HB HF HS").
    - intros Hlucky. apply negb_false_iff in Hlucky.
      iApply wp_skip_seq. iIntros "(_ & HO & Hph & HI & HB & HF & HS & HK)".
      rewrite Hlucky. iApply ("HK" with "HO Hph HI HB HF HS").
  Qed.

  Theorem wp_stock_assign_phase_branch ρ (solver pidx ptmp buffer : ptr)
      qo qph qs qb qe ql count idx old value lucky (K : Kpred) :
    _this ρ = solver -> _local ρ "idx" = pidx -> _local ρ "tmp" = ptmp ->
    0 <= idx < count -> int_bound idx ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let H := stock_phasesR solver qph in
    let I := (pidx |-> primR Tint 1$c (Vint idx))%I in
    let B := (ptmp |-> primR Tschar 1$c (Vint value))%I in
    let F := stock_assign_lucky_phaseR solver ql lucky in
    let S old := stock_saved_phaseR solver buffer qs qb qe count idx old in
    denoteModule stock_decision_tu ** O ** H ** I ** B ** F ** S old **
    (O -* H -* I -* B -* F -* S (if lucky then old else value) -*
      wp_block stock_propagation_tu ρ (skipn 25 stock_assign_body) K)
    |-- wp_block stock_propagation_tu ρ (skipn 24 stock_assign_body) K.
  Proof. apply wp_stock_assign_phase_branch_in. reflexivity. Qed.

  Theorem wp_stock_assign_values_and_phase ρ (solver plit pidx values saved : ptr)
      qo qv qph qs qb qe ql literal count pold nold old_phase lucky (K : Kpred) :
    _this ρ = solver -> _local ρ "lit" = plit -> _local ρ "idx" = pidx ->
    -2147483647 <= literal <= 2147483647 -> literal <> 0 -> Z.abs literal < count ->
    let idx := Z.abs literal in
    let sign := Z.sgn literal in
    let V := (solver |-> indexed_bufferR stock_internal_class Tschar "vals" qo qv values)%I in
    let L := (plit |-> primR Tint 1$m (Vint literal))%I in
    let I := (pidx |-> primR Tint 1$c (Vint idx))%I in
    let H := stock_phasesR solver qph in
    let F := stock_assign_lucky_phaseR solver ql lucky in
    let S value := stock_saved_phaseR solver saved qs qb qe count idx value in
    denoteModule stock_decision_tu ** denoteModule stock_propagation_tu **
    reference_to stock_sign_type (_global stock_sign_name) ** V ** L ** I ** H ** F ** S old_phase **
    stock_assignment_byteR values idx pold ** stock_assignment_byteR values (-idx) nold **
    (Forall ptmp : ptr, V -* L -* I -* H -* F -* S (if lucky then old_phase else sign) -*
      ptmp |-> primR Tschar 1$c (Vint sign) -*
      stock_assignment_byteR values idx sign -* stock_assignment_byteR values (-idx) (-sign) -*
      wp_block stock_propagation_tu (Rbind "tmp" ptmp ρ) (skipn 25 stock_assign_body)
        (stock_assign_local_scope "tmp" Tschar ptmp K))
    |-- wp_block stock_propagation_tu ρ (skipn 20 stock_assign_body) K.
  Proof.
    intros Hthis Hlit Hidx Hbound Hnonnull Hrange idx sign V L I H F S.
    iIntros "(#HD & #HM & #Hsign & HV & HL & HI & Hph & HF & HS & HP & HN & HK)".
    iApply (wp_stock_assign_sign_and_set_val with "[$HM $Hsign $HV $HL $HI $HP $HN Hph HF HS HK]");
      [exact Hthis|exact Hlit|exact Hidx|exact Hbound|exact Hnonnull|].
    iIntros (ptmp) "HV HL HI HB HP HN".
    iEval (unfold V, indexed_bufferR; rewrite _at_sep) in "HV".
    iDestruct "HV" as "[HO Hvals]".
    iApply (wp_stock_assign_phase_branch with "[$HD $HO $Hph $HI $HB $HF $HS Hvals HL HP HN HK]");
      [exact Hthis|exact Hidx|reflexivity|unfold idx; lia|unfold int_bound, idx; lia|].
    iIntros "HO Hph HI HB HF HS".
    iApply ("HK" with "[HO Hvals] HL HI Hph HF HS HB HP HN").
    unfold V, indexed_bufferR. rewrite _at_sep. iFrame.
  Qed.
End AssignmentPhaseSave.

Definition stock_trail_const_int_ref := Tref (Tconst Tint).
Definition stock_trail_push_name : obj_name :=
  Nscoped stock_trail_vector_class (Nfunction function_qualifiers.N "push_back" [stock_trail_const_int_ref]).
Definition stock_trail_emplace_name : obj_name :=
  Ninst (Nscoped stock_trail_vector_class (Nfunction function_qualifiers.N "emplace_back" [stock_trail_const_int_ref]))
    [Apack [Atype stock_trail_const_int_ref]].
Definition stock_trail_vector_this := Ethis (Tptr (Tnamed stock_trail_vector_class)).
Definition stock_trail_push_emplace_call :=
  Emember_call true
    (inl (stock_trail_emplace_name, Direct,
      Tfunction (@FunctionType type CC_C Ar_Definite (Tref Tint) [stock_trail_const_int_ref])))
    stock_trail_vector_this [Evar "__x" stock_trail_const_int_ref].
Definition stock_trail_push_ast :=
  Build_Method Tvoid stock_trail_vector_class QM [("__x"%pstring, stock_trail_const_int_ref)]
    CC_C Ar_Definite exception_spec.MayThrow (Some (UserDefined (Sseq [Sexpr stock_trail_push_emplace_call]))).
Definition stock_trail_emplace_ast :=
  Build_Method (Tref Tint) stock_trail_vector_class QM [("__args"%pstring, stock_trail_const_int_ref)]
    CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq (stock_method_statements stock_propagation_tu stock_trail_emplace_name)))).
Definition stock_assignment_trail_arg :=
  Ecast (Cnoop stock_trail_const_int_ref) (Evar "lit" Tint).
Definition stock_assignment_trail_call :=
  Emember_call false
    (inl (stock_trail_push_name, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [stock_trail_const_int_ref])))
    stock_trail_vector_field [stock_assignment_trail_arg].

Lemma stock_trail_push_in_tu :
  stock_propagation_tu.(symbols) !! stock_trail_push_name = Some (Omethod stock_trail_push_ast).
Proof. vm_compute. reflexivity. Qed.

Lemma stock_trail_emplace_in_tu :
  stock_propagation_tu.(symbols) !! stock_trail_emplace_name = Some (Omethod stock_trail_emplace_ast).
Proof. vm_compute. reflexivity. Qed.

Lemma stock_assignment_trail_call_in_tu :
  skipn 25 stock_assign_body = Sexpr stock_assignment_trail_call :: skipn 26 stock_assign_body.
Proof. vm_compute. reflexivity. Qed.

Section AssignmentTrailPush.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_trail_argR (arg src : ptr) :=
    (arg |-> primR (Tref Tint) 1$m (Vref src))%I.

  Theorem wp_stock_trail_push_emplace_result (vec arg src : ptr) qv
      (Before After : mpred) (Q : ptr -> epred) :
    let V := (vec |-> structR stock_trail_vector_class qv$m)%I in
    (forall (pa : ptr) (Qemplace : ptr -> epred),
      V ** stock_trail_argR pa src ** Before **
      (Forall (rp slot : ptr), stock_trail_argR pa src -* After -* rp |-> primR (Tref Tint) 1$m (Vref slot) -* Qemplace rp)
      |-- wp_method stock_propagation_tu stock_trail_emplace_ast [vec; pa] Qemplace) ->
    denoteModule stock_propagation_tu ** V ** stock_trail_argR arg src ** Before **
    (Forall rp : ptr, stock_trail_argR arg src -* After -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_propagation_tu stock_trail_push_ast [vec; arg] Q.
  Proof.
    intros V Hemplace. iIntros "(#HM & HV & HA & HB & HQ)".
    iApply wp_method_intro. unfold stock_trail_push_ast. cbn. iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [HV HA HB HQ]"); [iIntros (rt); iApply Kmeth_to_Kcleanup|].
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard, stock_trail_push_emplace_call. cbn [valcat_of is_bf_glvalue].
    iApply wp_lval_member_call; [reflexivity|]. unfold wp_mcall.
    assert (Hver : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    unfold stock_trail_vector_this.
    iApply (wp_this_read_arrow stock_propagation_tu _ stock_trail_vector_class vec qv false
      with "[$HV HA HB HQ]"); [reflexivity|].
    iIntros "HV". iIntros (pre post e Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post e; simpl.
    iIntros (pa). iApply wp_initialize_intro. cbn [qual_norm].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_var. cbn [read_decl erase_qualifiers].
    iExists src. iSplit.
    { iExists (cQp.mk false 1). iFrame "HA". }
    iIntros "Hpa". unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_propagation_tu stock_trail_emplace_name stock_trail_emplace_ast
      stock_trail_vector_class (Tref Tint) [stock_trail_const_int_ref] [vec; pa]
      with "[$HM HV HA HB Hpa HQ]"); [exact stock_trail_emplace_in_tu|reflexivity|eexists; reflexivity|].
    iApply (Hemplace with "[$HV $Hpa $HB HA HQ]").
    iIntros (rp slot) "Hpa HAfter Hret".
    assert (Hdestroy : FreeTemps.seqs_rev (early_destroy stock_propagation_tu
      (zip_with (fun '(ty, _) p => (ty, p))
        [(stock_trail_const_int_ref, Evar "__x" stock_trail_const_int_ref)] [pa])) =
      (FreeTemps.delete None stock_trail_const_int_ref pa >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (unfold stock_trail_argR; rewrite primR_anyR) in "Hpa". iFrame "Hpa".
    iApply interp_intro_id. iExists slot. iFrame "Hret".
    iApply (ft_nop_seq stock_propagation_tu _ _
      (ft_nop_seq _ _ _ (ft_nop_id _) (ft_nop_id _)) (ft_nop_id _)).
    cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono. iApply wp_block_nil.
    iApply (Kmeth_void_normal Q (stock_trail_argR arg src ** After)%I).
    iFrame "HA HAfter". iIntros (rr) "[HA HAfter] Hret". iApply ("HQ" with "HA HAfter Hret").
  Qed.

  Theorem wp_stock_trail_push_emplace (vec arg src slot : ptr) qv
      (Before After : mpred) (Q : ptr -> epred) :
    let V := (vec |-> structR stock_trail_vector_class qv$m)%I in
    (forall (pa : ptr) (Qemplace : ptr -> epred),
      V ** stock_trail_argR pa src ** Before **
      (Forall rp : ptr, stock_trail_argR pa src -* After -* rp |-> primR (Tref Tint) 1$m (Vref slot) -* Qemplace rp)
      |-- wp_method stock_propagation_tu stock_trail_emplace_ast [vec; pa] Qemplace) ->
    denoteModule stock_propagation_tu ** V ** stock_trail_argR arg src ** Before **
    (Forall rp : ptr, stock_trail_argR arg src -* After -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_propagation_tu stock_trail_push_ast [vec; arg] Q.
  Proof.
    intros V Hemplace. apply wp_stock_trail_push_emplace_result.
    intros pa Qemplace. iIntros "(HV & HA & HB & HQ)".
    iApply (Hemplace with "[$HV $HA $HB HQ]").
    iIntros (rp) "HA HAfter Hret". iApply ("HQ" $! rp slot with "HA HAfter Hret").
  Qed.

  Local Lemma wp_stock_assignment_trail_push_statement ρ (solver plit : ptr) qo qv literal
      (Before After : mpred) (K : Kpred) :
    _this ρ = solver -> _local ρ "lit" = plit ->
    let vec := stock_trail_vector_address solver in
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let V := (vec |-> structR stock_trail_vector_class qv$m)%I in
    let L := (plit |-> primR Tint 1$m (Vint literal))%I in
    (forall (pa : ptr) (Qemplace : ptr -> epred),
      V ** stock_trail_argR pa plit ** L ** Before **
      (Forall (rp slot : ptr), stock_trail_argR pa plit -* L -* After -* rp |-> primR (Tref Tint) 1$m (Vref slot) -* Qemplace rp)
      |-- wp_method stock_propagation_tu stock_trail_emplace_ast [vec; pa] Qemplace) ->
    denoteModule stock_propagation_tu ** O ** V ** L ** Before **
    (O -* L -* After -* K Normal)
    |-- wp stock_propagation_tu ρ (Sexpr stock_assignment_trail_call) K.
  Proof.
    intros Hthis Hlit vec O V L Hemplace. iIntros "(#HM & HO & HV & HL & HB & HK)".
    iApply wp_expr. iNext.
    unfold wp_discard, stock_assignment_trail_call. cbn [valcat_of is_value_type].
    iApply wp_operand_member_call; [reflexivity|]. unfold wp_mcall.
    assert (Hver : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    cbn [read_arrow]. iApply wp_glval_lval; [reflexivity|].
    unfold stock_trail_vector_field, stock_decision_this. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_propagation_tu ρ stock_internal_class solver qo false
      with "[$HO HV HL HB HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers].
    iDestruct (structR_reference_to with "HV") as "#Href".
    iSplitR; [iExact "Href"|].
    iIntros (pre post e Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post e; simpl.
    iIntros (pa). iApply wp_initialize_intro. cbn [qual_norm].
    iApply wp_glval_lval; [reflexivity|]. unfold stock_assignment_trail_arg, stock_trail_const_int_ref.
    iApply wp_lval_cast_noop. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_var. rewrite Hlit. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tint plit) with "HL") as "#HLref".
    iSplitR; [iExact "HLref"|].
    iSplitR; [rewrite (reference_to_erase (Tconst Tint)); iExact "HLref"|].
    iIntros "Hpa". unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_propagation_tu stock_trail_push_name stock_trail_push_ast
      stock_trail_vector_class Tvoid [stock_trail_const_int_ref] [vec; pa]
      with "[$HM HO HV HL HB Hpa HK]"); [exact stock_trail_push_in_tu|reflexivity|eexists; reflexivity|].
    iApply (wp_stock_trail_push_emplace_result vec pa plit qv (L ** Before)%I (L ** After)%I
      with "[$HM $HV $Hpa $HL $HB HO HK]").
    { intros aa Qemplace. iIntros "(HV & HA & [HL HB] & HK)".
      iApply (Hemplace with "[$HV $HA $HL $HB HK]").
      iIntros (rp slot) "HA HL HAfter Hret". iApply ("HK" $! rp slot with "HA [$HL $HAfter] Hret"). }
    iIntros (rp) "Hpa [HL HAfter] Hret".
    assert (Hdestroy : FreeTemps.seqs_rev (early_destroy stock_propagation_tu
      (zip_with (fun '(ty, _) p => (ty, p)) [(stock_trail_const_int_ref, stock_assignment_trail_arg)] [pa])) =
      (FreeTemps.delete None stock_trail_const_int_ref pa >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (unfold stock_trail_argR; rewrite primR_anyR) in "Hpa". iFrame "Hpa".
    iApply interp_intro_id. rewrite operand_receive.unlock. iExists Vvoid.
    iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    iApply (ft_nop_seq stock_propagation_tu _ _
      (ft_nop_seq _ _ _ (ft_nop_id _) (ft_nop_id _)) (ft_nop_id _)).
    iApply ("HK" with "HO HL HAfter").
  Qed.
  Theorem wp_stock_assignment_trail_push_result_in tu ρ (solver plit : ptr) qo qv literal
      (Before After : mpred) (K : Kpred) :
    sub_module stock_propagation_tu tu ->
    _this ρ = solver -> _local ρ "lit" = plit ->
    let vec := stock_trail_vector_address solver in
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let V := (vec |-> structR stock_trail_vector_class qv$m)%I in
    let L := (plit |-> primR Tint 1$m (Vint literal))%I in
    (forall (pa : ptr) (Qemplace : ptr -> epred),
      V ** stock_trail_argR pa plit ** L ** Before **
      (Forall (rp slot : ptr), stock_trail_argR pa plit -* L -* After -* rp |-> primR (Tref Tint) 1$m (Vref slot) -* Qemplace rp)
      |-- wp_method stock_propagation_tu stock_trail_emplace_ast [vec; pa] Qemplace) ->
    denoteModule stock_propagation_tu ** O ** V ** L ** Before **
    (O -* L -* After -* wp_block tu ρ (skipn 26 stock_assign_body) K)
    |-- wp_block tu ρ (skipn 25 stock_assign_body) K.
  Proof.
    intros Hsub Hthis Hlit vec O V L Hemplace.
    iIntros "(#HM & HO & HV & HL & HB & HK)".
    rewrite stock_assignment_trail_call_in_tu
      (wp_block_unfold tu ρ (Sexpr stock_assignment_trail_call :: skipn 26 stock_assign_body) K).
    iModIntro. iNext. iModIntro.
    iApply (wp_frame stock_propagation_tu tu ρ (Sexpr stock_assignment_trail_call) _ _ Hsub
      with "[] [HO HV HL HB HK]").
    { iIntros (rt) "$". }
    iApply (wp_stock_assignment_trail_push_statement ρ solver plit qo qv literal Before After _
      Hthis Hlit Hemplace with "[$HM $HO $HV $HL $HB HK]").
    iIntros "HO HL Hafter". cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono.
    iApply ("HK" with "HO HL Hafter").
  Qed.

  Theorem wp_stock_assignment_trail_push_result ρ (solver plit : ptr) qo qv literal
      (Before After : mpred) (K : Kpred) :
    _this ρ = solver -> _local ρ "lit" = plit ->
    let vec := stock_trail_vector_address solver in
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let V := (vec |-> structR stock_trail_vector_class qv$m)%I in
    let L := (plit |-> primR Tint 1$m (Vint literal))%I in
    (forall (pa : ptr) (Qemplace : ptr -> epred),
      V ** stock_trail_argR pa plit ** L ** Before **
      (Forall (rp slot : ptr), stock_trail_argR pa plit -* L -* After -* rp |-> primR (Tref Tint) 1$m (Vref slot) -* Qemplace rp)
      |-- wp_method stock_propagation_tu stock_trail_emplace_ast [vec; pa] Qemplace) ->
    denoteModule stock_propagation_tu ** O ** V ** L ** Before **
    (O -* L -* After -* wp_block stock_propagation_tu ρ (skipn 26 stock_assign_body) K)
    |-- wp_block stock_propagation_tu ρ (skipn 25 stock_assign_body) K.
  Proof. apply wp_stock_assignment_trail_push_result_in. reflexivity. Qed.
  Theorem wp_stock_assignment_trail_push_in tu ρ (solver plit slot : ptr) qo qv literal
      (Before After : mpred) (K : Kpred) :
    sub_module stock_propagation_tu tu ->
    _this ρ = solver -> _local ρ "lit" = plit ->
    let vec := stock_trail_vector_address solver in
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let V := (vec |-> structR stock_trail_vector_class qv$m)%I in
    let L := (plit |-> primR Tint 1$m (Vint literal))%I in
    (forall (pa : ptr) (Qemplace : ptr -> epred),
      V ** stock_trail_argR pa plit ** L ** Before **
      (Forall rp : ptr, stock_trail_argR pa plit -* L -* After -* rp |-> primR (Tref Tint) 1$m (Vref slot) -* Qemplace rp)
      |-- wp_method stock_propagation_tu stock_trail_emplace_ast [vec; pa] Qemplace) ->
    denoteModule stock_propagation_tu ** O ** V ** L ** Before **
    (O -* L -* After -* wp_block tu ρ (skipn 26 stock_assign_body) K)
    |-- wp_block tu ρ (skipn 25 stock_assign_body) K.
  Proof.
    intros Hsub Hthis Hlit vec O V L Hemplace.
    apply (wp_stock_assignment_trail_push_result_in tu ρ solver plit qo qv literal Before After K Hsub Hthis Hlit).
    intros pa Qemplace. iIntros "(HV & HA & HL & HB & HQ)".
    iApply (Hemplace with "[$HV $HA $HL $HB HQ]").
    iIntros (rp) "HA HL HAfter Hret". iApply ("HQ" $! rp slot with "HA HL HAfter Hret").
  Qed.
  Theorem wp_stock_assignment_trail_push ρ (solver plit slot : ptr) qo qv literal
      (Before After : mpred) (K : Kpred) :
    _this ρ = solver -> _local ρ "lit" = plit ->
    let vec := stock_trail_vector_address solver in
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let V := (vec |-> structR stock_trail_vector_class qv$m)%I in
    let L := (plit |-> primR Tint 1$m (Vint literal))%I in
    (forall (pa : ptr) (Qemplace : ptr -> epred),
      V ** stock_trail_argR pa plit ** L ** Before **
      (Forall rp : ptr, stock_trail_argR pa plit -* L -* After -* rp |-> primR (Tref Tint) 1$m (Vref slot) -* Qemplace rp)
      |-- wp_method stock_propagation_tu stock_trail_emplace_ast [vec; pa] Qemplace) ->
    denoteModule stock_propagation_tu ** O ** V ** L ** Before **
    (O -* L -* After -* wp_block stock_propagation_tu ρ (skipn 26 stock_assign_body) K)
    |-- wp_block stock_propagation_tu ρ (skipn 25 stock_assign_body) K.
  Proof. apply wp_stock_assignment_trail_push_in. reflexivity. Qed.
End AssignmentTrailPush.

Definition stock_trail_capacity_class : globname :=
  Nscoped stock_trail_vector_class (Nfirst_child "__cap_").
Definition stock_trail_int_pointer := Tptr Tint.
Definition stock_trail_cap_record :=
  Emember true stock_trail_vector_this (Nfirst_child "__cap_") false (Tnamed stock_trail_capacity_class).
Definition stock_trail_cap_read :=
  Ecast Cl2r (Emember false stock_trail_cap_record (field_name.Id "__cap_") false stock_trail_int_pointer).
Definition stock_trail_cursor_read := Ecast Cl2r (Evar "__end" stock_trail_int_pointer).
Definition stock_trail_spare_test := Ebinop Blt stock_trail_cursor_read stock_trail_cap_read Tbool.
Definition stock_trail_cursor_decl := Sdecl [Dvar "__end" stock_trail_int_pointer
  (Some (indexed_buffer_read stock_trail_vector_class Tint "__end_"))].
Definition stock_trail_emplace_body := stock_method_statements stock_propagation_tu stock_trail_emplace_name.
Definition stock_trail_emplace_branch (spare : bool) :=
  match nth_error stock_trail_emplace_body 1 with
  | Some (Sif _ _ _ fast slow) => if spare then fast else slow
  | _ => Sskip
  end.
Definition stock_trail_emplace_dispatch := Sif None None stock_trail_spare_test
  (stock_trail_emplace_branch true) (stock_trail_emplace_branch false).

Lemma stock_trail_emplace_dispatch_in_tu :
  stock_trail_emplace_body = stock_trail_cursor_decl :: stock_trail_emplace_dispatch :: skipn 2 stock_trail_emplace_body.
Proof. vm_compute. reflexivity. Qed.

Section AssignmentTrailDispatch.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_trail_capacity_address (vec : ptr) :=
    vec ,, _field (Field stock_trail_vector_class (Nfirst_child "__cap_")).
  Definition stock_trail_capacityR (vec cap : ptr) qc qcap :=
    (stock_trail_capacity_address vec |-> structR stock_trail_capacity_class qc$m **
     stock_trail_capacity_address vec ,, _field (Field stock_trail_capacity_class (field_name.Id "__cap_"))
       |-> primR stock_trail_int_pointer qcap$m (Vptr cap))%I.
  Definition stock_trail_endR (vec last : ptr) qe :=
    (vec ,, _field (Field stock_trail_vector_class (field_name.Id "__end_"))
      |-> primR stock_trail_int_pointer qe$m (Vptr last))%I.

  Local Lemma wp_stock_trail_cap_read ρ (vec cap : ptr) qv qc qcap K :
    _this ρ = vec ->
    let V := (vec |-> structR stock_trail_vector_class qv$m)%I in
    let C := stock_trail_capacityR vec cap qc qcap in
    V ** C ** (V -* C -* K (Vptr cap) FreeTemps.id)
    |-- wp_operand stock_propagation_tu ρ stock_trail_cap_read K.
  Proof.
    intros Hthis V C. iIntros "(HV & [HC HP] & HK)".
    unfold stock_trail_cap_read, stock_trail_cap_record, stock_trail_vector_this.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_member; [reflexivity|]. iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_propagation_tu ρ stock_trail_vector_class vec qv false
      with "[$HV HC HP HK]"); [exact Hthis|].
    iIntros "HV". cbn [read_decl erase_qualifiers].
    iDestruct (structR_reference_to with "HC") as "#Hrecord".
    iDestruct (observe (reference_to stock_trail_int_pointer _) with "HP") as "#Hcap".
    iSplitR; [iExact "Hrecord"|]. iSplitR; [iExact "Hcap"|].
    iExists (Vptr cap). iSplit.
    - iExists (cQp.mk false qcap). iFrame "HP".
    - iApply ("HK" with "HV [$HC $HP]").
  Qed.

  Local Lemma wp_stock_trail_cursor_read ρ (pend last : ptr) K :
    _local ρ "__end" = pend ->
    let E := (pend |-> primR stock_trail_int_pointer 1$m (Vptr last))%I in
    E ** (E -* K (Vptr last) FreeTemps.id)
    |-- wp_operand stock_propagation_tu ρ stock_trail_cursor_read K.
  Proof.
    intros Hlocal E. iIntros "[HE HK]".
    unfold stock_trail_cursor_read. iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_var. rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to stock_trail_int_pointer pend) with "HE") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vptr last). iSplit.
    - iExists (cQp.mk false 1). iFrame "HE".
    - iApply ("HK" with "HE").
  Qed.

  Local Lemma wp_stock_trail_spare_test ρ (vec pend last cap : ptr) qv qc qcap spare K :
    _this ρ = vec -> _local ρ "__end" = pend ->
    let V := (vec |-> structR stock_trail_vector_class qv$m)%I in
    let C := stock_trail_capacityR vec cap qc qcap in
    let E := (pend |-> primR stock_trail_int_pointer 1$m (Vptr last))%I in
    ptr_ord_comparable last cap N.ltb spare ** V ** C ** E **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* V -* C -* E -* K (Vbool spare) ft)
    |-- wp_operand stock_propagation_tu ρ stock_trail_spare_test K.
  Proof.
    intros Hthis Hlocal V C E. iIntros "(#Hcmp & HV & [HC HP] & HE & HK)".
    iDestruct (observe (has_type (Vptr cap) stock_trail_int_pointer) with "HP") as "#Hcap".
    iDestruct (observe (has_type (Vptr last) stock_trail_int_pointer) with "HE") as "#Hlast".
    iAssert C with "[$HC $HP]" as "HC".
    assert (Hcmp : (ptr_ord_comparable last cap N.ltb spare **
      has_type (Vptr last) stock_trail_int_pointer ** has_type (Vptr cap) stock_trail_int_pointer)%I
      |-- eval_binop stock_propagation_tu Blt stock_trail_int_pointer stock_trail_int_pointer Tbool
        (Vptr last) (Vptr cap) (Vbool spare) ** True).
    { iIntros "H". iSplitL "H"; [|done]. iRight.
      iDestruct (eval_ptr_lt stock_propagation_tu Tint last cap spare with "H") as "[$ _]". }
    unfold stock_trail_spare_test. iApply wp_operand_binop; [reflexivity|].
    iApply eval2_intro. iSplit.
    - iApply (wp_stock_trail_cursor_read with "[$HE HV HC HK]"); [exact Hlocal|].
      iIntros "HE". iApply (wp_stock_trail_cap_read with "[$HV $HC HE HK]"); [exact Hthis|].
      iIntros "HV HC". iExists (Vbool spare). iSplitR; [iApply Hcmp; iFrame "#"|].
      iApply ("HK" with "[] HV HC HE"). iPureIntro. apply ft_nop_seq; apply ft_nop_id.
    - iApply (wp_stock_trail_cap_read with "[$HV $HC HE HK]"); [exact Hthis|].
      iIntros "HV HC". iApply (wp_stock_trail_cursor_read with "[$HE HV HC HK]"); [exact Hlocal|].
      iIntros "HE". iExists (Vbool spare). iSplitR; [iApply Hcmp; iFrame "#"|].
      iApply ("HK" with "[] HV HC HE"). iPureIntro. apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Theorem wp_stock_trail_emplace_dispatch ρ (vec last cap : ptr) qv qe qc qcap spare (K : Kpred) :
    _this ρ = vec ->
    let V := (vec |-> structR stock_trail_vector_class qv$m)%I in
    let E := stock_trail_endR vec last qe in
    let C := stock_trail_capacityR vec cap qc qcap in
    ptr_ord_comparable last cap N.ltb spare ** V ** E ** C **
    (Forall pend : ptr, V -* E -* C -* pend |-> primR stock_trail_int_pointer 1$m (Vptr last) -*
      wp stock_propagation_tu (Rbind "__end" pend ρ) (stock_trail_emplace_branch spare)
        (Kseq (wp_block stock_propagation_tu (Rbind "__end" pend ρ) (skipn 2 stock_trail_emplace_body))
          (Kfree stock_propagation_tu
            (FreeTemps.id >*> FreeTemps.delete (Some "__end"%pstring) stock_trail_int_pointer pend)%free K)))
    |-- wp_block stock_propagation_tu ρ stock_trail_emplace_body K.
  Proof.
    intros Hthis V E C. iIntros "(#Hcmp & HV & HE & HC & HK)".
    rewrite stock_trail_emplace_dispatch_in_tu
      (wp_block_unfold stock_propagation_tu ρ (stock_trail_cursor_decl :: stock_trail_emplace_dispatch ::
        skipn 2 stock_trail_emplace_body) K).
    unfold stock_trail_cursor_decl. rewrite wp_decls_eq /=.
    iModIntro. iNext. iIntros (pend).
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    iApply (wp_indexed_buffer_read stock_propagation_tu _ stock_trail_vector_class Tint "__end_"
      with "[HV HE HC HK]"); [reflexivity|exact Hthis|].
    iSplitL "HV HE"; [unfold E, indexed_bufferR; rewrite _at_sep _at_offsetR; iFrame|].
    iIntros "Hend Hlocal".
    iEval (unfold indexed_bufferR; rewrite _at_sep _at_offsetR) in "Hend".
    iDestruct "Hend" as "[HV HE]". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hlocal".
    iApply (ft_nop_id stock_propagation_tu). do 2 iModIntro. iNext. iModIntro.
    unfold stock_trail_emplace_dispatch.
    set (P := (ptr_ord_comparable last cap N.ltb spare ** V ** E ** C **
      pend |-> primR stock_trail_int_pointer 1$m (Vptr last) **
      (Forall pend' : ptr, V -* E -* C -* pend' |-> primR stock_trail_int_pointer 1$m (Vptr last) -*
        wp stock_propagation_tu (Rbind "__end" pend' ρ) (stock_trail_emplace_branch spare)
          (Kseq (wp_block stock_propagation_tu (Rbind "__end" pend' ρ) (skipn 2 stock_trail_emplace_body))
            (Kfree stock_propagation_tu
              (FreeTemps.id >*> FreeTemps.delete (Some "__end"%pstring) stock_trail_int_pointer pend')%free K))))%I).
    iApply (wp_block_if _ _ _ _ _ _ _ spare P P).
    - intros K_e. iIntros "((#Hcmp & HV & HE & HC & Hlocal & HK) & Htest)".
      iApply (wp_stock_trail_spare_test with "[$Hcmp $HV $HC $Hlocal HE HK Htest]");
        [exact Hthis|reflexivity|].
      iIntros (ft Hft) "HV HC Hlocal".
      iApply ("Htest" with "[%] [$Hcmp $HV $HE $HC $Hlocal $HK]"); exact Hft.
    - intros ->. iIntros "(_ & HV & HE & HC & Hlocal & HK)". iApply ("HK" with "HV HE HC Hlocal").
    - intros ->. iIntros "(_ & HV & HE & HC & Hlocal & HK)". iApply ("HK" with "HV HE HC Hlocal").
    - unfold P. iFrame "Hcmp ∗".
  Qed.

  Theorem wp_stock_trail_emplace_at_capacity_guard (vec arg src last cap : ptr)
      qv qe qc qcap spare (P : mpred) (Q : ptr -> epred) :
    let V := (vec |-> structR stock_trail_vector_class qv$m)%I in
    let E := stock_trail_endR vec last qe in
    let C := stock_trail_capacityR vec cap qc qcap in
    (forall ρ (pend : ptr), _this ρ = vec -> _local ρ "__args" = arg -> get_return_type ρ = Tref Tint ->
      V ** E ** C ** stock_trail_argR arg src ** P **
      pend |-> primR stock_trail_int_pointer 1$m (Vptr last)
      |-- wp stock_propagation_tu (Rbind "__end" pend ρ) (stock_trail_emplace_branch spare)
        (Kseq (wp_block stock_propagation_tu (Rbind "__end" pend ρ) (skipn 2 stock_trail_emplace_body))
          (Kfree stock_propagation_tu
            (FreeTemps.id >*> FreeTemps.delete (Some "__end"%pstring) stock_trail_int_pointer pend)%free (Kmeth Q)))) ->
    ptr_ord_comparable last cap N.ltb spare ** V ** E ** C ** stock_trail_argR arg src ** P
    |-- wp_method stock_propagation_tu stock_trail_emplace_ast [vec; arg] Q.
  Proof.
    intros V E C Hbranch. iIntros "(#Hcmp & HV & HE & HC & HA & HP)".
    iApply wp_method_intro. unfold stock_trail_emplace_ast.
    cbn -[stock_method_statements]. iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [HV HE HC HA HP]"); [iIntros (rt); iApply Kmeth_to_Kcleanup|].
    iApply (wp_stock_trail_emplace_dispatch with "[$Hcmp $HV $HE $HC HA HP]"); [reflexivity|].
    iIntros (pend) "HV HE HC Hcursor". iApply (Hbranch with "[$HV $HE $HC $HA $HP $Hcursor]"); reflexivity.
  Qed.

  Theorem wp_stock_assignment_trail_guard_in tu ρ (solver plit last cap slot : ptr)
      qo qv qe qc qcap literal spare (Before After : mpred) (K : Kpred) :
    sub_module stock_propagation_tu tu ->
    _this ρ = solver -> _local ρ "lit" = plit ->
    let vec := stock_trail_vector_address solver in
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let V := (vec |-> structR stock_trail_vector_class qv$m)%I in
    let L := (plit |-> primR Tint 1$m (Vint literal))%I in
    let E := stock_trail_endR vec last qe in
    let C := stock_trail_capacityR vec cap qc qcap in
    (forall ρ' (arg pend : ptr) (Q : ptr -> epred), _this ρ' = vec -> _local ρ' "__args" = arg ->
      get_return_type ρ' = Tref Tint ->
      V ** E ** C ** stock_trail_argR arg plit ** L ** Before **
      pend |-> primR stock_trail_int_pointer 1$m (Vptr last) **
      (Forall rp : ptr, stock_trail_argR arg plit -* L -* After -* rp |-> primR (Tref Tint) 1$m (Vref slot) -* Q rp)
      |-- wp stock_propagation_tu (Rbind "__end" pend ρ') (stock_trail_emplace_branch spare)
        (Kseq (wp_block stock_propagation_tu (Rbind "__end" pend ρ') (skipn 2 stock_trail_emplace_body))
          (Kfree stock_propagation_tu
            (FreeTemps.id >*> FreeTemps.delete (Some "__end"%pstring) stock_trail_int_pointer pend)%free (Kmeth Q)))) ->
    denoteModule stock_propagation_tu ** O ** V ** L ** ptr_ord_comparable last cap N.ltb spare ** E ** C ** Before **
    (O -* L -* After -* wp_block tu ρ (skipn 26 stock_assign_body) K)
    |-- wp_block tu ρ (skipn 25 stock_assign_body) K.
  Proof.
    intros Hsub Hthis Hlit vec O V L E C Hbranch. iIntros "(#HM & HO & HV & HL & #Hcmp & HE & HC & HB & HK)".
    set (P := (ptr_ord_comparable last cap N.ltb spare ** E ** C ** Before)%I).
    iApply (wp_stock_assignment_trail_push_in tu ρ solver plit slot qo qv literal P After K
      with "[$HM $HO $HV $HL HE HC HB HK]"); [exact Hsub|exact Hthis|exact Hlit| |].
    - intros arg Q. iIntros "(HV & HA & HL & (#Hcmp & HE & HC & HB) & HQ)".
      set (Rest := (L ** Before **
        (Forall rp : ptr, stock_trail_argR arg plit -* L -* After -* rp |-> primR (Tref Tint) 1$m (Vref slot) -* Q rp))%I).
      iApply (wp_stock_trail_emplace_at_capacity_guard vec arg plit last cap qv qe qc qcap spare Rest Q
        with "[$Hcmp $HV $HE $HC $HA HL HB HQ]").
      + intros ρ' pend Hreceiver Harg Hret.
        iIntros "(HV & HE & HC & HA & (HL & HB & HQ) & Hcursor)".
        iApply (Hbranch ρ' arg pend Q Hreceiver Harg Hret with "[$HV $HE $HC $HA $HL $HB $Hcursor $HQ]").
      + unfold Rest. iFrame.
    - unfold P. iFrame "Hcmp HE HC HB HK".
  Qed.
  Theorem wp_stock_assignment_trail_guard ρ (solver plit last cap slot : ptr)
      qo qv qe qc qcap literal spare (Before After : mpred) (K : Kpred) :
    _this ρ = solver -> _local ρ "lit" = plit ->
    let vec := stock_trail_vector_address solver in
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let V := (vec |-> structR stock_trail_vector_class qv$m)%I in
    let L := (plit |-> primR Tint 1$m (Vint literal))%I in
    let E := stock_trail_endR vec last qe in
    let C := stock_trail_capacityR vec cap qc qcap in
    (forall ρ' (arg pend : ptr) (Q : ptr -> epred), _this ρ' = vec -> _local ρ' "__args" = arg ->
      get_return_type ρ' = Tref Tint ->
      V ** E ** C ** stock_trail_argR arg plit ** L ** Before **
      pend |-> primR stock_trail_int_pointer 1$m (Vptr last) **
      (Forall rp : ptr, stock_trail_argR arg plit -* L -* After -* rp |-> primR (Tref Tint) 1$m (Vref slot) -* Q rp)
      |-- wp stock_propagation_tu (Rbind "__end" pend ρ') (stock_trail_emplace_branch spare)
        (Kseq (wp_block stock_propagation_tu (Rbind "__end" pend ρ') (skipn 2 stock_trail_emplace_body))
          (Kfree stock_propagation_tu
            (FreeTemps.id >*> FreeTemps.delete (Some "__end"%pstring) stock_trail_int_pointer pend)%free (Kmeth Q)))) ->
    denoteModule stock_propagation_tu ** O ** V ** L ** ptr_ord_comparable last cap N.ltb spare ** E ** C ** Before **
    (O -* L -* After -* wp_block stock_propagation_tu ρ (skipn 26 stock_assign_body) K)
    |-- wp_block stock_propagation_tu ρ (skipn 25 stock_assign_body) K.
  Proof. apply wp_stock_assignment_trail_guard_in. reflexivity. Qed.
End AssignmentTrailDispatch.

Definition stock_trail_publish_end :=
  Sexpr (Eassign (Emember true stock_trail_vector_this (field_name.Id "__end_") false stock_trail_int_pointer)
    stock_trail_cursor_read stock_trail_int_pointer).
Definition stock_trail_last_pointer := Ebinop Bsub stock_trail_cursor_read (Eint 1 Tint) stock_trail_int_pointer.
Definition stock_trail_return_last := Sreturn (Some (Ederef stock_trail_last_pointer Tint)).

Lemma stock_trail_emplace_tail_in_tu :
  skipn 2 stock_trail_emplace_body = [stock_trail_publish_end; stock_trail_return_last].
Proof. vm_compute. reflexivity. Qed.

Section AssignmentTrailPublication.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_trail_publish_end ρ (vec pend old finish : ptr) qv rest (K : Kpred) :
    _this ρ = vec -> _local ρ "__end" = pend ->
    let V := (vec |-> structR stock_trail_vector_class qv$m)%I in
    let C := (pend |-> primR stock_trail_int_pointer 1$m (Vptr finish))%I in
    V ** C ** stock_trail_endR vec old 1 **
    (V -* C -* stock_trail_endR vec finish 1 -* wp_block stock_propagation_tu ρ rest K)
    |-- wp_block stock_propagation_tu ρ (stock_trail_publish_end :: rest) K.
  Proof.
    intros Hthis Hlocal V C. iIntros "(HV & HC & HE & HK)".
    rewrite (wp_block_unfold stock_propagation_tu ρ (stock_trail_publish_end :: rest) K).
    iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard, stock_trail_publish_end. cbn [valcat_of is_bf_glvalue].
    iApply wp_lval_assign.
    assert (Hversion : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hversion /=. unfold WPE.Mseq.
    iApply (wp_stock_trail_cursor_read with "[$HC HV HE HK]"); [exact Hlocal|].
    iIntros "HC". unfold stock_trail_vector_this. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_propagation_tu ρ stock_trail_vector_class vec qv false
      with "[$HV HC HE HK]"); [exact Hthis|].
    iIntros "HV". cbn [read_decl erase_qualifiers].
    iEval (unfold stock_trail_endR) in "HE".
    iDestruct (observe (reference_to stock_trail_int_pointer _) with "HE") as "#Href".
    iSplitR; [iExact "Href"|]. iEval (rewrite primR_anyR) in "HE". iFrame "HE".
    iIntros "HE". iEval (rewrite tptsto_fuzzyR_intro tptsto_fuzzyR_Vxxx_primR //) in "HE".
    iApply (ft_nop_seq stock_propagation_tu _ _ (ft_nop_id _) (ft_nop_id _)).
    iApply wp_block_fupd_mono. iApply ("HK" with "HV HC HE").
  Qed.

  Local Lemma wp_stock_trail_last_pointer ρ (pend buffer : ptr) index K :
    _local ρ "__end" = pend -> is_Some (size_of σ Tint) ->
    let C := (pend |-> primR stock_trail_int_pointer 1$m (Vptr (buffer .[ Tint ! (index + 1) ])))%I in
    let slot := buffer .[ Tint ! index ] in
    C ** reference_to Tint slot ** (C -* K (Vptr slot) (FreeTemps.id >*> FreeTemps.id)%free)
    |-- wp_operand stock_propagation_tu ρ stock_trail_last_pointer K.
  Proof.
    intros Hlocal Hsize C slot. iIntros "(HC & #Hslot & HK)".
    iDestruct (observe (has_type (Vptr (buffer .[ Tint ! (index + 1) ]))
      stock_trail_int_pointer) with "HC") as "#Htype".
    assert (Heval : has_type (Vptr (buffer .[ Tint ! (index + 1) ])) stock_trail_int_pointer **
      reference_to Tint slot |--
      eval_binop stock_propagation_tu Bsub stock_trail_int_pointer Tint stock_trail_int_pointer
        (Vptr (buffer .[ Tint ! (index + 1) ])) (Vint 1) (Vptr slot)).
    { iIntros "[#Hlast #Hentry]". iRight.
      iApply (eval_ptr_int_sub stock_propagation_tu int_rank.Iint Signed
        (buffer .[ Tint ! (index + 1) ]) slot 1 Tint); [exact Hsize| |].
      { unfold slot. replace index with (index + 1 + (-1)) at 1 by lia. rewrite o_sub_sub. reflexivity. }
      iDestruct (observe (valid_ptr slot) with "Hentry") as "#Hvalid".
      iFrame "Hlast Hvalid". rewrite (has_type_nonptr (Vint 1) Tint) //.
      iPureIntro. apply int_bound_has_type, int_bound_1. }
    unfold stock_trail_last_pointer. iApply wp_operand_binop; [reflexivity|].
    iApply eval2_intro. iSplit.
    - iApply (wp_stock_trail_cursor_read with "[$HC HK]"); [exact Hlocal|].
      iIntros "HC". iApply (wp_op_int _ _ 1); [exact int_bound_1|].
      iExists (Vptr slot). iSplitR.
      + iSplitR; [iApply (Heval with "[$Htype $Hslot]")|done].
      + iApply ("HK" with "HC").
    - iApply (wp_op_int _ _ 1); [exact int_bound_1|].
      iApply (wp_stock_trail_cursor_read with "[$HC HK]"); [exact Hlocal|].
      iIntros "HC". iExists (Vptr slot). iSplitR.
      + iSplitR; [iApply (Heval with "[$Htype $Hslot]")|done].
      + iApply ("HK" with "HC").
  Qed.

  Local Lemma wp_stock_trail_return_last ρ (pend buffer : ptr) index (Q : ptr -> epred) :
    _local ρ "__end" = pend -> get_return_type ρ = Tref Tint -> is_Some (size_of σ Tint) ->
    let C := (pend |-> primR stock_trail_int_pointer 1$m (Vptr (buffer .[ Tint ! (index + 1) ])))%I in
    let slot := buffer .[ Tint ! index ] in
    C ** reference_to Tint slot **
    (Forall rp : ptr, rp |-> primR (Tref Tint) 1$m (Vref slot) -* Q rp)
    |-- wp_block stock_propagation_tu ρ [stock_trail_return_last]
      (Kfree stock_propagation_tu
        (FreeTemps.id >*> FreeTemps.delete (Some "__end"%pstring) stock_trail_int_pointer pend)%free (Kmeth Q)).
  Proof.
    intros Hlocal Hret Hsize C slot. iIntros "(HC & #Hslot & HQ)".
    rewrite wp_block_unfold. iApply wp_return. rewrite Hret.
    cbn [Kseq]. iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro. cbn [qual_norm].
    unfold stock_trail_return_last. iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_deref.
    iApply (wp_stock_trail_last_pointer with "[$HC $Hslot HQ]"); [exact Hlocal|exact Hsize|].
    iIntros "HC". iSplitR; [iExact "Hslot"|]. iIntros "HR".
    iApply (ft_nop_seq stock_propagation_tu _ _ (ft_nop_id _) (ft_nop_id _)).
    iNext. unfold Kfree, Kfree_inner, KP. simpl. iModIntro.
    lazymatch goal with
    | |- ?entails _ =>
      change (entails (interp stock_propagation_tu
        (FreeTemps.id >*> FreeTemps.delete (Some "__end"%pstring) stock_trail_int_pointer pend)%free
        (Kmeth Q (ReturnVal rp))))
    end.
    rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (unfold C; rewrite primR_anyR) in "HC". iFrame "HC".
    iApply Kmeth_val_ret. iApply ("HQ" with "HR").
  Qed.

  Theorem wp_stock_trail_emplace_publish ρ (vec pend buffer previous : ptr) qv index (Q : ptr -> epred) :
    _this ρ = vec -> _local ρ "__end" = pend -> get_return_type ρ = Tref Tint -> is_Some (size_of σ Tint) ->
    let V := (vec |-> structR stock_trail_vector_class qv$m)%I in
    let slot := buffer .[ Tint ! index ] in
    let finish := buffer .[ Tint ! (index + 1) ] in
    V ** stock_trail_endR vec previous 1 ** pend |-> primR stock_trail_int_pointer 1$m (Vptr finish) **
    reference_to Tint slot **
    (Forall rp : ptr, V -* stock_trail_endR vec finish 1 -* rp |-> primR (Tref Tint) 1$m (Vref slot) -* Q rp)
    |-- wp_block stock_propagation_tu ρ (skipn 2 stock_trail_emplace_body)
      (Kfree stock_propagation_tu
        (FreeTemps.id >*> FreeTemps.delete (Some "__end"%pstring) stock_trail_int_pointer pend)%free (Kmeth Q)).
  Proof.
    intros Hthis Hlocal Hret Hsize V slot finish. iIntros "(HV & HE & HC & #Hslot & HQ)".
    rewrite stock_trail_emplace_tail_in_tu.
    iApply (wp_stock_trail_publish_end with "[$HV $HC $HE HQ]"); [exact Hthis|exact Hlocal|].
    iIntros "HV HC HE".
    iApply (wp_stock_trail_return_last with "[$HC $Hslot HV HE HQ]"); [exact Hlocal|exact Hret|exact Hsize|].
    iIntros (rp) "Hret". iApply ("HQ" with "HV HE Hret").
  Qed.

  Theorem wp_stock_assignment_trail_from_branch_in tu ρ (solver plit last cap buffer : ptr)
      qo qv qc qcap literal index spare (Before After : mpred) (K : Kpred) :
    sub_module stock_propagation_tu tu ->
    _this ρ = solver -> _local ρ "lit" = plit -> is_Some (size_of σ Tint) ->
    let vec := stock_trail_vector_address solver in
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let V := (vec |-> structR stock_trail_vector_class qv$m)%I in
    let L := (plit |-> primR Tint 1$m (Vint literal))%I in
    let C := stock_trail_capacityR vec cap qc qcap in
    let slot := buffer .[ Tint ! index ] in
    let finish := buffer .[ Tint ! (index + 1) ] in
    let Post := (V ** stock_trail_endR vec finish 1 ** After)%I in
    (forall ρ' (arg pend : ptr) (Kbranch : Kpred), _this ρ' = vec -> _local ρ' "__args" = arg ->
      V ** stock_trail_endR vec last 1 ** C ** stock_trail_argR arg plit ** L ** Before **
      pend |-> primR stock_trail_int_pointer 1$m (Vptr last) **
      (Forall previous : ptr, V -* stock_trail_endR vec previous 1 -* stock_trail_argR arg plit -* L -*
        pend |-> primR stock_trail_int_pointer 1$m (Vptr finish) -* reference_to Tint slot -* After -* Kbranch Normal)
      |-- wp stock_propagation_tu (Rbind "__end" pend ρ') (stock_trail_emplace_branch spare) Kbranch) ->
    denoteModule stock_propagation_tu ** O ** V ** L **
    ptr_ord_comparable last cap N.ltb spare ** stock_trail_endR vec last 1 ** C ** Before **
    (O -* L -* Post -* wp_block tu ρ (skipn 26 stock_assign_body) K)
    |-- wp_block tu ρ (skipn 25 stock_assign_body) K.
  Proof.
    intros Hsub Hthis Hlit Hsize vec O V L C slot finish Post Hbranch.
    apply (wp_stock_assignment_trail_guard_in tu ρ solver plit last cap slot qo qv 1 qc qcap literal spare
      Before Post K Hsub Hthis Hlit).
    intros ρ' arg pend Q Hrecv Harg Hret.
    iIntros "(HV & HE & HC & HA & HL & HB & Hcursor & HQ)".
    iApply (Hbranch ρ' arg pend with "[$HV $HE $HC $HA $HL $HB $Hcursor HQ]"); [exact Hrecv|exact Harg|].
    iIntros (previous) "HV HE HA HL Hcursor Hslot HAfter".
    iApply (wp_stock_trail_emplace_publish (Rbind "__end" pend ρ') vec pend buffer previous qv index Q
      with "[$HV $HE $Hcursor $Hslot HA HL HAfter HQ]"); [exact Hrecv|reflexivity|exact Hret|exact Hsize|].
    iIntros (rp) "HV HE Hret".
    iApply ("HQ" with "HA HL [$HV $HE $HAfter] Hret").
  Qed.
  Theorem wp_stock_assignment_trail_from_branch ρ (solver plit last cap buffer : ptr)
      qo qv qc qcap literal index spare (Before After : mpred) (K : Kpred) :
    _this ρ = solver -> _local ρ "lit" = plit -> is_Some (size_of σ Tint) ->
    let vec := stock_trail_vector_address solver in
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let V := (vec |-> structR stock_trail_vector_class qv$m)%I in
    let L := (plit |-> primR Tint 1$m (Vint literal))%I in
    let C := stock_trail_capacityR vec cap qc qcap in
    let slot := buffer .[ Tint ! index ] in
    let finish := buffer .[ Tint ! (index + 1) ] in
    let Post := (V ** stock_trail_endR vec finish 1 ** After)%I in
    (forall ρ' (arg pend : ptr) (Kbranch : Kpred), _this ρ' = vec -> _local ρ' "__args" = arg ->
      V ** stock_trail_endR vec last 1 ** C ** stock_trail_argR arg plit ** L ** Before **
      pend |-> primR stock_trail_int_pointer 1$m (Vptr last) **
      (Forall previous : ptr, V -* stock_trail_endR vec previous 1 -* stock_trail_argR arg plit -* L -*
        pend |-> primR stock_trail_int_pointer 1$m (Vptr finish) -* reference_to Tint slot -* After -* Kbranch Normal)
      |-- wp stock_propagation_tu (Rbind "__end" pend ρ') (stock_trail_emplace_branch spare) Kbranch) ->
    denoteModule stock_propagation_tu ** O ** V ** L **
    ptr_ord_comparable last cap N.ltb spare ** stock_trail_endR vec last 1 ** C ** Before **
    (O -* L -* Post -* wp_block stock_propagation_tu ρ (skipn 26 stock_assign_body) K)
    |-- wp_block stock_propagation_tu ρ (skipn 25 stock_assign_body) K.
  Proof. apply wp_stock_assignment_trail_from_branch_in. reflexivity. Qed.
End AssignmentTrailPublication.

Definition stock_trail_spare_helper_call :=
  match stock_trail_emplace_branch true with
  | Sseq (call :: _) => call
  | _ => Sskip
  end.
Definition stock_trail_advance_cursor :=
  Sexpr (Epreinc (Evar "__end" stock_trail_int_pointer) stock_trail_int_pointer).

Lemma stock_trail_spare_branch_in_tu :
  stock_trail_emplace_branch true = Sseq [stock_trail_spare_helper_call; stock_trail_advance_cursor].
Proof. vm_compute. reflexivity. Qed.

Section AssignmentTrailSpare.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_trail_advance_cursor ρ (pend buffer : ptr) index (K : Kpred) :
    _local ρ "__end" = pend -> is_Some (size_of σ Tint) ->
    let Old := buffer .[ Tint ! index ] in
    let Next := buffer .[ Tint ! (index + 1) ] in
    pend |-> primR stock_trail_int_pointer 1$m (Vptr Old) ** valid_ptr Next **
    (pend |-> primR stock_trail_int_pointer 1$m (Vptr Next) -* K Normal)
    |-- wp stock_propagation_tu ρ stock_trail_advance_cursor K.
  Proof.
    intros Hlocal Hsize Old Next. iIntros "(HE & #Hv & HK)".
    iDestruct (observe (has_type (Vptr Old) stock_trail_int_pointer) with "HE") as "#Htype".
    unfold stock_trail_advance_cursor. iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of is_bf_glvalue].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_preinc. unfold pre_op.
    iApply wp_lval_var. rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to stock_trail_int_pointer pend) with "HE") as "#Hend".
    iSplitR; [iExact "Hend"|].
    iExists (Vptr Old), (Vptr Next). iSplit.
    - unfold inc_dec_op. cbn [stock_trail_int_pointer is_arithmetic is_pointer].
      iSplitR; [|done]. iRight.
      iApply (eval_ptr_int_add stock_propagation_tu int_rank.Iint Signed Old Next 1 Tint);
        [exact Hsize| |].
      { unfold Old, Next. rewrite o_sub_sub. reflexivity. }
      iFrame "Htype Hv".
      rewrite (has_type_nonptr (Vint 1) Tint) //. iPureIntro. apply int_bound_has_type, int_bound_1.
    - iFrame "HE". iIntros "HE". iApply (ft_nop_id stock_propagation_tu).
      iApply ("HK" with "HE").
  Qed.

  Theorem wp_stock_trail_spare_from_helper ρ (pend buffer : ptr) index (Before After : mpred) (K : Kpred) :
    _local ρ "__end" = pend -> is_Some (size_of σ Tint) ->
    let Slot := buffer .[ Tint ! index ] in
    let Next := buffer .[ Tint ! (index + 1) ] in
    let Cursor := fun p => (pend |-> primR stock_trail_int_pointer 1$m (Vptr p))%I in
    (forall Kcall : Kpred, Before ** (After -* Kcall Normal)
      |-- wp stock_propagation_tu ρ stock_trail_spare_helper_call Kcall) ->
    Before ** Cursor Slot ** valid_ptr Next ** (After -* Cursor Next -* K Normal)
    |-- wp stock_propagation_tu ρ (stock_trail_emplace_branch true) K.
  Proof.
    intros Hlocal Hsize Slot Next Cursor Hcall. iIntros "(HB & HC & #Hv & HK)".
    rewrite stock_trail_spare_branch_in_tu. iApply wp_seq.
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro.
    iApply (Hcall with "[$HB HC HK]"). iIntros "HA".
    cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono.
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro.
    iApply (wp_stock_trail_advance_cursor ρ pend buffer index with "[$HC $Hv HA HK]");
      [exact Hlocal|exact Hsize|].
    iIntros "HC". cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono. iApply wp_block_nil.
    iApply ("HK" with "HA HC").
  Qed.
End AssignmentTrailSpare.
