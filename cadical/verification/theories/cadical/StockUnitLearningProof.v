From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From CaDiCaLVerif.ast Require Import cadical_stock_unit_learning_cpp.
From CaDiCaLVerif.cadical Require Import BrickTac StockQueueCallerProof
  StockQueueSearchProof StockTrailDecisionProof VarWatchProof.

Open Scope Z_scope.

Section StockUnitLearningGuard.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_read_from_external_in tu ρ (p : ptr) external K :
    _local ρ "from_external" = p ->
    let E := (p |-> primR Tbool 1$c (Vbool external))%I in
    E ** (E -* K (Vbool external) FreeTemps.id)
    |-- wp_operand tu ρ (Ecast Cl2r (Evar "from_external" (Tconst Tbool))) K.
  Proof.
    intros Hlocal E. iIntros "[HE HK]".
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_var. rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tbool p) with "HE") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vbool external). iSplit.
    - iExists (cQp.mk true 1). iFrame "HE".
    - iApply ("HK" with "HE").
  Qed.

  Lemma wp_stock_assign_unit_guard_in tu ρ (pl pe : ptr) level external K :
    _local ρ "lit_level" = pl -> _local ρ "from_external" = pe ->
    let L := (pl |-> primR Tint 1$m (Vint level))%I in
    let E := (pe |-> primR Tbool 1$c (Vbool external))%I in
    let Learn := (Z.eqb level 0 && negb external)%bool in
    L ** E ** (Forall ft, [| ft_nop tu ft |] -* L -* E -* K (Vbool Learn) ft)
    |-- wp_operand tu ρ stock_assign_learn_unit_test K.
  Proof.
    intros Hlevel Hext L E Learn. iIntros "(HL & HE & HK)".
    unfold stock_assign_learn_unit_test. iApply wp_operand_seqand.
    iApply wp_operand_unop. iApply wp_operand_cast_int2bool.
    unfold stock_assign_lit_level.
    iApply (wp_op_local_int with "[$HL HE HK]"); [exact Hlevel|].
    iIntros "HL". destruct (Z.eqb_spec level 0) as [H0|Hnonzero].
    - rewrite (bool_decide_false (level <> 0) ltac:(lia)).
      iExists (Vbool true). iSplitR; [iPureIntro; apply eval_not_bool|].
      cbn [is_true]. iApply wp_operand_unop.
      iApply (wp_stock_read_from_external_in tu with "[$HE HL HK]"); [exact Hext|].
      iIntros "HE". iExists (Vbool (negb external)). iSplitR; [iPureIntro; apply eval_not_bool|].
      destruct external; cbn [is_true negb]; iApply ("HK" with "[] HL HE");
        iPureIntro; apply ft_nop_seq; apply ft_nop_id.
    - rewrite (bool_decide_true (level <> 0) Hnonzero).
      iExists (Vbool false). iSplitR; [iPureIntro; apply eval_not_bool|].
      iApply ("HK" with "[] HL HE"). iPureIntro. apply ft_nop_id.
  Qed.
  Definition wp_stock_assign_unit_guard := wp_stock_assign_unit_guard_in stock_propagation_tu.
End StockUnitLearningGuard.

Section StockAssignmentUnitLearning.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_assign_unit_branch_in tu ρ (pl pe : ptr) level external
      (Before Learned : mpred) (K : Kpred) :
    _local ρ "lit_level" = pl -> _local ρ "from_external" = pe ->
    let Learn := (Z.eqb level 0 && negb external)%bool in
    (Learn = true -> forall K' : Kpred, Before ** (Learned -* K' Normal)
      |-- wp tu ρ stock_assign_learn_unit_call K') ->
    let L := (pl |-> primR Tint 1$m (Vint level))%I in
    let E := (pe |-> primR Tbool 1$c (Vbool external))%I in
    L ** E ** Before **
    (L -* E -* (if Learn then Learned else Before) -* wp_block tu ρ (skipn 20 stock_assign_body) K)
    |-- wp_block tu ρ (stock_assign_learn_unit_branch :: release_assert :: skipn 20 stock_assign_body) K.
  Proof.
    intros Hlevel Hexternal Learn Hcall L E.
    unfold stock_assign_learn_unit_branch.
    set (P := (L ** E ** Before **
      (L -* E -* (if Learn then Learned else Before) -* wp_block tu ρ (skipn 20 stock_assign_body) K))%I).
    iApply (wp_block_if _ _ _ _ _ _ _ Learn P P).
    - intros Ke. iIntros "((HL & HE & Hbefore & Hrest) & HK)".
      iApply (wp_stock_assign_unit_guard_in tu with "[$HL $HE Hbefore Hrest HK]"); [exact Hlevel|exact Hexternal|].
      iIntros (ft Hft) "HL HE".
      iApply ("HK" with "[%] [$HL $HE $Hbefore $Hrest]"); exact Hft.
    - intros Yes. iIntros "(HL & HE & Hbefore & Hrest)".
      iApply (Hcall Yes with "[$Hbefore HL HE Hrest]").
      iIntros "Hafter". cbn [Kseq Kseq_inner].
      iApply wp_stock_release_assert.
      iEval (rewrite Yes) in "Hrest". iApply ("Hrest" with "HL HE Hafter").
    - intros No. iApply wp_skip_seq. iIntros "(HL & HE & Hbefore & Hrest)".
      iApply wp_stock_release_assert.
      iEval (rewrite No) in "Hrest". iApply ("Hrest" with "HL HE Hbefore").
  Qed.

  Definition wp_stock_assign_unit_branch := wp_stock_assign_unit_branch_in stock_propagation_tu.

  Theorem wp_stock_assign_counter_and_unit_in tu ρ (solver pl pe : ptr) qo count level external
      (Before Learned : mpred) (K : Kpred) :
    sub_module stock_propagation_tu tu ->
    _this ρ = solver -> _local ρ "lit_level" = pl -> _local ρ "from_external" = pe ->
    0 <= count < 18446744073709551615 ->
    let Learn := (Z.eqb level 0 && negb external)%bool in
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    (Learn = true -> forall K' : Kpred, O ** Before ** (O -* Learned -* K' Normal)
      |-- wp tu ρ stock_assign_learn_unit_call K') ->
    let L := (pl |-> primR Tint 1$m (Vint level))%I in
    let E := (pe |-> primR Tbool 1$c (Vbool external))%I in
    O ** L ** E ** stock_num_assignedR solver count ** Before **
    (O -* L -* E -* stock_num_assignedR solver (count + 1) -* (if Learn then Learned else Before) -*
      wp_block tu ρ (skipn 20 stock_assign_body) K)
    |-- wp_block tu ρ (skipn 17 stock_assign_body) K.
  Proof.
    intros Hsub Hthis Hlevel Hexternal Hcount Learn O Hcall L E.
    iIntros "(HO & HL & HE & Hcount & Hbefore & HK)".
    rewrite stock_assign_counter_in_tu.
    rewrite (wp_block_unfold tu ρ
      (Sexpr stock_assign_num_assigned_inc :: stock_assign_learn_unit_branch :: release_assert :: skipn 20 stock_assign_body) K).
    iModIntro. iNext. iModIntro.
    iApply (wp_frame stock_propagation_tu tu ρ _ _ _ Hsub with "[] [HO Hcount HL HE Hbefore HK]").
    { iIntros (rt) "$". }
    iApply (wp_stock_assign_counter_inc with "[$HO $Hcount HL HE Hbefore HK]"); [exact Hthis|exact Hcount|].
    iIntros "HO Hcount". cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono.
    iApply (wp_stock_assign_unit_branch_in tu ρ pl pe level external (O ** Before)%I (O ** Learned)%I K
      Hlevel Hexternal with "[$HL $HE $HO $Hbefore Hcount HK]").
    - intros Yes K'. iIntros "((HO & HP) & HK)".
      iApply (Hcall Yes K' with "[$HO $HP HK]").
      iIntros "HO HP". iApply ("HK" with "[$HO $HP]").
    - iIntros "HL HE HP".
      unfold Learn in *.
      destruct ((level =? 0) && negb external)%bool;
        iDestruct "HP" as "[HO HP]"; iApply ("HK" with "HO HL HE Hcount HP").
  Qed.
  Theorem wp_stock_assign_counter_and_unit ρ (solver pl pe : ptr) qo count level external
      (Before Learned : mpred) (K : Kpred) :
    _this ρ = solver -> _local ρ "lit_level" = pl -> _local ρ "from_external" = pe ->
    0 <= count < 18446744073709551615 ->
    let Learn := (Z.eqb level 0 && negb external)%bool in
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    (Learn = true -> forall K' : Kpred, O ** Before ** (O -* Learned -* K' Normal)
      |-- wp stock_propagation_tu ρ stock_assign_learn_unit_call K') ->
    let L := (pl |-> primR Tint 1$m (Vint level))%I in
    let E := (pe |-> primR Tbool 1$c (Vbool external))%I in
    O ** L ** E ** stock_num_assignedR solver count ** Before **
    (O -* L -* E -* stock_num_assignedR solver (count + 1) -* (if Learn then Learned else Before) -*
      wp_block stock_propagation_tu ρ (skipn 20 stock_assign_body) K)
    |-- wp_block stock_propagation_tu ρ (skipn 17 stock_assign_body) K.
  Proof. apply wp_stock_assign_counter_and_unit_in. reflexivity. Qed.
End StockAssignmentUnitLearning.

Definition stock_learn_unit_tu := cadical_stock_unit_learning_cpp.source.
Definition stock_learn_unit_name : obj_name := "CaDiCaL::Internal::learn_unit_clause(int)"%cpp_name.
Definition stock_learn_unit_body : list Stmt :=
  match stock_learn_unit_tu.(symbols) !! stock_learn_unit_name with
  | Some (Omethod m) =>
    match m.(m_body) with Some (UserDefined (Sseq ss)) => ss | _ => [] end
  | _ => []
  end.

Definition stock_unit_id_field :=
  Emember true (Ethis (Tptr (Tnamed stock_internal_class)))
    (field_name.Id "clause_id") false Tlonglong.
Definition stock_unit_id_increment := Ecast Cl2r (Epreinc stock_unit_id_field Tlonglong).
Definition stock_unit_id_decl := Sdecl [Dvar "id" Tlonglong (Some stock_unit_id_increment)].

Lemma stock_unit_id_decl_in_tu :
  skipn 3 stock_learn_unit_body = stock_unit_id_decl :: skipn 4 stock_learn_unit_body.
Proof. vm_compute. reflexivity. Qed.

Section RootUnitIdentifier.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_unit_clause_idR (solver : ptr) id :=
    (solver ,, _field (Field stock_internal_class (field_name.Id "clause_id"))
      |-> primR Tlonglong 1$m (Vint id))%I.

  Local Lemma wp_stock_unit_increment_id ρ (solver : ptr) qo old K :
    _this ρ = solver -> -9223372036854775808 <= old < 9223372036854775807 ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let C := stock_unit_clause_idR solver in
    O ** C old ** (O -* C (old + 1) -* K (Vint (old + 1)) FreeTemps.id)
    |-- wp_operand stock_learn_unit_tu ρ stock_unit_id_increment K.
  Proof.
    intros Hthis Hbound O C. iIntros "(HO & HC & HK)".
    unfold stock_unit_id_increment, stock_unit_id_field.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_preinc. unfold pre_op.
    iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_learn_unit_tu ρ stock_internal_class solver qo false
      with "[$HO HC HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tlonglong _) with "HC") as "#Href".
    iSplitR; [iExact "Href"|].
    iExists (Vint old), (Vint (old + 1)). iSplit.
    - iSplit; [|done]. unfold inc_dec_op. cbn [type_of erase_qualifiers is_arithmetic promote_integral].
      iExists (Vint old), (Vint (old + 1)). iSplit.
      { iPureIntro. apply stock_conv_longlong; [reflexivity|lia]. }
      iSplit.
      { iLeft. iPureIntro. eapply eval_add; try reflexivity; apply stock_longlong_type; lia. }
      iPureIntro. apply stock_conv_longlong; [reflexivity|lia].
    - iFrame "HC". iIntros "HC". iExists (Vint (old + 1)). iSplit.
      { iExists (cQp.mk false 1). iFrame "HC". }
      iApply ("HK" with "HO HC").
  Qed.

  Theorem wp_stock_unit_id_decl ρ (solver : ptr) qo old (K : Kpred) :
    _this ρ = solver -> -9223372036854775808 <= old < 9223372036854775807 ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let C := stock_unit_clause_idR solver in
    O ** C old **
    (Forall id : ptr, O -* C (old + 1) -* id |-> primR Tlonglong 1$m (Vint (old + 1)) -*
      wp_block stock_learn_unit_tu (Rbind "id" id ρ) (skipn 4 stock_learn_unit_body)
        (Kfree stock_learn_unit_tu (FreeTemps.id >*> FreeTemps.delete (Some "id"%pstring) Tlonglong id)%free K))
    |-- wp_block stock_learn_unit_tu ρ (skipn 3 stock_learn_unit_body) K.
  Proof.
    intros Hthis Hbound O C. iIntros "(HO & HC & HK)".
    rewrite stock_unit_id_decl_in_tu wp_block_unfold. unfold stock_unit_id_decl. rewrite wp_decls_eq /=.
    iModIntro. iNext. iIntros (id).
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    iApply (wp_stock_unit_increment_id with "[$HO $HC HK]"); [exact Hthis|exact Hbound|].
    iIntros "HO HC Hid". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hid".
    iApply (ft_nop_id stock_learn_unit_tu). do 2 iModIntro. iNext. iModIntro.
    iApply ("HK" with "HO HC Hid").
  Qed.
End RootUnitIdentifier.

Definition stock_unit_external_class : globname := "CaDiCaL::External"%cpp_name.
Definition stock_unit_check_name : obj_name := "CaDiCaL::External::check_learned_unit_clause(int)"%cpp_name.
Definition stock_unit_solution_check_name : obj_name :=
  "CaDiCaL::External::check_solution_on_learned_unit_clause(int)"%cpp_name.
Definition stock_unit_solution_cell :=
  Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed stock_unit_external_class)))
    (field_name.Id "solution") false (Tptr Tschar)).
Definition stock_unit_check_test := Ecast Cptr2bool stock_unit_solution_cell.
Definition stock_unit_check_body :=
  Sif None None stock_unit_check_test
    (Sexpr (Emember_call true
      (inl (stock_unit_solution_check_name, Direct,
        Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint])))
      (Ethis (Tptr (Tnamed stock_unit_external_class))) [stock_read_local_int "unit"])) Sskip.
Definition stock_unit_check_ast :=
  Build_Method Tvoid stock_unit_external_class QM [("unit", Tint)]%pstring CC_C Ar_Definite
    exception_spec.MayThrow (Some (UserDefined (Sseq [stock_unit_check_body]))).

Lemma stock_unit_check_in_tu :
  stock_learn_unit_tu.(symbols) !! stock_unit_check_name = Some (Omethod stock_unit_check_ast).
Proof. vm_compute. reflexivity. Qed.

Section RootUnitDebugCheck.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_unit_solutionR (external : ptr) q (solution : ptr) :=
    (external ,, _field (Field stock_unit_external_class (field_name.Id "solution"))
      |-> primR (Tptr Tschar) q$m (Vptr solution))%I.

  Local Lemma wp_stock_unit_read_solution ρ (external solution : ptr) qo qs K :
    _this ρ = external ->
    let O := (external |-> structR stock_unit_external_class qo$m)%I in
    let S := stock_unit_solutionR external qs solution in
    O ** S ** (O -* S -* K (Vptr solution) FreeTemps.id)
    |-- wp_operand stock_learn_unit_tu ρ stock_unit_solution_cell K.
  Proof.
    intros Hthis O S. iIntros "(HO & HS & HK)".
    unfold stock_unit_solution_cell.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_learn_unit_tu ρ stock_unit_external_class external qo false
      with "[$HO HS HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to (Tptr Tschar) _) with "HS") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vptr solution). iSplit.
    - iExists (cQp.mk false qs). iFrame "HS".
    - iApply ("HK" with "HO HS").
  Qed.

  Theorem wp_stock_unit_check_without_solution (external argument : ptr) qo qs literal (Q : ptr -> epred) :
    let O := (external |-> structR stock_unit_external_class qo$m)%I in
    let S := stock_unit_solutionR external qs nullptr in
    let A := (argument |-> primR Tint 1$m (Vint literal))%I in
    O ** S ** A ** (Forall rp : ptr, O -* S -* A -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_learn_unit_tu stock_unit_check_ast [external; argument] Q.
  Proof.
    intros O S A.
    set (P := (O ** S ** A)%I).
    set (Rest := (Forall rp : ptr, O -* S -* A -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)%I).
    set (State := (P ** Rest)%I).
    iIntros "(HO & HS & HA & HK)".
    iApply wp_method_intro. unfold stock_unit_check_ast. cbn -[stock_unit_check_body].
    iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [HO HS HA HK]"); [iIntros (rt); iApply Kmeth_to_Kcleanup|].
    unfold stock_unit_check_body.
    iApply (wp_block_if stock_learn_unit_tu _ _ _ _ [] (Kmeth Q) false State State).
    - intros Ke. iIntros "(((HO & HS & HA) & Hrest) & HK)".
      unfold stock_unit_check_test. iApply wp_operand_cast_ptr2bool.
      iApply (wp_stock_unit_read_solution with "[$HO $HS HA Hrest HK]"); [reflexivity|].
      iIntros "HO HS". rewrite (bool_decide_false (nullptr <> nullptr) ltac:(congruence)).
      iApply ("HK" with "[] [HO HS HA Hrest]").
      + iPureIntro. apply ft_nop_id.
      + unfold State, P. iFrame.
    - discriminate.
    - intros _. iApply wp_skip_seq. iIntros "((HO & HS & HA) & Hrest)".
      iApply wp_block_nil. iApply (Kmeth_void_normal Q P).
      iSplitL "HO HS HA"; [unfold P; iFrame|].
      iIntros (rp) "(HO & HS & HA) Hret".
      iApply ("Hrest" with "HO HS HA Hret").
    - unfold State, P, Rest. iFrame.
  Qed.
End RootUnitDebugCheck.

Definition stock_unit_external_receiver :=
  Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed stock_internal_class)))
    (field_name.Id "external") false (Tptr (Tnamed stock_unit_external_class))).
Definition stock_unit_check_call :=
  Emember_call true
    (inl (stock_unit_check_name, Direct,
      Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint])))
    stock_unit_external_receiver [stock_read_local_int "lit"].
Definition stock_unit_release_log := Sdo (Sseq []) (Ecast Cint2bool (Eint 0 Tint)).

Lemma stock_learn_unit_prefix_in_tu :
  stock_learn_unit_body =
    release_assert :: stock_unit_release_log :: Sexpr stock_unit_check_call :: skipn 3 stock_learn_unit_body.
Proof. vm_compute. reflexivity. Qed.

Section RootUnitEntry.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_unit_externalR (solver : ptr) q (external : ptr) :=
    (solver ,, _field (Field stock_internal_class (field_name.Id "external"))
      |-> primR (Tptr (Tnamed stock_unit_external_class)) q$m (Vptr external))%I.

  Local Lemma wp_stock_unit_read_external ρ (solver external : ptr) qo qe K :
    _this ρ = solver ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let E := stock_unit_externalR solver qe external in
    O ** E ** (O -* E -* K (Vptr external) FreeTemps.id)
    |-- wp_operand stock_learn_unit_tu ρ stock_unit_external_receiver K.
  Proof.
    intros Hthis O E. iIntros "(HO & HE & HK)".
    unfold stock_unit_external_receiver.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_learn_unit_tu ρ stock_internal_class solver qo false
      with "[$HO HE HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to (Tptr (Tnamed stock_unit_external_class)) _) with "HE") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vptr external). iSplit.
    - iExists (cQp.mk false qe). iFrame "HE".
    - iApply ("HK" with "HO HE").
  Qed.

  Lemma wp_stock_unit_check_call ρ (solver external plit : ptr) qo qe qx qs literal (K : Kpred) :
    _this ρ = solver -> _local ρ "lit" = plit ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let E := stock_unit_externalR solver qe external in
    let X := (external |-> structR stock_unit_external_class qx$m)%I in
    let S := stock_unit_solutionR external qs nullptr in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    denoteModule stock_learn_unit_tu ** O ** E ** X ** S ** I **
    (O -* E -* X -* S -* I -* K Normal)
    |-- wp stock_learn_unit_tu ρ (Sexpr stock_unit_check_call) K.
  Proof.
    intros Hthis Hlit O E X S I.
    iIntros "(#HM & HO & HE & HX & HS & HI & HK)".
    iDestruct (observe (external |-> validR) with "HX") as "#Hv".
    iEval (rewrite _at_validR) in "Hv".
    iDestruct (structR_reference_to with "HX") as "#Href".
    unfold stock_unit_check_call. iApply wp_expr. iNext. unfold wp_discard.
    cbn [valcat_of type_of is_value_type].
    iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hver : language_version stock_learn_unit_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq. cbn [read_arrow].
    iApply (wp_stock_unit_read_external with "[$HO $HE HX HS HI HK]"); [exact Hthis|].
    iIntros "HO HE".
    repeat (iSplitR; [first [done | iExact "Hv" | iExact "Href"]|]).
    iIntros (pre post e Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post e; simpl.
    iIntros (arg). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    unfold stock_read_local_int. iApply (wp_op_local_int with "[$HI HO HE HX HS HK]"); [exact Hlit|].
    iIntros "HI Harg". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
    unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_learn_unit_tu stock_unit_check_name stock_unit_check_ast
      stock_unit_external_class Tvoid [Tint] [external; arg] with "[$HM HO HE HX HS HI Harg HK]");
      [exact stock_unit_check_in_tu|reflexivity|eexists; reflexivity|].
    iApply (wp_stock_unit_check_without_solution with "[$HX $HS $Harg HO HE HI HK]").
    iIntros (rp) "HX HS Harg Hret".
    assert (Hdestroy : FreeTemps.seqs_rev (early_destroy stock_learn_unit_tu
      (zip_with (fun '(ty, _) p => (ty, p)) [(Tint, stock_read_local_int "lit")] [arg])) =
      (FreeTemps.delete None Tint arg >*> FreeTemps.id)%free) by reflexivity.
    cbn [skipn]. rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    iApply primR_destroy_val_int. iFrame "Harg".
    iApply interp_intro_id. rewrite operand_receive.unlock. iExists Vvoid.
    iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    assert (Htrivial : is_trivially_destructible stock_learn_unit_tu Tint = true) by reflexivity.
    rewrite Htrivial.
    assert (Hft : ft_nop stock_learn_unit_tu ((FreeTemps.id >*> FreeTemps.id) >*> FreeTemps.id)%free).
    { repeat apply ft_nop_seq; apply ft_nop_id. }
    iApply Hft.
    iApply ("HK" with "HO HE HX HS HI").
  Qed.

  Local Lemma wp_stock_unit_release_log ρ (K : Kpred) :
    K Normal |-- wp stock_learn_unit_tu ρ stock_unit_release_log K.
  Proof.
    iIntros "HK". unfold stock_unit_release_log. iApply wp_do_unroll.
    unfold do_unroll. iApply wp_seq. iApply wp_block_nil.
    unfold wp_test. iApply wp_operand_cast_int2bool.
    iApply (wp_op_int _ _ 0); [exact int_bound_0|].
    iApply (ft_nop_id stock_learn_unit_tu). iExact "HK".
  Qed.

  Theorem wp_stock_learn_unit_prefix ρ (solver external plit : ptr) qo qe qx qs literal old (K : Kpred) :
    _this ρ = solver -> _local ρ "lit" = plit ->
    -9223372036854775808 <= old < 9223372036854775807 ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let E := stock_unit_externalR solver qe external in
    let X := (external |-> structR stock_unit_external_class qx$m)%I in
    let S := stock_unit_solutionR external qs nullptr in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    let C := stock_unit_clause_idR solver in
    denoteModule stock_learn_unit_tu ** O ** E ** X ** S ** I ** C old **
    (Forall id : ptr, O -* E -* X -* S -* I -* C (old + 1) -* id |-> primR Tlonglong 1$m (Vint (old + 1)) -*
      wp_block stock_learn_unit_tu (Rbind "id" id ρ) (skipn 4 stock_learn_unit_body)
        (Kfree stock_learn_unit_tu (FreeTemps.id >*> FreeTemps.delete (Some "id"%pstring) Tlonglong id)%free K))
    |-- wp_block stock_learn_unit_tu ρ stock_learn_unit_body K.
  Proof.
    intros Hthis Hlit Hbound O E X S I C.
    iIntros "(#HM & HO & HE & HX & HS & HI & HC & HK)".
    rewrite stock_learn_unit_prefix_in_tu. iApply wp_stock_release_assert.
    rewrite (wp_block_unfold stock_learn_unit_tu ρ
      (stock_unit_release_log :: Sexpr stock_unit_check_call :: skipn 3 stock_learn_unit_body) K).
    iModIntro. iNext. iModIntro.
    iApply wp_stock_unit_release_log. cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono.
    rewrite (wp_block_unfold stock_learn_unit_tu ρ (Sexpr stock_unit_check_call :: skipn 3 stock_learn_unit_body) K).
    iModIntro. iNext. iModIntro.
    iApply (wp_stock_unit_check_call with "[$HM $HO $HE $HX $HS $HI HC HK]"); [exact Hthis|exact Hlit|].
    iIntros "HO HE HX HS HI". cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono.
    iApply (wp_stock_unit_id_decl with "[$HO $HC HE HX HS HI HK]"); [exact Hthis|exact Hbound|].
    iIntros (id) "HO HC Hid". iApply ("HK" with "HO HE HX HS HI HC Hid").
  Qed.
End RootUnitEntry.

Definition stock_unit_logging_field name :=
  Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed stock_internal_class)))
    (field_name.Id name) false Tbool).
Definition stock_unit_index_guard :=
  Eseqor (stock_unit_logging_field "lrat") (stock_unit_logging_field "frat").
Definition stock_unit_proof_class : globname := "CaDiCaL::Proof"%cpp_name.
Definition stock_unit_proof_cell :=
  Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed stock_internal_class)))
    (field_name.Id "proof") false (Tptr (Tnamed stock_unit_proof_class))).
Definition stock_unit_proof_guard := Ecast Cptr2bool stock_unit_proof_cell.
Definition stock_unit_mark_fixed_call :=
  stock_trail_void_call "CaDiCaL::Internal::mark_fixed(int)"%cpp_name [Tint] [stock_read_local_int "lit"].

Lemma stock_unit_logging_in_tu :
  exists index_branch proof_branch,
    skipn 4 stock_learn_unit_body =
      [Sif None None stock_unit_index_guard index_branch Sskip;
       Sif None None stock_unit_proof_guard proof_branch Sskip;
       stock_unit_mark_fixed_call].
Proof. vm_compute. do 2 eexists. reflexivity. Qed.

Section RootUnitNoProofLogging.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_unit_logging_flagR (solver : ptr) name q value :=
    (solver ,, _field (Field stock_internal_class (field_name.Id name))
      |-> primR Tbool q$m (Vbool value))%I.
  Definition stock_unit_proof_ptrR (solver : ptr) q (proof : ptr) :=
    (solver ,, _field (Field stock_internal_class (field_name.Id "proof"))
      |-> primR (Tptr (Tnamed stock_unit_proof_class)) q$m (Vptr proof))%I.

  Local Lemma wp_stock_unit_index_disabled ρ (solver : ptr) qo ql qf K :
    _this ρ = solver ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let L := stock_unit_logging_flagR solver "lrat" ql false in
    let F := stock_unit_logging_flagR solver "frat" qf false in
    O ** L ** F ** (Forall ft, [| ft_nop stock_learn_unit_tu ft |] -* O -* L -* F -* K (Vbool false) ft)
    |-- wp_operand stock_learn_unit_tu ρ stock_unit_index_guard K.
  Proof.
    intros Hthis O L F. iIntros "(HO & HL & HF & HK)".
    unfold stock_unit_index_guard, stock_unit_logging_field. iApply wp_operand_seqor.
    iApply (wp_op_field_bool stock_learn_unit_tu ρ stock_internal_class "lrat" false solver ql qo false
      with "[$HL $HO HF HK]"); [exact Hthis|].
    iIntros "HL HO". cbn [is_true].
    iApply (wp_op_field_bool stock_learn_unit_tu ρ stock_internal_class "frat" false solver qf qo false
      with "[$HF $HO HL HK]"); [exact Hthis|].
    iIntros "HF HO". cbn [is_true].
    iApply ("HK" with "[] HO HL HF"). iPureIntro. apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Local Lemma wp_stock_unit_proof_disabled ρ (solver : ptr) qo qp K :
    _this ρ = solver ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let P := stock_unit_proof_ptrR solver qp nullptr in
    O ** P ** (O -* P -* K (Vbool false) FreeTemps.id)
    |-- wp_operand stock_learn_unit_tu ρ stock_unit_proof_guard K.
  Proof.
    intros Hthis O P. iIntros "(HO & HP & HK)".
    unfold stock_unit_proof_guard, stock_unit_proof_cell.
    iApply wp_operand_cast_ptr2bool.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_learn_unit_tu ρ stock_internal_class solver qo false
      with "[$HO HP HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to (Tptr (Tnamed stock_unit_proof_class)) _) with "HP") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vptr nullptr). iSplit.
    - iExists (cQp.mk false qp). iFrame "HP".
    - rewrite (bool_decide_false (nullptr <> nullptr) ltac:(congruence)).
      iApply ("HK" with "HO HP").
  Qed.

  Theorem wp_stock_unit_skip_proof_logging ρ (solver : ptr) qo ql qf qp (K : Kpred) :
    _this ρ = solver ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let L := stock_unit_logging_flagR solver "lrat" ql false in
    let F := stock_unit_logging_flagR solver "frat" qf false in
    let P := stock_unit_proof_ptrR solver qp nullptr in
    O ** L ** F ** P **
    (O -* L -* F -* P -* wp_block stock_learn_unit_tu ρ [stock_unit_mark_fixed_call] K)
    |-- wp_block stock_learn_unit_tu ρ (skipn 4 stock_learn_unit_body) K.
  Proof.
    intros Hthis O L F P.
    destruct stock_unit_logging_in_tu as (index_branch & proof_branch & Hsuffix).
    rewrite Hsuffix.
    set (State := (O ** L ** F ** P **
      (O -* L -* F -* P -* wp_block stock_learn_unit_tu ρ [stock_unit_mark_fixed_call] K))%I).
    iApply (wp_block_if _ _ _ _ _ _ _ false State State).
    - intros Ke. iIntros "((HO & HL & HF & HP & Hrest) & HK)".
      iApply (wp_stock_unit_index_disabled with "[$HO $HL $HF HP Hrest HK]"); [exact Hthis|].
      iIntros (ft Hft) "HO HL HF". iApply ("HK" with "[%] [HO HL HF HP Hrest]"); [exact Hft|].
      unfold State. iFrame.
    - discriminate.
    - intros _. iApply wp_skip_seq.
      iApply (wp_block_if _ _ _ _ _ _ _ false State State).
      + intros Ke. iIntros "((HO & HL & HF & HP & Hrest) & HK)".
        iApply (wp_stock_unit_proof_disabled with "[$HO $HP HL HF Hrest HK]"); [exact Hthis|].
        iIntros "HO HP". iApply ("HK" with "[] [HO HL HF HP Hrest]"); [iPureIntro; apply ft_nop_id|].
        unfold State. iFrame.
      + discriminate.
      + intros _. iApply wp_skip_seq. iIntros "(HO & HL & HF & HP & Hrest)".
        iApply ("Hrest" with "HO HL HF HP").
  Qed.
End RootUnitNoProofLogging.

Definition stock_learn_unit_ast :=
  Build_Method Tvoid stock_internal_class QM [("lit", Tint)]%pstring CC_C Ar_Definite
    exception_spec.MayThrow (Some (UserDefined (Sseq stock_learn_unit_body))).

Lemma stock_learn_unit_in_tu :
  stock_learn_unit_tu.(symbols) !! stock_learn_unit_name = Some (Omethod stock_learn_unit_ast).
Proof. vm_compute. reflexivity. Qed.

Section RootUnitMethod.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_learn_unit_without_logging (solver external plit : ptr) qo qe qx qs ql qf qp literal old
      (Before Fixed : mpred) (Q : ptr -> epred) :
    -9223372036854775808 <= old < 9223372036854775807 ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let E := stock_unit_externalR solver qe external in
    let X := (external |-> structR stock_unit_external_class qx$m)%I in
    let S := stock_unit_solutionR external qs nullptr in
    let I := (plit |-> primR Tint 1$m (Vint literal))%I in
    let C := stock_unit_clause_idR solver in
    let L := stock_unit_logging_flagR solver "lrat" ql false in
    let F := stock_unit_logging_flagR solver "frat" qf false in
    let P := stock_unit_proof_ptrR solver qp nullptr in
    (forall ρ (K : Kpred), _this ρ = solver -> _local ρ "lit" = plit ->
      O ** I ** Before ** (O -* I -* Fixed -* K Normal)
      |-- wp stock_learn_unit_tu ρ stock_unit_mark_fixed_call K) ->
    denoteModule stock_learn_unit_tu ** O ** E ** X ** S ** I ** C old ** L ** F ** P ** Before **
    (Forall rp : ptr, O -* E -* X -* S -* I -* C (old + 1) -* L -* F -* P -* Fixed -*
      rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_learn_unit_tu stock_learn_unit_ast [solver; plit] Q.
  Proof.
    intros Hbound O E X S I C L F P Hfix.
    set (Post := (O ** E ** X ** S ** I ** C (old + 1) ** L ** F ** P ** Fixed)%I).
    iIntros "(#HM & HO & HE & HX & HS & HI & HC & HL & HF & HP & HB & HK)".
    iApply wp_method_intro. unfold stock_learn_unit_ast. cbn -[stock_learn_unit_body].
    iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [HO HE HX HS HI HC HL HF HP HB HK]");
      [iIntros (rt); iApply Kmeth_to_Kcleanup|].
    iApply (wp_stock_learn_unit_prefix with "[$HM $HO $HE $HX $HS $HI $HC HL HF HP HB HK]");
      [reflexivity|reflexivity|exact Hbound|].
    iIntros (id) "HO HE HX HS HI HC Hid".
    iApply (wp_stock_unit_skip_proof_logging with "[$HO $HL $HF $HP HE HX HS HI HC Hid HB HK]"); [reflexivity|].
    iIntros "HO HL HF HP".
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro.
    iApply (Hfix with "[$HO $HI $HB HE HX HS HC HL HF HP Hid HK]"); [reflexivity|reflexivity|].
    iIntros "HO HI Hfixed". cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono.
    iApply wp_block_nil.
    simpl. rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Hid". iFrame "Hid".
    iApply (Kmeth_void_normal Q Post).
    iSplitR "HK"; [unfold Post; iFrame|].
    iIntros (rp) "(HO & HE & HX & HS & HI & HC & HL & HF & HP & Hfixed) Hret".
    iApply ("HK" with "HO HE HX HS HI HC HL HF HP Hfixed Hret").
  Qed.
End RootUnitMethod.

Section StockUnitMethodCall.
  Context `{Σ : cpp_logic} {σ : genv}.

  Lemma wp_stock_assign_learn_unit_call_in tu ρ (solver plit : ptr) qo literal
      (Before After : mpred) (K : Kpred) :
    language_version tu = lang_version.Cpp17 ->
    _this ρ = solver -> _local ρ "lit" = plit ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let I (p : ptr) := (p |-> primR Tint 1$m (Vint literal))%I in
    (forall arg (Q : ptr -> epred),
      denoteModule stock_learn_unit_tu ** O ** I arg ** Before **
      (Forall rp : ptr, O -* I arg -* After -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
      |-- wp_method stock_learn_unit_tu stock_learn_unit_ast [solver; arg] Q) ->
    denoteModule stock_learn_unit_tu ** O ** I plit ** Before **
    (O -* I plit -* After -* K Normal)
    |-- wp tu ρ stock_assign_learn_unit_call K.
  Proof.
    intros Hver Hthis Hlit O I Hmethod.
    iIntros "(#HM & HO & HI & Hbefore & HK)".
    unfold stock_assign_learn_unit_call, stock_trail_void_call.
    iApply wp_expr. iNext. unfold wp_discard. cbn [valcat_of type_of is_value_type].
    iApply wp_operand_member_call; [reflexivity|]. unfold wp_mcall.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply (wp_this_read_arrow tu ρ stock_internal_class solver qo false
      with "[$HO HI Hbefore HK]"); [exact Hthis|].
    iIntros "HO". iIntros (pre post e Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post e; simpl.
    iIntros (arg). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    unfold stock_read_local_int.
    iApply (wp_op_local_int with "[$HI HO Hbefore HK]"); [exact Hlit|].
    iIntros "HI HA". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HA".
    unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_learn_unit_tu stock_learn_unit_name stock_learn_unit_ast
      stock_internal_class Tvoid [Tint] [solver; arg] with "[$HM HO HI HA Hbefore HK]");
      [exact stock_learn_unit_in_tu|reflexivity|eexists; reflexivity|].
    iApply (Hmethod with "[$HM $HO $HA $Hbefore HI HK]").
    iIntros (rp) "HO HA Hafter Hret".
    assert (Htrivial : is_trivially_destructible tu Tint = true) by reflexivity.
    assert (Hdestroy : FreeTemps.seqs_rev (early_destroy tu
      (zip_with (fun '(ty, _) p => (ty, p)) [(Tint, stock_read_local_int "lit")] [arg])) =
      (FreeTemps.delete None Tint arg >*> FreeTemps.id)%free) by reflexivity.
    cbn [skipn]. rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    iApply primR_destroy_val_int. iFrame "HA".
    iApply interp_intro_id. rewrite operand_receive.unlock. iExists Vvoid.
    iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    rewrite Htrivial.
    assert (Hft : ft_nop tu ((FreeTemps.id >*> FreeTemps.id) >*> FreeTemps.id)%free).
    { repeat apply ft_nop_seq; apply ft_nop_id. }
    iApply Hft. iApply ("HK" with "HO HI Hafter").
  Qed.
End StockUnitMethodCall.

Section NativeUnitLearningCall.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_assign_learn_unit_without_logging tu ρ (solver external plit : ptr)
      qo qe qx qs ql qf qp literal old (Before Fixed : mpred) (K : Kpred) :
    language_version tu = lang_version.Cpp17 ->
    _this ρ = solver -> _local ρ "lit" = plit -> -9223372036854775808 <= old < 9223372036854775807 ->
    let O := (solver |-> structR stock_internal_class qo$m)%I in
    let E := stock_unit_externalR solver qe external in
    let X := (external |-> structR stock_unit_external_class qx$m)%I in
    let S := stock_unit_solutionR external qs nullptr in
    let I (p : ptr) := (p |-> primR Tint 1$m (Vint literal))%I in
    let C := stock_unit_clause_idR solver in
    let L := stock_unit_logging_flagR solver "lrat" ql false in
    let F := stock_unit_logging_flagR solver "frat" qf false in
    let P := stock_unit_proof_ptrR solver qp nullptr in
    (forall callee arg (Ks : Kpred), _this callee = solver -> _local callee "lit" = arg ->
      O ** I arg ** Before ** (O -* I arg -* Fixed -* Ks Normal)
      |-- wp stock_learn_unit_tu callee stock_unit_mark_fixed_call Ks) ->
    denoteModule stock_learn_unit_tu ** O ** I plit ** E ** X ** S ** C old ** L ** F ** P ** Before **
    (O -* I plit -* E -* X -* S -* C (old + 1) -* L -* F -* P -* Fixed -* K Normal)
    |-- wp tu ρ stock_assign_learn_unit_call K.
  Proof.
    intros Hver Hthis Hlit Hbound O E X S I C L F P Hfix.
    set (Initial := (E ** X ** S ** C old ** L ** F ** P ** Before)%I).
    set (Final := (E ** X ** S ** C (old + 1) ** L ** F ** P ** Fixed)%I).
    iIntros "(#HM & HO & HI & HE & HX & HS & HC & HL & HF & HP & HB & HK)".
    iApply (wp_stock_assign_learn_unit_call_in tu ρ solver plit qo literal Initial Final K Hver Hthis Hlit
      with "[$HM $HO $HI $HE $HX $HS $HC $HL $HF $HP $HB HK]").
    - intros arg Q. iIntros "(#HM & HO & HI & (HE & HX & HS & HC & HL & HF & HP & HB) & HK)".
      iApply (wp_stock_learn_unit_without_logging solver external arg qo qe qx qs ql qf qp literal old
        Before Fixed Q Hbound (fun callee Ks => Hfix callee arg Ks)
        with "[$HM $HO $HE $HX $HS $HI $HC $HL $HF $HP $HB HK]").
      iIntros (rp) "HO HE HX HS HI HC HL HF HP Hfixed Hret".
      iApply ("HK" with "HO HI [$HE $HX $HS $HC $HL $HF $HP $Hfixed] Hret").
    - iIntros "HO HI (HE & HX & HS & HC & HL & HF & HP & Hfixed)".
      iApply ("HK" with "HO HI HE HX HS HC HL HF HP Hfixed").
  Qed.
End NativeUnitLearningCall.
