From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockQueueSearchProof StockQueueCallerProof
  StockScoreRemovalProof StockScoreSelectorProof StockDecisionDispatchProof StockPhaseChoiceProof.

Open Scope Z_scope.

Definition stock_decide_name : obj_name := "CaDiCaL::Internal::decide()"%cpp_name.
Definition stock_decide_stable :=
  Ecast Cl2r (Emember true stock_decision_this (field_name.Id "stable") false Tbool).
Definition stock_decide_target :=
  Eseqor (Ebinop Bgt (stock_phase_option "target") (Eint 1 Tint) Tbool)
    (Eseqand stock_decide_stable (Ecast Cint2bool (stock_phase_option "target"))).
Definition stock_decide_use_target option stable :=
  Z.ltb 1 option || (stable && negb (Z.eqb option 0)).
Definition stock_decide_idx_init := stock_decision_int_call stock_decision_dispatch_name.
Definition stock_decide_idx_decl := Sdecl [Dvar "idx" Tint (Some stock_decide_idx_init)].
Definition stock_decide_target_decl := Sdecl [Dvar "target" (Tconst Tbool) (Some stock_decide_target)].
Definition stock_decide_target_read := Ecast Cl2r (Evar "target" (Tconst Tbool)).
Definition stock_decide_phase_call :=
  Emember_call true (inl (stock_phase_choice_name, Direct,
    Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint; Tbool])))
    stock_decision_this [stock_phase_index; stock_decide_target_read].
Definition stock_decide_phase_assign := Sexpr (Eassign (Evar "decision" Tint) stock_decide_phase_call Tint).
Definition stock_decide_pick := [stock_decide_idx_decl; stock_decide_target_decl; stock_decide_phase_assign].
Definition stock_decide_ordinary_branch : list Stmt :=
  match stock_decision_tu.(symbols) !! stock_decide_name with
  | Some (Omethod method) =>
    match method.(m_body) with
    | Some (UserDefined (Sseq body)) =>
      match rev body with
      | _ :: _ :: _ :: Sif None None _ _ (Sif None None _ _ (Sseq ordinary)) :: _ => ordinary
      | _ => []
      end
    | _ => []
    end
  | _ => []
  end.

Definition stock_decide_guard := Eunop Unot (Ecast Cint2bool (Ecast Cl2r (Evar "decision" Tint))) Tbool.

Definition stock_decide_if := Sif None None stock_decide_guard (Sseq stock_decide_pick) Sskip.

Lemma stock_decide_pick_in_tu :
  match rev stock_decide_ordinary_branch with
  | _ :: _ :: conditional :: _ => Some conditional
  | _ => None
  end = Some stock_decide_if.
Proof. vm_compute. reflexivity. Qed.

Section TargetOption.
  Context `{Σ : cpp_logic} {σ : genv}.

  Lemma wp_stock_decide_target ρ (this : ptr) qo qstable qopts qtarget stable option K :
    _this ρ = this -> int_bound option ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let S := dispatch_stableR this qstable stable in
    let F := stock_random_flagR this qopts qtarget "target" option in
    let P := (O ** S ** F)%I in
    P ** (Forall ft, [| ft_nop stock_decision_tu ft |] -* P -*
      K (Vbool (stock_decide_use_target option stable)) ft)
    |-- wp_operand stock_decision_tu ρ stock_decide_target K.
  Proof.
    intros Hthis Hbound O S F P.
    unfold stock_decide_target. iIntros "[HP HK]". iApply wp_operand_seqor.
    iApply (wp_stock_heap_unsigned_binop _ Bgt _ _ option 1 Tint _
      (Vbool (Z.ltb 1 option)) P with "[$HP HK]");
      [reflexivity|reflexivity|eexists; split; reflexivity| | | |].
    - assert (Htest : Z.ltb 1 option = bool_decide (option > 1)).
      { destruct (Z.ltb_spec 1 option); [rewrite bool_decide_true|rewrite bool_decide_false]; lia. }
      rewrite Htest. eapply eval_gt; [typeclasses eauto|constructor|now apply int_bound_has_type|].
      apply int_bound_has_type, int_bound_1.
    - intros K_e. unfold P. iIntros "((HO & HS & HF) & HK)".
      iApply (wp_stock_phase_option_value with "[$HO $HF HS HK]"); [exact Hthis|].
      iIntros "HO HF". iApply ("HK" with "[] [$HO $HS $HF]"). iPureIntro. apply ft_nop_id.
    - intros K_e. iIntros "[HP HK]".
      iApply (wp_op_int _ _ 1); [exact int_bound_1|].
      iApply ("HK" with "[] HP"). iPureIntro. apply ft_nop_id.
    - iIntros (ft Hft) "(HO & HS & HF)".
      unfold stock_decide_use_target. destruct (Z.ltb 1 option); cbn [is_true orb].
      + iApply ("HK" with "[%] [$HO $HS $HF]"). exact Hft.
      + iApply wp_operand_seqand. unfold stock_decide_stable, stock_decision_this.
        iApply (wp_op_field_bool stock_decision_tu ρ stock_internal_class "stable" false
          this qstable qo with "[$HS $HO HF HK]"); [exact Hthis|].
        iIntros "HS HO". destruct stable; cbn [is_true andb].
        * iApply wp_operand_cast_int2bool.
          iApply (wp_stock_phase_option_value with "[$HO $HF HS HK]"); [exact Hthis|].
          iIntros "HO HF".
          assert (Hnonzero : bool_decide (option <> 0) = negb (Z.eqb option 0)).
          { destruct (Z.eqb_spec option 0); [rewrite bool_decide_false|rewrite bool_decide_true]; intuition. }
          rewrite Hnonzero. destruct (Z.eqb option 0); cbn [is_true negb].
          all: iApply ("HK" with "[] [$HO $HS $HF]"); iPureIntro;
            repeat apply ft_nop_seq; first [exact Hft|apply ft_nop_id].
        * iApply ("HK" with "[] [$HO $HS $HF]"). iPureIntro.
          apply ft_nop_seq; [apply ft_nop_id|exact Hft].
  Qed.
End TargetOption.

Section PhaseCall.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_decide_target_read ρ (pt : ptr) q target K :
    _local ρ "target" = pt ->
    let T := (pt |-> primR Tbool q$c (Vbool target))%I in
    T ** (T -* K (Vbool target) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ stock_decide_target_read K.
  Proof.
    intros Hlocal T. iIntros "[HT HK]". unfold stock_decide_target_read.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_var. rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tbool _) with "HT") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vbool target). iSplit.
    - iExists (cQp.mk true q). iFrame "HT".
    - iApply ("HK" with "HT").
  Qed.

  Local Lemma wp_stock_decide_idx_arg ρ (pi : ptr) qi idx K :
    _local ρ "idx" = pi ->
    let I := (pi |-> primR Tint qi$m (Vint idx))%I in
    I ** (Forall (ai : ptr), I -* ai |-> primR Tint 1$m (Vint idx) -* K ai FreeTemps.id)
    |-- call.wp_arg stock_decision_tu ρ Tint stock_phase_index K.
  Proof.
    intros Hlocal I. iIntros "[HI HK]". cbn [call.wp_arg]. iIntros (ai).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    unfold stock_phase_index. iApply (wp_op_local_int with "[$HI HK]"); [exact Hlocal|].
    iIntros "HI Harg". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
    iApply ("HK" with "HI Harg").
  Qed.

  Local Lemma wp_stock_decide_target_arg ρ (pt : ptr) qt target K :
    _local ρ "target" = pt ->
    let T := (pt |-> primR Tbool qt$c (Vbool target))%I in
    T ** (Forall (atgt : ptr), T -* atgt |-> primR Tbool 1$m (Vbool target) -* K atgt FreeTemps.id)
    |-- call.wp_arg stock_decision_tu ρ Tbool stock_decide_target_read K.
  Proof.
    intros Hlocal T. iIntros "[HT HK]". cbn [call.wp_arg]. iIntros (atgt).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_decide_target_read with "[$HT HK]"); [exact Hlocal|].
    iIntros "HT Harg". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
    iApply ("HK" with "HT Harg").
  Qed.

  Local Lemma wp_stock_decide_phase_args ρ (pi pt : ptr) qi qt idx target K :
    _local ρ "idx" = pi -> _local ρ "target" = pt ->
    let I := (pi |-> primR Tint qi$m (Vint idx))%I in
    let T := (pt |-> primR Tbool qt$c (Vbool target))%I in
    I ** T ** (Forall (ai atgt : ptr) ft, [| ft_nop stock_decision_tu ft |] -* I -* T -*
      ai |-> primR Tint 1$m (Vint idx) -* atgt |-> primR Tbool 1$m (Vbool target) -* K [ai; atgt] ft)
    |-- WPE.nd_seqs' 2
      [call.wp_arg stock_decision_tu ρ Tint stock_phase_index;
       call.wp_arg stock_decision_tu ρ Tbool stock_decide_target_read] K.
  Proof.
    intros Hidx Htarget I T. iIntros "(HI & HT & HK)". simpl.
    iIntros (pre post arg Hargs).
    destruct pre as [|dummy [|extra [|more ?]]]; inversion Hargs; subst post arg; simpl.
    - iApply (wp_stock_decide_idx_arg with "[$HI HT HK]"); [exact Hidx|].
      iIntros (ai) "HI Hai".
      iIntros (pre post arg Hargs2).
      destruct pre as [|nested [|rest ?]]; inversion Hargs2; subst post arg; simpl.
      iApply (wp_stock_decide_target_arg with "[$HT HI Hai HK]"); [exact Htarget|].
      iIntros (atgt) "HT Hatgt". iApply ("HK" with "[] HI HT Hai Hatgt").
      iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
    - iApply (wp_stock_decide_target_arg with "[$HT HI HK]"); [exact Htarget|].
      iIntros (atgt) "HT Hatgt".
      iIntros (pre post arg Hargs2).
      destruct pre as [|nested [|rest ?]]; inversion Hargs2; subst post arg; simpl.
      iApply (wp_stock_decide_idx_arg with "[$HI HT Hatgt HK]"); [exact Hidx|].
      iIntros (ai) "HI Hai". iApply ("HK" with "[] HI HT Hai Hatgt").
      iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Theorem wp_stock_decide_phase_call ρ (this pi pt : ptr) qo qi qt idx target literal
      (Prepared After : mpred) K :
    _this ρ = this -> _local ρ "idx" = pi -> _local ρ "target" = pt ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let I := (pi |-> primR Tint qi$m (Vint idx))%I in
    let T := (pt |-> primR Tbool qt$c (Vbool target))%I in
    (forall (ai atgt : ptr) (Q : ptr -> epred),
      let IA := (ai |-> primR Tint 1$m (Vint idx))%I in
      let TA := (atgt |-> primR Tbool 1$m (Vbool target))%I in
      denoteModule stock_decision_tu ** O ** Prepared ** IA ** TA **
      (Forall rp : ptr, After -* IA -* TA -* rp |-> primR Tint 1$m (Vint literal) -* Q rp)
      |-- wp_method stock_decision_tu stock_phase_choice_ast [this; ai; atgt] Q) ->
    denoteModule stock_decision_tu ** O ** Prepared ** I ** T **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* After -* I -* T -* K (Vint literal) ft)
    |-- wp_operand stock_decision_tu ρ stock_decide_phase_call K.
  Proof.
    intros Hthis Hidx Htarget O I T Hphase.
    iIntros "(#Hmod & HO & HP & HI & HT & HK)".
    unfold stock_decide_phase_call.
    iApply wp_operand_member_call; [reflexivity|]. unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    unfold stock_decision_this.
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_internal_class this qo false
      with "[$HO HP HI HT HK]"); [exact Hthis|].
    iIntros "HO".
    iApply (wp_stock_decide_phase_args with "[$HI $HT HO HP HK]"); [exact Hidx|exact Htarget|].
    iIntros (ai atgt ft Hft) "HI HT Hai Hatgt".
    unfold dispatch. cbn. iNext.
    iApply (denoteModule_wp_mfptr stock_decision_tu stock_phase_choice_name
      stock_phase_choice_ast stock_internal_class Tint [Tint; Tbool] [this; ai; atgt]
      with "[$Hmod HO HP HI HT Hai Hatgt HK]");
      [exact stock_phase_choice_in_tu|reflexivity|eexists; reflexivity|].
    iApply (Hphase with "[$Hmod $HO $HP $Hai $Hatgt HI HT HK]").
    iIntros (rp) "HP Hai Hatgt Hret".
    rewrite -!interp_intro_seq -!interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Hatgt". iFrame "Hatgt".
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Hai". iFrame "Hai".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists (Vint literal). iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hret". iFrame "Hret".
    iApply ("HK" with "[] HP HI HT").
    iPureIntro. repeat apply ft_nop_seq; first [exact Hft|apply ft_nop_id].
  Qed.
End PhaseCall.

Section NativePhaseCall.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_decide_phase_fieldsR (this saved_buf forced_buf target_buf : ptr)
      qph qsave qsavebuf qsavecell qforcevec qforcebuf qforcecell
      qtarg qtargbuf qtargcell qforce_saved qopts qforcephase qinitial_opts qinitial
      qstubborn_opts qstubborn qrephase_opts qrephase qstats qrephased
      idx option force_initial saved forced target stubborn rephase rephased force_saved : mpred :=
    (stock_phasesR this qph **
     stock_phase_entryR this saved_buf "saved" qsave qsavebuf qsavecell idx saved **
     stock_phase_entryR this forced_buf "forced" qforcevec qforcebuf qforcecell idx forced **
     stock_phase_entryR this target_buf "target" qtarg qtargbuf qtargcell idx target **
     stock_force_savedR this qforce_saved force_saved **
     stock_random_flagR this qopts qforcephase "forcephase" force_initial **
     stock_random_flagR this qinitial_opts qinitial "phase" option **
     stock_random_flagR this qstubborn_opts qstubborn "stubbornIOfocused" stubborn **
     stock_random_flagR this qrephase_opts qrephase "rephase" rephase **
     stock_internal_nested_longR this "stats" "rephased" stock_phase_stats_class qstats qrephased rephased)%I.

  Theorem wp_stock_decide_native_phase_call ρ (this pi pt saved_buf forced_buf target_buf : ptr)
      qo qph qi qt qsave qsavebuf qsavecell qforcevec qforcebuf qforcecell
      qtarg qtargbuf qtargcell qforce_saved qopts qforcephase qinitial_opts qinitial
      qstubborn_opts qstubborn qrephase_opts qrephase qstats qrephased
      idx option force_initial saved forced target stubborn rephase rephased force_saved use_target K :
    _this ρ = this -> _local ρ "idx" = pi -> _local ρ "target" = pt ->
    0 <= idx -> int_bound idx -> -1 <= saved <= 1 -> -1 <= forced <= 1 -> -1 <= target <= 1 ->
    0 <= rephased <= 9223372036854775807 -> int_bound rephase ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let I := (pi |-> primR Tint qi$m (Vint idx))%I in
    let T := (pt |-> primR Tbool qt$c (Vbool use_target))%I in
    let Fields := stock_decide_phase_fieldsR this saved_buf forced_buf target_buf
      qph qsave qsavebuf qsavecell qforcevec qforcebuf qforcecell
      qtarg qtargbuf qtargcell qforce_saved qopts qforcephase qinitial_opts qinitial
      qstubborn_opts qstubborn qrephase_opts qrephase qstats qrephased
      idx option force_initial saved forced target stubborn rephase rephased force_saved in
    let phase := stock_phase_choice option force_saved (bool_decide (force_initial <> 0))
      use_target saved forced target stubborn rephase rephased in
    denoteModule stock_decision_tu ** O ** Fields ** I ** T **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* (O ** Fields) -* I -* T -* K (Vint (phase * idx)) ft)
    |-- wp_operand stock_decision_tu ρ stock_decide_phase_call K.
  Proof.
    intros Hthis Hidx Htarget Hnonneg Hbound Hsaved Hforced Htarg Hcount Hrephase O I T Fields phase.
    apply (wp_stock_decide_phase_call ρ this pi pt qo qi qt idx use_target (phase * idx)
      Fields (O ** Fields)%I K Hthis Hidx Htarget).
    intros ai atgt Q IA TA. iIntros "(#Hmod & HO & HF & Hai & Hatgt & HQ)".
    iApply (wp_stock_phase_choice this ai atgt saved_buf forced_buf target_buf
      qo qph 1 1 qsave qsavebuf qsavecell qforcevec qforcebuf qforcecell
      qtarg qtargbuf qtargcell qforce_saved qopts qforcephase qinitial_opts qinitial
      qstubborn_opts qstubborn qrephase_opts qrephase qstats qrephased
      idx option force_initial saved forced target stubborn rephase rephased force_saved use_target Q
      with "[$Hmod HO HF Hai Hatgt HQ]"); [exact Hnonneg|exact Hbound|exact Hsaved|exact Hforced|
      exact Htarg|exact Hcount|exact Hrephase|].
    unfold stock_phase_choice_memoryR, Fields, stock_decide_phase_fieldsR, O, IA, TA.
    iDestruct "HF" as "[Hph HF]". iFrame "HO Hph Hai Hatgt HF".
    iIntros (rp) "(HO & Hph & Hai & Hatgt & HF) Hret".
    iApply ("HQ" with "[$HO $Hph $HF] Hai Hatgt Hret").
  Qed.
End NativePhaseCall.

Section TargetDeclaration.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_decide_target_scope (pt : ptr) (K : Kpred) :=
    Kfree stock_decision_tu
      (FreeTemps.id >*> FreeTemps.delete (Some "target"%pstring) (Tconst Tbool) pt)%free K.

  Lemma wp_stock_decide_target_decl ρ (this : ptr) qo qstable qopts qtarget stable option
      rest (K : Kpred) :
    _this ρ = this -> int_bound option ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let S := dispatch_stableR this qstable stable in
    let F := stock_random_flagR this qopts qtarget "target" option in
    O ** S ** F **
    (Forall (pt : ptr), O -* S -* F -*
      pt |-> primR Tbool 1$c (Vbool (stock_decide_use_target option stable)) -*
      wp_block stock_decision_tu (Rbind "target" pt ρ) rest (stock_decide_target_scope pt K))
    |-- wp_block stock_decision_tu ρ (stock_decide_target_decl :: rest) K.
  Proof.
    intros Hthis Hoption O S F. iIntros "(HO & HS & HF & HK)".
    rewrite (wp_block_unfold stock_decision_tu ρ (stock_decide_target_decl :: rest) K).
    unfold stock_decide_target_decl. rewrite wp_decls_eq /=.
    iModIntro. iNext. iIntros (pt).
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    iApply (wp_stock_decide_target with "[$HO $HS $HF HK]"); [exact Hthis|exact Hoption|].
    iIntros (ft Hft) "(HO & HS & HF) HT".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HT".
    iApply Hft. do 2 iModIntro. iNext. iModIntro.
    iApply ("HK" with "HO HS HF HT").
  Qed.
End TargetDeclaration.

Section DecisionBlock.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** The native selector's postcondition supplies the state for the chosen index.
      The phase premise can use [wp_stock_decide_native_phase_call]. *)
  Theorem wp_stock_decide_pick ρ (this pd : ptr) qo qstable qopts qtarget stable option old
      (Before : mpred) (Selected Final : Z -> mpred) (literal : Z -> Z) (K : Kpred) :
    _this ρ = this -> _local ρ "decision" = pd -> int_bound option ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let S := dispatch_stableR this qstable stable in
    let F := stock_random_flagR this qopts qtarget "target" option in
    let D value := (pd |-> primR Tint 1$m (Vint value))%I in
    let flag := stock_decide_use_target option stable in
    (denoteModule stock_decision_tu ** O ** Before |--
      wp_method stock_decision_tu stock_decision_dispatch_ast [this]
        (stock_decision_int_post (fun idx => O ** Selected idx)%I)) ->
    (forall ρ' (pi pt : ptr) idx K_op,
      _this ρ' = this -> _local ρ' "idx" = pi -> _local ρ' "target" = pt ->
      let I := (pi |-> primR Tint 1$m (Vint idx))%I in
      let T := (pt |-> primR Tbool 1$c (Vbool flag))%I in
      denoteModule stock_decision_tu ** O ** Selected idx ** I ** T **
      (Forall ft, [| ft_nop stock_decision_tu ft |] -* O -* Final idx -* I -* T -* K_op (Vint (literal idx)) ft)
      |-- wp_operand stock_decision_tu ρ' stock_decide_phase_call K_op) ->
    denoteModule stock_decision_tu ** O ** Before ** S ** F ** D old **
    (Forall idx, O -* Final idx -* S -* F -* D (literal idx) -* K Normal)
    |-- wp_block stock_decision_tu ρ stock_decide_pick K.
  Proof.
    intros Hthis Hdecision Hoption O S F D flag Hselector Hphase.
    set (Post := (Forall idx, O -* Final idx -* S -* F -* D (literal idx) -* K Normal)%I).
    unfold stock_decide_pick, stock_decide_idx_decl.
    iIntros "(#Hmod & HO & HB & HS & HF & HD & HK)".
    iApply (wp_block_decl_int stock_decision_tu ρ "idx" stock_decide_idx_init _ _
      (denoteModule stock_decision_tu ** O ** Before ** S ** F ** D old ** Post)%I);
      [reflexivity| |iFrame "Hmod ∗"].
    intros pi K_op. iIntros "((#Hmod & HO & HB & HS & HF & HD & HK) & Hnext)".
    unfold stock_decide_idx_init.
    iApply (wp_dispatch_int_operand _ this qo stock_decision_dispatch_name stock_decision_dispatch_ast
      (denoteModule stock_decision_tu ** Before)%I (fun idx => O ** Selected idx)%I
      with "[$Hmod $HO $HB HS HF HD HK Hnext]").
    - exact Hthis.
    - exact stock_decision_dispatch_in_tu.
    - reflexivity.
    - eexists. reflexivity.
    - iIntros "(HO & #Hmod & HB)". iApply Hselector. iFrame "Hmod ∗".
    - iIntros (idx ft Hft) "[HO HA]".
      iApply ("Hnext" with "[%] [HO HA HS HF HD HK]"); [exact Hft|].
      iIntros "HI".
      iApply (wp_stock_decide_target_decl with "[$HO $HS $HF HI HA HD HK]");
        [exact Hthis|exact Hoption|].
      iIntros (pt) "HO HS HF HT".
      set (I := (pi |-> primR Tint 1$m (Vint idx))%I).
      set (T := (pt |-> primR Tbool 1$c (Vbool flag))%I).
      unfold stock_decide_phase_assign.
      iApply (wp_block_assign_local_int stock_decision_tu _ "decision" stock_decide_phase_call [] _
        pd old (literal idx)
        (denoteModule stock_decision_tu ** O ** Selected idx ** I ** T ** S ** F ** Post)%I
        (O ** Final idx ** I ** T ** S ** F ** Post)%I);
        [reflexivity|exact Hdecision| | |iFrame "Hmod ∗"].
      + intros K_r. iIntros "(HD & (#Hmod & HO & HA & HI & HT & HS & HF & HK) & HR)".
        iApply (Hphase _ pi pt idx with "[$Hmod $HO $HA $HI $HT HD HS HF HK HR]");
          [exact Hthis|reflexivity|reflexivity|].
        iIntros (fr Hfr) "HO Hfinal HI HT".
        iApply ("HR" with "[%] HD [$HO $Hfinal $HI $HT $HS $HF $HK]"). exact Hfr.
      + iIntros "(HD & HO & Hfinal & HI & HT & HS & HF & HK)".
        iApply wp_block_nil.
        unfold stock_decide_target_scope, Kfree, KP. simpl.
        rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete.
        iApply anyR_destroy_val_val; [reflexivity|].
        iEval (unfold T; rewrite primR_anyR) in "HT". iFrame "HT".
        unfold Kdel_int, KP. simpl. iSplitR; [done|].
        iSplitL "HI"; [iExists idx; iExact "HI"|].
        iApply ("HK" with "HO Hfinal HS HF HD").
  Qed.
End DecisionBlock.

Section DecisionGuard.
  Context `{Σ : cpp_logic} {σ : genv}.

  Lemma wp_stock_decide_guard ρ (pd : ptr) q decision K :
    _local ρ "decision" = pd ->
    let D := (pd |-> primR Tint q$m (Vint decision))%I in
    D ** (D -* K (Vbool (Z.eqb decision 0)) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ stock_decide_guard K.
  Proof.
    intros Hlocal D. iIntros "[HD HK]". unfold stock_decide_guard.
    iApply wp_operand_unop. iApply wp_operand_cast_int2bool.
    iApply (wp_op_local_int with "[$HD HK]"); [exact Hlocal|].
    iIntros "HD". iExists (Vbool (Z.eqb decision 0)). iSplitR.
    - iPureIntro. replace (Z.eqb decision 0) with (negb (bool_decide (decision <> 0))).
      + apply eval_not_bool.
      + destruct (Z.eqb_spec decision 0); [rewrite bool_decide_false|rewrite bool_decide_true]; intuition.
    - iApply ("HK" with "HD").
  Qed.

  (** Keep a nonzero decision from the propagator. Only a zero result runs
      the native selection block. *)
  Theorem wp_stock_decide_if ρ (pd : ptr) decision (P : mpred) rest (K : Kpred) :
    _local ρ "decision" = pd ->
    let D := (pd |-> primR Tint 1$m (Vint decision))%I in
    (decision = 0 -> D ** P |--
      wp_block stock_decision_tu ρ stock_decide_pick
        (Kseq (wp_block stock_decision_tu ρ rest) K)) ->
    (decision <> 0 -> D ** P |-- wp_block stock_decision_tu ρ rest K) ->
    D ** P |-- wp_block stock_decision_tu ρ (stock_decide_if :: rest) K.
  Proof.
    intros Hlocal D Hpick Hkeep. unfold stock_decide_if.
    apply (wp_block_if stock_decision_tu ρ stock_decide_guard (Sseq stock_decide_pick) Sskip
      rest K (Z.eqb decision 0) (D ** P)%I (D ** P)%I).
    - intros K_c. iIntros "((HD & HP) & HK)".
      iApply (wp_stock_decide_guard with "[$HD HP HK]"); [exact Hlocal|].
      iIntros "HD". iApply ("HK" with "[] [$HD $HP]").
      iPureIntro. apply ft_nop_id.
    - intros Hz. apply Z.eqb_eq in Hz.
      iIntros "HP". iApply wp_seq. iApply Hpick; [exact Hz|iExact "HP"].
    - intros Hz. apply Z.eqb_neq in Hz. apply wp_skip_seq, Hkeep, Hz.
  Qed.
End DecisionGuard.
