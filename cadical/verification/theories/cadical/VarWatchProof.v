(*
 * Layer 3: Concrete CaDiCaL Var & Watch Representation Instances and BRiCk Proofs
 *
 * Instantiates Layer 1 [VarRep] and [WatchRep] for the actual C++ structs
 * [CaDiCaL::Var] and [CaDiCaL::Watch] in [cadical_core_cpp.source], and proves
 * the full BRiCk separation-logic weakest precondition for
 * [CaDiCaL::Watch::binary() const] directly against the cpp2v-generated AST.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.notations.
From CaDiCaLVerif.spec Require Import SatModel.
From CaDiCaLVerif.iface Require Import CoreIfaces.
From CaDiCaLVerif.ast Require Import cadical_core_cpp.

Open Scope Z_scope.

Section CaDiCaLVarWatch.
  Context `{Σ : cpp_logic} {σ : genv}.

  #[local] Notation _field := (@o_field σ).

  (** Concrete C++ struct names matching [cadical_core_cpp.source]. *)
  Definition var_cls    : globname := "CaDiCaL::Var"%cpp_name.
  Definition watch_cls  : globname := "CaDiCaL::Watch"%cpp_name.
  Definition clause_cls : globname := "CaDiCaL::Clause"%cpp_name.

  (** Concrete BRiCk representation predicate for [CaDiCaL::Var]. *)
  Definition cadical_varR (q : Qp) (v : VarState) : Rep :=
    _field (Field var_cls (field_name.Id "level"))  |-> primR Tint q$m (Vint v.(vs_level)) **
    _field (Field var_cls (field_name.Id "trail"))  |-> primR Tint q$m (Vint v.(vs_trail)) **
    _field (Field var_cls (field_name.Id "reason")) |-> primR (Tptr (Tnamed clause_cls)) q$m (Vptr v.(vs_reason)) **
    structR var_cls q$m.

  Lemma cadical_varR_timeless (p : ptr) q v : Timeless (p |-> cadical_varR q v).
  Proof. unfold cadical_varR. rewrite !_at_sep !_at_offsetR. apply _. Qed.

  #[global] Instance cadical_var_rep : VarRep := {|
    var_ty        := var_cls;
    varR          := cadical_varR;
    varR_timeless := cadical_varR_timeless;
  |}.

  (** Concrete BRiCk representation predicate for [CaDiCaL::Watch]. *)
  Definition cadical_watchR (q : Qp) (w : WatchState) : Rep :=
    _field (Field watch_cls (field_name.Id "clause")) |-> primR (Tptr (Tnamed clause_cls)) q$m (Vptr w.(ws_clause)) **
    _field (Field watch_cls (field_name.Id "blit"))   |-> primR Tint q$m (Vint w.(ws_blit)) **
    _field (Field watch_cls (field_name.Id "size"))   |-> primR Tint q$m (Vint w.(ws_size)) **
    structR watch_cls q$m **
    [| 2 <= w.(ws_size) |].

  Lemma cadical_watchR_wf (p : ptr) q w :
    p |-> cadical_watchR q w |-- [| 2 <= w.(ws_size) |].
  Proof.
    unfold cadical_watchR. rewrite !_at_sep _at_only_provable.
    iIntros "(_ & _ & _ & _ & %H)". iPureIntro. exact H.
  Qed.

  Lemma cadical_watchR_timeless (p : ptr) q w : Timeless (p |-> cadical_watchR q w).
  Proof. unfold cadical_watchR. rewrite !_at_sep !_at_offsetR _at_only_provable. apply _. Qed.

  #[global] Instance cadical_watch_rep : WatchRep := {|
    watch_ty        := watch_cls;
    watchR          := cadical_watchR;
    watchR_wf       := cadical_watchR_wf;
    watchR_timeless := cadical_watchR_timeless;
  |}.

  (** Machine-checked identity between the AST below and [cpp2v]'s output for
      [CaDiCaL::Watch::binary() const] in [cadical_core_cpp.source]. *)
  Definition watch_binary_name : obj_name :=
    "CaDiCaL::Watch::binary() const"%cpp_name.

  Definition watch_binary_ast : Method :=
    Build_Method Tbool watch_cls QC [] CC_C Ar_Definite exception_spec.MayThrow
      (Some (UserDefined (Sseq [
        Sreturn (Some (Ebinop Beq
          (Ecast Cl2r (Emember true (Ethis (Tptr (Tconst (Tnamed watch_cls))))
                               (field_name.Id "size") false Tint))
          (Eint 2%Z Tint) Tbool))]))).

  Lemma watch_binary_in_tu :
    cadical_core_cpp.source.(symbols) !! watch_binary_name = Some (Omethod watch_binary_ast).
  Proof. vm_compute. reflexivity. Qed.

  Lemma structR_reference_to (p : ptr) cls q :
    p |-> structR cls q |-- reference_to (Tnamed cls) p.
  Proof.
    iIntros "Hst".
    iDestruct (observe (p |-> type_ptrR (Tnamed cls)) with "Hst") as "#Htp".
    iDestruct (observe (p |-> svalidR) with "Hst") as "#Hsv".
    iDestruct (observe (p |-> validR) with "Hst") as "#Hv".
    rewrite _at_type_ptrR _at_svalidR _at_validR.
    iDestruct (type_ptr_aligned_ofR with "Htp") as "#Hal".
    iApply (reference_to_intro with "Hsv").
    rewrite has_type_ptr _at_sep _at_validR.
    iSplit; [iExact "Hv" | iExact "Hal"].
  Qed.

  Lemma eval2_intro {T U} (eo : evaluation_order.t)
      (e1 : (T -> FreeTemps.t -> mpred) -> mpred)
      (e2 : (U -> FreeTemps.t -> mpred) -> mpred) Q :
    (e1 (fun v1 f1 => e2 (fun v2 f2 => Q (v1, v2) (f2 >*> f1)%free)) //\\
     e2 (fun v2 f2 => e1 (fun v1 f1 => Q (v1, v2) (f1 >*> f2)%free)))
    |-- eval2 eo e1 e2 Q.
  Proof.
    destruct eo; rewrite /eval2 /nd_seq /Mseq; simpl.
    - done.
    - iIntros "[H _]". iExact "H".
    - iIntros "[_ H]". iExact "H".
  Qed.

  (** Concrete BRiCk separation-logic proof of [CaDiCaL::Watch::binary() const]:
      Given fractional ownership [this |-> watchR q w], calling [binary()]
      returns [Vbool (bool_decide (w.(ws_size) = 2))] without mutating [this]. *)
  Theorem wp_watch_binary (tu : translation_unit) (this : ptr) (q : Qp) (w : WatchState)
      (Q : ptr -> epred) :
    has_type_prop (Vint w.(ws_size)) Tint ->
    this |-> watchR q w **
    (Forall p : ptr,
       this |-> watchR q w -*
       p |-> primR Tbool 1$m (Vbool (bool_decide (w.(ws_size) = 2))) -*
       Q p)
    |-- wp_method tu watch_binary_ast [this] Q.
  Proof.
    intros Hty.
    iIntros "[Hw HQ]".
    iApply wp_method_intro.
    unfold watch_binary_ast. cbn.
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
    iApply eval2_intro.
    assert (Hfinish :
      forall (ft : FreeTemps.t),
        (ft ≡ FreeTemps.id) ->
        this |-> watchR q w **
        (Forall p : ptr,
           this |-> watchR q w -*
           p |-> primR Tbool 1$m (Vbool (bool_decide (w.(ws_size) = 2))) -*
           Q p)
        |-- Exists v' : val,
            (eval_binop tu Beq Tint Tint Tbool (Vint w.(ws_size)) (Vint 2) v' ** True) //\\
            (res |-> tptsto_fuzzyR Tbool 1$m v' -*
             interp tu ft (|> ((|={top}=> Kcleanup tu [] (Kreturn QM (fun x => |> Q x))) (ReturnVal res))))).
    { intros ft Hft. iIntros "[Hw HQ]".
      iExists (Vbool (bool_decide (w.(ws_size) = 2))).
      iSplit.
      - iSplit; [iLeft; iPureIntro; eapply eval_eq; [apply _ | exact I | exact Hty | rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=; lia] | done].
      - iIntros "Hres". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hres".
        rewrite Hft !interp_unfold. iModIntro. iNext. iModIntro.
        rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
        iNext. iApply ("HQ" with "Hw Hres"). }
    iSplit.
    - iApply wp_operand_cast_l2r_prim.
      iApply wp_glval_lval; [reflexivity|].
      iApply wp_lval_member; [reflexivity|].
      cbn [read_arrow].
      iApply wp_operand_this.
      iEval (unfold watchR, cadical_watch_rep, cadical_watchR;
             rewrite !_at_sep !_at_offsetR _at_only_provable) in "Hw".
      iDestruct "Hw" as "(Hcl & Hblit & Hsize & Hst & %Hge)".
      iDestruct (observe (this |-> validR) with "Hst") as "#Hv".
      iEval (rewrite _at_validR) in "Hv".
      iSplitR; [iExact "Hv"|].
      iDestruct (structR_reference_to with "Hst") as "#Href_st".
      iSplitR; [iExact "Href_st"|].
      cbn [read_decl].
      iDestruct (observe (reference_to Tint (this ,, _field (Field watch_cls (field_name.Id "size")))) with "Hsize") as "#Href_sz".
      iSplitR; [iExact "Href_sz"|].
      iExists (Vint w.(ws_size)).
      iSplit.
      { iExists (cQp.mk false q). iSplitL "Hsize"; [iExact "Hsize" | done]. }
      iApply wp_operand_int.
      iSplit; [iPureIntro; rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=; lia|].
      simpl.
      iApply (Hfinish (FreeTemps.id >*> FreeTemps.id)%free ltac:(by rewrite left_id)).
      iFrame "HQ".
      unfold watchR, cadical_watch_rep, cadical_watchR.
      rewrite !_at_sep !_at_offsetR _at_only_provable.
      iFrame. iPureIntro. exact Hge.
    - iApply wp_operand_int.
      iSplit; [iPureIntro; rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=; lia|].
      iApply wp_operand_cast_l2r_prim.
      iApply wp_glval_lval; [reflexivity|].
      iApply wp_lval_member; [reflexivity|].
      cbn [read_arrow].
      iApply wp_operand_this.
      iEval (unfold watchR, cadical_watch_rep, cadical_watchR;
             rewrite !_at_sep !_at_offsetR _at_only_provable) in "Hw".
      iDestruct "Hw" as "(Hcl & Hblit & Hsize & Hst & %Hge)".
      iDestruct (observe (this |-> validR) with "Hst") as "#Hv".
      iEval (rewrite _at_validR) in "Hv".
      iSplitR; [iExact "Hv"|].
      iDestruct (structR_reference_to with "Hst") as "#Href_st".
      iSplitR; [iExact "Href_st"|].
      cbn [read_decl].
      iDestruct (observe (reference_to Tint (this ,, _field (Field watch_cls (field_name.Id "size")))) with "Hsize") as "#Href_sz".
      iSplitR; [iExact "Href_sz"|].
      iExists (Vint w.(ws_size)).
      iSplit.
      { iExists (cQp.mk false q). iSplitL "Hsize"; [iExact "Hsize" | done]. }
      simpl.
      iApply (Hfinish (FreeTemps.id >*> FreeTemps.id)%free ltac:(by rewrite left_id)).
      iFrame "HQ".
      unfold watchR, cadical_watch_rep, cadical_watchR.
      rewrite !_at_sep !_at_offsetR _at_only_provable.
      iFrame. iPureIntro. exact Hge.
  Qed.

End CaDiCaLVarWatch.
