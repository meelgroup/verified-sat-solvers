From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.iris.extra.bi Require Import big_op.

From skylabs.lang.cpp Require Import compile logic notations.
From skylabs.lang.cpp.logic Require Import builtins.

From CaDiCaLVerif.ast Require Import cadical_stock_queue_caller_cpp.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockQueueSearchProof StockQueueCallerProof StockScoreHeapProof.

Open Scope Z_scope.

Inductive stock_swap_kind := SwapUnsigned | SwapLevelPointer | SwapIntPointer.
Definition stock_swap_tu kind :=
  match kind with
  | SwapUnsigned | SwapLevelPointer => stock_decision_tu
  | SwapIntPointer => cadical_stock_queue_caller_cpp.Propagation.source
  end.
Definition stock_swap_type kind :=
  match kind with
  | SwapUnsigned => Tuint
  | SwapIntPointer => Tptr Tint
  | SwapLevelPointer => Tptr (Tnamed "CaDiCaL::Level"%cpp_name)
  end.
Definition stock_swap_ref kind := Tref (stock_swap_type kind).
Local Definition stock_swap_rref kind := Trv_ref (stock_swap_type kind).
Definition stock_scalar_move_name kind : obj_name :=
  Ninst (Nscoped "std::__1"%cpp_name (Nfunction function_qualifiers.N "move" [stock_swap_ref kind]))
    [Atype (stock_swap_ref kind)].
Definition stock_scalar_swap_name kind : obj_name :=
  Ninst (Nscoped "std::__1"%cpp_name
    (Nfunction function_qualifiers.N "swap" [stock_swap_ref kind; stock_swap_ref kind])) [Atype (stock_swap_type kind)].
Local Definition stock_scalar_move_type kind :=
  Tfunction (@FunctionType type CC_C Ar_Definite (stock_swap_rref kind) [stock_swap_ref kind]).
Definition stock_scalar_swap_type kind :=
  Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [stock_swap_ref kind; stock_swap_ref kind]).
Local Definition stock_scalar_move_callee kind :=
  Ecast (Cbuiltin2fun (Tptr (stock_scalar_move_type kind))) (Eglobal (stock_scalar_move_name kind) (stock_scalar_move_type kind)).
Local Definition stock_scalar_move kind (e : Expr) := Ecall (stock_scalar_move_callee kind) [e].
Local Definition stock_scalar_move_read kind (e : Expr) := Ecast Cl2r (stock_scalar_move kind e).

Definition stock_scalar_move_ast kind : Func :=
  Build_Func (stock_swap_rref kind) [("__t", (stock_swap_ref kind))]%pstring
    CC_C Ar_Definite exception_spec.NoThrow (Some (Builtin "move")).
Definition stock_scalar_swap_ast kind : Func :=
  Build_Func Tvoid [("__x", (stock_swap_ref kind)); ("__y", (stock_swap_ref kind))]%pstring
    CC_C Ar_Definite exception_spec.NoThrow (Some (Impl (Sseq
      [Sdecl [Dvar "__t" (stock_swap_type kind) (Some (stock_scalar_move_read kind (Evar "__x" (stock_swap_ref kind))))];
       Sexpr (Eassign (Evar "__x" (stock_swap_ref kind))
         (stock_scalar_move_read kind (Evar "__y" (stock_swap_ref kind))) (stock_swap_type kind));
       Sexpr (Eassign (Evar "__y" (stock_swap_ref kind))
         (stock_scalar_move_read kind (Evar "__t" (stock_swap_type kind))) (stock_swap_type kind))]))).

Lemma stock_scalar_move_in_tu kind :
  (stock_swap_tu kind).(symbols) !! stock_scalar_move_name kind = Some (Ofunction (stock_scalar_move_ast kind)).
Proof. destruct kind; vm_compute; reflexivity. Qed.

Lemma stock_scalar_swap_in_tu kind :
  (stock_swap_tu kind).(symbols) !! stock_scalar_swap_name kind = Some (Ofunction (stock_scalar_swap_ast kind)).
Proof. destruct kind; vm_compute; reflexivity. Qed.

Definition stock_scalar_swap_call kind (left right : Expr) :=
  Ecall (Ecast Cfun2ptr (Eglobal (stock_scalar_swap_name kind) (stock_scalar_swap_type kind))) [left; right].
Definition stock_uint_move_name := stock_scalar_move_name SwapUnsigned.
Definition stock_uint_swap_name := stock_scalar_swap_name SwapUnsigned.
Definition stock_uint_move_ast := stock_scalar_move_ast SwapUnsigned.
Definition stock_uint_swap_ast := stock_scalar_swap_ast SwapUnsigned.
Definition stock_uint_move_in_tu := stock_scalar_move_in_tu SwapUnsigned.
Definition stock_uint_swap_in_tu := stock_scalar_swap_in_tu SwapUnsigned.

Local Definition score_uint_ref := stock_swap_ref SwapUnsigned.
Local Definition stock_uint_swap_call := stock_scalar_swap_call SwapUnsigned.

Local Definition stock_score_exchange_array :=
  Emember true (Ethis (Tptr (Tnamed stock_score_heap_class)))
    (field_name.Id "array") false (Tnamed stock_score_vector_class).
Local Definition stock_score_exchange_slot arg :=
  Eoperator_call OOSubscript
    (operator_impl.MFunc stock_score_vector_mutable_index_name Direct
      (Tfunction (@FunctionType type CC_C Ar_Definite score_uint_ref [Tulong])))
    [stock_score_exchange_array; Ecast (Cintegral Tulong) (Ecast Cl2r (Evar arg score_uint_ref))].
Local Definition stock_score_exchange_bind arg local :=
  Dvar local score_uint_ref (Some (stock_score_heap_index_call arg)).
Definition stock_score_heap_exchange_name : obj_name :=
  Nscoped stock_score_heap_class (Nfunction function_qualifiers.N "exchange" [Tuint; Tuint]).
Definition stock_score_heap_exchange_ast : Method :=
  Build_Method Tvoid stock_score_heap_class QM [("a", Tuint); ("b", Tuint)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq
      [Sdecl [stock_score_exchange_bind "a" "i"; stock_score_exchange_bind "b" "j"];
       Sexpr (stock_uint_swap_call (stock_score_exchange_slot "i") (stock_score_exchange_slot "j"));
       Sexpr (stock_uint_swap_call (Evar "i" score_uint_ref) (Evar "j" score_uint_ref))]))).

Lemma stock_score_heap_exchange_in_tu :
  stock_decision_tu.(symbols) !! stock_score_heap_exchange_name =
    Some (Omethod stock_score_heap_exchange_ast).
Proof. vm_compute. reflexivity. Qed.

Section ScalarSwap.
  Context `{Σ : cpp_logic} {σ : genv}.
  Variable kind : stock_swap_kind.

  Local Lemma swap_erase : erase_qualifiers (stock_swap_type kind) = stock_swap_type kind.
  Proof. destruct kind; reflexivity. Qed.

  Local Ltac swap_type := solve [reflexivity | destruct kind; reflexivity].

  Local Lemma swap_cpp17 : language_version (stock_swap_tu kind) = lang_version.Cpp17.
  Proof. swap_type. Qed.

  Local Lemma swap_normalize : normalize_type (stock_swap_type kind) = stock_swap_type kind.
  Proof. swap_type. Qed.

  Local Lemma swap_heap_ref : to_heap_type (stock_swap_ref kind) = stock_swap_ref kind.
  Proof. swap_type. Qed.
  Local Lemma swap_heap_rref : to_heap_type (stock_swap_rref kind) = stock_swap_ref kind.
  Proof. swap_type. Qed.

  Local Lemma swap_qual : qual_norm (fun cv _ => cv) (stock_swap_type kind) = QM.
  Proof. swap_type. Qed.

  Local Lemma swap_read_decl (p : ptr) Q :
    read_decl p (stock_swap_type kind) Q = (reference_to (stock_swap_type kind) p ** Q p)%I.
  Proof. swap_type. Qed.

  Local Lemma swap_move_result_type expr : type_of (stock_scalar_move kind expr) = stock_swap_type kind.
  Proof. swap_type. Qed.
  Local Lemma swap_reference_cleanup : is_trivially_destructible (stock_swap_tu kind) (stock_swap_ref kind) = true.
  Proof. swap_type. Qed.

  Local Lemma wp_stock_scalar_move (arg object : ptr) q (Q : ptr -> epred) :
    arg |-> primR (stock_swap_ref kind) q$m (Vref object) **
    (Forall rp : ptr, arg |-> primR (stock_swap_ref kind) q$m (Vref object) -*
      rp |-> primR (stock_swap_ref kind) 1$m (Vref object) -* Q rp)
    |-- wp_func (stock_swap_tu kind) (stock_scalar_move_ast kind) [arg] Q.
  Proof.
    iIntros "[Harg HQ]". iApply wp_func_intro. cbn.
    iApply wp_builtin_func_intro. cbn [read_args].
    rewrite swap_heap_ref swap_heap_rref.
    iExists (Vref object). iSplit.
    - iExists (cQp.mk false q). iFrame "Harg".
    - iApply wp_move; [swap_type|].
      iIntros (rp) "Hresult". iApply ("HQ" with "Harg Hresult").
  Qed.

  Local Lemma wp_stock_scalar_move_xval ρ e (object : ptr) (P : mpred) K :
    valcat_of e = Lvalue ->
    (forall K_e, P ** (P -* K_e object FreeTemps.id)
      |-- wp_lval (stock_swap_tu kind) ρ e K_e) ->
    denoteModule (stock_swap_tu kind) ** reference_to (stock_scalar_move_type kind) (_global (stock_scalar_move_name kind)) **
    P ** (Forall ft : FreeTemps.t, [| ft_nop (stock_swap_tu kind) ft |] -* P -* K object ft)
    |-- wp_xval (stock_swap_tu kind) ρ (stock_scalar_move kind e) K.
  Proof.
    intros Hcat Hexpr. iIntros "(#Hmod & #Hfn & HP & HK)".
    unfold stock_scalar_move. iApply wp_xval_call.
    unfold wp_call. rewrite swap_cpp17. iIntros "%Hmodel".
    cbn [stock_scalar_move_callee stock_scalar_move_type]. unfold wp_args. cbn.
    unfold WPE.Mseq.
    iApply wp_operand_cast_builtin2fun_cpp. iApply wp_lval_global.
    cbn [read_decl]. iSplitR; [rewrite -(reference_to_erase (stock_scalar_move_type kind)); iExact "Hfn"|].
    iExists (_global (stock_scalar_move_name kind)). iSplitR; [done|].
    iIntros (pre post argument Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post argument; simpl.
    iIntros (pa). iApply wp_initialize_intro. cbn [qual_norm].
    iApply wp_glval_lval; [exact Hcat|].
    iApply (Hexpr with "[$HP HK]"). iIntros "HP Harg".
    iEval (rewrite swap_normalize swap_erase) in "Harg". iNext.
    iDestruct (denoteModule_denoteSymbol _ _ _ (stock_scalar_move_in_tu kind) with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok (stock_swap_tu kind) Hmodel (stock_scalar_move_ast kind)
      (_global (stock_scalar_move_name kind)) with "Hcode") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_scalar_move with "[$Harg HP HK]").
    iIntros (rp) "Harg Hret".
    rewrite swap_normalize -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_ref; [swap_type|].
    iEval (rewrite primR_anyR) in "Harg". rewrite ?swap_erase. iFrame "Harg".
    iApply interp_intro_id.

    iExists object.
    change (type_of (Ecall (stock_scalar_move_callee kind) [e])) with (type_of (stock_scalar_move kind e)).
    rewrite swap_move_result_type swap_erase.
    change (Tref (stock_swap_type kind)) with (stock_swap_ref kind).
    rewrite swap_reference_cleanup. iFrame "Hret".
    iApply ("HK" with "[] HP"). iPureIntro.
    repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Lemma wp_stock_scalar_ref_local ρ arg (pa object : ptr) q K :
    _local ρ arg = pa ->
    pa |-> primR (stock_swap_ref kind) q$m (Vref object) **
    (pa |-> primR (stock_swap_ref kind) q$m (Vref object) -* K object FreeTemps.id)
    |-- wp_lval (stock_swap_tu kind) ρ (Evar arg (stock_swap_ref kind)) K.
  Proof.
    intros Hlocal. iIntros "[Harg HK]".
    iApply wp_lval_var. rewrite Hlocal. cbn [read_decl stock_swap_ref drop_qualifiers]. rewrite swap_erase.
    iExists object. iSplit.
    - iExists (cQp.mk false q). iFrame "Harg".
    - iApply ("HK" with "Harg").
  Qed.

  Local Lemma wp_stock_scalar_move_operand ρ e (object : ptr) q value (P : mpred) K :
    valcat_of e = Lvalue ->
    (forall K_e, P ** (P -* K_e object FreeTemps.id)
      |-- wp_lval (stock_swap_tu kind) ρ e K_e) ->
    let C := (object |-> primR (stock_swap_type kind) q$m value)%I in
    denoteModule (stock_swap_tu kind) ** reference_to (stock_scalar_move_type kind) (_global (stock_scalar_move_name kind)) **
    P ** C ** (Forall ft : FreeTemps.t, [| ft_nop (stock_swap_tu kind) ft |] -* P -* C -* K value ft)
    |-- wp_operand (stock_swap_tu kind) ρ ((stock_scalar_move_read kind) e) K.
  Proof.
    intros Hcat Hexpr. cbn zeta.
    iIntros "(#Hmod & #Hfn & HP & Hu & HK)".
    unfold stock_scalar_move_read. iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_xval; [swap_type|].
    iApply (wp_stock_scalar_move_xval ρ e object P with "[$Hmod $Hfn $HP Hu HK]"); [exact Hcat|exact Hexpr|].
    iIntros (ft Hft) "HP". rewrite swap_move_result_type swap_erase. iExists value. iSplit.
    - iExists (cQp.mk false q). iFrame "Hu".
    - iApply ("HK" with "[%] HP Hu"); exact Hft.
  Qed.

  Local Lemma wp_stock_scalar_ref_assign ρ arg rhs (pa object : ptr) q old value
      (P : mpred) ss K :
    _local ρ arg = pa -> ~~ is_raw_or_undef value ->
    (forall K_e, P **
      (Forall ft : FreeTemps.t, [| ft_nop (stock_swap_tu kind) ft |] -* P -* K_e value ft)
      |-- wp_operand (stock_swap_tu kind) ρ rhs K_e) ->
    let A := (pa |-> primR (stock_swap_ref kind) q$m (Vref object))%I in
    let C v := (object |-> primR (stock_swap_type kind) 1$m v)%I in
    P ** A ** C old **
    (P -* A -* C value -* wp_block (stock_swap_tu kind) ρ ss K)
    |-- wp_block (stock_swap_tu kind) ρ (Sexpr (Eassign (Evar arg (stock_swap_ref kind)) rhs (stock_swap_type kind)) :: ss) K.
  Proof.
    intros Hlocal Hvalue Hrhs. cbn zeta. iIntros "(HP & Harg & Hcell & HK)".
    rewrite (wp_block_unfold (stock_swap_tu kind) ρ
      (Sexpr (Eassign (Evar arg (stock_swap_ref kind)) rhs (stock_swap_type kind)) :: ss) K).
    iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of is_bf_glvalue].
    iApply wp_lval_assign.
    rewrite swap_cpp17 /=. unfold WPE.Mseq.
    iApply (Hrhs with "[$HP Harg Hcell HK]").
    iIntros (ft Hft) "HP".
    iApply (wp_stock_scalar_ref_local with "[$Harg HP Hcell HK]"); [exact Hlocal|].
    iIntros "Harg".
    iEval (rewrite primR_anyR) in "Hcell". rewrite swap_erase. iFrame "Hcell".
    iIntros "Hnew".
    iEval (rewrite tptsto_fuzzyR_intro tptsto_fuzzyR_Vxxx_primR //) in "Hnew".
    iApply (ft_nop_seq _ _ _ (ft_nop_id (stock_swap_tu kind)) Hft).
    iApply wp_block_fupd_mono.
    iApply ("HK" with "HP Harg Hnew").
  Qed.

  Local Lemma wp_stock_scalar_move_ref ρ arg (pa object : ptr) q v K :
    _local ρ arg = pa ->
    let R := (pa |-> primR (stock_swap_ref kind) q$m (Vref object))%I in
    let U := (object |-> primR (stock_swap_type kind) 1$m v)%I in
    denoteModule (stock_swap_tu kind) ** reference_to (stock_scalar_move_type kind) (_global (stock_scalar_move_name kind)) **
    R ** U ** (Forall ft : FreeTemps.t, [| ft_nop (stock_swap_tu kind) ft |] -* R -* U -* K v ft)
    |-- wp_operand (stock_swap_tu kind) ρ (stock_scalar_move_read kind (Evar arg (stock_swap_ref kind))) K.
  Proof.
    intros Hlocal. cbn zeta. iIntros "(#Hmod & #Hmove & Href & Hu & HK)".
    iApply (wp_stock_scalar_move_operand ρ _ object 1 v (pa |-> primR (stock_swap_ref kind) q$m (Vref object))%I
      with "[$Hmod $Hmove $Href $Hu $HK]"); [swap_type|].
    intros K_e. apply wp_stock_scalar_ref_local. exact Hlocal.
  Qed.

  Local Lemma wp_stock_scalar_move_local ρ arg (object : ptr) v K :
    _local ρ arg = object ->
    let U := (object |-> primR (stock_swap_type kind) 1$m v)%I in
    denoteModule (stock_swap_tu kind) ** reference_to (stock_scalar_move_type kind) (_global (stock_scalar_move_name kind)) **
    U ** (Forall ft : FreeTemps.t, [| ft_nop (stock_swap_tu kind) ft |] -* U -* K v ft)
    |-- wp_operand (stock_swap_tu kind) ρ (stock_scalar_move_read kind (Evar arg (stock_swap_type kind))) K.
  Proof.
    intros Hlocal. cbn zeta. iIntros "(#Hmod & #Hmove & Hu & HK)".
    iDestruct (observe (reference_to (stock_swap_type kind) object) with "Hu") as "#Href".
    iApply (wp_stock_scalar_move_operand ρ _ object 1 v (reference_to (stock_swap_type kind) object)%I
      with "[$Hmod $Hmove $Href $Hu HK]"); [swap_type| |].
    - intros K_e. iIntros "[#Href HK]".
      iApply wp_lval_var. rewrite Hlocal swap_read_decl.
      iSplitR; [iExact "Href"|]. iApply ("HK" with "Href").
    - iIntros (ft Hft) "_ Hu". iApply ("HK" with "[%] Hu"); exact Hft.
  Qed.

  Local Definition stock_scalar_move_entry :=
    (denoteModule (stock_swap_tu kind) ** reference_to (stock_scalar_move_type kind) (_global (stock_scalar_move_name kind)))%I.

  (** The exact selected specialization of libc++ swap. The two mutable
      cells are owned separately, as in an exchange of two heap entries. *)
  Theorem wp_stock_scalar_swap (px py x y : ptr) qx qy a b (Q : ptr -> epred) :
    ~~ is_raw_or_undef a -> ~~ is_raw_or_undef b ->
    let RX := (px |-> primR (stock_swap_ref kind) qx$m (Vref x))%I in
    let RY := (py |-> primR (stock_swap_ref kind) qy$m (Vref y))%I in
    let C p z := (p |-> primR (stock_swap_type kind) 1$m z)%I in
    stock_scalar_move_entry ** RX ** RY ** C x a ** C y b **
    (Forall rp : ptr, RX -* RY -* C x b -* C y a -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_func (stock_swap_tu kind) (stock_scalar_swap_ast kind) [px; py] Q.
  Proof.
    intros Hvalid_a Hvalid_b. cbn zeta. iIntros "([#Hmod #Hmove] & Hx & Hy & Ha & Hb & HQ)".
    iApply wp_func_intro. unfold stock_scalar_swap_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. rewrite wp_decls_eq /=.
    iModIntro. iNext. iIntros (tmp).
    iApply wp_initialize_intro_val; [swap_type|swap_type|].
    rewrite swap_qual. cbn [q_volatile].
    iApply (wp_stock_scalar_move_ref _ "__x" px x qx a with "[$Hmod $Hmove $Hx $Ha Hy Hb HQ]");
      [swap_type|].
    iIntros (ft Hft) "Hx Ha Htmp".
    iEval (rewrite swap_erase) in "Htmp".
    iEval (rewrite (tptsto_fuzzyR_Vxxx_primR _ _ _ Hvalid_a)) in "Htmp".
    iApply Hft. do 2 iModIntro. iNext. iModIntro.
    set (Y := (stock_scalar_move_entry ** py |-> primR (stock_swap_ref kind) qy$m (Vref y) **
      y |-> primR (stock_swap_type kind) 1$m b)%I).
    iApply (wp_stock_scalar_ref_assign _ "__x" _ px x qx a b Y _ _
      with "[$Hx $Ha Hy Hb Htmp HQ]"); [swap_type|exact Hvalid_b| |].
    - intros K_e. iIntros "(([#Hmod #Hmove] & Hy & Hb) & HK)".
      iApply (wp_stock_scalar_move_ref _ "__y" py y qy b with "[$Hmod $Hmove $Hy $Hb HK]");
        [swap_type|].
      iIntros (ft' Hft') "Hy Hb". iApply ("HK" with "[%] [Hy Hb]"); [exact Hft'|].
      unfold Y, stock_scalar_move_entry. iFrame "#∗".
    - iSplitL "Hy Hb"; [unfold Y, stock_scalar_move_entry; iFrame "#∗"|].
      iIntros "(_ & Hy & Hb) Hx Ha".
      set (Tmp := (stock_scalar_move_entry ** tmp |-> primR (stock_swap_type kind) 1$m a)%I).
      iApply (wp_stock_scalar_ref_assign _ "__y" _ py y qy b a Tmp _ _ with "[$Hy $Hb Htmp Hx Ha HQ]");
        [swap_type|exact Hvalid_a| |].
      + intros K_e. iIntros "(([#Hmod #Hmove] & Htmp) & HK)".
        iApply (wp_stock_scalar_move_local _ "__t" tmp a with "[$Hmod $Hmove $Htmp HK]"); [swap_type|].
        iIntros (ft' Hft') "Htmp". iApply ("HK" with "[%] [Htmp]"); [exact Hft'|].
        unfold Tmp, stock_scalar_move_entry. iFrame "#∗".
      + iSplitL "Htmp"; [unfold Tmp, stock_scalar_move_entry; iFrame "#∗"|].
        iIntros "(_ & Htmp) Hy Hb".
        iApply wp_block_nil. rewrite /Kfree /Kfree_inner /=.
        rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete.
        iApply anyR_destroy_val_val; [swap_type|].
        iEval (rewrite primR_anyR) in "Htmp". rewrite swap_erase swap_qual. iFrame "Htmp".
        rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
        iIntros (rp) "Hret". iNext. iApply ("HQ" with "Hx Hy Ha Hb Hret").
  Qed.

  Definition stock_swap_ref_eval ρ (e : Expr) (object : ptr) (P : mpred) :=
    forall K_e, P **
      (Forall ft : FreeTemps.t, [| ft_nop (stock_swap_tu kind) ft |] -* P -* K_e object ft)
      |-- wp_lval (stock_swap_tu kind) ρ e K_e.
  Local Definition stock_scalar_swap_arg ρ e (K : ptr -> FreeTemps.t -> epred) : mpred :=
    Forall arg : ptr, wp_initialize (stock_swap_tu kind) ρ (stock_swap_ref kind) arg e (K arg).

  Local Lemma wp_stock_scalar_swap_arg ρ e (object : ptr) (P : mpred) K :
    valcat_of e = Lvalue -> stock_swap_ref_eval ρ e object P ->
    P ** (Forall (arg : ptr) (ft : FreeTemps.t), [| ft_nop (stock_swap_tu kind) ft |] -*
      arg |-> primR (stock_swap_ref kind) 1$m (Vref object) -* P -* K arg ft)
    |-- stock_scalar_swap_arg ρ e K.
  Proof.
    intros Hcat Hexpr. iIntros "[HP HK]". iIntros (arg).
    iApply wp_initialize_intro. cbn [qual_norm].
    iApply wp_glval_lval; [exact Hcat|].
    iApply (Hexpr with "[$HP HK]").
    iIntros (ft Hft) "HP Harg".
    iEval (rewrite swap_erase) in "Harg".
    iApply ("HK" with "[%] Harg HP"); exact Hft.
  Qed.

  Local Lemma wp_stock_scalar_swap_args ρ left right (x y : ptr) (P : mpred) K :
    valcat_of left = Lvalue -> valcat_of right = Lvalue ->
    stock_swap_ref_eval ρ left x P -> stock_swap_ref_eval ρ right y P ->
    P ** (Forall (px py : ptr) (ft : FreeTemps.t), [| ft_nop (stock_swap_tu kind) ft |] -*
      px |-> primR (stock_swap_ref kind) 1$m (Vref x) -* py |-> primR (stock_swap_ref kind) 1$m (Vref y) -*
      P -* K [px; py] ft)
    |-- WPE.nd_seqs' 2 [stock_scalar_swap_arg ρ left; stock_scalar_swap_arg ρ right] K.
  Proof.
    intros Hleft Hright Hx Hy. iIntros "[HP HK]". simpl.
    iIntros (pre post arg Hargs).
    destruct pre as [|unused [|extra [|more ?]]]; inversion Hargs; subst; simpl.
    - iApply (wp_stock_scalar_swap_arg ρ left x P with "[$HP HK]"); [exact Hleft|exact Hx|].
      iIntros (px fx Hfx) "Hx HP".
      iIntros (pre post arg Hargs2).
      destruct pre as [|unused [|extra ?]]; inversion Hargs2; subst; simpl.
      iApply (wp_stock_scalar_swap_arg ρ right y P with "[$HP Hx HK]"); [exact Hright|exact Hy|].
      iIntros (py fy Hfy) "Hy HP".
      iApply ("HK" with "[] Hx Hy HP"). iPureIntro.
      repeat apply ft_nop_seq; first [exact Hfx|exact Hfy|apply ft_nop_id].
    - iApply (wp_stock_scalar_swap_arg ρ right y P with "[$HP HK]"); [exact Hright|exact Hy|].
      iIntros (py fy Hfy) "Hy HP".
      iIntros (pre post arg Hargs2).
      destruct pre as [|unused [|extra ?]]; inversion Hargs2; subst; simpl.
      iApply (wp_stock_scalar_swap_arg ρ left x P with "[$HP Hy HK]"); [exact Hleft|exact Hx|].
      iIntros (px fx Hfx) "Hx HP".
      iApply ("HK" with "[] Hx Hy HP"). iPureIntro.
      repeat apply ft_nop_seq; first [exact Hfx|exact Hfy|apply ft_nop_id].
  Qed.

  Definition stock_scalar_swap_entry : mpred :=
    (stock_scalar_move_entry ** reference_to (stock_scalar_swap_type kind) (_global (stock_scalar_swap_name kind)))%I.

  Local Lemma swap_callable_type :
    type_of_value (Ofunction (stock_scalar_swap_ast kind)) = stock_scalar_swap_type kind.
  Proof. swap_type. Qed.

  Lemma wp_stock_scalar_swap_call ρ left right (x y : ptr) a b (P : mpred) K :
    valcat_of left = Lvalue -> valcat_of right = Lvalue ->
    stock_swap_ref_eval ρ left x P -> stock_swap_ref_eval ρ right y P ->
    ~~ is_raw_or_undef a -> ~~ is_raw_or_undef b ->
    let C p z := (p |-> primR (stock_swap_type kind) 1$m z)%I in
    stock_scalar_swap_entry ** P ** C x a ** C y b **
    (Forall ft : FreeTemps.t, [| ft_nop (stock_swap_tu kind) ft |] -* P -* C x b -* C y a -* K Vvoid ft)
    |-- wp_operand (stock_swap_tu kind) ρ (stock_scalar_swap_call kind left right) K.
  Proof.
    intros Hleft Hright Hx Hy Hvalid_a Hvalid_b. cbn zeta.
    iIntros "([[#Hmod #Hmove] #Hfn] & HP & Ha & Hb & HK)".
    unfold stock_scalar_swap_call. iApply wp_operand_call.
    unfold wp_call. rewrite swap_cpp17. iIntros "%Hmodel". cbn [stock_scalar_swap_type].
    unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_fun2ptr_cpp. iApply wp_lval_global.
    cbn [read_decl]. iSplitR; [rewrite -(reference_to_erase (stock_scalar_swap_type kind)); iExact "Hfn"|].
    iExists (_global (stock_scalar_swap_name kind)). iSplitR; [done|].
    rewrite ?swap_normalize.
    iApply (wp_stock_scalar_swap_args ρ left right x y P with "[$HP Ha Hb HK]");
      [exact Hleft|exact Hright|exact Hx|exact Hy|].
    iIntros (px py ft Hft) "Hx Hy HP". cbn. iNext.
    iDestruct (denoteModule_denoteSymbol _ _ _ (stock_scalar_swap_in_tu kind) with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok (stock_swap_tu kind) Hmodel (stock_scalar_swap_ast kind)
      (_global (stock_scalar_swap_name kind)) with "Hcode") as "Hcall".
    iEval (rewrite swap_callable_type) in "Hcall".
    iApply "Hcall".
    iApply (wp_stock_scalar_swap with "[$Hmod $Hmove $Hx $Hy $Ha $Hb HP HK]"); [exact Hvalid_a|exact Hvalid_b|].
    iIntros (rp) "Hx Hy Ha Hb Hret".
    rewrite -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_ref; [swap_type|].
    iEval (rewrite primR_anyR) in "Hy". rewrite swap_erase. iFrame "Hy".
    rewrite -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_ref; [swap_type|].
    iEval (rewrite primR_anyR) in "Hx". rewrite swap_erase. iFrame "Hx".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists Vvoid. iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    change (Tref (stock_swap_type kind)) with (stock_swap_ref kind).
    rewrite ?swap_reference_cleanup.
    iApply ("HK" with "[] HP Ha Hb").
    iPureIntro. repeat apply ft_nop_seq; first [exact Hft|apply ft_nop_id].
  Qed.

End ScalarSwap.

Section StockSwap.
  Context `{Σ : cpp_logic} {σ : genv}.
  Local Definition stock_uint_move_type := stock_scalar_move_type SwapUnsigned.
  Local Definition stock_uint_swap_type := stock_scalar_swap_type SwapUnsigned.
  Local Definition stock_move_entry := stock_scalar_move_entry SwapUnsigned.
  Definition stock_swap_entry := stock_scalar_swap_entry SwapUnsigned.
  Local Definition uint_ref_eval := stock_swap_ref_eval SwapUnsigned.
  Local Definition wp_stock_uint_ref_local := wp_stock_scalar_ref_local SwapUnsigned.
  Definition wp_stock_uint_swap px py x y qx qy (a b : Z) Q :=
    wp_stock_scalar_swap SwapUnsigned px py x y qx qy (Vint a) (Vint b) Q I I.
  Definition wp_stock_uint_swap_call ρ left right x y (a b : Z) P K Hl Hr Hx Hy :=
    wp_stock_scalar_swap_call SwapUnsigned ρ left right x y (Vint a) (Vint b) P K Hl Hr Hx Hy I I.

  Local Lemma wp_stock_exchange_index_expr ρ arg (pa cell : ptr) qr qv index K :
    _local ρ arg = pa -> 0 <= index <= 4294967295 ->
    let A := (pa |-> primR score_uint_ref qr$m (Vref cell))%I in
    let C := (cell |-> primR Tuint qv$m (Vint index))%I in
    A ** C ** (A -* C -* K (Vint index) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ (Ecast (Cintegral Tulong) (Ecast Cl2r (Evar arg score_uint_ref))) K.
  Proof.
    intros Hlocal Hindex. cbn zeta. iIntros "(Harg & Hcell & HK)".
    iApply wp_operand_cast_integral. iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_uint_ref_local with "[$Harg Hcell HK]"); [exact Hlocal|].
    iIntros "Harg". iExists (Vint index). iSplit.
    - iExists (cQp.mk false qv). iFrame "Hcell".
    - iExists (Vint index). iSplitR.
      + iPureIntro. unfold conv_int. split.
        * rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia.
        * cbn [representation_type]. unfold to_unsigned.
          f_equal. symmetry. apply Z.mod_small. cbn. lia.
      + iApply ("HK" with "Harg Hcell").
  Qed.

  Local Lemma wp_stock_exchange_array_slot ρ arg (heap pa cell buffer : ptr) qh qs qb qr qv index K :
    _this ρ = heap -> _local ρ arg = pa -> 0 <= index <= 4294967295 ->
    let H := (heap |-> structR stock_score_heap_class qh$m)%I in
    let V := (stock_score_array_address heap |-> stock_score_vectorR qs qb buffer)%I in
    let A := (pa |-> primR score_uint_ref qr$m (Vref cell))%I in
    let C := (cell |-> primR Tuint qv$m (Vint index))%I in
    let addr := buffer .[ Tuint ! index ] in
    denoteModule stock_decision_tu ** H ** V ** A ** C ** reference_to Tuint addr **
    (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* H -* V -* A -* C -* K addr ft)
    |-- wp_lval stock_decision_tu ρ (stock_score_exchange_slot arg) K.
  Proof.
    intros Hthis Hlocal Hindex. cbn zeta.
    iIntros "(#Hmod & Hheap & Hvec & Harg & Hcell & #Hslot & HK)".
    unfold stock_score_exchange_slot. iApply wp_lval_operator_call.
    unfold wp_operator_call.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_mcall. iIntros "_".
    unfold wp_args. cbn. unfold WPE.Mseq. cbn [read_arrow].
    iApply wp_glval_lval; [reflexivity|].
    unfold stock_score_exchange_array. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_score_heap_class heap qh false
      with "[$Hheap Hvec Harg Hcell HK]"); [exact Hthis|].
    iIntros "Hheap". cbn [read_decl erase_qualifiers].
    iEval (unfold stock_score_vectorR, indexed_bufferR; rewrite _at_sep) in "Hvec".
    iDestruct "Hvec" as "[Hvec Hbegin]".
    iDestruct (structR_reference_to with "Hvec") as "#Hvecref".
    iSplitR; [iExact "Hvecref"|].
    iAssert (stock_score_array_address heap |-> stock_score_vectorR qs qb buffer)%I
      with "[Hvec Hbegin]" as "Hvec".
    { unfold stock_score_vectorR, indexed_bufferR. rewrite _at_sep. iFrame. }
    iIntros (pre post argument Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post argument; simpl.
    iIntros (pi). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_exchange_index_expr with "[$Harg $Hcell Hheap Hvec HK]");
      [exact Hlocal|exact Hindex|].
    iIntros "Harg Hcell Hidx". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hidx".
    unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_decision_tu stock_score_vector_mutable_index_name
      stock_score_vector_mutable_index_ast stock_score_vector_class score_uint_ref [Tulong]
      [stock_score_array_address heap; pi] with "[$Hmod Hvec Hidx Hheap Harg Hcell HK]");
      [exact stock_score_vector_mutable_index_in_tu|reflexivity|eexists; reflexivity|].
    iApply (wp_stock_score_vector_mutable_index with "[$Hvec $Hidx $Hslot Hheap Harg Hcell HK]").
    iIntros (rp) "Hvec Hidx Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_decision_tu
        (zip_with (fun '(ty, _) p => (ty, p))
          [(Tulong, Ecast (Cintegral Tulong) (Ecast Cl2r (Evar arg score_uint_ref)))] [pi])) =
      (FreeTemps.delete None Tulong pi >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    rewrite destroy_val_unfold /=. iApply anyR_wp_destroy_prim_val; [done|].
    iEval (rewrite primR_anyR) in "Hidx". iSplitL "Hidx"; [iExact "Hidx"|].
    iApply interp_intro_id.
    iExists (buffer .[ Tuint ! index ]). iFrame "Hret".
    iApply ("HK" with "[] Hheap Hvec Harg Hcell").
    iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Local Lemma wp_stock_uint_swap_stmt ρ left right (x y : ptr) a b (P : mpred) ss K :
    valcat_of left = Lvalue -> valcat_of right = Lvalue ->
    uint_ref_eval ρ left x P -> uint_ref_eval ρ right y P ->
    let C p z := (p |-> primR Tuint 1$m (Vint z))%I in
    stock_swap_entry ** P ** C x a ** C y b **
    (P -* C x b -* C y a -* wp_block stock_decision_tu ρ ss K)
    |-- wp_block stock_decision_tu ρ (Sexpr (stock_uint_swap_call left right) :: ss) K.
  Proof.
    intros Hleft Hright Hx Hy. cbn zeta.
    iIntros "(Hsym & HP & Ha & Hb & HK)".
    rewrite (wp_block_unfold stock_decision_tu ρ
      (Sexpr (stock_uint_swap_call left right) :: ss) K).
    iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard. cbn [stock_uint_swap_call valcat_of type_of is_value_type].
    iApply (wp_stock_uint_swap_call ρ left right x y a b P with "[$Hsym $HP $Ha $Hb HK]");
      [exact Hleft|exact Hright|exact Hx|exact Hy|].
    iIntros (ft Hft) "HP Ha Hb".
    iApply Hft. iApply wp_block_fupd_mono.
    iApply ("HK" with "HP Ha Hb").
  Qed.

  Local Definition stock_exchange_array_stmt :=
    Sexpr (stock_uint_swap_call (stock_score_exchange_slot "i") (stock_score_exchange_slot "j")).
  Local Definition stock_exchange_positions_stmt :=
    Sexpr (stock_uint_swap_call (Evar "i" score_uint_ref) (Evar "j" score_uint_ref)).

  Local Definition stock_exchange_headerR (heap array : ptr) qh qs qb : mpred :=
    (heap |-> structR stock_score_heap_class qh$m **
     stock_score_array_address heap |-> stock_score_vectorR qs qb array)%I.
  Local Definition stock_exchange_refsR (ri rj pos_a pos_b : ptr) : mpred :=
    (ri |-> primR score_uint_ref 1$m (Vref pos_a) **
     rj |-> primR score_uint_ref 1$m (Vref pos_b))%I.
  Local Definition stock_exchange_valuesR (left right : ptr) a b : mpred :=
    (left |-> primR Tuint 1$m (Vint a) ** right |-> primR Tuint 1$m (Vint b))%I.

  Lemma wp_stock_score_exchange_swaps ρ (heap array ri rj pos_a pos_b : ptr) qh qs qb i j a b ss K :
    _this ρ = heap -> _local ρ "i" = ri -> _local ρ "j" = rj ->
    0 <= i <= 4294967295 -> 0 <= j <= 4294967295 ->
    let H := stock_exchange_headerR heap array qh qs qb in
    let R := stock_exchange_refsR ri rj pos_a pos_b in
    let A := stock_exchange_valuesR (array .[ Tuint ! i ]) (array .[ Tuint ! j ]) in
    let P := stock_exchange_valuesR pos_a pos_b in
    stock_swap_entry ** H ** R ** A a b ** P i j **
    (H -* R -* A b a -* P j i -* wp_block stock_decision_tu ρ ss K)
    |-- wp_block stock_decision_tu ρ (stock_exchange_array_stmt :: stock_exchange_positions_stmt :: ss) K.
  Proof.
    intros Hthis Hi Hj Hib Hjb. cbn zeta.
    set (H := stock_exchange_headerR heap array qh qs qb).
    set (R := stock_exchange_refsR ri rj pos_a pos_b).
    set (saved := (denoteModule stock_decision_tu ** H ** R ** stock_exchange_valuesR pos_a pos_b i j)%I).
    iIntros "(#[[Hmod Hmove] Hswap] & Hheader & Hrefs & [Ha Hb] & Hpos & HK)".
    unfold stock_exchange_array_stmt.
    iApply (wp_stock_uint_swap_stmt ρ (stock_score_exchange_slot "i") (stock_score_exchange_slot "j")
      (array .[ Tuint ! i ]) (array .[ Tuint ! j ]) a b
      (saved ** reference_to Tuint (array .[ Tuint ! i ]) ** reference_to Tuint (array .[ Tuint ! j ]))%I
      with "[Hheader Hrefs Ha Hb Hpos HK]"); [reflexivity|reflexivity| | |].
    - intros K_e.
      iIntros "(((#Hmod & [Hheap Hvec] & [Hi Hj] & [Hpa Hpb]) & #Hxi & #Hxj) & HK)".
      iApply (wp_stock_exchange_array_slot ρ "i" heap ri pos_a array qh qs qb 1 1 i
        with "[$Hmod $Hheap $Hvec $Hi $Hpa $Hxi Hj Hpb HK]"); [exact Hthis|exact Hi|exact Hib|].
      iIntros (ft Hft) "Hheap Hvec Hi Hpa".
      iApply ("HK" with "[%] [Hheap Hvec Hi Hj Hpa Hpb]"); [exact Hft|].
      unfold saved, H, R, stock_exchange_headerR, stock_exchange_refsR, stock_exchange_valuesR. iFrame "#∗".
    - intros K_e.
      iIntros "(((#Hmod & [Hheap Hvec] & [Hi Hj] & [Hpa Hpb]) & #Hxi & #Hxj) & HK)".
      iApply (wp_stock_exchange_array_slot ρ "j" heap rj pos_b array qh qs qb 1 1 j
        with "[$Hmod $Hheap $Hvec $Hj $Hpb $Hxj Hi Hpa HK]"); [exact Hthis|exact Hj|exact Hjb|].
      iIntros (ft Hft) "Hheap Hvec Hj Hpb".
      iApply ("HK" with "[%] [Hheap Hvec Hi Hj Hpa Hpb]"); [exact Hft|].
      unfold saved, H, R, stock_exchange_headerR, stock_exchange_refsR, stock_exchange_valuesR. iFrame "#∗".
    - iDestruct (observe (reference_to Tuint (array .[ Tuint ! i ])) with "Ha") as "#Hxi".
      iDestruct (observe (reference_to Tuint (array .[ Tuint ! j ])) with "Hb") as "#Hxj".
      iSplitR; [unfold stock_swap_entry, stock_move_entry; iFrame "#∗"|].
      iFrame "Ha Hb".
      iSplitR "HK"; [unfold saved; iFrame "#∗"|].
      iIntros "((_ & Hheader & Hrefs & [Hpa Hpb]) & _ & _) Ha Hb".
      unfold stock_exchange_positions_stmt.
      iApply (wp_stock_uint_swap_stmt ρ (Evar "i" score_uint_ref) (Evar "j" score_uint_ref)
        pos_a pos_b i j R with "[$Hpa $Hpb $Hrefs Hheader Ha Hb HK]"); [reflexivity|reflexivity| | |].
      + intros K_e. iIntros "([Hi Hj] & HK)".
        iApply (wp_stock_uint_ref_local with "[$Hi Hj HK]"); [exact Hi|].
        iIntros "Hi". iApply ("HK" with "[] [$Hi $Hj]"). iPureIntro. apply ft_nop_id.
      + intros K_e. iIntros "([Hi Hj] & HK)".
        iApply (wp_stock_uint_ref_local with "[$Hj Hi HK]"); [exact Hj|].
        iIntros "Hj". iApply ("HK" with "[] [$Hi $Hj]"). iPureIntro. apply ft_nop_id.
      + iSplitR "Hheader Ha Hb HK"; [unfold stock_swap_entry, stock_move_entry; iFrame "#∗"|].
        iIntros "Hrefs Hpa Hpb".
        iApply ("HK" with "Hheader Hrefs [$Ha $Hb] [$Hpa $Hpb]").
  Qed.

  (** Both swaps in the release exchange method, with the position vector
      present and separately owned cells for the two distinct heap entries. *)
  Theorem wp_stock_score_heap_exchange (heap pa pb array positions : ptr)
      qh qs qb qps qpb qpe a b i j count (Q : ptr -> epred) :
    is_Some (size_of σ Tuint) ->
    0 <= a <= 4294967295 -> a < count <= 9223372036854775807 ->
    0 <= b <= 4294967295 -> b < count <= 9223372036854775807 ->
    0 <= i <= 4294967295 -> 0 <= j <= 4294967295 ->
    let H := stock_exchange_headerR heap array qh qs qb in
    let V := stock_score_vector_extentR (stock_score_positions_address heap) positions qps qpb qpe count in
    let U := (pa |-> primR Tuint 1$m (Vint a) ** pb |-> primR Tuint 1$m (Vint b))%I in
    let A := stock_exchange_valuesR (array .[ Tuint ! i ]) (array .[ Tuint ! j ]) in
    let P := stock_exchange_valuesR (positions .[ Tuint ! a ]) (positions .[ Tuint ! b ]) in
    stock_swap_entry ** H ** V ** U ** A a b ** P i j **
    (Forall rp : ptr, H -* V -* U -* A b a -* P j i -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_decision_tu stock_score_heap_exchange_ast [heap; pa; pb] Q.
  Proof.
    intros Hsize Ha Hac Hb Hbc Hi Hj. cbn zeta.
    iIntros "([[#Hmod #Hmove] #Hswap] & [Hheap Harr] & Hvec & [Ha Hb] & Harray & Hpos & HQ)".
    iDestruct "Hpos" as "[Hpa Hpb]".
    iDestruct (observe (reference_to Tuint (positions .[ Tuint ! a ])) with "Hpa") as "#Hposa".
    iDestruct (observe (reference_to Tuint (positions .[ Tuint ! b ])) with "Hpb") as "#Hposb".
    iApply wp_method_intro. unfold stock_score_heap_exchange_ast. cbn. iNext. iApply wp_seq.
    unfold stock_score_exchange_bind. rewrite wp_block_unfold. rewrite wp_decls_eq /=.
    iModIntro. iNext. iIntros (ri).
    iApply wp_initialize_unqualified_intro. iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_score_heap_index_call _ heap pa positions qh 1 qps qpb qpe "a" a count
      with "[$Hmod $Hheap $Ha $Hvec $Hposa Hb Harr Harray Hpa Hpb HQ]");
      [reflexivity|reflexivity|exact Hsize|exact Ha|exact Hac|].
    iIntros (fa Hfa) "Hheap Ha Hvec Hi".
    iApply Hfa. iModIntro. iNext.
    iIntros (rj).
    iApply wp_initialize_unqualified_intro. iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_score_heap_index_call _ heap pb positions qh 1 qps qpb qpe "b" b count
      with "[$Hmod $Hheap $Hb $Hvec $Hposb Ha Hi Harr Harray Hpa Hpb HQ]");
      [reflexivity|reflexivity|exact Hsize|exact Hb|exact Hbc|].
    iIntros (fb Hfb) "Hheap Hb Hvec Hj".
    iApply Hfb. do 2 iModIntro. iNext. iModIntro.
    iApply (wp_stock_score_exchange_swaps _ heap array ri rj
      (positions .[ Tuint ! a ]) (positions .[ Tuint ! b ]) qh qs qb i j a b
      with "[Hheap Harr Hi Hj Harray Hpa Hpb Ha Hb Hvec HQ]");
      [reflexivity|reflexivity|reflexivity|exact Hi|exact Hj|].
    iSplitR; [unfold stock_swap_entry, stock_move_entry; iFrame "#∗"|].
    iFrame "Harray".
    iSplitL "Hheap Harr"; [unfold stock_exchange_headerR; iFrame|].
    iSplitL "Hi Hj"; [unfold stock_exchange_refsR; iFrame|].
    iSplitL "Hpa Hpb"; [unfold stock_exchange_valuesR; iFrame|].
    iIntros "Hheader [Hi Hj] Harray Hpos".
    iApply wp_block_nil. rewrite /Kfree /Kfree_inner /=.
    rewrite -!interp_intro_seq -interp_intro_id -interp_intro_delete.
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (rewrite primR_anyR) in "Hj". iFrame "Hj".
    rewrite -interp_intro_delete.
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (rewrite primR_anyR) in "Hi". iFrame "Hi".
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iIntros (rp) "Hret". iModIntro.
    iApply ("HQ" with "Hheader Hvec [$Ha $Hb] Harray Hpos Hret").
  Qed.
End StockSwap.

Definition stock_score_swap {A : Type} (xs : list A) (i j : nat) (a b : A) :=
  <[i := b]> (<[j := a]> xs).

Definition stock_score_inverse (items positions : list Z) : Prop :=
  (forall index item, items !! index = Some item ->
    0 <= item /\ positions !! Z.to_nat item = Some (Z.of_nat index)) /\
  (forall item index, positions !! item = Some index -> index <> 4294967295 ->
    0 <= index /\ items !! Z.to_nat index = Some (Z.of_nat item)).

Lemma stock_score_swap_lookup {A : Type} (xs : list A) i j k a b :
  i <> j -> xs !! i = Some a -> xs !! j = Some b ->
  stock_score_swap xs i j a b !! k =
    if decide (k = i) then Some b else if decide (k = j) then Some a else xs !! k.
Proof.
  intros Hneq Hi Hj. unfold stock_score_swap.
  destruct (decide (k = i)) as [->|Hki].
  - rewrite list_lookup_insert_eq; [reflexivity|].
    rewrite length_insert. eapply lookup_lt_Some; exact Hi.
  - rewrite list_lookup_insert_ne; [|congruence].
    destruct (decide (k = j)) as [->|Hkj].
    + apply list_lookup_insert_eq. eapply lookup_lt_Some; exact Hj.
    + rewrite list_lookup_insert_ne; congruence.
Qed.

(** Swapping the array entries and their recorded positions preserves
    both directions of the inverse relation, including the sentinel rule. *)
Lemma stock_score_exchange_inverse items positions i j a b :
  stock_score_inverse items positions ->
  i <> j -> items !! i = Some a -> items !! j = Some b ->
  stock_score_inverse (stock_score_swap items i j a b)
    (stock_score_swap positions (Z.to_nat a) (Z.to_nat b) (Z.of_nat i) (Z.of_nat j)).
Proof.
  intros [Hforward Hback] Hneq Hi Hj.
  destruct (Hforward _ _ Hi) as [Ha Hpa].
  destruct (Hforward _ _ Hj) as [Hb Hpb].
  assert (Hkeys : Z.to_nat a <> Z.to_nat b).
  { intros Heq. rewrite Heq in Hpa. assert (Z.of_nat i = Z.of_nat j) by congruence. lia. }
  split.
  - intros k item Hlookup.
    rewrite (stock_score_swap_lookup _ _ _ _ _ _ Hneq Hi Hj) in Hlookup.
    rewrite (stock_score_swap_lookup _ _ _ _ _ _ Hkeys Hpa Hpb).
    destruct (decide (k = i)) as [->|Hki].
    { injection Hlookup as <-. rewrite decide_False // decide_True //. }
    destruct (decide (k = j)) as [->|Hkj].
    { injection Hlookup as <-. rewrite decide_True //. }
    destruct (Hforward _ _ Hlookup) as [Hitem Hpos].
    assert (Z.to_nat item <> Z.to_nat a).
    { intros Heq. rewrite Heq in Hpos. assert (Z.of_nat k = Z.of_nat i) by congruence. lia. }
    assert (Z.to_nat item <> Z.to_nat b).
    { intros Heq. rewrite Heq in Hpos. assert (Z.of_nat k = Z.of_nat j) by congruence. lia. }
    rewrite !decide_False //.
  - intros item k Hlookup Hsentinel.
    rewrite (stock_score_swap_lookup _ _ _ _ _ _ Hkeys Hpa Hpb) in Hlookup.
    destruct (decide (item = Z.to_nat a)) as [->|Hia].
    { injection Hlookup as <-. rewrite Nat2Z.id Z2Nat.id //.
      rewrite (stock_score_swap_lookup _ _ _ _ _ _ Hneq Hi Hj) decide_False // decide_True //. split; [lia|reflexivity]. }
    destruct (decide (item = Z.to_nat b)) as [->|Hib].
    { injection Hlookup as <-. rewrite Nat2Z.id Z2Nat.id //.
      rewrite (stock_score_swap_lookup _ _ _ _ _ _ Hneq Hi Hj) decide_True //. split; [lia|reflexivity]. }
    destruct (Hback _ _ Hlookup Hsentinel) as [Hk Hpos].
    assert (Z.to_nat k <> i).
    { intros Heq. rewrite Heq in Hpos. assert (a = Z.of_nat item) by congruence. lia. }
    assert (Z.to_nat k <> j).
    { intros Heq. rewrite Heq in Hpos. assert (b = Z.of_nat item) by congruence. lia. }
    rewrite (stock_score_swap_lookup _ _ _ _ _ _ Hneq Hi Hj) !decide_False //.
Qed.

(** Once the removed root is at the end, marking it absent and
    dropping the last slot preserves the inverse relation. *)
Lemma stock_score_mark_pop_inverse items positions removed :
  stock_score_inverse (items ++ [removed]) positions ->
  stock_score_inverse items (<[Z.to_nat removed := 4294967295]> positions).
Proof.
  intros [Hforward Hback].
  assert (Hlast : (items ++ [removed]) !! length items = Some removed).
  { rewrite lookup_app_r; [|lia]. replace (length items - length items)%nat with 0%nat by lia.
    reflexivity. }
  destruct (Hforward _ _ Hlast) as [Hremoved Hpos_removed].
  split.
  - intros index item Hitem.
    assert (Hrange : (index < length items)%nat) by (eapply lookup_lt_Some; exact Hitem).
    assert (Hbefore : (items ++ [removed]) !! index = Some item)
      by (rewrite lookup_app_l; assumption).
    destruct (Hforward _ _ Hbefore) as [Hvalid Hpos]. split; [exact Hvalid|].
    rewrite list_lookup_insert_ne; [exact Hpos|].
    intros Heq. rewrite Heq in Hpos_removed.
    assert (Z.of_nat index = Z.of_nat (length items)) by congruence. lia.
  - intros item index Hpos Hvalid.
    destruct (decide (item = Z.to_nat removed)) as [->|Hdifferent].
    { rewrite list_lookup_insert_eq in Hpos; [congruence|].
      eapply lookup_lt_Some; exact Hpos_removed. }
    rewrite list_lookup_insert_ne in Hpos; [|congruence].
    destruct (Hback _ _ Hpos Hvalid) as [Hindex Hitem]. split; [exact Hindex|].
    assert (Hr : (Z.to_nat index < length (items ++ [removed]))%nat)
      by (eapply lookup_lt_Some; exact Hitem).
    rewrite length_app /= in Hr.
    assert (Hrange : (Z.to_nat index < length items)%nat).
    { destruct (Nat.eq_dec (Z.to_nat index) (length items)) as [Heq|Hneq]; [|lia].
      rewrite Heq Hlast in Hitem.
      assert (removed = Z.of_nat item) by congruence. lia. }
    rewrite lookup_app_l in Hitem; assumption.
Qed.

Section ScoreArrays.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition score_cell (value : Z) : Rep := primR Tuint 1$m (Vint value).
  Local Definition score_cell_at (buffer : ptr) (index : nat) value : mpred :=
    (buffer .[ Tuint ! Z.of_nat index ] |-> type_ptrR Tuint **
     buffer .[ Tuint ! Z.of_nat index ] |-> score_cell value)%I.
  Local Definition score_array_except (buffer : ptr) (xs : list Z) (except : list nat) : mpred :=
    (buffer .[ Tuint ! Z.of_nat (length xs) ] |-> validR **
     [| is_Some (size_of σ Tuint) |] **
     ([∗ list] index ↦ value ∈ xs,
       if decide (index ∈ except) then emp else score_cell_at buffer index value))%I.

  Local Lemma score_array_full (buffer : ptr) xs :
    buffer |-> arrayR Tuint score_cell xs -|- score_array_except buffer xs [].
  Proof.
    unfold score_array_except, score_cell_at.
    rewrite arrayR_eq /arrayR_def arrR_eq /arrR_def length_fmap.
    rewrite !_at_sep _at_offsetR _at_only_provable _at_big_sepL big_sepL_fmap.
    do 2 f_equiv. apply big_sepL_proper.
    intros index value _. try (rewrite decide_False; [|set_solver]).
    by rewrite _at_offsetR _at_sep.
  Qed.

  Local Lemma score_array_take (buffer : ptr) (xs : list Z) except index value :
    xs !! index = Some value -> index ∉ except ->
    score_array_except buffer xs except -|-
    score_cell_at buffer index value ** score_array_except buffer xs (index :: except).
  Proof.
    intros Hlookup Hnew.
    unfold score_array_except.
    assert (Hfocus :
      ([∗ list] j ↦ z ∈ xs, if decide (j ∈ except) then emp else score_cell_at buffer j z) -|-
      score_cell_at buffer index value **
        ([∗ list] j ↦ z ∈ xs, if decide (j ∈ index :: except) then emp else score_cell_at buffer j z)).
    { rewrite (big_sepL_delete _ _ _ _ Hlookup) decide_False //.
      f_equiv. apply big_sepL_proper. intros j z _.
      destruct (decide (j = index)), (decide (j ∈ except)), (decide (j ∈ index :: except));
        try reflexivity; exfalso; set_solver. }
    rewrite Hfocus. split'; iIntros "($ & $ & $ & $)".
  Qed.

  Local Lemma score_array_put buffer xs except index old new :
    xs !! index = Some old -> index ∉ except ->
    score_cell_at buffer index new ** score_array_except buffer xs (index :: except)
    |-- score_array_except buffer (<[index := new]> xs) except.
  Proof.
    intros Hlookup Hnew.
    assert (Hupdated : <[index := new]> xs !! index = Some new)
      by (apply list_lookup_insert_eq; eapply lookup_lt_Some; exact Hlookup).
    rewrite (score_array_take buffer _ except index new Hupdated Hnew).
    unfold score_array_except. rewrite length_insert.
    iIntros "($ & $ & $ & Htable)".
    iApply (big_sepL_gen_mono with "Htable"); [now rewrite length_insert|].
    intros j before after Hbefore Hafter.
    destruct (decide (j ∈ index :: except)) as [Hskip|Hkeep]; [done|].
    assert (Hdifferent : j <> index) by set_solver.
    rewrite list_lookup_insert_ne in Hafter; [|congruence].
    replace after with before by congruence. done.
  Qed.

  Local Lemma score_array_open_swap (buffer : ptr) xs i j a b :
    i <> j -> xs !! i = Some a -> xs !! j = Some b ->
    buffer |-> arrayR Tuint score_cell xs |--
    stock_exchange_valuesR (buffer .[ Tuint ! Z.of_nat i ]) (buffer .[ Tuint ! Z.of_nat j ]) a b **
    (stock_exchange_valuesR (buffer .[ Tuint ! Z.of_nat i ]) (buffer .[ Tuint ! Z.of_nat j ]) b a -*
      buffer |-> arrayR Tuint score_cell (stock_score_swap xs i j a b)).
  Proof.
    intros Hneq Hi Hj. rewrite !score_array_full.
    iIntros "Harray".
    iDestruct (score_array_take buffer xs [] i a Hi ltac:(set_solver) with "Harray") as "[[Hti Hi] Harray]".
    iDestruct (score_array_take buffer xs [i] j b Hj ltac:(set_solver) with "Harray") as "[[Htj Hj] Harray]".
    unfold stock_exchange_valuesR, score_cell in *. iFrame "Hi Hj".
    iIntros "[Hi Hj]". unfold stock_score_swap.
    iDestruct (score_array_put buffer xs [i] j b a Hj ltac:(set_solver)
      with "[Htj Hj $Harray]") as "Harray".
    { unfold score_cell_at, score_cell. iFrame. }
    assert (Hafter : (<[j := a]> xs) !! i = Some a).
    { rewrite list_lookup_insert_ne; [exact Hi|congruence]. }
    iApply (score_array_put buffer (<[j := a]> xs) [] i a b Hafter ltac:(set_solver)
      with "[Hti Hi $Harray]").
    unfold score_cell_at, score_cell. iFrame.
  Qed.

  Lemma stock_score_array_cell (buffer : ptr) xs index value :
    xs !! index = Some value ->
    buffer |-> arrayR Tuint score_cell xs |--
    buffer .[ Tuint ! Z.of_nat index ] |-> score_cell value **
    (Forall updated : Z, buffer .[ Tuint ! Z.of_nat index ] |-> score_cell updated -*
      buffer |-> arrayR Tuint score_cell (<[index := updated]> xs)).
  Proof.
    intros Hlookup. rewrite (score_array_full buffer xs). iIntros "Harray".
    iDestruct (score_array_take buffer xs [] index value Hlookup ltac:(set_solver)
      with "Harray") as "[[Htyped Hcell] Hrest]".
    iFrame "Hcell". iIntros (updated) "Hcell".
    rewrite (score_array_full buffer (<[index := updated]> xs)).
    iApply (score_array_put buffer xs [] index value updated Hlookup ltac:(set_solver)
      with "[Htyped Hcell $Hrest]"). unfold score_cell_at. iFrame.
  Qed.
  Definition stock_score_heap_tablesR (heap array positions : ptr)
      qh qs qb qe qps qpb qpe (items slots : list Z) : mpred :=
    (heap |-> structR stock_score_heap_class qh$m **
     stock_score_vector_extentR (stock_score_array_address heap) array qs qb qe (Z.of_nat (length items)) **
     stock_score_vector_extentR (stock_score_positions_address heap) positions qps qpb qpe (Z.of_nat (length slots)) **
     array |-> arrayR Tuint score_cell items **
     positions |-> arrayR Tuint score_cell slots)%I.

  (** The release method changes exactly the two entries and the two
      inverse positions. The caller retains ownership of the full vectors. *)
  Theorem wp_stock_score_heap_exchange_tables (heap pa pb array positions : ptr)
      qh qs qb qe qps qpb qpe items slots i j a b (Q : ptr -> epred) :
    is_Some (size_of σ Tuint) ->
    Z.of_nat (length items) <= 4294967295 ->
    Z.of_nat (length slots) <= 4294967296 ->
    stock_score_inverse items slots ->
    i <> j -> items !! i = Some a -> items !! j = Some b ->
    let H := stock_score_heap_tablesR heap array positions qh qs qb qe qps qpb qpe in
    let U := (pa |-> primR Tuint 1$m (Vint a) ** pb |-> primR Tuint 1$m (Vint b))%I in
    let items' := stock_score_swap items i j a b in
    let slots' := stock_score_swap slots (Z.to_nat a) (Z.to_nat b) (Z.of_nat i) (Z.of_nat j) in
    stock_swap_entry ** H items slots ** U **
    (Forall rp : ptr, [| stock_score_inverse items' slots' |] -* H items' slots' -* U -*
      rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_decision_tu stock_score_heap_exchange_ast [heap; pa; pb] Q.
  Proof.
    intros Hsize Hlen Hslots Hinv Hneq Hi Hj. cbn zeta.
    destruct Hinv as [Hforward Hback].
    destruct (Hforward _ _ Hi) as [Ha Hpa].
    destruct (Hforward _ _ Hj) as [Hb Hpb].
    assert (Hkeys : Z.to_nat a <> Z.to_nat b).
    { intros Heq. rewrite Heq in Hpa. assert (Z.of_nat i = Z.of_nat j) by congruence. lia. }
    assert (Hia : (i < length items)%nat) by (eapply lookup_lt_Some; exact Hi).
    assert (Hja : (j < length items)%nat) by (eapply lookup_lt_Some; exact Hj).
    assert (Hsa : (Z.to_nat a < length slots)%nat) by (eapply lookup_lt_Some; exact Hpa).
    assert (Hsb : (Z.to_nat b < length slots)%nat) by (eapply lookup_lt_Some; exact Hpb).
    iIntros "(Hsym & (Hheap & [Harrayend Hend] & Hvec & Harray & Hpos) & HU & HQ)".
    iDestruct (score_array_open_swap array items i j a b Hneq Hi Hj with "Harray") as "[Harray Hreturn_array]".
    iDestruct (score_array_open_swap positions slots _ _ _ _ Hkeys Hpa Hpb with "Hpos") as "[Hpos Hreturn_pos]".
    iEval (rewrite !Z2Nat.id //) in "Hpos".
    iEval (rewrite !Z2Nat.id //) in "Hreturn_pos".
    iApply (wp_stock_score_heap_exchange heap pa pb array positions qh qs qb qps qpb qpe
      a b (Z.of_nat i) (Z.of_nat j) (Z.of_nat (length slots)) Q
      with "[$Hsym $Hvec $HU $Harray $Hpos Hheap Harrayend Hend Hreturn_array Hreturn_pos HQ]");
      [exact Hsize|lia|lia|lia|lia|lia|lia|].
    iSplitL "Hheap Harrayend"; [unfold stock_exchange_headerR; iFrame|].
    iIntros (rp) "[Hheap Harrayend] Hvec HU Harray Hpos Hret".
    iDestruct ("Hreturn_array" with "Harray") as "Harray".
    iDestruct ("Hreturn_pos" with "Hpos") as "Hpos".
    iApply ("HQ" with "[] [Hheap Harrayend Hend Hvec Harray Hpos] HU Hret").
    - iPureIntro. eapply stock_score_exchange_inverse; [split; eassumption|exact Hneq|exact Hi|exact Hj].
    - unfold stock_score_heap_tablesR, stock_score_vector_extentR, stock_score_swap.
      rewrite !length_insert. iFrame.
  Qed.
End ScoreArrays.
