From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockQueueSearchProof StockQueueCallerProof.

Open Scope Z_scope.

Definition stock_score_order_class : globname := "CaDiCaL::score_smaller"%cpp_name.
Definition stock_score_order_name : obj_name :=
  Nscoped stock_score_order_class (Nop function_qualifiers.N OOCall [Tuint; Tuint]).
Definition stock_score_double := float_type.car float_type.Fdouble.
Local Definition stock_score_val := Vfloat float_type.Fdouble.
Local Definition stock_score_storage_class : globname :=
  Ninst "std::__1::vector"%cpp_name
    [Atype Tdouble; Atype (Tnamed (Ninst "std::__1::allocator"%cpp_name [Atype Tdouble]))].
Local Definition stock_score_storage_index_name : obj_name :=
  Nscoped stock_score_storage_class (Nop function_qualifiers.N OOSubscript [Tulong]).
Local Definition stock_score_storage_index_ast :=
  indexed_buffer_method stock_score_storage_class Tdouble "__begin_" "__n" exception_spec.NoThrow.

Lemma stock_score_storage_index_in_tu :
  stock_decision_tu.(symbols) !! stock_score_storage_index_name = Some (Omethod stock_score_storage_index_ast).
Proof. vm_compute. reflexivity. Qed.

Local Definition stock_score_order_this := Ethis (Tptr (Tnamed stock_score_order_class)).
Local Definition stock_score_order_internal := Ecast Cl2r
  (Emember true stock_score_order_this (field_name.Id "internal") false (Tptr (Tnamed stock_internal_class))).
Local Definition stock_score_stab := Emember true stock_score_order_internal (field_name.Id "stab")
  false (Tnamed stock_score_storage_class).
Local Definition stock_score_read_local ty arg := Ecast Cl2r (Evar arg ty).
Local Definition stock_score_read_index arg := Ecast (Cintegral Tulong) (stock_score_read_local Tuint arg).
Local Definition stock_score_stab_read arg :=
  Ecast Cl2r (Eoperator_call OOSubscript
    (operator_impl.MFunc stock_score_storage_index_name Direct
      (Tfunction (@FunctionType type CC_C Ar_Definite (Tref Tdouble) [Tulong])))
    [stock_score_stab; stock_score_read_index arg]).
Local Definition stock_score_order_decl arg dst := Sdecl [Dvar dst Tdouble (Some (stock_score_stab_read arg))].
Local Definition stock_score_order_compare op :=
  Ebinop op (stock_score_read_local Tdouble "s") (stock_score_read_local Tdouble "t") Tbool.
Local Definition stock_score_order_if op answer :=
  Sif None None (stock_score_order_compare op) (Sreturn (Some (Ebool answer))) Sskip.
Local Definition stock_score_order_tie :=
  Ebinop Bgt (stock_score_read_local Tuint "a") (stock_score_read_local Tuint "b") Tbool.
Local Definition stock_score_order_suffix :=
  [stock_score_order_if Blt true; stock_score_order_if Bgt false; Sreturn (Some stock_score_order_tie)].
Definition stock_score_order_ast : Method :=
  Build_Method Tbool stock_score_order_class QM [("a", Tuint); ("b", Tuint)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow (Some (UserDefined (Sseq
      (replicate 4 release_assert ++ [stock_score_order_decl "a" "s"; stock_score_order_decl "b" "t"] ++
        stock_score_order_suffix)))).

Lemma stock_score_order_in_tu :
  stock_decision_tu.(symbols) !! stock_score_order_name = Some (Omethod stock_score_order_ast).
Proof. vm_compute. reflexivity. Qed.

(** This is the exact ordered-comparison cascade, including the
    variable-number tie break for equal or unordered scores. *)
Definition stock_score_less (a b : Z) (s t : stock_score_double) : bool :=
  if float_value.ltb s t then true else
  if float_value.gtb s t then false else bool_decide (a > b).

Section ScoreComparator.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_score_stab_address (internal : ptr) :=
    internal ,, @o_field σ (Field stock_internal_class (field_name.Id "stab")).
  Definition stock_score_order_internal_slot (order : ptr) :=
    order ,, @o_field σ (Field stock_score_order_class (field_name.Id "internal")).
  Definition stock_score_stabR (order internal buffer : ptr) qo qi qs qb qptr : mpred :=
    (order |-> structR stock_score_order_class qo$m **
     stock_score_order_internal_slot order |-> primR (Tptr (Tnamed stock_internal_class)) qptr$m (Vptr internal) **
     internal |-> structR stock_internal_class qi$m **
     stock_score_stab_address internal |-> indexed_bufferR stock_score_storage_class Tdouble "__begin_" qs qb buffer)%I.
  Definition stock_score_double_cell (score : stock_score_double) : Rep := primR Tdouble 1$m (stock_score_val score).

  Local Lemma wp_stock_score_local ρ ty name (pa : ptr) q value K :
    ty = Tuint \/ ty = Tdouble -> _local ρ name = pa ->
    let A := (pa |-> primR ty q$m value)%I in
    A ** (A -* K value FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ (stock_score_read_local ty name) K.
  Proof.
    intros [Hty | Hty] Hlocal; subst ty; cbn zeta.
    all: iIntros "[HA HK]"; unfold stock_score_read_local; iApply wp_operand_cast_l2r_prim.
    all: iApply wp_glval_lval; [reflexivity|].
    all: iApply wp_lval_var; rewrite Hlocal; cbn [read_decl erase_qualifiers].
    all: iDestruct (observe (reference_to _ pa) with "HA") as "#Href".
    all: iSplitR; [iExact "Href"|]; iExists value; iSplit.
    all: first [iExists (cQp.mk false q); iFrame "HA" | iApply ("HK" with "HA")].
  Qed.

  Local Lemma wp_stock_score_read_index ρ name (pa : ptr) q value K :
    _local ρ name = pa -> 0 <= value <= 4294967295 ->
    let A := (pa |-> primR Tuint q$m (Vint value))%I in
    A ** (A -* K (Vint value) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ (stock_score_read_index name) K.
  Proof.
    intros Hlocal Hvalue. cbn zeta. iIntros "[HA HK]".
    unfold stock_score_read_index. iApply wp_operand_cast_integral.
    iApply (wp_stock_score_local with "[$HA HK]"); [left; reflexivity|exact Hlocal|].
    iIntros "HA". iExists (Vint value). iSplitR.
    - iPureIntro. unfold conv_int. split.
      + rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia.
      + cbn [representation_type]. unfold to_unsigned. f_equal. symmetry. apply Z.mod_small. cbn. lia.
    - iApply ("HK" with "HA").
  Qed.

  Local Lemma wp_stock_score_stab_arrow ρ (order internal buffer : ptr) qo qi qs qb qptr K :
    _this ρ = order ->
    let S := stock_score_stabR order internal buffer qo qi qs qb qptr in
    S ** (S -* K (stock_score_stab_address internal) FreeTemps.id)
    |-- read_arrow stock_decision_tu ρ false stock_score_stab K.
  Proof.
    intros Hthis S. iIntros "((Horder & Hptr & Hint & HV) & HK)".
    cbn [read_arrow]. iApply wp_glval_lval; [reflexivity|].
    unfold stock_score_stab. iApply wp_lval_member; [reflexivity|].
    cbn [read_arrow]. unfold stock_score_order_internal.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_member; [reflexivity|].
    unfold stock_score_order_this.
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_score_order_class order qo false
      with "[$Horder Hptr Hint HV HK]"); [exact Hthis|].
    iIntros "Horder". cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to (Tptr (Tnamed stock_internal_class)) _) with "Hptr") as "#Hptrref".
    iSplitR; [iExact "Hptrref"|]. iExists (Vptr internal). iSplit.
    - iExists (cQp.mk false qptr). iFrame "Hptr".
    - iDestruct (structR_reference_to with "Hint") as "#Hint_ref".
      iSplitR; [iExact "Hint_ref"|]. cbn [read_decl erase_qualifiers].
      iEval (unfold indexed_bufferR; rewrite _at_sep) in "HV".
      iDestruct "HV" as "[Hstruct Hbegin]".
      iDestruct (structR_reference_to with "Hstruct") as "#HV_ref".
      iSplitR; [iExact "HV_ref"|]. iApply ("HK" with "[Horder Hptr Hint Hstruct Hbegin]").
      unfold S, stock_score_stabR, indexed_bufferR. rewrite _at_sep. iFrame.
  Qed.

  Local Lemma wp_stock_score_stab_read ρ (order internal buffer pa : ptr) qo qi qs qb qptr qa qcell
      arg index score K :
    _this ρ = order -> _local ρ arg = pa -> 0 <= index <= 4294967295 ->
    let S := stock_score_stabR order internal buffer qo qi qs qb qptr in
    let Arg := (pa |-> primR Tuint qa$m (Vint index))%I in
    let Cell := (buffer .[ Tdouble ! index ] |-> primR Tdouble qcell$m (stock_score_val score))%I in
    denoteModule stock_decision_tu ** S ** Arg ** Cell **
    (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* S -* Arg -* Cell -* K (stock_score_val score) ft)
    |-- wp_operand stock_decision_tu ρ (stock_score_stab_read arg) K.
  Proof.
    intros Hthis Hlocal Hindex S Arg Cell.
    iIntros "(#Hmod & HS & Harg & Hcell & HK)".
    unfold stock_score_stab_read. iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_operator_call. unfold wp_operator_call.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_mcall. iIntros "_".
    unfold wp_args. cbn. unfold WPE.Mseq.
    iApply (wp_stock_score_stab_arrow with "[$HS Harg Hcell HK]"); [exact Hthis|].
    iIntros "HS".
    iIntros (pre post argument Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post argument; simpl.
    iIntros (pi). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_score_read_index with "[$Harg HS Hcell HK]"); [exact Hlocal|exact Hindex|].
    iIntros "Harg Hidx". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hidx".
    unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_decision_tu stock_score_storage_index_name
      stock_score_storage_index_ast stock_score_storage_class (Tref Tdouble) [Tulong]
      [stock_score_stab_address internal; pi] with "[$Hmod HS Harg Hidx Hcell HK]");
      [exact stock_score_storage_index_in_tu|reflexivity|eexists; reflexivity|].
    iDestruct "HS" as "(Horder & Hptr & Hint & HV)".
    iDestruct (observe (reference_to Tdouble (buffer .[ Tdouble ! index ])) with "Hcell") as "#Hslot".
    unfold stock_score_storage_index_ast.
    iApply (wp_indexed_buffer_method with "[$HV $Hidx $Hslot Horder Hptr Hint Harg Hcell HK]"); [reflexivity|].
    iIntros (rp) "HV Hidx Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_decision_tu
        (zip_with (fun '(ty, _) p => (ty, p)) [(Tulong, stock_score_read_index arg)] [pi])) =
      (FreeTemps.delete None Tulong pi >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    rewrite destroy_val_unfold /=. iApply anyR_wp_destroy_prim_val; [done|].
    iEval (rewrite primR_anyR) in "Hidx". iSplitL "Hidx"; [iExact "Hidx"|].
    iApply interp_intro_id. iExists (buffer .[ Tdouble ! index ]). iFrame "Hret".
    iExists (stock_score_val score). iSplit.
    - iExists (cQp.mk false qcell). iFrame "Hcell".
    - iApply ("HK" with "[] [Horder Hptr Hint HV] Harg Hcell").
      + iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
      + unfold S, stock_score_stabR. iFrame.
  Qed.

  Local Lemma stock_score_double_at (buffer : ptr) scores index score :
    scores !! index = Some score ->
    let Cell := (buffer .[ Tdouble ! Z.of_nat index ] |-> stock_score_double_cell score)%I in
    buffer |-> arrayR Tdouble stock_score_double_cell scores |--
    Cell ** (Cell -* buffer |-> arrayR Tdouble stock_score_double_cell scores).
  Proof.
    intros Hlookup Cell.
    assert (Hlen : length (take index scores) = index).
    { rewrite firstn_length. apply Nat.min_l. eapply lookup_lt_Some in Hlookup; lia. }
    pose proof (take_drop_middle _ _ _ Hlookup) as Hsplit.
    rewrite -Hsplit arrayR_app !_at_sep !_at_offsetR Hlen arrayR_cons !_at_sep.
    iIntros "(Hprefix & Htype & Hcell & Htail)". unfold Cell. iFrame "Hcell".
    iIntros "Hcell". iFrame.
  Qed.

  Local Lemma wp_stock_score_stab_lookup ρ (order internal buffer pa : ptr) qo qi qs qb qptr qa
      arg (index : Z) scores score K :
    _this ρ = order -> _local ρ arg = pa -> 0 <= index <= 4294967295 ->
    scores !! Z.to_nat index = Some score ->
    let S := stock_score_stabR order internal buffer qo qi qs qb qptr in
    let Arg := (pa |-> primR Tuint qa$m (Vint index))%I in
    let Scores := (buffer |-> arrayR Tdouble stock_score_double_cell scores)%I in
    denoteModule stock_decision_tu ** S ** Arg ** Scores **
    (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* S -* Arg -* Scores -* K (stock_score_val score) ft)
    |-- wp_operand stock_decision_tu ρ (stock_score_stab_read arg) K.
  Proof.
    intros Hthis Hlocal Hindex Hlookup S Arg Scores.
    iIntros "(#Hmod & HS & Harg & Hscores & HK)".
    iDestruct (stock_score_double_at with "Hscores") as "[Hcell Hbuild]"; [exact Hlookup|].
    iEval (cbn zeta; rewrite Z2Nat.id; [|lia]) in "Hcell".
    iEval (cbn zeta; rewrite Z2Nat.id; [|lia]) in "Hbuild".
    iApply (wp_stock_score_stab_read with "[$Hmod $HS $Harg $Hcell Hbuild HK]");
      [exact Hthis|exact Hlocal|exact Hindex|].
    iIntros (ft Hft) "HS Harg Hcell". iDestruct ("Hbuild" with "Hcell") as "Hscores".
    iApply ("HK" with "[%] HS Harg Hscores"). exact Hft.
  Qed.

  Local Lemma wp_stock_score_binary_locals ρ ty op arg_a arg_b (pa pb : ptr) qa qb a b result K :
    ty = Tuint \/ ty = Tdouble ->
    _local ρ arg_a = pa -> _local ρ arg_b = pb ->
    (exists oper, to_operator op = Some oper /\
      evaluation_order.order_of (language_version stock_decision_tu) oper = evaluation_order.nd) ->
    eval_binop_pure stock_decision_tu op ty ty Tbool a b (Vbool result) ->
    let A := (pa |-> primR ty qa$m a)%I in
    let B := (pb |-> primR ty qb$m b)%I in
    A ** B ** (A -* B -* K (Vbool result) (1 >*> 1)%free)
    |-- wp_operand stock_decision_tu ρ
      (Ebinop op (stock_score_read_local ty arg_a) (stock_score_read_local ty arg_b) Tbool) K.
  Proof.
    intros [Hty | Hty] Ha Hb (oper & Hoper & Horder) Hop; subst ty; cbn zeta.
    all: iIntros "(HA & HB & HK)".
    all: iApply wp_operand_binop; [exact Hoper|]; rewrite Horder; iApply eval2_intro; iSplit.
    all: first
      [ iApply (wp_stock_score_local with "[$HA HB HK]"); [tauto|exact Ha|];
        iIntros "HA"; iApply (wp_stock_score_local with "[$HB HA HK]"); [tauto|exact Hb|];
        iIntros "HB"
      | iApply (wp_stock_score_local with "[$HB HA HK]"); [tauto|exact Hb|];
        iIntros "HB"; iApply (wp_stock_score_local with "[$HA HB HK]"); [tauto|exact Ha|];
        iIntros "HA" ].
    all: iExists (Vbool result); iSplitR;
      [iSplitR; [iLeft; iPureIntro; exact Hop|done]|iApply ("HK" with "HA HB")].
  Qed.

  Local Lemma wp_stock_score_return_expr ρ expr result (P : mpred) (K : Kpred) :
    get_return_type ρ = Tbool ->
    (forall K_e, P **
      (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* P -* K_e (Vbool result) ft)
      |-- wp_operand stock_decision_tu ρ expr K_e) ->
    P ** (Forall rp : ptr, P -* rp |-> primR Tbool 1$m (Vbool result) -* K (ReturnVal rp))
    |-- wp stock_decision_tu ρ (Sreturn (Some expr)) K.
  Proof.
    intros Htype Hexpr. iIntros "[HP HK]".
    iApply wp_return. rewrite Htype. iIntros (rp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (Hexpr with "[$HP HK]").
    iIntros (ft Hft) "HP Hret". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hret".
    iApply Hft. iNext. iApply ("HK" with "HP Hret").
  Qed.

  Local Lemma wp_stock_score_test ρ cond test answer (P : mpred) ss (K : Kpred) :
    get_return_type ρ = Tbool ->
    (forall K_e, P **
      (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* P -* K_e (Vbool test) ft)
      |-- wp_operand stock_decision_tu ρ cond K_e) ->
    P ** (P -* if test then
      Forall rp : ptr, rp |-> primR Tbool 1$m (Vbool answer) -* K (ReturnVal rp)
      else wp_block stock_decision_tu ρ ss K)
    |-- wp_block stock_decision_tu ρ
      (Sif None None cond (Sreturn (Some (Ebool answer))) Sskip :: ss) K.
  Proof.
    intros Htype Hcond.
    set (R := (P ** (P -* if test then
      Forall rp : ptr, rp |-> primR Tbool 1$m (Vbool answer) -* K (ReturnVal rp)
      else wp_block stock_decision_tu ρ ss K))%I).
    iApply (wp_block_if stock_decision_tu _ _ _ _ _ _ test R R).
    - intros K_e. iIntros "([HP HR] & HK)".
      iApply (Hcond with "[$HP HR HK]"). iIntros (ft Hft) "HP".
      iApply ("HK" with "[%] [HP HR]"); [exact Hft|]. unfold R. iFrame.
    - intros ->. iIntros "[HP HK]".
      iApply (wp_stock_score_return_expr _ (Ebool answer) answer P with "[$HP HK]"); [exact Htype| |].
      + intros K_e. iIntros "[HP HK]". iApply wp_op_bool.
        iApply ("HK" with "[] HP"). iPureIntro. apply ft_nop_id.
      + iIntros (rp) "HP Hret". iApply ("HK" with "HP Hret").
    - intros ->. iApply wp_skip_seq. iIntros "[HP HK]". iApply ("HK" with "HP").
  Qed.

  Local Lemma wp_stock_score_double_compare ρ (ps pt : ptr) s t (lt : bool) K :
    _local ρ "s" = ps -> _local ρ "t" = pt ->
    let S := (ps |-> stock_score_double_cell s)%I in
    let T := (pt |-> stock_score_double_cell t)%I in
    let result := if lt then float_value.ltb s t else float_value.gtb s t in
    S ** T ** (S -* T -* K (Vbool result) (1 >*> 1)%free)
    |-- wp_operand stock_decision_tu ρ (stock_score_order_compare (if lt then Blt else Bgt)) K.
  Proof.
    intros Hs Ht S T result. unfold stock_score_order_compare, S, T, stock_score_double_cell.
    iApply wp_stock_score_binary_locals.
    - right; reflexivity.
    - exact Hs.
    - exact Ht.
    - destruct lt; eexists; split; reflexivity.
    - destruct lt; unfold result, stock_score_val;
        [apply eval_float_lt|apply eval_float_gt]; constructor.
  Qed.

  Local Lemma wp_stock_score_order_suffix ρ (pa pb ps pt : ptr) qa qb a b s t (K : Kpred) :
    _local ρ "a" = pa -> _local ρ "b" = pb -> _local ρ "s" = ps -> _local ρ "t" = pt ->
    get_return_type ρ = Tbool -> 0 <= a <= 4294967295 -> 0 <= b <= 4294967295 ->
    let A := (pa |-> primR Tuint qa$m (Vint a))%I in
    let B := (pb |-> primR Tuint qb$m (Vint b))%I in
    let S := (ps |-> stock_score_double_cell s)%I in
    let T := (pt |-> stock_score_double_cell t)%I in
    A ** B ** S ** T **
    (Forall rp : ptr, A -* B -* S -* T -*
      rp |-> primR Tbool 1$m (Vbool (stock_score_less a b s t)) -* K (ReturnVal rp))
    |-- wp_block stock_decision_tu ρ stock_score_order_suffix K.
  Proof.
    intros Ha Hb Hs Ht Htype Ha_range Hb_range A B S T.
    set (P := (A ** B ** S ** T)%I).
    unfold stock_score_order_suffix, stock_score_order_if, stock_score_less.
    iIntros "(HA & HB & HS & HT & HK)".
    iApply (wp_stock_score_test _ _ (float_value.ltb s t) true P with "[HA HB HS HT HK]"); [exact Htype| |].
    - intros K_c. iIntros "((HA & HB & HS & HT) & HK)".
      iApply (wp_stock_score_double_compare _ ps pt s t true with "[$HS $HT HA HB HK]");
        [exact Hs|exact Ht|].
      iIntros "HS HT". iApply ("HK" with "[] [HA HB HS HT]").
      + iPureIntro. apply ft_nop_seq; apply ft_nop_id.
      + unfold P. iFrame.
    - iSplitL "HA HB HS HT"; [unfold P; iFrame|].
      iIntros "(HA & HB & HS & HT)". destruct (float_value.ltb s t) eqn:Hbelow.
      + iIntros (rp) "Hret". iApply ("HK" with "HA HB HS HT Hret").
      + iApply (wp_stock_score_test _ _ (float_value.gtb s t) false P with "[HA HB HS HT HK]");
          [exact Htype| |].
        * intros K_c. iIntros "((HA & HB & HS & HT) & HK)".
          iApply (wp_stock_score_double_compare _ ps pt s t false with "[$HS $HT HA HB HK]");
            [exact Hs|exact Ht|].
          iIntros "HS HT". iApply ("HK" with "[] [HA HB HS HT]").
          { iPureIntro. apply ft_nop_seq; apply ft_nop_id. }
          unfold P. iFrame.
        * iSplitL "HA HB HS HT"; [unfold P; iFrame|].
          iIntros "(HA & HB & HS & HT)". destruct (float_value.gtb s t) eqn:Habove.
          { iIntros (rp) "Hret". iApply ("HK" with "HA HB HS HT Hret"). }
          rewrite wp_block_unfold. iModIntro. iNext. iModIntro.
          iApply (wp_stock_score_return_expr _ stock_score_order_tie (bool_decide (a > b)) P
            with "[HA HB HS HT HK]"); [exact Htype| |].
          { intros K_e. iIntros "((HA & HB & HS & HT) & HK)".
            unfold stock_score_order_tie.
            iApply (wp_stock_score_binary_locals _ Tuint _ _ _ pa pb qa qb (Vint a) (Vint b)
              (bool_decide (a > b)) with "[$HA $HB HS HT HK]");
              [left; reflexivity|exact Ha|exact Hb|eexists; split; reflexivity| |].
            - eapply eval_gt; [typeclasses eauto|constructor| |];
                rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=; lia.
            - iIntros "HA HB". iApply ("HK" with "[] [HA HB HS HT]").
              + iPureIntro. apply ft_nop_seq; apply ft_nop_id.
              + unfold P. iFrame. }
          iSplitL "HA HB HS HT"; [unfold P; iFrame|].
          iIntros (rp) "(HA & HB & HS & HT) Hret". simpl.
          iModIntro. iApply ("HK" with "HA HB HS HT Hret").
  Qed.

  Local Lemma wp_stock_score_order_decl ρ (order internal buffer pa : ptr)
      qo qi qs qb qptr qa arg dst index scores score ss K :
    _this ρ = order ->
    (forall cell, _local (Rbind dst cell ρ) arg = pa) ->
    0 <= index <= 4294967295 -> scores !! Z.to_nat index = Some score ->
    let S := stock_score_stabR order internal buffer qo qi qs qb qptr in
    let A := (pa |-> primR Tuint qa$m (Vint index))%I in
    let Scores := (buffer |-> arrayR Tdouble stock_score_double_cell scores)%I in
    denoteModule stock_decision_tu ** S ** A ** Scores **
    (Forall cell : ptr, S -* A -* Scores -* cell |-> stock_score_double_cell score -*
      wp_block stock_decision_tu (Rbind dst cell ρ) ss
        (Kfree stock_decision_tu (1 >*> FreeTemps.delete (Some dst) Tdouble cell)%free K))
    |-- wp_block stock_decision_tu ρ (stock_score_order_decl arg dst :: ss) K.
  Proof.
    intros Hthis Hlocal Hindex Hlookup S A Scores.
    iIntros "(#Hmod & HS & HA & Hscores & HK)".
    rewrite wp_block_unfold /stock_score_order_decl wp_decls_eq /=.
    iModIntro. iNext. iIntros (cell).
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    iApply (wp_stock_score_stab_lookup with "[$Hmod $HS $HA $Hscores HK]");
      [exact Hthis|apply Hlocal|exact Hindex|exact Hlookup|].
    iIntros (ft Hft) "HS HA Hscores Hcell".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hcell".
    iApply Hft. do 2 iModIntro. iNext. iModIntro.
    iApply ("HK" with "HS HA Hscores Hcell").
  Qed.

  (** The exact stock comparison preserves all score storage and both
      variable arguments, including comparisons of a variable with itself. *)
  Theorem wp_stock_score_order (order internal scores_buf pa pb : ptr)
      qo qi qs qbegin qptr qa qb (scores : list stock_score_double) a b s t (Q : ptr -> epred) :
    0 <= a <= 4294967295 -> 0 <= b <= 4294967295 ->
    scores !! Z.to_nat a = Some s -> scores !! Z.to_nat b = Some t ->
    let S := stock_score_stabR order internal scores_buf qo qi qs qbegin qptr in
    let Scores := (scores_buf |-> arrayR Tdouble stock_score_double_cell scores)%I in
    let A := (pa |-> primR Tuint qa$m (Vint a))%I in
    let B := (pb |-> primR Tuint qb$m (Vint b))%I in
    denoteModule stock_decision_tu ** S ** Scores ** A ** B **
    (Forall rp : ptr, S -* Scores -* A -* B -*
      rp |-> primR Tbool 1$m (Vbool (stock_score_less a b s t)) -* Q rp)
    |-- wp_method stock_decision_tu stock_score_order_ast [order; pa; pb] Q.
  Proof.
    intros Ha Hb Hsa Hsb S Scores A B.
    iIntros "(#Hmod & HS & Hscores & HA & HB & HQ)".
    iApply wp_method_intro. unfold stock_score_order_ast. cbn. iNext. iApply wp_seq.
    do 4 iApply wp_stock_release_assert.
    iApply (wp_stock_score_order_decl _ order internal scores_buf pa qo qi qs qbegin qptr qa "a" "s"
      with "[$Hmod $HS $HA $Hscores HB HQ]"); [reflexivity|intros; reflexivity|exact Ha|exact Hsa|].
    iIntros (ps) "HS HA Hscores Hs".
    iApply (wp_stock_score_order_decl _ order internal scores_buf pb qo qi qs qbegin qptr qb "b" "t"
      with "[$Hmod $HS $HB $Hscores HA Hs HQ]"); [reflexivity|intros; reflexivity|exact Hb|exact Hsb|].
    iIntros (pt) "HS HB Hscores Ht".
    iApply (wp_stock_score_order_suffix _ pa pb ps pt qa qb a b s t
      with "[$HA $HB $Hs $Ht HS Hscores HQ]");
      [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|exact Ha|exact Hb|].
    iIntros (rp) "HA HB Hs Ht Hret".
    rewrite /Kfree /Kfree_inner /=. rewrite -!interp_intro_seq -!interp_intro_id -!interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (unfold stock_score_double_cell; rewrite primR_anyR) in "Ht". iFrame "Ht".
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (unfold stock_score_double_cell; rewrite primR_anyR) in "Hs". iFrame "Hs".
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. iApply ("HQ" with "HS Hscores HA HB Hret").
  Qed.
End ScoreComparator.
