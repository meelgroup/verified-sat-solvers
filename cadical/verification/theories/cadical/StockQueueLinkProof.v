From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import logic notations.
From CaDiCaLVerif.ast Require Import cadical_core_cpp.
From CaDiCaLVerif.spec Require Import QueueModel StockQueueOrder.
From CaDiCaLVerif.cadical Require Import BrickTac QueueProof StockQueueSearchProof VarWatchProof.

Open Scope Z_scope.

Local Definition core := cadical_core_cpp.source.
Definition links_reference : type := Tref (Tnamed link_vec_class).
Definition link_reference : type := Tref link_type.
Definition index_function_type : type :=
  Tfunction (@FunctionType type CC_C Ar_Definite link_reference [Tulong]).

Definition stock_vec_object_slot (object index : Expr) : Expr :=
  Eoperator_call OOSubscript (operator_impl.MFunc link_vec_index_name Direct index_function_type)
    [object; index].
Definition stock_vec_slot (index : Expr) : Expr :=
  stock_vec_object_slot (Evar "links" links_reference) index.

Local Definition queue_field (field : ident) : Expr :=
  Emember true (Ethis (Tptr (Tnamed queue_cls))) (field_name.Id field) false Tint.
Local Definition link_field (obj : Expr) (field : ident) : Expr :=
  Emember false obj (field_name.Id field) false Tint.
Local Definition enqueue_idx : Expr := Ecast Cl2r (Evar "idx" Tint).
Local Definition enqueue_last : Expr := Ecast Cl2r (queue_field "last").
Local Definition to_index (index : Expr) : Expr := Ecast (Cintegral Tulong) index.
Local Definition local_link : Expr := Evar "l" link_reference.
Local Definition write_int (left right : Expr) : Stmt := Sexpr (Eassign left right Tint).
Local Definition declare_queue_link : Stmt :=
  Sdecl [Dvar "l" link_reference (Some (stock_vec_slot (to_index enqueue_idx)))].
Definition enqueue_link_test : Expr :=
  Ecast Cint2bool (Ecast Cl2r (Eassign (link_field local_link "prev") enqueue_last Tint)).

Definition queue_enqueue_name : obj_name :=
  "CaDiCaL::Queue::enqueue(CaDiCaL::Vec<CaDiCaL::Link>&, int)"%cpp_name.
Definition queue_enqueue_ast : Method :=
  Build_Method Tvoid queue_cls QM
    [("links", links_reference); ("idx", Tint)]%pstring CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq
      [declare_queue_link;
       Sif None None enqueue_link_test
         (write_int (link_field (stock_vec_slot (to_index enqueue_last)) "next") enqueue_idx)
         (write_int (queue_field "first") enqueue_idx);
       write_int (queue_field "last") enqueue_idx;
       write_int (link_field local_link "next") (Eint 0 Tint)]))).

Lemma queue_enqueue_in_tu :
  core.(symbols) !! queue_enqueue_name = Some (Omethod queue_enqueue_ast).
Proof. vm_compute. reflexivity. Qed.

Definition read_local_link_field (field : ident) : Expr :=
  Ecast Cl2r (link_field local_link field).

Local Definition dequeue_update (neighbour reciprocal anchor : ident) : Stmt :=
  let position := read_local_link_field neighbour in
  let value := read_local_link_field reciprocal in
  Sif None None (Ecast Cint2bool position)
    (write_int (link_field (stock_vec_slot (to_index position)) reciprocal) value)
    (write_int (queue_field anchor) value).

Definition queue_dequeue_name : obj_name :=
  "CaDiCaL::Queue::dequeue(CaDiCaL::Vec<CaDiCaL::Link>&, int)"%cpp_name.
Definition queue_dequeue_ast : Method :=
  Build_Method Tvoid queue_cls QM
    [("links", links_reference); ("idx", Tint)]%pstring CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq
      [declare_queue_link; dequeue_update "prev" "next" "first"; dequeue_update "next" "prev" "last"]))).

Lemma queue_dequeue_in_tu :
  core.(symbols) !! queue_dequeue_name = Some (Omethod queue_dequeue_ast).
Proof. vm_compute. reflexivity. Qed.

Section LinkAccess.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_reference tu ρ name ty slot target q K :
    _local ρ name = slot ->
    slot |-> primR (Tref (Tnamed ty)) q$m (Vref target) **
    (slot |-> primR (Tref (Tnamed ty)) q$m (Vref target) -* K target FreeTemps.id)
    |-- wp_lval tu ρ (Evar name (Tref (Tnamed ty))) K.
  Proof.
    intros Hlocal. iIntros "[Hslot HK]".
    iApply wp_lval_var. rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iExists target. iSplit.
    - iExists (cQp.mk false q). iFrame "Hslot".
    - iApply ("HK" with "Hslot").
  Qed.

  (** Evaluate the stock overloaded subscript for a prepared receiver. *)
  Lemma wp_stock_vec_object_slot tu (Hversion : language_version tu = lang_version.Cpp17)
      (ρ : region) (object expression : Expr) (vec buffer : ptr) qs qf index (Args P : mpred) K :
    type_of object = Tnamed link_vec_class ->
    type_of expression = Tulong ->
    (forall K_obj, Args ** vec |-> link_vec_bufferR qs qf buffer **
      (Args -* vec |-> link_vec_bufferR qs qf buffer -* K_obj vec FreeTemps.id)
      |-- read_arrow tu ρ false object K_obj) ->
    (forall K_e,
       P **
       (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* P -* K_e (Vint index) ft)
       |-- wp_operand tu ρ expression K_e) ->
    denoteModule core ** Args ** vec |-> link_vec_bufferR qs qf buffer **
    reference_to link_type (buffer .[ link_type ! index ]) ** P **
    (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* Args -*
       vec |-> link_vec_bufferR qs qf buffer -*
       P -* K (buffer .[ link_type ! index ]) ft)
    |-- wp_lval tu ρ (stock_vec_object_slot object expression) K.
  Proof.
    intros Hobj_type Htype Hreceiver Hexpr.
    iIntros "(#Hmodule & Hlinks & Hvec & #Hslot & HP & HK)".
    unfold stock_vec_object_slot. iApply wp_lval_operator_call.
    unfold wp_operator_call. rewrite Hversion. iIntros "_". unfold wp_mcall. iIntros "_".
    cbn [index_function_type].
    unfold wp_args. cbn.
    unfold WPE.Mseq.
    iApply (Hreceiver with "[$Hlinks $Hvec HP HK]").
    iIntros "Hlinks Hvec".
    iIntros (pre post argument Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst; simpl.
    iIntros (p).
    iApply wp_initialize_intro_val; [unfold can_init; now rewrite Htype|reflexivity|].
    cbn [qual_norm].
    iApply (Hexpr with "[$HP Hlinks Hvec HK]").
    iIntros (ft Hft) "HP Harg".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
    unfold dispatch. rewrite Hobj_type. iNext.
    iApply (wp_call_link_vec_index with "[$Hmodule $Hvec $Harg $Hslot Hlinks HP HK]").
    iIntros (r) "Hvec Harg Hres".
    assert (Hdestroy :
      FreeTemps.seqs_rev
        (early_destroy tu
          (zip_with (fun '(ty, _) address => (ty, address)) [(Tulong, expression)] [p])) =
      (FreeTemps.delete None Tulong p >*> FreeTemps.id)%free) by reflexivity.
    change (p :: drop 0 [] : list ptr) with [p].
    rewrite Hdestroy. iApply interp_intro_seq. iApply interp_intro_delete.
    rewrite destroy_val_unfold /=. iApply anyR_wp_destroy_prim_val; [done|].
    iEval (rewrite primR_anyR) in "Harg". iFrame "Harg".
    iApply interp_intro_id.
    iExists (buffer .[ link_type ! index ]). iFrame "Hres".
    iApply ("HK" with "[] Hlinks Hvec HP").
    iPureIntro. repeat apply ft_nop_seq; first [exact Hft|apply ft_nop_id].
  Qed.


  Lemma wp_stock_vec_slot_in tu (Hversion : language_version tu = lang_version.Cpp17)
      ρ expression links vec buffer q qs qf index (P : mpred) K :
    _local ρ "links" = links ->
    type_of expression = Tulong ->
    (forall K_e,
       P **
       (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* P -* K_e (Vint index) ft)
       |-- wp_operand tu ρ expression K_e) ->
    denoteModule core **
    links |-> primR links_reference q$m (Vref vec) **
    vec |-> link_vec_bufferR qs qf buffer **
    reference_to link_type (buffer .[ link_type ! index ]) **
    P **
    (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -*
       links |-> primR links_reference q$m (Vref vec) -*
       vec |-> link_vec_bufferR qs qf buffer -*
       P -* K (buffer .[ link_type ! index ]) ft)
    |-- wp_lval tu ρ (stock_vec_slot expression) K.
  Proof.
    intros Hlocal Htype Hexpr.
    apply wp_stock_vec_object_slot; [exact Hversion|reflexivity|exact Htype| |exact Hexpr].
    intros K_obj. iIntros "(Hlinks & Hvec & HK)".
    cbn [read_arrow]. iApply (wp_stock_reference with "[$Hlinks Hvec HK]"); [exact Hlocal|].
    iIntros "Hlinks". iApply ("HK" with "Hlinks Hvec").
  Qed.

  Definition wp_stock_vec_slot := wp_stock_vec_slot_in core eq_refl.

  Lemma wp_stock_positive_index_cast tu ρ expression index (P : mpred) K :
    type_of expression = Tint ->
    0 <= index ->
    int_bound index ->
    (forall K_e,
      P ** (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* P -* K_e (Vint index) ft)
      |-- wp_operand tu ρ expression K_e) ->
    P ** (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* P -* K (Vint index) ft)
    |-- wp_operand tu ρ (to_index expression) K.
  Proof.
    intros Hexpr Hnonnegative Hbound Hwp. iIntros "[HP HK]".
    unfold to_index. iApply wp_operand_cast_integral.
    iApply (Hwp with "[$HP HK]"). iIntros (ft Hft) "HP".
    iExists (Vint index). iSplitR.
    - iPureIntro. rewrite Hexpr. unfold conv_int. split.
      + now apply int_bound_has_type.
      + cbn [representation_type]. unfold to_unsigned.
        f_equal. symmetry. apply Z.mod_small. unfold int_bound in Hbound. cbn. lia.
    - iApply ("HK" with "[] HP"). iPureIntro. exact Hft.
  Qed.

  Local Definition wp_positive_index_cast := wp_stock_positive_index_cast core.

  Local Lemma wp_enqueue_index ρ pi index K :
    _local ρ "idx" = pi ->
    pi |-> primR Tint 1$m (Vint index) **
    (Forall ft : FreeTemps.t, [| ft_nop core ft |] -*
      pi |-> primR Tint 1$m (Vint index) -* K (Vint index) ft)
    |-- wp_operand core ρ enqueue_idx K.
  Proof.
    intros Hidx. iIntros "[Hi HK]". unfold enqueue_idx.
    iApply (wp_op_local_int with "[$Hi HK]"); [exact Hidx|].
    iIntros "Hi". iApply ("HK" with "[] Hi"). iPureIntro. apply ft_nop_id.
  Qed.

  Local Lemma wp_enqueue_declare_link ρ (links vec buffer pi : ptr) qs qf index ss K :
    _local ρ "links" = links ->
    _local ρ "idx" = pi ->
    0 <= index ->
    int_bound index ->
    let address := buffer .[ link_type ! index ] in
    denoteModule core **
    links |-> primR links_reference 1$m (Vref vec) **
    vec |-> link_vec_bufferR qs qf buffer **
    pi |-> primR Tint 1$m (Vint index) **
    reference_to link_type address **
    (Forall slot : ptr,
      links |-> primR links_reference 1$m (Vref vec) -*
      vec |-> link_vec_bufferR qs qf buffer -*
      pi |-> primR Tint 1$m (Vint index) -*
      slot |-> primR link_reference 1$m (Vref address) -*
      wp_block core (Rbind "l" slot ρ) ss
        (Kfree core (FreeTemps.id >*> FreeTemps.delete (Some "l"%pstring) link_reference slot)%free K))
    |-- wp_block core ρ
      (Sdecl [Dvar "l" link_reference (Some (stock_vec_slot (to_index enqueue_idx)))] :: ss) K.
  Proof.
    intros Hlinks Hidx Hpos Hbound. cbn zeta.
    iIntros "(#Hmod & Hlinks & Hvec & Hi & #Href & HK)".
    rewrite wp_block_unfold. rewrite wp_decls_eq /=.
    iModIntro. iNext. iIntros (slot).
    cbn [qual_norm]. iApply wp_initialize_unqualified_intro.
    iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_vec_slot _ _ links vec buffer 1 qs qf index
      (pi |-> primR Tint 1$m (Vint index))%I
      with "[$Hmod $Hlinks $Hvec $Href $Hi HK]");
      [exact Hlinks|reflexivity| |].
    - intros K_e. apply wp_positive_index_cast; [reflexivity|exact Hpos|exact Hbound|].
      intros. now apply wp_enqueue_index.
    - iIntros (ft Hft) "Hlinks Hvec Hi Hslot".
      iApply Hft. do 2 iModIntro. iNext. iModIntro.
      iApply ("HK" with "Hlinks Hvec Hi Hslot").
  Qed.
End LinkAccess.

Section LinkWrites.
  Context `{Σ : cpp_logic} {σ : genv}.
  Local Abbreviation field_at := (@o_field σ).

  Local Lemma wp_enqueue_link_write ρ obj field link old value rhs (Pobj P : mpred) K :
    let address := link ,, field_at (Field link_class (field_name.Id field)) in
    arrow_aggregate_type false (decltype_of_expr obj) = Some (Lvalue, QM, link_class) ->
    valcat_of obj = Lvalue ->
    (forall K_obj,
      Pobj ** (Forall ft : FreeTemps.t, [| ft_nop core ft |] -* Pobj -* K_obj link ft)
      |-- wp_lval core ρ obj K_obj) ->
    (forall K_e,
      P ** (Forall ft : FreeTemps.t, [| ft_nop core ft |] -* P -* K_e (Vint value) ft)
      |-- wp_operand core ρ rhs K_e) ->
    Pobj **
    link |-> structR link_class 1$m **
    address |-> primR Tint 1$m (Vint old) **
    P **
    (Forall ft : FreeTemps.t,
      [| ft_nop core ft |] -*
      Pobj -*
      link |-> structR link_class 1$m -*
      address |-> primR Tint 1$m (Vint value) -*
      P -* K address ft)
    |-- wp_lval core ρ (Eassign (link_field obj field) rhs Tint) K.
  Proof.
    cbn zeta. intros Htype Hvalcat Hobj Hrhs. iIntros "(Hl & Hlink & Hfield & HP & HK)".
    iApply wp_lval_assign.
    assert (Hversion : language_version core = lang_version.Cpp17) by reflexivity.
    rewrite Hversion /=. unfold WPE.Mseq.
    iApply (Hrhs with "[$HP Hl Hlink Hfield HK]").
    iIntros (ft Hft) "HP". unfold link_field.
    iApply wp_lval_member; [exact Htype|]. cbn [read_arrow].
    iApply wp_glval_lval; [exact Hvalcat|].
    iApply (Hobj with "[$Hl Hlink Hfield HP HK]").
    iIntros (ft_left Hft_left) "Hl". cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tint
      (link ,, field_at (Field link_class (field_name.Id field)))) with "Hfield") as "#Href".
    iSplitR; [iExact "Href"|].
    iEval (rewrite primR_anyR) in "Hfield". iFrame "Hfield".
    iIntros "Hfield". iDestruct (tptstoR_primR_int with "Hfield") as "Hfield".
    iApply ("HK" with "[] Hl Hlink Hfield HP").
    iPureIntro. apply ft_nop_seq; assumption.
  Qed.

  Local Lemma wp_local_link_reference ρ slot link K :
    _local ρ "l" = slot ->
    slot |-> primR link_reference 1$m (Vref link) **
    (Forall ft : FreeTemps.t, [| ft_nop core ft |] -*
       slot |-> primR link_reference 1$m (Vref link) -* K link ft)
    |-- wp_lval core ρ local_link K.
  Proof.
    intros Hlocal. iIntros "[Hl HK]".
    unfold local_link, link_reference, link_type.
    iApply (wp_stock_reference with "[$Hl HK]"); [exact Hlocal|].
    iIntros "Hl". iApply ("HK" with "[] Hl"). iPureIntro. apply ft_nop_id.
  Qed.

  Lemma wp_read_local_link_field ρ field slot link qf value K :
    _local ρ "l" = slot ->
    let address := link ,, field_at (Field link_class (field_name.Id field)) in
    slot |-> primR link_reference 1$m (Vref link) **
    address |-> primR Tint qf$m (Vint value) **
    (slot |-> primR link_reference 1$m (Vref link) -*
     address |-> primR Tint qf$m (Vint value) -* K (Vint value) FreeTemps.id)
    |-- wp_operand core ρ (read_local_link_field field) K.
  Proof.
    intros Hlocal. cbn zeta. iIntros "(Hl & Hfield & HK)".
    unfold read_local_link_field, link_field.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_member; [reflexivity|]. cbn [read_arrow].
    unfold local_link, link_reference, link_type.
    iApply (wp_stock_reference with "[$Hl Hfield HK]"); [exact Hlocal|].
    iIntros "Hl". cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tint
      (link ,, field_at (Field link_class (field_name.Id field)))) with "Hfield") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vint value). iSplit.
    - iExists (cQp.mk false qf). iFrame "Hfield".
    - iApply ("HK" with "Hl Hfield").
  Qed.

  Lemma wp_enqueue_link_test ρ queue slot link last prev K :
    _this ρ = queue ->
    _local ρ "l" = slot ->
    queue |-> structR queue_cls 1$m **
    queue ,, field_at (Field queue_cls (field_name.Id "last")) |-> primR Tint 1$m (Vint last) **
    slot |-> primR link_reference 1$m (Vref link) **
    link |-> structR link_class 1$m **
    link ,, field_at (Field link_class (field_name.Id "prev")) |-> primR Tint 1$m (Vint prev) **
    (Forall ft : FreeTemps.t,
      [| ft_nop core ft |] -*
      queue |-> structR queue_cls 1$m -*
      queue ,, field_at (Field queue_cls (field_name.Id "last")) |-> primR Tint 1$m (Vint last) -*
      slot |-> primR link_reference 1$m (Vref link) -*
      link |-> structR link_class 1$m -*
      link ,, field_at (Field link_class (field_name.Id "prev")) |-> primR Tint 1$m (Vint last) -*
      K (Vbool (bool_decide (last <> 0))) ft)
    |-- wp_operand core ρ enqueue_link_test K.
  Proof.
    intros Hthis Hlocal. iIntros "(Hq & Hlast & Hl & Hlink & Hprev & HK)".
    unfold enqueue_link_test. iApply wp_operand_cast_int2bool.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply (wp_enqueue_link_write ρ local_link "prev" link prev last enqueue_last
      (slot |-> primR link_reference 1$m (Vref link))%I
      (queue |-> structR queue_cls 1$m **
       queue ,, field_at (Field queue_cls (field_name.Id "last")) |-> primR Tint 1$m (Vint last))%I
      with "[$Hl $Hlink $Hprev $Hq $Hlast HK]"); [reflexivity|reflexivity| | |].
    - intros K_obj. now apply wp_local_link_reference.
    - intros K_e. iIntros "((Hq & Hlast) & HR)".
      iApply (wp_op_field_int _ _ queue_cls "last" false with "[$Hq $Hlast HR]"); [exact Hthis|].
      iIntros "Hlast Hq". iApply ("HR" with "[] [$Hq $Hlast]").
      iPureIntro. apply ft_nop_id.
    - iIntros (ft Hft) "Hl Hlink Hprev [Hq Hlast]".
      iExists (Vint last). iSplit.
      + iExists (cQp.mk false 1). iFrame "Hprev".
      + iApply ("HK" with "[] Hq Hlast Hl Hlink Hprev"). iPureIntro. exact Hft.
  Qed.

  Local Definition tail_slot := stock_vec_slot (to_index enqueue_last).
  Definition enqueue_tail_lhs := Eassign (link_field tail_slot "next") enqueue_idx Tint.
  Definition enqueue_close_link := Eassign (link_field local_link "next") (Eint 0 Tint) Tint.

  Definition tail_accessR (queue links vec buffer : ptr) (qs qf : Qp) (last : Z) : mpred :=
    denoteModule core **
    links |-> primR links_reference 1$m (Vref vec) **
    vec |-> link_vec_bufferR qs qf buffer **
    queue |-> structR queue_cls 1$m **
    queue ,, field_at (Field queue_cls (field_name.Id "last")) |-> primR Tint 1$m (Vint last) **
    reference_to link_type (buffer .[ link_type ! last ]).

  Lemma wp_enqueue_tail_next ρ (queue links vec buffer pi : ptr) qs qf last index old_next K :
    _this ρ = queue ->
    _local ρ "links" = links ->
    _local ρ "idx" = pi ->
    int_bound last ->
    0 <= last ->
    let tail := buffer .[ link_type ! last ] in
    let next := tail ,, field_at (Field link_class (field_name.Id "next")) in
    tail_accessR queue links vec buffer qs qf last **
    tail |-> structR link_class 1$m **
    next |-> primR Tint 1$m (Vint old_next) **
    pi |-> primR Tint 1$m (Vint index) **
    (Forall ft : FreeTemps.t, [| ft_nop core ft |] -*
      tail_accessR queue links vec buffer qs qf last -*
      tail |-> structR link_class 1$m -*
      next |-> primR Tint 1$m (Vint index) -*
      pi |-> primR Tint 1$m (Vint index) -* K next ft)
    |-- wp_lval core ρ enqueue_tail_lhs K.
  Proof.
    intros Hthis Hlinks Hidx Hlast Hpos. cbn zeta.
    iIntros "(Haccess & Htail & Hnext & Hi & HK)".
    unfold enqueue_tail_lhs.
    iApply (wp_enqueue_link_write _ _ _ _ _ _ _
      (tail_accessR queue links vec buffer qs qf last)
      (pi |-> primR Tint 1$m (Vint index))%I with "[$Haccess $Htail $Hnext $Hi $HK]");
      [reflexivity|reflexivity| |now intros; apply wp_enqueue_index].
    - intros K_obj. unfold tail_accessR.
      iIntros "((#Hmod & Hlinks & Hvec & Hq & Hlast & #Hslot) & HK)".
      unfold tail_slot.
      iApply (wp_stock_vec_slot _ _ links vec buffer 1 qs qf last
        (queue |-> structR queue_cls 1$m **
         queue ,, field_at (Field queue_cls (field_name.Id "last")) |-> primR Tint 1$m (Vint last))%I
        with "[$Hmod $Hlinks $Hvec $Hslot $Hq $Hlast HK]");
        [exact Hlinks|reflexivity| |].
      + intros K_e. apply wp_positive_index_cast; [reflexivity|exact Hpos|exact Hlast|].
        intros K_i. iIntros "((Hq & Hlast) & HK)".
        iApply (wp_op_field_int _ _ queue_cls "last" false with "[$Hq $Hlast HK]"); [exact Hthis|].
        iIntros "Hlast Hq". iApply ("HK" with "[] [$Hq $Hlast]").
        iPureIntro. apply ft_nop_id.
      + iIntros (ft Hft) "Hlinks Hvec [Hq Hlast]".
        iApply ("HK" with "[] [Hlinks Hvec Hq Hlast]"). { iPureIntro. exact Hft. }
        iFrame "#∗".
  Qed.

  Lemma wp_enqueue_close_link ρ slot link old_next K :
    _local ρ "l" = slot ->
    let next := link ,, field_at (Field link_class (field_name.Id "next")) in
    slot |-> primR link_reference 1$m (Vref link) **
    link |-> structR link_class 1$m **
    next |-> primR Tint 1$m (Vint old_next) **
    (Forall ft : FreeTemps.t, [| ft_nop core ft |] -*
      slot |-> primR link_reference 1$m (Vref link) -*
      link |-> structR link_class 1$m -*
      next |-> primR Tint 1$m (Vint 0) -* K next ft)
    |-- wp_lval core ρ enqueue_close_link K.
  Proof.
    intros Hlink. cbn zeta. iIntros "(Hl & Hlink & Hnext & HK)".
    unfold enqueue_close_link.
    iApply (wp_enqueue_link_write _ _ _ _ _ _ _
      (slot |-> primR link_reference 1$m (Vref link))%I emp%I with "[$Hl $Hlink $Hnext HK]");
      [reflexivity|reflexivity|now intros; apply wp_local_link_reference| |].
    - intros K_e. iIntros "[_ HK]".
      iApply wp_op_int; [exact int_bound_0|].
      iApply ("HK" with "[] []"); [iPureIntro; apply ft_nop_id|done].
    - iSplitR "HK"; [done|].
      iIntros (ft Hft) "Hl Hlink Hnext _".
      iApply ("HK" with "[] Hl Hlink Hnext"). iPureIntro. exact Hft.
  Qed.

  Local Lemma wp_enqueue_anchor ρ member (queue pi : ptr) old index K :
    _this ρ = queue ->
    _local ρ "idx" = pi ->
    let anchor := queue ,, field_at (Field queue_cls (field_name.Id member)) in
    queue |-> structR queue_cls 1$m **
    anchor |-> primR Tint 1$m (Vint old) **
    pi |-> primR Tint 1$m (Vint index) **
    (Forall ft : FreeTemps.t, [| ft_nop core ft |] -*
      queue |-> structR queue_cls 1$m -*
      anchor |-> primR Tint 1$m (Vint index) -*
      pi |-> primR Tint 1$m (Vint index) -* K anchor ft)
    |-- wp_lval core ρ (Eassign (queue_field member) enqueue_idx Tint) K.
  Proof.
    intros Hthis Hidx. cbn zeta. iIntros "(Hq & Hanchor & Hi & HK)".
    iApply wp_lval_assign.
    assert (Hversion : language_version core = lang_version.Cpp17) by reflexivity.
    rewrite Hversion /=. unfold WPE.Mseq.
    iApply (wp_enqueue_index with "[$Hi Hq Hanchor HK]"); [exact Hidx|].
    iIntros (ft Hft) "Hi". unfold queue_field.
    iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow _ _ queue_cls queue 1 false with "[$Hq Hi Hanchor HK]");
      [exact Hthis|].
    iIntros "Hq". cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tint
      (queue ,, field_at (Field queue_cls (field_name.Id member)))) with "Hanchor") as "#Href".
    iSplitR; [iExact "Href"|].
    iEval (rewrite primR_anyR) in "Hanchor". iFrame "Hanchor".
    iIntros "Hanchor". iDestruct (tptstoR_primR_int with "Hanchor") as "Hanchor".
    iApply ("HK" with "[] Hq Hanchor Hi"). iPureIntro. apply ft_nop_seq; first [exact Hft | apply ft_nop_id].
  Qed.

  Local Lemma wp_enqueue_expression ρ e (K : Kpred) (P P' : mpred) target :
    valcat_of e = Lvalue ->
    is_bf_glvalue e = false ->
    (forall K_e, P ** (Forall ft : FreeTemps.t, [| ft_nop core ft |] -* P' -* K_e target ft)
     |-- wp_lval core ρ e K_e) ->
    P ** (P' -* K Normal) |-- wp core ρ (Sexpr e) K.
  Proof.
    intros Hval Hbit Hexpr. iIntros "[HP HK]". iApply wp_expr. iNext.
    unfold wp_discard. rewrite Hval Hbit. iApply (Hexpr with "[$HP HK]").
    iIntros (ft Hft) "HP". iApply Hft. iApply ("HK" with "HP").
  Qed.

  Local Lemma wp_enqueue_expression_block ρ e ss (K : Kpred) (P P' : mpred) target :
    valcat_of e = Lvalue ->
    is_bf_glvalue e = false ->
    (forall K_e, P ** (Forall ft : FreeTemps.t, [| ft_nop core ft |] -* P' -* K_e target ft)
     |-- wp_lval core ρ e K_e) ->
    P ** (P' -* wp_block core ρ ss K) |-- wp_block core ρ (Sexpr e :: ss) K.
  Proof.
    intros Hval Hbit Hexpr. iIntros "[HP HK]".
    rewrite (wp_block_unfold core ρ (Sexpr e :: ss) K).
    iModIntro. iNext. iModIntro.
    iApply (wp_enqueue_expression _ _ _ _ _ target Hval Hbit Hexpr with "[$HP HK]").
    iIntros "HP". cbn [Kseq Kseq_inner].
    iApply wp_block_fupd_mono. iApply ("HK" with "HP").
  Qed.

  Local Definition enqueue_testR (queue slot link : ptr) (last previous : Z) : mpred :=
    queue |-> structR queue_cls 1$m **
    queue ,, field_at (Field queue_cls (field_name.Id "last")) |-> primR Tint 1$m (Vint last) **
    slot |-> primR link_reference 1$m (Vref link) **
    link |-> structR link_class 1$m **
    link ,, field_at (Field link_class (field_name.Id "prev")) |-> primR Tint 1$m (Vint previous).

  Local Lemma wp_enqueue_if ρ queue slot link last previous ss K :
    _this ρ = queue ->
    _local ρ "l" = slot ->
    let nonempty := Sexpr enqueue_tail_lhs in
    let empty := write_int (queue_field "first") enqueue_idx in
    enqueue_testR queue slot link last previous **
    (enqueue_testR queue slot link last last -*
      wp core ρ (if bool_decide (last <> 0) then nonempty else empty)
        (Kseq (wp_block core ρ ss) K))
    |-- wp_block core ρ (Sif None None enqueue_link_test nonempty empty :: ss) K.
  Proof.
    intros Hthis Hlocal. cbn zeta.
    set (C := fun previous => enqueue_testR queue slot link last previous).
    set (branch := (if bool_decide (last <> 0) then Sexpr enqueue_tail_lhs
                    else write_int (queue_field "first") enqueue_idx)).
    set (R := (C last -* wp core ρ branch (Kseq (wp_block core ρ ss) K))%I).
    iApply (wp_block_if core ρ _ _ _ ss K (bool_decide (last <> 0))
      (C previous ** R)%I (C last ** R)%I).
    - intros K_c. iIntros "[[HC HR] HK]".
      iDestruct "HC" as "(Hq & Hlast & Hl & Hlink & Hprev)".
      iApply (wp_enqueue_link_test with "[$Hq $Hlast $Hl $Hlink $Hprev HR HK]");
        [exact Hthis|exact Hlocal|].
      iIntros (ft Hft) "Hq Hlast Hl Hlink Hprev".
      iApply ("HK" with "[] [Hq Hlast Hl Hlink Hprev HR]").
      + iPureIntro. exact Hft.
      + unfold C, enqueue_testR. iFrame.
    - intros Htrue. unfold R, branch. rewrite Htrue.
      iIntros "[HC HK]". iApply ("HK" with "HC").
    - intros Hfalse. unfold R, branch. rewrite Hfalse.
      iIntros "[HC HK]". iApply ("HK" with "HC").
  Qed.

  Definition queue_linkR (s : QueueModel.LinkState) : Rep :=
    structR link_class 1$m **
    field_at (Field link_class (field_name.Id "prev")) |-> primR Tint 1$m (Vint (QueueModel.lk_prev s)) **
    field_at (Field link_class (field_name.Id "next")) |-> primR Tint 1$m (Vint (QueueModel.lk_next s)).

  Definition enqueue_tailR (buffer : ptr) (last next : Z) : mpred :=
    if Z.eqb last 0 then emp%I else
    buffer .[ link_type ! last ] |-> structR link_class 1$m **
    (buffer .[ link_type ! last ]) ,, field_at (Field link_class (field_name.Id "next")) |->
      primR Tint 1$m (Vint next).

  Definition enqueue_argsR (links vec buffer pi : ptr) (qs qf : Qp) (index : Z) : mpred :=
    links |-> primR links_reference 1$m (Vref vec) **
    vec |-> link_vec_bufferR qs qf buffer **
    pi |-> primR Tint 1$m (Vint index).

  Local Lemma free_enqueue_reference (slot target : ptr) (K : Kpred) :
    slot |-> primR link_reference 1$m (Vref target) **
    K Normal |-- Kfree core
      (FreeTemps.id >*> FreeTemps.delete (Some "l"%pstring) link_reference slot)%free K Normal.
  Proof.
    iIntros "[Hslot HK]". simpl.
    rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete.
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (rewrite primR_anyR) in "Hslot". iFrame.
  Qed.

  Theorem wp_stock_queue_enqueue (queue links vec buffer pi : ptr) (qs qf : Qp)
      (state : QueueModel.QueueState) (link : QueueModel.LinkState) (index old_tail_next : Z)
      (Q : ptr -> epred) :
    0 <= index -> int_bound index ->
    0 <= QueueModel.q_last state -> int_bound (QueueModel.q_last state) ->
    queue |-> cadical_queueR 1 state **
    buffer .[ link_type ! index ] |-> queue_linkR link **
    enqueue_tailR buffer (QueueModel.q_last state) old_tail_next **
    enqueue_argsR links vec buffer pi qs qf index **
    (Forall rp : ptr,
      queue |-> cadical_queueR 1 (QueueModel.enqueue_queue state index) -*
      buffer .[ link_type ! index ] |-> queue_linkR (QueueModel.mkLink (QueueModel.q_last state) 0) -*
      enqueue_tailR buffer (QueueModel.q_last state) index -*
      enqueue_argsR links vec buffer pi qs qf index -*
      rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method core queue_enqueue_ast [queue; links; pi] Q.
  Proof.
    intros Hindex Hibound Hlast Hlastbound.
    iIntros "(Hqueue & Hlink & Htail & (Hlinks & Hvec & Hi) & HQ)".
    iApply wp_method_intro. unfold queue_enqueue_ast. cbn. iNext.
    iApply wp_models. iIntros "#Hmod". iApply wp_seq.
    iApply (wp_block_frame with "[] [Hqueue Hlink Htail Hlinks Hvec Hi HQ]").
    { iIntros (rt). iApply Kmeth_to_Kcleanup. }
    iDestruct "Hlink" as "[Hlink Hfields]".
    iDestruct (structR_reference_to with "Hlink") as "#Haddress".
    iApply (wp_enqueue_declare_link with "[$Hmod $Hlinks $Hvec $Hi $Haddress Hqueue Hlink Hfields Htail HQ]");
      [reflexivity|reflexivity|exact Hindex|exact Hibound|].
    iIntros (slot) "Hlinks Hvec Hi Hl".
    iEval (unfold cadical_queueR; rewrite !_at_sep !_at_offsetR) in "Hqueue".
    iDestruct "Hqueue" as "(Hfirst & Hlast & Hcache & Hstamp & Hq)".
    iEval (rewrite !_at_sep !_at_offsetR) in "Hfields".
    iDestruct "Hfields" as "[Hprev Hnext]".
    set (last := QueueModel.q_last state).
    set (address := (buffer .[ link_type ! index ]) : ptr).
    iApply (wp_enqueue_if _ queue slot address last (QueueModel.lk_prev link)
      with "[Hq Hlast Hl Hlink Hprev Hfirst Hcache Hstamp Hnext Htail Hlinks Hvec Hi HQ]");
      [reflexivity|reflexivity|].
    iSplitL "Hq Hlast Hl Hlink Hprev"; [unfold enqueue_testR, last, address; iFrame|].
    iIntros "(Hq & Hlast & Hl & Hlink & Hprev)".
    (* Both branches leave control at the two final writes. *)
    assert (Hfinish : forall ρ (K : Kpred),
      _this ρ = queue -> _local ρ "idx" = pi -> _local ρ "l" = slot ->
      pi |-> primR Tint 1$m (Vint index) **
      queue |-> structR queue_cls 1$m **
      queue ,, field_at (Field queue_cls (field_name.Id "last")) |-> primR Tint 1$m (Vint last) **
      slot |-> primR link_reference 1$m (Vref address) **
      address |-> structR link_class 1$m **
      address ,, field_at (Field link_class (field_name.Id "next")) |->
        primR Tint 1$m (Vint (QueueModel.lk_next link)) **
      (pi |-> primR Tint 1$m (Vint index) -*
       queue |-> structR queue_cls 1$m -*
       queue ,, field_at (Field queue_cls (field_name.Id "last")) |-> primR Tint 1$m (Vint index) -*
       slot |-> primR link_reference 1$m (Vref address) -*
       address |-> structR link_class 1$m -*
       address ,, field_at (Field link_class (field_name.Id "next")) |-> primR Tint 1$m (Vint 0) -*
       K Normal)
      |-- wp_block core ρ [write_int (queue_field "last") enqueue_idx; Sexpr enqueue_close_link] K).
    { intros ρ K Hr Hpi Hslot.
      iIntros "(Hi & Hq & Hlast & Hl & Hlink & Hnext & HK)".
      unfold write_int.
      iApply (wp_enqueue_expression_block _ _ _ _
        (queue |-> structR queue_cls 1$m **
         queue ,, field_at (Field queue_cls (field_name.Id "last")) |-> primR Tint 1$m (Vint last) **
         pi |-> primR Tint 1$m (Vint index))%I
        (queue |-> structR queue_cls 1$m **
         queue ,, field_at (Field queue_cls (field_name.Id "last")) |-> primR Tint 1$m (Vint index) **
         pi |-> primR Tint 1$m (Vint index))%I
         (queue ,, field_at (Field queue_cls (field_name.Id "last"))));
        [reflexivity|reflexivity| |].
      - intros K_e. iIntros "((Hq & Hlast & Hi) & HK)".
        iApply (wp_enqueue_anchor with "[$Hq $Hlast $Hi HK]"); [exact Hr|exact Hpi|].
        iIntros (ft Hft) "Hq Hlast Hi". iApply ("HK" with "[] [$Hq $Hlast $Hi]").
        iPureIntro. exact Hft.
      - iFrame "Hq Hlast Hi". iIntros "(Hq & Hlast & Hi)".
        iApply (wp_enqueue_expression_block _ _ _ _
          (slot |-> primR link_reference 1$m (Vref address) **
           address |-> structR link_class 1$m **
           address ,, field_at (Field link_class (field_name.Id "next")) |->
             primR Tint 1$m (Vint (QueueModel.lk_next link)))%I
          (slot |-> primR link_reference 1$m (Vref address) **
           address |-> structR link_class 1$m **
           address ,, field_at (Field link_class (field_name.Id "next")) |-> primR Tint 1$m (Vint 0))%I
           (address ,, field_at (Field link_class (field_name.Id "next"))));
          [reflexivity|reflexivity| |].
        + intros K_e. iIntros "((Hl & Hlink & Hnext) & HK)".
          iApply (wp_enqueue_close_link with "[$Hl $Hlink $Hnext HK]"); [exact Hslot|].
          iIntros (ft Hft) "Hl Hlink Hnext".
          iApply ("HK" with "[] [$Hl $Hlink $Hnext]"). iPureIntro. exact Hft.
        + iFrame "Hl Hlink Hnext". iIntros "(Hl & Hlink & Hnext)".
          iApply wp_block_nil. iApply ("HK" with "Hi Hq Hlast Hl Hlink Hnext"). }
    (* Frame the first anchor and former tail across the final writes. *)
    assert (Hdone : forall ρ,
      _this ρ = queue -> _local ρ "idx" = pi -> _local ρ "l" = slot ->
      pi |-> primR Tint 1$m (Vint index) **
      queue |-> structR queue_cls 1$m **
      queue ,, field_at (Field queue_cls (field_name.Id "first")) |->
        primR Tint 1$m (Vint (QueueModel.q_first (QueueModel.enqueue_queue state index))) **
      queue ,, field_at (Field queue_cls (field_name.Id "last")) |-> primR Tint 1$m (Vint last) **
      queue ,, field_at (Field queue_cls (field_name.Id "unassigned")) |->
        primR Tint 1$m (Vint (QueueModel.q_unassigned state)) **
      queue ,, field_at (Field queue_cls (field_name.Id "bumped")) |->
        primR Tlonglong 1$m (Vint (QueueModel.q_bumped state)) **
      slot |-> primR link_reference 1$m (Vref address) **
      address |-> structR link_class 1$m **
      address ,, field_at (Field link_class (field_name.Id "prev")) |-> primR Tint 1$m (Vint last) **
      address ,, field_at (Field link_class (field_name.Id "next")) |->
        primR Tint 1$m (Vint (QueueModel.lk_next link)) **
      enqueue_tailR buffer last index **
      links |-> primR links_reference 1$m (Vref vec) **
      vec |-> link_vec_bufferR qs qf buffer **
      (Forall rp : ptr,
        queue |-> cadical_queueR 1 (QueueModel.enqueue_queue state index) -*
        address |-> queue_linkR (QueueModel.mkLink last 0) -*
        enqueue_tailR buffer last index -*
        enqueue_argsR links vec buffer pi qs qf index -*
        rp |-> primR Tvoid 1$m Vvoid -* Q rp)
      |-- wp_block core ρ [write_int (queue_field "last") enqueue_idx; Sexpr enqueue_close_link]
        (Kfree core (FreeTemps.id >*> FreeTemps.delete (Some "l"%pstring) link_reference slot)%free (Kmeth Q))).
    { intros ρ Hr Hp Hl.
      iIntros "(Hi & Hq & Hfirst & Hlast & Hcache & Hstamp & Hl & Hlink & Hprev & Hnext & Htail & Hlinks & Hvec & HQ)".
      iApply (Hfinish with "[$Hi $Hq $Hlast $Hl $Hlink $Hnext Hfirst Hcache Hstamp Hprev Htail Hlinks Hvec HQ]");
        [exact Hr|exact Hp|exact Hl|].
      iIntros "Hi Hq Hlast Hl Hlink Hnext".
      iApply free_enqueue_reference. iFrame "Hl".
      set (Post := (queue |-> cadical_queueR 1 (QueueModel.enqueue_queue state index) **
        address |-> queue_linkR (QueueModel.mkLink last 0) **
        enqueue_tailR buffer last index ** enqueue_argsR links vec buffer pi qs qf index)%I).
      iApply (Kmeth_void_normal _ Post).
      iSplitR "HQ".
      - unfold Post, cadical_queueR, queue_linkR, enqueue_argsR.
        rewrite !_at_sep !_at_offsetR. cbn [QueueModel.enqueue_queue]. iFrame.
      - iIntros (rp) "(Hqueue & Hlink & Htail & Hargs) Hrp".
        iApply ("HQ" with "Hqueue Hlink Htail Hargs Hrp"). }
    destruct (Z.eq_dec last 0) as [Hzero|Hnonzero].
    - assert (Hempty : bool_decide (last <> 0) = false) by (apply bool_decide_false; congruence).
      rewrite Hempty.
      iApply (wp_enqueue_expression _ _ _
        (queue |-> structR queue_cls 1$m **
         queue ,, field_at (Field queue_cls (field_name.Id "first")) |-> primR Tint 1$m (Vint (QueueModel.q_first state)) **
         pi |-> primR Tint 1$m (Vint index))%I
        (queue |-> structR queue_cls 1$m **
         queue ,, field_at (Field queue_cls (field_name.Id "first")) |-> primR Tint 1$m (Vint index) **
         pi |-> primR Tint 1$m (Vint index))%I
         (queue ,, field_at (Field queue_cls (field_name.Id "first"))));
        [reflexivity|reflexivity| |].
      + intros K_e. iIntros "((Hq & Hfirst & Hi) & HK)".
        iApply (wp_enqueue_anchor with "[$Hq $Hfirst $Hi HK]"); [reflexivity|reflexivity|].
        iIntros (ft Hft) "Hq Hfirst Hi". iApply ("HK" with "[] [$Hq $Hfirst $Hi]").
        iPureIntro. exact Hft.
      + iFrame "Hq Hfirst Hi". iIntros "(Hq & Hfirst & Hi)".
        cbn [Kseq Kseq_inner]. iApply Hdone; [reflexivity|reflexivity|reflexivity|].
        rewrite /enqueue_tailR Hzero /=.
        rewrite /QueueModel.enqueue_queue /= -/last Hzero /=.
        iFrame.
    - rewrite bool_decide_true //.
      unfold enqueue_tailR in *.
      assert (Heq : (last =? 0)%Z = false) by now apply Z.eqb_neq.
      iEval (rewrite Heq) in "Htail".
      iDestruct "Htail" as "[Htail Htail_next]".
      iDestruct (structR_reference_to with "Htail") as "#Href_tail".
      iApply (wp_enqueue_expression _ _ _
        (tail_accessR queue links vec buffer qs qf last **
         buffer .[ link_type ! last ] |-> structR link_class 1$m **
         (buffer .[ link_type ! last ]) ,, field_at (Field link_class (field_name.Id "next")) |->
           primR Tint 1$m (Vint old_tail_next) **
         pi |-> primR Tint 1$m (Vint index))%I
        (tail_accessR queue links vec buffer qs qf last **
         buffer .[ link_type ! last ] |-> structR link_class 1$m **
         (buffer .[ link_type ! last ]) ,, field_at (Field link_class (field_name.Id "next")) |->
           primR Tint 1$m (Vint index) **
         pi |-> primR Tint 1$m (Vint index))%I
         ((buffer .[ link_type ! last ]) ,, field_at (Field link_class (field_name.Id "next"))));
        [reflexivity|reflexivity| |].
      + intros K_e. iIntros "((Haccess & Htail & Htn & Hi) & HK)".
        iApply (wp_enqueue_tail_next with "[$Haccess $Htail $Htn $Hi HK]");
          [reflexivity|reflexivity|reflexivity|exact Hlastbound|exact Hlast|].
        iIntros (ft Hft) "Haccess Htail Htn Hi".
        iApply ("HK" with "[] [$Haccess $Htail $Htn $Hi]"). iPureIntro. exact Hft.
      + iSplitL "Hlinks Hvec Hq Hlast Htail Htail_next Hi".
        { unfold tail_accessR. iFrame "#∗". }
        iIntros "((#_ & Hlinks & Hvec & Hq & Hlast & #_) & Htail & Htail_next & Hi)".
        cbn [Kseq Kseq_inner]. iApply Hdone; [reflexivity|reflexivity|reflexivity|].
        rewrite Heq /QueueModel.enqueue_queue /= -/last Heq /=. iFrame.
  Qed.

  Corollary wp_call_stock_queue_enqueue (queue links vec buffer pi : ptr) (qs qf : Qp)
      (state : QueueModel.QueueState) (link : QueueModel.LinkState) (index old_tail_next : Z)
      (Q : ptr -> epred) :
    0 <= index -> int_bound index ->
    0 <= QueueModel.q_last state -> int_bound (QueueModel.q_last state) ->
    denoteModule core **
    queue |-> cadical_queueR 1 state **
    buffer .[ link_type ! index ] |-> queue_linkR link **
    enqueue_tailR buffer (QueueModel.q_last state) old_tail_next **
    enqueue_argsR links vec buffer pi qs qf index **
    (Forall rp : ptr,
      queue |-> cadical_queueR 1 (QueueModel.enqueue_queue state index) -*
      buffer .[ link_type ! index ] |-> queue_linkR (QueueModel.mkLink (QueueModel.q_last state) 0) -*
      enqueue_tailR buffer (QueueModel.q_last state) index -*
      enqueue_argsR links vec buffer pi qs qf index -*
      rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_mfptr (Tnamed queue_cls)
      (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [links_reference; Tint])))
      (_global queue_enqueue_name) [queue; links; pi] Q.
  Proof.
    intros Hindex Hi Hlast Hl.
    iIntros "(#Hmod & Hq & Hlink & Htail & Hargs & HQ)".
    iApply (denoteModule_wp_mfptr _ _ queue_enqueue_ast _ _ [links_reference; Tint]);
      [exact queue_enqueue_in_tu|reflexivity|eexists; reflexivity|].
    iFrame "Hmod".
    iApply (wp_stock_queue_enqueue with "[$Hq $Hlink $Htail $Hargs $HQ]"); assumption.
  Qed.
End LinkWrites.

(** The cells covered by the C++ postcondition determine the complete
    link-table transition, with all remaining cells carried by the frame. *)
Lemma enqueue_touched_links (state : QueueModel.QueueState) links index :
  index <> QueueModel.q_last state ->
  let result := QueueModel.enqueue_links state links index in
  result index = QueueModel.mkLink (QueueModel.q_last state) 0 /\
  (QueueModel.q_last state <> 0 ->
    result (QueueModel.q_last state) =
      QueueModel.mkLink (QueueModel.lk_prev (links (QueueModel.q_last state))) index) /\
  (forall v, v <> index -> v <> QueueModel.q_last state ->
    result v = links v).
Proof.
  intros Hdistinct. cbn zeta.
  unfold QueueModel.enqueue_links, QueueModel.upd_link.
  destruct (Z.eqb_spec (QueueModel.q_last state) 0) as [Hempty|Hnonempty].
  - rewrite Z.eqb_refl. split; [reflexivity|]. split; [congruence|].
    intros v Hindex _. now rewrite (proj2 (Z.eqb_neq v index) Hindex).
  - rewrite (proj2 (Z.eqb_neq index (QueueModel.q_last state)) Hdistinct) Z.eqb_refl.
    split; [reflexivity|]. split.
    + intros _. now rewrite Z.eqb_refl.
    + intros v Hindex Htail.
      now rewrite (proj2 (Z.eqb_neq v (QueueModel.q_last state)) Htail)
        (proj2 (Z.eqb_neq v index) Hindex).
Qed.

Section LinkRemoval.
  Context `{Σ : cpp_logic} {σ : genv}.
  Local Abbreviation field_at := (@o_field σ).
  Local Definition int_fieldR (base : ptr) (cls : globname) (member : ident) (value : Z) : mpred :=
    base ,, field_at (Field cls (field_name.Id member)) |-> primR Tint 1$m (Vint value).

  (** The left and right operands can share read-only state, in particular
      the reference to the node that is being removed. *)
  Local Lemma wp_shared_int_field_write ρ arrow obj vc cls member (base : ptr) old value rhs
      (P : mpred) K :
    arrow_aggregate_type arrow (decltype_of_expr obj) = Some (vc, QM, cls) ->
    (forall K_o,
       P ** (Forall ft : FreeTemps.t, [| ft_nop core ft |] -* P -* K_o base ft)
       |-- read_arrow core ρ arrow obj K_o) ->
    (forall K_e,
       P ** (Forall ft : FreeTemps.t, [| ft_nop core ft |] -* P -* K_e (Vint value) ft)
       |-- wp_operand core ρ rhs K_e) ->
    P ** int_fieldR base cls member old **
    (Forall ft : FreeTemps.t, [| ft_nop core ft |] -* P -* int_fieldR base cls member value -*
       K (base ,, field_at (Field cls (field_name.Id member))) ft)
    |-- wp_lval core ρ (Eassign (Emember arrow obj (field_name.Id member) false Tint) rhs Tint) K.
  Proof.
    intros Htype Hobj Hrhs. iIntros "(HP & Hfield & HK)".
    iApply wp_lval_assign.
    assert (Hversion : language_version core = lang_version.Cpp17) by reflexivity.
    rewrite Hversion /=. unfold WPE.Mseq.
    iApply (Hrhs with "[$HP Hfield HK]"). iIntros (fr Hfr) "HP".
    iApply wp_lval_member; [exact Htype|].
    iApply (Hobj with "[$HP Hfield HK]"). iIntros (fl Hfl) "HP".
    cbn [read_decl erase_qualifiers]. unfold int_fieldR.
    iDestruct (observe (reference_to Tint (base ,, field_at (Field cls (field_name.Id member))))
      with "Hfield") as "#Href".
    iSplitR; [iExact "Href"|].
    iEval (rewrite primR_anyR) in "Hfield". iFrame "Hfield".
    iIntros "Hfield". iDestruct (tptstoR_primR_int with "Hfield") as "Hfield".
    iApply ("HK" with "[] HP Hfield"). iPureIntro. apply ft_nop_seq; assumption.
  Qed.

  Local Definition dequeue_readsR (slot removed : ptr)
      (neighbour reciprocal : ident) (position value : Z) : mpred :=
    slot |-> primR link_reference 1$m (Vref removed) **
    int_fieldR removed link_class neighbour position **
    int_fieldR removed link_class reciprocal value.

  Local Lemma wp_dequeue_read_pair ρ (slot removed : ptr) neighbour reciprocal position value (take_neighbour : bool) K :
    _local ρ "l" = slot ->
    dequeue_readsR slot removed neighbour reciprocal position value **
    (Forall ft : FreeTemps.t, [| ft_nop core ft |] -*
      dequeue_readsR slot removed neighbour reciprocal position value -*
      K (Vint (if take_neighbour then position else value)) ft)
    |-- wp_operand core ρ (read_local_link_field (if take_neighbour then neighbour else reciprocal)) K.
  Proof.
    intros Hlocal. iIntros "((Hl & Hnear & Hreciprocal) & HK)".
    destruct take_neighbour.
    - iApply (wp_read_local_link_field with "[$Hl $Hnear Hreciprocal HK]"); [exact Hlocal|].
      iIntros "Hl Hnear". iApply ("HK" with "[] [$Hl $Hnear $Hreciprocal]").
      iPureIntro. apply ft_nop_id.
    - iApply (wp_read_local_link_field with "[$Hl $Hreciprocal Hnear HK]"); [exact Hlocal|].
      iIntros "Hl Hreciprocal". iApply ("HK" with "[] [$Hl $Hnear $Hreciprocal]").
      iPureIntro. apply ft_nop_id.
  Qed.

  Definition dequeue_neighborR (buffer : ptr) (member : ident) (position previous : Z) : mpred :=
    if Z.eqb position 0 then emp%I else
      buffer .[ link_type ! position ] |-> structR link_class 1$m **
      int_fieldR (buffer .[ link_type ! position ]) link_class member previous.

  Local Definition dequeue_sharedR (queue links vec buffer slot removed : ptr)
      (qs qf : Qp) (neighbour reciprocal : ident) (position value : Z) : mpred :=
    denoteModule core **
    links |-> primR links_reference 1$m (Vref vec) **
    vec |-> link_vec_bufferR qs qf buffer **
    queue |-> structR queue_cls 1$m **
    dequeue_readsR slot removed neighbour reciprocal position value.

  Local Lemma wp_dequeue_update ρ (queue links vec buffer slot removed : ptr)
      qs qf neighbour reciprocal anchor position value old_anchor old_reciprocal ss K :
    _this ρ = queue ->
    _local ρ "links" = links ->
    _local ρ "l" = slot ->
    0 <= position ->
    int_bound position ->
    let shared := dequeue_sharedR queue links vec buffer slot removed qs qf neighbour reciprocal position value in
    shared **
    int_fieldR queue queue_cls anchor old_anchor **
    dequeue_neighborR buffer reciprocal position old_reciprocal **
    (shared -* int_fieldR queue queue_cls anchor (if Z.eqb position 0 then value else old_anchor) -*
     dequeue_neighborR buffer reciprocal position value -* wp_block core ρ ss K)
    |-- wp_block core ρ (dequeue_update neighbour reciprocal anchor :: ss) K.
  Proof.
    intros Hthis Hlinks Hlocal Hpos Hbound. cbn zeta.
    set (P := dequeue_sharedR queue links vec buffer slot removed qs qf neighbour reciprocal position value).
    set (a := int_fieldR queue queue_cls anchor).
    set (n := dequeue_neighborR buffer reciprocal position).
    set (R := (P ** a old_anchor ** n old_reciprocal **
      (P -* a (if Z.eqb position 0 then value else old_anchor) -* n value -* wp_block core ρ ss K))%I).
    unfold dequeue_update.
    iApply (wp_block_if core ρ _ _ _ ss K (bool_decide (position <> 0)) R R).
    - intros K_c. iIntros "((HP & Ha & Hn & Hrest) & HK)". unfold P, dequeue_sharedR.
      iDestruct "HP" as "(#Hm & Hlinks & Hvec & Hq & Hread)".
      iApply wp_operand_cast_int2bool.
      iApply (wp_dequeue_read_pair _ _ _ _ _ _ _ true with "[$Hread Hlinks Hvec Hq Ha Hn Hrest HK]");
        [exact Hlocal|].
      iIntros (ft Hft) "Hread".
      iApply ("HK" with "[] [Hlinks Hvec Hq Hread Ha Hn Hrest]").
      + iPureIntro. exact Hft.
      + unfold R, P, dequeue_sharedR. iFrame "#∗".
    - intros Hb. apply bool_decide_eq_true in Hb.
      assert (Hnonzero : (position =? 0)%Z = false) by now apply Z.eqb_neq.
      iIntros "(HP & Ha & Hn & Hrest)".
      unfold n, dequeue_neighborR.
      iEval (unfold n, dequeue_neighborR; rewrite Hnonzero) in "Hn".
      iEval (rewrite Hnonzero) in "Hrest".
      iDestruct "Hn" as "[Hneighbor Hfield]".
      pose (target := (buffer .[ link_type ! position ]) : ptr).
      iDestruct (structR_reference_to with "Hneighbor") as "#Hvalid".
      set (B := (P ** reference_to link_type target)%I).
      unfold write_int.
      iApply (wp_enqueue_expression _ _ _
        (B ** int_fieldR target link_class reciprocal old_reciprocal)%I
        (B ** int_fieldR target link_class reciprocal value)%I
        (target ,, field_at (Field link_class (field_name.Id reciprocal))));
        [reflexivity|reflexivity| |].
      + intros K_e. iIntros "((HB & Hfield) & HK)".
        iApply (wp_shared_int_field_write _ false _ Lvalue link_class reciprocal target old_reciprocal value
          _ B with "[$HB $Hfield HK]"); [reflexivity| | |].
        * intros K_o. iIntros "((HP & #Hslot) & HK)".
          unfold P, dequeue_sharedR.
          iDestruct "HP" as "(#Hm & Hlinks & Hvec & Hq & Hread)".
          cbn [read_arrow]. iApply wp_glval_lval; [reflexivity|].
          iApply (wp_stock_vec_slot _ _ links vec buffer 1 qs qf position
            (dequeue_readsR slot removed neighbour reciprocal position value)
            with "[$Hm $Hlinks $Hvec $Hslot $Hread Hq HK]");
            [exact Hlinks|reflexivity| |].
          -- intros K_i. apply wp_positive_index_cast; [reflexivity|exact Hpos|exact Hbound|].
             intros. now apply (wp_dequeue_read_pair _ _ _ _ _ _ _ true).
          -- iIntros (ft Hft) "Hlinks Hvec Hread".
             iApply ("HK" with "[] [Hlinks Hvec Hread Hq]"); [iPureIntro; exact Hft|].
             unfold B, P, dequeue_sharedR. iFrame "#∗".
        * intros K_rhs. iIntros "((HP & #Hslot) & HK)".
          unfold P, dequeue_sharedR.
          iDestruct "HP" as "(#Hm & Hlinks & Hvec & Hq & Hread)".
          iApply (wp_dequeue_read_pair _ _ _ _ _ _ _ false with "[$Hread Hlinks Hvec Hq HK]");
            [exact Hlocal|].
          iIntros (ft Hft) "Hread".
          iApply ("HK" with "[] [Hlinks Hvec Hq Hread]"); [iPureIntro; exact Hft|].
          unfold B, P, dequeue_sharedR. iFrame "#∗".
        * iIntros (ft Hft) "HB Hfield".
          iApply ("HK" with "[] [$HB $Hfield]"). iPureIntro. exact Hft.
      + iSplitL "HP Hfield"; [unfold B; iFrame "#∗"|].
        iIntros "([HP _] & Hfield)". cbn [Kseq Kseq_inner].
        iApply ("Hrest" with "HP Ha [Hneighbor Hfield]").
        unfold n, dequeue_neighborR. try rewrite Hnonzero. iFrame.
    - intros Hb. apply bool_decide_eq_false in Hb.
      assert (Hzero : (position =? 0)%Z = true) by (apply Z.eqb_eq; lia).
      iIntros "(HP & Ha & Hn & Hrest)".
      iEval (rewrite Hzero) in "Hrest".
      iApply (wp_enqueue_expression _ _ _
        (P ** a old_anchor)%I (P ** a value)%I
        (queue ,, field_at (Field queue_cls (field_name.Id anchor))));
        [reflexivity|reflexivity| |].
      + intros K_e. iIntros "((HP & Ha) & HK)".
        unfold queue_field.
        iApply (wp_shared_int_field_write _ true _ Lvalue queue_cls anchor queue old_anchor value _
          P with "[$HP $Ha HK]"); [reflexivity| | |].
        * intros K_o. unfold P, dequeue_sharedR.
          iIntros "((#Hm & Hlinks & Hvec & Hq & Hread) & HK)".
          iApply (wp_this_read_arrow _ _ queue_cls queue 1 false with "[$Hq Hlinks Hvec Hread HK]");
            [exact Hthis|].
          iIntros "Hq". iApply ("HK" with "[] [Hq Hlinks Hvec Hread]").
          -- iPureIntro. apply ft_nop_id.
          -- unfold P, dequeue_sharedR. iFrame "#∗".
        * intros K_rhs. unfold P, dequeue_sharedR.
          iIntros "((#Hm & Hlinks & Hvec & Hq & Hread) & HK)".
          iApply (wp_dequeue_read_pair _ _ _ _ _ _ _ false with "[$Hread Hlinks Hvec Hq HK]");
            [exact Hlocal|].
          iIntros (ft Hft) "Hread".
          iApply ("HK" with "[] [Hlinks Hvec Hq Hread]"); [iPureIntro; exact Hft|].
          unfold P, dequeue_sharedR. iFrame "#∗".
        * iIntros (ft Hft) "HP Ha".
          iApply ("HK" with "[] [$HP $Ha]"). iPureIntro. exact Hft.
      + iFrame "HP Ha". iIntros "[HP Ha]". cbn [Kseq Kseq_inner].
        iApply ("Hrest" with "HP Ha []").
        unfold n, dequeue_neighborR. try rewrite Hzero. done.
  Qed.

  Theorem wp_stock_queue_dequeue (queue links vec buffer pi : ptr) (qs qf : Qp)
      (state : QueueModel.QueueState) (link : QueueModel.LinkState)
      (index old_older_next old_newer_prev : Z) (Q : ptr -> epred) :
    0 <= index -> int_bound index ->
    0 <= QueueModel.lk_prev link -> int_bound (QueueModel.lk_prev link) ->
    0 <= QueueModel.lk_next link -> int_bound (QueueModel.lk_next link) ->
    queue |-> cadical_queueR 1 state **
    buffer .[ link_type ! index ] |-> queue_linkR link **
    dequeue_neighborR buffer "next" (QueueModel.lk_prev link) old_older_next **
    dequeue_neighborR buffer "prev" (QueueModel.lk_next link) old_newer_prev **
    enqueue_argsR links vec buffer pi qs qf index **
    (Forall rp : ptr,
      queue |-> cadical_queueR 1 (dequeue_queue state link) -*
      buffer .[ link_type ! index ] |-> queue_linkR link -*
      dequeue_neighborR buffer "next" (QueueModel.lk_prev link) (QueueModel.lk_next link) -*
      dequeue_neighborR buffer "prev" (QueueModel.lk_next link) (QueueModel.lk_prev link) -*
      enqueue_argsR links vec buffer pi qs qf index -*
      rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method core queue_dequeue_ast [queue; links; pi] Q.
  Proof.
    intros Hindex Hibound Hprev Hprev_bound Hnext Hnext_bound.
    iIntros "(Hqueue & Hlink & Holder & Hnewer & (Hlinks & Hvec & Hi) & HQ)".
    iApply wp_method_intro. unfold queue_dequeue_ast. cbn. iNext.
    iApply wp_models. iIntros "#Hmod". iApply wp_seq.
    iApply (wp_block_frame with "[] [Hqueue Hlink Holder Hnewer Hlinks Hvec Hi HQ]").
    { iIntros (rt). iApply Kmeth_to_Kcleanup. }
    iDestruct "Hlink" as "[Hlink Hfields]".
    iDestruct (structR_reference_to with "Hlink") as "#Haddress".
    iApply (wp_enqueue_declare_link
      with "[$Hmod $Hlinks $Hvec $Hi $Haddress Hqueue Hlink Hfields Holder Hnewer HQ]");
      [reflexivity|reflexivity|exact Hindex|exact Hibound|].
    iIntros (slot) "Hlinks Hvec Hi Hl".
    iEval (unfold cadical_queueR; rewrite !_at_sep !_at_offsetR) in "Hqueue".
    iDestruct "Hqueue" as "(Hfirst & Hlast & Hcursor & Hstamp & Hq)".
    iEval (rewrite !_at_sep !_at_offsetR) in "Hfields".
    iDestruct "Hfields" as "[Hprev Hnext]".
    set (removed := (buffer .[ link_type ! index ]) : ptr).
    iApply (wp_dequeue_update _ queue links vec buffer slot removed qs qf "prev" "next" "first"
      (QueueModel.lk_prev link) (QueueModel.lk_next link) (QueueModel.q_first state) old_older_next
      with "[Hlinks Hvec Hq Hl Hprev Hnext Hfirst Holder Hlast Hcursor Hstamp Hlink Hnewer Hi HQ]");
      [reflexivity|reflexivity|reflexivity|exact Hprev|exact Hprev_bound|].
    iSplitL "Hlinks Hvec Hq Hl Hprev Hnext".
    { unfold dequeue_sharedR, dequeue_readsR, int_fieldR, removed. iFrame "#∗". }
    iFrame "Hfirst Holder".
    iIntros "(_ & Hlinks & Hvec & Hq & Hl & Hprev & Hnext) Hfirst Holder".
    iApply (wp_dequeue_update _ queue links vec buffer slot removed qs qf "next" "prev" "last"
      (QueueModel.lk_next link) (QueueModel.lk_prev link) (QueueModel.q_last state) old_newer_prev
      with "[Hlinks Hvec Hq Hl Hprev Hnext Hlast Hnewer Hfirst Hcursor Hstamp Hlink Holder Hi HQ]");
      [reflexivity|reflexivity|reflexivity|exact Hnext|exact Hnext_bound|].
    iSplitL "Hlinks Hvec Hq Hl Hprev Hnext".
    { unfold dequeue_sharedR, dequeue_readsR, int_fieldR, removed. iFrame "#∗". }
    iFrame "Hlast Hnewer".
    iIntros "(_ & Hlinks & Hvec & Hq & Hl & Hnext & Hprev) Hlast Hnewer".
    iApply wp_block_nil. iApply free_enqueue_reference. iFrame "Hl".
    set (Post := (queue |-> cadical_queueR 1 (dequeue_queue state link) **
      removed |-> queue_linkR link **
      dequeue_neighborR buffer "next" (QueueModel.lk_prev link) (QueueModel.lk_next link) **
      dequeue_neighborR buffer "prev" (QueueModel.lk_next link) (QueueModel.lk_prev link) **
      enqueue_argsR links vec buffer pi qs qf index)%I).
    iApply (Kmeth_void_normal _ Post). iSplitR "HQ".
    - unfold Post, cadical_queueR, dequeue_queue, queue_linkR, enqueue_argsR.
      rewrite !_at_sep !_at_offsetR. simpl. iFrame.
    - iIntros (rp) "(Hqueue & Hlink & Holder & Hnewer & Hargs) Hrp".
      iApply ("HQ" with "Hqueue Hlink Holder Hnewer Hargs Hrp").
  Qed.
End LinkRemoval.
