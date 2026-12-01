From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import logic notations.
From CaDiCaLVerif.ast Require Import cadical_queue_cpp cadical_core_cpp.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof.
From CaDiCaLVerif.spec Require Import QueueModel.

Open Scope Z_scope.

Definition queue_tu := cadical_queue_cpp.source.
Definition link_class : globname := "CaDiCaL::Link"%cpp_name.
Definition link_type := Tnamed link_class.
Definition values_type := Tptr (Tconst Tschar).
Definition links_type := Tptr (Tconst link_type).
Definition search_count_type := Tref Tlonglong.

Definition cursor_read := Ecast Cl2r (Evar "cursor" Tint).
Definition value_at_cursor :=
  Esubscript (Ecast Cl2r (Evar "values" values_type)) cursor_read (Tconst Tschar).
Definition link_at_cursor :=
  Esubscript (Ecast Cl2r (Evar "links" links_type)) cursor_read (Tconst link_type).
Definition cursor_assigned := Ecast Cint2bool (Ecast Cl2r value_at_cursor).
Definition cursor_predecessor :=
  Ecast Cl2r (Emember false link_at_cursor (field_name.Id "prev") false Tint).
Definition advance_cursor := Sexpr (Eassign (Evar "cursor" Tint) cursor_predecessor Tint).
Definition count_skipped := Sexpr (Epreinc (Evar "searched" search_count_type) Tlonglong).
Definition release_assert := Sexpr (Eexplicit_cast cast_style.c Tvoid (Ecast C2void (Eint 0 Tint))).

Definition queue_search_name : obj_name := "CaDiCaL::queue_search(const signed char*, const CaDiCaL::Link*, int, int, long long&)"%cpp_name.

Definition queue_search_ast : Func :=
  Build_Func Tint
    [("values", values_type); ("links", links_type); ("cursor", Tint);
     ("max_var", Tint); ("searched", search_count_type)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow
    (Some (Impl (Sseq
      [release_assert;
       Swhile None cursor_assigned (Sseq [advance_cursor; count_skipped; release_assert]);
       Sreturn (Some cursor_read)]))).

Lemma queue_search_in_tu :
  queue_tu.(symbols) !! queue_search_name = Some (Ofunction queue_search_ast).
Proof. vm_compute. reflexivity. Qed.

(* The prefix of assigned variables and its first unassigned successor, in
   the actual assignment and link tables. The suffix beyond that point is
   irrelevant to the walk. *)
Fixpoint stock_queue_path (values : list Z) (links : list QueueModel.LinkState)
    (cursor : Z) (skipped : nat) (chosen : Z) : Prop :=
  0 < cursor /\
  match skipped with
  | O => cursor = chosen /\ values !! Z.to_nat cursor = Some 0
  | S remaining =>
      exists value link,
        value <> 0 /\ values !! Z.to_nat cursor = Some value /\
        links !! Z.to_nat cursor = Some link /\
        stock_queue_path values links (QueueModel.lk_prev link) remaining chosen
  end.

Lemma stock_queue_path_selects_first values links :
  forall skipped cursor chosen,
    stock_queue_path values links cursor skipped chosen ->
    QueueModel.search_predecessors (S skipped)
      (fun v => default (QueueModel.mkLink 0 0) (links !! Z.to_nat v))
      (fun v => default 0 (values !! Z.to_nat v)) cursor = Some (chosen, skipped).
Proof.
  induction skipped as [|n IH]; intros cursor chosen [_ Hpath]; cbn in Hpath.
  - destruct Hpath as [-> Hval]. cbn. rewrite Hval. reflexivity.
  - destruct Hpath as (value & link & Hassigned & Hval & Hlink & Hrest).
    set (read_link := fun v => default (QueueModel.mkLink 0 0) (links !! Z.to_nat v)) in *.
    set (read_value := fun v => default 0 (values !! Z.to_nat v)) in *.
    change ((if Z.eqb (read_value cursor) 0 then Some (cursor, O)
             else match QueueModel.search_predecessors (S n) read_link read_value
                          (QueueModel.lk_prev (read_link cursor)) with
                  | None => None
                  | Some (v, k) => Some (v, S k)
                  end) = Some (chosen, S n)).
    assert (Hvalue : read_value cursor = value) by (unfold read_value; rewrite Hval; reflexivity).
    assert (Hlink_at : read_link cursor = link) by (unfold read_link; rewrite Hlink; reflexivity).
    apply Z.eqb_neq in Hassigned.
    rewrite Hvalue Hassigned Hlink_at (IH _ _ Hrest). reflexivity.
Qed.

Example stock_queue_path_one_assigned :
  stock_queue_path [0; -1; 0]
    [QueueModel.mkLink 0 0; QueueModel.mkLink 2 0; QueueModel.mkLink 0 1] 1 1 2.
Proof.
  cbn. split; [lia|].
  exists (-1), (QueueModel.mkLink 2 0). cbn. repeat split; try lia.
Qed.

Section Walk.
  Context `{Σ : cpp_logic} {σ : genv}.

  Lemma wp_stock_queue_read_pointer ρ nm p q ty address K :
    _local ρ nm = p ->
    p |-> primR (erase_qualifiers (Tptr ty)) q$m (Vptr address) **
    (p |-> primR (erase_qualifiers (Tptr ty)) q$m (Vptr address) -* K (Vptr address) FreeTemps.id)
    |-- wp_operand queue_tu ρ (Ecast Cl2r (Evar nm (Tptr ty))) K.
  Proof.
    intros Hlocal. iIntros "[Hp HK]".
    iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_var. rewrite Hlocal. cbn [read_decl].
    iDestruct (observe (reference_to (erase_qualifiers (Tptr ty)) p) with "Hp") as "#Href".
    iSplitR; [iExact "Href"|].
    iExists (Vptr address). iSplit.
    - iExists (cQp.mk false q). iFrame "Hp".
    - iApply ("HK" with "Hp").
  Qed.

  Local Lemma wp_queue_subscript ρ nm pp pc qp qc element address cursor K :
    _local ρ nm = pp ->
    _local ρ "cursor" = pc ->
    subscript_scheme (Ecast Cl2r (Evar nm (Tptr (Tconst element)))) cursor_read =
      Some (true, Prvalue, Tconst element) ->
    pp |-> primR (Tptr (erase_qualifiers element)) qp$m (Vptr address) **
    pc |-> primR Tint qc$m (Vint cursor) **
    reference_to (Tconst element) (address .[ erase_qualifiers (Tconst element) ! cursor ]) **
    (pp |-> primR (Tptr (erase_qualifiers element)) qp$m (Vptr address) -*
     pc |-> primR Tint qc$m (Vint cursor) -*
     K (address .[ erase_qualifiers (Tconst element) ! cursor ])
       (FreeTemps.id >*> FreeTemps.id)%free)
    |-- wp_lval queue_tu ρ
      (Esubscript (Ecast Cl2r (Evar nm (Tptr (Tconst element)))) cursor_read (Tconst element)) K.
  Proof.
    intros Hpointer Hcursor Hscheme. iIntros "(Hp & Hc & #Href & HK)".
    iApply (wp_lval_subscript _ _ _ true Prvalue _ (Tconst element)); [exact Hscheme|].
    iApply eval2_intro. iSplit.
    - unfold wp_ptr, wp_int.
      iApply (wp_stock_queue_read_pointer ρ nm pp qp (Tconst element) address with "[$Hp Hc HK]"); [exact Hpointer|].
      iIntros "Hp". iExists address. iSplitR; [done|].
      iApply (wp_op_local_int _ _ "cursor" with "[$Hc Hp HK]"); [exact Hcursor|].
      iIntros "Hc". iExists cursor. iSplitR; [done|].
      iFrame "Href". iApply ("HK" with "Hp Hc").
    - unfold wp_ptr, wp_int.
      iApply (wp_op_local_int _ _ "cursor" with "[$Hc Hp HK]"); [exact Hcursor|].
      iIntros "Hc". iExists cursor. iSplitR; [done|].
      iApply (wp_stock_queue_read_pointer ρ nm pp qp (Tconst element) address with "[$Hp Hc HK]"); [exact Hpointer|].
      iIntros "Hp". iExists address. iSplitR; [done|].
      iFrame "Href". iApply ("HK" with "Hp Hc").
  Qed.

  Lemma wp_stock_queue_test ρ pv pc qv qc qa values cursor value K :
    _local ρ "values" = pv ->
    _local ρ "cursor" = pc ->
    pv |-> primR (Tptr Tschar) qv$m (Vptr values) **
    pc |-> primR Tint qc$m (Vint cursor) **
    values .[ Tschar ! cursor ] |-> primR Tschar qa$m (Vint value) **
    (pv |-> primR (Tptr Tschar) qv$m (Vptr values) -*
     pc |-> primR Tint qc$m (Vint cursor) -*
     values .[ Tschar ! cursor ] |-> primR Tschar qa$m (Vint value) -*
     K (Vbool (bool_decide (value <> 0))) (FreeTemps.id >*> FreeTemps.id)%free)
    |-- wp_operand queue_tu ρ cursor_assigned K.
  Proof.
    intros Hvalues Hcursor. iIntros "(Hv & Hc & Hvalue & HK)".
    unfold cursor_assigned. iApply wp_operand_cast_int2bool.
    iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|].
    iDestruct (observe (reference_to Tschar (values .[ Tschar ! cursor ])) with "Hvalue") as "#Href".
    unfold value_at_cursor, values_type.
    iApply (wp_queue_subscript ρ "values" pv pc qv qc Tschar values cursor with "[$Hv $Hc Hvalue HK]");
      [exact Hvalues|exact Hcursor|reflexivity|].
    iSplitR "Hvalue HK".
    - rewrite (reference_to_erase (Tconst Tschar)). iExact "Href".
    - iIntros "Hv Hc". iExists (Vint value). iSplit.
      + iExists (cQp.mk false qa). iFrame "Hvalue".
      + iApply ("HK" with "Hv Hc Hvalue").
  Qed.

  Local Definition prev_offset := @o_field σ (Field link_class (field_name.Id "prev")).

  Lemma wp_stock_queue_predecessor ρ pl pc ql qc qs qp links cursor prev K :
    _local ρ "links" = pl ->
    _local ρ "cursor" = pc ->
    pl |-> primR (Tptr link_type) ql$m (Vptr links) **
    pc |-> primR Tint qc$m (Vint cursor) **
    links .[ link_type ! cursor ] |-> structR link_class qs$m **
    (links .[ link_type ! cursor ]) ,, prev_offset |-> primR Tint qp$m (Vint prev) **
    (pl |-> primR (Tptr link_type) ql$m (Vptr links) -*
     pc |-> primR Tint qc$m (Vint cursor) -*
     links .[ link_type ! cursor ] |-> structR link_class qs$m -*
     (links .[ link_type ! cursor ]) ,, prev_offset |-> primR Tint qp$m (Vint prev) -*
     K (Vint prev) (FreeTemps.id >*> FreeTemps.id)%free)
    |-- wp_operand queue_tu ρ cursor_predecessor K.
  Proof.
    intros Hlinks Hcursor. iIntros "(Hl & Hc & Hstruct & Hprev & HK)".
    unfold cursor_predecessor.
    iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_member; [reflexivity|].
    cbn [read_arrow].
    iDestruct (structR_reference_to with "Hstruct") as "#Href".
    unfold link_at_cursor, links_type.
    iApply (wp_queue_subscript ρ "links" pl pc ql qc link_type links cursor with "[$Hl $Hc Hstruct Hprev HK]");
      [exact Hlinks|exact Hcursor|reflexivity|].
    iSplitR "Hstruct Hprev HK".
    - rewrite (reference_to_erase (Tconst link_type)). iExact "Href".
    - iIntros "Hl Hc". cbn [read_decl erase_qualifiers].
      iDestruct (observe (reference_to Tint ((links .[ link_type ! cursor ]) ,, prev_offset))
        with "Hprev") as "#Hrefprev".
      iSplitR; [iExact "Hrefprev"|].
      iExists (Vint prev). iSplit.
      + iExists (cQp.mk false qp). iFrame "Hprev".
      + iApply ("HK" with "Hl Hc Hstruct Hprev").
  Qed.

  Lemma wp_stock_release_assert tu ρ ss K :
    wp_block tu ρ ss K |-- wp_block tu ρ (release_assert :: ss) K.
  Proof.
    iIntros "H".
    rewrite (wp_block_unfold tu ρ (release_assert :: ss) K).
    iModIntro. iNext. iModIntro.
    iApply wp_expr. iNext.
    unfold wp_discard, release_assert. cbn [type_of valcat_of].
    iApply wp_operand_explicit_cast.
    iApply wp_operand_cast_tovoid.
    iApply (wp_op_int _ _ 0); [exact int_bound_0|].
    iApply (ft_nop_id tu). simpl.
    iApply wp_block_fupd_mono. iExact "H".
  Qed.

  Lemma stock_longlong_type z :
    -9223372036854775808 <= z <= 9223372036854775807 ->
    has_type_prop (Vint z) Tlonglong.
  Proof.
    rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=.
    lia.
  Qed.

  Lemma stock_conv_longlong tu z :
    language_version tu = lang_version.Cpp17 ->
    -9223372036854775808 <= z <= 9223372036854775807 ->
    conv_int tu Tlonglong Tlonglong (Vint z) (Vint z).
  Proof.
    intros Hver Hz. apply stock_longlong_type in Hz.
    unfold conv_int. rewrite Hver.
    change (has_type_prop (Vint z) Tlonglong /\
      (has_type_prop (Vint z) Tlonglong /\ Vint z = Vint z)).
    auto.
  Qed.

  Local Lemma wp_stock_queue_count ρ pr counter qr count ss K :
    _local ρ "searched" = pr ->
    -9223372036854775808 <= count < 9223372036854775807 ->
    pr |-> primR search_count_type qr$m (Vref counter) **
    counter |-> primR Tlonglong 1$m (Vint count) **
    (pr |-> primR search_count_type qr$m (Vref counter) -*
     counter |-> primR Tlonglong 1$m (Vint (count + 1)) -*
     wp_block queue_tu ρ ss K)
    |-- wp_block queue_tu ρ (count_skipped :: ss) K.
  Proof.
    intros Hlocal Hbounds.
    iIntros "(Href & Hcount & HK)".
    rewrite (wp_block_unfold queue_tu ρ (count_skipped :: ss) K).
    iModIntro. iNext. iModIntro.
    iApply wp_expr. iNext.
    unfold wp_discard, count_skipped. cbn [valcat_of is_bf_glvalue].
    iApply wp_lval_preinc. unfold pre_op.
    iApply wp_lval_var. rewrite Hlocal. cbn [read_decl].
    iExists counter. iSplit.
    - iExists (cQp.mk false qr). iFrame "Href".
    - iExists (Vint count), (Vint (count + 1)). iSplit.
      + iSplit; [|done].
        unfold inc_dec_op. cbn [type_of erase_qualifiers is_arithmetic promote_integral].
        iExists (Vint count), (Vint (count + 1)). iSplit.
        { iPureIntro. apply stock_conv_longlong; [reflexivity|lia]. }
        iSplit.
        { iLeft. iPureIntro. eapply eval_add; try reflexivity; apply stock_longlong_type; lia. }
        iPureIntro. apply stock_conv_longlong; [reflexivity|lia].
      + iFrame "Hcount". iIntros "Hcount".
        iApply (ft_nop_id queue_tu). simpl.
        iApply wp_block_fupd_mono. iApply ("HK" with "Href Hcount").
  Qed.

  Lemma arrayR_open_cell {A : Type} (R : A -> Rep) ty
      (p : ptr) xs (i : Z) x :
    0 <= i ->
    xs !! Z.to_nat i = Some x ->
    p |-> arrayR ty R xs |--
      p .[ ty ! i ] |-> R x **
      (p .[ ty ! i ] |-> R x -* p |-> arrayR ty R xs).
  Proof.
    intros Hi Hx.
    assert (HiZ : i = Z.of_nat (Z.to_nat i)) by lia.
    rewrite (arrayR_cell R ty xs (Z.to_nat i) x i HiZ Hx) !_at_sep !_at_offsetR.
    iIntros "(Hpre & Htype & Hcell & Hpost)".
    iFrame "Hcell". iIntros "Hcell". iFrame.
  Qed.

  Local Definition stock_linkR (q : Qp) (link : QueueModel.LinkState) : Rep :=
    structR link_class q$m **
    prev_offset |-> primR Tint q$m (Vint (QueueModel.lk_prev link)).

  Definition stock_queue_tablesR (values links : ptr) (qa ql : Qp)
      (assignments : list Z) (predecessors : list QueueModel.LinkState) : mpred :=
    values |-> arrayR Tschar (fun v => primR Tschar qa$m (Vint v)) assignments **
    links |-> arrayR link_type (stock_linkR ql) predecessors.

  Definition stock_queue_localsR
      (pv pl pc pr values links counter : ptr) (cursor count : Z) : mpred :=
    pv |-> primR (Tptr Tschar) 1$m (Vptr values) **
    pl |-> primR (Tptr link_type) 1$m (Vptr links) **
    pc |-> primR Tint 1$m (Vint cursor) **
    pr |-> primR search_count_type 1$m (Vref counter) **
    counter |-> primR Tlonglong 1$m (Vint count).

  Lemma wp_stock_queue_walk ρ pv pl pc pr values links counter qa ql
      assignments predecessors cursor skipped chosen count ss K :
    _local ρ "values" = pv ->
    _local ρ "links" = pl ->
    _local ρ "cursor" = pc ->
    _local ρ "searched" = pr ->
    stock_queue_path assignments predecessors cursor skipped chosen ->
    0 <= count ->
    count + Z.of_nat skipped <= 9223372036854775807 ->
    stock_queue_localsR pv pl pc pr values links counter cursor count **
    stock_queue_tablesR values links qa ql assignments predecessors **
    (stock_queue_localsR pv pl pc pr values links counter chosen (count + Z.of_nat skipped) -*
     stock_queue_tablesR values links qa ql assignments predecessors -*
     wp_block queue_tu ρ ss K)
    |-- wp_block queue_tu ρ
      (Swhile None cursor_assigned (Sseq [advance_cursor; count_skipped; release_assert]) :: ss) K.
  Proof.
    intros Hv Hl Hc Hr Hpath Hcount Hlimit.
    set (finish := count + Z.of_nat skipped).
    set (I := fun n : nat => (
      Exists cur : Z,
        [| stock_queue_path assignments predecessors cur n chosen /\ (n <= skipped)%nat |] **
        stock_queue_localsR pv pl pc pr values links counter cur (finish - Z.of_nat n) **
        stock_queue_tablesR values links qa ql assignments predecessors **
        (stock_queue_localsR pv pl pc pr values links counter chosen finish -*
         stock_queue_tablesR values links qa ql assignments predecessors -*
         wp_block queue_tu ρ ss K))%I).
    iIntros "(Hlocals & Htables & HK)".
    iApply (wp_block_while_fuel queue_tu ρ _ _ ss K I skipped).
    - iIntros "(%cur & %Hbase & (Hv & Hl & Hc & Hr & Hcount) & [Hvals Hlinks] & HK)".
      destruct Hbase as [(Hpositive & -> & Hzero) _].
      iDestruct (arrayR_open_cell _ _ _ _ chosen 0 ltac:(lia) Hzero with "Hvals") as "[Hval Hclose]".
      iApply (wp_stock_queue_test with "[$Hv $Hc $Hval Hl Hr Hcount Hlinks Hclose HK]");
        [exact Hv|exact Hc|].
      iIntros "Hv Hc Hval". iDestruct ("Hclose" with "Hval") as "Hvals".
      replace (finish - Z.of_nat 0) with finish by lia.
      iSplitR; [iPureIntro; split; [reflexivity|apply ft_nop_seq; apply ft_nop_id]|].
      iApply ("HK" with "[Hv Hl Hc Hr Hcount] [$Hvals $Hlinks]").
      iFrame.
    - intros n.
      iIntros "(%cur & %Hstep & (Hv & Hl & Hc & Hr & Hcount) & [Hvals Hlinks] & HK)".
      destruct Hstep as [(Hpositive & value & link & Hassigned & Hval & Hlink & Hnext) Hn].
      iDestruct (arrayR_open_cell _ _ _ _ cur value ltac:(lia) Hval with "Hvals") as "[Hval Hclose]".
      iApply (wp_stock_queue_test with "[$Hv $Hc $Hval Hl Hr Hcount Hlinks Hclose HK]");
        [exact Hv|exact Hc|].
      iIntros "Hv Hc Hval". iDestruct ("Hclose" with "Hval") as "Hvals".
      iExists true. rewrite bool_decide_true //.
      iSplitR; [iPureIntro; split; [reflexivity|apply ft_nop_seq; apply ft_nop_id]|].
      set (rest := (pr |-> primR search_count_type 1$m (Vref counter) **
        counter |-> primR Tlonglong 1$m (Vint (finish - Z.of_nat (S n))) **
        pv |-> primR (Tptr Tschar) 1$m (Vptr values) **
        pl |-> primR (Tptr link_type) 1$m (Vptr links) **
        stock_queue_tablesR values links qa ql assignments predecessors **
        (stock_queue_localsR pv pl pc pr values links counter chosen finish -*
         stock_queue_tablesR values links qa ql assignments predecessors -*
         wp_block queue_tu ρ ss K))%I).
      unfold advance_cursor.
      iApply (wp_block_assign_local_int queue_tu ρ "cursor" cursor_predecessor _ _
        pc cur (QueueModel.lk_prev link) rest rest);
        [reflexivity|exact Hc| | |].
      + intros K_r. iIntros "(Hc & (Hr & Hcount & Hv & Hl & [Hvals Hlinks] & HK) & Hrhs)".
        iDestruct (arrayR_open_cell _ _ _ _ cur link ltac:(lia) Hlink with "Hlinks") as "[Hcell Hclose]".
        iEval (unfold stock_linkR; rewrite _at_sep _at_offsetR) in "Hcell".
        iDestruct "Hcell" as "[Hlink Hprev]".
        iApply (wp_stock_queue_predecessor with "[$Hl $Hc $Hlink $Hprev Hv Hvals Hr Hcount HK Hrhs Hclose]");
          [exact Hl|exact Hc|].
        iIntros "Hl Hc Hlink Hprev".
        iDestruct ("Hclose" with "[Hlink Hprev]") as "Hlinks".
        { unfold stock_linkR. rewrite _at_sep _at_offsetR. iFrame. }
        iApply ("Hrhs" with "[] Hc [Hr Hcount Hv Hl Hvals Hlinks HK]").
        { iPureIntro. apply ft_nop_seq; apply ft_nop_id. }
        unfold rest, stock_queue_tablesR. iFrame.
      + iIntros "(Hc & Hr & Hcount & Hv & Hl & Htables & HK)".
        iApply (wp_stock_queue_count with "[$Hr $Hcount Hc Hv Hl Htables HK]");
          [exact Hr|unfold finish; lia|].
        iIntros "Hr Hcount".
        iApply wp_stock_release_assert.
        iApply wp_block_nil.
        simpl.
        iNext. iExists (QueueModel.lk_prev link).
        replace (finish - Z.of_nat (S n) + 1) with (finish - Z.of_nat n) in * by lia.
        iSplitR; [iPureIntro; split; [exact Hnext|lia]|].
        unfold stock_queue_localsR. iFrame.
      + unfold rest, stock_queue_tablesR. iFrame.
    - iExists cursor.
      replace (finish - Z.of_nat skipped) with count by (unfold finish; lia).
      iFrame. iPureIntro. auto.
  Qed.

  Theorem wp_stock_queue_search pv pl pc pm pr values links counter qa ql
      assignments predecessors cursor skipped chosen count
      (Q : ptr -> epred) :
    stock_queue_path assignments predecessors cursor skipped chosen ->
    0 <= count ->
    count + Z.of_nat skipped <= 9223372036854775807 ->
    stock_queue_localsR pv pl pc pr values links counter cursor count **
    stock_queue_tablesR values links qa ql assignments predecessors **
    (Forall rp : ptr,
     stock_queue_localsR pv pl pc pr values links counter chosen (count + Z.of_nat skipped) -*
     stock_queue_tablesR values links qa ql assignments predecessors -*
     rp |-> primR Tint 1$m (Vint chosen) -* Q rp)
    |-- wp_func queue_tu queue_search_ast [pv; pl; pc; pm; pr] Q.
  Proof.
    intros Hpath Hcount Hlimit. iIntros "(Hlocals & Htables & HQ)".
    iApply wp_func_intro. unfold queue_search_ast. cbn. iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [Hlocals Htables HQ]").
    { iIntros (rt). iApply Kmeth_to_Kcleanup. }
    iApply wp_stock_release_assert.
    iApply (wp_stock_queue_walk with "[$Hlocals $Htables HQ]");
      [reflexivity|reflexivity|reflexivity|reflexivity|exact Hpath|exact Hcount|exact Hlimit|].
    iIntros "Hlocals Htables".
    set (L := stock_queue_localsR pv pl pc pr values links counter chosen (count + Z.of_nat skipped)).
    set (T := stock_queue_tablesR values links qa ql assignments predecessors).
    iApply (wp_block_return_int queue_tu _ cursor_read [] (Kmeth Q) chosen
      (L ** T ** (Forall rp : ptr, L -* T -* rp |-> primR Tint 1$m (Vint chosen) -* Q rp))%I);
      [reflexivity|reflexivity| |].
    - intros K_e. iIntros "(((Hv & Hl & Hc & Hr & Hcount) & Htables & HQ) & HK)".
      iApply (wp_op_local_int with "[$Hc Hv Hl Hr Hcount Htables HQ HK]"); [reflexivity|].
      iIntros "Hc". iApply ("HK" with "[] [Hv Hl Hc Hr Hcount Htables HQ]").
      { iPureIntro. apply ft_nop_id. }
      iIntros (rp) "Hrp". iApply Kmeth_val_ret.
      iApply ("HQ" with "[Hv Hl Hc Hr Hcount] Htables Hrp").
      iFrame.
    - iFrame.
  Qed.
End Walk.

Definition link_vec_class : globname := "CaDiCaL::Vec<CaDiCaL::Link>"%cpp_name.
Definition link_vec_data_name : obj_name := "CaDiCaL::Vec<CaDiCaL::Link>::data()"%cpp_name.
Definition indexed_buffer_read_on (is_const : bool) (cls : globname) (element : type) (field : ident) :=
  Ecast Cl2r (Emember true
    (Ethis (Tptr (if is_const then Tconst (Tnamed cls) else Tnamed cls)))
    (field_name.Id field) false (Tptr element)).
Definition indexed_buffer_read := indexed_buffer_read_on false.

Definition link_vec_buf_read := indexed_buffer_read link_vec_class link_type "buf".
Definition link_vec_data_ast : Method :=
  Build_Method (Tptr link_type) link_vec_class QM [] CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq [Sreturn (Some link_vec_buf_read)]))).

Lemma link_vec_data_in_tu :
  cadical_core_cpp.source.(symbols) !! link_vec_data_name = Some (Omethod link_vec_data_ast).
Proof. vm_compute. reflexivity. Qed.

Definition link_vec_index_name : obj_name :=
  "CaDiCaL::Vec<CaDiCaL::Link>::operator[](unsigned long)"%cpp_name.
Definition indexed_buffer_method (cls : globname) (element : type) (field argument : ident)
    (exn : exception_spec.t) : Method :=
  Build_Method (Tref element) cls QM [(argument, Tulong)]%pstring CC_C Ar_Definite exn
    (Some (UserDefined (Sseq [release_assert; Sreturn (Some
      (Esubscript (indexed_buffer_read cls element field)
        (Ecast Cl2r (Evar argument Tulong)) element))]))).

Definition link_vec_index_ast :=
  indexed_buffer_method link_vec_class link_type "buf" "i" exception_spec.MayThrow.

Lemma link_vec_index_in_tu :
  cadical_core_cpp.source.(symbols) !! link_vec_index_name = Some (Omethod link_vec_index_ast).
Proof. vm_compute. reflexivity. Qed.

Lemma stock_queue_link_layout :
  is_Some (queue_tu.(types) !! link_class) /\
  queue_tu.(types) !! link_class = cadical_core_cpp.source.(types) !! link_class.
Proof. vm_compute. split; [eexists |]; reflexivity. Qed.

Section LinkVector.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition indexed_bufferR (cls : globname) (element : type) (field : ident)
      (qs qf : Qp) (buffer : ptr) : Rep :=
    structR cls qs$m **
    (@o_field σ (Field cls (field_name.Id field))) |->
      primR (Tptr element) qf$m (Vptr buffer).

  Definition link_vec_bufferR := indexed_bufferR link_vec_class link_type "buf".

  Lemma wp_indexed_buffer_read_on tu ρ is_const cls element field this buffer qs qf K :
    erase_qualifiers element = element ->
    _this ρ = this ->
    this |-> indexed_bufferR cls element field qs qf buffer **
    (this |-> indexed_bufferR cls element field qs qf buffer -* K (Vptr buffer) FreeTemps.id)
    |-- wp_operand tu ρ (indexed_buffer_read_on is_const cls element field) K.
  Proof.
    intros Helement Hthis. iIntros "[Hvec HK]". unfold indexed_buffer_read_on.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    assert (Hshape : arrow_aggregate_type true
      (decltype_of_expr (Ethis (Tptr (if is_const then Tconst (Tnamed cls) else Tnamed cls)))) =
      Some (Lvalue, (if is_const then QC else QM), cls)) by (destruct is_const; reflexivity).
    iApply wp_lval_member; [exact Hshape|].
    iEval (unfold indexed_bufferR; rewrite _at_sep _at_offsetR) in "Hvec".
    iDestruct "Hvec" as "[Hst Hbuf]".
    iApply (wp_this_read_arrow _ _ cls this qs is_const with "[$Hst Hbuf HK]");
      [exact Hthis|].
    iIntros "Hst".
    assert (Hmember : erase_qualifiers (type_of
      (Emember true
        (Ethis (Tptr (if is_const then Tconst (Tnamed cls) else Tnamed cls)))
        (field_name.Id field) false (Tptr element))) = Tptr element).
    { destruct is_const; change (Tptr (erase_qualifiers element) = Tptr element);
        now rewrite Helement. }
    assert (Hptr : erase_qualifiers (Tptr element) = Tptr element) by (simpl; congruence).
    iDestruct (observe (reference_to (Tptr element)
      (this ,, @o_field σ (Field cls (field_name.Id field)))) with "Hbuf") as "#Hbufref".
    cbn [read_decl erase_qualifiers].
    iSplitR; [rewrite ?Hptr ?Helement; iExact "Hbufref"|].
    iExists (Vptr buffer). iSplit.
    - iExists (cQp.mk false qf). rewrite Hmember. iFrame "Hbuf".
    - iApply ("HK" with "[Hst Hbuf]").
      unfold indexed_bufferR. rewrite _at_sep _at_offsetR. iFrame.
  Qed.

  Definition wp_indexed_buffer_read tu ρ := wp_indexed_buffer_read_on tu ρ false.

  Theorem wp_link_vec_data (this buffer : ptr) qs qf (Q : ptr -> epred) :
    this |-> link_vec_bufferR qs qf buffer **
    (Forall rp : ptr, this |-> link_vec_bufferR qs qf buffer -*
      rp |-> primR (Tptr link_type) 1$m (Vptr buffer) -* Q rp)
    |-- wp_method cadical_core_cpp.source link_vec_data_ast [this] Q.
  Proof.
    iIntros "[Hvec HQ]". iApply wp_method_intro.
    unfold link_vec_data_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (result).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_indexed_buffer_read cadical_core_cpp.source _ link_vec_class link_type "buf"
      with "[$Hvec HQ]"); [reflexivity|reflexivity|].
    iIntros "Hvec Hresult".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hresult".
    iApply (ft_nop_id cadical_core_cpp.source). iNext.
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. simpl. iNext.
    iApply ("HQ" with "Hvec Hresult").
  Qed.

  Lemma wp_unsigned_index_arg tu ρ argument pi q index K :
    _local ρ argument = pi ->
    pi |-> primR Tulong q$m (Vint index) **
    (pi |-> primR Tulong q$m (Vint index) -* K (Vint index) FreeTemps.id)
    |-- wp_operand tu ρ (Ecast Cl2r (Evar argument Tulong)) K.
  Proof.
    intros Hlocal. iIntros "[Hi HK]".
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_var. rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tulong pi) with "Hi") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vint index). iSplit.
    - iExists (cQp.mk false q). iFrame "Hi".
    - iApply ("HK" with "Hi").
  Qed.

  Theorem wp_indexed_buffer_method tu cls element field argument exn (this buffer pi : ptr) qs qf qi
      (index : Z) (Q : ptr -> epred) :
    erase_qualifiers element = element ->
    this |-> indexed_bufferR cls element field qs qf buffer **
    pi |-> primR Tulong qi$m (Vint index) **
    reference_to element (buffer .[ element ! index ]) **
    (Forall rp : ptr,
       this |-> indexed_bufferR cls element field qs qf buffer -*
       pi |-> primR Tulong qi$m (Vint index) -*
       rp |-> primR (Tref element) 1$m (Vref (buffer .[ element ! index ])) -* Q rp)
    |-- wp_method tu (indexed_buffer_method cls element field argument exn) [this; pi] Q.
  Proof.
    intros Helement.
    iIntros "(Hvec & Hi & #Hslot & HQ)".
    iApply wp_method_intro. unfold indexed_buffer_method. cbn. iNext. iApply wp_seq.
    iApply wp_stock_release_assert.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (result).
    iApply wp_initialize_intro.
    cbn [qual_norm].
    iApply wp_glval_lval; [reflexivity|].
    iApply (wp_lval_subscript _ _ _ true Prvalue _ element); [reflexivity|].
    iApply eval2_intro. iSplit.
    - unfold wp_ptr, wp_int.
      iApply (wp_indexed_buffer_read tu _ cls element field with "[$Hvec Hi HQ]"); [exact Helement|reflexivity|].
      iIntros "Hvec". iExists buffer. iSplitR; [done|].
      iApply (wp_unsigned_index_arg tu _ argument with "[$Hi Hvec HQ]"); [unfold _local; simpl; case_decide; congruence|].
      iIntros "Hi". iExists index. iSplitR; [done|].
      iSplitR; [rewrite Helement; iExact "Hslot"|rewrite ?Helement].
      iIntros "Hresult".
      iApply (ft_nop_seq _ _ _ (ft_nop_id tu) (ft_nop_id tu)).
      iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
      iModIntro. simpl. iNext. iApply ("HQ" with "Hvec Hi Hresult").
    - unfold wp_ptr, wp_int.
      iApply (wp_unsigned_index_arg tu _ argument with "[$Hi Hvec HQ]"); [unfold _local; simpl; case_decide; congruence|].
      iIntros "Hi". iExists index. iSplitR; [done|].
      iApply (wp_indexed_buffer_read tu _ cls element field with "[$Hvec Hi HQ]"); [exact Helement|reflexivity|].
      iIntros "Hvec". iExists buffer. iSplitR; [done|].
      iSplitR; [rewrite Helement; iExact "Hslot"|rewrite ?Helement].
      iIntros "Hresult".
      iApply (ft_nop_seq _ _ _ (ft_nop_id tu) (ft_nop_id tu)).
      iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
      iModIntro. simpl. iNext. iApply ("HQ" with "Hvec Hi Hresult").
  Qed.

  Definition wp_link_vec_index this buffer pi qs qf qi index Q :=
    wp_indexed_buffer_method cadical_core_cpp.source link_vec_class link_type "buf" "i"
      exception_spec.MayThrow this buffer pi qs qf qi index Q eq_refl.

  Corollary wp_call_link_vec_index (this buffer pi : ptr) qs qf qi (index : Z)
      (Q : ptr -> epred) :
    denoteModule cadical_core_cpp.source **
    this |-> link_vec_bufferR qs qf buffer **
    pi |-> primR Tulong qi$m (Vint index) **
    reference_to link_type (buffer .[ link_type ! index ]) **
    (Forall rp : ptr,
       this |-> link_vec_bufferR qs qf buffer -*
       pi |-> primR Tulong qi$m (Vint index) -*
       rp |-> primR (Tref link_type) 1$m (Vref (buffer .[ link_type ! index ])) -* Q rp)
    |-- wp_mfptr (Tnamed link_vec_class)
      (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite (Tref link_type) [Tulong])))
      (_global link_vec_index_name) [this; pi] Q.
  Proof.
    iIntros "(#Hmodule & Hvec & Hi & #Hslot & HQ)".
    iApply (denoteModule_wp_mfptr _ _ link_vec_index_ast _ _ [Tulong]);
      [exact link_vec_index_in_tu|reflexivity|eexists; reflexivity|].
    iFrame "Hmodule".
    iApply (wp_link_vec_index with "[$Hvec $Hi $Hslot $HQ]").
  Qed.
End LinkVector.
