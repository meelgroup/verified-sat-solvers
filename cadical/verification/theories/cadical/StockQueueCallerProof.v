From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From CaDiCaLVerif.ast Require Import cadical_core_cpp cadical_stock_queue_caller_cpp.
From CaDiCaLVerif.spec Require Import QueueModel StockQueueOrder.
From CaDiCaLVerif.cadical Require Import BrickTac QueueProof VarWatchProof StockQueueSearchProof
  StockQueueLinkProof StockQueueCursorProof StockQueueTableProof StockQueueBumpProof.

Open Scope Z_scope.

Definition stock_caller_tu := cadical_stock_queue_caller_cpp.source.
Definition stock_internal_class : globname := "CaDiCaL::Internal"%cpp_name.
Definition stock_stamp_vector_class : globname :=
  Ninst "std::__1::vector"%cpp_name
    [Atype Tlonglong; Atype (Tnamed (Ninst "std::__1::allocator"%cpp_name [Atype Tlonglong]))].
Definition stock_stamp_index_name : obj_name :=
  Nscoped stock_stamp_vector_class (Nop function_qualifiers.N OOSubscript [Tulong]).
Definition stock_stamp_index_ast : Method :=
  indexed_buffer_method stock_stamp_vector_class Tlonglong "__begin_" "__n"
    exception_spec.NoThrow.

Lemma stock_stamp_index_in_tu :
  stock_caller_tu.(symbols) !! stock_stamp_index_name = Some (Omethod stock_stamp_index_ast).
Proof. vm_compute. reflexivity. Qed.

Lemma stock_queue_methods_in_caller_tu :
  stock_caller_tu.(symbols) !! queue_dequeue_name = Some (Omethod queue_dequeue_ast) /\
  stock_caller_tu.(symbols) !! queue_enqueue_name = Some (Omethod queue_enqueue_ast) /\
  stock_caller_tu.(symbols) !! link_vec_index_name = Some (Omethod link_vec_index_ast).
Proof. vm_compute. repeat split; reflexivity. Qed.

Lemma stock_queue_layouts_in_caller_tu :
  stock_caller_tu.(types) !! queue_cls = cadical_core_cpp.source.(types) !! queue_cls /\
  stock_caller_tu.(types) !! link_class = cadical_core_cpp.source.(types) !! link_class /\
  stock_caller_tu.(types) !! link_vec_class = cadical_core_cpp.source.(types) !! link_vec_class.
Proof. vm_compute. repeat split; reflexivity. Qed.

Definition stock_stamp_index_type :=
  Tfunction (@FunctionType type CC_C Ar_Definite (Tref Tlonglong) [Tulong]).
Local Definition stock_btab :=
  Emember true (Ethis (Tptr (Tnamed stock_internal_class))) (field_name.Id "btab")
    false (Tnamed stock_stamp_vector_class).
Definition stock_stamp_slot (index : Expr) :=
  Eoperator_call OOSubscript (operator_impl.MFunc stock_stamp_index_name Direct stock_stamp_index_type)
    [stock_btab; index].

Local Definition stock_this := Ethis (Tptr (Tnamed stock_internal_class)).
Local Definition stock_field (field : ident) (ty : type) :=
  Emember true stock_this (field_name.Id field) false ty.
Local Definition stock_idx (ty : type) := Ecast Cl2r (Evar "idx" ty).
Local Definition stock_idx_unsigned (ty : type) := Ecast (Cintegral Tulong) (stock_idx ty).
Local Definition stock_bump_stamp_cell := stock_stamp_slot (stock_idx_unsigned (Tconst Tint)).
Local Definition stock_update_stamp_read :=
  Ecast Cl2r (stock_stamp_slot (stock_idx_unsigned Tint)).
Local Definition stock_values_read is_const :=
  indexed_buffer_read_on is_const stock_internal_class Tschar "vals".
Local Definition stock_value_slot is_const index :=
  Esubscript (stock_values_read is_const) index Tschar.
Local Definition stock_value_read is_const index :=
  Ecast Cl2r (stock_value_slot is_const index).
Local Definition stock_bump_assignment := stock_value_read false (stock_idx (Tconst Tint)).
Local Definition stock_bump_unassigned :=
  Eunop Unot (Ecast Cint2bool stock_bump_assignment) Tbool.

Definition stock_bump_queue_name : obj_name := "CaDiCaL::Internal::bump_queue(int)"%cpp_name.
Definition stock_update_queue_name : obj_name :=
  "CaDiCaL::Internal::update_queue_unassigned(int)"%cpp_name.
Definition stock_vidx_name : obj_name := "CaDiCaL::Internal::vidx(int) const"%cpp_name.
Local Definition stock_lit := Ecast Cl2r (Evar "lit" Tint).
Definition stock_val_name : obj_name := "CaDiCaL::Internal::val(int) const"%cpp_name.
Definition stock_val_ast : Method :=
  Build_Method Tschar stock_internal_class QC [("lit", Tint)]%pstring CC_C Ar_Definite
    exception_spec.MayThrow (Some (UserDefined (Sseq
      [release_assert; release_assert; release_assert;
       Sreturn (Some (stock_value_read true stock_lit))]))).

Lemma stock_val_in_tu :
  stock_caller_tu.(symbols) !! stock_val_name = Some (Omethod stock_val_ast).
Proof. vm_compute. reflexivity. Qed.

Local Definition stock_lit_negative := Ebinop Blt stock_lit (Eint 0 Tint) Tbool.
Local Definition stock_abs := Eif stock_lit_negative (Eunop Uminus stock_lit Tint) stock_lit Tint.
Definition stock_vidx_ast :=
  Build_Method Tint stock_internal_class QC [("lit", Tint)]%pstring CC_C Ar_Definite
    exception_spec.MayThrow (Some (UserDefined (Sseq
      [release_assert; release_assert; Sdecl [Dvar "idx" Tint (Some stock_abs)];
       release_assert; Sreturn (Some (stock_idx Tint))]))).

Lemma stock_vidx_in_tu :
  stock_caller_tu.(symbols) !! stock_vidx_name = Some (Omethod stock_vidx_ast).
Proof. vm_compute. reflexivity. Qed.

Local Definition stock_stats_class : globname := "CaDiCaL::Stats"%cpp_name.
Local Definition stock_method_call (name : obj_name) (rty : type) (obj arg : Expr) :=
  Emember_call true (inl (name, Direct, Tfunction (@FunctionType type CC_C Ar_Definite rty [Tint])))
    obj [arg].
Local Definition stock_const_this :=
  Ecast (Cnoop (Tptr (Tconst (Tnamed stock_internal_class)))) stock_this.
Local Definition stock_vidx_call := stock_method_call stock_vidx_name Tint stock_const_this stock_lit.
Local Definition stock_bind_idx := Sdecl [Dvar "idx" (Tconst Tint) (Some stock_vidx_call)].
Local Definition stock_queue_field := stock_field "queue" (Tnamed queue_cls).
Local Definition stock_links_field := stock_field "links" (Tnamed link_vec_class).
Local Definition stock_link_index := Ecast (Cintegral Tulong) stock_vidx_call.
Local Definition stock_link_lookup := stock_vec_object_slot stock_links_field stock_link_index.
Definition stock_link_name : obj_name := "CaDiCaL::Internal::link(int)"%cpp_name.
Definition stock_link_ast : Method :=
  Build_Method (Tref link_type) stock_internal_class QM [("lit", Tint)]%pstring CC_C Ar_Definite
    exception_spec.MayThrow (Some (UserDefined (Sseq [Sreturn (Some stock_link_lookup)]))).

Lemma stock_link_in_tu :
  stock_caller_tu.(symbols) !! stock_link_name = Some (Omethod stock_link_ast).
Proof. vm_compute. reflexivity. Qed.

Local Definition stock_bump_idx := stock_idx (Tconst Tint).
Local Definition stock_bump_link_slot :=
  stock_vec_object_slot stock_links_field (stock_idx_unsigned (Tconst Tint)).
Local Definition stock_bump_tail_test :=
  Eunop Unot (Ecast Cint2bool
    (Ecast Cl2r (Emember false stock_bump_link_slot (field_name.Id "next") false Tint))) Tbool.
Local Definition stock_bump_tail_if :=
  Sif None None stock_bump_tail_test (Sreturn None) Sskip.
Local Definition stock_bump_move (method : obj_name) :=
  Sexpr (queue_mutation_call method stock_queue_field stock_links_field stock_bump_idx).
Local Definition stock_queue_cell (member : ident) (ty : type) :=
  Emember false stock_queue_field (field_name.Id member) false ty.
Local Definition stock_queue_store (member : ident) (ty : type) (value : Expr) :=
  Sexpr (Eassign (stock_queue_cell member ty) value ty).
Local Definition stock_clock_cell :=
  Emember false (stock_field "stats" (Tnamed stock_stats_class))
    (field_name.Id "vars_bumped") false Tlonglong.
Local Definition stock_next_stamp := Ecast Cl2r (Epreinc stock_clock_cell Tlonglong).
Local Definition stock_bump_stamp_write := Eassign stock_bump_stamp_cell stock_next_stamp Tlonglong.
Local Definition stock_no_log := Sdo (Sseq []) (Ecast Cint2bool (Eint 0 Tint)).
Local Definition stock_cursor_update_call :=
  stock_method_call stock_update_queue_name Tvoid stock_this (stock_idx (Tconst Tint)).
Local Definition stock_cursor_if :=
  Sif None None stock_bump_unassigned (Sexpr stock_cursor_update_call) Sskip.
Local Definition stock_bump_after_move :=
  [release_assert; Sexpr stock_bump_stamp_write; stock_no_log; stock_cursor_if].
Local Definition stock_void_method (arg : ident) (body : list Stmt) :=
  Build_Method Tvoid stock_internal_class QM [(arg, Tint)]%pstring CC_C Ar_Definite
    exception_spec.MayThrow (Some (UserDefined (Sseq body))).
Definition stock_update_queue_ast :=
  stock_void_method "idx" [release_assert; release_assert;
    stock_queue_store "unassigned" Tint (stock_idx Tint);
    stock_queue_store "bumped" Tlonglong stock_update_stamp_read;
    stock_no_log].
Definition stock_bump_queue_ast :=
  stock_void_method "lit" ([release_assert; stock_bind_idx; stock_bump_tail_if;
    stock_bump_move queue_dequeue_name; stock_bump_move queue_enqueue_name] ++ stock_bump_after_move).

Lemma stock_bump_caller_body :
  stock_caller_tu.(symbols) !! stock_bump_queue_name = Some (Omethod stock_bump_queue_ast) /\
  stock_caller_tu.(symbols) !! stock_update_queue_name = Some (Omethod stock_update_queue_ast).
Proof. vm_compute. split; reflexivity. Qed.

Section LiteralIndex.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_abs ρ (pl : ptr) q lit K :
    _local ρ "lit" = pl ->
    -2147483647 <= lit <= 2147483647 ->
    pl |-> primR Tint q$m (Vint lit) **
    (Forall ft : FreeTemps.t, [| ft_nop stock_caller_tu ft |] -*
      pl |-> primR Tint q$m (Vint lit) -* K (Vint (Z.abs lit)) ft)
    |-- wp_operand stock_caller_tu ρ stock_abs K.
  Proof.
    intros Hlocal Hlit.
    assert (Hbound : int_bound lit) by (unfold int_bound; lia).
    assert (Hneg_bound : int_bound (-lit)) by (unfold int_bound; lia).
    set (P := (pl |-> primR Tint q$m (Vint lit))%I).
    iIntros "[Hlit HK]". unfold stock_abs.
    iApply wp_operand_condition. unfold wp_test, stock_lit_negative.
    iApply (wp_op_cmp_int stock_caller_tu ρ Blt stock_lit (Eint 0 Tint)
      lit 0 (bool_decide (lit < 0)) P with "[$Hlit HK]");
      [reflexivity|reflexivity|exact Hbound|apply int_bound_0|reflexivity| | |].
    - intros K_l. iIntros "[Hlit HK]".
      unfold stock_lit. iApply (wp_op_local_int with "[$Hlit HK]"); [exact Hlocal|].
      iIntros "Hlit". iApply ("HK" with "[] Hlit"). iPureIntro. apply ft_nop_id.
    - intros K_z. iIntros "[Hlit HK]".
      iApply (wp_op_int _ _ 0); [exact int_bound_0|].
      iApply ("HK" with "[] Hlit"). iPureIntro. apply ft_nop_id.
    - iIntros (ft Hft) "Hlit". cbn [is_true].
      destruct (bool_decide (lit < 0)) eqn:Hsign.
      + apply bool_decide_eq_true_1 in Hsign.
        replace (Z.abs lit) with (-lit) by lia.
        iApply (wp_op_neg_int stock_caller_tu ρ stock_lit lit FreeTemps.id P P
          with "[$Hlit HK]"); [reflexivity|exact Hbound|exact Hneg_bound| |].
        * intros K_l. unfold stock_lit. now apply wp_op_local_int.
        * iIntros "Hlit". iApply ("HK" with "[] Hlit").
          iPureIntro. apply ft_nop_seq; [apply ft_nop_id|exact Hft].
      + apply bool_decide_eq_false_1 in Hsign.
        replace (Z.abs lit) with lit by lia.
        unfold stock_lit. iApply (wp_op_local_int with "[$Hlit HK]"); [exact Hlocal|].
        iIntros "Hlit". iApply ("HK" with "[] Hlit").
        iPureIntro. apply ft_nop_seq; [apply ft_nop_id|exact Hft].
  Qed.

  (** The literal index is the absolute value of a representable literal
      other than the minimum signed int. *)
  Theorem wp_stock_vidx (this pl : ptr) q lit (Q : ptr -> epred) :
    -2147483647 <= lit <= 2147483647 ->
    pl |-> primR Tint q$m (Vint lit) **
    (Forall rp : ptr,
      pl |-> primR Tint q$m (Vint lit) -* rp |-> primR Tint 1$m (Vint (Z.abs lit)) -* Q rp)
    |-- wp_method stock_caller_tu stock_vidx_ast [this; pl] Q.
  Proof.
    intros Hlit. iIntros "[Hlit HQ]".
    iApply wp_method_intro. unfold stock_vidx_ast. cbn. iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [Hlit HQ]").
    { iIntros (rt). iApply Kmeth_to_Kcleanup. }
    iApply wp_stock_release_assert. iApply wp_stock_release_assert.
    set (P := (pl |-> primR Tint q$m (Vint lit) **
      (Forall rp : ptr,
         pl |-> primR Tint q$m (Vint lit) -* rp |-> primR Tint 1$m (Vint (Z.abs lit)) -* Q rp))%I).
    iApply (wp_block_decl_int stock_caller_tu _ "idx" stock_abs _ _ P);
      [reflexivity| |unfold P; iFrame].
    intros addr K_e. iIntros "([Hlit HQ] & Hnext)".
    iApply (wp_stock_abs with "[$Hlit HQ Hnext]"); [reflexivity|exact Hlit|].
    iIntros (ft Hft) "Hlit".
    iApply ("Hnext" $! (Z.abs lit) ft with "[%] [Hlit HQ]"); [exact Hft|].
    iIntros "Hidx". iApply wp_stock_release_assert.
    iApply (wp_block_return_int stock_caller_tu _ _ [] _ (Z.abs lit)
      (P ** addr |-> primR Tint 1$m (Vint (Z.abs lit)))%I);
      [reflexivity|reflexivity| |unfold P; iFrame].
    intros K_ret. iIntros "(([Hlit HQ] & Hidx) & Hret)".
    unfold stock_idx.
    iApply (wp_op_local_int with "[$Hidx Hlit HQ Hret]"); [reflexivity|].
    iIntros "Hidx".
    iApply ("Hret" with "[] [Hlit HQ Hidx]").
    - iPureIntro. apply ft_nop_id.
    - iIntros (rp) "Hresult". unfold Kdel_int. simpl.
      iSplitR; [done|].
      iSplitL "Hidx"; [iExists (Z.abs lit); iExact "Hidx"|].
      iApply Kmeth_val_ret. iApply ("HQ" with "Hlit Hresult").
  Qed.

  Lemma wp_stock_const_int_call tu ρ (this pl : ptr) qo ql lit arg
      name m ret result (P : mpred) K :
    language_version tu = lang_version.Cpp17 ->
    _this ρ = this -> _local ρ arg = pl ->
    stock_caller_tu.(symbols) !! name = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tconst (Tnamed stock_internal_class))
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite ret [Tint]))) ->
    is_Some m.(m_body) ->
    let call := stock_method_call name ret stock_const_this (Ecast Cl2r (Evar arg Tint)) in
    erase_qualifiers (type_of call) = ret ->
    q_const (qual_norm (fun quals _ => quals) (type_of call)) = false ->
    (forall (pa : ptr) (Q : ptr -> epred),
       this |-> structR stock_internal_class qo$m ** P **
       pa |-> primR Tint 1$m (Vint lit) **
       (Forall rp : ptr, this |-> structR stock_internal_class qo$m -* P -*
          pa |-> primR Tint 1$m (Vint lit) -*
          rp |-> tptsto_fuzzyR ret 1$m (Vint result) -* Q rp)
       |-- wp_method stock_caller_tu m [this; pa] Q) ->
    denoteModule stock_caller_tu **
    this |-> structR stock_internal_class qo$m ** P **
    pl |-> primR Tint ql$m (Vint lit) **
    (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -*
      this |-> structR stock_internal_class qo$m -* P -*
      pl |-> primR Tint ql$m (Vint lit) -* K (Vint result) ft)
    |-- wp_operand tu ρ call K.
  Proof.
    intros Hversion Hthis Hl Hsym Htype [body Hbody]. cbn zeta.
    intros Hret Hmutable Hmethod.
    iIntros "(#Hmod & Hobj & HP & Hlit & HK)".
    unfold stock_method_call. iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hver : language_version tu = lang_version.Cpp17) by exact Hversion.
    rewrite Hver. iIntros "_". unfold wp_args. cbn.
    unfold WPE.Mseq. cbn [read_arrow].
    unfold stock_const_this, stock_this. iApply wp_operand_cast_noop.
    iApply wp_operand_this. rewrite Hthis.
    iDestruct (structR_reference_to with "Hobj") as "#Href".
    iDestruct (observe (valid_ptr this) with "Href") as "#Hvalid".
    iDestruct (observe [| aligned_ptr_ty (Tnamed stock_internal_class) this |]
      with "Href") as %Halign.
    iSplitR; [iExact "Hvalid"|].
    iSplitR.
    { rewrite has_type_ptr'. iFrame "Hvalid". iPureIntro.
      apply (proj2 (aligned_ptr_ty_erase_qualifiers _ _)). exact Halign. }
    iSplitR; [rewrite reference_to_erase; iExact "Href"|].
    iIntros (pre post argument Hargs).
    destruct pre as [|e [|e' ?]]; inversion Hargs; subst post argument; simpl.
    iIntros (pa). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_op_local_int with "[$Hlit Hobj HP HK]"); [exact Hl|].
    iIntros "Hlit Harg".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
    unfold dispatch. iNext.
    unfold wp_mfptr. rewrite -Htype.
    iDestruct (observe [| stock_caller_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iDestruct (denoteModule_denoteSymbol _ _ _ Hsym with "Hmod") as "#Hmethod".
    iEval (unfold denoteSymbol; rewrite Hbody _at_as_Rep) in "Hmethod".
    iDestruct (method_at_ok stock_caller_tu Hmodel m (_global name)
      with "Hmethod") as "Hcall".
    iApply "Hcall".
    iApply (Hmethod with "[$Hobj $HP $Harg Hlit HK]").
    iIntros (rp) "Hobj HP Harg Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy tu
        (zip_with (fun '(ty, _) p => (ty, p)) [(Tint, Ecast Cl2r (Evar arg Tint))] [pa])) =
      (FreeTemps.delete None Tint pa >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    iApply primR_destroy_val_int. iSplitL "Harg"; [iExact "Harg"|].
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists (Vint result). iSplitL "Hret"; [rewrite Hret Hmutable; iExact "Hret"|].
    iApply ("HK" with "[] Hobj HP Hlit").
    iPureIntro. rewrite -Hdestroy. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Theorem wp_stock_vidx_call ρ (this pl : ptr) qo ql lit K :
    _this ρ = this -> _local ρ "lit" = pl -> -2147483647 <= lit <= 2147483647 ->
    denoteModule stock_caller_tu **
    this |-> structR stock_internal_class qo$m **
    pl |-> primR Tint ql$m (Vint lit) **
    (Forall ft : FreeTemps.t, [| ft_nop stock_caller_tu ft |] -*
      this |-> structR stock_internal_class qo$m -*
      pl |-> primR Tint ql$m (Vint lit) -* K (Vint (Z.abs lit)) ft)
    |-- wp_operand stock_caller_tu ρ stock_vidx_call K.
  Proof.
    intros Hthis Hl Hlit. iIntros "(#Hmod & Hobj & Hlit & HK)".
    unfold stock_vidx_call, stock_lit.
    iApply (wp_stock_const_int_call _ ρ this pl qo ql lit "lit"
      stock_vidx_name stock_vidx_ast Tint (Z.abs lit) True%I
      with "[$Hmod $Hobj $Hlit HK]");
      [reflexivity|exact Hthis|exact Hl|apply stock_vidx_in_tu|reflexivity|eexists; reflexivity|reflexivity|reflexivity| |].
    - intros pa Q. iIntros "(Hobj & _ & Harg & HK)".
      iApply (wp_stock_vidx this pa 1 lit with "[$Harg Hobj HK]"); [exact Hlit|].
      iIntros (rp) "Harg Hret".
      iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hret".
      iApply ("HK" with "Hobj [] Harg Hret"). done.
    - iIntros (ft Hft) "Hobj _ Hlit".
      iApply ("HK" with "[%] Hobj Hlit"); exact Hft.
  Qed.

  (** The original leading declaration supplies the read-only queue
      index to the rest of the method and retains its scope cleanup. *)
  Theorem wp_stock_bind_idx ρ (this pl : ptr) qo ql lit ss K :
    _this ρ = this -> _local ρ "lit" = pl -> -2147483647 <= lit <= 2147483647 ->
    denoteModule stock_caller_tu **
    this |-> structR stock_internal_class qo$m **
    pl |-> primR Tint ql$m (Vint lit) **
    (Forall pi : ptr,
      this |-> structR stock_internal_class qo$m -*
      pl |-> primR Tint ql$m (Vint lit) -*
      pi |-> primR Tint (cQp.mk true 1) (Vint (Z.abs lit)) -*
      wp_block stock_caller_tu (Rbind "idx" pi ρ) ss
        (Kfree stock_caller_tu
          (FreeTemps.id >*> FreeTemps.delete (Some "idx"%pstring) (Tconst Tint) pi)%free K))
    |-- wp_block stock_caller_tu ρ (release_assert :: stock_bind_idx :: ss) K.
  Proof.
    intros Hthis Hl Hlit. iIntros "(#Hmod & Hobj & Hlit & HK)".
    iApply wp_stock_release_assert.
    rewrite (wp_block_unfold stock_caller_tu ρ (stock_bind_idx :: ss) K).
    unfold stock_bind_idx. rewrite wp_decls_eq /=.
    iModIntro. iNext. iIntros (pi).
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    iApply (wp_stock_vidx_call with "[$Hmod $Hobj $Hlit HK]"); [exact Hthis|exact Hl|exact Hlit|].
    iIntros (ft Hft) "Hobj Hlit Hi".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hi".
    iApply Hft. do 2 iModIntro. iNext. iModIntro.
    iApply ("HK" with "Hobj Hlit Hi").
  Qed.
End LiteralIndex.

Section StampVector.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_stamp_vectorR := indexed_bufferR stock_stamp_vector_class Tlonglong "__begin_".
  Definition stock_btab_offset := @o_field σ (Field stock_internal_class (field_name.Id "btab")).

  Theorem wp_call_stock_stamp_index (vec buffer pi : ptr) qs qf qi (index : Z) (Q : ptr -> epred) :
    denoteModule stock_caller_tu **
    vec |-> stock_stamp_vectorR qs qf buffer **
    pi |-> primR Tulong qi$m (Vint index) **
    reference_to Tlonglong (buffer .[ Tlonglong ! index ]) **
    (Forall rp : ptr,
      vec |-> stock_stamp_vectorR qs qf buffer -*
      pi |-> primR Tulong qi$m (Vint index) -*
      rp |-> primR (Tref Tlonglong) 1$m (Vref (buffer .[ Tlonglong ! index ])) -* Q rp)
    |-- wp_mfptr (Tnamed stock_stamp_vector_class) (normalize_type stock_stamp_index_type)
      (_global stock_stamp_index_name) [vec; pi] Q.
  Proof.
    iIntros "(#Hmodule & Hvec & Hi & #Hslot & HQ)".
    iApply (denoteModule_wp_mfptr _ _ stock_stamp_index_ast _ _ [Tulong]);
      [exact stock_stamp_index_in_tu|reflexivity|eexists; reflexivity|].
    iFrame "Hmodule".
    iApply (wp_indexed_buffer_method stock_caller_tu stock_stamp_vector_class Tlonglong
      "__begin_" "__n" exception_spec.NoThrow with "[$Hvec $Hi $Hslot $HQ]"); reflexivity.
  Qed.

  (** The caller reaches the timestamp in the real vector through the
      embedded btab field and the selected SDK's unchecked subscript. *)
  Theorem wp_stock_stamp_slot ρ expression (this buffer : ptr) qo qs qf index (P : mpred) K :
    _this ρ = this ->
    type_of expression = Tulong ->
    (forall K_e, P **
      (Forall ft : FreeTemps.t, [| ft_nop stock_caller_tu ft |] -* P -* K_e (Vint index) ft)
      |-- wp_operand stock_caller_tu ρ expression K_e) ->
    denoteModule stock_caller_tu **
    this |-> structR stock_internal_class qo$m **
    (this ,, stock_btab_offset) |-> stock_stamp_vectorR qs qf buffer **
    reference_to Tlonglong (buffer .[ Tlonglong ! index ]) **
    P **
    (Forall ft : FreeTemps.t, [| ft_nop stock_caller_tu ft |] -*
      this |-> structR stock_internal_class qo$m -*
      (this ,, stock_btab_offset) |-> stock_stamp_vectorR qs qf buffer -*
      P -* K (buffer .[ Tlonglong ! index ]) ft)
    |-- wp_lval stock_caller_tu ρ (stock_stamp_slot expression) K.
  Proof.
    intros Hthis Htype Hindex.
    iIntros "(#Hmodule & Hinternal & Hvec & #Hslot & HP & HK)".
    unfold stock_stamp_slot. iApply wp_lval_operator_call.
    unfold wp_operator_call. iIntros "_". unfold wp_mcall. iIntros "_".
    cbn [stock_stamp_index_type]. unfold wp_args. cbn.
    unfold WPE.Mseq. cbn [read_arrow].
    unfold stock_btab. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow _ _ stock_internal_class this qo false with "[$Hinternal Hvec HP HK]");
      [exact Hthis|].
    iIntros "Hinternal". cbn [read_decl erase_qualifiers].
    iEval (unfold stock_stamp_vectorR, indexed_bufferR; rewrite !_at_sep) in "Hvec".
    iDestruct "Hvec" as "[Hvec_struct Hvec_begin]".
    iDestruct (structR_reference_to with "Hvec_struct") as "#Href".
    iSplitR; [iExact "Href"|].
    iAssert ((this ,, stock_btab_offset) |-> stock_stamp_vectorR qs qf buffer)%I
      with "[Hvec_struct Hvec_begin]" as "Hvec".
    { unfold stock_stamp_vectorR, indexed_bufferR. rewrite !_at_sep. iFrame. }
    iIntros (pre post argument Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post argument; simpl.
    iIntros (p).
    iApply wp_initialize_intro_val; [unfold can_init; now rewrite Htype|reflexivity|].
    cbn [qual_norm].
    iApply (Hindex with "[$HP Hinternal Hvec HK]").
    iIntros (ft Hft) "HP Harg".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
    unfold dispatch. iNext.
    iApply (wp_call_stock_stamp_index with "[$Hmodule $Hvec $Harg $Hslot Hinternal HP HK]").
    iIntros (r) "Hvec Harg Hres".
    assert (Hdestroy :
      FreeTemps.seqs_rev
        (early_destroy stock_caller_tu
          (zip_with (fun '(ty, _) address => (ty, address)) [(Tulong, expression)] [p])) =
      (FreeTemps.delete None Tulong p >*> FreeTemps.id)%free) by reflexivity.
    change (p :: drop 0 [] : list ptr) with [p].
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    rewrite destroy_val_unfold /=. iApply anyR_wp_destroy_prim_val; [done|].
    iEval (rewrite primR_anyR) in "Harg". iSplitL "Harg"; [iExact "Harg"|].
    iApply interp_intro_id.
    iExists (buffer .[ Tlonglong ! index ]). iFrame "Hres".
    iApply ("HK" with "[] Hinternal Hvec HP").
    iPureIntro. repeat apply ft_nop_seq; first [exact Hft|apply ft_nop_id].
  Qed.
End StampVector.

Section BumpExpressions.
  Context `{Σ : cpp_logic} {σ : genv}.

  Lemma wp_stock_embedded_references {tu} ρ (this : ptr) field cls K :
    _this ρ = this ->
    let addr := this ,, @o_field σ (Field stock_internal_class (field_name.Id field)) in
    reference_to (Tnamed stock_internal_class) this **
    reference_to (Tnamed cls) addr **
    K addr FreeTemps.id
    |-- wp_lval tu ρ (stock_field field (Tnamed cls)) K.
  Proof.
    intros Hthis. cbn zeta. iIntros "(#Hobj & #Href & HK)".
    unfold stock_field, stock_this. iApply wp_lval_member; [reflexivity|].
    cbn [read_arrow]. iApply wp_operand_this. rewrite Hthis.
    iDestruct (observe (valid_ptr this) with "Hobj") as "#Hvalid".
    iSplitR; [iExact "Hvalid"|].
    iSplitR; [iExact "Hobj"|]. cbn [read_decl erase_qualifiers].
    iSplitR; [iExact "Href"|]. iExact "HK".
  Qed.

  Local Lemma wp_stock_embedded_field_ref ρ (this : ptr) field cls qobj K :
    _this ρ = this ->
    let addr := this ,, @o_field σ (Field stock_internal_class (field_name.Id field)) in
    this |-> structR stock_internal_class qobj$m **
    reference_to (Tnamed cls) addr **
    (this |-> structR stock_internal_class qobj$m -* K addr FreeTemps.id)
    |-- wp_lval stock_caller_tu ρ (stock_field field (Tnamed cls)) K.
  Proof.
    intros Hthis. cbn zeta. iIntros "(Hobj & #Href & HK)".
    iDestruct (structR_reference_to with "Hobj") as "#Hobj_ref".
    iApply (wp_stock_embedded_references with "[$Hobj_ref $Href Hobj HK]"); [exact Hthis|].
    iSplitR; [done|]. iApply ("HK" with "Hobj").
  Qed.

  (** Both the queue and link vector are embedded fields of the stock
      solver. Passing either field to a helper preserves its storage. *)
  Lemma wp_stock_embedded_field ρ (this : ptr) field cls qobj qfield K :
    _this ρ = this ->
    let addr := this ,, @o_field σ (Field stock_internal_class (field_name.Id field)) in
    this |-> structR stock_internal_class qobj$m **
    addr |-> structR cls qfield$m **
    (this |-> structR stock_internal_class qobj$m -*
      addr |-> structR cls qfield$m -* K addr FreeTemps.id)
    |-- wp_lval stock_caller_tu ρ (stock_field field (Tnamed cls)) K.
  Proof.
    intros Hthis. cbn zeta. iIntros "(Hobj & Hfield & HK)".
    iDestruct (structR_reference_to with "Hfield") as "#Href".
    iApply (wp_stock_embedded_field_ref with "[$Hobj $Href Hfield HK]"); [exact Hthis|].
    iIntros "Hobj".
    iApply ("HK" with "Hobj Hfield").
  Qed.

  Local Lemma wp_stock_const_idx ρ pi q index K :
    _local ρ "idx" = pi ->
    pi |-> primR Tint q (Vint index) **
    (pi |-> primR Tint q (Vint index) -* K (Vint index) FreeTemps.id)
    |-- wp_operand stock_caller_tu ρ (stock_idx (Tconst Tint)) K.
  Proof.
    intros Hlocal. iIntros "[Hi HK]".
    unfold stock_idx. iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_var. rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tint pi) with "Hi") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vint index). iSplit.
    - iExists q. iFrame "Hi".
    - iApply ("HK" with "Hi").
  Qed.

  Definition stock_bump_btabR (this pi buffer : ptr) qo qs qf qi index : mpred :=
    this |-> structR stock_internal_class qo$m **
    (this ,, stock_btab_offset) |-> stock_stamp_vectorR qs qf buffer **
    pi |-> primR Tint qi (Vint index).

  (** The writable [btab[idx]] location in the conflict bump. *)
  Local Lemma wp_stock_bump_stamp_cell ρ (this pi buffer : ptr) qo qs qf qi index K :
    _this ρ = this -> _local ρ "idx" = pi -> 0 <= index -> int_bound index ->
    denoteModule stock_caller_tu **
    reference_to Tlonglong (buffer .[ Tlonglong ! index ]) **
    stock_bump_btabR this pi buffer qo qs qf qi index **
    (Forall ft : FreeTemps.t, [| ft_nop stock_caller_tu ft |] -*
      stock_bump_btabR this pi buffer qo qs qf qi index -*
      K (buffer .[ Tlonglong ! index ]) ft)
    |-- wp_lval stock_caller_tu ρ stock_bump_stamp_cell K.
  Proof.
    intros Hthis Hi Hnonneg Hbound.
    iIntros "(#Hmodule & #Hslot & (Hthis & Hvec & Hi) & HK)".
    unfold stock_bump_stamp_cell.
    iApply (wp_stock_stamp_slot ρ _ this buffer qo qs qf index
      (pi |-> primR Tint qi (Vint index))%I with
      "[$Hmodule $Hthis $Hvec $Hslot $Hi HK]");
      [exact Hthis|reflexivity| |].
    - intros K_e. unfold stock_idx_unsigned.
      iApply (wp_stock_positive_index_cast stock_caller_tu ρ (stock_idx (Tconst Tint)) index);
        [reflexivity|exact Hnonneg|exact Hbound|].
      intros K_int. iIntros "[Hi HK]".
      iApply (wp_stock_const_idx with "[$Hi HK]"); [exact Hi|].
      iIntros "Hi". iApply ("HK" with "[] Hi"). iPureIntro. apply ft_nop_id.
    - iIntros (ft Hft) "Hthis Hvec Hi".
      iApply ("HK" with "[] [$Hthis $Hvec $Hi]"). iPureIntro. exact Hft.
  Qed.

  (** The cursor update reloads the selected timestamp from the same
      vector. The lookup leaves the vector and its contents intact. *)
  Theorem wp_stock_update_stamp_read ρ (this pi buffer : ptr)
      qo qs qf qi qa index stamps value K :
    _this ρ = this -> _local ρ "idx" = pi -> 0 <= index -> int_bound index ->
    stamps !! Z.to_nat index = Some value ->
    let cells := (buffer |-> arrayR Tlonglong (fun z => primR Tlonglong qa (Vint z)) stamps)%I in
    let args := stock_bump_btabR this pi buffer qo qs qf qi$m index in
    denoteModule stock_caller_tu ** args ** cells **
    (Forall ft : FreeTemps.t, [| ft_nop stock_caller_tu ft |] -* args -* cells -*
      K (Vint value) ft)
    |-- wp_operand stock_caller_tu ρ stock_update_stamp_read K.
  Proof.
    intros Hthis Hi Hnonneg Hbound Hlookup. cbn zeta.
    iIntros "(#Hmodule & (Hthis & Hvec & Hi) & Harray & HK)".
    iDestruct (arrayR_open_cell _ _ _ _ _ _ Hnonneg Hlookup with "Harray") as "[Hcell Hclose]".
    iDestruct (observe (reference_to Tlonglong (buffer .[ Tlonglong ! index ]))
      with "Hcell") as "#Hslot".
    unfold stock_update_stamp_read.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_stamp_slot ρ _ this buffer qo qs qf index
      (pi |-> primR Tint qi$m (Vint index))%I with
      "[$Hmodule $Hthis $Hvec $Hslot $Hi Hcell Hclose HK]");
      [exact Hthis|reflexivity| |].
    - intros K_e. unfold stock_idx_unsigned.
      iApply (wp_stock_positive_index_cast stock_caller_tu ρ (stock_idx Tint) index);
        [reflexivity|exact Hnonneg|exact Hbound|].
      intros K_int. unfold stock_idx. iIntros "[Hi HK]".
      iApply (wp_op_local_int with "[$Hi HK]"); [exact Hi|].
      iIntros "Hi". iApply ("HK" with "[] Hi"). iPureIntro. apply ft_nop_id.
    - iIntros (ft Hft) "Hthis Hvec Hi".
      iExists (Vint value). iSplit.
      + iExists qa. iFrame "Hcell".
      + iApply ("HK" with "[%] [$Hthis $Hvec $Hi] [Hcell Hclose]"); [exact Hft|].
        iApply ("Hclose" with "Hcell").
  Qed.

  Definition stock_stats_offset := @o_field σ (Field stock_internal_class (field_name.Id "stats")).
  Definition stock_vars_bumped_offset := @o_field σ (Field stock_stats_class (field_name.Id "vars_bumped")).
  Definition stock_bump_clock (this : ptr) := this ,, stock_stats_offset ,, stock_vars_bumped_offset.

  Definition stock_bump_clockR (this : ptr) qo qs qc value : mpred :=
    this |-> structR stock_internal_class qo$m **
    (this ,, stock_stats_offset) |-> structR stock_stats_class qs$m **
    stock_bump_clock this |-> primR Tlonglong qc (Vint value).

  (** The clock field read and incremented by the conflict bump. *)
  Local Lemma wp_stock_bump_clock_cell ρ (this : ptr) qo qs qc value K :
    _this ρ = this ->
    stock_bump_clockR this qo qs qc value **
    (stock_bump_clockR this qo qs qc value -* K (stock_bump_clock this) FreeTemps.id)
    |-- wp_lval stock_caller_tu ρ stock_clock_cell K.
  Proof.
    intros Hthis.
    iIntros "((Hobj & Hstats & Hclock) & HK)".
    unfold stock_clock_cell, stock_field, stock_this.
    iApply wp_lval_member; [reflexivity|]. cbn [read_arrow].
    iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_member; [reflexivity|]. cbn [read_arrow].
    iApply (wp_this_read_arrow _ _ stock_internal_class this qo false
      with "[$Hobj Hstats Hclock HK]"); [exact Hthis|].
    iIntros "Hobj".
    cbn [read_decl erase_qualifiers].
    iDestruct (structR_reference_to with "Hstats") as "#Hstats_ref".
    iSplitR; [iExact "Hstats_ref"|].
    iDestruct (observe (reference_to Tlonglong (stock_bump_clock this)) with "Hclock") as "#Hclock_ref".
    iSplitR; [iExact "Hclock_ref"|].
    iApply ("HK" with "[$Hobj $Hstats $Hclock]").
  Qed.

  Local Lemma wp_stock_next_stamp ρ (this : ptr) qo qs old K :
    _this ρ = this ->
    -9223372036854775808 <= old < 9223372036854775807 ->
    stock_bump_clockR this qo qs 1$m old **
    (stock_bump_clockR this qo qs 1$m (old + 1) -* K (Vint (old + 1)) FreeTemps.id)
    |-- wp_operand stock_caller_tu ρ stock_next_stamp K.
  Proof.
    intros Hthis Hbounds. iIntros "[Hclock HK]".
    unfold stock_next_stamp. iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_preinc. unfold pre_op.
    iApply (wp_stock_bump_clock_cell with "[$Hclock HK]"); [exact Hthis|].
    iIntros "(Hobj & Hstats & Hclock)".
    iExists (Vint old), (Vint (old + 1)). iSplit.
    - iSplit; [|done].
      unfold inc_dec_op. cbn [type_of erase_qualifiers is_arithmetic promote_integral].
      iExists (Vint old), (Vint (old + 1)). iSplit.
      { iPureIntro. apply stock_conv_longlong; [reflexivity|lia]. }
      iSplit.
      { iLeft. iPureIntro. eapply eval_add; try reflexivity; apply stock_longlong_type; lia. }
      iPureIntro. apply stock_conv_longlong; [reflexivity|lia].
    - iFrame "Hclock". iIntros "Hclock".
      iExists (Vint (old + 1)). iSplit.
      + iExists (cQp.mk false 1). iFrame "Hclock".
      + iApply ("HK" with "[$Hobj $Hstats $Hclock]").
  Qed.

  Local Definition stock_stamp_arrayR (buffer : ptr) (stamps : list Z) :=
    (buffer |-> arrayR Tlonglong (fun z => primR Tlonglong 1$m (Vint z)) stamps)%I.

  Local Lemma stock_stamp_array_open_write (buffer : ptr) (stamps : list Z) index old :
    0 <= index -> stamps !! Z.to_nat index = Some old ->
    stock_stamp_arrayR buffer stamps |--
    buffer .[ Tlonglong ! index ] |-> primR Tlonglong 1$m (Vint old) **
    (Forall new : Z,
      buffer .[ Tlonglong ! index ] |-> primR Tlonglong 1$m (Vint new) -*
      stock_stamp_arrayR buffer (<[Z.to_nat index := new]> stamps)).
  Proof.
    intros Hindex Hlookup.
    set (i := Z.to_nat index).
    assert (Hof : index = Z.of_nat i) by lia.
    unfold stock_stamp_arrayR.
    rewrite (arrayR_cell _ _ _ i old index Hof Hlookup) !_at_sep !_at_offsetR.
    iIntros "(Hpre & Htype & Hcell & Hpost)".
    iFrame "Hcell". iIntros (new) "Hcell".
    assert (Hnew : <[i := new]> stamps !! i = Some new)
      by (apply list_lookup_insert_eq; eapply lookup_lt_Some; exact Hlookup).
    rewrite (arrayR_cell _ _ _ i new index Hof Hnew).
    assert (Htake : forall xs j, take j (<[j := new]> xs) = take j xs).
    { induction xs as [|x xs IH]; intros [|j]; simpl; auto. now rewrite IH. }
    assert (Hdrop : forall xs j, drop (S j) (<[j := new]> xs) = drop (S j) xs).
    { induction xs as [|x xs IH]; intros [|j]; simpl; auto. }
    rewrite Htake Hdrop !_at_sep !_at_offsetR. iFrame.
  Qed.

  Definition stock_stamp_stateR (this pi buffer : ptr) qo qs qv qf qi index clock stamps : mpred :=
    stock_bump_btabR this pi buffer qo qv qf qi index **
    (this ,, stock_stats_offset) |-> structR stock_stats_class qs$m **
    stock_bump_clock this |-> primR Tlonglong 1$m (Vint clock) **
    stock_stamp_arrayR buffer stamps.

  (** The original C++ caller statement increments its clock and writes
      exactly one timestamp in the physical vector. *)
  Theorem wp_stock_bump_stamp_write ρ (this pi buffer : ptr) qo qs qv qf qi
      index clock stamps old ss K :
    _this ρ = this -> _local ρ "idx" = pi ->
    0 <= index -> int_bound index ->
    -9223372036854775808 <= clock < 9223372036854775807 ->
    stamps !! Z.to_nat index = Some old ->
    denoteModule stock_caller_tu **
    stock_stamp_stateR this pi buffer qo qs qv qf qi index clock stamps **
    (stock_stamp_stateR this pi buffer qo qs qv qf qi index (clock + 1)
       (<[Z.to_nat index := clock + 1]> stamps) -* wp_block stock_caller_tu ρ ss K)
    |-- wp_block stock_caller_tu ρ (release_assert :: Sexpr stock_bump_stamp_write :: ss) K.
  Proof.
    intros Hthis Hi Hindex Hibound Hclock_bound Hlookup.
    iIntros "(#Hmodule & ((Hobj & Hvec & Hi) & Hstats & Hclock & Harr) & HK)".
    iApply wp_stock_release_assert.
    rewrite (wp_block_unfold stock_caller_tu ρ (Sexpr stock_bump_stamp_write :: ss) K).
    iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard, stock_bump_stamp_write. cbn [valcat_of is_bf_glvalue].
    iApply wp_lval_assign.
    assert (Hver : language_version stock_caller_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver /=. unfold WPE.Mseq.
    iApply (wp_stock_next_stamp ρ this qo qs clock
      with "[Hobj Hstats Hclock Hvec Hi Harr HK]"); [exact Hthis|exact Hclock_bound|].
    iSplitL "Hobj Hstats Hclock"; [unfold stock_bump_clockR; iFrame|].
    iIntros "(Hobj & Hstats & Hclock)".
    iDestruct (stock_stamp_array_open_write _ _ _ _ Hindex Hlookup with "Harr")
      as "[Hcell Hclose]".
    iDestruct (observe (reference_to Tlonglong (buffer .[ Tlonglong ! index ]))
      with "Hcell") as "#Hslot".
    iApply (wp_stock_bump_stamp_cell ρ this pi buffer qo qv qf qi index
      with "[$Hmodule $Hslot Hobj Hvec Hi Hstats Hclock Hcell Hclose HK]");
      [exact Hthis|exact Hi|exact Hindex|exact Hibound|].
    iSplitL "Hobj Hvec Hi"; [unfold stock_bump_btabR; iFrame|].
    iIntros (ft Hft) "Hargs".
    iEval (rewrite primR_anyR) in "Hcell". iFrame "Hcell".
    iIntros "Hcell". iEval (rewrite tptsto_fuzzyR_intro tptsto_fuzzyR_Vxxx_primR //) in "Hcell".
    iDestruct ("Hclose" with "Hcell") as "Harr".
    iApply (ft_nop_seq _ _ _ Hft (ft_nop_id stock_caller_tu)).
    cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono.
    iApply ("HK" with "[$Hargs $Hstats $Hclock $Harr]").
  Qed.

  (** The conditional uses the actual byte assignment at the selected slot.
      The zero test controls whether the bump updates the cached cursor. *)
  Local Lemma wp_stock_value_read ρ (this values : ptr) is_const index_e qo qf qa index value
      (P : mpred) K :
    _this ρ = this ->
    subscript_scheme (stock_values_read is_const) index_e = Some (true, Prvalue, Tschar) ->
    valcat_of (stock_value_slot is_const index_e) = Lvalue ->
    type_of (stock_value_slot is_const index_e) = Tschar ->
    (forall K_i, P ** (P -* K_i (Vint index) FreeTemps.id)
      |-- wp_operand stock_caller_tu ρ index_e K_i) ->
    let V := (this |-> indexed_bufferR stock_internal_class Tschar "vals" qo qf values)%I in
    let A := (values .[ Tschar ! index ] |-> primR Tschar qa (Vint value))%I in
    V ** P ** A **
    (V -* P -* A -* K (Vint value) (FreeTemps.id >*> FreeTemps.id)%free)
    |-- wp_operand stock_caller_tu ρ (stock_value_read is_const index_e) K.
  Proof.
    intros Hthis Hscheme Hcat Hty Hindex. cbn zeta. iIntros "(Hvals & HP & Hcell & HK)".
    iDestruct (observe (reference_to Tschar (values .[ Tschar ! index ]))
      with "Hcell") as "#Href".
    unfold stock_value_read. iApply wp_operand_cast_l2r_prim.
    rewrite Hty. iApply wp_glval_lval; [exact Hcat|].
    unfold stock_value_slot.
    iApply (wp_lval_subscript _ _ _ true Prvalue _ Tschar); [exact Hscheme|].
    iApply eval2_intro. iSplit.
    - unfold wp_ptr, wp_int, stock_values_read.
      iApply (wp_indexed_buffer_read_on stock_caller_tu _ is_const stock_internal_class Tschar "vals"
        with "[$Hvals HP Hcell HK]"); [reflexivity|exact Hthis|].
      iIntros "Hvals". iExists values. iSplitR; [done|].
      iApply (Hindex with "[$HP Hvals Hcell HK]").
      iIntros "HP". iExists index. iSplitR; [done|].
      iSplitR; [iExact "Href"|]. iExists (Vint value). iSplit.
      + iExists qa. iFrame "Hcell".
      + iApply ("HK" with "Hvals HP Hcell").
    - unfold wp_ptr, wp_int, stock_values_read.
      iApply (Hindex with "[$HP Hvals Hcell HK]").
      iIntros "HP". iExists index. iSplitR; [done|].
      iApply (wp_indexed_buffer_read_on stock_caller_tu _ is_const stock_internal_class Tschar "vals"
        with "[$Hvals HP Hcell HK]"); [reflexivity|exact Hthis|].
      iIntros "Hvals". iExists values. iSplitR; [done|].
      iSplitR; [iExact "Href"|]. iExists (Vint value). iSplit.
      + iExists qa. iFrame "Hcell".
      + iApply ("HK" with "Hvals HP Hcell").
  Qed.

  Theorem wp_stock_bump_unassigned ρ (this pi values : ptr) qo qf qi qa index value K :
    _this ρ = this -> _local ρ "idx" = pi ->
    let V := (this |-> indexed_bufferR stock_internal_class Tschar "vals" qo qf values)%I in
    let I := (pi |-> primR Tint qi (Vint index))%I in
    let A := (values .[ Tschar ! index ] |-> primR Tschar qa (Vint value))%I in
    V ** I ** A **
    (V -* I -* A -* K (Vbool (negb (bool_decide (value <> 0))))
      (FreeTemps.id >*> FreeTemps.id)%free)
    |-- wp_operand stock_caller_tu ρ stock_bump_unassigned K.
  Proof.
    intros Hthis Hi. cbn zeta. iIntros "(Hvals & Hi & Hcell & HK)".
    unfold stock_bump_unassigned, stock_bump_assignment.
    iApply wp_operand_unop. iApply wp_operand_cast_int2bool.
    iApply (wp_stock_value_read ρ this values false (stock_idx (Tconst Tint))
      qo qf qa index value (pi |-> primR Tint qi (Vint index))%I
      with "[$Hvals $Hi $Hcell HK]");
      [exact Hthis|reflexivity|reflexivity|reflexivity| |].
    - intros K_i. now apply wp_stock_const_idx.
    - iIntros "Hvals Hi Hcell".
      iExists (Vbool (negb (bool_decide (value <> 0)))).
      iSplitR; [iPureIntro; apply eval_not_bool|].
      iApply ("HK" with "Hvals Hi Hcell").
  Qed.

  (** The stock signed literal lookup reads the byte at the signed
      offset from [vals]. Its contract covers both literal polarities. *)
  Theorem wp_stock_val (this pl values : ptr) qo qf ql qa lit value (Q : ptr -> epred) :
    let V := (this |-> indexed_bufferR stock_internal_class Tschar "vals" qo qf values)%I in
    let L := (pl |-> primR Tint ql$m (Vint lit))%I in
    let A := (values .[ Tschar ! lit ] |-> primR Tschar qa (Vint value))%I in
    V ** L ** A **
    (Forall rp : ptr, V -* L -* A -* rp |-> primR Tschar 1$m (Vint value) -* Q rp)
    |-- wp_method stock_caller_tu stock_val_ast [this; pl] Q.
  Proof.
    cbn zeta. iIntros "(Hvals & Hlit & Hcell & HQ)".
    iApply wp_method_intro. unfold stock_val_ast. cbn. iNext. iApply wp_seq.
    iApply wp_stock_release_assert. iApply wp_stock_release_assert. iApply wp_stock_release_assert.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_value_read _ this values true stock_lit qo qf qa lit value
      (pl |-> primR Tint ql$m (Vint lit))%I with "[$Hvals $Hlit $Hcell HQ]");
      [reflexivity|reflexivity|reflexivity|reflexivity| |].
    - intros K_lit. unfold stock_lit. now apply wp_op_local_int.
    - iIntros "Hvals Hlit Hcell Hresult".
      iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hresult".
      iApply (ft_nop_seq _ _ _ (ft_nop_id stock_caller_tu) (ft_nop_id stock_caller_tu)).
      iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
      iModIntro. simpl. iNext.
      iApply ("HQ" with "Hvals Hlit Hcell Hresult").
  Qed.
  Theorem wp_stock_val_call tu ρ (this pl values : ptr) qo qf ql qa arg lit value K :
    language_version tu = lang_version.Cpp17 ->
    _this ρ = this -> _local ρ arg = pl ->
    let V := (this |-> indexed_bufferR stock_internal_class Tschar "vals" qo qf values)%I in
    let L := (pl |-> primR Tint ql$m (Vint lit))%I in
    let A := (values .[ Tschar ! lit ] |-> primR Tschar qa (Vint value))%I in
    denoteModule stock_caller_tu ** V ** L ** A **
    (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* V -* L -* A -* K (Vint value) ft)
    |-- wp_operand tu ρ
      (stock_method_call stock_val_name Tschar stock_const_this (Ecast Cl2r (Evar arg Tint))) K.
  Proof.
    intros Hversion Hthis Hlocal. cbn zeta.
    iIntros "(#Hmod & Hv & Hlit & Hbyte & HK)".
    set (F := ((this ,, @o_field σ (Field stock_internal_class (field_name.Id "vals"))) |->
      primR (Tptr Tschar) qf$m (Vptr values))%I).
    set (A := (values .[ Tschar ! lit ] |-> primR Tschar qa (Vint value))%I).
    set (V := (this |-> indexed_bufferR stock_internal_class Tschar "vals" qo qf values)%I).
    assert (Hvals : V ⊣⊢ this |-> structR stock_internal_class qo$m ** F).
    { unfold V, F, indexed_bufferR. rewrite _at_sep _at_offsetR. reflexivity. }
    iEval (rewrite Hvals) in "Hv". iDestruct "Hv" as "[Hobj Hfield]".
    iApply (wp_stock_const_int_call tu ρ this pl qo ql lit arg
      stock_val_name stock_val_ast Tschar value (F ** A)%I
      with "[$Hmod $Hobj $Hlit $Hfield $Hbyte HK]");
      [exact Hversion|exact Hthis|exact Hlocal|apply stock_val_in_tu|reflexivity|
       eexists; reflexivity|reflexivity|reflexivity| |].
    - intros pa Q. iIntros "(Hobj & [Hfield Hbyte] & Harg & HK)".
      iApply (wp_stock_val this pa values qo qf 1 qa lit value
        with "[$Harg $Hbyte Hobj Hfield HK]").
      iSplitL "Hobj Hfield"; [rewrite /indexed_bufferR _at_sep _at_offsetR; iFrame|].
      iIntros (rp) "Hv Harg Hbyte Hret".
      iEval (rewrite /indexed_bufferR _at_sep _at_offsetR) in "Hv".
      iDestruct "Hv" as "[Hobj Hfield]".
      iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hret".
      iApply ("HK" with "Hobj [$Hfield $Hbyte] Harg Hret").
    - iIntros (ft Hft) "Hobj [Hfield Hbyte] Hlit".
      iApply ("HK" with "[%] [Hobj Hfield] Hlit Hbyte"); [exact Hft|].
      rewrite Hvals. iFrame.
  Qed.
End BumpExpressions.

Section ReleaseLogging.
  Context `{Σ : cpp_logic} {σ : genv}.

  Lemma wp_stock_no_log {tu} ρ ss K :
    wp_block tu ρ ss K |-- wp_block tu ρ (stock_no_log :: ss) K.
  Proof.
    iIntros "H".
    rewrite (wp_block_unfold tu ρ (stock_no_log :: ss) K).
    iModIntro. iNext. iModIntro.
    unfold stock_no_log. iApply wp_do_unroll.
    unfold do_unroll. iApply wp_seq. iApply wp_block_nil.
    rewrite /Kpost /Kpost_inner /=.
    unfold wp_test. iApply wp_operand_cast_int2bool.
    iApply (wp_op_int _ _ 0); [exact int_bound_0|].
    iApply (ft_nop_id tu).
    rewrite /Kloop /Kloop_inner /Kseq /Kseq_inner /=.
    iApply wp_block_fupd_mono. iExact "H".
  Qed.
End ReleaseLogging.

Section CursorUpdate.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_queue_address (this : ptr) :=
    this ,, @o_field σ (Field stock_internal_class (field_name.Id "queue")).
  Local Definition stock_queue_field_address_of this field :=
    stock_queue_address this ,, @o_field σ (Field queue_cls (field_name.Id field)).

  Local Lemma wp_stock_store_queue_field ρ (this : ptr) field rank rhs old value
      qo ss K (P : mpred) :
    _this ρ = this ->
    let ty := Tnum rank Signed in
    let obj := (this |-> structR stock_internal_class qo$m)%I in
    let queue := (stock_queue_address this |-> structR queue_cls 1$m)%I in
    let fieldR z := (stock_queue_field_address_of this field |-> primR ty 1$m (Vint z))%I in
    (forall K_e, denoteModule stock_caller_tu ** obj ** P **
      (Forall ft : FreeTemps.t, [| ft_nop stock_caller_tu ft |] -* obj -* P -* K_e (Vint value) ft)
      |-- wp_operand stock_caller_tu ρ rhs K_e) ->
    denoteModule stock_caller_tu ** obj ** P ** queue ** fieldR old **
    (obj -* P -* queue -* fieldR value -* wp_block stock_caller_tu ρ ss K)
    |-- wp_block stock_caller_tu ρ (stock_queue_store field ty rhs :: ss) K.
  Proof.
    intros Hthis. cbn zeta. intros Hrhs.
    iIntros "(#Hmod & Hobj & HP & Hqueue & Hfield & HK)".
    rewrite (wp_block_unfold stock_caller_tu ρ
      (stock_queue_store field (Tnum rank Signed) rhs :: ss) K).
    iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard, stock_queue_store. cbn [valcat_of is_bf_glvalue].
    iApply wp_lval_assign.
    assert (Hver : language_version stock_caller_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver /=. unfold WPE.Mseq.
    iApply (Hrhs with "[$Hmod $Hobj $HP Hqueue Hfield HK]").
    iIntros (ft Hft) "Hobj HP".
    unfold stock_queue_cell, stock_queue_field.
    iApply wp_lval_member; [reflexivity|]. cbn [read_arrow].
    iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_embedded_field with "[$Hobj $Hqueue HP Hfield HK]"); [exact Hthis|].
    iIntros "Hobj Hqueue". cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to (Tnum rank Signed) (stock_queue_field_address_of this field))
      with "Hfield") as "#Hfield_ref".
    iSplitR; [iExact "Hfield_ref"|].
    iEval (rewrite primR_anyR) in "Hfield". iFrame "Hfield".
    iIntros "Hfield".
    iEval (rewrite tptsto_fuzzyR_intro tptsto_fuzzyR_Vxxx_primR //) in "Hfield".
    iApply (ft_nop_seq _ _ _ (ft_nop_id stock_caller_tu) Hft).
    cbn [Kseq Kseq_inner]. iApply wp_block_fupd_mono.
    iApply ("HK" with "Hobj HP Hqueue Hfield").
  Qed.

  Definition stock_update_queueR (this pi buffer : ptr) qo qs qf qi qa index stamps :=
    (stock_bump_btabR this pi buffer qo qs qf qi$m index **
     buffer |-> arrayR Tlonglong (fun z => primR Tlonglong qa (Vint z)) stamps)%I.

  (** Correctness of the complete release method that updates the cursor
      and its cached timestamp from the existing timestamp vector. *)
  Theorem wp_stock_update_queue_unassigned (this pi buffer : ptr)
      qo qs qf qi qa index stamps stamp (state : QueueModel.QueueState) (Q : ptr -> epred) :
    0 <= index -> int_bound index -> stamps !! Z.to_nat index = Some stamp ->
    denoteModule stock_caller_tu **
    stock_update_queueR this pi buffer qo qs qf qi qa index stamps **
    stock_queue_address this |-> cadical_queueR 1 state **
    (Forall rp : ptr,
      stock_update_queueR this pi buffer qo qs qf qi qa index stamps -*
      stock_queue_address this |-> cadical_queueR 1 (queue_with_cursor state index stamp) -*
      rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_caller_tu stock_update_queue_ast [this; pi] Q.
  Proof.
    intros Hindex Hbound Hlookup.
    iIntros "(#Hmod & ((Hobj & Htable & Hi) & Harr) & Hqueue & HQ)".
    iApply wp_method_intro. unfold stock_update_queue_ast, stock_void_method.
    cbn. iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [Hobj Htable Hi Harr Hqueue HQ]").
    { iIntros (rt). iApply Kmeth_to_Kcleanup. }
    iApply wp_stock_release_assert. iApply wp_stock_release_assert.
    iEval (unfold cadical_queueR; rewrite !_at_sep !_at_offsetR) in "Hqueue".
    iDestruct "Hqueue" as "(Hfirst & Hlast & Hcursor & Hstamp & Hst)".
    set (P := (
      (this ,, stock_btab_offset) |-> stock_stamp_vectorR qs qf buffer **
      pi |-> primR Tint qi$m (Vint index) **
      buffer |-> arrayR Tlonglong (fun z => primR Tlonglong qa (Vint z)) stamps)%I).
    iApply (wp_stock_store_queue_field _ this "unassigned" int_rank.Iint (stock_idx Tint)
      (QueueModel.q_unassigned state) index qo _ _ P
      with "[$Hmod $Hobj $Hst $Hcursor Htable Hi Harr Hfirst Hlast Hstamp HQ]");
      [reflexivity| |].
    - intros K_e. iIntros "(#Hmod & Hobj & (Htable & Hi & Harr) & HK)".
      unfold stock_idx. iApply (wp_op_local_int with "[$Hi Hobj Htable Harr HK]"); [reflexivity|].
      iIntros "Hi". iApply ("HK" with "[] Hobj [Htable Hi Harr]").
      + iPureIntro. apply ft_nop_id.
      + unfold P. iFrame.
    - iSplitL "Htable Hi Harr"; [unfold P; iFrame|].
      iIntros "Hobj HP Hst Hcursor".
      iApply (wp_stock_store_queue_field _ this "bumped" int_rank.Ilonglong stock_update_stamp_read
        (QueueModel.q_bumped state) stamp qo _ _ P
        with "[$Hmod $Hobj $HP $Hst $Hstamp Hfirst Hlast Hcursor HQ]");
        [reflexivity| |].
      + intros K_e. iIntros "(#Hmod & Hobj & (Htable & Hi & Harr) & HK)".
        iApply (wp_stock_update_stamp_read with "[$Hmod $Harr Hobj Htable Hi HK]");
          [reflexivity|reflexivity|exact Hindex|exact Hbound|exact Hlookup|].
        iSplitL "Hobj Htable Hi"; [unfold stock_bump_btabR; iFrame|].
        iIntros (ft Hft) "(Hobj & Htable & Hi) Harr".
        iApply ("HK" with "[%] Hobj [Htable Hi Harr]"); [exact Hft|].
        unfold P. iFrame.
      + iIntros "Hobj (Htable & Hi & Harr) Hst Hstamp".
        iApply wp_stock_no_log. iApply wp_block_nil.
        iApply (Kmeth_void_normal Q
          (stock_update_queueR this pi buffer qo qs qf qi qa index stamps **
           stock_queue_address this |-> cadical_queueR 1 (queue_with_cursor state index stamp))%I).
        iSplitR "HQ".
        * unfold stock_update_queueR, stock_bump_btabR, cadical_queueR, queue_with_cursor.
          rewrite !_at_sep !_at_offsetR. iFrame.
        * iIntros (rp) "[Htables Hqueue] Hresult". iApply ("HQ" with "Htables Hqueue Hresult").
  Qed.

  Local Definition stock_values_offset := @o_field σ (Field stock_internal_class (field_name.Id "vals")).

  Definition stock_cursor_inputR (this pi buffer values : ptr)
      qv qf qa qi qp qx index stamps value :=
    (this ,, stock_values_offset) |-> primR (Tptr Tschar) qp$m (Vptr values) **
    values .[ Tschar ! index ] |-> primR Tschar qx (Vint value) **
    pi |-> primR Tint qi (Vint index) **
    (this ,, stock_btab_offset) |-> stock_stamp_vectorR qv qf buffer **
    buffer |-> arrayR Tlonglong (fun z => primR Tlonglong qa (Vint z)) stamps.

  (** The final conditional in [Internal::bump_queue] checks the byte
      value and invokes the actual cursor-update method exactly on zero. *)
  Theorem wp_stock_bump_cursor_if ρ (this pi buffer values : ptr)
      qo qv qf qa qi qp qx index stamps stamp value state ss K :
    _this ρ = this -> _local ρ "idx" = pi -> 0 <= index -> int_bound index ->
    stamps !! Z.to_nat index = Some stamp ->
    let inputs := stock_cursor_inputR this pi buffer values qv qf qa qi qp qx index stamps value in
    let obj := (this |-> structR stock_internal_class qo$m)%I in
    let queue q := (stock_queue_address this |-> cadical_queueR 1 q)%I in
    let after := if negb (bool_decide (value <> 0)) then queue_with_cursor state index stamp else state in
    denoteModule stock_caller_tu ** obj ** inputs ** queue state **
    (obj -* inputs -* queue after -* wp_block stock_caller_tu ρ ss K)
    |-- wp_block stock_caller_tu ρ (stock_cursor_if :: ss) K.
  Proof.
    intros Hthis Hi Hindex Hbound Hlookup. cbn zeta.
    set (tested := negb (bool_decide (value <> 0))).
    set (post := if tested then queue_with_cursor state index stamp else state).
    set (obj := (this |-> structR stock_internal_class qo$m)%I).
    set (Qstate := fun q => (stock_queue_address this |-> cadical_queueR 1 q)%I).
    set (inputs := stock_cursor_inputR this pi buffer values qv qf qa qi qp qx index stamps value).
    set (R := (denoteModule stock_caller_tu ** obj ** inputs ** Qstate state **
      (obj -* inputs -* Qstate post -* wp_block stock_caller_tu ρ ss K))%I).
    unfold stock_cursor_if.
    iApply (wp_block_if stock_caller_tu ρ _ _ _ ss K tested R R).
    - intros K_c. iIntros "((#Hmod & Hobj & (Hvals & Hcell & Hi & Hv & Ha) & Hq & HK) & Hcond)".
      iApply (wp_stock_bump_unassigned ρ this pi values qo qp qi qx index value
        with "[$Hi $Hcell Hobj Hvals Hv Ha Hq HK Hcond]"); [exact Hthis|exact Hi|].
      iSplitL "Hobj Hvals"; [unfold indexed_bufferR; rewrite !_at_sep !_at_offsetR; iFrame|].
      iIntros "[Hobj Hvals] Hi Hcell".
      iEval (rewrite _at_offsetR) in "Hvals".
      iApply ("Hcond" with "[] [Hobj Hvals Hcell Hi Hv Ha Hq HK]").
      + iPureIntro. apply ft_nop_seq; apply ft_nop_id.
      + unfold R, inputs, stock_cursor_inputR, stock_values_offset. iFrame "#∗".
    - intros Htaken. iIntros "(#Hmod & Hobj & Hinputs & Hq & HK)".
      iApply wp_expr. iNext. unfold wp_discard, stock_cursor_update_call, stock_method_call, stock_this.
      cbn [valcat_of type_of is_value_type].
      set (P := (denoteModule stock_caller_tu ** inputs ** Qstate state)%I).
      set (After := (obj ** inputs ** Qstate (queue_with_cursor state index stamp))%I).
      iApply (wp_op_mcall1_ft stock_caller_tu ρ stock_internal_class stock_update_queue_name
        stock_update_queue_ast (AKInt index) RKVoid (stock_idx (Tconst Tint)) this qo P After
        with "[$Hmod $Hobj Hinputs Hq HK]");
        [reflexivity|exact Hthis|exact (proj2 stock_bump_caller_body)|reflexivity
        |eexists; reflexivity|reflexivity| | |].
      + intros K_i. iIntros "((#Hmod & (Hvals & Hcell & Hi & Hv & Ha) & Hq) & HK)".
        iApply (wp_stock_const_idx with "[$Hi Hvals Hcell Hv Ha Hq HK]"); [exact Hi|].
        iIntros "Hi". iApply ("HK" with "[] [Hvals Hcell Hi Hv Ha Hq]").
        * iPureIntro. apply ft_nop_id.
        * unfold P, inputs, stock_cursor_inputR. iFrame "#∗".
      + intros pa Qm. iIntros "(Hobj & Harg & (#Hmod & (Hvals & Hcell & Hi & Hv & Ha) & Hq) & HK)".
        iApply (wp_stock_update_queue_unassigned this pa buffer qo qv qf 1 qa index stamps stamp state Qm
          with "[$Hmod $Hq Hobj Harg Hv Ha Hvals Hcell Hi HK]");
          [exact Hindex|exact Hbound|exact Hlookup|].
        iSplitL "Hobj Harg Hv Ha"; [unfold stock_update_queueR, stock_bump_btabR; iFrame|].
        iIntros (rp) "((Hobj & Hv & Harg) & Ha) Hq Hret".
        iApply ("HK" with "Harg [Hobj Hvals Hcell Hi Hv Ha Hq] Hret").
        unfold After, inputs, stock_cursor_inputR. iFrame.
      + iSplitL "Hinputs Hq"; [unfold P; iFrame "#∗"|].
        iIntros (ft Hft) "(Hobj & Hinputs & Hq)".
        iApply Hft. rewrite /Kseq /Kseq_inner /=.
        iApply ("HK" with "Hobj Hinputs [Hq]").
        unfold post. rewrite Htaken. iExact "Hq".
    - intros Hskip. iApply wp_skip_seq. iIntros "(#Hmod & Hobj & Hinputs & Hq & HK)".
      iApply ("HK" with "Hobj Hinputs [Hq]").
      unfold post. rewrite Hskip. iExact "Hq".
  Qed.

  Local Definition stock_bump_valuesR (this values : ptr) qp qx index value :=
    ((this ,, stock_values_offset) |-> primR (Tptr Tschar) qp$m (Vptr values) **
     values .[ Tschar ! index ] |-> primR Tschar qx (Vint value))%I.

  (** After the successful link move, the caller writes the fresh stamp
      and reloads it for the cursor only when the assignment is zero. *)
  Theorem wp_stock_bump_after_move ρ (this pi buffer values : ptr)
      qo qs qv qf qi qp qx index clock stamps old value state ss K :
    _this ρ = this -> _local ρ "idx" = pi -> 0 <= index -> int_bound index ->
    -9223372036854775808 <= clock < 9223372036854775807 ->
    stamps !! Z.to_nat index = Some old ->
    let fresh := clock + 1 in
    let updated := <[Z.to_nat index := fresh]> stamps in
    let stampsR := stock_stamp_stateR this pi buffer qo qs qv qf qi index in
    let valuesR := stock_bump_valuesR this values qp qx index value in
    let queueR q := (stock_queue_address this |-> cadical_queueR 1 q)%I in
    let next := if value =? 0 then queue_with_cursor state index fresh else state in
    denoteModule stock_caller_tu ** stampsR clock stamps ** valuesR ** queueR state **
    (stampsR fresh updated -* valuesR -* queueR next -* wp_block stock_caller_tu ρ ss K)
    |-- wp_block stock_caller_tu ρ (stock_bump_after_move ++ ss) K.
  Proof.
    cbn zeta. intros Hthis Hi Hindex Hibound Hclock Hlookup.
    set (fresh := clock + 1).
    set (updated := <[Z.to_nat index := fresh]> stamps).
    assert (Hupdated : updated !! Z.to_nat index = Some fresh).
    { apply list_lookup_insert_eq. eapply lookup_lt_Some. exact Hlookup. }
    iIntros "(#Hmod & Hstamps & Hvalues & Hq & HK)".
    unfold stock_bump_after_move. cbn [app].
    iApply (wp_stock_bump_stamp_write ρ this pi buffer qo qs qv qf qi index clock stamps old
      with "[$Hmod $Hstamps Hvalues Hq HK]");
      [exact Hthis|exact Hi|exact Hindex|exact Hibound|exact Hclock|exact Hlookup|].
    iIntros "((Hobj & Hv & Hi) & Hstats & Hclock & Ha)".
    iApply wp_stock_no_log.
    iApply (wp_stock_bump_cursor_if ρ this pi buffer values qo qv qf (1$m) qi qp qx
      index updated fresh value state with "[$Hmod $Hobj $Hq Hvalues Hv Hi Ha Hstats Hclock HK]");
      [exact Hthis|exact Hi|exact Hindex|exact Hibound|exact Hupdated|].
    iSplitL "Hvalues Hv Hi Ha"; [unfold stock_cursor_inputR; iDestruct "Hvalues" as "[Hvals Hcell]"; iFrame|].
    iIntros "Hobj (Hval & Hcell & Hi & Hv & Ha) Hq".
    assert (Htest : negb (bool_decide (value <> 0)) = (value =? 0)%Z).
    { destruct (Z.eqb_spec value 0).
      - rewrite bool_decide_false; [reflexivity|tauto].
      - rewrite bool_decide_true; [reflexivity|assumption]. }
    iApply ("HK" with "[Hobj Hstats Hclock Hv Ha Hi] [Hval Hcell] [Hq]").
    - unfold stock_stamp_stateR, stock_bump_btabR. iFrame.
    - unfold stock_bump_valuesR. iFrame.
    - rewrite -Htest. iExact "Hq".
  Qed.
End CursorUpdate.

Record stock_bump_links_ready (state : QueueModel.QueueState) (table : list QueueModel.LinkState)
    (node older newer : QueueModel.LinkState) (index : Z) : Prop := {
  bump_index_range : 0 < index;
  bump_index_bound : int_bound index;
  bump_prev_range : 0 <= QueueModel.lk_prev node;
  bump_prev_bound : int_bound (QueueModel.lk_prev node);
  bump_next_range : 0 <= QueueModel.lk_next node;
  bump_next_bound : int_bound (QueueModel.lk_next node);
  bump_last_range : 0 <= QueueModel.q_last state;
  bump_last_bound : int_bound (QueueModel.q_last state);
  bump_prev_distinct : QueueModel.lk_prev node <> index;
  bump_next_distinct : QueueModel.lk_next node <> index;
  bump_not_last : QueueModel.lk_next node <> 0 -> index <> QueueModel.q_last state;
  bump_neighbors_distinct : QueueModel.lk_prev node <> 0 -> QueueModel.lk_next node <> 0 ->
    QueueModel.lk_prev node <> QueueModel.lk_next node;
  bump_node_lookup : table !! Z.to_nat index = Some node;
  bump_prev_lookup : QueueModel.lk_prev node <> 0 -> table !! Z.to_nat (QueueModel.lk_prev node) = Some older;
  bump_next_lookup : QueueModel.lk_next node <> 0 -> table !! Z.to_nat (QueueModel.lk_next node) = Some newer;
  bump_last_lookup : QueueModel.lk_next node <> 0 -> QueueModel.q_last state <> 0 ->
    is_Some (table !! Z.to_nat (QueueModel.q_last state));
}.

(** The native move's slot and distinctness requirements follow from a
    live variable's position on the well-formed predecessor chain. *)
Theorem stock_bump_links_ready_from_path n state table prefix index suffix :
  let links := queue_table_lookup table in
  let node := links index in
  QueueModel.queue_wf n state links ->
  List.Forall (fun v => 1 <= v <= n) (prefix ++ index :: suffix) ->
  QueueModel.predecessor_path links (QueueModel.q_last state) (prefix ++ index :: suffix) ->
  n <= 2147483647 -> (Z.to_nat n < length table)%nat ->
  stock_bump_links_ready state table node
    (links (QueueModel.lk_prev node)) (links (QueueModel.lk_next node)) index.
Proof.
  cbn zeta. intros Hwf Hranges Hpath Hmax Hlength.
  set (links := queue_table_lookup table) in *.
  set (prev := QueueModel.lk_prev (links index)).
  set (next := QueueModel.lk_next (links index)).
  pose proof Hranges as Hall. rewrite List.Forall_forall in Hall.
  assert (Hindex : 1 <= index <= n).
  { apply Hall. apply in_or_app. right. now left. }
  assert (Hlookup : forall v, 0 <= v <= n -> table !! Z.to_nat v = Some (links v)).
  { intros v Hv. assert (Hlt : (Z.to_nat v < length table)%nat).
    { apply (Nat.le_lt_trans _ (Z.to_nat n)); [apply Z2Nat.inj_le; lia|exact Hlength]. }
    apply lookup_lt_is_Some_2 in Hlt as [entry Hentry].
    unfold links, queue_table_lookup. now rewrite Hentry. }
  pose proof (QueueModel.qwf_last_range _ _ _ Hwf) as Hlast.
  pose proof (predecessor_path_at_suffix _ _ _ _ _ Hpath) as Hidx_path.
  pose proof (predecessor_path_nodup _ _ _ Hidx_path) as Hnodup.
  inversion Hnodup as [|? ? Hfresh _].
  assert (Hprev_in : prev = 0 \/ In prev suffix).
  { destruct Hidx_path as (_ & _ & Hsuffix).
    destruct suffix as [|older suffix]; simpl in Hsuffix.
    - left. exact Hsuffix.
    - right. destruct Hsuffix as (Heq & _). simpl. auto. }
  assert (Hprev : 0 <= prev <= n).
  { destruct Hprev_in as [-> | Hin]; [lia|].
    assert (1 <= prev <= n); [|lia].
    apply Hall. apply in_or_app. right. now right. }
  assert (Hpi : prev <> index).
  { destruct Hprev_in as [-> | Hin]; [lia|].
    intros Heq. apply Hfresh. now rewrite -Heq. }
  assert (Hnext_in : next = 0 \/ (1 <= next <= n /\ next <> index /\ ~ In next suffix)).
  { destruct (List.rev prefix) as [|near reversed] eqn:Hr.
    - apply (f_equal (@List.rev Z)) in Hr. rewrite List.rev_involutive /= in Hr.
      rewrite Hr /= in Hpath.
      destruct Hpath as (Htail & _ & _).
      left. unfold next. rewrite -Htail.
      apply (QueueModel.qwf_last_next _ _ _ Hwf). lia.
    - apply (f_equal (@List.rev Z)) in Hr. rewrite List.rev_involutive /= in Hr.
      rewrite Hr -app_assoc /= in Hpath, Hranges, Hall.
      assert (Hnext : next = near).
      { now apply (predecessor_path_next_points_back n state links (List.rev reversed) near index suffix). }
      rewrite Hnext. right.
      split.
      + apply Hall. apply in_or_app. right. now left.
      + pose proof (predecessor_path_at_suffix _ _ _ _ _ Hpath) as Hnear_path.
        pose proof (predecessor_path_nodup _ _ _ Hnear_path) as Hnear_dup.
        inversion Hnear_dup as [|? ? Hnear_fresh _].
        simpl in Hnear_fresh. split.
        * intros Heq. apply Hnear_fresh. left. symmetry. exact Heq.
        * intros Hin. apply Hnear_fresh. now right. }
  assert (Hnext : 0 <= next <= n) by (destruct Hnext_in as [->|(? & _)]; lia).
  assert (Hni : next <> index) by (destruct Hnext_in as [->|(_ & ? & _)]; lia).
  assert (Hnot_last : next <> 0 -> index <> QueueModel.q_last state).
  { intros Hnz Heq. apply Hnz. unfold next. rewrite Heq.
    apply (QueueModel.qwf_last_next _ _ _ Hwf). lia. }
  assert (Hpn : prev <> 0 -> next <> 0 -> prev <> next).
  { intros Hprev_nz Hnext_nz Heq.
    destruct Hprev_in as [Hdest|Hin]; [contradiction|].
    destruct Hnext_in as [Hdest|(_ & _ & Hfresh_next)]; [contradiction|].
    apply Hfresh_next. now rewrite -Heq. }
  constructor.
  - lia.
  - unfold int_bound. lia.
  - lia.
  - unfold int_bound. lia.
  - lia.
  - unfold int_bound. lia.
  - lia.
  - unfold int_bound. lia.
  - exact Hpi.
  - exact Hni.
  - exact Hnot_last.
  - exact Hpn.
  - apply Hlookup. lia.
  - intros _. apply Hlookup. exact Hprev.
  - intros _. apply Hlookup. exact Hnext.
  - intros _ _. exists (links (QueueModel.q_last state)). now apply Hlookup.
Qed.

Section GuardedMove.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Definition stock_links_address (this : ptr) :=
    this ,, @o_field σ (Field stock_internal_class (field_name.Id "links")).

  Local Definition stock_move_argsR (this pi : ptr) qo qi index :=
    (this |-> structR stock_internal_class qo$m **
     pi |-> primR Tint qi (Vint index) **
     reference_to (Tnamed queue_cls) (stock_queue_address this) **
     reference_to (Tnamed link_vec_class) (stock_links_address this))%I.

  Local Lemma stock_move_evaluations ρ (this pi : ptr) qo qi index :
    _this ρ = this -> _local ρ "idx" = pi ->
    queue_mutation_evaluations stock_caller_tu ρ
      stock_queue_field stock_links_field stock_bump_idx
      (stock_queue_address this) (stock_links_address this) index
      (stock_move_argsR this pi qo qi index).
  Proof.
    intros Hthis Hi. constructor; [reflexivity| | |].
    - intros K. iIntros "((Hobj & Hi & #Hq & #Hlinks) & HK)".
      cbn [read_arrow]. iApply wp_glval_lval; [reflexivity|].
      unfold stock_queue_field.
      iApply (wp_stock_embedded_field_ref with "[$Hobj $Hq Hi HK]"); [exact Hthis|].
      iIntros "Hobj". iApply ("HK" with "[Hobj Hi]"). unfold stock_move_argsR. iFrame "#∗".
    - intros K. iIntros "((Hobj & Hi & #Hq & #Hlinks) & HK) %p".
      iApply wp_initialize_intro. cbn [qual_norm].
      iApply wp_glval_lval; [reflexivity|].
      unfold stock_links_field.
      iApply (wp_stock_embedded_field_ref with "[$Hobj $Hlinks Hi HK]"); [exact Hthis|].
      iIntros "Hobj Harg".
      iApply ("HK" with "[Hobj Hi] Harg"). unfold stock_move_argsR. iFrame "#∗".
    - intros K. iIntros "((Hobj & Hi & #Hq & #Hlinks) & HK) %p".
      iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
      unfold stock_bump_idx.
      iApply (wp_stock_const_idx with "[$Hi Hobj HK]"); [exact Hi|].
      iIntros "Hi Harg". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
      iApply ("HK" with "[Hobj Hi] Harg"). unfold stock_move_argsR. iFrame "#∗".
  Qed.

  Local Lemma wp_stock_bump_tail_test ρ (this pi buffer : ptr) qo qi qs qf table node index K :
    _this ρ = this -> _local ρ "idx" = pi ->
    0 <= index -> int_bound index ->
    table !! Z.to_nat index = Some node ->
    denoteModule cadical_core_cpp.source **
    stock_move_argsR this pi qo qi index **
    stock_links_address this |-> link_vec_bufferR qs qf buffer **
    buffer |-> arrayR link_type queue_linkR table **
    (Forall ft : FreeTemps.t, [| ft_nop stock_caller_tu ft |] -*
      stock_move_argsR this pi qo qi index -*
      stock_links_address this |-> link_vec_bufferR qs qf buffer -*
      buffer |-> arrayR link_type queue_linkR table -*
      K (Vbool (Z.eqb (QueueModel.lk_next node) 0)) ft)
    |-- wp_operand stock_caller_tu ρ stock_bump_tail_test K.
  Proof.
    intros Hthis Hi Hindex Hbound Hnode.
    iIntros "(#Hmod & (Hobj & Hi & #Hq & #Hlinks) & Hv & Ha & HK)".
    iDestruct (arrayR_open_cell queue_linkR link_type buffer table index node Hindex Hnode
      with "Ha") as "[Hlink Hclose]".
    iEval (unfold queue_linkR; rewrite !_at_sep !_at_offsetR) in "Hlink".
    iDestruct "Hlink" as "(Hst & Hprev & Hnext)".
    iDestruct (structR_reference_to with "Hst") as "#Href".
    unfold stock_bump_tail_test. iApply wp_operand_unop.
    iApply wp_operand_cast_int2bool. iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_member; [reflexivity|]. cbn [read_arrow].
    unfold stock_bump_link_slot.
    iApply (wp_stock_vec_object_slot stock_caller_tu eq_refl ρ stock_links_field
      (stock_idx_unsigned (Tconst Tint)) (stock_links_address this) buffer qs qf index
      (this |-> structR stock_internal_class qo$m **
       reference_to (Tnamed link_vec_class) (stock_links_address this))%I
      (pi |-> primR Tint qi (Vint index))%I
      with "[$Hmod $Hobj $Hlinks $Hv $Href $Hi Hst Hprev Hnext Hclose HK]");
      [reflexivity|reflexivity| | |].
    - intros K_obj. iIntros "((Hobj & #Hlinks) & Hv & HK)".
      cbn [read_arrow]. iApply wp_glval_lval; [reflexivity|].
      unfold stock_links_field.
      iApply (wp_stock_embedded_field_ref with "[$Hobj $Hlinks Hv HK]"); [exact Hthis|].
      iIntros "Hobj". iApply ("HK" with "[$Hobj $Hlinks] Hv").
    - intros K_e. unfold stock_idx_unsigned.
      iApply (wp_stock_positive_index_cast stock_caller_tu ρ (stock_idx (Tconst Tint)) index);
        [reflexivity|assumption|assumption|].
      intros K_int. iIntros "[Hi HK]".
      iApply (wp_stock_const_idx with "[$Hi HK]"); [exact Hi|].
      iIntros "Hi". iApply ("HK" with "[] Hi"). iPureIntro. apply ft_nop_id.
    - iIntros (ft Hft) "[Hobj _] Hv Hi". cbn [read_decl erase_qualifiers].
      iDestruct (observe (reference_to Tint _) with "Hnext") as "#Hrefnext".
      iSplitR; [iExact "Hrefnext"|].
      iExists (Vint (QueueModel.lk_next node)). iSplit.
      + iExists (cQp.mk false 1). iFrame "Hnext".
      + iAssert ((buffer .[ link_type ! index ]) |-> queue_linkR node)%I
          with "[Hst Hprev Hnext]" as "Hlink".
        { unfold queue_linkR. rewrite !_at_sep !_at_offsetR. iFrame. }
        iDestruct ("Hclose" with "Hlink") as "Ha".
        iExists (Vbool (Z.eqb (QueueModel.lk_next node) 0)).
        assert (Hnot : Z.eqb (QueueModel.lk_next node) 0 =
          negb (bool_decide (QueueModel.lk_next node <> 0))).
        { destruct (Z.eqb_spec (QueueModel.lk_next node) 0).
          - rewrite bool_decide_false; [reflexivity|tauto].
          - rewrite bool_decide_true; [reflexivity|assumption]. }
        iSplitR; [iPureIntro; rewrite Hnot; apply eval_not_bool|].
        iApply ("HK" with "[] [Hobj Hi] Hv Ha").
        * iPureIntro. exact Hft.
        * unfold stock_move_argsR. iFrame "#∗".
  Qed.
  Local Definition stock_move_stateR (this buffer : ptr) qs qf q table :=
    move_stateR (stock_queue_address this) (stock_links_address this) buffer qs qf q table.

  Local Lemma stock_move_get_references (this buffer : ptr) qs qf state table :
    stock_move_stateR this buffer qs qf state table |--
    reference_to (Tnamed queue_cls) (stock_queue_address this) **
    reference_to (Tnamed link_vec_class) (stock_links_address this) **
    stock_move_stateR this buffer qs qf state table.
  Proof.
    iIntros "(Hqueue & Harray & Hvec)".
    iEval (unfold cadical_queueR; rewrite !_at_sep) in "Hqueue".
    iDestruct "Hqueue" as "(Hfirst & Hlast & Hcur & Hstamp & Hst)".
    iDestruct (structR_reference_to with "Hst") as "#Hrefq".
    iEval (unfold link_vec_bufferR, indexed_bufferR; rewrite !_at_sep) in "Hvec".
    iDestruct "Hvec" as "[Hvs Hvb]".
    iDestruct (structR_reference_to with "Hvs") as "#Hrefv".
    iFrame "Hrefq Hrefv". unfold stock_move_stateR, move_stateR,
      cadical_queueR, link_vec_bufferR, indexed_bufferR.
    rewrite !_at_sep. iFrame.
  Qed.

  (** The stock guard returns immediately at the tail. The fall-through
      executes the two original, source-checked link mutations. *)
  Local Lemma wp_stock_guarded_move ρ (this pi buffer : ptr) qo qi qs qf index
      state table node older newer ss (K : Kpred) :
    _this ρ = this -> _local ρ "idx" = pi -> drop_qualifiers (get_return_type ρ) = Tvoid ->
    stock_bump_links_ready state table node older newer index ->
    let Args := stock_move_argsR this pi qo qi index in
    let M := stock_move_stateR this buffer qs qf in
    let tail := (QueueModel.lk_next node =? 0)%Z in
    denoteModule cadical_core_cpp.source ** Args ** M state table **
    (Forall skip : bool, [| tail = skip |] -*
      if skip then Args -* M state table -* K ReturnVoid
      else Args -* M (move_to_front_queue state (queue_table_lookup table) index)
                    (bump_table state table index node older newer) -* wp_block stock_caller_tu ρ ss K)
    |-- wp_block stock_caller_tu ρ
      (stock_bump_tail_if :: stock_bump_move queue_dequeue_name :: stock_bump_move queue_enqueue_name :: ss) K.
  Proof.
    intros Hthis Hi Hret Hready. cbn zeta.
    destruct Hready as [Hpos Hbound Hprev Hprev_bound Hnext Hnext_bound Hlast Hlast_bound
      Hpi Hni Hil Hpn Hnode Holder Hnewer Htail].
    set (tail := (QueueModel.lk_next node =? 0)%Z).
    set (Args := stock_move_argsR this pi qo qi index).
    set (M := stock_move_stateR this buffer qs qf).
    set (R := (denoteModule cadical_core_cpp.source ** Args ** M state table **
      (Forall skip : bool, [| tail = skip |] -*
        if skip then Args -* M state table -* K ReturnVoid
        else Args -* M (move_to_front_queue state (queue_table_lookup table) index)
                      (bump_table state table index node older newer) -* wp_block stock_caller_tu ρ ss K))%I).
    unfold stock_bump_tail_if.
    iApply (wp_block_if stock_caller_tu ρ _ _ _ _ K tail R R).
    - intros K_e.
      iIntros "((#Hmod & Hargs & (Hq & Ha & Hv) & Hfinish) & Hcond)".
      iApply (wp_stock_bump_tail_test ρ this pi buffer qo qi qs qf table node index
        with "[$Hmod $Hargs $Hv $Ha Hq Hfinish Hcond]");
        [exact Hthis|exact Hi|lia|exact Hbound|exact Hnode|].
      iIntros (ft Hft) "Hargs Hv Ha".
      iApply ("Hcond" with "[%] [Hargs Hq Hv Ha Hfinish]"); [exact Hft|].
      unfold R, M, stock_move_stateR, move_stateR. iFrame "#∗".
    - intros Htail_eq. iIntros "(#Hmod & Hargs & Hstate & Hfinish)".
      iApply wp_return_void; [exact Hret|]. iNext.
      rewrite /Kseq /Kseq_inner /=. iApply ("Hfinish" $! true with "[%] Hargs Hstate"). exact Htail_eq.
    - intros Htail_eq. iApply wp_skip_seq.
      iIntros "(#Hmod & Hargs & Hstate & Hfinish)".
      assert (Hnz : QueueModel.lk_next node <> 0) by (apply Z.eqb_neq; exact Htail_eq).
      iSpecialize ("Hfinish" $! false with "[%]"); [exact Htail_eq|].
      unfold stock_bump_move.
      iApply (wp_stock_move_statements stock_caller_tu ρ stock_queue_field stock_links_field stock_bump_idx
        (stock_queue_address this) (stock_links_address this) buffer qs qf
        state table node older newer index Args
        with "[$Hmod $Hargs $Hstate $Hfinish]");
        [reflexivity|now apply stock_move_evaluations|exact Hpos|exact Hbound|
         exact Hprev|exact Hprev_bound|lia|exact Hnext_bound|exact Hlast|exact Hlast_bound|
         exact Hpi|exact Hni|auto|auto|exact Hnode|exact Holder|auto|auto].
  Qed.

  Local Lemma stock_bump_cleanup_idx (pi : ptr) index (K : Kpred) rt :
    or (rt = Normal) (rt = ReturnVoid) ->
    pi |-> primR Tint (cQp.mk true 1) (Vint index) ** K rt
    |-- Kfree stock_caller_tu
      (FreeTemps.id >*> FreeTemps.delete (Some "idx"%pstring) (Tconst Tint) pi)%free K rt.
  Proof.
    intros [-> | ->]; rewrite /Kfree /Kfree_inner /=;
      iIntros "[Hi HK]";
      rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete;
      iApply anyR_destroy_val_val; try reflexivity;
      iEval (rewrite primR_anyR) in "Hi"; iFrame.
  Qed.

  Definition stock_bump_memoryR (this links stamps values : ptr) index value clock
      (state : QueueModel.QueueState) (link_table : list QueueModel.LinkState)
      (stamp_table : list Z) : mpred :=
    this |-> structR stock_internal_class 1$m **
    (this ,, stock_btab_offset) |-> stock_stamp_vectorR 1 1 stamps **
    (this ,, stock_stats_offset) |-> structR stock_stats_class 1$m **
    stock_bump_clock this |-> primR Tlonglong 1$m (Vint clock) **
    stock_stamp_arrayR stamps stamp_table **
    stock_bump_valuesR this values 1 (1$m) index value **
    stock_move_stateR this links 1 1 state link_table.

  (** Complete release correctness of [Internal::bump_queue].
      The tail case performs no update. The other case moves the node
      ahead of the others in decision order and records its fresh stamp.
      It updates the cache exactly when the variable is unassigned. *)
  Theorem wp_stock_bump_queue (this pl links stamps values : ptr)
      lit value clock state link_table stamp_table node older newer old (Q : ptr -> epred) :
    -2147483647 <= lit <= 2147483647 ->
    let index := Z.abs lit in
    stock_bump_links_ready state link_table node older newer index ->
    (QueueModel.lk_next node <> 0 -> -9223372036854775808 <= clock < 9223372036854775807) ->
    (QueueModel.lk_next node <> 0 -> stamp_table !! Z.to_nat index = Some old) ->
    let tail := (QueueModel.lk_next node =? 0)%Z in
    let moved := move_to_front_queue state (queue_table_lookup link_table) index in
    let fresh := clock + 1 in
    let post_state :=
      if tail then state else if value =? 0 then queue_with_cursor moved index fresh else moved in
    let post_links := if tail then link_table else bump_table state link_table index node older newer in
    let post_stamps := if tail then stamp_table else <[Z.to_nat index := fresh]> stamp_table in
    let post_clock := if tail then clock else fresh in
    let data := stock_bump_memoryR this links stamps values index value in
    denoteModule cadical_core_cpp.source ** denoteModule stock_caller_tu **
    pl |-> primR Tint 1$m (Vint lit) ** data clock state link_table stamp_table **
    (Forall rp : ptr,
      pl |-> primR Tint 1$m (Vint lit) -*
      data post_clock post_state post_links post_stamps -*
      rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_caller_tu stock_bump_queue_ast [this; pl] Q.
  Proof.
    cbn zeta. intros Hlit Hready Hclock Hstamp.
    pose proof (bump_index_range _ _ _ _ _ _ Hready) as Hpos.
    pose proof (bump_index_bound _ _ _ _ _ _ Hready) as Hbound.
    set (index := Z.abs lit).
    set (tail := (QueueModel.lk_next node =? 0)%Z).
    set (moved := move_to_front_queue state (queue_table_lookup link_table) index).
    set (new_links := bump_table state link_table index node older newer).
    set (fresh := clock + 1).
    set (new_stamps := <[Z.to_nat index := fresh]> stamp_table).
    set (new_queue := if value =? 0 then queue_with_cursor moved index fresh else moved).
    iIntros "(#Hcore & #Hcaller & Hlit & (Hobj & Hv & Hstats & Hclock & Ha & Hvalues & Hmove) & HQ)".
    iApply wp_method_intro. unfold stock_bump_queue_ast, stock_void_method.
    cbn. iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [Hobj Hv Hstats Hclock Ha Hvalues Hmove Hlit HQ]").
    { iIntros (rt). iApply Kmeth_to_Kcleanup. }
    iApply (wp_stock_bind_idx with "[$Hcaller $Hobj $Hlit Hv Hstats Hclock Ha Hvalues Hmove HQ]");
      [reflexivity|reflexivity|exact Hlit|].
    iIntros (pi) "Hobj Hlit Hi".
    iDestruct (stock_move_get_references with "Hmove") as "(#Hrefq & #Hrefv & Hmove)".
    iApply (wp_stock_guarded_move _ this pi links 1 (cQp.mk true 1) 1 1 index
      state link_table node older newer with "[$Hcore $Hmove Hobj Hi Hlit Hv Hstats Hclock Ha Hvalues HQ]");
      [reflexivity|reflexivity|reflexivity|exact Hready|].
    iSplitL "Hobj Hi"; [unfold stock_move_argsR; iFrame "#∗"|].
    iIntros (skip Hskip). destruct skip; cbn.
    - iIntros "(Hobj & Hi & _ & _) Hmove".
      iApply (stock_bump_cleanup_idx pi index (Kmeth Q) ReturnVoid
        with "[$Hi Hobj Hlit Hv Hstats Hclock Ha Hvalues Hmove HQ]"); [auto|].
      iApply (Kmeth_void_ret Q
        (pl |-> primR Tint 1$m (Vint lit) **
         stock_bump_memoryR this links stamps values index value clock state link_table stamp_table)%I).
      iSplitR "HQ"; [unfold stock_bump_memoryR; iFrame|].
      iIntros (rp) "[Hlit Hmem] Hret".
      iApply ("HQ" with "Hlit [Hmem] Hret"). unfold tail. rewrite Hskip. iExact "Hmem".
    - iIntros "(Hobj & Hi & _ & _) (Hq & Hlinks & Hvec)".
      assert (Hnz : QueueModel.lk_next node <> 0) by (apply Z.eqb_neq; exact Hskip).
      iApply (wp_stock_bump_after_move _ this pi stamps values 1 1 1 1 (cQp.mk true 1) 1 (1$m)
        index clock stamp_table old value moved
        with "[$Hcaller $Hvalues $Hq Hobj Hi Hv Hstats Hclock Ha Hlit Hlinks Hvec HQ]");
        [reflexivity|reflexivity|lia|exact Hbound|now apply Hclock|now apply Hstamp|].
      iSplitL "Hobj Hi Hv Hstats Hclock Ha"; [unfold stock_stamp_stateR, stock_bump_btabR; iFrame|].
      iIntros "((Hobj & Hv & Hi) & Hstats & Hclock & Ha) Hvalues Hq".
      iApply wp_block_nil.
      iApply (stock_bump_cleanup_idx pi index (Kmeth Q) Normal
        with "[$Hi Hobj Hlit Hv Hstats Hclock Ha Hvalues Hq Hlinks Hvec HQ]"); [auto|].
      iApply (Kmeth_void_normal Q
        (pl |-> primR Tint 1$m (Vint lit) **
         stock_bump_memoryR this links stamps values index value fresh new_queue new_links new_stamps)%I).
      iSplitR "HQ".
      + unfold stock_bump_memoryR, stock_move_stateR, move_stateR. iFrame.
      + iIntros (rp) "[Hlit Hmem] Hret".
        iApply ("HQ" with "Hlit [Hmem] Hret"). unfold tail. rewrite Hskip. iExact "Hmem".
  Qed.
End GuardedMove.

Section LinkAccessor.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** The stock link accessor returns a reference into the existing
      physical vector at the absolute value of the signed literal. *)
  Theorem wp_stock_link (this pl buffer : ptr) qo qs qf ql lit (Q : ptr -> epred) :
    -2147483647 <= lit <= 2147483647 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let L := (pl |-> primR Tint ql$m (Vint lit))%I in
    let V := (stock_links_address this |-> link_vec_bufferR qs qf buffer)%I in
    let addr := buffer .[ link_type ! Z.abs lit ] in
    denoteModule cadical_core_cpp.source ** denoteModule stock_caller_tu **
    O ** L ** V ** reference_to link_type addr **
    (Forall rp : ptr, O -* L -* V -* rp |-> primR link_reference 1$m (Vref addr) -* Q rp)
    |-- wp_method stock_caller_tu stock_link_ast [this; pl] Q.
  Proof.
    intros Hlit. cbn zeta.
    set (R := reference_to (Tnamed stock_internal_class) this).
    set (P := (denoteModule stock_caller_tu ** this |-> structR stock_internal_class qo$m **
      pl |-> primR Tint ql$m (Vint lit))%I).
    iIntros "(#Hmod & #Hcaller & Hobj & Hlit & Hvec & #Hslot & HQ)".
    iDestruct (structR_reference_to with "Hobj") as "#Hobj_ref".
    iApply wp_method_intro. unfold stock_link_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro. cbn [qual_norm].
    iApply wp_glval_lval; [reflexivity|].
    unfold stock_link_lookup.
    iApply (wp_stock_vec_object_slot stock_caller_tu eq_refl _ stock_links_field stock_link_index
      (stock_links_address this) buffer qs qf (Z.abs lit) R P
      with "[$Hmod $Hobj_ref $Hvec $Hslot Hobj Hlit HQ]");
      [reflexivity|reflexivity| | |].
    - intros K_o. iIntros "(#Hobj_ref & Hvec & HK)".
      iEval (unfold link_vec_bufferR, indexed_bufferR; rewrite !_at_sep) in "Hvec".
      iDestruct "Hvec" as "[Hst Hbuf]".
      iDestruct (structR_reference_to with "Hst") as "#Hvec_ref".
      cbn [read_arrow]. iApply wp_glval_lval; [reflexivity|].
      unfold stock_links_field.
      iApply (wp_stock_embedded_references with "[$Hobj_ref $Hvec_ref Hst Hbuf HK]"); [reflexivity|].
      iSplitR; [done|]. iApply ("HK" with "Hobj_ref [Hst Hbuf]").
      unfold link_vec_bufferR, indexed_bufferR. rewrite !_at_sep. iFrame.
    - intros K_i. unfold stock_link_index.
      iApply (wp_stock_positive_index_cast stock_caller_tu _ stock_vidx_call (Z.abs lit));
        [reflexivity|lia|unfold int_bound; lia|].
      intros K_idx. iIntros "((#Hcaller & Hobj & Hlit) & HK)".
      iApply (wp_stock_vidx_call with "[$Hcaller $Hobj $Hlit HK]"); [reflexivity|reflexivity|exact Hlit|].
      iIntros (ft Hft) "Hobj Hlit". iApply ("HK" with "[%] [Hobj Hlit]"); [exact Hft|].
      unfold P. iFrame "#∗".
    - iSplitL "Hobj Hlit"; [unfold P; iFrame "#∗"|].
      iIntros (ft Hft) "_ Hvec (_ & Hobj & Hlit) Hresult".
      iApply Hft. iNext.
      rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
      iModIntro. simpl. iNext.
      iApply ("HQ" with "Hobj Hlit Hvec Hresult").
  Qed.
  Theorem wp_stock_link_call tu ρ (this pl buffer : ptr) qo qs qf ql arg lit K :
    language_version tu = lang_version.Cpp17 ->
    _this ρ = this -> _local ρ arg = pl ->
    -2147483647 <= lit <= 2147483647 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let L := (pl |-> primR Tint ql$m (Vint lit))%I in
    let V := (stock_links_address this |-> link_vec_bufferR qs qf buffer)%I in
    let addr := buffer .[ link_type ! Z.abs lit ] in
    denoteModule cadical_core_cpp.source ** denoteModule stock_caller_tu **
    O ** L ** V ** reference_to link_type addr **
    (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* O -* L -* V -* K addr ft)
    |-- wp_lval tu ρ
      (stock_method_call stock_link_name link_reference stock_this (Ecast Cl2r (Evar arg Tint))) K.
  Proof.
    intros Hver Hthis Hlocal Hlit. cbn zeta.
    iIntros "(#Hcore & #Hmod & Hobj & Hlit & Hvec & #Hslot & HK)".
    unfold stock_method_call. iApply wp_lval_member_call; [reflexivity|].
    unfold wp_mcall. rewrite Hver. iIntros "_". unfold wp_args. cbn.
    unfold WPE.Mseq.
    iApply (wp_this_read_arrow tu ρ stock_internal_class this qo false
      with "[$Hobj Hlit Hvec HK]"); [exact Hthis|].
    iIntros "Hobj". iIntros (pre post argument Hargs).
    destruct pre as [|e [|e' ?]]; inversion Hargs; subst post argument; simpl.
    iIntros (pa). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_op_local_int with "[$Hlit Hobj Hvec HK]"); [exact Hlocal|].
    iIntros "Hlit Harg".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
    unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_caller_tu stock_link_name stock_link_ast
      stock_internal_class link_reference [Tint] [this; pa] with "[$Hmod Hobj Hvec Harg Hlit HK]");
      [apply stock_link_in_tu|reflexivity|eexists; reflexivity|].
    iApply (wp_stock_link this pa buffer qo qs qf 1 lit
      with "[$Hcore $Hmod $Hobj $Harg $Hvec $Hslot Hlit HK]"); [exact Hlit|].
    iIntros (rp) "Hobj Harg Hvec Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy tu
        (zip_with (fun '(ty, _) p => (ty, p)) [(Tint, Ecast Cl2r (Evar arg Tint))] [pa])) =
      (FreeTemps.delete None Tint pa >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    iApply primR_destroy_val_int. iSplitL "Harg"; [iExact "Harg"|].
    iApply interp_intro_id.
    iExists (buffer .[ link_type ! Z.abs lit ]). iFrame "Hret".
    iApply ("HK" with "[] Hobj Hlit Hvec").
    iPureIntro. rewrite -Hdestroy. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.
End LinkAccessor.

Definition stock_selector_test :=
  Ecast Cint2bool (stock_method_call stock_val_name Tschar stock_const_this
    (Ecast Cl2r (Evar "res" Tint))).
Definition stock_selector_prev :=
  Ecast Cl2r (Emember false
    (stock_method_call stock_link_name link_reference stock_this (Ecast Cl2r (Evar "res" Tint)))
    (field_name.Id "prev") false Tint).

Definition stock_selector_step :=
  Sexpr (Ecomma
    (Eassign (Evar "res" Tint) stock_selector_prev Tint)
    (Epostinc (Evar "searched" Tlonglong) Tlonglong)).

Definition stock_selector_loop := Swhile None stock_selector_test stock_selector_step.

Definition stock_decision_tu := cadical_stock_queue_caller_cpp.Decision.source.
Definition stock_selector_name : obj_name :=
  "CaDiCaL::Internal::next_decision_variable_on_queue()"%cpp_name.

Local Definition stock_selector_initial_count := Ecast (Cintegral Tlonglong) (Eint 0 Tint).
Local Definition stock_selector_initial_cursor :=
  Ecast Cl2r (Emember false stock_queue_field (field_name.Id "unassigned") false Tint).
Local Definition stock_selector_count_decl :=
  Sdecl [Dvar "searched" Tlonglong (Some stock_selector_initial_count)].
Local Definition stock_selector_cursor_decl :=
  Sdecl [Dvar "res" Tint (Some stock_selector_initial_cursor)].
Local Definition stock_selector_result := Ecast Cl2r (Evar "res" Tint).
Local Definition stock_selector_searched := Ecast Cl2r (Evar "searched" Tlonglong).
Local Definition stock_selector_stat :=
  Emember false (stock_field "stats" (Tnamed stock_stats_class))
    (field_name.Id "decision_searched") false Tlonglong.
Local Definition stock_selector_advance_stat :=
  Eassign_op Badd stock_selector_stat stock_selector_searched Tlonglong.
Local Definition stock_selector_update_cursor :=
  stock_method_call stock_update_queue_name Tvoid stock_this stock_selector_result.
Local Definition stock_selector_finish :=
  Sif None None (Ecast Cint2bool stock_selector_searched)
    (Sseq [Sexpr stock_selector_advance_stat; Sexpr stock_selector_update_cursor]) Sskip.

Definition stock_selector_ast : Method :=
  Build_Method Tint stock_internal_class QM [] CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq
      [stock_selector_count_decl; stock_selector_cursor_decl;
       stock_selector_loop;
       stock_selector_finish;
       stock_no_log;
       Sreturn (Some stock_selector_result)]))).

Lemma stock_selector_in_tu :
  stock_decision_tu.(symbols) !! stock_selector_name = Some (Omethod stock_selector_ast).
Proof. vm_compute. reflexivity. Qed.

Lemma stock_selector_layouts :
  List.Forall (fun cls =>
    is_Some (stock_decision_tu.(types) !! cls) /\
    stock_decision_tu.(types) !! cls = stock_caller_tu.(types) !! cls)
    [stock_internal_class; stock_stats_class; queue_cls; link_class].
Proof.
  repeat (apply List.Forall_cons;
    [split; [vm_compute; eexists; reflexivity|vm_compute; reflexivity]|]).
  constructor.
Qed.

Lemma stock_selector_accessors :
  stock_decision_tu.(symbols) !! stock_val_name = Some (Omethod stock_val_ast) /\
  stock_decision_tu.(symbols) !! stock_link_name = Some (Omethod stock_link_ast).
Proof. vm_compute. split; reflexivity. Qed.

Section SelectorExpressions.
  Context `{Σ : cpp_logic} {σ : genv}.

  Lemma wp_stock_selector_test tu ρ (this pl values : ptr) qo qf ql qa lit value K :
    language_version tu = lang_version.Cpp17 ->
    _this ρ = this -> _local ρ "res" = pl ->
    let V := (this |-> indexed_bufferR stock_internal_class Tschar "vals" qo qf values)%I in
    let L := (pl |-> primR Tint ql$m (Vint lit))%I in
    let A := (values .[ Tschar ! lit ] |-> primR Tschar qa (Vint value))%I in
    denoteModule stock_caller_tu ** V ** L ** A **
    (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* V -* L -* A -*
      K (Vbool (bool_decide (value <> 0))) ft)
    |-- wp_operand tu ρ stock_selector_test K.
  Proof.
    intros Hver Hthis Hlocal. cbn zeta.
    iIntros "(#Hmod & Hvals & Hlit & Hbyte & HK)".
    unfold stock_selector_test. iApply wp_operand_cast_int2bool.
    iApply (wp_stock_val_call with "[$Hmod $Hvals $Hlit $Hbyte HK]");
      [exact Hver|exact Hthis|exact Hlocal|].
    iIntros (ft Hft) "Hvals Hlit Hbyte".
    iApply ("HK" with "[%] Hvals Hlit Hbyte"); exact Hft.
  Qed.

  Lemma wp_stock_selector_prev tu ρ (this pl buffer : ptr) qo qs qf ql qc qp lit prev K :
    language_version tu = lang_version.Cpp17 ->
    _this ρ = this -> _local ρ "res" = pl ->
    -2147483647 <= lit <= 2147483647 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let L := (pl |-> primR Tint ql$m (Vint lit))%I in
    let V := (stock_links_address this |-> link_vec_bufferR qs qf buffer)%I in
    let addr := buffer .[ link_type ! Z.abs lit ] in
    let C := (addr |-> structR link_class qc$m)%I in
    let F := (addr ,, @o_field σ (Field link_class (field_name.Id "prev")) |->
      primR Tint qp$m (Vint prev))%I in
    denoteModule cadical_core_cpp.source ** denoteModule stock_caller_tu **
    O ** L ** V ** C ** F **
    (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* O -* L -* V -* C -* F -* K (Vint prev) ft)
    |-- wp_operand tu ρ stock_selector_prev K.
  Proof.
    intros Hver Hthis Hlocal Hlit. cbn zeta.
    iIntros "(#Hcore & #Hmod & Hobj & Hlit & Hvec & Hcell & Hprev & HK)".
    unfold stock_selector_prev. iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_member; [reflexivity|]. cbn [read_arrow].
    iApply wp_glval_lval; [reflexivity|].
    iDestruct (structR_reference_to with "Hcell") as "#Hslot".
    iApply (wp_stock_link_call with "[$Hcore $Hmod $Hobj $Hlit $Hvec $Hslot Hcell Hprev HK]");
      [exact Hver|exact Hthis|exact Hlocal|exact Hlit|].
    iIntros (ft Hft) "Hobj Hlit Hvec". cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tint _) with "Hprev") as "#Hrefprev".
    iSplitR; [iExact "Hrefprev"|].
    iExists (Vint prev). iSplit.
    - iExists (cQp.mk false qp). iFrame "Hprev".
    - iApply ("HK" with "[%] Hobj Hlit Hvec Hcell Hprev"); exact Hft.
  Qed.
  Lemma wp_stock_selector_step tu ρ (pc ps : ptr) cursor prev count
      (P Qpost : mpred) (K : Kpred) :
    language_version tu = lang_version.Cpp17 ->
    _local ρ "res" = pc -> _local ρ "searched" = ps ->
    0 <= count < 9223372036854775807 ->
    (forall K_r, pc |-> primR Tint 1$m (Vint cursor) ** P **
      (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -*
        pc |-> primR Tint 1$m (Vint cursor) -* Qpost -* K_r (Vint prev) ft)
      |-- wp_operand tu ρ stock_selector_prev K_r) ->
    pc |-> primR Tint 1$m (Vint cursor) ** P ** ps |-> primR Tlonglong 1$m (Vint count) **
    (pc |-> primR Tint 1$m (Vint prev) -* Qpost -*
      ps |-> primR Tlonglong 1$m (Vint (count + 1)) -* K Normal)
    |-- wp tu ρ stock_selector_step K.
  Proof.
    intros Hver Hcursor Hsearched Hbounds Hrhs.
    iIntros "(Hcursor & HP & Hsearched & HK)".
    iApply wp_expr. iNext.
    unfold wp_discard, stock_selector_step. cbn [valcat_of is_bf_glvalue].
    iApply wp_operand_comma. cbn [wp_discard valcat_of is_bf_glvalue].
    iApply wp_lval_assign. rewrite Hver /=. unfold WPE.Mseq.
    iApply (Hrhs with "[$Hcursor $HP Hsearched HK]").
    iIntros (ft Hft) "Hcursor HQpost".
    iApply wp_lval_var. rewrite Hcursor. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tint pc) with "Hcursor") as "#Href".
    iSplitR; [iExact "Href"|].
    iEval (rewrite primR_anyR) in "Hcursor". iFrame "Hcursor".
    iIntros "Hcursor". iDestruct (tptstoR_primR_int with "Hcursor") as "Hcursor".
    iApply wp_operand_postinc. unfold post_op.
    iApply wp_lval_var. rewrite Hsearched. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tlonglong ps) with "Hsearched") as "#Hsref".
    iSplitR; [iExact "Hsref"|]. iExists (Vint count), (Vint (count + 1)). iSplit.
    - iSplit; [|done].
      unfold inc_dec_op. cbn [type_of erase_qualifiers is_arithmetic promote_integral].
      iExists (Vint count), (Vint (count + 1)). iSplit.
      { iPureIntro. apply stock_conv_longlong; [exact Hver|lia]. }
      iSplit.
      { iLeft. iPureIntro. eapply eval_add; try reflexivity; apply stock_longlong_type; lia. }
      iPureIntro. apply stock_conv_longlong; [exact Hver|lia].
    - iFrame "Hsearched". iIntros "Hsearched".
      iApply (ft_nop_seq tu _ _ (ft_nop_id tu)
        (ft_nop_seq tu _ _ (ft_nop_id tu) Hft)).
      iApply ("HK" with "Hcursor HQpost Hsearched").
  Qed.
  Local Lemma wp_stock_selector_loop_fuel tu ρ ss K (I : nat -> mpred) fuel :
    (I O |-- wp_operand tu ρ stock_selector_test (fun v ft =>
      [| v = Vbool false /\ ft_nop tu ft |] ** wp_block tu ρ ss K)) ->
    (forall n, I (S n) |-- wp_operand tu ρ stock_selector_test (fun v ft =>
      [| v = Vbool true /\ ft_nop tu ft |] **
      wp tu ρ stock_selector_step (Kloop (|> I n) (Kseq (wp_block tu ρ ss) K)))) ->
    I fuel |-- wp_block tu ρ (stock_selector_loop :: ss) K.
  Proof.
    intros Hzero Hstep.
    set (rest := Kseq (wp_block tu ρ ss) K).
    assert (Hstop : I O |-- while_unroll tu ρ None stock_selector_test stock_selector_step
      (Kloop False%I rest)).
    { iIntros "HI". unfold while_unroll. iApply wp_if.
      cbn [pre_stmt]. iNext. unfold wp_test.
      iDestruct (Hzero with "HI") as "Hop".
      iApply (wp_operand_frame with "[] Hop"); [reflexivity|].
      iIntros (v ft) "[[-> %Hft] Hss]". simpl.
      iApply Hft. iApply wp_break. iNext. iExact "Hss". }
    assert (Hcontinue : forall n, I (S n) |--
      while_unroll tu ρ None stock_selector_test stock_selector_step (Kloop (|> I n) rest)).
    { intros n. iIntros "HI". unfold while_unroll. iApply wp_if.
      cbn [pre_stmt]. iNext. unfold wp_test.
      iDestruct (Hstep n with "HI") as "Hop".
      iApply (wp_operand_frame with "[] Hop"); [reflexivity|].
      iIntros (v ft) "[[-> %Hft] Hbody]". simpl.
      iApply Hft. iExact "Hbody". }
    rewrite (wp_block_unfold tu ρ (stock_selector_loop :: ss) K).
    iIntros "HI !> !> !>".
    iDestruct (wp_while_fuel tu ρ None stock_selector_test stock_selector_step
      I rest Hstop Hcontinue fuel with "HI") as "Hwhile".
    iApply (wp_frame with "[] Hwhile"); [reflexivity|].
    iIntros (rt). destruct rt; simpl;
      [iIntros "H"; iApply (wp_block_fupd_mono with "H") | by iIntros "$"..].
  Qed.
  (** The original stock traversal performs exactly the predecessor steps
      described by the cursor path and leaves both tables unchanged. *)
  Theorem wp_stock_selector_loop tu ρ (this pc ps values buffer : ptr) qo qv qa qs qf
      assignments links cursor skipped chosen count ss K :
    language_version tu = lang_version.Cpp17 ->
    _this ρ = this -> _local ρ "res" = pc -> _local ρ "searched" = ps ->
    stock_queue_path assignments links cursor skipped chosen ->
    Z.of_nat (length assignments) <= 2147483648 ->
    0 <= count -> count + Z.of_nat skipped <= 9223372036854775807 ->
    let A := (values |-> arrayR Tschar (fun v => primR Tschar qa$m (Vint v)) assignments)%I in
    let B := (buffer |-> arrayR link_type queue_linkR links)%I in
    let V := (this |-> indexed_bufferR stock_internal_class Tschar "vals" qo qv values)%I in
    let L := (stock_links_address this |-> link_vec_bufferR qs qf buffer)%I in
    let tables := (V ** L ** A ** B)%I in
    denoteModule cadical_core_cpp.source ** denoteModule stock_caller_tu **
    pc |-> primR Tint 1$m (Vint cursor) ** ps |-> primR Tlonglong 1$m (Vint count) ** tables **
    (pc |-> primR Tint 1$m (Vint chosen) -*
      ps |-> primR Tlonglong 1$m (Vint (count + Z.of_nat skipped)) -*
      tables -* wp_block tu ρ ss K)
    |-- wp_block tu ρ (stock_selector_loop :: ss) K.
  Proof.
    intros Hver Hthis Hcursor Hsearched Hpath Hwidth Hcount Hlimit. cbn zeta.
    set (A := (values |-> arrayR Tschar (fun v => primR Tschar qa$m (Vint v)) assignments)%I).
    set (B := (buffer |-> arrayR link_type queue_linkR links)%I).
    set (V := (this |-> indexed_bufferR stock_internal_class Tschar "vals" qo qv values)%I).
    set (L := (stock_links_address this |-> link_vec_bufferR qs qf buffer)%I).
    set (O := (this |-> structR stock_internal_class qo$m)%I).
    set (F := ((this ,, @o_field σ (Field stock_internal_class (field_name.Id "vals"))) |->
      primR (Tptr Tschar) qv$m (Vptr values))%I).
    assert (Hvals : V ⊣⊢ O ** F).
    { unfold V, O, F, indexed_bufferR. rewrite _at_sep _at_offsetR. reflexivity. }
    set (tables := (V ** L ** A ** B)%I).
    set (finish := count + Z.of_nat skipped).
    set (I := fun n : nat => (
      Exists cur : Z,
        [| stock_queue_path assignments links cur n chosen /\ (n <= skipped)%nat |] **
        denoteModule cadical_core_cpp.source ** denoteModule stock_caller_tu **
        pc |-> primR Tint 1$m (Vint cur) **
        ps |-> primR Tlonglong 1$m (Vint (finish - Z.of_nat n)) ** tables **
        (pc |-> primR Tint 1$m (Vint chosen) -* ps |-> primR Tlonglong 1$m (Vint finish) -*
         tables -* wp_block tu ρ ss K))%I).
    iIntros "(#Hcore & #Hmod & Hres & Hsearched & Htables & HK)".
    iApply (wp_stock_selector_loop_fuel tu ρ ss K I skipped).
    - iIntros "(%cur & %Hzero & #Hcore & #Hmod & Hres & Hsearched & (Hv & Hl & Ha & Hb) & HK)".
      destruct Hzero as [(Hpositive & -> & Hzero) _].
      iDestruct (arrayR_open_cell _ _ _ _ chosen 0 ltac:(lia) Hzero with "Ha") as "[Hbyte Hclose]".
      iApply (wp_stock_selector_test with "[$Hmod $Hv $Hres $Hbyte Hsearched Hl Hb Hclose HK]");
        [exact Hver|exact Hthis|exact Hcursor|].
      iIntros (ft Hft) "Hv Hres Hbyte".
      iDestruct ("Hclose" with "Hbyte") as "Ha".
      replace (finish - Z.of_nat 0) with finish by lia.
      iSplitR; [iPureIntro; split; [reflexivity|exact Hft]|].
      iApply ("HK" with "Hres Hsearched [Hv Hl Ha Hb]"). unfold tables. iFrame.
    - intros n.
      iIntros "(%cur & %Hstep & #Hcore & #Hmod & Hres & Hsearched & (Hv & Hl & Ha & Hb) & HK)".
      destruct Hstep as [(Hpositive & value & link & Hassigned & Hval & Hlink & Hnext) Hn].
      assert (Hbounded : -2147483647 <= cur <= 2147483647).
      { apply lookup_lt_Some in Hval. lia. }
      assert (Habs : Z.abs cur = cur) by (apply Z.abs_eq; lia).
      iDestruct (arrayR_open_cell _ _ _ _ cur value ltac:(lia) Hval with "Ha") as "[Hbyte Hclose]".
      iApply (wp_stock_selector_test with "[$Hmod $Hv $Hres $Hbyte Hsearched Hl Hb Hclose HK]");
        [exact Hver|exact Hthis|exact Hcursor|].
      iIntros (ft Hft) "Hv Hres Hbyte". iDestruct ("Hclose" with "Hbyte") as "Ha".
      iSplitR; [iPureIntro; split; [rewrite bool_decide_true //|exact Hft]|].
      iApply (wp_stock_selector_step tu ρ pc ps cur (QueueModel.lk_prev link)
        (finish - Z.of_nat (S n))
        (denoteModule cadical_core_cpp.source ** denoteModule stock_caller_tu ** tables)%I tables
        with "[$Hres $Hsearched Hv Hl Ha Hb HK]");
        [exact Hver|exact Hcursor|exact Hsearched|unfold finish; lia| |].
      + intros K_r. iIntros "(Hres & (#Hcore & #Hmod & Hv & Hl & Ha & Hb) & HK)".
        iEval (rewrite Hvals) in "Hv". iDestruct "Hv" as "[Hobj Hfield]".
        iDestruct (arrayR_open_cell _ _ _ _ cur link ltac:(lia) Hlink with "Hb") as "[Hcell Hclose]".
        iAssert ((buffer .[ link_type ! Z.abs cur ]) |-> queue_linkR link)%I
          with "[Hcell]" as "Hcell".
        { rewrite Habs. iExact "Hcell". }
        iEval (rewrite /queue_linkR !_at_sep !_at_offsetR) in "Hcell".
        iDestruct "Hcell" as "(Hcell & Hprev & Hnext)".
        iApply (wp_stock_selector_prev tu ρ this pc buffer qo qs qf 1 1 1
          cur (QueueModel.lk_prev link)
          with "[$Hcore $Hmod $Hobj $Hres $Hl $Hcell $Hprev Hfield Hnext Hclose Ha HK]");
          [exact Hver|exact Hthis|exact Hcursor|exact Hbounded|].
        iIntros (ft' Hft') "Hobj Hres Hl Hcell Hprev".
        iAssert ((buffer .[ link_type ! Z.abs cur ]) |-> queue_linkR link)%I
          with "[Hcell Hprev Hnext]" as "Hcell".
        { rewrite /queue_linkR !_at_sep !_at_offsetR. iFrame. }
        iEval (rewrite Habs) in "Hcell".
        iDestruct ("Hclose" with "Hcell") as "Hb".
        iApply ("HK" with "[%] Hres [Hobj Hfield Hl Ha Hb]"); [exact Hft'|].
        unfold tables. rewrite Hvals. iFrame.
      + iSplitR "HK"; [unfold tables; iFrame "#∗"|].
        iIntros "Hres Htables Hsearched". simpl. iNext.
        iExists (QueueModel.lk_prev link).
        replace (finish - Z.of_nat (S n) + 1) with (finish - Z.of_nat n) in * by lia.
        iSplitR; [iPureIntro; split; [exact Hnext|lia]|]. iFrame "#∗".
    - iExists cursor. replace (finish - Z.of_nat skipped) with count by (unfold finish; lia).
      iSplitR; [iPureIntro; auto|]. iFrame "#∗".
  Qed.
  Local Lemma wp_stock_selector_cursor_read ρ (this : ptr) qo q queue K :
    _this ρ = this ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let Q := (stock_queue_address this |-> cadical_queueR q queue)%I in
    O ** Q ** (O -* Q -* K (Vint (QueueModel.q_unassigned queue)) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ stock_selector_initial_cursor K.
  Proof.
    intros Hthis. cbn zeta. iIntros "(Hobj & Hqueue & HK)".
    iEval (rewrite /cadical_queueR !_at_sep !_at_offsetR) in "Hqueue".
    iDestruct "Hqueue" as "(Hfirst & Hlast & Hcursor & Hbumped & Hq)".
    iDestruct (structR_reference_to with "Hobj") as "#Hobjref".
    iDestruct (structR_reference_to with "Hq") as "#Hqref".
    unfold stock_selector_initial_cursor.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_member; [reflexivity|]. cbn [read_arrow].
    iApply wp_glval_lval; [reflexivity|].
    unfold stock_queue_field, stock_field, stock_this.
    iApply wp_lval_member; [reflexivity|]. cbn [read_arrow].
    iApply wp_operand_this. rewrite Hthis.
    iDestruct (observe (valid_ptr this) with "Hobjref") as "#Hvalid".
    iSplitR; [iExact "Hvalid"|].
    iSplitR; [iExact "Hobjref"|]. cbn [read_decl erase_qualifiers].
    iSplitR; [iExact "Hqref"|]. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tint _) with "Hcursor") as "#Hcursorref".
    iSplitR; [iExact "Hcursorref"|].
    iExists (Vint (QueueModel.q_unassigned queue)). iSplit.
    - iExists (cQp.mk false q). iFrame "Hcursor".
    - iApply ("HK" with "Hobj [Hfirst Hlast Hcursor Hbumped Hq]").
      unfold cadical_queueR. rewrite !_at_sep !_at_offsetR. iFrame.
  Qed.

  Lemma wp_stock_selector_init ρ (this : ptr) qo q queue (P : mpred) ss K :
    _this ρ = this ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let Q := (stock_queue_address this |-> cadical_queueR q queue)%I in
    O ** Q ** P **
    (Forall (ps pc : ptr), O -* Q -* P -*
      ps |-> primR Tlonglong 1$m (Vint 0) -*
      pc |-> primR Tint 1$m (Vint (QueueModel.q_unassigned queue)) -*
      wp_block stock_decision_tu (Rbind "res" pc (Rbind "searched" ps ρ)) ss
        (Kfree stock_decision_tu
          (FreeTemps.id >*> FreeTemps.delete (Some "res"%pstring) Tint pc)%free
          (Kfree stock_decision_tu
            (FreeTemps.id >*> FreeTemps.delete (Some "searched"%pstring) Tlonglong ps)%free K)))
    |-- wp_block stock_decision_tu ρ (stock_selector_count_decl :: stock_selector_cursor_decl :: ss) K.
  Proof.
    intros Hthis. cbn zeta.
    iIntros "(Hobj & Hqueue & HP & HK)".
    rewrite (wp_block_unfold stock_decision_tu ρ
      (stock_selector_count_decl :: stock_selector_cursor_decl :: ss) K).
    unfold stock_selector_count_decl. rewrite wp_decls_eq /=.
    iModIntro. iNext. iIntros (ps).
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    unfold stock_selector_initial_count. iApply wp_operand_cast_integral.
    iApply (wp_op_int _ _ 0); [exact int_bound_0|].
    iExists (Vint 0). iSplitR.
    { iPureIntro. unfold conv_int. split; [apply int_bound_has_type, int_bound_0|]. split; [apply stock_longlong_type; lia|reflexivity]. }
    iIntros "Hsearched".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hsearched".
    iApply (ft_nop_id stock_decision_tu).
    do 2 iModIntro. iNext. iModIntro.
    rewrite (wp_block_unfold stock_decision_tu _ (stock_selector_cursor_decl :: ss) _).
    unfold stock_selector_cursor_decl. rewrite wp_decls_eq /=.
    iModIntro. iNext. iIntros (pc).
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    iApply (wp_stock_selector_cursor_read with "[$Hobj $Hqueue HP Hsearched HK]"); [exact Hthis|].
    iIntros "Hobj Hqueue Hcursor".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hcursor".
    iApply (ft_nop_id stock_decision_tu).
    do 2 iModIntro. iNext. iModIntro.
    iApply ("HK" with "Hobj Hqueue HP Hsearched Hcursor").
  Qed.
  Local Lemma wp_stock_selector_read_count ρ ps q count K :
    _local ρ "searched" = ps ->
    ps |-> primR Tlonglong q$m (Vint count) **
    (ps |-> primR Tlonglong q$m (Vint count) -* K (Vint count) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ stock_selector_searched K.
  Proof.
    intros Hlocal. iIntros "[Hp HK]".
    unfold stock_selector_searched. iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_var.
    rewrite Hlocal. cbn [read_decl].
    iDestruct (observe (reference_to Tlonglong ps) with "Hp") as "#Href".
    iSplitR; [iExact "Href"|].
    iExists (Vint count). iSplit.
    - iExists (cQp.mk false q). iSplitL "Hp"; [iExact "Hp"|done].
    - iApply ("HK" with "Hp").
  Qed.

  Local Definition stock_stats_address (this : ptr) :=
    this ,, @o_field σ (Field stock_internal_class (field_name.Id "stats")).
  Definition stock_selector_statsR (this : ptr) q total :=
    (stock_stats_address this |-> structR stock_stats_class q$m **
     stock_stats_address this ,, @o_field σ (Field stock_stats_class (field_name.Id "decision_searched")) |->
       primR Tlonglong 1$m (Vint total))%I.

  Lemma wp_stock_selector_add_stat ρ (this ps : ptr) qo qs count total ss K :
    _this ρ = this -> _local ρ "searched" = ps ->
    0 <= count -> 0 <= total -> total + count <= 9223372036854775807 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let L := (ps |-> primR Tlonglong 1$m (Vint count))%I in
    O ** L ** stock_selector_statsR this qs total **
    (O -* L -* stock_selector_statsR this qs (total + count) -* wp_block stock_decision_tu ρ ss K)
    |-- wp_block stock_decision_tu ρ (Sexpr stock_selector_advance_stat :: ss) K.
  Proof.
    intros Hthis Hlocal Hcount Htotal Hsum. cbn zeta.
    iIntros "(Hobj & Hcount & [Hstats Hcell] & HK)".
    rewrite (wp_block_unfold stock_decision_tu ρ (Sexpr stock_selector_advance_stat :: ss) K).
    iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard, stock_selector_advance_stat. cbn [valcat_of is_bf_glvalue].
    iApply wp_lval_bop_assign; [reflexivity|].
    cbn [evaluation_order.order_of evaluation_order.since_cpp17 WPE.eval2].
    unfold WPE.Mseq.
    iApply (wp_stock_selector_read_count with "[$Hcount Hobj Hstats Hcell HK]"); [exact Hlocal|].
    iIntros "Hcount".
    unfold stock_selector_stat.
    iApply wp_lval_member; [reflexivity|]. cbn [read_arrow].
    iApply wp_glval_lval; [reflexivity|].
    iDestruct (structR_reference_to with "Hobj") as "#Hobjref".
    iDestruct (structR_reference_to with "Hstats") as "#Hstatsref".
    iApply (wp_stock_embedded_references with "[$Hobjref $Hstatsref Hobj Hcount Hstats Hcell HK]");
      [exact Hthis|].
    iSplitR; [done|]. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tlonglong _) with "Hcell") as "#Hcellref".
    iSplitR; [iExact "Hcellref"|].
    iExists (Vint total), (Vint total), (Vint (total + count)), (Vint (total + count)).
    iSplit.
    - iSplitR.
      { iPureIntro. left. apply stock_conv_longlong; [reflexivity|lia]. }
      iSplitR; [done|].
      iSplitR.
      { iLeft. iPureIntro. eapply eval_add; try reflexivity; apply stock_longlong_type; lia. }
      iSplitR; [|done].
      iPureIntro. left. apply stock_conv_longlong; [reflexivity|lia].
    - iFrame "Hcell". iIntros "Hcell".
      iApply (ft_nop_seq stock_decision_tu _ _ (ft_nop_id stock_decision_tu)
        (ft_nop_id stock_decision_tu)).
      iApply wp_block_fupd_mono.
      iApply ("HK" with "Hobj Hcount [$Hstats $Hcell]").
  Qed.
  Definition stock_selector_stampsR (this stamps_buffer : ptr) qs qf qa stamps :=
    ((this ,, stock_btab_offset) |-> stock_stamp_vectorR qs qf stamps_buffer **
     stamps_buffer |-> arrayR Tlonglong (fun z => primR Tlonglong qa (Vint z)) stamps)%I.

  Local Lemma wp_stock_selector_update ρ (this pc buffer : ptr) qo qs qf qa chosen stamp stamps state ss K :
    _this ρ = this -> _local ρ "res" = pc ->
    0 <= chosen -> int_bound chosen -> stamps !! Z.to_nat chosen = Some stamp ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let L := (pc |-> primR Tint 1$m (Vint chosen))%I in
    let S := stock_selector_stampsR this buffer qs qf qa stamps in
    let QR q := (stock_queue_address this |-> cadical_queueR 1 q)%I in
    denoteModule stock_caller_tu ** O ** L ** S ** QR state **
    (O -* L -* S -* QR (queue_with_cursor state chosen stamp) -* wp_block stock_decision_tu ρ ss K)
    |-- wp_block stock_decision_tu ρ (Sexpr stock_selector_update_cursor :: ss) K.
  Proof.
    intros Hthis Hlocal Hchosen Hbound Hstamp. cbn zeta.
    iIntros "(#Hmod & Hobj & Hres & [Hv Ha] & Hqueue & HK)".
    rewrite (wp_block_unfold stock_decision_tu ρ (Sexpr stock_selector_update_cursor :: ss) K).
    iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard, stock_selector_update_cursor, stock_method_call.
    cbn [valcat_of type_of is_value_type].
    iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn.
    unfold WPE.Mseq.
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_internal_class this qo false
      with "[$Hobj Hres Hv Ha Hqueue HK]"); [exact Hthis|].
    iIntros "Hobj". iIntros (pre post argument Hargs).
    destruct pre as [|e [|e' ?]]; inversion Hargs; subst post argument; simpl.
    iIntros (pa). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    unfold stock_selector_result.
    iApply (wp_op_local_int with "[$Hres Hobj Hv Ha Hqueue HK]"); [exact Hlocal|].
    iIntros "Hres Harg".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
    unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_caller_tu stock_update_queue_name stock_update_queue_ast
      stock_internal_class Tvoid [Tint] [this; pa] with "[$Hmod Hobj Hv Ha Harg Hqueue Hres HK]");
      [exact (proj2 stock_bump_caller_body)|reflexivity|eexists; reflexivity|].
    iApply (wp_stock_update_queue_unassigned this pa buffer qo qs qf 1 qa chosen stamps stamp state
      with "[$Hmod $Hqueue Hobj Harg Hv Ha Hres HK]"); [exact Hchosen|exact Hbound|exact Hstamp|].
    iSplitL "Hobj Harg Hv Ha"; [unfold stock_update_queueR, stock_bump_btabR; iFrame|].
    iIntros (rp) "((Hobj & Hv & Harg) & Ha) Hqueue Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_decision_tu
        (zip_with (fun '(ty, _) p => (ty, p)) [(Tint, Ecast Cl2r (Evar "res" Tint))] [pa])) =
      (FreeTemps.delete None Tint pa >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    iApply primR_destroy_val_int. iSplitL "Harg"; [iExact "Harg"|].
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists Vvoid. iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    iApply (ft_nop_seq stock_decision_tu _ _
      (ft_nop_seq stock_decision_tu _ _ (ft_nop_id stock_decision_tu) (ft_nop_id stock_decision_tu))
      (ft_nop_id stock_decision_tu)).
    iApply wp_block_fupd_mono.
    iApply ("HK" with "Hobj Hres [$Hv $Ha] Hqueue").
  Qed.
  Definition stock_selector_after_cursor state chosen stamp count :=
    if Z.eqb count 0 then state else queue_with_cursor state chosen stamp.

  Lemma wp_stock_selector_finish ρ (this pc ps stamp_buffer : ptr) qo qs qb qf qa
      count total chosen stamp stamps state ss K :
    _this ρ = this -> _local ρ "res" = pc -> _local ρ "searched" = ps ->
    0 <= count -> 0 <= total -> total + count <= 9223372036854775807 ->
    (count <> 0 -> 0 <= chosen /\ int_bound chosen /\ stamps !! Z.to_nat chosen = Some stamp) ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let L := (pc |-> primR Tint 1$m (Vint chosen))%I in
    let C := (ps |-> primR Tlonglong 1$m (Vint count))%I in
    let S := stock_selector_stampsR this stamp_buffer qb qf qa stamps in
    let QR q := (stock_queue_address this |-> cadical_queueR 1 q)%I in
    denoteModule stock_caller_tu ** O ** L ** C ** S ** QR state ** stock_selector_statsR this qs total **
    (O -* L -* C -* S -* QR (stock_selector_after_cursor state chosen stamp count) -*
      stock_selector_statsR this qs (total + count) -* wp_block stock_decision_tu ρ ss K)
    |-- wp_block stock_decision_tu ρ (stock_selector_finish :: ss) K.
  Proof.
    intros Hthis Hres Hsearched Hcount Htotal Hsum Hstamp. cbn zeta.
    set (O := (this |-> structR stock_internal_class qo$m)%I).
    set (L := (pc |-> primR Tint 1$m (Vint chosen))%I).
    set (C := (ps |-> primR Tlonglong 1$m (Vint count))%I).
    set (S := stock_selector_stampsR this stamp_buffer qb qf qa stamps).
    set (QR := fun q => (stock_queue_address this |-> cadical_queueR 1 q)%I).
    set (post := stock_selector_after_cursor state chosen stamp count).
    set (R := (denoteModule stock_caller_tu ** O ** L ** C ** S ** QR state **
      stock_selector_statsR this qs total **
      (O -* L -* C -* S -* QR post -* stock_selector_statsR this qs (total + count) -*
       wp_block stock_decision_tu ρ ss K))%I).
    unfold stock_selector_finish.
    iApply (wp_block_if stock_decision_tu ρ _ _ _ ss K (bool_decide (count <> 0)) R R).
    - intros K_c. iIntros "((#Hmod & Hobj & Hres & Hsearched & Hstamps & Hqueue & Hstats & HK) & Hcond)".
      iApply wp_operand_cast_int2bool.
      iApply (wp_stock_selector_read_count with "[$Hsearched Hobj Hres Hstamps Hqueue Hstats HK Hcond]");
        [exact Hsearched|].
      iIntros "Hsearched".
      iApply ("Hcond" with "[] [Hobj Hres Hsearched Hstamps Hqueue Hstats HK]").
      + iPureIntro. apply ft_nop_id.
      + unfold R. iFrame "#∗".
    - intros Htaken. apply bool_decide_eq_true in Htaken.
      destruct (Hstamp Htaken) as (Hchosen & Hbound & Hlookup).
      iIntros "(#Hmod & Hobj & Hres & Hsearched & Hstamps & Hqueue & Hstats & HK)".
      iApply wp_seq.
      iApply (wp_stock_selector_add_stat with "[$Hobj $Hsearched $Hstats Hres Hstamps Hqueue HK]");
        [exact Hthis|exact Hsearched|exact Hcount|exact Htotal|exact Hsum|].
      iIntros "Hobj Hsearched Hstats".
      iApply (wp_stock_selector_update with
        "[$Hmod $Hobj $Hres $Hstamps $Hqueue Hsearched Hstats HK]");
        [exact Hthis|exact Hres|exact Hchosen|exact Hbound|exact Hlookup|].
      iIntros "Hobj Hres Hstamps Hqueue".
      iApply wp_block_nil. simpl.
      apply Z.eqb_neq in Htaken.
      iEval (unfold post, stock_selector_after_cursor; rewrite Htaken) in "HK".
      iApply ("HK" with "Hobj Hres Hsearched Hstamps Hqueue Hstats").
    - intros Hskip. apply bool_decide_eq_false in Hskip.
      assert (Hzero : count = 0) by tauto. subst count.
      iApply wp_skip_seq.
      iIntros "(_ & Hobj & Hres & Hsearched & Hstamps & Hqueue & Hstats & HK)".
      iEval (unfold post, stock_selector_after_cursor; rewrite /= Z.add_0_r) in "HK".
      iApply ("HK" with "Hobj Hres Hsearched Hstamps Hqueue Hstats").
  Qed.
  Definition stock_selector_tables (this values links : ptr) qvalues
      (assignments : list Z) (link_table : list QueueModel.LinkState) : mpred :=
    ((this ,, stock_values_offset) |-> primR (Tptr Tschar) qvalues$m (Vptr values) **
     stock_links_address this |-> link_vec_bufferR 1 1 links **
     values |-> arrayR Tschar (fun z => primR Tschar 1$m (Vint z)) assignments **
     links |-> arrayR link_type queue_linkR link_table)%I.

  Definition stock_selector_shared_memoryR (this values links stamp_buffer : ptr) qobj qvalues qstats
      (assignments stamps : list Z) (link_table : list QueueModel.LinkState) state total : mpred :=
    (this |-> structR stock_internal_class qobj$m **
     stock_queue_address this |-> cadical_queueR 1 state **
     stock_selector_tables this values links qvalues assignments link_table **
     stock_selector_stampsR this stamp_buffer 1 1 (1$m) stamps **
     stock_selector_statsR this qstats total)%I.

  Local Lemma stock_selector_chosen_bound assignments links cursor skipped chosen :
    stock_queue_path assignments links cursor skipped chosen ->
    Z.of_nat (length assignments) <= 2147483648 ->
    0 < chosen /\ int_bound chosen.
  Proof.
    revert cursor. induction skipped as [|n IH]; intros cursor Hpath Hwidth.
    - destruct Hpath as (Hpositive & -> & Hzero).
      apply lookup_lt_Some in Hzero. unfold int_bound. lia.
    - destruct Hpath as (_ & value & link & _ & _ & _ & Hnext).
      eapply IH; eassumption.
  Qed.

  (** Full release selector with the physical assignment, link and stamp
      tables, and exact effects on the cached cursor and skip statistics. *)
  Theorem wp_stock_selector_shared (this values links stamp_buffer : ptr) qobj qvalues qstats
      assignments link_table stamps state chosen skipped stamp total (Q : ptr -> epred) :
    stock_queue_path assignments link_table (QueueModel.q_unassigned state) skipped chosen ->
    Z.of_nat (length assignments) <= 2147483648 ->
    0 <= total -> total + Z.of_nat skipped <= 9223372036854775807 ->
    (skipped <> O -> stamps !! Z.to_nat chosen = Some stamp) ->
    let after := stock_selector_after_cursor state chosen stamp (Z.of_nat skipped) in
    let stateR := stock_selector_shared_memoryR this values links stamp_buffer qobj qvalues qstats assignments stamps link_table in
    denoteModule cadical_core_cpp.source ** denoteModule stock_caller_tu **
    stateR state total **
    (Forall rp : ptr, stateR after (total + Z.of_nat skipped) -*
      rp |-> primR Tint 1$m (Vint chosen) -* Q rp)
    |-- wp_method stock_decision_tu stock_selector_ast [this] Q.
  Proof.
    intros Hpath Hwidth Htotal Hsum Hstamp. cbn zeta.
    destruct (stock_selector_chosen_bound _ _ _ _ _ Hpath Hwidth) as [Hchosen Hbound].
    set (tables := stock_selector_tables this values links qvalues assignments link_table).
    set (Stamps := stock_selector_stampsR this stamp_buffer 1 1 (1$m) stamps).
    set (after := stock_selector_after_cursor state chosen stamp (Z.of_nat skipped)).
    set (done_count := Z.of_nat skipped).
    set (memory := stock_selector_shared_memoryR this values links stamp_buffer qobj qvalues qstats assignments stamps link_table).
    iIntros "(#Hcore & #Hmod & (Hobj & Hqueue & Htables & Hstamps & Hstats) & HQ)".
    iApply wp_method_intro. unfold stock_selector_ast. cbn. iNext. iApply wp_seq.
    iApply (wp_stock_selector_init _ this qobj 1 state
      (tables ** Stamps ** stock_selector_statsR this qstats total **
        (Forall rp : ptr, memory after (total + done_count) -*
          rp |-> primR Tint 1$m (Vint chosen) -* Q rp))%I
      with "[$Hobj $Hqueue Htables Hstamps Hstats HQ]"); [reflexivity|].
    iSplitL "Htables Hstamps Hstats HQ"; [iFrame|].
    iIntros (ps pc) "Hobj Hqueue (Htables & Hstamps & Hstats & HQ) Hsearched Hres".
    iDestruct "Htables" as "(Hfield & Hlinks & Hvalues & Hlinktable)".
    iApply (wp_stock_selector_loop stock_decision_tu _ this pc ps values links qobj qvalues 1 1 1
      assignments link_table (QueueModel.q_unassigned state) skipped chosen 0
      with "[$Hcore $Hmod $Hres $Hsearched Hobj Hfield Hlinks Hvalues Hlinktable Hqueue Hstamps Hstats HQ]");
      [reflexivity|reflexivity|reflexivity|reflexivity|exact Hpath|exact Hwidth|lia|lia|].
    iSplitL "Hobj Hfield Hlinks Hvalues Hlinktable".
    { unfold indexed_bufferR. rewrite _at_sep _at_offsetR. iFrame. }
    iIntros "Hres Hsearched (Hv & Hlinks & Hvalues & Hlinktable)".
    iEval (unfold indexed_bufferR; rewrite _at_sep _at_offsetR) in "Hv".
    iDestruct "Hv" as "[Hobj Hfield]".
    iApply (wp_stock_selector_finish with
      "[$Hmod $Hobj $Hres $Hsearched $Hstamps $Hqueue $Hstats Hfield Hlinks Hvalues Hlinktable HQ]");
      [reflexivity|reflexivity|reflexivity|lia|exact Htotal|lia| |].
    { intros Hnonzero. split; [lia|]. split; [exact Hbound|apply Hstamp; lia]. }
    iIntros "Hobj Hres Hsearched Hstamps Hqueue Hstats".
    iApply wp_stock_no_log.
    iApply (wp_block_return_int stock_decision_tu _ stock_selector_result _ _ chosen
      (pc |-> primR Tint 1$m (Vint chosen) **
       ps |-> primR Tlonglong 1$m (Vint done_count) ** memory after (total + done_count) **
       (Forall rp : ptr, memory after (total + done_count) -*
         rp |-> primR Tint 1$m (Vint chosen) -* Q rp))%I);
      [reflexivity|reflexivity| |].
    - intros K_e. iIntros "((Hres & Hsearched & Hstate & HQ) & HK)".
      unfold stock_selector_result.
      iApply (wp_op_local_int with "[$Hres Hsearched Hstate HQ HK]"); [reflexivity|].
      iIntros "Hres". iApply ("HK" with "[] [Hres Hsearched Hstate HQ]").
      + iPureIntro. apply ft_nop_id.
      + iIntros (rp) "Hret".
        rewrite /Kfree /Kfree_inner /=.
        rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete.
        iApply anyR_destroy_val_val; [reflexivity|].
        iEval (rewrite primR_anyR) in "Hres". iFrame "Hres".
        rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete.
        iApply anyR_destroy_val_val; [reflexivity|].
        iEval (rewrite primR_anyR) in "Hsearched". iFrame "Hsearched".
        rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
        iModIntro.
        iApply ("HQ" with "Hstate Hret").
    - unfold memory, stock_selector_shared_memoryR, stock_selector_tables, after, done_count.
      iFrame.
  Qed.

  Definition stock_selector_memoryR (this values links stamp_buffer : ptr) :=
    stock_selector_shared_memoryR this values links stamp_buffer 1 1 1.

  Definition wp_stock_selector (this values links stamp_buffer : ptr) :=
    wp_stock_selector_shared this values links stamp_buffer 1 1 1.
End SelectorExpressions.
