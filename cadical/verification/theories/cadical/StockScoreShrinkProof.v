From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockQueueSearchProof
  StockQueueCallerProof StockScoreHeapProof.

Open Scope Z_scope.

Local Definition stock_uint_pointer := Tptr Tuint.
Local Definition stock_const_void_pointer := Tptr (Tconst Tvoid).
Definition stock_uint_allocator_class : globname :=
  Ninst "std::__1::allocator"%cpp_name [Atype Tuint].
Local Definition stock_uint_allocator_ref := Tref (Tnamed stock_uint_allocator_class).
Definition stock_uint_destroy_name : obj_name :=
  Nscoped stock_uint_allocator_class (Nfunction function_qualifiers.N "destroy" [stock_uint_pointer]).
Local Definition stock_shrink_read_pointer (arg : ident) := Ecast Cl2r (Evar arg stock_uint_pointer).
Local Definition stock_uint_destroy_expr :=
  Epseudo_destructor true Tuint (stock_shrink_read_pointer "__p").
Definition stock_uint_destroy_ast : Method :=
  Build_Method Tvoid stock_uint_allocator_class QM [("__p", stock_uint_pointer)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow (Some (UserDefined (Sseq [Sexpr stock_uint_destroy_expr]))).

Local Definition stock_uint_allocator_traits :=
  Ninst "std::__1::allocator_traits"%cpp_name [Atype (Tnamed stock_uint_allocator_class)].
Definition stock_uint_traits_destroy_name : obj_name :=
  Ninst (Nscoped stock_uint_allocator_traits
    (Nfunction function_qualifiers.N "destroy" [stock_uint_allocator_ref; stock_uint_pointer]))
    [Atype Tuint; Avalue (Eint 0 Tint)].
Local Definition stock_uint_destroy_call :=
  Emember_call false
    (inl (stock_uint_destroy_name, Direct,
      Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [stock_uint_pointer])))
    (Evar "__a" stock_uint_allocator_ref) [stock_shrink_read_pointer "__p"].
Definition stock_uint_traits_destroy_ast : Func :=
  Build_Func Tvoid [("__a", stock_uint_allocator_ref); ("__p", stock_uint_pointer)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow (Some (Impl (Sseq [Sexpr stock_uint_destroy_call]))).

Lemma stock_uint_traits_destroy_in_tu :
  stock_decision_tu.(symbols) !! stock_uint_traits_destroy_name = Some (Ofunction stock_uint_traits_destroy_ast).
Proof. vm_compute. reflexivity. Qed.

Definition stock_uint_to_address_name : obj_name :=
  Ninst (Nscoped "std::__1"%cpp_name
    (Nfunction function_qualifiers.N "__to_address" [stock_uint_pointer])) [Atype Tuint].
Definition stock_uint_to_address_ast : Func :=
  Build_Func stock_uint_pointer [("__p", stock_uint_pointer)]%pstring
    CC_C Ar_Definite exception_spec.NoThrow (Some (Impl (Sseq
      [Sdecl []; Sreturn (Some (stock_shrink_read_pointer "__p"))]))).

Local Definition stock_contiguous_annotation_arg_names : list ident :=
  ["__first_storage"; "__last_storage"; "__old_last_contained"; "__new_last_contained"]%pstring.
Local Definition stock_contiguous_annotation_params : list (localname * type) :=
  [("__first_storage", stock_const_void_pointer); ("__last_storage", stock_const_void_pointer);
   ("__old_last_contained", stock_const_void_pointer); ("__new_last_contained", stock_const_void_pointer)]%pstring.
Local Definition stock_shrink_discard (arg : ident) :=
  Sexpr (Eexplicit_cast cast_style.c Tvoid (Ecast C2void (Evar arg stock_const_void_pointer))).
Definition stock_contiguous_annotation_name : obj_name :=
  Ninst (Nscoped "std::__1"%cpp_name (Nfunction function_qualifiers.N
    "__annotate_contiguous_container" (replicate 4 stock_const_void_pointer)))
    [Atype (Tnamed stock_uint_allocator_class)].
Definition stock_contiguous_annotation_ast : Func :=
  Build_Func Tvoid stock_contiguous_annotation_params
    CC_C Ar_Definite exception_spec.MayThrow (Some (Impl
      (Sseq (map stock_shrink_discard stock_contiguous_annotation_arg_names)))).

Lemma stock_uint_destroy_in_tu :
  stock_decision_tu.(symbols) !! stock_uint_destroy_name = Some (Omethod stock_uint_destroy_ast).
Proof. vm_compute. reflexivity. Qed.

Lemma stock_uint_to_address_in_tu :
  stock_decision_tu.(symbols) !! stock_uint_to_address_name = Some (Ofunction stock_uint_to_address_ast).
Proof. vm_compute. reflexivity. Qed.

Lemma stock_contiguous_annotation_in_tu :
  stock_decision_tu.(symbols) !! stock_contiguous_annotation_name = Some (Ofunction stock_contiguous_annotation_ast).
Proof. vm_compute. reflexivity. Qed.

Definition stock_vector_base_destruct_name : obj_name :=
  Nscoped stock_score_vector_class (Nfunction function_qualifiers.N "__base_destruct_at_end" [stock_uint_pointer]).
Definition stock_vector_destruct_name : obj_name :=
  Nscoped stock_score_vector_class (Nfunction function_qualifiers.N "__destruct_at_end" [stock_uint_pointer]).
Definition stock_vector_pop_back_name : obj_name :=
  Nscoped stock_score_vector_class (Nfunction function_qualifiers.N "pop_back" []).
Local Definition stock_vector_this := Ethis (Tptr (Tnamed stock_score_vector_class)).
Local Definition stock_vector_end_field :=
  Emember true stock_vector_this (field_name.Id "__end_") false stock_uint_pointer.
Definition stock_vector_store_end :=
  Sexpr (Eassign stock_vector_end_field (stock_shrink_read_pointer "__new_last") stock_uint_pointer).
Definition stock_vector_shrink_prev :=
  Ecast Cl2r (Epredec (Evar "__soon_to_be_end" stock_uint_pointer) stock_uint_pointer).
Definition stock_uint_to_address_type : type :=
  Tfunction (@FunctionType type CC_C Ar_Definite stock_uint_pointer [stock_uint_pointer]).
Local Definition stock_uint_address_call e :=
  Ecall (Ecast Cfun2ptr (Eglobal stock_uint_to_address_name stock_uint_to_address_type)) [e].
Definition stock_vector_shrink_address := stock_uint_address_call stock_vector_shrink_prev.
Definition stock_vector_shrink_more :=
  Ebinop Bneq (stock_shrink_read_pointer "__new_last")
    (stock_shrink_read_pointer "__soon_to_be_end") Tbool.
Definition stock_vector_capacity_class : globname :=
  Nscoped stock_score_vector_class (Nfirst_child "__cap_").
Local Definition stock_vector_capacity_expr (obj : Expr) :=
  Emember true obj (Nfirst_child "__cap_") false (Tnamed stock_vector_capacity_class).
Definition stock_vector_allocator_expr :=
  Emember false (stock_vector_capacity_expr stock_vector_this) (field_name.Id "__alloc_")
    false (Tnamed stock_uint_allocator_class).
Local Definition stock_vector_const_this := Ethis (Tptr (Tconst (Tnamed stock_score_vector_class))).
Local Definition stock_const_uint_pointer := Tptr (Tconst Tuint).
Definition stock_vector_data_name : obj_name :=
  Nscoped stock_score_vector_class (Nfunction function_qualifiers.Nc "data" []).
Local Definition stock_vector_data_call :=
  stock_uint_address_call (indexed_buffer_read_on true stock_score_vector_class Tuint "__begin_").
Definition stock_vector_data_ast : Method :=
  Build_Method stock_const_uint_pointer stock_score_vector_class QC [] CC_C Ar_Definite exception_spec.NoThrow
    (Some (UserDefined (Sseq [Sreturn (Some (Ecast (Cnoop stock_const_uint_pointer) stock_vector_data_call))]))).

Lemma stock_vector_data_in_tu :
  stock_decision_tu.(symbols) !! stock_vector_data_name = Some (Omethod stock_vector_data_ast).
Proof. vm_compute. reflexivity. Qed.

Local Definition stock_vector_capacity_end :=
  Ecast Cl2r (Emember false (stock_vector_capacity_expr stock_vector_const_this)
    (field_name.Id "__cap_") false stock_uint_pointer).
Local Definition stock_vector_capacity_value :=
  Eexplicit_cast cast_style.static Tulong (Ecast (Cnoop Tulong) (Ecast (Cintegral Tulong)
    (Ebinop Bsub stock_vector_capacity_end
      (indexed_buffer_read_on true stock_score_vector_class Tuint "__begin_") Tlong))).
Definition stock_vector_capacity_name : obj_name :=
  Nscoped stock_score_vector_class (Nfunction function_qualifiers.Nc "capacity" []).
Definition stock_vector_capacity_ast : Method :=
  Build_Method Tulong stock_score_vector_class QC [] CC_C Ar_Definite exception_spec.NoThrow
    (Some (UserDefined (Sseq [Sreturn (Some stock_vector_capacity_value)]))).

Lemma stock_vector_capacity_in_tu :
  stock_decision_tu.(symbols) !! stock_vector_capacity_name = Some (Omethod stock_vector_capacity_ast).
Proof. vm_compute. reflexivity. Qed.
Definition stock_uint_traits_destroy_type : type :=
  Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [stock_uint_allocator_ref; stock_uint_pointer]).
Definition stock_vector_shrink_destroy :=
  Ecall (Ecast Cfun2ptr (Eglobal stock_uint_traits_destroy_name stock_uint_traits_destroy_type))
    [stock_vector_allocator_expr; stock_vector_shrink_address].
Local Definition stock_vector_shrink_loop :=
  Swhile None stock_vector_shrink_more (Sexpr stock_vector_shrink_destroy).
Local Definition stock_vector_shrink_cursor :=
  Sdecl [Dvar "__soon_to_be_end" stock_uint_pointer (Some (Ecast Cl2r stock_vector_end_field))].
Definition stock_vector_base_destruct_ast : Method :=
  Build_Method Tvoid stock_score_vector_class QM [("__new_last", stock_uint_pointer)]%pstring
    CC_C Ar_Definite exception_spec.NoThrow (Some (UserDefined (Sseq
      [stock_vector_shrink_cursor; stock_vector_shrink_loop; stock_vector_store_end]))).

Lemma stock_vector_base_destruct_in_tu :
  stock_decision_tu.(symbols) !! stock_vector_base_destruct_name = Some (Omethod stock_vector_base_destruct_ast).
Proof. vm_compute. reflexivity. Qed.
Definition stock_vector_member_call (obj : Expr) (name : obj_name) ret args exprs :=
  Emember_call true
    (inl (name, Direct, Tfunction (@FunctionType type CC_C Ar_Definite ret args))) obj exprs.
Local Definition stock_vector_to_const :=
  Ecast (Cnoop (Tptr (Tconst (Tnamed stock_score_vector_class)))) stock_vector_this.
Local Definition stock_vector_shrink_name : obj_name :=
  Nscoped stock_score_vector_class (Nfunction function_qualifiers.Nc "__annotate_shrink" [Tulong]).
Local Definition stock_vector_destruct_size :=
  stock_vector_member_call stock_vector_to_const stock_score_vector_size_name Tulong [] [].
Local Definition stock_vector_destruct_size_decl :=
  Sdecl [Dvar "__old_size" Tulong (Some stock_vector_destruct_size)].
Local Definition stock_vector_base_destruct_call :=
  stock_vector_member_call stock_vector_this stock_vector_base_destruct_name Tvoid
    [stock_uint_pointer] [stock_shrink_read_pointer "__new_last"].
Local Definition stock_vector_annotate_shrink_call :=
  stock_vector_member_call stock_vector_to_const stock_vector_shrink_name Tvoid
    [Tulong] [Ecast Cl2r (Evar "__old_size" Tulong)].
Definition stock_vector_destruct_ast : Method :=
  Build_Method Tvoid stock_score_vector_class QM [("__new_last", stock_uint_pointer)]%pstring
    CC_C Ar_Definite exception_spec.NoThrow (Some (UserDefined (Sseq
      [stock_vector_destruct_size_decl; Sexpr stock_vector_base_destruct_call;
       Sexpr stock_vector_annotate_shrink_call]))).

Lemma stock_vector_destruct_in_tu :
  stock_decision_tu.(symbols) !! stock_vector_destruct_name = Some (Omethod stock_vector_destruct_ast).
Proof. vm_compute. reflexivity. Qed.

Definition stock_vector_pop_back_ast : Method :=
  Build_Method Tvoid stock_score_vector_class QM [] CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq
      [release_assert;
       Sexpr (Emember_call true
         (inl (stock_vector_destruct_name, Direct,
           Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [stock_uint_pointer])))
         stock_vector_this [stock_score_vector_last])]))).

Lemma stock_vector_pop_back_in_tu :
  stock_decision_tu.(symbols) !! stock_vector_pop_back_name = Some (Omethod stock_vector_pop_back_ast).
Proof. vm_compute. reflexivity. Qed.

Definition stock_vector_annotate_storage_name : obj_name :=
  Nscoped stock_score_vector_class (Nfunction function_qualifiers.Nc "__annotate_contiguous_container"
    [stock_const_void_pointer; stock_const_void_pointer]).
Local Definition stock_vector_annotation_data :=
  stock_vector_member_call stock_vector_const_this stock_vector_data_name stock_const_uint_pointer [] [].
Local Definition stock_vector_annotation_capacity :=
  stock_vector_member_call stock_vector_const_this stock_vector_capacity_name Tulong [] [].
Local Definition stock_vector_annotation_size :=
  stock_vector_member_call stock_vector_const_this stock_score_vector_size_name Tulong [] [].
Local Definition stock_annotation_ptr e := Ecast (Cbitcast stock_const_void_pointer) e.
Local Definition stock_annotation_endpoint count :=
  stock_annotation_ptr (Ebinop Badd stock_vector_annotation_data count stock_const_uint_pointer).
Local Definition stock_annotation_read ty (arg : ident) := Ecast Cl2r (Evar arg ty).
Local Definition stock_annotation_storage_args :=
  [stock_annotation_ptr stock_vector_annotation_data;
   stock_annotation_endpoint stock_vector_annotation_capacity;
   stock_annotation_read stock_const_void_pointer "__old_mid";
   stock_annotation_read stock_const_void_pointer "__new_mid"].
Definition stock_annotation_call name args :=
  Ecall (Ecast Cfun2ptr (Eglobal name
    (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid (replicate 4 stock_const_void_pointer))))) args.
Local Definition stock_annotation_storage_call :=
  stock_annotation_call stock_contiguous_annotation_name stock_annotation_storage_args.
Definition stock_vector_annotate_storage_ast : Method :=
  Build_Method Tvoid stock_score_vector_class QC
    [("__old_mid", stock_const_void_pointer); ("__new_mid", stock_const_void_pointer)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow (Some (UserDefined (Sseq [Sexpr stock_annotation_storage_call]))).

Lemma stock_vector_annotate_storage_in_tu :
  stock_decision_tu.(symbols) !! stock_vector_annotate_storage_name =
    Some (Omethod stock_vector_annotate_storage_ast).
Proof. vm_compute. reflexivity. Qed.

Local Definition stock_annotate_shrink_args :=
  [stock_annotation_endpoint (stock_annotation_read Tulong "__old_size");
   stock_annotation_endpoint stock_vector_annotation_size].
Local Definition stock_annotate_shrink_body :=
  stock_vector_member_call stock_vector_const_this stock_vector_annotate_storage_name Tvoid
    [stock_const_void_pointer; stock_const_void_pointer] stock_annotate_shrink_args.
Definition stock_vector_annotate_shrink_ast : Method :=
  Build_Method Tvoid stock_score_vector_class QC [("__old_size", Tulong)]%pstring
    CC_C Ar_Definite exception_spec.NoThrow (Some (UserDefined (Sseq [Sexpr stock_annotate_shrink_body]))).

Lemma stock_vector_annotate_shrink_in_tu :
  stock_decision_tu.(symbols) !! stock_vector_shrink_name = Some (Omethod stock_vector_annotate_shrink_ast).
Proof. vm_compute. reflexivity. Qed.

Section ShrinkScalars.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_shrink_read_pointer ρ arg (pa target : ptr) q K :
    _local ρ arg = pa ->
    pa |-> primR stock_uint_pointer q$m (Vptr target) **
    (pa |-> primR stock_uint_pointer q$m (Vptr target) -* K (Vptr target) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ (stock_shrink_read_pointer arg) K.
  Proof.
    intros Hlocal. iIntros "[Hp HK]".
    unfold stock_shrink_read_pointer. iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_var.
    rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to stock_uint_pointer pa) with "Hp") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vptr target). iSplit.
    - iExists (cQp.mk false q). iFrame "Hp".
    - iApply ("HK" with "Hp").
  Qed.

  Definition stock_vector_capacity_address (vec : ptr) :=
    vec ,, @o_field σ (Field stock_score_vector_class (Nfirst_child "__cap_")).
  Definition stock_vector_allocator_address (vec : ptr) :=
    stock_vector_capacity_address vec ,, @o_field σ (Field stock_vector_capacity_class (field_name.Id "__alloc_")).

  Definition stock_vector_capacity_endR (vec cap : ptr) qc qe : mpred :=
    (stock_vector_capacity_address vec |-> structR stock_vector_capacity_class qc$m **
     stock_vector_capacity_address vec ,, @o_field σ (Field stock_vector_capacity_class (field_name.Id "__cap_"))
       |-> primR stock_uint_pointer qe$m (Vptr cap))%I.

  Local Lemma wp_stock_vector_capacity_end ρ (vec cap : ptr) qs qc qe K :
    _this ρ = vec ->
    let V := (vec |-> structR stock_score_vector_class qs$m)%I in
    let C := stock_vector_capacity_endR vec cap qc qe in
    V ** C ** (V -* C -* K (Vptr cap) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ stock_vector_capacity_end K.
  Proof.
    intros Hthis. cbn zeta. iIntros "(Hvec & [Hcap Hend] & HK)".
    unfold stock_vector_capacity_end, stock_vector_capacity_expr, stock_vector_const_this.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_member; [reflexivity|].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_score_vector_class vec qs true
      with "[$Hvec Hcap Hend HK]"); [exact Hthis|].
    iIntros "Hvec". cbn [read_decl erase_qualifiers].
    iDestruct (structR_reference_to with "Hcap") as "#Hcap_ref".
    iDestruct (observe (reference_to stock_uint_pointer _) with "Hend") as "#Hend_ref".
    iSplitR; [iExact "Hcap_ref"|]. iSplitR; [iExact "Hend_ref"|].
    iExists (Vptr cap). iSplit.
    - iExists (cQp.mk false qe). iFrame.
    - iApply ("HK" with "Hvec [Hcap Hend]"). unfold stock_vector_capacity_endR. iFrame.
  Qed.

  Local Lemma wp_stock_vector_capacity_sub ρ (vec buffer : ptr) qs qb qc qe count K :
    _this ρ = vec -> is_Some (size_of σ Tuint) -> has_type_prop (Vint count) Tlong ->
    let B := (vec |-> stock_score_vectorR qs qb buffer)%I in
    let C := stock_vector_capacity_endR vec (buffer .[ Tuint ! count ]) qc qe in
    B ** C ** (B -* C -* K (Vint count) (1 >*> 1)%free)
    |-- wp_operand stock_decision_tu ρ (Ebinop Bsub stock_vector_capacity_end
      (indexed_buffer_read_on true stock_score_vector_class Tuint "__begin_") Tlong) K.
  Proof.
    intros Hthis Hsize Hcount. cbn zeta.
    iIntros "(Hvec & Hcap & HK)".
    iEval (unfold stock_score_vectorR, indexed_bufferR; rewrite _at_sep _at_offsetR) in "Hvec".
    iDestruct "Hvec" as "[Hvec Hbegin]".
    iEval (unfold stock_vector_capacity_endR) in "Hcap". iDestruct "Hcap" as "[Hcap Hend]".
    iDestruct (observe (has_type (Vptr buffer) stock_uint_pointer) with "Hbegin") as "#Hbegin_type".
    iDestruct (observe (has_type (Vptr (buffer .[ Tuint ! count ])) stock_uint_pointer)
      with "Hend") as "#Hend_type".
    iAssert (stock_vector_capacity_endR vec (buffer .[ Tuint ! count ]) qc qe)
      with "[Hcap Hend]" as "Hcap".
    { unfold stock_vector_capacity_endR. iFrame. }
    iApply wp_operand_binop; [reflexivity|]. iApply eval2_intro. iSplit.
    - iApply (wp_stock_vector_capacity_end with "[$Hvec $Hcap Hbegin HK]"); [exact Hthis|].
      iIntros "Hvec Hcap".
      iApply (wp_stock_score_vector_endpoint with "[$Hvec $Hbegin Hcap HK]"); [exact Hthis|].
      iIntros "Hvec Hbegin". iExists (Vint count). iSplitR.
      + iSplitR; [iApply (stock_vector_extent_sub with "[$Hend_type $Hbegin_type]"); assumption|done].
      + iApply ("HK" with "[Hvec Hbegin] Hcap").
        unfold stock_score_vectorR, indexed_bufferR. rewrite _at_sep _at_offsetR. iFrame.
    - iApply (wp_stock_score_vector_endpoint with "[$Hvec $Hbegin Hcap HK]"); [exact Hthis|].
      iIntros "Hvec Hbegin".
      iApply (wp_stock_vector_capacity_end with "[$Hvec $Hcap Hbegin HK]"); [exact Hthis|].
      iIntros "Hvec Hcap". iExists (Vint count). iSplitR.
      + iSplitR; [iApply (stock_vector_extent_sub with "[$Hend_type $Hbegin_type]"); assumption|done].
      + iApply ("HK" with "[Hvec Hbegin] Hcap").
        unfold stock_score_vectorR, indexed_bufferR. rewrite _at_sep _at_offsetR. iFrame.
  Qed.

  Theorem wp_stock_vector_capacity (vec buffer : ptr) qs qb qc qe count (Q : ptr -> epred) :
    is_Some (size_of σ Tuint) -> 0 <= count <= 9223372036854775807 ->
    let B := (vec |-> stock_score_vectorR qs qb buffer)%I in
    let C := stock_vector_capacity_endR vec (buffer .[ Tuint ! count ]) qc qe in
    B ** C ** (Forall rp : ptr, B -* C -* rp |-> primR Tulong 1$m (Vint count) -* Q rp)
    |-- wp_method stock_decision_tu stock_vector_capacity_ast [vec] Q.
  Proof.
    intros Hsize Hcount. cbn zeta. iIntros "(Hvec & Hcap & HQ)".
    assert (Hlong : has_type_prop (Vint count) Tlong).
    { rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia. }
    iApply wp_method_intro. unfold stock_vector_capacity_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    unfold stock_vector_capacity_value. iApply wp_operand_explicit_cast. iApply wp_operand_cast_noop.
    iApply wp_operand_cast_integral.
    iApply (wp_stock_vector_capacity_sub with "[$Hvec $Hcap HQ]"); [reflexivity|exact Hsize|exact Hlong|].
    iIntros "Hvec Hcap".
    iExists (Vint count). iSplitR.
    - iPureIntro. unfold conv_int. split; [exact Hlong|].
      cbn [representation_type]. unfold to_unsigned.
      f_equal. symmetry. apply Z.mod_small. cbn. lia.
    - iSplitR.
      { rewrite has_type_nonptr //. iPureIntro.
        rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia. }
      iIntros "Hret". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hret".
      iApply (ft_nop_seq _ _ _ (ft_nop_id stock_decision_tu) (ft_nop_id stock_decision_tu)).
      iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
      iModIntro. simpl. iNext. iApply ("HQ" with "Hvec Hcap Hret").
  Qed.

  Theorem wp_stock_vector_allocator ρ (vec : ptr) qs qc K :
    _this ρ = vec ->
    let V := (vec |-> structR stock_score_vector_class qs$m)%I in
    V ** stock_vector_capacity_address vec |-> structR stock_vector_capacity_class qc$m **
    reference_to (Tnamed stock_uint_allocator_class) (stock_vector_allocator_address vec) **
    (V -* stock_vector_capacity_address vec |-> structR stock_vector_capacity_class qc$m -*
      K (stock_vector_allocator_address vec) FreeTemps.id)
    |-- wp_lval stock_decision_tu ρ stock_vector_allocator_expr K.
  Proof.
    intros Hthis. cbn zeta. iIntros "(Hvec & Hcap & #Halloc & HK)".
    unfold stock_vector_allocator_expr, stock_vector_capacity_expr, stock_vector_this.
    iApply wp_lval_member; [reflexivity|].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_score_vector_class vec qs false
      with "[$Hvec Hcap HK]"); [exact Hthis|].
    iIntros "Hvec". cbn [read_decl erase_qualifiers].
    iDestruct (structR_reference_to with "Hcap") as "#Hcap_ref".
    iSplitR; [iExact "Hcap_ref"|].
    iSplitR; [iExact "Halloc"|].
    iApply ("HK" with "Hvec Hcap").
  Qed.

  Theorem wp_stock_vector_shrink_more ρ (pnew cursor buffer : ptr) qnew qcursor index pos sz K :
    _local ρ "__new_last" = pnew -> _local ρ "__soon_to_be_end" = cursor ->
    size_of σ Tuint = Some sz -> (0 < sz)%N ->
    let Last := buffer .[ Tuint ! index ] in
    let Current := buffer .[ Tuint ! pos ] in
    let N := (pnew |-> primR stock_uint_pointer qnew$m (Vptr Last))%I in
    let C := (cursor |-> primR stock_uint_pointer qcursor$m (Vptr Current))%I in
    N ** C ** (N -* C -* K (Vbool (negb (bool_decide (index = pos)))) (1 >*> 1)%free)
    |-- wp_operand stock_decision_tu ρ stock_vector_shrink_more K.
  Proof.
    intros Hnew Hcursor Hsize Hpositive Last Current N C. iIntros "(Hnew & Hcursor & HK)".
    iDestruct (observe (has_type (Vptr Last) stock_uint_pointer) with "Hnew") as "#Hnew_type".
    iDestruct (observe (has_type (Vptr Current) stock_uint_pointer) with "Hcursor") as "#Hcursor_type".
    iAssert (eval_binop stock_decision_tu Bneq stock_uint_pointer stock_uint_pointer Tbool
      (Vptr Last) (Vptr Current) (Vbool (negb (bool_decide (index = pos))))) as "Hcompare".
    { iRight. iDestruct (has_type_ptr_valid with "Hnew_type") as "#Hnew_valid".
      iDestruct (has_type_ptr_valid with "Hcursor_type") as "#Hcursor_valid".
      iAssert (ptr_comparable Last Current (bool_decide (index = pos))) as "Hcomparable".
      { iApply (ptr_comparable_valid_idx Tuint _ _ buffer sz index pos
          Hsize Hpositive eq_refl eq_refl with "[$Hnew_valid $Hcursor_valid]"). }
      iDestruct (eval_ptr_neq stock_decision_tu Tuint Last Current
        (bool_decide (index = pos)) with "[Hcomparable]") as "[$ _]".
      rewrite -eval_ptr_eq. iFrame "Hcomparable Hnew_type Hcursor_type". }
    unfold stock_vector_shrink_more. iApply wp_operand_binop; [reflexivity|].
    iApply eval2_intro. iSplit.
    - iApply (wp_stock_shrink_read_pointer with "[$Hnew Hcursor HK Hcompare]"); [exact Hnew|].
      iIntros "Hnew".
      iApply (wp_stock_shrink_read_pointer with "[$Hcursor Hnew HK Hcompare]"); [exact Hcursor|].
      iIntros "Hcursor". iExists (Vbool _). iSplitR; [iFrame "Hcompare"; done|].
      iApply ("HK" with "Hnew Hcursor").
    - iApply (wp_stock_shrink_read_pointer with "[$Hcursor Hnew HK Hcompare]"); [exact Hcursor|].
      iIntros "Hcursor".
      iApply (wp_stock_shrink_read_pointer with "[$Hnew Hcursor HK Hcompare]"); [exact Hnew|].
      iIntros "Hnew". iExists (Vbool _). iSplitR; [iFrame "Hcompare"; done|].
      iApply ("HK" with "Hnew Hcursor").
  Qed.

  (** The loop decrements its local cursor and passes the live slot address
      to the allocator. The vector end field is updated later. *)
  Theorem wp_stock_vector_shrink_prev ρ (cursor buffer : ptr) index K :
    _local ρ "__soon_to_be_end" = cursor ->
    is_Some (size_of σ Tuint) ->
    let Prev := buffer .[ Tuint ! index ] in
    let C p := (cursor |-> primR stock_uint_pointer 1$m (Vptr p))%I in
    C (buffer .[ Tuint ! (index + 1) ]) ** reference_to Tuint Prev **
    (C Prev -* K (Vptr Prev) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ stock_vector_shrink_prev K.
  Proof.
    intros Hlocal Hsize. cbn zeta. iIntros "(Hcursor & #Hprev & HK)".
    iDestruct (observe (has_type (Vptr (buffer .[ Tuint ! (index + 1) ])) stock_uint_pointer)
      with "Hcursor") as "#Hend".
    unfold stock_vector_shrink_prev. iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_predec.
    unfold pre_op. iApply wp_lval_var. rewrite Hlocal.
    cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to stock_uint_pointer cursor) with "Hcursor") as "#Hcursor_ref".
    iSplitR; [iExact "Hcursor_ref"|].
    iExists (Vptr (buffer .[ Tuint ! (index + 1) ])), (Vptr (buffer .[ Tuint ! index ])).
    iSplit.
    - unfold inc_dec_op. cbn [stock_uint_pointer is_arithmetic is_pointer].
      iSplitL; [iApply (stock_vector_last_eval with "[$Hend $Hprev]"); exact Hsize|done].
    - iFrame "Hcursor". iIntros "Hcursor".
      iExists (Vptr (buffer .[ Tuint ! index ])). iSplit.
      + iExists (cQp.mk false 1). iFrame.
      + iApply ("HK" with "Hcursor").
  Qed.

  (** The allocator ends the lifetime of the scalar object. Its storage
      stays allocated and can be used by a later vector insertion. *)
  Theorem wp_stock_uint_destroy (alloc pa target : ptr) q value (Q : ptr -> epred) :
    let A := (pa |-> primR stock_uint_pointer q$m (Vptr target))%I in
    A ** target |-> primR Tuint 1$m (Vint value) **
    (Forall rp : ptr, A -* target |-> tblockR Tuint 1$m -*
      rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_decision_tu stock_uint_destroy_ast [alloc; pa] Q.
  Proof.
    cbn zeta. iIntros "(Harg & Hcell & HQ)".
    iApply wp_method_intro. unfold stock_uint_destroy_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro.
    iApply wp_expr. iNext.
    unfold wp_discard, stock_uint_destroy_expr.
    cbn [valcat_of type_of is_value_type].
    iApply wp_operand_pseudo_destructor_arrow; [reflexivity|].
    iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_deref.
    iApply (wp_stock_shrink_read_pointer with "[$Harg Hcell HQ]"); [reflexivity|].
    iIntros "Harg".
    iDestruct (observe (reference_to Tuint target) with "Hcell") as "#Href".
    iSplitR; [iExact "Href"|].
    iEval (rewrite primR_anyR) in "Hcell". iFrame "Hcell".
    iIntros "Hblock". iApply (ft_nop_id stock_decision_tu).
    iApply wp_block_fupd_mono. iApply wp_block_nil.
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iIntros (rp) "Hret". iModIntro.
    iApply ("HQ" with "Harg Hblock Hret").
  Qed.

  Theorem wp_stock_uint_traits_destroy (pref pa alloc target : ptr) qr q value (Q : ptr -> epred) :
    let R := (pref |-> primR stock_uint_allocator_ref qr$m (Vref alloc))%I in
    let A := (pa |-> primR stock_uint_pointer q$m (Vptr target))%I in
    denoteModule stock_decision_tu ** R ** A ** target |-> primR Tuint 1$m (Vint value) **
    (Forall rp : ptr, R -* A -* target |-> tblockR Tuint 1$m -*
      rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_func stock_decision_tu stock_uint_traits_destroy_ast [pref; pa] Q.
  Proof.
    cbn zeta. iIntros "(#Hmod & Href & Harg & Hcell & HQ)".
    iApply wp_func_intro. unfold stock_uint_traits_destroy_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard, stock_uint_destroy_call. cbn [valcat_of type_of is_value_type].
    iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn.
    unfold WPE.Mseq. cbn [read_arrow]. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_var. cbn [_local read_decl]. iExists alloc. iSplit.
    - iExists (cQp.mk false qr). iFrame "Href".
    - iIntros (pre post argument Hargs).
      destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post argument; simpl.
      iIntros (px). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
      iApply (wp_stock_shrink_read_pointer with "[$Harg Href Hcell HQ]"); [reflexivity|].
      iIntros "Harg Hpx". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hpx".
      unfold dispatch. iNext.
      iApply (denoteModule_wp_mfptr stock_decision_tu stock_uint_destroy_name stock_uint_destroy_ast
        stock_uint_allocator_class Tvoid [stock_uint_pointer] [alloc; px]
        with "[$Hmod Href Harg Hpx Hcell HQ]");
        [exact stock_uint_destroy_in_tu|reflexivity|eexists; reflexivity|].
      iApply (wp_stock_uint_destroy with "[$Hpx $Hcell Href Harg HQ]").
      iIntros (rp) "Hpx Hblock Hret".
      assert (Hdestroy :
        FreeTemps.seqs_rev (early_destroy stock_decision_tu
          (zip_with (fun '(ty, _) p => (ty, p)) [(stock_uint_pointer, stock_shrink_read_pointer "__p")] [px])) =
        (FreeTemps.delete None stock_uint_pointer px >*> FreeTemps.id)%free) by reflexivity.
      rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
      rewrite destroy_val_unfold /=. iApply anyR_wp_destroy_prim_val; [done|].
      iEval (rewrite primR_anyR) in "Hpx". iSplitL "Hpx"; [iExact "Hpx"|].
      iApply interp_intro_id. rewrite operand_receive.unlock.
      iExists Vvoid. iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
      iApply (ft_nop_seq stock_decision_tu _ _
        (ft_nop_seq stock_decision_tu _ _ (ft_nop_id stock_decision_tu) (ft_nop_id stock_decision_tu))
        (ft_nop_id stock_decision_tu)).
      iApply wp_block_fupd_mono. iApply wp_block_nil.
      rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
      iIntros (rv) "Hret". iNext. iApply ("HQ" with "Href Harg Hblock Hret").
  Qed.

  Lemma wp_stock_shrink_skip_decl ρ ss K :
    wp_block stock_decision_tu ρ ss K |-- wp_block stock_decision_tu ρ (Sdecl [] :: ss) K.
  Proof.
    iIntros "HK". rewrite (wp_block_unfold stock_decision_tu ρ (Sdecl [] :: ss) K) wp_decls_eq /=.
    iModIntro. iIntros "!>". iNext.
    iModIntro. iApply (wp_block_frame with "[] HK").
    iIntros (rt) "HK". destruct rt; rewrite /Kfree /Kfree_inner /=;
      iApply (ft_nop_id stock_decision_tu); iExact "HK".
  Qed.

  Theorem wp_stock_uint_to_address (pa target : ptr) q (Q : ptr -> epred) :
    let A := (pa |-> primR stock_uint_pointer q$m (Vptr target))%I in
    A ** (Forall rp : ptr, A -* rp |-> primR stock_uint_pointer 1$m (Vptr target) -* Q rp)
    |-- wp_func stock_decision_tu stock_uint_to_address_ast [pa] Q.
  Proof.
    cbn zeta. iIntros "[Harg HQ]".
    iApply wp_func_intro. unfold stock_uint_to_address_ast. cbn. iNext. iApply wp_seq.
    iApply wp_stock_shrink_skip_decl.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_shrink_read_pointer with "[$Harg HQ]"); [reflexivity|].
    iIntros "Harg Hret".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hret".
    iApply (ft_nop_id stock_decision_tu). iNext.
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. cbn. iNext. iApply ("HQ" with "Harg Hret").
  Qed.

  Local Lemma wp_stock_uint_address_call ρ e (result : ptr) (Before After : mpred) K :
    (forall K_e, Before ** (After -* K_e (Vptr result) FreeTemps.id)
      |-- wp_operand stock_decision_tu ρ e K_e) ->
    denoteModule stock_decision_tu **
    reference_to stock_uint_to_address_type (_global stock_uint_to_address_name) **
    Before **
    (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* After -* K (Vptr result) ft)
    |-- wp_operand stock_decision_tu ρ (stock_uint_address_call e) K.
  Proof.
    intros Hexpr. iIntros "(#Hmod & #Hfn & Hbefore & HK)".
    unfold stock_uint_address_call. iApply wp_operand_call.
    unfold wp_call. iIntros "%Hmodel".
    cbn [stock_uint_to_address_type]. unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_fun2ptr_cpp. iApply wp_lval_global.
    cbn [read_decl erase_qualifiers]. iSplitR; [iExact "Hfn"|].
    iExists (_global stock_uint_to_address_name). iSplitR; [done|].
    iIntros (pre post argument Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post argument; simpl.
    iIntros (pa). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (Hexpr with "[$Hbefore HK]").
    iIntros "Hafter Hpa". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hpa".
    iNext.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_uint_to_address_in_tu with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok stock_decision_tu Hmodel stock_uint_to_address_ast
      (_global stock_uint_to_address_name) with "Hcode") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_uint_to_address with "[$Hpa Hafter HK]").
    iIntros (rp) "Hpa Hret".
    rewrite -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Hpa". iFrame "Hpa".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists (Vptr result).
    iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hret". iFrame "Hret".
    iApply ("HK" with "[] Hafter").
    iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  (** The cursor update and pointer conversion form a single source
      expression in the destruction loop. *)
  Theorem wp_stock_vector_shrink_address ρ (cursor buffer : ptr) index K :
    _local ρ "__soon_to_be_end" = cursor ->
    is_Some (size_of σ Tuint) ->
    let Prev := buffer .[ Tuint ! index ] in
    let C p := (cursor |-> primR stock_uint_pointer 1$m (Vptr p))%I in
    denoteModule stock_decision_tu **
    reference_to stock_uint_to_address_type (_global stock_uint_to_address_name) **
    C (buffer .[ Tuint ! (index + 1) ]) ** reference_to Tuint Prev **
    (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* C Prev -* K (Vptr Prev) ft)
    |-- wp_operand stock_decision_tu ρ stock_vector_shrink_address K.
  Proof.
    intros Hlocal Hsize. cbn zeta.
    iIntros "(#Hmod & #Hfn & Hcursor & #Hprev & HK)".
    unfold stock_vector_shrink_address.
    set (Before := (cursor |-> primR stock_uint_pointer 1$m (Vptr (buffer .[ Tuint ! (index + 1) ])) **
      reference_to Tuint (buffer .[ Tuint ! index ]))%I).
    iApply (wp_stock_uint_address_call _ _ _ Before with "[$Hmod $Hfn Hcursor Hprev $HK]").
    - intros K_e. iIntros "([Hcursor #Hprev] & HK)".
      iApply (wp_stock_vector_shrink_prev with "[$Hcursor $Hprev $HK]"); assumption.
    - iFrame "Hcursor Hprev".
  Qed.

  Theorem wp_stock_vector_data (vec buffer : ptr) qs qb (Q : ptr -> epred) :
    let B := (vec |-> stock_score_vectorR qs qb buffer)%I in
    denoteModule stock_decision_tu **
    reference_to stock_uint_to_address_type (_global stock_uint_to_address_name) **
    B ** (Forall rp : ptr, B -* rp |-> primR (erase_qualifiers stock_const_uint_pointer) 1$m (Vptr buffer) -* Q rp)
    |-- wp_method stock_decision_tu stock_vector_data_ast [vec] Q.
  Proof.
    cbn zeta. iIntros "(#Hmod & #Hfn & Hvec & HQ)".
    iEval (unfold stock_score_vectorR, indexed_bufferR; rewrite _at_sep _at_offsetR) in "Hvec".
    iDestruct "Hvec" as "[Hstruct Hbegin]".
    iDestruct (observe (has_type (Vptr buffer) stock_uint_pointer) with "Hbegin") as "#Htyped".
    iAssert (has_type (Vptr buffer) stock_const_uint_pointer) as "#Hconst".
    { unfold stock_const_uint_pointer. rewrite !has_type_ptr'.
      iDestruct "Htyped" as "[$ %Halign]". iPureIntro.
      apply (proj2 (aligned_ptr_ty_erase_qualifiers _ _)). exact Halign. }
    iApply wp_method_intro. unfold stock_vector_data_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply wp_operand_cast_noop. unfold stock_vector_data_call.
    set (B := (vec |-> stock_score_vectorR qs qb buffer)%I).
    iApply (wp_stock_uint_address_call _ _ buffer B B with "[$Hmod $Hfn Hstruct Hbegin HQ]").
    - intros K_e. iIntros "[HB HK]". unfold B.
      iApply (wp_indexed_buffer_read_on with "[$HB HK]"); [reflexivity|reflexivity|].
      iIntros "HB". iApply ("HK" with "HB").
    - iSplitL "Hstruct Hbegin".
      { unfold B, stock_score_vectorR, indexed_bufferR. rewrite _at_sep _at_offsetR. iFrame. }
      iIntros (ft Hft) "HB". iSplitR; [iExact "Hconst"|]. iIntros "Hret".
      iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hret".
      iApply Hft. iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
      iModIntro. simpl. iNext. iApply ("HQ" with "HB Hret").
  Qed.

  Local Definition stock_vector_allocatorR (vec : ptr) qs qc : mpred :=
    (vec |-> structR stock_score_vector_class qs$m **
     stock_vector_capacity_address vec |-> structR stock_vector_capacity_class qc$m **
     reference_to (Tnamed stock_uint_allocator_class) (stock_vector_allocator_address vec))%I.

  Local Lemma wp_stock_vector_shrink_allocator_arg ρ (vec : ptr) qs qc K :
    _this ρ = vec ->
    let A := stock_vector_allocatorR vec qs qc in
    let Ref pa := (pa |-> primR stock_uint_allocator_ref 1$m
      (Vref (stock_vector_allocator_address vec)))%I in
    A ** (Forall pa : ptr, A -* Ref pa -* K pa FreeTemps.id)
    |-- call.wp_arg stock_decision_tu ρ stock_uint_allocator_ref stock_vector_allocator_expr K.
  Proof.
    intros Hthis. cbn zeta. iIntros "((Hvec & Hcap & #Halloc) & HK)".
    iIntros (pa). iApply wp_initialize_intro. cbn [qual_norm].
    iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_vector_allocator with "[$Hvec $Hcap $Halloc HK]"); [exact Hthis|].
    iIntros "Hvec Hcap Hpa". iApply ("HK" with "[Hvec Hcap] Hpa").
    unfold stock_vector_allocatorR. iFrame "#∗".
  Qed.

  Local Lemma wp_stock_vector_shrink_pointer_arg ρ (cursor buffer : ptr) index K :
    _local ρ "__soon_to_be_end" = cursor ->
    is_Some (size_of σ Tuint) ->
    let Prev := buffer .[ Tuint ! index ] in
    let C p := (cursor |-> primR stock_uint_pointer 1$m (Vptr p))%I in
    let Arg pa := (pa |-> primR stock_uint_pointer 1$m (Vptr Prev))%I in
    denoteModule stock_decision_tu **
    reference_to stock_uint_to_address_type (_global stock_uint_to_address_name) **
    C (buffer .[ Tuint ! (index + 1) ]) ** reference_to Tuint Prev **
    (Forall (pa : ptr) (ft : FreeTemps.t), [| ft_nop stock_decision_tu ft |] -*
      C Prev -* Arg pa -* K pa ft)
    |-- call.wp_arg stock_decision_tu ρ stock_uint_pointer stock_vector_shrink_address K.
  Proof.
    intros Hlocal Hsize. cbn zeta. iIntros "(#Hmod & #Hfn & Hcursor & #Hprev & HK)".
    iIntros (pa). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_vector_shrink_address with "[$Hmod $Hfn $Hcursor $Hprev HK]");
      [exact Hlocal|exact Hsize|].
    iIntros (ft Hft) "Hcursor Hpa". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hpa".
    iApply ("HK" with "[%] Hcursor Hpa"). exact Hft.
  Qed.

  (** One complete loop-body execution uses the allocator embedded in
      the vector and turns the last element into uninitialized storage. *)
  Theorem wp_stock_vector_shrink_destroy ρ (vec cursor buffer : ptr) qs qc index value K :
    _this ρ = vec -> _local ρ "__soon_to_be_end" = cursor ->
    is_Some (size_of σ Tuint) ->
    let A := stock_vector_allocatorR vec qs qc in
    let Prev := buffer .[ Tuint ! index ] in
    let C p := (cursor |-> primR stock_uint_pointer 1$m (Vptr p))%I in
    denoteModule stock_decision_tu **
    reference_to stock_uint_to_address_type (_global stock_uint_to_address_name) **
    reference_to stock_uint_traits_destroy_type (_global stock_uint_traits_destroy_name) **
    A ** C (buffer .[ Tuint ! (index + 1) ]) ** Prev |-> primR Tuint 1$m (Vint value) **
    (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -*
      A -* C Prev -* Prev |-> tblockR Tuint 1$m -* K Vvoid ft)
    |-- wp_operand stock_decision_tu ρ stock_vector_shrink_destroy K.
  Proof.
    intros Hthis Hlocal Hsize. cbn zeta.
    iIntros "(#Hmod & #Haddr & #Hfn & Halloc & Hcursor & Hcell & HK)".
    iDestruct (observe (reference_to Tuint _) with "Hcell") as "#Hprev".
    unfold stock_vector_shrink_destroy. iApply wp_operand_call.
    unfold wp_call. iIntros "%Hmodel". cbn [stock_uint_traits_destroy_type].
    unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_fun2ptr_cpp. iApply wp_lval_global.
    cbn [read_decl erase_qualifiers]. iSplitR; [iExact "Hfn"|].
    iExists (_global stock_uint_traits_destroy_name). iSplitR; [done|].
    set (Addr := (buffer .[ Tuint ! index ])).
    set (Alloc := stock_vector_allocator_address vec).
    set (A := stock_vector_allocatorR vec qs qc).
    set (Ref := fun p : ptr => (p |-> primR stock_uint_allocator_ref 1$m (Vref Alloc))%I).
    set (Arg := fun p : ptr => (p |-> primR stock_uint_pointer 1$m (Vptr Addr))%I).
    set (C := (cursor |-> primR stock_uint_pointer 1$m (Vptr Addr))%I).
    iAssert (Forall (pr pa : ptr) (ft : FreeTemps.t),
      [| ft_nop stock_decision_tu ft |] -* Ref pr -* Arg pa -* A -* C -*
      Addr |-> primR Tuint 1$m (Vint value) -*
      wp_fptr stock_uint_traits_destroy_type (_global stock_uint_traits_destroy_name)
        [pr; pa] (fun rp =>
          interp stock_decision_tu
            (FreeTemps.delete None stock_uint_pointer pa >*>
             (FreeTemps.delete None stock_uint_allocator_ref pr >*> 1))%free
            (operand_receive Tvoid rp (fun v => K v (ft >*> 1)%free))))%I
      with "[HK]" as "Hcall".
    { iIntros (pr pa ft Hft) "Href Harg Halloc Hcursor Hcell".
      iDestruct (denoteModule_denoteSymbol _ _ _ stock_uint_traits_destroy_in_tu with "Hmod") as "#Hcode".
      iEval (unfold denoteSymbol; cbn; rewrite _at_as_Rep) in "Hcode".
      iDestruct (code_at_ok stock_decision_tu Hmodel stock_uint_traits_destroy_ast
        (_global stock_uint_traits_destroy_name) with "Hcode") as "Hcall".
      iApply "Hcall".
      iApply (wp_stock_uint_traits_destroy with "[$Hmod $Href $Harg $Hcell Halloc Hcursor HK]").
      iIntros (rp) "Href Harg Hblock Hret".
      rewrite -interp_intro_seq -interp_intro_delete.
      iApply anyR_destroy_val_val; [reflexivity|].
      iEval (rewrite primR_anyR) in "Harg". iFrame "Harg".
      rewrite -interp_intro_seq -interp_intro_delete.
      iApply anyR_destroy_val_ref; [reflexivity|].
      iEval (rewrite primR_anyR) in "Href". iFrame "Href".
      iApply interp_intro_id. rewrite operand_receive.unlock.
      iExists Vvoid. iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
      iApply ("HK" with "[] Halloc Hcursor Hblock").
      iPureIntro. apply ft_nop_seq; [exact Hft|apply ft_nop_id]. }
    iIntros (pre post argument Hargs).
    destruct pre as [|unused [|extra [|more ?]]]; inversion Hargs; subst; simpl.
    - iApply (wp_stock_vector_shrink_allocator_arg with "[$Halloc Hcursor Hcell Hcall]"); [first [exact Hthis | reflexivity]|].
      iIntros (pr) "Halloc Href". iIntros (pre post argument Hargs2).
      destruct pre as [|unused [|extra ?]]; inversion Hargs2; subst; simpl.
      iApply (wp_stock_vector_shrink_pointer_arg with "[$Hmod $Haddr $Hcursor $Hprev Halloc Href Hcell Hcall]");
        [first [exact Hlocal | reflexivity]|exact Hsize|].
      iIntros (pa ft Hft) "Hcursor Harg". iNext.
      iApply ("Hcall" with "[] Href Harg Halloc Hcursor Hcell").
      iPureIntro. repeat apply ft_nop_seq; first [exact Hft|apply ft_nop_id].
    - iApply (wp_stock_vector_shrink_pointer_arg with "[$Hmod $Haddr $Hcursor $Hprev Halloc Hcell Hcall]");
        [first [exact Hlocal | reflexivity]|exact Hsize|].
      iIntros (pa ft Hft) "Hcursor Harg". iIntros (pre post argument Hargs2).
      destruct pre as [|unused [|extra ?]]; inversion Hargs2; subst; simpl.
      iApply (wp_stock_vector_shrink_allocator_arg with "[$Halloc Hcursor Harg Hcell Hcall]"); [first [exact Hthis | reflexivity]|].
      iIntros (pr) "Halloc Href". iNext.
      iApply ("Hcall" with "[] Href Harg Halloc Hcursor Hcell").
      iPureIntro. repeat apply ft_nop_seq; first [exact Hft|apply ft_nop_id].
  Qed.

  Local Lemma wp_stock_shrink_discard_in tu ρ arg pa ss K :
    _local ρ arg = pa ->
    reference_to stock_const_void_pointer pa **
    wp_block tu ρ ss K
    |-- wp_block tu ρ (stock_shrink_discard arg :: ss) K.
  Proof.
    intros Hlocal. iIntros "[#Href HK]".
    rewrite (wp_block_unfold tu ρ (stock_shrink_discard arg :: ss) K).
    iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard, stock_shrink_discard. cbn [type_of valcat_of].
    iApply wp_operand_explicit_cast. iApply wp_operand_cast_tovoid.
    cbn [wp_discard valcat_of is_bf_glvalue]. iApply wp_lval_var. rewrite Hlocal.
    cbn [read_decl erase_qualifiers].
    iSplitR; [rewrite -(reference_to_erase stock_const_void_pointer); iExact "Href"|].
    iApply (ft_nop_id tu).
    iApply wp_block_fupd_mono. iExact "HK".
  Qed.

  (** In the pinned non-sanitized SDK configuration, the annotation
      function evaluates four discarded arguments and changes no storage. *)
  Theorem wp_stock_contiguous_annotation_in tu (first last old_end new_end : ptr) (Q : ptr -> epred) :
    reference_to stock_const_void_pointer first **
    reference_to stock_const_void_pointer last **
    reference_to stock_const_void_pointer old_end **
    reference_to stock_const_void_pointer new_end **
    (Forall rp : ptr, rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_func tu stock_contiguous_annotation_ast [first; last; old_end; new_end] Q.
  Proof.
    iIntros "(#Hfirst & #Hlast & #Hold & #Hnew & HQ)".
    iApply wp_func_intro. unfold stock_contiguous_annotation_ast. cbn. iNext. iApply wp_seq.
    iApply (wp_stock_shrink_discard_in tu with "[$Hfirst HQ]"); [reflexivity|].
    iApply (wp_stock_shrink_discard_in tu with "[$Hlast HQ]"); [reflexivity|].
    iApply (wp_stock_shrink_discard_in tu with "[$Hold HQ]"); [reflexivity|].
    iApply (wp_stock_shrink_discard_in tu with "[$Hnew HQ]"); [reflexivity|].
    iApply wp_block_nil.
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iIntros (rp) "Hret". iNext. iApply ("HQ" with "Hret").
  Qed.

  Theorem wp_stock_contiguous_annotation (first last old_end new_end : ptr) (Q : ptr -> epred) :
    reference_to stock_const_void_pointer first **
    reference_to stock_const_void_pointer last **
    reference_to stock_const_void_pointer old_end **
    reference_to stock_const_void_pointer new_end **
    (Forall rp : ptr, rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_func stock_decision_tu stock_contiguous_annotation_ast [first; last; old_end; new_end] Q.
  Proof. apply wp_stock_contiguous_annotation_in. Qed.

  (** The release destructor commits the new logical extent through the
      end field. Ownership of the backing allocation is independent. *)
  Theorem wp_stock_vector_store_end ρ (vec pnew buffer : ptr) qs qb qnew count index ss K :
    _this ρ = vec -> _local ρ "__new_last" = pnew ->
    let V n := stock_score_vector_extentR vec buffer qs qb 1 n in
    let New := (pnew |-> primR stock_uint_pointer qnew$m (Vptr (buffer .[ Tuint ! index ])))%I in
    V count ** New ** (V index -* New -* wp_block stock_decision_tu ρ ss K)
    |-- wp_block stock_decision_tu ρ (stock_vector_store_end :: ss) K.
  Proof.
    intros Hthis Hlocal. cbn zeta. iIntros "([Hvec Hend] & Hnew & HK)".
    rewrite (wp_block_unfold stock_decision_tu ρ (stock_vector_store_end :: ss) K).
    iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard, stock_vector_store_end. cbn [valcat_of is_bf_glvalue].
    iApply wp_lval_assign.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver /=. unfold WPE.Mseq.
    iApply (wp_stock_shrink_read_pointer with "[$Hnew Hvec Hend HK]"); [exact Hlocal|].
    iIntros "Hnew".
    iEval (unfold stock_score_vectorR, indexed_bufferR; rewrite _at_sep) in "Hvec".
    iDestruct "Hvec" as "[Hst Hbegin]".
    unfold stock_vector_end_field, stock_vector_this. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_score_vector_class vec qs false
      with "[$Hst Hbegin Hend Hnew HK]"); [exact Hthis|].
    iIntros "Hst". cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to stock_uint_pointer _) with "Hend") as "#Hendref".
    iSplitR; [iExact "Hendref"|].
    iEval (rewrite primR_anyR) in "Hend". iFrame "Hend".
    iIntros "Hend". iEval (rewrite tptsto_fuzzyR_intro tptsto_fuzzyR_Vxxx_primR //) in "Hend".
    iApply (ft_nop_seq _ _ _ (ft_nop_id stock_decision_tu) (ft_nop_id stock_decision_tu)).
    iApply wp_block_fupd_mono.
    iApply ("HK" with "[Hst Hbegin Hend] Hnew").
    unfold stock_score_vector_extentR, stock_score_vectorR, indexed_bufferR.
    rewrite _at_sep. iFrame.
  Qed.

  Local Lemma wp_stock_vector_cursor_decl ρ (vec buffer : ptr) qs qb index ss K :
    _this ρ = vec ->
    let V := stock_score_vector_extentR vec buffer qs qb 1 (index + 1) in
    V ** (Forall cursor : ptr, V -*
      cursor |-> primR stock_uint_pointer 1$m (Vptr (buffer .[ Tuint ! (index + 1) ])) -*
      wp_block stock_decision_tu (Rbind "__soon_to_be_end" cursor ρ) ss
        (Kfree stock_decision_tu
          (1 >*> FreeTemps.delete (Some "__soon_to_be_end"%pstring) stock_uint_pointer cursor)%free K))
    |-- wp_block stock_decision_tu ρ (stock_vector_shrink_cursor :: ss) K.
  Proof.
    intros Hthis. cbn zeta. iIntros "[[Hvec Hend] HK]".
    rewrite (wp_block_unfold stock_decision_tu ρ (stock_vector_shrink_cursor :: ss) K).
    unfold stock_vector_shrink_cursor. rewrite wp_decls_eq /=.
    iModIntro. iNext. iIntros (cursor).
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    iEval (unfold stock_score_vectorR, indexed_bufferR; rewrite _at_sep) in "Hvec".
    iDestruct "Hvec" as "[Hstruct Hbegin]".
    change (Ecast Cl2r stock_vector_end_field) with
      (indexed_buffer_read_on false stock_score_vector_class Tuint "__end_").
    iApply (wp_stock_score_vector_endpoint with "[$Hstruct $Hend Hbegin HK]"); [exact Hthis|].
    iIntros "Hstruct Hend Hcursor".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hcursor".
    iApply (ft_nop_id stock_decision_tu). do 2 iModIntro. iNext. iModIntro.
    iApply ("HK" with "[Hstruct Hbegin Hend] Hcursor").
    unfold stock_score_vector_extentR, stock_score_vectorR, indexed_bufferR.
    rewrite _at_sep _at_offsetR. iFrame.
  Qed.

  Local Lemma wp_stock_vector_shrink_loop ρ (vec pnew cursor buffer : ptr) qs qc qnew index sz value ss K :
    _this ρ = vec -> _local ρ "__new_last" = pnew -> _local ρ "__soon_to_be_end" = cursor ->
    size_of σ Tuint = Some sz -> (0 < sz)%N ->
    let A := stock_vector_allocatorR vec qs qc in
    let Last := buffer .[ Tuint ! index ] in
    let New := (pnew |-> primR stock_uint_pointer qnew$m (Vptr Last))%I in
    let C pos := (cursor |-> primR stock_uint_pointer 1$m (Vptr (buffer .[ Tuint ! pos ])))%I in
    denoteModule stock_decision_tu **
    reference_to stock_uint_to_address_type (_global stock_uint_to_address_name) **
    reference_to stock_uint_traits_destroy_type (_global stock_uint_traits_destroy_name) **
    A ** New ** C (index + 1) ** Last |-> primR Tuint 1$m (Vint value) **
    (A -* New -* C index -* Last |-> tblockR Tuint 1$m -* wp_block stock_decision_tu ρ ss K)
    |-- wp_block stock_decision_tu ρ (stock_vector_shrink_loop :: ss) K.
  Proof.
    intros Hthis Hnew Hcursor Hsize Hpositive. cbn zeta.
    iIntros "(#Hmod & #Haddr & #Hfn & Halloc & Hnew & Hcursor & Hcell & HK)".
    rewrite (wp_block_unfold stock_decision_tu ρ (stock_vector_shrink_loop :: ss) K).
    iModIntro. iNext. iModIntro.
    unfold stock_vector_shrink_loop.
    iApply wp_while_unroll. unfold while_unroll. iApply wp_if.
    cbn [pre_stmt]. iNext. unfold wp_test.
    iApply (wp_stock_vector_shrink_more with "[$Hnew $Hcursor Halloc Hcell HK]");
      [exact Hnew|exact Hcursor|exact Hsize|exact Hpositive|].
    iIntros "Hnew Hcursor".
    replace (bool_decide (index = index + 1)) with false by
      (symmetry; apply bool_decide_false; lia).
    simpl. iApply (ft_nop_seq stock_decision_tu _ _
      (ft_nop_id stock_decision_tu) (ft_nop_id stock_decision_tu)).
    iApply wp_expr. iNext. unfold wp_discard. cbn [valcat_of type_of].
    iApply (wp_stock_vector_shrink_destroy with "[$Hmod $Haddr $Hfn $Halloc $Hcursor $Hcell Hnew HK]");
      [exact Hthis|exact Hcursor|rewrite Hsize; eauto|].
    iIntros (ft Hft) "Halloc Hcursor Hblock". iApply Hft.
    rewrite /Kloop /Kloop_inner /=. iNext.
    iApply wp_while_unroll. unfold while_unroll. iApply wp_if.
    cbn [pre_stmt]. iNext. unfold wp_test.
    iApply (wp_stock_vector_shrink_more with "[$Hnew $Hcursor Halloc Hblock HK]");
      [exact Hnew|exact Hcursor|exact Hsize|exact Hpositive|].
    iIntros "Hnew Hcursor". rewrite bool_decide_eq_true_2; [|reflexivity].
    simpl. iApply (ft_nop_seq stock_decision_tu _ _
      (ft_nop_id stock_decision_tu) (ft_nop_id stock_decision_tu)).
    iApply wp_break. iNext. iApply wp_block_fupd_mono.
    iApply ("HK" with "Halloc Hnew Hcursor Hblock").
  Qed.

  (** The release base shrink executes exactly one destruction when the
      requested end is one position before the current end. *)
  Theorem wp_stock_vector_base_destruct (vec buffer pnew : ptr) qs qb qc qnew index sz value
      (Q : ptr -> epred) :
    size_of σ Tuint = Some sz -> (0 < sz)%N ->
    let Last := buffer .[ Tuint ! index ] in
    let V n := stock_score_vector_extentR vec buffer qs qb 1 n in
    let New := (pnew |-> primR stock_uint_pointer qnew$m (Vptr Last))%I in
    let Cap := (stock_vector_capacity_address vec |-> structR stock_vector_capacity_class qc$m)%I in
    denoteModule stock_decision_tu **
    reference_to stock_uint_to_address_type (_global stock_uint_to_address_name) **
    reference_to stock_uint_traits_destroy_type (_global stock_uint_traits_destroy_name) **
    reference_to (Tnamed stock_uint_allocator_class) (stock_vector_allocator_address vec) **
    V (index + 1) ** New ** Cap ** Last |-> primR Tuint 1$m (Vint value) **
    (Forall rp : ptr, V index -* New -* Cap -* Last |-> tblockR Tuint 1$m -*
      rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_decision_tu stock_vector_base_destruct_ast [vec; pnew] Q.
  Proof.
    intros Hsize Hpositive. cbn zeta.
    iIntros "(#Hmod & #Haddr & #Hfn & #Halloc & Hvec & Hnew & Hcap & Hcell & HQ)".
    iApply wp_method_intro. unfold stock_vector_base_destruct_ast. cbn. iNext. iApply wp_seq.
    iApply (wp_stock_vector_cursor_decl with "[$Hvec Hnew Hcap Hcell HQ]"); [reflexivity|].
    iIntros (cursor) "[Hvec Hend] Hcursor".
    iEval (unfold stock_score_vectorR, indexed_bufferR; rewrite _at_sep) in "Hvec".
    iDestruct "Hvec" as "[Hstruct Hbegin]".
    iApply (wp_stock_vector_shrink_loop with
      "[$Hmod $Haddr $Hfn $Hnew $Hcursor $Hcell Hstruct Hcap Hbegin Hend HQ]");
      [reflexivity|reflexivity|reflexivity|exact Hsize|exact Hpositive|].
    iSplitL "Hstruct Hcap".
    { unfold stock_vector_allocatorR. iFrame "#∗". }
    iIntros "(Hstruct & Hcap & _) Hnew Hcursor Hblock".
    iApply (wp_stock_vector_store_end with "[$Hnew Hstruct Hbegin Hend Hcap Hcursor Hblock HQ]");
      [reflexivity|reflexivity|].
    iSplitL "Hstruct Hbegin Hend".
    { unfold stock_score_vector_extentR, stock_score_vectorR, indexed_bufferR.
      rewrite _at_sep. iFrame. }
    iIntros "Hvec Hnew". iApply wp_block_nil. rewrite /Kfree /Kfree_inner /=.
    rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Hcursor". iFrame "Hcursor".
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iIntros (rp) "Hret". iNext. iApply ("HQ" with "Hvec Hnew Hcap Hblock Hret").
  Qed.

  Local Lemma wp_stock_vector_const_cast ρ (vec : ptr) K :
    _this ρ = vec ->
    reference_to (Tnamed stock_score_vector_class) vec **
    K vec FreeTemps.id
    |-- read_arrow stock_decision_tu ρ true stock_vector_to_const K.
  Proof.
    intros Hthis. iIntros "[#Href HK]".
    cbn [read_arrow]. unfold stock_vector_to_const, stock_vector_this.
    iApply wp_operand_cast_noop. iApply wp_operand_this. rewrite Hthis.
    iDestruct (observe (valid_ptr vec) with "Href") as "#Hvalid".
    iDestruct (observe [| aligned_ptr_ty (Tnamed stock_score_vector_class) vec |]
      with "Href") as %Halign.
    iSplitR; [iExact "Hvalid"|].
    iSplitR.
    { rewrite has_type_ptr'. iFrame "Hvalid". iPureIntro.
      apply (proj2 (aligned_ptr_ty_erase_qualifiers _ _)). exact Halign. }
    iSplitR; [rewrite reference_to_erase; iExact "Href"|].
    iExact "HK".
  Qed.

  Lemma wp_stock_vector_const_member_noargs_in tu cls ρ (vec : ptr) obj name m ret result (P : mpred) K :
    language_version tu = lang_version.Cpp17 ->
    arrow_aggregate_type true (decltype_of_expr obj) = Some (Lvalue, QC, cls) ->
    tu.(symbols) !! name = Some (Omethod m) ->
    type_of_value (Omethod m) = Tmember_func (Tconst (Tnamed cls))
      (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite ret []))) ->
    is_Some m.(m_body) ->
    ~~ is_raw_or_undef result ->
    q_const (qual_norm (fun cv _ => cv) ret) = false ->
    type_of (stock_vector_member_call obj name ret [] []) = ret ->
    (forall K_o, reference_to (Tnamed cls) vec ** K_o vec FreeTemps.id
      |-- read_arrow tu ρ true obj K_o) ->
    (forall Q : ptr -> epred, P **
      (Forall rp : ptr, P -* rp |-> primR (erase_qualifiers ret) 1$m result -* Q rp)
      |-- wp_method tu m [vec] Q) ->
    denoteModule tu ** reference_to (Tnamed cls) vec **
    P ** (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* P -* K result ft)
    |-- wp_operand tu ρ (stock_vector_member_call obj name ret [] []) K.
  Proof.
    intros Hver Hshape Hsym Htype [body Hbody] Hval Hmutable Hret_type Hobj Hmethod.
    iIntros "(#Hmod & #Href & HP & HK)".
    unfold stock_vector_member_call. iApply wp_operand_member_call; [exact Hshape|].
    unfold wp_mcall.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply (Hobj with "[$Href HP HK]"). iSplitR; [done|].
    cbn [nd_seqs wp.WPE.Mmap]. unfold dispatch. iNext.
    unfold wp_mfptr. rewrite -Htype.
    iDestruct (observe [| tu ⊧ σ |] with "Hmod") as %Hmodel.
    iDestruct (denoteModule_denoteSymbol _ _ _ Hsym with "Hmod") as "#Hmethod".
    iEval (unfold denoteSymbol; rewrite Hbody _at_as_Rep) in "Hmethod".
    iDestruct (method_at_ok tu Hmodel m (_global name) with "Hmethod") as "Hcall".
    iApply "Hcall".
    iApply (Hmethod with "[$HP HK]"). iIntros (rp) "HP Hret".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists result. unfold stock_vector_member_call in Hret_type. rewrite Hret_type Hmutable.
    iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hret". iFrame "Hret".
    iApply ("HK" with "[] HP"). iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Lemma wp_stock_vector_const_member_noargs cls ρ (vec : ptr) obj name m ret result (P : mpred) K :
    arrow_aggregate_type true (decltype_of_expr obj) = Some (Lvalue, QC, cls) ->
    stock_decision_tu.(symbols) !! name = Some (Omethod m) ->
    type_of_value (Omethod m) = Tmember_func (Tconst (Tnamed cls))
      (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite ret []))) ->
    is_Some m.(m_body) ->
    ~~ is_raw_or_undef result ->
    q_const (qual_norm (fun cv _ => cv) ret) = false ->
    type_of (stock_vector_member_call obj name ret [] []) = ret ->
    (forall K_o, reference_to (Tnamed cls) vec ** K_o vec FreeTemps.id
      |-- read_arrow stock_decision_tu ρ true obj K_o) ->
    (forall Q : ptr -> epred, P **
      (Forall rp : ptr, P -* rp |-> primR (erase_qualifiers ret) 1$m result -* Q rp)
      |-- wp_method stock_decision_tu m [vec] Q) ->
    denoteModule stock_decision_tu ** reference_to (Tnamed cls) vec **
    P ** (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* P -* K result ft)
    |-- wp_operand stock_decision_tu ρ (stock_vector_member_call obj name ret [] []) K.
  Proof. apply wp_stock_vector_const_member_noargs_in; [reflexivity|..]. Qed.

  Local Lemma wp_stock_vector_destruct_size ρ (vec buffer : ptr) qs qb index K :
    _this ρ = vec -> is_Some (size_of σ Tuint) ->
    0 <= index + 1 <= 9223372036854775807 ->
    let V := stock_score_vector_extentR vec buffer qs qb 1 (index + 1) in
    denoteModule stock_decision_tu ** V **
    (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* V -* K (Vint (index + 1)) ft)
    |-- wp_operand stock_decision_tu ρ stock_vector_destruct_size K.
  Proof.
    intros Hthis Hsize Hindex V. iIntros "(#Hmod & Hvec & HK)".
    iEval (unfold V, stock_score_vector_extentR, stock_score_vectorR, indexed_bufferR;
      rewrite _at_sep) in "Hvec".
    iDestruct "Hvec" as "([Hstruct Hbegin] & Hend)".
    iDestruct (structR_reference_to with "Hstruct") as "#Href".
    unfold stock_vector_destruct_size.
    iApply (wp_stock_vector_const_member_noargs stock_score_vector_class _ vec _ _ stock_score_vector_size_ast _ _ V
      with "[$Hmod $Href Hstruct Hbegin Hend $HK]").
    - reflexivity.
    - exact stock_score_vector_size_in_tu.
    - reflexivity.
    - eexists; reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - intros. apply wp_stock_vector_const_cast. exact Hthis.
    - intros. apply wp_stock_score_vector_size; assumption.
    - unfold V, stock_score_vector_extentR, stock_score_vectorR, indexed_bufferR.
      rewrite _at_sep. iFrame.
  Qed.

  Local Lemma wp_stock_vector_const_this ρ (vec : ptr) K :
    _this ρ = vec ->
    reference_to (Tnamed stock_score_vector_class) vec ** K vec FreeTemps.id
    |-- read_arrow stock_decision_tu ρ true stock_vector_const_this K.
  Proof.
    intros Hthis. iIntros "[#Href HK]".
    cbn [read_arrow]. unfold stock_vector_const_this.
    iApply wp_operand_this. rewrite Hthis.
    iDestruct (observe (valid_ptr vec) with "Href") as "#Hvalid".
    iSplitR; [iExact "Hvalid"|].
    iSplitR; [rewrite reference_to_erase; iExact "Href"|].
    iExact "HK".
  Qed.

  Local Lemma wp_stock_vector_annotation_data ρ (vec buffer : ptr) qs qb K :
    _this ρ = vec ->
    let B := (vec |-> stock_score_vectorR qs qb buffer)%I in
    denoteModule stock_decision_tu **
    reference_to stock_uint_to_address_type (_global stock_uint_to_address_name) **
    B ** (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* B -* K (Vptr buffer) ft)
    |-- wp_operand stock_decision_tu ρ stock_vector_annotation_data K.
  Proof.
    intros Hthis B. iIntros "(#Hmod & #Haddr & HB & HK)".
    iEval (unfold B, stock_score_vectorR, indexed_bufferR; rewrite _at_sep) in "HB".
    iDestruct "HB" as "[Hstruct Hbegin]".
    iDestruct (structR_reference_to with "Hstruct") as "#Href".
    unfold stock_vector_annotation_data.
    set (P := (denoteModule stock_decision_tu **
      reference_to stock_uint_to_address_type (_global stock_uint_to_address_name) ** B)%I).
    iApply (wp_stock_vector_const_member_noargs stock_score_vector_class _ vec _ _ stock_vector_data_ast stock_const_uint_pointer (Vptr buffer) P
      with "[$Hmod $Href Hstruct Hbegin HK]").
    - reflexivity.
    - exact stock_vector_data_in_tu.
    - reflexivity.
    - eexists; reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - intros. apply wp_stock_vector_const_this. exact Hthis.
    - intros Q. iIntros "((#Hmod & #Haddr & HB) & HK)".
      iApply (wp_stock_vector_data with "[$Hmod $Haddr $HB HK]").
      iIntros (rp) "HB Hret". iApply ("HK" with "[HB] Hret"). unfold P. iFrame "#∗".
    - iSplitL "Hstruct Hbegin".
      + unfold P, B, stock_score_vectorR, indexed_bufferR. rewrite _at_sep. iFrame "#∗".
      + iIntros (ft Hft) "(_ & _ & HB)". iApply ("HK" with "[%] HB"). exact Hft.
  Qed.

  Local Lemma wp_stock_vector_annotation_capacity ρ (vec buffer : ptr) qs qb qc qe count K :
    _this ρ = vec -> is_Some (size_of σ Tuint) -> 0 <= count <= 9223372036854775807 ->
    let B := (vec |-> stock_score_vectorR qs qb buffer)%I in
    let C := stock_vector_capacity_endR vec (buffer .[ Tuint ! count ]) qc qe in
    denoteModule stock_decision_tu ** B ** C **
    (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* B -* C -* K (Vint count) ft)
    |-- wp_operand stock_decision_tu ρ stock_vector_annotation_capacity K.
  Proof.
    intros Hthis Hsize Hcount B C. iIntros "(#Hmod & HB & HC & HK)".
    iEval (unfold B, stock_score_vectorR, indexed_bufferR; rewrite _at_sep) in "HB".
    iDestruct "HB" as "[Hstruct Hbegin]".
    iDestruct (structR_reference_to with "Hstruct") as "#Href".
    unfold stock_vector_annotation_capacity.
    iApply (wp_stock_vector_const_member_noargs stock_score_vector_class _ vec _ _ stock_vector_capacity_ast Tulong (Vint count) (B ** C)%I
      with "[$Hmod $Href Hstruct Hbegin HC HK]").
    - reflexivity.
    - exact stock_vector_capacity_in_tu.
    - reflexivity.
    - eexists; reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - intros. apply wp_stock_vector_const_this. exact Hthis.
    - intros Q. iIntros "([HB HC] & HK)". iApply (wp_stock_vector_capacity with "[$HB $HC HK]");
        [exact Hsize|exact Hcount|].
      iIntros (rp) "HB HC Hret". iApply ("HK" with "[HB HC] Hret"). iFrame.
    - iSplitL "Hstruct Hbegin HC".
      + unfold B, stock_score_vectorR, indexed_bufferR. rewrite _at_sep. iFrame.
      + iIntros (ft Hft) "[HB HC]". iApply ("HK" with "[%] HB HC"). exact Hft.
  Qed.

  Local Lemma wp_stock_vector_annotation_size ρ (vec buffer : ptr) qs qb qe count K :
    _this ρ = vec -> is_Some (size_of σ Tuint) -> 0 <= count <= 9223372036854775807 ->
    let V := stock_score_vector_extentR vec buffer qs qb qe count in
    denoteModule stock_decision_tu ** V **
    (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* V -* K (Vint count) ft)
    |-- wp_operand stock_decision_tu ρ stock_vector_annotation_size K.
  Proof.
    intros Hthis Hsize Hcount V. iIntros "(#Hmod & Hvec & HK)".
    iEval (unfold V, stock_score_vector_extentR, stock_score_vectorR, indexed_bufferR;
      rewrite _at_sep) in "Hvec".
    iDestruct "Hvec" as "([Hstruct Hbegin] & Hend)".
    iDestruct (structR_reference_to with "Hstruct") as "#Href".
    unfold stock_vector_annotation_size.
    iApply (wp_stock_vector_const_member_noargs stock_score_vector_class _ vec _ _ stock_score_vector_size_ast _ _ V
      with "[$Hmod $Href Hstruct Hbegin Hend $HK]").
    - reflexivity.
    - exact stock_score_vector_size_in_tu.
    - reflexivity.
    - eexists; reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - intros. apply wp_stock_vector_const_this. exact Hthis.
    - intros. apply wp_stock_score_vector_size; assumption.
    - unfold V, stock_score_vector_extentR, stock_score_vectorR, indexed_bufferR.
      rewrite _at_sep. iFrame.
  Qed.

  Local Lemma stock_annotation_void_type (p : ptr) :
    valid_ptr p |-- has_type (Vptr p) stock_const_void_pointer.
  Proof.
    unfold stock_const_void_pointer. rewrite has_type_ptr'. iIntros "$".
    iPureIntro. apply (proj2 (aligned_ptr_ty_erase_qualifiers _ _)).
    exists 1%N. split; [apply align_of_void|apply aligned_ptr_min].
  Qed.

  (** The release annotation still evaluates the pointer arithmetic and
      casts before handing the addresses to the no-op annotation. *)
  Lemma wp_stock_annotation_endpoint ρ (vec buffer : ptr) qs qb (P : mpred) expr count K :
    _this ρ = vec -> is_Some (size_of σ Tuint) -> 0 <= count <= 9223372036854775807 ->
    type_of expr = Tulong ->
    let B := (vec |-> stock_score_vectorR qs qb buffer)%I in
    let Target := buffer .[ Tuint ! count ] in
    (forall K_e, B ** P **
      (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* B -* P -* K_e (Vint count) ft)
      |-- wp_operand stock_decision_tu ρ expr K_e) ->
    denoteModule stock_decision_tu **
    reference_to stock_uint_to_address_type (_global stock_uint_to_address_name) **
    valid_ptr Target ** B ** P **
    (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* B -* P -* K (Vptr Target) ft)
    |-- wp_operand stock_decision_tu ρ (stock_annotation_endpoint expr) K.
  Proof.
    intros Hthis Hsize Hcount Hexpr_type B Target Hexpr.
    iIntros "(#Hmod & #Haddr & #Hvalid & HB & HP & HK)".
    iEval (unfold B, stock_score_vectorR, indexed_bufferR; rewrite _at_sep _at_offsetR) in "HB".
    iDestruct "HB" as "[Hstruct Hbegin]".
    iDestruct (observe (has_type (Vptr buffer) stock_uint_pointer) with "Hbegin") as "#Htyped".
    iAssert B with "[Hstruct Hbegin]" as "HB".
    { unfold B, stock_score_vectorR, indexed_bufferR. rewrite _at_sep _at_offsetR. iFrame. }
    iAssert (eval_binop stock_decision_tu Badd (drop_qualifiers (type_of stock_vector_annotation_data))
      (drop_qualifiers (type_of expr)) (drop_qualifiers stock_const_uint_pointer)
      (Vptr buffer) (Vint count) (Vptr Target)) as "Heval".
    { rewrite Hexpr_type -(eval_binop_erase_all stock_decision_tu).
      iRight. iApply (eval_ptr_int_add stock_decision_tu int_rank.Ilong Unsigned
        buffer Target count Tuint); [assumption|reflexivity|].
      iFrame "Htyped Hvalid". rewrite (has_type_nonptr (Vint count) Tulong) //.
      iPureIntro. rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia. }
    unfold stock_annotation_endpoint, stock_annotation_ptr. iApply wp_operand_cast_bitcast.
    iApply wp_operand_binop; [reflexivity|]. iApply eval2_intro. iSplit.
    - iApply (wp_stock_vector_annotation_data with "[$Hmod $Haddr $HB HP HK Heval]"); [exact Hthis|].
      iIntros (ft Hft) "HB".
      iApply (Hexpr with "[$HB $HP HK Heval]"). iIntros (ft' Hft') "HB HP".
      iExists (Vptr Target). iSplitR.
      + iSplitL "Heval"; [iExact "Heval"|done].
      + iSplitR; [iApply stock_annotation_void_type; iExact "Hvalid"|].
        iApply ("HK" with "[] HB HP"). iPureIntro. apply ft_nop_seq; assumption.
    - iApply (Hexpr with "[$HB $HP HK Heval]"). iIntros (ft' Hft') "HB HP".
      iApply (wp_stock_vector_annotation_data with "[$Hmod $Haddr $HB HP HK Heval]"); [exact Hthis|].
      iIntros (ft Hft) "HB".
      iExists (Vptr Target). iSplitR.
      + iSplitL "Heval"; [iExact "Heval"|done].
      + iSplitR; [iApply stock_annotation_void_type; iExact "Hvalid"|].
        iApply ("HK" with "[] HB HP"). iPureIntro. apply ft_nop_seq; assumption.
  Qed.

  Definition stock_annotation_slot (p : ptr) : mpred :=
    (reference_to stock_const_void_pointer p **
     p |-> anyR (erase_qualifiers stock_const_void_pointer) 1$m)%I.

  Local Lemma wp_stock_annotation_ptr_args_in tu fuel (args : list (wp.WPE.M ptr)) (P : mpred) K :
    length args = fuel ->
    (forall arg, In arg args -> forall K_a,
      P ** (Forall (p : ptr) (ft : FreeTemps.t), [| ft_nop tu ft |] -*
        P -* stock_annotation_slot p -* K_a p ft)
      |-- arg K_a) ->
    P ** (Forall (ps : list ptr) (ft : FreeTemps.t),
      [| length ps = fuel |] -* [| ft_nop tu ft |] -*
      P -* ([∗ list] p ∈ ps, stock_annotation_slot p) -* K ps ft)
    |-- WPE.nd_seqs' fuel args K.
  Proof.
    revert args K. induction fuel as [|fuel IH]; intros args K Hlength Harg.
    - destruct args; [|discriminate]. simpl. iIntros "[HP HK]".
      iApply ("HK" $! [] FreeTemps.id with "[] [] HP []"); [done| |done].
      iPureIntro. apply ft_nop_id.
    - destruct args as [|first rest]; [discriminate|]. simpl. iIntros "[HP HK]".
      iIntros (pre post arg Hargs).
      iApply (Harg arg with "[$HP HK]").
      { rewrite Hargs. apply in_or_app. right. left. reflexivity. }
      iIntros (p ft Hft) "HP Hp". unfold wp.WPE.Mmap.
      iApply (IH with "[$HP Hp HK]").
      { rewrite (f_equal (@length _) Hargs) in Hlength.
        rewrite !app_length in Hlength |- *. simpl in Hlength. lia. }
      { intros a Ha K_a. apply Harg. rewrite Hargs.
        apply in_app_or in Ha. apply in_or_app. destruct Ha; [left|right; right]; assumption. }
      iIntros (ps ft' Hps Hft') "HP Hps".
      assert (Hpre : (length pre <= length ps)%nat).
      { pose proof (f_equal (@length _) Hargs) as Hparts.
        rewrite app_length /= in Hparts. simpl in Hlength. lia. }
      iApply ("HK" with "[] [] HP [Hp Hps]").
      { iPureIntro. rewrite app_length firstn_length /= skipn_length. lia. }
      { iPureIntro. apply ft_nop_seq; assumption. }
      rewrite big_sepL_app /=.
      iAssert (([∗ list] a ∈ firstn (length pre) ps, stock_annotation_slot a) **
        ([∗ list] a ∈ skipn (length pre) ps, stock_annotation_slot a))%I
        with "[Hps]" as "[Hpre Hpost]".
      { rewrite -big_sepL_app firstn_skipn. iExact "Hps". }
      iFrame.
  Qed.

  Lemma wp_stock_annotation_initialize_ptr_in tu ρ expr (target : ptr) (P : mpred) K :
    (forall K_e, P ** (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -*
      P -* K_e (Vptr target) ft) |-- wp_operand tu ρ expr K_e) ->
    P ** (Forall p : ptr, Forall ft : FreeTemps.t, [| ft_nop tu ft |] -*
      P -* stock_annotation_slot p -* K p ft)
    |-- call.wp_arg tu ρ stock_const_void_pointer expr K.
  Proof.
    intros Hexpr. iIntros "[HP HK]". iIntros (pa).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (Hexpr with "[$HP HK]").
    iIntros (ft Hft) "HP Harg".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
    iDestruct (observe (reference_to (erase_qualifiers stock_const_void_pointer) pa)
      with "Harg") as "#Href".
    iEval (rewrite primR_anyR) in "Harg".
    iApply ("HK" with "[%] HP [Harg]"); [exact Hft|].
    unfold stock_annotation_slot. iSplitR "Harg"; [|iExact "Harg"].
    rewrite (reference_to_erase stock_const_void_pointer)
      (reference_to_erase (erase_qualifiers stock_const_void_pointer)).
    iExact "Href".
  Qed.

  Lemma wp_stock_annotation_initialize_ptr ρ expr (target : ptr) (P : mpred) K :
    (forall K_e, P ** (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -*
      P -* K_e (Vptr target) ft) |-- wp_operand stock_decision_tu ρ expr K_e) ->
    P ** (Forall p : ptr, Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -*
      P -* stock_annotation_slot p -* K p ft)
    |-- call.wp_arg stock_decision_tu ρ stock_const_void_pointer expr K.
  Proof. apply wp_stock_annotation_initialize_ptr_in. Qed.

  Local Lemma wp_stock_annotation_destroy_slots_in tu (ps : list ptr) (Q : mpred) :
    ([∗ list] p ∈ ps, stock_annotation_slot p) ** Q
    |-- interp tu
      (FreeTemps.seqs_rev (map (FreeTemps.delete None stock_const_void_pointer) ps)) Q.
  Proof.
    induction ps as [|p ps IH] using rev_ind.
    - simpl. iIntros "[_ HQ]". by iApply interp_intro_id.
    - rewrite big_sepL_app /= map_app.
      rewrite /FreeTemps.seqs_rev foldl_app /= -interp_intro_seq -interp_intro_delete.
      iIntros "((Hps & [_ Hp] & _) & HQ)".
      rewrite destroy_val_unfold /=. iApply anyR_wp_destroy_prim_val; [done|].
      iSplitL "Hp"; [iExact "Hp"|]. iApply (IH with "[$Hps $HQ]").
  Qed.

  Lemma wp_stock_annotation_call_in tu ρ name args (P : mpred) K :
    language_version tu = lang_version.Cpp17 ->
    length args = 4%nat ->
    tu.(symbols) !! name = Some (Ofunction stock_contiguous_annotation_ast) ->
    (forall expr, In expr args -> forall K_a,
      P ** (Forall p : ptr, Forall ft : FreeTemps.t, [| ft_nop tu ft |] -*
        P -* stock_annotation_slot p -* K_a p ft)
      |-- call.wp_arg tu ρ stock_const_void_pointer expr K_a) ->
    denoteModule tu **
    reference_to (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid
      (replicate 4 stock_const_void_pointer))) (_global name) **
    P ** (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* P -* K Vvoid ft)
    |-- wp_operand tu ρ (stock_annotation_call name args) K.
  Proof.
    intros Hver Hlength Hsymbol Hargs.
    destruct args as [|e_first [|e_last [|e_old [|e_new [|extra ?]]]]]; inversion Hlength.
    iIntros "(#Hmod & #Hfn & HP & HK)".
    unfold stock_annotation_call. iApply wp_operand_call.
    unfold wp_call. iIntros "%Hmodel". rewrite Hver. unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_fun2ptr_cpp. iApply wp_lval_global.
    cbn [read_decl erase_qualifiers]. iSplitR; [rewrite -reference_to_erase; iExact "Hfn"|].
    iExists (_global name). iSplitR; [done|].
    iApply (wp_stock_annotation_ptr_args_in tu _ _ P with "[$HP HK]"); [reflexivity| |].
    { intros arg Hin K_a. simpl in Hin.
      destruct Hin as [<- | [<- | [<- | [<- | []]]]];
        apply Hargs; simpl; intuition. }
    iIntros (ps ft Hlen Hft) "HP Hps".
    destruct ps as [|first [|last [|old_end [|new_end [|extra ?]]]]]; inversion Hlen. cbn. iNext.
    iDestruct (denoteModule_denoteSymbol _ _ _ Hsymbol with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok tu Hmodel stock_contiguous_annotation_ast
      (_global name) with "Hcode") as "Hcall".
    iApply "Hcall".
    iEval (unfold stock_annotation_slot; cbn [big_sepL]) in "Hps".
    iDestruct "Hps" as "([#Hfirst_ref Hfirst] & [#Hlast_ref Hlast] & [#Hold_ref Hold] & [#Hnew_ref Hnew] & _)".
    iApply (wp_stock_contiguous_annotation_in tu first last old_end new_end with "[$Hfirst_ref $Hlast_ref $Hold_ref $Hnew_ref Hfirst Hlast Hold Hnew HP HK]").
    iIntros (rp) "Hret".
    iApply (wp_stock_annotation_destroy_slots_in tu [first; last; old_end; new_end] with
      "[Hfirst Hlast Hold Hnew HP HK Hret]").
    iSplitL "Hfirst Hlast Hold Hnew"; [simpl; unfold stock_annotation_slot; iFrame "#∗"|].
    rewrite operand_receive.unlock. iExists Vvoid.
    iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    iApply ("HK" with "[] HP"). iPureIntro. apply ft_nop_seq; [exact Hft|apply ft_nop_id].
  Qed.

  Lemma wp_stock_annotation_call ρ name args (P : mpred) K :
    length args = 4%nat ->
    stock_decision_tu.(symbols) !! name = Some (Ofunction stock_contiguous_annotation_ast) ->
    (forall expr, In expr args -> forall K_a,
      P ** (Forall p : ptr, Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -*
        P -* stock_annotation_slot p -* K_a p ft)
      |-- call.wp_arg stock_decision_tu ρ stock_const_void_pointer expr K_a) ->
    denoteModule stock_decision_tu **
    reference_to (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid
      (replicate 4 stock_const_void_pointer))) (_global name) **
    P ** (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* P -* K Vvoid ft)
    |-- wp_operand stock_decision_tu ρ (stock_annotation_call name args) K.
  Proof. apply wp_stock_annotation_call_in; [reflexivity|..]. Qed.

  Lemma wp_stock_annotation_read_ptr_in tu ρ arg (slot target : ptr) q K :
    _local ρ arg = slot ->
    let A := (slot |-> primR (erase_qualifiers stock_const_void_pointer) q$m (Vptr target))%I in
    A ** (A -* K (Vptr target) FreeTemps.id)
    |-- wp_operand tu ρ (stock_annotation_read stock_const_void_pointer arg) K.
  Proof.
    intros Hlocal. cbn zeta. iIntros "[HA HK]".
    unfold stock_annotation_read. iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_var. rewrite Hlocal.
    cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to (erase_qualifiers (erase_qualifiers stock_const_void_pointer)) slot)
      with "HA") as "#Href".
    iSplitR; [iExact "Href"|].
    iExists (Vptr target). iSplit.
    - iExists (cQp.mk false q). iFrame "HA".
    - iApply ("HK" with "HA").
  Qed.

  Lemma wp_stock_annotation_read_ptr ρ arg (slot target : ptr) q K :
    _local ρ arg = slot ->
    let A := (slot |-> primR (erase_qualifiers stock_const_void_pointer) q$m (Vptr target))%I in
    A ** (A -* K (Vptr target) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ (stock_annotation_read stock_const_void_pointer arg) K.
  Proof. apply wp_stock_annotation_read_ptr_in. Qed.

  Local Lemma wp_stock_annotation_storage (vec buffer pold pnew old_mid new_mid : ptr)
      qs qb qc qe qo qn capacity (Q : ptr -> epred) :
    is_Some (size_of σ Tuint) -> 0 <= capacity <= 9223372036854775807 ->
    let B := (vec |-> stock_score_vectorR qs qb buffer)%I in
    let C := stock_vector_capacity_endR vec (buffer .[ Tuint ! capacity ]) qc qe in
    let O := (pold |-> primR (erase_qualifiers stock_const_void_pointer) qo$m (Vptr old_mid))%I in
    let N := (pnew |-> primR (erase_qualifiers stock_const_void_pointer) qn$m (Vptr new_mid))%I in
    denoteModule stock_decision_tu **
    reference_to stock_uint_to_address_type (_global stock_uint_to_address_name) **
    reference_to (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid
      (replicate 4 stock_const_void_pointer))) (_global stock_contiguous_annotation_name) **
    B ** C ** O ** N **
    (Forall rp : ptr, B -* C -* O -* N -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_decision_tu stock_vector_annotate_storage_ast [vec; pold; pnew] Q.
  Proof.
    intros Hsize Hcapacity B C O N.
    iIntros "(#Hmod & #Haddr & #Hfn & HB & HC & HO & HN & HQ)".
    iApply wp_method_intro. unfold stock_vector_annotate_storage_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard. cbn [type_of valcat_of].
    set (P := (denoteModule stock_decision_tu **
      reference_to stock_uint_to_address_type (_global stock_uint_to_address_name) ** B ** C ** O ** N)%I).
    iApply (wp_stock_annotation_call _ stock_contiguous_annotation_name stock_annotation_storage_args P
      with "[$Hmod $Hfn HB HC HO HN HQ]"); [reflexivity|exact stock_contiguous_annotation_in_tu| |].
    { intros expr Hin K_a.
      unfold stock_annotation_storage_args in Hin. simpl in Hin.
      destruct Hin as [<- | [<- | [<- | [<- | []]]]].
      - iApply (wp_stock_annotation_initialize_ptr _ _ buffer P).
        intros K_e. iIntros "((#Hmod & #Haddr & HB & HC & HO & HN) & HK)".
        iEval (unfold B, stock_score_vectorR, indexed_bufferR; rewrite _at_sep _at_offsetR) in "HB".
        iDestruct "HB" as "[Hstruct Hbegin]".
        iDestruct (observe (has_type (Vptr buffer) stock_uint_pointer) with "Hbegin") as "#Htyped".
        iDestruct (has_type_ptr_valid with "Htyped") as "#Hvalid".
        iAssert B with "[Hstruct Hbegin]" as "HB".
        { unfold B, stock_score_vectorR, indexed_bufferR. rewrite _at_sep _at_offsetR. iFrame. }
        unfold stock_annotation_ptr. iApply wp_operand_cast_bitcast.
        iApply (wp_stock_vector_annotation_data with "[$Hmod $Haddr $HB HC HO HN HK]"); [reflexivity|].
        iIntros (ft Hft) "HB". iSplitR; [iApply stock_annotation_void_type; iExact "Hvalid"|].
        iApply ("HK" with "[%] [HB HC HO HN]"); [exact Hft|]. unfold P. iFrame "#∗".
      - iApply (wp_stock_annotation_initialize_ptr _ _ (buffer .[ Tuint ! capacity ]) P).
        intros K_e. iIntros "((#Hmod & #Haddr & HB & HC & HO & HN) & HK)".
        iEval (unfold C, stock_vector_capacity_endR) in "HC". iDestruct "HC" as "[Hcap Hend]".
        iDestruct (observe (has_type (Vptr (buffer .[ Tuint ! capacity ])) stock_uint_pointer)
          with "Hend") as "#Htyped".
        iDestruct (has_type_ptr_valid with "Htyped") as "#Hvalid".
        iAssert C with "[Hcap Hend]" as "HC". { unfold C, stock_vector_capacity_endR. iFrame. }
        set (Capacity := (denoteModule stock_decision_tu ** C)%I).
        iApply (wp_stock_annotation_endpoint _ _ _ _ _ Capacity _ capacity
          with "[$Hmod $Haddr $Hvalid $HB HC HO HN HK]");
          [reflexivity|exact Hsize|exact Hcapacity|reflexivity| |].
        + intros K_count. iIntros "(HB & [#Hmod HC] & HK)".
          iApply (wp_stock_vector_annotation_capacity with "[$Hmod $HB $HC HK]");
            [reflexivity|exact Hsize|exact Hcapacity|].
          iIntros (ft Hft) "HB HC". iApply ("HK" with "[%] HB [HC]"); [exact Hft|].
          unfold Capacity. iFrame "#∗".
        + iSplitL "HC"; [unfold Capacity; iFrame "#∗"|].
          iIntros (ft Hft) "HB [_ HC]".
          iApply ("HK" with "[%] [HB HC HO HN]"); [exact Hft|]. unfold P. iFrame "#∗".
      - iApply (wp_stock_annotation_initialize_ptr _ _ old_mid P).
        intros K_e. iIntros "((#Hmod & #Haddr & HB & HC & HO & HN) & HK)".
        iApply (wp_stock_annotation_read_ptr with "[$HO HB HC HN HK]"); [reflexivity|].
        iIntros "HO". iApply ("HK" with "[] [HB HC HO HN]"); [iPureIntro; apply ft_nop_id|].
        unfold P. iFrame "#∗".
      - iApply (wp_stock_annotation_initialize_ptr _ _ new_mid P).
        intros K_e. iIntros "((#Hmod & #Haddr & HB & HC & HO & HN) & HK)".
        iApply (wp_stock_annotation_read_ptr with "[$HN HB HC HO HK]"); [reflexivity|].
        iIntros "HN". iApply ("HK" with "[] [HB HC HO HN]"); [iPureIntro; apply ft_nop_id|].
        unfold P. iFrame "#∗". }
    iSplitL "HB HC HO HN".
    { unfold P. iFrame "#∗". }
    iIntros (ft Hft) "(_ & _ & HB & HC & HO & HN)". iApply Hft.
    iApply wp_block_fupd_mono. iApply wp_block_nil.
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iIntros (rp) "Hret". iNext. iApply ("HQ" with "HB HC HO HN Hret").
  Qed.

  Local Lemma wp_stock_annotation_read_size ρ (slot : ptr) q count K :
    _local ρ "__old_size" = slot ->
    let A := (slot |-> primR Tulong q$m (Vint count))%I in
    A ** (A -* K (Vint count) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ (stock_annotation_read Tulong "__old_size") K.
  Proof.
    intros Hlocal. cbn zeta. iIntros "[HA HK]".
    unfold stock_annotation_read. iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_var. rewrite Hlocal.
    cbn [read_decl erase_qualifiers]. iDestruct (observe (reference_to Tulong slot) with "HA") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vint count). iSplit.
    - iExists (cQp.mk false q). iFrame "HA".
    - iApply ("HK" with "HA").
  Qed.

  Local Lemma wp_stock_annotate_shrink_arg ρ (vec buffer psize : ptr) qs qb qend qsize index
      (old : bool) K :
    _this ρ = vec -> _local ρ "__old_size" = psize ->
    is_Some (size_of σ Tuint) -> 0 <= index -> index + 1 <= 9223372036854775807 ->
    let Count := if old then index + 1 else index in
    let Target := buffer .[ Tuint ! Count ] in
    let V := stock_score_vector_extentR vec buffer qs qb qend index in
    let A := (psize |-> primR Tulong qsize$m (Vint (index + 1)))%I in
    denoteModule stock_decision_tu **
    reference_to stock_uint_to_address_type (_global stock_uint_to_address_name) **
    valid_ptr Target ** V ** A **
    (Forall (pa : ptr) (ft : FreeTemps.t), [| ft_nop stock_decision_tu ft |] -* V -* A -*
       pa |-> primR (erase_qualifiers stock_const_void_pointer) 1$m (Vptr Target) -* K pa ft)
    |-- call.wp_arg stock_decision_tu ρ stock_const_void_pointer
      (stock_annotation_endpoint (if old then stock_annotation_read Tulong "__old_size"
        else stock_vector_annotation_size)) K.
  Proof.
    intros Hthis Hlocal Hsize Hnonneg Hbound Count Target V A.
    iIntros "(#Hmod & #Haddr & #Hvalid & [HB Hend] & HA & HK)".
    iIntros (pa). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    set (End := ((vec ,, @o_field σ (Field stock_score_vector_class (field_name.Id "__end_"))) |->
      primR stock_uint_pointer qend$m (Vptr (buffer .[ Tuint ! index ])))%I).
    set (P := (denoteModule stock_decision_tu ** End ** A)%I).
    iApply (wp_stock_annotation_endpoint _ vec buffer qs qb P _ Count
      with "[$Hmod $Haddr $Hvalid $HB Hend HA HK]"); [exact Hthis|exact Hsize| | | |].
    - unfold Count. destruct old; lia.
    - destruct old; reflexivity.
    - intros K_e. destruct old.
      + iIntros "(HB & (#Hmod & Hend & HA) & HK)".
        iApply (wp_stock_annotation_read_size with "[$HA HB Hend HK]"); [exact Hlocal|].
        iIntros "HA". iApply ("HK" with "[] HB [Hend HA]"); [iPureIntro; apply ft_nop_id|].
        unfold P. iFrame "#∗".
      + iIntros "(HB & (#Hmod & Hend & HA) & HK)".
        iApply (wp_stock_vector_annotation_size _ vec buffer qs qb qend index
          with "[$Hmod HB Hend HA HK]"); [exact Hthis|exact Hsize|lia|].
        iSplitL "HB Hend"; [unfold stock_score_vector_extentR; iFrame|].
        iIntros (ft Hft) "[HB Hend]". iApply ("HK" with "[%] HB [Hend HA]"); [exact Hft|].
        unfold P. iFrame "#∗".
    - iSplitL "Hend HA"; [unfold P; iFrame "#∗"|].
      iIntros (ft Hft) "HB (_ & Hend & HA) Harg".
      iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
      iApply ("HK" with "[%] [HB Hend] HA Harg"); [exact Hft|].
      unfold V, stock_score_vector_extentR. iFrame.
  Qed.

  Local Lemma wp_stock_annotate_shrink (vec buffer psize : ptr)
      qs qb qc qe qend qsize index capacity (Q : ptr -> epred) :
    is_Some (size_of σ Tuint) -> 0 <= index -> index + 1 <= 9223372036854775807 ->
    0 <= capacity <= 9223372036854775807 ->
    let V := stock_score_vector_extentR vec buffer qs qb qend index in
    let C := stock_vector_capacity_endR vec (buffer .[ Tuint ! capacity ]) qc qe in
    let Old := (psize |-> primR Tulong qsize$m (Vint (index + 1)))%I in
    denoteModule stock_decision_tu **
    reference_to stock_uint_to_address_type (_global stock_uint_to_address_name) **
    reference_to (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid
      (replicate 4 stock_const_void_pointer))) (_global stock_contiguous_annotation_name) **
    valid_ptr (buffer .[ Tuint ! (index + 1) ]) ** V ** C ** Old **
    (Forall rp : ptr, V -* C -* Old -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_decision_tu stock_vector_annotate_shrink_ast [vec; psize] Q.
  Proof.
    intros Hsize Hindex Hbound Hcapacity V C Old.
    iIntros "(#Hmod & #Haddr & #Hfn & #Hold_valid & [HB Hend] & HC & Hold & HQ)".
    iEval (unfold stock_score_vectorR, indexed_bufferR; rewrite _at_sep) in "HB".
    iDestruct "HB" as "[Hstruct Hbegin]".
    iDestruct (structR_reference_to with "Hstruct") as "#Href".
    iDestruct (observe (has_type (Vptr (buffer .[ Tuint ! index ])) stock_uint_pointer)
      with "Hend") as "#Hend_type".
    iDestruct (has_type_ptr_valid with "Hend_type") as "#Hnew_valid".
    iAssert V with "[Hstruct Hbegin Hend]" as "HV".
    { unfold V, stock_score_vector_extentR, stock_score_vectorR, indexed_bufferR. rewrite _at_sep. iFrame. }
    iApply wp_method_intro. unfold stock_vector_annotate_shrink_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard. cbn [type_of valcat_of].
    unfold stock_annotate_shrink_body, stock_vector_member_call. iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply (wp_stock_vector_const_this with "[$Href HV HC Hold HQ]"); [reflexivity|].
    iSplitR; [done|].
    set (Ty := erase_qualifiers stock_const_void_pointer).
    iAssert (Forall (po pn : ptr) (ft : FreeTemps.t), [| ft_nop stock_decision_tu ft |] -*
      V -* C -* Old -*
      po |-> primR Ty 1$m (Vptr (buffer .[ Tuint ! (index + 1) ])) -*
      pn |-> primR Ty 1$m (Vptr (buffer .[ Tuint ! index ])) -*
      wp_mfptr (Tconst (Tnamed stock_score_vector_class))
        (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [stock_const_void_pointer; stock_const_void_pointer]))
        (_global stock_vector_annotate_storage_name) [vec; po; pn]
        (fun rp => interp stock_decision_tu
          (FreeTemps.delete None stock_const_void_pointer pn >*>
           (FreeTemps.delete None stock_const_void_pointer po >*> 1))%free
          (operand_receive Tvoid rp (fun v =>
            interp stock_decision_tu (ft >*> 1)%free
              (wp_block stock_decision_tu
                (Rbind "__old_size"%pstring psize (Remp (Some vec) None Tvoid))
                [] (|={⊤}=> Kcleanup stock_decision_tu [] (Kreturn QM (fun x => |> Q x))))))))%I
      with "[HQ]" as "Hfinish".
    { iIntros (po pn ft Hft) "[HB Hend] HC Hold Hpo Hpn".
      unfold wp_mfptr.
      iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
      iDestruct (denoteModule_denoteSymbol _ _ _ stock_vector_annotate_storage_in_tu with "Hmod") as "#Hcode".
      iEval (unfold denoteSymbol; cbn; rewrite _at_as_Rep) in "Hcode".
      iDestruct (method_at_ok stock_decision_tu Hmodel stock_vector_annotate_storage_ast
        (_global stock_vector_annotate_storage_name) with "Hcode") as "Hcall".
      iApply "Hcall".
      iApply (wp_stock_annotation_storage with "[$Hmod $Haddr $Hfn $HB $HC $Hpo $Hpn Hend Hold HQ]");
        [exact Hsize|exact Hcapacity|].
      iIntros (rp) "HB HC Hpo Hpn Hret".
      iApply (wp_stock_annotation_destroy_slots_in stock_decision_tu [po; pn] with "[Hpo Hpn Hret HB Hend HC Hold HQ]").
      iSplitL "Hpo Hpn".
      { simpl. unfold stock_annotation_slot. iSplitL "Hpo".
        - iDestruct (observe (reference_to (erase_qualifiers stock_const_void_pointer) po) with "Hpo") as "#Href_po".
          rewrite (reference_to_erase stock_const_void_pointer).
          iSplitR "Hpo"; [iExact "Href_po"|]. iEval (rewrite primR_anyR) in "Hpo". iExact "Hpo".
        - iDestruct (observe (reference_to (erase_qualifiers stock_const_void_pointer) pn) with "Hpn") as "#Href_pn".
          iSplitL "Hpn"; [|done].
          rewrite (reference_to_erase stock_const_void_pointer).
          iSplitR "Hpn"; [iExact "Href_pn"|]. iEval (rewrite primR_anyR) in "Hpn". iFrame. }
      rewrite operand_receive.unlock. iExists Vvoid.
      iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
      iApply (ft_nop_seq stock_decision_tu _ _ Hft (ft_nop_id stock_decision_tu)).
      iApply wp_block_fupd_mono. iApply wp_block_nil.
      rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
      iIntros (rv) "Hret". iNext. iApply ("HQ" with "[HB Hend] HC Hold Hret").
      unfold V, stock_score_vector_extentR. iFrame. }
    unfold wp.WPE.Mmap. unfold stock_annotate_shrink_args. cbn -[call.wp_arg].
    iIntros (pre post arg Hargs).
    destruct pre as [|unused [|extra [|more ?]]]; inversion Hargs; subst; simpl.
    - iApply (wp_stock_annotate_shrink_arg _ vec buffer psize qs qb qend qsize index true
        with "[$Hmod $Haddr $Hold_valid $HV $Hold HC Hfinish]");
        [reflexivity|reflexivity|exact Hsize|exact Hindex|exact Hbound|].
      iIntros (po fo Hfo) "HV Hold Hpo".
      iIntros (pre post arg Hargs2).
      destruct pre as [|unused [|extra ?]]; inversion Hargs2; subst; simpl.
      iApply (wp_stock_annotate_shrink_arg _ vec buffer psize qs qb qend qsize index false
        with "[$Hmod $Haddr $Hnew_valid $HV $Hold Hpo HC Hfinish]");
        [reflexivity|reflexivity|exact Hsize|exact Hindex|exact Hbound|].
      iIntros (pn fn Hfn') "HV Hold Hpn".
      unfold dispatch. iNext.
      iApply ("Hfinish" with "[] HV HC Hold Hpo Hpn").
      iPureIntro. repeat apply ft_nop_seq; first [exact Hfo|exact Hfn'|apply ft_nop_id].
    - iApply (wp_stock_annotate_shrink_arg _ vec buffer psize qs qb qend qsize index false
        with "[$Hmod $Haddr $Hnew_valid $HV $Hold HC Hfinish]");
        [reflexivity|reflexivity|exact Hsize|exact Hindex|exact Hbound|].
      iIntros (pn fn Hfn') "HV Hold Hpn".
      iIntros (pre post arg Hargs2).
      destruct pre as [|unused [|extra ?]]; inversion Hargs2; subst; simpl.
      iApply (wp_stock_annotate_shrink_arg _ vec buffer psize qs qb qend qsize index true
        with "[$Hmod $Haddr $Hold_valid $HV $Hold Hpn HC Hfinish]");
        [reflexivity|reflexivity|exact Hsize|exact Hindex|exact Hbound|].
      iIntros (po fo Hfo) "HV Hold Hpo".
      unfold dispatch. iNext.
      iApply ("Hfinish" with "[] HV HC Hold Hpo Hpn").
      iPureIntro. repeat apply ft_nop_seq; first [exact Hfo|exact Hfn'|apply ft_nop_id].
  Qed.

  Local Lemma wp_stock_annotate_shrink_stmt ρ (vec buffer psize : ptr)
      qs qb qc qe qend qsize index capacity ss K :
    _this ρ = vec -> _local ρ "__old_size" = psize ->
    is_Some (size_of σ Tuint) -> 0 <= index -> index + 1 <= 9223372036854775807 ->
    0 <= capacity <= 9223372036854775807 ->
    let V := stock_score_vector_extentR vec buffer qs qb qend index in
    let C := stock_vector_capacity_endR vec (buffer .[ Tuint ! capacity ]) qc qe in
    let Old := (psize |-> primR Tulong qsize$m (Vint (index + 1)))%I in
    denoteModule stock_decision_tu **
    reference_to stock_uint_to_address_type (_global stock_uint_to_address_name) **
    reference_to (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid
      (replicate 4 stock_const_void_pointer))) (_global stock_contiguous_annotation_name) **
    valid_ptr (buffer .[ Tuint ! (index + 1) ]) ** V ** C ** Old **
    (V -* C -* Old -* wp_block stock_decision_tu ρ ss K)
    |-- wp_block stock_decision_tu ρ (Sexpr stock_vector_annotate_shrink_call :: ss) K.
  Proof.
    intros Hthis Hlocal Hsize Hindex Hbound Hcapacity V C Old.
    iIntros "(#Hmod & #Haddr & #Hfn & #Hold_valid & [HB Hend] & HC & Hold & HK)".
    iEval (unfold stock_score_vectorR, indexed_bufferR; rewrite _at_sep) in "HB".
    iDestruct "HB" as "[Hstruct Hbegin]".
    iDestruct (structR_reference_to with "Hstruct") as "#Href".
    iAssert V with "[Hstruct Hbegin Hend]" as "HV".
    { unfold V, stock_score_vector_extentR, stock_score_vectorR, indexed_bufferR. rewrite _at_sep. iFrame. }
    rewrite (wp_block_unfold stock_decision_tu ρ (Sexpr stock_vector_annotate_shrink_call :: ss) K).
    iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard. cbn [type_of valcat_of].
    unfold stock_vector_annotate_shrink_call, stock_vector_member_call.
    iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply (wp_stock_vector_const_cast with "[$Href HV HC Hold HK]"); [exact Hthis|].
    iSplitR; [done|]. unfold wp.WPE.Mmap. cbn -[call.wp_arg].
    iIntros (pre post arg Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post arg; simpl.
    iIntros (pa). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_annotation_read_size with "[$Hold HV HC HK]"); [exact Hlocal|].
    iIntros "Hold Harg". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
    unfold dispatch. iNext. unfold wp_mfptr.
    iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_vector_annotate_shrink_in_tu with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn; rewrite _at_as_Rep) in "Hcode".
    iDestruct (method_at_ok stock_decision_tu Hmodel stock_vector_annotate_shrink_ast
      (_global stock_vector_shrink_name) with "Hcode") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_annotate_shrink with "[$Hmod $Haddr $Hfn $Hold_valid $HV $HC $Harg Hold HK]");
      [exact Hsize|exact Hindex|exact Hbound|exact Hcapacity|].
    iIntros (rp) "HV HC Harg Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_decision_tu
        (zip_with (fun '(ty, _) p => (ty, p))
          [(Tulong, Ecast Cl2r (Evar "__old_size" Tulong))] (pa :: skipn 0 []))) =
      (FreeTemps.delete None Tulong pa >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    rewrite destroy_val_unfold /=. iApply anyR_wp_destroy_prim_val; [done|].
    iEval (rewrite primR_anyR) in "Harg". iSplitL "Harg"; [iExact "Harg"|].
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists Vvoid. iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    iApply (ft_nop_seq stock_decision_tu _ _
      (ft_nop_seq stock_decision_tu _ _ (ft_nop_id stock_decision_tu) (ft_nop_id stock_decision_tu))
      (ft_nop_id stock_decision_tu)).
    iApply wp_block_fupd_mono. iApply ("HK" with "HV HC Hold").
  Qed.

  Local Lemma wp_stock_vector_base_destruct_call ρ (vec buffer pnew : ptr) qs qb qc qnew index sz value K :
    _this ρ = vec -> _local ρ "__new_last" = pnew ->
    size_of σ Tuint = Some sz -> (0 < sz)%N ->
    let Last := buffer .[ Tuint ! index ] in
    let V n := stock_score_vector_extentR vec buffer qs qb 1 n in
    let New := (pnew |-> primR stock_uint_pointer qnew$m (Vptr Last))%I in
    let Cap := (stock_vector_capacity_address vec |-> structR stock_vector_capacity_class qc$m)%I in
    denoteModule stock_decision_tu **
    reference_to stock_uint_to_address_type (_global stock_uint_to_address_name) **
    reference_to stock_uint_traits_destroy_type (_global stock_uint_traits_destroy_name) **
    reference_to (Tnamed stock_uint_allocator_class) (stock_vector_allocator_address vec) **
    V (index + 1) ** New ** Cap ** Last |-> primR Tuint 1$m (Vint value) **
    (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -*
      V index -* New -* Cap -* Last |-> tblockR Tuint 1$m -* K Vvoid ft)
    |-- wp_operand stock_decision_tu ρ stock_vector_base_destruct_call K.
  Proof.
    intros Hthis Hnew Hsize Hpositive.
    cbn zeta in *. iIntros "(#Hmod & #Haddr & #Hfn & #Halloc & Hvec & Hnew & Hcap & Hcell & HK)".
    unfold stock_vector_base_destruct_call, stock_vector_member_call. iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    iEval (unfold stock_score_vector_extentR, stock_score_vectorR, indexed_bufferR;
      rewrite _at_sep) in "Hvec".
    iDestruct "Hvec" as "([Hstruct Hbegin] & Hend)".
    unfold stock_vector_this.
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_score_vector_class vec qs false
      with "[$Hstruct Hbegin Hend Hnew Hcap Hcell HK]"); [exact Hthis|].
    iIntros "Hstruct".
    iIntros (pre post argument Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post argument; simpl.
    iIntros (pa). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_shrink_read_pointer with "[$Hnew Hstruct Hbegin Hend Hcap Hcell HK]"); [exact Hnew|].
    iIntros "Hnew Hpa". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hpa".
    unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_decision_tu stock_vector_base_destruct_name stock_vector_base_destruct_ast
      stock_score_vector_class Tvoid [stock_uint_pointer] [vec; pa]
      with "[$Hmod Hstruct Hbegin Hend Hcap Hcell Hpa Hnew HK]");
      [exact stock_vector_base_destruct_in_tu|reflexivity|eexists; reflexivity|].
    iApply (wp_stock_vector_base_destruct with "[$Hmod $Haddr $Hfn $Halloc $Hcap $Hcell $Hpa Hstruct Hbegin Hend Hnew HK]");
      [exact Hsize|exact Hpositive|].
    iSplitL "Hstruct Hbegin Hend".
    { unfold stock_score_vector_extentR, stock_score_vectorR, indexed_bufferR. rewrite _at_sep. iFrame. }
    iIntros (rp) "Hvec Hpa Hcap Hblock Hret".
    rewrite -interp_intro_seq -interp_intro_delete.
    rewrite destroy_val_unfold /=. iApply anyR_wp_destroy_prim_val; [done|].
    iEval (rewrite primR_anyR) in "Hpa". iSplitL "Hpa"; [iExact "Hpa"|].
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists Vvoid. iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    iApply ("HK" with "[] Hvec Hnew Hcap Hblock").
    iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  (** Compose the native old-size read and one-element destruction with
      the source annotation statement. *)
  Local Lemma wp_stock_vector_destruct (vec buffer pnew : ptr) qs qb qc qnew index sz value
      (P : mpred) (Q : ptr -> epred) :
    size_of σ Tuint = Some sz -> (0 < sz)%N -> 0 <= index + 1 <= 9223372036854775807 ->
    let Last := buffer .[ Tuint ! index ] in
    let V n := stock_score_vector_extentR vec buffer qs qb 1 n in
    let New := (pnew |-> primR stock_uint_pointer qnew$m (Vptr Last))%I in
    let Cap := (stock_vector_capacity_address vec |-> structR stock_vector_capacity_class qc$m)%I in
    let Old (psize : ptr) := (psize |-> primR Tulong 1$m (Vint (index + 1)))%I in
    (forall ρ psize ss K, _this ρ = vec -> _local ρ "__old_size" = psize ->
      V index ** Cap ** Old psize ** P **
      (V index -* Cap -* Old psize -* P -* wp_block stock_decision_tu ρ ss K)
      |-- wp_block stock_decision_tu ρ (Sexpr stock_vector_annotate_shrink_call :: ss) K) ->
    denoteModule stock_decision_tu **
    reference_to stock_uint_to_address_type (_global stock_uint_to_address_name) **
    reference_to stock_uint_traits_destroy_type (_global stock_uint_traits_destroy_name) **
    reference_to (Tnamed stock_uint_allocator_class) (stock_vector_allocator_address vec) **
    V (index + 1) ** New ** Cap ** Last |-> primR Tuint 1$m (Vint value) ** P **
    (Forall rp : ptr, V index -* New -* Cap -* Last |-> tblockR Tuint 1$m -* P -*
      rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_decision_tu stock_vector_destruct_ast [vec; pnew] Q.
  Proof.
    intros Hsize Hpositive Hindex Last V New Cap Old Hannotate.
    iIntros "(#Hmod & #Haddr & #Hfn & #Halloc & Hvec & Hnew & Hcap & Hcell & HP & HQ)".
    iApply wp_method_intro. unfold stock_vector_destruct_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. unfold stock_vector_destruct_size_decl. rewrite wp_decls_eq /=.
    iModIntro. iNext. iIntros (psize).
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    iApply (wp_stock_vector_destruct_size with "[$Hmod $Hvec Hnew Hcap Hcell HP HQ]");
      [reflexivity|rewrite Hsize; eauto|exact Hindex|].
    iIntros (ft Hft) "Hvec Hold". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hold".
    iApply Hft. do 2 iModIntro. iNext. iModIntro.
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard. cbn [type_of valcat_of].
    iApply (wp_stock_vector_base_destruct_call
      with "[$Hmod $Haddr $Hfn $Halloc $Hvec $Hnew $Hcap $Hcell Hold HP HQ]");
      [reflexivity|reflexivity|exact Hsize|exact Hpositive|].
    iIntros (ft' Hft') "Hvec Hnew Hcap Hblock". iApply Hft'. iApply wp_block_fupd_mono.
    iApply (Hannotate with "[$Hvec $Hcap $Hold $HP Hnew Hblock HQ]"); [reflexivity|reflexivity|].
    iIntros "Hvec Hcap Hold HP".
    iApply wp_block_nil. rewrite /Kfree /Kfree_inner /=.
    rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (unfold Old; rewrite primR_anyR) in "Hold". iFrame "Hold".
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iIntros (rp) "Hret". iNext. iApply ("HQ" with "Hvec Hnew Hcap Hblock HP Hret").
  Qed.

  (** Connect the public pop to the exact SDK helper and its last-slot
      argument. The helper's storage transition is a premise. *)
  Local Lemma wp_stock_vector_pop_back (vec buffer : ptr) qs qb index (Before After : mpred)
      (Q : ptr -> epred) :
    is_Some (size_of σ Tuint) ->
    let V n := stock_score_vector_extentR vec buffer qs qb 1 n in
    let Last := buffer .[ Tuint ! index ] in
    let Arg (pa : ptr) := (pa |-> primR stock_uint_pointer 1$m (Vptr Last))%I in
    (forall pa (R : ptr -> epred),
        V (index + 1) ** Before ** Arg pa **
        (Forall rp : ptr, V index -* After -* Arg pa -* rp |-> primR Tvoid 1$m Vvoid -* R rp)
        |-- wp_method stock_decision_tu stock_vector_destruct_ast [vec; pa] R) ->
    denoteModule stock_decision_tu ** V (index + 1) ** Before ** reference_to Tuint Last **
    (Forall rp : ptr, V index -* After -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_decision_tu stock_vector_pop_back_ast [vec] Q.
  Proof.
    intros Hsize V Last Arg Hdestruct. iIntros "(#Hmod & Hvec & Hbefore & #Hlast & HQ)".
    iApply wp_method_intro. unfold stock_vector_pop_back_ast. cbn. iNext. iApply wp_seq.
    iApply wp_stock_release_assert.
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of type_of is_value_type].
    iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    iEval (unfold V, stock_score_vector_extentR, stock_score_vectorR, indexed_bufferR;
      rewrite _at_sep) in "Hvec".
    iDestruct "Hvec" as "([Hstruct Hbegin] & Hend)".
    unfold stock_vector_this.
    iApply (wp_this_read_arrow stock_decision_tu _ stock_score_vector_class vec qs false
      with "[$Hstruct Hbegin Hend Hbefore HQ]"); [reflexivity|].
    iIntros "Hstruct".
    iIntros (pre post argument Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post argument; simpl.
    iIntros (pa). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_score_vector_last with "[Hstruct Hbegin Hend Hbefore HQ]");
      [reflexivity|exact Hsize|].
    iFrame "Hlast". iSplitL "Hstruct Hbegin Hend".
    { unfold stock_score_vector_extentR, stock_score_vectorR, indexed_bufferR.
      rewrite _at_sep. iFrame. }
    iIntros "Hvec Hpa". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hpa".
    unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_decision_tu stock_vector_destruct_name stock_vector_destruct_ast
      stock_score_vector_class Tvoid [stock_uint_pointer] [vec; pa]
      with "[$Hmod Hvec Hbefore Hpa HQ]");
      [exact stock_vector_destruct_in_tu|reflexivity|eexists; reflexivity|].
    iApply (Hdestruct with "[$Hvec $Hbefore $Hpa HQ]").
    iIntros (rp) "Hvec Hafter Hpa Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_decision_tu
        (zip_with (fun '(ty, _) p => (ty, p)) [(stock_uint_pointer, stock_score_vector_last)] [pa])) =
      (FreeTemps.delete None stock_uint_pointer pa >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    rewrite destroy_val_unfold /=. iApply anyR_wp_destroy_prim_val; [done|].
    iEval (unfold Arg; rewrite primR_anyR) in "Hpa". iSplitL "Hpa"; [iExact "Hpa"|].
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists Vvoid. iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    iApply (ft_nop_seq stock_decision_tu _ _
      (ft_nop_seq stock_decision_tu _ _ (ft_nop_id stock_decision_tu)
        (ft_nop_seq stock_decision_tu _ _ (ft_nop_id stock_decision_tu) (ft_nop_id stock_decision_tu)))
      (ft_nop_id stock_decision_tu)).
    iApply wp_block_fupd_mono. iApply wp_block_nil.
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iIntros (rv) "Hret". iNext. iApply ("HQ" with "Hvec Hafter Hret").
  Qed.

  Local Definition stock_vector_capacity_pointerR (vec cap : ptr) qe : mpred :=
    (stock_vector_capacity_address vec ,, @o_field σ (Field stock_vector_capacity_class (field_name.Id "__cap_"))
      |-> primR stock_uint_pointer qe$m (Vptr cap))%I.

  Definition stock_vector_pop_symbols (vec : ptr) : mpred :=
    (denoteModule stock_decision_tu **
     reference_to stock_uint_to_address_type (_global stock_uint_to_address_name) **
     reference_to stock_uint_traits_destroy_type (_global stock_uint_traits_destroy_name) **
     reference_to (Tnamed stock_uint_allocator_class) (stock_vector_allocator_address vec) **
     reference_to (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid
       (replicate 4 stock_const_void_pointer))) (_global stock_contiguous_annotation_name))%I.

  Local Lemma wp_stock_native_vector_destruct (vec buffer pa : ptr) qs qb qc qe index capacity sz value
      (Q : ptr -> epred) :
    size_of σ Tuint = Some sz -> (0 < sz)%N -> 0 <= index -> index + 1 <= 9223372036854775807 ->
    0 <= capacity <= 9223372036854775807 ->
    let Last := buffer .[ Tuint ! index ] in
    let V n := stock_score_vector_extentR vec buffer qs qb 1 n in
    let Arg := (pa |-> primR stock_uint_pointer 1$m (Vptr Last))%I in
    let C := stock_vector_capacity_endR vec (buffer .[ Tuint ! capacity ]) qc qe in
    stock_vector_pop_symbols vec ** V (index + 1) ** Arg ** C ** Last |-> primR Tuint 1$m (Vint value) **
    (Forall rp : ptr, V index -* C -* Last |-> tblockR Tuint 1$m -* Arg -*
      rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_decision_tu stock_vector_destruct_ast [vec; pa] Q.
  Proof.
    intros Hsize Hpositive Hindex Hbound Hcapacity Last V Arg C.
    iIntros "((#Hmod & #Haddr & #Hdestroy & #Halloc & #Hannotate) & [HB Hend] & Harg & [Hcap Hcap_end] & Hcell & HQ)".
    iDestruct (observe (has_type (Vptr (buffer .[ Tuint ! (index + 1) ])) stock_uint_pointer)
      with "Hend") as "#Hold_type".
    iDestruct (has_type_ptr_valid with "Hold_type") as "#Hold_valid".
    set (P := (denoteModule stock_decision_tu **
      reference_to stock_uint_to_address_type (_global stock_uint_to_address_name) **
      reference_to (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid
        (replicate 4 stock_const_void_pointer))) (_global stock_contiguous_annotation_name) **
      valid_ptr (buffer .[ Tuint ! (index + 1) ]) **
      stock_vector_capacity_pointerR vec (buffer .[ Tuint ! capacity ]) qe)%I).
    iApply (wp_stock_vector_destruct _ _ _ _ _ _ _ _ _ _ P
      with "[$Hmod $Haddr $Hdestroy $Halloc $Harg $Hcap $Hcell HB Hend Hcap_end HQ]");
      [exact Hsize|exact Hpositive|lia| |].
    { intros ρ psize ss K Hthis Hlocal.
      iIntros "(HV & Hcap & Hold & (#Hmod & #Haddr & #Hannotate & #Hold_valid & Hcap_end) & HK)".
      iApply (wp_stock_annotate_shrink_stmt _ _ _ _ _ _ _ _ _ _ _ capacity
        with "[$Hmod $Haddr $Hannotate $Hold_valid $HV $Hold Hcap Hcap_end HK]");
        [exact Hthis|exact Hlocal|rewrite Hsize; eauto|exact Hindex|exact Hbound|exact Hcapacity|].
      iSplitL "Hcap Hcap_end"; [unfold stock_vector_capacity_endR, stock_vector_capacity_pointerR; iFrame|].
      iIntros "HV [Hcap Hcap_end] Hold".
      iApply ("HK" with "HV Hcap Hold [Hcap_end]"). unfold P. iFrame "#∗". }
    iSplitL "HB Hend"; [unfold stock_score_vector_extentR; iFrame|].
    iSplitL "Hcap_end"; [unfold P, stock_vector_capacity_pointerR; iFrame "#∗"|].
    iIntros (rp) "HV Harg Hcap Hblock (_ & _ & _ & _ & Hcap_end) Hret".
    iApply ("HQ" with "HV [Hcap Hcap_end] Hblock Harg Hret").
    unfold C, stock_vector_capacity_endR, stock_vector_capacity_pointerR. iFrame.
  Qed.

  (** The exact release pop preserves the capacity fields while removing
      the last live element and returning its storage. *)
  Theorem wp_stock_native_vector_pop_back (vec buffer : ptr) qs qb qc qe index capacity sz value
      (Q : ptr -> epred) :
    size_of σ Tuint = Some sz -> (0 < sz)%N -> 0 <= index -> index + 1 <= 9223372036854775807 ->
    0 <= capacity <= 9223372036854775807 ->
    let Last := buffer .[ Tuint ! index ] in
    let V n := stock_score_vector_extentR vec buffer qs qb 1 n in
    let C := stock_vector_capacity_endR vec (buffer .[ Tuint ! capacity ]) qc qe in
    stock_vector_pop_symbols vec ** V (index + 1) ** C ** Last |-> primR Tuint 1$m (Vint value) **
    (Forall rp : ptr, V index -* C -* Last |-> tblockR Tuint 1$m -*
      rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_decision_tu stock_vector_pop_back_ast [vec] Q.
  Proof.
    intros Hsize Hpositive Hindex Hbound Hcapacity Last V C.
    iIntros "(#Hsymbols & HV & HC & Hcell & HQ)".
    iDestruct "Hsymbols" as "(#Hmod & #Haddr & #Hdestroy & #Halloc & #Hannotate)".
    iDestruct (observe (reference_to Tuint (buffer .[ Tuint ! index ])) with "Hcell") as "#Hlast".
    set (Before := (stock_vector_pop_symbols vec ** C ** Last |-> primR Tuint 1$m (Vint value))%I).
    set (After := (C ** Last |-> tblockR Tuint 1$m)%I).
    iApply (wp_stock_vector_pop_back _ _ _ _ _ Before After with "[$Hmod $HV $Hlast HC Hcell HQ]");
      [rewrite Hsize; eauto| |].
    { intros pa R. iIntros "(HV & (#Hsymbols & HC & Hcell) & Harg & HK)".
      iApply (wp_stock_native_vector_destruct with "[$Hsymbols $HV $Harg $HC $Hcell HK]");
        [exact Hsize|exact Hpositive|exact Hindex|exact Hbound|exact Hcapacity|].
      iIntros (rp) "HV HC Hblock Harg Hret".
      iApply ("HK" with "HV [HC Hblock] Harg Hret"). unfold After. iFrame. }
    iSplitL "HC Hcell"; [unfold Before; iFrame "#∗"|].
    iIntros (rp) "HV [HC Hblock] Hret". iApply ("HQ" with "HV HC Hblock Hret").
  Qed.
End ShrinkScalars.
