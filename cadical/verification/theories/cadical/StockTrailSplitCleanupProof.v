From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockQueueSearchProof StockQueueCallerProof
  StockScoreHeapProof StockScoreShrinkProof StockControlConstructProof StockLevelMoveProof
  StockTrailDecisionProof StockTrailConstructProof StockTrailGrowthProof StockTrailAllocatorProof
  StockTrailRelocationProof.

Open Scope Z_scope.

Definition stock_trail_split_member q member types : obj_name :=
  Nscoped stock_trail_split_buffer_class (Nfunction q member types).
Definition stock_trail_split_false_class : globname :=
  Ninst "std::__1::integral_constant"%cpp_name [Atype Tbool; Avalue (Eint 0 Tbool)].
Definition stock_trail_split_false_type := Tnamed stock_trail_split_false_class.
Definition stock_trail_split_false_ctor := Nscoped stock_trail_split_false_class (Nctor []).
Definition stock_trail_split_destruct_false_name :=
  stock_trail_split_member function_qualifiers.N "__destruct_at_end" [stock_trail_int_pointer; stock_trail_split_false_type].
Definition stock_trail_split_destruct_dispatch_name :=
  stock_trail_split_member function_qualifiers.N "__destruct_at_end" [stock_trail_int_pointer].
Definition stock_trail_split_clear_name := stock_trail_split_member function_qualifiers.N "clear" [].
Definition stock_trail_split_capacity_name := stock_trail_split_member function_qualifiers.Nc "capacity" [].

Definition stock_trail_split_destroy_more :=
  Ebinop Bneq (stock_trail_relocate_pointer "__new_last")
    (Ecast Cl2r (stock_trail_split_buffer_field "__end_")) Tbool.
Definition stock_trail_split_destroy_loop body := Swhile None stock_trail_split_destroy_more body.
Definition stock_trail_split_destroy_ast body :=
  Build_Method Tvoid stock_trail_split_buffer_class QM
    [("__new_last", stock_trail_int_pointer); (localname.anon 1, stock_trail_split_false_type)]%pstring
    CC_C Ar_Definite exception_spec.NoThrow (Some (UserDefined (Sseq [stock_trail_split_destroy_loop body]))).

Lemma stock_trail_split_destroy_in_tu :
  exists body, stock_propagation_tu.(symbols) !! stock_trail_split_destruct_false_name =
    Some (Omethod (stock_trail_split_destroy_ast body)).
Proof. eexists. vm_compute. reflexivity. Qed.

Definition stock_trail_split_call name params args :=
  Emember_call true (inl (name, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid params)))
    stock_trail_split_buffer_this args.
Definition stock_trail_split_clear_ast :=
  Build_Method Tvoid stock_trail_split_buffer_class QM [] CC_C Ar_Definite exception_spec.NoThrow
    (Some (UserDefined (Sseq [Sexpr (stock_trail_split_call stock_trail_split_destruct_dispatch_name
      [stock_trail_int_pointer] [Ecast Cl2r (stock_trail_split_buffer_field "__begin_")])]))).
Definition stock_trail_split_destruct_dispatch_ast :=
  Build_Method Tvoid stock_trail_split_buffer_class QM [("__new_last", stock_trail_int_pointer)]%pstring
    CC_C Ar_Definite exception_spec.NoThrow (Some (UserDefined (Sseq [Sexpr
      (stock_trail_split_call stock_trail_split_destruct_false_name [stock_trail_int_pointer; stock_trail_split_false_type]
        [stock_trail_relocate_pointer "__new_last";
         Econstructor stock_trail_split_false_ctor [] stock_trail_split_false_type])]))).
Definition stock_trail_split_false_ctor_ast :=
  Build_Ctor stock_trail_split_false_class [] CC_C Ar_Definite exception_spec.NoThrow
    (Some (CompilerProvided ([], Sseq []))).

Lemma stock_trail_split_clear_in_tu :
  stock_propagation_tu.(symbols) !! stock_trail_split_clear_name = Some (Omethod stock_trail_split_clear_ast).
Proof. vm_compute. reflexivity. Qed.
Lemma stock_trail_split_destruct_dispatch_in_tu :
  stock_propagation_tu.(symbols) !! stock_trail_split_destruct_dispatch_name = Some (Omethod stock_trail_split_destruct_dispatch_ast).
Proof. vm_compute. reflexivity. Qed.
Lemma stock_trail_split_false_ctor_in_tu :
  stock_propagation_tu.(symbols) !! stock_trail_split_false_ctor = Some (Oconstructor stock_trail_split_false_ctor_ast).
Proof. vm_compute. reflexivity. Qed.

Definition stock_trail_split_const_this := Ethis (Tptr (Tconst stock_trail_split_buffer_type)).
Definition stock_trail_split_const_cap :=
  Emember false
    (Emember true stock_trail_split_const_this (Nfirst_child "__cap_") false (Tnamed stock_trail_split_buffer_cap_class))
    (field_name.Id "__cap_") false stock_trail_int_pointer.
Definition stock_trail_split_capacity_diff :=
  Ebinop Bsub (Ecast Cl2r stock_trail_split_const_cap)
    (indexed_buffer_read_on true stock_trail_split_buffer_class Tint "__first_") Tlong.
Definition stock_trail_split_capacity_expr :=
  Eexplicit_cast cast_style.static Tulong
    (Ecast (Cnoop Tulong) (Ecast (Cintegral Tulong) stock_trail_split_capacity_diff)).
Definition stock_trail_split_capacity_ast :=
  Build_Method Tulong stock_trail_split_buffer_class QC [] CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq [Sreturn (Some stock_trail_split_capacity_expr)]))).

Lemma stock_trail_split_capacity_in_tu :
  stock_propagation_tu.(symbols) !! stock_trail_split_capacity_name = Some (Omethod stock_trail_split_capacity_ast).
Proof. vm_compute. reflexivity. Qed.

Section EmptyRange.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_trail_split_endR (split endpoint : ptr) q :=
    (stock_trail_split_field_ptr split "__end_" |-> primR stock_trail_int_pointer q$m (Vptr endpoint))%I.

  Local Lemma wp_stock_trail_split_destroy_done ρ (split arg source : ptr) qs qa qe sz K :
    _this ρ = split -> _local ρ "__new_last" = arg ->
    size_of σ Tint = Some sz -> (0 < sz)%N ->
    let O := (split |-> structR stock_trail_split_buffer_class qs$m)%I in
    let A := (arg |-> primR stock_trail_int_pointer qa$m (Vptr source))%I in
    let E := stock_trail_split_endR split source qe in
    O ** A ** E ** (O -* A -* E -* K (Vbool false) (FreeTemps.id >*> FreeTemps.id)%free)
    |-- wp_operand stock_propagation_tu ρ stock_trail_split_destroy_more K.
  Proof.
    intros Hthis Harg Hsize Hpos O A E. iIntros "(HO & HA & HE & HK)".
    iDestruct (observe (has_type (Vptr source) stock_trail_int_pointer) with "HA") as "#Htype".
    iDestruct (has_type_ptr_valid with "Htype") as "#Hvalid".
    iAssert (eval_binop stock_propagation_tu Bneq stock_trail_int_pointer stock_trail_int_pointer Tbool
      (Vptr source) (Vptr source) (Vbool false)) as "Heq".
    { iRight.
      assert (Hoffset : source = source .[ Tint ! 0 ]).
      { symmetry. apply offset_ptr_sub_0. rewrite Hsize. eexists; reflexivity. }
      iAssert (ptr_comparable source source (bool_decide (0%Z = 0))) as "Hcmp".
      { iApply (ptr_comparable_valid_idx Tint _ _ source sz 0 0
          Hsize Hpos Hoffset Hoffset with "[]"). iSplitR; iExact "Hvalid". }
      iDestruct (eval_ptr_neq stock_propagation_tu Tint source source (bool_decide (0%Z = 0))
        with "[Hcmp]") as "[$ _]".
      rewrite -eval_ptr_eq. iFrame "Hcmp Htype". }
    unfold stock_trail_split_destroy_more.
    iApply wp_operand_binop; [reflexivity|]. iApply eval2_intro. iSplit.
    - iApply (wp_stock_trail_relocate_pointer with "[$HA HO HE HK Heq]"); [exact Harg|].
      iIntros "HA".
      iApply (wp_stock_vector_endpoint_in stock_propagation_tu stock_trail_split_buffer_class Tint _ split source qs qe false "__end_"
        with "[$HO $HE HA HK Heq]"); [reflexivity|exact Hthis|].
      iIntros "HO HE". iExists (Vbool false). iSplitR; [iFrame "Heq"; done|].
      iApply ("HK" with "HO HA HE").
    - iApply (wp_stock_vector_endpoint_in stock_propagation_tu stock_trail_split_buffer_class Tint _ split source qs qe false "__end_"
        with "[$HO $HE HA HK Heq]"); [reflexivity|exact Hthis|].
      iIntros "HO HE".
      iApply (wp_stock_trail_relocate_pointer with "[$HA HO HE HK Heq]"); [exact Harg|].
      iIntros "HA". iExists (Vbool false). iSplitR; [iFrame "Heq"; done|].
      iApply ("HK" with "HO HA HE").
  Qed.

  Local Lemma wp_stock_trail_split_empty_destroy_loop ρ (split arg source : ptr) qs qa qe sz body rest K :
    _this ρ = split -> _local ρ "__new_last" = arg ->
    size_of σ Tint = Some sz -> (0 < sz)%N ->
    let O := (split |-> structR stock_trail_split_buffer_class qs$m)%I in
    let A := (arg |-> primR stock_trail_int_pointer qa$m (Vptr source))%I in
    let E := stock_trail_split_endR split source qe in
    O ** A ** E ** (O -* A -* E -* wp_block stock_propagation_tu ρ rest K)
    |-- wp_block stock_propagation_tu ρ (stock_trail_split_destroy_loop body :: rest) K.
  Proof.
    intros Hthis Harg Hsize Hpos O A E. iIntros "(HO & HA & HE & HK)".
    rewrite (wp_block_unfold stock_propagation_tu ρ (stock_trail_split_destroy_loop body :: rest) K).
    iModIntro. iNext. iModIntro.
    unfold stock_trail_split_destroy_loop. iApply wp_while_unroll. unfold while_unroll.
    iApply wp_if. cbn [pre_stmt]. iNext. unfold wp_test.
    iApply (wp_stock_trail_split_destroy_done with "[$HO $HA $HE HK]");
      [exact Hthis|exact Harg|exact Hsize|exact Hpos|].
    iIntros "HO HA HE". cbn [is_true]. iApply (ft_nop_seq _ _ _ (ft_nop_id _) (ft_nop_id _)).
    iApply wp_break. iNext. iApply wp_block_fupd_mono. iApply ("HK" with "HO HA HE").
  Qed.

  (** The exact false-type overload takes zero iterations when the
      requested end equals the current end, including after publication. *)
  Theorem wp_stock_trail_split_destroy_empty (split arg tag source : ptr) qs qa qe sz (Q : ptr -> epred) :
    size_of σ Tint = Some sz -> (0 < sz)%N ->
    let O := (split |-> structR stock_trail_split_buffer_class qs$m)%I in
    let A := (arg |-> primR stock_trail_int_pointer qa$m (Vptr source))%I in
    let E := stock_trail_split_endR split source qe in
    denoteModule stock_propagation_tu ** O ** A ** E **
    (Forall rp : ptr, O -* A -* E -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_fptr (Tmember_func stock_trail_split_buffer_type
        (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [stock_trail_int_pointer; stock_trail_split_false_type])))
        (_global stock_trail_split_destruct_false_name) [split; arg; tag] Q.
  Proof.
    intros Hsize Hpos O A E. destruct stock_trail_split_destroy_in_tu as [body Hsymbol].
    iIntros "(#Hmod & HO & HA & HE & HQ)".
    iDestruct (observe [| stock_propagation_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iDestruct (denoteModule_denoteSymbol _ _ _ Hsymbol with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_trail_split_destroy_ast m_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (method_at_ok stock_propagation_tu Hmodel (stock_trail_split_destroy_ast body)
      (_global stock_trail_split_destruct_false_name) with "Hcode") as "Hcallee".
    iApply "Hcallee". iApply wp_method_intro.
    unfold stock_trail_split_destroy_ast. cbn. iNext. iApply wp_seq.
    iApply (wp_stock_trail_split_empty_destroy_loop with "[$HO $HA $HE HQ]");
      [reflexivity|reflexivity|exact Hsize|exact Hpos|].
    iIntros "HO HA HE". iApply wp_block_nil.
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iIntros (rp) "HR". iNext. iApply ("HQ" with "HO HA HE HR").
  Qed.
End EmptyRange.

Section SplitCapacity.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_trail_split_capacityR (split source : ptr) qs qrecord qfirst qcap count :=
    (split |-> structR stock_trail_split_buffer_class qs$m **
     stock_trail_split_cap_record_ptr split |-> structR stock_trail_split_buffer_cap_class qrecord$m **
     stock_trail_split_field_ptr split "__first_" |-> primR stock_trail_int_pointer qfirst$m (Vptr source) **
     stock_trail_split_cap_ptr split |-> primR stock_trail_int_pointer qcap$m
       (Vptr (source .[ Tint ! count ])))%I.

  Local Lemma wp_stock_trail_split_const_cap ρ (split cap : ptr) qs qr qc K :
    _this ρ = split ->
    let O := (split |-> structR stock_trail_split_buffer_class qs$m)%I in
    let C := (stock_trail_split_cap_record_ptr split |-> structR stock_trail_split_buffer_cap_class qr$m)%I in
    let F := (stock_trail_split_cap_ptr split |-> primR stock_trail_int_pointer qc$m (Vptr cap))%I in
    O ** C ** F ** (O -* C -* F -* K (Vptr cap) FreeTemps.id)
    |-- wp_operand stock_propagation_tu ρ (Ecast Cl2r stock_trail_split_const_cap) K.
  Proof.
    intros Hthis O C F. iIntros "(HO & HC & HF & HK)".
    unfold stock_trail_split_const_cap, stock_trail_split_const_this.
    iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_member; [reflexivity|].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_propagation_tu ρ stock_trail_split_buffer_class split qs true with
      "[$HO HC HF HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers].
    iDestruct (structR_reference_to with "HC") as "#Href".
    iDestruct (observe (reference_to stock_trail_int_pointer _) with "HF") as "#Hcap".
    iSplitR; [iExact "Href"|]. iSplitR; [iExact "Hcap"|].
    iExists (Vptr cap). iSplit.
    - iExists (cQp.mk false qc). iFrame "HF".
    - iApply ("HK" with "HO HC HF").
  Qed.

  Local Lemma wp_stock_trail_split_capacity_diff ρ (split source : ptr) qs qr qfirst qcap count K :
    _this ρ = split -> is_Some (size_of σ Tint) -> has_type_prop (Vint count) Tlong ->
    let R := stock_trail_split_capacityR split source qs qr qfirst qcap count in
    R ** (R -* K (Vint count) (FreeTemps.id >*> FreeTemps.id)%free)
    |-- wp_operand stock_propagation_tu ρ stock_trail_split_capacity_diff K.
  Proof.
    intros Hthis Hsize Hcount R. iIntros "((HO & HR & HB & HC) & HK)".
    iDestruct (observe (has_type (Vptr source) stock_trail_int_pointer) with "HB") as "#Hbegin".
    iDestruct (observe (has_type (Vptr (source .[ Tint ! count ])) stock_trail_int_pointer)
      with "HC") as "#Hcap".
    unfold stock_trail_split_capacity_diff. iApply wp_operand_binop; [reflexivity|].
    iApply eval2_intro. iSplit.
    - iApply (wp_stock_trail_split_const_cap with "[$HO $HR $HC HB HK]"); [exact Hthis|].
      iIntros "HO HR HC".
      iApply (wp_stock_vector_endpoint_in stock_propagation_tu stock_trail_split_buffer_class Tint _ split source qs qfirst true "__first_"
        with "[$HO $HB HR HC HK]"); [reflexivity|exact Hthis|].
      iIntros "HO HB". iExists (Vint count). iSplitR.
      + iSplitR; [iApply (stock_libcpp_vector_extent_sub_in stock_propagation_tu Tint _ _ with "[$Hcap $Hbegin]");
          assumption || reflexivity|done].
      + iApply ("HK" with "[$HO $HR $HB $HC]").
    - iApply (wp_stock_vector_endpoint_in stock_propagation_tu stock_trail_split_buffer_class Tint _ split source qs qfirst true "__first_"
        with "[$HO $HB HR HC HK]"); [reflexivity|exact Hthis|].
      iIntros "HO HB".
      iApply (wp_stock_trail_split_const_cap with "[$HO $HR $HC HB HK]"); [exact Hthis|].
      iIntros "HO HR HC". iExists (Vint count). iSplitR.
      + iSplitR; [iApply (stock_libcpp_vector_extent_sub_in stock_propagation_tu Tint _ _ with "[$Hcap $Hbegin]");
          assumption || reflexivity|done].
      + iApply ("HK" with "[$HO $HR $HB $HC]").
  Qed.

  (** Deallocation receives a count of elements in the old allocation,
      computed from its capacity pointer and original allocation base. *)
  Theorem wp_stock_trail_split_capacity (split source : ptr) qs qr qfirst qcap count (Q : ptr -> epred) :
    is_Some (size_of σ Tint) -> 0 <= count <= stock_trail_max_size ->
    let R := stock_trail_split_capacityR split source qs qr qfirst qcap count in
    R ** (Forall rp : ptr, R -* rp |-> primR Tulong 1$m (Vint count) -* Q rp)
    |-- wp_method stock_propagation_tu stock_trail_split_capacity_ast [split] Q.
  Proof.
    intros Hsize Hcount R. iIntros "[HR HQ]".
    assert (Hlong : has_type_prop (Vint count) Tlong).
    { rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=.
      unfold stock_trail_max_size in Hcount. lia. }
    iApply wp_method_intro. unfold stock_trail_split_capacity_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    unfold stock_trail_split_capacity_expr. iApply wp_operand_explicit_cast. iApply wp_operand_cast_noop.
    iApply wp_operand_cast_integral.
    iApply (wp_stock_trail_split_capacity_diff with "[$HR HQ]"); [reflexivity|exact Hsize|exact Hlong|].
    iIntros "HR". iExists (Vint count). iSplitR.
    - iPureIntro. unfold conv_int. split; [exact Hlong|].
      cbn [representation_type]. unfold to_unsigned.
      f_equal. symmetry. apply Z.mod_small. cbn. unfold stock_trail_max_size in Hcount. lia.
    - iSplitR.
      { rewrite has_type_nonptr //. iPureIntro.
        rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=.
        unfold stock_trail_max_size in Hcount. lia. }
      iIntros "Hret". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hret".
      iApply (ft_nop_seq _ _ _ (ft_nop_id stock_propagation_tu) (ft_nop_id stock_propagation_tu)).
      iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
      iModIntro. simpl. iNext. iApply ("HQ" with "HR Hret").
  Qed.
End SplitCapacity.

Definition stock_trail_split_dtor_name := Nscoped stock_trail_split_buffer_class Ndtor.
Definition stock_trail_split_deallocate_name : obj_name :=
  Nscoped stock_trail_traits_class (Nfunction function_qualifiers.N "deallocate"
    [stock_trail_allocator_ref; stock_trail_int_pointer; Tulong]).
Definition stock_trail_split_deallocate_type :=
  Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [stock_trail_allocator_ref; stock_trail_int_pointer; Tulong]).
Definition stock_trail_split_capacity_receiver :=
  Ecast (Cnoop (Tptr (Tconst stock_trail_split_buffer_type))) stock_trail_split_buffer_this.
Definition stock_trail_split_capacity_call :=
  stock_vector_member_call stock_trail_split_capacity_receiver stock_trail_split_capacity_name Tulong [] [].
Definition stock_trail_split_storage_guard := Ecast Cptr2bool (Ecast Cl2r (stock_trail_split_buffer_field "__first_")).
Definition stock_trail_split_deallocate :=
  Ecall (Ecast Cfun2ptr (Eglobal stock_trail_split_deallocate_name stock_trail_split_deallocate_type))
    [stock_trail_split_allocator; Ecast Cl2r (stock_trail_split_buffer_field "__first_"); stock_trail_split_capacity_call].
Definition stock_trail_split_dtor_statements :=
  [Sexpr (stock_trail_split_call stock_trail_split_clear_name [] []);
   Sif None None stock_trail_split_storage_guard (Sexpr stock_trail_split_deallocate) Sskip].
Definition stock_trail_split_dtor_ast :=
  Build_Dtor stock_trail_split_buffer_class CC_C exception_spec.NoThrow (Some (UserDefined (Sseq stock_trail_split_dtor_statements))).

Lemma stock_trail_split_dtor_in_tu :
  stock_propagation_tu.(symbols) !! stock_trail_split_dtor_name = Some (Odestructor stock_trail_split_dtor_ast).
Proof. vm_compute. reflexivity. Qed.

Section DeallocationOperands.
  Context `{Σ : cpp_logic} {σ : genv}.

  Lemma wp_stock_trail_split_storage_guard ρ (split source : ptr) qs q K :
    _this ρ = split ->
    let O := (split |-> structR stock_trail_split_buffer_class qs$m)%I in
    let F := (stock_trail_split_field_ptr split "__first_" |-> primR stock_trail_int_pointer q$m (Vptr source))%I in
    O ** F ** (O -* F -* K (Vbool (bool_decide (source <> nullptr))) FreeTemps.id)
    |-- wp_operand stock_propagation_tu ρ stock_trail_split_storage_guard K.
  Proof.
    intros Hthis O F. iIntros "(HO & HF & HK)".
    unfold stock_trail_split_storage_guard. iApply wp_operand_cast_ptr2bool.
    change (Ecast Cl2r (stock_trail_split_buffer_field "__first_"))
      with (indexed_buffer_read_on false stock_trail_split_buffer_class Tint "__first_").
    iApply (wp_stock_vector_endpoint_in stock_propagation_tu stock_trail_split_buffer_class Tint _ split source qs q false "__first_"
      with "[$HO $HF HK]"); [reflexivity|exact Hthis|].
    iIntros "HO HF". iApply ("HK" with "HO HF").
  Qed.

  Lemma wp_stock_trail_split_capacity_call ρ (split source : ptr) qs qr qfirst qcap count K :
    _this ρ = split -> is_Some (size_of σ Tint) -> 0 <= count <= stock_trail_max_size ->
    let R := stock_trail_split_capacityR split source qs qr qfirst qcap count in
    denoteModule stock_propagation_tu ** R **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* R -* K (Vint count) ft)
    |-- wp_operand stock_propagation_tu ρ stock_trail_split_capacity_call K.
  Proof.
    intros Hthis Hsize Hcount R. iIntros "(#Hmod & (HO & HR & HB & HC) & HK)".
    iDestruct (structR_reference_to with "HO") as "#Href".
    unfold stock_trail_split_capacity_call.
    iApply (wp_stock_vector_const_member_noargs_in stock_propagation_tu stock_trail_split_buffer_class _ split _ _
      stock_trail_split_capacity_ast Tulong (Vint count) R with "[$Hmod $Href $HO $HR $HB $HC HK]").
    - reflexivity.
    - reflexivity.
    - exact stock_trail_split_capacity_in_tu.
    - reflexivity.
    - eexists; reflexivity.
    - done.
    - reflexivity.
    - reflexivity.
    - intros Ke. iIntros "[#Href HK]". cbn [read_arrow].
      unfold stock_trail_split_capacity_receiver, stock_trail_split_buffer_this.
      iApply wp_operand_cast_noop. iApply wp_operand_this. rewrite Hthis.
      iDestruct (observe (valid_ptr split) with "Href") as "#Hv".
      iDestruct (observe [| aligned_ptr_ty (Tnamed stock_trail_split_buffer_class) split |] with "Href") as %Halign.
      iSplitR; [iExact "Hv"|].
      iSplitR.
      { rewrite has_type_ptr'. iFrame "Hv". iPureIntro.
        apply (proj2 (aligned_ptr_ty_erase_qualifiers _ _)). exact Halign. }
      iSplitR; [rewrite reference_to_erase; iExact "Href"|iExact "HK"].
    - intros Q. apply wp_stock_trail_split_capacity; assumption.
    - iIntros (ft Hft) "HR". iApply ("HK" with "[%] HR"). exact Hft.
  Qed.
End DeallocationOperands.

Section DeallocationArguments.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_trail_split_deallocateR (split allocator source : ptr) qs qr qa qfirst qcap count :=
    (stock_trail_split_capacityR split source qs qr qfirst qcap count **
     stock_trail_split_allocator_ptr split |-> primR stock_trail_allocator_ref qa$m (Vref allocator))%I.

  (** The destructor prepares the native allocator reference, original
      allocation base and capacity count in all argument orders. *)
  Theorem wp_stock_trail_split_deallocate_args ρ (split allocator source : ptr) qs qr qa qfirst qcap count K :
    _this ρ = split -> is_Some (size_of σ Tint) -> 0 <= count <= stock_trail_max_size ->
    let P := stock_trail_split_deallocateR split allocator source qs qr qa qfirst qcap count in
    let A pa := (pa |-> primR stock_trail_allocator_ref 1$m (Vref allocator))%I in
    let B pb := (pb |-> primR stock_trail_int_pointer 1$m (Vptr source))%I in
    let C pc := (pc |-> primR Tulong 1$m (Vint count))%I in
    denoteModule stock_propagation_tu ** P **
    (Forall (pa pb pc : ptr) ft, [| ft_nop stock_propagation_tu ft |] -* P -* A pa -* B pb -* C pc -*
      K [pa; pb; pc] ft)
    |-- WPE.nd_seqs' 3
      [call.wp_arg stock_propagation_tu ρ stock_trail_allocator_ref stock_trail_split_allocator;
       call.wp_arg stock_propagation_tu ρ stock_trail_int_pointer (Ecast Cl2r (stock_trail_split_buffer_field "__first_"));
       call.wp_arg stock_propagation_tu ρ Tulong stock_trail_split_capacity_call] K.
  Proof.
    intros Hthis Hsize Hcount P A B C. iIntros "(#Hmod & HP & HK)".
    iApply (wp_stock_construct_three_args_in stock_propagation_tu _ _ _ (denoteModule stock_propagation_tu ** P)%I A B C
      with "[$Hmod $HP HK]").
    - intros Ka. iIntros "((#Hmod & (HO & HR & HB & HC) & HA) & HK)". iIntros (pa).
      iApply wp_initialize_intro. cbn [qual_norm]. iApply wp_glval_lval; [reflexivity|].
      iApply (wp_stock_trail_split_allocator _ split allocator qs qr qa
        with "[$HO $HR $HA HB HC HK]"); [exact Hthis|].
      iIntros "(HO & HR & HA) Harg".
      iApply ("HK" with "[%] [$Hmod $HO $HR $HB $HC $HA] Harg"). apply ft_nop_id.
    - intros Ka. iIntros "((#Hmod & (HO & HR & HB & HC) & HA) & HK)". iIntros (pb).
      iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
      change (Ecast Cl2r (stock_trail_split_buffer_field "__first_"))
        with (indexed_buffer_read_on false stock_trail_split_buffer_class Tint "__first_").
      iApply (wp_stock_vector_endpoint_in stock_propagation_tu stock_trail_split_buffer_class Tint _ split source qs qfirst false "__first_"
        with "[$HO $HB HR HC HA HK]"); [reflexivity|exact Hthis|].
      iIntros "HO HB Harg". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
      iApply ("HK" with "[%] [$Hmod $HO $HR $HB $HC $HA] Harg"). apply ft_nop_id.
    - intros Ka. iIntros "((#Hmod & HR & HA) & HK)". iIntros (pc).
      iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
      iApply (wp_stock_trail_split_capacity_call with "[$Hmod $HR HA HK]"); [exact Hthis|exact Hsize|exact Hcount|].
      iIntros (ft Hft) "HR Harg". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
      iApply ("HK" with "[%] [$Hmod $HR $HA] Harg"). exact Hft.
    - iIntros (pa pb pc ft Hft) "[_ HP] HA HB HC".
      iApply ("HK" with "[%] HP HA HB HC"). exact Hft.
  Qed.

End DeallocationArguments.

Definition stock_trail_split_false_dtor := Nscoped stock_trail_split_false_class Ndtor.
Definition stock_trail_split_false_struct :=
  Build_Struct [] [] [] [] stock_trail_split_false_dtor true None POD 1 1.
Definition stock_trail_split_false_dtor_ast :=
  Build_Dtor stock_trail_split_false_class CC_C exception_spec.NoThrow (Some Defaulted).
Definition stock_trail_split_false_init := Econstructor stock_trail_split_false_ctor [] stock_trail_split_false_type.

Lemma stock_trail_split_false_struct_in_tu :
  stock_propagation_tu.(types) !! stock_trail_split_false_class = Some (Gstruct stock_trail_split_false_struct).
Proof. vm_compute. reflexivity. Qed.
Lemma stock_trail_split_false_dtor_in_tu :
  stock_propagation_tu.(symbols) !! stock_trail_split_false_dtor = Some (Odestructor stock_trail_split_false_dtor_ast).
Proof. vm_compute. reflexivity. Qed.

Section NamedScopeEnd.
  Context `{Σ : cpp_logic} {σ : genv}.

  Lemma wp_stock_trail_empty_default_dtor cls layout (object : ptr) (Q : ptr -> epred) :
    stock_propagation_tu.(types) !! cls = Some (Gstruct layout) ->
    layout.(s_fields) = [] -> layout.(s_bases) = [] -> has_vtable layout = false ->
    denoteModule stock_propagation_tu ** object |-> structR cls 1$m **
    (Forall rp : ptr, object |-> tblockR (Tnamed cls) 1$m -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_dtor stock_propagation_tu (Build_Dtor cls CC_C exception_spec.NoThrow (Some Defaulted)) [object] Q.
  Proof.
    intros Hlayout Hfields Hbases Hvirtual. iIntros "(#Hmod & HO & HQ)".
    iDestruct (observe [| stock_propagation_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iApply wp_dtor_intro. cbn [d_body d_class]. rewrite Hlayout. iNext.
    rewrite /Kreturn_void /Kreturn_void_inner /KP /=.
    iFrame "HO". unfold wpd_members. rewrite Hfields. cbn [map FreeTemps.seqs_rev].
    iApply interp_intro_id. unfold wp_revert_identity.
    rewrite (stock_level_identity_empty_in stock_propagation_tu _ _ true [cls] Hmodel Hlayout Hbases Hvirtual)
      (stock_level_identity_empty_in stock_propagation_tu _ _ false [] Hmodel Hlayout Hbases Hvirtual) !_at_emp.
    iSplitR; [done|]. iIntros "_".
    unfold wpd_bases. rewrite Hbases. cbn [map FreeTemps.seqs_rev].
    iApply interp_intro_id. iIntros "Hstorage". iNext.
    iIntros (rp) "HR". iApply ("HQ" with "Hstorage HR").
  Qed.

  Lemma wp_stock_trail_named_scope_end cls layout dtor local (object : ptr) (P : mpred) (K : epred) :
    stock_propagation_tu.(types) !! cls = Some (Gstruct layout) ->
    stock_propagation_tu.(symbols) !! layout.(s_dtor) = Some (Odestructor dtor) ->
    d_class dtor = cls -> d_cc dtor = CC_C -> is_Some (d_body dtor) ->
    (forall Q : ptr -> epred,
      P ** (Forall rp : ptr, object |-> tblockR (Tnamed cls) 1$m -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
      |-- wp_dtor stock_propagation_tu dtor [object] Q) ->
    denoteModule stock_propagation_tu ** P ** K
    |-- interp stock_propagation_tu (FreeTemps.delete local (Tnamed cls) object) K.
  Proof.
    intros Hlayout Hsymbol Hclass Hcc [body Hbody] Hdtor. iIntros "(#Hmod & HP & HK)".
    rewrite -interp_intro_delete destroy_val_unfold /=.
    iModIntro. iNext. iApply wp_destroy_named_intro_struct; [exact Hlayout|].
    iApply wp_destructor_intro. unfold wp_mfptr.
    iDestruct (observe [| stock_propagation_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iDestruct (denoteModule_denoteSymbol _ _ _ Hsymbol with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; rewrite Hbody _at_as_Rep) in "Hcode".
    iDestruct (dtor_at_ok stock_propagation_tu Hmodel dtor (_global layout.(s_dtor)) with "Hcode") as "Hcall".
    iEval (rewrite /type_of_value /type_of_classname Hclass Hcc) in "Hcall".
    iApply "Hcall". iApply (Hdtor with "[$HP HK]").
    iIntros (rp) "HB HR". iExists Vvoid. iFrame.
  Qed.
End NamedScopeEnd.

Section SplitTagLifetime.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Definition stock_trail_split_falseR (tag : ptr) :=
    (tag |-> structR stock_trail_split_false_class 1$m)%I.

  Local Lemma wp_stock_trail_split_false_ctor (tag : ptr) (Q : ptr -> epred) :
    denoteModule stock_propagation_tu ** tag |-> tblockR stock_trail_split_false_type 1$m **
    (Forall rp : ptr, stock_trail_split_falseR tag -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_ctor stock_propagation_tu stock_trail_split_false_ctor_ast [tag] Q.
  Proof.
    iIntros "(#Hmod & HB & HQ)".
    iDestruct (observe [| stock_propagation_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iApply wp_ctor_intro. unfold stock_trail_split_false_ctor_ast. cbn.
    iFrame "HB". iNext. iIntros "_". unfold wp_init_identity.
    rewrite (stock_level_identity_empty_in stock_propagation_tu _ _ false [] Hmodel stock_trail_split_false_struct_in_tu eq_refl eq_refl)
      (stock_level_identity_empty_in stock_propagation_tu _ _ true [stock_trail_split_false_class] Hmodel stock_trail_split_false_struct_in_tu eq_refl eq_refl)
      !_at_emp.
    iSplitR; [done|]. iIntros "_". iIntros "HO".
    iApply wp_seq. iApply wp_block_nil.
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn_void /Kreturn_void_inner /=.
    iNext. iIntros (rp) "HR". iApply ("HQ" with "HO HR").
  Qed.

  Local Lemma wp_stock_trail_split_false_arg ρ :
    stock_construct_arg_in stock_propagation_tu (denoteModule stock_propagation_tu) stock_trail_split_falseR
      (call.wp_arg stock_propagation_tu ρ stock_trail_split_false_type stock_trail_split_false_init).
  Proof.
    intros K. iIntros "[#Hmod HK]". iIntros (tag).
    iDestruct (observe [| stock_propagation_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iApply wp_initialize_intro. cbn [qual_norm]. unfold stock_trail_split_false_init.
    iApply wp_init_constructor; [reflexivity|]. unfold wp_args. cbn. iNext. iIntros "HB".
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_trail_split_false_ctor_in_tu with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_trail_split_false_ctor_ast c_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (ctor_at_ok stock_propagation_tu Hmodel stock_trail_split_false_ctor_ast
      (_global stock_trail_split_false_ctor) with "Hcode") as "Hcall".
    iApply "Hcall". iApply (wp_stock_trail_split_false_ctor with "[$Hmod $HB HK]").
    iIntros (rp) "HO Hret". iApply interp_intro_id. iFrame "Hret".
    iApply ("HK" with "[%] Hmod HO"). repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Local Lemma wp_stock_trail_split_false_delete (tag : ptr) (K : epred) :
    denoteModule stock_propagation_tu ** stock_trail_split_falseR tag ** K
    |-- interp stock_propagation_tu (FreeTemps.delete None stock_trail_split_false_type tag) K.
  Proof.
    iIntros "(#Hmod & HO & HK)".
    iApply (wp_stock_trail_named_scope_end stock_trail_split_false_class stock_trail_split_false_struct stock_trail_split_false_dtor_ast
      None tag (denoteModule stock_propagation_tu ** stock_trail_split_falseR tag)%I K
      with "[$Hmod $HO $HK]").
    - exact stock_trail_split_false_struct_in_tu.
    - exact stock_trail_split_false_dtor_in_tu.
    - reflexivity.
    - reflexivity.
    - eexists; reflexivity.
    - intros Q. iIntros "((#Hmod & HO) & HQ)".
      iApply (wp_stock_trail_empty_default_dtor stock_trail_split_false_class stock_trail_split_false_struct
        with "[$Hmod $HO $HQ]"); [exact stock_trail_split_false_struct_in_tu|reflexivity|reflexivity|reflexivity].
  Qed.
End SplitTagLifetime.

Section ClearEmptyRange.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_trail_split_last_arg ρ (arg source : ptr) q K :
    _local ρ "__new_last" = arg ->
    let A := (arg |-> primR stock_trail_int_pointer q$m (Vptr source))%I in
    A ** (Forall pp : ptr, A -* pp |-> primR stock_trail_int_pointer 1$m (Vptr source) -* K pp FreeTemps.id)
    |-- call.wp_arg stock_propagation_tu ρ stock_trail_int_pointer (stock_trail_relocate_pointer "__new_last") K.
  Proof.
    intros Harg A. iIntros "[HA HK]". iIntros (pp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_trail_relocate_pointer with "[$HA HK]"); [exact Harg|].
    iIntros "HA Hret". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hret".
    iApply ("HK" with "HA Hret").
  Qed.

  Local Lemma wp_stock_trail_split_destroy_args ρ (arg source : ptr) q K :
    _local ρ "__new_last" = arg ->
    let A := (arg |-> primR stock_trail_int_pointer q$m (Vptr source))%I in
    denoteModule stock_propagation_tu ** A **
    (Forall (pp tag : ptr) ft, [| ft_nop stock_propagation_tu ft |] -* A -*
      pp |-> primR stock_trail_int_pointer 1$m (Vptr source) -* stock_trail_split_falseR tag -* K [pp; tag] ft)
    |-- WPE.nd_seqs' 2
      [call.wp_arg stock_propagation_tu ρ stock_trail_int_pointer (stock_trail_relocate_pointer "__new_last");
       call.wp_arg stock_propagation_tu ρ stock_trail_split_false_type stock_trail_split_false_init] K.
  Proof.
    intros Harg A. iIntros "(#Hmod & HA & HK)". simpl. iIntros (pre post arg0 Hargs).
    destruct pre as [|unused [|extra [|more ?]]]; inversion Hargs; subst post arg0; simpl.
    - iApply (wp_stock_trail_split_last_arg with "[$HA HK]"); [exact Harg|].
      iIntros (pp) "HA Hptr". iIntros (pre post arg0 Hrest).
      destruct pre as [|next_arg [|unexpected ?]]; inversion Hrest; subst post arg0; simpl.
      iApply (wp_stock_trail_split_false_arg with "[$Hmod HA Hptr HK]").
      iIntros (tag ft Hft) "_ Htag".
      iApply ("HK" with "[%] HA Hptr Htag"). repeat apply ft_nop_seq; first [exact Hft|apply ft_nop_id].
    - iApply (wp_stock_trail_split_false_arg with "[$Hmod HA HK]").
      iIntros (tag ft Hft) "_ Htag". iIntros (pre post arg0 Hrest).
      destruct pre as [|next_arg [|unexpected ?]]; inversion Hrest; subst post arg0; simpl.
      iApply (wp_stock_trail_split_last_arg with "[$HA Htag HK]"); [exact Harg|].
      iIntros (pp) "HA Hptr".
      iApply ("HK" with "[%] HA Hptr Htag"). repeat apply ft_nop_seq; first [exact Hft|apply ft_nop_id].
  Qed.

  Local Lemma wp_stock_trail_split_destroy_dispatch (split arg source : ptr) qs qa qe sz (Q : ptr -> epred) :
    size_of σ Tint = Some sz -> (0 < sz)%N ->
    let O := (split |-> structR stock_trail_split_buffer_class qs$m)%I in
    let A := (arg |-> primR stock_trail_int_pointer qa$m (Vptr source))%I in
    let E := stock_trail_split_endR split source qe in
    denoteModule stock_propagation_tu ** O ** A ** E **
    (Forall rp : ptr, O -* A -* E -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_propagation_tu stock_trail_split_destruct_dispatch_ast [split; arg] Q.
  Proof.
    intros Hsize Hpos O A E. iIntros "(#Hmod & HO & HA & HE & HQ)".
    iApply wp_method_intro. unfold stock_trail_split_destruct_dispatch_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard, stock_trail_split_call. cbn [valcat_of type_of is_value_type].
    iApply wp_operand_member_call; [reflexivity|]. unfold wp_mcall.
    assert (Hver : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply (wp_this_read_arrow stock_propagation_tu _ _ split qs false with "[$HO HA HE HQ]"); [reflexivity|].
    iIntros "HO". iApply (wp_stock_trail_split_destroy_args with "[$Hmod $HA HO HE HQ]"); [reflexivity|].
    iIntros (pp tag ft Hft) "HA Hptr Htag". unfold dispatch. iNext. unfold wp_mfptr.
    iApply (wp_stock_trail_split_destroy_empty split pp tag source qs 1 qe sz
      with "[$Hmod $HO $Hptr $HE HA Htag HQ]"); [exact Hsize|exact Hpos|].
    iIntros (rp) "HO Hptr HE Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_propagation_tu
        (zip_with (fun '(ty, _) p => (ty, p))
          [(stock_trail_int_pointer, stock_trail_relocate_pointer "__new_last");
           (stock_trail_split_false_type, stock_trail_split_false_init)] [pp; tag])) =
      (FreeTemps.delete None stock_trail_split_false_type tag >*>
        (FreeTemps.delete None stock_trail_int_pointer pp >*> FreeTemps.id))%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq.
    iApply (wp_stock_trail_split_false_delete with "[$Hmod $Htag HO Hptr HE Hret HA HQ]").
    rewrite -interp_intro_seq -interp_intro_delete. iSplitR; [done|].
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Hptr". iFrame "Hptr".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists Vvoid. iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    iApply (ft_nop_seq stock_propagation_tu _ _ Hft (ft_nop_id stock_propagation_tu)).
    iApply wp_block_fupd_mono. iApply wp_block_nil.
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iIntros (rv) "HR". iNext. iApply ("HQ" with "HO HA HE HR").
  Qed.

  Definition stock_trail_split_beginR (split source : ptr) q :=
    (stock_trail_split_field_ptr split "__begin_" |-> primR stock_trail_int_pointer q$m (Vptr source))%I.

  Theorem wp_stock_trail_split_clear_empty (split source : ptr) qs qb qe sz (Q : ptr -> epred) :
    size_of σ Tint = Some sz -> (0 < sz)%N ->
    let O := (split |-> structR stock_trail_split_buffer_class qs$m)%I in
    let B := stock_trail_split_beginR split source qb in
    let E := stock_trail_split_endR split source qe in
    denoteModule stock_propagation_tu ** O ** B ** E **
    (Forall rp : ptr, O -* B -* E -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_propagation_tu stock_trail_split_clear_ast [split] Q.
  Proof.
    intros Hsize Hpos O B E. iIntros "(#Hmod & HO & HB & HE & HQ)".
    iApply wp_method_intro. unfold stock_trail_split_clear_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard, stock_trail_split_call. cbn [valcat_of type_of is_value_type].
    iApply wp_operand_member_call; [reflexivity|]. unfold wp_mcall.
    assert (Hver : language_version stock_propagation_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply (wp_this_read_arrow stock_propagation_tu _ _ split qs false with "[$HO HB HE HQ]"); [reflexivity|].
    iIntros "HO". iIntros (pre post arg Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post arg; simpl.
    iIntros (pp). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    change (Ecast Cl2r (stock_trail_split_buffer_field "__begin_")) with
      (indexed_buffer_read_on false stock_trail_split_buffer_class Tint "__begin_").
    iApply (wp_stock_vector_endpoint_in stock_propagation_tu stock_trail_split_buffer_class Tint _ split source qs qb false "__begin_"
      with "[$HO $HB HE HQ]"); [reflexivity|reflexivity|].
    iIntros "HO HB Harg". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
    unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_propagation_tu stock_trail_split_destruct_dispatch_name
      stock_trail_split_destruct_dispatch_ast stock_trail_split_buffer_class Tvoid [stock_trail_int_pointer] [split; pp]
      with "[$Hmod HO HE HB Harg HQ]");
      [exact stock_trail_split_destruct_dispatch_in_tu|reflexivity|eexists; reflexivity|].
    iApply (wp_stock_trail_split_destroy_dispatch split pp source qs 1 qe sz with "[$Hmod $HO $Harg $HE HB HQ]");
      [exact Hsize|exact Hpos|].
    iIntros (rp) "HO Harg HE Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_propagation_tu
        (zip_with (fun '(ty, _) p => (ty, p))
          [(stock_trail_int_pointer, Ecast Cl2r (stock_trail_split_buffer_field "__begin_"))] [pp])) =
      (FreeTemps.delete None stock_trail_int_pointer pp >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Harg". iFrame "Harg".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists Vvoid. iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "Hret". iFrame "Hret".
    change (is_trivially_destructible stock_propagation_tu stock_trail_int_pointer) with true.
    assert (Hcleanup : ft_nop stock_propagation_tu ((FreeTemps.id >*> FreeTemps.id) >*> FreeTemps.id)%free)
      by (repeat apply ft_nop_seq; apply ft_nop_id).
    iApply Hcleanup. iApply wp_block_fupd_mono. iApply wp_block_nil.
    rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iIntros (rv) "HR". iNext. iApply ("HQ" with "HO HB HE HR").
  Qed.

  Lemma wp_stock_trail_split_clear_call ρ (split source : ptr) qs qb qe sz K :
    _this ρ = split -> size_of σ Tint = Some sz -> (0 < sz)%N ->
    let O := (split |-> structR stock_trail_split_buffer_class qs$m)%I in
    let B := stock_trail_split_beginR split source qb in
    let E := stock_trail_split_endR split source qe in
    denoteModule stock_propagation_tu ** O ** B ** E **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* O -* B -* E -* K Vvoid ft)
    |-- wp_operand stock_propagation_tu ρ (stock_trail_split_call stock_trail_split_clear_name [] []) K.
  Proof.
    intros Hthis Hsize Hpos O B E. iIntros "(#Hmod & HO & HB & HE & HK)".
    unfold stock_trail_split_call.
    iApply (wp_op_mcall0_ft stock_propagation_tu ρ stock_trail_split_buffer_class stock_trail_split_clear_name
      stock_trail_split_clear_ast RKVoid split qs (denoteModule stock_propagation_tu ** B ** E)%I (O ** B ** E)%I K
      with "[$Hmod $HO $HB $HE HK]");
      [reflexivity|exact Hthis|exact stock_trail_split_clear_in_tu|reflexivity|eexists; reflexivity| |].
    - intros Q. iIntros "(HO & (#Hmod & HB & HE) & HQ)".
      iApply (wp_stock_trail_split_clear_empty with "[$Hmod $HO $HB $HE HQ]"); [exact Hsize|exact Hpos|].
      iIntros (rp) "HO HB HE HR". iApply ("HQ" with "[$HO $HB $HE] HR").
    - iIntros (ft Hft) "(HO & HB & HE)". iApply ("HK" with "[%] HO HB HE"). exact Hft.
  Qed.
End ClearEmptyRange.
