From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockQueueSearchProof StockQueueCallerProof.

Open Scope Z_scope.

Definition stock_score_heap_class : globname :=
  Ninst "CaDiCaL::heap"%cpp_name [Atype (Tnamed "CaDiCaL::score_smaller"%cpp_name)].
Definition stock_score_vector_class : globname :=
  Ninst "std::__1::vector"%cpp_name
    [Atype Tuint; Atype (Tnamed (Ninst "std::__1::allocator"%cpp_name [Atype Tuint]))].
Local Definition stock_score_readonly_ref := Tref (Tconst Tuint).
Definition stock_score_vector_index_name : obj_name :=
  Nscoped stock_score_vector_class (Nop function_qualifiers.Nc OOSubscript [Tulong]).
Definition stock_score_heap_front_name : obj_name :=
  Nscoped stock_score_heap_class (Nfunction function_qualifiers.Nc "front" []).

Local Definition stock_score_vector_index_expr :=
  Ecast (Cnoop stock_score_readonly_ref)
    (Esubscript (indexed_buffer_read_on true stock_score_vector_class Tuint "__begin_")
      (Ecast Cl2r (Evar "__n" Tulong)) Tuint).
Definition stock_score_vector_index_ast : Method :=
  Build_Method stock_score_readonly_ref stock_score_vector_class QC
    [("__n", Tulong)]%pstring CC_C Ar_Definite exception_spec.NoThrow
    (Some (UserDefined (Sseq [release_assert; Sreturn (Some stock_score_vector_index_expr)]))).

Definition stock_score_vector_mutable_index_name : obj_name :=
  Nscoped stock_score_vector_class (Nop function_qualifiers.N OOSubscript [Tulong]).
Definition stock_score_vector_mutable_index_ast :=
  indexed_buffer_method stock_score_vector_class Tuint "__begin_" "__n" exception_spec.NoThrow.
Definition stock_libcpp_vector_size_name cls : obj_name :=
  Nscoped cls (Nfunction function_qualifiers.Nc "size" []).
Definition stock_score_vector_size_name := stock_libcpp_vector_size_name stock_score_vector_class.
Definition stock_vector_extent is_const cls elem :=
  Ebinop Bsub (indexed_buffer_read_on is_const cls elem "__end_")
    (indexed_buffer_read_on is_const cls elem "__begin_") Tlong.
Local Definition stock_vector_size cls elem :=
  Eexplicit_cast cast_style.static Tulong
    (Ecast (Cnoop Tulong) (Ecast (Cintegral Tulong) (stock_vector_extent true cls elem))).
Definition stock_libcpp_vector_size_ast cls elem : Method :=
  Build_Method Tulong cls QC [] CC_C Ar_Definite exception_spec.NoThrow
    (Some (UserDefined (Sseq [Sreturn (Some (stock_vector_size cls elem))]))).
Definition stock_score_vector_size_ast := stock_libcpp_vector_size_ast stock_score_vector_class Tuint.

Lemma stock_score_vector_mutable_index_in_tu :
  stock_decision_tu.(symbols) !! stock_score_vector_mutable_index_name =
    Some (Omethod stock_score_vector_mutable_index_ast).
Proof. vm_compute. reflexivity. Qed.

Lemma stock_score_vector_size_in_tu :
  stock_decision_tu.(symbols) !! stock_score_vector_size_name = Some (Omethod stock_score_vector_size_ast).
Proof. vm_compute. reflexivity. Qed.

Definition stock_score_vector_back_name : obj_name :=
  Nscoped stock_score_vector_class (Nfunction function_qualifiers.N "back" []).
Definition stock_score_vector_last :=
  Ebinop Bsub (indexed_buffer_read_on false stock_score_vector_class Tuint "__end_")
    (Eint 1 Tint) (Tptr Tuint).
Definition stock_score_vector_back_ast : Method :=
  Build_Method (Tref Tuint) stock_score_vector_class QM [] CC_C Ar_Definite exception_spec.NoThrow
    (Some (UserDefined (Sseq [release_assert; Sreturn (Some (Ederef stock_score_vector_last Tuint))]))).

Lemma stock_score_vector_back_in_tu :
  stock_decision_tu.(symbols) !! stock_score_vector_back_name = Some (Omethod stock_score_vector_back_ast).
Proof. vm_compute. reflexivity. Qed.

Local Definition stock_heap_this :=
  Ethis (Tptr (Tconst (Tnamed stock_score_heap_class))).
Local Definition stock_heap_array :=
  Emember true stock_heap_this (field_name.Id "array") false (Tnamed stock_score_vector_class).
Definition stock_libcpp_vector_size_call cls obj :=
  Emember_call false
    (inl (stock_libcpp_vector_size_name cls, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tulong [])))
    obj [].
Local Definition stock_score_vector_size_call := stock_libcpp_vector_size_call stock_score_vector_class.
Definition stock_score_heap_size_name : obj_name :=
  Nscoped stock_score_heap_class (Nfunction function_qualifiers.Nc "size" []).
Definition stock_score_heap_size_ast : Method :=
  Build_Method Tulong stock_score_heap_class QC [] CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq [Sreturn (Some (stock_score_vector_size_call stock_heap_array))]))).

Lemma stock_score_heap_size_in_tu :
  stock_decision_tu.(symbols) !! stock_score_heap_size_name = Some (Omethod stock_score_heap_size_ast).
Proof. vm_compute. reflexivity. Qed.

Local Definition stock_heap_zero := Ecast (Cintegral Tulong) (Eint 0 Tint).
Local Definition stock_score_vector_index_type :=
  Tfunction (@FunctionType type CC_C Ar_Definite stock_score_readonly_ref [Tulong]).
Local Definition stock_heap_root :=
  Eoperator_call OOSubscript
    (operator_impl.MFunc stock_score_vector_index_name Direct stock_score_vector_index_type)
    [stock_heap_array; stock_heap_zero].
Definition stock_score_heap_front_ast : Method :=
  Build_Method Tuint stock_score_heap_class QC [] CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq [release_assert; Sreturn (Some (Ecast Cl2r stock_heap_root))]))).

Lemma stock_score_vector_index_in_tu :
  stock_decision_tu.(symbols) !! stock_score_vector_index_name = Some (Omethod stock_score_vector_index_ast).
Proof. vm_compute. reflexivity. Qed.

Lemma stock_score_heap_front_in_tu :
  stock_decision_tu.(symbols) !! stock_score_heap_front_name = Some (Omethod stock_score_heap_front_ast).
Proof. vm_compute. reflexivity. Qed.

Local Definition stock_score_selector_this := Ethis (Tptr (Tnamed stock_internal_class)).
Local Definition stock_score_selector_heap :=
  Emember true stock_score_selector_this (field_name.Id "scores") false (Tnamed stock_score_heap_class).
Local Definition stock_score_selector_front :=
  Emember_call false
    (inl (stock_score_heap_front_name, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tuint [])))
    (Ecast (Cnoop (Tref (Tconst (Tnamed stock_score_heap_class)))) stock_score_selector_heap) [].
Definition stock_score_selector_root := Ecast (Cintegral Tint) stock_score_selector_front.
Local Definition stock_score_heap_pop_name : obj_name :=
  Nscoped stock_score_heap_class (Nfunction function_qualifiers.N "pop_front" []).
Definition stock_score_selector_peek :=
  Sexpr (Eassign (Evar "res" Tint) stock_score_selector_root Tint).
Definition stock_score_selector_break :=
  Sif None None (Eunop Unot stock_selector_test Tbool) Sbreak Sskip.
Definition stock_score_selector_ast : Method :=
  Build_Method Tint stock_internal_class QM [] CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq
      [Sdecl [Dvar "res" Tint (Some (Eint 0 Tint))];
       Sfor None None None None
         (Sseq
           [stock_score_selector_peek; stock_score_selector_break;
            Sexpr (Eexplicit_cast cast_style.c Tvoid (Ecast C2void
              (Emember_call false
                (inl (stock_score_heap_pop_name, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tuint [])))
                stock_score_selector_heap [])))]);
       Sdo (Sseq []) (Ecast Cint2bool (Eint 0 Tint));
       Sreturn (Some (Ecast Cl2r (Evar "res" Tint)))]))).

Lemma stock_score_selector_in_tu :
  stock_decision_tu.(symbols) !! "CaDiCaL::Internal::next_decision_variable_with_best_score()"%cpp_name =
  Some (Omethod stock_score_selector_ast).
Proof. vm_compute. reflexivity. Qed.

Local Definition stock_heap_mutable_this := Ethis (Tptr (Tnamed stock_score_heap_class)).
Local Definition stock_heap_positions :=
  Emember true stock_heap_mutable_this (field_name.Id "pos") false (Tnamed stock_score_vector_class).
Local Definition stock_heap_positions_const :=
  Ecast (Cnoop (Tref (Tconst (Tnamed stock_score_vector_class)))) stock_heap_positions.
Local Definition stock_heap_uint_local arg := Ecast Cl2r (Evar arg Tuint).
Local Definition stock_heap_uint_index arg := Ecast (Cintegral Tulong) (stock_heap_uint_local arg).
Local Definition stock_heap_position_bound :=
  Ebinop Bge (stock_heap_uint_index "e") (stock_score_vector_size_call stock_heap_positions_const) Tbool.
Local Definition stock_heap_position_resize :=
  Sexpr (Emember_call false
    (inl (Nscoped stock_score_vector_class
      (Nfunction function_qualifiers.N "resize" [Tulong; stock_score_readonly_ref]),
      Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tulong; stock_score_readonly_ref])))
    stock_heap_positions
    [Ebinop Badd (Ecast (Cintegral Tulong) (Eint 1 Tint))
       (Eexplicit_cast cast_style.c Tulong (Ecast (Cnoop Tulong) (stock_heap_uint_index "e"))) Tulong;
     Eglobal "CaDiCaL::invalid_heap_position"%cpp_name (Tconst Tuint)]).
Local Definition stock_heap_position_guard :=
  Sif None None stock_heap_position_bound stock_heap_position_resize Sskip.
Local Definition stock_score_mutable_index_type :=
  Tfunction (@FunctionType type CC_C Ar_Definite (Tref Tuint) [Tulong]).
Local Definition stock_heap_position_slot :=
  Eoperator_call OOSubscript
    (operator_impl.MFunc stock_score_vector_mutable_index_name Direct stock_score_mutable_index_type)
    [stock_heap_positions; stock_heap_uint_index "e"].
Local Definition stock_heap_position_decl :=
  Sdecl [Dvar "res" (Tref Tuint) (Some stock_heap_position_slot)].
Definition stock_score_heap_index_name : obj_name :=
  Nscoped stock_score_heap_class (Nfunction function_qualifiers.N "index" [Tuint]).
Definition stock_score_heap_index_call arg :=
  Emember_call true
    (inl (stock_score_heap_index_name, Direct,
      Tfunction (@FunctionType type CC_C Ar_Definite (Tref Tuint) [Tuint])))
    stock_heap_mutable_this [stock_heap_uint_local arg].
Definition stock_score_heap_index_ast : Method :=
  Build_Method (Tref Tuint) stock_score_heap_class QM [("e", Tuint)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow (Some (UserDefined (Sseq
      [stock_heap_position_guard; stock_heap_position_decl; release_assert;
       Sreturn (Some (Evar "res" (Tref Tuint)))]))).

Lemma stock_score_heap_index_in_tu :
  stock_decision_tu.(symbols) !! stock_score_heap_index_name = Some (Omethod stock_score_heap_index_ast).
Proof. vm_compute. reflexivity. Qed.

Section ScoreHeap.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_score_vectorR := indexed_bufferR stock_score_vector_class Tuint "__begin_".
  Definition stock_score_array_address (heap : ptr) :=
    heap ,, @o_field σ (Field stock_score_heap_class (field_name.Id "array")).

  (** The const SDK subscript returns a reference into the live backing
      array. It keeps the vector header and caller's argument intact. *)
  Theorem wp_stock_score_vector_index (vec buffer pi : ptr) qs qf qi index (Q : ptr -> epred) :
    vec |-> stock_score_vectorR qs qf buffer **
    pi |-> primR Tulong qi$m (Vint index) **
    reference_to Tuint (buffer .[ Tuint ! index ]) **
    (Forall rp : ptr, vec |-> stock_score_vectorR qs qf buffer -*
      pi |-> primR Tulong qi$m (Vint index) -*
      rp |-> primR (Tref Tuint) 1$m (Vref (buffer .[ Tuint ! index ])) -* Q rp)
    |-- wp_method stock_decision_tu stock_score_vector_index_ast [vec; pi] Q.
  Proof.
    iIntros "(Hv & Hi & #Hslot & HQ)".
    iApply wp_method_intro. unfold stock_score_vector_index_ast. cbn. iNext. iApply wp_seq.
    iApply wp_stock_release_assert.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro. cbn [qual_norm].
    unfold stock_score_vector_index_expr.
    iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_cast_noop. iApply wp_glval_lval; [reflexivity|].
    iApply (wp_lval_subscript _ _ _ true Prvalue _ Tuint); [reflexivity|].
    iApply eval2_intro. iSplit.
    - unfold wp_ptr, wp_int.
      iApply (wp_indexed_buffer_read_on stock_decision_tu _ true stock_score_vector_class Tuint "__begin_"
        with "[$Hv Hi HQ]"); [reflexivity|reflexivity|].
      iIntros "Hv". iExists buffer. iSplitR; [done|].
      iApply (wp_unsigned_index_arg with "[$Hi Hv HQ]"); [reflexivity|].
      iIntros "Hi". iExists index. iSplitR; [done|].
      iSplitR; [iExact "Hslot"|].
      iSplitR; [rewrite (reference_to_erase (Tconst Tuint)); iExact "Hslot"|].
      iIntros "Hret".
      iApply (ft_nop_seq _ _ _ (ft_nop_id stock_decision_tu) (ft_nop_id stock_decision_tu)).
      iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
      iModIntro. simpl. iNext. iApply ("HQ" with "Hv Hi Hret").
    - unfold wp_ptr, wp_int.
      iApply (wp_unsigned_index_arg with "[$Hi Hv HQ]"); [reflexivity|].
      iIntros "Hi". iExists index. iSplitR; [done|].
      iApply (wp_indexed_buffer_read_on stock_decision_tu _ true stock_score_vector_class Tuint "__begin_"
        with "[$Hv Hi HQ]"); [reflexivity|reflexivity|].
      iIntros "Hv". iExists buffer. iSplitR; [done|].
      iSplitR; [iExact "Hslot"|].
      iSplitR; [rewrite (reference_to_erase (Tconst Tuint)); iExact "Hslot"|].
      iIntros "Hret".
      iApply (ft_nop_seq _ _ _ (ft_nop_id stock_decision_tu) (ft_nop_id stock_decision_tu)).
      iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
      iModIntro. simpl. iNext. iApply ("HQ" with "Hv Hi Hret").
  Qed.

  Definition wp_stock_score_vector_mutable_index (vec buffer pi : ptr) qs qf qi index Q :=
    wp_indexed_buffer_method stock_decision_tu stock_score_vector_class Tuint "__begin_" "__n"
      exception_spec.NoThrow vec buffer pi qs qf qi index Q eq_refl.

  Definition stock_score_vector_extentR (vec buffer : ptr) qs qbegin qend count : mpred :=
    (vec |-> stock_score_vectorR qs qbegin buffer **
     vec ,, @o_field σ (Field stock_score_vector_class (field_name.Id "__end_")) |->
       primR (Tptr Tuint) qend$m (Vptr (buffer .[ Tuint ! count ])))%I.

  Definition stock_libcpp_vector_extentR cls elem (vec buffer : ptr) qs qbegin qend count : mpred :=
    (vec |-> indexed_bufferR cls elem "__begin_" qs qbegin buffer **
     vec ,, @o_field σ (Field cls (field_name.Id "__end_")) |->
       primR (Tptr elem) qend$m (Vptr (buffer .[ elem ! count ])))%I.

  Lemma wp_stock_vector_endpoint_in tu cls elem ρ (vec p : ptr) qs q is_const field K :
    erase_qualifiers elem = elem -> _this ρ = vec ->
    let S := (vec |-> structR cls qs$m)%I in
    let F := ((vec ,, @o_field σ (Field cls (field_name.Id field))) |->
      primR (Tptr elem) q$m (Vptr p))%I in
    S ** F ** (S -* F -* K (Vptr p) FreeTemps.id)
    |-- wp_operand tu ρ (indexed_buffer_read_on is_const cls elem field) K.
  Proof.
    intros Helem Hthis. cbn zeta. iIntros "(Hst & Hfield & HK)".
    iApply (wp_indexed_buffer_read_on tu _ is_const cls elem field);
      [exact Helem|exact Hthis|].
    iSplitL "Hst Hfield"; [unfold indexed_bufferR; rewrite _at_sep _at_offsetR; iFrame|].
    iIntros "Hvec". iEval (unfold indexed_bufferR; rewrite _at_sep _at_offsetR) in "Hvec".
    iDestruct "Hvec" as "[Hst Hfield]". iApply ("HK" with "Hst Hfield").
  Qed.

  Lemma stock_libcpp_vector_extent_sub_in tu elem (buffer : ptr) count :
    erase_qualifiers elem = elem -> is_Some (size_of σ elem) -> has_type_prop (Vint count) Tlong ->
    let p := buffer .[ elem ! count ] in
    has_type (Vptr p) (Tptr elem) ** has_type (Vptr buffer) (Tptr elem)
    |-- eval_binop tu Bsub (Tptr elem) (Tptr elem) Tlong
      (Vptr p) (Vptr buffer) (Vint count).
  Proof.
    intros Helem Hsize Hcount. cbn zeta. iIntros "[#Hend #Hbegin]". iRight.
    assert (Hsub : count - 0 = count) by lia.
    replace (Vint count) with (Vint (count - 0)) by now rewrite Hsub.
    iApply (eval_ptr_ptr_sub tu int_rank.Ilong
      (buffer .[ elem ! count ]) buffer count 0 buffer elem);
      [exact Hsize|now rewrite Helem|rewrite Helem; symmetry; exact (offset_ptr_sub_0 buffer elem Hsize)|
       now rewrite Hsub|].
    iFrame "#".
  Qed.

  Lemma wp_stock_vector_extent_in tu is_const cls elem ρ (vec buffer : ptr) qs qbegin qend count K :
    erase_qualifiers elem = elem -> _this ρ = vec -> is_Some (size_of σ elem) -> has_type_prop (Vint count) Tlong ->
    stock_libcpp_vector_extentR cls elem vec buffer qs qbegin qend count **
    (stock_libcpp_vector_extentR cls elem vec buffer qs qbegin qend count -*
      K (Vint count) (FreeTemps.id >*> FreeTemps.id)%free)
    |-- wp_operand tu ρ (stock_vector_extent is_const cls elem) K.
  Proof.
    intros Helem Hthis Hsize Hcount.
    assert (Htype : forall id : ident, drop_qualifiers (type_of (indexed_buffer_read_on is_const cls elem id)) =
      Tptr elem) by (destruct is_const; reflexivity).
    iIntros "[[Hvec Hend] HK]".
    iEval (unfold indexed_bufferR; rewrite _at_sep _at_offsetR) in "Hvec".
    iDestruct "Hvec" as "[Hst Hbegin]".
    iDestruct (observe (has_type (Vptr buffer) (Tptr elem)) with "Hbegin") as "#Hbp".
    iDestruct (observe (has_type (Vptr (buffer .[ elem ! count ])) (Tptr elem))
      with "Hend") as "#Hep".
    unfold stock_vector_extent. iApply wp_operand_binop; [reflexivity|].
    iApply eval2_intro. iSplit.
    - iApply (wp_stock_vector_endpoint_in tu cls elem _ _ _ _ _ is_const _ _ with "[$Hst $Hend Hbegin HK]"); [exact Helem|exact Hthis|].
      iIntros "Hst Hend".
      iApply (wp_stock_vector_endpoint_in tu cls elem _ _ _ _ _ is_const _ _ with "[$Hst $Hbegin Hend HK]"); [exact Helem|exact Hthis|].
      iIntros "Hst Hbegin". iExists (Vint count). iSplitR.
      + rewrite !Htype. iSplitR; [iApply (stock_libcpp_vector_extent_sub_in tu elem _ _ with "[$Hep $Hbp]"); assumption|done].
      + iApply ("HK" with "[Hst Hbegin Hend]").
        unfold stock_libcpp_vector_extentR, indexed_bufferR.
        rewrite _at_sep _at_offsetR. iFrame.
    - iApply (wp_stock_vector_endpoint_in tu cls elem _ _ _ _ _ is_const _ _ with "[$Hst $Hbegin Hend HK]"); [exact Helem|exact Hthis|].
      iIntros "Hst Hbegin".
      iApply (wp_stock_vector_endpoint_in tu cls elem _ _ _ _ _ is_const _ _ with "[$Hst $Hend Hbegin HK]"); [exact Helem|exact Hthis|].
      iIntros "Hst Hend". iExists (Vint count). iSplitR.
      + rewrite !Htype. iSplitR; [iApply (stock_libcpp_vector_extent_sub_in tu elem _ _ with "[$Hep $Hbp]"); assumption|done].
      + iApply ("HK" with "[Hst Hbegin Hend]").
        unfold stock_libcpp_vector_extentR, indexed_bufferR.
        rewrite _at_sep _at_offsetR. iFrame.
  Qed.

  (** libc++ computes the vector's count directly from its existing
      begin and end pointers. The contract also allows a zero count. *)
  Theorem wp_stock_libcpp_vector_size_in tu cls elem (vec buffer : ptr) qs qbegin qend count (Q : ptr -> epred) :
    erase_qualifiers elem = elem -> is_Some (size_of σ elem) -> 0 <= count <= 9223372036854775807 ->
    stock_libcpp_vector_extentR cls elem vec buffer qs qbegin qend count **
    (Forall rp : ptr, stock_libcpp_vector_extentR cls elem vec buffer qs qbegin qend count -*
      rp |-> primR Tulong 1$m (Vint count) -* Q rp)
    |-- wp_method tu (stock_libcpp_vector_size_ast cls elem) [vec] Q.
  Proof.
    intros Helem Hsize Hcount. iIntros "[Hvec HQ]".
    assert (Hlong : has_type_prop (Vint count) Tlong).
    { rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia. }
    iApply wp_method_intro. unfold stock_libcpp_vector_size_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    unfold stock_vector_size. iApply wp_operand_explicit_cast. iApply wp_operand_cast_noop.
    iApply wp_operand_cast_integral.
    iApply (wp_stock_vector_extent_in tu true cls elem _ _ _ _ _ _ _ _ with "[$Hvec HQ]"); [exact Helem|reflexivity|exact Hsize|exact Hlong|].
    iIntros "Hvec".
    iExists (Vint count). iSplitR.
    - iPureIntro. unfold conv_int. split; [exact Hlong|].
      cbn [representation_type]. unfold to_unsigned.
      f_equal. symmetry. apply Z.mod_small. cbn. lia.
    - iSplitR.
      { rewrite has_type_nonptr //. iPureIntro.
        rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia. }
      iIntros "Hret". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hret".
      iApply (ft_nop_seq _ _ _ (ft_nop_id tu) (ft_nop_id tu)).
      iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
      iModIntro. simpl. iNext. iApply ("HQ" with "Hvec Hret").
  Qed.

  Lemma wp_stock_vector_extent is_const cls elem ρ (vec buffer : ptr) qs qbegin qend count K :
    erase_qualifiers elem = elem -> _this ρ = vec -> is_Some (size_of σ elem) -> has_type_prop (Vint count) Tlong ->
    stock_libcpp_vector_extentR cls elem vec buffer qs qbegin qend count **
    (stock_libcpp_vector_extentR cls elem vec buffer qs qbegin qend count -*
      K (Vint count) (FreeTemps.id >*> FreeTemps.id)%free)
    |-- wp_operand stock_decision_tu ρ (stock_vector_extent is_const cls elem) K.
  Proof. apply wp_stock_vector_extent_in. Qed.

  Lemma wp_stock_vector_endpoint cls elem ρ (vec p : ptr) qs q is_const field K :
    erase_qualifiers elem = elem -> _this ρ = vec ->
    let S := (vec |-> structR cls qs$m)%I in
    let F := ((vec ,, @o_field σ (Field cls (field_name.Id field))) |->
      primR (Tptr elem) q$m (Vptr p))%I in
    S ** F ** (S -* F -* K (Vptr p) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ (indexed_buffer_read_on is_const cls elem field) K.
  Proof. apply wp_stock_vector_endpoint_in. Qed.

  Lemma stock_libcpp_vector_extent_sub elem (buffer : ptr) count :
    erase_qualifiers elem = elem -> is_Some (size_of σ elem) -> has_type_prop (Vint count) Tlong ->
    let p := buffer .[ elem ! count ] in
    has_type (Vptr p) (Tptr elem) ** has_type (Vptr buffer) (Tptr elem)
    |-- eval_binop stock_decision_tu Bsub (Tptr elem) (Tptr elem) Tlong
      (Vptr p) (Vptr buffer) (Vint count).
  Proof. apply stock_libcpp_vector_extent_sub_in. Qed.

  Theorem wp_stock_libcpp_vector_size cls elem (vec buffer : ptr) qs qbegin qend count (Q : ptr -> epred) :
    erase_qualifiers elem = elem -> is_Some (size_of σ elem) -> 0 <= count <= 9223372036854775807 ->
    stock_libcpp_vector_extentR cls elem vec buffer qs qbegin qend count **
    (Forall rp : ptr, stock_libcpp_vector_extentR cls elem vec buffer qs qbegin qend count -*
      rp |-> primR Tulong 1$m (Vint count) -* Q rp)
    |-- wp_method stock_decision_tu (stock_libcpp_vector_size_ast cls elem) [vec] Q.
  Proof. apply wp_stock_libcpp_vector_size_in. Qed.

  Definition wp_stock_score_vector_endpoint ρ vec p qs q is_const field K :=
    wp_stock_vector_endpoint stock_score_vector_class Tuint ρ vec p qs q is_const field K eq_refl.
  Definition stock_vector_extent_sub buffer count := stock_libcpp_vector_extent_sub Tuint buffer count eq_refl.
  Theorem wp_stock_score_vector_size (vec buffer : ptr) qs qb qe count (Q : ptr -> epred) :
    is_Some (size_of σ Tuint) -> 0 <= count <= 9223372036854775807 ->
    stock_score_vector_extentR vec buffer qs qb qe count **
    (Forall rp : ptr, stock_score_vector_extentR vec buffer qs qb qe count -*
      rp |-> primR Tulong 1$m (Vint count) -* Q rp)
    |-- wp_method stock_decision_tu stock_score_vector_size_ast [vec] Q.
  Proof. apply wp_stock_libcpp_vector_size; reflexivity. Qed.

  Lemma stock_vector_last_eval (buffer : ptr) index :
    is_Some (size_of σ Tuint) ->
    has_type (Vptr (buffer .[ Tuint ! (index + 1) ])) (Tptr Tuint) **
    reference_to Tuint (buffer .[ Tuint ! index ])
    |-- eval_binop stock_decision_tu Bsub (Tptr Tuint) Tint (Tptr Tuint)
      (Vptr (buffer .[ Tuint ! (index + 1) ])) (Vint 1) (Vptr (buffer .[ Tuint ! index ])).
  Proof.
    intros Hsize. iIntros "[#Hend #Hlast]". iRight.
    iApply (eval_ptr_int_sub stock_decision_tu int_rank.Iint Signed
      (buffer .[ Tuint ! (index + 1) ]) (buffer .[ Tuint ! index ]) 1 Tuint);
      [exact Hsize| |].
    { change (buffer .[ Tuint ! index ] =
        (buffer .[ Tuint ! (index + 1) ]) .[ Tuint ! (-1) ]).
      assert (Hoffset : index + 1 + (-1) = index) by lia.
      rewrite o_sub_sub Hoffset. reflexivity. }
    iDestruct (observe (valid_ptr (buffer .[ Tuint ! index ])) with "Hlast") as "#Hvalid".
    iFrame "Hend Hvalid".
    rewrite (has_type_nonptr (Vint 1) Tint) //. iPureIntro. apply int_bound_has_type, int_bound_1.
  Qed.

  Lemma wp_stock_score_vector_last ρ (vec buffer : ptr) qs qb qe index K :
    _this ρ = vec -> is_Some (size_of σ Tuint) ->
    let H := stock_score_vector_extentR vec buffer qs qb qe (index + 1) in
    let last := buffer .[ Tuint ! index ] in
    H ** reference_to Tuint last ** (H -* K (Vptr last) (FreeTemps.id >*> FreeTemps.id)%free)
    |-- wp_operand stock_decision_tu ρ stock_score_vector_last K.
  Proof.
    intros Hthis Hsize. cbn zeta.
    iIntros "([Hvec Hend] & #Hlast & HK)".
    iEval (unfold stock_score_vectorR, indexed_bufferR; rewrite _at_sep _at_offsetR) in "Hvec".
    iDestruct "Hvec" as "[Hst Hbegin]".
    iDestruct (observe (has_type (Vptr (buffer .[ Tuint ! (index + 1) ])) (Tptr Tuint))
      with "Hend") as "#Hep".
    unfold stock_score_vector_last. iApply wp_operand_binop; [reflexivity|].
    iApply eval2_intro. iSplit.
    - iApply (wp_stock_score_vector_endpoint with "[$Hst $Hend Hbegin HK]"); [exact Hthis|].
      iIntros "Hst Hend". iApply (wp_op_int _ _ 1); [exact int_bound_1|].
      iExists (Vptr (buffer .[ Tuint ! index ])). iSplitR.
      + iSplitR; [iApply (stock_vector_last_eval with "[$Hep $Hlast]"); exact Hsize|done].
      + iApply ("HK" with "[Hst Hbegin Hend]").
        unfold stock_score_vector_extentR, stock_score_vectorR, indexed_bufferR.
        rewrite _at_sep _at_offsetR. iFrame.
    - iApply (wp_op_int _ _ 1); [exact int_bound_1|].
      iApply (wp_stock_score_vector_endpoint with "[$Hst $Hend Hbegin HK]"); [exact Hthis|].
      iIntros "Hst Hend". iExists (Vptr (buffer .[ Tuint ! index ])). iSplitR.
      + iSplitR; [iApply (stock_vector_last_eval with "[$Hep $Hlast]"); exact Hsize|done].
      + iApply ("HK" with "[Hst Hbegin Hend]").
        unfold stock_score_vector_extentR, stock_score_vectorR, indexed_bufferR.
        rewrite _at_sep _at_offsetR. iFrame.
  Qed.

  (** The stock mutable back accessor returns the last live heap slot. *)
  Theorem wp_stock_score_vector_back (vec buffer : ptr) qs qb qe index (Q : ptr -> epred) :
    is_Some (size_of σ Tuint) ->
    let H := stock_score_vector_extentR vec buffer qs qb qe (index + 1) in
    let last := buffer .[ Tuint ! index ] in
    H ** reference_to Tuint last **
    (Forall rp : ptr, H -* rp |-> primR (Tref Tuint) 1$m (Vref last) -* Q rp)
    |-- wp_method stock_decision_tu stock_score_vector_back_ast [vec] Q.
  Proof.
    intros Hsize. cbn zeta. iIntros "(Hvec & #Hlast & HQ)".
    iApply wp_method_intro. unfold stock_score_vector_back_ast. cbn. iNext. iApply wp_seq.
    iApply wp_stock_release_assert.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro. cbn [qual_norm].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_deref.
    iApply (wp_stock_score_vector_last with "[$Hvec $Hlast HQ]"); [reflexivity|exact Hsize|].
    iIntros "Hvec". iSplitR; [iExact "Hlast"|]. iIntros "Hret".
    iApply (ft_nop_seq _ _ _ (ft_nop_id stock_decision_tu) (ft_nop_id stock_decision_tu)).
    iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. simpl. iNext. iApply ("HQ" with "Hvec Hret").
  Qed.

  Lemma wp_stock_libcpp_vector_size_call_from tu
      (Hversion : language_version tu = lang_version.Cpp17)
      cls elem ρ obj (vec buffer : ptr) qs qb qe count (P : mpred) K :
    arrow_aggregate_type false (decltype_of_expr obj) = Some (Lvalue, QC, cls) ->
    stock_decision_tu.(symbols) !! stock_libcpp_vector_size_name cls =
      Some (Omethod (stock_libcpp_vector_size_ast cls elem)) ->
    erase_qualifiers elem = elem ->
    is_Some (size_of σ elem) -> 0 <= count <= 9223372036854775807 ->
    let V := stock_libcpp_vector_extentR cls elem vec buffer qs qb qe count in
    (forall K_o, P ** V ** (P -* V -* K_o vec FreeTemps.id)
      |-- read_arrow tu ρ false obj K_o) ->
    denoteModule stock_decision_tu ** P ** V **
    (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* P -* V -* K (Vint count) ft)
    |-- wp_operand tu ρ (stock_libcpp_vector_size_call cls obj) K.
  Proof.
    intros Hshape Hsym Helem Hsize Hcount. cbn zeta. intros Hobj.
    iIntros "(#Hmod & HP & Hvec & HK)".
    unfold stock_libcpp_vector_size_call. iApply wp_operand_member_call; [exact Hshape|].
    unfold wp_mcall.
    rewrite Hversion. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply (Hobj with "[$HP $Hvec HK]"). iIntros "HP Hvec".
    unfold dispatch. iNext. unfold wp_mfptr.
    iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iDestruct (denoteModule_denoteSymbol _ _ _ Hsym with "Hmod") as "#Hmethod".
    iEval (unfold denoteSymbol; cbn; rewrite _at_as_Rep) in "Hmethod".
    iDestruct (method_at_ok stock_decision_tu Hmodel (stock_libcpp_vector_size_ast cls elem)
      (_global (stock_libcpp_vector_size_name cls)) with "Hmethod") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_libcpp_vector_size cls elem vec buffer qs qb qe count with "[$Hvec HP HK]");
      [exact Helem|exact Hsize|exact Hcount|].
    iIntros (rp) "Hvec Hret". iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists (Vint count). iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hret".
    iSplitL "Hret"; [iExact "Hret"|].
    iApply ("HK" with "[] HP Hvec").
    iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Definition wp_stock_libcpp_vector_size_call :=
    wp_stock_libcpp_vector_size_call_from stock_decision_tu eq_refl.

  Local Lemma wp_stock_score_vector_size_call ρ obj (vec buffer : ptr) qs qb qe count (P : mpred) K :
    arrow_aggregate_type false (decltype_of_expr obj) = Some (Lvalue, QC, stock_score_vector_class) ->
    is_Some (size_of σ Tuint) -> 0 <= count <= 9223372036854775807 ->
    let V := stock_score_vector_extentR vec buffer qs qb qe count in
    (forall K_o, P ** V ** (P -* V -* K_o vec FreeTemps.id)
      |-- read_arrow stock_decision_tu ρ false obj K_o) ->
    denoteModule stock_decision_tu ** P ** V **
    (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* P -* V -* K (Vint count) ft)
    |-- wp_operand stock_decision_tu ρ (stock_score_vector_size_call obj) K.
  Proof.
    intros Hshape. apply wp_stock_libcpp_vector_size_call;
      [exact Hshape|exact stock_score_vector_size_in_tu|reflexivity].
  Qed.

  Theorem wp_stock_score_heap_size (heap buffer : ptr) qh qs qb qe count (Q : ptr -> epred) :
    is_Some (size_of σ Tuint) -> 0 <= count <= 9223372036854775807 ->
    let H := (heap |-> structR stock_score_heap_class qh$m)%I in
    let V := stock_score_vector_extentR (stock_score_array_address heap) buffer qs qb qe count in
    denoteModule stock_decision_tu ** H ** V **
    (Forall rp : ptr, H -* V -* rp |-> primR Tulong 1$m (Vint count) -* Q rp)
    |-- wp_method stock_decision_tu stock_score_heap_size_ast [heap] Q.
  Proof.
    intros Hsize Hcount. cbn zeta. iIntros "(#Hmod & Hheap & Hvec & HQ)".
    iApply wp_method_intro. unfold stock_score_heap_size_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_score_vector_size_call _ stock_heap_array (stock_score_array_address heap)
      buffer qs qb qe count (heap |-> structR stock_score_heap_class qh$m)%I
      with "[$Hmod $Hheap $Hvec HQ]"); [reflexivity|exact Hsize|exact Hcount| |].
    - intros K_o. iIntros "(Hheap & Hvec & HK)".
      cbn [read_arrow]. iApply wp_glval_lval; [reflexivity|].
      unfold stock_heap_array. iApply wp_lval_member; [reflexivity|].
      iApply (wp_this_read_arrow stock_decision_tu _ stock_score_heap_class heap qh true
        with "[$Hheap Hvec HK]"); [reflexivity|].
      iIntros "Hheap". cbn [read_decl erase_qualifiers].
      iEval (unfold stock_score_vector_extentR, stock_score_vectorR, indexed_bufferR; rewrite !_at_sep)
        in "Hvec".
      iDestruct "Hvec" as "([Hvec Hbegin] & Hend)".
      iDestruct (structR_reference_to with "Hvec") as "#Href".
      iSplitR; [iExact "Href"|].
      iApply ("HK" with "Hheap [Hvec Hbegin Hend]").
      unfold stock_score_vector_extentR, stock_score_vectorR, indexed_bufferR. rewrite !_at_sep. iFrame.
    - iIntros (ft Hft) "Hheap Hvec Hret".
      iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hret".
      iApply Hft. iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
      iModIntro. simpl. iNext. iApply ("HQ" with "Hheap Hvec Hret").
  Qed.

  Definition stock_score_heap_rootR (heap buffer : ptr) qh qs qf qcell root : mpred :=
    (heap |-> structR stock_score_heap_class qh$m **
     stock_score_array_address heap |-> stock_score_vectorR qs qf buffer **
     buffer .[ Tuint ! 0 ] |-> primR Tuint qcell$m (Vint root))%I.

  Local Lemma wp_stock_heap_zero ρ K :
    K (Vint 0) FreeTemps.id |-- wp_operand stock_decision_tu ρ stock_heap_zero K.
  Proof.
    iIntros "HK". unfold stock_heap_zero.
    iApply wp_operand_cast_integral.
    iApply (wp_op_int _ _ 0); [exact int_bound_0|].
    iExists (Vint 0). iSplitR; [|iExact "HK"].
    iPureIntro. unfold conv_int. split; [apply int_bound_has_type, int_bound_0|reflexivity].
  Qed.

  Local Lemma wp_stock_score_heap_root ρ (heap buffer : ptr) qh qs qf qcell root K :
    _this ρ = heap ->
    denoteModule stock_decision_tu ** stock_score_heap_rootR heap buffer qh qs qf qcell root **
    (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -*
      stock_score_heap_rootR heap buffer qh qs qf qcell root -* K (Vint root) ft)
    |-- wp_operand stock_decision_tu ρ (Ecast Cl2r stock_heap_root) K.
  Proof.
    intros Hthis. iIntros "(#Hmod & (Hheap & Hvec & Hcell) & HK)".
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    unfold stock_heap_root. iApply wp_lval_operator_call.
    unfold wp_operator_call.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_mcall. iIntros "_".
    cbn [stock_score_vector_index_type]. unfold wp_args. cbn.
    unfold WPE.Mseq. cbn [read_arrow]. iApply wp_glval_lval; [reflexivity|].
    unfold stock_heap_array. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_score_heap_class heap qh true
      with "[$Hheap Hvec Hcell HK]"); [exact Hthis|].
    iIntros "Hheap". cbn [read_decl erase_qualifiers].
    iEval (unfold stock_score_vectorR, indexed_bufferR; rewrite _at_sep) in "Hvec".
    iDestruct "Hvec" as "[Hvecstruct Hbegin]".
    iDestruct (structR_reference_to with "Hvecstruct") as "#Hvecref".
    iAssert ((stock_score_array_address heap) |-> stock_score_vectorR qs qf buffer)%I
      with "[Hvecstruct Hbegin]" as "Hvec".
    { unfold stock_score_vectorR, indexed_bufferR. rewrite _at_sep. iFrame. }
    iSplitR; [iExact "Hvecref"|].
    iIntros (pre post argument Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst; simpl.
    iIntros (pa). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply wp_stock_heap_zero. iIntros "Harg".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
    unfold dispatch. iNext. unfold wp_mfptr.
    iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_score_vector_index_in_tu
      with "Hmod") as "#Hmethod".
    iEval (unfold denoteSymbol; cbn; rewrite _at_as_Rep) in "Hmethod".
    iDestruct (method_at_ok stock_decision_tu Hmodel stock_score_vector_index_ast
      (_global stock_score_vector_index_name) with "Hmethod") as "Hcall".
    iApply "Hcall".
    iDestruct (observe (reference_to Tuint (buffer .[ Tuint ! 0 ])) with "Hcell") as "#Hslot".
    iApply (wp_stock_score_vector_index with "[$Hvec $Harg $Hslot Hheap Hcell HK]").
    iIntros (rp) "Hvec Harg Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_decision_tu
        (zip_with (fun '(ty, _) p => (ty, p)) [(Tulong, stock_heap_zero)] [pa])) =
      (FreeTemps.delete None Tulong pa >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    rewrite destroy_val_unfold /=. iApply anyR_wp_destroy_prim_val; [done|].
    iEval (rewrite primR_anyR) in "Harg". iSplitL "Harg"; [iExact "Harg"|].
    iApply interp_intro_id.
    iExists (buffer .[ Tuint ! 0 ]). iFrame "Hret".
    iExists (Vint root). iSplit.
    - iExists (cQp.mk false qcell). iFrame "Hcell".
    - iApply ("HK" with "[] [Hheap Hvec Hcell]").
      + iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
      + unfold stock_score_heap_rootR. iFrame.
  Qed.

  (** The score selector's heap peek uses one load from the root of the
      stock contiguous array and preserves the heap's representation. *)
  Theorem wp_stock_score_heap_front (heap buffer : ptr) qh qs qf qcell root (Q : ptr -> epred) :
    denoteModule stock_decision_tu ** stock_score_heap_rootR heap buffer qh qs qf qcell root **
    (Forall rp : ptr, stock_score_heap_rootR heap buffer qh qs qf qcell root -*
      rp |-> primR Tuint 1$m (Vint root) -* Q rp)
    |-- wp_method stock_decision_tu stock_score_heap_front_ast [heap] Q.
  Proof.
    iIntros "(#Hmod & Hheap & HQ)".
    iApply wp_method_intro. unfold stock_score_heap_front_ast. cbn. iNext. iApply wp_seq.
    iApply wp_stock_release_assert.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_score_heap_root with "[$Hmod $Hheap HQ]"); [reflexivity|].
    iIntros (ft Hft) "Hheap Hret".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hret".
    iApply Hft. iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
    iModIntro. simpl. iNext. iApply ("HQ" with "Hheap Hret").
  Qed.

  Definition stock_scores_address (this : ptr) :=
    this ,, @o_field σ (Field stock_internal_class (field_name.Id "scores")).

  (** The selector obtains the same index through the stock heap method
      and its integral cast, before it tests the assignment byte. *)
  Lemma wp_stock_score_selector_root ρ (this buffer : ptr) qo qh qs qf qc root K :
    _this ρ = this -> 0 <= root <= 2147483647 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let H := stock_score_heap_rootR (stock_scores_address this) buffer qh qs qf qc root in
    denoteModule stock_decision_tu ** O ** H **
    (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* O -* H -* K (Vint root) ft)
    |-- wp_operand stock_decision_tu ρ stock_score_selector_root K.
  Proof.
    intros Hthis Hbound. cbn zeta. iIntros "(#Hmod & Hobj & Hheap & HK)".
    unfold stock_score_selector_root. iApply wp_operand_cast_integral.
    unfold stock_score_selector_front. iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn.
    unfold WPE.Mseq. cbn [read_arrow]. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_cast_noop. iApply wp_glval_lval; [reflexivity|].
    unfold stock_score_selector_heap. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_internal_class this qo false
      with "[$Hobj Hheap HK]"); [exact Hthis|].
    iIntros "Hobj". cbn [read_decl erase_qualifiers].
    iDestruct "Hheap" as "(Hheap & Hvec & Hcell)".
    iDestruct (structR_reference_to with "Hheap") as "#Hhref".
    iSplitR; [iExact "Hhref"|].
    iSplitR; [rewrite (reference_to_erase (Tconst (Tnamed stock_score_heap_class))); iExact "Hhref"|].
    unfold dispatch. iNext. unfold wp_mfptr.
    iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_score_heap_front_in_tu with "Hmod") as "#Hfront".
    iEval (unfold denoteSymbol; cbn; rewrite _at_as_Rep) in "Hfront".
    iDestruct (method_at_ok stock_decision_tu Hmodel stock_score_heap_front_ast
      (_global stock_score_heap_front_name) with "Hfront") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_score_heap_front with "[$Hmod Hheap Hvec Hcell Hobj HK]").
    iSplitL "Hheap Hvec Hcell"; [unfold stock_score_heap_rootR; iFrame|].
    iIntros (rp) "Hheap Hret".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists (Vint root).
    iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hret".
    iSplitL "Hret"; [iExact "Hret"|].
    iExists (Vint root). iSplitR.
    { iPureIntro. unfold conv_int. split.
      - rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia.
      - split; [apply int_bound_has_type; unfold int_bound; lia|reflexivity]. }
    iApply ("HK" with "[] Hobj Hheap").
    iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  (** One selector iteration before a possible pop. If the heap root is
      unassigned the loop breaks. Otherwise it reaches the pop with the
      same heap and assignment byte. *)
  Theorem wp_stock_score_selector_peek ρ (this pc buffer values : ptr)
      qo qh qs qf qc qv qa old root value ss (K : Kpred) :
    _this ρ = this -> _local ρ "res" = pc -> 0 <= root <= 2147483647 ->
    let V := (this |-> indexed_bufferR stock_internal_class Tschar "vals" qo qv values)%I in
    let A := (values .[ Tschar ! root ] |-> primR Tschar qa$m (Vint value))%I in
    let H := stock_score_heap_rootR (stock_scores_address this) buffer qh qs qf qc root in
    let L z := (pc |-> primR Tint 1$m (Vint z))%I in
    denoteModule stock_decision_tu ** denoteModule stock_caller_tu ** V ** A ** H ** L old **
    (V -* A -* H -* L root -*
      (if Z.eqb value 0 then K Break else wp_block stock_decision_tu ρ ss K))
    |-- wp_block stock_decision_tu ρ (stock_score_selector_peek :: stock_score_selector_break :: ss) K.
  Proof.
    intros Hthis Hlocal Hbound. cbn zeta.
    set (V := (this |-> indexed_bufferR stock_internal_class Tschar "vals" qo qv values)%I).
    set (A := (values .[ Tschar ! root ] |-> primR Tschar qa$m (Vint value))%I).
    set (H := stock_score_heap_rootR (stock_scores_address this) buffer qh qs qf qc root).
    set (L := fun z => (pc |-> primR Tint 1$m (Vint z))%I).
    set (Post := (V -* A -* H -* L root -*
      (if Z.eqb value 0 then K Break else wp_block stock_decision_tu ρ ss K))%I).
    set (P := (denoteModule stock_decision_tu ** denoteModule stock_caller_tu ** V ** A ** H ** Post)%I).
    iIntros "(#Hmod & #Hcaller & Hvalues & Hbyte & Hheap & Hres & HK)".
    unfold stock_score_selector_peek.
    iApply (wp_block_assign_local_int stock_decision_tu ρ "res" stock_score_selector_root
      _ K pc old root P P); [reflexivity|exact Hlocal| | |].
    - intros K_e.
      iIntros "(Hres & (#Hmod & #Hcaller & Hvalues & Hbyte & Hheap & HK) & Hk)".
      iEval (unfold V, indexed_bufferR; rewrite _at_sep _at_offsetR) in "Hvalues".
      iDestruct "Hvalues" as "[Hobj Hfield]".
      iApply (wp_stock_score_selector_root with "[$Hmod $Hobj $Hheap Hfield Hres Hbyte HK Hk]");
        [exact Hthis|exact Hbound|].
      iIntros (ft Hft) "Hobj Hheap".
      iApply ("Hk" with "[%] Hres [Hobj Hfield Hbyte Hheap HK]"); [exact Hft|].
      unfold P, V, indexed_bufferR. rewrite _at_sep _at_offsetR. iFrame "#∗".
    - set (R := (denoteModule stock_caller_tu ** V ** A ** H ** L root ** Post)%I).
      iIntros "(Hres & (#Hmod & #Hcaller & Hvalues & Hbyte & Hheap & HK))".
      unfold stock_score_selector_break.
      iApply (wp_block_if stock_decision_tu ρ _ _ _ ss K (Z.eqb value 0) R R).
      + intros K_c.
        iIntros "((#Hcaller & Hvalues & Hbyte & Hheap & Hres & HK) & Hk)".
        iApply wp_operand_unop.
        iApply (wp_stock_selector_test with "[$Hcaller $Hvalues $Hres $Hbyte Hheap HK Hk]");
          [reflexivity|exact Hthis|exact Hlocal|].
        iIntros (ft Hft) "Hvalues Hres Hbyte".
        iExists (Vbool (Z.eqb value 0)). iSplitR.
        { iPureIntro.
          replace (Z.eqb value 0) with (negb (bool_decide (value <> 0))).
          - apply eval_not_bool.
          - destruct (Z.eqb_spec value 0); [rewrite bool_decide_false|rewrite bool_decide_true];
              intuition. }
        iApply ("Hk" with "[%] [Hvalues Hbyte Hheap Hres HK]"); [exact Hft|].
        unfold R. iFrame "#∗".
      + intros Hzero. iIntros "(_ & Hvalues & Hbyte & Hheap & Hres & HK)".
        iApply wp_break. iNext. simpl.
        iEval (unfold Post; rewrite Hzero) in "HK".
        iApply ("HK" with "Hvalues Hbyte Hheap Hres").
      + intros Hnonzero. iApply wp_skip_seq.
        iIntros "(_ & Hvalues & Hbyte & Hheap & Hres & HK)".
        iEval (unfold Post; rewrite Hnonzero) in "HK".
        iApply ("HK" with "Hvalues Hbyte Hheap Hres").
      + unfold R, P. iFrame "#∗".
    - unfold P. iFrame "#∗".
  Qed.

  Definition stock_score_positions_address (heap : ptr) :=
    heap ,, @o_field σ (Field stock_score_heap_class (field_name.Id "pos")).

  Local Lemma wp_stock_heap_uint_local ρ arg (pa : ptr) q v K :
    _local ρ arg = pa ->
    pa |-> primR Tuint q$m (Vint v) **
    (pa |-> primR Tuint q$m (Vint v) -* K (Vint v) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ (stock_heap_uint_local arg) K.
  Proof.
    intros Hlocal. iIntros "[Hv HK]".
    unfold stock_heap_uint_local. iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_var. rewrite Hlocal.
    cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tuint pa) with "Hv") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vint v). iSplit.
    - iExists (cQp.mk false q). iFrame "Hv".
    - iApply ("HK" with "Hv").
  Qed.

  Local Lemma wp_stock_heap_uint_index ρ arg (pa : ptr) q v K :
    _local ρ arg = pa -> 0 <= v <= 4294967295 ->
    pa |-> primR Tuint q$m (Vint v) **
    (pa |-> primR Tuint q$m (Vint v) -* K (Vint v) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ (stock_heap_uint_index arg) K.
  Proof.
    intros Hlocal Hbound. iIntros "[Hv HK]".
    unfold stock_heap_uint_index. iApply wp_operand_cast_integral.
    iApply (wp_stock_heap_uint_local with "[$Hv HK]"); [exact Hlocal|].
    iIntros "Hv". iExists (Vint v). iSplitR.
    - iPureIntro. unfold conv_int. split.
      + rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia.
      + cbn [representation_type]. unfold to_unsigned.
        f_equal. symmetry. apply Z.mod_small. cbn. lia.
    - iApply ("HK" with "Hv").
  Qed.

  Local Lemma wp_stock_heap_positions_field ρ (heap : ptr) qh K :
    _this ρ = heap ->
    let H := (heap |-> structR stock_score_heap_class qh$m)%I in
    let pos := stock_score_positions_address heap in
    H ** reference_to (Tnamed stock_score_vector_class) pos ** (H -* K pos FreeTemps.id)
    |-- wp_lval stock_decision_tu ρ stock_heap_positions K.
  Proof.
    intros Hthis. cbn zeta. iIntros "(Hheap & #Href & HK)".
    unfold stock_heap_positions.
    iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_score_heap_class heap qh false
      with "[$Hheap HK]"); [exact Hthis|].
    iIntros "Hheap". cbn [read_decl erase_qualifiers].
    iSplitR; [iExact "Href"|]. iApply ("HK" with "Hheap").
  Qed.

  Local Lemma stock_score_vector_extent_reference (vec buffer : ptr) qs qb qe count :
    stock_score_vector_extentR vec buffer qs qb qe count |-- reference_to (Tnamed stock_score_vector_class) vec.
  Proof.
    unfold stock_score_vector_extentR, stock_score_vectorR, indexed_bufferR.
    rewrite _at_sep. iIntros "([Hvec _] & _)". iApply (structR_reference_to with "Hvec").
  Qed.

  Local Lemma wp_stock_heap_position_count ρ (heap buffer : ptr) qh qs qb qe count K :
    _this ρ = heap -> is_Some (size_of σ Tuint) -> 0 <= count <= 9223372036854775807 ->
    let H := (heap |-> structR stock_score_heap_class qh$m)%I in
    let V := stock_score_vector_extentR (stock_score_positions_address heap) buffer qs qb qe count in
    denoteModule stock_decision_tu ** H ** V **
    (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* H -* V -* K (Vint count) ft)
    |-- wp_operand stock_decision_tu ρ (stock_score_vector_size_call stock_heap_positions_const) K.
  Proof.
    intros Hthis Hsize Hcount. cbn zeta. iIntros "(#Hmod & Hheap & Hvec & HK)".
    iApply (wp_stock_score_vector_size_call ρ stock_heap_positions_const (stock_score_positions_address heap)
      buffer qs qb qe count (heap |-> structR stock_score_heap_class qh$m)%I
      with "[$Hmod $Hheap $Hvec $HK]"); [reflexivity|exact Hsize|exact Hcount|].
    intros K_o. iIntros "(Hheap & Hvec & HK)".
    cbn [read_arrow]. iApply wp_glval_lval; [reflexivity|].
    unfold stock_heap_positions_const. iApply wp_lval_cast_noop. iApply wp_glval_lval; [reflexivity|].
    iDestruct (stock_score_vector_extent_reference with "Hvec") as "#Href".
    iApply (wp_stock_heap_positions_field with "[$Hheap $Href Hvec HK]"); [exact Hthis|].
    iIntros "Hheap". iSplitR.
    - rewrite (reference_to_erase (Tconst (Tnamed stock_score_vector_class))). iExact "Href".
    - iApply ("HK" with "Hheap Hvec").
  Qed.

  Local Lemma wp_stock_heap_position_bound ρ (heap pa buffer : ptr) qh qi qs qb qe index count K :
    _this ρ = heap -> _local ρ "e" = pa ->
    is_Some (size_of σ Tuint) -> 0 <= index <= 4294967295 ->
    index < count <= 9223372036854775807 ->
    let H := (heap |-> structR stock_score_heap_class qh$m)%I in
    let I := (pa |-> primR Tuint qi$m (Vint index))%I in
    let V := stock_score_vector_extentR (stock_score_positions_address heap) buffer qs qb qe count in
    denoteModule stock_decision_tu ** H ** I ** V **
    (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* H -* I -* V -* K (Vbool false) ft)
    |-- wp_operand stock_decision_tu ρ stock_heap_position_bound K.
  Proof.
    intros Hthis Hlocal Hsize Hindex Hcount. cbn zeta.
    assert (Horder : eval_binop_pure stock_decision_tu Bge Tulong Tulong Tbool (Vint index) (Vint count) (Vbool false)).
    { replace (Vbool false) with (Vbool (bool_decide (index >= count))).
      - eapply eval_ge; [typeclasses eauto|exact I| |];
          rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=; lia.
      - rewrite bool_decide_false; [reflexivity|lia]. }
    iIntros "(#Hmod & Hheap & Hi & Hvec & HK)".
    unfold stock_heap_position_bound. iApply wp_operand_binop; [reflexivity|].
    iApply eval2_intro. iSplit.
    - iApply (wp_stock_heap_uint_index with "[$Hi Hheap Hvec HK]"); [exact Hlocal|exact Hindex|].
      iIntros "Hi".
      iApply (wp_stock_heap_position_count with "[$Hmod $Hheap $Hvec Hi HK]");
        [exact Hthis|exact Hsize|lia|].
      iIntros (ft Hft) "Hheap Hvec". iExists (Vbool false). iSplitR.
      + iSplitR; [iLeft; iPureIntro; exact Horder|done].
      + iApply ("HK" with "[] Hheap Hi Hvec").
        iPureIntro. apply ft_nop_seq; [exact Hft|apply ft_nop_id].
    - iApply (wp_stock_heap_position_count with "[$Hmod $Hheap $Hvec Hi HK]");
        [exact Hthis|exact Hsize|lia|].
      iIntros (ft Hft) "Hheap Hvec".
      iApply (wp_stock_heap_uint_index with "[$Hi Hheap Hvec HK]"); [exact Hlocal|exact Hindex|].
      iIntros "Hi". iExists (Vbool false). iSplitR.
      + iSplitR; [iLeft; iPureIntro; exact Horder|done].
      + iApply ("HK" with "[] Hheap Hi Hvec").
        iPureIntro. apply ft_nop_seq; [apply ft_nop_id|exact Hft].
  Qed.

  Local Lemma wp_stock_heap_position_slot ρ (heap pa buffer : ptr) qh qi qs qb qe index count K :
    _this ρ = heap -> _local ρ "e" = pa -> 0 <= index <= 4294967295 ->
    let H := (heap |-> structR stock_score_heap_class qh$m)%I in
    let I := (pa |-> primR Tuint qi$m (Vint index))%I in
    let V := stock_score_vector_extentR (stock_score_positions_address heap) buffer qs qb qe count in
    let addr := buffer .[ Tuint ! index ] in
    denoteModule stock_decision_tu ** H ** I ** V ** reference_to Tuint addr **
    (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* H -* I -* V -* K addr ft)
    |-- wp_lval stock_decision_tu ρ stock_heap_position_slot K.
  Proof.
    intros Hthis Hlocal Hindex. cbn zeta.
    iIntros "(#Hmod & Hheap & Hi & Hvec & #Hslot & HK)".
    unfold stock_heap_position_slot. iApply wp_lval_operator_call.
    unfold wp_operator_call.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_mcall. iIntros "_".
    cbn [stock_score_mutable_index_type]. unfold wp_args. cbn.
    unfold WPE.Mseq. cbn [read_arrow]. iApply wp_glval_lval; [reflexivity|].
    iDestruct (stock_score_vector_extent_reference with "Hvec") as "#Href".
    iApply (wp_stock_heap_positions_field with "[$Hheap $Href Hi Hvec HK]"); [exact Hthis|].
    iIntros "Hheap". iIntros (pre post argument Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post argument; simpl.
    iIntros (pi). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_heap_uint_index with "[$Hi Hvec Hheap HK]"); [exact Hlocal|exact Hindex|].
    iIntros "Hi Harg". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
    unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_decision_tu stock_score_vector_mutable_index_name
      stock_score_vector_mutable_index_ast stock_score_vector_class (Tref Tuint) [Tulong]
      [stock_score_positions_address heap; pi] with "[$Hmod Hvec Harg Hheap Hi HK]");
      [exact stock_score_vector_mutable_index_in_tu|reflexivity|eexists; reflexivity|].
    iDestruct "Hvec" as "[Hvec Hend]".
    iApply (wp_stock_score_vector_mutable_index with "[$Hvec $Harg $Hslot Hend Hheap Hi HK]").
    iIntros (rp) "Hvec Harg Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_decision_tu
        (zip_with (fun '(ty, _) p => (ty, p)) [(Tulong, stock_heap_uint_index "e")] [pi])) =
      (FreeTemps.delete None Tulong pi >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    rewrite destroy_val_unfold /=. iApply anyR_wp_destroy_prim_val; [done|].
    iEval (rewrite primR_anyR) in "Harg". iSplitL "Harg"; [iExact "Harg"|].
    iApply interp_intro_id.
    iExists (buffer .[ Tuint ! index ]). iFrame "Hret".
    iApply ("HK" with "[] Hheap Hi [$Hvec $Hend]").
    iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  (** A present variable has a slot in the stock heap's inverse map.
      On this path [index(e)] skips the resize and returns that slot. *)
  Theorem wp_stock_score_heap_index (heap pa buffer : ptr) qh qi qs qb qe index count (Q : ptr -> epred) :
    is_Some (size_of σ Tuint) -> 0 <= index <= 4294967295 ->
    index < count <= 9223372036854775807 ->
    let H := (heap |-> structR stock_score_heap_class qh$m)%I in
    let I := (pa |-> primR Tuint qi$m (Vint index))%I in
    let V := stock_score_vector_extentR (stock_score_positions_address heap) buffer qs qb qe count in
    let addr := buffer .[ Tuint ! index ] in
    denoteModule stock_decision_tu ** H ** I ** V ** reference_to Tuint addr **
    (Forall rp : ptr, H -* I -* V -* rp |-> primR (Tref Tuint) 1$m (Vref addr) -* Q rp)
    |-- wp_method stock_decision_tu stock_score_heap_index_ast [heap; pa] Q.
  Proof.
    intros Hsize Hindex Hcount. cbn zeta.
    set (H := (heap |-> structR stock_score_heap_class qh$m)%I).
    set (I := (pa |-> primR Tuint qi$m (Vint index))%I).
    set (V := stock_score_vector_extentR (stock_score_positions_address heap) buffer qs qb qe count).
    set (addr := buffer .[ Tuint ! index ]).
    set (P := (denoteModule stock_decision_tu ** H ** I ** V ** reference_to Tuint addr **
      (Forall rp : ptr, H -* I -* V -* rp |-> primR (Tref Tuint) 1$m (Vref addr) -* Q rp))%I).
    iIntros "(#Hmod & Hheap & Hi & Hvec & #Hslot & HQ)".
    iApply wp_method_intro. unfold stock_score_heap_index_ast. cbn. iNext. iApply wp_seq.
    unfold stock_heap_position_guard.
    iApply (wp_block_if stock_decision_tu _ _ _ _ _ _ false P P).
    - intros K_c. iIntros "((#Hmod & Hheap & Hi & Hvec & #Hslot & HQ) & HK)".
      iApply (wp_stock_heap_position_bound with "[$Hmod $Hheap $Hi $Hvec HQ HK]");
        [reflexivity|reflexivity|exact Hsize|exact Hindex|exact Hcount|].
      iIntros (ft Hft) "Hheap Hi Hvec".
      iApply ("HK" with "[%] [Hheap Hi Hvec HQ]"); [exact Hft|].
      unfold P. iFrame "#∗".
    - discriminate.
    - intros _. iApply wp_skip_seq.
      iIntros "(#Hmod & Hheap & Hi & Hvec & #Hslot & HQ)".
      unfold stock_heap_position_decl. rewrite wp_block_unfold. rewrite wp_decls_eq /=.
      iModIntro. iNext. iIntros (slot).
      cbn [qual_norm]. iApply wp_initialize_unqualified_intro.
      iApply wp_glval_lval; [reflexivity|].
      iApply (wp_stock_heap_position_slot with "[$Hmod $Hheap $Hi $Hvec $Hslot HQ]");
        [reflexivity|reflexivity|exact Hindex|].
      iIntros (ft Hft) "Hheap Hi Hvec Href".
      iApply Hft. do 2 iModIntro. iNext. iModIntro.
      iApply wp_stock_release_assert.
      rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
      iModIntro. iNext. iModIntro. iIntros (rp).
      iApply wp_initialize_intro. cbn [qual_norm].
      iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_var.
      cbn [read_decl _local]. iExists addr. iSplit.
      + iExists (cQp.mk false 1). iFrame "Href".
      + iIntros "Hret". iApply (ft_nop_id stock_decision_tu). iNext.
        rewrite /Kseq /Kseq_inner /Kfree /Kfree_inner /=.
        iModIntro. cbn.

        rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete.
        iApply anyR_destroy_val_ref; [reflexivity|].
        iEval (rewrite primR_anyR) in "Href". iFrame "Href".
        rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
        iModIntro. iApply ("HQ" with "Hheap Hi Hvec Hret").
    - unfold P. iFrame "#∗".
  Qed.

  Theorem wp_stock_score_heap_index_call ρ (heap pa buffer : ptr) qh qi qs qb qe arg index count K :
    _this ρ = heap -> _local ρ arg = pa ->
    is_Some (size_of σ Tuint) -> 0 <= index <= 4294967295 ->
    index < count <= 9223372036854775807 ->
    let H := (heap |-> structR stock_score_heap_class qh$m)%I in
    let I := (pa |-> primR Tuint qi$m (Vint index))%I in
    let V := stock_score_vector_extentR (stock_score_positions_address heap) buffer qs qb qe count in
    let addr := buffer .[ Tuint ! index ] in
    denoteModule stock_decision_tu ** H ** I ** V ** reference_to Tuint addr **
    (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* H -* I -* V -* K addr ft)
    |-- wp_lval stock_decision_tu ρ (stock_score_heap_index_call arg) K.
  Proof.
    intros Hthis Hlocal Hsize Hindex Hcount. cbn zeta.
    iIntros "(#Hmod & Hheap & Hi & Hvec & #Hslot & HK)".
    unfold stock_score_heap_index_call.
    iApply wp_lval_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_score_heap_class heap qh false
      with "[$Hheap Hi Hvec HK]"); [exact Hthis|].
    iIntros "Hheap". iIntros (pre post argument Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post argument; simpl.
    iIntros (pi). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_heap_uint_local with "[$Hi Hheap Hvec HK]"); [exact Hlocal|].
    iIntros "Hi Harg". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
    unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_decision_tu stock_score_heap_index_name
      stock_score_heap_index_ast stock_score_heap_class (Tref Tuint) [Tuint] [heap; pi]
      with "[$Hmod Hheap Hvec Harg Hi HK]");
      [exact stock_score_heap_index_in_tu|reflexivity|eexists; reflexivity|].
    iApply (wp_stock_score_heap_index with "[$Hmod $Hheap $Hvec $Harg $Hslot Hi HK]");
      [exact Hsize|exact Hindex|exact Hcount|].
    iIntros (rp) "Hheap Harg Hvec Hret".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_decision_tu
        (zip_with (fun '(ty, _) p => (ty, p)) [(Tuint, stock_heap_uint_local arg)] [pi])) =
      (FreeTemps.delete None Tuint pi >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    rewrite destroy_val_unfold /=. iApply anyR_wp_destroy_prim_val; [done|].
    iEval (rewrite primR_anyR) in "Harg". iSplitL "Harg"; [iExact "Harg"|].
    iApply interp_intro_id.
    iExists (buffer .[ Tuint ! index ]). iFrame "Hret".
    iApply ("HK" with "[] Hheap Hi Hvec").
    iPureIntro. repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.
End ScoreHeap.

Local Definition stock_options_class : globname := "CaDiCaL::Options"%cpp_name.
Local Definition stock_scores_const_this :=
  Ethis (Tptr (Tconst (Tnamed stock_internal_class))).
Local Definition stock_options_field :=
  Emember true stock_scores_const_this (field_name.Id "opts") false (Tnamed stock_options_class).
Local Definition stock_score_option :=
  Ecast Cl2r (Emember false stock_options_field (field_name.Id "score") false Tint).
Local Definition stock_scores_stable :=
  Ecast Cl2r (Emember true stock_scores_const_this (field_name.Id "stable") false Tbool).
Definition stock_use_scores_name : obj_name := "CaDiCaL::Internal::use_scores() const"%cpp_name.
Definition stock_use_scores_ast : Method :=
  Build_Method Tbool stock_internal_class QC [] CC_C Ar_Definite exception_spec.MayThrow
    (Some (UserDefined (Sseq
      [Sreturn (Some (Eseqand (Ecast Cint2bool stock_score_option) stock_scores_stable))]))).

Lemma stock_use_scores_in_tu :
  stock_decision_tu.(symbols) !! stock_use_scores_name = Some (Omethod stock_use_scores_ast).
Proof. vm_compute. reflexivity. Qed.

Section ScoreSelectionOption.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Definition stock_opts_address (this : ptr) :=
    this ,, @o_field σ (Field stock_internal_class (field_name.Id "opts")).
  Definition stock_score_optionR (this : ptr) qo qv score : mpred :=
    (stock_opts_address this |-> structR stock_options_class qo$m **
     stock_opts_address this ,, @o_field σ (Field stock_options_class (field_name.Id "score")) |->
       primR Tint qv$m (Vint score))%I.
  Local Definition stock_stable_address (this : ptr) :=
    this ,, @o_field σ (Field stock_internal_class (field_name.Id "stable")).

  Local Lemma wp_stock_score_option ρ (this : ptr) qs qo qv score K :
    _this ρ = this ->
    let O := (this |-> structR stock_internal_class qs$m)%I in
    O ** stock_score_optionR this qo qv score **
    (O -* stock_score_optionR this qo qv score -* K (Vint score) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ stock_score_option K.
  Proof.
    intros Hthis. cbn zeta. iIntros "(Hobj & [Hopts Hscore] & HK)".
    unfold stock_score_option. iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_member; [reflexivity|].
    cbn [read_arrow]. iApply wp_glval_lval; [reflexivity|].
    unfold stock_options_field. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_internal_class this qs true
      with "[$Hobj Hopts Hscore HK]"); [exact Hthis|].
    iIntros "Hobj". cbn [read_decl erase_qualifiers].
    iDestruct (structR_reference_to with "Hopts") as "#Hoptsref".
    iSplitR; [iExact "Hoptsref"|]. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tint _) with "Hscore") as "#Hscoreref".
    iSplitR; [iExact "Hscoreref"|].
    iExists (Vint score). iSplit.
    - iExists (cQp.mk false qv). iFrame "Hscore".
    - iApply ("HK" with "Hobj [$Hopts $Hscore]").
  Qed.

  (** The same two stock fields control the VMTF/EVSIDS selection.
      The stable flag is evaluated only when the score option is set. *)
  Theorem wp_stock_use_scores (this : ptr) qs qo qv qt score stable (Q : ptr -> epred) :
    let O := (this |-> structR stock_internal_class qs$m)%I in
    let T := (stock_stable_address this |-> primR Tbool qt$m (Vbool stable))%I in
    O ** stock_score_optionR this qo qv score ** T **
    (Forall rp : ptr, O -* stock_score_optionR this qo qv score -* T -*
      rp |-> primR Tbool 1$m (Vbool (andb (bool_decide (score <> 0)) stable)) -* Q rp)
    |-- wp_method stock_decision_tu stock_use_scores_ast [this] Q.
  Proof.
    cbn zeta. iIntros "(Hobj & Hopts & Hstable & HQ)".
    iApply wp_method_intro. unfold stock_use_scores_ast. cbn. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply wp_operand_seqand. unfold wp_test.
    iApply wp_operand_cast_int2bool.
    iApply (wp_stock_score_option with "[$Hobj $Hopts Hstable HQ]"); [reflexivity|].
    iIntros "Hobj Hopts".
    cbn [is_true]. destruct (bool_decide (score <> 0)) eqn:Hscore.
    - apply bool_decide_eq_true in Hscore.
      rewrite bool_decide_true; [|exact Hscore]. cbn.
      unfold wp_test, stock_scores_stable.
      iApply (wp_op_field_bool stock_decision_tu _ stock_internal_class "stable" true
        this qt qs stable with "[$Hstable $Hobj Hopts HQ]"); [reflexivity|].
      iIntros "Hstable Hobj Hresult".
      assert (Htest : bool_decide ((if stable then 1 else 0)%Z <> 0) = stable).
      { destruct stable; [apply bool_decide_eq_true|apply bool_decide_eq_false]; lia. }
      iEval (rewrite Htest tptsto_fuzzyR_Vxxx_primR //) in "Hresult".
      iApply (ft_nop_seq _ _ _ (ft_nop_id stock_decision_tu) (ft_nop_id stock_decision_tu)).
      iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
      iModIntro. simpl. iNext. iApply ("HQ" with "Hobj Hopts Hstable Hresult").
    - apply bool_decide_eq_false in Hscore.
      rewrite bool_decide_false; [|exact Hscore]. cbn.
      iIntros "Hresult".
      iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hresult".
      iApply (ft_nop_id stock_decision_tu).
      iNext. rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
      iModIntro. simpl. iNext. iApply ("HQ" with "Hobj Hopts Hstable Hresult").
  Qed.
End ScoreSelectionOption.
