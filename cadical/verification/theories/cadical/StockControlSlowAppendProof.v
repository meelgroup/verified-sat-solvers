From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockQueueSearchProof StockQueueCallerProof
  StockScoreHeapProof StockScoreRemovalProof StockScoreShrinkProof StockControlVectorProof
  StockControlConstructProof StockControlAnnotationProof StockControlLimitsProof StockControlGrowthProof
  StockLevelMoveProof.

Open Scope Z_scope.

Definition stock_split_buffer_class : globname :=
  Ninst "std::__1::__split_buffer"%cpp_name [Atype stock_level_type; Atype stock_level_allocator_ref].
Definition stock_split_buffer_type := Tnamed stock_split_buffer_class.
Definition stock_split_buffer_ctor_name :=
  Nscoped stock_split_buffer_class (Nctor [Tulong; Tulong; stock_level_allocator_ref]).
Definition stock_control_slow_name := stock_control_specialization "__emplace_back_slow_path".
Definition stock_control_slow_receiver :=
  Ecast (Cnoop (Tptr (Tconst (Tnamed stock_control_vector_class)))) stock_control_this.
Definition stock_control_slow_size :=
  stock_vector_member_call stock_control_slow_receiver
    (stock_libcpp_vector_size_name stock_control_vector_class) Tulong [] [].
Definition stock_control_slow_one := Ecast (Cintegral Tulong) (Eint 1 Tint).
Definition stock_control_slow_request :=
  Ebinop Badd stock_control_slow_size stock_control_slow_one Tulong.
Definition stock_control_slow_recommend :=
  stock_vector_member_call stock_control_slow_receiver stock_control_recommend_name Tulong
    [Tulong] [stock_control_slow_request].
Definition stock_control_split_init :=
  Econstructor stock_split_buffer_ctor_name
    [stock_control_slow_recommend; stock_control_slow_size; stock_control_allocator] stock_split_buffer_type.
Definition stock_control_split_decl :=
  Sdecl [Dvar "__v" stock_split_buffer_type (Some stock_control_split_init)].

Lemma stock_control_slow_split_decl_in_tu :
  (match stock_decision_tu.(symbols) !! stock_control_slow_name with
   | Some (Omethod m) =>
      match m.(m_body) with Some (UserDefined (Sseq ss)) => hd_error ss | _ => None end
   | _ => None
   end) = Some stock_control_split_decl.
Proof. vm_compute. reflexivity. Qed.

Section SlowRecommendation.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_control_slow_stateR (vec buffer : ptr) qo qb qe qc qcap q count :=
    (denoteModule stock_decision_tu ** stock_control_recommend_symbols vec **
     vec |-> structR stock_control_vector_class qo$m **
     stock_control_beginR vec buffer qb **
     stock_control_endR vec (buffer .[ stock_level_type ! count ]) qe **
     stock_control_capacityR vec (buffer .[ stock_level_type ! count ]) qc qcap **
     stock_long_limitR q)%I.

  Local Lemma wp_stock_control_slow_receiver ρ (vec : ptr) K :
    _this ρ = vec ->
    reference_to (Tnamed stock_control_vector_class) vec ** K vec FreeTemps.id
    |-- read_arrow stock_decision_tu ρ true stock_control_slow_receiver K.
  Proof.
    intros Hthis. iIntros "[#Href HK]". cbn [read_arrow].
    unfold stock_control_slow_receiver, stock_control_this. iApply wp_operand_cast_noop.
    iApply wp_operand_this. rewrite Hthis.
    iDestruct (observe (valid_ptr vec) with "Href") as "#Hv".
    iDestruct (observe [| aligned_ptr_ty (Tnamed stock_control_vector_class) vec |]
      with "Href") as %Ha.
    iSplitR; [iExact "Hv"|]. iSplitR.
    { rewrite has_type_ptr'. iFrame "Hv". iPureIntro.
      apply (proj2 (aligned_ptr_ty_erase_qualifiers _ _)). exact Ha. }
    iSplitR; [rewrite reference_to_erase; iExact "Href"|iExact "HK"].
  Qed.

  Local Lemma wp_stock_control_slow_size ρ (vec buffer : ptr) qo qb qe qc qcap q count K :
    _this ρ = vec -> size_of σ stock_level_type = Some 16%N ->
    0 <= count < stock_level_max_size ->
    let P := stock_control_slow_stateR vec buffer qo qb qe qc qcap q count in
    P ** (Forall ft, [| ft_nop stock_decision_tu ft |] -* P -* K (Vint count) ft)
    |-- wp_operand stock_decision_tu ρ stock_control_slow_size K.
  Proof.
    intros Hthis Hsize Hcount P.
    assert (Hsigned : 0 <= count <= 9223372036854775807) by (unfold stock_level_max_size in Hcount; lia).
    set (Extent := stock_control_annotation_extentR vec buffer qo qb qe count).
    iIntros "((#Hmod & #Hsym & HV & HB & HE & HC & HL) & HK)".
    iDestruct (structR_reference_to with "HV") as "#Href".
    iAssert Extent with "[HV HB HE]" as "HV".
    { unfold Extent, stock_control_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR.
      rewrite _at_sep _at_offsetR. iFrame. }
    unfold stock_control_slow_size.
    iApply (wp_stock_vector_const_member_noargs stock_control_vector_class _ vec _ _
      (stock_libcpp_vector_size_ast stock_control_vector_class stock_level_type)
      Tulong (Vint count) Extent with "[$Hmod $Href $HV HC HL HK]").
    - reflexivity.
    - exact stock_control_size_in_tu.
    - reflexivity.
    - eexists; reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - intros. apply wp_stock_control_slow_receiver, Hthis.
    - intros Q. apply wp_stock_libcpp_vector_size; [reflexivity|rewrite Hsize; eexists; reflexivity|exact Hsigned].
    - iIntros (ft Hft) "HV".
      iEval (unfold Extent, stock_control_annotation_extentR, stock_libcpp_vector_extentR, indexed_bufferR;
        rewrite _at_sep _at_offsetR) in "HV".
      iDestruct "HV" as "([HV HB] & HE)".
      iApply ("HK" with "[%] [$Hmod $Hsym $HV $HB $HE $HC $HL]"). exact Hft.
  Qed.

  Local Lemma wp_stock_control_slow_one ρ (P : mpred) K :
    P ** (Forall ft, [| ft_nop stock_decision_tu ft |] -* P -* K (Vint 1) ft)
    |-- wp_operand stock_decision_tu ρ stock_control_slow_one K.
  Proof.
    iIntros "[HP HK]". unfold stock_control_slow_one. iApply wp_operand_cast_integral.
    iApply (wp_op_int _ _ 1); [exact int_bound_1|].
    iExists (Vint 1). iSplitR.
    - iPureIntro. unfold conv_int. split; [apply int_bound_has_type, int_bound_1|reflexivity].
    - iApply ("HK" with "[%] HP"). apply ft_nop_id.
  Qed.

  Local Lemma stock_slow_ulong z :
    0 <= z <= 18446744073709551615 -> has_type_prop (Vint z) Tulong.
  Proof. rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia. Qed.

  Local Lemma wp_stock_control_slow_request ρ (vec buffer : ptr) qo qb qe qc qcap q count K :
    _this ρ = vec -> size_of σ stock_level_type = Some 16%N ->
    0 <= count < stock_level_max_size ->
    let P := stock_control_slow_stateR vec buffer qo qb qe qc qcap q count in
    P ** (Forall ft, [| ft_nop stock_decision_tu ft |] -* P -* K (Vint (count + 1)) ft)
    |-- wp_operand stock_decision_tu ρ stock_control_slow_request K.
  Proof.
    intros Hthis Hsize Hcount P. unfold stock_control_slow_request.
    iApply (wp_stock_heap_unsigned_binop _ Badd _ _ count 1 Tulong Tulong _ P);
      [reflexivity|reflexivity|eexists; split; reflexivity| | |apply wp_stock_control_slow_one].
    - unfold stock_level_max_size in Hcount. eapply eval_add.
      + apply stock_slow_ulong; lia.
      + apply stock_slow_ulong; lia.
      + cbn [arith_as]. symmetry. apply to_unsigned_bits_id. cbn. lia.
      + change (has_type_prop (Vint (count + 1)) Tulong). apply stock_slow_ulong; lia.
    - intros Ke. apply wp_stock_control_slow_size; assumption.
  Qed.

  Theorem wp_stock_control_slow_recommend ρ (vec buffer : ptr) qo qb qe qc qcap q count K :
    _this ρ = vec -> size_of σ stock_level_type = Some 16%N ->
    0 <= count < stock_level_max_size ->
    let P := stock_control_slow_stateR vec buffer qo qb qe qc qcap q count in
    let Capacity := stock_growth_capacity count stock_level_max_size (count + 1) in
    P ** (Forall ft, [| ft_nop stock_decision_tu ft |] -* P -* K (Vint Capacity) ft)
    |-- wp_operand stock_decision_tu ρ stock_control_slow_recommend K.
  Proof.
    intros Hthis Hsize Hcount P Capacity. iIntros "[HP HK]".
    iDestruct "HP" as "(#Hmod & #Hsym & HV & HB & HE & HC & HL)".
    iDestruct (structR_reference_to with "HV") as "#Href".
    unfold stock_control_slow_recommend, stock_vector_member_call.
    iApply wp_operand_member_call; [reflexivity|]. unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply (wp_stock_control_slow_receiver with "[$Href HV HB HE HC HL HK]"); [exact Hthis|].
    iSplitR; [done|]. unfold wp.WPE.Mmap.
    iIntros (pre post arg Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post arg; simpl.
    iIntros (pa). iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_control_slow_request with "[$Hmod $Hsym $HV $HB $HE $HC $HL HK]");
      [exact Hthis|exact Hsize|exact Hcount|].
    iIntros (ft Hft) "(_ & _ & HV & HB & HE & HC & HL) HA".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HA".
    unfold dispatch. iNext. unfold wp_mfptr.
    change (Tmember_func (Tconst (Tnamed stock_control_vector_class))
      (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tulong [Tulong]))))
      with (type_of_value (Omethod stock_control_recommend_ast)).
    iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_control_recommend_in_tu with "Hmod") as "#Hmethod".
    iEval (unfold denoteSymbol; cbn [stock_control_recommend_ast m_body]; rewrite _at_as_Rep) in "Hmethod".
    iDestruct (method_at_ok stock_decision_tu Hmodel stock_control_recommend_ast
      (_global stock_control_recommend_name) with "Hmethod") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_control_recommend vec pa buffer qo qb qc qcap q count (count + 1)
      (stock_control_endR vec (buffer .[ stock_level_type ! count ]) qe)
      with "[$Hmod $Hsym $HV $HB $HC $HA $HL $HE HK]");
      [exact Hsize|lia|lia|].
    iIntros (rp) "(_ & _ & HV & HB & HC & HA & HL & HE) Hret".
    assert (Hdestroy : FreeTemps.seqs_rev (early_destroy stock_decision_tu
      (zip_with (fun '(ty, _) p => (ty, p)) [(Tulong, stock_control_slow_request)] [pa])) =
      (FreeTemps.delete None Tulong pa >*> FreeTemps.id)%free) by reflexivity.
    rewrite Hdestroy -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "HA". iFrame "HA". iApply interp_intro_id.
    rewrite operand_receive.unlock. iExists (Vint Capacity).
    iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hret". iFrame "Hret".
    iApply ("HK" with "[%] [$Hmod $Hsym $HV $HB $HE $HC $HL]").
    repeat apply ft_nop_seq; first [exact Hft|apply ft_nop_id].
  Qed.
End SlowRecommendation.

Section SplitBufferArguments.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_control_slow_recommended count :=
    stock_growth_capacity count stock_level_max_size (count + 1).

  Lemma stock_control_slow_recommended_bounds count :
    0 <= count < stock_level_max_size ->
    count + 1 <= stock_control_slow_recommended count <= stock_level_max_size.
  Proof. intros. apply stock_growth_capacity_bounds; lia. Qed.

  Local Lemma wp_stock_control_slow_unsigned_arg ρ expr value (P : mpred) :
    (forall Ke, P **
      (Forall ft, [| ft_nop stock_decision_tu ft |] -* P -* Ke (Vint value) ft)
      |-- wp_operand stock_decision_tu ρ expr Ke) ->
    stock_construct_arg P (fun p => (p |-> primR Tulong 1$m (Vint value))%I)
      (call.wp_arg stock_decision_tu ρ Tulong expr).
  Proof.
    intros Hexpr Ke. iIntros "[HP HK]". iIntros (p).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (Hexpr with "[$HP HK]"). iIntros (ft Hft) "HP HA".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HA".
    iApply ("HK" with "[%] HP HA"). exact Hft.
  Qed.

  Section WithVector.
    Variables (ρ : region) (vec buffer : ptr).
    Variables qo qb qe qc qcap q : Qp.
    Variable count : Z.

    Local Definition SlowState := stock_control_slow_stateR vec buffer qo qb qe qc qcap q count.
    Local Definition ArgCapacity (pa : ptr) :=
      (pa |-> primR Tulong 1$m (Vint (stock_control_slow_recommended count)))%I.
    Local Definition ArgStart (pb : ptr) := (pb |-> primR Tulong 1$m (Vint count))%I.
    Local Definition ArgAllocator (pc : ptr) :=
      (pc |-> primR stock_level_allocator_ref 1$m (Vref (stock_control_allocator_ptr vec)))%I.

    (** libc++ may initialize these three constructor arguments in any
        order. The start offset is the old size and the allocation size
        is the exact result of the stock recommendation. *)
    Theorem wp_stock_control_split_args K :
      _this ρ = vec -> size_of σ stock_level_type = Some 16%N ->
      0 <= count < stock_level_max_size ->
      SlowState ** (Forall (pa pb pc : ptr) ft, [| ft_nop stock_decision_tu ft |] -*
        SlowState -* ArgCapacity pa -* ArgStart pb -* ArgAllocator pc -* K [pa; pb; pc] ft)
      |-- WPE.nd_seqs' 3 [
        call.wp_arg stock_decision_tu ρ Tulong stock_control_slow_recommend;
        call.wp_arg stock_decision_tu ρ Tulong stock_control_slow_size;
        call.wp_arg stock_decision_tu ρ stock_level_allocator_ref stock_control_allocator] K.
    Proof.
      intros Hthis Hsize Hcount.
      iApply (wp_stock_construct_three_args _ _ _ SlowState ArgCapacity ArgStart ArgAllocator).
      - apply wp_stock_control_slow_unsigned_arg.
        intros Ke. apply wp_stock_control_slow_recommend; assumption.
      - apply wp_stock_control_slow_unsigned_arg.
        intros Ke. apply wp_stock_control_slow_size; assumption.
      - intros Ke. iIntros "((#Hmod & #Hsym & HV & HB & HE & (HC & Hend) & HL) & HK)".
        iDestruct "Hsym" as "(#Hmax & #Hcomp & #Hlimits & #Halloc)".
        iIntros (pc). iApply wp_initialize_intro. cbn [qual_norm].
        iApply wp_glval_lval; [reflexivity|].
        iApply (wp_stock_control_allocator with "[HV HC HB HE Hend HL HK]"); [exact Hthis|].
        iSplitL "HV HC"; [unfold stock_control_allocatorR; iFrame "#∗"|].
        iIntros "(HV & HC & _) HA".
        iApply ("HK" with "[%] [HV HB HE HC Hend HL] HA"); [apply ft_nop_id|].
        unfold SlowState, stock_control_slow_stateR, stock_control_recommend_symbols, stock_control_capacityR.
        iFrame "#∗".
    Qed.
  End WithVector.
End SplitBufferArguments.

Definition stock_split_buffer_ctor_type :=
  Tfunction (@FunctionType type CC_C Ar_Definite Tvoid
    [Tptr stock_split_buffer_type; Tulong; Tulong; stock_level_allocator_ref]).

Lemma stock_split_buffer_ctor_in_tu :
  exists ctor body,
    stock_decision_tu.(symbols) !! stock_split_buffer_ctor_name = Some (Oconstructor ctor) /\
    type_of_value (Oconstructor ctor) = stock_split_buffer_ctor_type /\ c_body ctor = Some body.
Proof. do 2 eexists. repeat split; vm_compute; reflexivity. Qed.

Section SplitBufferConstructorCall.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** The initializer of the first declaration in the native slow path.
      The remaining constructor contract owns the raw destination and
      produces the live split buffer. *)
  Theorem wp_stock_control_split_init ρ (dest vec buffer : ptr) qo qb qe qc qcap q count
      (ctor : Ctor) body (Frame Prepared : mpred) K :
    _this ρ = vec -> size_of σ stock_level_type = Some 16%N ->
    0 <= count < stock_level_max_size ->
    stock_decision_tu.(symbols) !! stock_split_buffer_ctor_name = Some (Oconstructor ctor) ->
    type_of_value (Oconstructor ctor) = stock_split_buffer_ctor_type -> c_body ctor = Some body ->
    let State := stock_control_slow_stateR vec buffer qo qb qe qc qcap q count in
    let Capacity pa := (pa |-> primR Tulong 1$m (Vint (stock_control_slow_recommended count)))%I in
    let Start pb := (pb |-> primR Tulong 1$m (Vint count))%I in
    let Allocator pc := (pc |-> primR stock_level_allocator_ref 1$m (Vref (stock_control_allocator_ptr vec)))%I in
    (forall (pa pb pc : ptr) Q,
      dest |-> tblockR stock_split_buffer_type 1$m ** State ** Frame ** Capacity pa ** Start pb ** Allocator pc **
      (Forall rp : ptr, State -* Capacity pa -* Start pb -* Allocator pc -* Prepared -*
        rp |-> primR Tvoid 1$m Vvoid -* Q rp)
      |-- wp_ctor stock_decision_tu ctor [dest; pa; pb; pc] Q) ->
    State ** Frame ** (Forall ft, [| ft_nop stock_decision_tu ft |] -* State -* Prepared -* K ft)
    |-- wp_initialize stock_decision_tu ρ stock_split_buffer_type dest stock_control_split_init K.
  Proof.
    intros Hthis Hsize Hcount Hsymbol Htype Hbody State Capacity Start Allocator Hctor.
    iIntros "(HS & HFrame & HK)". iDestruct "HS" as "(#Hmod & #Hsym & HV & HB & HE & HC & HL)".
    iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iApply wp_initialize_intro. cbn [qual_norm]. unfold stock_control_split_init.
    iApply wp_init_constructor; [reflexivity|].
    unfold wp_args. cbn.
    iApply (wp_stock_control_split_args ρ vec buffer qo qb qe qc qcap q count
      with "[$Hmod $Hsym $HV $HB $HE $HC $HL HFrame HK]"); [exact Hthis|exact Hsize|exact Hcount|].
    iIntros (pa pb pc ft Hft) "HS Hpa Hpb Hpc". iNext. iIntros "HB".
    iDestruct (denoteModule_denoteSymbol _ _ _ Hsymbol with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; rewrite Hbody _at_as_Rep) in "Hcode".
    iDestruct (ctor_at_ok stock_decision_tu Hmodel ctor (_global stock_split_buffer_ctor_name)
      with "Hcode") as "Hcall".
    iEval (rewrite Htype) in "Hcall". iApply "Hcall".
    iApply (Hctor pa pb pc with "[$HB $HS $HFrame $Hpa $Hpb $Hpc HK]").
    iIntros (rp) "HS Hpa Hpb Hpc HP HR".
    assert (Hdestroy : FreeTemps.seqs_rev (early_destroy stock_decision_tu
      (zip_with (fun '(ty, _) p => (ty, p))
        [(Tulong, stock_control_slow_recommend); (Tulong, stock_control_slow_size);
         (stock_level_allocator_ref, stock_control_allocator)] [pa; pb; pc])) =
      (FreeTemps.delete None stock_level_allocator_ref pc >*>
        (FreeTemps.delete None Tulong pb >*> (FreeTemps.delete None Tulong pa >*> FreeTemps.id)))%free)
      by reflexivity.
    rewrite Hdestroy -!interp_intro_seq -!interp_intro_delete.
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (unfold Allocator; rewrite primR_anyR) in "Hpc". iFrame "Hpc".
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (unfold Start; rewrite primR_anyR) in "Hpb". iFrame "Hpb".
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (unfold Capacity; rewrite primR_anyR) in "Hpa". iFrame "Hpa".
    iApply interp_intro_id. iFrame "HR".
    iApply ("HK" with "[%] HS HP"). repeat apply ft_nop_seq; first [exact Hft|apply ft_nop_id].
  Qed.
End SplitBufferConstructorCall.

Section SplitBufferDeclaration.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_control_split_decl ρ (vec buffer : ptr) qo qb qe qc qcap q count
      (ctor : Ctor) body (Frame : mpred) (Prepared : ptr -> mpred) rest (K : Kpred) :
    _this ρ = vec -> size_of σ stock_level_type = Some 16%N ->
    0 <= count < stock_level_max_size ->
    stock_decision_tu.(symbols) !! stock_split_buffer_ctor_name = Some (Oconstructor ctor) ->
    type_of_value (Oconstructor ctor) = stock_split_buffer_ctor_type -> c_body ctor = Some body ->
    let State := stock_control_slow_stateR vec buffer qo qb qe qc qcap q count in
    let Capacity pa := (pa |-> primR Tulong 1$m (Vint (stock_control_slow_recommended count)))%I in
    let Start pb := (pb |-> primR Tulong 1$m (Vint count))%I in
    let Allocator pc := (pc |-> primR stock_level_allocator_ref 1$m (Vref (stock_control_allocator_ptr vec)))%I in
    (forall (dest pa pb pc : ptr) Q,
      dest |-> tblockR stock_split_buffer_type 1$m ** State ** Frame ** Capacity pa ** Start pb ** Allocator pc **
      (Forall rp : ptr, State -* Capacity pa -* Start pb -* Allocator pc -* Prepared dest -*
        rp |-> primR Tvoid 1$m Vvoid -* Q rp)
      |-- wp_ctor stock_decision_tu ctor [dest; pa; pb; pc] Q) ->
    State ** Frame ** (Forall dest : ptr, State -* Prepared dest -*
      wp_block stock_decision_tu (Rbind "__v" dest ρ) rest
        (Kfree stock_decision_tu
          (FreeTemps.id >*> FreeTemps.delete (Some "__v"%pstring) stock_split_buffer_type dest)%free K))
    |-- wp_block stock_decision_tu ρ (stock_control_split_decl :: rest) K.
  Proof.
    intros Hthis Hsize Hcount Hsymbol Htype Hbody State Capacity Start Allocator Hctor.
    iIntros "(HS & HFrame & HK)". rewrite wp_block_unfold. unfold stock_control_split_decl.
    rewrite wp_decls_eq /=. iModIntro. iNext. iIntros (dest).
    iApply (wp_stock_control_split_init _ dest vec buffer qo qb qe qc qcap q count
      ctor body Frame (Prepared dest) with "[$HS $HFrame HK]");
      [exact Hthis|exact Hsize|exact Hcount|exact Hsymbol|exact Htype|exact Hbody|apply Hctor|].
    iIntros (ft Hft) "HS HP". iApply Hft. do 2 iModIntro. iNext. iModIntro.
    iApply ("HK" with "HS HP").
  Qed.
End SplitBufferDeclaration.
