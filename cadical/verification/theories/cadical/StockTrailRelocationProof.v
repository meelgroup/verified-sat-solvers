From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From skylabs.lang.cpp.logic Require Import builtins.
From skylabs.lang.cpp.parser Require Import type.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockQueueCallerProof StockQueueSearchProof
  StockScoreHeapProof StockScoreRemovalProof StockControlConstructProof
  StockTrailDecisionProof StockTrailConstructProof StockTrailAnnotationProof StockTrailGrowthProof
  StockTrailAllocatorProof StockLevelRelocationProof StockControlSwapProof.

Open Scope Z_scope.

Definition stock_trail_relocate_name : obj_name :=
  Ninst (Nscoped "std::__1"%cpp_name (Nfunction function_qualifiers.N
    "__uninitialized_allocator_relocate"
    [stock_trail_allocator_ref; stock_trail_int_pointer; stock_trail_int_pointer; stock_trail_int_pointer]))
    [Atype stock_trail_allocator_type; Atype stock_trail_int_pointer].

Definition stock_trail_allocator_trait trait : obj_name :=
  Ninst (Nscoped "std::__1"%cpp_name (Nid trait))
    [Atype stock_trail_allocator_type; Atype Tint].
Definition stock_trail_trivial_move := stock_trail_allocator_trait "__allocator_has_trivial_move_construct_v".
Definition stock_trail_trivial_destroy := stock_trail_allocator_trait "__allocator_has_trivial_destroy_v".

Definition stock_trail_relocate_negate name :=
  Eunop Unot (Ecast Cl2r (Eglobal name (Tconst Tbool))) Tbool.
Definition stock_trail_relocate_guard :=
  Eseqor (Eseqor (Eseqor stock_trail_constant_evaluated
    (stock_trail_relocate_negate stock_level_trivial_relocation))
    (stock_trail_relocate_negate stock_trail_trivial_move))
    (stock_trail_relocate_negate stock_trail_trivial_destroy).

Definition stock_trail_relocate_pointer local := Ecast Cl2r (Evar local stock_trail_int_pointer).
Definition stock_trail_relocate_address local := stock_trail_address_call (stock_trail_relocate_pointer local).
Definition stock_trail_relocate_extent :=
  Ebinop Bsub (stock_trail_relocate_pointer "__last") (stock_trail_relocate_pointer "__first") Tlong.
Definition stock_trail_relocate_count := Ecast (Cintegral Tulong) stock_trail_relocate_extent.
Definition stock_trail_relocate_sizeof :=
  Esizeof (inl (@ParserType.Tunary_xform "remove_cv"%bs Tint Tint)) Tulong.
Definition stock_trail_relocate_bytes := Ebinop Bmul stock_trail_relocate_sizeof stock_trail_relocate_count Tulong.
Definition stock_trail_relocate_copy_dest :=
  Eexplicit_cast cast_style.static stock_level_void_pointer
    (Ecast (Cnoop stock_level_void_pointer)
      (Ecast (Cbitcast stock_level_void_pointer) (stock_trail_relocate_address "__result"))).
Definition stock_trail_relocate_copy_source :=
  Ecast (Cbitcast stock_level_const_void_pointer) (stock_trail_relocate_address "__first").
Definition stock_trail_relocate_copy :=
  Ecall (Ecast (Cbuiltin2fun (Tptr stock_level_memcpy_type)) (Eglobal stock_level_memcpy_name stock_level_memcpy_type))
    [stock_trail_relocate_copy_dest; stock_trail_relocate_copy_source; stock_trail_relocate_bytes].
Definition stock_trail_relocate_copy_block := Sseq [Sexpr stock_trail_relocate_copy].
Definition stock_trail_relocate_type :=
  Tfunction (@FunctionType type CC_C Ar_Definite Tvoid
    [stock_trail_allocator_ref; stock_trail_int_pointer; stock_trail_int_pointer; stock_trail_int_pointer]).
Definition stock_trail_relocate_ast fallback :=
  Build_Func Tvoid
    [("__alloc", stock_trail_allocator_ref); ("__first", stock_trail_int_pointer);
     ("__last", stock_trail_int_pointer); ("__result", stock_trail_int_pointer)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow
    (Some (Impl (Sseq [Sdecl []; Sdecl []; Sdecl [];
      Sif None None stock_trail_relocate_guard fallback stock_trail_relocate_copy_block]))).

Lemma stock_trail_relocate_in_tu :
  exists fallback,
    stock_propagation_tu.(symbols) !! stock_trail_relocate_name =
      Some (Ofunction (stock_trail_relocate_ast fallback)).
Proof. eexists. vm_compute. reflexivity. Qed.

Lemma stock_trail_relocate_traits_in_tu :
  let value := Some (Ovar (Tconst Tbool) (global_init.Init (Ebool true))) in
  stock_propagation_tu.(symbols) !! stock_level_trivial_relocation = value /\
  stock_propagation_tu.(symbols) !! stock_trail_trivial_move = value /\
  stock_propagation_tu.(symbols) !! stock_trail_trivial_destroy = value.
Proof. vm_compute. repeat split. Qed.

Lemma stock_trail_memcpy_in_tu :
  stock_propagation_tu.(symbols) !! stock_level_memcpy_name = Some (Ofunction stock_level_memcpy_ast).
Proof. vm_compute. reflexivity. Qed.

Section TrailRelocationGuard.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_trail_relocate_traitR name q :=
    (_global name |-> primR Tbool (cQp.mk true q) (Vbool true))%I.

  Local Lemma wp_stock_trail_relocate_negate ρ name q K :
    let R := stock_trail_relocate_traitR name q in
    R ** (R -* K (Vbool false) FreeTemps.id)
    |-- wp_operand stock_propagation_tu ρ (stock_trail_relocate_negate name) K.
  Proof.
    intros R. iIntros "[HR HK]". unfold stock_trail_relocate_negate. iApply wp_operand_unop.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_global.
    cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tbool _) with "HR") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vbool true). iSplit.
    - iExists (cQp.mk true q). iFrame "HR".
    - iExists (Vbool false). iSplitR; [iPureIntro; apply eval_not_bool|].
      iApply ("HK" with "HR").
  Qed.

  Definition stock_trail_relocate_traitsR qr qm qd :=
    (stock_trail_relocate_traitR stock_level_trivial_relocation qr **
     stock_trail_relocate_traitR stock_trail_trivial_move qm **
     stock_trail_relocate_traitR stock_trail_trivial_destroy qd)%I.

  Theorem wp_stock_trail_relocate_guard ρ qr qm qd K :
    stock_trail_consteval_false ->
    let R := stock_trail_relocate_traitsR qr qm qd in
    stock_trail_consteval_symbols ** R **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* R -* K (Vbool false) ft)
    |-- wp_operand stock_propagation_tu ρ stock_trail_relocate_guard K.
  Proof.
    intros Hruntime R. iIntros "(#HS & (HR & HM & HD) & HK)".
    unfold stock_trail_relocate_guard. do 3 iApply wp_operand_seqor.
    iApply (wp_stock_trail_constant_evaluated_runtime with "[$HS HR HM HD HK]"); [exact Hruntime|].
    iIntros (ft Hft). cbn [is_true].
    iApply (wp_stock_trail_relocate_negate with "[$HR HM HD HK]").
    iIntros "HR". cbn [is_true].
    iApply (wp_stock_trail_relocate_negate with "[$HM HR HD HK]").
    iIntros "HM". cbn [is_true].
    iApply (wp_stock_trail_relocate_negate with "[$HD HR HM HK]").
    iIntros "HD". cbn [is_true].
    iApply ("HK" with "[%] [$HR $HM $HD]").
    repeat apply ft_nop_seq; try exact Hft; apply ft_nop_id.
  Qed.
End TrailRelocationGuard.

Section TrailRelocationBytes.
  Context `{Σ : cpp_logic} {σ : genv}.

  Lemma wp_stock_trail_relocate_pointer ρ local (arg value : ptr) q K :
    _local ρ local = arg ->
    let P := (arg |-> primR stock_trail_int_pointer q$m (Vptr value))%I in
    P ** (P -* K (Vptr value) FreeTemps.id)
    |-- wp_operand stock_propagation_tu ρ (stock_trail_relocate_pointer local) K.
  Proof.
    intros Hlocal P. iIntros "[HP HK]". unfold stock_trail_relocate_pointer.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_var.
    rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to stock_trail_int_pointer _) with "HP") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vptr value). iSplit.
    - iExists (cQp.mk false q). iFrame "HP".
    - iApply ("HK" with "HP").
  Qed.

  Definition stock_trail_relocate_rangeR (first last source : ptr) count :=
    (first |-> primR stock_trail_int_pointer 1$m (Vptr source) **
     last |-> primR stock_trail_int_pointer 1$m (Vptr (source .[ Tint ! count ])))%I.

  Local Lemma wp_stock_trail_relocate_extent ρ (first last source : ptr) count K :
    _local ρ "__first" = first -> _local ρ "__last" = last ->
    is_Some (size_of σ Tint) -> has_type_prop (Vint count) Tlong ->
    let R := stock_trail_relocate_rangeR first last source count in
    R ** (R -* K (Vint count) (FreeTemps.id >*> FreeTemps.id)%free)
    |-- wp_operand stock_propagation_tu ρ stock_trail_relocate_extent K.
  Proof.
    intros Hfirst Hlast Hsize Hcount R. iIntros "((HF & HL) & HK)".
    iDestruct (observe (has_type (Vptr source) stock_trail_int_pointer) with "HF") as "#Hfirst".
    iDestruct (observe (has_type (Vptr (source .[ Tint ! count ])) stock_trail_int_pointer)
      with "HL") as "#Hlast".
    unfold stock_trail_relocate_extent. iApply wp_operand_binop; [reflexivity|].
    iApply eval2_intro. iSplit.
    - iApply (wp_stock_trail_relocate_pointer with "[$HL HF HK]"); [exact Hlast|].
      iIntros "HL". iApply (wp_stock_trail_relocate_pointer with "[$HF HL HK]"); [exact Hfirst|].
      iIntros "HF". iExists (Vint count). iSplitR.
      + iSplitR; [iApply (stock_libcpp_vector_extent_sub_in stock_propagation_tu Tint _ _ with "[$Hlast $Hfirst]");
          assumption || reflexivity|done].
      + iApply ("HK" with "[$HF $HL]").
    - iApply (wp_stock_trail_relocate_pointer with "[$HF HL HK]"); [exact Hfirst|].
      iIntros "HF". iApply (wp_stock_trail_relocate_pointer with "[$HL HF HK]"); [exact Hlast|].
      iIntros "HL". iExists (Vint count). iSplitR.
      + iSplitR; [iApply (stock_libcpp_vector_extent_sub_in stock_propagation_tu Tint _ _ with "[$Hlast $Hfirst]");
          assumption || reflexivity|done].
      + iApply ("HK" with "[$HF $HL]").
  Qed.

  Local Lemma stock_relocate_ulong z :
    0 <= z <= 18446744073709551615 -> has_type_prop (Vint z) Tulong.
  Proof. rewrite -has_int_type /bitsize.bound /bitsize.min_val /=. lia. Qed.

  Theorem wp_stock_trail_relocate_bytes ρ (first last source : ptr) count K :
    _local ρ "__first" = first -> _local ρ "__last" = last ->
    size_of σ Tint = Some 4%N -> 0 <= count <= stock_trail_max_size ->
    let R := stock_trail_relocate_rangeR first last source count in
    R ** (Forall ft, [| ft_nop stock_propagation_tu ft |] -* R -* K (Vint (4 * count)) ft)
    |-- wp_operand stock_propagation_tu ρ stock_trail_relocate_bytes K.
  Proof.
    intros Hfirst Hlast Hsize Hcount R.
    assert (Hlong : has_type_prop (Vint count) Tlong).
    { rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=.
      unfold stock_trail_max_size in Hcount. lia. }
    assert (Hbytes : 0 <= 4 * count <= 18446744073709551615).
    { unfold stock_trail_max_size in Hcount. lia. }
    unfold stock_trail_relocate_bytes.
    iApply (wp_stock_heap_unsigned_binop_in stock_propagation_tu _ Bmul _ _ 4 count Tulong Tulong (Vint (4 * count)) R);
      [reflexivity|reflexivity|eexists; split; reflexivity| | |].
    - eapply eval_mul.
      + apply stock_relocate_ulong. lia.
      + apply stock_relocate_ulong. lia.
      + cbn [arith_as]. symmetry. apply to_unsigned_bits_id. cbn. lia.
      + change (has_type_prop (Vint (4 * count)) Tulong). apply stock_relocate_ulong. lia.
    - intros Ke. iIntros "[HR HK]". unfold stock_trail_relocate_sizeof.
      iApply wp_operand_sizeof. iExists 4%N. iSplitR; [done|].
      iSplitR; [iPureIntro; apply stock_relocate_ulong; lia|].
      iApply ("HK" with "[%] HR"). apply ft_nop_id.
    - intros Ke. iIntros "[HR HK]". unfold stock_trail_relocate_count.
      iApply wp_operand_cast_integral.
      iApply (wp_stock_trail_relocate_extent with "[$HR HK]");
        [exact Hfirst|exact Hlast|rewrite Hsize; eexists; reflexivity|exact Hlong|].
      iIntros "HR". iExists (Vint count). iSplitR.
      + iPureIntro. unfold conv_int. split; [exact Hlong|].
        cbn [representation_type]. unfold to_unsigned.
        f_equal. symmetry. apply Z.mod_small. cbn. lia.
      + iApply ("HK" with "[%] HR"). repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.
End TrailRelocationBytes.

Section TrailRelocationCopy.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_trail_relocate_address ρ local (arg address : ptr) K :
    _local ρ local = arg ->
    let A := (arg |-> primR stock_trail_int_pointer 1$m (Vptr address))%I in
    denoteModule stock_propagation_tu **
    reference_to stock_trail_to_address_type (_global stock_trail_to_address_name) ** A **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* A -* K (Vptr address) ft)
    |-- wp_operand stock_propagation_tu ρ (stock_trail_relocate_address local) K.
  Proof.
    intros Hlocal A. unfold stock_trail_relocate_address.
    apply wp_stock_trail_address_call.
    intros Ke. apply wp_stock_trail_relocate_pointer, Hlocal.
  Qed.

  Definition stock_trail_memcpy_symbols :=
    (denoteModule stock_propagation_tu **
     reference_to stock_trail_to_address_type (_global stock_trail_to_address_name) **
     reference_to stock_level_memcpy_type (_global stock_level_memcpy_name))%I.

  Definition stock_trail_relocate_argsR (first last result source dest : ptr) count :=
    (stock_trail_relocate_rangeR first last source count **
     result |-> primR stock_trail_int_pointer 1$m (Vptr dest))%I.

  Lemma stock_trail_void_cast (p : ptr) :
    has_type (Vptr p) stock_trail_int_pointer |--
    has_type (Vptr p) stock_level_void_pointer ** has_type (Vptr p) stock_level_const_void_pointer.
  Proof.
    iIntros "#Ht". iDestruct (has_type_ptr_valid with "Ht") as "#Hv".
    unfold stock_level_void_pointer, stock_level_const_void_pointer.
    rewrite !has_type_ptr'. iFrame "Hv".
    iSplitR; iPureIntro; exists 1%N; split.
    - apply align_of_void.
    - apply aligned_ptr_min.
    - rewrite align_of_qualified. apply align_of_void.
    - apply aligned_ptr_min.
  Qed.

  Local Lemma wp_stock_trail_memcpy_args ρ (first last result source dest : ptr) count K :
    _local ρ "__first" = first -> _local ρ "__last" = last -> _local ρ "__result" = result ->
    size_of σ Tint = Some 4%N -> 0 <= count <= stock_trail_max_size ->
    let P := stock_trail_relocate_argsR first last result source dest count in
    let D pd := (pd |-> primR stock_level_void_pointer 1$m (Vptr dest))%I in
    let S ps := (ps |-> primR stock_level_void_pointer 1$m (Vptr source))%I in
    let N pn := (pn |-> primR Tulong 1$m (Vint (4 * count)))%I in
    stock_trail_memcpy_symbols ** P **
    (Forall (pd ps pn : ptr) ft, [| ft_nop stock_propagation_tu ft |] -* P -* D pd -* S ps -* N pn -* K [pd; ps; pn] ft)
    |-- WPE.nd_seqs' 3
      [call.wp_arg stock_propagation_tu ρ stock_level_void_pointer stock_trail_relocate_copy_dest;
       call.wp_arg stock_propagation_tu ρ stock_level_const_void_pointer stock_trail_relocate_copy_source;
       call.wp_arg stock_propagation_tu ρ Tulong stock_trail_relocate_bytes] K.
  Proof.
    intros Hfirst Hlast Hresult Hsize Hcount P D S N. iIntros "(#HSymbols & HP & HK)".
    iApply (wp_stock_construct_three_args_in stock_propagation_tu _ _ _ (stock_trail_memcpy_symbols ** P)%I D S N
      with "[$HSymbols $HP HK]").
    - intros Ka. iIntros "((#(Hmod & Haddr & Hfn) & HR & Hresult) & HK)". iIntros (pd).
      iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
      unfold stock_trail_relocate_copy_dest. iApply wp_operand_explicit_cast.
      iApply wp_operand_cast_noop. iApply wp_operand_cast_bitcast.
      iDestruct (observe (has_type (Vptr dest) stock_trail_int_pointer) with "Hresult") as "#Ht".
      iDestruct (stock_trail_void_cast with "Ht") as "[#Hvoid _]".
      iApply (wp_stock_trail_relocate_address with "[$Hmod $Haddr $Hresult HR HK]"); [exact Hresult|].
      iIntros (ft Hft) "Hresult". iFrame "Hvoid". iIntros "Hslot".
      iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hslot".
      iApply ("HK" with "[%] [$Hmod $Haddr $Hfn $HR $Hresult] Hslot"). exact Hft.
    - intros Ka. iIntros "((#(Hmod & Haddr & Hfn) & (HF & HL) & Hresult) & HK)". iIntros (ps).
      iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
      unfold stock_trail_relocate_copy_source. iApply wp_operand_cast_bitcast.
      iDestruct (observe (has_type (Vptr source) stock_trail_int_pointer) with "HF") as "#Ht".
      iDestruct (stock_trail_void_cast with "Ht") as "[_ #Hvoid]".
      iApply (wp_stock_trail_relocate_address with "[$Hmod $Haddr $HF HL Hresult HK]"); [exact Hfirst|].
      iIntros (ft Hft) "HF". iFrame "Hvoid". iIntros "Hslot".
      iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hslot".
      iApply ("HK" with "[%] [$Hmod $Haddr $Hfn $HF $HL $Hresult] Hslot"). exact Hft.
    - intros Ka. iIntros "((#HSymbols & HR & Hresult) & HK)". iIntros (pn).
      iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
      iApply (wp_stock_trail_relocate_bytes with "[$HR Hresult HK]");
        [exact Hfirst|exact Hlast|exact Hsize|exact Hcount|].
      iIntros (ft Hft) "HR Hslot". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hslot".
      iApply ("HK" with "[%] [$HSymbols $HR $Hresult] Hslot"). exact Hft.
    - iIntros (pd ps pn ft Hft) "[_ HP] HD HS HN".
      iApply ("HK" with "[%] HP HD HS HN"). exact Hft.
  Qed.

  Theorem wp_stock_trail_relocate_copy ρ (first last result source dest : ptr) count (Before After : mpred) K :
    _local ρ "__first" = first -> _local ρ "__last" = last -> _local ρ "__result" = result ->
    size_of σ Tint = Some 4%N -> 0 <= count <= stock_trail_max_size ->
    stock_level_memcpy_success dest source (4 * count) Before After ->
    let P := stock_trail_relocate_argsR first last result source dest count in
    stock_trail_memcpy_symbols ** P ** Before **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* P -* After -* K (Vptr dest) ft)
    |-- wp_operand stock_propagation_tu ρ stock_trail_relocate_copy K.
  Proof.
    intros Hfirst Hlast Hresult Hsize Hcount Hcopy P.
    iIntros "(#HSymbols & HP & HBefore & HK)".
    iDestruct "HSymbols" as "(#Hmod & #Haddr & #Hfn)".
    unfold stock_trail_relocate_copy. iApply wp_operand_call. unfold wp_call.
    iIntros "%Hmodel". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_builtin2fun_cpp. iApply wp_lval_global.
    cbn [read_decl]. iSplitR; [rewrite -(reference_to_erase stock_level_memcpy_type); iExact "Hfn"|].
    iExists (_global stock_level_memcpy_name). iSplitR; [done|].
    iApply (wp_stock_trail_memcpy_args with "[$Hmod $Haddr $Hfn $HP HBefore HK]");
      [exact Hfirst|exact Hlast|exact Hresult|exact Hsize|exact Hcount|].
    iIntros (pd ps pn ft Hft) "HP HD HS HN". iNext.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_trail_memcpy_in_tu with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_level_memcpy_ast f_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok stock_propagation_tu Hmodel stock_level_memcpy_ast
      (_global stock_level_memcpy_name) with "Hcode") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_memcpy_func_in stock_propagation_tu pd ps pn dest source (4 * count) Before After
      with "[$HBefore $HD $HS $HN HP HK]"); [exact Hcopy|].
    iIntros (rp) "HD HS HN HAfter HR".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_propagation_tu
        (zip_with (fun '(ty, _) p => (ty, p))
          [(stock_level_void_pointer, stock_trail_relocate_copy_dest);
           (stock_level_const_void_pointer, stock_trail_relocate_copy_source);
           (Tulong, stock_trail_relocate_bytes)] [pd; ps; pn])) =
      (FreeTemps.delete None Tulong pn >*>
        (FreeTemps.delete None stock_level_const_void_pointer ps >*>
          (FreeTemps.delete None stock_level_void_pointer pd >*> FreeTemps.id)))%free) by reflexivity.
    rewrite Hdestroy -!interp_intro_seq -!interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "HN". iFrame "HN".
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "HS". iFrame "HS".
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "HD". iFrame "HD".
    iApply interp_intro_id. rewrite operand_receive.unlock. iExists (Vptr dest).
    iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "HR". iFrame "HR".
    iApply ("HK" with "[%] HP HAfter"). repeat apply ft_nop_seq; try exact Hft; apply ft_nop_id.
  Qed.
End TrailRelocationCopy.

Section TrailRelocationBody.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** The ordinary runtime implementation runs the bulk copy on the
      existing range and preserves the caller's four parameter cells. *)
  Theorem wp_stock_trail_relocate_runtime (alloc allocator first last result source dest : ptr)
      count qr qm qd (Before After : mpred) (Q : ptr -> epred) :
    size_of σ Tint = Some 4%N -> 0 <= count <= stock_trail_max_size ->
    stock_trail_consteval_false ->
    stock_level_memcpy_success dest source (4 * count) Before After ->
    let A := (alloc |-> primR stock_trail_allocator_ref 1$m (Vref allocator))%I in
    let P := stock_trail_relocate_argsR first last result source dest count in
    let R := stock_trail_relocate_traitsR qr qm qd in
    denoteModule stock_propagation_tu ** stock_trail_consteval_symbols ** stock_trail_memcpy_symbols ** A ** P ** R ** Before **
    (Forall rp : ptr, A -* P -* R -* After -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_fptr stock_trail_relocate_type (_global stock_trail_relocate_name) [alloc; first; last; result] Q.
  Proof.
    intros Hsize Hcount Hruntime Hcopy A P R.
    set (Done := (Forall rp : ptr, A -* P -* R -* After -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)%I).
    set (Frame := (stock_trail_consteval_symbols ** stock_trail_memcpy_symbols ** A ** P ** R ** Before ** Done)%I).
    destruct stock_trail_relocate_in_tu as [fallback Hsymbol].
    iIntros "[#Hmod HF]".
    iDestruct (observe [| stock_propagation_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iDestruct (denoteModule_denoteSymbol _ _ _ Hsymbol with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_trail_relocate_ast f_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok stock_propagation_tu Hmodel (stock_trail_relocate_ast fallback)
      (_global stock_trail_relocate_name) with "Hcode") as "Hentry".
    iApply "Hentry".
    iApply wp_func_intro. unfold stock_trail_relocate_ast. cbn. iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [HF]"); [iIntros (rt); iApply Kmeth_to_Kcleanup|].
    do 3 iApply wp_stock_trail_allocator_skip_decl.
    iApply (wp_block_if _ _ _ _ _ _ _ false Frame Frame with "HF").
    - intros Ke. iIntros "((#Hconst & #Hcopy & HA & HP & HR & HB & HD) & HK)".
      iApply (wp_stock_trail_relocate_guard with "[$Hconst $HR HA HP HB HD HK]"); [exact Hruntime|].
      iIntros (ft Hft) "HR".
      iApply ("HK" with "[%] [$Hconst $Hcopy $HA $HP $HR $HB $HD]"). exact Hft.
    - discriminate.
    - intros _. iIntros "(#Hconst & #Hcopy & HA & HP & HR & HB & HD)". iApply wp_seq.
      iApply (wp_block_expr_prval_val _ _ _ _ _ (Vptr dest)
        (stock_trail_memcpy_symbols ** P ** Before ** A ** R ** Done)%I
        (P ** After ** A ** R ** Done)%I with "[$Hcopy $HP $HB $HA $HR $HD]");
        [reflexivity|reflexivity| |].
      + intros Ke. iIntros "((#Hcopy & HP & HB & HA & HR & HD) & HK)".
        iApply (wp_stock_trail_relocate_copy _ first last result source dest count Before After
          with "[$Hcopy $HP $HB HA HR HD HK]");
          [reflexivity|reflexivity|reflexivity|exact Hsize|exact Hcount|exact Hcopy|].
        iIntros (ft Hft) "HP HT". iApply ("HK" with "[%] [$HP $HT $HA $HR $HD]"). exact Hft.
      + iIntros "(HP & HT & HA & HR & HD)". iApply wp_block_nil.
        rewrite /Kseq /Kseq_inner /=. iApply wp_block_nil.
        iApply (Kmeth_void_normal Q (A ** P ** R ** After)%I with "[$HA $HP $HR $HT HD]").
        iIntros (rp) "(HA & HP & HR & HT) Hret". iApply ("HD" with "HA HP HR HT Hret").
  Qed.
End TrailRelocationBody.

Definition stock_trail_split_ref := Tref stock_trail_split_buffer_type.

Definition stock_trail_swap_name : obj_name :=
  Nscoped stock_trail_vector_class
    (Nfunction function_qualifiers.N "__swap_out_circular_buffer" [stock_trail_split_ref]).
Definition stock_trail_swap_split_field field :=
  Emember false (Evar "__v" stock_trail_split_ref) (field_name.Id field) false stock_trail_int_pointer.
Definition stock_trail_swap_extent := stock_vector_extent false stock_trail_vector_class Tint.
Definition stock_trail_swap_new_begin :=
  Ebinop Bsub (Ecast Cl2r (stock_trail_swap_split_field "__begin_")) stock_trail_swap_extent stock_trail_int_pointer.
Definition stock_trail_swap_new_begin_decl :=
  Sdecl [Dvar "__new_begin" stock_trail_int_pointer (Some stock_trail_swap_new_begin)].

Lemma stock_trail_swap_new_begin_in_tu :
  (match stock_propagation_tu.(symbols) !! stock_trail_swap_name with
   | Some (Omethod m) =>
     match m_body m with Some (UserDefined (Sseq ss)) => nth_error ss 1 | _ => None end
   | _ => None
   end) = Some stock_trail_swap_new_begin_decl.
Proof. vm_compute. reflexivity. Qed.

Section RelocationDestination.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_trail_swap_split_argR (arg split : ptr) q :=
    (arg |-> primR stock_trail_split_ref q$m (Vref split))%I.
  Definition stock_trail_swap_split_fieldR (split value : ptr) field q :=
    (stock_trail_split_field_ptr split field |-> primR stock_trail_int_pointer q$m (Vptr value))%I.

  Lemma wp_stock_trail_swap_split_var ρ (arg split : ptr) q K :
    _local ρ "__v" = arg ->
    let A := stock_trail_swap_split_argR arg split q in
    A ** (A -* K split FreeTemps.id)
    |-- wp_lval stock_propagation_tu ρ (Evar "__v" stock_trail_split_ref) K.
  Proof.
    intros Hlocal A. iIntros "[HA HK]".
    iApply wp_lval_var. rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iExists split. iSplit.
    - iExists (cQp.mk false q). iFrame "HA".
    - iApply ("HK" with "HA").
  Qed.

  Local Lemma wp_stock_trail_swap_split_read ρ (arg split value : ptr) field qa qs qf K :
    _local ρ "__v" = arg ->
    let A := stock_trail_swap_split_argR arg split qa in
    let S := (split |-> structR stock_trail_split_buffer_class qs$m)%I in
    let F := stock_trail_swap_split_fieldR split value field qf in
    A ** S ** F ** (A -* S -* F -* K (Vptr value) FreeTemps.id)
    |-- wp_operand stock_propagation_tu ρ (Ecast Cl2r (stock_trail_swap_split_field field)) K.
  Proof.
    intros Hlocal A S F. iIntros "(HA & HS & HF & HK)".
    unfold stock_trail_swap_split_field. iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_member; [reflexivity|].
    iApply wp_glval_lval; [reflexivity|].
    iApply (wp_stock_trail_swap_split_var with "[$HA HS HF HK]"); [exact Hlocal|].
    iIntros "HA". cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to stock_trail_int_pointer _) with "HF") as "#Hfield".
    iSplitR; [iExact "Hfield"|].
    iExists (Vptr value). iSplit.
    - iExists (cQp.mk false qf). iFrame "HF".
    - iApply ("HK" with "HA HS HF").
  Qed.

  Definition stock_trail_swap_destinationR (arg split dest : ptr) qa qs qf count :=
    (stock_trail_swap_split_argR arg split qa **
     split |-> structR stock_trail_split_buffer_class qs$m **
     stock_trail_swap_split_fieldR split (dest .[ Tint ! count ]) "__begin_" qf)%I.

  Local Lemma stock_trail_swap_eval_dest (dest : ptr) count :
    is_Some (size_of σ Tint) -> has_type_prop (Vint count) Tlong ->
    has_type (Vptr (dest .[ Tint ! count ])) stock_trail_int_pointer ** valid_ptr dest
    |-- eval_binop stock_propagation_tu Bsub stock_trail_int_pointer Tlong stock_trail_int_pointer
      (Vptr (dest .[ Tint ! count ])) (Vint count) (Vptr dest).
  Proof.
    intros Hsize Hlong. iIntros "[#Hbegin #Hdest]". iRight.
    iApply (eval_ptr_int_sub stock_propagation_tu int_rank.Ilong Signed
      (dest .[ Tint ! count ]) dest count Tint); [exact Hsize| |].
    { change (dest = (dest .[ Tint ! count ]) .[ Tint ! (-count) ]).
      rewrite o_sub_sub. replace (count + -count) with 0 by lia.
      symmetry. apply offset_ptr_sub_0, Hsize. }
    iFrame "Hbegin Hdest". rewrite (has_type_nonptr (Vint count) Tlong) //.
  Qed.

  Theorem wp_stock_trail_swap_new_begin ρ (vec arg split source dest : ptr) qo qb qe qa qs qf count K :
    _this ρ = vec -> _local ρ "__v" = arg ->
    is_Some (size_of σ Tint) -> 0 <= count <= stock_trail_max_size ->
    let V := stock_libcpp_vector_extentR stock_trail_vector_class Tint vec source qo qb qe count in
    let S := stock_trail_swap_destinationR arg split dest qa qs qf count in
    V ** S ** valid_ptr dest **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* V -* S -* K (Vptr dest) ft)
    |-- wp_operand stock_propagation_tu ρ stock_trail_swap_new_begin K.
  Proof.
    intros Hthis Hlocal Hsize Hcount V S.
    assert (Hlong : has_type_prop (Vint count) Tlong).
    { rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=.
      unfold stock_trail_max_size in Hcount. lia. }
    iIntros "(HV & (HA & HS & HF) & #Hdest & HK)".
    iDestruct (observe (has_type (Vptr (dest .[ Tint ! count ])) stock_trail_int_pointer)
      with "HF") as "#Hbegin".
    unfold stock_trail_swap_new_begin. iApply wp_operand_binop; [reflexivity|].
    iApply eval2_intro. iSplit.
    - iApply (wp_stock_trail_swap_split_read with "[$HA $HS $HF HV HK]"); [exact Hlocal|].
      iIntros "HA HS HF". unfold stock_trail_swap_extent.
      iApply (wp_stock_vector_extent_in stock_propagation_tu false stock_trail_vector_class Tint
        with "[$HV HA HS HF HK]"); [reflexivity|exact Hthis|exact Hsize|exact Hlong|].
      iIntros "HV". iExists (Vptr dest). iSplitR.
      + iSplitR; [iApply (stock_trail_swap_eval_dest with "[$Hbegin $Hdest]"); assumption|done].
      + iApply ("HK" with "[%] HV [$HA $HS $HF]").
        repeat apply ft_nop_seq; apply ft_nop_id.
    - unfold stock_trail_swap_extent.
      iApply (wp_stock_vector_extent_in stock_propagation_tu false stock_trail_vector_class Tint
        with "[$HV HA HS HF HK]"); [reflexivity|exact Hthis|exact Hsize|exact Hlong|].
      iIntros "HV".
      iApply (wp_stock_trail_swap_split_read with "[$HA $HS $HF HV HK]"); [exact Hlocal|].
      iIntros "HA HS HF". iExists (Vptr dest). iSplitR.
      + iSplitR; [iApply (stock_trail_swap_eval_dest with "[$Hbegin $Hdest]"); assumption|done].
      + iApply ("HK" with "[%] HV [$HA $HS $HF]").
        repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Theorem wp_stock_trail_swap_new_begin_decl ρ (vec arg split source dest : ptr)
      qo qb qe qa qs qf count rest (K : Kpred) :
    _this ρ = vec -> _local ρ "__v" = arg ->
    is_Some (size_of σ Tint) -> 0 <= count <= stock_trail_max_size ->
    let V := stock_libcpp_vector_extentR stock_trail_vector_class Tint vec source qo qb qe count in
    let S := stock_trail_swap_destinationR arg split dest qa qs qf count in
    V ** S ** valid_ptr dest **
    (Forall cursor : ptr, V -* S -* cursor |-> primR stock_trail_int_pointer 1$m (Vptr dest) -*
      wp_block stock_propagation_tu (Rbind "__new_begin" cursor ρ) rest
        (Kfree stock_propagation_tu (FreeTemps.id >*>
          FreeTemps.delete (Some "__new_begin"%pstring) stock_trail_int_pointer cursor)%free K))
    |-- wp_block stock_propagation_tu ρ (stock_trail_swap_new_begin_decl :: rest) K.
  Proof.
    intros Hthis Hlocal Hsize Hcount V S. iIntros "(HV & HS & #Hdest & HK)".
    unfold stock_trail_swap_new_begin_decl. rewrite wp_block_unfold wp_decls_eq /=.
    iModIntro. iNext. iIntros (cursor).
    iApply wp_initialize_unqualified_intro_val; [reflexivity|reflexivity|reflexivity|].
    iApply (wp_stock_trail_swap_new_begin with "[$HV $HS $Hdest HK]");
      [exact Hthis|exact Hlocal|exact Hsize|exact Hcount|].
    iIntros (ft Hft) "HV HS HC". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "HC".
    iApply Hft. do 2 iModIntro. iNext. iModIntro.
    iApply ("HK" with "HV HS HC").
  Qed.
End RelocationDestination.

Definition stock_trail_swap_relocate_first :=
  stock_trail_address_call (indexed_buffer_read_on false stock_trail_vector_class Tint "__begin_").
Definition stock_trail_swap_relocate_last :=
  stock_trail_address_call (indexed_buffer_read_on false stock_trail_vector_class Tint "__end_").
Definition stock_trail_swap_relocate_result :=
  stock_trail_address_call (stock_trail_relocate_pointer "__new_begin").
Definition stock_trail_swap_relocate :=
  Ecall (Ecast Cfun2ptr (Eglobal stock_trail_relocate_name stock_trail_relocate_type))
    [stock_trail_allocator; stock_trail_swap_relocate_first; stock_trail_swap_relocate_last;
     stock_trail_swap_relocate_result].

Lemma stock_trail_swap_relocation_in_tu :
  (match stock_propagation_tu.(symbols) !! stock_trail_swap_name with
   | Some (Omethod m) =>
     match m_body m with Some (UserDefined (Sseq ss)) => nth_error ss 2 | _ => None end
   | _ => None
   end) = Some (Sexpr stock_trail_swap_relocate).
Proof. vm_compute. reflexivity. Qed.

Section RelocationCall.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_trail_swap_address_symbols :=
    (denoteModule stock_propagation_tu **
     reference_to stock_trail_to_address_type (_global stock_trail_to_address_name))%I.

  Definition stock_trail_swap_relocateR (vec cursor source dest : ptr) qo qc qb qe count :=
    (stock_trail_allocatorR vec qo qc **
     stock_trail_beginR vec source qb **
     stock_trail_endR vec (source .[ Tint ! count ]) qe **
     cursor |-> primR stock_trail_int_pointer 1$m (Vptr dest))%I.

  Local Lemma wp_stock_trail_swap_address_arg ρ e (value : ptr) (P : mpred) :
    (forall Ke, P ** (P -* Ke (Vptr value) FreeTemps.id) |-- wp_operand stock_propagation_tu ρ e Ke) ->
    stock_construct_arg_in stock_propagation_tu (stock_trail_swap_address_symbols ** P)%I
      (fun slot => (slot |-> primR stock_trail_int_pointer 1$m (Vptr value))%I)
      (call.wp_arg stock_propagation_tu ρ stock_trail_int_pointer (stock_trail_address_call e)).
  Proof.
    intros Hexpr K. iIntros "((#HS & HP) & HK)".
    iDestruct "HS" as "[#Hmod #Haddr]". iIntros (slot).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    iApply (wp_stock_trail_address_call ρ e value P with "[$Hmod $Haddr $HP HK]"); [exact Hexpr|].
    iIntros (ft Hft) "HP Harg". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg".
    iApply ("HK" with "[%] [$Hmod $Haddr $HP] Harg"). exact Hft.
  Qed.

  Local Lemma wp_stock_trail_swap_relocate_args ρ (vec cursor source dest : ptr) qo qc qb qe count K :
    _this ρ = vec -> _local ρ "__new_begin" = cursor ->
    let P := stock_trail_swap_relocateR vec cursor source dest qo qc qb qe count in
    let A pa := (pa |-> primR stock_trail_allocator_ref 1$m (Vref (stock_trail_allocator_ptr vec)))%I in
    let R : ptr -> ptr -> mpred := fun p val => (p |-> primR stock_trail_int_pointer 1$m (Vptr val))%I in
    let last := source .[ Tint ! count ] in
    stock_trail_swap_address_symbols ** P **
    (Forall (pa pb pc pd : ptr) ft, [| ft_nop stock_propagation_tu ft |] -*
      P -* A pa -* R pb source -* R pc last -* R pd dest -* K [pa; pb; pc; pd] ft)
    |-- WPE.nd_seqs' 4
      [call.wp_arg stock_propagation_tu ρ stock_trail_allocator_ref stock_trail_allocator;
       call.wp_arg stock_propagation_tu ρ stock_trail_int_pointer stock_trail_swap_relocate_first;
       call.wp_arg stock_propagation_tu ρ stock_trail_int_pointer stock_trail_swap_relocate_last;
       call.wp_arg stock_propagation_tu ρ stock_trail_int_pointer stock_trail_swap_relocate_result] K.
  Proof.
    intros Hthis Hlocal P A R last. iIntros "(#HSymbols & HP & HK)".
    iApply (wp_stock_relocate_four_args_in stock_propagation_tu _ _ _ _ (stock_trail_swap_address_symbols ** P)%I A
      (fun p => R p source) (fun p => R p last) (fun p => R p dest) with "[$HSymbols $HP HK]").
    - intros Ka. iIntros "((#HSymbols & HA & HB & HE & Hlocal) & HK)". iIntros (pa).
      iApply wp_initialize_intro. cbn [qual_norm]. iApply wp_glval_lval; [reflexivity|].
      iApply (wp_stock_trail_allocator with "[$HA HB HE Hlocal HK]"); [exact Hthis|].
      iIntros "HA Harg".
      iApply ("HK" with "[%] [$HSymbols $HA $HB $HE $Hlocal] Harg"). apply ft_nop_id.
    - apply wp_stock_trail_swap_address_arg.
      intros Ke. iIntros "(((HV & HC & #Ha) & HB & HE & Hlocal) & HK)".
      iApply (wp_stock_vector_endpoint_in stock_propagation_tu stock_trail_vector_class Tint _ vec source qo qb false "__begin_"
        with "[$HV $HB HC HE Hlocal HK]"); [reflexivity|exact Hthis|].
      iIntros "HV HB". iApply ("HK" with "[$HV $HC $Ha $HB $HE $Hlocal]").
    - apply wp_stock_trail_swap_address_arg.
      intros Ke. iIntros "(((HV & HC & #Ha) & HB & HE & Hlocal) & HK)".
      iApply (wp_stock_vector_endpoint_in stock_propagation_tu stock_trail_vector_class Tint _ vec last qo qe false "__end_"
        with "[$HV $HE HC HB Hlocal HK]"); [reflexivity|exact Hthis|].
      iIntros "HV HE". iApply ("HK" with "[$HV $HC $Ha $HB $HE $Hlocal]").
    - apply wp_stock_trail_swap_address_arg.
      intros Ke. iIntros "((HA & HB & HE & Hlocal) & HK)".
      iApply (wp_stock_trail_relocate_pointer with "[$Hlocal HA HB HE HK]"); [exact Hlocal|].
      iIntros "Hlocal". iApply ("HK" with "[$HA $HB $HE $Hlocal]").
    - iIntros (pa pb pc pd ft Hft) "[_ HP] HA HB HC HD".
      iApply ("HK" with "[%] HP HA HB HC HD"). exact Hft.
  Qed.

  Definition stock_trail_swap_relocate_symbols :=
    (stock_trail_swap_address_symbols ** stock_trail_consteval_symbols ** stock_trail_memcpy_symbols **
     reference_to stock_trail_relocate_type (_global stock_trail_relocate_name))%I.

  Theorem wp_stock_trail_swap_relocate ρ (vec cursor source dest : ptr) qo qc qb qe count qr qm qd
      (Before After : mpred) K :
    _this ρ = vec -> _local ρ "__new_begin" = cursor ->
    size_of σ Tint = Some 4%N -> 0 <= count <= stock_trail_max_size ->
    stock_trail_consteval_false ->
    stock_level_memcpy_success dest source (4 * count) Before After ->
    let P := stock_trail_swap_relocateR vec cursor source dest qo qc qb qe count in
    let Traits := stock_trail_relocate_traitsR qr qm qd in
    stock_trail_swap_relocate_symbols ** P ** Traits ** Before **
    (Forall ft, [| ft_nop stock_propagation_tu ft |] -* P -* Traits -* After -* K Vvoid ft)
    |-- wp_operand stock_propagation_tu ρ stock_trail_swap_relocate K.
  Proof.
    intros Hthis Hlocal Hsize Hcount Hruntime Hcopy P Traits.
    iIntros "((#(Hmod & Haddr) & #Hconst & #Hmemcpy & #Hfn) & HP & HT & HB & HK)".
    unfold stock_trail_swap_relocate. iApply wp_operand_call. unfold wp_call.
    iIntros "%Hmodel". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_fun2ptr_cpp. iApply wp_lval_global.
    cbn [read_decl erase_qualifiers]. iSplitR; [iExact "Hfn"|].
    iExists (_global stock_trail_relocate_name). iSplitR; [done|].
    iApply (wp_stock_trail_swap_relocate_args with "[$Hmod $Haddr $HP HT HB HK]");
      [exact Hthis|exact Hlocal|].
    iIntros (pa pb pc pd ft Hft) "HP HA HF HL HD". iNext.
    iApply (wp_stock_trail_relocate_runtime pa (stock_trail_allocator_ptr vec) pb pc pd source dest
      count qr qm qd Before After with "[HA HF HL HD HT HB HP HK]");
      [exact Hsize|exact Hcount|exact Hruntime|exact Hcopy|].
    iSplitR "HA HF HL HD HT HB HP HK"; [iExact "Hmod"|].
    iSplitR "HA HF HL HD HT HB HP HK"; [iExact "Hconst"|].
    iSplitR "HA HF HL HD HT HB HP HK"; [iExact "Hmemcpy"|].
    iFrame "HA HF HL HD HT HB". iIntros (rp) "HA ((HF & HL) & HD) HT HAfter HR".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_propagation_tu
        (zip_with (fun '(ty, _) p => (ty, p))
          [(stock_trail_allocator_ref, stock_trail_allocator);
           (stock_trail_int_pointer, stock_trail_swap_relocate_first);
           (stock_trail_int_pointer, stock_trail_swap_relocate_last);
           (stock_trail_int_pointer, stock_trail_swap_relocate_result)] [pa; pb; pc; pd])) =
      (FreeTemps.delete None stock_trail_int_pointer pd >*>
        (FreeTemps.delete None stock_trail_int_pointer pc >*>
          (FreeTemps.delete None stock_trail_int_pointer pb >*>
            (FreeTemps.delete None stock_trail_allocator_ref pa >*> FreeTemps.id))))%free) by reflexivity.
    rewrite Hdestroy -!interp_intro_seq -!interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "HD". iFrame "HD".
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "HL". iFrame "HL".
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "HF". iFrame "HF".
    iApply anyR_destroy_val_ref; [reflexivity|].
    iEval (rewrite primR_anyR) in "HA". iFrame "HA".
    iApply interp_intro_id. rewrite operand_receive.unlock. iExists Vvoid.
    iEval (rewrite -tptsto_fuzzyR_Vvoid_primR) in "HR". iFrame "HR".
    iApply ("HK" with "[%] HP HT HAfter"). repeat apply ft_nop_seq; try exact Hft; apply ft_nop_id.
  Qed.
End RelocationCall.

Section RelocationPrefix.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** Starting after the annotation, compute the new begin and use it
      as the destination of the native relocation call. *)
  Theorem wp_stock_trail_swap_relocate_prefix ρ (vec arg split source dest : ptr)
      qo qc qb qe qa qs qf count qr qm qd (Before After : mpred) rest (K : Kpred) :
    _this ρ = vec -> _local ρ "__v" = arg ->
    size_of σ Tint = Some 4%N -> 0 <= count <= stock_trail_max_size ->
    stock_trail_consteval_false ->
    stock_level_memcpy_success dest source (4 * count) Before After ->
    let V := stock_libcpp_vector_extentR stock_trail_vector_class Tint vec source qo qb qe count in
    let S := stock_trail_swap_destinationR arg split dest qa qs qf count in
    let C := (stock_trail_capacity_address vec |-> structR stock_trail_capacity_class qc$m **
      reference_to (Tnamed stock_trail_allocator_class) (stock_trail_allocator_ptr vec))%I in
    let Traits := stock_trail_relocate_traitsR qr qm qd in
    V ** S ** C ** Traits ** valid_ptr dest ** stock_trail_swap_relocate_symbols ** Before **
    (Forall cursor : ptr, stock_trail_swap_relocateR vec cursor source dest qo qc qb qe count -*
      S -* Traits -* After -*
      wp_block stock_propagation_tu (Rbind "__new_begin" cursor ρ) rest
        (Kfree stock_propagation_tu (FreeTemps.id >*>
          FreeTemps.delete (Some "__new_begin"%pstring) stock_trail_int_pointer cursor)%free K))
    |-- wp_block stock_propagation_tu ρ
      (stock_trail_swap_new_begin_decl :: Sexpr stock_trail_swap_relocate :: rest) K.
  Proof.
    intros Hthis Hlocal Hsize Hcount Hruntime Hcopy V S C Traits.
    assert (Hsize_some : is_Some (size_of σ Tint)) by (rewrite Hsize; eexists; reflexivity).
    iIntros "(HV & HS & HC & HT & #Hdest & #HSymbols & HB & HK)".
    iApply (wp_stock_trail_swap_new_begin_decl with "[$HV $HS $Hdest HC HT HB HK]");
      [exact Hthis|exact Hlocal|exact Hsize_some|exact Hcount|].
    iIntros (cursor) "[HV HE] HS Hcursor". iDestruct "HC" as "[HC #Ha]".
    iEval (unfold indexed_bufferR; rewrite _at_sep _at_offsetR) in "HV".
    iDestruct "HV" as "[HV HBegin]".
    set (P := stock_trail_swap_relocateR vec cursor source dest qo qc qb qe count).
    set (Done := (Forall c : ptr, stock_trail_swap_relocateR vec c source dest qo qc qb qe count -*
      S -* Traits -* After -*
      wp_block stock_propagation_tu (Rbind "__new_begin" c ρ) rest
        (Kfree stock_propagation_tu (FreeTemps.id >*>
          FreeTemps.delete (Some "__new_begin"%pstring) stock_trail_int_pointer c)%free K))%I).
    iAssert P with "[$HV $HC $Ha $HBegin $HE $Hcursor]" as "HP".
    iApply (wp_block_expr_prval_val _ _ _ _ _ Vvoid
      (stock_trail_swap_relocate_symbols ** P ** Traits ** Before ** S ** Done)%I
      (P ** Traits ** After ** S ** Done)%I with "[$HSymbols $HP $HT $HB $HS $HK]");
      [reflexivity|reflexivity| |].
    - intros Ke. iIntros "((#HSymbols & HP & HT & HB & HS & HD) & HK)".
      iApply (wp_stock_trail_swap_relocate _ vec cursor source dest qo qc qb qe count qr qm qd Before After
        with "[$HSymbols $HP $HT $HB HS HD HK]");
        [exact Hthis|reflexivity|exact Hsize|exact Hcount|exact Hruntime|exact Hcopy|].
      iIntros (ft Hft) "HP HT HA". iApply ("HK" with "[%] [$HP $HT $HA $HS $HD]"). exact Hft.
    - iIntros "(HP & HT & HA & HS & HD)". iApply ("HD" with "HP HS HT HA").
  Qed.
End RelocationPrefix.
