From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From skylabs.lang.cpp.logic Require Import builtins.
From skylabs.lang.cpp.parser Require Import type.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockQueueCallerProof
  StockScoreHeapProof StockScoreRemovalProof StockScoreShrinkProof StockControlVectorProof StockLevelMoveProof
  StockControlTransactionProof StockControlConstructProof StockControlLimitsProof StockLevelAllocatorProof.

Open Scope Z_scope.

Definition stock_level_relocate_name : obj_name :=
  Ninst (Nscoped "std::__1"%cpp_name (Nfunction function_qualifiers.N
    "__uninitialized_allocator_relocate"
    [stock_level_allocator_ref; stock_level_pointer; stock_level_pointer; stock_level_pointer]))
    [Atype stock_level_allocator_type; Atype stock_level_pointer].

Definition stock_level_trivial_relocation : obj_name :=
  Nscoped (Ninst "std::__1::integral_constant"%cpp_name [Atype Tbool; Avalue (Eint 1 Tbool)]) (Nid "value").
Definition stock_level_allocator_trait trait : obj_name :=
  Ninst (Nscoped "std::__1"%cpp_name (Nid trait))
    [Atype stock_level_allocator_type; Atype stock_level_type].
Definition stock_level_trivial_move := stock_level_allocator_trait "__allocator_has_trivial_move_construct_v".
Definition stock_level_trivial_destroy := stock_level_allocator_trait "__allocator_has_trivial_destroy_v".

Definition stock_level_relocate_negate name :=
  Eunop Unot (Ecast Cl2r (Eglobal name (Tconst Tbool))) Tbool.
Definition stock_level_relocate_guard :=
  Eseqor (Eseqor (Eseqor stock_level_constant_evaluated
    (stock_level_relocate_negate stock_level_trivial_relocation))
    (stock_level_relocate_negate stock_level_trivial_move))
    (stock_level_relocate_negate stock_level_trivial_destroy).

Definition stock_level_memcpy_name : obj_name := Nglobal (Nid "__builtin_memcpy").
Definition stock_level_void_pointer := Tptr Tvoid.
Definition stock_level_const_void_pointer := Tptr (Tconst Tvoid).
Definition stock_level_memcpy_type :=
  Tfunction (@FunctionType type CC_C Ar_Definite stock_level_void_pointer
    [stock_level_void_pointer; stock_level_const_void_pointer; Tulong]).
Definition stock_level_memcpy_ast :=
  Build_Func stock_level_void_pointer
    [(localname.anon 0, stock_level_void_pointer); (localname.anon 1, stock_level_const_void_pointer);
     (localname.anon 2, Tulong)] CC_C Ar_Definite exception_spec.NoThrow (Some (Builtin "__builtin_memcpy")).

Definition stock_level_relocate_pointer local := Ecast Cl2r (Evar local stock_level_pointer).
Definition stock_level_address_call expr :=
  Ecall (Ecast Cfun2ptr (Eglobal stock_level_to_address_name stock_level_to_address_type)) [expr].
Definition stock_level_relocate_address local := stock_level_address_call (stock_level_relocate_pointer local).
Definition stock_level_relocate_extent :=
  Ebinop Bsub (stock_level_relocate_pointer "__last") (stock_level_relocate_pointer "__first") Tlong.
Definition stock_level_relocate_count := Ecast (Cintegral Tulong) stock_level_relocate_extent.
Definition stock_level_relocate_sizeof :=
  Esizeof (inl (@ParserType.Tunary_xform "remove_cv"%bs stock_level_type stock_level_type)) Tulong.
Definition stock_level_relocate_bytes := Ebinop Bmul stock_level_relocate_sizeof stock_level_relocate_count Tulong.
Definition stock_level_relocate_copy_dest :=
  Eexplicit_cast cast_style.static stock_level_void_pointer
    (Ecast (Cnoop stock_level_void_pointer)
      (Ecast (Cbitcast stock_level_void_pointer) (stock_level_relocate_address "__result"))).
Definition stock_level_relocate_copy_source :=
  Ecast (Cbitcast stock_level_const_void_pointer) (stock_level_relocate_address "__first").
Definition stock_level_relocate_copy :=
  Ecall (Ecast (Cbuiltin2fun (Tptr stock_level_memcpy_type)) (Eglobal stock_level_memcpy_name stock_level_memcpy_type))
    [stock_level_relocate_copy_dest; stock_level_relocate_copy_source; stock_level_relocate_bytes].
Definition stock_level_relocate_copy_block := Sseq [Sexpr stock_level_relocate_copy].
Definition stock_level_relocate_type :=
  Tfunction (@FunctionType type CC_C Ar_Definite Tvoid
    [stock_level_allocator_ref; stock_level_pointer; stock_level_pointer; stock_level_pointer]).
Definition stock_level_relocate_ast fallback :=
  Build_Func Tvoid
    [("__alloc", stock_level_allocator_ref); ("__first", stock_level_pointer);
     ("__last", stock_level_pointer); ("__result", stock_level_pointer)]%pstring
    CC_C Ar_Definite exception_spec.MayThrow
    (Some (Impl (Sseq [Sdecl []; Sdecl []; Sdecl [];
      Sif None None stock_level_relocate_guard fallback stock_level_relocate_copy_block]))).

Lemma stock_level_relocate_in_tu :
  exists fallback,
    stock_decision_tu.(symbols) !! stock_level_relocate_name =
      Some (Ofunction (stock_level_relocate_ast fallback)).
Proof. eexists. vm_compute. reflexivity. Qed.

Lemma stock_level_relocate_traits_in_tu :
  let value := Some (Ovar (Tconst Tbool) (global_init.Init (Ebool true))) in
  stock_decision_tu.(symbols) !! stock_level_trivial_relocation = value /\
  stock_decision_tu.(symbols) !! stock_level_trivial_move = value /\
  stock_decision_tu.(symbols) !! stock_level_trivial_destroy = value.
Proof. vm_compute. repeat split. Qed.

Lemma stock_level_memcpy_in_tu :
  stock_decision_tu.(symbols) !! stock_level_memcpy_name = Some (Ofunction stock_level_memcpy_ast).
Proof. vm_compute. reflexivity. Qed.

Section RelocationGuard.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_level_relocate_traitR name q :=
    (_global name |-> primR Tbool (cQp.mk true q) (Vbool true))%I.

  Local Lemma wp_stock_level_relocate_negate ρ name q K :
    let R := stock_level_relocate_traitR name q in
    R ** (R -* K (Vbool false) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ (stock_level_relocate_negate name) K.
  Proof.
    intros R. iIntros "[HR HK]". unfold stock_level_relocate_negate. iApply wp_operand_unop.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_global.
    cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tbool _) with "HR") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vbool true). iSplit.
    - iExists (cQp.mk true q). iFrame "HR".
    - iExists (Vbool false). iSplitR; [iPureIntro; apply eval_not_bool|].
      iApply ("HK" with "HR").
  Qed.

  Definition stock_level_relocate_traitsR qr qm qd :=
    (stock_level_relocate_traitR stock_level_trivial_relocation qr **
     stock_level_relocate_traitR stock_level_trivial_move qm **
     stock_level_relocate_traitR stock_level_trivial_destroy qd)%I.

  Theorem wp_stock_level_relocate_guard ρ qr qm qd K :
    stock_level_consteval_false ->
    let R := stock_level_relocate_traitsR qr qm qd in
    stock_level_consteval_symbols ** R **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* R -* K (Vbool false) ft)
    |-- wp_operand stock_decision_tu ρ stock_level_relocate_guard K.
  Proof.
    intros Hruntime R. iIntros "(#HS & (HR & HM & HD) & HK)".
    unfold stock_level_relocate_guard. do 3 iApply wp_operand_seqor.
    iApply (wp_stock_level_constant_evaluated_runtime with "[$HS HR HM HD HK]"); [exact Hruntime|].
    iIntros (ft Hft). cbn [is_true].
    iApply (wp_stock_level_relocate_negate with "[$HR HM HD HK]").
    iIntros "HR". cbn [is_true].
    iApply (wp_stock_level_relocate_negate with "[$HM HR HD HK]").
    iIntros "HM". cbn [is_true].
    iApply (wp_stock_level_relocate_negate with "[$HD HR HM HK]").
    iIntros "HD". cbn [is_true].
    iApply ("HK" with "[%] [$HR $HM $HD]").
    repeat apply ft_nop_seq; try exact Hft; apply ft_nop_id.
  Qed.
End RelocationGuard.

Section RelocationBytes.
  Context `{Σ : cpp_logic} {σ : genv}.

  Lemma wp_stock_level_relocate_pointer ρ local (arg value : ptr) q K :
    _local ρ local = arg ->
    let P := (arg |-> primR stock_level_pointer q$m (Vptr value))%I in
    P ** (P -* K (Vptr value) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ (stock_level_relocate_pointer local) K.
  Proof.
    intros Hlocal P. iIntros "[HP HK]". unfold stock_level_relocate_pointer.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_var.
    rewrite Hlocal. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to stock_level_pointer _) with "HP") as "#Href".
    iSplitR; [iExact "Href"|]. iExists (Vptr value). iSplit.
    - iExists (cQp.mk false q). iFrame "HP".
    - iApply ("HK" with "HP").
  Qed.

  Definition stock_level_relocate_rangeR (first last source : ptr) count :=
    (first |-> primR stock_level_pointer 1$m (Vptr source) **
     last |-> primR stock_level_pointer 1$m (Vptr (source .[ stock_level_type ! count ])))%I.

  Local Lemma wp_stock_level_relocate_extent ρ (first last source : ptr) count K :
    _local ρ "__first" = first -> _local ρ "__last" = last ->
    is_Some (size_of σ stock_level_type) -> has_type_prop (Vint count) Tlong ->
    let R := stock_level_relocate_rangeR first last source count in
    R ** (R -* K (Vint count) (FreeTemps.id >*> FreeTemps.id)%free)
    |-- wp_operand stock_decision_tu ρ stock_level_relocate_extent K.
  Proof.
    intros Hfirst Hlast Hsize Hcount R. iIntros "((HF & HL) & HK)".
    iDestruct (observe (has_type (Vptr source) stock_level_pointer) with "HF") as "#Hfirst".
    iDestruct (observe (has_type (Vptr (source .[ stock_level_type ! count ])) stock_level_pointer)
      with "HL") as "#Hlast".
    unfold stock_level_relocate_extent. iApply wp_operand_binop; [reflexivity|].
    iApply eval2_intro. iSplit.
    - iApply (wp_stock_level_relocate_pointer with "[$HL HF HK]"); [exact Hlast|].
      iIntros "HL". iApply (wp_stock_level_relocate_pointer with "[$HF HL HK]"); [exact Hfirst|].
      iIntros "HF". iExists (Vint count). iSplitR.
      + iSplitR; [iApply (stock_libcpp_vector_extent_sub stock_level_type _ _ with "[$Hlast $Hfirst]");
          assumption || reflexivity|done].
      + iApply ("HK" with "[$HF $HL]").
    - iApply (wp_stock_level_relocate_pointer with "[$HF HL HK]"); [exact Hfirst|].
      iIntros "HF". iApply (wp_stock_level_relocate_pointer with "[$HL HF HK]"); [exact Hlast|].
      iIntros "HL". iExists (Vint count). iSplitR.
      + iSplitR; [iApply (stock_libcpp_vector_extent_sub stock_level_type _ _ with "[$Hlast $Hfirst]");
          assumption || reflexivity|done].
      + iApply ("HK" with "[$HF $HL]").
  Qed.

  Local Lemma stock_relocate_ulong z :
    0 <= z <= 18446744073709551615 -> has_type_prop (Vint z) Tulong.
  Proof. rewrite -has_int_type /bitsize.bound /bitsize.min_val /=. lia. Qed.

  Theorem wp_stock_level_relocate_bytes ρ (first last source : ptr) count K :
    _local ρ "__first" = first -> _local ρ "__last" = last ->
    size_of σ stock_level_type = Some 16%N -> 0 <= count <= stock_level_max_size ->
    let R := stock_level_relocate_rangeR first last source count in
    R ** (Forall ft, [| ft_nop stock_decision_tu ft |] -* R -* K (Vint (16 * count)) ft)
    |-- wp_operand stock_decision_tu ρ stock_level_relocate_bytes K.
  Proof.
    intros Hfirst Hlast Hsize Hcount R.
    assert (Hlong : has_type_prop (Vint count) Tlong).
    { rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=.
      unfold stock_level_max_size in Hcount. lia. }
    assert (Hbytes : 0 <= 16 * count <= 18446744073709551615).
    { unfold stock_level_max_size in Hcount. lia. }
    unfold stock_level_relocate_bytes.
    iApply (wp_stock_heap_unsigned_binop _ Bmul _ _ 16 count Tulong Tulong (Vint (16 * count)) R);
      [reflexivity|reflexivity|eexists; split; reflexivity| | |].
    - eapply eval_mul.
      + apply stock_relocate_ulong. lia.
      + apply stock_relocate_ulong. lia.
      + cbn [arith_as]. symmetry. apply to_unsigned_bits_id. cbn. lia.
      + change (has_type_prop (Vint (16 * count)) Tulong). apply stock_relocate_ulong. lia.
    - intros Ke. iIntros "[HR HK]". unfold stock_level_relocate_sizeof.
      iApply wp_operand_sizeof. iExists 16%N. iSplitR; [done|].
      iSplitR; [iPureIntro; apply stock_relocate_ulong; lia|].
      iApply ("HK" with "[%] HR"). apply ft_nop_id.
    - intros Ke. iIntros "[HR HK]". unfold stock_level_relocate_count.
      iApply wp_operand_cast_integral.
      iApply (wp_stock_level_relocate_extent with "[$HR HK]");
        [exact Hfirst|exact Hlast|rewrite Hsize; eexists; reflexivity|exact Hlong|].
      iIntros "HR". iExists (Vint count). iSplitR.
      + iPureIntro. unfold conv_int. split; [exact Hlong|].
        cbn [representation_type]. unfold to_unsigned.
        f_equal. symmetry. apply Z.mod_small. cbn. lia.
      + iApply ("HK" with "[%] HR"). repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.
End RelocationBytes.

Section RelocationCopy.
  Context `{Σ : cpp_logic} {σ : genv}.

  Lemma wp_stock_level_address_call ρ expr (address : ptr) (P : mpred) K :
    type_of expr = stock_level_pointer ->
    (forall Ke, P ** (P -* Ke (Vptr address) FreeTemps.id)
      |-- wp_operand stock_decision_tu ρ expr Ke) ->
    denoteModule stock_decision_tu **
    reference_to stock_level_to_address_type (_global stock_level_to_address_name) ** P **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* P -* K (Vptr address) ft)
    |-- wp_operand stock_decision_tu ρ (stock_level_address_call expr) K.
  Proof.
    intros Htype Hexpr. iIntros "(#Hmod & #Hfn & HP & HK)".
    unfold stock_level_address_call. iApply wp_operand_call. unfold wp_call.
    iIntros "%Hmodel". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_fun2ptr_cpp. iApply wp_lval_global.
    cbn [read_decl erase_qualifiers]. iSplitR; [iExact "Hfn"|].
    iExists (_global stock_level_to_address_name). iSplitR; [done|].
    iIntros (pre post argument Hargs).
    destruct pre as [|unused [|extra ?]]; inversion Hargs; subst post argument; simpl.
    iIntros (pa). iApply wp_initialize_intro_val; [unfold can_init; rewrite Htype; reflexivity|reflexivity|].
    iApply (Hexpr with "[$HP HK]").
    iIntros "HP Harg". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Harg". iNext.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_level_to_address_in_tu with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_level_to_address_ast f_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok stock_decision_tu Hmodel stock_level_to_address_ast
      (_global stock_level_to_address_name) with "Hcode") as "Hcall".
    iApply "Hcall". iApply (wp_stock_level_to_address with "[$Harg HP HK]").
    iIntros (rp) "Harg Hret". rewrite -interp_intro_seq -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Harg". iFrame "Harg".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists (Vptr address). iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hret". iFrame "Hret".
    iApply ("HK" with "[%] HP"). repeat apply ft_nop_seq; apply ft_nop_id.
  Qed.

  Local Lemma wp_stock_level_relocate_address ρ local (arg address : ptr) K :
    _local ρ local = arg ->
    let A := (arg |-> primR stock_level_pointer 1$m (Vptr address))%I in
    denoteModule stock_decision_tu **
    reference_to stock_level_to_address_type (_global stock_level_to_address_name) ** A **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* A -* K (Vptr address) ft)
    |-- wp_operand stock_decision_tu ρ (stock_level_relocate_address local) K.
  Proof.
    intros Hlocal A. unfold stock_level_relocate_address.
    apply wp_stock_level_address_call; [reflexivity|].
    intros Ke. apply wp_stock_level_relocate_pointer, Hlocal.
  Qed.

  (** The compiler builtin's memory effect is a premise. The C++ call
      still has to supply the exact destination, source, and byte count. *)
  Definition stock_level_memcpy_success (dest source : ptr) bytes (Before After : mpred) : Prop :=
    forall Q : val -> epred, Before ** (After -* Q (Vptr dest))
      |-- wp_builtin "__builtin_memcpy" stock_level_memcpy_type [Vptr dest; Vptr source; Vint bytes] Q.

  Lemma wp_stock_memcpy_func_in tu (pd ps pn dest source : ptr) bytes
      (Before After : mpred) (Q : ptr -> epred) :
    stock_level_memcpy_success dest source bytes Before After ->
    let D := (pd |-> primR stock_level_void_pointer 1$m (Vptr dest))%I in
    let S := (ps |-> primR stock_level_void_pointer 1$m (Vptr source))%I in
    let N := (pn |-> primR Tulong 1$m (Vint bytes))%I in
    Before ** D ** S ** N **
    (Forall rp : ptr, D -* S -* N -* After -* rp |-> primR stock_level_void_pointer 1$m (Vptr dest) -* Q rp)
    |-- wp_func tu stock_level_memcpy_ast [pd; ps; pn] Q.
  Proof.
    intros Hcopy D S N. iIntros "(HP & HD & HS & HN & HQ)".
    iApply wp_func_intro. unfold stock_level_memcpy_ast. cbn. iApply wp_builtin_func_intro. cbn [read_args].
    iExists (Vptr dest). iSplit; [iExists (cQp.mk false 1); iFrame "HD"|].
    iExists (Vptr source). iSplit; [iExists (cQp.mk false 1); iFrame "HS"|].
    iExists (Vint bytes). iSplit; [iExists (cQp.mk false 1); iFrame "HN"|].
    iApply (Hcopy with "[$HP HD HS HN HQ]"). iIntros "Hafter" (rp) "HR".
    iApply ("HQ" with "HD HS HN Hafter HR").
  Qed.

  Definition stock_level_memcpy_symbols :=
    (denoteModule stock_decision_tu **
     reference_to stock_level_to_address_type (_global stock_level_to_address_name) **
     reference_to stock_level_memcpy_type (_global stock_level_memcpy_name))%I.

  Definition stock_level_relocate_argsR (first last result source dest : ptr) count :=
    (stock_level_relocate_rangeR first last source count **
     result |-> primR stock_level_pointer 1$m (Vptr dest))%I.

  Lemma stock_level_void_cast (p : ptr) :
    has_type (Vptr p) stock_level_pointer |--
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

  Local Lemma wp_stock_level_memcpy_args ρ (first last result source dest : ptr) count K :
    _local ρ "__first" = first -> _local ρ "__last" = last -> _local ρ "__result" = result ->
    size_of σ stock_level_type = Some 16%N -> 0 <= count <= stock_level_max_size ->
    let P := stock_level_relocate_argsR first last result source dest count in
    let D pd := (pd |-> primR stock_level_void_pointer 1$m (Vptr dest))%I in
    let S ps := (ps |-> primR stock_level_void_pointer 1$m (Vptr source))%I in
    let N pn := (pn |-> primR Tulong 1$m (Vint (16 * count)))%I in
    stock_level_memcpy_symbols ** P **
    (Forall (pd ps pn : ptr) ft, [| ft_nop stock_decision_tu ft |] -* P -* D pd -* S ps -* N pn -* K [pd; ps; pn] ft)
    |-- WPE.nd_seqs' 3
      [call.wp_arg stock_decision_tu ρ stock_level_void_pointer stock_level_relocate_copy_dest;
       call.wp_arg stock_decision_tu ρ stock_level_const_void_pointer stock_level_relocate_copy_source;
       call.wp_arg stock_decision_tu ρ Tulong stock_level_relocate_bytes] K.
  Proof.
    intros Hfirst Hlast Hresult Hsize Hcount P D S N. iIntros "(#HSymbols & HP & HK)".
    iApply (wp_stock_construct_three_args _ _ _ (stock_level_memcpy_symbols ** P)%I D S N
      with "[$HSymbols $HP HK]").
    - intros Ka. iIntros "((#(Hmod & Haddr & Hfn) & HR & Hresult) & HK)". iIntros (pd).
      iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
      unfold stock_level_relocate_copy_dest. iApply wp_operand_explicit_cast.
      iApply wp_operand_cast_noop. iApply wp_operand_cast_bitcast.
      iDestruct (observe (has_type (Vptr dest) stock_level_pointer) with "Hresult") as "#Ht".
      iDestruct (stock_level_void_cast with "Ht") as "[#Hvoid _]".
      iApply (wp_stock_level_relocate_address with "[$Hmod $Haddr $Hresult HR HK]"); [exact Hresult|].
      iIntros (ft Hft) "Hresult". iFrame "Hvoid". iIntros "Hslot".
      iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hslot".
      iApply ("HK" with "[%] [$Hmod $Haddr $Hfn $HR $Hresult] Hslot"). exact Hft.
    - intros Ka. iIntros "((#(Hmod & Haddr & Hfn) & (HF & HL) & Hresult) & HK)". iIntros (ps).
      iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
      unfold stock_level_relocate_copy_source. iApply wp_operand_cast_bitcast.
      iDestruct (observe (has_type (Vptr source) stock_level_pointer) with "HF") as "#Ht".
      iDestruct (stock_level_void_cast with "Ht") as "[_ #Hvoid]".
      iApply (wp_stock_level_relocate_address with "[$Hmod $Haddr $HF HL Hresult HK]"); [exact Hfirst|].
      iIntros (ft Hft) "HF". iFrame "Hvoid". iIntros "Hslot".
      iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hslot".
      iApply ("HK" with "[%] [$Hmod $Haddr $Hfn $HF $HL $Hresult] Hslot"). exact Hft.
    - intros Ka. iIntros "((#HSymbols & HR & Hresult) & HK)". iIntros (pn).
      iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
      iApply (wp_stock_level_relocate_bytes with "[$HR Hresult HK]");
        [exact Hfirst|exact Hlast|exact Hsize|exact Hcount|].
      iIntros (ft Hft) "HR Hslot". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hslot".
      iApply ("HK" with "[%] [$HSymbols $HR $Hresult] Hslot"). exact Hft.
    - iIntros (pd ps pn ft Hft) "[_ HP] HD HS HN".
      iApply ("HK" with "[%] HP HD HS HN"). exact Hft.
  Qed.

  Theorem wp_stock_level_relocate_copy ρ (first last result source dest : ptr) count (Before After : mpred) K :
    _local ρ "__first" = first -> _local ρ "__last" = last -> _local ρ "__result" = result ->
    size_of σ stock_level_type = Some 16%N -> 0 <= count <= stock_level_max_size ->
    stock_level_memcpy_success dest source (16 * count) Before After ->
    let P := stock_level_relocate_argsR first last result source dest count in
    stock_level_memcpy_symbols ** P ** Before **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* P -* After -* K (Vptr dest) ft)
    |-- wp_operand stock_decision_tu ρ stock_level_relocate_copy K.
  Proof.
    intros Hfirst Hlast Hresult Hsize Hcount Hcopy P.
    iIntros "(#HSymbols & HP & HBefore & HK)".
    iDestruct "HSymbols" as "(#Hmod & #Haddr & #Hfn)".
    unfold stock_level_relocate_copy. iApply wp_operand_call. unfold wp_call.
    iIntros "%Hmodel". unfold wp_args. cbn. unfold WPE.Mseq.
    iApply wp_operand_cast_builtin2fun_cpp. iApply wp_lval_global.
    cbn [read_decl]. iSplitR; [rewrite -(reference_to_erase stock_level_memcpy_type); iExact "Hfn"|].
    iExists (_global stock_level_memcpy_name). iSplitR; [done|].
    iApply (wp_stock_level_memcpy_args with "[$Hmod $Haddr $Hfn $HP HBefore HK]");
      [exact Hfirst|exact Hlast|exact Hresult|exact Hsize|exact Hcount|].
    iIntros (pd ps pn ft Hft) "HP HD HS HN". iNext.
    iDestruct (denoteModule_denoteSymbol _ _ _ stock_level_memcpy_in_tu with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_level_memcpy_ast f_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok stock_decision_tu Hmodel stock_level_memcpy_ast
      (_global stock_level_memcpy_name) with "Hcode") as "Hcall".
    iApply "Hcall".
    iApply (wp_stock_memcpy_func_in stock_decision_tu pd ps pn dest source (16 * count) Before After
      with "[$HBefore $HD $HS $HN HP HK]"); [exact Hcopy|].
    iIntros (rp) "HD HS HN HAfter HR".
    assert (Hdestroy :
      FreeTemps.seqs_rev (early_destroy stock_decision_tu
        (zip_with (fun '(ty, _) p => (ty, p))
          [(stock_level_void_pointer, stock_level_relocate_copy_dest);
           (stock_level_const_void_pointer, stock_level_relocate_copy_source);
           (Tulong, stock_level_relocate_bytes)] [pd; ps; pn])) =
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
End RelocationCopy.

Section RelocationBody.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** The ordinary runtime implementation runs the bulk copy on the
      existing range and preserves the caller's four parameter cells. *)
  Theorem wp_stock_level_relocate_runtime (alloc allocator first last result source dest : ptr)
      count qr qm qd (Before After : mpred) (Q : ptr -> epred) :
    size_of σ stock_level_type = Some 16%N -> 0 <= count <= stock_level_max_size ->
    stock_level_consteval_false ->
    stock_level_memcpy_success dest source (16 * count) Before After ->
    let A := (alloc |-> primR stock_level_allocator_ref 1$m (Vref allocator))%I in
    let P := stock_level_relocate_argsR first last result source dest count in
    let R := stock_level_relocate_traitsR qr qm qd in
    denoteModule stock_decision_tu ** stock_level_consteval_symbols ** stock_level_memcpy_symbols ** A ** P ** R ** Before **
    (Forall rp : ptr, A -* P -* R -* After -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_fptr stock_level_relocate_type (_global stock_level_relocate_name) [alloc; first; last; result] Q.
  Proof.
    intros Hsize Hcount Hruntime Hcopy A P R.
    set (Done := (Forall rp : ptr, A -* P -* R -* After -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)%I).
    set (Frame := (stock_level_consteval_symbols ** stock_level_memcpy_symbols ** A ** P ** R ** Before ** Done)%I).
    destruct stock_level_relocate_in_tu as [fallback Hsymbol].
    iIntros "[#Hmod HF]".
    iDestruct (observe [| stock_decision_tu ⊧ σ |] with "Hmod") as %Hmodel.
    iDestruct (denoteModule_denoteSymbol _ _ _ Hsymbol with "Hmod") as "#Hcode".
    iEval (unfold denoteSymbol; cbn [stock_level_relocate_ast f_body]; rewrite _at_as_Rep) in "Hcode".
    iDestruct (code_at_ok stock_decision_tu Hmodel (stock_level_relocate_ast fallback)
      (_global stock_level_relocate_name) with "Hcode") as "Hentry".
    iApply "Hentry".
    iApply wp_func_intro. unfold stock_level_relocate_ast. cbn. iNext. iApply wp_seq.
    iApply (wp_block_frame with "[] [HF]"); [iIntros (rt); iApply Kmeth_to_Kcleanup|].
    do 3 iApply wp_stock_shrink_skip_decl.
    iApply (wp_block_if _ _ _ _ _ _ _ false Frame Frame with "HF").
    - intros Ke. iIntros "((#Hconst & #Hcopy & HA & HP & HR & HB & HD) & HK)".
      iApply (wp_stock_level_relocate_guard with "[$Hconst $HR HA HP HB HD HK]"); [exact Hruntime|].
      iIntros (ft Hft) "HR".
      iApply ("HK" with "[%] [$Hconst $Hcopy $HA $HP $HR $HB $HD]"). exact Hft.
    - discriminate.
    - intros _. iIntros "(#Hconst & #Hcopy & HA & HP & HR & HB & HD)". iApply wp_seq.
      iApply (wp_block_expr_prval_val _ _ _ _ _ (Vptr dest)
        (stock_level_memcpy_symbols ** P ** Before ** A ** R ** Done)%I
        (P ** After ** A ** R ** Done)%I with "[$Hcopy $HP $HB $HA $HR $HD]");
        [reflexivity|reflexivity| |].
      + intros Ke. iIntros "((#Hcopy & HP & HB & HA & HR & HD) & HK)".
        iApply (wp_stock_level_relocate_copy _ first last result source dest count Before After
          with "[$Hcopy $HP $HB HA HR HD HK]");
          [reflexivity|reflexivity|reflexivity|exact Hsize|exact Hcount|exact Hcopy|].
        iIntros (ft Hft) "HP HT". iApply ("HK" with "[%] [$HP $HT $HA $HR $HD]"). exact Hft.
      + iIntros "(HP & HT & HA & HR & HD)". iApply wp_block_nil.
        rewrite /Kseq /Kseq_inner /=. iApply wp_block_nil.
        iApply (Kmeth_void_normal Q (A ** P ** R ** After)%I with "[$HA $HP $HR $HT HD]").
        iIntros (rp) "(HA & HP & HR & HT) Hret". iApply ("HD" with "HA HP HR HT Hret").
  Qed.
End RelocationBody.
