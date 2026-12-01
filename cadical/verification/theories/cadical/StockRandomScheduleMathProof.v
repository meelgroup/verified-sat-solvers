From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From skylabs.lang.cpp.logic Require Import builtins.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockQueueSearchProof StockQueueCallerProof
  StockScoreRemovalProof StockScoreSelectorProof StockDecisionDispatchProof StockSatisfiedProof StockRandomSequenceProof.

Open Scope Z_scope.

Definition stock_schedule_log_name ty : obj_name :=
  Ninst (Nscoped "std::__1::__math"%cpp_name (Nfunction function_qualifiers.N "log" [ty]))
    [Atype ty; Avalue (Eint 0 Tint)].
Definition stock_schedule_builtin_log_name : obj_name := "__builtin_log"%cpp_name.
Definition stock_schedule_log_type ty :=
  Tfunction (@FunctionType type CC_C Ar_Definite Tdouble [ty]).
Definition stock_schedule_builtin_log_ast : Func :=
  Build_Func Tdouble [(localname.anon 0, Tdouble)]
    CC_C Ar_Definite exception_spec.NoThrow (Some (Builtin "__builtin_log")).

Definition stock_schedule_log_body ty :=
  let ty_log := stock_schedule_log_type Tdouble in
  Ecall (Ecast (Cbuiltin2fun (Tptr ty_log)) (Eglobal stock_schedule_builtin_log_name ty_log))
    [Eexplicit_cast cast_style.c Tdouble
      (Ecast (Cnoop Tdouble) (Ecast (Cint2float Tdouble) (Ecast Cl2r (Evar "__x" ty))))].
Definition stock_schedule_log_ast ty : Func :=
  Build_Func Tdouble [("__x", ty)]%pstring CC_C Ar_Definite exception_spec.NoThrow
    (Some (Impl (Sseq [Sreturn (Some (stock_schedule_log_body ty))]))).

Lemma stock_schedule_unsigned_log_in_tu :
  stock_decision_tu.(symbols) !! stock_schedule_log_name Tulonglong =
    Some (Ofunction (stock_schedule_log_ast Tulonglong)).
Proof. vm_compute. reflexivity. Qed.
Lemma stock_schedule_signed_log_in_tu :
  stock_decision_tu.(symbols) !! stock_schedule_log_name Tlonglong =
    Some (Ofunction (stock_schedule_log_ast Tlonglong)).
Proof. vm_compute. reflexivity. Qed.
Lemma stock_schedule_builtin_log_in_tu :
  stock_decision_tu.(symbols) !! stock_schedule_builtin_log_name =
    Some (Ofunction stock_schedule_builtin_log_ast).
Proof. vm_compute. reflexivity. Qed.

Definition stock_schedule_log ty operand :=
  Ecall (Ecast Cfun2ptr (Eglobal (stock_schedule_log_name ty) (stock_schedule_log_type ty))) [operand].
Definition stock_schedule_options_class : globname := "CaDiCaL::Options"%cpp_name.
Definition stock_schedule_option (field : ident) :=
  Ecast Cl2r (Emember false
    (Emember true stock_decision_this (field_name.Id "opts") false (Tnamed stock_schedule_options_class))
    (field_name.Id field) false Tint).
Definition stock_schedule_count :=
  Ecast Cl2r (Evar "count" (Tconst Tulonglong)).
Definition stock_schedule_count_plus_ten :=
  Ebinop Badd stock_schedule_count (Ecast (Cintegral Tulonglong) (Eint 10 Tint)) Tulonglong.
Definition stock_schedule_read_phase :=
  stock_internal_nested_long "stats" "decision_random_phase" stock_satisfied_stats_class.
Definition stock_schedule_read_conflicts :=
  stock_internal_nested_long "stats" "conflicts" stock_satisfied_stats_class.
Definition stock_schedule_as_double := Ecast (Cint2float Tdouble).
Definition stock_schedule_length_value :=
  Ecast (Cfloat2int (Tconst Tuint))
    (Ebinop Bmul (stock_schedule_as_double (stock_schedule_option "randeclength"))
      (stock_schedule_log Tulonglong stock_schedule_count_plus_ten) Tdouble).
Definition stock_schedule_delta_value :=
  Ebinop Bmul (stock_schedule_as_double stock_schedule_read_phase)
    (stock_schedule_log Tlonglong stock_schedule_read_phase) Tdouble.
Definition stock_schedule_interval_value :=
  Ecast (Cfloat2int Tlonglong)
    (Ebinop Badd (stock_schedule_as_double stock_schedule_read_conflicts)
      (Ebinop Bmul (Ecast Cl2r (Evar "delta" (Tconst Tdouble)))
        (stock_schedule_as_double (stock_schedule_option "randecint")) Tdouble) Tdouble).

Lemma stock_schedule_length_in_tu :
  nth_error stock_start_random_after_count 0 =
    Some (Sdecl [Dvar "length" (Tconst Tuint) (Some stock_schedule_length_value)]).
Proof. vm_compute. reflexivity. Qed.
Lemma stock_schedule_delta_in_tu :
  nth_error stock_start_random_after_count 3 =
    Some (Sdecl [Dvar "delta" (Tconst Tdouble) (Some stock_schedule_delta_value)]).
Proof. vm_compute. reflexivity. Qed.
Lemma stock_schedule_interval_in_tu :
  match nth_error stock_start_random_after_count 4 with
  | Some (Sexpr (Eassign _ rhs _)) => Some rhs
  | _ => None
  end = Some stock_schedule_interval_value.
Proof. vm_compute. reflexivity. Qed.

Definition stock_schedule_double := float_type.car float_type.Fdouble.
Definition stock_schedule_real := Vfloat float_type.Fdouble.
Definition stock_schedule_of_int := float_value.of_int float_type.Fdouble.
Definition stock_schedule_mul (x y : stock_schedule_double) := float_value.mul x y.
Definition stock_schedule_add (x y : stock_schedule_double) := float_value.add x y.
Definition stock_schedule_length_double setting log_count :=
  stock_schedule_mul (stock_schedule_of_int setting) log_count.
Definition stock_schedule_delta_double phase log_phase :=
  stock_schedule_mul (stock_schedule_of_int phase) log_phase.
Definition stock_schedule_interval_double conflicts delta interval :=
  stock_schedule_add (stock_schedule_of_int conflicts)
    (stock_schedule_mul delta (stock_schedule_of_int interval)).

Section ScheduleArithmetic.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Definition operand_holds ρ expr (v : val) (P : mpred) :=
    forall K, P ** (Forall ft, [| ft_nop stock_decision_tu ft |] -* P -* K v ft)
      |-- wp_operand stock_decision_tu ρ expr K.

  Local Lemma wp_stock_schedule_double_binop ρ op lhs rhs a b result (P : mpred) :
    drop_qualifiers (type_of lhs) = Tdouble -> drop_qualifiers (type_of rhs) = Tdouble ->
    (exists oper, to_operator op = Some oper /\
      evaluation_order.order_of (language_version stock_decision_tu) oper = evaluation_order.nd) ->
    eval_binop_pure stock_decision_tu op Tdouble Tdouble Tdouble
      (stock_schedule_real a) (stock_schedule_real b) (stock_schedule_real result) ->
    operand_holds ρ lhs (stock_schedule_real a) P ->
    operand_holds ρ rhs (stock_schedule_real b) P ->
    operand_holds ρ (Ebinop op lhs rhs Tdouble) (stock_schedule_real result) P.
  Proof.
    intros Hl Hr (oper & Hop & Horder) Heval Hlhs Hrhs K.
    iIntros "[HP HK]". iApply wp_operand_binop; [exact Hop|]. rewrite Horder.
    iApply eval2_intro. iSplit.
    - iApply (Hlhs with "[$HP HK]"). iIntros (fl Hfl) "HP".
      iApply (Hrhs with "[$HP HK]"). iIntros (fr Hfr) "HP".
      iExists (stock_schedule_real result). iSplitR.
      + rewrite Hl Hr. iSplitR; [iLeft; iPureIntro; exact Heval|done].
      + iApply ("HK" with "[] HP"). iPureIntro. apply ft_nop_seq; assumption.
    - iApply (Hrhs with "[$HP HK]"). iIntros (fr Hfr) "HP".
      iApply (Hlhs with "[$HP HK]"). iIntros (fl Hfl) "HP".
      iExists (stock_schedule_real result). iSplitR.
      + rewrite Hl Hr. iSplitR; [iLeft; iPureIntro; exact Heval|done].
      + iApply ("HK" with "[] HP"). iPureIntro. apply ft_nop_seq; assumption.
  Qed.

  Local Lemma wp_stock_schedule_as_double ρ expr value (P : mpred) :
    (exists rank sign, representation_type stock_decision_tu (type_of expr) = Tnum rank sign) ->
    has_type_prop (Vint value) (type_of expr) ->
    operand_holds ρ expr (Vint value) P ->
    operand_holds ρ (stock_schedule_as_double expr)
      (stock_schedule_real (stock_schedule_of_int value)) P.
  Proof.
    intros (rank & sign & Hrep) Hty Hread K. iIntros "[HP HK]".
    unfold stock_schedule_as_double. iApply wp_operand_cast_int2float.
    iApply (Hread with "[$HP HK]"). iIntros (ft Hft) "HP".
    iExists (stock_schedule_real (stock_schedule_of_int value)). iSplitR.
    - iPureIntro. unfold stock_schedule_real, stock_schedule_of_int.
      unfold conv_float. rewrite Hrep. cbn [representation_type]. split; [exact Hty|reflexivity].
    - iApply ("HK" with "[%] HP"); exact Hft.
  Qed.

  Local Lemma wp_stock_schedule_as_int ρ expr ty value result (P : mpred) :
    type_of expr = Tdouble ->
    (exists rank sign, representation_type stock_decision_tu ty = Tnum rank sign) ->
    float_value.to_int value = Some result ->
    has_type_prop (Vint result) ty ->
    operand_holds ρ expr (stock_schedule_real value) P ->
    operand_holds ρ (Ecast (Cfloat2int ty) expr) (Vint result) P.
  Proof.
    intros Hexpr (rank & sign & Hrep) Hresult Htype Hread K.
    iIntros "[HP HK]". iApply wp_operand_cast_float2int.
    iApply (Hread with "[$HP HK]"). iIntros (ft Hft) "HP".
    iExists (Vint result). iSplitR.
    - iPureIntro. rewrite Hexpr. unfold stock_schedule_real.
      unfold conv_float. rewrite Hrep. cbn [representation_type].
      split; [apply has_float_type|now rewrite Hresult].
    - iApply ("HK" with "[%] HP"); exact Hft.
  Qed.

  (** The logarithm premise is about the exact extracted call. The product
      and truncating conversion use the pinned C++ types and IEEE arithmetic. *)
  Theorem wp_stock_schedule_length_value ρ setting log_count length (P : mpred) :
    int_bound setting -> 0 <= length <= 4294967295 ->
    float_value.to_int (stock_schedule_length_double setting log_count) = Some length ->
    operand_holds ρ (stock_schedule_option "randeclength") (Vint setting) P ->
    operand_holds ρ (stock_schedule_log Tulonglong stock_schedule_count_plus_ten)
      (stock_schedule_real log_count) P ->
    operand_holds ρ stock_schedule_length_value (Vint length) P.
  Proof.
    intros Hsetting Hlength Htrunc Hsetting_read Hlog. unfold stock_schedule_length_value.
    apply (wp_stock_schedule_as_int _ _ _ (stock_schedule_length_double setting log_count));
      [reflexivity|do 2 eexists; reflexivity|exact Htrunc| |].
    - rewrite has_type_prop_drop_qualifiers /=. rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia.
    - apply (wp_stock_schedule_double_binop _ Bmul _ _ (stock_schedule_of_int setting) log_count);
        [reflexivity|reflexivity|eexists; split; reflexivity|apply eval_float_mul| |exact Hlog].
      apply wp_stock_schedule_as_double;
        [do 2 eexists; reflexivity|apply int_bound_has_type; exact Hsetting|exact Hsetting_read].
  Qed.

  Theorem wp_stock_schedule_delta_value ρ phase log_phase (P : mpred) :
    -9223372036854775808 <= phase <= 9223372036854775807 ->
    operand_holds ρ stock_schedule_read_phase (Vint phase) P ->
    operand_holds ρ (stock_schedule_log Tlonglong stock_schedule_read_phase)
      (stock_schedule_real log_phase) P ->
    operand_holds ρ stock_schedule_delta_value (stock_schedule_real (stock_schedule_delta_double phase log_phase)) P.
  Proof.
    intros Hphase Hread Hlog. unfold stock_schedule_delta_value.
    apply (wp_stock_schedule_double_binop _ Bmul _ _ (stock_schedule_of_int phase) log_phase);
      [reflexivity|reflexivity|eexists; split; reflexivity|apply eval_float_mul| |exact Hlog].
    apply wp_stock_schedule_as_double;
      [do 2 eexists; reflexivity|apply stock_longlong_type; exact Hphase|exact Hread].
  Qed.

  (** The final limit computation has no logarithm call. *)
  Theorem wp_stock_schedule_interval_value ρ conflicts delta interval limit (P : mpred) :
    -9223372036854775808 <= conflicts <= 9223372036854775807 ->
    -9223372036854775808 <= limit <= 9223372036854775807 ->
    int_bound interval ->
    float_value.to_int (stock_schedule_interval_double conflicts delta interval) = Some limit ->
    operand_holds ρ stock_schedule_read_conflicts (Vint conflicts) P ->
    operand_holds ρ (Ecast Cl2r (Evar "delta" (Tconst Tdouble))) (stock_schedule_real delta) P ->
    operand_holds ρ (stock_schedule_option "randecint") (Vint interval) P ->
    operand_holds ρ stock_schedule_interval_value (Vint limit) P.
  Proof.
    intros Hconflicts Hlimit Hinter Htrunc Hconflicts_read Hdelta_read Hinter_read.
    unfold stock_schedule_interval_value.
    apply (wp_stock_schedule_as_int _ _ _ (stock_schedule_interval_double conflicts delta interval));
      [reflexivity|do 2 eexists; reflexivity|exact Htrunc|apply stock_longlong_type; exact Hlimit|].
    apply (wp_stock_schedule_double_binop _ Badd _ _ (stock_schedule_of_int conflicts)
      (stock_schedule_mul delta (stock_schedule_of_int interval)));
      [reflexivity|reflexivity|eexists; split; reflexivity|apply eval_float_add| |].
    - apply wp_stock_schedule_as_double;
        [do 2 eexists; reflexivity|apply stock_longlong_type; exact Hconflicts|exact Hconflicts_read].
    - apply (wp_stock_schedule_double_binop _ Bmul _ _ delta (stock_schedule_of_int interval));
        [reflexivity|reflexivity|eexists; split; reflexivity|apply eval_float_mul|exact Hdelta_read|].
      apply wp_stock_schedule_as_double;
        [do 2 eexists; reflexivity|apply int_bound_has_type; exact Hinter|exact Hinter_read].
  Qed.
End ScheduleArithmetic.

Section ScheduleReads.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_schedule_option ρ (this : ptr) qo qopts qv field setting K :
    _this ρ = this ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let F := stock_random_flagR this qopts qv field setting in
    O ** F ** (O -* F -* K (Vint setting) FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ (stock_schedule_option field) K.
  Proof.
    intros Hthis O F. iIntros "(HO & [Hopts Hfield] & HK)".
    unfold stock_schedule_option, stock_decision_this.
    iApply wp_operand_cast_l2r_prim. iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_member; [reflexivity|]. cbn [read_arrow].
    iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_internal_class this qo false
      with "[$HO Hopts Hfield HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers].
    iDestruct (structR_reference_to with "Hopts") as "#Hoptsref".
    iSplitR; [iExact "Hoptsref"|]. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tint _) with "Hfield") as "#Hfieldref".
    iSplitR; [iExact "Hfieldref"|]. iExists (Vint setting). iSplit.
    - iExists (cQp.mk false qv). iFrame "Hfield".
    - iApply ("HK" with "HO [$Hopts $Hfield]").
  Qed.

  Local Lemma wp_stock_schedule_const_local ρ name ty (p : ptr) q value K :
    (ty = Tulonglong \/ ty = Tdouble \/ ty = Tuint) ->
    _local ρ name = p ->
    let L := (p |-> primR ty q$c value)%I in
    L ** (L -* K value FreeTemps.id)
    |-- wp_operand stock_decision_tu ρ (Ecast Cl2r (Evar name (Tconst ty))) K.
  Proof.
    intros [-> | [-> | ->]] Hlocal L; iIntros "[HL HK]".
    all: iApply wp_operand_cast_l2r_prim; iApply wp_glval_lval; [reflexivity|].
    all: iApply wp_lval_var; rewrite Hlocal; cbn [read_decl erase_qualifiers].
    all: iDestruct (observe (reference_to _ p) with "HL") as "#Href".
    all: iSplitR; [iExact "Href"|]; iExists value; iSplit.
    all: first [iExists (cQp.mk true q); iFrame "HL"|iApply ("HK" with "HL")].
  Qed.

  Lemma wp_stock_schedule_count_plus_ten ρ (pcount : ptr) q value :
    _local ρ "count" = pcount -> 0 <= value <= 18446744073709551605 ->
    operand_holds ρ stock_schedule_count_plus_ten (Vint (value + 10))
      (pcount |-> primR Tulonglong q$c (Vint value))%I.
  Proof.
    intros Hcount Hvalue.
    assert (Hu : forall z, 0 <= z <= 18446744073709551615 -> has_type_prop (Vint z) Tulonglong).
    { intros z Hz. rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia. }
    unfold operand_holds, stock_schedule_count_plus_ten.
    intros K. apply (wp_stock_heap_unsigned_binop _ Badd _ _ value 10 Tulonglong _ (Vint (value + 10)));
      [reflexivity|reflexivity|eexists; split; reflexivity| | |].
    - eapply eval_add; try (apply Hu; lia).
      cbn [arith_as]. symmetry. apply to_unsigned_bits_id. cbn. lia.
    - intros K_read. iIntros "[HL HK]". unfold stock_schedule_count.
      iApply (wp_stock_schedule_const_local with "[$HL HK]"); [now left|exact Hcount|].
      iIntros "HL". iApply ("HK" with "[] HL"). iPureIntro. apply ft_nop_id.
    - intros K_lit. iIntros "[HL HK]". iApply wp_operand_cast_integral.
      iApply (wp_op_int _ _ 10); [unfold int_bound; lia|].
      iExists (Vint 10). iSplitR.
      + iPureIntro. unfold conv_int. split; [apply int_bound_has_type; unfold int_bound; lia|reflexivity].
      + iApply ("HK" with "[] HL"). iPureIntro. apply ft_nop_id.
  Qed.

  Theorem wp_stock_schedule_interval_fields ρ (this pdelta : ptr)
      qo qs qconf qopts qinterval qdelta conflicts delta interval limit :
    _this ρ = this -> _local ρ "delta" = pdelta ->
    -9223372036854775808 <= conflicts <= 9223372036854775807 ->
    -9223372036854775808 <= limit <= 9223372036854775807 ->
    int_bound interval ->
    float_value.to_int (stock_schedule_interval_double conflicts delta interval) = Some limit ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let C := stock_random_conflictsR this qs qconf conflicts in
    let D := (pdelta |-> primR Tdouble qdelta$c (stock_schedule_real delta))%I in
    let I := stock_random_flagR this qopts qinterval "randecint" interval in
    operand_holds ρ stock_schedule_interval_value (Vint limit) (O ** C ** D ** I)%I.
  Proof.
    intros Hthis Hdelta Hconflicts Hlimit Hinter Htrunc O C D I.
    apply (wp_stock_schedule_interval_value _ conflicts delta interval limit); try assumption.
    - intros K. iIntros "((HO & HC & HD & HI) & HK)". unfold stock_schedule_read_conflicts.
      iApply (wp_stock_internal_nested_long with "[$HO $HC HD HI HK]"); [exact Hthis|].
      iIntros "HO HC". iApply ("HK" with "[] [$HO $HC $HD $HI]").
      iPureIntro. apply ft_nop_id.
    - intros K. iIntros "((HO & HC & HD & HI) & HK)".
      iApply (wp_stock_schedule_const_local with "[$HD HO HC HI HK]"); [now right; left|exact Hdelta|].
      iIntros "HD". iApply ("HK" with "[] [$HO $HC $HD $HI]").
      iPureIntro. apply ft_nop_id.
    - intros K. iIntros "((HO & HC & HD & HI) & HK)".
      iApply (wp_stock_schedule_option with "[$HO $HI HC HD HK]"); [exact Hthis|].
      iIntros "HO HI". iApply ("HK" with "[] [$HO $HC $HD $HI]").
      iPureIntro. apply ft_nop_id.
  Qed.
End ScheduleReads.

Definition stock_schedule_limit_class : globname := "CaDiCaL::Limit"%cpp_name.
Definition stock_schedule_limit_cell :=
  Emember false
    (Emember true stock_decision_this (field_name.Id "lim") false (Tnamed stock_schedule_limit_class))
    (field_name.Id "random_decision") false Tlonglong.
Definition stock_schedule_write_limit :=
  Sexpr (Eassign stock_schedule_limit_cell stock_schedule_interval_value Tlonglong).

Lemma stock_schedule_limit_write_in_tu :
  nth_error stock_start_random_after_count 4 = Some stock_schedule_write_limit.
Proof. vm_compute. reflexivity. Qed.

Section PhysicalSchedule.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_schedule_length_fields ρ (this : ptr) qo qopts qlen setting log_count length
      (Extra : mpred) :
    _this ρ = this -> int_bound setting -> 0 <= length <= 4294967295 ->
    float_value.to_int (stock_schedule_length_double setting log_count) = Some length ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let F := stock_random_flagR this qopts qlen "randeclength" setting in
    let P := (O ** F ** Extra)%I in
    operand_holds ρ (stock_schedule_log Tulonglong stock_schedule_count_plus_ten) (stock_schedule_real log_count) P ->
    operand_holds ρ stock_schedule_length_value (Vint length) P.
  Proof.
    intros Hthis Hsetting Hlength Htrunc O F P Hlog.
    apply (wp_stock_schedule_length_value _ setting log_count length); try assumption.
    intros K. unfold P. iIntros "((HO & HF & HE) & HK)".
    iApply (wp_stock_schedule_option with "[$HO $HF HE HK]"); [exact Hthis|].
    iIntros "HO HF". iApply ("HK" with "[] [$HO $HF $HE]").
    iPureIntro. apply ft_nop_id.
  Qed.

  Theorem wp_stock_schedule_delta_fields ρ (this : ptr) qo qs qphase phase log_phase (Extra : mpred) :
    _this ρ = this -> -9223372036854775808 <= phase <= 9223372036854775807 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let F := stock_random_phaseR this qs qphase phase in
    let P := (O ** F ** Extra)%I in
    operand_holds ρ (stock_schedule_log Tlonglong stock_schedule_read_phase) (stock_schedule_real log_phase) P ->
    operand_holds ρ stock_schedule_delta_value (stock_schedule_real (stock_schedule_delta_double phase log_phase)) P.
  Proof.
    intros Hthis Hphase O F P Hlog.
    apply (wp_stock_schedule_delta_value _ phase log_phase); try assumption.
    intros K. unfold P. iIntros "((HO & HF & HE) & HK)".
    unfold stock_schedule_read_phase.
    iApply (wp_stock_internal_nested_long with "[$HO $HF HE HK]"); [exact Hthis|].
    iIntros "HO HF". iApply ("HK" with "[] [$HO $HF $HE]").
    iPureIntro. apply ft_nop_id.
  Qed.

  Theorem wp_stock_schedule_write_limit ρ (this pdelta : ptr)
      qo qs qconf qopts qinterval qdelta qlim conflicts delta interval old limit ss K :
    _this ρ = this -> _local ρ "delta" = pdelta ->
    -9223372036854775808 <= conflicts <= 9223372036854775807 ->
    -9223372036854775808 <= limit <= 9223372036854775807 ->
    int_bound interval ->
    float_value.to_int (stock_schedule_interval_double conflicts delta interval) = Some limit ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let C := stock_random_conflictsR this qs qconf conflicts in
    let D := (pdelta |-> primR Tdouble qdelta$c (stock_schedule_real delta))%I in
    let I := stock_random_flagR this qopts qinterval "randecint" interval in
    let L value := stock_random_limitR this qlim 1 value in
    let P := (O ** C ** D ** I)%I in
    P ** L old ** (P -* L limit -* wp_block stock_decision_tu ρ ss K)
    |-- wp_block stock_decision_tu ρ (stock_schedule_write_limit :: ss) K.
  Proof.
    intros Hthis Hdelta Hconflicts Hlimit Hinter Htrunc O C D I L P.
    iIntros "(HP & (Hlim & Hcell) & HK)".
    rewrite (wp_block_unfold stock_decision_tu ρ (stock_schedule_write_limit :: ss) K).
    iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold stock_schedule_write_limit, wp_discard. cbn [valcat_of is_bf_glvalue].
    iApply wp_lval_assign.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver /=. unfold WPE.Mseq.
    iApply (wp_stock_schedule_interval_fields with "[$HP Hlim Hcell HK]");
      [exact Hthis|exact Hdelta|exact Hconflicts|exact Hlimit|exact Hinter|exact Htrunc|].
    iIntros (ft Hft) "(HO & HC & HD & HI)".
    unfold stock_schedule_limit_cell, stock_decision_this. iApply wp_lval_member; [reflexivity|].
    cbn [read_arrow]. iApply wp_glval_lval; [reflexivity|]. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_internal_class this qo false
      with "[$HO HC HD HI Hlim Hcell HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers].
    iDestruct (structR_reference_to with "Hlim") as "#Hlimref". iSplitR; [iExact "Hlimref"|].
    iDestruct (observe (reference_to Tlonglong _) with "Hcell") as "#Hcellref".
    iSplitR; [iExact "Hcellref"|].
    iEval (rewrite primR_anyR) in "Hcell". iFrame "Hcell". iIntros "Hcell".
    iEval (rewrite tptsto_fuzzyR_intro tptsto_fuzzyR_Vxxx_primR //) in "Hcell".
    iApply (ft_nop_seq _ _ _ (ft_nop_id stock_decision_tu) Hft).
    iApply wp_block_fupd_mono.
    iApply ("HK" with "[$HO $HC $HD $HI] [$Hlim $Hcell]").
  Qed.
End PhysicalSchedule.

Section BuiltinLogBoundary.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** Reduce the extracted builtin function to BRiCk's builtin semantics.
      The implementation must supply the last premise for the actual
      double logarithm. *)
  Lemma wp_stock_schedule_builtin_log (arg : ptr) q input result (Q : ptr -> epred) :
    let A := (arg |-> primR Tdouble q$m (stock_schedule_real input))%I in
    A ** (A -* wp_builtin "__builtin_log" (stock_schedule_log_type Tdouble)
      [stock_schedule_real input]
      (fun value => [| value = stock_schedule_real result |] **
        (Forall (rp : ptr), rp |-> primR Tdouble 1$m value -* Q rp))%I)
    |-- wp_func stock_decision_tu stock_schedule_builtin_log_ast [arg] Q.
  Proof.
    intros A. iIntros "[HA HK]".
    iApply wp_func_intro. unfold stock_schedule_builtin_log_ast. cbn.
    iApply wp_builtin_func_intro. cbn [read_args].
    iExists (stock_schedule_real input). iSplit.
    - iExists (cQp.mk false q). iFrame "HA".
    - iApply (wp_builtin_frame with "[] [HA HK]"); [|iApply ("HK" with "HA")].
      iIntros (value) "(_ & HK)". iExact "HK".
  Qed.
End BuiltinLogBoundary.

Definition stock_schedule_length_local := Ecast Cl2r (Evar "length" (Tconst Tuint)).
Definition stock_schedule_write_length :=
  Sexpr (Eassign
    (Emember true stock_decision_this (field_name.Id "randomized_deciding") false Tulonglong)
    (Ecast (Cintegral Tulonglong) stock_schedule_length_local) Tulonglong).

Lemma stock_schedule_length_write_in_tu :
  nth_error stock_start_random_after_count 2 = Some stock_schedule_write_length.
Proof. vm_compute. reflexivity. Qed.

Section WriteLength.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_schedule_write_length ρ (this pl : ptr) qo qlen old length ss K :
    _this ρ = this -> _local ρ "length" = pl -> 0 <= length <= 4294967295 ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let L := (pl |-> primR Tuint qlen$c (Vint length))%I in
    let R value := stock_random_remainingR this 1 value in
    O ** L ** R old ** (O -* L -* R length -* wp_block stock_decision_tu ρ ss K)
    |-- wp_block stock_decision_tu ρ (stock_schedule_write_length :: ss) K.
  Proof.
    intros Hthis Hlocal Hlength O L R. iIntros "(HO & HL & HR & HK)".
    rewrite (wp_block_unfold stock_decision_tu ρ (stock_schedule_write_length :: ss) K).
    iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold stock_schedule_write_length, wp_discard. cbn [valcat_of is_bf_glvalue].
    iApply wp_lval_assign.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver /=. unfold WPE.Mseq.
    iApply wp_operand_cast_integral. unfold stock_schedule_length_local.
    iApply (wp_stock_schedule_const_local with "[$HL HO HR HK]"); [now right; right|exact Hlocal|].
    iIntros "HL". iExists (Vint length). iSplitR.
    { iPureIntro. unfold conv_int. split.
      - rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia.
      - cbn [representation_type]. unfold to_unsigned.
        f_equal. symmetry. apply Z.mod_small. cbn. lia. }
    unfold stock_decision_this. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_internal_class this qo false
      with "[$HO HL HR HK]"); [exact Hthis|].
    iIntros "HO". cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tulonglong _) with "HR") as "#Href".
    iSplitR; [iExact "Href"|].
    iEval (unfold R, stock_random_remainingR; rewrite primR_anyR) in "HR". iFrame "HR". iIntros "HR".
    iEval (rewrite tptsto_fuzzyR_intro tptsto_fuzzyR_Vxxx_primR //) in "HR".
    iApply (ft_nop_seq _ _ _ (ft_nop_id stock_decision_tu) (ft_nop_id stock_decision_tu)).
    iApply wp_block_fupd_mono. iApply ("HK" with "HO HL HR").
  Qed.
End WriteLength.

Definition stock_schedule_builtin_call operand :=
  let ty := stock_schedule_log_type Tdouble in
  Ecall (Ecast (Cbuiltin2fun (Tptr ty)) (Eglobal stock_schedule_builtin_log_name ty)) [operand].

Section ScheduleLogCalls.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_schedule_call_one ρ name f ty (arg : Expr) input output
      (builtin : bool) (P : mpred) K :
    stock_decision_tu.(symbols) !! name = Some (Ofunction f) ->
    type_of_value (Ofunction f) = stock_schedule_log_type ty ->
    is_Some f.(f_body) ->
    (ty = Tdouble \/ ty = Tulonglong \/ ty = Tlonglong) -> type_of arg = ty ->
    ~~ is_raw_or_undef input ->
    (forall K_arg, P **
      (Forall ft, [| ft_nop stock_decision_tu ft |] -* P -* K_arg input ft)
      |-- wp_operand stock_decision_tu ρ arg K_arg) ->
    (forall (pa : ptr) (Q : ptr -> epred),
      let A := (pa |-> primR ty 1$m input)%I in
      P ** A ** (Forall (rp : ptr), P -* A -* rp |-> primR Tdouble 1$m (stock_schedule_real output) -* Q rp)
      |-- wp_func stock_decision_tu f [pa] Q) ->
    let F := stock_schedule_log_type ty in
    let callee := if builtin then Ecast (Cbuiltin2fun (Tptr F)) (Eglobal name F)
                  else Ecast Cfun2ptr (Eglobal name F) in
    denoteModule stock_decision_tu ** reference_to F (_global name) ** P **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* P -* K (stock_schedule_real output) ft)
    |-- wp_operand stock_decision_tu ρ (Ecall callee [arg]) K.
  Proof.
    intros Hsym Hfun [body Hbody] [-> | [-> | ->]] Harg Hvalid Hread Hcall F callee.
    all: iIntros "(#Hmod & #Href & HP & HK)".
    all: iDestruct (denoteModule_denoteSymbol _ _ _ Hsym with "Hmod") as "#Hcode".
    all: iEval (unfold denoteSymbol; rewrite Hbody _at_as_Rep) in "Hcode".
    all: assert (Hcallee : forall K_f,
      reference_to F (_global name) ** K_f (Vptr (_global name)) FreeTemps.id
      |-- wp_operand stock_decision_tu ρ callee K_f).
    all: try solve [intros K_f; unfold callee, F, stock_schedule_log_type;
      iIntros "[#Href HK]";
      destruct builtin; [iApply wp_operand_cast_builtin2fun_cpp|iApply wp_operand_cast_fun2ptr_cpp];
        iApply wp_lval_global; cbn [read_decl erase_qualifiers];
        iSplitR; [iExact "Href"|iExact "HK"|iExact "Href"|iExact "HK"]].
    all: iApply wp_operand_call; unfold wp_call; iIntros "%Hmodel";
      unfold callee, F, stock_schedule_log_type.
    all: destruct builtin; cbn [type_of valcat_of]; unfold wp_args; cbn; unfold WPE.Mseq;
      iApply (Hcallee with "[$Href HP HK]");
      iSplitR; [done| |done|]; iExists (_global name); iSplitR; [done| |done|].
    all: iIntros (pre post e Hargs);
      destruct pre as [|dummy [|extra ?]]; inversion Hargs; subst post e; simpl.
    all: iIntros (pa); iApply wp_initialize_intro_val;
      [unfold can_init; rewrite Harg; reflexivity|reflexivity|].
    all: iApply (Hread with "[$HP HK]"); iIntros (ft Hft) "HP Hinit".
    all: iEval (rewrite (tptsto_fuzzyR_Vxxx_primR _ _ _ Hvalid)) in "Hinit".
    all: iNext; iDestruct (code_at_ok stock_decision_tu Hmodel f (_global name) with "Hcode") as "Hf".
    all: iEval (rewrite Hfun) in "Hf"; iApply "Hf"; iApply (Hcall with "[$HP $Hinit HK]").
    all: iIntros (rp) "HP Hinit Hret".
    all: rewrite -interp_intro_seq -interp_intro_delete;
      iApply anyR_destroy_val_val; [reflexivity|].
    all: iEval (rewrite primR_anyR) in "Hinit"; iFrame "Hinit".
    all: iApply interp_intro_id; rewrite operand_receive.unlock; iExists (stock_schedule_real output).
    all: iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hret"; iFrame "Hret".
    all: iApply ("HK" with "[] HP"); iPureIntro;
      repeat apply ft_nop_seq; first [exact Hft|apply ft_nop_id].
  Qed.
End ScheduleLogCalls.

Section LogWrappers.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_builtin_log_result (input output : stock_schedule_double) : Prop :=
    forall K : val -> epred, K (stock_schedule_real output)
      |-- wp_builtin "__builtin_log" (stock_schedule_log_type Tdouble)
        [stock_schedule_real input] K.

  Local Lemma wp_stock_schedule_log_input ρ ty (pa : ptr) q input :
    (ty = Tulonglong \/ ty = Tlonglong) ->
    _local ρ "__x" = pa ->
    has_type_prop (Vint input) ty ->
    operand_holds ρ
      (Eexplicit_cast cast_style.c Tdouble
        (Ecast (Cnoop Tdouble) (Ecast (Cint2float Tdouble) (Ecast Cl2r (Evar "__x" ty)))))
      (stock_schedule_real (stock_schedule_of_int input))
      (pa |-> primR ty q$m (Vint input))%I.
  Proof.
    intros [-> | ->] Hlocal Htype K; iIntros "[HA HK]".
    all: iApply wp_operand_explicit_cast; iApply wp_operand_cast_noop; iApply wp_operand_cast_int2float.
    all: iApply wp_operand_cast_l2r_prim; iApply wp_glval_lval; [reflexivity|].
    all: iApply wp_lval_var; rewrite Hlocal; cbn [read_decl erase_qualifiers].
    all: iDestruct (observe (reference_to _ pa) with "HA") as "#Href".
    all: iSplitR; [iExact "Href"|]; iExists (Vint input); iSplit.
    all: try solve [iExists (cQp.mk false q); iFrame "HA"].
    all: iExists (stock_schedule_real (stock_schedule_of_int input)); iSplitR.
    all: try solve [iPureIntro; unfold conv_float; split; [exact Htype|reflexivity]].
    all: iSplitR; [rewrite has_type_nonptr //; iPureIntro; apply has_float_type|].
    all: iApply ("HK" with "[] HA"); iPureIntro; apply ft_nop_id.
  Qed.

  Theorem wp_stock_schedule_log_wrapper ty (pa : ptr) q input output (Q : ptr -> epred) :
    (ty = Tulonglong \/ ty = Tlonglong) ->
    has_type_prop (Vint input) ty ->
    stock_builtin_log_result (stock_schedule_of_int input) output ->
    let A := (pa |-> primR ty q$m (Vint input))%I in
    denoteModule stock_decision_tu **
    reference_to (stock_schedule_log_type Tdouble) (_global stock_schedule_builtin_log_name) ** A **
    (Forall (rp : ptr), A -* rp |-> primR Tdouble 1$m (stock_schedule_real output) -* Q rp)
    |-- wp_func stock_decision_tu (stock_schedule_log_ast ty) [pa] Q.
  Proof.
    intros Hty Htype Hprimitive A. iIntros "(#Hmod & #Href & HA & HQ)".
    assert (Hconst : q_const (decompose_type ty).1 = false) by (destruct Hty as [-> | ->]; reflexivity).
    iApply wp_func_intro. unfold stock_schedule_log_ast. cbn. rewrite Hconst. iNext. iApply wp_seq.
    rewrite wp_block_unfold. iApply wp_return. cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro. iIntros (rp).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    change (stock_schedule_log_body ty) with
      (stock_schedule_builtin_call
        (Eexplicit_cast cast_style.c Tdouble
          (Ecast (Cnoop Tdouble) (Ecast (Cint2float Tdouble) (Ecast Cl2r (Evar "__x" ty)))))).
    unfold stock_schedule_builtin_call.
    iApply (wp_stock_schedule_call_one _ stock_schedule_builtin_log_name stock_schedule_builtin_log_ast
      Tdouble _ (stock_schedule_real (stock_schedule_of_int input)) output true A
      with "[$Hmod $Href $HA HQ]");
      [exact stock_schedule_builtin_log_in_tu|reflexivity|eexists; reflexivity|
       now left|reflexivity|reflexivity| | |].
    - apply wp_stock_schedule_log_input; [exact Hty|reflexivity|exact Htype].
    - intros pb Qb. iIntros "(HA & HB & HK)".
      iApply (wp_stock_schedule_builtin_log _ _ _ output with "[$HB HA HK]").
      iIntros "HB". iApply Hprimitive. iSplitR; [done|].
      iIntros (rpb) "Hret". iApply ("HK" with "HA HB Hret").
    - iIntros (ft Hft) "HA Hret".
      iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hret".
      iApply Hft. iNext.
      rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
      iModIntro. unfold KP. simpl. iNext. iApply ("HQ" with "HA Hret").
  Qed.
  Theorem wp_stock_schedule_log_call ρ ty arg input output (P : mpred) K :
    (ty = Tulonglong \/ ty = Tlonglong) ->
    type_of arg = ty -> has_type_prop (Vint input) ty ->
    stock_builtin_log_result (stock_schedule_of_int input) output ->
    operand_holds ρ arg (Vint input) P ->
    denoteModule stock_decision_tu **
    reference_to (stock_schedule_log_type Tdouble) (_global stock_schedule_builtin_log_name) **
    reference_to (stock_schedule_log_type ty) (_global (stock_schedule_log_name ty)) ** P **
    (Forall ft, [| ft_nop stock_decision_tu ft |] -* P -* K (stock_schedule_real output) ft)
    |-- wp_operand stock_decision_tu ρ (stock_schedule_log ty arg) K.
  Proof.
    intros Hty Harg Htype Hprimitive Hread.
    let M := constr:((denoteModule stock_decision_tu **
      reference_to (stock_schedule_log_type Tdouble) (_global stock_schedule_builtin_log_name))%I) in
    set (State := (M ** P)%I).
    iIntros "(#Hmod & #Hbuiltin & #Hfun & HP & HK)". unfold stock_schedule_log.
    iApply (wp_stock_schedule_call_one _ (stock_schedule_log_name ty) (stock_schedule_log_ast ty)
      ty arg (Vint input) output false State with "[$Hmod $Hfun HP HK]").
    - destruct Hty as [-> | ->]; [exact stock_schedule_unsigned_log_in_tu|exact stock_schedule_signed_log_in_tu].
    - destruct Hty as [-> | ->]; reflexivity.
    - eexists; reflexivity.
    - tauto.
    - exact Harg.
    - reflexivity.
    - intros K_arg. iIntros "(((#Hmod & #Hbuiltin) & HP) & HK)".
      iApply (Hread with "[$HP HK]"). iIntros (ft Hft) "HP".
      iApply ("HK" with "[%] [HP]"); [exact Hft|]. iFrame "#∗".
    - intros pa Q. iIntros "(((#Hmod & #Hbuiltin) & HP) & HA & HK)".
      iApply (wp_stock_schedule_log_wrapper with "[$Hmod $Hbuiltin $HA HP HK]");
        [exact Hty|exact Htype|exact Hprimitive|].
      iIntros (rp) "HA Hret". iApply ("HK" with "[HP] HA Hret"). iFrame "#∗".
    - iSplitL "HP"; [unfold State; iFrame "#∗"|].
      iIntros (ft Hft) "(_ & HP)". iApply ("HK" with "[%] HP"); exact Hft.
  Qed.
End LogWrappers.

Section LogArithmetic.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_schedule_symbols : mpred :=
    (denoteModule stock_decision_tu **
     reference_to (stock_schedule_log_type Tdouble) (_global stock_schedule_builtin_log_name) **
     reference_to (stock_schedule_log_type Tulonglong) (_global (stock_schedule_log_name Tulonglong)) **
     reference_to (stock_schedule_log_type Tlonglong) (_global (stock_schedule_log_name Tlonglong)))%I.

  Theorem wp_stock_schedule_length_from_builtin ρ (this pcount : ptr)
      qo qopts qlen qcount setting count log_count length :
    _this ρ = this -> _local ρ "count" = pcount ->
    int_bound setting -> 0 <= count <= 18446744073709551605 -> 0 <= length <= 4294967295 ->
    stock_builtin_log_result (stock_schedule_of_int (count + 10)) log_count ->
    float_value.to_int (stock_schedule_length_double setting log_count) = Some length ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let F := stock_random_flagR this qopts qlen "randeclength" setting in
    let C := (pcount |-> primR Tulonglong qcount$c (Vint count))%I in
    operand_holds ρ stock_schedule_length_value (Vint length) (O ** F ** stock_schedule_symbols ** C)%I.
  Proof.
    intros Hthis Hcount Hsetting Hbound Hlength Hlog Htrunc O F C.
    apply (wp_stock_schedule_length_fields _ this qo qopts qlen setting log_count length);
      try assumption.
    intros K. iIntros "((HO & HF & (#Hmod & #Hbuiltin & #Hfun & #Hsigned) & HC) & HK)".
    iApply (wp_stock_schedule_log_call _ Tulonglong _ (count + 10) log_count C
      with "[$Hmod $Hbuiltin $Hfun $HC HO HF HK]");
      [now left|reflexivity| |exact Hlog| |].
    - rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=. lia.
    - apply wp_stock_schedule_count_plus_ten; assumption.
    - iIntros (ft Hft) "HC".
      iApply ("HK" with "[%] [HO HF HC]"); [exact Hft|]. iFrame "#∗".
  Qed.

  Theorem wp_stock_schedule_delta_from_builtin ρ (this : ptr) qo qs qphase phase log_phase :
    _this ρ = this -> -9223372036854775808 <= phase <= 9223372036854775807 ->
    stock_builtin_log_result (stock_schedule_of_int phase) log_phase ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let F := stock_random_phaseR this qs qphase phase in
    operand_holds ρ stock_schedule_delta_value (stock_schedule_real (stock_schedule_delta_double phase log_phase))
      (O ** F ** stock_schedule_symbols)%I.
  Proof.
    intros Hthis Hphase Hlog O F. apply (wp_stock_schedule_delta_fields _ this qo qs qphase phase log_phase);
      try assumption.
    intros K. iIntros "((HO & HF & (#Hmod & #Hbuiltin & #Hunsigned & #Hfun)) & HK)".
    iApply (wp_stock_schedule_log_call _ Tlonglong _ phase log_phase (O ** F)%I
      with "[$Hmod $Hbuiltin $Hfun $HO $HF HK]");
      [now right|reflexivity|apply stock_longlong_type; exact Hphase|exact Hlog| |].
    - intros K_arg. iIntros "((HO & HF) & HK)". unfold stock_schedule_read_phase.
      iApply (wp_stock_internal_nested_long with "[$HO $HF HK]"); [exact Hthis|].
      iIntros "HO HF". iApply ("HK" with "[] [$HO $HF]"). iPureIntro. apply ft_nop_id.
    - iIntros (ft Hft) "[HO HF]".
      iApply ("HK" with "[%] [HO HF]"); [exact Hft|]. iFrame "#∗".
  Qed.
End LogArithmetic.

Definition stock_schedule_length_decl :=
  Sdecl [Dvar "length" (Tconst Tuint) (Some stock_schedule_length_value)].
Definition stock_schedule_delta_decl :=
  Sdecl [Dvar "delta" (Tconst Tdouble) (Some stock_schedule_delta_value)].

Lemma stock_schedule_suffix_in_tu :
  stock_start_random_after_count =
    [stock_schedule_length_decl; stock_evsids_release_log; stock_schedule_write_length;
     stock_schedule_delta_decl; stock_schedule_write_limit; stock_evsids_release_log].
Proof. vm_compute. reflexivity. Qed.

Section ScheduleSuffix.
  Context `{Σ : cpp_logic} {σ : genv}.

  Local Lemma wp_stock_schedule_const_decl ρ name ty expr value rest (P : mpred) (K : Kpred) :
    (ty = Tuint \/ ty = Tdouble) -> can_init ty expr -> ~~ is_raw_or_undef value ->
    (forall p : ptr, operand_holds (Rbind name p ρ) expr value P) ->
    P ** (Forall (p : ptr), P -* p |-> primR ty 1$c value -*
      wp_block stock_decision_tu (Rbind name p ρ) rest
        (Kfree stock_decision_tu (FreeTemps.id >*> FreeTemps.delete (Some name) (Tconst ty) p)%free K))
    |-- wp_block stock_decision_tu ρ (Sdecl [Dvar name (Tconst ty) (Some expr)] :: rest) K.
  Proof.
    intros [-> | ->] Hinit Hvalid Hread; iIntros "[HP HK]".
    all: rewrite (wp_block_unfold stock_decision_tu ρ (_ :: rest) K) wp_decls_eq /=.
    all: iModIntro; iNext; iIntros (p); iApply wp_initialize_unqualified_intro_val;
      [exact Hinit|reflexivity|reflexivity|].
    all: iApply (Hread p with "[$HP HK]"); iIntros (ft Hft) "HP Hlocal".
    all: iEval (rewrite (tptsto_fuzzyR_Vxxx_primR _ _ _ Hvalid)) in "Hlocal".
    all: iApply Hft; do 2 iModIntro; iNext; iModIntro.
    all: iApply ("HK" with "HP Hlocal").
  Qed.
  Theorem wp_stock_schedule_suffix ρ (this pcount : ptr)
      qo qoptslen qlen qoptsint qinterval qs qphase qstats qconf qlim
      phase conflicts setting interval remaining old_limit length limit log_count log_phase (K : Kpred) :
    _this ρ = this -> _local ρ "count" = pcount ->
    0 <= phase <= 9223372036854775807 ->
    -9223372036854775808 <= conflicts <= 9223372036854775807 ->
    int_bound setting -> int_bound interval ->
    0 <= length <= 4294967295 -> -9223372036854775808 <= limit <= 9223372036854775807 ->
    stock_builtin_log_result (stock_schedule_of_int (phase + 10)) log_count ->
    stock_builtin_log_result (stock_schedule_of_int phase) log_phase ->
    float_value.to_int (stock_schedule_length_double setting log_count) = Some length ->
    float_value.to_int (stock_schedule_interval_double conflicts
      (stock_schedule_delta_double phase log_phase) interval) = Some limit ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let F := stock_random_flagR this qoptslen qlen "randeclength" setting in
    let I := stock_random_flagR this qoptsint qinterval "randecint" interval in
    let Phase := stock_random_phaseR this qs qphase phase in
    let C := stock_random_conflictsR this qstats qconf conflicts in
    let Count := (pcount |-> primR Tulonglong 1$c (Vint phase))%I in
    let R n := stock_random_remainingR this 1 n in
    let L n := stock_random_limitR this qlim 1 n in
    O ** F ** I ** Phase ** C ** Count ** R remaining ** L old_limit ** stock_schedule_symbols **
    (O -* F -* I -* Phase -* C -* Count -* R length -* L limit -* K Normal)
    |-- wp_block stock_decision_tu ρ stock_start_random_after_count K.
  Proof.
    intros Hthis Hcount Hphase Hconflicts Hsetting Hinter Hlength Hlimit Hlogcount Hlogphase
      Htrunc Hlimitcast O F I Phase C Count R L.
    iIntros "(HO & HF & HI & Hphase & HC & Hcount & HR & HL & (#Hmod & #Hbuiltin & #Hunsigned & #Hsigned) & HK)".
    rewrite stock_schedule_suffix_in_tu. unfold stock_schedule_length_decl.
    iApply (wp_stock_schedule_const_decl _ _ _ _ (Vint length) _ (O ** F ** stock_schedule_symbols ** Count)%I
      with "[$HO $HF $Hmod $Hbuiltin $Hunsigned $Hsigned $Hcount HI Hphase HC HR HL HK]");
      [now left|reflexivity|reflexivity| |].
    { intros plen.
      apply (wp_stock_schedule_length_from_builtin _ this pcount qo qoptslen qlen 1 setting phase log_count length);
        try assumption; try lia. }
    iIntros (plen) "(HO & HF & _ & Hcount) Hlength".
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro.
    iApply wp_stock_evsids_release_log. simpl. iApply wp_block_fupd_mono.
    iApply (wp_stock_schedule_write_length _ this plen qo 1 remaining length
      with "[$HO $Hlength $HR HF HI Hphase HC Hcount HL HK]"); [exact Hthis|reflexivity|exact Hlength|].
    iIntros "HO Hlength HR". unfold stock_schedule_delta_decl.
    iApply (wp_stock_schedule_const_decl _ _ _ _ (stock_schedule_real (stock_schedule_delta_double phase log_phase))
      _ (O ** Phase ** stock_schedule_symbols)%I
      with "[$HO $Hphase $Hmod $Hbuiltin $Hunsigned $Hsigned HF HI HC Hcount Hlength HR HL HK]");
      [now right|reflexivity|reflexivity| |].
    { intros pdelta. apply (wp_stock_schedule_delta_from_builtin _ this qo qs qphase phase log_phase);
        [exact Hthis|lia|exact Hlogphase]. }
    iIntros (pdelta) "(HO & Hphase & _) Hdelta".
    iApply (wp_stock_schedule_write_limit _ this pdelta qo qstats qconf qoptsint qinterval 1
      qlim conflicts (stock_schedule_delta_double phase log_phase) interval old_limit limit
      with "[$HO $HC $Hdelta $HI $HL HF Hphase Hcount Hlength HR HK]");
      [exact Hthis|reflexivity|exact Hconflicts|exact Hlimit|exact Hinter|exact Hlimitcast|].
    iIntros "(HO & HC & Hdelta & HI) HL".
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro.
    iApply wp_stock_evsids_release_log. simpl. iApply wp_block_nil.
    iModIntro. rewrite /Kfree /Kfree_inner /KP /= -interp_intro_seq -interp_intro_id -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Hdelta". iFrame "Hdelta".
    rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Hlength". iFrame "Hlength".
    iApply ("HK" with "HO HF HI Hphase HC Hcount HR HL").
  Qed.
End ScheduleSuffix.

Section StartSchedule.
  Context `{Σ : cpp_logic} {σ : genv}.

  Theorem wp_stock_start_random_scheduled (this : ptr)
      qo qopts qrand qoptslen qlen qoptsint qinterval qs qstats qconf qlim
      flag old_phase conflicts setting interval remaining old_limit length limit log_count log_phase
      (Q : ptr -> epred) :
    flag <> 0 -> 0 <= old_phase < 9223372036854775807 ->
    -9223372036854775808 <= conflicts <= 9223372036854775807 ->
    int_bound setting -> int_bound interval ->
    0 <= length <= 4294967295 -> -9223372036854775808 <= limit <= 9223372036854775807 ->
    let phase := old_phase + 1 in
    stock_builtin_log_result (stock_schedule_of_int (phase + 10)) log_count ->
    stock_builtin_log_result (stock_schedule_of_int phase) log_phase ->
    float_value.to_int (stock_schedule_length_double setting log_count) = Some length ->
    float_value.to_int (stock_schedule_interval_double conflicts
      (stock_schedule_delta_double phase log_phase) interval) = Some limit ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let G := stock_random_flagR this qopts qrand "randec" flag in
    let F := stock_random_flagR this qoptslen qlen "randeclength" setting in
    let I := stock_random_flagR this qoptsint qinterval "randecint" interval in
    let Phase n := stock_random_phaseR this qs 1 n in
    let C := stock_random_conflictsR this qstats qconf conflicts in
    let R n := stock_random_remainingR this 1 n in
    let L n := stock_random_limitR this qlim 1 n in
    O ** G ** F ** I ** Phase old_phase ** C ** R remaining ** L old_limit ** stock_schedule_symbols **
    (Forall (rp : ptr), O -* G -* F -* I -* Phase phase -* C -* R length -* L limit -*
      rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method stock_decision_tu stock_start_random_ast [this] Q.
  Proof.
    intros Hflag Hphase Hconflicts Hsetting Hinter Hlength Hlimit phase Hlogcount Hlogphase
      Htrunc Hlimitcast O G F I Phase C R L.
    iIntros "(HO & HG & HF & HI & Hphase & HC & HR & HL & Hsym & HQ)".
    iApply (wp_stock_start_random_prefix with "[$HO $HG $Hphase HF HI HC HR HL Hsym HQ]"); [exact Hphase|].
    rewrite (proj2 (Z.eqb_neq flag 0) Hflag).
    iIntros (pcount) "HO HG Hphase Hcount".
    iApply (wp_stock_schedule_suffix _ this pcount qo qoptslen qlen qoptsint qinterval qs 1
      qstats qconf qlim phase conflicts setting interval remaining old_limit length limit log_count log_phase
      with "[$HO $HF $HI $Hphase $HC $Hcount $HR $HL $Hsym HG HQ]");
      [reflexivity|reflexivity|lia|exact Hconflicts|exact Hsetting|exact Hinter|exact Hlength|exact Hlimit|
       exact Hlogcount|exact Hlogphase|exact Htrunc|exact Hlimitcast|].
    iIntros "HO HF HI Hphase HC Hcount HR HL".
    rewrite /Kfree /Kfree_inner /= -interp_intro_seq -interp_intro_id -interp_intro_delete.
    iApply anyR_destroy_val_val; [reflexivity|].
    iEval (rewrite primR_anyR) in "Hcount". iFrame "Hcount".
    unfold Kmeth, KP. simpl. iSplitR; [done|]. iIntros (rp) "Hret !>".
    iApply ("HQ" with "HO HG HF HI Hphase HC HR HL Hret").
  Qed.
End StartSchedule.

Section ScheduleAtCallSite.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** Connect the stock depth gate and start call to the implementation
      of the scheduling arithmetic. Keep the caller's other state framed
      across the call and thread the updated scheduling fields into the
      candidate block. *)
  Theorem wp_stock_random_sequence_scheduled ρ (this assumptions constraint : ptr)
      qo qlevel qa qab qae qc qcb qce
      qopts qrand qoptslen qlen qoptsint qinterval qphase qstats qconf qlim
      flag old_phase conflicts setting interval remaining old_limit length limit
      log_count log_phase level nassumptions nconstraint
      (Extra : mpred) (Q : ptr -> epred) :
    _this ρ = this -> get_return_type ρ = Tint -> is_Some (size_of σ Tint) -> int_bound level ->
    0 <= nassumptions -> 0 <= nconstraint <= 9223372036854775807 ->
    let bit := if Z.eqb nconstraint 0 then 0 else 1 in
    nassumptions + bit <= 2147483647 ->
    let deep := bool_decide (level > nassumptions + bit) in
    let phase := old_phase + 1 in
    (remaining = 0 -> deep = false ->
      flag <> 0 /\ 0 <= old_phase < 9223372036854775807 /\
      -9223372036854775808 <= conflicts <= 9223372036854775807 /\
      int_bound setting /\ int_bound interval /\
      0 <= length <= 4294967295 /\ -9223372036854775808 <= limit <= 9223372036854775807 /\
      stock_builtin_log_result (stock_schedule_of_int (phase + 10)) log_count /\
      stock_builtin_log_result (stock_schedule_of_int phase) log_phase /\
      float_value.to_int (stock_schedule_length_double setting log_count) = Some length /\
      float_value.to_int (stock_schedule_interval_double conflicts
        (stock_schedule_delta_double phase log_phase) interval) = Some limit) ->
    let O := (this |-> structR stock_internal_class qo$m)%I in
    let R n := stock_random_remainingR this 1 n in
    let L := stock_satisfied_intR this "level" qlevel level in
    let A := stock_int_vector_fieldR this assumptions "assumptions" qa qab qae nassumptions in
    let C := stock_int_vector_fieldR this constraint "constraint" qc qcb qce nconstraint in
    let G := stock_random_flagR this qopts qrand "randec" flag in
    let F := stock_random_flagR this qoptslen qlen "randeclength" setting in
    let I := stock_random_flagR this qoptsint qinterval "randecint" interval in
    let Phase n := stock_random_phaseR this qphase 1 n in
    let Conflicts := stock_random_conflictsR this qstats qconf conflicts in
    let Limit n := stock_random_limitR this qlim 1 n in
    let State n p l := (denoteModule stock_decision_tu ** O ** R n ** L ** A ** C **
      G ** F ** I ** Phase p ** Conflicts ** Limit l ** stock_schedule_symbols ** Extra)%I in
    State remaining old_phase old_limit **
    (if Z.eqb remaining 0 then
       if deep then
         State remaining old_phase old_limit -*
         Forall (rp : ptr), rp |-> primR Tint 1$m (Vint 0) -* Q rp
       else State length phase limit -*
         wp_block stock_decision_tu ρ stock_random_after_sequence (Kmeth Q)
     else State remaining old_phase old_limit -*
       wp_block stock_decision_tu ρ stock_random_after_sequence (Kmeth Q))%I
    |-- wp_block stock_decision_tu ρ stock_random_decision_after_satisfied (Kmeth Q).
  Proof.
    intros Hthis Hret Hsize Hlevel Hassumptions Hconstraint bit Hdepth deep phase Hschedule
      O R L A C G F I Phase Conflicts Limit State.
    set (ExtraBefore := (G ** F ** I ** Phase old_phase ** Conflicts ** Limit old_limit **
      stock_schedule_symbols ** Extra)%I).
    iIntros "(Hstate & Hnext)".
    iApply (wp_stock_random_sequence_branch ρ this assumptions constraint qo 1
      qlevel qa qab qae qc qcb qce remaining level nassumptions nconstraint
      ExtraBefore (State length phase limit) Q with "[$Hstate Hnext]");
      [exact Hthis|exact Hret|exact Hsize|exact Hlevel|exact Hassumptions|
       exact Hconstraint|exact Hdepth| |iExact "Hnext"].
    intros Hremaining Hdeep.
    destruct (Hschedule Hremaining Hdeep) as
      (Hflag & Hphase & Hconflicts & Hsetting & Hinter & Hlength & Hlimit &
       Hlogcount & Hlogphase & Htrunc & Hlimitcast).
    unfold ExtraBefore. iIntros "(HO & HR & HL & HA & HC & HG & HF & HI & HP & HX & HY & Hsym & HE)".
    iDestruct "Hsym" as "(#Hmod & #Hbuiltin & #Hlogcount & #Hlogphase)".
    iApply (wp_stock_start_random_scheduled this qo qopts qrand qoptslen qlen qoptsint qinterval
      qphase qstats qconf qlim flag old_phase conflicts setting interval remaining old_limit
      length limit log_count log_phase _ with "[$HO $HR $HG $HF $HI $HP $HX $HY HL HA HC HE]");
      [exact Hflag|exact Hphase|exact Hconflicts|exact Hsetting|exact Hinter|
       exact Hlength|exact Hlimit|exact Hlogcount|exact Hlogphase|exact Htrunc|exact Hlimitcast|].
    iSplitR "HL HA HC HE"; [iFrame "#"|].
    iIntros (rp) "HO HG HF HI HP HX HR HY Hret".
    unfold State, stock_schedule_symbols. iFrame "#∗".
  Qed.
End ScheduleAtCallSite.
