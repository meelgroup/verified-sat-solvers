(*
 * Layer 3: Concrete BRiCk Verification of Core Inprocessing Primitives &
 *          Foundational Rounds (`InprocBaseProof.v`)
 *
 * Verifies the foundational inprocessing infrastructure and first five
 * preprocessing/inprocessing methods of `CaDiCaL::CdclKernel` directly
 * against `cadical_core_cpp.source` with ZERO `Admitted`, ZERO `Abort`,
 * ZERO custom `Axiom`/`Parameter`, and ZERO `iLöb` (every loop proved via
 * explicit finite-fuel structural induction `wp_block_while_fuel`):
 *
 *   1. `CdclKernel::build_irred_occ()`       (`wp_m_build_irred_occ`)
 *   2. `CdclKernel::simplify_root_clauses()` (`wp_m_simplify_root_clauses`)
 *   3. `CdclKernel::substitute_equiv_var()`  (`wp_m_substitute_equiv_var`)
 *   4. `CdclKernel::decompose_round()`       (`wp_m_decompose_round`)
 *   5. `CdclKernel::subsume_round()`         (`wp_m_subsume_round`)
 *)
#[local] Set Warnings "-rewrite-rw,-notation-overridden,-notation-incompatible-prefix".
Require Import skylabs.prelude.base.
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.notations.
Require Import skylabs.lang.cpp.compile.
From stdpp Require Import list.
From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From CaDiCaLVerif.spec Require Import
  SatModel CdclModel InprocessingModel TerminationModel.
From CaDiCaLVerif.iface Require Import
  CoreIfaces KernelIface InprocessingIface.
From CaDiCaLVerif.ast Require Import cadical_core_cpp.
From CaDiCaLVerif.cadical Require Import
  BrickTac KernelArena TrailProof ArenaExtendProof CdclCoreProof.

Open Scope Z_scope.
#[local] Arguments conj {_ _} & _ _.
#[local] Arguments or_introl {_ _} & _.
#[local] Arguments or_intror {_ _} & _.

#[local] Tactic Notation "iStepL" open_constr(lem) "with" constr(hyps) :=
  iApply lem; cycle -1; [iSplitL hyps | ..]; cycle 2.

(* ========================================================================== *)
(** ** 1. 3-Address ANF Combinators for Inprocessing (`InprocCombinators`)    *)
(* ========================================================================== *)

Section InprocCombinators.
  Context `{Σ : cpp_logic} {σ : genv}.

  Let tu := cadical_core_cpp.source.
  #[local] Abbreviation _field := (@o_field σ).

  (** `x <op> -y` on two local `int` variables: *)
  Lemma wp_cmp_local_neg_local (ρ : region)
      (op : BinOp) (x y : ident) (px py : ptr) (qx qy : Qp)
      (zx zy : Z) (b : bool) K :
    _local ρ x = px -> _local ρ y = py ->
    int_bound zx -> int_bound zy -> int_bound (-zy) ->
    cmp_op_bool op zx (-zy) = Some b ->
    (px |-> primR Tint qx$m (Vint zx) ** py |-> primR Tint qy$m (Vint zy)) **
    (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -*
       (px |-> primR Tint qx$m (Vint zx) ** py |-> primR Tint qy$m (Vint zy)) -*
       K (Vbool b) ft)
    |-- wp_operand tu ρ
          (Ebinop op (Ecast Cl2r (Evar x Tint))
                     (Eunop Uminus (Ecast Cl2r (Evar y Tint)) Tint) Tbool) K.
  Proof.
    intros Hx Hy Hzx Hzy Hnzy Hcmp.
    apply (wp_op_cmp_int tu ρ op _ _ zx (-zy) b
             (px |-> primR Tint qx$m (Vint zx) ** py |-> primR Tint qy$m (Vint zy)));
      [reflexivity | reflexivity | exact Hzx | exact Hnzy | exact Hcmp |
       intros K1; apply (wp_op_local_int_ft tu ρ x px qx zx _); exact Hx |].
    intros K2.
    apply (wp_op_neg_int_ft tu ρ _ zy); [reflexivity | exact Hzy | exact Hnzy |].
    intros Ke. iIntros "[[Hpx Hpy] HKe]".
    iApply (wp_op_local_int with "[$Hpy Hpx HKe]"); [exact Hy|].
    iIntros "Hpy". iApply ("HKe" with "[%] [$Hpx $Hpy]"); exact (ft_nop_id tu).
  Qed.

  (** `b_var` boolean condition evaluator: *)
  Lemma wp_cmp_local_bool (ρ : region)
      (x : ident) (px : ptr) (q : Qp) (b : bool) K :
    _local ρ x = px ->
    px |-> primR Tbool q$m (Vbool b) **
    (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -*
       px |-> primR Tbool q$m (Vbool b) -* K (Vbool b) ft)
    |-- wp_operand tu ρ (Ecast Cl2r (Evar x Tbool)) K.
  Proof.
    intros Hlx; apply wp_op_local_bool_only; exact Hlx.
  Qed.

  (** `this->fnm` boolean condition evaluator: *)
  Lemma wp_cmp_field_bool (ρ : region)
      (cls : globname) (fnm : PrimString.string)
      (this : ptr) (qf qs : Qp) (b : bool) K :
    _this ρ = this ->
    (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tbool qf$m (Vbool b) **
     this |-> structR cls qs$m) **
    (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -*
       (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tbool qf$m (Vbool b) **
        this |-> structR cls qs$m) -* K (Vbool b) ft)
    |-- wp_operand tu ρ
          (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id fnm) false Tbool)) K.
  Proof.
    intros Hth; apply (wp_op_field_bool_only tu ρ cls fnm false); exact Hth.
  Qed.

  (** `this->arr[idx_nm] = -val_nm;` *)
  Lemma wp_stmt_set_arr_neg_var (ρ : region)
      (cls : globname) (arr_nm : PrimString.string) (idx_nm val_nm : ident)
      (ss : list Stmt) (K : Kpred)
      (this arr_p idx_p val_p : ptr) (qf qi qv qs : Qp)
      (xs : list Z) (idx old_z val_z : Z) :
    _this ρ = this -> _local ρ idx_nm = idx_p -> _local ρ val_nm = val_p ->
    0 <= idx -> xs !! Z.to_nat idx = Some old_z ->
    int_bound val_z -> int_bound (-val_z) ->
    this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
    arr_p |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) xs **
    this |-> structR cls qs$m **
    idx_p |-> primR Tint qi$m (Vint idx) **
    val_p |-> primR Tint qv$m (Vint val_z) **
    (this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) -*
     arr_p |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) (<[Z.to_nat idx := -val_z]> xs) -*
     this |-> structR cls qs$m -*
     idx_p |-> primR Tint qi$m (Vint idx) -*
     val_p |-> primR Tint qv$m (Vint val_z) -*
     wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Eassign
            (Esubscript
              (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id arr_nm) false (Tptr Tint)))
              (Ecast Cl2r (Evar idx_nm Tint)) Tint)
            (Eunop Uminus (Ecast Cl2r (Evar val_nm Tint)) Tint) Tint) :: ss) K.
  Proof.
    intros Hth Hli Hlv Hge Hlook Hvz Hnvz.
    iIntros "(Hfp & Harr & Hst & Hidx & Hval & Hnext)".
    iApply (wp_block_assign_arr_int_r tu ρ cls arr_nm (Ecast Cl2r (Evar idx_nm Tint)) _ ss K
              this arr_p qf qs xs idx old_z (-val_z)
              (idx_p |-> primR Tint qi$m (Vint idx) ** val_p |-> primR Tint qv$m (Vint val_z))
              with "[$Hfp $Harr $Hst $Hidx $Hval Hnext]");
      [exact cadical_tu_cpp17 | exact Hth | reflexivity | exact Hge | exact Hlook | |
       intros Ki; apply (wp_op_local_int_ft tu ρ idx_nm idx_p qi idx _); exact Hli |
       iIntros "Hfp Harr Hst [Hidx Hval]"; iApply ("Hnext" with "Hfp Harr Hst Hidx Hval")].
    intros Kr. apply (wp_op_neg_int_ft tu ρ _ val_z);
      [reflexivity | exact Hvz | exact Hnvz |].
    intros Ke. iIntros "[(Hfp & Harr & Hst & Hidx & Hval) HKe]".
    iApply (wp_op_local_int with "[$Hval Hfp Harr Hst Hidx HKe]"); [exact Hlv|].
    iIntros "Hval". iApply ("HKe" with "[%] [$Hfp $Harr $Hst $Hidx $Hval]"); exact (ft_nop_id tu).
  Qed.

  (** `x = this->fnm;` *)
  Lemma wp_stmt_set_local_field (ρ : region)
      (x : ident) (cls : globname) (fnm : PrimString.string)
      (ss : list Stmt) (K : Kpred)
      (px this : ptr) (qf qs : Qp) (old_z zf : Z) :
    _local ρ x = px -> _this ρ = this ->
    px |-> primR Tint 1$m (Vint old_z) **
    this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint zf) **
    this |-> structR cls qs$m **
    (px |-> primR Tint 1$m (Vint zf) -*
     this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint zf) -*
     this |-> structR cls qs$m -* wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Eassign (Evar x Tint)
            (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id fnm) false Tint))
            Tint) :: ss) K.
  Proof.
    intros Hlx Hth. iIntros "(Hx & Hf & Hst & Hnext)".
    iApply (wp_block_assign_local_int_r tu ρ x _ ss K px old_z zf
              (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint zf) **
               this |-> structR cls qs$m)
              with "[$Hx $Hf $Hst Hnext]");
      [exact cadical_tu_cpp17 | exact Hlx | |
       iIntros "Hx [Hf Hst]"; iApply ("Hnext" with "Hx Hf Hst")].
    intros Kr. iIntros "[[Hx [Hf Hst]] HKr]".
    iApply (wp_op_field_int _ _ cls fnm false with "[$Hf $Hst Hx HKr]"); [exact Hth|].
    iIntros "Hf Hst". iApply ("HKr" with "[%] [$Hx $Hf $Hst]"); exact (ft_nop_id tu).
  Qed.

  (** `x = this->fnm <op> c;` *)
  Lemma wp_stmt_set_local_field_op_const (ρ : region)
      (x : ident) (cls : globname) (fnm : PrimString.string) (op : BinOp)
      (ss : list Stmt) (K : Kpred)
      (px this : ptr) (qf qs : Qp) (old_z zf c res : Z) :
    _local ρ x = px -> _this ρ = this ->
    int_bound zf -> int_bound c -> int_bound res ->
    match op with Badd => res = zf + c | Bsub => res = zf - c | Bmul => res = zf * c | Bdiv => c <> 0 /\ res = Z.quot zf c | _ => False end ->
    px |-> primR Tint 1$m (Vint old_z) **
    this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint zf) **
    this |-> structR cls qs$m **
    (px |-> primR Tint 1$m (Vint res) -*
     this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint zf) -*
     this |-> structR cls qs$m -* wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Eassign (Evar x Tint)
            (Ebinop op
              (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id fnm) false Tint))
              (Eint c Tint) Tint) Tint) :: ss) K.
  Proof.
    intros Hlx Hth Hzf Hc Hr Hop. iIntros "(Hx & Hf & Hst & Hnext)".
    iApply (wp_block_assign_local_int_r tu ρ x _ ss K px old_z res
              (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint zf) **
               this |-> structR cls qs$m)
              with "[$Hx $Hf $Hst Hnext]");
      [exact cadical_tu_cpp17 | exact Hlx | |
       iIntros "Hx [Hf Hst]"; iApply ("Hnext" with "Hx Hf Hst")].
    intros Kr. apply (wp_op_bin_int tu ρ op _ _ zf c res _);
      [reflexivity | reflexivity | exact Hzf | exact Hc | exact Hr | exact Hop | |
       intros K2; apply wp_op_int_ft; exact Hc].
    intros K1. iIntros "[[Hx [Hf Hst]] HK1]".
    iApply (wp_op_field_int _ _ cls fnm false with "[$Hf $Hst Hx HK1]"); [exact Hth|].
    iIntros "Hf Hst". iApply ("HK1" with "[%] [$Hx $Hf $Hst]"); exact (ft_nop_id tu).
  Qed.

  (** `this->f1 = this->f2 + c;` (for distinct fields `f1 <> f2`, e.g. `next_inprobe = conflicts + 6000;`): *)
  Lemma wp_stmt_set_field_other_field_const (ρ : region)
      (cls : globname) (f1 f2 : PrimString.string)
      (ss : list Stmt) (K : Kpred)
      (this : ptr) (qs q2 : Qp) (old_z z2 c res : Z) :
    _this ρ = this ->
    int_bound z2 -> int_bound c -> int_bound res ->
    res = z2 + c ->
    this ,, _field (Field cls (field_name.Id f1)) |-> primR Tint 1$m (Vint old_z) **
    this ,, _field (Field cls (field_name.Id f2)) |-> primR Tint q2$m (Vint z2) **
    this |-> structR cls qs$m **
    (this ,, _field (Field cls (field_name.Id f1)) |-> primR Tint 1$m (Vint res) -*
     this ,, _field (Field cls (field_name.Id f2)) |-> primR Tint q2$m (Vint z2) -*
     this |-> structR cls qs$m -* wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Eassign
            (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id f1) false Tint)
            (Ebinop Badd
              (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id f2) false Tint))
              (Eint c Tint) Tint) Tint) :: ss) K.
  Proof.
    intros Hth Hz2 Hc Hr Heq.
    exact (wp_stmt_set_field_field_const ρ cls f1 f2 Badd ss K this qs q2 old_z z2 c res Hth Hz2 Hc Hr Heq).
  Qed.

  (** `this->fn(a1_nm, c2);` (void member call with local int + constant int): *)
  Lemma wp_expr_mcall2_local_const (ρ : region) (a1_nm : ident)
      (fn : obj_name) (m : Method) (ss : list Stmt) (K : Kpred)
      (this p1_loc : ptr) (qs q1 : Qp) (z1 c2 : Z) (P Qpost : mpred) :
    _this ρ = this -> _local ρ a1_nm = p1_loc ->
    int_bound c2 ->
    tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed kernel_cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint; Tint]))) ->
    is_Some m.(m_body) ->
    (forall (pa1 pa2 : ptr) (Qm : ptr -> epred),
       this |-> structR kernel_cls qs$m **
       pa1 |-> primR Tint 1$m (Vint z1) **
       pa2 |-> primR Tint 1$m (Vint c2) ** P **
       (Forall rp : ptr,
          pa1 |-> primR Tint 1$m (Vint z1) -*
          pa2 |-> primR Tint 1$m (Vint c2) -*
          Qpost -*
          rp |-> primR Tvoid 1$m Vvoid -*
          Qm rp)
       |-- wp_method tu m [this; pa1; pa2] Qm) ->
    this |-> structR kernel_cls qs$m **
    p1_loc |-> primR Tint q1$m (Vint z1) ** P **
    (Qpost -* p1_loc |-> primR Tint q1$m (Vint z1) -* wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Emember_call true
            (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint; Tint])))
            (Ethis (Tptr (Tnamed kernel_cls)))
            [Ecast Cl2r (Evar a1_nm Tint); Eint c2 Tint]) :: ss) K.
  Proof.
    intros Hth Hl1 Hc2 Hsym Hty Hbdy Hmwp.
    iIntros "(Hst & Ha1 & HP & Hnext)".
    iApply (wp_block_expr_m tu ρ _ ss K Vvoid
              (this |-> structR kernel_cls qs$m ** p1_loc |-> primR Tint q1$m (Vint z1) ** P)
              (Qpost ** p1_loc |-> primR Tint q1$m (Vint z1))
              with "[$Hst $Ha1 $HP Hnext]");
      [reflexivity | reflexivity | |
       iIntros "[HQ Ha1]"; iApply ("Hnext" with "HQ Ha1")].
    intros Ke. iIntros "[(Hst & Ha1 & HP) HKe]".
    iApply wp_operand_models; iIntros "Hmod".
    iApply (wp_op_mcall2 tu ρ kernel_cls fn m (AKInt z1) (AKInt c2) RKVoid _ _ this qs
              (p1_loc |-> primR Tint q1$m (Vint z1) ** P)
              (Qpost ** p1_loc |-> primR Tint q1$m (Vint z1))
              with "[$Hmod $Hst $Ha1 $HP HKe]");
      [exact cadical_tu_cpp17 | exact Hth | exact Hsym | exact Hty | exact Hbdy |
       reflexivity | reflexivity |
       intros K1; apply (wp_op_local_int_ft _ _ a1_nm p1_loc q1 z1 P); exact Hl1 |
       intros K2; apply wp_op_int_ft; exact Hc2 | |
       iIntros (ft Hft) "HQ"; iApply ("HKe" with "[%] HQ"); exact Hft].
    intros pa1 pa2 Qm. iIntros "(Hst & Hpa1 & Hpa2 & [Ha1 HP] & HQm)".
    iApply (Hmwp pa1 pa2 with "[$Hst $Hpa1 $Hpa2 $HP Ha1 HQm]").
    iIntros (rp) "Hpa1 Hpa2 HQpost Hrp".
    iApply ("HQm" with "Hpa1 Hpa2 [$HQpost $Ha1] Hrp").
  Qed.

  (** `this->fn(-a1_nm, c2);` (void member call with negated local int + constant int): *)
  Lemma wp_expr_mcall2_neg_local_const (ρ : region) (a1_nm : ident)
      (fn : obj_name) (m : Method) (ss : list Stmt) (K : Kpred)
      (this p1_loc : ptr) (qs q1 : Qp) (z1 c2 : Z) (P Qpost : mpred) :
    _this ρ = this -> _local ρ a1_nm = p1_loc ->
    int_bound z1 -> int_bound (-z1) -> int_bound c2 ->
    tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed kernel_cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint; Tint]))) ->
    is_Some m.(m_body) ->
    (forall (pa1 pa2 : ptr) (Qm : ptr -> epred),
       this |-> structR kernel_cls qs$m **
       pa1 |-> primR Tint 1$m (Vint (-z1)) **
       pa2 |-> primR Tint 1$m (Vint c2) ** P **
       (Forall rp : ptr,
          pa1 |-> primR Tint 1$m (Vint (-z1)) -*
          pa2 |-> primR Tint 1$m (Vint c2) -*
          Qpost -*
          rp |-> primR Tvoid 1$m Vvoid -*
          Qm rp)
       |-- wp_method tu m [this; pa1; pa2] Qm) ->
    this |-> structR kernel_cls qs$m **
    p1_loc |-> primR Tint q1$m (Vint z1) ** P **
    (Qpost -* p1_loc |-> primR Tint q1$m (Vint z1) -* wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Emember_call true
            (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint; Tint])))
            (Ethis (Tptr (Tnamed kernel_cls)))
            [Eunop Uminus (Ecast Cl2r (Evar a1_nm Tint)) Tint; Eint c2 Tint]) :: ss) K.
  Proof.
    intros Hth Hl1 Hz1 Hnz1 Hc2 Hsym Hty Hbdy Hmwp.
    iIntros "(Hst & Ha1 & HP & Hnext)".
    iApply (wp_block_expr_m tu ρ _ ss K Vvoid
              (this |-> structR kernel_cls qs$m ** p1_loc |-> primR Tint q1$m (Vint z1) ** P)
              (Qpost ** p1_loc |-> primR Tint q1$m (Vint z1))
              with "[$Hst $Ha1 $HP Hnext]");
      [reflexivity | reflexivity | |
       iIntros "[HQ Ha1]"; iApply ("Hnext" with "HQ Ha1")].
    intros Ke. iIntros "[(Hst & Ha1 & HP) HKe]".
    iApply wp_operand_models; iIntros "Hmod".
    iApply (wp_op_mcall2 tu ρ kernel_cls fn m (AKInt (-z1)) (AKInt c2) RKVoid _ _ this qs
              (p1_loc |-> primR Tint q1$m (Vint z1) ** P)
              (Qpost ** p1_loc |-> primR Tint q1$m (Vint z1))
              with "[$Hmod $Hst $Ha1 $HP HKe]");
      [exact cadical_tu_cpp17 | exact Hth | exact Hsym | exact Hty | exact Hbdy |
       reflexivity | reflexivity |
       intros K1; apply (wp_op_neg_int_ft tu ρ _ z1);
         [reflexivity | exact Hz1 | exact Hnz1 |
          intros Ke1; apply (wp_op_local_int_ft _ _ a1_nm p1_loc q1 z1 P); exact Hl1] |
       intros K2; apply wp_op_int_ft; exact Hc2 | |
       iIntros (ft Hft) "HQ"; iApply ("HKe" with "[%] HQ"); exact Hft].
    intros pa1 pa2 Qm. iIntros "(Hst & Hpa1 & Hpa2 & [Ha1 HP] & HQm)".
    iApply (Hmwp pa1 pa2 with "[$Hst $Hpa1 $Hpa2 $HP Ha1 HQm]").
    iIntros (rp) "Hpa1 Hpa2 HQpost Hrp".
    iApply ("HQm" with "Hpa1 Hpa2 [$HQpost $Ha1] Hrp").
  Qed.

  (** `this->fn(a1_nm, c2, a3_nm);` discarding `Tint` return value (distinct locals `p1_loc`, `p3_loc`): *)
  Lemma wp_expr_mcall3_int_local_const_local (ρ : region) (a1_nm a3_nm : ident)
      (fn : obj_name) (m : Method) (ss : list Stmt) (K : Kpred)
      (this p1_loc p3_loc : ptr) (qs q1 q3 : Qp) (z1 c2 z3 res_z : Z) (P Qpost : mpred) :
    _this ρ = this -> _local ρ a1_nm = p1_loc -> _local ρ a3_nm = p3_loc ->
    int_bound c2 ->
    tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed kernel_cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint; Tint; Tint]))) ->
    is_Some m.(m_body) ->
    (forall (pa1 pa2 pa3 : ptr) (Qm : ptr -> epred),
       this |-> structR kernel_cls qs$m **
       pa1 |-> primR Tint 1$m (Vint z1) **
       pa2 |-> primR Tint 1$m (Vint c2) **
       pa3 |-> primR Tint 1$m (Vint z3) ** P **
       (Forall rp : ptr,
          pa1 |-> primR Tint 1$m (Vint z1) -*
          pa2 |-> primR Tint 1$m (Vint c2) -*
          pa3 |-> primR Tint 1$m (Vint z3) -*
          Qpost -*
          rp |-> primR Tint 1$m (Vint res_z) -*
          Qm rp)
       |-- wp_method tu m [this; pa1; pa2; pa3] Qm) ->
    this |-> structR kernel_cls qs$m **
    p1_loc |-> primR Tint q1$m (Vint z1) **
    p3_loc |-> primR Tint q3$m (Vint z3) ** P **
    (Qpost -*
     p1_loc |-> primR Tint q1$m (Vint z1) -*
     p3_loc |-> primR Tint q3$m (Vint z3) -*
     wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Emember_call true
            (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint; Tint; Tint])))
            (Ethis (Tptr (Tnamed kernel_cls)))
            [Ecast Cl2r (Evar a1_nm Tint); Eint c2 Tint; Ecast Cl2r (Evar a3_nm Tint)]) :: ss) K.
  Proof.
    intros Hth Hl1 Hl3 Hc2 Hsym Hty Hbdy Hmwp.
    iIntros "(Hst & Ha1 & Ha3 & HP & Hnext)".
    iApply (wp_block_expr_m tu ρ _ ss K (Vint res_z)
              (this |-> structR kernel_cls qs$m ** p1_loc |-> primR Tint q1$m (Vint z1) **
               p3_loc |-> primR Tint q3$m (Vint z3) ** P)
              (Qpost ** p1_loc |-> primR Tint q1$m (Vint z1) ** p3_loc |-> primR Tint q3$m (Vint z3))
              with "[$Hst $Ha1 $Ha3 $HP Hnext]");
      [reflexivity | reflexivity | |
       iIntros "(HQ & Ha1 & Ha3)"; iApply ("Hnext" with "HQ Ha1 Ha3")].
    intros Ke. iIntros "[(Hst & Ha1 & Ha3 & HP) HKe]".
    iApply wp_operand_models; iIntros "Hmod".
    iApply (wp_op_mcall3 tu ρ kernel_cls fn m
              (AKInt z1) (AKInt c2) (AKInt z3) (RKInt res_z) _ _ _ this qs
              (p1_loc |-> primR Tint q1$m (Vint z1) ** p3_loc |-> primR Tint q3$m (Vint z3) ** P)
              (Qpost ** p1_loc |-> primR Tint q1$m (Vint z1) ** p3_loc |-> primR Tint q3$m (Vint z3))
              with "[$Hmod $Hst $Ha1 $Ha3 $HP HKe]");
      [exact cadical_tu_cpp17 | exact Hth | exact Hsym | exact Hty | exact Hbdy |
       reflexivity | reflexivity | reflexivity |
       intros K1; apply (wp_op_local_int_ft _ _ a1_nm p1_loc q1 z1 _); exact Hl1 |
       intros K2; apply wp_op_int_ft; exact Hc2 | | |
       iIntros (ft Hft) "HQ"; iApply ("HKe" with "[%] HQ"); exact Hft].
    - intros K3. iIntros "[(Ha1 & Ha3 & HP) HK3]".
      iApply (wp_op_local_int with "[$Ha3 Ha1 HP HK3]"); [exact Hl3|].
      iIntros "Ha3". iApply ("HK3" with "[%] [$Ha1 $Ha3 $HP]"); exact (ft_nop_id tu).
    - intros pa1 pa2 pa3 Qm. iIntros "(Hst & Hpa1 & Hpa2 & Hpa3 & (Ha1 & Ha3 & HP) & HQm)".
      iApply (Hmwp pa1 pa2 pa3 with "[$Hst $Hpa1 $Hpa2 $Hpa3 $HP Ha1 Ha3 HQm]").
      iIntros (rp) "Hpa1 Hpa2 Hpa3 HQpost Hrp".
      iApply ("HQm" with "Hpa1 Hpa2 Hpa3 [$HQpost $Ha1 $Ha3] Hrp").
  Qed.

  (** `this->fn(a_nm, c2, a_nm);` discarding `Tint` return value (same local `a_nm` for 1st and 3rd args): *)
  Lemma wp_expr_mcall3_int_same_local_const (ρ : region) (a_nm : ident)
      (fn : obj_name) (m : Method) (ss : list Stmt) (K : Kpred)
      (this p_loc : ptr) (qs qa : Qp) (za c2 res_z : Z) (P Qpost : mpred) :
    _this ρ = this -> _local ρ a_nm = p_loc ->
    int_bound c2 ->
    tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed kernel_cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint; Tint; Tint]))) ->
    is_Some m.(m_body) ->
    (forall (pa1 pa2 pa3 : ptr) (Qm : ptr -> epred),
       this |-> structR kernel_cls qs$m **
       pa1 |-> primR Tint 1$m (Vint za) **
       pa2 |-> primR Tint 1$m (Vint c2) **
       pa3 |-> primR Tint 1$m (Vint za) ** P **
       (Forall rp : ptr,
          pa1 |-> primR Tint 1$m (Vint za) -*
          pa2 |-> primR Tint 1$m (Vint c2) -*
          pa3 |-> primR Tint 1$m (Vint za) -*
          Qpost -*
          rp |-> primR Tint 1$m (Vint res_z) -*
          Qm rp)
       |-- wp_method tu m [this; pa1; pa2; pa3] Qm) ->
    this |-> structR kernel_cls qs$m **
    p_loc |-> primR Tint qa$m (Vint za) ** P **
    (Qpost -* p_loc |-> primR Tint qa$m (Vint za) -* wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Emember_call true
            (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint; Tint; Tint])))
            (Ethis (Tptr (Tnamed kernel_cls)))
            [Ecast Cl2r (Evar a_nm Tint); Eint c2 Tint; Ecast Cl2r (Evar a_nm Tint)]) :: ss) K.
  Proof.
    intros Hth Hla Hc2 Hsym Hty Hbdy Hmwp.
    iIntros "(Hst & Ha & HP & Hnext)".
    iApply (wp_block_expr_m tu ρ _ ss K (Vint res_z)
              (this |-> structR kernel_cls qs$m ** p_loc |-> primR Tint qa$m (Vint za) ** P)
              (Qpost ** p_loc |-> primR Tint qa$m (Vint za))
              with "[$Hst $Ha $HP Hnext]");
      [reflexivity | reflexivity | |
       iIntros "[HQ Ha]"; iApply ("Hnext" with "HQ Ha")].
    intros Ke. iIntros "[(Hst & Ha & HP) HKe]".
    iApply wp_operand_models; iIntros "Hmod".
    iApply (wp_op_mcall3 tu ρ kernel_cls fn m
              (AKInt za) (AKInt c2) (AKInt za) (RKInt res_z) _ _ _ this qs
              (p_loc |-> primR Tint qa$m (Vint za) ** P)
              (Qpost ** p_loc |-> primR Tint qa$m (Vint za))
              with "[$Hmod $Hst $Ha $HP HKe]");
      [exact cadical_tu_cpp17 | exact Hth | exact Hsym | exact Hty | exact Hbdy |
       reflexivity | reflexivity | reflexivity |
       intros K1; apply (wp_op_local_int_ft _ _ a_nm p_loc qa za P); exact Hla |
       intros K2; apply wp_op_int_ft; exact Hc2 |
       intros K3; apply (wp_op_local_int_ft _ _ a_nm p_loc qa za P); exact Hla | |
       iIntros (ft Hft) "HQ"; iApply ("HKe" with "[%] HQ"); exact Hft].
    intros pa1 pa2 pa3 Qm. iIntros "(Hst & Hpa1 & Hpa2 & Hpa3 & [Ha HP] & HQm)".
    iApply (Hmwp pa1 pa2 pa3 with "[$Hst $Hpa1 $Hpa2 $Hpa3 $HP Ha HQm]").
    iIntros (rp) "Hpa1 Hpa2 Hpa3 HQpost Hrp".
    iApply ("HQm" with "Hpa1 Hpa2 Hpa3 [$HQpost $Ha] Hrp").
  Qed.

End InprocCombinators.

(* ========================================================================== *)
(** ** 2. Core Inprocessing Definitions & Pure Invariant Transition Lemmas   *)
(* ========================================================================== *)

Definition SimplifiedInv (kd : KernelData) : Prop :=
  kd.(kd_core).(kc_level) = 0 /\
  kd.(kd_core).(kc_propagated) = kd.(kd_core).(kc_trail_sz) /\
  (forall cid : Z, 0 <= cid < kd.(kd_db).(kdb_num_clauses) ->
     z_nth kd.(kd_db).(l_cl_garb) cid 1 = 0 ->
     NoDup (List.map SatModel.lit_var (clause_of_db kd.(kd_db) cid)) /\
     List.Forall (fun l => assign_of_core kd.(kd_core) l = 0)
                 (clause_of_db kd.(kd_db) cid)).

Definition OccComplete (kd : KernelData) : Prop :=
  forall (l cid : Z),
    CdclModel.valid_lit_n kd.(kd_core).(kc_max_var) l ->
    0 <= cid < kd.(kd_db).(kdb_num_clauses) ->
    z_nth kd.(kd_db).(l_cl_garb) cid 1 = 0 ->
    z_nth kd.(kd_db).(l_cl_red)  cid 1 = 0 ->
    In l (clause_of_db kd.(kd_db) cid) ->
    In cid (occ_chain kd.(kd_occ).(l_ocid) kd.(kd_occ).(l_onext)
                      (Z.to_nat kd.(kd_occ).(ko_num_occ))
                      (z_nth kd.(kd_occ).(l_ohead) (CdclModel.model_lit_index l) (-1))).

#[local] Lemma ib_clause_irred_b_iff (db : DbData) (cid : Z) :
  clause_irred_b db cid = true <->
  0 <= cid < db.(kdb_num_clauses) /\
  z_nth db.(l_cl_garb) cid 1 = 0 /\
  z_nth db.(l_cl_red)  cid 1 = 0.
Proof.
  unfold clause_irred_b, clause_active_b.
  rewrite !andb_true_iff Z.leb_le Z.ltb_lt !Z.eqb_eq; tauto.
Qed.

Lemma simplified_inv_nonfalse (F_orig : SatModel.cnf) (kd : KernelData) :
  KernelInv F_orig kd ->
  kd.(kd_core).(kc_unsat) = false ->
  SimplifiedInv kd ->
  forall cid : Z, clause_irred_b kd.(kd_db) cid = true ->
    exists w : Z, In w (clause_of_db kd.(kd_db) cid) /\
                  0 <= assign_of_core kd.(kd_core) w.
Proof.
  intros Hinv _ (_ & _ & Hcl_simp) cid Hirr.
  apply ib_clause_irred_b_iff in Hirr as (Hcid & Hg0 & _).
  pose proof (kinv_db F_orig kd Hinv) as Hdbwf.
  destruct (dbwf_active _ _ _ Hdbwf cid Hcid Hg0) as (Hoff & Hlen & Hend & _).
  pose proof (dbwf_lcnt_bnd _ _ _ Hdbwf); pose proof (dbwf_len_lits _ _ _ Hdbwf).
  destruct (Hcl_simp cid Hcid Hg0) as [_ Hall0].
  set (cl := clause_of_db kd.(kd_db) cid) in *.
  assert (Hcl_len : (2 <= length cl)%nat).
  { unfold cl, clause_of_db.
    rewrite (z_slice_length kd.(kd_db).(l_db_lits) (z_nth kd.(kd_db).(l_cl_off) cid 0)
               (z_nth kd.(kd_db).(l_cl_len) cid 0) Hoff ltac:(lia) ltac:(lia)); lia. }
  destruct cl as [|w cl_tl]; [simpl in Hcl_len; lia|].
  inversion Hall0 as [| ? ? Hw0 _]; subst.
  exists w; split; [left; reflexivity | lia].
Qed.

(** Level-0 `ReasonInv` is vacuous (`0 < vlevel` impossible when `kc_level = 0`): *)
Lemma ReasonInv_at_level0 (kd : KernelData) :
  CoreWF kd.(kd_db).(kdb_num_clauses) kd.(kd_core) ->
  kd.(kd_core).(kc_level) = 0 ->
  ReasonInv kd.
Proof.
  intros Hwf Hlvl0. unfold ReasonInv; cbv zeta; intros idx Hidx Hd_pos.
  destruct (cwf_trail_entries _ _ Hwf idx Hidx) as [li [Hli [_ [_ [_ [_ Hlvli]]]]]].
  rewrite (z_nth_lookup _ _ 0 _ (proj1 Hidx) Hli) in Hd_pos.
  lia.
Qed.

(** Fuel irrelevance & unrolling for `occ_chain` under `OccActiveWF`: *)
#[local] Lemma ib_occ_chain_fuel_ge (ocid onext : list Z) (fuel : nat) (oid num_occ : Z) :
  (forall u : Z, 0 <= u < num_occ -> -1 <= z_nth onext u (-1) < u) ->
  -1 <= oid < num_occ ->
  oid < Z.of_nat fuel ->
  forall g : nat, Z.of_nat fuel <= Z.of_nat g ->
    occ_chain ocid onext g oid = occ_chain ocid onext fuel oid.
Proof.
  intros Hnext. revert oid.
  induction fuel as [|f IH]; intros oid Hoid Hlt g Hge.
  - destruct g as [|g']; [reflexivity | cbn [occ_chain]].
    replace (oid <? 0) with true by lia; reflexivity.
  - destruct g as [|g']; [lia | cbn [occ_chain]].
    destruct (Z.ltb_spec oid 0) as [Hneg | H0]; [reflexivity|].
    destruct (ocid !! Z.to_nat oid) as [c|]; [|reflexivity].
    destruct (onext !! Z.to_nat oid) as [nxt|] eqn:Hon; [|reflexivity].
    pose proof (z_nth_lookup onext oid (-1) nxt H0 Hon) as Hzn.
    destruct (Hnext oid ltac:(lia)) as [Hn_lo Hn_hi].
    f_equal; apply IH; lia.
Qed.

Lemma occ_chain_fuel_irrel (N nc : Z) (o : OccData) (f1 f2 : nat) (oid : Z) :
  OccActiveWF N nc o ->
  -1 <= oid < o.(ko_num_occ) ->
  oid < Z.of_nat f1 ->
  oid < Z.of_nat f2 ->
  occ_chain o.(l_ocid) o.(l_onext) f1 oid =
  occ_chain o.(l_ocid) o.(l_onext) f2 oid.
Proof.
  intros Haowf Hoid Hf1 Hf2.
  assert (Hnext : forall u : Z, 0 <= u < o.(ko_num_occ) -> -1 <= z_nth o.(l_onext) u (-1) < u)
    by (intros u Hu; exact (proj2 (oawf_node_rng _ _ _ Haowf u Hu))).
  destruct (Nat.le_ge_cases f1 f2) as [Hle | Hge].
  - symmetry; apply (ib_occ_chain_fuel_ge _ _ f1 oid o.(ko_num_occ) Hnext Hoid Hf1 f2); lia.
  - apply (ib_occ_chain_fuel_ge _ _ f2 oid o.(ko_num_occ) Hnext Hoid Hf2 f1); lia.
Qed.

Lemma occ_chain_unroll (N ccap lcap nc : Z) (o : OccData) (oid : Z) :
  OccWF N ccap lcap o ->
  OccActiveWF N nc o ->
  0 <= oid < o.(ko_num_occ) ->
  occ_chain o.(l_ocid) o.(l_onext) (Z.to_nat o.(ko_num_occ)) oid =
    z_nth o.(l_ocid) oid 0 ::
    occ_chain o.(l_ocid) o.(l_onext) (Z.to_nat o.(ko_num_occ))
              (z_nth o.(l_onext) oid (-1)).
Proof.
  intros Howf Haowf Hoid.
  pose proof (owf_cnt_bnd _ _ _ _ Howf).
  pose proof (owf_len_cid _ _ _ _ Howf).
  pose proof (owf_len_next _ _ _ _ Howf).
  destruct (oawf_node_rng _ _ _ Haowf oid Hoid) as [_ Hnxt_b].
  destruct (Z.to_nat o.(ko_num_occ)) as [|f] eqn:Hf; [lia|].
  cbn [occ_chain].
  replace (oid <? 0) with false by lia.
  rewrite (lookup_lt_z_nth o.(l_ocid) oid 0 ltac:(lia)).
  rewrite (lookup_lt_z_nth o.(l_onext) oid (-1) ltac:(lia)).
  f_equal.
  apply (occ_chain_fuel_irrel N nc o f (S f) (z_nth o.(l_onext) oid (-1)) Haowf); lia.
Qed.

(** Setting `unsat = true` when `SatModel.unsatisfiable F_orig` preserves `KernelInv`: *)
Lemma kernel_set_unsat_preserves_inv (F_orig : SatModel.cnf) (kd0 : KernelData) :
  KernelInv F_orig kd0 ->
  SatModel.unsatisfiable F_orig ->
  let c' := {| kc_max_var         := kd0.(kd_core).(kc_max_var);
               kc_unsat           := true;
               kc_level           := kd0.(kd_core).(kc_level);
               kc_trail_sz        := kd0.(kd_core).(kc_trail_sz);
               kc_propagated      := kd0.(kd_core).(kc_propagated);
               kc_eliminated_vars := kd0.(kd_core).(kc_eliminated_vars);
               p_vals    := kd0.(kd_core).(p_vals);    l_vals    := kd0.(kd_core).(l_vals);
               p_vlevel  := kd0.(kd_core).(p_vlevel);  l_vlevel  := kd0.(kd_core).(l_vlevel);
               p_vtrail  := kd0.(kd_core).(p_vtrail);  l_vtrail  := kd0.(kd_core).(l_vtrail);
               p_vreason := kd0.(kd_core).(p_vreason); l_vreason := kd0.(kd_core).(l_vreason);
               p_vphase  := kd0.(kd_core).(p_vphase);  l_vphase  := kd0.(kd_core).(l_vphase);
               p_velim   := kd0.(kd_core).(p_velim);   l_velim   := kd0.(kd_core).(l_velim);
               p_trail   := kd0.(kd_core).(p_trail);   l_trail   := kd0.(kd_core).(l_trail);
               p_control := kd0.(kd_core).(p_control); l_control := kd0.(kd_core).(l_control) |} in
  KernelInv F_orig {| kd_core := c'; kd_heur := kd0.(kd_heur); kd_db := kd0.(kd_db);
                      kd_watch := kd0.(kd_watch); kd_occ := kd0.(kd_occ); kd_ext := kd0.(kd_ext) |}.
Proof.
  intros Hinv Hunsat c'.
  pose proof (kinv_core F_orig kd0 Hinv) as Hcwf.
  assert (Hcwf' : CoreWF kd0.(kd_db).(kdb_num_clauses) c')
    by (destruct Hcwf; constructor; simpl; assumption).
  constructor; simpl;
    [exact Hcwf' | exact (kinv_heur F_orig kd0 Hinv) | exact (kinv_db F_orig kd0 Hinv) |
     exact (kinv_watch F_orig kd0 Hinv) | exact (kinv_occ F_orig kd0 Hinv) |
     exact (kinv_ext F_orig kd0 Hinv) |].
  constructor; simpl; [intros _; exact Hunsat | intros Hbad; discriminate].
Qed.

#[local] Lemma ib_in_active_irred_clauses_iff (db : DbData) (cl : SatModel.clause) :
  In cl (active_irred_clauses db) <->
  exists cid : Z, 0 <= cid < db.(kdb_num_clauses) /\
    z_nth db.(l_cl_garb) cid 1 = 0 /\
    z_nth db.(l_cl_red)  cid 1 = 0 /\
    cl = clause_of_db db cid.
Proof.
  unfold active_irred_clauses, active_irred_cids.
  rewrite in_map_iff; split.
  - intros [cid [<- Hcid]]; apply filter_In in Hcid as [Hin Hirr].
    apply ib_clause_irred_b_iff in Hirr as (Hbnd & Hg0 & Hr0).
    exists cid; refine (conj Hbnd (conj Hg0 (conj Hr0 eq_refl))).
  - intros [cid (Hbnd & Hg0 & Hr0 & ->)].
    exists cid; split; [reflexivity|].
    apply filter_In; split; [|apply ib_clause_irred_b_iff; refine (conj Hbnd (conj Hg0 Hr0))].
    apply in_map_iff; exists (Z.to_nat cid); split; [lia | apply in_seq; lia].
Qed.

(** Marking an entailed active clause garbage at level 0 preserves `equiv_cnf` and `KernelInv`: *)
Lemma kernel_mark_garb_entailed_preserves_inv (F_orig : SatModel.cnf)
    (kd0 : KernelData) (cid : Z) :
  KernelInv F_orig kd0 ->
  kd0.(kd_core).(kc_unsat) = false ->
  kd0.(kd_core).(kc_level) = 0 ->
  0 <= cid < kd0.(kd_db).(kdb_num_clauses) ->
  z_nth kd0.(kd_db).(l_cl_garb) cid 1 = 0 ->
  let db' :=
    {| kdb_num_clauses := kd0.(kd_db).(kdb_num_clauses);
       kdb_clause_cap  := kd0.(kd_db).(kdb_clause_cap);
       kdb_num_lits    := kd0.(kd_db).(kdb_num_lits);
       kdb_lits_cap    := kd0.(kd_db).(kdb_lits_cap);
       p_cl_off  := kd0.(kd_db).(p_cl_off);  l_cl_off  := kd0.(kd_db).(l_cl_off);
       p_cl_len  := kd0.(kd_db).(p_cl_len);  l_cl_len  := kd0.(kd_db).(l_cl_len);
       p_cl_red  := kd0.(kd_db).(p_cl_red);  l_cl_red  := kd0.(kd_db).(l_cl_red);
       p_cl_garb := kd0.(kd_db).(p_cl_garb); l_cl_garb := <[Z.to_nat cid := 1]> kd0.(kd_db).(l_cl_garb);
       p_cl_glue := kd0.(kd_db).(p_cl_glue); l_cl_glue := kd0.(kd_db).(l_cl_glue);
       p_cl_pos  := kd0.(kd_db).(p_cl_pos);  l_cl_pos  := kd0.(kd_db).(l_cl_pos);
       p_remap   := kd0.(kd_db).(p_remap);   l_remap   := kd0.(kd_db).(l_remap);
       p_db_lits := kd0.(kd_db).(p_db_lits); l_db_lits := kd0.(kd_db).(l_db_lits) |} in
  let kd' :=
    {| kd_core  := kd0.(kd_core);
       kd_heur  := kd0.(kd_heur);
       kd_db    := db';
       kd_watch := kd0.(kd_watch);
       kd_occ   := kd0.(kd_occ);
       kd_ext   := kd0.(kd_ext) |} in
  (z_nth kd0.(kd_db).(l_cl_red) cid 1 = 0 ->
   SatModel.entails (F_irred_of kd') (clause_of_db kd0.(kd_db) cid)) ->
  InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd') /\
  KernelInv F_orig kd'.
Proof.
  intros Hinv Hnu Hlvl0 Hcid Hg0 db' kd' Hent_cid.
  pose proof (kinv_core F_orig kd0 Hinv) as Hcwf.
  pose proof (kinv_db   F_orig kd0 Hinv) as Hdbwf.
  pose proof (dbwf_cnt_bnd _ _ _ Hdbwf); pose proof (dbwf_len_garb _ _ _ Hdbwf).
  destruct (ksi_active F_orig kd0 (kinv_sem F_orig kd0 Hinv) Hnu) as [Hpre [Hdb_ent _]].
  assert (Hsurv : forall j : Z, 0 <= j < kd0.(kd_db).(kdb_num_clauses) ->
    z_nth db'.(l_cl_garb) j 1 = 0 -> j <> cid /\ z_nth kd0.(kd_db).(l_cl_garb) j 1 = 0).
  { intros j Hj Hg; simpl in Hg.
    destruct (Z.eq_dec j cid) as [-> | Hne];
      [rewrite z_nth_insert_eq in Hg; lia |
       rewrite z_nth_insert_ne in Hg; [refine (conj Hne Hg) | lia..]]. }
  assert (Hdbwf' : DbWF kd0.(kd_core).(kc_max_var) (elim_of_core kd0.(kd_core)) db').
  { constructor; simpl;
      try exact (dbwf_cnt_bnd _ _ _ Hdbwf);
      try exact (dbwf_ccap_bnd _ _ _ Hdbwf);
      try exact (dbwf_lcnt_bnd _ _ _ Hdbwf);
      try exact (dbwf_lcap_bnd _ _ _ Hdbwf);
      try exact (dbwf_len_off _ _ _ Hdbwf);
      try exact (dbwf_len_len _ _ _ Hdbwf);
      try exact (dbwf_len_red _ _ _ Hdbwf);
      try exact (dbwf_len_glue _ _ _ Hdbwf);
      try exact (dbwf_len_pos _ _ _ Hdbwf);
      try exact (dbwf_len_rem _ _ _ Hdbwf);
      try exact (dbwf_len_lits _ _ _ Hdbwf);
      try exact (dbwf_ib_off _ _ _ Hdbwf);
      try exact (dbwf_ib_len _ _ _ Hdbwf);
      try exact (dbwf_ib_red _ _ _ Hdbwf);
      try exact (dbwf_ib_glue _ _ _ Hdbwf);
      try exact (dbwf_ib_pos _ _ _ Hdbwf);
      try exact (dbwf_ib_rem _ _ _ Hdbwf);
      try exact (dbwf_ib_lits _ _ _ Hdbwf).
    - rewrite length_insert; assumption.
    - apply Forall_insert_Z; [exact (dbwf_ib_garb _ _ _ Hdbwf) | exact int_bound_1].
    - intros j Hj Hg; exact (dbwf_active _ _ _ Hdbwf j Hj (proj2 (Hsurv j Hj Hg))).
    - intros c1 c2 Hc1 H12 Hc2 Hg1 Hg2.
      exact (dbwf_disjoint _ _ _ Hdbwf c1 c2 Hc1 H12 Hc2
               (proj2 (Hsurv c1 ltac:(lia) Hg1))
               (proj2 (Hsurv c2 ltac:(lia) Hg2))). }
  assert (Hequiv : InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd')).
  { intros V; split; intros HV;
      unfold SatModel.sat_cnf in *; rewrite !List.Forall_forall in HV *; intros cl Hcl.
    - unfold F_irred_of in Hcl; simpl in Hcl.
      apply in_app_or in Hcl as [Hu | Hirr].
      + apply HV, in_or_app; left; exact Hu.
      + apply ib_in_active_irred_clauses_iff in Hirr as [j (Hj & Hgj & Hrj & ->)].
        destruct (Hsurv j Hj Hgj) as [_ Hgj0].
        apply HV, in_or_app; right; apply ib_in_active_irred_clauses_iff.
        exists j; refine (conj Hj (conj Hgj0 (conj Hrj eq_refl))).
    - unfold F_irred_of in Hcl.
      apply in_app_or in Hcl as [Hu | Hirr].
      + apply HV; unfold F_irred_of; simpl; apply in_or_app; left; exact Hu.
      + apply ib_in_active_irred_clauses_iff in Hirr as [j (Hj & Hgj0 & Hrj0 & ->)].
        destruct (Z.eq_dec j cid) as [-> | Hne].
        * apply (Hent_cid Hrj0 V).
          unfold SatModel.sat_cnf; apply List.Forall_forall; exact HV.
        * apply HV; unfold F_irred_of; simpl; apply in_or_app; right.
          apply ib_in_active_irred_clauses_iff; exists j; split; [exact Hj | split; [|refine (conj Hrj0 eq_refl)]].
          simpl; rewrite z_nth_insert_ne; [exact Hgj0 | lia..]. }
  split; [exact Hequiv|].
  constructor; simpl;
    [exact Hcwf | exact (kinv_heur F_orig kd0 Hinv) | exact Hdbwf' |
     exact (kinv_watch F_orig kd0 Hinv) | exact (kinv_occ F_orig kd0 Hinv) |
     exact (kinv_ext F_orig kd0 Hinv) |].
  constructor; simpl.
  - exact (ksi_unsat F_orig kd0 (kinv_sem F_orig kd0 Hinv)).
  - intros _.
    split; [exact (InprocessingModel.equiv_cnf_preserves_inv _ _ _ _ Hpre Hequiv) | split].
    + intros j Hj Hgj.
      destruct (Hsurv j Hj Hgj) as [_ Hgj0].
      intros V HV'; apply (Hdb_ent j Hj Hgj0 V), (proj2 (Hequiv V)), HV'.
    + exact (ReasonInv_at_level0 kd' Hcwf Hlvl0).
Qed.

(** Shrinking an active clause `cid` in place (`2 <= new_len <= old_len`) at level 0
    when the shortened sub-clause is entailed by `F_irred_of kd0` preserves `equiv_cnf` and `KernelInv`: *)
Lemma kernel_shrink_clause_preserves_inv (F_orig : SatModel.cnf)
    (kd0 : KernelData) (cid new_len : Z) (lits' : list Z) :
  KernelInv F_orig kd0 ->
  kd0.(kd_core).(kc_unsat) = false ->
  kd0.(kd_core).(kc_level) = 0 ->
  0 <= cid < kd0.(kd_db).(kdb_num_clauses) ->
  z_nth kd0.(kd_db).(l_cl_garb) cid 1 = 0 ->
  let off := z_nth kd0.(kd_db).(l_cl_off) cid 0 in
  let old_len := z_nth kd0.(kd_db).(l_cl_len) cid 0 in
  2 <= new_len <= old_len ->
  Z.of_nat (length lits') = kd0.(kd_db).(kdb_lits_cap) ->
  List.Forall int_bound lits' ->
  (forall idx : Z, (0 <= idx < off \/ off + new_len <= idx < kd0.(kd_db).(kdb_lits_cap)) ->
     lits' !! Z.to_nat idx = kd0.(kd_db).(l_db_lits) !! Z.to_nat idx) ->
  incl (z_slice lits' off new_len) (clause_of_db kd0.(kd_db) cid) ->
  SatModel.entails (F_irred_of kd0) (z_slice lits' off new_len) ->
  let db' :=
    {| kdb_num_clauses := kd0.(kd_db).(kdb_num_clauses);
       kdb_clause_cap  := kd0.(kd_db).(kdb_clause_cap);
       kdb_num_lits    := kd0.(kd_db).(kdb_num_lits);
       kdb_lits_cap    := kd0.(kd_db).(kdb_lits_cap);
       p_cl_off  := kd0.(kd_db).(p_cl_off);  l_cl_off  := kd0.(kd_db).(l_cl_off);
       p_cl_len  := kd0.(kd_db).(p_cl_len);  l_cl_len  := <[Z.to_nat cid := new_len]> kd0.(kd_db).(l_cl_len);
       p_cl_red  := kd0.(kd_db).(p_cl_red);  l_cl_red  := kd0.(kd_db).(l_cl_red);
       p_cl_garb := kd0.(kd_db).(p_cl_garb); l_cl_garb := kd0.(kd_db).(l_cl_garb);
       p_cl_glue := kd0.(kd_db).(p_cl_glue); l_cl_glue := kd0.(kd_db).(l_cl_glue);
       p_cl_pos  := kd0.(kd_db).(p_cl_pos);  l_cl_pos  := kd0.(kd_db).(l_cl_pos);
       p_remap   := kd0.(kd_db).(p_remap);   l_remap   := kd0.(kd_db).(l_remap);
       p_db_lits := kd0.(kd_db).(p_db_lits); l_db_lits := lits' |} in
  let kd' :=
    {| kd_core  := kd0.(kd_core);
       kd_heur  := kd0.(kd_heur);
       kd_db    := db';
       kd_watch := kd0.(kd_watch);
       kd_occ   := kd0.(kd_occ);
       kd_ext   := kd0.(kd_ext) |} in
  InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd') /\
  KernelInv F_orig kd' /\
  clause_of_db db' cid = z_slice lits' off new_len /\
  (forall j : Z, 0 <= j < kd0.(kd_db).(kdb_num_clauses) -> j <> cid ->
     z_nth kd0.(kd_db).(l_cl_garb) j 1 = 0 ->
     clause_of_db db' j = clause_of_db kd0.(kd_db) j).
Proof.
  intros Hinv Hnu Hlvl0 Hcid Hg0 off old_len Hnlen Hllits' Hiblits' Hout Hincl Hent_new db' kd'.
  pose proof (kinv_core F_orig kd0 Hinv) as Hcwf.
  pose proof (kinv_db   F_orig kd0 Hinv) as Hdbwf.
  pose proof (cwf_vars_bnd _ _ Hcwf).
  pose proof (dbwf_cnt_bnd _ _ _ Hdbwf); pose proof (dbwf_lcnt_bnd _ _ _ Hdbwf);
  pose proof (dbwf_len_len _ _ _ Hdbwf) as Hll.
  destruct (dbwf_active _ _ _ Hdbwf cid Hcid Hg0) as [Hoff [Hold [Hend Hcl_v0]]].
  fold off old_len in Hoff, Hold, Hend.
  destruct (ksi_active F_orig kd0 (kinv_sem F_orig kd0 Hinv) Hnu) as [Hpre [Hdb_ent _]].
  set (cl_new := z_slice lits' off new_len) in *.
  assert (Hcl_cid : clause_of_db db' cid = cl_new).
  { unfold clause_of_db, db'; simpl. rewrite z_nth_insert_eq; [reflexivity | lia]. }
  assert (Hcl_other : forall j : Z, 0 <= j < kd0.(kd_db).(kdb_num_clauses) -> j <> cid ->
    z_nth kd0.(kd_db).(l_cl_garb) j 1 = 0 -> clause_of_db db' j = clause_of_db kd0.(kd_db) j).
  { intros j Hj Hne Hgj.
    destruct (dbwf_active _ _ _ Hdbwf j Hj Hgj) as [Hoj [Hlj [Hej _]]].
    assert (Hdisj : z_nth kd0.(kd_db).(l_cl_off) j 0 + z_nth kd0.(kd_db).(l_cl_len) j 0 <= off \/
                    off + old_len <= z_nth kd0.(kd_db).(l_cl_off) j 0).
    { destruct (Z_lt_ge_dec j cid) as [Hlt | Hge];
        [left; exact (dbwf_disjoint _ _ _ Hdbwf j cid (proj1 Hj) Hlt (proj2 Hcid) Hgj Hg0) |
         right; exact (dbwf_disjoint _ _ _ Hdbwf cid j (proj1 Hcid) ltac:(lia) (proj2 Hj) Hg0 Hgj)]. }
    unfold clause_of_db, db'; simpl.
    rewrite z_nth_insert_ne; [|lia..].
    apply list_eq; intros i; unfold z_slice.
    destruct (lt_dec i (Z.to_nat (z_nth kd0.(kd_db).(l_cl_len) j 0))) as [Hi | Hi];
      [|rewrite !lookup_take_ge; [reflexivity | lia..]].
    rewrite !lookup_take_lt; [|lia..]; rewrite !lookup_drop.
    replace (Z.to_nat (z_nth kd0.(kd_db).(l_cl_off) j 0) + i)%nat
      with (Z.to_nat (z_nth kd0.(kd_db).(l_cl_off) j 0 + Z.of_nat i)) by lia.
    apply Hout; lia. }
  assert (Hval_new : List.Forall (fun l => CdclModel.valid_lit_n kd0.(kd_core).(kc_max_var) l /\
                                           elim_of_core kd0.(kd_core) (SatModel.lit_var l) = false) cl_new).
  { apply List.Forall_forall; intros l Hl.
    rewrite List.Forall_forall in Hcl_v0; exact (Hcl_v0 l (Hincl l Hl)). }
  assert (Hdbwf' : DbWF kd0.(kd_core).(kc_max_var) (elim_of_core kd0.(kd_core)) db').
  { constructor; simpl;
      try exact (dbwf_cnt_bnd _ _ _ Hdbwf);
      try exact (dbwf_ccap_bnd _ _ _ Hdbwf);
      try exact (dbwf_lcnt_bnd _ _ _ Hdbwf);
      try exact (dbwf_lcap_bnd _ _ _ Hdbwf);
      try exact (dbwf_len_off _ _ _ Hdbwf);
      try exact (dbwf_len_red _ _ _ Hdbwf);
      try exact (dbwf_len_garb _ _ _ Hdbwf);
      try exact (dbwf_len_glue _ _ _ Hdbwf);
      try exact (dbwf_len_pos _ _ _ Hdbwf);
      try exact (dbwf_len_rem _ _ _ Hdbwf);
      try exact Hllits';
      try exact (dbwf_ib_off _ _ _ Hdbwf);
      try exact (dbwf_ib_red _ _ _ Hdbwf);
      try exact (dbwf_ib_garb _ _ _ Hdbwf);
      try exact (dbwf_ib_glue _ _ _ Hdbwf);
      try exact (dbwf_ib_pos _ _ _ Hdbwf);
      try exact (dbwf_ib_rem _ _ _ Hdbwf);
      try exact Hiblits'.
    - rewrite length_insert; exact Hll.
    - apply Forall_insert_Z; [exact (dbwf_ib_len _ _ _ Hdbwf) | unfold int_bound, MAX_KERNEL_VARS in *; lia].
    - intros j Hj Hgj; cbv zeta.
      destruct (Z.eq_dec j cid) as [-> | Hne].
      + rewrite z_nth_insert_eq; [|lia]. fold off; rewrite Hcl_cid.
        refine (conj Hoff (conj ltac:(lia) (conj ltac:(lia) Hval_new))).
      + rewrite z_nth_insert_ne; [|lia..].
        destruct (dbwf_active _ _ _ Hdbwf j Hj Hgj) as [Hoj [Hlj [Hej Hvj]]].
        rewrite (Hcl_other j Hj Hne Hgj); refine (conj Hoj (conj Hlj (conj Hej Hvj))).
    - intros c1 c2 Hc1 H12 Hc2 Hg1 Hg2.
      pose proof (dbwf_disjoint _ _ _ Hdbwf c1 c2 Hc1 H12 Hc2 Hg1 Hg2) as Hd0.
      destruct (Z.eq_dec c1 cid) as [-> | Hne1];
        [rewrite z_nth_insert_eq; lia | rewrite z_nth_insert_ne; [exact Hd0 | lia..]]. }
  assert (Hequiv : InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd')).
  { intros V; split.
    - intros HV0.
      pose proof (Hent_new V HV0) as Hs_new.
      unfold SatModel.sat_cnf in *; rewrite !List.Forall_forall in HV0 *.
      intros cl Hcl; unfold F_irred_of in Hcl; simpl in Hcl.
      apply in_app_or in Hcl as [Hu | Hirr].
      + apply HV0; unfold F_irred_of; apply in_or_app; left; exact Hu.
      + apply ib_in_active_irred_clauses_iff in Hirr as [j (Hj & Hgj & Hrj & ->)].
        destruct (Z.eq_dec j cid) as [-> | Hne];
          [rewrite Hcl_cid; exact Hs_new |
           rewrite (Hcl_other j Hj Hne Hgj); apply HV0; unfold F_irred_of; apply in_or_app; right;
           apply ib_in_active_irred_clauses_iff; exists j; refine (conj Hj (conj Hgj (conj Hrj eq_refl)))].
    - intros HV'.
      unfold SatModel.sat_cnf in *; rewrite !List.Forall_forall in HV' *.
      intros cl Hcl; unfold F_irred_of in Hcl.
      apply in_app_or in Hcl as [Hu | Hirr].
      + apply HV'; unfold F_irred_of; simpl; apply in_or_app; left; exact Hu.
      + apply ib_in_active_irred_clauses_iff in Hirr as [j (Hj & Hgj & Hrj & ->)].
        destruct (Z.eq_dec j cid) as [-> | Hne].
        * assert (Hs_new : SatModel.sat_clause V cl_new).
          { rewrite -Hcl_cid; apply HV'; unfold F_irred_of; simpl; apply in_or_app; right.
            apply ib_in_active_irred_clauses_iff; exists cid; refine (conj Hcid (conj Hg0 (conj Hrj eq_refl))). }
          unfold SatModel.sat_clause in *; rewrite !Exists_exists in Hs_new *.
          destruct Hs_new as [l [Hl Hevl]]; exists l; refine (conj (Hincl l Hl) Hevl).
        * rewrite -(Hcl_other j Hj Hne Hgj); apply HV'; unfold F_irred_of; simpl; apply in_or_app; right.
          apply ib_in_active_irred_clauses_iff; exists j; refine (conj Hj (conj Hgj (conj Hrj eq_refl))). }
  refine (conj Hequiv (conj _ (conj Hcl_cid Hcl_other))).
  constructor; simpl;
    [exact Hcwf | exact (kinv_heur F_orig kd0 Hinv) | exact Hdbwf' |
     exact (kinv_watch F_orig kd0 Hinv) | exact (kinv_occ F_orig kd0 Hinv) |
     exact (kinv_ext F_orig kd0 Hinv) |].
  constructor; simpl.
  - exact (ksi_unsat F_orig kd0 (kinv_sem F_orig kd0 Hinv)).
  - intros _.
    split; [exact (InprocessingModel.equiv_cnf_preserves_inv _ _ _ _ Hpre Hequiv) | split].
    + intros j Hj Hgj V HV'.
      pose proof (proj2 (Hequiv V) HV') as HV0.
      destruct (Z.eq_dec j cid) as [-> | Hne].
      * rewrite Hcl_cid; exact (Hent_new V HV0).
      * rewrite (Hcl_other j Hj Hne Hgj); exact (Hdb_ent j Hj Hgj V HV0).
    + exact (ReasonInv_at_level0 kd' Hcwf Hlvl0).
Qed.

(** Promoting an active clause `cid` to irredundant (`cl_red[cid] = 0`) preserves
    `equiv_cnf` and `KernelInv` (since `ksi_active` already guarantees `F_irred_of` entails it): *)
Lemma kernel_promote_irred_preserves_inv (F_orig : SatModel.cnf)
    (kd0 : KernelData) (cid : Z) :
  KernelInv F_orig kd0 ->
  kd0.(kd_core).(kc_unsat) = false ->
  0 <= cid < kd0.(kd_db).(kdb_num_clauses) ->
  z_nth kd0.(kd_db).(l_cl_garb) cid 1 = 0 ->
  let db' :=
    {| kdb_num_clauses := kd0.(kd_db).(kdb_num_clauses);
       kdb_clause_cap  := kd0.(kd_db).(kdb_clause_cap);
       kdb_num_lits    := kd0.(kd_db).(kdb_num_lits);
       kdb_lits_cap    := kd0.(kd_db).(kdb_lits_cap);
       p_cl_off  := kd0.(kd_db).(p_cl_off);  l_cl_off  := kd0.(kd_db).(l_cl_off);
       p_cl_len  := kd0.(kd_db).(p_cl_len);  l_cl_len  := kd0.(kd_db).(l_cl_len);
       p_cl_red  := kd0.(kd_db).(p_cl_red);  l_cl_red  := <[Z.to_nat cid := 0]> kd0.(kd_db).(l_cl_red);
       p_cl_garb := kd0.(kd_db).(p_cl_garb); l_cl_garb := kd0.(kd_db).(l_cl_garb);
       p_cl_glue := kd0.(kd_db).(p_cl_glue); l_cl_glue := kd0.(kd_db).(l_cl_glue);
       p_cl_pos  := kd0.(kd_db).(p_cl_pos);  l_cl_pos  := kd0.(kd_db).(l_cl_pos);
       p_remap   := kd0.(kd_db).(p_remap);   l_remap   := kd0.(kd_db).(l_remap);
       p_db_lits := kd0.(kd_db).(p_db_lits); l_db_lits := kd0.(kd_db).(l_db_lits) |} in
  let kd' :=
    {| kd_core  := kd0.(kd_core);
       kd_heur  := kd0.(kd_heur);
       kd_db    := db';
       kd_watch := kd0.(kd_watch);
       kd_occ   := kd0.(kd_occ);
       kd_ext   := kd0.(kd_ext) |} in
  InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd') /\
  KernelInv F_orig kd'.
Proof.
  intros Hinv Hnu Hcid Hg0 db' kd'.
  pose proof (kinv_core F_orig kd0 Hinv) as Hcwf.
  pose proof (kinv_db   F_orig kd0 Hinv) as Hdbwf.
  pose proof (dbwf_cnt_bnd _ _ _ Hdbwf); pose proof (dbwf_len_red _ _ _ Hdbwf).
  destruct (ksi_active F_orig kd0 (kinv_sem F_orig kd0 Hinv) Hnu) as [Hpre [Hdb_ent Hreas]].
  assert (Hdbwf' : DbWF kd0.(kd_core).(kc_max_var) (elim_of_core kd0.(kd_core)) db').
  { constructor; simpl;
      try exact (dbwf_cnt_bnd _ _ _ Hdbwf);
      try exact (dbwf_ccap_bnd _ _ _ Hdbwf);
      try exact (dbwf_lcnt_bnd _ _ _ Hdbwf);
      try exact (dbwf_lcap_bnd _ _ _ Hdbwf);
      try exact (dbwf_len_off _ _ _ Hdbwf);
      try exact (dbwf_len_len _ _ _ Hdbwf);
      try exact (dbwf_len_garb _ _ _ Hdbwf);
      try exact (dbwf_len_glue _ _ _ Hdbwf);
      try exact (dbwf_len_pos _ _ _ Hdbwf);
      try exact (dbwf_len_rem _ _ _ Hdbwf);
      try exact (dbwf_len_lits _ _ _ Hdbwf);
      try exact (dbwf_ib_off _ _ _ Hdbwf);
      try exact (dbwf_ib_len _ _ _ Hdbwf);
      try exact (dbwf_ib_garb _ _ _ Hdbwf);
      try exact (dbwf_ib_glue _ _ _ Hdbwf);
      try exact (dbwf_ib_pos _ _ _ Hdbwf);
      try exact (dbwf_ib_rem _ _ _ Hdbwf);
      try exact (dbwf_ib_lits _ _ _ Hdbwf);
      try exact (dbwf_active _ _ _ Hdbwf);
      try exact (dbwf_disjoint _ _ _ Hdbwf).
    - rewrite length_insert; assumption.
    - apply Forall_insert_Z; [exact (dbwf_ib_red _ _ _ Hdbwf) | exact int_bound_0]. }
  assert (Hequiv : InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd')).
  { intros V; split.
    - intros HV0.
      pose proof (Hdb_ent cid Hcid Hg0 V HV0) as Hs_cid.
      unfold SatModel.sat_cnf in *; rewrite !List.Forall_forall in HV0 *.
      intros cl Hcl; unfold F_irred_of in Hcl; simpl in Hcl.
      apply in_app_or in Hcl as [Hu | Hirr].
      + apply HV0; unfold F_irred_of; apply in_or_app; left; exact Hu.
      + apply ib_in_active_irred_clauses_iff in Hirr as [j (Hj & Hgj & Hrj & ->)].
        destruct (Z.eq_dec j cid) as [-> | Hne]; [exact Hs_cid|].
        simpl in Hrj; rewrite z_nth_insert_ne in Hrj; [|lia..].
        apply HV0; unfold F_irred_of; apply in_or_app; right.
        apply ib_in_active_irred_clauses_iff; exists j; refine (conj Hj (conj Hgj (conj Hrj eq_refl))).
    - intros HV'.
      unfold SatModel.sat_cnf in *; rewrite !List.Forall_forall in HV' *.
      intros cl Hcl; unfold F_irred_of in Hcl.
      apply in_app_or in Hcl as [Hu | Hirr].
      + apply HV'; unfold F_irred_of; simpl; apply in_or_app; left; exact Hu.
      + apply ib_in_active_irred_clauses_iff in Hirr as [j (Hj & Hgj & Hrj0 & ->)].
        apply HV'; unfold F_irred_of; simpl; apply in_or_app; right.
        apply ib_in_active_irred_clauses_iff; exists j; split; [exact Hj | split; [exact Hgj | split; [|reflexivity]]].
        simpl; destruct (Z.eq_dec j cid) as [-> | Hne];
          [rewrite z_nth_insert_eq; lia | rewrite z_nth_insert_ne; [exact Hrj0 | lia..]]. }
  split; [exact Hequiv|].
  constructor; simpl;
    [exact Hcwf | exact (kinv_heur F_orig kd0 Hinv) | exact Hdbwf' |
     exact (kinv_watch F_orig kd0 Hinv) | exact (kinv_occ F_orig kd0 Hinv) |
     exact (kinv_ext F_orig kd0 Hinv) |].
  constructor; simpl.
  - exact (ksi_unsat F_orig kd0 (kinv_sem F_orig kd0 Hinv)).
  - intros _.
    split; [exact (InprocessingModel.equiv_cnf_preserves_inv _ _ _ _ Hpre Hequiv) | split].
    + intros j Hj Hgj V HV'; exact (Hdb_ent j Hj Hgj V (proj2 (Hequiv V) HV')).
    + unfold ReasonInv in Hreas |- *; simpl.
      intros idx Hidx Hd_pos.
      pose proof (Hreas idx Hidx Hd_pos) as Hr0; cbv zeta in Hr0 |- *.
      destruct (0 <=? vreason_of_core kd0.(kd_core) (SatModel.lit_var (z_nth kd0.(kd_core).(l_trail) idx 0)));
        [exact Hr0 |].
      destruct Hr0 as [Heq | Hent0]; [left; exact Heq | right].
      intros V HV'; exact (Hent0 V (proj2 (Hequiv V) HV')).
Qed.

(** Valuation pullback & LIFO equivalence-pair witness soundness for
    `substitute_equiv_var(v, target)` (which pushes `(v, [v; -target])` FIRST
    and `(-v, [-v; target])` SECOND, yielding `stk' = (-v, [-v; target]) :: (v, [v; -target]) :: stk`): *)
#[local] Lemma ib_eval_lit_subst_pullback (V V' : SatModel.valuation) (v target l : Z) :
  0 < v ->
  target <> 0 ->
  SatModel.lit_var target <> v ->
  V' v = SatModel.eval_lit V target ->
  (forall u : Z, u <> v -> V' u = V u) ->
  l <> 0 ->
  SatModel.eval_lit V (InprocessingModel.subst_lit v target l) =
  SatModel.eval_lit V' l.
Proof.
  intros Hv Htnz Hvar_t HV'_v HV'_oth Hlnz.
  unfold InprocessingModel.subst_lit.
  destruct (Z.eqb_spec l v) as [-> | Hne_v].
  - unfold SatModel.eval_lit at 2.
    replace (0 <? v) with true by lia.
    replace (SatModel.lit_var v) with v by (unfold SatModel.lit_var; lia).
    symmetry; exact HV'_v.
  - destruct (Z.eqb_spec l (-v)) as [-> | Hne_nv].
    + pose proof (SatModel.eval_lit_neg V target Htnz) as Hneg_t.
      unfold SatModel.lit_neg in Hneg_t; rewrite Hneg_t.
      unfold SatModel.eval_lit at 2.
      replace (0 <? -v) with false by lia.
      replace (SatModel.lit_var (-v)) with v by (unfold SatModel.lit_var; lia).
      rewrite HV'_v; reflexivity.
    + assert (Hvar_ne : SatModel.lit_var l <> v).
      { intros Heq; unfold SatModel.lit_var in Heq; lia. }
      unfold SatModel.eval_lit; rewrite (HV'_oth (SatModel.lit_var l) Hvar_ne); reflexivity.
Qed.

#[local] Lemma ib_sat_clause_subst_pullback (V V' : SatModel.valuation) (v target : Z) (cl : SatModel.clause) :
  0 < v ->
  target <> 0 ->
  SatModel.lit_var target <> v ->
  V' v = SatModel.eval_lit V target ->
  (forall u : Z, u <> v -> V' u = V u) ->
  List.Forall (fun l => l <> 0) cl ->
  (SatModel.sat_clause V (InprocessingModel.subst_clause v target cl) <->
   SatModel.sat_clause V' cl).
Proof.
  intros Hv Htnz Hvar_t HV'_v HV'_oth Hnz.
  rewrite List.Forall_forall in Hnz.
  unfold SatModel.sat_clause, InprocessingModel.subst_clause.
  rewrite !Exists_exists; split.
  - intros [y [Hy Hevy]]; apply in_map_iff in Hy as [l [<- Hl]].
    exists l; split; [exact Hl|].
    rewrite -(ib_eval_lit_subst_pullback V V' v target l Hv Htnz Hvar_t HV'_v HV'_oth (Hnz l Hl)).
    exact Hevy.
  - intros [l [Hl Hevl]]; exists (InprocessingModel.subst_lit v target l).
    split; [exact (in_map _ _ _ Hl)|].
    rewrite (ib_eval_lit_subst_pullback V V' v target l Hv Htnz Hvar_t HV'_v HV'_oth (Hnz l Hl)).
    exact Hevl.
Qed.

#[local] Lemma ib_extend_equiv_pair_lifo_spec (V : SatModel.valuation) (v target : Z) :
  0 < v ->
  target <> 0 ->
  SatModel.lit_var target <> v ->
  let V1 := InprocessingModel.extend_entry V (-v, [-v; target]) in
  let V2 := InprocessingModel.extend_entry V1 (v, [v; -target]) in
  V2 v = SatModel.eval_lit V target /\
  (forall u : Z, u <> v -> V2 u = V u).
Proof.
  intros Hv Htnz Hvar_t V1 V2.
  assert (Hvar_v  : SatModel.lit_var v = v)   by (unfold SatModel.lit_var; lia).
  assert (Hvar_nv : SatModel.lit_var (-v) = v) by (unfold SatModel.lit_var; lia).
  assert (HV1_oth : forall u : Z, u <> v -> V1 u = V u).
  { intros u Hne; unfold V1, InprocessingModel.extend_entry.
    destruct (InprocessingModel.eval_clause_b V [-v; target]); [reflexivity|].
    unfold InprocessingModel.set_lit_true; rewrite Hvar_nv.
    replace (Z.eqb u v) with false by (symmetry; apply Z.eqb_neq; exact Hne); reflexivity. }
  assert (HV2_oth : forall u : Z, u <> v -> V2 u = V u).
  { intros u Hne; unfold V2, InprocessingModel.extend_entry.
    destruct (InprocessingModel.eval_clause_b V1 [v; -target]); [exact (HV1_oth u Hne)|].
    unfold InprocessingModel.set_lit_true; rewrite Hvar_v.
    replace (Z.eqb u v) with false by (symmetry; apply Z.eqb_neq; exact Hne); exact (HV1_oth u Hne). }
  split; [|exact HV2_oth].
  pose proof (SatModel.eval_lit_neg V target Htnz) as Hneg_V.
  unfold SatModel.lit_neg in Hneg_V.
  destruct (SatModel.eval_lit V target) eqn:Hevt.
  - (* `eval_lit V target = true` -> `[-v; target]` satisfied by `V`, so `V1 = V` *)
    assert (Hc1 : InprocessingModel.eval_clause_b V [-v; target] = true).
    { unfold InprocessingModel.eval_clause_b; simpl; rewrite Hevt Bool.orb_true_r; reflexivity. }
    assert (HV1_eq : V1 = V) by (unfold V1, InprocessingModel.extend_entry; rewrite Hc1; reflexivity).
    unfold V2, InprocessingModel.extend_entry; rewrite HV1_eq.
    unfold InprocessingModel.eval_clause_b; cbn [existsb].
    rewrite Hneg_V /= Bool.orb_false_r.
    unfold SatModel.eval_lit; replace (0 <? v) with true by lia; rewrite Hvar_v.
    destruct (V v) eqn:HVv; [exact HVv|].
    unfold InprocessingModel.set_lit_true; rewrite Hvar_v Z.eqb_refl; replace (0 <? v) with true by lia; reflexivity.
  - (* `eval_lit V target = false` -> `V1 v = false`, and `-target` is true under `V1`, so `V2 = V1` *)
    assert (HV1_v : V1 v = false).
    { unfold V1, InprocessingModel.extend_entry, InprocessingModel.eval_clause_b; cbn [existsb].
      rewrite Hevt /= Bool.orb_false_r.
      unfold SatModel.eval_lit; replace (0 <? -v) with false by lia; rewrite Hvar_nv.
      destruct (V v) eqn:HVv; simpl.
      - unfold InprocessingModel.set_lit_true; rewrite Hvar_nv Z.eqb_refl; replace (0 <? -v) with false by lia; reflexivity.
      - exact HVv. }
    assert (HV1_nt : SatModel.eval_lit V1 (-target) = true).
    { pose proof (SatModel.eval_lit_neg V1 target Htnz) as Hneg_V1; unfold SatModel.lit_neg in Hneg_V1.
      rewrite Hneg_V1.
      replace (SatModel.eval_lit V1 target) with (SatModel.eval_lit V target)
        by (unfold SatModel.eval_lit; rewrite (HV1_oth _ Hvar_t); reflexivity).
      rewrite Hevt; reflexivity. }
    unfold V2, InprocessingModel.extend_entry, InprocessingModel.eval_clause_b; cbn [existsb].
    rewrite HV1_nt Bool.orb_true_r /=; exact HV1_v.
Qed.

Lemma decompose_subst_lifo_preserves_inv F_orig F_cur stk v target :
  0 < v ->
  target <> 0 ->
  SatModel.lit_var target <> v ->
  List.Forall (List.Forall (fun l => l <> 0)) F_cur ->
  SatModel.entails F_cur [v; -target] ->
  SatModel.entails F_cur [-v; target] ->
  InprocessingModel.PreInprocInv F_orig F_cur stk ->
  InprocessingModel.PreInprocInv F_orig
    (InprocessingModel.subst_cnf v target F_cur)
    ((-v, [-v; target]) :: (v, [v; -target]) :: stk).
Proof.
  intros Hv Htnz Hvar_t Hnz Hent1 Hent2 Hpre.
  constructor.
  - intros Hsat.
    destruct (InprocessingModel.pi_unsat_sound _ _ _ Hpre Hsat) as [M HM].
    exists M.
    pose proof (Hent1 M HM) as Hc1.
    pose proof (Hent2 M HM) as Hc2.
    assert (HM_v : M v = SatModel.eval_lit M target).
    { pose proof (SatModel.eval_lit_neg M target Htnz) as Hneg_t; unfold SatModel.lit_neg in Hneg_t.
      assert (Hev_v : SatModel.eval_lit M v = M v)
        by (unfold SatModel.eval_lit, SatModel.lit_var; replace (0 <? v) with true by lia; replace (Z.abs v) with v by lia; reflexivity).
      assert (Hev_nv : SatModel.eval_lit M (-v) = negb (M v))
        by (unfold SatModel.eval_lit, SatModel.lit_var; replace (0 <? -v) with false by lia; replace (Z.abs (-v)) with v by lia; reflexivity).
      unfold SatModel.sat_clause in Hc1, Hc2; rewrite !Exists_exists in Hc1 Hc2.
      destruct Hc1 as [x1 [[<- | [<- | []]] Hx1]]; destruct Hc2 as [x2 [[<- | [<- | []]] Hx2]];
        rewrite ?Hev_v ?Hev_nv ?Hneg_t in Hx1 Hx2;
        destruct (M v), (SatModel.eval_lit M target); simpl in *; congruence. }
    unfold SatModel.sat_cnf, InprocessingModel.subst_cnf in *; rewrite !List.Forall_forall in HM Hnz *.
    intros cl' Hcl'; apply in_map_iff in Hcl' as [cl [<- Hcl]].
    apply (proj2 (ib_sat_clause_subst_pullback M M v target cl Hv Htnz Hvar_t HM_v (fun _ _ => eq_refl) (Hnz cl Hcl))).
    exact (HM cl Hcl).
  - intros V HV_sub; cbn [InprocessingModel.extend_stack].
    apply (InprocessingModel.pi_extend_sound _ _ _ Hpre).
    destruct (ib_extend_equiv_pair_lifo_spec V v target Hv Htnz Hvar_t) as [HV2_v HV2_oth].
    set (V2 := InprocessingModel.extend_entry (InprocessingModel.extend_entry V (-v, [-v; target])) (v, [v; -target])) in *.
    unfold SatModel.sat_cnf, InprocessingModel.subst_cnf in *; rewrite !List.Forall_forall in HV_sub Hnz *.
    intros cl Hcl.
    apply (proj1 (ib_sat_clause_subst_pullback V V2 v target cl Hv Htnz Hvar_t HV2_v HV2_oth (Hnz cl Hcl))).
    exact (HV_sub _ (in_map _ _ _ Hcl)).
Qed.

(* ========================================================================== *)
(** ** 2b. Internal Pure Helpers for `InprocBaseProof`                        *)
(* ========================================================================== *)

#[local] Definition ib_DbClausePerm (db0 db1 : DbData) : Prop :=
  db1.(kdb_num_clauses) = db0.(kdb_num_clauses) /\
  db1.(kdb_clause_cap)  = db0.(kdb_clause_cap) /\
  db1.(kdb_num_lits)    = db0.(kdb_num_lits) /\
  db1.(kdb_lits_cap)    = db0.(kdb_lits_cap) /\
  db1.(l_cl_off)        = db0.(l_cl_off) /\
  db1.(l_cl_len)        = db0.(l_cl_len) /\
  db1.(l_cl_red)        = db0.(l_cl_red) /\
  db1.(l_cl_garb)       = db0.(l_cl_garb) /\
  (forall j : Z, 0 <= j < db0.(kdb_num_clauses) ->
     z_nth db0.(l_cl_garb) j 1 = 0 ->
     incl (clause_of_db db0 j) (clause_of_db db1 j) /\
     incl (clause_of_db db1 j) (clause_of_db db0 j)).

#[local] Lemma ib_DbClausePerm_refl (db : DbData) : ib_DbClausePerm db db.
Proof.
  refine (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
           (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl _))))))));
    intros j _ _; split; intros x Hx; exact Hx.
Qed.

#[local] Lemma ib_DbClausePerm_trans (db0 db1 db2 : DbData) :
  ib_DbClausePerm db0 db1 -> ib_DbClausePerm db1 db2 -> ib_DbClausePerm db0 db2.
Proof.
  intros (Hnc1 & Hcc1 & Hnl1 & Hlc1 & Ho1 & Hl1 & Hr1 & Hg1 & Hi1)
         (Hnc2 & Hcc2 & Hnl2 & Hlc2 & Ho2 & Hl2 & Hr2 & Hg2 & Hi2).
  unfold ib_DbClausePerm.
  refine (conj (eq_trans Hnc2 Hnc1) (conj (eq_trans Hcc2 Hcc1)
           (conj (eq_trans Hnl2 Hnl1) (conj (eq_trans Hlc2 Hlc1)
           (conj (eq_trans Ho2 Ho1) (conj (eq_trans Hl2 Hl1)
           (conj (eq_trans Hr2 Hr1) (conj (eq_trans Hg2 Hg1) _)))))))).
  intros j Hj Hgj.
  destruct (Hi1 j Hj Hgj) as [H01 H10].
  rewrite -Hnc1 in Hj; rewrite -Hg1 in Hgj.
  destruct (Hi2 j Hj Hgj) as [H12 H21].
  split; [exact (incl_tran H01 H12) | exact (incl_tran H21 H10)].
Qed.

#[local] Lemma ib_NoDup_map_inv {A B : Type} (f : A -> B) (xs : list A) :
  NoDup (List.map f xs) -> NoDup xs.
Proof.
  induction xs as [|a xs IH]; simpl; intros Hnd; [constructor|].
  inversion Hnd as [| ? ? Hna Hnd']; subst.
  constructor; [intros Ha; apply Hna, in_map; exact Ha | exact (IH Hnd')].
Qed.

#[local] Lemma ib_filter_point_true_length {A : Type} (f g : A -> bool) (x0 : A) (xs : list A) :
  NoDup xs ->
  In x0 xs ->
  f x0 = false ->
  g x0 = true ->
  (forall x, In x xs -> x <> x0 -> g x = f x) ->
  length (List.filter g xs) = S (length (List.filter f xs)).
Proof.
  intros Hnd; revert x0.
  induction Hnd as [|a xs Hna Hnd IH]; intros x0 Hin Hf0 Hg0 Hext; [inversion Hin|].
  simpl in Hin; destruct Hin as [-> | Hin_tl].
  - cbn [List.filter]; rewrite Hg0 Hf0 /=.
    f_equal. apply f_equal. apply filter_ext_in.
    intros x Hx; apply Hext; [right; exact Hx | intros ->; contradiction].
  - cbn [List.filter].
    assert (Hne : a <> x0) by (intros ->; contradiction).
    rewrite (Hext a (or_introl eq_refl) Hne).
    pose proof (IH x0 Hin_tl Hf0 Hg0 (fun x Hx => Hext x (or_intror Hx))) as Hrec.
    destruct (f a); simpl; lia.
Qed.

#[local] Definition ib_core_eliminate_var (c : CoreData) (v : Z) : CoreData :=
  {| kc_max_var         := c.(kc_max_var);
     kc_unsat           := c.(kc_unsat);
     kc_level           := c.(kc_level);
     kc_trail_sz        := c.(kc_trail_sz);
     kc_propagated      := c.(kc_propagated);
     kc_eliminated_vars := c.(kc_eliminated_vars) + 1;
     p_vals    := c.(p_vals);    l_vals    := c.(l_vals);
     p_vlevel  := c.(p_vlevel);  l_vlevel  := c.(l_vlevel);
     p_vtrail  := c.(p_vtrail);  l_vtrail  := c.(l_vtrail);
     p_vreason := c.(p_vreason); l_vreason := c.(l_vreason);
     p_vphase  := c.(p_vphase);  l_vphase  := c.(l_vphase);
     p_velim   := c.(p_velim);   l_velim   := <[Z.to_nat v := 1]> c.(l_velim);
     p_trail   := c.(p_trail);   l_trail   := c.(l_trail);
     p_control := c.(p_control); l_control := c.(l_control) |}.

#[local] Lemma ib_elim_of_core_eliminate (c : CoreData) (v u : Z) :
  1 <= v <= c.(kc_max_var) ->
  Z.of_nat (length c.(l_velim)) = c.(kc_max_var) + 1 ->
  elim_of_core (ib_core_eliminate_var c v) u =
    if Z.eqb u v then true else elim_of_core c u.
Proof.
  intros Hv Hlen.
  unfold elim_of_core, ib_core_eliminate_var; simpl.
  destruct (Z.eq_dec u v) as [-> | Hne].
  - rewrite Z.eqb_refl.
    replace ((1 <=? v) && (v <=? kc_max_var c)) with true by lia.
    rewrite z_nth_insert_eq; [reflexivity | lia].
  - replace (u =? v) with false by (symmetry; apply Z.eqb_neq; exact Hne).
    destruct ((1 <=? u) && (u <=? kc_max_var c)) eqn:Hb; [|reflexivity].
    apply andb_true_iff in Hb as [H1 H2]; apply Z.leb_le in H1; apply Z.leb_le in H2.
    rewrite z_nth_insert_ne; [reflexivity | lia..].
Qed.

#[local] Lemma ib_core_eliminate_var_wf (nc : Z) (c : CoreData) (v : Z) :
  CoreWF nc c ->
  1 <= v <= c.(kc_max_var) ->
  elim_of_core c v = false ->
  assign_of_core c v = 0 ->
  CoreWF nc (ib_core_eliminate_var c v) /\
  level0_trail_lits (ib_core_eliminate_var c v) = level0_trail_lits c.
Proof.
  intros Hwf Hv Hel0 Ha0.
  assert (Hvv : CdclModel.valid_lit_n c.(kc_max_var) v) by (unfold CdclModel.valid_lit_n; lia).
  assert (Hv_var : SatModel.lit_var v = v) by (unfold SatModel.lit_var; lia).
  pose proof (cwf_unassigned_room nc c v Hwf Hvv ltac:(rewrite Hv_var; exact Hel0) Ha0) as Hroom.
  pose proof (cwf_vars_bnd _ _ Hwf); pose proof (cwf_lvl_bnd _ _ Hwf);
  pose proof (cwf_tsz_bnd _ _ Hwf); pose proof (cwf_prop_bnd _ _ Hwf);
  pose proof (cwf_elim_bnd _ _ Hwf); pose proof (cwf_len_velim _ _ Hwf) as Hlve.
  split; [|reflexivity].
  constructor; simpl; try lia;
    try exact (cwf_len_vals _ _ Hwf);
    try exact (cwf_len_vlevel _ _ Hwf);
    try exact (cwf_len_vtrail _ _ Hwf);
    try exact (cwf_len_vreason _ _ Hwf);
    try exact (cwf_len_vphase _ _ Hwf);
    try exact (cwf_len_trail _ _ Hwf);
    try exact (cwf_len_control _ _ Hwf);
    try exact (cwf_ib_vals _ _ Hwf);
    try exact (cwf_ib_vlevel _ _ Hwf);
    try exact (cwf_ib_vtrail _ _ Hwf);
    try exact (cwf_ib_vreason _ _ Hwf);
    try exact (cwf_vreason_0 _ _ Hwf);
    try exact (cwf_ib_vphase _ _ Hwf);
    try exact (cwf_ib_trail _ _ Hwf);
    try exact (cwf_ib_control _ _ Hwf);
    try exact (cwf_vals_sym _ _ Hwf);
    try exact (cwf_unassigned_reason _ _ Hwf);
    try exact (cwf_control_levels _ _ Hwf).
  - rewrite length_insert; exact Hlve.
  - apply Forall_insert_Z; [exact (cwf_ib_velim _ _ Hwf) | right; reflexivity].
  - rewrite (ib_filter_point_true_length
               (fun vn => elim_of_core c (Z.of_nat vn))
               (fun vn => elim_of_core (ib_core_eliminate_var c v) (Z.of_nat vn))
               (Z.to_nat v) (seq 1 (Z.to_nat c.(kc_max_var)))).
    + pose proof (cwf_elim_count _ _ Hwf) as Hec; lia.
    + apply seq_NoDup.
    + apply in_seq; lia.
    + replace (Z.of_nat (Z.to_nat v)) with v by lia; exact Hel0.
    + rewrite (ib_elim_of_core_eliminate c v (Z.of_nat (Z.to_nat v)) Hv Hlve).
      replace (Z.of_nat (Z.to_nat v)) with v by lia; rewrite Z.eqb_refl; reflexivity.
    + intros vn Hvn Hne.
      rewrite (ib_elim_of_core_eliminate c v (Z.of_nat vn) Hv Hlve).
      apply in_seq in Hvn.
      replace (Z.of_nat vn =? v) with false by (symmetry; apply Z.eqb_neq; lia).
      reflexivity.
  - intros idx Hidx.
    destruct (cwf_trail_entries _ _ Hwf idx Hidx) as [li [Hli [Hvli [Heli [Hali Hrest]]]]].
    exists li; split; [exact Hli | split; [exact Hvli | split; [|refine (conj Hali Hrest)]]].
    rewrite (ib_elim_of_core_eliminate c v (SatModel.lit_var li) Hv Hlve).
    assert (Hvar_ne : SatModel.lit_var li <> v).
    { intros Heq. destruct (cwf_vals_sym _ _ Hwf li Hvli) as [_ Hsy].
      unfold SatModel.lit_var in Heq; destruct Hvli;
        assert (Hpm : li = v \/ li = -v) by lia;
        destruct Hpm as [-> | ->]; [lia | replace (- - v) with v in Hsy by lia; lia]. }
    replace (SatModel.lit_var li =? v) with false by (symmetry; apply Z.eqb_neq; exact Hvar_ne).
    exact Heli.
  - intros u Hu Hanz.
    change (assign_of_core (ib_core_eliminate_var c v) u) with (assign_of_core c u) in Hanz.
    destruct (cwf_assigned_on_trail _ _ Hwf u Hu Hanz) as [Helu Htr].
    split; [|exact Htr].
    rewrite (ib_elim_of_core_eliminate c v u Hv Hlve).
    assert (Hne : u <> v) by (intros ->; congruence).
    replace (u =? v) with false by (symmetry; apply Z.eqb_neq; exact Hne).
    exact Helu.
Qed.

#[local] Lemma ib_level0_true_in_trail_lits (nc : Z) (c : CoreData) (u : Z) :
  CoreWF nc c ->
  c.(kc_level) = 0 ->
  CdclModel.valid_lit_n c.(kc_max_var) u ->
  assign_of_core c u = 1 ->
  In u (level0_trail_lits c).
Proof.
  intros Hwf Hlvl0 Hvu Hau.
  pose proof (CdclModel.valid_lit_n_var _ _ Hvu) as Hvar_u.
  assert (Hanz : assign_of_core c (SatModel.lit_var u) <> 0).
  { destruct (cwf_vals_sym _ _ Hwf u Hvu) as [_ Hsy].
    unfold SatModel.lit_var; destruct Hvu;
      destruct (Z_lt_ge_dec 0 u);
      [replace (Z.abs u) with u by lia; lia | replace (Z.abs u) with (-u) by lia; lia]. }
  destruct (cwf_assigned_on_trail _ _ Hwf _ Hvar_u Hanz) as [_ [Hvt Htr]].
  set (idx := vtrail_of_core c (SatModel.lit_var u)) in *.
  destruct (cwf_trail_entries _ _ Hwf idx Hvt) as [lu [Hlu [_ [_ [Halu [_ Hlvlu]]]]]].
  rewrite Htr in Hlu; inversion Hlu as [Heq_lu].
  assert (Hu_eq : lu = u).
  { destruct (cwf_vals_sym _ _ Hwf u Hvu) as [_ Hsy].
    unfold SatModel.lit_var in Heq_lu; destruct Hvu.
    destruct (Z_lt_ge_dec 0 u).
    - replace (Z.abs u) with u in Heq_lu by lia. rewrite Hau /= in Heq_lu. symmetry; exact Heq_lu.
    - replace (Z.abs u) with (-u) in Heq_lu by lia.
      replace (assign_of_core c (-u)) with (-1) in Heq_lu by lia.
      simpl in Heq_lu; lia. }
  rewrite Heq_lu Hu_eq in Htr; rewrite Hu_eq in Hlvlu.
  unfold level0_trail_lits, trail_list.
  apply filter_In; split.
  - apply In_iff_lookup; exists (Z.to_nat idx).
    rewrite lookup_take_lt; [exact Htr | lia].
  - apply Z.eqb_eq; lia.
Qed.

#[local] Lemma ib_level0_assigned_vlevel_zero (nc : Z) (c : CoreData) (u : Z) :
  CoreWF nc c ->
  c.(kc_level) = 0 ->
  CdclModel.valid_lit_n c.(kc_max_var) u ->
  assign_of_core c u <> 0 ->
  vlevel_of_core c (SatModel.lit_var u) = 0.
Proof.
  intros Hwf Hlvl0 Hvu Hanz_u.
  pose proof (CdclModel.valid_lit_n_var _ _ Hvu) as Hvar_u.
  assert (Hanz : assign_of_core c (SatModel.lit_var u) <> 0).
  { destruct (cwf_vals_sym _ _ Hwf u Hvu) as [_ Hsy].
    unfold SatModel.lit_var; destruct Hvu;
      destruct (Z_lt_ge_dec 0 u);
      [replace (Z.abs u) with u by lia; lia | replace (Z.abs u) with (-u) by lia; lia]. }
  destruct (cwf_assigned_on_trail _ _ Hwf _ Hvar_u Hanz) as [_ [Hvt Htr]].
  destruct (cwf_trail_entries _ _ Hwf _ Hvt) as [lu [Hlu [_ [_ [_ [_ Hlvlu]]]]]].
  rewrite Htr in Hlu; inversion Hlu as [Heq_lu]; subst lu.
  destruct (Z.eqb (assign_of_core c (SatModel.lit_var u)) 1);
    replace (SatModel.lit_var (- SatModel.lit_var u)) with (SatModel.lit_var u) in * by (unfold SatModel.lit_var; lia);
    replace (SatModel.lit_var (SatModel.lit_var u)) with (SatModel.lit_var u) in * by (unfold SatModel.lit_var; lia);
    lia.
Qed.

#[local] Lemma ib_entailed_unit_falsified_level0_unsat
    (F_orig : SatModel.cnf) (kd : KernelData) (u : Z) :
  KernelInv F_orig kd ->
  kd.(kd_core).(kc_unsat) = false ->
  kd.(kd_core).(kc_level) = 0 ->
  CdclModel.valid_lit_n kd.(kd_core).(kc_max_var) u ->
  assign_of_core kd.(kd_core) u = -1 ->
  SatModel.entails (F_irred_of kd) [u] ->
  SatModel.unsatisfiable F_orig.
Proof.
  intros Hinv Hnu Hlvl0 Hvu Hau Hent_u.
  pose proof (kinv_core F_orig kd Hinv) as Hcwf.
  destruct (ksi_active F_orig kd (kinv_sem F_orig kd Hinv) Hnu) as [Hpre _].
  pose proof (ib_level0_assigned_vlevel_zero _ _ u Hcwf Hlvl0 Hvu ltac:(lia)) as Hvl0.
  pose proof (level0_falsified_entails_neg F_orig kd u Hinv Hnu Hvu Hau Hvl0) as Hent_nu.
  apply (InprocessingModel.pre_inproc_unsat_final F_orig (F_irred_of kd) (stk_of_ext kd.(kd_ext)) Hpre).
  intros [V HV].
  pose proof (Hent_u V HV) as Hu; inversion Hu as [? ? Hevu | ? ? Hnil]; subst; [|inversion Hnil].
  pose proof (Hent_nu V HV) as Hnu_ev; inversion Hnu_ev as [? ? Hevnu | ? ? Hnil]; subst; [|inversion Hnil].
  pose proof (SatModel.eval_lit_neg V u (proj1 Hvu)) as Hneg.
  unfold SatModel.lit_neg in Hneg; rewrite Hevu in Hneg; simpl in Hneg; congruence.
Qed.

#[local] Definition ib_db_mark_garb (db : DbData) (cid : Z) : DbData :=
  {| kdb_num_clauses := db.(kdb_num_clauses);
     kdb_clause_cap  := db.(kdb_clause_cap);
     kdb_num_lits    := db.(kdb_num_lits);
     kdb_lits_cap    := db.(kdb_lits_cap);
     p_cl_off  := db.(p_cl_off);  l_cl_off  := db.(l_cl_off);
     p_cl_len  := db.(p_cl_len);  l_cl_len  := db.(l_cl_len);
     p_cl_red  := db.(p_cl_red);  l_cl_red  := db.(l_cl_red);
     p_cl_garb := db.(p_cl_garb); l_cl_garb := <[Z.to_nat cid := 1]> db.(l_cl_garb);
     p_cl_glue := db.(p_cl_glue); l_cl_glue := db.(l_cl_glue);
     p_cl_pos  := db.(p_cl_pos);  l_cl_pos  := db.(l_cl_pos);
     p_remap   := db.(p_remap);   l_remap   := db.(l_remap);
     p_db_lits := db.(p_db_lits); l_db_lits := db.(l_db_lits) |}.

#[local] Lemma ib_simplify_drop_clause_preserves_inv
    (F_orig : SatModel.cnf) (kd : KernelData) (cid : Z) :
  KernelInv F_orig kd ->
  kd.(kd_core).(kc_unsat) = false ->
  kd.(kd_core).(kc_level) = 0 ->
  0 <= cid < kd.(kd_db).(kdb_num_clauses) ->
  z_nth kd.(kd_db).(l_cl_garb) cid 1 = 0 ->
  (exists x : Z, In x (clause_of_db kd.(kd_db) cid) /\
     (assign_of_core kd.(kd_core) x = 1 \/ In (-x) (clause_of_db kd.(kd_db) cid))) ->
  let kd' := {| kd_core  := kd.(kd_core);
                kd_heur  := kd.(kd_heur);
                kd_db    := ib_db_mark_garb kd.(kd_db) cid;
                kd_watch := kd.(kd_watch);
                kd_occ   := kd.(kd_occ);
                kd_ext   := kd.(kd_ext) |} in
  KernelInv F_orig kd'.
Proof.
  intros Hinv Hnu Hlvl0 Hcid Hg0 [x [Hx_in Hx_case]] kd'.
  refine (proj2 (kernel_mark_garb_entailed_preserves_inv F_orig kd cid Hinv Hnu Hlvl0 Hcid Hg0 _)).
  intros _ V HV'.
  pose proof (kinv_core F_orig kd Hinv) as Hcwf.
  destruct (dbwf_active _ _ _ (kinv_db F_orig kd Hinv) cid Hcid Hg0) as [_ [_ [_ Hcl_v]]].
  rewrite List.Forall_forall in Hcl_v; pose proof (proj1 (Hcl_v x Hx_in)) as Hvx.
  destruct Hx_case as [Ha1 | Hnx_in].
  - pose proof (ib_level0_true_in_trail_lits _ _ x Hcwf Hlvl0 Hvx Ha1) as Hx_tr.
    unfold F_irred_of, level0_unit_clauses, SatModel.sat_cnf in HV'; simpl in HV'.
    apply Forall_app in HV' as [HV_u _].
    rewrite Forall_map List.Forall_forall in HV_u.
    pose proof (HV_u x Hx_tr) as Hsx; inversion Hsx as [? ? Hevx | ? ? Hnil]; subst; [|inversion Hnil].
    unfold SatModel.sat_clause; apply Exists_exists; exists x; refine (conj Hx_in Hevx).
  - unfold SatModel.sat_clause; apply Exists_exists.
    destruct (SatModel.eval_lit V x) eqn:Hevx; [exists x; refine (conj Hx_in Hevx)|].
    exists (-x); split; [exact Hnx_in|].
    pose proof (SatModel.eval_lit_neg V x (proj1 Hvx)) as Hneg.
    unfold SatModel.lit_neg in Hneg; rewrite Hneg Hevx; reflexivity.
Qed.

#[local] Lemma ib_delete_unit_and_assign_preserves_inv
    (F_orig : SatModel.cnf) (kd : KernelData) (cid u : Z) :
  KernelInv F_orig kd ->
  kd.(kd_core).(kc_unsat) = false ->
  kd.(kd_core).(kc_level) = 0 ->
  0 <= cid < kd.(kd_db).(kdb_num_clauses) ->
  z_nth kd.(kd_db).(l_cl_garb) cid 1 = 0 ->
  In u (clause_of_db kd.(kd_db) cid) ->
  assign_of_core kd.(kd_core) u = 0 ->
  SatModel.entails (F_irred_of kd) [u] ->
  let kd' := {| kd_core  := core_assign_lit kd.(kd_core) u (-1);
                kd_heur  := kd.(kd_heur);
                kd_db    := ib_db_mark_garb kd.(kd_db) cid;
                kd_watch := kd.(kd_watch);
                kd_occ   := kd.(kd_occ);
                kd_ext   := kd.(kd_ext) |} in
  KernelInv F_orig kd'.
Proof.
  intros Hinv Hnu Hlvl0 Hcid Hg0 Hu_in Ha0 Hent_u kd'.
  set (c   := kd.(kd_core)) in *.
  set (db  := kd.(kd_db))   in *.
  set (N   := c.(kc_max_var)) in *.
  set (c'  := core_assign_lit c u (-1)) in *.
  set (db' := ib_db_mark_garb db cid) in *.
  pose proof (kinv_core F_orig kd Hinv) as Hcwf; fold c db in Hcwf.
  pose proof (kinv_db   F_orig kd Hinv) as Hdb;  fold c db N in Hdb.
  destruct (dbwf_active _ _ _ Hdb cid Hcid Hg0) as [_ [_ [_ Hcl_v]]].
  rewrite List.Forall_forall in Hcl_v.
  destruct (Hcl_v u Hu_in) as [Hvu Helu].
  pose proof (core_assign_lit_wf _ c u (-1) Hcwf Hvu Helu Ha0 (or_introl eq_refl)) as Hcwf'; fold c' in Hcwf'.
  pose proof (cwf_unassigned_room _ _ _ Hcwf Hvu Helu Ha0) as Hroom.
  pose proof (cwf_tsz_bnd _ _ Hcwf); pose proof (cwf_len_trail _ _ Hcwf);
  pose proof (cwf_len_vlevel _ _ Hcwf); pose proof (cwf_vars_bnd _ _ Hcwf);
  pose proof (dbwf_len_garb _ _ _ Hdb); pose proof (dbwf_cnt_bnd _ _ _ Hdb);
  pose proof (CdclModel.valid_lit_n_var _ _ Hvu).
  destruct (ksi_active F_orig kd (kinv_sem F_orig kd Hinv) Hnu) as [Hpre [Hdb_ent _]].
  assert (Hsurv : forall j : Z, 0 <= j < db.(kdb_num_clauses) ->
    z_nth db'.(l_cl_garb) j 1 = 0 -> j <> cid /\ z_nth db.(l_cl_garb) j 1 = 0).
  { intros j Hj Hg; simpl in Hg; destruct (Z.eq_dec j cid) as [-> | Hne];
      [rewrite z_nth_insert_eq in Hg; lia | rewrite z_nth_insert_ne in Hg; [refine (conj Hne Hg) | lia..]]. }
  assert (Hdb' : DbWF N (elim_of_core c') db').
  { change (elim_of_core c') with (elim_of_core c).
    constructor; simpl;
      try exact (dbwf_cnt_bnd _ _ _ Hdb);
      try exact (dbwf_ccap_bnd _ _ _ Hdb);
      try exact (dbwf_lcnt_bnd _ _ _ Hdb);
      try exact (dbwf_lcap_bnd _ _ _ Hdb);
      try exact (dbwf_len_off _ _ _ Hdb);
      try exact (dbwf_len_len _ _ _ Hdb);
      try exact (dbwf_len_red _ _ _ Hdb);
      try exact (dbwf_len_glue _ _ _ Hdb);
      try exact (dbwf_len_pos _ _ _ Hdb);
      try exact (dbwf_len_rem _ _ _ Hdb);
      try exact (dbwf_len_lits _ _ _ Hdb);
      try exact (dbwf_ib_off _ _ _ Hdb);
      try exact (dbwf_ib_len _ _ _ Hdb);
      try exact (dbwf_ib_red _ _ _ Hdb);
      try exact (dbwf_ib_glue _ _ _ Hdb);
      try exact (dbwf_ib_pos _ _ _ Hdb);
      try exact (dbwf_ib_rem _ _ _ Hdb);
      try exact (dbwf_ib_lits _ _ _ Hdb).
    - rewrite length_insert; assumption.
    - apply Forall_insert_Z; [exact (dbwf_ib_garb _ _ _ Hdb) | exact int_bound_1].
    - intros j Hj Hg; exact (dbwf_active _ _ _ Hdb j Hj (proj2 (Hsurv j Hj Hg))).
    - intros c1 c2 Hc1 H12 Hc2 Hg1 Hg2;
        exact (dbwf_disjoint _ _ _ Hdb c1 c2 Hc1 H12 Hc2
                 (proj2 (Hsurv c1 ltac:(lia) Hg1)) (proj2 (Hsurv c2 ltac:(lia) Hg2))). }
  assert (Htr_c' : trail_list c' = trail_list c ++ [u]).
  { unfold trail_list, c'; simpl.
    replace (Z.to_nat (kc_trail_sz c + 1)) with (S (Z.to_nat (kc_trail_sz c))) by lia.
    rewrite (take_S_lookup_Z (<[Z.to_nat (kc_trail_sz c) := u]> (l_trail c))
               (Z.to_nat (kc_trail_sz c)) u);
      [rewrite take_insert_ge_Z; [reflexivity | lia] | apply list_lookup_insert_eq; lia]. }
  assert (Hl0_c' : level0_trail_lits c' = level0_trail_lits c ++ [u]).
  { unfold level0_trail_lits; rewrite Htr_c' filter_app; cbn [List.filter].
    assert (Hlvl_u : vlevel_of_core c' (SatModel.lit_var u) = 0).
    { unfold vlevel_of_core, c', core_assign_lit; simpl; fold N.
      replace ((1 <=? SatModel.lit_var u) && (SatModel.lit_var u <=? N)) with true by lia.
      change (Z.abs u) with (SatModel.lit_var u); rewrite z_nth_insert_eq; unfold N in *; lia. }
    rewrite Hlvl_u Z.eqb_refl; f_equal.
    apply filter_ext_in; intros x Hx.
    unfold trail_list in Hx; apply In_iff_lookup in Hx as [idx Hidx].
    apply lookup_take_Some in Hidx as [Hidx_tr Hidx_lt].
    destruct (cwf_trail_entries _ _ Hcwf (Z.of_nat idx) ltac:(lia))
      as [li [Hli [Hvli [_ [Hali _]]]]].
    rewrite !Nat2Z.id in Hli; rewrite Hidx_tr in Hli; inversion Hli; subst li.
    assert (Hvar_ne : SatModel.lit_var x <> SatModel.lit_var u).
    { intros Heq; destruct (cwf_vals_sym _ _ Hcwf x Hvli) as [_ Hsyx];
        destruct (cwf_vals_sym _ _ Hcwf u Hvu) as [_ Hsyu];
        unfold SatModel.lit_var in Heq; destruct Hvli; destruct Hvu;
        assert (Hx_pm : x = u \/ x = -u) by lia;
        destruct Hx_pm as [-> | ->]; [lia | replace (- - u) with u in Hsyx by lia; lia]. }
    pose proof (CdclModel.valid_lit_n_var _ _ Hvli).
    unfold vlevel_of_core, c', core_assign_lit; simpl; fold N.
    replace ((1 <=? SatModel.lit_var x) && (SatModel.lit_var x <=? N)) with true by lia.
    change (Z.abs u) with (SatModel.lit_var u); rewrite z_nth_insert_ne; [reflexivity | unfold N in *; lia..]. }
  assert (Hequiv : InprocessingModel.equiv_cnf (F_irred_of kd) (F_irred_of kd')).
  { intros V; split.
    - intros HV.
      pose proof (Hent_u V HV) as Hsu.
      unfold F_irred_of, level0_unit_clauses, SatModel.sat_cnf in HV |- *; simpl in *.
      rewrite !Hl0_c' !map_app !Forall_app in HV *.
      destruct HV as [HV_u HV_irr].
      split; [split; [exact HV_u | constructor; [exact Hsu | constructor]]|].
      rewrite !List.Forall_forall in HV_irr *.
      intros cl Hcl; apply ib_in_active_irred_clauses_iff in Hcl as [j (Hj & Hgj & Hrj & ->)].
      destruct (Hsurv j Hj Hgj) as [_ Hgj0].
      apply HV_irr, ib_in_active_irred_clauses_iff; exists j; refine (conj Hj (conj Hgj0 (conj Hrj eq_refl))).
    - intros HV'.
      unfold F_irred_of, level0_unit_clauses, SatModel.sat_cnf in HV' |- *; simpl in *.
      rewrite !Hl0_c' !map_app !Forall_app in HV' *.
      destruct HV' as [[HV_u HV_su] HV_irr'].
      inversion HV_su as [| ? ? Hsu _]; subst.
      inversion Hsu as [? ? Hevu | ? ? Hnil]; subst; [|inversion Hnil].
      split; [exact HV_u|].
      rewrite !List.Forall_forall in HV_irr' *.
      intros cl Hcl; apply ib_in_active_irred_clauses_iff in Hcl as [j (Hj & Hgj0 & Hrj0 & ->)].
      destruct (Z.eq_dec j cid) as [-> | Hne].
      + unfold SatModel.sat_clause; apply Exists_exists; exists u; refine (conj Hu_in Hevu).
      + apply HV_irr', ib_in_active_irred_clauses_iff; exists j; split; [exact Hj | split; [|refine (conj Hrj0 eq_refl)]].
        simpl; rewrite z_nth_insert_ne; [exact Hgj0 | lia..]. }
  constructor; simpl;
    [exact Hcwf' | exact (kinv_heur F_orig kd Hinv) | exact Hdb' |
     exact (kinv_watch F_orig kd Hinv) | exact (kinv_occ F_orig kd Hinv) |
     exact (kinv_ext F_orig kd Hinv) |].
  constructor; simpl.
  - exact (ksi_unsat F_orig kd (kinv_sem F_orig kd Hinv)).
  - intros _.
    split; [exact (InprocessingModel.equiv_cnf_preserves_inv _ _ _ _ Hpre Hequiv) | split].
    + intros j Hj Hgj V HV'; destruct (Hsurv j Hj Hgj) as [_ Hgj0];
        exact (Hdb_ent j Hj Hgj0 V (proj2 (Hequiv V) HV')).
    + exact (ReasonInv_at_level0 kd' Hcwf' Hlvl0).
Qed.

#[local] Definition ib_OccChainSound (N : Z) (db : DbData) (o : OccData) : Prop :=
  forall (l cid : Z),
    CdclModel.valid_lit_n N l ->
    In cid (occ_chain o.(l_ocid) o.(l_onext) (Z.to_nat o.(ko_num_occ))
                      (z_nth o.(l_ohead) (CdclModel.model_lit_index l) (-1))) ->
    0 <= cid < db.(kdb_num_clauses) /\
    (z_nth db.(l_cl_garb) cid 1 = 0 ->
       z_nth db.(l_cl_red) cid 1 = 0 /\ In l (clause_of_db db cid)).

#[local] Lemma ib_occ_chain_unchanged_above
    (ocid onext : list Z) (num_occ idx_upd cid_v nxt_v : Z)
    (fuel : nat) (oid : Z) :
  (forall u : Z, 0 <= u < num_occ -> -1 <= z_nth onext u (-1) < u) ->
  num_occ <= idx_upd ->
  -1 <= oid < num_occ ->
  occ_chain (<[Z.to_nat idx_upd := cid_v]> ocid)
            (<[Z.to_nat idx_upd := nxt_v]> onext) fuel oid =
  occ_chain ocid onext fuel oid.
Proof.
  intros Hnext Hupd.
  revert oid.
  induction fuel as [|f IH]; intros oid Hoid; [reflexivity|].
  cbn [occ_chain].
  destruct (Z.ltb_spec oid 0) as [Hneg | H0]; [reflexivity|].
  rewrite !list_lookup_insert_ne; [|lia..].
  destruct (ocid !! Z.to_nat oid) as [c|]; [|reflexivity].
  destruct (onext !! Z.to_nat oid) as [nxt|] eqn:Hon; [|reflexivity].
  pose proof (z_nth_lookup onext oid (-1) nxt H0 Hon) as Hzn.
  destruct (Hnext oid ltac:(lia)) as [Hn_lo Hn_hi].
  f_equal; apply IH; lia.
Qed.

#[local] Definition ib_occ_push_node (o : OccData) (ls cid : Z) : OccData :=
  let oid    := o.(ko_num_occ) in
  let prev_h := z_nth o.(l_ohead) ls (-1) in
  {| ko_num_occ := oid + 1;
     p_ohead := o.(p_ohead); l_ohead := <[Z.to_nat ls  := oid]>    o.(l_ohead);
     p_ocid  := o.(p_ocid);  l_ocid  := <[Z.to_nat oid := cid]>    o.(l_ocid);
     p_onext := o.(p_onext); l_onext := <[Z.to_nat oid := prev_h]> o.(l_onext);
     p_pbuf  := o.(p_pbuf);  l_pbuf  := o.(l_pbuf);
     p_nbuf  := o.(p_nbuf);  l_nbuf  := o.(l_nbuf) |}.

#[local] Lemma ib_occ_push_node_spec (N NC CCAP LCAP : Z) (o : OccData) (ls cid : Z) :
  0 <= N <= MAX_KERNEL_VARS ->
  NC <= MAX_ARENA_CAP ->
  LCAP <= MAX_ARENA_CAP ->
  OccWF N CCAP LCAP o ->
  OccActiveWF N NC o ->
  o.(ko_num_occ) < LCAP ->
  0 <= ls < 2 * N ->
  0 <= cid < NC ->
  let o' := ib_occ_push_node o ls cid in
  OccWF N CCAP LCAP o' /\
  OccActiveWF N NC o' /\
  occ_chain o'.(l_ocid) o'.(l_onext) (Z.to_nat o'.(ko_num_occ))
            (z_nth o'.(l_ohead) ls (-1)) =
    cid :: occ_chain o.(l_ocid) o.(l_onext) (Z.to_nat o.(ko_num_occ))
                     (z_nth o.(l_ohead) ls (-1)) /\
  (forall s : Z, 0 <= s < 2 * N -> s <> ls ->
     occ_chain o'.(l_ocid) o'.(l_onext) (Z.to_nat o'.(ko_num_occ))
               (z_nth o'.(l_ohead) s (-1)) =
     occ_chain o.(l_ocid) o.(l_onext) (Z.to_nat o.(ko_num_occ))
               (z_nth o.(l_ohead) s (-1))).
Proof.
  intros HN HNC HLC Howf Haowf Hlt_cap Hls Hcid o'.
  set (oid    := o.(ko_num_occ)) in *.
  set (prev_h := z_nth o.(l_ohead) ls (-1)) in *.
  pose proof (owf_cnt_bnd  _ _ _ _ Howf) as Hcnt_b; fold oid in Hcnt_b.
  pose proof (owf_len_head _ _ _ _ Howf) as Hlh.
  pose proof (owf_len_cid  _ _ _ _ Howf) as Hlc.
  pose proof (owf_len_next _ _ _ _ Howf) as Hln.
  pose proof (oawf_head_rng _ _ _ Haowf ls Hls) as Hph_b; fold oid prev_h in Hph_b.
  assert (Howf' : OccWF N CCAP LCAP o').
  { unfold o', ib_occ_push_node; fold oid prev_h.
    constructor; simpl; try lia;
      try exact (owf_len_pbuf _ _ _ _ Howf);
      try exact (owf_len_nbuf _ _ _ _ Howf);
      try exact (owf_ib_pbuf _ _ _ _ Howf);
      try exact (owf_ib_nbuf _ _ _ _ Howf).
    - rewrite length_insert; exact Hlh.
    - rewrite length_insert; exact Hlc.
    - rewrite length_insert; exact Hln.
    - apply Forall_insert_Z; [exact (owf_ib_head _ _ _ _ Howf) | unfold int_bound, MAX_ARENA_CAP in *; lia].
    - apply Forall_insert_Z; [exact (owf_ib_cid _ _ _ _ Howf) | unfold int_bound, MAX_ARENA_CAP in *; lia].
    - apply Forall_insert_Z; [exact (owf_ib_next _ _ _ _ Howf) | unfold int_bound, MAX_ARENA_CAP in *; lia]. }
  assert (Haowf' : OccActiveWF N NC o').
  { unfold o', ib_occ_push_node; fold oid prev_h.
    constructor; simpl.
    - intros s Hs.
      destruct (Z.eq_dec s ls) as [-> | Hne];
        [rewrite z_nth_insert_eq; lia |
         rewrite z_nth_insert_ne; [pose proof (oawf_head_rng _ _ _ Haowf s Hs); lia | lia..]].
    - intros u Hu.
      destruct (Z.eq_dec u oid) as [-> | Hne].
      + rewrite !z_nth_insert_eq; [refine (conj Hcid Hph_b) | lia..].
      + assert (Hu0 : 0 <= u < oid) by lia.
        destruct (oawf_node_rng _ _ _ Haowf u Hu0) as [Hc_u Hn_u].
        rewrite !z_nth_insert_ne; [refine (conj Hc_u Hn_u) | lia..]. }
  assert (Hnext0 : forall u : Z, 0 <= u < oid -> -1 <= z_nth o.(l_onext) u (-1) < u)
    by (intros u Hu; exact (proj2 (oawf_node_rng _ _ _ Haowf u Hu))).
  split; [exact Howf' | split; [exact Haowf' | split]].
  - unfold o', ib_occ_push_node; simpl; fold oid prev_h.
    replace (Z.to_nat (oid + 1)) with (S (Z.to_nat oid)) by lia.
    rewrite z_nth_insert_eq; [|lia].
    cbn [occ_chain].
    replace (oid <? 0) with false by lia.
    rewrite !list_lookup_insert_eq; [|lia..].
    f_equal.
    exact (ib_occ_chain_unchanged_above o.(l_ocid) o.(l_onext) oid oid cid prev_h
             (Z.to_nat oid) prev_h Hnext0 ltac:(lia) Hph_b).
  - intros s Hs Hne.
    unfold o', ib_occ_push_node; simpl; fold oid prev_h.
    rewrite z_nth_insert_ne; [|lia..].
    pose proof (oawf_head_rng _ _ _ Haowf s Hs) as Hs_b; fold oid in Hs_b.
    rewrite (ib_occ_chain_unchanged_above o.(l_ocid) o.(l_onext) oid oid cid prev_h
               (Z.to_nat (oid + 1)) (z_nth o.(l_ohead) s (-1)) Hnext0 ltac:(lia) Hs_b).
    apply (ib_occ_chain_fuel_ge o.(l_ocid) o.(l_onext) (Z.to_nat oid)
             (z_nth o.(l_ohead) s (-1)) oid Hnext0 Hs_b); lia.
Qed.

(* ========================================================================== *)
(** ** 3. Concrete BRiCk Method Proofs (`InprocBaseMethodProofs`)             *)
(* ========================================================================== *)

Section InprocBaseMethodProofs.
  Context `{Σ : cpp_logic} {σ : genv}.

  Let tu := cadical_core_cpp.source.
  #[local] Abbreviation _field := (@o_field σ).

  (* ------------------------------------------------------------------------ *)
  (** *** 3.0 Internal Control-Flow & Call Helpers                            *)
  (* ------------------------------------------------------------------------ *)

  Local Lemma ib_wp_if_r (ρ : region)
      (cond : Expr) (thn els : Stmt) (K' : Kpred)
      (b : bool) (P : mpred) :
    (forall K_c,
       P ** (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* P -* K_c (Vbool b) ft)
       |-- wp_operand tu ρ cond K_c) ->
    P **
    bi_and ([| b = true  |] -* P -* wp tu ρ thn K')
           ([| b = false |] -* P -* wp tu ρ els K')
    |-- wp tu ρ (Sif None None cond thn els) K'.
  Proof.
    intros Hc. iIntros "[HP Hbr]".
    iApply wp_if. cbn [pre_stmt]. iNext. unfold wp_test.
    iApply (Hc with "[$HP Hbr]").
    iIntros (ft Hft) "HP". cbn [is_true]. iApply Hft.
    destruct b.
    - iDestruct "Hbr" as "[Ht _]". iApply ("Ht" $! eq_refl with "HP").
    - iDestruct "Hbr" as "[_ He]". iApply ("He" $! eq_refl with "HP").
  Qed.

  Local Lemma ib_wp_if_seq_r (ρ : region)
      (cond : Expr) (thn_ss els_ss ss : list Stmt) (K : Kpred)
      (b : bool) (P : mpred) :
    (forall K_c,
       P ** (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* P -* K_c (Vbool b) ft)
       |-- wp_operand tu ρ cond K_c) ->
    P **
    bi_and ([| b = true  |] -* P -* wp_block tu ρ thn_ss (Kseq (wp_block tu ρ ss) K))
           ([| b = false |] -* P -* wp_block tu ρ els_ss (Kseq (wp_block tu ρ ss) K))
    |-- wp tu ρ (Sif None None cond (Sseq thn_ss) (Sseq els_ss)) (Kseq (wp_block tu ρ ss) K).
  Proof.
    intros Hc. iIntros "[HP Hbr]".
    iApply (ib_wp_if_r ρ cond (Sseq thn_ss) (Sseq els_ss) (Kseq (wp_block tu ρ ss) K) b P Hc with "[$HP Hbr]").
    iSplit.
    - iDestruct "Hbr" as "[Ht _]". iIntros (Hb) "HP". iApply wp_seq. iApply ("Ht" $! Hb with "HP").
    - iDestruct "Hbr" as "[_ He]". iIntros (Hb) "HP". iApply wp_seq. iApply ("He" $! Hb with "HP").
  Qed.

  Local Lemma ib_wp_if_skip_r (ρ : region)
      (cond : Expr) (thn_ss ss : list Stmt) (K : Kpred)
      (b : bool) (P : mpred) :
    (forall K_c,
       P ** (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* P -* K_c (Vbool b) ft)
       |-- wp_operand tu ρ cond K_c) ->
    P **
    bi_and ([| b = true  |] -* P -* wp_block tu ρ thn_ss (Kseq (wp_block tu ρ ss) K))
           ([| b = false |] -* P -* wp_block tu ρ ss K)
    |-- wp tu ρ (Sif None None cond (Sseq thn_ss) Sskip) (Kseq (wp_block tu ρ ss) K).
  Proof.
    intros Hc. iIntros "[HP Hbr]".
    iApply (ib_wp_if_r ρ cond (Sseq thn_ss) Sskip (Kseq (wp_block tu ρ ss) K) b P Hc with "[$HP Hbr]").
    iSplit.
    - iDestruct "Hbr" as "[Ht _]". iIntros (Hb) "HP". iApply wp_seq. iApply ("Ht" $! Hb with "HP").
    - iDestruct "Hbr" as "[_ He]". iIntros (Hb) "HP".
      unfold Sskip. iApply wp_seq. iApply wp_block_nil. iApply Kseq_elim_normal. iApply ("He" $! Hb with "HP").
  Qed.

  Local Lemma ib_wp_block_if_elif_r (ρ : region)
      (c1 : Expr) (thn1 : list Stmt) (els : Stmt) (ss : list Stmt) (K : Kpred)
      (b1 : bool) (P1 : mpred) :
    (forall K_c,
       P1 ** (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* P1 -* K_c (Vbool b1) ft)
       |-- wp_operand tu ρ c1 K_c) ->
    P1 **
    bi_and ([| b1 = true  |] -* P1 -* wp_block tu ρ thn1 (Kseq (wp_block tu ρ ss) K))
           ([| b1 = false |] -* P1 -* wp tu ρ els (Kseq (wp_block tu ρ ss) K))
    |-- wp_block tu ρ (Sif None None c1 (Sseq thn1) els :: ss) K.
  Proof.
    intros Hc1.
    set (B := bi_and ([| b1 = true  |] -* P1 -* wp_block tu ρ thn1 (Kseq (wp_block tu ρ ss) K))
                     ([| b1 = false |] -* P1 -* wp tu ρ els (Kseq (wp_block tu ρ ss) K))).
    apply (wp_block_if tu ρ c1 (Sseq thn1) els ss K b1 (P1 ** B) (P1 ** B)).
    - intros Kc. iIntros "[[HP1 Hbr] HKc]".
      iApply (Hc1 with "[$HP1 Hbr HKc]").
      iIntros (ft Hft) "HP1". iApply ("HKc" with "[%] [$HP1 $Hbr]"); exact Hft.
    - intros Hb. unfold B. iIntros "[HP1 [Ht _]]". iApply wp_seq. iApply ("Ht" $! Hb with "HP1").
    - intros Hb. unfold B. iIntros "[HP1 [_ He]]". iApply ("He" $! Hb with "HP1").
  Qed.

  Local Lemma ib_wp_set_same_local_arr (ρ : region)
      (x : ident) (cls : globname) (arr_nm : PrimString.string)
      (ss : list Stmt) (K : Kpred)
      (px this arr_p : ptr) (qf qa qs : Qp)
      (xs : list Z) (idx z : Z) :
    _local ρ x = px -> _this ρ = this ->
    0 <= idx -> xs !! Z.to_nat idx = Some z ->
    px |-> primR Tint 1$m (Vint idx) **
    this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
    arr_p |-> arrayR Tint (fun w => primR Tint qa$m (Vint w)) xs **
    this |-> structR cls qs$m **
    (px |-> primR Tint 1$m (Vint z) -*
     this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) -*
     arr_p |-> arrayR Tint (fun w => primR Tint qa$m (Vint w)) xs -*
     this |-> structR cls qs$m -*
     wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Eassign (Evar x Tint)
            (Ecast Cl2r (Esubscript
              (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id arr_nm) false (Tptr Tint)))
              (Ecast Cl2r (Evar x Tint)) Tint)) Tint) :: ss) K.
  Proof.
    intros Hlx Hth Hge Hlook.
    iIntros "(Hx & Hfp & Harr & Hst & Hnext)".
    iApply (wp_block_assign_local_int_r tu ρ x _ ss K px idx z
              (this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
               arr_p |-> arrayR Tint (fun w => primR Tint qa$m (Vint w)) xs **
               this |-> structR cls qs$m)
              with "[$Hx $Hfp $Harr $Hst Hnext]");
      [exact cadical_tu_cpp17 | exact Hlx | |
       iIntros "Hx (Hfp & Harr & Hst)"; iApply ("Hnext" with "Hx Hfp Harr Hst")].
    intros Kr. iIntros "[[Hx (Hfp & Harr & Hst)] HKr]".
    iApply (wp_op_arr_local_int_ft tu ρ cls arr_nm x false this arr_p px qf qa 1 qs xs idx z
              with "[$Hfp $Harr $Hx $Hst HKr]");
      [exact Hth | exact Hlx | exact Hge | exact Hlook |].
    iIntros (ft Hft) "(Hfp & Harr & Hx & Hst)".
    iApply ("HKr" with "[%] [$Hx $Hfp $Harr $Hst]"); exact Hft.
  Qed.

  Local Lemma ib_wp_mcall0_void (ρ : region)
      (fn : obj_name) (m : Method) (ss : list Stmt) (K : Kpred)
      (this : ptr) (qs : Qp) (P Qpost : mpred) :
    _this ρ = this ->
    tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed kernel_cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid []))) ->
    is_Some m.(m_body) ->
    (forall Qm : ptr -> epred,
       this |-> structR kernel_cls qs$m ** P **
       (Forall rp : ptr, Qpost -* rp |-> primR Tvoid 1$m Vvoid -* Qm rp)
       |-- wp_method tu m [this] Qm) ->
    this |-> structR kernel_cls qs$m ** P ** (Qpost -* wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Emember_call true
            (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [])))
            (Ethis (Tptr (Tnamed kernel_cls))) []) :: ss) K.
  Proof.
    intros Hth Hsym Hty Hbdy Hmwp.
    iIntros "(Hst & HP & Hnext)".
    iApply (wp_block_expr_m tu ρ _ ss K Vvoid
              (this |-> structR kernel_cls qs$m ** P) Qpost
              with "[$Hst $HP Hnext]");
      [reflexivity | reflexivity | | iExact "Hnext"].
    intros Ke. iIntros "[[Hst HP] HKe]".
    iApply wp_operand_models; iIntros "#Hmod".
    iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall. rewrite cadical_tu_cpp17. iIntros "_". simpl.
    iApply (wp_this_read_arrow _ _ _ _ _ false with "[$Hst HP HKe]"); [exact Hth|].
    iIntros "Hst". simpl. iNext.
    iApply (denoteModule_wp_mfptr tu fn m kernel_cls Tvoid [] [this]
              with "[$Hmod Hst HP HKe]");
      [exact Hsym | exact Hty | exact Hbdy |].
    iApply (Hmwp with "[$Hst $HP HKe]").
    iIntros (rp) "HQpost Hrp".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists Vvoid.
    iDestruct (rk_primR_fuzzy RKVoid rp with "Hrp") as "Hrp". simpl.
    iSplitL "Hrp"; [iExact "Hrp"|].
    iApply ("HKe" with "[%] HQpost");
      exact (ft_nop_seq tu _ _ (ft_nop_id tu) (ft_nop_id tu)).
  Qed.

  Local Lemma ib_wp_rebuild_watches_raw (ρ : region) (ss : list Stmt) (K : Kpred)
      (this : ptr) (F_orig : SatModel.cnf) (kd0 : KernelData) :
    _this ρ = this ->
    KernelInv F_orig kd0 ->
    kernel_rawR this 1 kd0 **
    (Forall kd' : KernelData,
       [| KernelInv F_orig kd' /\
          kd'.(kd_core) = kd0.(kd_core) /\
          kd'.(kd_heur) = kd0.(kd_heur) /\
          kd'.(kd_occ)  = kd0.(kd_occ) /\
          kd'.(kd_ext)  = kd0.(kd_ext) /\
          kd'.(kd_db).(kdb_num_clauses) = kd0.(kd_db).(kdb_num_clauses) /\
          kd'.(kd_db).(kdb_clause_cap)  = kd0.(kd_db).(kdb_clause_cap) /\
          kd'.(kd_db).(kdb_num_lits)    = kd0.(kd_db).(kdb_num_lits) /\
          kd'.(kd_db).(kdb_lits_cap)    = kd0.(kd_db).(kdb_lits_cap) /\
          kd'.(kd_db).(l_cl_off)        = kd0.(kd_db).(l_cl_off) /\
          kd'.(kd_db).(l_cl_len)        = kd0.(kd_db).(l_cl_len) /\
          kd'.(kd_db).(l_cl_red)        = kd0.(kd_db).(l_cl_red) /\
          kd'.(kd_db).(l_cl_garb)       = kd0.(kd_db).(l_cl_garb) /\
          kd'.(kd_db).(l_db_lits)       = kd0.(kd_db).(l_db_lits) /\
          (forall j : Z, clause_of_db kd'.(kd_db) j = clause_of_db kd0.(kd_db) j) /\
          F_irred_of kd' = F_irred_of kd0 |] -*
       kernel_rawR this 1 kd' -*
       wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Emember_call true
            (inl (fn_rebuild_watches, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [])))
            (Ethis (Tptr (Tnamed kernel_cls))) []) :: ss) K.
  Proof.
    intros Hth Hinv0.
    pose proof (kinv_core  F_orig kd0 Hinv0) as Hcwf0.
    pose proof (kinv_db    F_orig kd0 Hinv0) as Hdb0.
    pose proof (WatchWF_to_RawWF _ _ _ (kinv_watch F_orig kd0 Hinv0)) as Hwraw0.
    pose proof (cwf_vars_bnd _ _ Hcwf0) as HN_b.
    unfold kernel_rawR, coreR.
    iIntros "((Hst & (Hm & Hcore_rest) & Hheur & Hdb & Hwatch & Hocc & Hext) & Hnext)".
    iStep (ib_wp_mcall0_void _ fn_rebuild_watches m_rebuild_watches _ _ this 1
              (this ,, _field (Field kernel_cls (field_name.Id "max_var")) |-> primR Tint 1$m (Vint kd0.(kd_core).(kc_max_var)) **
               dbR this 1 kd0.(kd_db) ** watchR this 1 kd0.(kd_watch))
              (Exists (pos' : list Z) (w' : WatchData),
                 [| Z.of_nat (length pos') = kd0.(kd_db).(kdb_clause_cap) /\
                    List.Forall int_bound pos' /\
                    WatchWF kd0.(kd_core).(kc_max_var) kd0.(kd_db).(kdb_num_clauses) w' |] **
                 this |-> structR kernel_cls 1$m **
                 this ,, _field (Field kernel_cls (field_name.Id "max_var")) |-> primR Tint 1$m (Vint kd0.(kd_core).(kc_max_var)) **
                 dbR this 1
                   {| kdb_num_clauses := kd0.(kd_db).(kdb_num_clauses);
                      kdb_clause_cap  := kd0.(kd_db).(kdb_clause_cap);
                      kdb_num_lits    := kd0.(kd_db).(kdb_num_lits);
                      kdb_lits_cap    := kd0.(kd_db).(kdb_lits_cap);
                      p_cl_off  := kd0.(kd_db).(p_cl_off);  l_cl_off  := kd0.(kd_db).(l_cl_off);
                      p_cl_len  := kd0.(kd_db).(p_cl_len);  l_cl_len  := kd0.(kd_db).(l_cl_len);
                      p_cl_red  := kd0.(kd_db).(p_cl_red);  l_cl_red  := kd0.(kd_db).(l_cl_red);
                      p_cl_garb := kd0.(kd_db).(p_cl_garb); l_cl_garb := kd0.(kd_db).(l_cl_garb);
                      p_cl_glue := kd0.(kd_db).(p_cl_glue); l_cl_glue := kd0.(kd_db).(l_cl_glue);
                      p_cl_pos  := kd0.(kd_db).(p_cl_pos);  l_cl_pos  := pos';
                      p_remap   := kd0.(kd_db).(p_remap);   l_remap   := kd0.(kd_db).(l_remap);
                      p_db_lits := kd0.(kd_db).(p_db_lits); l_db_lits := kd0.(kd_db).(l_db_lits) |} **
                 watchR this 1 w'))
      with "Hst Hm Hdb Hwatch";
      [exact Hth | exact m_rebuild_watches_in_tu | reflexivity | done | |].
    - intros Qm. iIntros "(Hst & (Hm & Hdb & Hwatch) & HQm)".
      iApply (wp_m_rebuild_watches this 1 1 kd0.(kd_core).(kc_max_var)
                (elim_of_core kd0.(kd_core)) kd0.(kd_db) kd0.(kd_watch)
                with "[$Hst $Hm $Hdb $Hwatch HQm]");
        [exact HN_b | exact Hdb0 | exact Hwraw0 |].
      iIntros (rp pos' w' Hpost) "Hst Hm Hdb' Hwatch' Hrp".
      iApply ("HQm" with "[Hst Hm Hdb' Hwatch'] Hrp").
      iExists pos', w'; iFrame; iPureIntro; exact Hpost.
    - iIntros "(%pos' & %w' & (%Hlp & %Hibp & %Hwwf') & Hst & Hm & Hdb' & Hwatch')".
      set (db' := {| kdb_num_clauses := kd0.(kd_db).(kdb_num_clauses);
                     kdb_clause_cap  := kd0.(kd_db).(kdb_clause_cap);
                     kdb_num_lits    := kd0.(kd_db).(kdb_num_lits);
                     kdb_lits_cap    := kd0.(kd_db).(kdb_lits_cap);
                     p_cl_off  := kd0.(kd_db).(p_cl_off);  l_cl_off  := kd0.(kd_db).(l_cl_off);
                     p_cl_len  := kd0.(kd_db).(p_cl_len);  l_cl_len  := kd0.(kd_db).(l_cl_len);
                     p_cl_red  := kd0.(kd_db).(p_cl_red);  l_cl_red  := kd0.(kd_db).(l_cl_red);
                     p_cl_garb := kd0.(kd_db).(p_cl_garb); l_cl_garb := kd0.(kd_db).(l_cl_garb);
                     p_cl_glue := kd0.(kd_db).(p_cl_glue); l_cl_glue := kd0.(kd_db).(l_cl_glue);
                     p_cl_pos  := kd0.(kd_db).(p_cl_pos);  l_cl_pos  := pos';
                     p_remap   := kd0.(kd_db).(p_remap);   l_remap   := kd0.(kd_db).(l_remap);
                     p_db_lits := kd0.(kd_db).(p_db_lits); l_db_lits := kd0.(kd_db).(l_db_lits) |}).
      set (kd' := {| kd_core := kd0.(kd_core); kd_heur := kd0.(kd_heur);
                     kd_db := db'; kd_watch := w';
                     kd_occ := kd0.(kd_occ); kd_ext := kd0.(kd_ext) |}).
      assert (Hdb' : DbWF kd0.(kd_core).(kc_max_var) (elim_of_core kd0.(kd_core)) db').
      { pose proof (dbwf_active _ _ _ Hdb0) as Ha0;
        pose proof (dbwf_disjoint _ _ _ Hdb0) as Hd0;
        destruct Hdb0; constructor; simpl; auto. }
      assert (Hinv' : KernelInv F_orig kd').
      { constructor; simpl;
          [exact Hcwf0 | exact (kinv_heur F_orig kd0 Hinv0) | exact Hdb' | exact Hwwf' |
           exact (kinv_occ F_orig kd0 Hinv0) | exact (kinv_ext F_orig kd0 Hinv0) |
           destruct (kinv_sem F_orig kd0 Hinv0) as [Hku Hka];
           constructor; [exact Hku | unfold F_irred_of, active_irred_clauses, clause_of_db, ReasonInv in *; exact Hka]]. }
      iApply ("Hnext" $! kd' with "[%] [$Hst $Hm $Hcore_rest $Hheur $Hdb' $Hwatch' $Hocc $Hext]").
      refine (conj Hinv' (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
               (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
               (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
               (conj eq_refl (conj (fun _ => eq_refl) eq_refl))))))))))))))).
  Qed.

  Local Lemma ib_wp_backtrack0_raw (ρ : region) (ss : list Stmt) (K : Kpred)
      (this : ptr) (F_orig : SatModel.cnf) (kd0 : KernelData) :
    _this ρ = this ->
    KernelInv F_orig kd0 ->
    kernel_rawR this 1 kd0 **
    (Forall kd' : KernelData,
       [| KernelInv F_orig kd' /\
          kd'.(kd_core).(kc_max_var) = kd0.(kd_core).(kc_max_var) /\
          kd'.(kd_core).(kc_unsat)   = kd0.(kd_core).(kc_unsat) /\
          kd'.(kd_core).(kc_level)   = 0 /\
          kd'.(kd_heur)              = kd0.(kd_heur) /\
          kd'.(kd_db)                = kd0.(kd_db) /\
          kd'.(kd_watch)             = kd0.(kd_watch) /\
          kd'.(kd_occ)               = kd0.(kd_occ) /\
          kd'.(kd_ext)               = kd0.(kd_ext) |] -*
       kernel_rawR this 1 kd' -*
       wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Emember_call true
            (inl (fn_backtrack, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint])))
            (Ethis (Tptr (Tnamed kernel_cls))) [Eint 0 Tint]) :: ss) K.
  Proof.
    intros Hth Hinv0.
    pose proof (kinv_core F_orig kd0 Hinv0) as Hcwf0.
    pose proof (cwf_lvl_bnd _ _ Hcwf0) as Hlvl_b.
    unfold kernel_rawR.
    iIntros "((Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext) & Hnext)".
    iStep (wp_expr_mcall1_const _ fn_backtrack m_backtrack _ _ this 1 0
              (coreR this 1 kd0.(kd_core))
              (Exists c' : CoreData,
                 [| CoreWF kd0.(kd_db).(kdb_num_clauses) c' /\
                    c'.(kc_max_var) = kd0.(kd_core).(kc_max_var) /\
                    c'.(kc_unsat) = kd0.(kd_core).(kc_unsat) /\
                    c'.(kc_level) = 0 /\
                    (forall v : Z, elim_of_core c' v = elim_of_core kd0.(kd_core) v) /\
                    (forall v : Z, vlevel_of_core c' v = vlevel_of_core kd0.(kd_core) v) /\
                    level0_trail_lits c' = level0_trail_lits kd0.(kd_core) /\
                    (0 < kd0.(kd_core).(kc_level) ->
                       c'.(kc_trail_sz) = control_of_core kd0.(kd_core) 1 /\
                       (forall idx : Z, 0 <= idx < c'.(kc_trail_sz) ->
                          z_nth c'.(l_trail) idx 0 = z_nth kd0.(kd_core).(l_trail) idx 0 /\
                          vreason_of_core c' (SatModel.lit_var (z_nth kd0.(kd_core).(l_trail) idx 0)) =
                          vreason_of_core kd0.(kd_core) (SatModel.lit_var (z_nth kd0.(kd_core).(l_trail) idx 0)) /\
                          control_of_core c' (vlevel_of_core kd0.(kd_core) (SatModel.lit_var (z_nth kd0.(kd_core).(l_trail) idx 0))) =
                          control_of_core kd0.(kd_core) (vlevel_of_core kd0.(kd_core) (SatModel.lit_var (z_nth kd0.(kd_core).(l_trail) idx 0)))) /\
                       (forall l : Z, CdclModel.valid_lit_n kd0.(kd_core).(kc_max_var) l ->
                          assign_of_core kd0.(kd_core) l <> 0 ->
                          vtrail_of_core kd0.(kd_core) (SatModel.lit_var l) < c'.(kc_trail_sz) ->
                          assign_of_core c' l = assign_of_core kd0.(kd_core) l /\
                          vtrail_of_core c' (SatModel.lit_var l) = vtrail_of_core kd0.(kd_core) (SatModel.lit_var l))) |] **
                 this |-> structR kernel_cls 1$m ** coreR this 1 c'))
      with "Hst Hcore";
      [exact Hth | exact int_bound_0 | exact m_backtrack_in_tu | reflexivity | done | |].
    - intros p1 Qm. iIntros "(Hst & Hp1 & Hcore & HQm)".
      iApply (wp_m_backtrack this p1 1 1 kd0.(kd_db).(kdb_num_clauses) 0 kd0.(kd_core)
                with "[$Hst $Hcore $Hp1 HQm]");
        [exact Hcwf0 | lia |].
      iIntros (rp c' (Hcwf' & Hmv & Huns & Hlvl & _ & Hel_eq & Hvl_eq & Hl0_eq & _ & Hlt_sp))
        "Hst Hcore' Hp1 Hrp".
      iApply ("HQm" with "Hp1 [Hst Hcore'] Hrp").
      iExists c'; iFrame; iPureIntro.
      refine (conj Hcwf' (conj Hmv (conj Huns (conj Hlvl (conj Hel_eq (conj Hvl_eq (conj Hl0_eq Hlt_sp))))))).
    - iIntros "(%c' & (%Hcwf' & %Hmv & %Huns & %Hlvl & %Hel_eq & %Hvl_eq & %Hl0_eq & %Hlt_sp) & Hst & Hcore')".
      destruct (kernel_backtrack_preserves_inv F_orig kd0 0 c' Hinv0 ltac:(lia) (or_introl eq_refl)
                  Hcwf' Hmv Huns Hlvl Hel_eq Hvl_eq Hl0_eq Hlt_sp) as [_ Hinv'].
      set (kd' := {| kd_core := c'; kd_heur := kd0.(kd_heur); kd_db := kd0.(kd_db);
                     kd_watch := kd0.(kd_watch); kd_occ := kd0.(kd_occ); kd_ext := kd0.(kd_ext) |}).
      iApply ("Hnext" $! kd' with "[%] [$Hst $Hcore' $Hheur $Hdb $Hwatch $Hocc $Hext]").
      refine (conj Hinv' (conj Hmv (conj Huns (conj Hlvl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))))).
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** *** 3.1 `CdclKernel::build_irred_occ()` (`wp_m_build_irred_occ`)        *)
  (* ------------------------------------------------------------------------ *)

  Local Theorem wp_m_build_irred_occ_ext (this : ptr) (F_orig : SatModel.cnf) (kd0 : KernelData)
      (Q : ptr -> epred) :
    kernel_stateR this 1 F_orig kd0 **
    (Forall (rp : ptr) (o' : OccData),
       let kd' := {| kd_core  := kd0.(kd_core);
                     kd_heur  := kd0.(kd_heur);
                     kd_db    := kd0.(kd_db);
                     kd_watch := kd0.(kd_watch);
                     kd_occ   := o';
                     kd_ext   := kd0.(kd_ext) |} in
       [| OccActiveWF kd0.(kd_core).(kc_max_var) kd0.(kd_db).(kdb_num_clauses) o' /\
          ib_OccChainSound kd0.(kd_core).(kc_max_var) kd0.(kd_db) o' /\
          (o'.(ko_num_occ) < kd0.(kd_db).(kdb_lits_cap) -> OccComplete kd') /\
          ((forall cid : Z, 0 <= cid < kd0.(kd_db).(kdb_num_clauses) ->
              z_nth kd0.(kd_db).(l_cl_garb) cid 1 = 0 ->
              z_nth kd0.(kd_db).(l_cl_red)  cid 1 = 0 ->
              NoDup (clause_of_db kd0.(kd_db) cid)) ->
           forall s : Z, 0 <= s < 2 * kd0.(kd_core).(kc_max_var) ->
             NoDup (occ_chain o'.(l_ocid) o'.(l_onext) (Z.to_nat o'.(ko_num_occ))
                              (z_nth o'.(l_ohead) s (-1)))) |] -*
       kernel_stateR this 1 F_orig kd' -*
       rp |-> primR Tvoid 1$m Vvoid -*
       Q rp)
    |-- wp_method tu m_build_irred_occ [this] Q.
  Proof.
    apply (wp_method_block0 tu kernel_cls QM Tvoid _ this); [reflexivity|].
    unfold kernel_stateR, kernel_rawR.
    iIntros "(_ & [[Hst (Hcore & Hheur & Hdb & Hwatch & Hocc & Hext)] %Hinv0] & HQ)".
    set (c0   := kd0.(kd_core)) in *.
    set (db0  := kd0.(kd_db))   in *.
    set (o0   := kd0.(kd_occ))  in *.
    set (N    := c0.(kc_max_var)) in *.
    set (NC   := db0.(kdb_num_clauses)) in *.
    set (CCAP := db0.(kdb_clause_cap)) in *.
    set (LCAP := db0.(kdb_lits_cap)) in *.
    pose proof (kinv_core F_orig kd0 Hinv0) as Hcwf0; fold c0 db0 NC in Hcwf0.
    pose proof (kinv_db   F_orig kd0 Hinv0) as Hdbwf0; fold c0 db0 N in Hdbwf0.
    pose proof (kinv_occ  F_orig kd0 Hinv0) as Howf0; fold c0 db0 o0 N CCAP LCAP in Howf0.
    pose proof (cwf_vars_bnd  _ _ Hcwf0) as HN_b; fold N in HN_b.
    pose proof (dbwf_cnt_bnd  _ _ _ Hdbwf0) as Hnc_b; fold NC CCAP in Hnc_b.
    pose proof (dbwf_ccap_bnd _ _ _ Hdbwf0) as Hcc_b; fold CCAP in Hcc_b.
    pose proof (dbwf_lcnt_bnd _ _ _ Hdbwf0) as Hnl_b; fold LCAP in Hnl_b.
    pose proof (dbwf_lcap_bnd _ _ _ Hdbwf0) as Hlc_b; fold LCAP in Hlc_b.
    pose proof (owf_cnt_bnd   _ _ _ _ Howf0) as Hocnt0.
    pose proof (owf_len_head  _ _ _ _ Howf0) as Hloh0.
    set (PostQ :=
      (Forall (rp : ptr) (o' : OccData),
         let kd' := {| kd_core := c0; kd_heur := kd0.(kd_heur); kd_db := db0;
                       kd_watch := kd0.(kd_watch); kd_occ := o'; kd_ext := kd0.(kd_ext) |} in
         [| OccActiveWF N NC o' /\
            ib_OccChainSound N db0 o' /\
            (o'.(ko_num_occ) < LCAP -> OccComplete kd') /\
            ((forall cid : Z, 0 <= cid < NC ->
                z_nth db0.(l_cl_garb) cid 1 = 0 ->
                z_nth db0.(l_cl_red)  cid 1 = 0 ->
                NoDup (clause_of_db db0 cid)) ->
             forall s : Z, 0 <= s < 2 * N ->
               NoDup (occ_chain o'.(l_ocid) o'.(l_onext) (Z.to_nat o'.(ko_num_occ))
                                (z_nth o'.(l_ohead) s (-1)))) |] -*
         kernel_stateR this 1 F_orig kd' -*
         rp |-> primR Tvoid 1$m Vvoid -* Q rp)%I).
    unfold coreR, occR, int_arrR.
    iDestruct "Hcore" as "[Hm Hcore_rest]".
    iDestruct "Hocc" as "(Hno & Hpoh & Hpoc & Hpon & Hppb & Hpnb & Hloh & Hloc & Hlon & Hlpb & Hlnb)".
    iStep (wp_decl_int_op_const_field tu _ "slots"%pstring kernel_cls "max_var"%pstring Bmul _ _
              this 1 1 2 N (2 * N)) with "Hm Hst";
      [reflexivity | exact int_bound_2 |
       unfold int_bound, MAX_KERNEL_VARS in *; lia |
       unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
    iIntros (slots_p) "Hm Hst Hslots".
    iApply (wp_decl_int_neg_const tu); [exact int_bound_1 | exact int_bound_m1 |]. iIntros (m1_p) "Hm1".
    iApply (wp_decl_int_const tu); [exact int_bound_0|]. iIntros (s_p) "Hs".
    set (I_s := fun (rem_s : nat) =>
      (Exists (s : Z) (oh_cur : list Z),
         [| s = 2 * N - Z.of_nat rem_s /\ 0 <= s <= 2 * N /\
            Z.of_nat (length oh_cur) = 2 * N + 2 /\
            List.Forall int_bound oh_cur /\
            (forall j : Z, 0 <= j < s -> z_nth oh_cur j (-1) = -1) |] **
         s_p     |-> primR Tint 1$m (Vint s) **
         m1_p    |-> primR Tint 1$m (Vint (-1)) **
         slots_p |-> primR Tint 1$m (Vint (2 * N)) **
         this    |-> structR kernel_cls 1$m **
         coreR this 1 c0 ** heurR this 1 kd0.(kd_heur) ** dbR this 1 db0 **
         watchR this 1 kd0.(kd_watch) ** extR this 1 kd0.(kd_ext) **
         this ,, _field (Field kernel_cls (field_name.Id "num_occ"))  |-> primR Tint 1$m (Vint o0.(ko_num_occ)) **
         this ,, _field (Field kernel_cls (field_name.Id "occ_head")) |-> primR (Tptr Tint) 1$m (Vptr o0.(p_ohead)) **
         this ,, _field (Field kernel_cls (field_name.Id "occ_cid"))  |-> primR (Tptr Tint) 1$m (Vptr o0.(p_ocid)) **
         this ,, _field (Field kernel_cls (field_name.Id "occ_next")) |-> primR (Tptr Tint) 1$m (Vptr o0.(p_onext)) **
         this ,, _field (Field kernel_cls (field_name.Id "pos_buf"))  |-> primR (Tptr Tint) 1$m (Vptr o0.(p_pbuf)) **
         this ,, _field (Field kernel_cls (field_name.Id "neg_buf"))  |-> primR (Tptr Tint) 1$m (Vptr o0.(p_nbuf)) **
         o0.(p_ohead) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) oh_cur **
         o0.(p_ocid)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) o0.(l_ocid) **
         o0.(p_onext) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) o0.(l_onext) **
         o0.(p_pbuf)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) o0.(l_pbuf) **
         o0.(p_nbuf)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) o0.(l_nbuf) **
         PostQ)%I).
    iApply (wp_block_while_fuel tu _ _ _ _ _ I_s (Z.to_nat (2 * N))
              with "[Hs Hm1 Hslots Hst Hm Hcore_rest Hheur Hdb Hwatch Hext Hno Hpoh Hpoc Hpon Hppb Hpnb Hloh Hloc Hlon Hlpb Hlnb HQ]").
    - unfold I_s.
      iDestruct 1 as (s0 oh_init (Hs_eq & Hs_b & Hloh_i & Hib_i & Hall_i))
        "(Hs & Hm1 & Hslots & Hst & Hcore & Hheur & Hdb & Hwatch & Hext & Hno & Hpoh & Hpoc & Hpon & Hppb & Hpnb & Hloh & Hloc & Hlon & Hlpb & Hlnb & HQ)".
      replace s0 with (2 * N) in * by lia; clear s0 Hs_eq Hs_b.
      iStep (wp_cmp_locals tu _ Blt "s"%pstring "slots"%pstring s_p slots_p 1 1 (2 * N) (2 * N) false)
        with "Hs Hslots";
        [reflexivity | reflexivity |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
      iIntros (ft_s Hft_s) "[Hs Hslots]". iSplitR; [done|].
      iStep (wp_stmt_set_field_const tu _ kernel_cls "num_occ"%pstring _ _ this 1 o0.(ko_num_occ) 0)
        with "Hno Hst";
        [exact cadical_tu_cpp17 | reflexivity | exact int_bound_0 |].
      iIntros "Hno Hst".
      iApply (wp_decl_int_const tu); [exact int_bound_0|]. iIntros (cid_p) "Hcid".
      set (o_init :=
        {| ko_num_occ := 0;
           p_ohead := o0.(p_ohead); l_ohead := oh_init;
           p_ocid  := o0.(p_ocid);  l_ocid  := o0.(l_ocid);
           p_onext := o0.(p_onext); l_onext := o0.(l_onext);
           p_pbuf  := o0.(p_pbuf);  l_pbuf  := o0.(l_pbuf);
           p_nbuf  := o0.(p_nbuf);  l_nbuf  := o0.(l_nbuf) |}).
      assert (Howf_init : OccWF N CCAP LCAP o_init).
      { constructor; simpl; try lia;
          try exact Hloh_i; try exact Hib_i;
          try exact (owf_len_cid  _ _ _ _ Howf0);
          try exact (owf_len_next _ _ _ _ Howf0);
          try exact (owf_len_pbuf _ _ _ _ Howf0);
          try exact (owf_len_nbuf _ _ _ _ Howf0);
          try exact (owf_ib_cid   _ _ _ _ Howf0);
          try exact (owf_ib_next  _ _ _ _ Howf0);
          try exact (owf_ib_pbuf  _ _ _ _ Howf0);
          try exact (owf_ib_nbuf  _ _ _ _ Howf0). }
      assert (Haowf_init : OccActiveWF N NC o_init).
      { constructor; simpl; [intros s Hs; rewrite (Hall_i s Hs); lia | intros oid Hoid; lia]. }
      set (I_cid := fun (rem_c : nat) =>
        (Exists (cid : Z) (o_cur : OccData),
           [| cid = NC - Z.of_nat rem_c /\ 0 <= cid <= NC /\
              OccWF N CCAP LCAP o_cur /\
              OccActiveWF N NC o_cur /\
              (forall l c : Z, CdclModel.valid_lit_n N l ->
                 In c (occ_chain o_cur.(l_ocid) o_cur.(l_onext) (Z.to_nat o_cur.(ko_num_occ))
                                 (z_nth o_cur.(l_ohead) (CdclModel.model_lit_index l) (-1))) ->
                 0 <= c < cid /\
                 z_nth db0.(l_cl_garb) c 1 = 0 /\
                 z_nth db0.(l_cl_red)  c 1 = 0 /\
                 In l (clause_of_db db0 c)) /\
              (o_cur.(ko_num_occ) < LCAP ->
               forall l c : Z, CdclModel.valid_lit_n N l ->
                 0 <= c < cid ->
                 z_nth db0.(l_cl_garb) c 1 = 0 ->
                 z_nth db0.(l_cl_red)  c 1 = 0 ->
                 In l (clause_of_db db0 c) ->
                 In c (occ_chain o_cur.(l_ocid) o_cur.(l_onext) (Z.to_nat o_cur.(ko_num_occ))
                                 (z_nth o_cur.(l_ohead) (CdclModel.model_lit_index l) (-1)))) /\
              ((forall c : Z, 0 <= c < NC ->
                  z_nth db0.(l_cl_garb) c 1 = 0 ->
                  z_nth db0.(l_cl_red)  c 1 = 0 ->
                  NoDup (clause_of_db db0 c)) ->
               forall s : Z, 0 <= s < 2 * N ->
                 NoDup (occ_chain o_cur.(l_ocid) o_cur.(l_onext) (Z.to_nat o_cur.(ko_num_occ))
                                  (z_nth o_cur.(l_ohead) s (-1)))) |] **
           cid_p   |-> primR Tint 1$m (Vint cid) **
           s_p     |-> primR Tint 1$m (Vint (2 * N)) **
           m1_p    |-> primR Tint 1$m (Vint (-1)) **
           slots_p |-> primR Tint 1$m (Vint (2 * N)) **
           this    |-> structR kernel_cls 1$m **
           coreR this 1 c0 ** heurR this 1 kd0.(kd_heur) ** dbR this 1 db0 **
           watchR this 1 kd0.(kd_watch) ** occR this 1 o_cur ** extR this 1 kd0.(kd_ext) **
           PostQ)%I).
      iApply (wp_block_while_fuel tu _ _ _ _ _ I_cid (Z.to_nat NC)
                with "[Hcid Hs Hm1 Hslots Hst Hcore Hheur Hdb Hwatch Hext Hno Hpoh Hpoc Hpon Hppb Hpnb Hloh Hloc Hlon Hlpb Hlnb HQ]").
      + unfold I_cid.
        iDestruct 1 as (cid0 o_fin (Hc_eq & Hc_b & Howf_f & Haowf_f & Hsnd_f & Hcmp_f & Hnd_f))
          "(Hcid & Hs & Hm1 & Hslots & Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext & HQ)".
        replace cid0 with NC in * by lia; clear cid0 Hc_eq Hc_b.
        unfold dbR. iDestruct "Hdb" as "[Hnc Hdb_rest]".
        iStep (wp_cmp_local_field tu _ Blt "cid"%pstring kernel_cls "num_clauses"%pstring
                  cid_p this 1 1 1 NC NC false) with "Hcid Hnc Hst";
          [reflexivity | reflexivity |
           unfold int_bound, MAX_ARENA_CAP in *; lia |
           unfold int_bound, MAX_ARENA_CAP in *; lia |
           unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
        iIntros (ft_c Hft_c) "(Hcid & Hnc & Hst)". iSplitR; [done|].
        iApply wp_block_nil.
        iApply (Kdel_int_elim cid_p NC); [done|]. iFrame "Hcid".
        iApply (Kdel_int_elim s_p (2 * N)); [done|]. iFrame "Hs".
        iApply (Kdel_int_elim m1_p (-1)); [done|]. iFrame "Hm1".
        iApply (Kdel_int_elim slots_p (2 * N)); [done|]. iFrame "Hslots".
        iApply Kmeth_void_direct. iIntros (rp) "Hrp".
        set (kd' := {| kd_core := c0; kd_heur := kd0.(kd_heur); kd_db := db0;
                       kd_watch := kd0.(kd_watch); kd_occ := o_fin; kd_ext := kd0.(kd_ext) |}).
        assert (Hinv' : KernelInv F_orig kd').
        { constructor; simpl;
            [exact Hcwf0 | exact (kinv_heur F_orig kd0 Hinv0) | exact Hdbwf0 |
             exact (kinv_watch F_orig kd0 Hinv0) | exact Howf_f |
             exact (kinv_ext F_orig kd0 Hinv0) |
             destruct (kinv_sem F_orig kd0 Hinv0) as [Hku Hka];
             constructor; [exact Hku | exact Hka]]. }
        assert (Hsnd_post : ib_OccChainSound N db0 o_fin).
        { intros l c Hvl Hin.
          destruct (Hsnd_f l c Hvl Hin) as [Hc_rng [Hg0 [Hr0 Hin_cl]]].
          refine (conj Hc_rng (fun _ => conj Hr0 Hin_cl)). }
        assert (Hcmp_post : o_fin.(ko_num_occ) < LCAP -> OccComplete kd').
        { intros Hlt l c Hvl Hc_rng Hg0 Hr0 Hin_cl.
          exact (Hcmp_f Hlt l c Hvl Hc_rng Hg0 Hr0 Hin_cl). }
        iApply ("HQ" $! rp o_fin with "[%] [Hst Hcore Hheur Hnc Hdb_rest Hwatch Hocc Hext] Hrp").
        * refine (conj Haowf_f (conj Hsnd_post (conj Hcmp_post Hnd_f))).
        * unfold kernel_stateR, kernel_rawR, dbR; simpl; iFrame; iPureIntro; exact Hinv'.
      + intros rem_c'. unfold I_cid.
        iDestruct 1 as (cid o_cur (Hc_eq & Hc_b & Howf_c & Haowf_c & Hsnd_c & Hcmp_c & Hnd_c))
          "(Hcid & Hs & Hm1 & Hslots & Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext & HQ)".
        assert (Hcid_lt : 0 <= cid < NC) by lia.
        unfold dbR, int_arrR.
        iDestruct "Hdb" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
        iStep (wp_cmp_local_field tu _ Blt "cid"%pstring kernel_cls "num_clauses"%pstring
                  cid_p this 1 1 1 cid NC true) with "Hcid Hnc Hst";
          [reflexivity | reflexivity |
           unfold int_bound, MAX_ARENA_CAP in *; lia |
           unfold int_bound, MAX_ARENA_CAP in *; lia |
           unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
        iIntros (ft_c Hft_c) "(Hcid & Hnc & Hst)". iExists true. iSplitR; [done|].
        set (garb := z_nth db0.(l_cl_garb) cid 1).
        assert (Hlk_garb : db0.(l_cl_garb) !! Z.to_nat cid = Some garb)
          by (apply lookup_lt_z_nth; pose proof (dbwf_len_garb _ _ _ Hdbwf0); lia).
        assert (Hib_garb : int_bound garb)
          by (unfold garb; eapply Forall_z_nth; [exact (dbwf_ib_garb _ _ _ Hdbwf0) | pose proof (dbwf_len_garb _ _ _ Hdbwf0); lia]).
        iStep (wp_decl_int_arr tu _ "garb"%pstring kernel_cls "cl_garb"%pstring "cid"%pstring false)
          with "Hpgarb Hlgarb Hcid Hst";
          [discriminate | reflexivity | reflexivity | lia | exact Hlk_garb |].
        iIntros (garb_p) "Hpgarb Hlgarb Hcid Hst Hgarb".
        iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (garb = 0))
                  (garb_p |-> primR Tint 1$m (Vint garb))) with "Hgarb";
          [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_garb | exact int_bound_0 | reflexivity] |].
        iSplit; iIntros (Hg_cond) "Hgarb".
        * apply bool_decide_eq_true_1 in Hg_cond.
          set (red := z_nth db0.(l_cl_red) cid 1).
          assert (Hlk_red : db0.(l_cl_red) !! Z.to_nat cid = Some red)
            by (apply lookup_lt_z_nth; pose proof (dbwf_len_red _ _ _ Hdbwf0); lia).
          assert (Hib_red : int_bound red)
            by (unfold red; eapply Forall_z_nth; [exact (dbwf_ib_red _ _ _ Hdbwf0) | pose proof (dbwf_len_red _ _ _ Hdbwf0); lia]).
          iStep (wp_decl_int_arr tu _ "red"%pstring kernel_cls "cl_red"%pstring "cid"%pstring false)
            with "Hpred Hlred Hcid Hst";
            [discriminate | reflexivity | reflexivity | lia | exact Hlk_red |].
          iIntros (red_p) "Hpred Hlred Hcid Hst Hred".
          iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (red = 0))
                    (red_p |-> primR Tint 1$m (Vint red))) with "Hred";
            [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_red | exact int_bound_0 | reflexivity] |].
          iSplit; iIntros (Hr_cond) "Hred".
          -- apply bool_decide_eq_true_1 in Hr_cond.
             destruct (dbwf_active _ _ _ Hdbwf0 cid Hcid_lt Hg_cond)
               as [Hoff_ge [Hlen_b [Hend_b Hcl_v]]].
             set (off := z_nth db0.(l_cl_off) cid 0) in *.
             set (len := z_nth db0.(l_cl_len) cid 0) in *.
             set (cl  := clause_of_db db0 cid) in *.
             assert (Hlk_off : db0.(l_cl_off) !! Z.to_nat cid = Some off)
               by (apply lookup_lt_z_nth; pose proof (dbwf_len_off _ _ _ Hdbwf0); lia).
             assert (Hlk_len : db0.(l_cl_len) !! Z.to_nat cid = Some len)
               by (apply lookup_lt_z_nth; pose proof (dbwf_len_len _ _ _ Hdbwf0); lia).
             assert (Hcl_len : Z.of_nat (length cl) = len)
               by (unfold cl, clause_of_db; fold off len; rewrite (z_slice_length db0.(l_db_lits) off len Hoff_ge ltac:(lia) ltac:(pose proof (dbwf_len_lits _ _ _ Hdbwf0); lia)); lia).
             iStep (wp_decl_int_arr tu _ "off"%pstring kernel_cls "cl_off"%pstring "cid"%pstring false)
               with "Hpoff Hloff Hcid Hst";
               [discriminate | reflexivity | reflexivity | lia | exact Hlk_off |].
             iIntros (off_p) "Hpoff Hloff Hcid Hst Hoff".
             iStep (wp_decl_int_arr tu _ "len"%pstring kernel_cls "cl_len"%pstring "cid"%pstring false)
               with "Hplen Hllen Hcid Hst";
               [discriminate | reflexivity | reflexivity | lia | exact Hlk_len |].
             iIntros (len_p) "Hplen Hllen Hcid Hst Hlen".
             iApply (wp_decl_int_const tu); [exact int_bound_0|]. iIntros (k_p) "Hk".
             set (I_k := fun (rem_k : nat) =>
               (Exists (k : Z) (o_k : OccData),
                  [| k = len - Z.of_nat rem_k /\ 0 <= k <= len /\
                     OccWF N CCAP LCAP o_k /\
                     OccActiveWF N NC o_k /\
                     (forall l c : Z, CdclModel.valid_lit_n N l ->
                        In c (occ_chain o_k.(l_ocid) o_k.(l_onext) (Z.to_nat o_k.(ko_num_occ))
                                        (z_nth o_k.(l_ohead) (CdclModel.model_lit_index l) (-1))) ->
                        (0 <= c < cid /\
                         z_nth db0.(l_cl_garb) c 1 = 0 /\
                         z_nth db0.(l_cl_red)  c 1 = 0 /\
                         In l (clause_of_db db0 c)) \/
                        (c = cid /\ In l (take (Z.to_nat k) cl))) /\
                     (o_k.(ko_num_occ) < LCAP ->
                        o_cur.(ko_num_occ) < LCAP /\
                        (forall l c : Z, CdclModel.valid_lit_n N l ->
                           0 <= c < cid ->
                           z_nth db0.(l_cl_garb) c 1 = 0 ->
                           z_nth db0.(l_cl_red)  c 1 = 0 ->
                           In l (clause_of_db db0 c) ->
                           In c (occ_chain o_k.(l_ocid) o_k.(l_onext) (Z.to_nat o_k.(ko_num_occ))
                                           (z_nth o_k.(l_ohead) (CdclModel.model_lit_index l) (-1)))) /\
                        (forall l : Z, CdclModel.valid_lit_n N l ->
                           In l (take (Z.to_nat k) cl) ->
                           In cid (occ_chain o_k.(l_ocid) o_k.(l_onext) (Z.to_nat o_k.(ko_num_occ))
                                             (z_nth o_k.(l_ohead) (CdclModel.model_lit_index l) (-1))))) /\
                     ((forall c : Z, 0 <= c < NC ->
                         z_nth db0.(l_cl_garb) c 1 = 0 ->
                         z_nth db0.(l_cl_red)  c 1 = 0 ->
                         NoDup (clause_of_db db0 c)) ->
                      forall s : Z, 0 <= s < 2 * N ->
                        NoDup (occ_chain o_k.(l_ocid) o_k.(l_onext) (Z.to_nat o_k.(ko_num_occ))
                                         (z_nth o_k.(l_ohead) s (-1)))) |] **
                  k_p     |-> primR Tint 1$m (Vint k) **
                  len_p   |-> primR Tint 1$m (Vint len) **
                  off_p   |-> primR Tint 1$m (Vint off) **
                  red_p   |-> primR Tint 1$m (Vint red) **
                  garb_p  |-> primR Tint 1$m (Vint garb) **
                  cid_p   |-> primR Tint 1$m (Vint cid) **
                  s_p     |-> primR Tint 1$m (Vint (2 * N)) **
                  m1_p    |-> primR Tint 1$m (Vint (-1)) **
                  slots_p |-> primR Tint 1$m (Vint (2 * N)) **
                  this    |-> structR kernel_cls 1$m **
                  coreR this 1 c0 ** heurR this 1 kd0.(kd_heur) ** dbR this 1 db0 **
                  watchR this 1 kd0.(kd_watch) ** occR this 1 o_k ** extR this 1 kd0.(kd_ext) **
                  PostQ)%I).
             iApply (wp_block_while_fuel tu _ _ _ _ _ I_k (Z.to_nat len)
                       with "[Hk Hlen Hoff Hred Hgarb Hcid Hs Hm1 Hslots Hst Hcore Hheur Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch Hocc Hext HQ]").
             ++ unfold I_k.
                iDestruct 1 as (k0 o_k (Hk_eq & Hk_b & Howf_k & Haowf_k & Hsnd_k & Hcmp_k & Hnd_k))
                  "(Hk & Hlen & Hoff & Hred & Hgarb & Hcid & Hs & Hm1 & Hslots & Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext & HQ)".
                replace k0 with len in * by lia; clear k0 Hk_eq Hk_b.
                iStep (wp_cmp_locals tu _ Blt "k"%pstring "len"%pstring k_p len_p 1 1 len len false)
                  with "Hk Hlen";
                  [reflexivity | reflexivity |
                   unfold int_bound, MAX_KERNEL_VARS in *; lia |
                   unfold int_bound, MAX_KERNEL_VARS in *; lia |
                   unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
                iIntros (ft_k Hft_k) "[Hk Hlen]". iSplitR; [done|].
                iApply wp_block_nil.
                iApply (Kdel_int_elim k_p len); [done|]. iFrame "Hk".
                iApply (Kdel_int_elim len_p len); [done|]. iFrame "Hlen".
                iApply (Kdel_int_elim off_p off); [done|]. iFrame "Hoff".
                iApply Kseq_elim_normal. iApply wp_block_nil.
                iApply (Kdel_int_elim red_p red); [done|]. iFrame "Hred".
                iApply Kseq_elim_normal.
                iStep (wp_stmt_op_local_const tu _ "cid"%pstring Badd _ _ cid_p cid 1 (cid + 1))
                  with "Hcid";
                  [exact cadical_tu_cpp17 | reflexivity |
                   unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
                   unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
                iIntros "Hcid". iApply wp_block_nil.
                iApply (Kdel_int_elim garb_p garb); [done|]. iFrame "Hgarb".
                iApply Kloop_elim_normal. iNext.
                assert (Htake_full : take (Z.to_nat len) cl = cl) by (apply take_ge; lia).
                unfold I_cid; iExists (cid + 1), o_k; iFrame; iPureIntro.
                refine (conj ltac:(lia) (conj ltac:(lia) (conj Howf_k (conj Haowf_k (conj _ (conj _ Hnd_k)))))).
                ** intros l c Hvl Hin.
                   destruct (Hsnd_k l c Hvl Hin) as [(Hc_lt & Hg_c & Hr_c & Hin_c) | [-> Hin_tk]];
                     [refine (conj ltac:(lia) (conj Hg_c (conj Hr_c Hin_c))) |
                      rewrite Htake_full in Hin_tk; refine (conj ltac:(lia) (conj Hg_cond (conj Hr_cond Hin_tk)))].
                ** intros Hlt_cap l c Hvl Hc_lt Hg_c Hr_c Hin_c.
                   destruct (Hcmp_k Hlt_cap) as (_ & Hprev & Hcur).
                   destruct (Z.eq_dec c cid) as [-> | Hne];
                     [apply (Hcur l Hvl); rewrite Htake_full; exact Hin_c |
                      exact (Hprev l c Hvl ltac:(lia) Hg_c Hr_c Hin_c)].
             ++ intros rem_k'. unfold I_k.
                iDestruct 1 as (k o_k (Hk_eq & Hk_b & Howf_k & Haowf_k & Hsnd_k & Hcmp_k & Hnd_k))
                  "(Hk & Hlen & Hoff & Hred & Hgarb & Hcid & Hs & Hm1 & Hslots & Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext & HQ)".
                assert (Hk_lt : 0 <= k < len) by lia.
                iStep (wp_cmp_locals tu _ Blt "k"%pstring "len"%pstring k_p len_p 1 1 k len true)
                  with "Hk Hlen";
                  [reflexivity | reflexivity |
                   unfold int_bound, MAX_KERNEL_VARS in *; lia |
                   unfold int_bound, MAX_KERNEL_VARS in *; lia |
                   unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
                iIntros (ft_k Hft_k) "[Hk Hlen]". iExists true. iSplitR; [done|].
                pose proof (owf_cnt_bnd _ _ _ _ Howf_k) as Hok_cnt.
                unfold dbR, occR, int_arrR.
                iDestruct "Hdb" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
                iDestruct "Hocc" as "(Hno & Hpoh & Hpoc & Hpon & Hppb & Hpnb & Hloh & Hloc & Hlon & Hlpb & Hlnb)".
                iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (o_k.(ko_num_occ) < LCAP))
                          (this ,, _field (Field kernel_cls (field_name.Id "num_occ")) |-> primR Tint 1$m (Vint o_k.(ko_num_occ)) **
                           this |-> structR kernel_cls 1$m **
                           this ,, _field (Field kernel_cls (field_name.Id "lits_cap")) |-> primR Tint 1$m (Vint LCAP)))
                  with "Hno Hst Hlc";
                  [intros ?; apply wp_cmp_fields;
                     [reflexivity |
                      unfold int_bound, MAX_ARENA_CAP in *; lia |
                      unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity] |].
                iSplit; iIntros (Hno_lt) "(Hno & Hst & Hlc)".
                ** apply bool_decide_eq_true_1 in Hno_lt.
                   set (pos_idx := off + k).
                   set (lit := z_nth db0.(l_db_lits) pos_idx 0).
                   assert (Hlk_lit : db0.(l_db_lits) !! Z.to_nat pos_idx = Some lit)
                     by (apply lookup_lt_z_nth; pose proof (dbwf_len_lits _ _ _ Hdbwf0); unfold pos_idx; lia).
                   assert (Hlk_cl_k : cl !! Z.to_nat k = Some lit).
                   { unfold cl, clause_of_db, z_slice; fold off len.
                     rewrite lookup_take_lt; [|lia]. rewrite lookup_drop.
                     replace (Z.to_nat off + Z.to_nat k)%nat with (Z.to_nat pos_idx) by (unfold pos_idx; lia).
                     exact Hlk_lit. }
                   assert (Hv_lit : CdclModel.valid_lit_n N lit).
                   { rewrite List.Forall_forall in Hcl_v.
                     apply Hcl_v, In_iff_lookup; exists (Z.to_nat k); exact Hlk_cl_k. }
                   set (ls := CdclModel.model_lit_index lit).
                   pose proof (CdclModel.model_lit_index_bounds N lit Hv_lit) as Hls_b; fold ls in Hls_b.
                   set (oid := o_k.(ko_num_occ)) in *.
                   set (prev_h := z_nth o_k.(l_ohead) ls (-1)).
                   assert (Hlk_ph : o_k.(l_ohead) !! Z.to_nat ls = Some prev_h)
                     by (apply lookup_lt_z_nth; pose proof (owf_len_head _ _ _ _ Howf_k); lia).
                   assert (Hlk_oc : o_k.(l_ocid) !! Z.to_nat oid = Some (z_nth o_k.(l_ocid) oid 0))
                     by (apply lookup_lt_z_nth; pose proof (owf_len_cid _ _ _ _ Howf_k); lia).
                   assert (Hlk_on : o_k.(l_onext) !! Z.to_nat oid = Some (z_nth o_k.(l_onext) oid (-1)))
                     by (apply lookup_lt_z_nth; pose proof (owf_len_next _ _ _ _ Howf_k); lia).
                   destruct (ib_occ_push_node_spec N NC CCAP LCAP o_k ls cid
                               HN_b ltac:(lia) Hlc_b Howf_k Haowf_k Hno_lt Hls_b Hcid_lt)
                     as (Howf_k' & Haowf_k' & Hch_ls & Hch_oth).
                   set (o_k' := ib_occ_push_node o_k ls cid) in *.
                   iStep (wp_decl_int_op_vars tu _ "pos_idx"%pstring "off"%pstring "k"%pstring Badd _ _
                             off_p k_p 1 1 off k pos_idx) with "Hoff Hk";
                     [discriminate | discriminate | reflexivity | reflexivity |
                      unfold int_bound, MAX_ARENA_CAP in *; lia |
                      unfold int_bound, MAX_KERNEL_VARS in *; lia |
                      unfold pos_idx, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
                   iIntros (pidx_p) "Hoff Hk Hpidx".
                   iStep (wp_decl_int_arr tu _ "lit"%pstring kernel_cls "db_lits"%pstring "pos_idx"%pstring false)
                     with "Hplits Hllits Hpidx Hst";
                     [discriminate | reflexivity | reflexivity | unfold pos_idx; lia | exact Hlk_lit |].
                   iIntros (lit_p) "Hplits Hllits Hpidx Hst Hlit".
                   iStep (wp_decl_mcall1_local _ "ls"%pstring "lit"%pstring fn_lit_index m_lit_index _ _
                             this lit_p 1 1 lit ls emp (this |-> structR kernel_cls 1$m))
                     with "Hst Hlit";
                     [discriminate | reflexivity | reflexivity | exact m_lit_index_in_tu | reflexivity | done | |].
                   --- intros p1 Qm. iIntros "(Hst & Hp1 & _ & HQm)".
                       iApply (wp_m_lit_index this p1 1 lit with "[$Hp1 Hst HQm]");
                         [unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia|].
                       iIntros (rp) "Hp1 Hrp". iApply ("HQm" with "Hp1 Hst Hrp").
                   --- iSplitR; [done|]. iIntros (ls_p) "Hst Hlit Hls".
                       iStep (wp_decl_int_field tu _ "oid"%pstring kernel_cls "num_occ"%pstring _ _ this 1 1 oid)
                         with "Hno Hst"; [reflexivity|].
                       iIntros (oid_p) "Hno Hst Hoid".
                       iStep (wp_decl_int_arr tu _ "prev_head"%pstring kernel_cls "occ_head"%pstring "ls"%pstring false)
                         with "Hpoh Hloh Hls Hst";
                         [discriminate | reflexivity | reflexivity | lia | exact Hlk_ph |].
                       iIntros (ph_p) "Hpoh Hloh Hls Hst Hph".
                       iStep (wp_stmt_set_arr_vars tu _ kernel_cls "occ_cid"%pstring "oid"%pstring "cid"%pstring)
                         with "Hpoc Hloc Hst Hoid Hcid";
                         [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_oc |].
                       iIntros "Hpoc Hloc Hst Hoid Hcid".
                       iStep (wp_stmt_set_arr_vars tu _ kernel_cls "occ_next"%pstring "oid"%pstring "prev_head"%pstring)
                         with "Hpon Hlon Hst Hoid Hph";
                         [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_on |].
                       iIntros "Hpon Hlon Hst Hoid Hph".
                       iStep (wp_stmt_set_arr_vars tu _ kernel_cls "occ_head"%pstring "ls"%pstring "oid"%pstring)
                         with "Hpoh Hloh Hst Hls Hoid";
                         [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_ph |].
                       iIntros "Hpoh Hloh Hst Hls Hoid".
                       iStep (wp_stmt_set_field_var_const tu _ kernel_cls "num_occ"%pstring "oid"%pstring Badd _ _
                                 this oid_p 1 1 oid oid 1 (oid + 1))
                         with "Hno Hst Hoid";
                         [exact cadical_tu_cpp17 | reflexivity | reflexivity |
                          unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
                          unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
                       iIntros "Hno Hst Hoid". iApply wp_block_nil.
                       iApply (Kdel_int_elim ph_p prev_h); [done|]. iFrame "Hph".
                       iApply (Kdel_int_elim oid_p oid); [done|]. iFrame "Hoid".
                       iApply (Kdel_int_elim ls_p ls); [done|]. iFrame "Hls".
                       iApply (Kdel_int_elim lit_p lit); [done|]. iFrame "Hlit".
                       iApply (Kdel_int_elim pidx_p pos_idx); [done|]. iFrame "Hpidx".
                       iApply Kseq_elim_normal.
                       iStep (wp_stmt_op_local_const tu _ "k"%pstring Badd _ _ k_p k 1 (k + 1)) with "Hk";
                         [exact cadical_tu_cpp17 | reflexivity |
                          unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
                          unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
                       iIntros "Hk". iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
                       assert (Htake_step : take (Z.to_nat (k + 1)) cl = take (Z.to_nat k) cl ++ [lit]).
                       { replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) by lia.
                         exact (take_S_lookup_Z cl (Z.to_nat k) lit Hlk_cl_k). }
                       unfold I_k; iExists (k + 1), o_k'.
                       unfold o_k', ib_occ_push_node, dbR, occR, int_arrR; simpl; fold oid prev_h.
                       iFrame; iPureIntro.
                       refine (conj ltac:(lia) (conj ltac:(lia) (conj Howf_k' (conj Haowf_k' (conj _ (conj _ _)))))).
                       +++ intros l c Hvl Hin.
                           pose proof (CdclModel.model_lit_index_bounds N l Hvl) as Hml_b.
                           destruct (Z.eq_dec (CdclModel.model_lit_index l) ls) as [Heq_ls | Hne_ls].
                           *** pose proof (CdclModel.model_lit_index_inj l lit (proj1 Hvl) (proj1 Hv_lit) Heq_ls) as ->.
                               fold ls in Hin. rewrite Hch_ls in Hin.
                               destruct Hin as [<- | Hin_old].
                               ---- right; split; [reflexivity | rewrite Htake_step; apply in_or_app; right; left; reflexivity].
                               ---- destruct (Hsnd_k lit c Hv_lit Hin_old) as [Hold | [-> Hin_tk]];
                                      [left; exact Hold | right; split; [reflexivity | rewrite Htake_step; apply in_or_app; left; exact Hin_tk]].
                           *** rewrite (Hch_oth _ Hml_b Hne_ls) in Hin.
                               destruct (Hsnd_k l c Hvl Hin) as [Hold | [-> Hin_tk]];
                                 [left; exact Hold | right; split; [reflexivity | rewrite Htake_step; apply in_or_app; left; exact Hin_tk]].
                       +++ intros Hlt_next.
                           destruct (Hcmp_k Hno_lt) as (Ho0_lt & Hprev & Hcur).
                           refine (conj Ho0_lt (conj _ _)).
                           *** intros l c Hvl Hc_lt Hg_c Hr_c Hin_c.
                               pose proof (CdclModel.model_lit_index_bounds N l Hvl) as Hml_b.
                               destruct (Z.eq_dec (CdclModel.model_lit_index l) ls) as [Heq_ls | Hne_ls];
                                 [rewrite Heq_ls Hch_ls; right; rewrite -Heq_ls; exact (Hprev l c Hvl Hc_lt Hg_c Hr_c Hin_c) |
                                  rewrite (Hch_oth _ Hml_b Hne_ls); exact (Hprev l c Hvl Hc_lt Hg_c Hr_c Hin_c)].
                           *** intros l Hvl Hin_tk1.
                               rewrite Htake_step in Hin_tk1.
                               apply in_app_or in Hin_tk1 as [Hin_tk | [<- | []]].
                               ---- pose proof (CdclModel.model_lit_index_bounds N l Hvl) as Hml_b.
                                    destruct (Z.eq_dec (CdclModel.model_lit_index l) ls) as [Heq_ls | Hne_ls];
                                      [rewrite Heq_ls Hch_ls; right; rewrite -Heq_ls; exact (Hcur l Hvl Hin_tk) |
                                       rewrite (Hch_oth _ Hml_b Hne_ls); exact (Hcur l Hvl Hin_tk)].
                               ---- fold ls; rewrite Hch_ls; left; reflexivity.
                       +++ intros Hnd_all s Hs.
                           destruct (Z.eq_dec s ls) as [-> | Hne_ls].
                           *** rewrite Hch_ls.
                               constructor; [|exact (Hnd_k Hnd_all ls Hls_b)].
                               intros Hcid_in.
                               destruct (Hsnd_k lit cid Hv_lit Hcid_in) as [[Hc_lt _] | [_ Hin_tk]]; [lia|].
                               pose proof (Hnd_all cid Hcid_lt Hg_cond Hr_cond) as Hnd_cl; fold cl in Hnd_cl.
                               assert (Hcl_split : cl = take (Z.to_nat k) cl ++ lit :: drop (S (Z.to_nat k)) cl).
                               { pose proof (take_drop (Z.to_nat k) cl) as Htd.
                                 rewrite (drop_S cl lit (Z.to_nat k) Hlk_cl_k) in Htd.
                                 symmetry; exact Htd. }
                               rewrite Hcl_split in Hnd_cl.
                               apply NoDup_remove_2 in Hnd_cl.
                               apply Hnd_cl, in_or_app; left; exact Hin_tk.
                           *** rewrite (Hch_oth s Hs Hne_ls); exact (Hnd_k Hnd_all s Hs).
                ** apply bool_decide_eq_false_1 in Hno_lt.
                   iStep (wp_stmt_op_local_const tu _ "k"%pstring Badd _ _ k_p k 1 (k + 1)) with "Hk";
                     [exact cadical_tu_cpp17 | reflexivity |
                      unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
                      unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
                   iIntros "Hk". iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
                   unfold I_k, dbR, occR, int_arrR; iExists (k + 1), o_k; iFrame; iPureIntro.
                   refine (conj ltac:(lia) (conj ltac:(lia) (conj Howf_k (conj Haowf_k (conj _ (conj _ Hnd_k)))))).
                   --- intros l c Hvl Hin.
                       destruct (Hsnd_k l c Hvl Hin) as [Hold | [-> Hin_tk]]; [left; exact Hold|].
                       right; split; [reflexivity|].
                       replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) by lia.
                       destruct (cl !! Z.to_nat k) as [x|] eqn:Hx;
                         [rewrite (take_S_lookup_Z cl (Z.to_nat k) x Hx); apply in_or_app; left; exact Hin_tk |
                          pose proof (lookup_ge_None_1 _ _ Hx); lia].
                   --- intros Hbad; lia.
             ++ unfold I_k, dbR, int_arrR; iExists 0, o_cur; iFrame; iPureIntro.
                refine (conj ltac:(lia) (conj ltac:(lia) (conj Howf_c (conj Haowf_c (conj _ (conj _ Hnd_c)))))).
                ** intros l c Hvl Hin; left; exact (Hsnd_c l c Hvl Hin).
                ** intros Hlt_cap; refine (conj Hlt_cap (conj (Hcmp_c Hlt_cap) _)).
                   intros l _ Hin_nil; inversion Hin_nil.
          -- apply bool_decide_eq_false_1 in Hr_cond.
             iApply wp_block_nil.
             iApply (Kdel_int_elim red_p red); [done|]. iFrame "Hred".
             iApply Kseq_elim_normal.
             iStep (wp_stmt_op_local_const tu _ "cid"%pstring Badd _ _ cid_p cid 1 (cid + 1)) with "Hcid";
               [exact cadical_tu_cpp17 | reflexivity |
                unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
                unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
             iIntros "Hcid". iApply wp_block_nil.
             iApply (Kdel_int_elim garb_p garb); [done|]. iFrame "Hgarb".
             iApply Kloop_elim_normal. iNext.
             unfold I_cid, dbR, int_arrR; iExists (cid + 1), o_cur; iFrame; iPureIntro.
             refine (conj ltac:(lia) (conj ltac:(lia) (conj Howf_c (conj Haowf_c (conj _ (conj _ Hnd_c)))))).
             ++ intros l c Hvl Hin; destruct (Hsnd_c l c Hvl Hin) as (H1 & H2 & H3 & H4);
                  refine (conj ltac:(lia) (conj H2 (conj H3 H4))).
             ++ intros Hlt l c Hvl Hc_lt Hg_c Hr_c Hin_c.
                destruct (Z.eq_dec c cid) as [-> | Hne];
                  [unfold red in Hr_cond; congruence | exact (Hcmp_c Hlt l c Hvl ltac:(lia) Hg_c Hr_c Hin_c)].
        * apply bool_decide_eq_false_1 in Hg_cond.
          iStep (wp_stmt_op_local_const tu _ "cid"%pstring Badd _ _ cid_p cid 1 (cid + 1)) with "Hcid";
            [exact cadical_tu_cpp17 | reflexivity |
             unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
             unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
          iIntros "Hcid". iApply wp_block_nil.
          iApply (Kdel_int_elim garb_p garb); [done|]. iFrame "Hgarb".
          iApply Kloop_elim_normal. iNext.
          unfold I_cid, dbR, int_arrR; iExists (cid + 1), o_cur; iFrame; iPureIntro.
          refine (conj ltac:(lia) (conj ltac:(lia) (conj Howf_c (conj Haowf_c (conj _ (conj _ Hnd_c)))))).
          -- intros l c Hvl Hin; destruct (Hsnd_c l c Hvl Hin) as (H1 & H2 & H3 & H4);
               refine (conj ltac:(lia) (conj H2 (conj H3 H4))).
          -- intros Hlt l c Hvl Hc_lt Hg_c Hr_c Hin_c.
             destruct (Z.eq_dec c cid) as [-> | Hne];
               [unfold garb in Hg_cond; congruence | exact (Hcmp_c Hlt l c Hvl ltac:(lia) Hg_c Hr_c Hin_c)].
      + unfold I_cid, occR, o_init, int_arrR; simpl; iExists 0, o_init; iFrame; iPureIntro.
        refine (conj ltac:(lia) (conj ltac:(lia) (conj Howf_init (conj Haowf_init (conj _ (conj _ _)))))).
        * intros l c _ Hin; cbn [occ_chain] in Hin; inversion Hin.
        * intros _ l c _ Hc_lt; lia.
        * intros _ s _; cbn [occ_chain]; constructor.
    - intros rem_s'. unfold I_s.
      iDestruct 1 as (s oh_cur (Hs_eq & Hs_b & Hloh_c & Hib_c & Hall_c))
        "(Hs & Hm1 & Hslots & Hst & Hcore & Hheur & Hdb & Hwatch & Hext & Hno & Hpoh & Hpoc & Hpon & Hppb & Hpnb & Hloh & Hloc & Hlon & Hlpb & Hlnb & HQ)".
      assert (Hs_lt : 0 <= s < 2 * N) by lia.
      iStep (wp_cmp_locals tu _ Blt "s"%pstring "slots"%pstring s_p slots_p 1 1 s (2 * N) true)
        with "Hs Hslots";
        [reflexivity | reflexivity |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
      iIntros (ft_s Hft_s) "[Hs Hslots]". iExists true. iSplitR; [done|].
      assert (Hlk_s : oh_cur !! Z.to_nat s = Some (z_nth oh_cur s (-1))) by (apply lookup_lt_z_nth; lia).
      iStep (wp_stmt_set_arr_vars tu _ kernel_cls "occ_head"%pstring "s"%pstring "neg_one"%pstring)
        with "Hpoh Hloh Hst Hs Hm1";
        [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_s |].
      iIntros "Hpoh Hloh Hst Hs Hm1".
      iStep (wp_stmt_op_local_const tu _ "s"%pstring Badd _ _ s_p s 1 (s + 1)) with "Hs";
        [exact cadical_tu_cpp17 | reflexivity |
         unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
         unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
      iIntros "Hs". iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
      unfold I_s; iExists (s + 1), (<[Z.to_nat s := -1]> oh_cur); iFrame; iPureIntro.
      split; [lia | split; [lia | split; [rewrite length_insert; exact Hloh_c |
        split; [apply Forall_insert_Z; [exact Hib_c | exact int_bound_m1] |]]]].
      intros j Hj; destruct (Z.eq_dec j s) as [-> | Hne];
        [apply z_nth_insert_eq; lia | rewrite z_nth_insert_ne; [exact (Hall_c j ltac:(lia)) | lia..]].
    - unfold I_s, coreR; iExists 0, o0.(l_ohead); iFrame; iPureIntro.
      refine (conj ltac:(lia) (conj ltac:(lia) (conj Hloh0 (conj (owf_ib_head _ _ _ _ Howf0) (fun j Hj => ltac:(lia)))))).
  Qed.

  Theorem wp_m_build_irred_occ (this : ptr) (F_orig : SatModel.cnf) (kd0 : KernelData)
      (Q : ptr -> epred) :
    kernel_stateR this 1 F_orig kd0 **
    (Forall (rp : ptr) (o' : OccData),
       let kd' := {| kd_core := kd0.(kd_core); kd_heur := kd0.(kd_heur); kd_db := kd0.(kd_db);
                     kd_watch := kd0.(kd_watch); kd_occ := o'; kd_ext := kd0.(kd_ext) |} in
       [| OccActiveWF kd0.(kd_core).(kc_max_var) kd0.(kd_db).(kdb_num_clauses) o' /\
          (o'.(ko_num_occ) < kd0.(kd_db).(kdb_lits_cap) -> OccComplete kd') /\
          ((forall cid : Z, 0 <= cid < kd0.(kd_db).(kdb_num_clauses) ->
              z_nth kd0.(kd_db).(l_cl_garb) cid 1 = 0 ->
              z_nth kd0.(kd_db).(l_cl_red)  cid 1 = 0 ->
              NoDup (clause_of_db kd0.(kd_db) cid)) ->
           forall s : Z, 0 <= s < 2 * kd0.(kd_core).(kc_max_var) ->
             NoDup (occ_chain o'.(l_ocid) o'.(l_onext) (Z.to_nat o'.(ko_num_occ))
                              (z_nth o'.(l_ohead) s (-1)))) |] -*
       kernel_stateR this 1 F_orig kd' -*
       rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method cadical_core_cpp.source m_build_irred_occ [this] Q.
  Proof.
    iIntros "[Hst HQ]".
    iApply (wp_m_build_irred_occ_ext this F_orig kd0 with "[$Hst HQ]").
    iIntros (rp o' (Haowf & _ & Hcmp & Hnd)) "Hst' Hrp".
    iApply ("HQ" $! rp o' (conj Haowf (conj Hcmp Hnd)) with "Hst' Hrp").
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** *** 3.1b Internal `wp_m_propagate_db_pres`: `propagate()` with          *)
  (**          `ib_DbClausePerm` (needed by `wp_m_simplify_root_clauses`)     *)
  (* ------------------------------------------------------------------------ *)

  Local Lemma ib_prop_scan_loop (ρ : region) (bnd_nm : ident)
      (ss : list Stmt) (K : Kpred)
      (this k_p fk_p off_p bnd_p : ptr)
      (N NC off len k0 bnd_z : Z) (elim_fn : SatModel.var -> bool)
      (c_cur : CoreData) (db_cur : DbData) :
    _this ρ = this ->
    _local ρ "k"%pstring = k_p ->
    _local ρ "found_k"%pstring = fk_p ->
    _local ρ "off"%pstring = off_p ->
    _local ρ bnd_nm = bnd_p ->
    "kp"%pstring <> bnd_nm -> "lk"%pstring <> bnd_nm -> "vk"%pstring <> bnd_nm ->
    "k"%pstring <> bnd_nm -> "found_k"%pstring <> bnd_nm ->
    CoreWF NC c_cur -> c_cur.(kc_max_var) = N ->
    DbWF N elim_fn db_cur -> db_cur.(kdb_num_clauses) = NC ->
    0 <= off -> 2 <= len <= N + 1 -> off + len <= db_cur.(kdb_num_lits) ->
    List.Forall (fun l => CdclModel.valid_lit_n N l /\ elim_fn (SatModel.lit_var l) = false)
                (z_slice db_cur.(l_db_lits) off len) ->
    2 <= k0 <= bnd_z -> bnd_z <= len ->
    k_p   |-> primR Tint 1$m (Vint k0) **
    fk_p  |-> primR Tint 1$m (Vint (-1)) **
    off_p |-> primR Tint 1$m (Vint off) **
    bnd_p |-> primR Tint 1$m (Vint bnd_z) **
    this  |-> structR kernel_cls 1$m **
    coreR this 1 c_cur **
    dbR   this 1 db_cur **
    (Forall (k_fin fk_fin : Z),
       [| int_bound k_fin /\
          ((fk_fin = -1 /\ forall j : Z, k0 <= j < bnd_z ->
              assign_of_core c_cur (z_nth db_cur.(l_db_lits) (off + j) 0) = -1) \/
           (k0 <= fk_fin < bnd_z /\ k_fin = bnd_z)) |] -*
       k_p   |-> primR Tint 1$m (Vint k_fin) -*
       fk_p  |-> primR Tint 1$m (Vint fk_fin) -*
       off_p |-> primR Tint 1$m (Vint off) -*
       bnd_p |-> primR Tint 1$m (Vint bnd_z) -*
       this  |-> structR kernel_cls 1$m -*
       coreR this 1 c_cur -*
       dbR   this 1 db_cur -*
       wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Swhile None (Ebinop Blt (Ecast Cl2r (Evar "k"%pstring Tint)) (Ecast Cl2r (Evar bnd_nm Tint)) Tbool)
             (Sseq [Sdecl [Dvar "kp"%pstring Tint (Some (Ebinop Badd (Ecast Cl2r (Evar "off"%pstring Tint)) (Ecast Cl2r (Evar "k"%pstring Tint)) Tint))];
                    Sdecl [Dvar "lk"%pstring Tint (Some (Ecast Cl2r (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "db_lits") false (Tptr Tint))) (Ecast Cl2r (Evar "kp"%pstring Tint)) Tint)))];
                    Sdecl [Dvar "vk"%pstring Tint (Some (Emember_call true (inl (fn_val, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint]))) (Ethis (Tptr (Tnamed kernel_cls))) [Ecast Cl2r (Evar "lk"%pstring Tint)]))];
                    Sif None None (Ebinop Bge (Ecast Cl2r (Evar "vk"%pstring Tint)) (Eint 0 Tint) Tbool)
                      (Sseq [Sexpr (Eassign (Evar "found_k"%pstring Tint) (Ecast Cl2r (Evar "k"%pstring Tint)) Tint);
                             Sexpr (Eassign (Evar "k"%pstring Tint) (Ecast Cl2r (Evar bnd_nm Tint)) Tint)])
                      (Sseq [Sexpr (Eassign (Evar "k"%pstring Tint) (Ebinop Badd (Ecast Cl2r (Evar "k"%pstring Tint)) (Eint 1 Tint) Tint) Tint)])]) :: ss) K.
  Proof.
    intros Hth Hlk Hlfk Hloff Hlbnd Hne_kp Hne_lk Hne_vk Hne_k Hne_fk
           Hcwf Hmv Hdbwf Hnc Hoff Hlen Hend Hcl_v Hk0 Hbnd.
    pose proof (cwf_vars_bnd _ _ Hcwf); pose proof (dbwf_lcnt_bnd _ _ _ Hdbwf);
    pose proof (dbwf_lcap_bnd _ _ _ Hdbwf); pose proof (dbwf_len_lits _ _ _ Hdbwf).
    iIntros "(Hk & Hfk & Hoff & Hbnd & Hst & Hcore & Hdb & Hnext)".
    set (I_sc := fun (rk : nat) =>
      (Exists (k fk : Z),
         [| k0 <= k <= bnd_z /\
            (rk = 0%nat -> k = bnd_z) /\
            bnd_z - k <= Z.of_nat rk /\
            ((fk = -1 /\ forall j : Z, k0 <= j < k ->
                assign_of_core c_cur (z_nth db_cur.(l_db_lits) (off + j) 0) = -1) \/
             (k0 <= fk < bnd_z /\ k = bnd_z)) |] **
         k_p   |-> primR Tint 1$m (Vint k) **
         fk_p  |-> primR Tint 1$m (Vint fk) **
         off_p |-> primR Tint 1$m (Vint off) **
         bnd_p |-> primR Tint 1$m (Vint bnd_z) **
         this  |-> structR kernel_cls 1$m **
         coreR this 1 c_cur **
         dbR   this 1 db_cur **
         (Forall (k_fin fk_fin : Z),
            [| int_bound k_fin /\
               ((fk_fin = -1 /\ forall j : Z, k0 <= j < bnd_z ->
                   assign_of_core c_cur (z_nth db_cur.(l_db_lits) (off + j) 0) = -1) \/
                (k0 <= fk_fin < bnd_z /\ k_fin = bnd_z)) |] -*
            k_p |-> primR Tint 1$m (Vint k_fin) -*
            fk_p |-> primR Tint 1$m (Vint fk_fin) -*
            off_p |-> primR Tint 1$m (Vint off) -*
            bnd_p |-> primR Tint 1$m (Vint bnd_z) -*
            this |-> structR kernel_cls 1$m -*
            coreR this 1 c_cur -*
            dbR this 1 db_cur -* wp_block tu ρ ss K))%I).
    iApply (wp_block_while_fuel tu _ _ _ _ _ I_sc (Z.to_nat (bnd_z - k0))
              with "[Hk Hfk Hoff Hbnd Hst Hcore Hdb Hnext]").
    - unfold I_sc.
      iDestruct 1 as (k fk (Hk_b & Hk0_eq & _ & Hfk_c)) "(Hk & Hfk & Hoff & Hbnd & Hst & Hcore & Hdb & Hnext)".
      pose proof (Hk0_eq eq_refl) as ->.
      iStep (wp_cmp_locals tu _ Blt "k"%pstring bnd_nm k_p bnd_p 1 1 bnd_z bnd_z false) with "Hk Hbnd";
        [exact Hlk | exact Hlbnd |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
      iIntros (ft Hft) "[Hk Hbnd]". iSplitR; [done|].
      iApply ("Hnext" $! bnd_z fk with "[%] Hk Hfk Hoff Hbnd Hst Hcore Hdb").
      split; [unfold int_bound, MAX_KERNEL_VARS in *; lia | exact Hfk_c].
    - intros rk'. unfold I_sc.
      iDestruct 1 as (k fk (Hk_b & _ & Hk_rem & Hfk_c)) "(Hk & Hfk & Hoff & Hbnd & Hst & Hcore & Hdb & Hnext)".
      iStep (wp_cmp_locals tu _ Blt "k"%pstring bnd_nm k_p bnd_p 1 1 k bnd_z (bool_decide (k < bnd_z)))
        with "Hk Hbnd";
        [exact Hlk | exact Hlbnd |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
      iIntros (ft Hft) "[Hk Hbnd]".
      destruct (bool_decide (k < bnd_z)) eqn:Hk_lt.
      + apply bool_decide_eq_true_1 in Hk_lt.
        destruct Hfk_c as [[-> Hall] | [_ Hkeq]]; [|lia].
        iExists true. iSplitR; [done|].
        set (kp := off + k).
        set (lk := z_nth db_cur.(l_db_lits) kp 0).
        assert (Hlk_kp : db_cur.(l_db_lits) !! Z.to_nat kp = Some lk) by (apply lookup_lt_z_nth; unfold kp; lia).
        assert (Hv_lk : CdclModel.valid_lit_n N lk).
        { rewrite List.Forall_forall in Hcl_v;
          exact (proj1 (Hcl_v lk (lookup_in_z_slice db_cur.(l_db_lits) off len k lk Hoff ltac:(lia) Hlk_kp))). }
        set (vk := assign_of_core c_cur lk).
        pose proof (proj1 (cwf_vals_sym _ _ Hcwf lk ltac:(rewrite Hmv; exact Hv_lk))) as Hvk_tri; fold vk in Hvk_tri.
        unfold dbR, int_arrR.
        iDestruct "Hdb" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
        iStep (wp_decl_int_op_vars tu _ "kp"%pstring "off"%pstring "k"%pstring Badd _ _
                  off_p k_p 1 1 off k kp) with "Hoff Hk";
          [discriminate | discriminate | exact Hloff | exact Hlk |
           unfold int_bound, MAX_ARENA_CAP in *; lia |
           unfold int_bound, MAX_KERNEL_VARS in *; lia |
           unfold kp, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
        iIntros (kp_p) "Hoff Hk Hkp".
        iStep (wp_decl_int_arr tu _ "lk"%pstring kernel_cls "db_lits"%pstring "kp"%pstring false)
          with "Hplits Hllits Hkp Hst";
          [discriminate | exact Hth | reflexivity | unfold kp; lia | exact Hlk_kp |].
        iIntros (lk_p) "Hplits Hllits Hkp Hst Hlk".
        iStep (wp_decl_mcall1_local _ "vk"%pstring "lk"%pstring fn_val m_val _ _
                  this lk_p 1 1 lk vk
                  (coreR this 1 c_cur) (this |-> structR kernel_cls 1$m ** coreR this 1 c_cur))
          with "Hst Hlk Hcore";
          [discriminate | exact Hth | reflexivity | exact m_val_in_tu | reflexivity | done | |].
        * intros p1 Qm. iIntros "(Hst & Hp1 & Hcore & HQm)".
          iApply (wp_m_val this p1 1 1 1 NC lk c_cur with "[$Hst $Hcore $Hp1 HQm]");
            [exact Hcwf | rewrite Hmv; exact Hv_lk |].
          iIntros (rp) "Hst Hcore Hp1 Hrp". iApply ("HQm" with "Hp1 [$Hst $Hcore] Hrp").
        * iIntros (vk_p) "[Hst Hcore] Hlk Hvk".
          assert (Hlfk' : _local (Rbind "vk"%pstring vk_p (Rbind "lk"%pstring lk_p (Rbind "kp"%pstring kp_p ρ))) "found_k"%pstring = fk_p)
            by (unfold _local in *; cbn [get_location]; repeat (case_decide; [congruence|]); exact Hlfk).
          assert (Hlk' : _local (Rbind "vk"%pstring vk_p (Rbind "lk"%pstring lk_p (Rbind "kp"%pstring kp_p ρ))) "k"%pstring = k_p)
            by (unfold _local in *; cbn [get_location]; repeat (case_decide; [congruence|]); exact Hlk).
          assert (Hlbnd' : _local (Rbind "vk"%pstring vk_p (Rbind "lk"%pstring lk_p (Rbind "kp"%pstring kp_p ρ))) bnd_nm = bnd_p)
            by (unfold _local in *; cbn [get_location]; repeat (case_decide; [congruence|]); exact Hlbnd).
          iStep (wp_block_if_seq_r tu _ _ _ _ _ _ (bool_decide (vk >= 0))
                    (vk_p |-> primR Tint 1$m (Vint vk))) with "Hvk";
            [intros ?; apply wp_cmp_local_const;
               [reflexivity | destruct Hvk_tri as [-> | [-> | ->]]; unfold int_bound; lia | exact int_bound_0 | reflexivity] |].
          iSplit; iIntros (Hvk_ge) "Hvk".
          -- iStep (wp_stmt_set_local_var tu _ "found_k"%pstring "k"%pstring _ _ fk_p k_p 1 (-1) k)
               with "Hfk Hk"; [exact cadical_tu_cpp17 | exact Hlfk' | exact Hlk' |].
             iIntros "Hfk Hk".
             iStep (wp_stmt_set_local_var tu _ "k"%pstring bnd_nm [] _ k_p bnd_p 1 k bnd_z)
               with "Hk Hbnd"; [exact cadical_tu_cpp17 | exact Hlk' | exact Hlbnd' |].
             iIntros "Hk Hbnd". iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
             iApply (Kdel_int_elim vk_p vk); [done|]. iFrame "Hvk".
             iApply (Kdel_int_elim lk_p lk); [done|]. iFrame "Hlk".
             iApply (Kdel_int_elim kp_p kp); [done|]. iFrame "Hkp".
             iApply Kloop_elim_normal. iNext.
             unfold I_sc, dbR, int_arrR; iExists bnd_z, k; iFrame; iPureIntro; lia.
          -- apply bool_decide_eq_false_1 in Hvk_ge.
             assert (Hvk_m1 : assign_of_core c_cur lk = -1)
               by (unfold vk in Hvk_ge; destruct Hvk_tri as [He | [He | He]]; lia).
             iStep (wp_stmt_op_local_const tu _ "k"%pstring Badd [] _ k_p k 1 (k + 1)) with "Hk";
               [exact cadical_tu_cpp17 | exact Hlk' |
                unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
                unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
             iIntros "Hk". iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
             iApply (Kdel_int_elim vk_p vk); [done|]. iFrame "Hvk".
             iApply (Kdel_int_elim lk_p lk); [done|]. iFrame "Hlk".
             iApply (Kdel_int_elim kp_p kp); [done|]. iFrame "Hkp".
             iApply Kloop_elim_normal. iNext.
             unfold I_sc, dbR, int_arrR; iExists (k + 1), (-1); iFrame; iPureIntro.
             refine (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia) (or_introl (conj eq_refl _))))).
             intros j Hj; destruct (Z.eq_dec j k) as [-> | Hne]; [exact Hvk_m1 | exact (Hall j ltac:(lia))].
      + apply bool_decide_eq_false_1 in Hk_lt.
        assert (Hkeq : k = bnd_z) by lia; subst k.
        iExists false. iSplitR; [done|].
        iApply ("Hnext" $! bnd_z fk with "[%] Hk Hfk Hoff Hbnd Hst Hcore Hdb").
        split; [unfold int_bound, MAX_KERNEL_VARS in *; lia | exact Hfk_c].
    - unfold I_sc; iExists k0, (-1); iFrame; iPureIntro.
      refine (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia) (or_introl (conj eq_refl (fun j Hj => ltac:(lia))))))).
  Qed.

  Local Lemma ib_prop_rem_relink (ρ : region) (ss : list Stmt) (K : Kpred)
      (this rem_p g2_p fs_p : ptr) (N NC false_s nwid : Z) (w0 : WatchData) :
    _this ρ = this ->
    _local ρ "rem"%pstring = rem_p ->
    _local ρ "g2"%pstring = g2_p ->
    _local ρ "false_s"%pstring = fs_p ->
    0 <= N <= MAX_KERNEL_VARS ->
    0 <= false_s < 2 * N ->
    WatchWF N NC w0 ->
    -1 <= nwid < w0.(kw_num_watches) ->
    rem_p |-> primR Tint 1$m (Vint nwid) **
    g2_p  |-> primR Tint 1$m (Vint w0.(kw_num_watches)) **
    fs_p  |-> primR Tint 1$m (Vint false_s) **
    this  |-> structR kernel_cls 1$m **
    watchR this 1 w0 **
    (Forall (w_r : WatchData) (rem_f g2_f : Z),
       [| WatchWF N NC w_r |] -*
       rem_p |-> primR Tint 1$m (Vint rem_f) -*
       g2_p  |-> primR Tint 1$m (Vint g2_f) -*
       fs_p  |-> primR Tint 1$m (Vint false_s) -*
       this  |-> structR kernel_cls 1$m -*
       watchR this 1 w_r -*
       wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Swhile None (Ebinop Bge (Ecast Cl2r (Evar "rem"%pstring Tint)) (Eint 0 Tint) Tbool)
             (Sseq [Sif None None (Ebinop Ble (Ecast Cl2r (Evar "g2"%pstring Tint)) (Eint 0 Tint) Tbool)
                      (Sseq [Sexpr (Eassign (Evar "rem"%pstring Tint) (Eunop Uminus (Eint 1 Tint) Tint) Tint)])
                      (Sseq [Sexpr (Eassign (Evar "g2"%pstring Tint) (Ebinop Bsub (Ecast Cl2r (Evar "g2"%pstring Tint)) (Eint 1 Tint) Tint) Tint);
                             Sdecl [Dvar "nrem"%pstring Tint (Some (Ecast Cl2r (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "watch_next") false (Tptr Tint))) (Ecast Cl2r (Evar "rem"%pstring Tint)) Tint)))];
                             Sdecl [Dvar "h2"%pstring Tint (Some (Ecast Cl2r (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "watch_head") false (Tptr Tint))) (Ecast Cl2r (Evar "false_s"%pstring Tint)) Tint)))];
                             Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "watch_next") false (Tptr Tint))) (Ecast Cl2r (Evar "rem"%pstring Tint)) Tint) (Ecast Cl2r (Evar "h2"%pstring Tint)) Tint);
                             Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "watch_head") false (Tptr Tint))) (Ecast Cl2r (Evar "false_s"%pstring Tint)) Tint) (Ecast Cl2r (Evar "rem"%pstring Tint)) Tint);
                             Sexpr (Eassign (Evar "rem"%pstring Tint) (Ecast Cl2r (Evar "nrem"%pstring Tint)) Tint)])]) :: ss) K.
  Proof.
    intros Hth Hlrem Hlg2 Hlfs HN Hfs Hwwf0 Hnwid.
    set (NW := w0.(kw_num_watches)).
    pose proof (wwf_cnt_bnd _ _ _ Hwwf0); pose proof (wwf_cap_bnd _ _ _ Hwwf0).
    iIntros "(Hrem & Hg2 & Hfs & Hst & Hwatch & Hnext)".
    set (I_rem := fun (rf : nat) =>
      (Exists (w_r : WatchData) (rem_v g2_v : Z),
         [| WatchWF N NC w_r /\ w_r.(kw_num_watches) = NW /\
            -1 <= rem_v < NW /\ 0 <= g2_v <= NW /\
            (rf = 0%nat -> rem_v < 0) /\ (g2_v < Z.of_nat rf \/ rem_v < 0) |] **
         rem_p |-> primR Tint 1$m (Vint rem_v) **
         g2_p  |-> primR Tint 1$m (Vint g2_v) **
         fs_p  |-> primR Tint 1$m (Vint false_s) **
         this  |-> structR kernel_cls 1$m **
         watchR this 1 w_r **
         (Forall (w_f : WatchData) (rem_f g2_f : Z),
            [| WatchWF N NC w_f |] -*
            rem_p |-> primR Tint 1$m (Vint rem_f) -*
            g2_p  |-> primR Tint 1$m (Vint g2_f) -*
            fs_p  |-> primR Tint 1$m (Vint false_s) -*
            this  |-> structR kernel_cls 1$m -*
            watchR this 1 w_f -* wp_block tu ρ ss K))%I).
    iApply (wp_block_while_fuel tu _ _ _ _ _ I_rem (S (Z.to_nat NW))
              with "[Hrem Hg2 Hfs Hst Hwatch Hnext]").
    - unfold I_rem.
      iDestruct 1 as (w_r rem_v g2_v (Hwwf_r & _ & Hrem_b & _ & Hr0 & _))
        "(Hrem & Hg2 & Hfs & Hst & Hwatch & Hnext)".
      pose proof (Hr0 eq_refl) as Hneg.
      iStep (wp_cmp_local_const tu _ Bge "rem"%pstring rem_p 1 rem_v 0 false) with "Hrem";
        [exact Hlrem | unfold NW, int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_0 |
         unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
      iIntros (ft Hft) "Hrem". iSplitR; [done|].
      iApply ("Hnext" $! w_r rem_v g2_v Hwwf_r with "Hrem Hg2 Hfs Hst Hwatch").
    - intros rf'. unfold I_rem.
      iDestruct 1 as (w_r rem_v g2_v (Hwwf_r & Hnw_r & Hrem_b & Hg2_b & _ & Hrstep))
        "(Hrem & Hg2 & Hfs & Hst & Hwatch & Hnext)".
      iStep (wp_cmp_local_const tu _ Bge "rem"%pstring rem_p 1 rem_v 0 (bool_decide (rem_v >= 0))) with "Hrem";
        [exact Hlrem | unfold NW, int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_0 | reflexivity |].
      iIntros (ft Hft) "Hrem".
      destruct (bool_decide (rem_v >= 0)) eqn:Hr_ge.
      + apply bool_decide_eq_true_1 in Hr_ge.
        iExists true. iSplitR; [done|].
        iStep (wp_block_if_seq_r tu _ _ _ _ _ _ (bool_decide (g2_v <= 0))
                  (g2_p |-> primR Tint 1$m (Vint g2_v))) with "Hg2";
          [intros ?; apply wp_cmp_local_const;
             [exact Hlg2 | unfold NW, int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_0 | reflexivity] |].
        iSplit; iIntros (Hg2_le) "Hg2".
        * apply bool_decide_eq_true_1 in Hg2_le.
          iStep (wp_stmt_set_local_neg_const _ "rem"%pstring [] _ rem_p rem_v 1) with "Hrem";
            [exact Hlrem | exact int_bound_1 | exact int_bound_m1 |].
          iIntros "Hrem". iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
          iApply Kloop_elim_normal. iNext.
          unfold I_rem; iExists w_r, (-1), g2_v; iFrame; iPureIntro.
          refine (conj Hwwf_r (conj Hnw_r (conj ltac:(lia) (conj Hg2_b (conj (fun _ => ltac:(lia)) (or_intror ltac:(lia))))))).
        * apply bool_decide_eq_false_1 in Hg2_le.
          destruct (wwf_node_rng _ _ _ Hwwf_r rem_v ltac:(lia)) as [_ [_ Hnrem_b]].
          pose proof (wwf_head_rng _ _ _ Hwwf_r false_s Hfs) as Hh2_b.
          pose proof (wwf_cnt_bnd _ _ _ Hwwf_r); pose proof (wwf_len_next _ _ _ Hwwf_r); pose proof (wwf_len_head _ _ _ Hwwf_r).
          set (nrem := z_nth w_r.(l_wnext) rem_v (-1)) in *.
          set (h2   := z_nth w_r.(l_whead) false_s (-1)) in *.
          assert (Hlk_nr : w_r.(l_wnext) !! Z.to_nat rem_v = Some nrem) by (apply lookup_lt_z_nth; lia).
          assert (Hlk_h2 : w_r.(l_whead) !! Z.to_nat false_s = Some h2) by (apply lookup_lt_z_nth; lia).
          pose proof (watch_relink_keep_blit_wf N NC w_r rem_v false_s h2 HN Hwwf_r ltac:(lia) Hfs Hh2_b) as Hwwf_r'.
          unfold watchR, int_arrR.
          iDestruct "Hwatch" as "(Hnw & Hwc & Hpwh & Hpwb & Hpwc & Hpwn & Hlwh & Hlwb & Hlwc & Hlwn)".
          iStep (wp_stmt_op_local_const tu _ "g2"%pstring Bsub _ _ g2_p g2_v 1 (g2_v - 1)) with "Hg2";
            [exact cadical_tu_cpp17 | exact Hlg2 |
             unfold NW, int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
             unfold NW, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
          iIntros "Hg2".
          iStep (wp_decl_int_arr tu _ "nrem"%pstring kernel_cls "watch_next"%pstring "rem"%pstring false)
            with "Hpwn Hlwn Hrem Hst";
            [discriminate | exact Hth | exact Hlrem | lia | exact Hlk_nr |].
          iIntros (nr_p) "Hpwn Hlwn Hrem Hst Hnr".
          assert (Hlfs1 : _local (Rbind "nrem"%pstring nr_p ρ) "false_s"%pstring = fs_p)
            by (unfold _local in *; cbn [get_location]; case_decide; [discriminate | exact Hlfs]).
          iStep (wp_decl_int_arr tu _ "h2"%pstring kernel_cls "watch_head"%pstring "false_s"%pstring false)
            with "Hpwh Hlwh Hfs Hst";
            [discriminate | exact Hth | exact Hlfs1 | lia | exact Hlk_h2 |].
          iIntros (h2_p) "Hpwh Hlwh Hfs Hst Hh2".
          assert (Hlrem2 : _local (Rbind "h2"%pstring h2_p (Rbind "nrem"%pstring nr_p ρ)) "rem"%pstring = rem_p)
            by (unfold _local in *; cbn [get_location]; repeat (case_decide; [discriminate|]); exact Hlrem).
          assert (Hlfs2 : _local (Rbind "h2"%pstring h2_p (Rbind "nrem"%pstring nr_p ρ)) "false_s"%pstring = fs_p)
            by (unfold _local in *; cbn [get_location]; repeat (case_decide; [discriminate|]); exact Hlfs).
          iStep (wp_stmt_set_arr_vars tu _ kernel_cls "watch_next"%pstring "rem"%pstring "h2"%pstring)
            with "Hpwn Hlwn Hst Hrem Hh2";
            [exact cadical_tu_cpp17 | exact Hth | exact Hlrem2 | reflexivity | lia | exact Hlk_nr |].
          iIntros "Hpwn Hlwn Hst Hrem Hh2".
          iStep (wp_stmt_set_arr_vars tu _ kernel_cls "watch_head"%pstring "false_s"%pstring "rem"%pstring)
            with "Hpwh Hlwh Hst Hfs Hrem";
            [exact cadical_tu_cpp17 | exact Hth | exact Hlfs2 | exact Hlrem2 | lia | exact Hlk_h2 |].
          iIntros "Hpwh Hlwh Hst Hfs Hrem".
          iStep (wp_stmt_set_local_var tu _ "rem"%pstring "nrem"%pstring [] _ rem_p nr_p 1 rem_v nrem)
            with "Hrem Hnr";
            [exact cadical_tu_cpp17 | exact Hlrem2 | reflexivity |].
          iIntros "Hrem Hnr". iApply wp_block_nil.
          iApply (Kdel_int_elim h2_p h2); [done|]. iFrame "Hh2".
          iApply (Kdel_int_elim nr_p nrem); [done|]. iFrame "Hnr".
          iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
          unfold I_rem, watchR, int_arrR.
          iExists (watch_relink_keep_blit w_r rem_v false_s h2), nrem, (g2_v - 1).
          iFrame. iPureIntro; simpl.
          refine (conj Hwwf_r' (conj Hnw_r (conj ltac:(lia) (conj ltac:(lia) (conj (fun _ => ltac:(lia)) (or_introl ltac:(lia))))))).
      + apply bool_decide_eq_false_1 in Hr_ge.
        iExists false. iSplitR; [done|].
        iApply ("Hnext" $! w_r rem_v g2_v Hwwf_r with "Hrem Hg2 Hfs Hst Hwatch").
    - unfold I_rem; iExists w0, nwid, NW; iFrame; iPureIntro.
      refine (conj Hwwf0 (conj eq_refl (conj Hnwid (conj ltac:(lia) (conj (fun _ => ltac:(lia)) (or_introl ltac:(lia))))))).
  Qed.

  Local Lemma ib_wp_m_assign_lit_cwf (this lit_p rcid_p : ptr) (qs ql qr : Qp)
      {num_clauses : Z} (c : CoreData) (lit reason_cid : Z) (Q : ptr -> epred) :
    CoreWF num_clauses c ->
    CdclModel.valid_lit_n c.(kc_max_var) lit ->
    elim_of_core c (SatModel.lit_var lit) = false ->
    assign_of_core c lit = 0 ->
    (reason_cid = -1 \/ (0 <= reason_cid /\ reason_cid < num_clauses /\ num_clauses <= MAX_ARENA_CAP)) ->
    this |-> structR kernel_cls qs$m **
    coreR this 1 c **
    lit_p  |-> primR Tint ql$m (Vint lit) **
    rcid_p |-> primR Tint qr$m (Vint reason_cid) **
    (Forall rp : ptr,
       this |-> structR kernel_cls qs$m -*
       coreR this 1 (core_assign_lit c lit reason_cid) -*
       lit_p  |-> primR Tint ql$m (Vint lit) -*
       rcid_p |-> primR Tint qr$m (Vint reason_cid) -*
       rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method tu m_assign_lit [this; lit_p; rcid_p] Q.
  Proof.
    intros Hcwf Hvlit Helim Ha0 Hrcid.
    pose proof (cwf_unassigned_room _ _ _ Hcwf Hvlit Helim Ha0) as Hroom.
    pose proof (cwf_tsz_bnd _ _ Hcwf) as Htsz.
    pose proof (cwf_elim_bnd _ _ Hcwf) as Helb.
    apply wp_m_assign_lit;
      [exact (cwf_vars_bnd _ _ Hcwf) |
       exact (cwf_lvl_bnd _ _ Hcwf) |
       lia |
       exact (cwf_len_vals _ _ Hcwf) |
       exact (cwf_len_vlevel _ _ Hcwf) |
       exact (cwf_len_vtrail _ _ Hcwf) |
       exact (cwf_len_vreason _ _ Hcwf) |
       exact (cwf_len_vphase _ _ Hcwf) |
       exact (cwf_len_trail _ _ Hcwf) |
       exact Hvlit |
       destruct Hrcid; unfold int_bound, MAX_ARENA_CAP in *; lia].
  Qed.

  Local Theorem wp_m_propagate_db_pres (this : ptr) (F_orig : SatModel.cnf) (kd0 : KernelData)
      (Q : ptr -> epred) :
    kd0.(kd_core).(kc_unsat) = false ->
    kernel_stateR this 1 F_orig kd0 **
    (Forall (rp : ptr) (ret : Z) (kd' : KernelData),
       [| kd'.(kd_core).(kc_max_var)   = kd0.(kd_core).(kc_max_var) /\
          kd'.(kd_core).(kc_unsat)     = false /\
          kd'.(kd_core).(kc_level)     = kd0.(kd_core).(kc_level) /\
          kd0.(kd_core).(kc_trail_sz) <= kd'.(kd_core).(kc_trail_sz) /\
          kd'.(kd_heur)                = kd0.(kd_heur) /\
          kd'.(kd_occ)                 = kd0.(kd_occ) /\
          kd'.(kd_ext)                 = kd0.(kd_ext) /\
          ib_DbClausePerm kd0.(kd_db) kd'.(kd_db) /\
          ((ret = -1 /\ kd'.(kd_core).(kc_propagated) = kd'.(kd_core).(kc_trail_sz)) \/
           (0 <= ret /\ ret < kd'.(kd_db).(kdb_num_clauses) /\
            z_nth kd'.(kd_db).(l_cl_garb) ret 1 = 0 /\
            List.Forall (fun l => assign_of_core kd'.(kd_core) l = -1)
                        (clause_of_db kd'.(kd_db) ret))) |] -*
       kernel_stateR this 1 F_orig kd' -*
       rp |-> primR Tint 1$m (Vint ret) -*
       Q rp)
    |-- wp_method tu m_propagate [this] Q.
  Proof.
    intros Hnu0.
    apply (wp_method_block0 tu kernel_cls QM Tint _ this); [reflexivity|].
    iIntros "(_ & [[Hraw0 %Hinv0] HQ])".
    set (N := kd0.(kd_core).(kc_max_var)) in *.
    pose proof (cwf_vars_bnd _ _ (kinv_core F_orig kd0 Hinv0)) as HN_b; fold N in HN_b.
    pose proof (cwf_prop_bnd _ _ (kinv_core F_orig kd0 Hinv0)) as Hp0_b.
    pose proof (cwf_tsz_bnd  _ _ (kinv_core F_orig kd0 Hinv0)) as Htsz0_b; fold N in Htsz0_b.
    set (PostQ :=
      (Forall (rp : ptr) (ret : Z) (kd' : KernelData),
         [| kd'.(kd_core).(kc_max_var)   = N /\
            kd'.(kd_core).(kc_unsat)     = false /\
            kd'.(kd_core).(kc_level)     = kd0.(kd_core).(kc_level) /\
            kd0.(kd_core).(kc_trail_sz) <= kd'.(kd_core).(kc_trail_sz) /\
            kd'.(kd_heur)                = kd0.(kd_heur) /\
            kd'.(kd_occ)                 = kd0.(kd_occ) /\
            kd'.(kd_ext)                 = kd0.(kd_ext) /\
            ib_DbClausePerm kd0.(kd_db) kd'.(kd_db) /\
            ((ret = -1 /\ kd'.(kd_core).(kc_propagated) = kd'.(kd_core).(kc_trail_sz)) \/
             (0 <= ret /\ ret < kd'.(kd_db).(kdb_num_clauses) /\
              z_nth kd'.(kd_db).(l_cl_garb) ret 1 = 0 /\
              List.Forall (fun l => assign_of_core kd'.(kd_core) l = -1)
                          (clause_of_db kd'.(kd_db) ret))) |] -*
         kernel_stateR this 1 F_orig kd' -*
         rp |-> primR Tint 1$m (Vint ret) -* Q rp)%I).
    iApply (wp_decl_int_neg_const tu); [exact int_bound_1 | exact int_bound_m1 |].
    iIntros (m1_p) "Hm1".
    set (I_out := fun (rem_out : nat) =>
      (Exists (kd : KernelData),
         [| KernelInv F_orig kd /\
            kd.(kd_core).(kc_max_var)   = N /\
            kd.(kd_core).(kc_unsat)     = false /\
            kd.(kd_core).(kc_level)     = kd0.(kd_core).(kc_level) /\
            kd0.(kd_core).(kc_trail_sz) <= kd.(kd_core).(kc_trail_sz) /\
            kd.(kd_heur)                = kd0.(kd_heur) /\
            kd.(kd_occ)                 = kd0.(kd_occ) /\
            kd.(kd_ext)                 = kd0.(kd_ext) /\
            ib_DbClausePerm kd0.(kd_db) kd.(kd_db) /\
            N - kd.(kd_core).(kc_propagated) <= Z.of_nat rem_out |] **
         m1_p |-> primR Tint 1$m (Vint (-1)) **
         kernel_rawR this 1 kd ** PostQ)%I).
    iApply (wp_block_while_fuel tu _ _ _ _ _ I_out (Z.to_nat (N - kd0.(kd_core).(kc_propagated)))
              with "[Hm1 Hraw0 HQ]").
    - unfold I_out.
      iDestruct 1 as (kd (Hinv & Hmv & Hnu & Hlv & Htsz_ge & Hh & Ho & He & Hdbp & Hrem0))
        "(Hm1 & Hraw & HQ)".
      pose proof (kinv_core F_orig kd Hinv) as Hcwf.
      pose proof (cwf_prop_bnd _ _ Hcwf); pose proof (cwf_tsz_bnd _ _ Hcwf).
      assert (Heq_pt : kd.(kd_core).(kc_propagated) = kd.(kd_core).(kc_trail_sz)) by lia.
      unfold kernel_rawR, coreR.
      iDestruct "Hraw" as "(Hst & (Hm & Hu & Hl & Hts & Hp & Hc_rest) & Hk_rest)".
      iStep (wp_cmp_fields tu _ Blt kernel_cls "propagated"%pstring "trail_sz"%pstring
                this 1 1 1 kd.(kd_core).(kc_propagated) kd.(kd_core).(kc_trail_sz) false)
        with "Hp Hst Hts";
        [reflexivity | unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
      iIntros (ft Hft) "(Hp & Hst & Hts)". iSplitR; [done|].
      iApply wp_block_return_neg_const_r; [reflexivity | exact int_bound_1 | exact int_bound_m1 |].
      iIntros (rp) "Hrp".
      iApply (Kdel_int_elim m1_p (-1)); [done|]. iFrame "Hm1".
      iApply Kmeth_val_ret.
      iApply ("HQ" $! rp (-1) kd with "[%] [Hst Hm Hu Hl Hts Hp Hc_rest Hk_rest] Hrp").
      + refine (conj Hmv (conj Hnu (conj Hlv (conj Htsz_ge (conj Hh (conj Ho (conj He (conj Hdbp (or_introl (conj eq_refl Heq_pt)))))))))).
      + unfold kernel_stateR, kernel_rawR, coreR; iFrame; iPureIntro; exact Hinv.
    - intros rem_out'. unfold I_out.
      iDestruct 1 as (kd1 (Hinv1 & Hmv1 & Hnu1 & Hlv1 & Htsz1 & Hh1 & Ho1 & He1 & Hdbp1 & Hrem1))
        "(Hm1 & Hraw1 & HQ)".
      pose proof (kinv_core F_orig kd1 Hinv1) as Hcwf1.
      pose proof (kinv_watch F_orig kd1 Hinv1) as Hwwf1; rewrite Hmv1 in Hwwf1.
      pose proof (cwf_prop_bnd _ _ Hcwf1); pose proof (cwf_tsz_bnd _ _ Hcwf1).
      set (p_idx := kd1.(kd_core).(kc_propagated)) in *.
      set (tsz1  := kd1.(kd_core).(kc_trail_sz)) in *.
      unfold kernel_rawR, coreR.
      iDestruct "Hraw1" as "(Hst & (Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl) & Hheur & Hdb & Hwatch & Hocc & Hext)".
      iStep (wp_cmp_fields tu _ Blt kernel_cls "propagated"%pstring "trail_sz"%pstring
                this 1 1 1 p_idx tsz1 (bool_decide (p_idx < tsz1)))
        with "Hp Hst Hts";
        [reflexivity | unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
      iIntros (ft_o Hft_o) "(Hp & Hst & Hts)".
      destruct (bool_decide (p_idx < tsz1)) eqn:Hlt_pt.
      + apply bool_decide_eq_true_1 in Hlt_pt.
        iExists true. iSplitR; [done|].
        destruct (cwf_trail_entries _ _ Hcwf1 p_idx ltac:(lia))
          as [tlit [Hlk_tlit [Hvtlit [_ [Ha_tlit _]]]]]; rewrite Hmv1 in Hvtlit.
        set (flit := -tlit).
        pose proof (CdclModel.valid_lit_n_neg N tlit Hvtlit) as Hvflit; fold flit in Hvflit.
        assert (Ha_flit1 : assign_of_core kd1.(kd_core) flit = -1).
        { destruct (cwf_vals_sym _ _ Hcwf1 tlit ltac:(rewrite Hmv1; exact Hvtlit)) as [_ Hsy]; unfold flit; lia. }
        set (false_s := CdclModel.model_lit_index flit).
        pose proof (CdclModel.model_lit_index_bounds N flit Hvflit) as Hfs_b; fold false_s in Hfs_b.
        pose proof (cwf_len_trail _ _ Hcwf1) as Hltr1.
        pose proof (wwf_len_head _ _ _ Hwwf1) as Hlwh1.
        pose proof (wwf_cnt_bnd _ _ _ Hwwf1); pose proof (wwf_cap_bnd _ _ _ Hwwf1).
        pose proof (wwf_head_rng _ _ _ Hwwf1 false_s Hfs_b) as Hwid0_b.
        set (wid0 := z_nth kd1.(kd_watch).(l_whead) false_s (-1)) in *.
        set (NW   := kd1.(kd_watch).(kw_num_watches)) in *.
        assert (Hlk_wh0 : kd1.(kd_watch).(l_whead) !! Z.to_nat false_s = Some wid0) by (apply lookup_lt_z_nth; lia).
        destruct (kernel_inc_propagated_preserves_inv F_orig kd1 Hinv1 ltac:(lia)) as (Hinv_inc & _).
        pose proof (watch_set_head_wf N kd1.(kd_db).(kdb_num_clauses) kd1.(kd_watch) false_s (-1)
                      HN_b Hwwf1 Hfs_b ltac:(lia)) as Hwwf_clr.
        unfold watchR, int_arrR.
        iDestruct "Hwatch" as "(Hnw & Hwc & Hpwh & Hpwb & Hpwc & Hpwn & Hlwh & Hlwb & Hlwc & Hlwn)".
        iStep (wp_decl_int_field tu _ "p_idx"%pstring kernel_cls "propagated"%pstring _ _ this 1 1 p_idx) with "Hp Hst"; [reflexivity|].
        iIntros (pidx_p) "Hp Hst Hpidx".
        iStep (wp_stmt_set_field_var_const tu _ kernel_cls "propagated"%pstring "p_idx"%pstring Badd _ _
                  this pidx_p 1 1 p_idx p_idx 1 (p_idx + 1)) with "Hp Hst Hpidx";
          [exact cadical_tu_cpp17 | reflexivity | reflexivity |
           unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
           unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
        iIntros "Hp Hst Hpidx".
        iStep (wp_decl_int_arr tu _ "true_lit"%pstring kernel_cls "trail_buf"%pstring "p_idx"%pstring false)
          with "Hptr Htrail Hpidx Hst";
          [discriminate | reflexivity | reflexivity | lia | exact Hlk_tlit |].
        iIntros (tl_p) "Hptr Htrail Hpidx Hst Htl".
        iStep (wp_decl_int_neg_var _ "false_lit"%pstring "true_lit"%pstring _ _ tl_p 1 tlit) with "Htl";
          [discriminate | reflexivity |
           unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia |
           unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia |].
        iIntros (fl_p) "Htl Hfl".
        iStep (wp_decl_mcall1_local _ "false_s"%pstring "false_lit"%pstring fn_lit_index m_lit_index _ _
                  this fl_p 1 1 flit false_s emp (this |-> structR kernel_cls 1$m)) with "Hst Hfl";
          [discriminate | reflexivity | reflexivity | exact m_lit_index_in_tu | reflexivity | done | |].
        * intros p1 Qm. iIntros "(Hst & Hp1 & _ & HQm)".
          iApply (wp_m_lit_index this p1 1 flit with "[$Hp1 Hst HQm]");
            [unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia|].
          iIntros (rp) "Hp1 Hrp". iApply ("HQm" with "Hp1 Hst Hrp").
        * iSplitR; [done|]. iIntros (fs_p) "Hst Hfl Hfs".
          iStep (wp_decl_int_arr tu _ "wid"%pstring kernel_cls "watch_head"%pstring "false_s"%pstring false)
            with "Hpwh Hlwh Hfs Hst";
            [discriminate | reflexivity | reflexivity | lia | exact Hlk_wh0 |].
          iIntros (wid_p) "Hpwh Hlwh Hfs Hst Hwid".
          iStep (wp_stmt_set_arr_vars tu _ kernel_cls "watch_head"%pstring "false_s"%pstring "neg_one"%pstring)
            with "Hpwh Hlwh Hst Hfs Hm1";
            [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_wh0 |].
          iIntros "Hpwh Hlwh Hst Hfs Hm1".
          iStep (wp_decl_int_field tu _ "guard"%pstring kernel_cls "num_watches"%pstring _ _ this 1 1 NW) with "Hnw Hst"; [reflexivity|].
          iIntros (gd_p) "Hnw Hst Hgd".
          set (I_w := fun (rem_w : nat) =>
            (Exists (kd_w : KernelData) (wid guard : Z),
               [| KernelInv F_orig kd_w /\
                  kd_w.(kd_core).(kc_max_var)      = N /\
                  kd_w.(kd_core).(kc_unsat)        = false /\
                  kd_w.(kd_core).(kc_level)        = kd0.(kd_core).(kc_level) /\
                  kd0.(kd_core).(kc_trail_sz)     <= kd_w.(kd_core).(kc_trail_sz) /\
                  kd_w.(kd_core).(kc_propagated)   = p_idx + 1 /\
                  assign_of_core kd_w.(kd_core) flit = -1 /\
                  kd_w.(kd_heur)                   = kd0.(kd_heur) /\
                  kd_w.(kd_occ)                    = kd0.(kd_occ) /\
                  kd_w.(kd_ext)                    = kd0.(kd_ext) /\
                  kd_w.(kd_db).(kdb_num_clauses)   = kd1.(kd_db).(kdb_num_clauses) /\
                  kd_w.(kd_watch).(kw_num_watches) = NW /\
                  ib_DbClausePerm kd0.(kd_db) kd_w.(kd_db) /\
                  -1 <= wid < NW /\ 0 <= guard <= NW /\
                  (rem_w = 0%nat -> wid < 0) /\
                  (guard < Z.of_nat rem_w \/ wid < 0) |] **
               gd_p   |-> primR Tint 1$m (Vint guard) **
               wid_p  |-> primR Tint 1$m (Vint wid) **
               fs_p   |-> primR Tint 1$m (Vint false_s) **
               fl_p   |-> primR Tint 1$m (Vint flit) **
               tl_p   |-> primR Tint 1$m (Vint tlit) **
               pidx_p |-> primR Tint 1$m (Vint p_idx) **
               m1_p   |-> primR Tint 1$m (Vint (-1)) **
               kernel_rawR this 1 kd_w ** PostQ)%I).
          iApply (wp_block_while_fuel tu _ _ _ _ _ I_w (S (Z.to_nat NW))
                    with "[Hgd Hwid Hfs Hfl Htl Hpidx Hm1 Hst Hm Hu Hl Hts Hp He Hpv Hpl Hpt Hpr Hpp Hpe Hptr Hpc Hvals Hvlevel Hvtrail Hvreason Hvphase Hvelim Htrail Hctrl Hheur Hdb Hnw Hwc Hpwh Hpwb Hpwc Hpwn Hlwh Hlwb Hlwc Hlwn Hocc Hext HQ]").
          -- unfold I_w.
             iDestruct 1 as (kd_w wid guard (Hkw & Hkm & Hku & Hkl & Hkts & Hkp & _ & Hkh & Hko & Hkext & _ & _ & Hkdbp & Hwid_b & _ & Hw0 & _))
               "(Hgd & Hwid & Hfs & Hfl & Htl & Hpidx & Hm1 & Hraw & HQ)".
             pose proof (Hw0 eq_refl) as Hwid_neg.
             iStep (wp_cmp_local_const tu _ Bge "wid"%pstring wid_p 1 wid 0 false) with "Hwid";
               [reflexivity | unfold NW, int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_0 |
                unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
             iIntros (ft_w Hft_w) "Hwid". iSplitR; [done|].
             iApply wp_block_nil.
             iApply (Kdel_int_elim gd_p guard); [done|]. iFrame "Hgd".
             iApply (Kdel_int_elim wid_p wid); [done|]. iFrame "Hwid".
             iApply (Kdel_int_elim fs_p false_s); [done|]. iFrame "Hfs".
             iApply (Kdel_int_elim fl_p flit); [done|]. iFrame "Hfl".
             iApply (Kdel_int_elim tl_p tlit); [done|]. iFrame "Htl".
             iApply (Kdel_int_elim pidx_p p_idx); [done|]. iFrame "Hpidx".
             iApply Kloop_elim_normal. iNext.
             unfold I_out; iExists kd_w; iFrame; iPureIntro.
             refine (conj Hkw (conj Hkm (conj Hku (conj Hkl (conj Hkts (conj Hkh (conj Hko (conj Hkext (conj Hkdbp _))))))))); lia.
          -- intros rem_w'. unfold I_w.
             iDestruct 1 as (kd_w wid guard (Hkw & Hkm & Hku & Hkl & Hkts & Hkp & Ha_fl & Hkh & Hko & Hkext & Hnc_eq & Hnw_eq & Hkdbp & Hwid_b & Hgd_b & _ & Hwstep))
               "(Hgd & Hwid & Hfs & Hfl & Htl & Hpidx & Hm1 & Hraw & HQ)".
             iStep (wp_cmp_local_const tu _ Bge "wid"%pstring wid_p 1 wid 0 (bool_decide (wid >= 0))) with "Hwid";
               [reflexivity | unfold NW, int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_0 | reflexivity |].
             iIntros (ft_w Hft_w) "Hwid".
             destruct (bool_decide (wid >= 0)) eqn:Hwid_ge.
             ++ apply bool_decide_eq_true_1 in Hwid_ge.
                iExists true. iSplitR; [done|].
                iStep (wp_block_if_seq_r tu _ _ _ _ _ _ (bool_decide (guard <= 0))
                          (gd_p |-> primR Tint 1$m (Vint guard))) with "Hgd";
                  [intros ?; apply wp_cmp_local_const;
                     [reflexivity | unfold NW, int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_0 | reflexivity] |].
                iSplit; iIntros (Hgd_le) "Hgd".
                ** apply bool_decide_eq_true_1 in Hgd_le.
                   iStep (wp_stmt_set_local_neg_const _ "wid"%pstring [] _ wid_p wid 1) with "Hwid";
                     [reflexivity | exact int_bound_1 | exact int_bound_m1 |].
                   iIntros "Hwid". iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                   iApply Kloop_elim_normal. iNext.
                   unfold I_w; iExists kd_w, (-1), guard; iFrame; iPureIntro.
                   refine (conj Hkw (conj Hkm (conj Hku (conj Hkl (conj Hkts (conj Hkp (conj Ha_fl (conj Hkh (conj Hko (conj Hkext (conj Hnc_eq (conj Hnw_eq (conj Hkdbp _))))))))))))); lia.
                ** apply bool_decide_eq_false_1 in Hgd_le.
                   pose proof (kinv_core F_orig kd_w Hkw) as Hcwf_w.
                   pose proof (kinv_db F_orig kd_w Hkw) as Hdbwf_w.
                   pose proof (kinv_watch F_orig kd_w Hkw) as Hwwf_w.
                   rewrite !Hkm in Hdbwf_w Hwwf_w.
                   set (w_cur := kd_w.(kd_watch)) in *; set (db_cur := kd_w.(kd_db)) in *;
                   set (c_cur := kd_w.(kd_core)) in *; set (NC_cur := db_cur.(kdb_num_clauses)) in *.
                   destruct (wwf_node_rng _ _ _ Hwwf_w wid ltac:(lia)) as [Hv_blit [Hcid_rng Hnwid_rng]].
                   set (nwid := z_nth w_cur.(l_wnext) wid (-1)) in *;
                   set (blit := z_nth w_cur.(l_wblit) wid 1) in *;
                   set (cid  := z_nth w_cur.(l_wcid)  wid 0) in *.
                   pose proof (wwf_len_next _ _ _ Hwwf_w); pose proof (wwf_len_blit _ _ _ Hwwf_w);
                   pose proof (wwf_len_cid _ _ _ Hwwf_w); pose proof (wwf_len_head _ _ _ Hwwf_w);
                   pose proof (wwf_cnt_bnd _ _ _ Hwwf_w); pose proof (dbwf_cnt_bnd _ _ _ Hdbwf_w);
                   pose proof (dbwf_ccap_bnd _ _ _ Hdbwf_w); pose proof (dbwf_lcnt_bnd _ _ _ Hdbwf_w);
                   pose proof (dbwf_lcap_bnd _ _ _ Hdbwf_w); pose proof (dbwf_len_garb _ _ _ Hdbwf_w);
                   pose proof (dbwf_len_off _ _ _ Hdbwf_w); pose proof (dbwf_len_len _ _ _ Hdbwf_w);
                   pose proof (dbwf_len_pos _ _ _ Hdbwf_w); pose proof (dbwf_len_lits _ _ _ Hdbwf_w).
                   assert (Hlk_nwid : w_cur.(l_wnext) !! Z.to_nat wid = Some nwid) by (apply lookup_lt_z_nth; lia).
                   assert (Hlk_blit : w_cur.(l_wblit) !! Z.to_nat wid = Some blit) by (apply lookup_lt_z_nth; lia).
                   assert (Hlk_cid  : w_cur.(l_wcid)  !! Z.to_nat wid = Some cid)  by (apply lookup_lt_z_nth; lia).
                   set (garb := z_nth db_cur.(l_cl_garb) cid 1).
                   assert (Hlk_garb : db_cur.(l_cl_garb) !! Z.to_nat cid = Some garb) by (apply lookup_lt_z_nth; lia).
                   assert (Hib_garb : int_bound garb) by (unfold garb; eapply Forall_z_nth; [exact (dbwf_ib_garb _ _ _ Hdbwf_w) | lia]).
                   unfold kernel_rawR, dbR, watchR, int_arrR; fold c_cur db_cur w_cur NC_cur.
                   iDestruct "Hraw" as "(Hst & Hcore & Hheur & (Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits) & (Hnw & Hwc & Hpwh & Hpwb & Hpwc & Hpwn & Hlwh & Hlwb & Hlwc & Hlwn) & Hocc & Hext)".
                   iStep (wp_stmt_op_local_const tu _ "guard"%pstring Bsub _ _ gd_p guard 1 (guard - 1)) with "Hgd";
                     [exact cadical_tu_cpp17 | reflexivity |
                      unfold NW, int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
                      unfold NW, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
                   iIntros "Hgd".
                   iStep (wp_decl_int_arr tu _ "next_wid"%pstring kernel_cls "watch_next"%pstring "wid"%pstring false)
                     with "Hpwn Hlwn Hwid Hst"; [discriminate | reflexivity | reflexivity | lia | exact Hlk_nwid |].
                   iIntros (nw_p) "Hpwn Hlwn Hwid Hst Hnwid".
                   iStep (wp_decl_int_arr tu _ "blit"%pstring kernel_cls "watch_blit"%pstring "wid"%pstring false)
                     with "Hpwb Hlwb Hwid Hst"; [discriminate | reflexivity | reflexivity | lia | exact Hlk_blit |].
                   iIntros (bl_p) "Hpwb Hlwb Hwid Hst Hblit".
                   iStep (wp_decl_int_arr tu _ "cid"%pstring kernel_cls "watch_cid"%pstring "wid"%pstring false)
                     with "Hpwc Hlwc Hwid Hst"; [discriminate | reflexivity | reflexivity | lia | exact Hlk_cid |].
                   iIntros (cid_p) "Hpwc Hlwc Hwid Hst Hcid".
                   iStep (wp_decl_int_arr tu _ "garb"%pstring kernel_cls "cl_garb"%pstring "cid"%pstring false)
                     with "Hpgarb Hlgarb Hcid Hst"; [discriminate | reflexivity | reflexivity | lia | exact Hlk_garb |].
                   iIntros (gb_p) "Hpgarb Hlgarb Hcid Hst Hgarb".
                   iStep (wp_block_if_seq_r tu _ _ _ _ _ _ (bool_decide (garb <> 0))
                             (gb_p |-> primR Tint 1$m (Vint garb))) with "Hgarb";
                     [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_garb | exact int_bound_0 | reflexivity] |].
                   iSplit; iIntros (Hgb_nz) "Hgarb".
                   --- iStep (wp_stmt_set_local_var tu _ "wid"%pstring "next_wid"%pstring [] _ wid_p nw_p 1 wid nwid)
                         with "Hwid Hnwid"; [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
                       iIntros "Hwid Hnwid". iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply (Kdel_int_elim gb_p garb); [done|]. iFrame "Hgarb".
                       iApply (Kdel_int_elim cid_p cid); [done|]. iFrame "Hcid".
                       iApply (Kdel_int_elim bl_p blit); [done|]. iFrame "Hblit".
                       iApply (Kdel_int_elim nw_p nwid); [done|]. iFrame "Hnwid".
                       iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
                       unfold I_w, kernel_rawR, dbR, watchR, int_arrR.
                       iExists kd_w, nwid, (guard - 1); iFrame; iPureIntro.
                       refine (conj Hkw (conj Hkm (conj Hku (conj Hkl (conj Hkts (conj Hkp (conj Ha_fl (conj Hkh (conj Hko (conj Hkext (conj Hnc_eq (conj Hnw_eq (conj Hkdbp _))))))))))))); lia.
                   --- apply bool_decide_eq_false_1 in Hgb_nz.
                       assert (Hg0 : z_nth db_cur.(l_cl_garb) cid 1 = 0) by (unfold garb in Hgb_nz; lia).
                       set (bval := assign_of_core c_cur blit).
                       pose proof (proj1 (cwf_vals_sym _ _ Hcwf_w blit ltac:(rewrite Hkm; exact Hv_blit))) as Hbval_tri; fold bval in Hbval_tri.
                       iStep (wp_decl_mcall1_local _ "bval"%pstring "blit"%pstring fn_val m_val _ _
                                 this bl_p 1 1 blit bval (coreR this 1 c_cur) (this |-> structR kernel_cls 1$m ** coreR this 1 c_cur))
                         with "Hst Hblit Hcore";
                         [discriminate | reflexivity | reflexivity | exact m_val_in_tu | reflexivity | done | |].
                       +++ intros p1 Qm. iIntros "(Hst & Hp1 & Hcore & HQm)".
                           iApply (wp_m_val this p1 1 1 1 NC_cur blit c_cur with "[$Hst $Hcore $Hp1 HQm]");
                             [exact Hcwf_w | rewrite Hkm; exact Hv_blit |].
                           iIntros (rp) "Hst Hcore Hp1 Hrp". iApply ("HQm" with "Hp1 [$Hst $Hcore] Hrp").
                       +++ iIntros (bv_p) "[Hst Hcore] Hblit Hbval".
                           iStep (wp_block_if_seq_r tu _ _ _ _ _ _ (bool_decide (bval > 0))
                                     (bv_p |-> primR Tint 1$m (Vint bval))) with "Hbval";
                             [intros ?; apply wp_cmp_local_const;
                                [reflexivity | destruct Hbval_tri as [-> | [-> | ->]]; unfold int_bound; lia | exact int_bound_0 | reflexivity] |].
                           iSplit; iIntros (Hbv_gt) "Hbval".
                           *** set (cur_h := z_nth w_cur.(l_whead) false_s (-1)).
                               pose proof (wwf_head_rng _ _ _ Hwwf_w false_s Hfs_b) as Hch_b; fold cur_h in Hch_b.
                               assert (Hlk_ch : w_cur.(l_whead) !! Z.to_nat false_s = Some cur_h) by (apply lookup_lt_z_nth; lia).
                               pose proof (watch_relink_keep_blit_wf N NC_cur w_cur wid false_s cur_h HN_b Hwwf_w ltac:(lia) Hfs_b Hch_b) as Hwwf_b2.
                               pose proof (kernel_watch_update_preserves_inv F_orig kd_w (watch_relink_keep_blit w_cur wid false_s cur_h) Hkw ltac:(rewrite Hkm; exact Hwwf_b2)) as Hkw_b2.
                               iStep (wp_decl_int_arr tu _ "cur_h"%pstring kernel_cls "watch_head"%pstring "false_s"%pstring false)
                                 with "Hpwh Hlwh Hfs Hst"; [discriminate | reflexivity | reflexivity | lia | exact Hlk_ch |].
                               iIntros (ch_p) "Hpwh Hlwh Hfs Hst Hch".
                               iStep (wp_stmt_set_arr_vars tu _ kernel_cls "watch_next"%pstring "wid"%pstring "cur_h"%pstring)
                                 with "Hpwn Hlwn Hst Hwid Hch"; [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_nwid |].
                               iIntros "Hpwn Hlwn Hst Hwid Hch".
                               iStep (wp_stmt_set_arr_vars tu _ kernel_cls "watch_head"%pstring "false_s"%pstring "wid"%pstring)
                                 with "Hpwh Hlwh Hst Hfs Hwid"; [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_ch |].
                               iIntros "Hpwh Hlwh Hst Hfs Hwid".
                               iStep (wp_stmt_set_local_var tu _ "wid"%pstring "next_wid"%pstring [] _ wid_p nw_p 1 wid nwid)
                                 with "Hwid Hnwid"; [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
                               iIntros "Hwid Hnwid". iApply wp_block_nil.
                               iApply (Kdel_int_elim ch_p cur_h); [done|]. iFrame "Hch".
                               iApply Kseq_elim_normal. iApply wp_block_nil.
                               iApply (Kdel_int_elim bv_p bval); [done|]. iFrame "Hbval".
                               iApply Kseq_elim_normal. iApply wp_block_nil.
                               iApply (Kdel_int_elim gb_p garb); [done|]. iFrame "Hgarb".
                               iApply (Kdel_int_elim cid_p cid); [done|]. iFrame "Hcid".
                               iApply (Kdel_int_elim bl_p blit); [done|]. iFrame "Hblit".
                               iApply (Kdel_int_elim nw_p nwid); [done|]. iFrame "Hnwid".
                               iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
                               unfold I_w, kernel_rawR, dbR, watchR, int_arrR; simpl.
                               iExists {| kd_core := c_cur; kd_heur := kd_w.(kd_heur); kd_db := db_cur;
                                          kd_watch := watch_relink_keep_blit w_cur wid false_s cur_h;
                                          kd_occ := kd_w.(kd_occ); kd_ext := kd_w.(kd_ext) |}, nwid, (guard - 1).
                               iFrame; iPureIntro; simpl.
                               refine (conj Hkw_b2 (conj Hkm (conj Hku (conj Hkl (conj Hkts (conj Hkp (conj Ha_fl (conj Hkh (conj Hko (conj Hkext (conj Hnc_eq (conj Hnw_eq (conj Hkdbp _))))))))))))); lia.
                           *** destruct (dbwf_active _ _ _ Hdbwf_w cid Hcid_rng Hg0) as [Hoff_ge [Hlen_b [Hoff_end Hcl_v]]].
                               set (off := z_nth db_cur.(l_cl_off) cid 0) in *;
                               set (len := z_nth db_cur.(l_cl_len) cid 0) in *;
                               set (off1 := off + 1);
                               set (l0_init := z_nth db_cur.(l_db_lits) off 0);
                               set (l1_init := z_nth db_cur.(l_db_lits) off1 0).
                               assert (Hlk_off : db_cur.(l_cl_off) !! Z.to_nat cid = Some off) by (apply lookup_lt_z_nth; lia).
                               assert (Hlk_len : db_cur.(l_cl_len) !! Z.to_nat cid = Some len) by (apply lookup_lt_z_nth; lia).
                               assert (Hlk_l0i : db_cur.(l_db_lits) !! Z.to_nat off = Some l0_init) by (apply lookup_lt_z_nth; lia).
                               assert (Hlk_l1i : db_cur.(l_db_lits) !! Z.to_nat off1 = Some l1_init) by (apply lookup_lt_z_nth; unfold off1; lia).
                               assert (Hvl0_i : CdclModel.valid_lit_n N l0_init)
                                 by (rewrite List.Forall_forall in Hcl_v; exact (proj1 (Hcl_v l0_init (lookup_in_z_slice db_cur.(l_db_lits) off len 0 l0_init Hoff_ge ltac:(lia) ltac:(replace (off + 0) with off by lia; exact Hlk_l0i))))).
                               assert (Hvl1_i : CdclModel.valid_lit_n N l1_init)
                                 by (rewrite List.Forall_forall in Hcl_v; exact (proj1 (Hcl_v l1_init (lookup_in_z_slice db_cur.(l_db_lits) off len 1 l1_init Hoff_ge ltac:(lia) Hlk_l1i)))).
                               iStep (wp_decl_int_arr tu _ "off"%pstring kernel_cls "cl_off"%pstring "cid"%pstring false)
                                 with "Hpoff Hloff Hcid Hst"; [discriminate | reflexivity | reflexivity | lia | exact Hlk_off |].
                               iIntros (off_p) "Hpoff Hloff Hcid Hst Hoff".
                               iStep (wp_decl_int_arr tu _ "len"%pstring kernel_cls "cl_len"%pstring "cid"%pstring false)
                                 with "Hplen Hllen Hcid Hst"; [discriminate | reflexivity | reflexivity | lia | exact Hlk_len |].
                               iIntros (len_p) "Hplen Hllen Hcid Hst Hlen".
                               iStep (wp_decl_int_op_var_const tu _ "off1"%pstring "off"%pstring Badd _ _ off_p 1 off 1 off1)
                                 with "Hoff"; [discriminate | reflexivity | unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 | unfold off1, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
                               iIntros (off1_p) "Hoff Hoff1".
                               iStep (wp_decl_int_arr tu _ "l0"%pstring kernel_cls "db_lits"%pstring "off"%pstring false)
                                 with "Hplits Hllits Hoff Hst"; [discriminate | reflexivity | reflexivity | lia | exact Hlk_l0i |].
                               iIntros (l0_p) "Hplits Hllits Hoff Hst Hl0".
                               iStep (wp_decl_int_arr tu _ "l1"%pstring kernel_cls "db_lits"%pstring "off1"%pstring false)
                                 with "Hplits Hllits Hoff1 Hst"; [discriminate | reflexivity | reflexivity | unfold off1; lia | exact Hlk_l1i |].
                               iIntros (l1_p) "Hplits Hllits Hoff1 Hst Hl1".
                               set (do_sw := bool_decide (l0_init = flit)).
                               set (lits_sw := if do_sw then <[Z.to_nat off1 := l0_init]> (<[Z.to_nat off := l1_init]> db_cur.(l_db_lits)) else db_cur.(l_db_lits)).
                               set (db_sw := {| kdb_num_clauses := db_cur.(kdb_num_clauses); kdb_clause_cap := db_cur.(kdb_clause_cap);
                                                kdb_num_lits := db_cur.(kdb_num_lits); kdb_lits_cap := db_cur.(kdb_lits_cap);
                                                p_cl_off := db_cur.(p_cl_off); l_cl_off := db_cur.(l_cl_off);
                                                p_cl_len := db_cur.(p_cl_len); l_cl_len := db_cur.(l_cl_len);
                                                p_cl_red := db_cur.(p_cl_red); l_cl_red := db_cur.(l_cl_red);
                                                p_cl_garb := db_cur.(p_cl_garb); l_cl_garb := db_cur.(l_cl_garb);
                                                p_cl_glue := db_cur.(p_cl_glue); l_cl_glue := db_cur.(l_cl_glue);
                                                p_cl_pos := db_cur.(p_cl_pos); l_cl_pos := db_cur.(l_cl_pos);
                                                p_remap := db_cur.(p_remap); l_remap := db_cur.(l_remap);
                                                p_db_lits := db_cur.(p_db_lits); l_db_lits := lits_sw |}).
                               set (kd_sw := {| kd_core := c_cur; kd_heur := kd_w.(kd_heur); kd_db := db_sw;
                                                kd_watch := w_cur; kd_occ := kd_w.(kd_occ); kd_ext := kd_w.(kd_ext) |}).
                               set (l0 := if do_sw then l1_init else l0_init).
                               set (l1 := if do_sw then flit else l1_init).
                               assert (Hvl0 : CdclModel.valid_lit_n N l0) by (unfold l0; destruct do_sw; [exact Hvl1_i | exact Hvl0_i]).
                               assert (Hvl1 : CdclModel.valid_lit_n N l1) by (unfold l1; destruct do_sw; [exact Hvflit | exact Hvl1_i]).
                               assert (Hsw_l0 : z_nth lits_sw off 0 = l0).
                               { unfold lits_sw, l0; destruct do_sw; [|reflexivity].
                                 rewrite z_nth_insert_ne; [|rewrite ?length_insert; unfold off1; lia..].
                                 rewrite z_nth_insert_eq; [reflexivity | lia]. }
                               assert (Hsw_l1 : z_nth lits_sw off1 0 = l1).
                               { unfold lits_sw, l1; destruct do_sw eqn:Hd; [|reflexivity].
                                 apply bool_decide_eq_true_1 in Hd; rewrite -Hd.
                                 rewrite z_nth_insert_eq; [reflexivity | rewrite ?length_insert; unfold off1; lia]. }
                               assert (Hinv_sw_pair : KernelInv F_orig kd_sw /\ ib_DbClausePerm kd0.(kd_db) db_sw).
                               { unfold kd_sw, db_sw, lits_sw; destruct do_sw eqn:Hd.
                                 - destruct (kernel_swap_clause_lits_preserves_inv F_orig kd_w cid 0 1
                                               db_cur.(l_cl_pos) w_cur Hkw Hcid_rng Hg0
                                               ltac:(unfold len, db_cur in *; lia) ltac:(unfold len, db_cur in *; lia)
                                               (dbwf_len_pos _ _ _ Hdbwf_w) (dbwf_ib_pos _ _ _ Hdbwf_w) (kinv_watch F_orig kd_w Hkw))
                                     as [Hinv_s [Hoth_s [Hi1_s Hi2_s]]].
                                   cbv zeta in Hinv_s, Hoth_s, Hi1_s, Hi2_s.
                                   change (kd_db kd_w) with db_cur in Hinv_s, Hoth_s, Hi1_s, Hi2_s.
                                   fold off in Hinv_s, Hoth_s, Hi1_s, Hi2_s.
                                   replace (off + 0) with off in Hinv_s, Hoth_s, Hi1_s, Hi2_s by lia.
                                   fold off1 l0_init l1_init in Hinv_s, Hoth_s, Hi1_s, Hi2_s.
                                   split; [exact Hinv_s|].
                                   apply (ib_DbClausePerm_trans _ db_cur _ Hkdbp).
                                   unfold ib_DbClausePerm; simpl.
                                   refine (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                                            (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl _)))))))).
                                   intros j Hj Hgj; destruct (Z.eq_dec j cid) as [-> | Hne];
                                     [refine (conj Hi2_s Hi1_s) | rewrite (Hoth_s j Hj Hne Hgj); split; intros x Hx; exact Hx].
                                 - unfold c_cur, w_cur, db_cur;
                                   destruct kd_w as [? ? [? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ?] ? ? ?];
                                   refine (conj Hkw Hkdbp). }
                               destruct Hinv_sw_pair as [Hinv_sw Hdbp_sw].
                               pose proof (kinv_db F_orig kd_sw Hinv_sw) as Hdbwf_sw;
                               change (kd_core kd_sw) with c_cur in Hdbwf_sw;
                               change (kd_db kd_sw) with db_sw in Hdbwf_sw;
                               rewrite Hkm in Hdbwf_sw;
                               pose proof (dbwf_cnt_bnd _ _ _ Hdbwf_sw);
                               pose proof (dbwf_ccap_bnd _ _ _ Hdbwf_sw);
                               pose proof (dbwf_lcnt_bnd _ _ _ Hdbwf_sw);
                               pose proof (dbwf_lcap_bnd _ _ _ Hdbwf_sw);
                               pose proof (dbwf_len_pos _ _ _ Hdbwf_sw);
                               pose proof (dbwf_len_lits _ _ _ Hdbwf_sw) as Hllits_sw;
                               change (l_db_lits db_sw) with lits_sw in Hllits_sw.
                               match goal with |- _ (wp_block _ ?rho_sw (_ :: ?ss_sw) ?K_sw) => set (ρ_sw0 := rho_sw); set (ss_sw0 := ss_sw); set (K_sw0 := K_sw) end.
                               assert (Hafter_sw0 :
                                 gd_p   |-> primR Tint 1$m (Vint (guard - 1)) **
                                 wid_p  |-> primR Tint 1$m (Vint wid) **
                                 fs_p   |-> primR Tint 1$m (Vint false_s) **
                                 fl_p   |-> primR Tint 1$m (Vint flit) **
                                 tl_p   |-> primR Tint 1$m (Vint tlit) **
                                 pidx_p |-> primR Tint 1$m (Vint p_idx) **
                                 m1_p   |-> primR Tint 1$m (Vint (-1)) **
                                 nw_p   |-> primR Tint 1$m (Vint nwid) **
                                 bl_p   |-> primR Tint 1$m (Vint blit) **
                                 cid_p  |-> primR Tint 1$m (Vint cid) **
                                 gb_p   |-> primR Tint 1$m (Vint garb) **
                                 bv_p   |-> primR Tint 1$m (Vint bval) **
                                 off_p  |-> primR Tint 1$m (Vint off) **
                                 len_p  |-> primR Tint 1$m (Vint len) **
                                 off1_p |-> primR Tint 1$m (Vint off1) **
                                 l0_p   |-> primR Tint 1$m (Vint l0) **
                                 l1_p   |-> primR Tint 1$m (Vint l1) **
                                 this   |-> structR kernel_cls 1$m **
                                 coreR this 1 c_cur ** heurR this 1 kd_w.(kd_heur) **
                                 dbR this 1 db_sw ** watchR this 1 w_cur **
                                 occR this 1 kd_w.(kd_occ) ** extR this 1 kd_w.(kd_ext) ** PostQ
                                 |-- wp_block tu ρ_sw0 ss_sw0 K_sw0).
                               { unfold ss_sw0; clear ss_sw0.
                                 iIntros "(Hgd & Hwid & Hfs & Hfl & Htl & Hpidx & Hm1 & Hnwid & Hblit & Hcid & Hgarb & Hbval & Hoff & Hlen & Hoff1 & Hl0 & Hl1 & Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext & HQ)".
                                 iStep (wp_block_if_seq_r tu _ _ _ _ _ _ (bool_decide (l1 <> flit))
                                           (l1_p |-> primR Tint 1$m (Vint l1) ** fl_p |-> primR Tint 1$m (Vint flit)))
                                   with "Hl1 Hfl";
                                   [intros ?; apply wp_cmp_locals; [reflexivity | reflexivity |
                                      unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia |
                                      unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia | reflexivity] |].
                                 iSplit; iIntros (Hl1_ne) "[Hl1 Hfl]".
                                 - set (cur_h := z_nth w_cur.(l_whead) false_s (-1)).
                                   pose proof (wwf_head_rng _ _ _ Hwwf_w false_s Hfs_b) as Hch_b; fold cur_h in Hch_b.
                                   assert (Hlk_ch : w_cur.(l_whead) !! Z.to_nat false_s = Some cur_h) by (apply lookup_lt_z_nth; lia).
                                   pose proof (watch_relink_keep_blit_wf N NC_cur w_cur wid false_s cur_h HN_b Hwwf_w ltac:(lia) Hfs_b Hch_b) as Hwwf_b3.
                                   pose proof (kernel_watch_update_preserves_inv F_orig kd_sw (watch_relink_keep_blit w_cur wid false_s cur_h) Hinv_sw ltac:(rewrite Hkm; exact Hwwf_b3)) as Hkw_b3.
                                   unfold watchR, int_arrR.
                                   iDestruct "Hwatch" as "(Hnw & Hwc & Hpwh & Hpwb & Hpwc & Hpwn & Hlwh & Hlwb & Hlwc & Hlwn)".
                                   iStep (wp_decl_int_arr tu _ "cur_h"%pstring kernel_cls "watch_head"%pstring "false_s"%pstring false)
                                     with "Hpwh Hlwh Hfs Hst"; [discriminate | reflexivity | reflexivity | lia | exact Hlk_ch |].
                                   iIntros (ch_p) "Hpwh Hlwh Hfs Hst Hch".
                                   iStep (wp_stmt_set_arr_vars tu _ kernel_cls "watch_next"%pstring "wid"%pstring "cur_h"%pstring)
                                     with "Hpwn Hlwn Hst Hwid Hch"; [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_nwid |].
                                   iIntros "Hpwn Hlwn Hst Hwid Hch".
                                   iStep (wp_stmt_set_arr_vars tu _ kernel_cls "watch_head"%pstring "false_s"%pstring "wid"%pstring)
                                     with "Hpwh Hlwh Hst Hfs Hwid"; [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_ch |].
                                   iIntros "Hpwh Hlwh Hst Hfs Hwid".
                                   iStep (wp_stmt_set_local_var tu _ "wid"%pstring "next_wid"%pstring [] _ wid_p nw_p 1 wid nwid)
                                     with "Hwid Hnwid"; [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
                                   iIntros "Hwid Hnwid". iApply wp_block_nil.
                                   iApply (Kdel_int_elim ch_p cur_h); [done|]. iFrame "Hch".
                                   iApply Kseq_elim_normal. iApply wp_block_nil.
                                   unfold K_sw0.
                                   iApply (Kdel_int_elim l1_p l1); [done|]. iFrame "Hl1".
                                   iApply (Kdel_int_elim l0_p l0); [done|]. iFrame "Hl0".
                                   iApply (Kdel_int_elim off1_p off1); [done|]. iFrame "Hoff1".
                                   iApply (Kdel_int_elim len_p len); [done|]. iFrame "Hlen".
                                   iApply (Kdel_int_elim off_p off); [done|]. iFrame "Hoff".
                                   iApply Kseq_elim_normal. iApply wp_block_nil.
                                   iApply (Kdel_int_elim bv_p bval); [done|]. iFrame "Hbval".
                                   iApply Kseq_elim_normal. iApply wp_block_nil.
                                   iApply (Kdel_int_elim gb_p garb); [done|]. iFrame "Hgarb".
                                   iApply (Kdel_int_elim cid_p cid); [done|]. iFrame "Hcid".
                                   iApply (Kdel_int_elim bl_p blit); [done|]. iFrame "Hblit".
                                   iApply (Kdel_int_elim nw_p nwid); [done|]. iFrame "Hnwid".
                                   iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
                                   unfold I_w, kernel_rawR, watchR, int_arrR; simpl.
                                   iExists {| kd_core := c_cur; kd_heur := kd_w.(kd_heur); kd_db := db_sw;
                                              kd_watch := watch_relink_keep_blit w_cur wid false_s cur_h;
                                              kd_occ := kd_w.(kd_occ); kd_ext := kd_w.(kd_ext) |}, nwid, (guard - 1).
                                   iFrame; iPureIntro; simpl.
                                   refine (conj Hkw_b3 (conj Hkm (conj Hku (conj Hkl (conj Hkts (conj Hkp (conj Ha_fl (conj Hkh (conj Hko (conj Hkext (conj Hnc_eq (conj Hnw_eq (conj Hdbp_sw _))))))))))))); lia.
                                 - apply bool_decide_eq_false_1 in Hl1_ne.
                                   assert (Hl1_eq : l1 = flit) by lia.
                                   set (v0 := assign_of_core c_cur l0).
                                   pose proof (proj1 (cwf_vals_sym _ _ Hcwf_w l0 ltac:(rewrite Hkm; exact Hvl0))) as Hv0_tri; fold v0 in Hv0_tri.
                                   iStep (wp_decl_mcall1_local _ "v0"%pstring "l0"%pstring fn_val m_val _ _
                                             this l0_p 1 1 l0 v0 (coreR this 1 c_cur) (this |-> structR kernel_cls 1$m ** coreR this 1 c_cur))
                                     with "Hst Hl0 Hcore";
                                     [discriminate | reflexivity | reflexivity | exact m_val_in_tu | reflexivity | done | |].
                                   + intros p1 Qm. iIntros "(Hst & Hp1 & Hcore & HQm)".
                                     iApply (wp_m_val this p1 1 1 1 NC_cur l0 c_cur with "[$Hst $Hcore $Hp1 HQm]");
                                       [exact Hcwf_w | rewrite Hkm; exact Hvl0 |].
                                     iIntros (rp) "Hst Hcore Hp1 Hrp". iApply ("HQm" with "Hp1 [$Hst $Hcore] Hrp").
                                   + iIntros (v0_p) "[Hst Hcore] Hl0 Hv0".
                                     iStep (wp_block_if_seq_r tu _ _ _ _ _ _ (bool_decide (v0 > 0))
                                               (v0_p |-> primR Tint 1$m (Vint v0))) with "Hv0";
                                       [intros ?; apply wp_cmp_local_const;
                                          [reflexivity | destruct Hv0_tri as [-> | [-> | ->]]; unfold int_bound; lia | exact int_bound_0 | reflexivity] |].
                                     iSplit; iIntros (Hv0_gt) "Hv0".
                                     * set (cur_h := z_nth w_cur.(l_whead) false_s (-1)).
                                       pose proof (wwf_head_rng _ _ _ Hwwf_w false_s Hfs_b) as Hch_b; fold cur_h in Hch_b.
                                       assert (Hlk_ch : w_cur.(l_whead) !! Z.to_nat false_s = Some cur_h) by (apply lookup_lt_z_nth; lia).
                                       pose proof (watch_relink_wf N NC_cur w_cur wid false_s l0 cur_h HN_b Hwwf_w ltac:(lia) Hfs_b Hvl0 Hch_b) as Hwwf_b4.
                                       pose proof (kernel_watch_update_preserves_inv F_orig kd_sw (watch_relink w_cur wid false_s l0 cur_h) Hinv_sw ltac:(rewrite Hkm; exact Hwwf_b4)) as Hkw_b4.
                                       unfold watchR, int_arrR.
                                       iDestruct "Hwatch" as "(Hnw & Hwc & Hpwh & Hpwb & Hpwc & Hpwn & Hlwh & Hlwb & Hlwc & Hlwn)".
                                       iStep (wp_stmt_set_arr_vars tu _ kernel_cls "watch_blit"%pstring "wid"%pstring "l0"%pstring)
                                         with "Hpwb Hlwb Hst Hwid Hl0"; [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_blit |].
                                       iIntros "Hpwb Hlwb Hst Hwid Hl0".
                                       iStep (wp_decl_int_arr tu _ "cur_h"%pstring kernel_cls "watch_head"%pstring "false_s"%pstring false)
                                         with "Hpwh Hlwh Hfs Hst"; [discriminate | reflexivity | reflexivity | lia | exact Hlk_ch |].
                                       iIntros (ch_p) "Hpwh Hlwh Hfs Hst Hch".
                                       iStep (wp_stmt_set_arr_vars tu _ kernel_cls "watch_next"%pstring "wid"%pstring "cur_h"%pstring)
                                         with "Hpwn Hlwn Hst Hwid Hch"; [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_nwid |].
                                       iIntros "Hpwn Hlwn Hst Hwid Hch".
                                       iStep (wp_stmt_set_arr_vars tu _ kernel_cls "watch_head"%pstring "false_s"%pstring "wid"%pstring)
                                         with "Hpwh Hlwh Hst Hfs Hwid"; [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_ch |].
                                       iIntros "Hpwh Hlwh Hst Hfs Hwid".
                                       iStep (wp_stmt_set_local_var tu _ "wid"%pstring "next_wid"%pstring [] _ wid_p nw_p 1 wid nwid)
                                         with "Hwid Hnwid"; [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
                                       iIntros "Hwid Hnwid". iApply wp_block_nil.
                                       iApply (Kdel_int_elim ch_p cur_h); [done|]. iFrame "Hch".
                                       iApply Kseq_elim_normal. iApply wp_block_nil.
                                       iApply (Kdel_int_elim v0_p v0); [done|]. iFrame "Hv0".
                                       iApply Kseq_elim_normal. iApply wp_block_nil. unfold K_sw0.
                                       iApply (Kdel_int_elim l1_p l1); [done|]. iFrame "Hl1".
                                       iApply (Kdel_int_elim l0_p l0); [done|]. iFrame "Hl0".
                                       iApply (Kdel_int_elim off1_p off1); [done|]. iFrame "Hoff1".
                                       iApply (Kdel_int_elim len_p len); [done|]. iFrame "Hlen".
                                       iApply (Kdel_int_elim off_p off); [done|]. iFrame "Hoff".
                                       iApply Kseq_elim_normal. iApply wp_block_nil.
                                       iApply (Kdel_int_elim bv_p bval); [done|]. iFrame "Hbval".
                                       iApply Kseq_elim_normal. iApply wp_block_nil.
                                       iApply (Kdel_int_elim gb_p garb); [done|]. iFrame "Hgarb".
                                       iApply (Kdel_int_elim cid_p cid); [done|]. iFrame "Hcid".
                                       iApply (Kdel_int_elim bl_p blit); [done|]. iFrame "Hblit".
                                       iApply (Kdel_int_elim nw_p nwid); [done|]. iFrame "Hnwid".
                                       iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
                                       unfold I_w, kernel_rawR, watchR, int_arrR; simpl.
                                       iExists {| kd_core := c_cur; kd_heur := kd_w.(kd_heur); kd_db := db_sw;
                                                  kd_watch := watch_relink w_cur wid false_s l0 cur_h;
                                                  kd_occ := kd_w.(kd_occ); kd_ext := kd_w.(kd_ext) |}, nwid, (guard - 1).
                                       iFrame; iPureIntro; simpl.
                                       refine (conj Hkw_b4 (conj Hkm (conj Hku (conj Hkl (conj Hkts (conj Hkp (conj Ha_fl (conj Hkh (conj Hko (conj Hkext (conj Hnc_eq (conj Hnw_eq (conj Hdbp_sw _))))))))))))); lia.
                                     * apply bool_decide_eq_false_1 in Hv0_gt.
                                       set (sp0 := z_nth db_sw.(l_cl_pos) cid 0).
                                       assert (Hlk_sp0 : db_sw.(l_cl_pos) !! Z.to_nat cid = Some sp0)
                                         by (apply lookup_lt_z_nth; pose proof (dbwf_len_pos _ _ _ Hdbwf_sw); unfold db_sw, NC_cur in *; simpl in *; lia).
                                       assert (Hib_sp0 : int_bound sp0)
                                         by (unfold sp0; eapply Forall_z_nth; [exact (dbwf_ib_pos _ _ _ Hdbwf_sw) | pose proof (dbwf_len_pos _ _ _ Hdbwf_sw); unfold db_sw, NC_cur in *; simpl in *; lia]).
                                       unfold dbR, int_arrR.
                                       iDestruct "Hdb" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
                                       iStep (wp_decl_int_arr tu _ "start_pos"%pstring kernel_cls "cl_pos"%pstring "cid"%pstring false)
                                         with "Hppos Hlpos Hcid Hst"; [discriminate | reflexivity | reflexivity | lia | exact Hlk_sp0 |].
                                       iIntros (sp_p) "Hppos Hlpos Hcid Hst Hsp".
                                       set (sp1 := if sp0 <? 2 then 2 else sp0).
                                       set (sp2 := if len <? sp1 then 2 else sp1).
                                       assert (Hsp1_b : 2 <= sp1 /\ int_bound sp1)
                                         by (unfold sp1; destruct (Z.ltb_spec sp0 2); [refine (conj ltac:(lia) int_bound_2) | refine (conj ltac:(lia) Hib_sp0)]).
                                       assert (Hsp2_b : 2 <= sp2 <= len)
                                         by (unfold sp2; destruct (Z.ltb_spec len sp1); lia).
                                       match goal with |- _ (wp_block _ ?rho_sp (_ :: _ :: ?ss_sp) ?K_sp) => set (ρ_sp2 := rho_sp); set (ss_sp2 := ss_sp); set (K_sp2 := K_sp) end.
                                       assert (Hafter_sp2 :
                                         gd_p   |-> primR Tint 1$m (Vint (guard - 1)) **
                                         wid_p  |-> primR Tint 1$m (Vint wid) **
                                         fs_p   |-> primR Tint 1$m (Vint false_s) **
                                         fl_p   |-> primR Tint 1$m (Vint flit) **
                                         tl_p   |-> primR Tint 1$m (Vint tlit) **
                                         pidx_p |-> primR Tint 1$m (Vint p_idx) **
                                         m1_p   |-> primR Tint 1$m (Vint (-1)) **
                                         nw_p   |-> primR Tint 1$m (Vint nwid) **
                                         bl_p   |-> primR Tint 1$m (Vint blit) **
                                         cid_p  |-> primR Tint 1$m (Vint cid) **
                                         gb_p   |-> primR Tint 1$m (Vint garb) **
                                         bv_p   |-> primR Tint 1$m (Vint bval) **
                                         off_p  |-> primR Tint 1$m (Vint off) **
                                         len_p  |-> primR Tint 1$m (Vint len) **
                                         off1_p |-> primR Tint 1$m (Vint off1) **
                                         l0_p   |-> primR Tint 1$m (Vint l0) **
                                         l1_p   |-> primR Tint 1$m (Vint l1) **
                                         v0_p   |-> primR Tint 1$m (Vint v0) **
                                         sp_p   |-> primR Tint 1$m (Vint sp2) **
                                         this   |-> structR kernel_cls 1$m **
                                         coreR this 1 c_cur ** heurR this 1 kd_w.(kd_heur) **
                                         dbR this 1 db_sw ** watchR this 1 w_cur **
                                         occR this 1 kd_w.(kd_occ) ** extR this 1 kd_w.(kd_ext) ** PostQ
                                         |-- wp_block tu ρ_sp2 ss_sp2 K_sp2).
                                       { unfold ss_sp2; clear ss_sp2.
                                         iIntros "(Hgd & Hwid & Hfs & Hfl & Htl & Hpidx & Hm1 & Hnwid & Hblit & Hcid & Hgarb & Hbval & Hoff & Hlen & Hoff1 & Hl0 & Hl1 & Hv0 & Hsp & Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext & HQ)".
                                         destruct (dbwf_active _ _ _ Hdbwf_sw cid Hcid_rng Hg0) as [Hoff_sw [Hlen_sw [Hend_sw Hcl_v_sw]]].
                                         change (z_nth (l_cl_off db_sw) cid 0) with off in Hoff_sw, Hend_sw, Hcl_v_sw.
                                         change (z_nth (l_cl_len db_sw) cid 0) with len in Hlen_sw, Hend_sw, Hcl_v_sw.
                                         iApply (wp_decl_int_neg_const tu); [exact int_bound_1 | exact int_bound_m1 |].
                                         iIntros (fk_p) "Hfk".
                                         iStep (wp_decl_int_var _ "k"%pstring "start_pos"%pstring _ _ sp_p 1 sp2) with "Hsp";
                                           [discriminate | reflexivity |].
                                         iIntros (k_p) "Hsp Hk".
                                         iApply (ib_prop_scan_loop _ "len"%pstring _ _ this k_p fk_p off_p len_p
                                                   N NC_cur off len sp2 len (elim_of_core c_cur) c_cur db_sw
                                                   with "[$Hk $Hfk $Hoff $Hlen $Hst $Hcore $Hdb Hsp Hv0 Hl1 Hl0 Hoff1 Hbval Hgarb Hcid Hblit Hnwid Hgd Hwid Hfs Hfl Htl Hpidx Hm1 Hheur Hwatch Hocc Hext HQ]");
                                           [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity |
                                            discriminate | discriminate | discriminate | discriminate | discriminate |
                                            exact Hcwf_w | exact Hkm | exact Hdbwf_sw | reflexivity |
                                            exact Hoff_sw | exact Hlen_sw | exact Hend_sw | exact Hcl_v_sw |
                                            lia | lia |].
                                         iIntros (k1_fin fk1 [Hib_k1 Hfk1_c]) "Hk Hfk Hoff Hlen Hst Hcore Hdb".
                                         match goal with |- _ (wp_block _ ?rho_fk (_ :: ?ss_fk) ?K_fk) => set (ρ_fk0 := rho_fk); set (ss_fk0 := ss_fk); set (K_fk0 := K_fk) end.
                                         assert (Hafter_scans : forall (fk k_fin : Z),
                                           int_bound k_fin ->
                                           ((fk = -1 /\ forall j : Z, 2 <= j < len -> assign_of_core c_cur (z_nth lits_sw (off + j) 0) = -1) \/
                                            (2 <= fk < len)) ->
                                           gd_p   |-> primR Tint 1$m (Vint (guard - 1)) **
                                           wid_p  |-> primR Tint 1$m (Vint wid) **
                                           fs_p   |-> primR Tint 1$m (Vint false_s) **
                                           fl_p   |-> primR Tint 1$m (Vint flit) **
                                           tl_p   |-> primR Tint 1$m (Vint tlit) **
                                           pidx_p |-> primR Tint 1$m (Vint p_idx) **
                                           m1_p   |-> primR Tint 1$m (Vint (-1)) **
                                           nw_p   |-> primR Tint 1$m (Vint nwid) **
                                           bl_p   |-> primR Tint 1$m (Vint blit) **
                                           cid_p  |-> primR Tint 1$m (Vint cid) **
                                           gb_p   |-> primR Tint 1$m (Vint garb) **
                                           bv_p   |-> primR Tint 1$m (Vint bval) **
                                           off_p  |-> primR Tint 1$m (Vint off) **
                                           len_p  |-> primR Tint 1$m (Vint len) **
                                           off1_p |-> primR Tint 1$m (Vint off1) **
                                           l0_p   |-> primR Tint 1$m (Vint l0) **
                                           l1_p   |-> primR Tint 1$m (Vint l1) **
                                           v0_p   |-> primR Tint 1$m (Vint v0) **
                                           sp_p   |-> primR Tint 1$m (Vint sp2) **
                                           fk_p   |-> primR Tint 1$m (Vint fk) **
                                           k_p    |-> primR Tint 1$m (Vint k_fin) **
                                           this   |-> structR kernel_cls 1$m **
                                           coreR this 1 c_cur ** heurR this 1 kd_w.(kd_heur) **
                                           dbR this 1 db_sw ** watchR this 1 w_cur **
                                           occR this 1 kd_w.(kd_occ) ** extR this 1 kd_w.(kd_ext) ** PostQ
                                           |-- wp_block tu ρ_fk0 ss_fk0 K_fk0).
                                         { unfold ss_fk0; clear ss_fk0.
                                           intros fk k_fin Hib_k Hfk_cases.
                                           iIntros "(Hgd & Hwid & Hfs & Hfl & Htl & Hpidx & Hm1 & Hnwid & Hblit & Hcid & Hgarb & Hbval & Hoff & Hlen & Hoff1 & Hl0 & Hl1 & Hv0 & Hsp & Hfk & Hk & Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext & HQ)".
                                           assert (Hib_fk : int_bound fk)
                                             by (destruct Hfk_cases as [[-> _] | ?]; unfold int_bound, MAX_KERNEL_VARS in *; lia).
                                           iStep (wp_block_if_seq_r tu _ _ _ _ _ _ (bool_decide (fk >= 2))
                                                     (fk_p |-> primR Tint 1$m (Vint fk))) with "Hfk";
                                             [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_fk | exact int_bound_2 | reflexivity] |].
                                           iSplit; iIntros (Hfk_ge2) "Hfk".
                                           - apply bool_decide_eq_true_1 in Hfk_ge2.
                                             destruct Hfk_cases as [[-> _] | Hfk_rng]; [lia|].
                                             set (fp := off + fk).
                                             set (nwlit := z_nth lits_sw fp 0).
                                             assert (Hlk_fp : lits_sw !! Z.to_nat fp = Some nwlit)
                                               by (pose proof (dbwf_len_lits _ _ _ Hdbwf_sw); apply lookup_lt_z_nth; unfold fp; lia).
                                             assert (Hlk_o1 : lits_sw !! Z.to_nat off1 = Some flit)
                                               by (pose proof (dbwf_len_lits _ _ _ Hdbwf_sw); rewrite -Hl1_eq -Hsw_l1; apply lookup_lt_z_nth; unfold off1; lia).
                                             assert (Hv_nwlit : CdclModel.valid_lit_n N nwlit)
                                               by (rewrite List.Forall_forall in Hcl_v_sw; exact (proj1 (Hcl_v_sw nwlit (lookup_in_z_slice lits_sw off len fk nwlit Hoff_sw ltac:(lia) Hlk_fp)))).
                                             set (new_s := CdclModel.model_lit_index nwlit).
                                             pose proof (CdclModel.model_lit_index_bounds N nwlit Hv_nwlit) as Hns_b; fold new_s in Hns_b.
                                             set (new_h := z_nth w_cur.(l_whead) new_s (-1)).
                                             pose proof (wwf_head_rng _ _ _ Hwwf_w new_s Hns_b) as Hnh_b; fold new_h in Hnh_b.
                                             assert (Hlk_nh : w_cur.(l_whead) !! Z.to_nat new_s = Some new_h) by (apply lookup_lt_z_nth; lia).
                                             set (pos_b5 := <[Z.to_nat cid := fk]> db_sw.(l_cl_pos)).
                                             set (w_b5 := watch_relink w_cur wid new_s l0 new_h).
                                             pose proof (watch_relink_wf N NC_cur w_cur wid new_s l0 new_h HN_b Hwwf_w ltac:(lia) Hns_b Hvl0 Hnh_b) as Hwwf_b5.
                                             assert (Hlpos_b5 : Z.of_nat (length pos_b5) = db_sw.(kdb_clause_cap))
                                               by (unfold pos_b5; rewrite length_insert; exact (dbwf_len_pos _ _ _ Hdbwf_sw)).
                                             assert (Hibpos_b5 : List.Forall int_bound pos_b5)
                                               by (unfold pos_b5; apply Forall_insert_Z; [exact (dbwf_ib_pos _ _ _ Hdbwf_sw) | exact Hib_fk]).
                                             destruct (kernel_swap_clause_lits_preserves_inv F_orig kd_sw cid 1 fk
                                                         pos_b5 w_b5 Hinv_sw Hcid_rng Hg0
                                                         ltac:(unfold len, kd_sw, db_sw, db_cur in *; simpl in *; lia)
                                                         ltac:(unfold len, kd_sw, db_sw, db_cur in *; simpl in *; lia)
                                                         Hlpos_b5 Hibpos_b5 ltac:(rewrite Hkm; exact Hwwf_b5))
                                               as [Hinv_b5 [Hoth_b5 [Hi1_b5 Hi2_b5]]].
                                             cbv zeta in Hinv_b5, Hoth_b5, Hi1_b5, Hi2_b5.
                                             change (kd_core kd_sw) with c_cur in Hinv_b5, Hoth_b5, Hi1_b5, Hi2_b5;
                                             change (kd_db kd_sw) with db_sw in Hinv_b5, Hoth_b5, Hi1_b5, Hi2_b5.
                                             change (z_nth (l_cl_off db_sw) cid 0) with off in Hinv_b5, Hoth_b5, Hi1_b5, Hi2_b5.
                                             change (l_db_lits db_sw) with lits_sw in Hinv_b5, Hoth_b5, Hi1_b5, Hi2_b5.
                                             fold off1 fp nwlit in Hinv_b5, Hoth_b5, Hi1_b5, Hi2_b5.
                                             rewrite !Hsw_l1 !Hl1_eq in Hinv_b5 Hoth_b5 Hi1_b5 Hi2_b5.
                                             assert (Hdbp_b5 : ib_DbClausePerm db_sw
                                               {| kdb_num_clauses := db_sw.(kdb_num_clauses); kdb_clause_cap := db_sw.(kdb_clause_cap);
                                                  kdb_num_lits := db_sw.(kdb_num_lits); kdb_lits_cap := db_sw.(kdb_lits_cap);
                                                  p_cl_off := db_sw.(p_cl_off); l_cl_off := db_sw.(l_cl_off);
                                                  p_cl_len := db_sw.(p_cl_len); l_cl_len := db_sw.(l_cl_len);
                                                  p_cl_red := db_sw.(p_cl_red); l_cl_red := db_sw.(l_cl_red);
                                                  p_cl_garb := db_sw.(p_cl_garb); l_cl_garb := db_sw.(l_cl_garb);
                                                  p_cl_glue := db_sw.(p_cl_glue); l_cl_glue := db_sw.(l_cl_glue);
                                                  p_cl_pos := db_sw.(p_cl_pos); l_cl_pos := pos_b5;
                                                  p_remap := db_sw.(p_remap); l_remap := db_sw.(l_remap);
                                                  p_db_lits := db_sw.(p_db_lits);
                                                  l_db_lits := <[Z.to_nat fp := flit]> (<[Z.to_nat off1 := nwlit]> lits_sw) |}).
                                             { unfold ib_DbClausePerm; simpl.
                                               refine (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                                                        (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl _)))))))).
                                               intros j Hj Hgj; destruct (Z.eq_dec j cid) as [-> | Hne];
                                                 [refine (conj Hi2_b5 Hi1_b5) | rewrite (Hoth_b5 j Hj Hne Hgj); split; intros x Hx; exact Hx]. }
                                             assert (Hlk_fp2 : (<[Z.to_nat off1 := nwlit]> lits_sw) !! Z.to_nat fp = Some nwlit)
                                               by (rewrite list_lookup_insert_ne; [exact Hlk_fp | unfold off1, fp; lia]).
                                             unfold dbR, watchR, int_arrR.
                                             iDestruct "Hdb" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
                                             iDestruct "Hwatch" as "(Hnw & Hwc & Hpwh & Hpwb & Hpwc & Hpwn & Hlwh & Hlwb & Hlwc & Hlwn)".
                                             iStep (wp_decl_int_op_vars tu _ "fp"%pstring "off"%pstring "found_k"%pstring Badd _ _
                                                       off_p fk_p 1 1 off fk fp) with "Hoff Hfk";
                                               [discriminate | discriminate | reflexivity | reflexivity |
                                                unfold int_bound, MAX_ARENA_CAP in *; lia | exact Hib_fk |
                                                unfold fp, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
                                             iIntros (fp_p) "Hoff Hfk Hfp".
                                             iStep (wp_decl_int_arr tu _ "new_wlit"%pstring kernel_cls "db_lits"%pstring "fp"%pstring false)
                                               with "Hplits Hllits Hfp Hst"; [discriminate | reflexivity | reflexivity | unfold fp; lia | exact Hlk_fp |].
                                             iIntros (nwl_p) "Hplits Hllits Hfp Hst Hnwl".
                                             iStep (wp_stmt_set_arr_vars tu _ kernel_cls "db_lits"%pstring "off1"%pstring "new_wlit"%pstring)
                                               with "Hplits Hllits Hst Hoff1 Hnwl"; [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | unfold off1; lia | exact Hlk_o1 |].
                                             iIntros "Hplits Hllits Hst Hoff1 Hnwl".
                                             iStep (wp_stmt_set_arr_vars tu _ kernel_cls "db_lits"%pstring "fp"%pstring "false_lit"%pstring)
                                               with "Hplits Hllits Hst Hfp Hfl"; [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | unfold fp; lia | exact Hlk_fp2 |].
                                             iIntros "Hplits Hllits Hst Hfp Hfl".
                                             iStep (wp_stmt_set_arr_vars tu _ kernel_cls "cl_pos"%pstring "cid"%pstring "found_k"%pstring)
                                               with "Hppos Hlpos Hst Hcid Hfk"; [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_sp0 |].
                                             iIntros "Hppos Hlpos Hst Hcid Hfk".
                                             iStep (wp_decl_mcall1_local _ "new_s"%pstring "new_wlit"%pstring fn_lit_index m_lit_index _ _
                                                       this nwl_p 1 1 nwlit new_s emp (this |-> structR kernel_cls 1$m))
                                               with "Hst Hnwl"; [discriminate | reflexivity | reflexivity | exact m_lit_index_in_tu | reflexivity | done | |].
                                             + intros p1 Qm. iIntros "(Hst & Hp1 & _ & HQm)".
                                               iApply (wp_m_lit_index this p1 1 nwlit with "[$Hp1 Hst HQm]");
                                                 [unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia|].
                                               iIntros (rp) "Hp1 Hrp". iApply ("HQm" with "Hp1 Hst Hrp").
                                             + iSplitR; [done|]. iIntros (ns_p) "Hst Hnwl Hns".
                                               iStep (wp_decl_int_arr tu _ "new_h"%pstring kernel_cls "watch_head"%pstring "new_s"%pstring false)
                                                 with "Hpwh Hlwh Hns Hst"; [discriminate | reflexivity | reflexivity | lia | exact Hlk_nh |].
                                               iIntros (nh_p) "Hpwh Hlwh Hns Hst Hnh".
                                               iStep (wp_stmt_set_arr_vars tu _ kernel_cls "watch_blit"%pstring "wid"%pstring "l0"%pstring)
                                                 with "Hpwb Hlwb Hst Hwid Hl0"; [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_blit |].
                                               iIntros "Hpwb Hlwb Hst Hwid Hl0".
                                               iStep (wp_stmt_set_arr_vars tu _ kernel_cls "watch_next"%pstring "wid"%pstring "new_h"%pstring)
                                                 with "Hpwn Hlwn Hst Hwid Hnh"; [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_nwid |].
                                               iIntros "Hpwn Hlwn Hst Hwid Hnh".
                                               iStep (wp_stmt_set_arr_vars tu _ kernel_cls "watch_head"%pstring "new_s"%pstring "wid"%pstring)
                                                 with "Hpwh Hlwh Hst Hns Hwid"; [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_nh |].
                                               iIntros "Hpwh Hlwh Hst Hns Hwid".
                                               iStep (wp_stmt_set_local_var tu _ "wid"%pstring "next_wid"%pstring [] _ wid_p nw_p 1 wid nwid)
                                                 with "Hwid Hnwid"; [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
                                               iIntros "Hwid Hnwid". iApply wp_block_nil.
                                               iApply (Kdel_int_elim nh_p new_h); [done|]. iFrame "Hnh".
                                               iApply (Kdel_int_elim ns_p new_s); [done|]. iFrame "Hns".
                                               iApply (Kdel_int_elim nwl_p nwlit); [done|]. iFrame "Hnwl".
                                               iApply (Kdel_int_elim fp_p fp); [done|]. iFrame "Hfp".
                                               iApply Kseq_elim_normal. iApply wp_block_nil. unfold K_fk0, K_sp2, K_sw0.
                                               iApply (Kdel_int_elim k_p k_fin); [done|]. iFrame "Hk".
                                               iApply (Kdel_int_elim fk_p fk); [done|]. iFrame "Hfk".
                                               iApply (Kdel_int_elim sp_p sp2); [done|]. iFrame "Hsp".
                                               iApply Kseq_elim_normal. iApply wp_block_nil.
                                               iApply (Kdel_int_elim v0_p v0); [done|]. iFrame "Hv0".
                                               iApply Kseq_elim_normal. iApply wp_block_nil.
                                               iApply (Kdel_int_elim l1_p l1); [done|]. iFrame "Hl1".
                                               iApply (Kdel_int_elim l0_p l0); [done|]. iFrame "Hl0".
                                               iApply (Kdel_int_elim off1_p off1); [done|]. iFrame "Hoff1".
                                               iApply (Kdel_int_elim len_p len); [done|]. iFrame "Hlen".
                                               iApply (Kdel_int_elim off_p off); [done|]. iFrame "Hoff".
                                               iApply Kseq_elim_normal. iApply wp_block_nil.
                                               iApply (Kdel_int_elim bv_p bval); [done|]. iFrame "Hbval".
                                               iApply Kseq_elim_normal. iApply wp_block_nil.
                                               iApply (Kdel_int_elim gb_p garb); [done|]. iFrame "Hgarb".
                                               iApply (Kdel_int_elim cid_p cid); [done|]. iFrame "Hcid".
                                               iApply (Kdel_int_elim bl_p blit); [done|]. iFrame "Hblit".
                                               iApply (Kdel_int_elim nw_p nwid); [done|]. iFrame "Hnwid".
                                               iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
                                               unfold I_w.
                                               iExists _, nwid, (guard - 1).
                                               iSplitR.
                                               { iPureIntro; simpl.
                                                 refine (conj Hinv_b5 (conj Hkm (conj Hku (conj Hkl (conj Hkts (conj Hkp (conj Ha_fl (conj Hkh (conj Hko (conj Hkext (conj Hnc_eq (conj Hnw_eq (conj (ib_DbClausePerm_trans _ _ _ Hdbp_sw Hdbp_b5) _))))))))))))); lia. }
                                               unfold kernel_rawR, dbR, watchR, int_arrR, pos_b5, w_b5, db_sw, watch_relink; simpl.
                                               iFrame.
                                           - apply bool_decide_eq_false_1 in Hfk_ge2.
                                             destruct Hfk_cases as [[-> Hall_ge2] | Hbad]; [|lia].
                                             set (cur_h := z_nth w_cur.(l_whead) false_s (-1)).
                                             pose proof (wwf_head_rng _ _ _ Hwwf_w false_s Hfs_b) as Hch_b; fold cur_h in Hch_b.
                                             assert (Hlk_ch : w_cur.(l_whead) !! Z.to_nat false_s = Some cur_h) by (apply lookup_lt_z_nth; lia).
                                             set (w_b6 := watch_relink w_cur wid false_s l0 cur_h).
                                             pose proof (watch_relink_wf N NC_cur w_cur wid false_s l0 cur_h HN_b Hwwf_w ltac:(lia) Hfs_b Hvl0 Hch_b) as Hwwf_b6.
                                             pose proof (kernel_watch_update_preserves_inv F_orig kd_sw w_b6 Hinv_sw ltac:(rewrite Hkm; exact Hwwf_b6)) as Hkw_b6.
                                             unfold watchR, int_arrR.
                                             iDestruct "Hwatch" as "(Hnw & Hwc & Hpwh & Hpwb & Hpwc & Hpwn & Hlwh & Hlwb & Hlwc & Hlwn)".
                                             iStep (wp_decl_int_arr tu _ "cur_h"%pstring kernel_cls "watch_head"%pstring "false_s"%pstring false)
                                               with "Hpwh Hlwh Hfs Hst"; [discriminate | reflexivity | reflexivity | lia | exact Hlk_ch |].
                                             iIntros (ch_p) "Hpwh Hlwh Hfs Hst Hch".
                                             iStep (wp_stmt_set_arr_vars tu _ kernel_cls "watch_blit"%pstring "wid"%pstring "l0"%pstring)
                                               with "Hpwb Hlwb Hst Hwid Hl0"; [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_blit |].
                                             iIntros "Hpwb Hlwb Hst Hwid Hl0".
                                             iStep (wp_stmt_set_arr_vars tu _ kernel_cls "watch_next"%pstring "wid"%pstring "cur_h"%pstring)
                                               with "Hpwn Hlwn Hst Hwid Hch"; [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_nwid |].
                                             iIntros "Hpwn Hlwn Hst Hwid Hch".
                                             iStep (wp_stmt_set_arr_vars tu _ kernel_cls "watch_head"%pstring "false_s"%pstring "wid"%pstring)
                                               with "Hpwh Hlwh Hst Hfs Hwid"; [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_ch |].
                                             iIntros "Hpwh Hlwh Hst Hfs Hwid".
                                             iStep (wp_block_if_seq_r tu _ _ _ _ _ _ (bool_decide (v0 < 0))
                                                       (v0_p |-> primR Tint 1$m (Vint v0))) with "Hv0";
                                               [intros ?; apply wp_cmp_local_const;
                                                  [reflexivity | destruct Hv0_tri as [-> | [-> | ->]]; unfold int_bound; lia | exact int_bound_0 | reflexivity] |].
                                             iSplit; iIntros (Hv0_lt) "Hv0".
                                             + apply bool_decide_eq_true_1 in Hv0_lt.
                                               assert (Hv0_m1 : assign_of_core c_cur l0 = -1) by (unfold v0 in Hv0_lt; destruct Hv0_tri as [He | [He | He]]; lia).
                                               assert (Hall_cid_false : List.Forall (fun q => assign_of_core c_cur q = -1) (clause_of_db db_sw cid)).
                                               { apply List.Forall_forall; intros q Hq_in.
                                                 unfold clause_of_db in Hq_in;
                                                   change (z_nth (l_cl_off db_sw) cid 0) with off in Hq_in;
                                                   change (z_nth (l_cl_len db_sw) cid 0) with len in Hq_in;
                                                   change (l_db_lits db_sw) with lits_sw in Hq_in.
                                                 apply In_iff_lookup in Hq_in as [idx Hidx].
                                                 pose proof (lookup_lt_Some _ _ _ Hidx) as Hidx_lt.
                                                 pose proof (dbwf_len_lits _ _ _ Hdbwf_sw).
                                                 rewrite (z_slice_length lits_sw off len Hoff_sw ltac:(lia) ltac:(lia)) in Hidx_lt.
                                                 unfold z_slice in Hidx; rewrite lookup_take_lt in Hidx; [|exact Hidx_lt]; rewrite lookup_drop in Hidx.
                                                 assert (Hq_znth : z_nth lits_sw (off + Z.of_nat idx) 0 = q)
                                                   by (apply z_nth_lookup; [lia | replace (Z.to_nat (off + Z.of_nat idx)) with (Z.to_nat off + idx)%nat by lia; exact Hidx]).
                                                 rewrite -Hq_znth.
                                                 destruct idx as [|[|idx']];
                                                   [replace (off + Z.of_nat 0) with off by lia; rewrite Hsw_l0; exact Hv0_m1 |
                                                    change (off + Z.of_nat 1) with off1; rewrite Hsw_l1 Hl1_eq; exact Ha_fl |
                                                    exact (Hall_ge2 (Z.of_nat (S (S idx'))) ltac:(lia))]. }
                                               iStep (wp_decl_int_var _ "rem"%pstring "next_wid"%pstring _ _ nw_p 1 nwid) with "Hnwid";
                                                 [discriminate | reflexivity |].
                                               iIntros (rem_p) "Hnwid Hrem".
                                               iStep (wp_decl_int_field tu _ "g2"%pstring kernel_cls "num_watches"%pstring _ _ this 1 1 w_cur.(kw_num_watches))
                                                 with "Hnw Hst"; [reflexivity|].
                                               iIntros (g2_p) "Hnw Hst Hg2".
                                               iApply (ib_prop_rem_relink _ _ _ this rem_p g2_p fs_p N NC_cur false_s nwid w_b6
                                                         with "[$Hrem $Hg2 $Hfs $Hst Hnw Hwc Hpwh Hpwb Hpwc Hpwn Hlwh Hlwb Hlwc Hlwn Hcid Hch Hk Hfk Hsp Hv0 Hl1 Hl0 Hoff1 Hlen Hoff Hbval Hgarb Hblit Hnwid Hgd Hwid Hfl Htl Hpidx Hm1 Hcore Hheur Hdb Hocc Hext HQ]");
                                                 [reflexivity | reflexivity | reflexivity | reflexivity | exact HN_b | exact Hfs_b | exact Hwwf_b6 | unfold w_b6, watch_relink; simpl; lia |].
                                               iSplitL "Hnw Hwc Hpwh Hpwb Hpwc Hpwn Hlwh Hlwb Hlwc Hlwn";
                                                 [unfold watchR, w_b6, int_arrR; simpl; iFrame|].
                                               iIntros (w_r rem_f g2_f Hwwf_r) "Hrem Hg2 Hfs Hst Hwatch".
                                               pose proof (kernel_watch_update_preserves_inv F_orig kd_sw w_r Hinv_sw ltac:(rewrite Hkm; exact Hwwf_r)) as Hinv_fin.
                                               iStep (wp_return_int_var _ "cid"%pstring _ _ cid_p 1 cid) with "Hcid"; [reflexivity | reflexivity |].
                                               iIntros (rp) "Hcid Hrp".
                                               iApply (Kdel_int_elim g2_p g2_f); [done|]. iFrame "Hg2".
                                               iApply (Kdel_int_elim rem_p rem_f); [done|]. iFrame "Hrem".
                                               iApply Kseq_elim_ret_val.
                                               iApply (Kdel_int_elim ch_p cur_h); [done|]. iFrame "Hch".
                                               iApply Kseq_elim_ret_val. unfold K_fk0, K_sp2, K_sw0.
                                               iApply (Kdel_int_elim k_p k_fin); [done|]. iFrame "Hk".
                                               iApply (Kdel_int_elim fk_p (-1)); [done|]. iFrame "Hfk".
                                               iApply (Kdel_int_elim sp_p sp2); [done|]. iFrame "Hsp".
                                               iApply Kseq_elim_ret_val.
                                               iApply (Kdel_int_elim v0_p v0); [done|]. iFrame "Hv0".
                                               iApply Kseq_elim_ret_val.
                                               iApply (Kdel_int_elim l1_p l1); [done|]. iFrame "Hl1".
                                               iApply (Kdel_int_elim l0_p l0); [done|]. iFrame "Hl0".
                                               iApply (Kdel_int_elim off1_p off1); [done|]. iFrame "Hoff1".
                                               iApply (Kdel_int_elim len_p len); [done|]. iFrame "Hlen".
                                               iApply (Kdel_int_elim off_p off); [done|]. iFrame "Hoff".
                                               iApply Kseq_elim_ret_val.
                                               iApply (Kdel_int_elim bv_p bval); [done|]. iFrame "Hbval".
                                               iApply Kseq_elim_ret_val.
                                               iApply (Kdel_int_elim gb_p garb); [done|]. iFrame "Hgarb".
                                               iApply (Kdel_int_elim cid_p cid); [done|]. iFrame "Hcid".
                                               iApply (Kdel_int_elim bl_p blit); [done|]. iFrame "Hblit".
                                               iApply (Kdel_int_elim nw_p nwid); [done|]. iFrame "Hnwid".
                                               iApply Kseq_elim_ret_val. iApply Kloop_elim_ret_val. iApply Kseq_elim_ret_val.
                                               iApply (Kdel_int_elim gd_p (guard - 1)); [done|]. iFrame "Hgd".
                                               iApply (Kdel_int_elim wid_p wid); [done|]. iFrame "Hwid".
                                               iApply (Kdel_int_elim fs_p false_s); [done|]. iFrame "Hfs".
                                               iApply (Kdel_int_elim fl_p flit); [done|]. iFrame "Hfl".
                                               iApply (Kdel_int_elim tl_p tlit); [done|]. iFrame "Htl".
                                               iApply (Kdel_int_elim pidx_p p_idx); [done|]. iFrame "Hpidx".
                                               iApply Kloop_elim_ret_val. iApply Kseq_elim_ret_val.
                                               iApply (Kdel_int_elim m1_p (-1)); [done|]. iFrame "Hm1".
                                               iApply Kmeth_val_ret.
                                               set (kd_fin := {| kd_core := c_cur; kd_heur := kd_w.(kd_heur); kd_db := db_sw;
                                                                 kd_watch := w_r; kd_occ := kd_w.(kd_occ); kd_ext := kd_w.(kd_ext) |}).
                                               iApply ("HQ" $! rp cid kd_fin with "[%] [Hst Hcore Hheur Hdb Hwatch Hocc Hext] Hrp").
                                               * refine (conj Hkm (conj Hku (conj Hkl (conj Hkts (conj Hkh (conj Hko (conj Hkext (conj Hdbp_sw _)))))))).
                                                 right; refine (conj (proj1 Hcid_rng) (conj (proj2 Hcid_rng) (conj Hg0 Hall_cid_false))).
                                               * unfold kernel_stateR, kernel_rawR; simpl; iFrame; iPureIntro; exact Hinv_fin.
                                             + apply bool_decide_eq_false_1 in Hv0_lt.
                                               assert (Hv0_0 : assign_of_core c_cur l0 = 0) by (unfold v0 in *; lia).
                                               assert (Hl0_in_sw : In l0 (clause_of_db db_sw cid)).
                                               { unfold clause_of_db; change (z_nth (l_cl_off db_sw) cid 0) with off;
                                                   change (z_nth (l_cl_len db_sw) cid 0) with len; change (l_db_lits db_sw) with lits_sw.
                                                 apply (lookup_in_z_slice lits_sw off len 0 l0 Hoff_sw ltac:(lia)).
                                                 replace (off + 0) with off by lia; rewrite -Hsw_l0; apply lookup_lt_z_nth;
                                                   pose proof (dbwf_len_lits _ _ _ Hdbwf_sw); lia. }
                                               assert (Hothers_m1 : forall q : Z, In q (clause_of_db db_sw cid) -> q <> l0 -> assign_of_core c_cur q = -1).
                                               { intros q Hq_in Hq_ne.
                                                 unfold clause_of_db in Hq_in; change (z_nth (l_cl_off db_sw) cid 0) with off in Hq_in;
                                                   change (z_nth (l_cl_len db_sw) cid 0) with len in Hq_in; change (l_db_lits db_sw) with lits_sw in Hq_in.
                                                 apply In_iff_lookup in Hq_in as [idx Hidx].
                                                 pose proof (lookup_lt_Some _ _ _ Hidx) as Hidx_lt.
                                                 pose proof (dbwf_len_lits _ _ _ Hdbwf_sw).
                                                 rewrite (z_slice_length lits_sw off len Hoff_sw ltac:(lia) ltac:(lia)) in Hidx_lt.
                                                 unfold z_slice in Hidx; rewrite lookup_take_lt in Hidx; [|exact Hidx_lt]; rewrite lookup_drop in Hidx.
                                                 assert (Hq_znth : z_nth lits_sw (off + Z.of_nat idx) 0 = q)
                                                   by (apply z_nth_lookup; [lia | replace (Z.to_nat (off + Z.of_nat idx)) with (Z.to_nat off + idx)%nat by lia; exact Hidx]).
                                                 destruct idx as [|[|idx']].
                                                 - replace (off + Z.of_nat 0) with off in Hq_znth by lia; rewrite Hsw_l0 in Hq_znth; congruence.
                                                 - change (off + Z.of_nat 1) with off1 in Hq_znth; rewrite Hsw_l1 Hl1_eq in Hq_znth; subst q; exact Ha_fl.
                                                 - rewrite -Hq_znth; exact (Hall_ge2 (Z.of_nat (S (S idx'))) ltac:(lia)). }
                                               destruct (kernel_unit_prop_preserves_inv F_orig kd_sw l0 cid w_b6
                                                           Hinv_sw Hku Hcid_rng Hg0 Hl0_in_sw Hv0_0 Hothers_m1
                                                           ltac:(rewrite Hkm; exact Hwwf_b6))
                                                 as [Hinv_up _].
                                               destruct (unit_prop_preserves_extra F_orig kd_sw l0 cid w_b6
                                                           Hinv_sw Hku Hcid_rng Hg0 Hl0_in_sw Hv0_0 Hothers_m1
                                                           ltac:(rewrite Hkm; exact Hwwf_b6))
                                                 as [_ [_ Hass_keep]].
                                               assert (Hel_l0 : elim_of_core c_cur (SatModel.lit_var l0) = false)
                                                 by (rewrite List.Forall_forall in Hcl_v_sw; exact (proj2 (Hcl_v_sw l0 Hl0_in_sw))).
                                               iStep (wp_expr_mcall2_locals _ "l0"%pstring "cid"%pstring fn_assign_lit m_assign_lit _ _
                                                         this l0_p cid_p 1 1 1 l0 cid
                                                         (coreR this 1 c_cur)
                                                         (this |-> structR kernel_cls 1$m ** coreR this 1 (core_assign_lit c_cur l0 cid)))
                                                 with "Hst Hl0 Hcid Hcore";
                                                 [reflexivity | reflexivity | reflexivity | exact m_assign_lit_in_tu | reflexivity | done | |].
                                               * intros pa1 pa2 Qm. iIntros "(Hst & Hpa1 & Hpa2 & Hcore & HQm)".
                                                 iApply (ib_wp_m_assign_lit_cwf this pa1 pa2 1 1 1 c_cur l0 cid with "[$Hst $Hcore $Hpa1 $Hpa2 HQm]");
                                                   [exact Hcwf_w | rewrite Hkm; exact Hvl0 | exact Hel_l0 | exact Hv0_0 | right; refine (conj (proj1 Hcid_rng) (conj (proj2 Hcid_rng) ltac:(lia))) |].
                                                 iIntros (rp) "Hst Hcore Hpa1 Hpa2 Hrp".
                                                 iApply ("HQm" with "Hpa1 Hpa2 [$Hst $Hcore] Hrp").
                                               * iIntros "[Hst Hcore] Hl0 Hcid".
                                                 iStep (wp_stmt_set_local_var tu _ "wid"%pstring "next_wid"%pstring [] _ wid_p nw_p 1 wid nwid)
                                                   with "Hwid Hnwid"; [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
                                                 iIntros "Hwid Hnwid". iApply wp_block_nil.
                                                 iApply Kseq_elim_normal. iApply wp_block_nil.
                                                 iApply (Kdel_int_elim ch_p cur_h); [done|]. iFrame "Hch".
                                                 iApply Kseq_elim_normal. iApply wp_block_nil. unfold K_fk0, K_sp2, K_sw0.
                                                 iApply (Kdel_int_elim k_p k_fin); [done|]. iFrame "Hk".
                                                 iApply (Kdel_int_elim fk_p (-1)); [done|]. iFrame "Hfk".
                                                 iApply (Kdel_int_elim sp_p sp2); [done|]. iFrame "Hsp".
                                                 iApply Kseq_elim_normal. iApply wp_block_nil.
                                                 iApply (Kdel_int_elim v0_p v0); [done|]. iFrame "Hv0".
                                                 iApply Kseq_elim_normal. iApply wp_block_nil.
                                                 iApply (Kdel_int_elim l1_p l1); [done|]. iFrame "Hl1".
                                                 iApply (Kdel_int_elim l0_p l0); [done|]. iFrame "Hl0".
                                                 iApply (Kdel_int_elim off1_p off1); [done|]. iFrame "Hoff1".
                                                 iApply (Kdel_int_elim len_p len); [done|]. iFrame "Hlen".
                                                 iApply (Kdel_int_elim off_p off); [done|]. iFrame "Hoff".
                                                 iApply Kseq_elim_normal. iApply wp_block_nil.
                                                 iApply (Kdel_int_elim bv_p bval); [done|]. iFrame "Hbval".
                                                 iApply Kseq_elim_normal. iApply wp_block_nil.
                                                 iApply (Kdel_int_elim gb_p garb); [done|]. iFrame "Hgarb".
                                                 iApply (Kdel_int_elim cid_p cid); [done|]. iFrame "Hcid".
                                                 iApply (Kdel_int_elim bl_p blit); [done|]. iFrame "Hblit".
                                                 iApply (Kdel_int_elim nw_p nwid); [done|]. iFrame "Hnwid".
                                                 iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
                                                 unfold I_w, kernel_rawR, watchR, w_b6, watch_relink, int_arrR; simpl.
                                                 iExists {| kd_core := core_assign_lit c_cur l0 cid; kd_heur := kd_w.(kd_heur);
                                                            kd_db := db_sw; kd_watch := w_b6;
                                                            kd_occ := kd_w.(kd_occ); kd_ext := kd_w.(kd_ext) |}, nwid, (guard - 1).
                                                 iFrame; iPureIntro; simpl.
                                                 change (kd_core kd_sw) with c_cur in Hinv_up, Hass_keep;
                                                 change (kd_db kd_sw) with db_sw in Hinv_up.
                                                 assert (Ha_fl' : assign_of_core (core_assign_lit c_cur l0 cid) flit = -1)
                                                   by (rewrite (Hass_keep flit ltac:(rewrite Hkm; exact Hvflit) ltac:(lia)); exact Ha_fl).
                                                 refine (conj Hinv_up (conj Hkm (conj Hku (conj Hkl (conj ltac:(lia) (conj Hkp (conj Ha_fl' (conj Hkh (conj Hko (conj Hkext (conj Hnc_eq (conj Hnw_eq (conj Hdbp_sw _))))))))))))); lia. }
                                         assert (Hib_fk1 : int_bound fk1)
                                           by (destruct Hfk1_c as [[-> _] | ?]; unfold int_bound, MAX_KERNEL_VARS in *; lia).
                                         iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (fk1 < 0))
                                                   (fk_p |-> primR Tint 1$m (Vint fk1))) with "Hfk";
                                           [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_fk1 | exact int_bound_0 | reflexivity] |].
                                         iSplit; iIntros (Hfk1_lt) "Hfk".
                                         - apply bool_decide_eq_true_1 in Hfk1_lt.
                                           destruct Hfk1_c as [[-> Hall_hi] | Hbad]; [|lia].
                                           iStep (wp_stmt_set_local_const tu _ "k"%pstring _ _ k_p k1_fin 2) with "Hk";
                                             [exact cadical_tu_cpp17 | reflexivity | exact int_bound_2 |].
                                           iIntros "Hk".
                                           iApply (ib_prop_scan_loop _ "start_pos"%pstring [] _ this k_p fk_p off_p sp_p
                                                     N NC_cur off len 2 sp2 (elim_of_core c_cur) c_cur db_sw
                                                     with "[$Hk $Hfk $Hoff $Hsp $Hst $Hcore $Hdb Hv0 Hl1 Hl0 Hoff1 Hlen Hbval Hgarb Hcid Hblit Hnwid Hgd Hwid Hfs Hfl Htl Hpidx Hm1 Hheur Hwatch Hocc Hext HQ]");
                                             [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity |
                                              discriminate | discriminate | discriminate | discriminate | discriminate |
                                              exact Hcwf_w | exact Hkm | exact Hdbwf_sw | reflexivity |
                                              exact Hoff_sw | exact Hlen_sw | exact Hend_sw | exact Hcl_v_sw |
                                              lia | lia |].
                                           iIntros (k2_fin fk2 [Hib_k2 Hfk2_c]) "Hk Hfk Hoff Hsp Hst Hcore Hdb".
                                           iApply wp_block_nil. iApply Kseq_elim_normal.
                                           iApply (Hafter_scans fk2 k2_fin Hib_k2); [|iFrame].
                                           destruct Hfk2_c as [[-> Hall_lo] | [Hfk_b _]];
                                             [left; split; [reflexivity | intros j Hj; destruct (Z_lt_ge_dec j sp2); [exact (Hall_lo j ltac:(lia)) | exact (Hall_hi j ltac:(lia))]] |
                                              right; lia].
                                         - apply bool_decide_eq_false_1 in Hfk1_lt.
                                           destruct Hfk1_c as [[-> _] | [Hfk1_rng _]]; [lia|].
                                           iApply (Hafter_scans fk1 k1_fin Hib_k1); [right; lia | iFrame]. }
                                       iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (sp0 < 2))
                                                 (sp_p |-> primR Tint 1$m (Vint sp0))) with "Hsp";
                                         [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_sp0 | exact int_bound_2 | reflexivity] |].
                                       iSplit; iIntros (Hsp0_lt) "Hsp".
                                       -- apply bool_decide_eq_true_1 in Hsp0_lt.
                                          assert (Heq_sp1 : sp1 = 2) by (unfold sp1; replace (sp0 <? 2) with true by lia; reflexivity).
                                          assert (Heq_sp2 : sp2 = 2) by (unfold sp2; rewrite Heq_sp1; replace (len <? 2) with false by lia; reflexivity).
                                          iStep (wp_stmt_set_local_const tu _ "start_pos"%pstring [] _ sp_p sp0 2) with "Hsp";
                                            [exact cadical_tu_cpp17 | reflexivity | exact int_bound_2 |].
                                          iIntros "Hsp". iApply wp_block_nil. iApply Kseq_elim_normal.
                                          iStep (wp_block_if_then_r tu _ _ _ _ _ false
                                                    (sp_p |-> primR Tint 1$m (Vint 2) ** len_p |-> primR Tint 1$m (Vint len)))
                                            with "Hsp Hlen";
                                            [intros ?; apply wp_cmp_locals; [reflexivity | reflexivity | exact int_bound_2 |
                                               unfold int_bound, MAX_KERNEL_VARS in *; lia |
                                               unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia]] |].
                                          iSplit; [iIntros (Hbad); discriminate | iIntros (_) "[Hsp Hlen]"].
                                          iEval (rewrite -Heq_sp2) in "Hsp".
                                          iApply Hafter_sp2; unfold dbR, int_arrR; iFrame.
                                       -- apply bool_decide_eq_false_1 in Hsp0_lt.
                                          assert (Heq_sp1 : sp1 = sp0) by (unfold sp1; replace (sp0 <? 2) with false by lia; reflexivity).
                                          iEval (rewrite -Heq_sp1) in "Hsp".
                                          iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (sp1 > len))
                                                    (sp_p |-> primR Tint 1$m (Vint sp1) ** len_p |-> primR Tint 1$m (Vint len)))
                                            with "Hsp Hlen";
                                            [intros ?; apply wp_cmp_locals; [reflexivity | reflexivity | exact (proj2 Hsp1_b) |
                                               unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity] |].
                                          iSplit; iIntros (Hsp1_gt) "[Hsp Hlen]".
                                          ++ apply bool_decide_eq_true_1 in Hsp1_gt.
                                             assert (Heq_sp2 : sp2 = 2) by (unfold sp2; replace (len <? sp1) with true by lia; reflexivity).
                                             iStep (wp_stmt_set_local_const tu _ "start_pos"%pstring [] _ sp_p sp1 2) with "Hsp";
                                               [exact cadical_tu_cpp17 | reflexivity | exact int_bound_2 |].
                                             iIntros "Hsp". iEval (rewrite -Heq_sp2) in "Hsp".
                                             iApply wp_block_nil. iApply Kseq_elim_normal.
                                             iApply Hafter_sp2; unfold dbR, int_arrR; iFrame.
                                          ++ apply bool_decide_eq_false_1 in Hsp1_gt.
                                             assert (Heq_sp2 : sp2 = sp1) by (unfold sp2; replace (len <? sp1) with false by lia; reflexivity).
                                             iEval (rewrite -Heq_sp2) in "Hsp".
                                             iApply Hafter_sp2; unfold dbR, int_arrR; iFrame. }
                               iStep (wp_block_if_then_r tu _ _ _ _ _ do_sw
                                         (l0_p |-> primR Tint 1$m (Vint l0_init) ** fl_p |-> primR Tint 1$m (Vint flit)))
                                 with "Hl0 Hfl";
                                 [intros ?; apply wp_cmp_locals; [reflexivity | reflexivity |
                                    unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia |
                                    unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia | reflexivity] |].
                               iSplit; iIntros (Hsw_cond) "[Hl0 Hfl]".
                               ---- assert (Hlk_o1_post : (<[Z.to_nat off := l1_init]> db_cur.(l_db_lits)) !! Z.to_nat off1 = Some l1_init)
                                      by (rewrite list_lookup_insert_ne; [exact Hlk_l1i | unfold off1; lia]).
                                    iStep (wp_stmt_set_arr_vars tu _ kernel_cls "db_lits"%pstring "off"%pstring "l1"%pstring)
                                      with "Hplits Hllits Hst Hoff Hl1"; [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_l0i |].
                                    iIntros "Hplits Hllits Hst Hoff Hl1".
                                    iStep (wp_stmt_set_arr_vars tu _ kernel_cls "db_lits"%pstring "off1"%pstring "l0"%pstring)
                                      with "Hplits Hllits Hst Hoff1 Hl0"; [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | unfold off1; lia | exact Hlk_o1_post |].
                                    iIntros "Hplits Hllits Hst Hoff1 Hl0".
                                    iStep (wp_stmt_set_local_var tu _ "l0"%pstring "l1"%pstring _ _ l0_p l1_p 1 l0_init l1_init)
                                      with "Hl0 Hl1"; [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
                                    iIntros "Hl0 Hl1".
                                    iStep (wp_stmt_set_local_var tu _ "l1"%pstring "false_lit"%pstring [] _ l1_p fl_p 1 l1_init flit)
                                      with "Hl1 Hfl"; [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
                                    iIntros "Hl1 Hfl". iApply wp_block_nil. iApply Kseq_elim_normal.
                                    unfold l0, l1, lits_sw in Hafter_sw0; rewrite Hsw_cond in Hafter_sw0.
                                    iApply Hafter_sw0; unfold dbR, db_sw, lits_sw, watchR, int_arrR; rewrite Hsw_cond; simpl; iFrame.
                               ---- unfold l0, l1, lits_sw in Hafter_sw0; rewrite Hsw_cond in Hafter_sw0.
                                    iApply Hafter_sw0; unfold dbR, db_sw, lits_sw, watchR, int_arrR; rewrite Hsw_cond; simpl; iFrame.
             ++ iExists false. iSplitR; [done|].
                iApply wp_block_nil.
                iApply (Kdel_int_elim gd_p guard); [done|]. iFrame "Hgd".
                iApply (Kdel_int_elim wid_p wid); [done|]. iFrame "Hwid".
                iApply (Kdel_int_elim fs_p false_s); [done|]. iFrame "Hfs".
                iApply (Kdel_int_elim fl_p flit); [done|]. iFrame "Hfl".
                iApply (Kdel_int_elim tl_p tlit); [done|]. iFrame "Htl".
                iApply (Kdel_int_elim pidx_p p_idx); [done|]. iFrame "Hpidx".
                iApply Kloop_elim_normal. iNext.
                unfold I_out; iExists kd_w; iFrame; iPureIntro.
                refine (conj Hkw (conj Hkm (conj Hku (conj Hkl (conj Hkts (conj Hkh (conj Hko (conj Hkext (conj Hkdbp _))))))))); lia.
          -- unfold I_w.
             set (kd_init_w := {| kd_core := core_inc_propagated kd1.(kd_core); kd_heur := kd1.(kd_heur);
                                  kd_db := kd1.(kd_db); kd_watch := watch_set_head kd1.(kd_watch) false_s (-1);
                                  kd_occ := kd1.(kd_occ); kd_ext := kd1.(kd_ext) |}).
             pose proof (kernel_watch_update_preserves_inv F_orig
                           {| kd_core := core_inc_propagated kd1.(kd_core); kd_heur := kd1.(kd_heur);
                              kd_db := kd1.(kd_db); kd_watch := kd1.(kd_watch);
                              kd_occ := kd1.(kd_occ); kd_ext := kd1.(kd_ext) |}
                           (watch_set_head kd1.(kd_watch) false_s (-1))
                           Hinv_inc ltac:(simpl; rewrite Hmv1; exact Hwwf_clr)) as Hinv_init_w.
             iExists kd_init_w, wid0, NW;
             unfold kernel_rawR, kd_init_w, coreR, core_inc_propagated, watchR, watch_set_head, int_arrR; simpl;
             iFrame; iPureIntro; simpl.
             refine (conj Hinv_init_w (conj Hmv1 (conj Hnu1 (conj Hlv1 (conj Htsz1 (conj eq_refl
                      (conj Ha_flit1 (conj Hh1 (conj Ho1 (conj He1 (conj eq_refl (conj eq_refl (conj Hdbp1 _))))))))))))); lia.
      + apply bool_decide_eq_false_1 in Hlt_pt.
        assert (Heq_pt : p_idx = tsz1) by lia.
        iExists false. iSplitR; [done|].
        iApply wp_block_return_neg_const_r; [reflexivity | exact int_bound_1 | exact int_bound_m1 |].
        iIntros (rp) "Hrp".
        iApply (Kdel_int_elim m1_p (-1)); [done|]. iFrame "Hm1".
        iApply Kmeth_val_ret.
        iApply ("HQ" $! rp (-1) kd1 with "[%] [Hst Hm Hu Hl Hts Hp He Hpv Hpl Hpt Hpr Hpp Hpe Hptr Hpc Hvals Hvlevel Hvtrail Hvreason Hvphase Hvelim Htrail Hctrl Hheur Hdb Hwatch Hocc Hext] Hrp").
        * refine (conj Hmv1 (conj Hnu1 (conj Hlv1 (conj Htsz1 (conj Hh1 (conj Ho1 (conj He1 (conj Hdbp1 (or_introl (conj eq_refl Heq_pt)))))))))).
        * unfold kernel_stateR, kernel_rawR, coreR; iFrame; iPureIntro; exact Hinv1.
    - unfold I_out; iExists kd0; iFrame; iPureIntro.
      refine (conj Hinv0 (conj eq_refl (conj Hnu0 (conj eq_refl (conj ltac:(lia) (conj eq_refl (conj eq_refl (conj eq_refl (conj (ib_DbClausePerm_refl _) ltac:(lia)))))))))).
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** *** 3.2 `CdclKernel::simplify_root_clauses()`                            *)
  (**         (`wp_m_simplify_root_clauses`)                                   *)
  (* ------------------------------------------------------------------------ *)

  Local Lemma ib_z_slice_1 (xs : list Z) (off z : Z) :
    0 <= off ->
    xs !! Z.to_nat off = Some z ->
    z_slice xs off 1 = [z].
  Proof.
    intros Hoff Hlk.
    replace 1 with (0 + 1) by lia.
    rewrite (z_slice_snoc xs off 0 z Hoff ltac:(lia));
      [|replace (off + 0) with off by lia; exact Hlk].
    rewrite z_slice_0; reflexivity.
  Qed.

  Local Lemma ib_NoDup_snoc {A : Type} (xs : list A) (x : A) :
    NoDup xs -> ~ In x xs -> NoDup (xs ++ [x]).
  Proof.
    intros Hnd Hnin.
    induction Hnd as [|a ys Hna Hnd' IH]; simpl.
    - constructor; [intros [] | constructor].
    - constructor.
      + intros Hin; apply in_app_iff in Hin as [Hin | [<- | []]];
          [exact (Hna Hin) | apply Hnin; left; reflexivity].
      + apply IH; intros Hin; apply Hnin; right; exact Hin.
  Qed.

  Local Lemma ib_take_2_insert_0_1 (xs : list Z) (a b : Z) :
    (2 <= length xs)%nat ->
    take 2 (<[1%nat := b]> (<[0%nat := a]> xs)) = [a; b].
  Proof.
    intros Hlen.
    destruct xs as [|x0 [|x1 xs']]; simpl in Hlen; try lia; reflexivity.
  Qed.

  Local Lemma ib_z_slice_disjoint_eq (xs xs' : list Z) (o1 l1 o2 l2 : Z) :
    0 <= o2 -> 0 <= l2 ->
    (o2 + l2 <= o1 \/ o1 + l1 <= o2) ->
    (forall idx : Z, 0 <= idx -> (idx < o1 \/ o1 + l1 <= idx) ->
       xs' !! Z.to_nat idx = xs !! Z.to_nat idx) ->
    z_slice xs' o2 l2 = z_slice xs o2 l2.
  Proof.
    intros Ho2 Hl2 Hdisj Hout.
    unfold z_slice; apply list_eq; intros i.
    destruct (lt_dec i (Z.to_nat l2)) as [Hi | Hi].
    - rewrite !lookup_take_lt; [|lia..]; rewrite !lookup_drop.
      replace (Z.to_nat o2 + i)%nat with (Z.to_nat (o2 + Z.of_nat i)) by lia.
      apply Hout; lia.
    - rewrite !lookup_take_ge; [reflexivity | lia..].
  Qed.

  Local Lemma ib_level0_falsified_clause_unsat
      (F_orig : SatModel.cnf) (kd : KernelData) (cid : Z) :
    KernelInv F_orig kd ->
    kd.(kd_core).(kc_unsat) = false ->
    kd.(kd_core).(kc_level) = 0 ->
    0 <= cid < kd.(kd_db).(kdb_num_clauses) ->
    z_nth kd.(kd_db).(l_cl_garb) cid 1 = 0 ->
    List.Forall (fun l => assign_of_core kd.(kd_core) l = -1)
                (clause_of_db kd.(kd_db) cid) ->
    SatModel.unsatisfiable F_orig.
  Proof.
    intros Hinv Hnu Hlvl0 Hcid Hg0 Hall_m1.
    pose proof (kinv_core F_orig kd Hinv) as Hcwf.
    destruct (dbwf_active _ _ _ (kinv_db F_orig kd Hinv) cid Hcid Hg0) as [_ [_ [_ Hcl_v]]].
    destruct (ksi_active F_orig kd (kinv_sem F_orig kd Hinv) Hnu) as [Hpre [Hdb_ent _]].
    apply (InprocessingModel.pre_inproc_unsat_final F_orig (F_irred_of kd) (stk_of_ext kd.(kd_ext)) Hpre).
    intros [V HV].
    pose proof (Hdb_ent cid Hcid Hg0 V HV) as Hsat.
    unfold SatModel.sat_clause in Hsat; apply Exists_exists in Hsat as [l [Hl_in Hev_l]].
    rewrite !List.Forall_forall in Hall_m1 Hcl_v.
    pose proof (Hall_m1 l Hl_in) as Ha_l.
    pose proof (proj1 (Hcl_v l Hl_in)) as Hvl.
    pose proof (ib_level0_assigned_vlevel_zero _ _ l Hcwf Hlvl0 Hvl ltac:(lia)) as Hvl0.
    pose proof (level0_falsified_entails_neg F_orig kd l Hinv Hnu Hvl Ha_l Hvl0 V HV) as Hsat_nl.
    inversion Hsat_nl as [? ? Hev_nl | ? ? Hnil]; subst; [|inversion Hnil].
    pose proof (SatModel.eval_lit_neg V l (proj1 Hvl)) as Hneg.
    unfold SatModel.lit_neg in Hneg; rewrite Hev_l in Hneg; simpl in Hneg; congruence.
  Qed.

  Local Lemma ib_level0_false_lit_eval_false (nc : Z) (c : CoreData) (x : Z) (V : SatModel.valuation) :
    CoreWF nc c ->
    c.(kc_level) = 0 ->
    CdclModel.valid_lit_n c.(kc_max_var) x ->
    assign_of_core c x = -1 ->
    List.Forall (SatModel.sat_clause V) (level0_unit_clauses c) ->
    SatModel.eval_lit V x = false.
  Proof.
    intros Hcwf Hlvl0 Hvx Hax HV_u.
    pose proof (CdclModel.valid_lit_n_neg _ _ Hvx) as Hvnx.
    destruct (cwf_vals_sym _ _ Hcwf x Hvx) as [_ Hsym].
    assert (Hanx : assign_of_core c (-x) = 1) by lia.
    pose proof (ib_level0_true_in_trail_lits nc c (-x) Hcwf Hlvl0 Hvnx Hanx) as Htr_nx.
    unfold level0_unit_clauses in HV_u.
    rewrite Forall_map List.Forall_forall in HV_u.
    pose proof (HV_u (-x) Htr_nx) as Hsat_nx.
    inversion Hsat_nx as [? ? Hev_nx | ? ? Hnil]; subst; [|inversion Hnil].
    pose proof (SatModel.eval_lit_neg V x (proj1 Hvx)) as Hneg.
    unfold SatModel.lit_neg in Hneg; rewrite Hneg in Hev_nx.
    destruct (SatModel.eval_lit V x); simpl in Hev_nx; congruence.
  Qed.

  Local Lemma ib_wp_assign_lit_neg1 (ρ : region) (u_nm : ident)
      (ss : list Stmt) (K : Kpred)
      (this u_p : ptr) (qs qu : Qp) (nc : Z) (c0 : CoreData) (u : Z) :
    _this ρ = this ->
    _local ρ u_nm = u_p ->
    CoreWF nc c0 ->
    CdclModel.valid_lit_n c0.(kc_max_var) u ->
    elim_of_core c0 (SatModel.lit_var u) = false ->
    assign_of_core c0 u = 0 ->
    this |-> structR kernel_cls qs$m **
    coreR this 1 c0 **
    u_p |-> primR Tint qu$m (Vint u) **
    (this |-> structR kernel_cls qs$m -*
     coreR this 1 (core_assign_lit c0 u (-1)) -*
     u_p |-> primR Tint qu$m (Vint u) -*
     wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Emember_call true
            (inl (fn_assign_lit, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint; Tint])))
            (Ethis (Tptr (Tnamed kernel_cls)))
            [Ecast Cl2r (Evar u_nm Tint); Eunop Uminus (Eint 1 Tint) Tint]) :: ss) K.
  Proof.
    intros Hth Hlu Hcwf Hvu Helu Ha0.
    iIntros "(Hst & Hcore & Hu & Hnext)".
    iApply (wp_block_expr_m tu ρ _ ss K Vvoid
              (this |-> structR kernel_cls qs$m ** coreR this 1 c0 ** u_p |-> primR Tint qu$m (Vint u))
              (this |-> structR kernel_cls qs$m ** coreR this 1 (core_assign_lit c0 u (-1)) ** u_p |-> primR Tint qu$m (Vint u))
              with "[$Hst $Hcore $Hu Hnext]");
      [reflexivity | reflexivity | |
       iIntros "(Hst & Hcore & Hu)"; iApply ("Hnext" with "Hst Hcore Hu")].
    intros Ke. iIntros "[(Hst & Hcore & Hu) HKe]".
    iApply wp_operand_models; iIntros "Hmod".
    iApply (wp_op_mcall2 tu ρ kernel_cls fn_assign_lit m_assign_lit
              (AKInt u) (AKInt (-1)) RKVoid _ _ this qs
              (u_p |-> primR Tint qu$m (Vint u) ** coreR this 1 c0)
              (this |-> structR kernel_cls qs$m ** coreR this 1 (core_assign_lit c0 u (-1)) ** u_p |-> primR Tint qu$m (Vint u))
              with "[$Hmod $Hst $Hu $Hcore HKe]");
      [exact cadical_tu_cpp17 | exact Hth | exact m_assign_lit_in_tu | reflexivity | done |
       reflexivity | reflexivity |
       intros K1; apply (wp_op_local_int_ft _ _ u_nm u_p qu u _); exact Hlu |
       intros K2; apply (wp_op_neg_int_ft _ _ _ 1);
         [reflexivity | exact int_bound_1 | exact int_bound_m1 |
          intros K2'; apply wp_op_int_ft; exact int_bound_1] | |
       iIntros (ft Hft) "HQ"; iApply ("HKe" with "[%] HQ"); exact Hft].
    intros pa1 pa2 Qm. iIntros "(Hst & Hpa1 & Hpa2 & [Hu Hcore] & HQm)".
    iApply (ib_wp_m_assign_lit_cwf this pa1 pa2 qs 1 1 c0 u (-1)
              with "[$Hst $Hcore $Hpa1 $Hpa2 Hu HQm]");
      [exact Hcwf | exact Hvu | exact Helu | exact Ha0 | left; reflexivity |].
    iIntros (rp) "Hst Hcore' Hpa1 Hpa2 Hrp".
    iApply ("HQm" with "Hpa1 Hpa2 [$Hst $Hcore' $Hu] Hrp").
  Qed.

  Local Lemma ib_wp_decl_propagate (ρ : region) (x : ident)
      (ss : list Stmt) (K : Kpred)
      (this : ptr) (F_orig : SatModel.cnf) (kd0 : KernelData) :
    _this ρ = this ->
    kd0.(kd_core).(kc_unsat) = false ->
    kernel_stateR this 1 F_orig kd0 **
    (Forall (addr : ptr) (ret : Z) (kd' : KernelData),
       [| kd'.(kd_core).(kc_max_var)   = kd0.(kd_core).(kc_max_var) /\
          kd'.(kd_core).(kc_unsat)     = false /\
          kd'.(kd_core).(kc_level)     = kd0.(kd_core).(kc_level) /\
          kd0.(kd_core).(kc_trail_sz) <= kd'.(kd_core).(kc_trail_sz) /\
          kd'.(kd_heur)                = kd0.(kd_heur) /\
          kd'.(kd_occ)                 = kd0.(kd_occ) /\
          kd'.(kd_ext)                 = kd0.(kd_ext) /\
          ib_DbClausePerm kd0.(kd_db) kd'.(kd_db) /\
          ((ret = -1 /\ kd'.(kd_core).(kc_propagated) = kd'.(kd_core).(kc_trail_sz)) \/
           (0 <= ret /\ ret < kd'.(kd_db).(kdb_num_clauses) /\
            z_nth kd'.(kd_db).(l_cl_garb) ret 1 = 0 /\
            List.Forall (fun l => assign_of_core kd'.(kd_core) l = -1)
                        (clause_of_db kd'.(kd_db) ret))) |] -*
       kernel_stateR this 1 F_orig kd' -*
       addr |-> primR Tint 1$m (Vint ret) -*
       wp_block tu (Rbind x addr ρ) ss (Kdel_int addr K))
    |-- wp_block tu ρ
          (Sdecl [Dvar x Tint
            (Some (Emember_call true
              (inl (fn_propagate, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [])))
              (Ethis (Tptr (Tnamed kernel_cls))) []))] :: ss) K.
  Proof.
    intros Hth Hnu0.
    iIntros "[[Hraw %Hinv0] Hnext]".
    unfold kernel_rawR.
    iDestruct "Hraw" as "(Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext)".
    iStep (wp_decl_mcall0_int_ex _ x fn_propagate m_propagate ss K this 1
              (coreR this 1 kd0.(kd_core) ** heurR this 1 kd0.(kd_heur) **
               dbR this 1 kd0.(kd_db) ** watchR this 1 kd0.(kd_watch) **
               occR this 1 kd0.(kd_occ) ** extR this 1 kd0.(kd_ext))
              (fun ret =>
                 Exists kd' : KernelData,
                   [| kd'.(kd_core).(kc_max_var)   = kd0.(kd_core).(kc_max_var) /\
                      kd'.(kd_core).(kc_unsat)     = false /\
                      kd'.(kd_core).(kc_level)     = kd0.(kd_core).(kc_level) /\
                      kd0.(kd_core).(kc_trail_sz) <= kd'.(kd_core).(kc_trail_sz) /\
                      kd'.(kd_heur)                = kd0.(kd_heur) /\
                      kd'.(kd_occ)                 = kd0.(kd_occ) /\
                      kd'.(kd_ext)                 = kd0.(kd_ext) /\
                      ib_DbClausePerm kd0.(kd_db) kd'.(kd_db) /\
                      ((ret = -1 /\ kd'.(kd_core).(kc_propagated) = kd'.(kd_core).(kc_trail_sz)) \/
                       (0 <= ret /\ ret < kd'.(kd_db).(kdb_num_clauses) /\
                        z_nth kd'.(kd_db).(l_cl_garb) ret 1 = 0 /\
                        List.Forall (fun l => assign_of_core kd'.(kd_core) l = -1)
                                    (clause_of_db kd'.(kd_db) ret))) |] **
                   kernel_stateR this 1 F_orig kd'))
      with "Hst Hcore Hheur Hdb Hwatch Hocc Hext";
      [exact Hth | exact m_propagate_in_tu | reflexivity | done | |].
    - intros Qm. iIntros "(Hst & (Hcore & Hheur & Hdb & Hwatch & Hocc & Hext) & HQm)".
      iApply (wp_m_propagate_db_pres this F_orig kd0 Qm Hnu0
                with "[Hst Hcore Hheur Hdb Hwatch Hocc Hext HQm]").
      iSplitL "Hst Hcore Hheur Hdb Hwatch Hocc Hext".
      + unfold kernel_stateR, kernel_rawR; iFrame; iPureIntro; exact Hinv0.
      + iIntros (rp ret kd' Hpost) "Hst_kd' Hrp".
        iApply ("HQm" $! rp ret with "[Hst_kd'] Hrp").
        iExists kd'; iFrame "Hst_kd'"; iPureIntro; exact Hpost.
    - iIntros (addr ret) "(%kd' & %Hpost & Hst_kd') Ha".
      iApply ("Hnext" $! addr ret kd' with "[%] Hst_kd' Ha"); exact Hpost.
  Qed.

  Local Lemma ib_drop_compacted_clause_preserves_inv
      (F_orig : SatModel.cnf) (kd : KernelData) (cid : Z) (lits_f : list Z) :
    KernelInv F_orig kd ->
    kd.(kd_core).(kc_unsat) = false ->
    kd.(kd_core).(kc_level) = 0 ->
    0 <= cid < kd.(kd_db).(kdb_num_clauses) ->
    z_nth kd.(kd_db).(l_cl_garb) cid 1 = 0 ->
    Z.of_nat (length lits_f) = kd.(kd_db).(kdb_lits_cap) ->
    List.Forall int_bound lits_f ->
    (forall idx : Z, 0 <= idx ->
       (idx < z_nth kd.(kd_db).(l_cl_off) cid 0 \/
        z_nth kd.(kd_db).(l_cl_off) cid 0 + z_nth kd.(kd_db).(l_cl_len) cid 0 <= idx) ->
       lits_f !! Z.to_nat idx = kd.(kd_db).(l_db_lits) !! Z.to_nat idx) ->
    (exists x : Z, In x (clause_of_db kd.(kd_db) cid) /\
       (assign_of_core kd.(kd_core) x = 1 \/ In (-x) (clause_of_db kd.(kd_db) cid))) ->
    let db' :=
      {| kdb_num_clauses := kd.(kd_db).(kdb_num_clauses);
         kdb_clause_cap  := kd.(kd_db).(kdb_clause_cap);
         kdb_num_lits    := kd.(kd_db).(kdb_num_lits);
         kdb_lits_cap    := kd.(kd_db).(kdb_lits_cap);
         p_cl_off  := kd.(kd_db).(p_cl_off);  l_cl_off  := kd.(kd_db).(l_cl_off);
         p_cl_len  := kd.(kd_db).(p_cl_len);  l_cl_len  := kd.(kd_db).(l_cl_len);
         p_cl_red  := kd.(kd_db).(p_cl_red);  l_cl_red  := kd.(kd_db).(l_cl_red);
         p_cl_garb := kd.(kd_db).(p_cl_garb); l_cl_garb := <[Z.to_nat cid := 1]> kd.(kd_db).(l_cl_garb);
         p_cl_glue := kd.(kd_db).(p_cl_glue); l_cl_glue := kd.(kd_db).(l_cl_glue);
         p_cl_pos  := kd.(kd_db).(p_cl_pos);  l_cl_pos  := kd.(kd_db).(l_cl_pos);
         p_remap   := kd.(kd_db).(p_remap);   l_remap   := kd.(kd_db).(l_remap);
         p_db_lits := kd.(kd_db).(p_db_lits); l_db_lits := lits_f |} in
    let kd' := {| kd_core := kd.(kd_core); kd_heur := kd.(kd_heur); kd_db := db';
                  kd_watch := kd.(kd_watch); kd_occ := kd.(kd_occ); kd_ext := kd.(kd_ext) |} in
    KernelInv F_orig kd' /\
    (forall j : Z, 0 <= j < kd.(kd_db).(kdb_num_clauses) ->
       z_nth db'.(l_cl_garb) j 1 = 0 ->
       j <> cid /\ z_nth kd.(kd_db).(l_cl_garb) j 1 = 0 /\
       clause_of_db db' j = clause_of_db kd.(kd_db) j).
  Proof.
    intros Hinv Hnu Hlvl0 Hcid Hg0 Hllf Hibf Hout Hwit db' kd'.
    pose proof (ib_simplify_drop_clause_preserves_inv F_orig kd cid Hinv Hnu Hlvl0 Hcid Hg0 Hwit) as Hinv1.
    set (kd1 := {| kd_core := kd.(kd_core); kd_heur := kd.(kd_heur);
                   kd_db := ib_db_mark_garb kd.(kd_db) cid;
                   kd_watch := kd.(kd_watch); kd_occ := kd.(kd_occ); kd_ext := kd.(kd_ext) |}) in *.
    pose proof (kinv_db F_orig kd Hinv) as Hdb0.
    pose proof (dbwf_len_garb _ _ _ Hdb0); pose proof (dbwf_cnt_bnd _ _ _ Hdb0).
    destruct (dbwf_active _ _ _ Hdb0 cid Hcid Hg0) as [Hoff [Hlen _]].
    assert (Hsurv : forall j : Z, 0 <= j < kd.(kd_db).(kdb_num_clauses) ->
      z_nth db'.(l_cl_garb) j 1 = 0 ->
      j <> cid /\ z_nth kd.(kd_db).(l_cl_garb) j 1 = 0 /\
      clause_of_db db' j = clause_of_db kd.(kd_db) j).
    { intros j Hj Hgj; simpl in Hgj.
      destruct (Z.eq_dec j cid) as [-> | Hne];
        [rewrite z_nth_insert_eq in Hgj; lia|].
      rewrite z_nth_insert_ne in Hgj; [|lia..].
      split; [exact Hne | split; [exact Hgj|]].
      destruct (dbwf_active _ _ _ Hdb0 j Hj Hgj) as [Hoj [Hlj _]].
      assert (Hdisj : z_nth kd.(kd_db).(l_cl_off) j 0 + z_nth kd.(kd_db).(l_cl_len) j 0 <= z_nth kd.(kd_db).(l_cl_off) cid 0 \/
                      z_nth kd.(kd_db).(l_cl_off) cid 0 + z_nth kd.(kd_db).(l_cl_len) cid 0 <= z_nth kd.(kd_db).(l_cl_off) j 0).
      { destruct (Z_lt_ge_dec j cid) as [Hlt | Hge];
          [left; exact (dbwf_disjoint _ _ _ Hdb0 j cid (proj1 Hj) Hlt (proj2 Hcid) Hgj Hg0) |
           right; exact (dbwf_disjoint _ _ _ Hdb0 cid j (proj1 Hcid) ltac:(lia) (proj2 Hj) Hg0 Hgj)]. }
      unfold clause_of_db, db'; simpl.
      exact (ib_z_slice_disjoint_eq _ _ _ _ _ (z_nth kd.(kd_db).(l_cl_len) j 0) Hoj ltac:(lia) Hdisj Hout). }
    split; [|exact Hsurv].
    assert (Hact_eq : active_irred_clauses db' = active_irred_clauses (ib_db_mark_garb kd.(kd_db) cid)).
    { unfold active_irred_clauses, active_irred_cids.
      apply map_ext_in; intros j Hj.
      apply filter_In in Hj as [_ Hirr].
      apply ib_clause_irred_b_iff in Hirr as (Hjb & Hgj & _).
      exact (proj2 (proj2 (Hsurv j Hjb Hgj))). }
    assert (HF_eq : F_irred_of kd' = F_irred_of kd1)
      by (unfold F_irred_of; simpl; rewrite Hact_eq; reflexivity).
    pose proof (kinv_db F_orig kd1 Hinv1) as Hdb1.
    constructor; simpl;
      [exact (kinv_core F_orig kd1 Hinv1) | exact (kinv_heur F_orig kd1 Hinv1) | |
       exact (kinv_watch F_orig kd1 Hinv1) | exact (kinv_occ F_orig kd1 Hinv1) |
       exact (kinv_ext F_orig kd1 Hinv1) |].
    - constructor; simpl;
        try exact (dbwf_cnt_bnd _ _ _ Hdb1);
        try exact (dbwf_ccap_bnd _ _ _ Hdb1);
        try exact (dbwf_lcnt_bnd _ _ _ Hdb1);
        try exact (dbwf_lcap_bnd _ _ _ Hdb1);
        try exact (dbwf_len_off _ _ _ Hdb1);
        try exact (dbwf_len_len _ _ _ Hdb1);
        try exact (dbwf_len_red _ _ _ Hdb1);
        try exact (dbwf_len_garb _ _ _ Hdb1);
        try exact (dbwf_len_glue _ _ _ Hdb1);
        try exact (dbwf_len_pos _ _ _ Hdb1);
        try exact (dbwf_len_rem _ _ _ Hdb1);
        try exact Hllf;
        try exact (dbwf_ib_off _ _ _ Hdb1);
        try exact (dbwf_ib_len _ _ _ Hdb1);
        try exact (dbwf_ib_red _ _ _ Hdb1);
        try exact (dbwf_ib_garb _ _ _ Hdb1);
        try exact (dbwf_ib_glue _ _ _ Hdb1);
        try exact (dbwf_ib_pos _ _ _ Hdb1);
        try exact (dbwf_ib_rem _ _ _ Hdb1);
        try exact Hibf;
        try exact (dbwf_disjoint _ _ _ Hdb1).
      intros j Hj Hgj.
      destruct (Hsurv j Hj Hgj) as [_ [Hgj0 Hcl_eq]].
      destruct (dbwf_active _ _ _ Hdb0 j Hj Hgj0) as [Hoj [Hlj [Hej Hvj]]].
      change (z_slice lits_f (z_nth (l_cl_off kd.(kd_db)) j 0) (z_nth (l_cl_len kd.(kd_db)) j 0))
        with (clause_of_db db' j).
      rewrite Hcl_eq; refine (conj Hoj (conj Hlj (conj Hej Hvj))).
    - destruct (kinv_sem F_orig kd1 Hinv1) as [Huns Hact].
      constructor; simpl; [exact Huns|].
      intros Hnu'; destruct (Hact Hnu') as [Hpre1 [Hent1 Hreas1]].
      change (F_irred_of {| kd_core := kd.(kd_core); kd_heur := kd.(kd_heur); kd_db := db';
                            kd_watch := kd.(kd_watch); kd_occ := kd.(kd_occ); kd_ext := kd.(kd_ext) |})
        with (F_irred_of kd').
      rewrite HF_eq; split; [exact Hpre1 | split; [|exact (ReasonInv_at_level0 kd' (kinv_core F_orig kd1 Hinv1) Hlvl0)]].
      intros j Hj Hgj; destruct (Hsurv j Hj Hgj) as [_ [_ Hcl_eq]].
      rewrite Hcl_eq; exact (Hent1 j Hj Hgj).
  Qed.

  Local Lemma ib_unit_compacted_clause_assign_preserves_inv
      (F_orig : SatModel.cnf) (kd : KernelData) (cid u : Z) (lits_f : list Z) :
    KernelInv F_orig kd ->
    kd.(kd_core).(kc_unsat) = false ->
    kd.(kd_core).(kc_level) = 0 ->
    0 <= cid < kd.(kd_db).(kdb_num_clauses) ->
    z_nth kd.(kd_db).(l_cl_garb) cid 1 = 0 ->
    In u (clause_of_db kd.(kd_db) cid) ->
    assign_of_core kd.(kd_core) u = 0 ->
    SatModel.entails (F_irred_of kd) [u] ->
    Z.of_nat (length lits_f) = kd.(kd_db).(kdb_lits_cap) ->
    List.Forall int_bound lits_f ->
    (forall idx : Z, 0 <= idx ->
       (idx < z_nth kd.(kd_db).(l_cl_off) cid 0 \/
        z_nth kd.(kd_db).(l_cl_off) cid 0 + z_nth kd.(kd_db).(l_cl_len) cid 0 <= idx) ->
       lits_f !! Z.to_nat idx = kd.(kd_db).(l_db_lits) !! Z.to_nat idx) ->
    let db' :=
      {| kdb_num_clauses := kd.(kd_db).(kdb_num_clauses);
         kdb_clause_cap  := kd.(kd_db).(kdb_clause_cap);
         kdb_num_lits    := kd.(kd_db).(kdb_num_lits);
         kdb_lits_cap    := kd.(kd_db).(kdb_lits_cap);
         p_cl_off  := kd.(kd_db).(p_cl_off);  l_cl_off  := kd.(kd_db).(l_cl_off);
         p_cl_len  := kd.(kd_db).(p_cl_len);  l_cl_len  := kd.(kd_db).(l_cl_len);
         p_cl_red  := kd.(kd_db).(p_cl_red);  l_cl_red  := kd.(kd_db).(l_cl_red);
         p_cl_garb := kd.(kd_db).(p_cl_garb); l_cl_garb := <[Z.to_nat cid := 1]> kd.(kd_db).(l_cl_garb);
         p_cl_glue := kd.(kd_db).(p_cl_glue); l_cl_glue := kd.(kd_db).(l_cl_glue);
         p_cl_pos  := kd.(kd_db).(p_cl_pos);  l_cl_pos  := kd.(kd_db).(l_cl_pos);
         p_remap   := kd.(kd_db).(p_remap);   l_remap   := kd.(kd_db).(l_remap);
         p_db_lits := kd.(kd_db).(p_db_lits); l_db_lits := lits_f |} in
    let kd' := {| kd_core := core_assign_lit kd.(kd_core) u (-1); kd_heur := kd.(kd_heur);
                  kd_db := db'; kd_watch := kd.(kd_watch); kd_occ := kd.(kd_occ); kd_ext := kd.(kd_ext) |} in
    KernelInv F_orig kd' /\
    (forall j : Z, 0 <= j < kd.(kd_db).(kdb_num_clauses) ->
       z_nth db'.(l_cl_garb) j 1 = 0 ->
       j <> cid /\ z_nth kd.(kd_db).(l_cl_garb) j 1 = 0 /\
       clause_of_db db' j = clause_of_db kd.(kd_db) j).
  Proof.
    intros Hinv Hnu Hlvl0 Hcid Hg0 Hu_in Ha0 Hent_u Hllf Hibf Hout db' kd'.
    pose proof (ib_delete_unit_and_assign_preserves_inv F_orig kd cid u Hinv Hnu Hlvl0 Hcid Hg0 Hu_in Ha0 Hent_u) as Hinv1.
    set (kd1 := {| kd_core := core_assign_lit kd.(kd_core) u (-1); kd_heur := kd.(kd_heur);
                   kd_db := ib_db_mark_garb kd.(kd_db) cid;
                   kd_watch := kd.(kd_watch); kd_occ := kd.(kd_occ); kd_ext := kd.(kd_ext) |}) in *.
    pose proof (kinv_db F_orig kd Hinv) as Hdb0.
    pose proof (dbwf_len_garb _ _ _ Hdb0); pose proof (dbwf_cnt_bnd _ _ _ Hdb0).
    destruct (dbwf_active _ _ _ Hdb0 cid Hcid Hg0) as [Hoff [Hlen _]].
    assert (Hsurv : forall j : Z, 0 <= j < kd.(kd_db).(kdb_num_clauses) ->
      z_nth db'.(l_cl_garb) j 1 = 0 ->
      j <> cid /\ z_nth kd.(kd_db).(l_cl_garb) j 1 = 0 /\
      clause_of_db db' j = clause_of_db kd.(kd_db) j).
    { intros j Hj Hgj; simpl in Hgj.
      destruct (Z.eq_dec j cid) as [-> | Hne];
        [rewrite z_nth_insert_eq in Hgj; lia|].
      rewrite z_nth_insert_ne in Hgj; [|lia..].
      split; [exact Hne | split; [exact Hgj|]].
      destruct (dbwf_active _ _ _ Hdb0 j Hj Hgj) as [Hoj [Hlj _]].
      assert (Hdisj : z_nth kd.(kd_db).(l_cl_off) j 0 + z_nth kd.(kd_db).(l_cl_len) j 0 <= z_nth kd.(kd_db).(l_cl_off) cid 0 \/
                      z_nth kd.(kd_db).(l_cl_off) cid 0 + z_nth kd.(kd_db).(l_cl_len) cid 0 <= z_nth kd.(kd_db).(l_cl_off) j 0).
      { destruct (Z_lt_ge_dec j cid) as [Hlt | Hge];
          [left; exact (dbwf_disjoint _ _ _ Hdb0 j cid (proj1 Hj) Hlt (proj2 Hcid) Hgj Hg0) |
           right; exact (dbwf_disjoint _ _ _ Hdb0 cid j (proj1 Hcid) ltac:(lia) (proj2 Hj) Hg0 Hgj)]. }
      unfold clause_of_db, db'; simpl.
      exact (ib_z_slice_disjoint_eq _ _ _ _ _ (z_nth kd.(kd_db).(l_cl_len) j 0) Hoj ltac:(lia) Hdisj Hout). }
    split; [|exact Hsurv].
    assert (Hact_eq : active_irred_clauses db' = active_irred_clauses (ib_db_mark_garb kd.(kd_db) cid)).
    { unfold active_irred_clauses, active_irred_cids.
      apply map_ext_in; intros j Hj.
      apply filter_In in Hj as [_ Hirr].
      apply ib_clause_irred_b_iff in Hirr as (Hjb & Hgj & _).
      exact (proj2 (proj2 (Hsurv j Hjb Hgj))). }
    assert (HF_eq : F_irred_of kd' = F_irred_of kd1)
      by (unfold F_irred_of; simpl; rewrite Hact_eq; reflexivity).
    pose proof (kinv_db F_orig kd1 Hinv1) as Hdb1.
    constructor; simpl;
      [exact (kinv_core F_orig kd1 Hinv1) | exact (kinv_heur F_orig kd1 Hinv1) | |
       exact (kinv_watch F_orig kd1 Hinv1) | exact (kinv_occ F_orig kd1 Hinv1) |
       exact (kinv_ext F_orig kd1 Hinv1) |].
    - constructor; simpl;
        try exact (dbwf_cnt_bnd _ _ _ Hdb1);
        try exact (dbwf_ccap_bnd _ _ _ Hdb1);
        try exact (dbwf_lcnt_bnd _ _ _ Hdb1);
        try exact (dbwf_lcap_bnd _ _ _ Hdb1);
        try exact (dbwf_len_off _ _ _ Hdb1);
        try exact (dbwf_len_len _ _ _ Hdb1);
        try exact (dbwf_len_red _ _ _ Hdb1);
        try exact (dbwf_len_garb _ _ _ Hdb1);
        try exact (dbwf_len_glue _ _ _ Hdb1);
        try exact (dbwf_len_pos _ _ _ Hdb1);
        try exact (dbwf_len_rem _ _ _ Hdb1);
        try exact Hllf;
        try exact (dbwf_ib_off _ _ _ Hdb1);
        try exact (dbwf_ib_len _ _ _ Hdb1);
        try exact (dbwf_ib_red _ _ _ Hdb1);
        try exact (dbwf_ib_garb _ _ _ Hdb1);
        try exact (dbwf_ib_glue _ _ _ Hdb1);
        try exact (dbwf_ib_pos _ _ _ Hdb1);
        try exact (dbwf_ib_rem _ _ _ Hdb1);
        try exact Hibf;
        try exact (dbwf_disjoint _ _ _ Hdb1).
      intros j Hj Hgj.
      destruct (Hsurv j Hj Hgj) as [_ [Hgj0 Hcl_eq]].
      destruct (dbwf_active _ _ _ Hdb1 j Hj Hgj) as [Hoj [Hlj [Hej Hvj]]].
      change (z_slice lits_f (z_nth (l_cl_off kd.(kd_db)) j 0) (z_nth (l_cl_len kd.(kd_db)) j 0))
        with (clause_of_db db' j).
      rewrite Hcl_eq; refine (conj Hoj (conj Hlj (conj Hej Hvj))).
    - destruct (kinv_sem F_orig kd1 Hinv1) as [Huns Hact].
      constructor; simpl; [exact Huns|].
      intros Hnu'; destruct (Hact Hnu') as [Hpre1 [Hent1 Hreas1]].
      change (F_irred_of {| kd_core := core_assign_lit kd.(kd_core) u (-1); kd_heur := kd.(kd_heur);
                            kd_db := db'; kd_watch := kd.(kd_watch); kd_occ := kd.(kd_occ); kd_ext := kd.(kd_ext) |})
        with (F_irred_of kd').
      rewrite HF_eq; split; [exact Hpre1 | split; [|exact (ReasonInv_at_level0 kd' (kinv_core F_orig kd1 Hinv1) Hlvl0)]].
      intros j Hj Hgj; destruct (Hsurv j Hj Hgj) as [_ [_ Hcl_eq]].
      rewrite Hcl_eq; exact (Hent1 j Hj Hgj).
  Qed.

  Local Theorem wp_m_simplify_root_clauses_ext (this : ptr) (F_orig : SatModel.cnf) (kd0 : KernelData)
      (Q : ptr -> epred) :
    kernel_stateR this 1 F_orig kd0 **
    (Forall (rp : ptr) (kd' : KernelData),
       [| kd'.(kd_core).(kc_max_var) = kd0.(kd_core).(kc_max_var) /\
          kd'.(kd_heur) = kd0.(kd_heur) /\
          kd'.(kd_occ)  = kd0.(kd_occ) /\
          kd'.(kd_ext)  = kd0.(kd_ext) /\
          kd'.(kd_db).(kdb_num_clauses) = kd0.(kd_db).(kdb_num_clauses) /\
          kd'.(kd_db).(l_cl_red)        = kd0.(kd_db).(l_cl_red) /\
          (kd0.(kd_core).(kc_unsat) = true -> kd' = kd0) /\
          (kd'.(kd_core).(kc_unsat) = false ->
           SimplifiedInv kd' /\
           (forall cid : Z, 0 <= cid < kd'.(kd_db).(kdb_num_clauses) ->
              z_nth kd'.(kd_db).(l_cl_garb) cid 1 = 0 ->
              z_nth kd0.(kd_db).(l_cl_garb) cid 1 = 0 /\
              z_nth kd'.(kd_db).(l_cl_red) cid 1 = z_nth kd0.(kd_db).(l_cl_red) cid 1)) |] -*
       kernel_stateR this 1 F_orig kd' -*
       rp |-> primR Tvoid 1$m Vvoid -*
       Q rp)
    |-- wp_method tu m_simplify_root_clauses [this] Q.
  Proof.
    set (PostP := fun (kd' : KernelData) =>
      kd'.(kd_core).(kc_max_var) = kd0.(kd_core).(kc_max_var) /\
      kd'.(kd_heur) = kd0.(kd_heur) /\
      kd'.(kd_occ)  = kd0.(kd_occ) /\
      kd'.(kd_ext)  = kd0.(kd_ext) /\
      kd'.(kd_db).(kdb_num_clauses) = kd0.(kd_db).(kdb_num_clauses) /\
      kd'.(kd_db).(l_cl_red)        = kd0.(kd_db).(l_cl_red) /\
      (kd0.(kd_core).(kc_unsat) = true -> kd' = kd0) /\
      (kd'.(kd_core).(kc_unsat) = false ->
       SimplifiedInv kd' /\
       (forall cid : Z, 0 <= cid < kd'.(kd_db).(kdb_num_clauses) ->
          z_nth kd'.(kd_db).(l_cl_garb) cid 1 = 0 ->
          z_nth kd0.(kd_db).(l_cl_garb) cid 1 = 0 /\
          z_nth kd'.(kd_db).(l_cl_red) cid 1 = z_nth kd0.(kd_db).(l_cl_red) cid 1))).
    set (PostQ :=
      (Forall (rp : ptr) (kd' : KernelData),
         [| PostP kd' |] -*
         kernel_stateR this 1 F_orig kd' -*
         rp |-> primR Tvoid 1$m Vvoid -* Q rp)%I).
    apply (wp_method_block0 tu kernel_cls QM Tvoid _ this); [reflexivity|].
    iIntros "(_ & [[Hraw0 %Hinv0] HQ])".
    change (Forall (rp : ptr) (kd' : KernelData), _)%I with PostQ.
    set (N  := kd0.(kd_core).(kc_max_var)) in *.
    set (NC := kd0.(kd_db).(kdb_num_clauses)) in *.
    pose proof (kinv_core F_orig kd0 Hinv0) as Hcwf0; fold NC in Hcwf0.
    pose proof (kinv_db   F_orig kd0 Hinv0) as Hdb0;  fold N in Hdb0.
    pose proof (cwf_vars_bnd  _ _ Hcwf0) as HN_b;  fold N in HN_b.
    pose proof (cwf_lvl_bnd   _ _ Hcwf0) as Hlvl0_b.
    pose proof (dbwf_cnt_bnd  _ _ _ Hdb0) as Hnc_b; fold NC in Hnc_b.
    pose proof (dbwf_ccap_bnd _ _ _ Hdb0) as Hcc_b.
    unfold kernel_rawR, coreR.
    iDestruct "Hraw0" as "(Hst & (Hm & Hu & Hl & Hcore_rest) & Hheur & Hdb & Hwatch & Hocc & Hext)".
    (* 1. `if (this->unsat) { return; }` *)
    iStep (wp_block_if_then_r tu _ _ _ _ _ kd0.(kd_core).(kc_unsat)
              (this ,, _field (Field kernel_cls (field_name.Id "unsat")) |-> primR Tbool 1$m (Vbool kd0.(kd_core).(kc_unsat)) **
               this |-> structR kernel_cls 1$m))
      with "Hu Hst";
      [intros ?; apply (wp_op_field_bool_only _ _ kernel_cls "unsat"%pstring false); reflexivity |].
    iSplit; iIntros (Hu0) "[Hu Hst]".
    - iApply wp_block_return_void; [reflexivity|].
      iApply Kseq_elim_ret_void. iApply Kmeth_void_direct. iIntros (rp) "Hrp".
      unfold PostQ.
      iApply ("HQ" $! rp kd0 with "[%] [Hst Hm Hu Hl Hcore_rest Hheur Hdb Hwatch Hocc Hext] Hrp").
      + unfold PostP; refine (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                (conj eq_refl (conj eq_refl (conj (fun _ => eq_refl) (fun Hbad => ltac:(congruence))))))))).
      + unfold kernel_stateR, kernel_rawR, coreR; iFrame; iPureIntro; exact Hinv0.
    - (* 2. `if (this->level > 0) { this->backtrack(0); }` *)
      match goal with |- _ (wp_block _ _ (_ :: ?ss_bt0) ?K_bt0) => set (ss_bt := ss_bt0); set (K_bt := K_bt0) end.
      assert (Hafter_bt : forall (kd1 : KernelData),
        KernelInv F_orig kd1 ->
        kd1.(kd_core).(kc_max_var) = N ->
        kd1.(kd_core).(kc_unsat)   = false ->
        kd1.(kd_core).(kc_level)   = 0 ->
        kd1.(kd_heur) = kd0.(kd_heur) ->
        kd1.(kd_occ)  = kd0.(kd_occ) ->
        kd1.(kd_ext)  = kd0.(kd_ext) ->
        kd1.(kd_db)   = kd0.(kd_db) ->
        kernel_rawR this 1 kd1 ** PostQ
        |-- wp_block tu (Remp (Some this) None Tvoid) ss_bt K_bt).
      { unfold ss_bt, K_bt; clear ss_bt K_bt.
        intros kd1 Hinv1 Hmv1 Hnu1 Hlvl1 Hh1 Ho1 He1 Hdb1.
        iIntros "[Hraw1 HQ]".
        iAssert (kernel_stateR this 1 F_orig kd1) with "[Hraw1]" as "Hst1".
        { unfold kernel_stateR; iFrame "Hraw1"; iPureIntro; exact Hinv1. }
        (* 3. `int c0 = this->propagate();` *)
        iStep (ib_wp_decl_propagate _ "c0"%pstring _ _ this F_orig kd1) with "Hst1";
          [reflexivity | exact Hnu1 |].
        iIntros (c0_p c0_v kd2 Hprop2) "Hst2 Hc0".
        destruct Hprop2 as (Hmv2 & Hnu2 & Hlvl2 & _ & Hh2 & Ho2 & He2 & Hdbp2 & Hc0_cases).
        rewrite Hmv1 in Hmv2; rewrite Hlvl1 in Hlvl2;
          rewrite Hh1 in Hh2; rewrite Ho1 in Ho2; rewrite He1 in He2; rewrite Hdb1 in Hdbp2.
        destruct Hdbp2 as (Hnc2 & _ & _ & _ & _ & _ & Hred2 & Hgarb2 & _); fold NC in Hnc2.
        assert (Hib_c0 : int_bound c0_v)
          by (destruct Hc0_cases as [[-> _] | [? [? _]]]; unfold int_bound, MAX_ARENA_CAP in *; lia).
        (* 4. `if (c0 >= 0) { this->unsat = true; return; }` *)
        iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (c0_v >= 0))
                  (c0_p |-> primR Tint 1$m (Vint c0_v))) with "Hc0";
          [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_c0 | exact int_bound_0 | reflexivity] |].
        iSplit; iIntros (Hc0_ge) "Hc0".
        - apply bool_decide_eq_true_1 in Hc0_ge.
          destruct Hc0_cases as [[-> _] | [Hc0_lo [Hc0_hi [Hc0_g Hc0_all]]]]; [lia|].
          iDestruct "Hst2" as "[Hraw2 %Hinv2]".
          pose proof (ib_level0_falsified_clause_unsat F_orig kd2 c0_v Hinv2 Hnu2 Hlvl2
                        (conj Hc0_lo Hc0_hi) Hc0_g Hc0_all) as Hunsat_orig.
          pose proof (kernel_set_unsat_preserves_inv F_orig kd2 Hinv2 Hunsat_orig) as Hinv_u2.
          unfold kernel_rawR, coreR.
          iDestruct "Hraw2" as "(Hst & (Hm & Hu & Hc_rest) & Hk_rest)".
          iEval (rewrite Hnu2) in "Hu".
          iStep (wp_stmt_set_field_bool_const tu _ kernel_cls "unsat"%pstring _ _ this 1 false true)
            with "Hu Hst"; [exact cadical_tu_cpp17 | reflexivity |].
          iIntros "Hu Hst".
          iApply wp_block_return_void; [reflexivity|].
          iApply Kseq_elim_ret_void.
          iApply (Kdel_int_elim c0_p c0_v); [done|]. iFrame "Hc0".
          iApply Kmeth_void_direct. iIntros (rp) "Hrp".
          unfold PostQ; cbv zeta in Hinv_u2.
          match type of Hinv_u2 with KernelInv _ ?kdu =>
            iApply ("HQ" $! rp kdu with "[%] [Hst Hm Hu Hc_rest Hk_rest] Hrp")
          end.
          + unfold PostP; simpl.
            refine (conj Hmv2 (conj Hh2 (conj Ho2 (conj He2 (conj Hnc2 (conj Hred2
                     (conj (fun Hbad => ltac:(congruence)) (fun Hbad => ltac:(discriminate))))))))).
          + unfold kernel_stateR, kernel_rawR, coreR; simpl; iFrame; iPureIntro; exact Hinv_u2.
        - apply bool_decide_eq_false_1 in Hc0_ge.
          destruct Hc0_cases as [[_ Hprop_eq2] | [Hbad _]]; [|lia].
          (* 5. `int one = 1; bool changed = true; int max_rounds = max_var + 1; int round = 0;` *)
          iDestruct "Hst2" as "[Hraw2 %Hinv2]".
          iApply (wp_decl_int_const tu); [exact int_bound_1|]. iIntros (one_p) "Hone".
          iApply (wp_decl_bool_const tu). iIntros (ch_p) "Hch".
          unfold kernel_rawR, coreR.
          iDestruct "Hraw2" as "(Hst & (Hm & Hc_rest2) & Hk_rest2)".
          iEval (rewrite Hmv2) in "Hm".
          iStep (wp_decl_int_op_field_const tu _ "max_rounds"%pstring kernel_cls "max_var"%pstring Badd _ _
                    this 1 1 N 1 (N + 1)) with "Hm Hst";
            [reflexivity |
             unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
             unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
          iIntros (mr_p) "Hm Hst Hmr".
          iApply (wp_decl_int_const tu); [exact int_bound_0|]. iIntros (rnd_p) "Hrnd".
          (* 6. Outer fixpoint loop: `while (changed)` *)
          set (I_rnd := fun (rem_r : nat) =>
            (Exists (kd_r : KernelData) (ch_b : bool) (round : Z),
               [| KernelInv F_orig kd_r /\
                  kd_r.(kd_core).(kc_max_var)    = N /\
                  kd_r.(kd_core).(kc_unsat)      = false /\
                  kd_r.(kd_core).(kc_level)      = 0 /\
                  kd_r.(kd_core).(kc_propagated) = kd_r.(kd_core).(kc_trail_sz) /\
                  kd_r.(kd_heur) = kd0.(kd_heur) /\
                  kd_r.(kd_occ)  = kd0.(kd_occ) /\
                  kd_r.(kd_ext)  = kd0.(kd_ext) /\
                  kd_r.(kd_db).(kdb_num_clauses) = NC /\
                  kd_r.(kd_db).(l_cl_red)        = kd0.(kd_db).(l_cl_red) /\
                  (forall j : Z, 0 <= j < NC ->
                     z_nth kd_r.(kd_db).(l_cl_garb) j 1 = 0 ->
                     z_nth kd0.(kd_db).(l_cl_garb) j 1 = 0) /\
                  0 <= round <= N + 1 /\
                  (ch_b = true  -> round <= kd_r.(kd_core).(kc_trail_sz)) /\
                  (ch_b = false -> SimplifiedInv kd_r) /\
                  (rem_r = 0%nat -> ch_b = false) /\
                  (if ch_b then N + 1 - round else 0) <= Z.of_nat rem_r |] **
               rnd_p |-> primR Tint 1$m (Vint round) **
               mr_p  |-> primR Tint 1$m (Vint (N + 1)) **
               ch_p  |-> primR Tbool 1$m (Vbool ch_b) **
               one_p |-> primR Tint 1$m (Vint 1) **
               c0_p  |-> primR Tint 1$m (Vint c0_v) **
               kernel_rawR this 1 kd_r **
               PostQ)%I).
          iApply (wp_block_while_fuel tu _ _ _ _ _ I_rnd (Z.to_nat (N + 1))
                    with "[Hrnd Hmr Hch Hone Hc0 Hst Hm Hc_rest2 Hk_rest2 HQ]").
          + (* Base `rem_r = 0%nat`: *)
            unfold I_rnd.
            iDestruct 1 as (kd_r ch_b round (Hinv_r & Hmv_r & Hnu_r & _ & _ & Hh_r & Ho_r & He_r & Hnc_r & Hred_r & Hgarb_r & _ & _ & Hsimp_r & Hr0 & _))
              "(Hrnd & Hmr & Hch & Hone & Hc0 & Hraw_r & HQ)".
            pose proof (Hr0 eq_refl) as ->.
            pose proof (Hsimp_r eq_refl) as Hsi_r.
            iStep (wp_op_local_bool_only tu _ "changed"%pstring ch_p 1 false) with "Hch"; [reflexivity|].
            iIntros (ft_r Hft_r) "Hch". iSplitR; [done|].
            iStep (ib_wp_rebuild_watches_raw _ [] _ this F_orig kd_r) with "Hraw_r";
              [reflexivity | exact Hinv_r |].
            iIntros (kd_fin (Hinv_f & Hc_f & Hh_f & Ho_f & He_f & Hnc_f & _ & _ & _ & _ & _ & Hr_f & Hg_f & _ & Hcl_f & _)) "Hraw_f".
            iApply wp_block_nil.
            iApply (Kdel_int_elim rnd_p round); [done|]. iFrame "Hrnd".
            iApply (Kdel_int_elim mr_p (N + 1)); [done|]. iFrame "Hmr".
            iApply (Kdel_bool_elim ch_p false); [done|]. iFrame "Hch".
            iApply (Kdel_int_elim one_p 1); [done|]. iFrame "Hone".
            iApply (Kdel_int_elim c0_p c0_v); [done|]. iFrame "Hc0".
            iApply Kmeth_void_direct. iIntros (rp) "Hrp".
            unfold PostQ.
            iApply ("HQ" $! rp kd_fin with "[%] [$Hraw_f] Hrp"); [|iPureIntro; exact Hinv_f].
            unfold PostP; rewrite Hc_f Hh_f Ho_f He_f Hnc_f Hr_f.
            refine (conj Hmv_r (conj Hh_r (conj Ho_r (conj He_r (conj Hnc_r (conj Hred_r
                     (conj (fun Hbad => ltac:(congruence)) _))))))).
            intros _. split.
            * destruct Hsi_r as (Hs1 & Hs2 & Hs3).
              refine (conj _ (conj _ _)); [rewrite Hc_f; exact Hs1 | rewrite Hc_f; exact Hs2 |].
              intros cid Hcid Hgc; rewrite Hnc_f in Hcid; rewrite Hg_f in Hgc;
                rewrite Hc_f Hcl_f; exact (Hs3 cid Hcid Hgc).
            * intros cid Hcid Hgc; rewrite Hnc_r in Hcid; rewrite Hg_f in Hgc; rewrite Hred_r;
                refine (conj (Hgarb_r cid Hcid Hgc) eq_refl).
          + (* Step `rem_r = S rem_r'`: *)
            intros rem_r'. unfold I_rnd.
            iDestruct 1 as (kd_r ch_b round (Hinv_r & Hmv_r & Hnu_r & Hlvl_r & Hprop_r & Hh_r & Ho_r & He_r & Hnc_r & Hred_r & Hgarb_r & Hrnd_b & Hch_tsz & Hsimp_r & _ & Hrem_r))
              "(Hrnd & Hmr & Hch & Hone & Hc0 & Hraw_r & HQ)".
            iStep (wp_op_local_bool_only tu _ "changed"%pstring ch_p 1 ch_b) with "Hch"; [reflexivity|].
            iIntros (ft_r Hft_r) "Hch".
            destruct ch_b.
            * (* `changed == true`: *)
              iExists true. iSplitR; [done|].
              pose proof (Hch_tsz eq_refl) as Hrnd_le_tsz.
              pose proof (cwf_tsz_bnd _ _ (kinv_core F_orig kd_r Hinv_r)) as Htsz_r_b.
              rewrite Hmv_r in Htsz_r_b.
              assert (Hrnd_lt_mr : round < N + 1) by lia.
              iStep (wp_block_if_seq_r tu _ _ _ _ _ _ (bool_decide (round >= N + 1))
                        (rnd_p |-> primR Tint 1$m (Vint round) **
                         mr_p  |-> primR Tint 1$m (Vint (N + 1))))
                with "Hrnd Hmr";
                [intros ?; apply wp_cmp_locals;
                   [reflexivity | reflexivity |
                    unfold int_bound, MAX_KERNEL_VARS in *; lia |
                    unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity] |].
              iSplit; iIntros (Hrnd_ge) "[Hrnd Hmr]";
                [apply bool_decide_eq_true_1 in Hrnd_ge; lia|].
              iStep (wp_stmt_op_local_const tu _ "round"%pstring Badd _ _ rnd_p round 1 (round + 1))
                with "Hrnd";
                [exact cadical_tu_cpp17 | reflexivity |
                 unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
                 unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
              iIntros "Hrnd".
              iStep (wp_stmt_set_local_bool tu _ "changed"%pstring _ _ ch_p true false) with "Hch";
                [exact cadical_tu_cpp17 | reflexivity |].
              iIntros "Hch".
              iApply (wp_decl_int_const tu); [exact int_bound_0|]. iIntros (cid_p) "Hcid".
              set (I_cid := fun (rem_c : nat) =>
                (Exists (kd_c : KernelData) (cid : Z) (ch_c : bool),
                   [| cid = NC - Z.of_nat rem_c /\ 0 <= cid <= NC /\
                      KernelInv F_orig kd_c /\
                      kd_c.(kd_core).(kc_max_var) = N /\
                      kd_c.(kd_core).(kc_unsat)   = false /\
                      kd_c.(kd_core).(kc_level)   = 0 /\
                      kd_c.(kd_heur) = kd0.(kd_heur) /\
                      kd_c.(kd_occ)  = kd0.(kd_occ) /\
                      kd_c.(kd_ext)  = kd0.(kd_ext) /\
                      kd_c.(kd_db).(kdb_num_clauses) = NC /\
                      kd_c.(kd_db).(l_cl_red)        = kd0.(kd_db).(l_cl_red) /\
                      (forall j : Z, 0 <= j < NC ->
                         z_nth kd_c.(kd_db).(l_cl_garb) j 1 = 0 ->
                         z_nth kd0.(kd_db).(l_cl_garb) j 1 = 0) /\
                      kd_r.(kd_core).(kc_trail_sz) <= kd_c.(kd_core).(kc_trail_sz) /\
                      (ch_c = true ->
                       kd_r.(kd_core).(kc_trail_sz) + 1 <= kd_c.(kd_core).(kc_trail_sz)) /\
                      (ch_c = false ->
                       kd_c.(kd_core) = kd_r.(kd_core) /\
                       forall j : Z, 0 <= j < cid ->
                         z_nth kd_c.(kd_db).(l_cl_garb) j 1 = 0 ->
                         NoDup (List.map SatModel.lit_var (clause_of_db kd_c.(kd_db) j)) /\
                         List.Forall (fun l => assign_of_core kd_r.(kd_core) l = 0)
                                     (clause_of_db kd_c.(kd_db) j)) |] **
                   cid_p |-> primR Tint 1$m (Vint cid) **
                   rnd_p |-> primR Tint 1$m (Vint (round + 1)) **
                   mr_p  |-> primR Tint 1$m (Vint (N + 1)) **
                   ch_p  |-> primR Tbool 1$m (Vbool ch_c) **
                   one_p |-> primR Tint 1$m (Vint 1) **
                   c0_p  |-> primR Tint 1$m (Vint c0_v) **
                   kernel_rawR this 1 kd_c **
                   PostQ)%I).
              iApply (wp_block_while_fuel tu _ _ _ _ _ I_cid (Z.to_nat NC)
                        with "[Hcid Hrnd Hmr Hch Hone Hc0 Hraw_r HQ]").
              -- (* Base `cid = NC`: *)
                 unfold I_cid.
                 iDestruct 1 as (kd_c cid ch_c (Hc_eq & Hc_bnd & Hinv_c & Hmv_c & Hnu_c & Hlvl_c & Hh_c & Ho_c & He_c & Hnc_c & Hred_c & Hgarb_c & Htsz_ge & Hch_true & Hch_false))
                   "(Hcid & Hrnd & Hmr & Hch & Hone & Hc0 & Hraw_c & HQ)".
                 replace cid with NC in * by lia; clear cid Hc_eq Hc_bnd.
                 unfold kernel_rawR, dbR.
                 iDestruct "Hraw_c" as "(Hst & Hcore & Hheur & (Hnc & Hdb_rest) & Hwatch & Hocc & Hext)".
                 iEval (rewrite Hnc_c) in "Hnc".
                 iStep (wp_cmp_local_field tu _ Blt "cid"%pstring kernel_cls "num_clauses"%pstring
                           cid_p this 1 1 1 NC NC false) with "Hcid Hnc Hst";
                   [reflexivity | reflexivity |
                    unfold int_bound, MAX_ARENA_CAP in *; lia |
                    unfold int_bound, MAX_ARENA_CAP in *; lia |
                    unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
                 iIntros (ft_c Hft_c) "(Hcid & Hnc & Hst)". iSplitR; [done|].
                 iEval (rewrite -Hnc_c) in "Hnc".
                 iStep (wp_block_if_then_r tu _ _ _ _ _ ch_c (ch_p |-> primR Tbool 1$m (Vbool ch_c)))
                   with "Hch";
                   [intros ?; apply wp_op_local_bool_only; reflexivity |].
                 iSplit; iIntros (Hch_val) "Hch".
                 ++ (* `changed == true`: `rebuild_watches(); int c1 = propagate(); if (c1 >= 0) ...` *)
                    subst ch_c.
                    pose proof (Hch_true eq_refl) as Htsz_inc.
                    iAssert (kernel_rawR this 1 kd_c)
                      with "[Hst Hcore Hheur Hnc Hdb_rest Hwatch Hocc Hext]" as "Hraw_c".
                    { unfold kernel_rawR, dbR; iFrame. }
                    iStep (ib_wp_rebuild_watches_raw _ _ _ this F_orig kd_c) with "Hraw_c";
                      [reflexivity | exact Hinv_c |].
                    iIntros (kd_rw (Hinv_rw & Hc_rw & Hh_rw & Ho_rw & He_rw & Hnc_rw & _ & _ & _ & _ & _ & Hr_rw & Hg_rw & _)) "Hraw_rw".
                    assert (Hnu_rw : kd_rw.(kd_core).(kc_unsat) = false) by (rewrite Hc_rw; exact Hnu_c).
                    iAssert (kernel_stateR this 1 F_orig kd_rw) with "[Hraw_rw]" as "Hst_rw".
                    { unfold kernel_stateR; iFrame "Hraw_rw"; iPureIntro; exact Hinv_rw. }
                    iStep (ib_wp_decl_propagate _ "c1"%pstring _ _ this F_orig kd_rw) with "Hst_rw";
                      [reflexivity | exact Hnu_rw |].
                    iIntros (c1_p c1_v kd_p Hprop_p) "Hst_p Hc1".
                    destruct Hprop_p as (Hmv_p & Hnu_p & Hlvl_p & Htsz_p & Hh_p & Ho_p & He_p & Hdbp_p & Hc1_cases).
                    destruct Hdbp_p as (Hnc_p & _ & _ & _ & _ & _ & Hred_p & Hgarb_p & _).
                    rewrite !Hc_rw in Hmv_p Hlvl_p Htsz_p.
                    rewrite Hmv_c in Hmv_p; rewrite Hlvl_c in Hlvl_p.
                    rewrite Hh_rw Hh_c in Hh_p; rewrite Ho_rw Ho_c in Ho_p; rewrite He_rw He_c in He_p.
                    rewrite Hnc_rw Hnc_c in Hnc_p; rewrite Hr_rw Hred_c in Hred_p.
                    assert (Hib_c1 : int_bound c1_v)
                      by (destruct Hc1_cases as [[-> _] | [? [? _]]]; unfold int_bound, MAX_ARENA_CAP in *; lia).
                    iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (c1_v >= 0))
                              (c1_p |-> primR Tint 1$m (Vint c1_v))) with "Hc1";
                      [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_c1 | exact int_bound_0 | reflexivity] |].
                    iSplit; iIntros (Hc1_ge) "Hc1".
                    ** (* `c1 >= 0`: level-0 conflict -> `unsat = true; return;` *)
                       apply bool_decide_eq_true_1 in Hc1_ge.
                       destruct Hc1_cases as [[-> _] | [Hc1_lo [Hc1_hi [Hc1_g Hc1_all]]]]; [lia|].
                       iDestruct "Hst_p" as "[Hraw_p %Hinv_p]".
                       pose proof (ib_level0_falsified_clause_unsat F_orig kd_p c1_v Hinv_p Hnu_p Hlvl_p
                                     (conj Hc1_lo Hc1_hi) Hc1_g Hc1_all) as Hunsat_p.
                       pose proof (kernel_set_unsat_preserves_inv F_orig kd_p Hinv_p Hunsat_p) as Hinv_up.
                       unfold kernel_rawR, coreR.
                       iDestruct "Hraw_p" as "(Hst & (Hm & Hu & Hc_rp) & Hk_rp)".
                       iEval (rewrite Hnu_p) in "Hu".
                       iStep (wp_stmt_set_field_bool_const tu _ kernel_cls "unsat"%pstring _ _ this 1 false true)
                         with "Hu Hst"; [exact cadical_tu_cpp17 | reflexivity |].
                       iIntros "Hu Hst".
                       iApply wp_block_return_void; [reflexivity|].
                       iApply Kseq_elim_ret_void.
                       iApply (Kdel_int_elim c1_p c1_v); [done|]. iFrame "Hc1".
                       iApply Kseq_elim_ret_void.
                       iApply (Kdel_int_elim cid_p NC); [done|]. iFrame "Hcid".
                       iApply Kseq_elim_ret_void.
                       iApply Kloop_elim_ret_void.
                       iApply Kseq_elim_ret_void.
                       iApply (Kdel_int_elim rnd_p (round + 1)); [done|]. iFrame "Hrnd".
                       iApply (Kdel_int_elim mr_p (N + 1)); [done|]. iFrame "Hmr".
                       iApply (Kdel_bool_elim ch_p true); [done|]. iFrame "Hch".
                       iApply (Kdel_int_elim one_p 1); [done|]. iFrame "Hone".
                       iApply (Kdel_int_elim c0_p c0_v); [done|]. iFrame "Hc0".
                       iApply Kmeth_void_direct. iIntros (rp) "Hrp".
                       unfold PostQ; cbv zeta in Hinv_up.
                       match type of Hinv_up with KernelInv _ ?kdu =>
                         iApply ("HQ" $! rp kdu with "[%] [Hst Hm Hu Hc_rp Hk_rp] Hrp")
                       end.
                       --- unfold PostP; simpl.
                           refine (conj Hmv_p (conj Hh_p (conj Ho_p (conj He_p (conj Hnc_p (conj Hred_p
                                    (conj (fun Hbad => ltac:(congruence)) (fun Hbad => ltac:(discriminate))))))))).
                       --- unfold kernel_stateR, kernel_rawR, coreR; simpl; iFrame; iPureIntro; exact Hinv_up.
                    ** (* `c1 < 0`: *)
                       apply bool_decide_eq_false_1 in Hc1_ge.
                       destruct Hc1_cases as [[_ Hprop_eq_p] | [Hbad _]]; [|lia].
                       iDestruct "Hst_p" as "[Hraw_p %Hinv_p]".
                       pose proof (cwf_tsz_bnd _ _ (kinv_core F_orig kd_p Hinv_p)) as Htsz_pb.
                       rewrite Hmv_p in Htsz_pb.
                       iApply wp_block_nil.
                       iApply (Kdel_int_elim c1_p c1_v); [done|]. iFrame "Hc1".
                       iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply (Kdel_int_elim cid_p NC); [done|]. iFrame "Hcid".
                       iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply Kloop_elim_normal. iNext.
                       unfold I_rnd.
                       iExists kd_p, true, (round + 1); iFrame; iPureIntro.
                       refine (conj Hinv_p (conj Hmv_p (conj Hnu_p (conj Hlvl_p (conj Hprop_eq_p
                                (conj Hh_p (conj Ho_p (conj He_p (conj Hnc_p (conj Hred_p (conj _ _))))))))))).
                       --- intros j Hj Hg_jp; rewrite Hgarb_p Hg_rw in Hg_jp; exact (Hgarb_c j Hj Hg_jp).
                       --- split; [lia | split; [intros _; lia | split; [intros Hbad; discriminate |
                             split; [intros ->; lia | lia]]]].
                 ++ (* `changed == false`: *)
                    subst ch_c.
                    destruct (Hch_false eq_refl) as [Hc_eq_r Hall_simp].
                    assert (Hsimp_c : SimplifiedInv kd_c).
                    { unfold SimplifiedInv; rewrite Hc_eq_r Hnc_c; refine (conj Hlvl_r (conj Hprop_r Hall_simp)). }
                    iApply wp_block_nil.
                    iApply (Kdel_int_elim cid_p NC); [done|]. iFrame "Hcid".
                    iApply Kseq_elim_normal. iApply wp_block_nil.
                    iApply Kloop_elim_normal. iNext.
                    unfold I_rnd, kernel_rawR, dbR.
                    iExists kd_c, false, (round + 1); iFrame; iPureIntro.
                    refine (conj Hinv_c (conj Hmv_c (conj Hnu_c (conj Hlvl_c
                             (conj ltac:(rewrite Hc_eq_r; exact Hprop_r)
                             (conj Hh_c (conj Ho_c (conj He_c (conj Hnc_c (conj Hred_c (conj Hgarb_c _))))))))))).
                    split; [lia | split; [intros Hbad; discriminate |
                      split; [intros _; exact Hsimp_c | split; [intros _; reflexivity | lia]]]].
              -- (* Step `0 <= cid < NC`: *)
                 intros rem_c'. unfold I_cid.
                 iDestruct 1 as (kd_c cid ch_c (Hc_eq & Hc_bnd & Hinv_c & Hmv_c & Hnu_c & Hlvl_c & Hh_c & Ho_c & He_c & Hnc_c & Hred_c & Hgarb_c & Htsz_ge & Hch_true & Hch_false))
                   "(Hcid & Hrnd & Hmr & Hch & Hone & Hc0 & Hraw_c & HQ)".
                 assert (Hcid_lt : 0 <= cid < NC) by lia.
                 pose proof (kinv_core F_orig kd_c Hinv_c) as Hcwf_c.
                 pose proof (kinv_db   F_orig kd_c Hinv_c) as Hdbwf_c.
                 rewrite Hmv_c in Hdbwf_c; rewrite Hnc_c in Hcwf_c.
                 pose proof (dbwf_cnt_bnd _ _ _ Hdbwf_c) as Hcnt_c.
                 unfold kernel_rawR, dbR, int_arrR.
                 iDestruct "Hraw_c" as "(Hst & Hcore & Hheur & (Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits) & Hwatch & Hocc & Hext)".
                 iEval (rewrite Hnc_c) in "Hnc".
                 iStep (wp_cmp_local_field tu _ Blt "cid"%pstring kernel_cls "num_clauses"%pstring
                           cid_p this 1 1 1 cid NC true) with "Hcid Hnc Hst";
                   [reflexivity | reflexivity |
                    unfold int_bound, MAX_ARENA_CAP in *; lia |
                    unfold int_bound, MAX_ARENA_CAP in *; lia |
                    unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
                 iIntros (ft_c Hft_c) "(Hcid & Hnc & Hst)". iExists true. iSplitR; [done|].
                 set (db_c := kd_c.(kd_db)) in *.
             assert (db_c.(kdb_num_clauses) = kd_c.(kd_db).(kdb_num_clauses) /\ db_c.(kdb_clause_cap) = kd_c.(kd_db).(kdb_clause_cap) /\ db_c.(kdb_lits_cap) = kd_c.(kd_db).(kdb_lits_cap)) by auto.
                 set (c_c  := kd_c.(kd_core)) in *.
                 assert (db_c.(kdb_num_clauses) = kd_c.(kd_db).(kdb_num_clauses) /\ db_c.(kdb_clause_cap) = kd_c.(kd_db).(kdb_clause_cap) /\ db_c.(kdb_lits_cap) = kd_c.(kd_db).(kdb_lits_cap) /\ c_c.(kc_max_var) = kd_c.(kd_core).(kc_max_var) /\ c_c.(kc_trail_sz) = kd_c.(kd_core).(kc_trail_sz)) by auto.
                 set (garb := z_nth db_c.(l_cl_garb) cid 1).
                 assert (Hlk_garb : db_c.(l_cl_garb) !! Z.to_nat cid = Some garb)
                   by (apply lookup_lt_z_nth; pose proof (dbwf_len_garb _ _ _ Hdbwf_c); lia).
                 assert (Hib_garb : int_bound garb)
                   by (unfold garb; eapply Forall_z_nth; [exact (dbwf_ib_garb _ _ _ Hdbwf_c) | pose proof (dbwf_len_garb _ _ _ Hdbwf_c); lia]).
                 iStep (wp_decl_int_arr tu _ "garb"%pstring kernel_cls "cl_garb"%pstring "cid"%pstring false)
                   with "Hpgarb Hlgarb Hcid Hst";
                   [discriminate | reflexivity | reflexivity | lia | exact Hlk_garb |].
                 iIntros (garb_p) "Hpgarb Hlgarb Hcid Hst Hgarb".
                 iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (garb = 0))
                           (garb_p |-> primR Tint 1$m (Vint garb))) with "Hgarb";
                   [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_garb | exact int_bound_0 | reflexivity] |].
                 iSplit; iIntros (Hg_cond) "Hgarb".
                 ++ (* `garb == 0`: *)
                    apply bool_decide_eq_true_1 in Hg_cond.
                    assert (Hcid_c : 0 <= cid < db_c.(kdb_num_clauses)) by lia.
                    destruct (dbwf_active _ _ _ Hdbwf_c cid Hcid_c Hg_cond)
                      as [Hoff_ge [Hlen_b [Hoff_end Hcl_v]]].
                    set (off := z_nth db_c.(l_cl_off) cid 0) in *.
                    set (len := z_nth db_c.(l_cl_len) cid 0) in *.
                    set (orig_lits := db_c.(l_db_lits)) in *.
                    set (orig_cl   := clause_of_db db_c cid) in *.
                    pose proof (dbwf_len_off  _ _ _ Hdbwf_c) as Hlo_c.
                    pose proof (dbwf_len_len  _ _ _ Hdbwf_c) as Hll_c.
                    pose proof (dbwf_len_garb _ _ _ Hdbwf_c) as Hlg_c.
                    pose proof (dbwf_len_lits _ _ _ Hdbwf_c) as Hllits_c; fold orig_lits in Hllits_c.
                    pose proof (dbwf_lcnt_bnd _ _ _ Hdbwf_c) as Hnl_b_c.
                    pose proof (dbwf_lcap_bnd _ _ _ Hdbwf_c) as Hlc_b_c.
                    assert (Hlk_off : db_c.(l_cl_off) !! Z.to_nat cid = Some off) by (apply lookup_lt_z_nth; lia).
                    assert (Hlk_len : db_c.(l_cl_len) !! Z.to_nat cid = Some len) by (apply lookup_lt_z_nth; lia).
                    iStep (wp_decl_int_arr tu _ "off"%pstring kernel_cls "cl_off"%pstring "cid"%pstring false)
                      with "Hpoff Hloff Hcid Hst";
                      [discriminate | reflexivity | reflexivity | lia | exact Hlk_off |].
                    iIntros (off_p) "Hpoff Hloff Hcid Hst Hoff".
                    iStep (wp_decl_int_arr tu _ "len"%pstring kernel_cls "cl_len"%pstring "cid"%pstring false)
                      with "Hplen Hllen Hcid Hst";
                      [discriminate | reflexivity | reflexivity | lia | exact Hlk_len |].
                    iIntros (len_p) "Hplen Hllen Hcid Hst Hlen".
                    iApply (wp_decl_bool_const tu). iIntros (drop_p) "Hdrop".
                    iApply (wp_decl_int_const tu); [exact int_bound_0|]. iIntros (wk_p) "Hwk".
                    iApply (wp_decl_int_const tu); [exact int_bound_0|]. iIntros (k_p) "Hk".
                    set (I_k := fun (rem_k : nat) =>
                      (Exists (k wk : Z) (drop_b : bool) (lits_k : list Z),
                         [| k = len - Z.of_nat rem_k /\ 0 <= k <= len /\ 0 <= wk <= k /\
                            Z.of_nat (length lits_k) = db_c.(kdb_lits_cap) /\
                            List.Forall int_bound lits_k /\
                            (forall idx : Z, 0 <= idx -> (idx < off \/ off + wk <= idx) ->
                               lits_k !! Z.to_nat idx = orig_lits !! Z.to_nat idx) /\
                            List.Forall (fun x => In x (z_slice orig_lits off k) /\ assign_of_core c_c x = 0)
                                        (z_slice lits_k off wk) /\
                            (drop_b = false ->
                             NoDup (List.map SatModel.lit_var (z_slice lits_k off wk)) /\
                             forall x : Z, In x (z_slice orig_lits off k) ->
                               In x (z_slice lits_k off wk) \/ assign_of_core c_c x = -1) /\
                            (drop_b = true ->
                             exists x : Z, In x orig_cl /\
                               (assign_of_core c_c x = 1 \/ In (-x) orig_cl)) |] **
                         k_p    |-> primR Tint 1$m (Vint k) **
                         wk_p   |-> primR Tint 1$m (Vint wk) **
                         drop_p |-> primR Tbool 1$m (Vbool drop_b) **
                         len_p  |-> primR Tint 1$m (Vint len) **
                         off_p  |-> primR Tint 1$m (Vint off) **
                         garb_p |-> primR Tint 1$m (Vint garb) **
                         cid_p  |-> primR Tint 1$m (Vint cid) **
                         rnd_p  |-> primR Tint 1$m (Vint (round + 1)) **
                         mr_p   |-> primR Tint 1$m (Vint (N + 1)) **
                         ch_p   |-> primR Tbool 1$m (Vbool ch_c) **
                         one_p  |-> primR Tint 1$m (Vint 1) **
                         c0_p   |-> primR Tint 1$m (Vint c0_v) **
                         this |-> structR kernel_cls 1$m **
                         coreR this 1 c_c ** heurR this 1 kd_c.(kd_heur) **
                         this ,, _field (Field kernel_cls (field_name.Id "num_clauses")) |-> primR Tint 1$m (Vint NC) **
                         this ,, _field (Field kernel_cls (field_name.Id "clause_cap"))  |-> primR Tint 1$m (Vint db_c.(kdb_clause_cap)) **
                         this ,, _field (Field kernel_cls (field_name.Id "num_lits"))    |-> primR Tint 1$m (Vint db_c.(kdb_num_lits)) **
                         this ,, _field (Field kernel_cls (field_name.Id "lits_cap"))    |-> primR Tint 1$m (Vint db_c.(kdb_lits_cap)) **
                         this ,, _field (Field kernel_cls (field_name.Id "cl_off"))      |-> primR (Tptr Tint) 1$m (Vptr db_c.(p_cl_off)) **
                         this ,, _field (Field kernel_cls (field_name.Id "cl_len"))      |-> primR (Tptr Tint) 1$m (Vptr db_c.(p_cl_len)) **
                         this ,, _field (Field kernel_cls (field_name.Id "cl_red"))      |-> primR (Tptr Tint) 1$m (Vptr db_c.(p_cl_red)) **
                         this ,, _field (Field kernel_cls (field_name.Id "cl_garb"))     |-> primR (Tptr Tint) 1$m (Vptr db_c.(p_cl_garb)) **
                         this ,, _field (Field kernel_cls (field_name.Id "cl_glue"))     |-> primR (Tptr Tint) 1$m (Vptr db_c.(p_cl_glue)) **
                         this ,, _field (Field kernel_cls (field_name.Id "cl_pos"))      |-> primR (Tptr Tint) 1$m (Vptr db_c.(p_cl_pos)) **
                         this ,, _field (Field kernel_cls (field_name.Id "remap_buf"))   |-> primR (Tptr Tint) 1$m (Vptr db_c.(p_remap)) **
                         this ,, _field (Field kernel_cls (field_name.Id "db_lits"))     |-> primR (Tptr Tint) 1$m (Vptr db_c.(p_db_lits)) **
                         db_c.(p_cl_off)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_c.(l_cl_off) **
                         db_c.(p_cl_len)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_c.(l_cl_len) **
                         db_c.(p_cl_red)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_c.(l_cl_red) **
                         db_c.(p_cl_garb) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_c.(l_cl_garb) **
                         db_c.(p_cl_glue) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_c.(l_cl_glue) **
                         db_c.(p_cl_pos)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_c.(l_cl_pos) **
                         db_c.(p_remap)   |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_c.(l_remap) **
                         db_c.(p_db_lits) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) lits_k **
                         watchR this 1 kd_c.(kd_watch) ** occR this 1 kd_c.(kd_occ) ** extR this 1 kd_c.(kd_ext) **
                         PostQ)%I).
                    iApply (wp_block_while_fuel tu _ _ _ _ _ I_k (Z.to_nat len)
                              with "[Hk Hwk Hdrop Hlen Hoff Hgarb Hcid Hrnd Hmr Hch Hone Hc0 Hst Hcore Hheur Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch Hocc Hext HQ]").
                    ** (* Base `k = len`: *)
                       unfold I_k.
                       iDestruct 1 as (k wk drop_b lits_fin (Hk_eq & Hk_bnd & Hwk_bnd & Hllits_f & Hiblits_f & Hout_f & Hfor_f & Hnd_f & Hdrop_wit))
                         "(Hk & Hwk & Hdrop & Hlen & Hoff & Hgarb & Hcid & Hrnd & Hmr & Hch & Hone & Hc0 & Hst & Hcore & Hheur & Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits & Hwatch & Hocc & Hext & HQ)".
                       replace k with len in * by lia; clear k Hk_eq Hk_bnd.
                       assert (Hout_len : forall idx : Z, 0 <= idx -> (idx < off \/ off + len <= idx) ->
                         lits_fin !! Z.to_nat idx = orig_lits !! Z.to_nat idx)
                         by (intros idx Hidx Hbd; apply (Hout_f idx Hidx); lia).
                       iStep (wp_cmp_locals tu _ Blt "k"%pstring "len"%pstring k_p len_p 1 1 len len false)
                         with "Hk Hlen";
                         [reflexivity | reflexivity |
                          unfold int_bound, MAX_KERNEL_VARS in *; lia |
                          unfold int_bound, MAX_KERNEL_VARS in *; lia |
                          unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
                       iIntros (ft_k Hft_k) "[Hk Hlen]". iSplitR; [done|].
                       match goal with |- _ (wp_block _ ?rho_fc _ ?K_fc) => set (ρ_fc0 := rho_fc); set (K_fc0 := K_fc) end.
                       assert (Hfinish_cid : forall (kd_next : KernelData) (ch_next : bool) (wk_fin : Z),
                         KernelInv F_orig kd_next ->
                         kd_next.(kd_core).(kc_max_var) = N ->
                         kd_next.(kd_core).(kc_unsat)   = false ->
                         kd_next.(kd_core).(kc_level)   = 0 ->
                         kd_next.(kd_heur) = kd0.(kd_heur) ->
                         kd_next.(kd_occ)  = kd0.(kd_occ) ->
                         kd_next.(kd_ext)  = kd0.(kd_ext) ->
                         kd_next.(kd_db).(kdb_num_clauses) = NC ->
                         kd_next.(kd_db).(l_cl_red)        = kd0.(kd_db).(l_cl_red) ->
                         (forall j : Z, 0 <= j < NC ->
                            z_nth kd_next.(kd_db).(l_cl_garb) j 1 = 0 ->
                            z_nth kd0.(kd_db).(l_cl_garb) j 1 = 0) ->
                         kd_r.(kd_core).(kc_trail_sz) <= kd_next.(kd_core).(kc_trail_sz) ->
                         (ch_next = true -> kd_r.(kd_core).(kc_trail_sz) + 1 <= kd_next.(kd_core).(kc_trail_sz)) ->
                         (ch_next = false ->
                          kd_next.(kd_core) = kd_r.(kd_core) /\
                          forall j : Z, 0 <= j < cid + 1 ->
                            z_nth kd_next.(kd_db).(l_cl_garb) j 1 = 0 ->
                            NoDup (List.map SatModel.lit_var (clause_of_db kd_next.(kd_db) j)) /\
                            List.Forall (fun l => assign_of_core kd_r.(kd_core) l = 0)
                                        (clause_of_db kd_next.(kd_db) j)) ->
                         k_p    |-> primR Tint 1$m (Vint len) **
                         wk_p   |-> primR Tint 1$m (Vint wk_fin) **
                         drop_p |-> primR Tbool 1$m (Vbool drop_b) **
                         len_p  |-> primR Tint 1$m (Vint len) **
                         off_p  |-> primR Tint 1$m (Vint off) **
                         garb_p |-> primR Tint 1$m (Vint garb) **
                         cid_p  |-> primR Tint 1$m (Vint cid) **
                         rnd_p  |-> primR Tint 1$m (Vint (round + 1)) **
                         mr_p   |-> primR Tint 1$m (Vint (N + 1)) **
                         ch_p   |-> primR Tbool 1$m (Vbool ch_next) **
                         one_p  |-> primR Tint 1$m (Vint 1) **
                         c0_p   |-> primR Tint 1$m (Vint c0_v) **
                         kernel_rawR this 1 kd_next ** PostQ
                         |-- wp_block tu ρ_fc0 [] K_fc0).
                       { unfold ρ_fc0, K_fc0.
                         intros kd_n ch_n wk_f Hinv_n Hmv_n Hnu_n Hlvl_n Hh_n Ho_n He_n Hnc_n Hred_n Hgarb_n Htsz_n Hcht_n Hchf_n.
                         iIntros "(Hk & Hwk & Hdrop & Hlen & Hoff & Hgarb & Hcid & Hrnd & Hmr & Hch & Hone & Hc0 & Hraw_n & HQ)".
                         iApply wp_block_nil.
                         iApply (Kdel_int_elim k_p len); [done|]. iFrame "Hk".
                         iApply (Kdel_int_elim wk_p wk_f); [done|]. iFrame "Hwk".
                         iApply (Kdel_bool_elim drop_p drop_b); [done|]. iFrame "Hdrop".
                         iApply (Kdel_int_elim len_p len); [done|]. iFrame "Hlen".
                         iApply (Kdel_int_elim off_p off); [done|]. iFrame "Hoff".
                         iApply Kseq_elim_normal.
                         iStep (wp_stmt_op_local_const tu _ "cid"%pstring Badd _ _ cid_p cid 1 (cid + 1))
                           with "Hcid";
                           [exact cadical_tu_cpp17 | reflexivity |
                            unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
                            unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
                         iIntros "Hcid". iApply wp_block_nil.
                         iApply (Kdel_int_elim garb_p garb); [done|]. iFrame "Hgarb".
                         iApply Kloop_elim_normal. iNext.
                         unfold I_cid.
                         iExists kd_n, (cid + 1), ch_n; iFrame; iPureIntro.
                         refine (conj ltac:(lia) (conj ltac:(lia) (conj Hinv_n (conj Hmv_n (conj Hnu_n
                                  (conj Hlvl_n (conj Hh_n (conj Ho_n (conj He_n
                                  (conj Hnc_n (conj Hred_n (conj Hgarb_n (conj Htsz_n (conj Hcht_n Hchf_n)))))))))))))). }
                       iStep (ib_wp_block_if_elif_r _ _ _ _ [] _ drop_b
                                 (drop_p |-> primR Tbool 1$m (Vbool drop_b))) with "Hdrop";
                         [intros ?; apply wp_op_local_bool_only; reflexivity |].
                       iSplit; iIntros (Hdrop_val) "Hdrop".
                       --- (* `drop_clause == true`: `cl_garb[cid] = one;` *)
                           destruct (ib_drop_compacted_clause_preserves_inv F_orig kd_c cid lits_fin
                                       Hinv_c Hnu_c Hlvl_c Hcid_c Hg_cond Hllits_f Hiblits_f Hout_len
                                       (Hdrop_wit Hdrop_val))
                             as [Hinv_dr Hact_dr].
                           iStep (wp_stmt_set_arr_vars tu _ kernel_cls "cl_garb"%pstring "cid"%pstring "one"%pstring)
                             with "Hpgarb Hlgarb Hst Hcid Hone";
                             [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_garb |].
                           iIntros "Hpgarb Hlgarb Hst Hcid Hone".
                           iApply wp_block_nil. iApply Kseq_elim_normal.
                           iEval (rewrite -Hnc_c) in "Hnc".
                           iApply (Hfinish_cid _ ch_c wk Hinv_dr Hmv_c Hnu_c Hlvl_c Hh_c Ho_c He_c Hnc_c Hred_c).
                           +++ intros j Hj Hg_j'; rewrite -Hnc_c in Hj; destruct (Hact_dr j Hj Hg_j') as [_ [Hg_j _]]; exact (Hgarb_c j ltac:(lia) Hg_j).
                           +++ exact Htsz_ge.
                           +++ exact Hch_true.
                           +++ intros Hchf; destruct (Hch_false Hchf) as [Hc_eq_r Hall_prev].
                               split; [exact Hc_eq_r|].
                               intros j Hj Hg_j'; destruct (Hact_dr j ltac:(lia) Hg_j') as [Hne_jc [Hg_j Hcl_eq]].
                               rewrite Hcl_eq; exact (Hall_prev j ltac:(lia) Hg_j).
                           +++ unfold kernel_rawR, dbR, int_arrR; simpl; iFrame.
                       --- (* `drop_clause == false`: *)
                           destruct (Hnd_f Hdrop_val) as [Hnd_wk Hcov_wk].
                           destruct (ksi_active F_orig kd_c (kinv_sem F_orig kd_c Hinv_c) Hnu_c)
                             as [_ [Hdb_ent_c _]].
                           assert (Hent_wk : SatModel.entails (F_irred_of kd_c) (z_slice lits_fin off wk)).
                           { intros V HV.
                             unfold F_irred_of, SatModel.sat_cnf in HV.
                             pose proof (proj1 (Forall_app _ _ _) HV) as [HV_u _].
                             pose proof (Hdb_ent_c cid Hcid_c Hg_cond V HV) as Hsat_orig.
                             unfold SatModel.sat_clause in Hsat_orig |- *; rewrite !Exists_exists in Hsat_orig *.
                             destruct Hsat_orig as [x [Hx_in Hx_ev]].
                             destruct (Hcov_wk x Hx_in) as [Hx_wk | Hx_m1]; [exists x; refine (conj Hx_wk Hx_ev)|].
                             exfalso; rewrite List.Forall_forall in Hcl_v.
                             pose proof (proj1 (Hcl_v x Hx_in)) as Hvx; rewrite -Hmv_c in Hvx.
                             pose proof (ib_level0_false_lit_eval_false _ c_c x V Hcwf_c Hlvl_c Hvx Hx_m1 HV_u) as Hx_f.
                             congruence. }
                           assert (Hincl_wk : incl (z_slice lits_fin off wk) orig_cl)
                             by (intros x Hx; rewrite List.Forall_forall in Hfor_f; exact (proj1 (Hfor_f x Hx))).
                           iApply (ib_wp_if_r _ _ _ _ _ (bool_decide (wk = 0))
                                     (wk_p |-> primR Tint 1$m (Vint wk))
                                     with "[$Hwk Hk Hdrop Hlen Hoff Hgarb Hcid Hrnd Hmr Hch Hone Hc0 Hst Hcore Hheur Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch Hocc Hext HQ]");
                             [intros ?; apply wp_cmp_local_const;
                                [reflexivity | unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_0 | reflexivity] |].
                           iSplit; iIntros (Hwk_0) "Hwk".
                           +++ (* `write_k == 0`: `unsat = true; return;` *)
                               apply bool_decide_eq_true_1 in Hwk_0; subst wk.
                               assert (Hlits_orig : lits_fin = orig_lits).
                               { apply list_eq; intros ii.
                                 destruct (lt_dec ii (length orig_lits)) as [Hii | Hii];
                                   [replace ii with (Z.to_nat (Z.of_nat ii)) by lia;
                                    apply Hout_f; lia |
                                    rewrite !lookup_ge_None_2; [reflexivity | lia..]]. }
                               subst lits_fin.
                               assert (Hall_m1 : List.Forall (fun l => assign_of_core c_c l = -1) orig_cl).
                               { apply List.Forall_forall; intros x Hx.
                                 destruct (Hcov_wk x Hx) as [Hbad | Hx_m1]; [rewrite z_slice_0 in Hbad; contradiction | exact Hx_m1]. }
                               pose proof (ib_level0_falsified_clause_unsat F_orig kd_c cid Hinv_c Hnu_c Hlvl_c Hcid_c Hg_cond Hall_m1) as Hunsat_c.
                               pose proof (kernel_set_unsat_preserves_inv F_orig kd_c Hinv_c Hunsat_c) as Hinv_uc.
                               iApply wp_seq.
                               unfold coreR.
                               iDestruct "Hcore" as "(Hm & Hu & Hc_rc)".
                               iEval (rewrite Hnu_c) in "Hu".
                               iStep (wp_stmt_set_field_bool_const tu _ kernel_cls "unsat"%pstring _ _ this 1 false true)
                                 with "Hu Hst"; [exact cadical_tu_cpp17 | reflexivity |].
                               iIntros "Hu Hst".
                               iApply wp_block_return_void; [reflexivity|].
                               iApply Kseq_elim_ret_void. unfold K_fc0.
                               iApply (Kdel_int_elim k_p len); [done|]. iFrame "Hk".
                               iApply (Kdel_int_elim wk_p 0); [done|]. iFrame "Hwk".
                               iApply (Kdel_bool_elim drop_p drop_b); [done|]. iFrame "Hdrop".
                               iApply (Kdel_int_elim len_p len); [done|]. iFrame "Hlen".
                               iApply (Kdel_int_elim off_p off); [done|]. iFrame "Hoff".
                               iApply Kseq_elim_ret_void.
                               iApply (Kdel_int_elim garb_p garb); [done|]. iFrame "Hgarb".
                               iApply Kloop_elim_ret_void.
                               iApply Kseq_elim_ret_void.
                               iApply (Kdel_int_elim cid_p cid); [done|]. iFrame "Hcid".
                               iApply Kseq_elim_ret_void.
                               iApply Kloop_elim_ret_void.
                               iApply Kseq_elim_ret_void.
                               iApply (Kdel_int_elim rnd_p (round + 1)); [done|]. iFrame "Hrnd".
                               iApply (Kdel_int_elim mr_p (N + 1)); [done|]. iFrame "Hmr".
                               iApply (Kdel_bool_elim ch_p ch_c); [done|]. iFrame "Hch".
                               iApply (Kdel_int_elim one_p 1); [done|]. iFrame "Hone".
                               iApply (Kdel_int_elim c0_p c0_v); [done|]. iFrame "Hc0".
                               iApply Kmeth_void_direct. iIntros (rp) "Hrp".
                               iEval (rewrite -Hnc_c) in "Hnc".
                               unfold PostQ; cbv zeta in Hinv_uc.
                               match type of Hinv_uc with KernelInv _ ?kdu =>
                                 iApply ("HQ" $! rp kdu with "[%] [Hst Hm Hu Hc_rc Hheur Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch Hocc Hext] Hrp")
                               end.
                               *** unfold PostP; simpl.
                                   refine (conj Hmv_c (conj Hh_c (conj Ho_c (conj He_c (conj Hnc_c (conj Hred_c
                                            (conj (fun Hbad => ltac:(congruence)) (fun Hbad => ltac:(discriminate))))))))).
                               *** unfold kernel_stateR, kernel_rawR, coreR, dbR, int_arrR; simpl; iFrame; iPureIntro; exact Hinv_uc.
                           +++ (* `write_k >= 1`: *)
                               apply bool_decide_eq_false_1 in Hwk_0.
                               iApply (ib_wp_if_seq_r _ _ _ _ [] _ (bool_decide (wk = 1))
                                         (wk_p |-> primR Tint 1$m (Vint wk))
                                         with "[$Hwk Hk Hdrop Hlen Hoff Hgarb Hcid Hrnd Hmr Hch Hone Hc0 Hst Hcore Hheur Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch Hocc Hext HQ]");
                                 [intros ?; apply wp_cmp_local_const;
                                    [reflexivity | unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 | reflexivity] |].
                               iSplit; iIntros (Hwk_1) "Hwk".
                               *** (* `write_k == 1`: *)
                                   apply bool_decide_eq_true_1 in Hwk_1; subst wk.
                                   set (u := z_nth lits_fin off 0).
                                   assert (Hlk_u : lits_fin !! Z.to_nat off = Some u) by (apply lookup_lt_z_nth; lia).
                                   rewrite !(ib_z_slice_1 lits_fin off u Hoff_ge Hlk_u) in Hfor_f Hent_wk.
                                   inversion Hfor_f as [| x0_f l0_f [Hu_in Hu_a0] _]; subst x0_f l0_f.
                                   rewrite List.Forall_forall in Hcl_v.
                                   destruct (Hcl_v u Hu_in) as [Hvu Hel_u].
                                   destruct (ib_unit_compacted_clause_assign_preserves_inv F_orig kd_c cid u lits_fin
                                               Hinv_c Hnu_c Hlvl_c Hcid_c Hg_cond Hu_in Hu_a0 Hent_wk
                                               Hllits_f Hiblits_f Hout_len)
                                     as [Hinv_u Hact_u].
                                   iStep (wp_decl_int_arr tu _ "u"%pstring kernel_cls "db_lits"%pstring "off"%pstring false)
                                     with "Hplits Hllits Hoff Hst";
                                     [discriminate | reflexivity | reflexivity | lia | exact Hlk_u |].
                                   iIntros (u_p) "Hplits Hllits Hoff Hst Hu_loc".
                                   iStep (wp_stmt_set_arr_vars tu _ kernel_cls "cl_garb"%pstring "cid"%pstring "one"%pstring)
                                     with "Hpgarb Hlgarb Hst Hcid Hone";
                                     [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_garb |].
                                   iIntros "Hpgarb Hlgarb Hst Hcid Hone".
                                   iStep (wp_decl_mcall1_local _ "uval"%pstring "u"%pstring fn_val m_val _ _
                                             this u_p 1 1 u 0 (coreR this 1 c_c)
                                             (this |-> structR kernel_cls 1$m ** coreR this 1 c_c))
                                     with "Hst Hu_loc Hcore";
                                     [discriminate | reflexivity | reflexivity | exact m_val_in_tu | reflexivity | done | |].
                                   ---- intros p1 Qm. iIntros "(Hst & Hp1 & Hcore & HQm)".
                                        iApply (wp_m_val this p1 1 1 1 NC u c_c with "[$Hst $Hcore $Hp1 HQm]");
                                          [exact Hcwf_c | rewrite Hmv_c; exact Hvu |].
                                        iIntros (rp) "Hst Hcore Hp1 Hrp".
                                        rewrite Hu_a0; iApply ("HQm" with "Hp1 [$Hst $Hcore] Hrp").
                                   ---- iIntros (uv_p) "[Hst Hcore] Hu_loc Huv".
                                        iStep (wp_block_if_then_r tu _ _ _ _ _ false
                                                  (uv_p |-> primR Tint 1$m (Vint 0))) with "Huv";
                                          [intros ?; apply wp_cmp_local_const; [reflexivity | exact int_bound_0 | exact int_bound_0 | reflexivity] |].
                                        iSplit; [iIntros (Hbad); discriminate | iIntros (_) "Huv"].
                                        iStep (wp_block_if_then_r tu _ _ _ _ _ true
                                                  (uv_p |-> primR Tint 1$m (Vint 0))) with "Huv";
                                          [intros ?; apply wp_cmp_local_const; [reflexivity | exact int_bound_0 | exact int_bound_0 | reflexivity] |].
                                        iSplit; [|iIntros (Hbad); discriminate].
                                        iIntros (_) "Huv".
                                        iStep (ib_wp_assign_lit_neg1 _ "u"%pstring _ _ this u_p 1 1 NC c_c u)
                                          with "Hst Hcore Hu_loc";
                                          [reflexivity | reflexivity | exact Hcwf_c | rewrite Hmv_c; exact Hvu | exact Hel_u | exact Hu_a0 |].
                                        iIntros "Hst Hc_u Hu_loc".
                                        iStep (wp_stmt_set_local_bool tu _ "changed"%pstring [] _ ch_p ch_c true)
                                          with "Hch"; [exact cadical_tu_cpp17 | reflexivity |].
                                        iIntros "Hch". iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                                        iApply (Kdel_int_elim uv_p 0); [done|]. iFrame "Huv".
                                        iApply (Kdel_int_elim u_p u); [done|]. iFrame "Hu_loc".
                                        iApply Kseq_elim_normal.
                                        iEval (rewrite -Hnc_c) in "Hnc".
                                        iApply (Hfinish_cid _ true 1 Hinv_u Hmv_c Hnu_c Hlvl_c Hh_c Ho_c He_c Hnc_c Hred_c);
                                          [intros j Hj Hg_j'; rewrite -Hnc_c in Hj; destruct (Hact_u j Hj Hg_j') as [_ [Hg_j _]]; exact (Hgarb_c j ltac:(lia) Hg_j) |
                                           simpl; lia | intros _; simpl; lia | intros Hbad; discriminate |
                                           unfold kernel_rawR, dbR, int_arrR; simpl; iFrame].
                               *** (* `2 <= write_k <= len`: `cl_len[cid] = write_k;` *)
                                   apply bool_decide_eq_false_1 in Hwk_1.
                                   assert (Hwk_2 : 2 <= wk <= len) by lia.
                                   assert (Hout_sh : forall idx : Z,
                                     (0 <= idx < off \/ off + wk <= idx < db_c.(kdb_lits_cap)) ->
                                     lits_fin !! Z.to_nat idx = orig_lits !! Z.to_nat idx)
                                     by (intros idx Hbd; apply Hout_f; lia).
                                   destruct (kernel_shrink_clause_preserves_inv F_orig kd_c cid wk lits_fin
                                               Hinv_c Hnu_c Hlvl_c Hcid_c Hg_cond Hwk_2 Hllits_f Hiblits_f
                                               Hout_sh Hincl_wk Hent_wk)
                                     as [_ [Hinv_sh [Hcl_cid_sh Hcl_oth_sh]]].
                                   iStep (wp_stmt_set_arr_vars tu _ kernel_cls "cl_len"%pstring "cid"%pstring "write_k"%pstring)
                                     with "Hplen Hllen Hst Hcid Hwk";
                                     [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_len |].
                                   iIntros "Hplen Hllen Hst Hcid Hwk".
                                   iApply wp_block_nil. iApply Kseq_elim_normal.
                                   iEval (rewrite -Hnc_c) in "Hnc".
                                   iApply (Hfinish_cid _ ch_c wk Hinv_sh Hmv_c Hnu_c Hlvl_c Hh_c Ho_c He_c Hnc_c Hred_c Hgarb_c Htsz_ge Hch_true).
                                   ---- intros Hchf; destruct (Hch_false Hchf) as [Hc_eq_r Hall_prev].
                                        split; [exact Hc_eq_r|].
                                        intros j Hj Hg_j.
                                        destruct (Z.eq_dec j cid) as [-> | Hne_jc].
                                        ++++ change (clause_of_db _ cid) with (clause_of_db {| kdb_num_clauses := db_c.(kdb_num_clauses); kdb_clause_cap := db_c.(kdb_clause_cap); kdb_num_lits := db_c.(kdb_num_lits); kdb_lits_cap := db_c.(kdb_lits_cap); p_cl_off := db_c.(p_cl_off); l_cl_off := db_c.(l_cl_off); p_cl_len := db_c.(p_cl_len); l_cl_len := <[Z.to_nat cid := wk]> db_c.(l_cl_len); p_cl_red := db_c.(p_cl_red); l_cl_red := db_c.(l_cl_red); p_cl_garb := db_c.(p_cl_garb); l_cl_garb := db_c.(l_cl_garb); p_cl_glue := db_c.(p_cl_glue); l_cl_glue := db_c.(l_cl_glue); p_cl_pos := db_c.(p_cl_pos); l_cl_pos := db_c.(l_cl_pos); p_remap := db_c.(p_remap); l_remap := db_c.(l_remap); p_db_lits := db_c.(p_db_lits); l_db_lits := lits_fin |} cid).
                                             rewrite Hcl_cid_sh; split; [exact Hnd_wk|].
                                             eapply List.Forall_impl; [|exact Hfor_f]; intros l [_ Hal0]; rewrite -Hc_eq_r; exact Hal0.
                                        ++++ change (clause_of_db _ j) with (clause_of_db {| kdb_num_clauses := db_c.(kdb_num_clauses); kdb_clause_cap := db_c.(kdb_clause_cap); kdb_num_lits := db_c.(kdb_num_lits); kdb_lits_cap := db_c.(kdb_lits_cap); p_cl_off := db_c.(p_cl_off); l_cl_off := db_c.(l_cl_off); p_cl_len := db_c.(p_cl_len); l_cl_len := <[Z.to_nat cid := wk]> db_c.(l_cl_len); p_cl_red := db_c.(p_cl_red); l_cl_red := db_c.(l_cl_red); p_cl_garb := db_c.(p_cl_garb); l_cl_garb := db_c.(l_cl_garb); p_cl_glue := db_c.(p_cl_glue); l_cl_glue := db_c.(l_cl_glue); p_cl_pos := db_c.(p_cl_pos); l_cl_pos := db_c.(l_cl_pos); p_remap := db_c.(p_remap); l_remap := db_c.(l_remap); p_db_lits := db_c.(p_db_lits); l_db_lits := lits_fin |} j).
                                             rewrite (Hcl_oth_sh j ltac:(lia) Hne_jc Hg_j); exact (Hall_prev j ltac:(lia) Hg_j).
                                   ---- unfold kernel_rawR, dbR, int_arrR; simpl; iFrame.
                    ** (* Step `0 <= k < len` of `I_k`: *)
                       intros rem_k'. unfold I_k.
                       iDestruct 1 as (k wk drop_b lits_k (Hk_eq & Hk_bnd & Hwk_bnd & Hllits_k & Hiblits_k & Hout_k & Hfor_k & Hnd_k & Hdrop_wit))
                         "(Hk & Hwk & Hdrop & Hlen & Hoff & Hgarb & Hcid & Hrnd & Hmr & Hch & Hone & Hc0 & Hst & Hcore & Hheur & Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits & Hwatch & Hocc & Hext & HQ)".
                       assert (Hk_lt : 0 <= k < len) by lia.
                       iStep (wp_cmp_locals tu _ Blt "k"%pstring "len"%pstring k_p len_p 1 1 k len true)
                         with "Hk Hlen";
                         [reflexivity | reflexivity |
                          unfold int_bound, MAX_KERNEL_VARS in *; lia |
                          unfold int_bound, MAX_KERNEL_VARS in *; lia |
                          unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
                       iIntros (ft_k Hft_k) "[Hk Hlen]". iExists true. iSplitR; [done|].
                       set (src := off + k).
                       set (lit := z_nth orig_lits src 0).
                       assert (Hlk_orig_lit : orig_lits !! Z.to_nat src = Some lit)
                         by (apply lookup_lt_z_nth; unfold src; lia).
                       assert (Hlk_k_lit : lits_k !! Z.to_nat src = Some lit)
                         by (rewrite (Hout_k src ltac:(unfold src; lia) (or_intror ltac:(unfold src; lia))); exact Hlk_orig_lit).
                       assert (Hlit_in_orig : In lit orig_cl)
                         by exact (lookup_in_z_slice orig_lits off len k lit Hoff_ge Hk_lt Hlk_orig_lit).
                       assert (Hv_lit : CdclModel.valid_lit_n N lit)
                         by (rewrite List.Forall_forall in Hcl_v; exact (proj1 (Hcl_v lit Hlit_in_orig))).
                       assert (Hib_lit : int_bound lit)
                         by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
                       assert (Hib_nlit : int_bound (-lit))
                         by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
                       set (lv := assign_of_core c_c lit).
                       pose proof (proj1 (cwf_vals_sym _ _ Hcwf_c lit ltac:(rewrite Hmv_c; exact Hv_lit))) as Hlv_tri;
                         fold lv in Hlv_tri.
                       assert (Hib_lv : int_bound lv)
                         by (destruct Hlv_tri as [-> | [-> | ->]]; unfold int_bound; lia).
                       assert (Hpref_snoc : z_slice orig_lits off (k + 1) = z_slice orig_lits off k ++ [lit])
                         by exact (z_slice_snoc orig_lits off k lit Hoff_ge ltac:(lia) Hlk_orig_lit).
                       iStep (wp_decl_int_op_vars tu _ "src"%pstring "off"%pstring "k"%pstring Badd _ _
                                 off_p k_p 1 1 off k src) with "Hoff Hk";
                         [discriminate | discriminate | reflexivity | reflexivity |
                          unfold int_bound, MAX_ARENA_CAP in *; lia |
                          unfold int_bound, MAX_KERNEL_VARS in *; lia |
                          unfold src, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
                       iIntros (src_p) "Hoff Hk Hsrc".
                       iStep (wp_decl_int_arr tu _ "lit"%pstring kernel_cls "db_lits"%pstring "src"%pstring false)
                         with "Hplits Hllits Hsrc Hst";
                         [discriminate | reflexivity | reflexivity | unfold src; lia | exact Hlk_k_lit |].
                       iIntros (lit_p) "Hplits Hllits Hsrc Hst Hlit".
                       iStep (wp_decl_mcall1_local _ "lv"%pstring "lit"%pstring fn_val m_val _ _
                                 this lit_p 1 1 lit lv (coreR this 1 c_c)
                                 (this |-> structR kernel_cls 1$m ** coreR this 1 c_c))
                         with "Hst Hlit Hcore";
                         [discriminate | reflexivity | reflexivity | exact m_val_in_tu | reflexivity | done | |].
                       --- intros p1 Qm. iIntros "(Hst & Hp1 & Hcore & HQm)".
                           iApply (wp_m_val this p1 1 1 1 NC lit c_c with "[$Hst $Hcore $Hp1 HQm]");
                             [exact Hcwf_c | rewrite Hmv_c; exact Hv_lit |].
                           iIntros (rp) "Hst Hcore Hp1 Hrp". iApply ("HQm" with "Hp1 [$Hst $Hcore] Hrp").
                       --- iIntros (lv_p) "[Hst Hcore] Hlit Hlv".
                           iStep (ib_wp_block_if_elif_r _ _ _ _ _ _ (bool_decide (lv > 0))
                                     (lv_p |-> primR Tint 1$m (Vint lv))) with "Hlv";
                             [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_lv | exact int_bound_0 | reflexivity] |].
                           iSplit; iIntros (Hlv_gt) "Hlv".
                           +++ (* `lv > 0`: *)
                               apply bool_decide_eq_true_1 in Hlv_gt.
                               assert (Hal_1 : assign_of_core c_c lit = 1)
                                 by (unfold lv in Hlv_gt; destruct Hlv_tri as [He | [He | He]]; lia).
                               iStep (wp_stmt_set_local_bool tu _ "drop_clause"%pstring [] _ drop_p drop_b true)
                                 with "Hdrop"; [exact cadical_tu_cpp17 | reflexivity |].
                               iIntros "Hdrop". iApply wp_block_nil. iApply Kseq_elim_normal.
                               iStep (wp_stmt_op_local_const tu _ "k"%pstring Badd [] _ k_p k 1 (k + 1)) with "Hk";
                                 [exact cadical_tu_cpp17 | reflexivity |
                                  unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
                                  unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
                               iIntros "Hk". iApply wp_block_nil.
                               iApply (Kdel_int_elim lv_p lv); [done|]. iFrame "Hlv".
                               iApply (Kdel_int_elim lit_p lit); [done|]. iFrame "Hlit".
                               iApply (Kdel_int_elim src_p src); [done|]. iFrame "Hsrc".
                               iApply Kloop_elim_normal. iNext.
                               unfold I_k. iExists (k + 1), wk, true, lits_k; iFrame; iPureIntro.
                               refine (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia) (conj Hllits_k
                                        (conj Hiblits_k (conj Hout_k (conj _ (conj (fun Hb => ltac:(discriminate)) _)))))))).
                               *** rewrite Hpref_snoc; eapply List.Forall_impl; [|exact Hfor_k];
                                     intros x [Hx Ha0]; split; [apply in_app_iff; left; exact Hx | exact Ha0].
                               *** intros _; exists lit; refine (conj Hlit_in_orig (or_introl Hal_1)).
                           +++ (* `lv <= 0`: `else if (lv == 0)` *)
                               apply bool_decide_eq_false_1 in Hlv_gt.
                               iApply (ib_wp_if_skip_r _ _ _ _ _ (bool_decide (lv = 0))
                                         (lv_p |-> primR Tint 1$m (Vint lv))
                                         with "[$Hlv Hk Hwk Hdrop Hlen Hoff Hgarb Hcid Hrnd Hmr Hch Hone Hc0 Hst Hcore Hheur Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch Hocc Hext Hsrc Hlit HQ]");
                                 [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_lv | exact int_bound_0 | reflexivity] |].
                               iSplit; iIntros (Hlv_0) "Hlv".
                               *** (* `lv == 0`: *)
                                   apply bool_decide_eq_true_1 in Hlv_0.
                                   assert (Hal_0 : assign_of_core c_c lit = 0) by exact Hlv_0.
                                   iApply (wp_decl_bool_const tu); iIntros (dup_p) "Hdup".
                                   iApply (wp_decl_int_const tu); [exact int_bound_0|]. iIntros (m_p) "Hm_loc".
                                   set (OutF_m :=
                                     (lv_p   |-> primR Tint 1$m (Vint lv) **
                                      src_p  |-> primR Tint 1$m (Vint src) **
                                      k_p    |-> primR Tint 1$m (Vint k) **
                                      len_p  |-> primR Tint 1$m (Vint len) **
                                      garb_p |-> primR Tint 1$m (Vint garb) **
                                      cid_p  |-> primR Tint 1$m (Vint cid) **
                                      rnd_p  |-> primR Tint 1$m (Vint (round + 1)) **
                                      mr_p   |-> primR Tint 1$m (Vint (N + 1)) **
                                      ch_p   |-> primR Tbool 1$m (Vbool ch_c) **
                                      one_p  |-> primR Tint 1$m (Vint 1) **
                                      c0_p   |-> primR Tint 1$m (Vint c0_v) **
                                      coreR this 1 c_c ** heurR this 1 kd_c.(kd_heur) **
                                      this ,, _field (Field kernel_cls (field_name.Id "num_clauses")) |-> primR Tint 1$m (Vint NC) **
                                      this ,, _field (Field kernel_cls (field_name.Id "clause_cap"))  |-> primR Tint 1$m (Vint db_c.(kdb_clause_cap)) **
                                      this ,, _field (Field kernel_cls (field_name.Id "num_lits"))    |-> primR Tint 1$m (Vint db_c.(kdb_num_lits)) **
                                      this ,, _field (Field kernel_cls (field_name.Id "lits_cap"))    |-> primR Tint 1$m (Vint db_c.(kdb_lits_cap)) **
                                      this ,, _field (Field kernel_cls (field_name.Id "cl_off"))      |-> primR (Tptr Tint) 1$m (Vptr db_c.(p_cl_off)) **
                                      this ,, _field (Field kernel_cls (field_name.Id "cl_len"))      |-> primR (Tptr Tint) 1$m (Vptr db_c.(p_cl_len)) **
                                      this ,, _field (Field kernel_cls (field_name.Id "cl_red"))      |-> primR (Tptr Tint) 1$m (Vptr db_c.(p_cl_red)) **
                                      this ,, _field (Field kernel_cls (field_name.Id "cl_garb"))     |-> primR (Tptr Tint) 1$m (Vptr db_c.(p_cl_garb)) **
                                      this ,, _field (Field kernel_cls (field_name.Id "cl_glue"))     |-> primR (Tptr Tint) 1$m (Vptr db_c.(p_cl_glue)) **
                                      this ,, _field (Field kernel_cls (field_name.Id "cl_pos"))      |-> primR (Tptr Tint) 1$m (Vptr db_c.(p_cl_pos)) **
                                      this ,, _field (Field kernel_cls (field_name.Id "remap_buf"))   |-> primR (Tptr Tint) 1$m (Vptr db_c.(p_remap)) **
                                      db_c.(p_cl_off)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_c.(l_cl_off) **
                                      db_c.(p_cl_len)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_c.(l_cl_len) **
                                      db_c.(p_cl_red)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_c.(l_cl_red) **
                                      db_c.(p_cl_garb) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_c.(l_cl_garb) **
                                      db_c.(p_cl_glue) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_c.(l_cl_glue) **
                                      db_c.(p_cl_pos)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_c.(l_cl_pos) **
                                      db_c.(p_remap)   |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_c.(l_remap) **
                                      watchR this 1 kd_c.(kd_watch) ** occR this 1 kd_c.(kd_occ) ** extR this 1 kd_c.(kd_ext) **
                                      PostQ)%I).
                                   set (I_m := fun (rem_m : nat) =>
                                     (Exists (m_idx : Z) (dup_b drop_m : bool),
                                        [| m_idx = wk - Z.of_nat rem_m /\ 0 <= m_idx <= wk /\
                                           (drop_m = true ->
                                            exists x : Z, In x orig_cl /\ (assign_of_core c_c x = 1 \/ In (-x) orig_cl)) /\
                                           (drop_m = false ->
                                            drop_b = false /\
                                            forall j : Z, 0 <= j < m_idx -> z_nth lits_k (off + j) 0 <> -lit) /\
                                           (dup_b = true <->
                                            exists j : Z, 0 <= j < m_idx /\ z_nth lits_k (off + j) 0 = lit) |] **
                                        m_p    |-> primR Tint 1$m (Vint m_idx) **
                                        dup_p  |-> primR Tbool 1$m (Vbool dup_b) **
                                        drop_p |-> primR Tbool 1$m (Vbool drop_m) **
                                        lit_p  |-> primR Tint 1$m (Vint lit) **
                                        wk_p   |-> primR Tint 1$m (Vint wk) **
                                        off_p  |-> primR Tint 1$m (Vint off) **
                                        this   |-> structR kernel_cls 1$m **
                                        this ,, _field (Field kernel_cls (field_name.Id "db_lits")) |-> primR (Tptr Tint) 1$m (Vptr db_c.(p_db_lits)) **
                                        db_c.(p_db_lits) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) lits_k **
                                        OutF_m)%I).
                                   iApply (wp_block_while_fuel tu _ _ _ _ _ I_m (Z.to_nat wk)
                                             with "[Hm_loc Hdup Hdrop Hlv Hlit Hsrc Hk Hwk Hlen Hoff Hgarb Hcid Hrnd Hmr Hch Hone Hc0 Hst Hcore Hheur Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch Hocc Hext HQ]").
                                   ---- (* Base `m_idx = wk`: *)
                                        unfold I_m, OutF_m.
                                        iDestruct 1 as (m_idx dup_b drop_m (Hm_eq & Hm_bnd & Hdrm_t & Hdrm_f & Hdup_iff))
                                          "(Hm_loc & Hdup & Hdrop & Hlit & Hwk & Hoff & Hst & Hplits & Hllits & Hlv & Hsrc & Hk & Hlen & Hgarb & Hcid & Hrnd & Hmr & Hch & Hone & Hc0 & Hcore & Hheur & Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hwatch & Hocc & Hext & HQ)".
                                        replace m_idx with wk in * by lia; clear m_idx Hm_eq Hm_bnd.
                                        iStep (wp_cmp_locals tu _ Blt "m"%pstring "write_k"%pstring m_p wk_p 1 1 wk wk false)
                                          with "Hm_loc Hwk";
                                          [reflexivity | reflexivity |
                                           unfold int_bound, MAX_KERNEL_VARS in *; lia |
                                           unfold int_bound, MAX_KERNEL_VARS in *; lia |
                                           unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
                                        iIntros (ft_m Hft_m) "[Hm_loc Hwk]". iSplitR; [done|].
                                        iStep (wp_block_if_then_r tu _ _ _ _ _ (negb dup_b)
                                                  (dup_p |-> primR Tbool 1$m (Vbool dup_b))) with "Hdup";
                                          [intros ?; apply wp_cmp_not_local_bool; reflexivity |].
                                        iSplit; iIntros (Hndup) "Hdup".
                                        ++++ (* `!dup`: *)
                                             destruct dup_b; [discriminate | clear Hndup].
                                             set (dst := off + wk).
                                             assert (Hlk_dst : lits_k !! Z.to_nat dst = Some (z_nth lits_k dst 0))
                                               by (apply lookup_lt_z_nth; unfold dst; lia).
                                             iStep (wp_decl_int_op_vars tu _ "dst"%pstring "off"%pstring "write_k"%pstring Badd _ _
                                                       off_p wk_p 1 1 off wk dst) with "Hoff Hwk";
                                               [discriminate | discriminate | reflexivity | reflexivity |
                                                unfold int_bound, MAX_ARENA_CAP in *; lia |
                                                unfold int_bound, MAX_KERNEL_VARS in *; lia |
                                                unfold dst, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
                                             iIntros (dst_p) "Hoff Hwk Hdst".
                                             iStep (wp_stmt_set_arr_vars tu _ kernel_cls "db_lits"%pstring "dst"%pstring "lit"%pstring)
                                               with "Hplits Hllits Hst Hdst Hlit";
                                               [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | unfold dst; lia | exact Hlk_dst |].
                                             iIntros "Hplits Hllits Hst Hdst Hlit".
                                             iStep (wp_stmt_op_local_const tu _ "write_k"%pstring Badd [] _ wk_p wk 1 (wk + 1)) with "Hwk";
                                               [exact cadical_tu_cpp17 | reflexivity |
                                                unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
                                                unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
                                             iIntros "Hwk". iApply wp_block_nil.
                                             iApply (Kdel_int_elim dst_p dst); [done|]. iFrame "Hdst".
                                             iApply Kseq_elim_normal. iApply wp_block_nil.
                                             iApply (Kdel_int_elim m_p wk); [done|]. iFrame "Hm_loc".
                                             iApply (Kdel_bool_elim dup_p false); [done|]. iFrame "Hdup".
                                             iApply Kseq_elim_normal.
                                             iStep (wp_stmt_op_local_const tu _ "k"%pstring Badd [] _ k_p k 1 (k + 1)) with "Hk";
                                               [exact cadical_tu_cpp17 | reflexivity |
                                                unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
                                                unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
                                             iIntros "Hk". iApply wp_block_nil.
                                             iApply (Kdel_int_elim lv_p lv); [done|]. iFrame "Hlv".
                                             iApply (Kdel_int_elim lit_p lit); [done|]. iFrame "Hlit".
                                             iApply (Kdel_int_elim src_p src); [done|]. iFrame "Hsrc".
                                             iApply Kloop_elim_normal. iNext.
                                             set (lits_next := <[Z.to_nat dst := lit]> lits_k).
                                             assert (Hsl_next : z_slice lits_next off (wk + 1) = z_slice lits_k off wk ++ [lit]).
                                             { unfold lits_next.
                                               rewrite (z_slice_snoc (<[Z.to_nat dst := lit]> lits_k) off wk lit Hoff_ge ltac:(lia));
                                                 [|unfold dst; apply list_lookup_insert_eq; lia].
                                               rewrite (z_slice_insert_outside lits_k off wk dst lit Hoff_ge ltac:(lia) ltac:(unfold dst; lia) ltac:(unfold dst; lia)).
                                               reflexivity. }
                                             unfold I_k. iExists (k + 1), (wk + 1), drop_m, lits_next; iFrame; iPureIntro.
                                             refine (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia)
                                                      (conj (ltac:(unfold lits_next; rewrite length_insert; exact Hllits_k))
                                                      (conj (Forall_insert_Z _ _ _ _ Hiblits_k Hib_lit) (conj _ (conj _ (conj _ Hdrm_t)))))))).
                                             **** intros idx Hidx Hout_n; unfold lits_next.
                                                  rewrite list_lookup_insert_ne; [apply (Hout_k idx Hidx); lia | unfold dst; lia].
                                             **** rewrite Hsl_next Hpref_snoc; apply Forall_app; split.
                                                  ----- eapply List.Forall_impl; [|exact Hfor_k];
                                                          intros x [Hx Ha0]; split; [apply in_app_iff; left; exact Hx | exact Ha0].
                                                  ----- constructor; [split; [apply in_app_iff; right; left; reflexivity | exact Hal_0] | constructor].
                                             **** intros Hdrm0.
                                                  destruct (Hdrm_f Hdrm0) as [Hdrb0 Hno_neg].
                                                  destruct (Hnd_k Hdrb0) as [Hnd_prev Hcov_prev].
                                                  rewrite Hsl_next Hpref_snoc List.map_app.
                                                  split.
                                                  ----- apply ib_NoDup_snoc; [exact Hnd_prev|].
                                                        intros Hin_map.
                                                        apply in_map_iff in Hin_map as [x [Hvar_eq Hx_in]].
                                                        destruct (z_slice_in_lookup lits_k off wk x Hoff_ge ltac:(lia) Hx_in)
                                                          as [j0 [Hj0 Hlk_j0]].
                                                        assert (Hz_j0 : z_nth lits_k (off + j0) 0 = x)
                                                          by (apply z_nth_lookup; [lia | exact Hlk_j0]).
                                                        rewrite List.Forall_forall in Hfor_k.
                                                        pose proof (proj1 (Hfor_k x Hx_in)) as Hx_pref.
                                                        destruct (z_slice_in_lookup orig_lits off k x Hoff_ge ltac:(lia) Hx_pref)
                                                          as [j1 [Hj1 Hlk_j1]].
                                                        pose proof (lookup_in_z_slice orig_lits off len j1 x Hoff_ge ltac:(lia) Hlk_j1) as Hx_orig.
                                                        rewrite List.Forall_forall in Hcl_v.
                                                        pose proof (proj1 (Hcl_v x Hx_orig)) as Hvx.
                                                        destruct (InprocessingModel.lit_var_eq_cases x lit (proj1 Hvx) (proj1 Hv_lit) Hvar_eq)
                                                          as [-> | ->].
                                                        +++++ assert (Hdup_t : false = true)
                                                                by (apply (proj2 Hdup_iff); exists j0; refine (conj Hj0 Hz_j0)).
                                                              discriminate.
                                                        +++++ exact (Hno_neg j0 Hj0 Hz_j0).
                                                  ----- intros x Hx; apply in_app_iff in Hx as [Hx_old | [<- | []]];
                                                          [destruct (Hcov_prev x Hx_old) as [Hx_w | Hx_m1];
                                                             [left; apply in_app_iff; left; exact Hx_w | right; exact Hx_m1] |
                                                           left; apply in_app_iff; right; left; reflexivity].
                                        ++++ (* `dup == true`: *)
                                             destruct dup_b; [clear Hndup | discriminate].
                                             destruct (proj1 Hdup_iff eq_refl) as [j0 [Hj0 Hz_j0]].
                                             assert (Hlit_in_wk : In lit (z_slice lits_k off wk))
                                               by (apply (lookup_in_z_slice lits_k off wk j0 lit Hoff_ge Hj0); rewrite -Hz_j0; apply lookup_lt_z_nth; lia).
                                             iApply wp_block_nil.
                                             iApply (Kdel_int_elim m_p wk); [done|]. iFrame "Hm_loc".
                                             iApply (Kdel_bool_elim dup_p true); [done|]. iFrame "Hdup".
                                             iApply Kseq_elim_normal.
                                             iStep (wp_stmt_op_local_const tu _ "k"%pstring Badd [] _ k_p k 1 (k + 1)) with "Hk";
                                               [exact cadical_tu_cpp17 | reflexivity |
                                                unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
                                                unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
                                             iIntros "Hk". iApply wp_block_nil.
                                             iApply (Kdel_int_elim lv_p lv); [done|]. iFrame "Hlv".
                                             iApply (Kdel_int_elim lit_p lit); [done|]. iFrame "Hlit".
                                             iApply (Kdel_int_elim src_p src); [done|]. iFrame "Hsrc".
                                             iApply Kloop_elim_normal. iNext.
                                             unfold I_k. iExists (k + 1), wk, drop_m, lits_k; iFrame; iPureIntro.
                                             refine (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia)
                                                      (conj Hllits_k (conj Hiblits_k (conj Hout_k (conj _ (conj _ Hdrm_t)))))))).
                                             **** rewrite Hpref_snoc; eapply List.Forall_impl; [|exact Hfor_k];
                                                    intros x [Hx Ha0]; split; [apply in_app_iff; left; exact Hx | exact Ha0].
                                             **** intros Hdrm0; destruct (Hdrm_f Hdrm0) as [Hdrb0 _]; destruct (Hnd_k Hdrb0) as [Hnd_prev Hcov_prev].
                                                  split; [exact Hnd_prev|].
                                                  rewrite Hpref_snoc; intros x Hx; apply in_app_iff in Hx as [Hx_old | [<- | []]];
                                                    [exact (Hcov_prev x Hx_old) | left; exact Hlit_in_wk].
                                   ---- (* Step `0 <= m_idx < wk` of `I_m`: *)
                                        intros rem_m'. unfold I_m.
                                        iDestruct 1 as (m_idx dup_b drop_m (Hm_eq & Hm_bnd & Hdrm_t & Hdrm_f & Hdup_iff))
                                          "(Hm_loc & Hdup & Hdrop & Hlit & Hwk & Hoff & Hst & Hplits & Hllits & Hout_m)".
                                        assert (Hm_lt : 0 <= m_idx < wk) by lia.
                                        iStep (wp_cmp_locals tu _ Blt "m"%pstring "write_k"%pstring m_p wk_p 1 1 m_idx wk true)
                                          with "Hm_loc Hwk";
                                          [reflexivity | reflexivity |
                                           unfold int_bound, MAX_KERNEL_VARS in *; lia |
                                           unfold int_bound, MAX_KERNEL_VARS in *; lia |
                                           unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
                                        iIntros (ft_m Hft_m) "[Hm_loc Hwk]". iExists true. iSplitR; [done|].
                                        set (prev_pos := off + m_idx).
                                        set (prev := z_nth lits_k prev_pos 0).
                                        assert (Hlk_prev : lits_k !! Z.to_nat prev_pos = Some prev)
                                          by (apply lookup_lt_z_nth; unfold prev_pos; lia).
                                        assert (Hib_prev : int_bound prev)
                                          by (unfold prev; eapply Forall_z_nth; [exact Hiblits_k | unfold prev_pos; lia]).
                                        iStep (wp_decl_int_op_vars tu _ "prev_pos"%pstring "off"%pstring "m"%pstring Badd _ _
                                                  off_p m_p 1 1 off m_idx prev_pos) with "Hoff Hm_loc";
                                          [discriminate | discriminate | reflexivity | reflexivity |
                                           unfold int_bound, MAX_ARENA_CAP in *; lia |
                                           unfold int_bound, MAX_KERNEL_VARS in *; lia |
                                           unfold prev_pos, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
                                        iIntros (pp_p) "Hoff Hm_loc Hpp".
                                        iStep (wp_decl_int_arr tu _ "prev"%pstring kernel_cls "db_lits"%pstring "prev_pos"%pstring false)
                                          with "Hplits Hllits Hpp Hst";
                                          [discriminate | reflexivity | reflexivity | unfold prev_pos; lia | exact Hlk_prev |].
                                        iIntros (prev_p) "Hplits Hllits Hpp Hst Hprev".
                                        set (drop_m' := if bool_decide (prev = -lit) then true else drop_m).
                                        match goal with |- _ (wp_block _ ?rho_dm (_ :: ?ss_dm) ?K_dm) => set (ρ_dm0 := rho_dm); set (ss_dm0 := ss_dm); set (K_dm0 := K_dm) end.
                                        assert (HStep_dm :
                                          (drop_m' = true -> exists x : Z, In x orig_cl /\ (assign_of_core c_c x = 1 \/ In (-x) orig_cl)) ->
                                          (drop_m' = false -> drop_b = false /\ forall j : Z, 0 <= j < m_idx + 1 -> z_nth lits_k (off + j) 0 <> -lit) ->
                                          |-- (drop_p |-> primR Tbool 1$m (Vbool drop_m') -*
                                               prev_p |-> primR Tint 1$m (Vint prev) -*
                                               lit_p  |-> primR Tint 1$m (Vint lit) -*
                                               dup_p  |-> primR Tbool 1$m (Vbool dup_b) -*
                                               m_p    |-> primR Tint 1$m (Vint m_idx) -*
                                               pp_p   |-> primR Tint 1$m (Vint prev_pos) -*
                                               wk_p   |-> primR Tint 1$m (Vint wk) -*
                                               off_p  |-> primR Tint 1$m (Vint off) -*
                                               this   |-> structR kernel_cls 1$m -*
                                               this ,, _field (Field kernel_cls (field_name.Id "db_lits")) |-> primR (Tptr Tint) 1$m (Vptr db_c.(p_db_lits)) -*
                                               db_c.(p_db_lits) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) lits_k -*
                                               OutF_m -*
                                               wp_block tu ρ_dm0 ss_dm0 K_dm0)).
                                        { unfold ρ_dm0, ss_dm0, K_dm0.
                                          intros Hdm'_t Hdm'_f.
                                          iIntros "Hdrop Hprev Hlit Hdup Hm_loc Hpp Hwk Hoff Hst Hplits Hllits Hout_m".
                                          iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (prev = lit))
                                                    (prev_p |-> primR Tint 1$m (Vint prev) ** lit_p |-> primR Tint 1$m (Vint lit)))
                                            with "Hprev Hlit";
                                            [intros ?; apply wp_cmp_locals; [reflexivity | reflexivity | exact Hib_prev | exact Hib_lit | reflexivity] |].
                                          iSplit; iIntros (Heq_pl) "[Hprev Hlit]".
                                          - apply bool_decide_eq_true_1 in Heq_pl.
                                            iStep (wp_stmt_set_local_bool tu _ "dup"%pstring [] _ dup_p dup_b true) with "Hdup";
                                              [exact cadical_tu_cpp17 | reflexivity |].
                                            iIntros "Hdup". iApply wp_block_nil. iApply Kseq_elim_normal.
                                            iStep (wp_stmt_op_local_const tu _ "m"%pstring Badd [] _ m_p m_idx 1 (m_idx + 1)) with "Hm_loc";
                                              [exact cadical_tu_cpp17 | reflexivity |
                                               unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
                                               unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
                                            iIntros "Hm_loc". iApply wp_block_nil.
                                            iApply (Kdel_int_elim prev_p prev); [done|]. iFrame "Hprev".
                                            iApply (Kdel_int_elim pp_p prev_pos); [done|]. iFrame "Hpp".
                                            iApply Kloop_elim_normal. iNext.
                                            unfold I_m; iExists (m_idx + 1), true, drop_m'; iFrame; iPureIntro.
                                            refine (conj ltac:(lia) (conj ltac:(lia) (conj Hdm'_t (conj Hdm'_f _)))).
                                            split; [intros _; exists m_idx; refine (conj ltac:(lia) Heq_pl) | intros _; reflexivity].
                                          - apply bool_decide_eq_false_1 in Heq_pl.
                                            iStep (wp_stmt_op_local_const tu _ "m"%pstring Badd [] _ m_p m_idx 1 (m_idx + 1)) with "Hm_loc";
                                              [exact cadical_tu_cpp17 | reflexivity |
                                               unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
                                               unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
                                            iIntros "Hm_loc". iApply wp_block_nil.
                                            iApply (Kdel_int_elim prev_p prev); [done|]. iFrame "Hprev".
                                            iApply (Kdel_int_elim pp_p prev_pos); [done|]. iFrame "Hpp".
                                            iApply Kloop_elim_normal. iNext.
                                            unfold I_m; iExists (m_idx + 1), dup_b, drop_m'; iFrame; iPureIntro.
                                            refine (conj ltac:(lia) (conj ltac:(lia) (conj Hdm'_t (conj Hdm'_f _)))).
                                            split.
                                            + intros Hd; destruct (proj1 Hdup_iff Hd) as [j [Hj Hz]]; exists j; refine (conj ltac:(lia) Hz).
                                            + intros [j [Hj Hz]]; destruct (Z.eq_dec j m_idx) as [-> | Hne_jm];
                                                [unfold prev, prev_pos in Heq_pl; congruence | apply (proj2 Hdup_iff); exists j; refine (conj ltac:(lia) Hz)]. }
                                        iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (prev = -lit))
                                                  (prev_p |-> primR Tint 1$m (Vint prev) ** lit_p |-> primR Tint 1$m (Vint lit)))
                                          with "Hprev Hlit";
                                          [intros ?; apply wp_cmp_local_neg_local;
                                             [reflexivity | reflexivity | exact Hib_prev | exact Hib_lit | exact Hib_nlit | reflexivity] |].
                                        iSplit; iIntros (Heq_pnl) "[Hprev Hlit]".
                                        ++++ assert (Hd_eq : drop_m' = true) by (unfold drop_m'; rewrite Heq_pnl; reflexivity).
                                             apply bool_decide_eq_true_1 in Heq_pnl.
                                             assert (Hprev_wk : In prev (z_slice lits_k off wk))
                                               by exact (lookup_in_z_slice lits_k off wk m_idx prev Hoff_ge Hm_lt Hlk_prev).
                                             rewrite List.Forall_forall in Hfor_k.
                                             pose proof (proj1 (Hfor_k prev Hprev_wk)) as Hprev_pref.
                                             destruct (z_slice_in_lookup orig_lits off k prev Hoff_ge ltac:(lia) Hprev_pref)
                                               as [j1 [Hj1 Hlk_j1]].
                                             pose proof (lookup_in_z_slice orig_lits off len j1 prev Hoff_ge ltac:(lia) Hlk_j1) as Hprev_orig.
                                             iStep (wp_stmt_set_local_bool tu _ "drop_clause"%pstring [] _ drop_p drop_m true)
                                               with "Hdrop"; [exact cadical_tu_cpp17 | reflexivity |].
                                             iIntros "Hdrop". iEval (rewrite -Hd_eq) in "Hdrop".
                                             iApply wp_block_nil. iApply Kseq_elim_normal.
                                             iApply (HStep_dm (fun _ => ex_intro _ lit (conj Hlit_in_orig (or_intror (eq_ind prev (fun z => In z orig_cl) Hprev_orig (-lit) Heq_pnl))))
                                                              (fun Hb => ltac:(congruence))
                                                       with "Hdrop Hprev Hlit Hdup Hm_loc Hpp Hwk Hoff Hst Hplits Hllits Hout_m").
                                        ++++ assert (Hd_eq : drop_m' = drop_m) by (unfold drop_m'; rewrite Heq_pnl; reflexivity).
                                             apply bool_decide_eq_false_1 in Heq_pnl.
                                             iEval (rewrite -Hd_eq) in "Hdrop".
                                             iApply (HStep_dm (ltac:(rewrite Hd_eq; exact Hdrm_t))
                                                       (ltac:(rewrite Hd_eq; intros Hd0; destruct (Hdrm_f Hd0) as [Hb0 Hn0]; split; [exact Hb0 | intros j Hj; destruct (Z.eq_dec j m_idx) as [-> | Hne_jm]; [exact Heq_pnl | exact (Hn0 j ltac:(lia))]]))
                                                       with "Hdrop Hprev Hlit Hdup Hm_loc Hpp Hwk Hoff Hst Hplits Hllits Hout_m").
                                   ---- (* Establish `I_m`: *)
                                        unfold I_m, OutF_m; iExists 0, false, drop_b; iFrame; iPureIntro.
                                        split; [lia | split; [lia | split; [exact Hdrop_wit | split]]].
                                        ++++ intros Hdr0; split; [exact Hdr0 | intros j Hj; lia].
                                        ++++ split; [intros Hb; discriminate | intros [j [Hj _]]; lia].
                               *** (* `lv < 0`: *)
                                   apply bool_decide_eq_false_1 in Hlv_0.
                                   assert (Hal_m1 : assign_of_core c_c lit = -1)
                                     by (unfold lv in Hlv_gt, Hlv_0; destruct Hlv_tri as [He | [He | He]]; lia).
                                   iStep (wp_stmt_op_local_const tu _ "k"%pstring Badd [] _ k_p k 1 (k + 1)) with "Hk";
                                     [exact cadical_tu_cpp17 | reflexivity |
                                      unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
                                      unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
                                   iIntros "Hk". iApply wp_block_nil.
                                   iApply (Kdel_int_elim lv_p lv); [done|]. iFrame "Hlv".
                                   iApply (Kdel_int_elim lit_p lit); [done|]. iFrame "Hlit".
                                   iApply (Kdel_int_elim src_p src); [done|]. iFrame "Hsrc".
                                   iApply Kloop_elim_normal. iNext.
                                   unfold I_k; iExists (k + 1), wk, drop_b, lits_k; iFrame; iPureIntro.
                                   refine (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia)
                                            (conj Hllits_k (conj Hiblits_k (conj Hout_k (conj _ (conj _ Hdrop_wit)))))))).
                                   ---- rewrite Hpref_snoc; eapply List.Forall_impl; [|exact Hfor_k];
                                          intros x [Hx Ha0]; split; [apply in_app_iff; left; exact Hx | exact Ha0].
                                   ---- intros Hdr0; destruct (Hnd_k Hdr0) as [Hnd_prev Hcov_prev].
                                        split; [exact Hnd_prev|].
                                        rewrite Hpref_snoc; intros x Hx; apply in_app_iff in Hx as [Hx_old | [<- | []]];
                                          [exact (Hcov_prev x Hx_old) | right; exact Hal_m1].
                    ** (* Establish `I_k`: *)
                       unfold I_k; iExists 0, 0, false, orig_lits; iFrame; iPureIntro.
                       rewrite !z_slice_0; simpl.
                       refine (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia)
                                (conj Hllits_c (conj (dbwf_ib_lits _ _ _ Hdbwf_c)
                                (conj (fun _ _ _ => eq_refl) (conj (Forall_nil _)
                                (conj (fun _ => conj (NoDup_nil _) (fun _ H => ltac:(contradiction)))
                                      (fun Hb => ltac:(discriminate)))))))))).
                 ++ (* `garb <> 0`: *)
                    apply bool_decide_eq_false_1 in Hg_cond.
                    iStep (wp_stmt_op_local_const tu _ "cid"%pstring Badd _ _ cid_p cid 1 (cid + 1))
                      with "Hcid";
                      [exact cadical_tu_cpp17 | reflexivity |
                       unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
                       unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
                    iIntros "Hcid". iApply wp_block_nil.
                    iApply (Kdel_int_elim garb_p garb); [done|]. iFrame "Hgarb".
                    iApply Kloop_elim_normal. iNext.
                    iEval (rewrite -Hnc_c) in "Hnc"; unfold I_cid, kernel_rawR, dbR, int_arrR.
                    iExists kd_c, (cid + 1), ch_c; iFrame; iPureIntro.
                    refine (conj ltac:(lia) (conj ltac:(lia) (conj Hinv_c (conj Hmv_c (conj Hnu_c
                             (conj Hlvl_c (conj Hh_c (conj Ho_c (conj He_c
                             (conj Hnc_c (conj Hred_c (conj Hgarb_c (conj Htsz_ge (conj Hch_true _)))))))))))))).
                    intros Hch0; destruct (Hch_false Hch0) as [Hc_eq_r Hall_prev]; split; [exact Hc_eq_r|].
                    intros j Hj Hgj; destruct (Z.eq_dec j cid) as [-> | Hne_jc];
                      [exfalso; exact (Hg_cond Hgj) | exact (Hall_prev j ltac:(lia) Hgj)].
              -- (* Establish `I_cid`: *)
                 unfold I_cid; iExists kd_r, 0, false; iFrame; iPureIntro.
                 refine (conj ltac:(lia) (conj ltac:(lia) (conj Hinv_r (conj Hmv_r (conj Hnu_r
                          (conj Hlvl_r (conj Hh_r (conj Ho_r (conj He_r
                          (conj Hnc_r (conj Hred_r (conj Hgarb_r (conj (Z.le_refl _)
                          (conj (fun Hb => ltac:(discriminate))
                                (fun _ => conj eq_refl (fun j Hj => ltac:(lia))))))))))))))))).
            * (* `changed = false` in `Step` of `I_rnd`: *)
              iExists false. iSplitR; [done|].
              pose proof (Hsimp_r eq_refl) as Hsi_r.
              iStep (ib_wp_rebuild_watches_raw _ [] _ this F_orig kd_r) with "Hraw_r";
                [reflexivity | exact Hinv_r |].
              iIntros (kd_fin (Hinv_f & Hc_f & Hh_f & Ho_f & He_f & Hnc_f & _ & _ & _ & _ & _ & Hr_f & Hg_f & _ & Hcl_f & _)) "Hraw_f".
              iApply wp_block_nil.
              iApply (Kdel_int_elim rnd_p round); [done|]. iFrame "Hrnd".
              iApply (Kdel_int_elim mr_p (N + 1)); [done|]. iFrame "Hmr".
              iApply (Kdel_bool_elim ch_p false); [done|]. iFrame "Hch".
              iApply (Kdel_int_elim one_p 1); [done|]. iFrame "Hone".
              iApply (Kdel_int_elim c0_p c0_v); [done|]. iFrame "Hc0".
              iApply Kmeth_void_direct. iIntros (rp) "Hrp".
              unfold PostQ.
              iApply ("HQ" $! rp kd_fin with "[%] [$Hraw_f] Hrp"); [|iPureIntro; exact Hinv_f].
              unfold PostP; rewrite Hc_f Hh_f Ho_f He_f Hnc_f Hr_f.
              refine (conj Hmv_r (conj Hh_r (conj Ho_r (conj He_r (conj Hnc_r (conj Hred_r
                       (conj (fun Hbad => ltac:(congruence)) _))))))).
              intros _. split.
              -- destruct Hsi_r as (Hs1 & Hs2 & Hs3).
                 refine (conj _ (conj _ _)); [rewrite Hc_f; exact Hs1 | rewrite Hc_f; exact Hs2 |].
                 intros cid Hcid Hgc; rewrite Hnc_f in Hcid; rewrite Hg_f in Hgc;
                   rewrite Hc_f Hcl_f; exact (Hs3 cid Hcid Hgc).
              -- intros cid Hcid Hgc; rewrite Hnc_r in Hcid; rewrite Hg_f in Hgc; rewrite Hred_r;
                   refine (conj (Hgarb_r cid Hcid Hgc) eq_refl).
          + (* Establish `I_rnd`: *)
            iEval (rewrite -Hmv2) in "Hm"; unfold I_rnd, kernel_rawR, coreR; iExists kd2, true, 0; iFrame; iPureIntro.
            pose proof (cwf_tsz_bnd _ _ (kinv_core F_orig kd2 Hinv2)) as Htsz_2.
            refine (conj Hinv2 (conj Hmv2 (conj Hnu2 (conj Hlvl2 (conj Hprop_eq2
                     (conj Hh2 (conj Ho2 (conj He2 (conj Hnc2 (conj Hred2 (conj _ _))))))))))).
            * intros j Hj Hgj; rewrite Hgarb2 in Hgj; exact Hgj.
            * split; [lia | split; [intros _; lia | split; [intros Hb; discriminate |
                split; [intros Hbad; lia | lia]]]]. }
      (* Execute `if (level > 0) backtrack(0);` and invoke `Hafter_bt`: *)
      iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (kd0.(kd_core).(kc_level) > 0))
                (this ,, _field (Field kernel_cls (field_name.Id "level")) |-> primR Tint 1$m (Vint kd0.(kd_core).(kc_level)) **
                 this |-> structR kernel_cls 1$m))
        with "Hl Hst";
        [intros ?; apply (wp_cmp_field_const tu _ Bgt kernel_cls "level"%pstring);
           [reflexivity | unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_0 | reflexivity] |].
      iSplit; iIntros (Hlvl_gt) "[Hl Hst]".
      + apply bool_decide_eq_true_1 in Hlvl_gt.
        iStepL (ib_wp_backtrack0_raw _ [] _ this F_orig kd0)
          with "Hst Hm Hu Hl Hcore_rest Hheur Hdb Hwatch Hocc Hext";
          [reflexivity | exact Hinv0 | unfold kernel_rawR, coreR; iFrame |].
        iIntros (kd_bt (Hinv_bt & Hmv_bt & Hu_bt & Hlvl_bt & Hh_bt & Hdb_bt & _ & Ho_bt & He_bt)) "Hraw_bt".
        iApply wp_block_nil. iApply Kseq_elim_normal.
        iApply (Hafter_bt kd_bt Hinv_bt Hmv_bt ltac:(rewrite Hu_bt; exact Hu0) Hlvl_bt Hh_bt Ho_bt He_bt Hdb_bt).
        iFrame.
      + apply bool_decide_eq_false_1 in Hlvl_gt.
        iApply (Hafter_bt kd0 Hinv0 eq_refl Hu0 ltac:(lia) eq_refl eq_refl eq_refl eq_refl).
        unfold kernel_rawR, coreR; iFrame.
  Qed.

  Theorem wp_m_simplify_root_clauses (this : ptr) (F_orig : SatModel.cnf) (kd0 : KernelData)
      (Q : ptr -> epred) :
    kernel_stateR this 1 F_orig kd0 **
    (Forall (rp : ptr) (kd' : KernelData),
       [| kd'.(kd_core).(kc_max_var) = kd0.(kd_core).(kc_max_var) /\
          kd'.(kd_heur) = kd0.(kd_heur) /\
          (kd0.(kd_core).(kc_unsat) = true -> kd' = kd0) /\
          (kd'.(kd_core).(kc_unsat) = false ->
           SimplifiedInv kd' /\
           (forall cid : Z, 0 <= cid < kd'.(kd_db).(kdb_num_clauses) ->
              z_nth kd'.(kd_db).(l_cl_garb) cid 1 = 0 ->
              z_nth kd0.(kd_db).(l_cl_garb) cid 1 = 0 /\
              z_nth kd'.(kd_db).(l_cl_red) cid 1 = z_nth kd0.(kd_db).(l_cl_red) cid 1)) |] -*
       kernel_stateR this 1 F_orig kd' -*
       rp |-> primR Tvoid 1$m Vvoid -*
       Q rp)
    |-- wp_method tu m_simplify_root_clauses [this] Q.
  Proof.
    iIntros "[Hst HQ]".
    iApply (wp_m_simplify_root_clauses_ext this F_orig kd0 Q with "[$Hst HQ]").
    iIntros (rp kd' (Hmv & Hh & _ & _ & _ & _ & Hu & Hnu)) "Hst' Hrp".
    iApply ("HQ" $! rp kd' (conj Hmv (conj Hh (conj Hu Hnu))) with "Hst' Hrp").
  Qed.


  (* ------------------------------------------------------------------------ *)
  (** *** 3.3 `CdclKernel::substitute_equiv_var(int, int)`                    *)
  (**         (`wp_m_substitute_equiv_var`)                                   *)
  (* ------------------------------------------------------------------------ *)

  Local Lemma ib_subst_equiv_var_preserves_inv
      (F_orig : SatModel.cnf) (kd0 : KernelData) (v repr_lit : Z)
      (lb2 lits_fin : list Z) (e2 : ExtData) :
    KernelInv F_orig kd0 ->
    kd0.(kd_core).(kc_unsat) = false ->
    kd0.(kd_core).(kc_level) = 0 ->
    1 <= v <= kd0.(kd_core).(kc_max_var) ->
    elim_of_core kd0.(kd_core) v = false ->
    assign_of_core kd0.(kd_core) v = 0 ->
    CdclModel.valid_lit_n kd0.(kd_core).(kc_max_var) repr_lit ->
    SatModel.lit_var repr_lit <> v ->
    elim_of_core kd0.(kd_core) (SatModel.lit_var repr_lit) = false ->
    SatModel.entails (F_irred_of kd0) [v; -repr_lit] ->
    SatModel.entails (F_irred_of kd0) [-v; repr_lit] ->
    Z.of_nat (length lb2) = kd0.(kd_core).(kc_max_var) + 2 ->
    List.Forall int_bound lb2 ->
    ExtWF kd0.(kd_core).(kc_max_var) e2 ->
    stk_of_ext e2 = (-v, [-v; repr_lit]) :: (v, [v; -repr_lit]) :: stk_of_ext kd0.(kd_ext) ->
    Z.of_nat (length lits_fin) = kd0.(kd_db).(kdb_lits_cap) ->
    List.Forall int_bound lits_fin ->
    (forall j : Z, 0 <= j < kd0.(kd_db).(kdb_num_clauses) ->
       z_nth kd0.(kd_db).(l_cl_garb) j 1 = 0 ->
       z_slice lits_fin (z_nth kd0.(kd_db).(l_cl_off) j 0) (z_nth kd0.(kd_db).(l_cl_len) j 0) =
       InprocessingModel.subst_clause v repr_lit (clause_of_db kd0.(kd_db) j)) ->
    let c' := ib_core_eliminate_var kd0.(kd_core) v in
    let h' :=
      {| kh_conflicts     := kd0.(kd_heur).(kh_conflicts);
         kh_restart_idx   := kd0.(kd_heur).(kh_restart_idx);
         kh_next_restart  := kd0.(kd_heur).(kh_next_restart);
         kh_next_reduce   := kd0.(kd_heur).(kh_next_reduce);
         kh_next_inprobe  := kd0.(kd_heur).(kh_next_inprobe);
         kh_restarts_rem  := kd0.(kd_heur).(kh_restarts_rem);
         kh_bump_tick     := kd0.(kd_heur).(kh_bump_tick);
         kh_stamp_counter := kd0.(kd_heur).(kh_stamp_counter);
         p_vseen  := kd0.(kd_heur).(p_vseen);  l_vseen  := kd0.(kd_heur).(l_vseen);
         p_vact   := kd0.(kd_heur).(p_vact);   l_vact   := kd0.(kd_heur).(l_vact);
         p_lstamp := kd0.(kd_heur).(p_lstamp); l_lstamp := kd0.(kd_heur).(l_lstamp);
         p_learnt := kd0.(kd_heur).(p_learnt); l_learnt := lb2 |} in
    let db' :=
      {| kdb_num_clauses := kd0.(kd_db).(kdb_num_clauses);
         kdb_clause_cap  := kd0.(kd_db).(kdb_clause_cap);
         kdb_num_lits    := kd0.(kd_db).(kdb_num_lits);
         kdb_lits_cap    := kd0.(kd_db).(kdb_lits_cap);
         p_cl_off  := kd0.(kd_db).(p_cl_off);  l_cl_off  := kd0.(kd_db).(l_cl_off);
         p_cl_len  := kd0.(kd_db).(p_cl_len);  l_cl_len  := kd0.(kd_db).(l_cl_len);
         p_cl_red  := kd0.(kd_db).(p_cl_red);  l_cl_red  := kd0.(kd_db).(l_cl_red);
         p_cl_garb := kd0.(kd_db).(p_cl_garb); l_cl_garb := kd0.(kd_db).(l_cl_garb);
         p_cl_glue := kd0.(kd_db).(p_cl_glue); l_cl_glue := kd0.(kd_db).(l_cl_glue);
         p_cl_pos  := kd0.(kd_db).(p_cl_pos);  l_cl_pos  := kd0.(kd_db).(l_cl_pos);
         p_remap   := kd0.(kd_db).(p_remap);   l_remap   := kd0.(kd_db).(l_remap);
         p_db_lits := kd0.(kd_db).(p_db_lits); l_db_lits := lits_fin |} in
    let kd' := {| kd_core := c'; kd_heur := h'; kd_db := db';
                  kd_watch := kd0.(kd_watch); kd_occ := kd0.(kd_occ); kd_ext := e2 |} in
    KernelInv F_orig kd'.
  Proof.
    intros Hinv0 Hnu0 Hlvl0 Hv_bnd Hel_v Ha_v Hv_repr Hvar_ne Hel_repr Hent1 Hent2
           Hllb2 Hib_lb2 Hewf2 Hstk2 Hllits_f Hiblits_f Hsub_done c' h' db' kd'.
    set (c0  := kd0.(kd_core)) in *.
    set (db0 := kd0.(kd_db))   in *.
    set (N   := c0.(kc_max_var)) in *.
    set (NC  := db0.(kdb_num_clauses)) in *.
    pose proof (kinv_core F_orig kd0 Hinv0) as Hcwf0; fold c0 NC in Hcwf0.
    pose proof (kinv_heur F_orig kd0 Hinv0) as Hhwf0; fold N in Hhwf0.
    pose proof (kinv_db   F_orig kd0 Hinv0) as Hdb0;  fold c0 db0 N in Hdb0.
    pose proof (cwf_len_velim _ _ Hcwf0) as Hlve0.
    destruct (ib_core_eliminate_var_wf NC c0 v Hcwf0 Hv_bnd Hel_v Ha_v) as [Hcwf' Hl0_eq];
      fold c' in Hcwf', Hl0_eq.
    assert (Hhwf' : HeurWF N h') by (destruct Hhwf0; constructor; simpl; auto).
    pose proof (CdclModel.valid_lit_n_neg N repr_lit Hv_repr) as Hvn_repr.
    assert (Hvar_nrepr : SatModel.lit_var (-repr_lit) = SatModel.lit_var repr_lit)
      by (unfold SatModel.lit_var; lia).
    assert (Hsubst_lit_wf : forall q : Z,
      CdclModel.valid_lit_n N q ->
      elim_of_core c0 (SatModel.lit_var q) = false ->
      CdclModel.valid_lit_n N (InprocessingModel.subst_lit v repr_lit q) /\
      elim_of_core c' (SatModel.lit_var (InprocessingModel.subst_lit v repr_lit q)) = false).
    { intros q Hvq Helq.
      unfold InprocessingModel.subst_lit.
      destruct (Z.eqb_spec q v) as [-> | Hqv].
      - split; [exact Hv_repr|].
        unfold c'; rewrite (ib_elim_of_core_eliminate c0 v _ Hv_bnd Hlve0).
        replace (SatModel.lit_var repr_lit =? v) with false by (symmetry; apply Z.eqb_neq; exact Hvar_ne).
        exact Hel_repr.
      - destruct (Z.eqb_spec q (-v)) as [-> | Hqnv].
        + split; [exact Hvn_repr|].
          unfold c'; rewrite Hvar_nrepr (ib_elim_of_core_eliminate c0 v _ Hv_bnd Hlve0).
          replace (SatModel.lit_var repr_lit =? v) with false by (symmetry; apply Z.eqb_neq; exact Hvar_ne).
          exact Hel_repr.
        + split; [exact Hvq|].
          assert (Hqvar_ne : SatModel.lit_var q <> v)
            by (unfold SatModel.lit_var; destruct Hvq; lia).
          unfold c'; rewrite (ib_elim_of_core_eliminate c0 v _ Hv_bnd Hlve0).
          replace (SatModel.lit_var q =? v) with false by (symmetry; apply Z.eqb_neq; exact Hqvar_ne).
          exact Helq. }
    assert (Hdb' : DbWF N (elim_of_core c') db').
    { constructor; simpl;
        try exact (dbwf_cnt_bnd _ _ _ Hdb0);
        try exact (dbwf_ccap_bnd _ _ _ Hdb0);
        try exact (dbwf_lcnt_bnd _ _ _ Hdb0);
        try exact (dbwf_lcap_bnd _ _ _ Hdb0);
        try exact (dbwf_len_off _ _ _ Hdb0);
        try exact (dbwf_len_len _ _ _ Hdb0);
        try exact (dbwf_len_red _ _ _ Hdb0);
        try exact (dbwf_len_garb _ _ _ Hdb0);
        try exact (dbwf_len_glue _ _ _ Hdb0);
        try exact (dbwf_len_pos _ _ _ Hdb0);
        try exact (dbwf_len_rem _ _ _ Hdb0);
        try exact Hllits_f;
        try exact (dbwf_ib_off _ _ _ Hdb0);
        try exact (dbwf_ib_len _ _ _ Hdb0);
        try exact (dbwf_ib_red _ _ _ Hdb0);
        try exact (dbwf_ib_garb _ _ _ Hdb0);
        try exact (dbwf_ib_glue _ _ _ Hdb0);
        try exact (dbwf_ib_pos _ _ _ Hdb0);
        try exact (dbwf_ib_rem _ _ _ Hdb0);
        try exact Hiblits_f;
        try exact (dbwf_disjoint _ _ _ Hdb0).
      intros j Hj Hgj.
      destruct (dbwf_active _ _ _ Hdb0 j Hj Hgj) as [Hoj [Hlj [Hej Hvj]]].
      unfold clause_of_db, db'; simpl; rewrite (Hsub_done j Hj Hgj); split; [exact Hoj | split; [exact Hlj | split; [exact Hej|]]].
      unfold InprocessingModel.subst_clause; rewrite Forall_map.
      eapply List.Forall_impl; [|exact Hvj]; intros q [Hvq Helq]; exact (Hsubst_lit_wf q Hvq Helq). }
    assert (Hl0_trail_valid : forall l : Z, In l (level0_trail_lits c0) ->
      CdclModel.valid_lit_n N l /\ SatModel.lit_var l <> v).
    { intros l Hl.
      unfold level0_trail_lits, trail_list in Hl; apply filter_In in Hl as [Hl _].
      apply In_iff_lookup in Hl as [idx Hidx].
      apply lookup_take_Some in Hidx as [Hidx_tr Hidx_lt].
      pose proof (cwf_tsz_bnd _ _ Hcwf0); pose proof (cwf_len_trail _ _ Hcwf0).
      destruct (cwf_trail_entries _ _ Hcwf0 (Z.of_nat idx) ltac:(lia))
        as [li [Hli [Hvli [_ [Hali _]]]]].
      rewrite !Nat2Z.id in Hli; rewrite Hidx_tr in Hli; inversion Hli; subst li.
      split; [exact Hvli|].
      intros Heq_var; unfold SatModel.lit_var in Heq_var;
        destruct (cwf_vals_sym _ _ Hcwf0 l Hvli) as [_ Hsyl];
        assert (Hl_pm : l = v \/ l = -v) by (destruct Hvli; lia);
        destruct Hl_pm as [-> | ->]; [congruence | replace (- - v) with v in Hsyl by lia; lia]. }
    assert (HF_eq : F_irred_of kd' = InprocessingModel.subst_cnf v repr_lit (F_irred_of kd0)).
    { unfold F_irred_of, InprocessingModel.subst_cnf; simpl.
      rewrite List.map_app; f_equal.
      - unfold level0_unit_clauses; rewrite Hl0_eq map_map.
        apply map_ext_in; intros l Hl.
        destruct (Hl0_trail_valid l Hl) as [Hvl Hlv_ne].
        unfold InprocessingModel.subst_clause, InprocessingModel.subst_lit; simpl.
        destruct (Z.eqb_spec l v) as [-> | _]; [unfold SatModel.lit_var in Hlv_ne; lia|].
        destruct (Z.eqb_spec l (-v)) as [-> | _]; [unfold SatModel.lit_var in Hlv_ne; lia | reflexivity].
      - unfold active_irred_clauses, active_irred_cids; simpl; rewrite map_map.
        apply map_ext_in; intros j Hj.
        apply filter_In in Hj as [_ Hirr].
        apply ib_clause_irred_b_iff in Hirr as (Hjb & Hgj & _).
        exact (Hsub_done j Hjb Hgj). }
    assert (HF_nz : List.Forall (List.Forall (fun l => l <> 0)) (F_irred_of kd0)).
    { unfold F_irred_of; apply Forall_app; split.
      - unfold level0_unit_clauses; rewrite Forall_map; apply List.Forall_forall.
        intros l Hl; destruct (Hl0_trail_valid l Hl) as [[Hnz _] _]; constructor; [exact Hnz | constructor].
      - apply List.Forall_forall; intros cl Hcl.
        apply ib_in_active_irred_clauses_iff in Hcl as [j (Hj & Hgj & _ & ->)].
        destruct (dbwf_active _ _ _ Hdb0 j Hj Hgj) as [_ [_ [_ Hvj]]].
        eapply List.Forall_impl; [|exact Hvj]; intros q [[Hnz _] _]; exact Hnz. }
    destruct (ksi_active F_orig kd0 (kinv_sem F_orig kd0 Hinv0) Hnu0) as [Hpre0 [Hdb_ent0 _]].
    constructor; simpl;
      [exact Hcwf' | exact Hhwf' | exact Hdb' |
       exact (kinv_watch F_orig kd0 Hinv0) | exact (kinv_occ F_orig kd0 Hinv0) |
       exact Hewf2 |].
    constructor; simpl.
    - exact (ksi_unsat F_orig kd0 (kinv_sem F_orig kd0 Hinv0)).
    - intros _.
      change (F_irred_of {| kd_core := c'; kd_heur := h'; kd_db := db';
                            kd_watch := kd0.(kd_watch); kd_occ := kd0.(kd_occ); kd_ext := e2 |})
        with (F_irred_of kd').
      rewrite HF_eq Hstk2.
      split.
      + exact (decompose_subst_lifo_preserves_inv F_orig (F_irred_of kd0) (stk_of_ext kd0.(kd_ext))
                 v repr_lit ltac:(lia) (proj1 Hv_repr) Hvar_ne HF_nz Hent1 Hent2 Hpre0).
      + split; [|exact (ReasonInv_at_level0 kd' Hcwf' Hlvl0)].
        intros j Hj Hgj V HV_sub.
        change (clause_of_db db' j) with (z_slice lits_fin (z_nth db0.(l_cl_off) j 0) (z_nth db0.(l_cl_len) j 0)).
        rewrite (Hsub_done j Hj Hgj).
        destruct (ib_extend_equiv_pair_lifo_spec V v repr_lit ltac:(lia) (proj1 Hv_repr) Hvar_ne)
          as [HV2_v HV2_oth].
        set (V2 := InprocessingModel.extend_entry (InprocessingModel.extend_entry V (-v, [-v; repr_lit])) (v, [v; -repr_lit])) in *.
        assert (HV2_F0 : SatModel.sat_cnf V2 (F_irred_of kd0)).
        { unfold SatModel.sat_cnf, InprocessingModel.subst_cnf in *;
            rewrite !List.Forall_forall in HV_sub HF_nz *.
          intros cl Hcl.
          apply (proj1 (ib_sat_clause_subst_pullback V V2 v repr_lit cl ltac:(lia) (proj1 Hv_repr) Hvar_ne HV2_v HV2_oth (HF_nz cl Hcl))).
          exact (HV_sub _ (in_map _ _ _ Hcl)). }
        destruct (dbwf_active _ _ _ Hdb0 j Hj Hgj) as [_ [_ [_ Hvj]]].
        assert (Hcl_nz : List.Forall (fun l => l <> 0) (clause_of_db db0 j))
          by (eapply List.Forall_impl; [|exact Hvj]; intros q [[Hnz _] _]; exact Hnz).
        apply (proj2 (ib_sat_clause_subst_pullback V V2 v repr_lit (clause_of_db db0 j) ltac:(lia) (proj1 Hv_repr) Hvar_ne HV2_v HV2_oth Hcl_nz)).
        exact (Hdb_ent0 j Hj Hgj V2 HV2_F0).
  Qed.

  Theorem wp_m_substitute_equiv_var (this v_p repr_p : ptr) (qv qr : Qp)
      (F_orig : SatModel.cnf) (kd0 : KernelData) (v repr_lit : Z)
      (Q : ptr -> epred) :
    kd0.(kd_core).(kc_unsat) = false ->
    kd0.(kd_core).(kc_level) = 0 ->
    1 <= v <= kd0.(kd_core).(kc_max_var) ->
    elim_of_core kd0.(kd_core) v = false ->
    assign_of_core kd0.(kd_core) v = 0 ->
    CdclModel.valid_lit_n kd0.(kd_core).(kc_max_var) repr_lit ->
    SatModel.lit_var repr_lit <> v ->
    elim_of_core kd0.(kd_core) (SatModel.lit_var repr_lit) = false ->
    kd0.(kd_ext).(ke_num_ext) + 2 <= kd0.(kd_ext).(ke_ext_cap) ->
    kd0.(kd_ext).(ke_num_ext_lits) + 4 <= kd0.(kd_ext).(ke_ext_lits_cap) ->
    SatModel.entails (F_irred_of kd0) [v; -repr_lit] ->
    SatModel.entails (F_irred_of kd0) [-v; repr_lit] ->
    kernel_stateR this 1 F_orig kd0 **
    v_p    |-> primR Tint qv$m (Vint v) **
    repr_p |-> primR Tint qr$m (Vint repr_lit) **
    (Forall (rp : ptr) (kd' : KernelData),
       [| kd'.(kd_core).(kc_max_var)      = kd0.(kd_core).(kc_max_var) /\
          kd'.(kd_core).(kc_unsat)        = false /\
          kd'.(kd_core).(kc_level)        = 0 /\
          kd'.(kd_heur).(kh_restarts_rem) = kd0.(kd_heur).(kh_restarts_rem) /\
          kd'.(kd_heur).(kh_conflicts)    = kd0.(kd_heur).(kh_conflicts) /\
          kd'.(kd_ext).(ke_ext_cap)       = kd0.(kd_ext).(ke_ext_cap) /\
          kd'.(kd_ext).(ke_ext_lits_cap)  = kd0.(kd_ext).(ke_ext_lits_cap) |] -*
       kernel_stateR this 1 F_orig kd' -*
       v_p    |-> primR Tint qv$m (Vint v) -*
       repr_p |-> primR Tint qr$m (Vint repr_lit) -*
       rp |-> primR Tvoid 1$m Vvoid -*
       Q rp)
    |-- wp_method tu m_substitute_equiv_var [this; v_p; repr_p] Q.
  Proof.
    intros Hnu0 Hlvl0 Hv_bnd Hel_v Ha_v Hv_repr Hvar_ne Hel_repr Hecap Helcap Hent1 Hent2.
    apply (wp_method_block2 tu kernel_cls QM Tvoid "v"%pstring "repr_lit"%pstring
             (AKInt v) (AKInt repr_lit) _ this v_p repr_p); [reflexivity|].
    iIntros "(_ & ([Hraw0 %Hinv0] & Hv & Hrepr & HQ))".
    set (c0  := kd0.(kd_core)) in *.
    set (h0  := kd0.(kd_heur)) in *.
    set (db0 := kd0.(kd_db))   in *.
    set (e0  := kd0.(kd_ext))  in *.
    set (N   := c0.(kc_max_var)) in *.
    set (NC  := db0.(kdb_num_clauses)) in *.
    pose proof (kinv_core F_orig kd0 Hinv0) as Hcwf0; fold c0 db0 in Hcwf0; fold NC in Hcwf0.
    pose proof (kinv_heur F_orig kd0 Hinv0) as Hhwf0; fold c0 h0 in Hhwf0; fold N in Hhwf0.
    pose proof (kinv_db   F_orig kd0 Hinv0) as Hdb0;  fold c0 db0 in Hdb0; fold N in Hdb0.
    pose proof (kinv_ext  F_orig kd0 Hinv0) as Hewf0; fold c0 e0 in Hewf0; fold N in Hewf0.
    pose proof (cwf_vars_bnd  _ _ Hcwf0) as HN_b; fold N in HN_b.
    pose proof (cwf_elim_bnd  _ _ Hcwf0) as Helim0_b.
    pose proof (cwf_len_velim _ _ Hcwf0) as Hlvel0.
    pose proof (hwf_len_learnt _ _ Hhwf0) as Hllb0.
    pose proof (hwf_ib_learnt  _ _ Hhwf0) as Hib_lb0.
    pose proof (dbwf_cnt_bnd   _ _ _ Hdb0) as Hnc_b; fold NC in Hnc_b.
    pose proof (dbwf_ccap_bnd  _ _ _ Hdb0) as Hcc_b.
    assert (Hvv : CdclModel.valid_lit_n N v) by (unfold CdclModel.valid_lit_n; lia).
    pose proof (CdclModel.valid_lit_n_neg N v Hvv) as Hvnv.
    pose proof (CdclModel.valid_lit_n_neg N repr_lit Hv_repr) as Hvnrepr.
    assert (Hib_v  : int_bound v)           by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    assert (Hib_nv : int_bound (-v))        by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    assert (Hib_r  : int_bound repr_lit)    by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
    assert (Hib_nr : int_bound (-repr_lit)) by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
    unfold kernel_rawR, heurR, int_arrR.
    iDestruct "Hraw0" as "(Hst & Hcore & (Hconf & Hridx & Hnrest & Hnred & Hninp & Hrrem & Hbump & Hscnt & Hpvs & Hpva & Hpls & Hplb & Hlvs & Hlva & Hlls & Hllb) & Hdb & Hwatch & Hocc & Hext)".
    iApply (wp_decl_int_const tu); [exact int_bound_0|]. iIntros (z0_p) "Hz0".
    iApply (wp_decl_int_const tu); [exact int_bound_1|]. iIntros (o1_p) "Ho1".
    iApply (wp_decl_int_const tu); [exact int_bound_1|]. iIntros (one_p) "Hone".
    assert (Hlk_lb0 : h0.(l_learnt) !! 0%nat = Some (z_nth h0.(l_learnt) 0 0))
      by (apply (lookup_lt_z_nth h0.(l_learnt) 0 0); lia).
    iStep (wp_stmt_set_arr_vars tu _ kernel_cls "learnt_buf"%pstring "zero_idx"%pstring "v"%pstring)
      with "Hplb Hllb Hst Hz0 Hv";
      [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_lb0 |].
    iIntros "Hplb Hllb Hst Hz0 Hv".
    set (lb_a := <[0%nat := v]> h0.(l_learnt)).
    assert (Hlk_lb1 : lb_a !! 1%nat = Some (z_nth lb_a 1 0))
      by (apply (lookup_lt_z_nth lb_a 1 0); unfold lb_a; rewrite length_insert; lia).
    iStep (wp_stmt_set_arr_neg_var _ kernel_cls "learnt_buf"%pstring "one_idx"%pstring "repr_lit"%pstring)
      with "Hplb Hllb Hst Ho1 Hrepr";
      [reflexivity | reflexivity | reflexivity | lia | exact Hlk_lb1 | exact Hib_r | exact Hib_nr |].
    iIntros "Hplb Hllb Hst Ho1 Hrepr".
    set (lb1 := <[1%nat := -repr_lit]> lb_a).
    assert (Hllb1 : Z.of_nat (length lb1) = N + 2)
      by (unfold lb1, lb_a; rewrite !length_insert; exact Hllb0).
    assert (Hib_lb1 : List.Forall int_bound lb1)
      by (unfold lb1, lb_a; repeat apply Forall_insert_Z; assumption).
    assert (Htake_lb1 : take 2 lb1 = [v; -repr_lit])
      by (unfold lb1, lb_a; apply ib_take_2_insert_0_1; lia).
    assert (Hval_lb1 : List.Forall (CdclModel.valid_lit_n N) (take 2 lb1))
      by (rewrite Htake_lb1; constructor; [exact Hvv | constructor; [exact Hvnrepr | constructor]]).
    iStep (wp_expr_mcall2_local_const _ "v"%pstring fn_push_ext_from_learnt m_push_ext_from_learnt _ _
              this v_p 1 qv v 2
              (this ,, _field (Field kernel_cls (field_name.Id "learnt_buf")) |-> primR (Tptr Tint) 1$m (Vptr h0.(p_learnt)) **
               h0.(p_learnt) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) lb1 **
               extR this 1 e0)
              (Exists e1 : ExtData,
                 [| ExtWF N e1 /\
                    e1.(ke_num_ext)      = e0.(ke_num_ext) + 1 /\
                    e1.(ke_ext_cap)      = e0.(ke_ext_cap) /\
                    e1.(ke_num_ext_lits) = e0.(ke_num_ext_lits) + 2 /\
                    e1.(ke_ext_lits_cap) = e0.(ke_ext_lits_cap) /\
                    stk_of_ext e1 = (v, [v; -repr_lit]) :: stk_of_ext e0 |] **
                 this |-> structR kernel_cls 1$m **
                 this ,, _field (Field kernel_cls (field_name.Id "learnt_buf")) |-> primR (Tptr Tint) 1$m (Vptr h0.(p_learnt)) **
                 h0.(p_learnt) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) lb1 **
                 extR this 1 e1))
      with "Hst Hv Hplb Hllb Hext";
      [reflexivity | reflexivity | exact int_bound_2 |
       exact m_push_ext_from_learnt_in_tu | reflexivity | done | |].
    - intros pa1 pa2 Qm. iIntros "(Hst & Hpa1 & Hpa2 & (Hplb & Hllb & Hext) & HQm)".
      iApply (wp_m_push_ext_from_learnt this pa1 pa2 h0.(p_learnt) 1 1 1 1 1 N v 2 lb1 e0
                with "[$Hst $Hplb $Hllb $Hext $Hpa1 $Hpa2 HQm]");
        [exact HN_b | exact Hewf0 | exact Hllb1 | exact Hib_lb1 | lia | lia | lia | exact Hvv | exact Hval_lb1 |].
      iIntros (rp e1 He1_post) "Hst Hplb Hllb Hext1 Hpa1 Hpa2 Hrp".
      rewrite Htake_lb1 in He1_post.
      iApply ("HQm" with "Hpa1 Hpa2 [Hst Hplb Hllb Hext1] Hrp").
      iExists e1; iFrame; iPureIntro; exact He1_post.
    - iIntros "(%e1 & (%Hewf1 & %Hne1 & %Hec1 & %Hnel1 & %Helc1 & %Hstk1) & Hst & Hplb & Hllb & Hext1) Hv".
      assert (Hlk_lb1_0 : lb1 !! 0%nat = Some (z_nth lb1 0 0))
        by (apply (lookup_lt_z_nth lb1 0 0); lia).
      iStep (wp_stmt_set_arr_neg_var _ kernel_cls "learnt_buf"%pstring "zero_idx"%pstring "v"%pstring)
        with "Hplb Hllb Hst Hz0 Hv";
        [reflexivity | reflexivity | reflexivity | lia | exact Hlk_lb1_0 | exact Hib_v | exact Hib_nv |].
      iIntros "Hplb Hllb Hst Hz0 Hv".
      set (lb_b := <[0%nat := -v]> lb1).
      assert (Hlk_lb2_1 : lb_b !! 1%nat = Some (z_nth lb_b 1 0))
        by (apply (lookup_lt_z_nth lb_b 1 0); unfold lb_b; rewrite length_insert; lia).
      iStep (wp_stmt_set_arr_vars tu _ kernel_cls "learnt_buf"%pstring "one_idx"%pstring "repr_lit"%pstring)
        with "Hplb Hllb Hst Ho1 Hrepr";
        [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_lb2_1 |].
      iIntros "Hplb Hllb Hst Ho1 Hrepr".
      set (lb2 := <[1%nat := repr_lit]> lb_b).
      assert (Hllb2 : Z.of_nat (length lb2) = N + 2)
        by (unfold lb2, lb_b; rewrite !length_insert; exact Hllb0).
      assert (Hib_lb2 : List.Forall int_bound lb2)
        by (unfold lb2, lb_b; repeat apply Forall_insert_Z; assumption).
      assert (Htake_lb2 : take 2 lb2 = [-v; repr_lit])
        by (unfold lb2, lb_b; apply ib_take_2_insert_0_1; lia).
      assert (Hval_lb2 : List.Forall (CdclModel.valid_lit_n N) (take 2 lb2))
        by (rewrite Htake_lb2; constructor; [exact Hvnv | constructor; [exact Hv_repr | constructor]]).
      iStep (wp_expr_mcall2_neg_local_const _ "v"%pstring fn_push_ext_from_learnt m_push_ext_from_learnt _ _
                this v_p 1 qv v 2
                (this ,, _field (Field kernel_cls (field_name.Id "learnt_buf")) |-> primR (Tptr Tint) 1$m (Vptr h0.(p_learnt)) **
                 h0.(p_learnt) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) lb2 **
                 extR this 1 e1)
                (Exists e2 : ExtData,
                   [| ExtWF N e2 /\
                      e2.(ke_ext_cap)      = e0.(ke_ext_cap) /\
                      e2.(ke_ext_lits_cap) = e0.(ke_ext_lits_cap) /\
                      stk_of_ext e2 = (-v, [-v; repr_lit]) :: (v, [v; -repr_lit]) :: stk_of_ext e0 |] **
                   this |-> structR kernel_cls 1$m **
                   this ,, _field (Field kernel_cls (field_name.Id "learnt_buf")) |-> primR (Tptr Tint) 1$m (Vptr h0.(p_learnt)) **
                   h0.(p_learnt) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) lb2 **
                   extR this 1 e2))
        with "Hst Hv Hplb Hllb Hext1";
        [reflexivity | reflexivity | exact Hib_v | exact Hib_nv | exact int_bound_2 |
         exact m_push_ext_from_learnt_in_tu | reflexivity | done | |].
      + intros pa1 pa2 Qm. iIntros "(Hst & Hpa1 & Hpa2 & (Hplb & Hllb & Hext1) & HQm)".
        iApply (wp_m_push_ext_from_learnt this pa1 pa2 h0.(p_learnt) 1 1 1 1 1 N (-v) 2 lb2 e1
                  with "[$Hst $Hplb $Hllb $Hext1 $Hpa1 $Hpa2 HQm]");
          [exact HN_b | exact Hewf1 | exact Hllb2 | exact Hib_lb2 | lia | lia | lia | exact Hvnv | exact Hval_lb2 |].
        iIntros (rp e2 (Hewf2 & _ & Hec2 & _ & Helc2 & Hstk2)) "Hst Hplb Hllb Hext2 Hpa1 Hpa2 Hrp".
        rewrite Htake_lb2 Hstk1 in Hstk2; rewrite Hec1 in Hec2; rewrite Helc1 in Helc2.
        iApply ("HQm" with "Hpa1 Hpa2 [Hst Hplb Hllb Hext2] Hrp").
        iExists e2; iFrame; iPureIntro; refine (conj Hewf2 (conj Hec2 (conj Helc2 Hstk2))).
      + iIntros "(%e2 & (%Hewf2 & %Hec2 & %Helc2 & %Hstk2) & Hst & Hplb & Hllb & Hext2) Hv".
        iApply (wp_decl_int_const tu); [exact int_bound_0|]. iIntros (cid_p) "Hcid".
        set (h' := {| kh_conflicts := h0.(kh_conflicts); kh_restart_idx := h0.(kh_restart_idx);
                      kh_next_restart := h0.(kh_next_restart); kh_next_reduce := h0.(kh_next_reduce);
                      kh_next_inprobe := h0.(kh_next_inprobe); kh_restarts_rem := h0.(kh_restarts_rem);
                      kh_bump_tick := h0.(kh_bump_tick); kh_stamp_counter := h0.(kh_stamp_counter);
                      p_vseen := h0.(p_vseen); l_vseen := h0.(l_vseen);
                      p_vact := h0.(p_vact); l_vact := h0.(l_vact);
                      p_lstamp := h0.(p_lstamp); l_lstamp := h0.(l_lstamp);
                      p_learnt := h0.(p_learnt); l_learnt := lb2 |}).
        iAssert (heurR this 1 h')
          with "[Hconf Hridx Hnrest Hnred Hninp Hrrem Hbump Hscnt Hpvs Hpva Hpls Hplb Hlvs Hlva Hlls Hllb]"
          as "Hheur'".
        { unfold heurR, int_arrR, h'; simpl; iFrame. }
        unfold dbR, int_arrR.
        iDestruct "Hdb" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
        set (I_cid := fun (rem_c : nat) =>
          (Exists (cid : Z) (lits_c : list Z),
             [| cid = NC - Z.of_nat rem_c /\ 0 <= cid <= NC /\
                Z.of_nat (length lits_c) = db0.(kdb_lits_cap) /\
                List.Forall int_bound lits_c /\
                (forall j : Z, 0 <= j < cid ->
                   z_nth db0.(l_cl_garb) j 1 = 0 ->
                   z_slice lits_c (z_nth db0.(l_cl_off) j 0) (z_nth db0.(l_cl_len) j 0) =
                   InprocessingModel.subst_clause v repr_lit (clause_of_db db0 j)) /\
                (forall j : Z, cid <= j < NC ->
                   z_nth db0.(l_cl_garb) j 1 = 0 ->
                   z_slice lits_c (z_nth db0.(l_cl_off) j 0) (z_nth db0.(l_cl_len) j 0) =
                   clause_of_db db0 j) |] **
             cid_p  |-> primR Tint 1$m (Vint cid) **
             one_p  |-> primR Tint 1$m (Vint 1) **
             o1_p   |-> primR Tint 1$m (Vint 1) **
             z0_p   |-> primR Tint 1$m (Vint 0) **
             v_p    |-> primR Tint qv$m (Vint v) **
             repr_p |-> primR Tint qr$m (Vint repr_lit) **
             this |-> structR kernel_cls 1$m **
             coreR this 1 c0 ** heurR this 1 h' **
             this ,, _field (Field kernel_cls (field_name.Id "num_clauses")) |-> primR Tint 1$m (Vint NC) **
             this ,, _field (Field kernel_cls (field_name.Id "clause_cap"))  |-> primR Tint 1$m (Vint db0.(kdb_clause_cap)) **
             this ,, _field (Field kernel_cls (field_name.Id "num_lits"))    |-> primR Tint 1$m (Vint db0.(kdb_num_lits)) **
             this ,, _field (Field kernel_cls (field_name.Id "lits_cap"))    |-> primR Tint 1$m (Vint db0.(kdb_lits_cap)) **
             this ,, _field (Field kernel_cls (field_name.Id "cl_off"))      |-> primR (Tptr Tint) 1$m (Vptr db0.(p_cl_off)) **
             this ,, _field (Field kernel_cls (field_name.Id "cl_len"))      |-> primR (Tptr Tint) 1$m (Vptr db0.(p_cl_len)) **
             this ,, _field (Field kernel_cls (field_name.Id "cl_red"))      |-> primR (Tptr Tint) 1$m (Vptr db0.(p_cl_red)) **
             this ,, _field (Field kernel_cls (field_name.Id "cl_garb"))     |-> primR (Tptr Tint) 1$m (Vptr db0.(p_cl_garb)) **
             this ,, _field (Field kernel_cls (field_name.Id "cl_glue"))     |-> primR (Tptr Tint) 1$m (Vptr db0.(p_cl_glue)) **
             this ,, _field (Field kernel_cls (field_name.Id "cl_pos"))      |-> primR (Tptr Tint) 1$m (Vptr db0.(p_cl_pos)) **
             this ,, _field (Field kernel_cls (field_name.Id "remap_buf"))   |-> primR (Tptr Tint) 1$m (Vptr db0.(p_remap)) **
             this ,, _field (Field kernel_cls (field_name.Id "db_lits"))     |-> primR (Tptr Tint) 1$m (Vptr db0.(p_db_lits)) **
             db0.(p_cl_off)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db0.(l_cl_off) **
             db0.(p_cl_len)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db0.(l_cl_len) **
             db0.(p_cl_red)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db0.(l_cl_red) **
             db0.(p_cl_garb) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db0.(l_cl_garb) **
             db0.(p_cl_glue) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db0.(l_cl_glue) **
             db0.(p_cl_pos)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db0.(l_cl_pos) **
             db0.(p_remap)   |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db0.(l_remap) **
             db0.(p_db_lits) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) lits_c **
             watchR this 1 kd0.(kd_watch) ** occR this 1 kd0.(kd_occ) ** extR this 1 e2 **
             (Forall (rp : ptr) (kd' : KernelData),
                [| kd'.(kd_core).(kc_max_var)      = N /\
                   kd'.(kd_core).(kc_unsat)        = false /\
                   kd'.(kd_core).(kc_level)        = 0 /\
                   kd'.(kd_heur).(kh_restarts_rem) = h0.(kh_restarts_rem) /\
                   kd'.(kd_heur).(kh_conflicts)    = h0.(kh_conflicts) /\
                   kd'.(kd_ext).(ke_ext_cap)       = e0.(ke_ext_cap) /\
                   kd'.(kd_ext).(ke_ext_lits_cap)  = e0.(ke_ext_lits_cap) |] -*
                kernel_stateR this 1 F_orig kd' -*
                v_p |-> primR Tint qv$m (Vint v) -*
                repr_p |-> primR Tint qr$m (Vint repr_lit) -*
                rp |-> primR Tvoid 1$m Vvoid -* Q rp))%I).
        iApply (wp_block_while_fuel tu _ _ _ _ _ I_cid (Z.to_nat NC)
                  with "[Hcid Hone Ho1 Hz0 Hv Hrepr Hst Hcore Hheur' Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch Hocc Hext2 HQ]").
        * (* Base `cid = NC`: *)
          unfold I_cid.
          iDestruct 1 as (cid lits_fin (Hc_eq & Hc_bnd & Hllits_f & Hiblits_f & Hsub_done & _))
            "(Hcid & Hone & Ho1 & Hz0 & Hv & Hrepr & Hst & Hcore & Hheur' & Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits & Hwatch & Hocc & Hext2 & HQ)".
          replace cid with NC in * by lia; clear cid Hc_eq Hc_bnd.
          iStep (wp_cmp_local_field tu _ Blt "cid"%pstring kernel_cls "num_clauses"%pstring
                    cid_p this 1 1 1 NC NC false) with "Hcid Hnc Hst";
            [reflexivity | reflexivity |
             unfold int_bound, MAX_ARENA_CAP in *; lia |
             unfold int_bound, MAX_ARENA_CAP in *; lia |
             unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
          iIntros (ft_c Hft_c) "(Hcid & Hnc & Hst)". iSplitR; [done|].
          unfold coreR, int_arrR.
          iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hp & Helim & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
          assert (Hlk_ve : c0.(l_velim) !! Z.to_nat v = Some (z_nth c0.(l_velim) v 0))
            by (apply lookup_lt_z_nth; lia).
          iStep (wp_stmt_set_arr_vars tu _ kernel_cls "var_elim_buf"%pstring "v"%pstring "one"%pstring)
            with "Hpe Hvelim Hst Hv Hone";
            [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_ve |].
          iIntros "Hpe Hvelim Hst Hv Hone".
          iStep (wp_stmt_op_field_const tu _ kernel_cls "eliminated_vars"%pstring Badd [] _
                    this 1 c0.(kc_eliminated_vars) 1 (c0.(kc_eliminated_vars) + 1))
            with "Helim Hst";
            [exact cadical_tu_cpp17 | reflexivity |
             unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
             unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
          iIntros "Helim Hst". iApply wp_block_nil.
          iApply (Kdel_int_elim cid_p NC); [done|]. iFrame "Hcid".
          iApply (Kdel_int_elim one_p 1); [done|]. iFrame "Hone".
          iApply (Kdel_int_elim o1_p 1); [done|]. iFrame "Ho1".
          iApply (Kdel_int_elim z0_p 0); [done|]. iFrame "Hz0".
          iApply Kmeth_void_direct. iIntros (rp) "Hrp".
          pose proof (ib_subst_equiv_var_preserves_inv F_orig kd0 v repr_lit lb2 lits_fin e2
                        Hinv0 Hnu0 Hlvl0 Hv_bnd Hel_v Ha_v Hv_repr Hvar_ne Hel_repr Hent1 Hent2
                        Hllb2 Hib_lb2 Hewf2 Hstk2 Hllits_f Hiblits_f Hsub_done) as Hinv_fin.
          cbv zeta in Hinv_fin.
          match type of Hinv_fin with KernelInv _ ?kdf =>
            iApply ("HQ" $! rp kdf with "[%] [Hst Hm Hu Hl Hts Hp Helim Hpv Hpl Hpt Hpr Hpp Hpe Hptr Hpc Hvals Hvlevel Hvtrail Hvreason Hvphase Hvelim Htrail Hctrl Hheur' Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch Hocc Hext2] Hv Hrepr Hrp")
          end.
          -- unfold ib_core_eliminate_var; simpl; refine (conj eq_refl (conj Hnu0 (conj Hlvl0 (conj eq_refl (conj eq_refl (conj Hec2 Helc2)))))).
          -- unfold kernel_stateR, kernel_rawR, coreR, ib_core_eliminate_var, dbR, int_arrR; simpl; iFrame; iPureIntro; exact Hinv_fin.
        * (* Step `0 <= cid < NC`: *)
          intros rem_c'. unfold I_cid.
          iDestruct 1 as (cid lits_c (Hc_eq & Hc_bnd & Hllits_c & Hiblits_c & Hsub_done & Hsub_rem))
            "(Hcid & Hone & Ho1 & Hz0 & Hv & Hrepr & Hst & Hcore & Hheur' & Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits & Hwatch & Hocc & Hext2 & HQ)".
          assert (Hcid_lt : 0 <= cid < NC) by lia.
          iStep (wp_cmp_local_field tu _ Blt "cid"%pstring kernel_cls "num_clauses"%pstring
                    cid_p this 1 1 1 cid NC true) with "Hcid Hnc Hst";
            [reflexivity | reflexivity |
             unfold int_bound, MAX_ARENA_CAP in *; lia |
             unfold int_bound, MAX_ARENA_CAP in *; lia |
             unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
          iIntros (ft_c Hft_c) "(Hcid & Hnc & Hst)". iExists true. iSplitR; [done|].
          set (garb := z_nth db0.(l_cl_garb) cid 1).
          assert (Hlk_garb : db0.(l_cl_garb) !! Z.to_nat cid = Some garb)
            by (apply lookup_lt_z_nth; pose proof (dbwf_len_garb _ _ _ Hdb0); lia).
          assert (Hib_garb : int_bound garb)
            by (unfold garb; eapply Forall_z_nth; [exact (dbwf_ib_garb _ _ _ Hdb0) | pose proof (dbwf_len_garb _ _ _ Hdb0); lia]).
          iStep (wp_decl_int_arr tu _ "garb"%pstring kernel_cls "cl_garb"%pstring "cid"%pstring false)
            with "Hpgarb Hlgarb Hcid Hst";
            [discriminate | reflexivity | reflexivity | lia | exact Hlk_garb |].
          iIntros (garb_p) "Hpgarb Hlgarb Hcid Hst Hgarb".
          iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (garb = 0))
                    (garb_p |-> primR Tint 1$m (Vint garb))) with "Hgarb";
            [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_garb | exact int_bound_0 | reflexivity] |].
          iSplit; iIntros (Hg_cond) "Hgarb".
          -- apply bool_decide_eq_true_1 in Hg_cond.
             destruct (dbwf_active _ _ _ Hdb0 cid Hcid_lt Hg_cond)
               as [Hoff_ge [Hlen_b [Hoff_end _]]].
             set (off := z_nth db0.(l_cl_off) cid 0) in *.
             set (len := z_nth db0.(l_cl_len) cid 0) in *.
             pose proof (dbwf_lcnt_bnd _ _ _ Hdb0); pose proof (dbwf_lcap_bnd _ _ _ Hdb0).
             assert (Hlk_off : db0.(l_cl_off) !! Z.to_nat cid = Some off)
               by (apply lookup_lt_z_nth; pose proof (dbwf_len_off _ _ _ Hdb0); lia).
             assert (Hlk_len : db0.(l_cl_len) !! Z.to_nat cid = Some len)
               by (apply lookup_lt_z_nth; pose proof (dbwf_len_len _ _ _ Hdb0); lia).
             pose proof (Hsub_rem cid ltac:(lia) Hg_cond) as Hslice_c_orig.
             iStep (wp_decl_int_arr tu _ "off"%pstring kernel_cls "cl_off"%pstring "cid"%pstring false)
               with "Hpoff Hloff Hcid Hst";
               [discriminate | reflexivity | reflexivity | lia | exact Hlk_off |].
             iIntros (off_p) "Hpoff Hloff Hcid Hst Hoff".
             iStep (wp_decl_int_arr tu _ "len"%pstring kernel_cls "cl_len"%pstring "cid"%pstring false)
               with "Hplen Hllen Hcid Hst";
               [discriminate | reflexivity | reflexivity | lia | exact Hlk_len |].
             iIntros (len_p) "Hplen Hllen Hcid Hst Hlen".
             iApply (wp_decl_int_const tu); [exact int_bound_0|]. iIntros (k_p) "Hk".
             set (I_k := fun (rem_k : nat) =>
               (Exists (k : Z) (lits_k : list Z),
                  [| k = len - Z.of_nat rem_k /\ 0 <= k <= len /\
                     Z.of_nat (length lits_k) = db0.(kdb_lits_cap) /\
                     List.Forall int_bound lits_k /\
                     z_slice lits_k off k =
                       InprocessingModel.subst_clause v repr_lit (z_slice lits_c off k) /\
                     (forall idx : Z, 0 <= idx -> (idx < off \/ off + k <= idx) ->
                        lits_k !! Z.to_nat idx = lits_c !! Z.to_nat idx) |] **
                  k_p    |-> primR Tint 1$m (Vint k) **
                  len_p  |-> primR Tint 1$m (Vint len) **
                  off_p  |-> primR Tint 1$m (Vint off) **
                  garb_p |-> primR Tint 1$m (Vint garb) **
                  cid_p  |-> primR Tint 1$m (Vint cid) **
                  one_p  |-> primR Tint 1$m (Vint 1) **
                  o1_p   |-> primR Tint 1$m (Vint 1) **
                  z0_p   |-> primR Tint 1$m (Vint 0) **
                  v_p    |-> primR Tint qv$m (Vint v) **
                  repr_p |-> primR Tint qr$m (Vint repr_lit) **
                  this |-> structR kernel_cls 1$m **
                  coreR this 1 c0 ** heurR this 1 h' **
                  this ,, _field (Field kernel_cls (field_name.Id "num_clauses")) |-> primR Tint 1$m (Vint NC) **
                  this ,, _field (Field kernel_cls (field_name.Id "clause_cap"))  |-> primR Tint 1$m (Vint db0.(kdb_clause_cap)) **
                  this ,, _field (Field kernel_cls (field_name.Id "num_lits"))    |-> primR Tint 1$m (Vint db0.(kdb_num_lits)) **
                  this ,, _field (Field kernel_cls (field_name.Id "lits_cap"))    |-> primR Tint 1$m (Vint db0.(kdb_lits_cap)) **
                  this ,, _field (Field kernel_cls (field_name.Id "cl_off"))      |-> primR (Tptr Tint) 1$m (Vptr db0.(p_cl_off)) **
                  this ,, _field (Field kernel_cls (field_name.Id "cl_len"))      |-> primR (Tptr Tint) 1$m (Vptr db0.(p_cl_len)) **
                  this ,, _field (Field kernel_cls (field_name.Id "cl_red"))      |-> primR (Tptr Tint) 1$m (Vptr db0.(p_cl_red)) **
                  this ,, _field (Field kernel_cls (field_name.Id "cl_garb"))     |-> primR (Tptr Tint) 1$m (Vptr db0.(p_cl_garb)) **
                  this ,, _field (Field kernel_cls (field_name.Id "cl_glue"))     |-> primR (Tptr Tint) 1$m (Vptr db0.(p_cl_glue)) **
                  this ,, _field (Field kernel_cls (field_name.Id "cl_pos"))      |-> primR (Tptr Tint) 1$m (Vptr db0.(p_cl_pos)) **
                  this ,, _field (Field kernel_cls (field_name.Id "remap_buf"))   |-> primR (Tptr Tint) 1$m (Vptr db0.(p_remap)) **
                  this ,, _field (Field kernel_cls (field_name.Id "db_lits"))     |-> primR (Tptr Tint) 1$m (Vptr db0.(p_db_lits)) **
                  db0.(p_cl_off)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db0.(l_cl_off) **
                  db0.(p_cl_len)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db0.(l_cl_len) **
                  db0.(p_cl_red)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db0.(l_cl_red) **
                  db0.(p_cl_garb) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db0.(l_cl_garb) **
                  db0.(p_cl_glue) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db0.(l_cl_glue) **
                  db0.(p_cl_pos)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db0.(l_cl_pos) **
                  db0.(p_remap)   |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db0.(l_remap) **
                  db0.(p_db_lits) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) lits_k **
                  watchR this 1 kd0.(kd_watch) ** occR this 1 kd0.(kd_occ) ** extR this 1 e2 **
                  (Forall (rp : ptr) (kd' : KernelData),
                     [| kd'.(kd_core).(kc_max_var)      = N /\
                        kd'.(kd_core).(kc_unsat)        = false /\
                        kd'.(kd_core).(kc_level)        = 0 /\
                        kd'.(kd_heur).(kh_restarts_rem) = h0.(kh_restarts_rem) /\
                        kd'.(kd_heur).(kh_conflicts)    = h0.(kh_conflicts) /\
                        kd'.(kd_ext).(ke_ext_cap)       = e0.(ke_ext_cap) /\
                        kd'.(kd_ext).(ke_ext_lits_cap)  = e0.(ke_ext_lits_cap) |] -*
                     kernel_stateR this 1 F_orig kd' -*
                     v_p |-> primR Tint qv$m (Vint v) -*
                     repr_p |-> primR Tint qr$m (Vint repr_lit) -*
                     rp |-> primR Tvoid 1$m Vvoid -* Q rp))%I).
             iApply (wp_block_while_fuel tu _ _ _ _ _ I_k (Z.to_nat len)
                       with "[Hk Hlen Hoff Hgarb Hcid Hone Ho1 Hz0 Hv Hrepr Hst Hcore Hheur' Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch Hocc Hext2 HQ]").
             ++ (* Base `k = len`: *)
                unfold I_k.
                iDestruct 1 as (k lits_k (Hk_eq & Hk_bnd & Hllits_k & Hiblits_k & Hsl_k & Hout_k))
                  "(Hk & Hlen & Hoff & Hgarb & Hcid & Hone & Ho1 & Hz0 & Hv & Hrepr & Hst & Hcore & Hheur' & Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits & Hwatch & Hocc & Hext2 & HQ)".
                replace k with len in * by lia; clear k Hk_eq Hk_bnd.
                iStep (wp_cmp_locals tu _ Blt "k"%pstring "len"%pstring k_p len_p 1 1 len len false)
                  with "Hk Hlen";
                  [reflexivity | reflexivity |
                   unfold int_bound, MAX_KERNEL_VARS in *; lia |
                   unfold int_bound, MAX_KERNEL_VARS in *; lia |
                   unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
                iIntros (ft_k Hft_k) "[Hk Hlen]". iSplitR; [done|].
                iApply wp_block_nil.
                iApply (Kdel_int_elim k_p len); [done|]. iFrame "Hk".
                iApply (Kdel_int_elim len_p len); [done|]. iFrame "Hlen".
                iApply (Kdel_int_elim off_p off); [done|]. iFrame "Hoff".
                iApply Kseq_elim_normal.
                iStep (wp_stmt_op_local_const tu _ "cid"%pstring Badd _ _ cid_p cid 1 (cid + 1)) with "Hcid";
                  [exact cadical_tu_cpp17 | reflexivity |
                   unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
                   unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
                iIntros "Hcid". iApply wp_block_nil.
                iApply (Kdel_int_elim garb_p garb); [done|]. iFrame "Hgarb".
                iApply Kloop_elim_normal. iNext.
                unfold I_cid. iExists (cid + 1), lits_k; iFrame; iPureIntro.
                split; [lia | split; [lia | split; [exact Hllits_k | split; [exact Hiblits_k | split]]]].
                ** intros j Hj Hg_j.
                   destruct (Z.eq_dec j cid) as [-> | Hne_j].
                   --- fold off len; rewrite Hsl_k Hslice_c_orig; reflexivity.
                   --- destruct (dbwf_active _ _ _ Hdb0 j ltac:(lia) Hg_j) as [Ho_j [Hl_j _]].
                       pose proof (dbwf_disjoint _ _ _ Hdb0 j cid (proj1 Hj) ltac:(lia) (proj2 Hcid_lt) Hg_j Hg_cond) as Hdisj.
                       rewrite (ib_z_slice_disjoint_eq lits_c lits_k off len _ (z_nth db0.(l_cl_len) j 0) Ho_j ltac:(lia) (or_introl Hdisj) Hout_k).
                       exact (Hsub_done j ltac:(lia) Hg_j).
                ** intros j Hj Hg_j.
                   destruct (dbwf_active _ _ _ Hdb0 j ltac:(lia) Hg_j) as [Ho_j [Hl_j _]].
                   pose proof (dbwf_disjoint _ _ _ Hdb0 cid j (proj1 Hcid_lt) ltac:(lia) (proj2 Hj) Hg_cond Hg_j) as Hdisj.
                   rewrite (ib_z_slice_disjoint_eq lits_c lits_k off len _ (z_nth db0.(l_cl_len) j 0) Ho_j ltac:(lia) (or_intror Hdisj) Hout_k).
                   exact (Hsub_rem j ltac:(lia) Hg_j).
             ++ (* Step `0 <= k < len`: *)
                intros rem_k'. unfold I_k.
                iDestruct 1 as (k lits_k (Hk_eq & Hk_bnd & Hllits_k & Hiblits_k & Hsl_k & Hout_k))
                  "(Hk & Hlen & Hoff & Hgarb & Hcid & Hone & Ho1 & Hz0 & Hv & Hrepr & Hst & Hcore & Hheur' & Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits & Hwatch & Hocc & Hext2 & HQ)".
                assert (Hk_lt : 0 <= k < len) by lia.
                iStep (wp_cmp_locals tu _ Blt "k"%pstring "len"%pstring k_p len_p 1 1 k len true)
                  with "Hk Hlen";
                  [reflexivity | reflexivity |
                   unfold int_bound, MAX_KERNEL_VARS in *; lia |
                   unfold int_bound, MAX_KERNEL_VARS in *; lia |
                   unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
                iIntros (ft_k Hft_k) "[Hk Hlen]". iExists true. iSplitR; [done|].
                set (pos_idx := off + k).
                set (lit := z_nth lits_c pos_idx 0).
                assert (Hlk_c_lit : lits_c !! Z.to_nat pos_idx = Some lit)
                  by (apply lookup_lt_z_nth; unfold pos_idx; lia).
                assert (Hlk_k_lit : lits_k !! Z.to_nat pos_idx = Some lit)
                  by (rewrite (Hout_k pos_idx ltac:(unfold pos_idx; lia) (or_intror ltac:(unfold pos_idx; lia))); exact Hlk_c_lit).
                assert (Hib_lit : int_bound lit)
                  by (unfold lit; eapply Forall_z_nth; [exact Hiblits_c | unfold pos_idx; lia]).
                assert (Hsl_c_snoc :
                  InprocessingModel.subst_clause v repr_lit (z_slice lits_c off (k + 1)) =
                  InprocessingModel.subst_clause v repr_lit (z_slice lits_c off k) ++
                    [InprocessingModel.subst_lit v repr_lit lit]).
                { rewrite (z_slice_snoc lits_c off k lit Hoff_ge ltac:(lia) Hlk_c_lit).
                  unfold InprocessingModel.subst_clause; rewrite List.map_app; reflexivity. }
                iStep (wp_decl_int_op_vars tu _ "pos_idx"%pstring "off"%pstring "k"%pstring Badd _ _
                          off_p k_p 1 1 off k pos_idx) with "Hoff Hk";
                  [discriminate | discriminate | reflexivity | reflexivity |
                   unfold int_bound, MAX_ARENA_CAP in *; lia |
                   unfold int_bound, MAX_KERNEL_VARS in *; lia |
                   unfold pos_idx, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
                iIntros (pidx_p) "Hoff Hk Hpidx".
                iStep (wp_decl_int_arr tu _ "lit"%pstring kernel_cls "db_lits"%pstring "pos_idx"%pstring false)
                  with "Hplits Hllits Hpidx Hst";
                  [discriminate | reflexivity | reflexivity | unfold pos_idx; lia | exact Hlk_k_lit |].
                iIntros (lit_p) "Hplits Hllits Hpidx Hst Hlit".
                iStep (ib_wp_block_if_elif_r _ _ _ _ _ _ (bool_decide (lit = v))
                          (lit_p |-> primR Tint 1$m (Vint lit) ** v_p |-> primR Tint qv$m (Vint v)))
                  with "Hlit Hv";
                  [intros ?; apply wp_cmp_locals; [reflexivity | reflexivity | exact Hib_lit | exact Hib_v | reflexivity] |].
                iSplit; iIntros (Heq_lv) "[Hlit Hv]".
                ** apply bool_decide_eq_true_1 in Heq_lv.
                   assert (Hslit_v : InprocessingModel.subst_lit v repr_lit lit = repr_lit)
                     by (unfold InprocessingModel.subst_lit; rewrite Heq_lv Z.eqb_refl; reflexivity).
                   iStep (wp_stmt_set_arr_vars tu _ kernel_cls "db_lits"%pstring "pos_idx"%pstring "repr_lit"%pstring)
                     with "Hplits Hllits Hst Hpidx Hrepr";
                     [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | unfold pos_idx; lia | exact Hlk_k_lit |].
                   iIntros "Hplits Hllits Hst Hpidx Hrepr".
                   iApply wp_block_nil. iApply Kseq_elim_normal.
                   iStep (wp_stmt_op_local_const tu _ "k"%pstring Badd [] _ k_p k 1 (k + 1)) with "Hk";
                     [exact cadical_tu_cpp17 | reflexivity |
                      unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
                      unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
                   iIntros "Hk". iApply wp_block_nil.
                   iApply (Kdel_int_elim lit_p lit); [done|]. iFrame "Hlit".
                   iApply (Kdel_int_elim pidx_p pos_idx); [done|]. iFrame "Hpidx".
                   iApply Kloop_elim_normal. iNext.
                   unfold I_k; iExists (k + 1), (<[Z.to_nat pos_idx := repr_lit]> lits_k); iFrame; iPureIntro.
                   split; [lia | split; [lia | split; [rewrite length_insert; exact Hllits_k |
                     split; [apply Forall_insert_Z; [exact Hiblits_k | exact Hib_r] | split]]]].
                   --- rewrite (z_slice_snoc (<[Z.to_nat pos_idx := repr_lit]> lits_k) off k repr_lit Hoff_ge ltac:(lia));
                         [|unfold pos_idx; apply list_lookup_insert_eq; lia].
                       rewrite (z_slice_insert_outside lits_k off k pos_idx repr_lit Hoff_ge ltac:(lia) ltac:(unfold pos_idx; lia) ltac:(unfold pos_idx; lia)).
                       rewrite Hsl_k Hsl_c_snoc Hslit_v; reflexivity.
                   --- intros idx Hidx Hout_n; rewrite list_lookup_insert_ne;
                         [apply (Hout_k idx Hidx); lia | unfold pos_idx; lia].
                ** apply bool_decide_eq_false_1 in Heq_lv.
                   iApply (ib_wp_if_skip_r _ _ _ _ _ (bool_decide (lit = -v))
                             (lit_p |-> primR Tint 1$m (Vint lit) ** v_p |-> primR Tint qv$m (Vint v))
                             with "[$Hlit $Hv Hk Hlen Hoff Hgarb Hcid Hone Ho1 Hz0 Hrepr Hst Hcore Hheur' Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch Hocc Hext2 Hpidx HQ]");
                     [intros ?; apply wp_cmp_local_neg_local;
                        [reflexivity | reflexivity | exact Hib_lit | exact Hib_v | exact Hib_nv | reflexivity] |].
                   iSplit; iIntros (Heq_lnv) "[Hlit Hv]".
                   --- apply bool_decide_eq_true_1 in Heq_lnv.
                       assert (Hslit_nv : InprocessingModel.subst_lit v repr_lit lit = -repr_lit).
                       { unfold InprocessingModel.subst_lit.
                         destruct (Z.eqb_spec lit v); [congruence|].
                         rewrite Heq_lnv Z.eqb_refl; reflexivity. }
                       iStep (wp_decl_int_neg_var _ "neg_repr"%pstring "repr_lit"%pstring _ _ repr_p qr repr_lit)
                         with "Hrepr";
                         [discriminate | reflexivity | exact Hib_r | exact Hib_nr |].
                       iIntros (nr_p) "Hrepr Hnr".
                       iStep (wp_stmt_set_arr_vars tu _ kernel_cls "db_lits"%pstring "pos_idx"%pstring "neg_repr"%pstring)
                         with "Hplits Hllits Hst Hpidx Hnr";
                         [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | unfold pos_idx; lia | exact Hlk_k_lit |].
                       iIntros "Hplits Hllits Hst Hpidx Hnr".
                       iApply wp_block_nil.
                       iApply (Kdel_int_elim nr_p (-repr_lit)); [done|]. iFrame "Hnr".
                       iApply Kseq_elim_normal.
                       iStep (wp_stmt_op_local_const tu _ "k"%pstring Badd [] _ k_p k 1 (k + 1)) with "Hk";
                         [exact cadical_tu_cpp17 | reflexivity |
                          unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
                          unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
                       iIntros "Hk". iApply wp_block_nil.
                       iApply (Kdel_int_elim lit_p lit); [done|]. iFrame "Hlit".
                       iApply (Kdel_int_elim pidx_p pos_idx); [done|]. iFrame "Hpidx".
                       iApply Kloop_elim_normal. iNext.
                       unfold I_k; iExists (k + 1), (<[Z.to_nat pos_idx := -repr_lit]> lits_k); iFrame; iPureIntro.
                       split; [lia | split; [lia | split; [rewrite length_insert; exact Hllits_k |
                         split; [apply Forall_insert_Z; [exact Hiblits_k | exact Hib_nr] | split]]]].
                       +++ rewrite (z_slice_snoc (<[Z.to_nat pos_idx := -repr_lit]> lits_k) off k (-repr_lit) Hoff_ge ltac:(lia));
                             [|unfold pos_idx; apply list_lookup_insert_eq; lia].
                           rewrite (z_slice_insert_outside lits_k off k pos_idx (-repr_lit) Hoff_ge ltac:(lia) ltac:(unfold pos_idx; lia) ltac:(unfold pos_idx; lia)).
                           rewrite Hsl_k Hsl_c_snoc Hslit_nv; reflexivity.
                       +++ intros idx Hidx Hout_n; rewrite list_lookup_insert_ne;
                             [apply (Hout_k idx Hidx); lia | unfold pos_idx; lia].
                   --- apply bool_decide_eq_false_1 in Heq_lnv.
                       assert (Hslit_id : InprocessingModel.subst_lit v repr_lit lit = lit).
                       { unfold InprocessingModel.subst_lit.
                         destruct (Z.eqb_spec lit v); [congruence|].
                         destruct (Z.eqb_spec lit (-v)); [congruence | reflexivity]. }
                       iStep (wp_stmt_op_local_const tu _ "k"%pstring Badd [] _ k_p k 1 (k + 1)) with "Hk";
                         [exact cadical_tu_cpp17 | reflexivity |
                          unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
                          unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
                       iIntros "Hk". iApply wp_block_nil.
                       iApply (Kdel_int_elim lit_p lit); [done|]. iFrame "Hlit".
                       iApply (Kdel_int_elim pidx_p pos_idx); [done|]. iFrame "Hpidx".
                       iApply Kloop_elim_normal. iNext.
                       unfold I_k; iExists (k + 1), lits_k; iFrame; iPureIntro.
                       split; [lia | split; [lia | split; [exact Hllits_k | split; [exact Hiblits_k | split]]]].
                       +++ rewrite (z_slice_snoc lits_k off k lit Hoff_ge ltac:(lia) Hlk_k_lit).
                           rewrite Hsl_k Hsl_c_snoc Hslit_id; reflexivity.
                       +++ intros idx Hidx Hout_n; apply (Hout_k idx Hidx); lia.
             ++ unfold I_k; iExists 0, lits_c; iFrame; iPureIntro.
                split; [lia | split; [lia | split; [exact Hllits_c | split; [exact Hiblits_c |
                  split; [rewrite !z_slice_0; reflexivity | intros; reflexivity]]]]].
          -- apply bool_decide_eq_false_1 in Hg_cond.
             iStep (wp_stmt_op_local_const tu _ "cid"%pstring Badd _ _ cid_p cid 1 (cid + 1)) with "Hcid";
               [exact cadical_tu_cpp17 | reflexivity |
                unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
                unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
             iIntros "Hcid". iApply wp_block_nil.
             iApply (Kdel_int_elim garb_p garb); [done|]. iFrame "Hgarb".
             iApply Kloop_elim_normal. iNext.
             unfold I_cid; iExists (cid + 1), lits_c; iFrame; iPureIntro.
             split; [lia | split; [lia | split; [exact Hllits_c | split; [exact Hiblits_c | split]]]].
             ++ intros j Hj Hg_j; destruct (Z.eq_dec j cid) as [-> | Hne_jc];
                  [unfold garb in Hg_cond; congruence | exact (Hsub_done j ltac:(lia) Hg_j)].
             ++ intros j Hj Hg_j; exact (Hsub_rem j ltac:(lia) Hg_j).
        * unfold I_cid; iExists 0, db0.(l_db_lits); iFrame; iPureIntro.
          split; [lia | split; [lia | split; [exact (dbwf_len_lits _ _ _ Hdb0) |
            split; [exact (dbwf_ib_lits _ _ _ Hdb0) |
            split; [intros j Hj; lia | intros; reflexivity]]]]].
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** *** 3.3b Shared Statement-Call Wrappers for `simplify_root_clauses()`   *)
  (**          and `build_irred_occ()`                                        *)
  (* ------------------------------------------------------------------------ *)

  Local Lemma ib_z_slice_2 (xs : list Z) (off a0 a1 : Z) :
    0 <= off ->
    xs !! Z.to_nat off = Some a0 ->
    xs !! Z.to_nat (off + 1) = Some a1 ->
    z_slice xs off 2 = [a0; a1].
  Proof.
    intros Hoff H0 H1.
    replace 2 with (1 + 1) by lia.
    rewrite (z_slice_snoc xs off 1 a1 Hoff ltac:(lia) H1).
    rewrite (ib_z_slice_1 xs off a0 Hoff H0); reflexivity.
  Qed.

  Local Lemma ib_wp_simplify_stateR (ρ : region) (ss : list Stmt) (K : Kpred)
      (this : ptr) (F_orig : SatModel.cnf) (kd0 : KernelData) :
    _this ρ = this ->
    kernel_stateR this 1 F_orig kd0 **
    (Forall kd' : KernelData,
       [| kd'.(kd_core).(kc_max_var) = kd0.(kd_core).(kc_max_var) /\
          kd'.(kd_heur) = kd0.(kd_heur) /\
          kd'.(kd_occ)  = kd0.(kd_occ) /\
          kd'.(kd_ext)  = kd0.(kd_ext) /\
          kd'.(kd_db).(kdb_num_clauses) = kd0.(kd_db).(kdb_num_clauses) /\
          kd'.(kd_db).(l_cl_red)        = kd0.(kd_db).(l_cl_red) /\
          (kd0.(kd_core).(kc_unsat) = true -> kd' = kd0) /\
          (kd'.(kd_core).(kc_unsat) = false ->
           SimplifiedInv kd' /\
           (forall cid : Z, 0 <= cid < kd'.(kd_db).(kdb_num_clauses) ->
              z_nth kd'.(kd_db).(l_cl_garb) cid 1 = 0 ->
              z_nth kd0.(kd_db).(l_cl_garb) cid 1 = 0 /\
              z_nth kd'.(kd_db).(l_cl_red) cid 1 = z_nth kd0.(kd_db).(l_cl_red) cid 1)) |] -*
       kernel_stateR this 1 F_orig kd' -*
       wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Emember_call true
            (inl (fn_simplify_root_clauses, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [])))
            (Ethis (Tptr (Tnamed kernel_cls))) []) :: ss) K.
  Proof.
    intros Hth.
    iIntros "[[Hraw %Hinv0] Hnext]".
    unfold kernel_rawR.
    iDestruct "Hraw" as "(Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext)".
    iStep (ib_wp_mcall0_void _ fn_simplify_root_clauses m_simplify_root_clauses ss K this 1
              (coreR this 1 kd0.(kd_core) ** heurR this 1 kd0.(kd_heur) **
               dbR this 1 kd0.(kd_db) ** watchR this 1 kd0.(kd_watch) **
               occR this 1 kd0.(kd_occ) ** extR this 1 kd0.(kd_ext))
              (Exists kd' : KernelData,
                 [| kd'.(kd_core).(kc_max_var) = kd0.(kd_core).(kc_max_var) /\
                    kd'.(kd_heur) = kd0.(kd_heur) /\
                    kd'.(kd_occ)  = kd0.(kd_occ) /\
                    kd'.(kd_ext)  = kd0.(kd_ext) /\
                    kd'.(kd_db).(kdb_num_clauses) = kd0.(kd_db).(kdb_num_clauses) /\
                    kd'.(kd_db).(l_cl_red)        = kd0.(kd_db).(l_cl_red) /\
                    (kd0.(kd_core).(kc_unsat) = true -> kd' = kd0) /\
                    (kd'.(kd_core).(kc_unsat) = false ->
                     SimplifiedInv kd' /\
                     (forall cid : Z, 0 <= cid < kd'.(kd_db).(kdb_num_clauses) ->
                        z_nth kd'.(kd_db).(l_cl_garb) cid 1 = 0 ->
                        z_nth kd0.(kd_db).(l_cl_garb) cid 1 = 0 /\
                        z_nth kd'.(kd_db).(l_cl_red) cid 1 = z_nth kd0.(kd_db).(l_cl_red) cid 1)) |] **
                 kernel_stateR this 1 F_orig kd'))
      with "Hst Hcore Hheur Hdb Hwatch Hocc Hext";
      [exact Hth | exact m_simplify_root_clauses_in_tu | reflexivity | done | |].
    - intros Qm. iIntros "(Hst & (Hcore & Hheur & Hdb & Hwatch & Hocc & Hext) & HQm)".
      iApply (wp_m_simplify_root_clauses_ext this F_orig kd0 Qm
                with "[Hst Hcore Hheur Hdb Hwatch Hocc Hext HQm]").
      iSplitL "Hst Hcore Hheur Hdb Hwatch Hocc Hext".
      + unfold kernel_stateR, kernel_rawR; iFrame; iPureIntro; exact Hinv0.
      + iIntros (rp kd' Hpost) "Hst_kd' Hrp".
        iApply ("HQm" with "[Hst_kd'] Hrp"); iExists kd'; iFrame "Hst_kd'"; iPureIntro; exact Hpost.
    - iIntros "(%kd' & %Hpost & Hst_kd')".
      iApply ("Hnext" $! kd' with "[%] Hst_kd'"); exact Hpost.
  Qed.

  Local Lemma ib_wp_build_occ_stateR (ρ : region) (ss : list Stmt) (K : Kpred)
      (this : ptr) (F_orig : SatModel.cnf) (kd0 : KernelData) :
    _this ρ = this ->
    kernel_stateR this 1 F_orig kd0 **
    (Forall o' : OccData,
       let kd' := {| kd_core := kd0.(kd_core); kd_heur := kd0.(kd_heur); kd_db := kd0.(kd_db);
                     kd_watch := kd0.(kd_watch); kd_occ := o'; kd_ext := kd0.(kd_ext) |} in
       [| OccActiveWF kd0.(kd_core).(kc_max_var) kd0.(kd_db).(kdb_num_clauses) o' /\
          ib_OccChainSound kd0.(kd_core).(kc_max_var) kd0.(kd_db) o' |] -*
       kernel_stateR this 1 F_orig kd' -*
       wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Emember_call true
            (inl (fn_build_irred_occ, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [])))
            (Ethis (Tptr (Tnamed kernel_cls))) []) :: ss) K.
  Proof.
    intros Hth.
    iIntros "[[Hraw %Hinv0] Hnext]".
    unfold kernel_rawR.
    iDestruct "Hraw" as "(Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext)".
    iStep (ib_wp_mcall0_void _ fn_build_irred_occ m_build_irred_occ ss K this 1
              (coreR this 1 kd0.(kd_core) ** heurR this 1 kd0.(kd_heur) **
               dbR this 1 kd0.(kd_db) ** watchR this 1 kd0.(kd_watch) **
               occR this 1 kd0.(kd_occ) ** extR this 1 kd0.(kd_ext))
              (Exists o' : OccData,
                 let kd' := {| kd_core := kd0.(kd_core); kd_heur := kd0.(kd_heur); kd_db := kd0.(kd_db);
                               kd_watch := kd0.(kd_watch); kd_occ := o'; kd_ext := kd0.(kd_ext) |} in
                 [| OccActiveWF kd0.(kd_core).(kc_max_var) kd0.(kd_db).(kdb_num_clauses) o' /\
                    ib_OccChainSound kd0.(kd_core).(kc_max_var) kd0.(kd_db) o' |] **
                 kernel_stateR this 1 F_orig kd'))
      with "Hst Hcore Hheur Hdb Hwatch Hocc Hext";
      [exact Hth | exact m_build_irred_occ_in_tu | reflexivity | done | |].
    - intros Qm. iIntros "(Hst & (Hcore & Hheur & Hdb & Hwatch & Hocc & Hext) & HQm)".
      iApply (wp_m_build_irred_occ_ext this F_orig kd0 Qm
                with "[Hst Hcore Hheur Hdb Hwatch Hocc Hext HQm]").
      iSplitL "Hst Hcore Hheur Hdb Hwatch Hocc Hext".
      + unfold kernel_stateR, kernel_rawR; iFrame; iPureIntro; exact Hinv0.
      + iIntros (rp o' (Haowf & Hsnd & _)) "Hst_kd' Hrp".
        iApply ("HQm" with "[Hst_kd'] Hrp"); iExists o'; iFrame "Hst_kd'"; iPureIntro; refine (conj Haowf Hsnd).
    - iIntros "(%o' & %Hpost & Hst_kd')".
      iApply ("Hnext" $! o' with "[%] Hst_kd'"); exact Hpost.
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** *** 3.4 `CdclKernel::decompose_round()` (`wp_m_decompose_round`)        *)
  (* ------------------------------------------------------------------------ *)

  Local Lemma ib_entails_swap_2 (F : SatModel.cnf) (a b : Z) :
    SatModel.entails F [a; b] ->
    SatModel.entails F [b; a].
  Proof.
    intros Hent V HV.
    pose proof (Hent V HV) as Hsat.
    unfold SatModel.sat_clause in Hsat |- *; rewrite !Exists_exists in Hsat *.
    destruct Hsat as [x [[<- | [<- | []]] Hx]];
      [exists a; split; [right; left; reflexivity | exact Hx] |
       exists b; split; [left; reflexivity | exact Hx]].
  Qed.

  Theorem wp_m_decompose_round (this : ptr) (F_orig : SatModel.cnf) (kd0 : KernelData)
      (Q : ptr -> epred) :
    kernel_stateR this 1 F_orig kd0 **
    (Forall (rp : ptr) (kd' : KernelData),
       [| kd'.(kd_core).(kc_max_var) = kd0.(kd_core).(kc_max_var) /\
          kd'.(kd_heur).(kh_restarts_rem) = kd0.(kd_heur).(kh_restarts_rem) /\
          kd'.(kd_heur).(kh_conflicts)    = kd0.(kd_heur).(kh_conflicts) |] -*
       kernel_stateR this 1 F_orig kd' -*
       rp |-> primR Tvoid 1$m Vvoid -*
       Q rp)
    |-- wp_method tu m_decompose_round [this] Q.
  Proof.
    set (PostP := fun (kd' : KernelData) =>
      kd'.(kd_core).(kc_max_var) = kd0.(kd_core).(kc_max_var) /\
      kd'.(kd_heur).(kh_restarts_rem) = kd0.(kd_heur).(kh_restarts_rem) /\
      kd'.(kd_heur).(kh_conflicts)    = kd0.(kd_heur).(kh_conflicts)).
    set (PostQ :=
      (Forall (rp : ptr) (kd' : KernelData),
         [| PostP kd' |] -*
         kernel_stateR this 1 F_orig kd' -*
         rp |-> primR Tvoid 1$m Vvoid -* Q rp)%I).
    apply (wp_method_block0 tu kernel_cls QM Tvoid _ this); [reflexivity|].
    iIntros "(_ & [Hst0 HQ])".
    change (Forall (rp : ptr) (kd' : KernelData), _)%I with PostQ.
    set (N := kd0.(kd_core).(kc_max_var)) in *.
    (* 1. `this->simplify_root_clauses();` *)
    iStep (ib_wp_simplify_stateR _ _ _ this F_orig kd0) with "Hst0"; [reflexivity|].
    iIntros (kd1 (Hmv1 & Hh1 & _ & _ & _ & _ & _ & Hnu_si1)) "[Hraw1 %Hinv1]".
    pose proof (cwf_vars_bnd _ _ (kinv_core F_orig kd1 Hinv1)) as HN_b; rewrite Hmv1 in HN_b.
    (* 2. `if (this->unsat) { return; }` *)
    unfold kernel_rawR, coreR.
    iDestruct "Hraw1" as "(Hst & (Hm & Hu & Hc_r1) & Hheur & Hdb & Hwatch & Hocc & Hext)".
    iStep (wp_block_if_then_r tu _ _ _ _ _ kd1.(kd_core).(kc_unsat)
              (this ,, _field (Field kernel_cls (field_name.Id "unsat")) |-> primR Tbool 1$m (Vbool kd1.(kd_core).(kc_unsat)) **
               this |-> structR kernel_cls 1$m))
      with "Hu Hst";
      [intros ?; apply (wp_op_field_bool_only _ _ kernel_cls "unsat"%pstring false); reflexivity |].
    iSplit; iIntros (Hu1) "[Hu Hst]".
    - iApply wp_block_return_void; [reflexivity|].
      iApply Kseq_elim_ret_void. iApply Kmeth_void_direct. iIntros (rp) "Hrp".
      unfold PostQ.
      iApply ("HQ" $! rp kd1 with "[%] [Hst Hm Hu Hc_r1 Hheur Hdb Hwatch Hocc Hext] Hrp").
      + unfold PostP; rewrite Hh1; refine (conj Hmv1 (conj eq_refl eq_refl)).
      + unfold kernel_stateR, kernel_rawR, coreR; iFrame; iPureIntro; exact Hinv1.
    - destruct (Hnu_si1 Hu1) as [[Hlvl1 _] _].
      (* 3. `int need_ext = num_ext + 4; int need_elits = num_ext_lits + 8;` *)
      pose proof (kinv_ext F_orig kd1 Hinv1) as Hewf1.
      pose proof (ewf_cnt_bnd  _ _ Hewf1) as Hne1_b.
      pose proof (ewf_ecap_bnd _ _ Hewf1) as Hec1_b.
      pose proof (ewf_lcnt_bnd _ _ Hewf1) as Hnel1_b.
      pose proof (ewf_lcap_bnd _ _ Hewf1) as Helc1_b.
      set (e1 := kd1.(kd_ext)) in *.
      unfold extR.
      iDestruct "Hext" as "(Hne & Hec & Hnel & Helc & Hext_rest)".
      iStep (wp_decl_int_op_field_const tu _ "need_ext"%pstring kernel_cls "num_ext"%pstring Badd _ _
                this 1 1 e1.(ke_num_ext) 4 (e1.(ke_num_ext) + 4))
        with "Hne Hst";
        [reflexivity |
         unfold int_bound, MAX_ARENA_CAP in *; lia |
         unfold int_bound; lia |
         unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
      iIntros (ne_p) "Hne Hst Hneed_e".
      iStep (wp_decl_int_op_field_const tu _ "need_elits"%pstring kernel_cls "num_ext_lits"%pstring Badd _ _
                this 1 1 e1.(ke_num_ext_lits) 8 (e1.(ke_num_ext_lits) + 8))
        with "Hnel Hst";
        [reflexivity |
         unfold int_bound, MAX_ARENA_CAP in *; lia |
         unfold int_bound; lia |
         unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
      iIntros (nel_p) "Hnel Hst Hneed_el".
      (* 4. `if (need_ext > ext_cap) return; if (need_elits > ext_lits_cap) return;` *)
      iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (e1.(ke_num_ext) + 4 > e1.(ke_ext_cap)))
                (ne_p |-> primR Tint 1$m (Vint (e1.(ke_num_ext) + 4)) **
                 this ,, _field (Field kernel_cls (field_name.Id "ext_cap")) |-> primR Tint 1$m (Vint e1.(ke_ext_cap)) **
                 this |-> structR kernel_cls 1$m))
        with "Hneed_e Hec Hst";
        [intros ?; apply wp_cmp_local_field;
           [reflexivity | reflexivity |
            unfold int_bound, MAX_ARENA_CAP in *; lia |
            unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity] |].
      iSplit; iIntros (Hgt_e) "(Hneed_e & Hec & Hst)".
      + iApply wp_block_return_void; [reflexivity|].
        iApply Kseq_elim_ret_void.
        iApply (Kdel_int_elim nel_p (e1.(ke_num_ext_lits) + 8)); [done|]. iFrame "Hneed_el".
        iApply (Kdel_int_elim ne_p (e1.(ke_num_ext) + 4)); [done|]. iFrame "Hneed_e".
        iApply Kmeth_void_direct. iIntros (rp) "Hrp".
        unfold PostQ.
        iApply ("HQ" $! rp kd1 with "[%] [Hst Hm Hu Hc_r1 Hheur Hdb Hwatch Hocc Hne Hec Hnel Helc Hext_rest] Hrp").
        * unfold PostP; rewrite Hh1; refine (conj Hmv1 (conj eq_refl eq_refl)).
        * unfold kernel_stateR, kernel_rawR, coreR, extR; iFrame; iPureIntro; exact Hinv1.
      + iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (e1.(ke_num_ext_lits) + 8 > e1.(ke_ext_lits_cap)))
                  (nel_p |-> primR Tint 1$m (Vint (e1.(ke_num_ext_lits) + 8)) **
                   this ,, _field (Field kernel_cls (field_name.Id "ext_lits_cap")) |-> primR Tint 1$m (Vint e1.(ke_ext_lits_cap)) **
                   this |-> structR kernel_cls 1$m))
          with "Hneed_el Helc Hst";
          [intros ?; apply wp_cmp_local_field;
             [reflexivity | reflexivity |
              unfold int_bound, MAX_ARENA_CAP in *; lia |
              unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity] |].
        iSplit; iIntros (Hgt_el) "(Hneed_el & Helc & Hst)".
        * iApply wp_block_return_void; [reflexivity|].
          iApply Kseq_elim_ret_void.
          iApply (Kdel_int_elim nel_p (e1.(ke_num_ext_lits) + 8)); [done|]. iFrame "Hneed_el".
          iApply (Kdel_int_elim ne_p (e1.(ke_num_ext) + 4)); [done|]. iFrame "Hneed_e".
          iApply Kmeth_void_direct. iIntros (rp) "Hrp".
          unfold PostQ.
          iApply ("HQ" $! rp kd1 with "[%] [Hst Hm Hu Hc_r1 Hheur Hdb Hwatch Hocc Hne Hec Hnel Helc Hext_rest] Hrp").
          -- unfold PostP; rewrite Hh1; refine (conj Hmv1 (conj eq_refl eq_refl)).
          -- unfold kernel_stateR, kernel_rawR, coreR, extR; iFrame; iPureIntro; exact Hinv1.
        * (* 5. `this->build_irred_occ(); int v = 1; while (v <= this->max_var) { ... }` *)
          iAssert (kernel_stateR this 1 F_orig kd1)
            with "[Hst Hm Hu Hc_r1 Hheur Hdb Hwatch Hocc Hne Hec Hnel Helc Hext_rest]" as "Hst1".
          { unfold kernel_stateR, kernel_rawR, coreR, extR; iFrame; iPureIntro; exact Hinv1. }
          iStep (ib_wp_build_occ_stateR _ _ _ this F_orig kd1) with "Hst1"; [reflexivity|].
          iIntros (o2 [Haowf2 _]) "Hst2".
          set (kd2 := {| kd_core := kd1.(kd_core); kd_heur := kd1.(kd_heur); kd_db := kd1.(kd_db);
                         kd_watch := kd1.(kd_watch); kd_occ := o2; kd_ext := kd1.(kd_ext) |}).
          iApply (wp_decl_int_const tu); [exact int_bound_1|]. iIntros (v_p) "Hv".
          set (I_v := fun (rem_v : nat) =>
            (Exists (kd_v : KernelData) (v : Z),
               [| v = N + 1 - Z.of_nat rem_v /\ 1 <= v <= N + 1 /\
                  KernelInv F_orig kd_v /\
                  kd_v.(kd_core).(kc_max_var) = N /\
                  kd_v.(kd_core).(kc_unsat)   = false /\
                  kd_v.(kd_core).(kc_level)   = 0 /\
                  kd_v.(kd_heur).(kh_restarts_rem) = kd0.(kd_heur).(kh_restarts_rem) /\
                  kd_v.(kd_heur).(kh_conflicts)    = kd0.(kd_heur).(kh_conflicts) /\
                  OccActiveWF N kd_v.(kd_db).(kdb_num_clauses) kd_v.(kd_occ) |] **
               v_p   |-> primR Tint 1$m (Vint v) **
               nel_p |-> primR Tint 1$m (Vint (e1.(ke_num_ext_lits) + 8)) **
               ne_p  |-> primR Tint 1$m (Vint (e1.(ke_num_ext) + 4)) **
               kernel_rawR this 1 kd_v **
               PostQ)%I).
          iDestruct "Hst2" as "[Hraw2 %Hinv2]".
          iApply (wp_block_while_fuel tu _ _ _ _ _ I_v (Z.to_nat N)
                    with "[Hv Hneed_el Hneed_e Hraw2 HQ]").
          -- (* Base `v = N + 1`: *)
             unfold I_v.
             iDestruct 1 as (kd_v v (Hv_eq & Hv_bnd & Hinv_v & Hmv_v & Hnu_v & _ & Hrrem_v & Hconf_v & _))
               "(Hv & Hneed_el & Hneed_e & Hraw_v & HQ)".
             replace v with (N + 1) in * by lia; clear v Hv_eq Hv_bnd.
             unfold kernel_rawR, coreR.
             iDestruct "Hraw_v" as "(Hst & (Hm & Hc_rv) & Hk_rv)".
             iEval (rewrite Hmv_v) in "Hm".
             iStep (wp_cmp_local_field tu _ Ble "v"%pstring kernel_cls "max_var"%pstring
                       v_p this 1 1 1 (N + 1) N false) with "Hv Hm Hst";
               [reflexivity | reflexivity |
                unfold int_bound, MAX_KERNEL_VARS in *; lia |
                unfold int_bound, MAX_KERNEL_VARS in *; lia |
                unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
             iIntros (ft_v Hft_v) "(Hv & Hm & Hst)". iSplitR; [done|].
             iApply wp_block_nil.
             iApply (Kdel_int_elim v_p (N + 1)); [done|]. iFrame "Hv".
             iApply (Kdel_int_elim nel_p (e1.(ke_num_ext_lits) + 8)); [done|]. iFrame "Hneed_el".
             iApply (Kdel_int_elim ne_p (e1.(ke_num_ext) + 4)); [done|]. iFrame "Hneed_e".
             iApply Kmeth_void_direct. iIntros (rp) "Hrp".
             iEval (rewrite -Hmv_v) in "Hm".
             unfold PostQ.
             iApply ("HQ" $! rp kd_v with "[%] [Hst Hm Hc_rv Hk_rv] Hrp").
             ++ unfold PostP; refine (conj Hmv_v (conj Hrrem_v Hconf_v)).
             ++ unfold kernel_stateR, kernel_rawR, coreR; iFrame; iPureIntro; exact Hinv_v.
          -- (* Step `1 <= v <= N`: *)
             intros rem_v'. unfold I_v.
             iDestruct 1 as (kd_v v (Hv_eq & Hv_bnd & Hinv_v & Hmv_v & Hnu_v & Hlvl_v & Hrrem_v & Hconf_v & Haowf_v))
               "(Hv & Hneed_el & Hneed_e & Hraw_v & HQ)".
             assert (Hv_rng : 1 <= v <= N) by lia.
             set (c_v  := kd_v.(kd_core)) in *.
             set (db_v := kd_v.(kd_db))   in *.
             set (o_v  := kd_v.(kd_occ))  in *.
             set (e_v  := kd_v.(kd_ext))  in *.
             assert (db_v.(kdb_num_clauses) = kd_v.(kd_db).(kdb_num_clauses) /\ db_v.(kdb_clause_cap) = kd_v.(kd_db).(kdb_clause_cap) /\ db_v.(kdb_lits_cap) = kd_v.(kd_db).(kdb_lits_cap) /\ c_v.(kc_max_var) = kd_v.(kd_core).(kc_max_var) /\ o_v.(ko_num_occ) = kd_v.(kd_occ).(ko_num_occ) /\ e_v.(ke_num_ext) = kd_v.(kd_ext).(ke_num_ext) /\ e_v.(ke_ext_cap) = kd_v.(kd_ext).(ke_ext_cap) /\ e_v.(ke_num_ext_lits) = kd_v.(kd_ext).(ke_num_ext_lits) /\ e_v.(ke_ext_lits_cap) = kd_v.(kd_ext).(ke_ext_lits_cap)) by (repeat split).
             set (NC_v := db_v.(kdb_num_clauses)) in *.
             pose proof (kinv_core F_orig kd_v Hinv_v) as Hcwf_v; fold c_v db_v NC_v in Hcwf_v.
             pose proof (kinv_db   F_orig kd_v Hinv_v) as Hdbwf_v; rewrite Hmv_v in Hdbwf_v; fold c_v db_v in Hdbwf_v.
             pose proof (kinv_occ  F_orig kd_v Hinv_v) as Howf_v; rewrite Hmv_v in Howf_v; fold db_v o_v in Howf_v.
             pose proof (kinv_ext  F_orig kd_v Hinv_v) as Hewf_v; rewrite Hmv_v in Hewf_v; fold e_v in Hewf_v.
             assert (Hvv : CdclModel.valid_lit_n N v) by (unfold CdclModel.valid_lit_n; lia).
             pose proof (CdclModel.valid_lit_n_neg N v Hvv) as Hvnv.
             assert (Hib_v  : int_bound v)    by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
             assert (Hib_nv : int_bound (-v)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
             unfold kernel_rawR, coreR, int_arrR.
             iDestruct "Hraw_v" as "(Hst & (Hm & Hu & Hl & Hts & Hp & Helim & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl) & Hheur & Hdb & Hwatch & Hocc & Hext)".
             iEval (rewrite Hmv_v) in "Hm".
             iStep (wp_cmp_local_field tu _ Ble "v"%pstring kernel_cls "max_var"%pstring
                       v_p this 1 1 1 v N true) with "Hv Hm Hst";
               [reflexivity | reflexivity | exact Hib_v |
                unfold int_bound, MAX_KERNEL_VARS in *; lia |
                unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
             iIntros (ft_v Hft_v) "(Hv & Hm & Hst)". iExists true. iSplitR; [done|].
             iEval (rewrite -Hmv_v) in "Hm".
             (* `int el = var_elim_buf[v]; int vv = val(v);` *)
             set (el := z_nth c_v.(l_velim) v 0).
             assert (Hlk_el : c_v.(l_velim) !! Z.to_nat v = Some el)
               by (apply lookup_lt_z_nth; pose proof (cwf_len_velim _ _ Hcwf_v); lia).
             assert (Hib_el : int_bound el)
               by (destruct (Forall_z_nth _ _ v 0 (cwf_ib_velim _ _ Hcwf_v) ltac:(pose proof (cwf_len_velim _ _ Hcwf_v); lia)) as [H_el | H_el]; unfold el, int_bound; lia).
             iStep (wp_decl_int_arr tu _ "el"%pstring kernel_cls "var_elim_buf"%pstring "v"%pstring false)
               with "Hpe Hvelim Hv Hst";
               [discriminate | reflexivity | reflexivity | lia | exact Hlk_el |].
             iIntros (el_p) "Hpe Hvelim Hv Hst Hel".
             iAssert (coreR this 1 c_v)
               with "[Hm Hu Hl Hts Hp Helim Hpv Hpl Hpt Hpr Hpp Hpe Hptr Hpc Hvals Hvlevel Hvtrail Hvreason Hvphase Hvelim Htrail Hctrl]"
               as "Hcore".
             { unfold coreR, int_arrR; iFrame. }
             set (vv := assign_of_core c_v v).
             pose proof (proj1 (cwf_vals_sym _ _ Hcwf_v v ltac:(rewrite Hmv_v; exact Hvv))) as Hvv_tri;
               fold vv in Hvv_tri.
             assert (Hib_vv : int_bound vv)
               by (destruct Hvv_tri as [-> | [-> | ->]]; unfold int_bound; lia).
             iStep (wp_decl_mcall1_local _ "vv"%pstring "v"%pstring fn_val m_val _ _
                       this v_p 1 1 v vv (coreR this 1 c_v)
                       (this |-> structR kernel_cls 1$m ** coreR this 1 c_v))
               with "Hst Hv Hcore";
               [discriminate | reflexivity | reflexivity | exact m_val_in_tu | reflexivity | done | |].
             ++ intros p1 Qm. iIntros "(Hst & Hp1 & Hcore & HQm)".
                iApply (wp_m_val this p1 1 1 1 NC_v v c_v with "[$Hst $Hcore $Hp1 HQm]");
                  [exact Hcwf_v | rewrite Hmv_v; exact Hvv |].
                iIntros (rp) "Hst Hcore Hp1 Hrp". iApply ("HQm" with "Hp1 [$Hst $Hcore] Hrp").
             ++ iIntros (vv_p) "[Hst Hcore] Hv Hvv".
                (* Shared step-end helper advancing `v = v + 1` into `I_v rem_v'`: *)
                match goal with |- _ (wp_block _ ?rho_ev (_ :: ?ss_ev) ?K_ev) => set (ρ_ev0 := rho_ev); set (ss_ev0 := ss_ev); set (K_ev0 := K_ev) end.
                assert (Hnext_v : forall (kd_n : KernelData),
                  KernelInv F_orig kd_n ->
                  kd_n.(kd_core).(kc_max_var) = N ->
                  kd_n.(kd_core).(kc_unsat)   = false ->
                  kd_n.(kd_core).(kc_level)   = 0 ->
                  kd_n.(kd_heur).(kh_restarts_rem) = kd0.(kd_heur).(kh_restarts_rem) ->
                  kd_n.(kd_heur).(kh_conflicts)    = kd0.(kd_heur).(kh_conflicts) ->
                  OccActiveWF N kd_n.(kd_db).(kdb_num_clauses) kd_n.(kd_occ) ->
                  vv_p  |-> primR Tint 1$m (Vint vv) **
                  el_p  |-> primR Tint 1$m (Vint el) **
                  v_p   |-> primR Tint 1$m (Vint v) **
                  nel_p |-> primR Tint 1$m (Vint (e1.(ke_num_ext_lits) + 8)) **
                  ne_p  |-> primR Tint 1$m (Vint (e1.(ke_num_ext) + 4)) **
                  kernel_rawR this 1 kd_n ** PostQ
                  |-- wp_block tu ρ_ev0 ss_ev0 K_ev0).
                { unfold ρ_ev0, ss_ev0, K_ev0.
                  intros kd_n Hinv_n Hmv_n Hnu_n Hlvl_n Hrrem_n Hconf_n Haowf_n.
                  iIntros "(Hvv & Hel & Hv & Hneed_el & Hneed_e & Hraw_n & HQ)".
                  iStep (wp_stmt_op_local_const tu _ "v"%pstring Badd [] _ v_p v 1 (v + 1)) with "Hv";
                    [exact cadical_tu_cpp17 | reflexivity | exact Hib_v | exact int_bound_1 |
                     unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
                  iIntros "Hv". iApply wp_block_nil.
                  iApply (Kdel_int_elim vv_p vv); [done|]. iFrame "Hvv".
                  iApply (Kdel_int_elim el_p el); [done|]. iFrame "Hel".
                  iApply Kloop_elim_normal. iNext.
                  unfold I_v; iExists kd_n, (v + 1); iFrame; iPureIntro.
                  refine (conj ltac:(lia) (conj ltac:(lia) (conj Hinv_n (conj Hmv_n
                           (conj Hnu_n (conj Hlvl_n (conj Hrrem_n (conj Hconf_n Haowf_n)))))))). }
                (* `if (el == 0)` *)
                iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (el = 0))
                          (el_p |-> primR Tint 1$m (Vint el))) with "Hel";
                  [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_el | exact int_bound_0 | reflexivity] |].
                iSplit; iIntros (Hel_0) "Hel";
                  [|iApply (Hnext_v kd_v Hinv_v Hmv_v Hnu_v Hlvl_v Hrrem_v Hconf_v Haowf_v);
                    unfold kernel_rawR; iFrame].
                apply bool_decide_eq_true_1 in Hel_0.
                assert (Helim_v0 : elim_of_core c_v v = false).
                { unfold elim_of_core; rewrite Hmv_v.
                  replace ((1 <=? v) && (v <=? N)) with true by lia.
                  fold el; rewrite Hel_0; reflexivity. }
                (* `if (vv == 0)` *)
                iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (vv = 0))
                          (vv_p |-> primR Tint 1$m (Vint vv))) with "Hvv";
                  [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_vv | exact int_bound_0 | reflexivity] |].
                iSplit; iIntros (Hvv_0) "Hvv";
                  [|iApply wp_block_nil; iApply Kseq_elim_normal;
                    iApply (Hnext_v kd_v Hinv_v Hmv_v Hnu_v Hlvl_v Hrrem_v Hconf_v Haowf_v);
                    unfold kernel_rawR; iFrame].
                apply bool_decide_eq_true_1 in Hvv_0.
                assert (Ha_v0 : assign_of_core c_v v = 0) by exact Hvv_0.
                (* `int can_ext = num_ext + 2; int can_elits = num_ext_lits + 4;` *)
                pose proof (ewf_cnt_bnd  _ _ Hewf_v) as Hne_vb.
                pose proof (ewf_ecap_bnd _ _ Hewf_v) as Hec_vb.
                pose proof (ewf_lcnt_bnd _ _ Hewf_v) as Hnel_vb.
                pose proof (ewf_lcap_bnd _ _ Hewf_v) as Helc_vb.
                unfold extR.
                iDestruct "Hext" as "(Hne_v & Hec_v & Hnel_v & Helc_v & Hext_rv)".
                iStep (wp_decl_int_op_field_const tu _ "can_ext"%pstring kernel_cls "num_ext"%pstring Badd _ _
                          this 1 1 e_v.(ke_num_ext) 2 (e_v.(ke_num_ext) + 2))
                  with "Hne_v Hst";
                  [reflexivity |
                   unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_2 |
                   unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
                iIntros (ce_p) "Hne_v Hst Hce".
                iStep (wp_decl_int_op_field_const tu _ "can_elits"%pstring kernel_cls "num_ext_lits"%pstring Badd _ _
                          this 1 1 e_v.(ke_num_ext_lits) 4 (e_v.(ke_num_ext_lits) + 4))
                  with "Hnel_v Hst";
                  [reflexivity |
                   unfold int_bound, MAX_ARENA_CAP in *; lia |
                   unfold int_bound; lia |
                   unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
                iIntros (cel_p) "Hnel_v Hst Hcel".
                (* `if (can_ext <= ext_cap)` *)
                iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (e_v.(ke_num_ext) + 2 <= e_v.(ke_ext_cap)))
                          (ce_p |-> primR Tint 1$m (Vint (e_v.(ke_num_ext) + 2)) **
                           this ,, _field (Field kernel_cls (field_name.Id "ext_cap")) |-> primR Tint 1$m (Vint e_v.(ke_ext_cap)) **
                           this |-> structR kernel_cls 1$m))
                  with "Hce Hec_v Hst";
                  [intros ?; apply wp_cmp_local_field;
                     [reflexivity | reflexivity |
                      unfold int_bound, MAX_ARENA_CAP in *; lia |
                      unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity] |].
                iSplit; iIntros (Hle_ce) "(Hce & Hec_v & Hst)".
                ** apply bool_decide_eq_true_1 in Hle_ce.
                   (* `if (can_elits <= ext_lits_cap)` *)
                   iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (e_v.(ke_num_ext_lits) + 4 <= e_v.(ke_ext_lits_cap)))
                             (cel_p |-> primR Tint 1$m (Vint (e_v.(ke_num_ext_lits) + 4)) **
                              this ,, _field (Field kernel_cls (field_name.Id "ext_lits_cap")) |-> primR Tint 1$m (Vint e_v.(ke_ext_lits_cap)) **
                              this |-> structR kernel_cls 1$m))
                     with "Hcel Helc_v Hst";
                     [intros ?; apply wp_cmp_local_field;
                        [reflexivity | reflexivity |
                         unfold int_bound, MAX_ARENA_CAP in *; lia |
                         unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity] |].
                   iSplit; iIntros (Hle_cel) "(Hcel & Helc_v & Hst)".
                   --- apply bool_decide_eq_true_1 in Hle_cel.
                       iAssert (extR this 1 e_v) with "[Hne_v Hec_v Hnel_v Helc_v Hext_rv]" as "Hext".
                       { unfold extR; iFrame. }
                       (* `int found_repr = 0; int neg_v_slot = lit_index(-v); int oid1 = occ_head[neg_v_slot]; int g1 = num_occ;` *)
                       iApply (wp_decl_int_const tu); [exact int_bound_0|]. iIntros (fr_p) "Hfr".
                       set (nvs := CdclModel.model_lit_index (-v)).
                       pose proof (CdclModel.model_lit_index_bounds N (-v) Hvnv) as Hnvs_b; fold nvs in Hnvs_b.
                       iStep (wp_decl_mcall1_neg_local _ "neg_v_slot"%pstring "v"%pstring fn_lit_index m_lit_index _ _
                                 this v_p 1 1 v nvs emp (this |-> structR kernel_cls 1$m))
                         with "Hst Hv";
                         [discriminate | reflexivity | reflexivity | exact Hib_v | exact Hib_nv |
                          exact m_lit_index_in_tu | reflexivity | done | |].
                       +++ intros p1 Qm. iIntros "(Hst & Hp1 & _ & HQm)".
                           iApply (wp_m_lit_index this p1 1 (-v) with "[$Hp1 Hst HQm]");
                             [unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia|].
                           iIntros (rp) "Hp1 Hrp". iApply ("HQm" with "Hp1 Hst Hrp").
                       +++ iSplitR; [done|]. iIntros (nvs_p) "Hst Hv Hnvs".
                           pose proof (owf_cnt_bnd  _ _ _ _ Howf_v) as Hno_vb.
                           pose proof (owf_len_head _ _ _ _ Howf_v) as Hloh_v.
                           pose proof (owf_len_cid  _ _ _ _ Howf_v) as Hloc_v.
                           pose proof (owf_len_next _ _ _ _ Howf_v) as Hlon_v.
                           pose proof (dbwf_lcap_bnd _ _ _ Hdbwf_v) as Hlcap_vb.
                           pose proof (dbwf_ccap_bnd _ _ _ Hdbwf_v) as Hccap_vb.
                           pose proof (dbwf_cnt_bnd  _ _ _ Hdbwf_v) as Hnc_vb.
                           set (NO_v := o_v.(ko_num_occ)) in *.
                           set (oid1_0 := z_nth o_v.(l_ohead) nvs (-1)).
                           pose proof (oawf_head_rng _ _ _ Haowf_v nvs Hnvs_b) as Hoid1_0b; fold NO_v oid1_0 in Hoid1_0b.
                           assert (Hlk_oh_nvs : o_v.(l_ohead) !! Z.to_nat nvs = Some oid1_0)
                             by (apply lookup_lt_z_nth; lia).
                           unfold occR, dbR, int_arrR.
                           iDestruct "Hocc" as "(Hno & Hpoh & Hpoc & Hpon & Hppb & Hpnb & Hloh & Hloc & Hlon & Hlpb & Hlnb)".
                           iDestruct "Hdb" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
                           iStep (wp_decl_int_arr tu _ "oid1"%pstring kernel_cls "occ_head"%pstring "neg_v_slot"%pstring false)
                             with "Hpoh Hloh Hnvs Hst";
                             [discriminate | reflexivity | reflexivity | lia | exact Hlk_oh_nvs |].
                           iIntros (oid1_p) "Hpoh Hloh Hnvs Hst Hoid1".
                           iStep (wp_decl_int_field tu _ "g1"%pstring kernel_cls "num_occ"%pstring _ _
                                     this 1 1 NO_v) with "Hno Hst"; [reflexivity|].
                           iIntros (g1_p) "Hno Hst Hg1".
                           (* Predicate for a valid equivalence representative `fr`: *)
                           set (ValidRepr := fun (fr : Z) =>
                             fr <> 0 ->
                             CdclModel.valid_lit_n N fr /\
                             SatModel.lit_var fr <> v /\
                             elim_of_core c_v (SatModel.lit_var fr) = false /\
                             SatModel.entails (F_irred_of kd_v) [v; -fr] /\
                             SatModel.entails (F_irred_of kd_v) [-v; fr]).
                           set (OutF_o1 :=
                             (nvs_p |-> primR Tint 1$m (Vint nvs) **
                              cel_p |-> primR Tint 1$m (Vint (e_v.(ke_num_ext_lits) + 4)) **
                              ce_p  |-> primR Tint 1$m (Vint (e_v.(ke_num_ext) + 2)) **
                              vv_p  |-> primR Tint 1$m (Vint vv) **
                              el_p  |-> primR Tint 1$m (Vint el) **
                              nel_p |-> primR Tint 1$m (Vint (e1.(ke_num_ext_lits) + 8)) **
                              ne_p  |-> primR Tint 1$m (Vint (e1.(ke_num_ext) + 4)) **
                              heurR this 1 kd_v.(kd_heur) **
                              watchR this 1 kd_v.(kd_watch) ** extR this 1 e_v **
                              this ,, _field (Field kernel_cls (field_name.Id "num_clauses")) |-> primR Tint 1$m (Vint NC_v) **
                              this ,, _field (Field kernel_cls (field_name.Id "clause_cap"))  |-> primR Tint 1$m (Vint db_v.(kdb_clause_cap)) **
                              this ,, _field (Field kernel_cls (field_name.Id "num_lits"))    |-> primR Tint 1$m (Vint db_v.(kdb_num_lits)) **
                              this ,, _field (Field kernel_cls (field_name.Id "lits_cap"))    |-> primR Tint 1$m (Vint db_v.(kdb_lits_cap)) **
                              this ,, _field (Field kernel_cls (field_name.Id "cl_red"))      |-> primR (Tptr Tint) 1$m (Vptr db_v.(p_cl_red)) **
                              this ,, _field (Field kernel_cls (field_name.Id "cl_glue"))     |-> primR (Tptr Tint) 1$m (Vptr db_v.(p_cl_glue)) **
                              this ,, _field (Field kernel_cls (field_name.Id "cl_pos"))      |-> primR (Tptr Tint) 1$m (Vptr db_v.(p_cl_pos)) **
                              this ,, _field (Field kernel_cls (field_name.Id "remap_buf"))   |-> primR (Tptr Tint) 1$m (Vptr db_v.(p_remap)) **
                              db_v.(p_cl_red)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_v.(l_cl_red) **
                              db_v.(p_cl_glue) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_v.(l_cl_glue) **
                              db_v.(p_cl_pos)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_v.(l_cl_pos) **
                              db_v.(p_remap)   |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_v.(l_remap) **
                              this ,, _field (Field kernel_cls (field_name.Id "pos_buf"))     |-> primR (Tptr Tint) 1$m (Vptr o_v.(p_pbuf)) **
                              this ,, _field (Field kernel_cls (field_name.Id "neg_buf"))     |-> primR (Tptr Tint) 1$m (Vptr o_v.(p_nbuf)) **
                              o_v.(p_pbuf) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) o_v.(l_pbuf) **
                              o_v.(p_nbuf) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) o_v.(l_nbuf) **
                              PostQ)%I).
                           set (I_o1 := fun (rf1 : nat) =>
                             (Exists (oid1 g1 fr1 : Z),
                                [| -1 <= oid1 < NO_v /\ 0 <= g1 <= NO_v /\
                                   int_bound fr1 /\ ValidRepr fr1 /\
                                   (rf1 = 0%nat -> oid1 < 0) /\
                                   (g1 < Z.of_nat rf1 \/ oid1 < 0) |] **
                                oid1_p |-> primR Tint 1$m (Vint oid1) **
                                g1_p   |-> primR Tint 1$m (Vint g1) **
                                fr_p   |-> primR Tint 1$m (Vint fr1) **
                                v_p    |-> primR Tint 1$m (Vint v) **
                                this   |-> structR kernel_cls 1$m **
                                coreR this 1 c_v **
                                this ,, _field (Field kernel_cls (field_name.Id "cl_off"))   |-> primR (Tptr Tint) 1$m (Vptr db_v.(p_cl_off)) **
                                this ,, _field (Field kernel_cls (field_name.Id "cl_len"))   |-> primR (Tptr Tint) 1$m (Vptr db_v.(p_cl_len)) **
                                this ,, _field (Field kernel_cls (field_name.Id "cl_garb"))  |-> primR (Tptr Tint) 1$m (Vptr db_v.(p_cl_garb)) **
                                this ,, _field (Field kernel_cls (field_name.Id "db_lits"))  |-> primR (Tptr Tint) 1$m (Vptr db_v.(p_db_lits)) **
                                db_v.(p_cl_off)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_v.(l_cl_off) **
                                db_v.(p_cl_len)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_v.(l_cl_len) **
                                db_v.(p_cl_garb) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_v.(l_cl_garb) **
                                db_v.(p_db_lits) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_v.(l_db_lits) **
                                this ,, _field (Field kernel_cls (field_name.Id "num_occ"))  |-> primR Tint 1$m (Vint NO_v) **
                                this ,, _field (Field kernel_cls (field_name.Id "occ_head")) |-> primR (Tptr Tint) 1$m (Vptr o_v.(p_ohead)) **
                                this ,, _field (Field kernel_cls (field_name.Id "occ_cid"))  |-> primR (Tptr Tint) 1$m (Vptr o_v.(p_ocid)) **
                                this ,, _field (Field kernel_cls (field_name.Id "occ_next")) |-> primR (Tptr Tint) 1$m (Vptr o_v.(p_onext)) **
                                o_v.(p_ohead) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) o_v.(l_ohead) **
                                o_v.(p_ocid)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) o_v.(l_ocid) **
                                o_v.(p_onext) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) o_v.(l_onext) **
                                OutF_o1)%I).
                           (* Continuation after `while (oid1 >= 0)`: `if (found_repr != 0) { substitute_equiv_var(v, found_repr); simplify_root_clauses(); if (unsat) return; build_irred_occ(); }` *)
                           match goal with |- _ (wp_block _ ?rho_af (_ :: ?ss_af) ?K_af) => set (ρ_af0 := rho_af); set (ss_af0 := ss_af); set (K_af0 := K_af) end.
                           assert (Hafter_oid1 : forall (oid1_f g1_f fr_f : Z),
                             -1 <= oid1_f < NO_v -> 0 <= g1_f <= NO_v ->
                             int_bound fr_f -> ValidRepr fr_f ->
                             oid1_p |-> primR Tint 1$m (Vint oid1_f) **
                             g1_p   |-> primR Tint 1$m (Vint g1_f) **
                             fr_p   |-> primR Tint 1$m (Vint fr_f) **
                             v_p    |-> primR Tint 1$m (Vint v) **
                             this   |-> structR kernel_cls 1$m **
                             coreR this 1 c_v **
                             this ,, _field (Field kernel_cls (field_name.Id "cl_off"))   |-> primR (Tptr Tint) 1$m (Vptr db_v.(p_cl_off)) **
                             this ,, _field (Field kernel_cls (field_name.Id "cl_len"))   |-> primR (Tptr Tint) 1$m (Vptr db_v.(p_cl_len)) **
                             this ,, _field (Field kernel_cls (field_name.Id "cl_garb"))  |-> primR (Tptr Tint) 1$m (Vptr db_v.(p_cl_garb)) **
                             this ,, _field (Field kernel_cls (field_name.Id "db_lits"))  |-> primR (Tptr Tint) 1$m (Vptr db_v.(p_db_lits)) **
                             db_v.(p_cl_off)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_v.(l_cl_off) **
                             db_v.(p_cl_len)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_v.(l_cl_len) **
                             db_v.(p_cl_garb) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_v.(l_cl_garb) **
                             db_v.(p_db_lits) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_v.(l_db_lits) **
                             this ,, _field (Field kernel_cls (field_name.Id "num_occ"))  |-> primR Tint 1$m (Vint NO_v) **
                             this ,, _field (Field kernel_cls (field_name.Id "occ_head")) |-> primR (Tptr Tint) 1$m (Vptr o_v.(p_ohead)) **
                             this ,, _field (Field kernel_cls (field_name.Id "occ_cid"))  |-> primR (Tptr Tint) 1$m (Vptr o_v.(p_ocid)) **
                             this ,, _field (Field kernel_cls (field_name.Id "occ_next")) |-> primR (Tptr Tint) 1$m (Vptr o_v.(p_onext)) **
                             o_v.(p_ohead) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) o_v.(l_ohead) **
                             o_v.(p_ocid)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) o_v.(l_ocid) **
                             o_v.(p_onext) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) o_v.(l_onext) **
                             OutF_o1
                             |-- wp_block tu ρ_af0 ss_af0 K_af0).
                           { unfold ρ_af0, ss_af0, K_af0, OutF_o1.
                             intros oid1_f g1_f fr_f Hoid1_fb Hg1_fb Hib_fr Hvr_f.
                             iIntros "(Hoid1 & Hg1 & Hfr & Hv & Hst & Hcore & Hpoff & Hplen & Hpgarb & Hplits & Hloff & Hllen & Hlgarb & Hllits & Hno & Hpoh & Hpoc & Hpon & Hloh & Hloc & Hlon & Hnvs & Hcel & Hce & Hvv & Hel & Hneed_el & Hneed_e & Hheur & Hwatch & Hext & Hnc & Hcc & Hnl & Hlc & Hpred & Hpglue & Hppos & Hprem & Hlred & Hlglue & Hlpos & Hlrem & Hppb & Hpnb & Hlpb & Hlnb & HQ)".
                             iAssert (dbR this 1 db_v)
                               with "[Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits]" as "Hdb".
                             { unfold dbR, int_arrR; iFrame. }
                             iAssert (occR this 1 o_v)
                               with "[Hno Hpoh Hpoc Hpon Hppb Hpnb Hloh Hloc Hlon Hlpb Hlnb]" as "Hocc".
                             { unfold occR, int_arrR; iFrame. }
                             iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (fr_f <> 0))
                                       (fr_p |-> primR Tint 1$m (Vint fr_f))) with "Hfr";
                               [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_fr | exact int_bound_0 | reflexivity] |].
                             iSplit; iIntros (Hfr_nz) "Hfr".
                             - apply bool_decide_eq_true_1 in Hfr_nz.
                               destruct (Hvr_f Hfr_nz) as (Hv_fr & Hvar_ne & Hel_fr & Hent1 & Hent2).
                               iStep (wp_expr_mcall2_locals _ "v"%pstring "found_repr"%pstring fn_substitute_equiv_var m_substitute_equiv_var _ _
                                         this v_p fr_p 1 1 1 v fr_f
                                         (coreR this 1 c_v ** heurR this 1 kd_v.(kd_heur) ** dbR this 1 db_v **
                                          watchR this 1 kd_v.(kd_watch) ** occR this 1 o_v ** extR this 1 e_v)
                                         (Exists kd_sub : KernelData,
                                            [| kd_sub.(kd_core).(kc_max_var)      = N /\
                                               kd_sub.(kd_core).(kc_unsat)        = false /\
                                               kd_sub.(kd_core).(kc_level)        = 0 /\
                                               kd_sub.(kd_heur).(kh_restarts_rem) = kd_v.(kd_heur).(kh_restarts_rem) /\
                                               kd_sub.(kd_heur).(kh_conflicts)    = kd_v.(kd_heur).(kh_conflicts) |] **
                                            kernel_stateR this 1 F_orig kd_sub))
                                 with "Hst Hv Hfr Hcore Hheur Hdb Hwatch Hocc Hext";
                                 [reflexivity | reflexivity | reflexivity | exact m_substitute_equiv_var_in_tu | reflexivity | done | |].
                               + intros pa1 pa2 Qm. iIntros "(Hst & Hpa1 & Hpa2 & (Hcore & Hheur & Hdb & Hwatch & Hocc & Hext) & HQm)".
                                 iApply (wp_m_substitute_equiv_var this pa1 pa2 1 1 F_orig kd_v v fr_f Qm
                                           Hnu_v Hlvl_v ltac:(rewrite Hmv_v; exact Hv_rng) Helim_v0 Ha_v0
                                           ltac:(rewrite Hmv_v; exact Hv_fr) Hvar_ne Hel_fr Hle_ce Hle_cel Hent1 Hent2
                                           with "[Hst Hcore Hheur Hdb Hwatch Hocc Hext $Hpa1 $Hpa2 HQm]").
                                 iSplitL "Hst Hcore Hheur Hdb Hwatch Hocc Hext".
                                 * unfold kernel_stateR, kernel_rawR; iFrame; iPureIntro; exact Hinv_v.
                                 * iIntros (rp kd_s (Hmv_s & Hnu_s & Hlvl_s & Hrrem_s & Hconf_s & _)) "Hst_s Hpa1 Hpa2 Hrp".
                                   rewrite Hmv_v in Hmv_s.
                                   iApply ("HQm" with "Hpa1 Hpa2 [Hst_s] Hrp").
                                   iExists kd_s; iFrame "Hst_s"; iPureIntro; refine (conj Hmv_s (conj Hnu_s (conj Hlvl_s (conj Hrrem_s Hconf_s)))).
                               + iIntros "(%kd_sub & (%Hmv_s & %Hnu_s & %Hlvl_s & %Hrrem_s & %Hconf_s) & Hst_s) Hv Hfr".
                                 rewrite Hrrem_v in Hrrem_s; rewrite Hconf_v in Hconf_s.
                                 iStep (ib_wp_simplify_stateR _ _ _ this F_orig kd_sub) with "Hst_s"; [reflexivity|].
                                 iIntros (kd_si (Hmv_si & Hh_si & _ & _ & _ & _ & _ & Hnu_si)) "[Hraw_si %Hinv_si]".
                                 rewrite Hmv_s in Hmv_si.
                                 unfold kernel_rawR, coreR.
                                 iDestruct "Hraw_si" as "(Hst & (Hm & Hu & Hc_rsi) & Hk_rsi)".
                                 iStep (wp_block_if_then_r tu _ _ _ _ _ kd_si.(kd_core).(kc_unsat)
                                           (this ,, _field (Field kernel_cls (field_name.Id "unsat")) |-> primR Tbool 1$m (Vbool kd_si.(kd_core).(kc_unsat)) **
                                            this |-> structR kernel_cls 1$m))
                                   with "Hu Hst";
                                   [intros ?; apply (wp_op_field_bool_only _ _ kernel_cls "unsat"%pstring false); reflexivity |].
                                 iSplit; iIntros (Hu_si) "[Hu Hst]".
                                 * iApply wp_block_return_void; [reflexivity|].
                                   iApply Kseq_elim_ret_void. iApply Kseq_elim_ret_void.
                                   iApply (Kdel_int_elim g1_p g1_f); [done|]. iFrame "Hg1".
                                   iApply (Kdel_int_elim oid1_p oid1_f); [done|]. iFrame "Hoid1".
                                   iApply (Kdel_int_elim nvs_p nvs); [done|]. iFrame "Hnvs".
                                   iApply (Kdel_int_elim fr_p fr_f); [done|]. iFrame "Hfr".
                                   iApply Kseq_elim_ret_void. iApply Kseq_elim_ret_void.
                                   iApply (Kdel_int_elim cel_p (e_v.(ke_num_ext_lits) + 4)); [done|]. iFrame "Hcel".
                                   iApply (Kdel_int_elim ce_p (e_v.(ke_num_ext) + 2)); [done|]. iFrame "Hce".
                                   iApply Kseq_elim_ret_void. iApply Kseq_elim_ret_void. unfold K_ev0.
                                   iApply (Kdel_int_elim vv_p vv); [done|]. iFrame "Hvv".
                                   iApply (Kdel_int_elim el_p el); [done|]. iFrame "Hel".
                                   iApply Kloop_elim_ret_void. iApply Kseq_elim_ret_void.
                                   iApply (Kdel_int_elim v_p v); [done|]. iFrame "Hv".
                                   iApply (Kdel_int_elim nel_p (e1.(ke_num_ext_lits) + 8)); [done|]. iFrame "Hneed_el".
                                   iApply (Kdel_int_elim ne_p (e1.(ke_num_ext) + 4)); [done|]. iFrame "Hneed_e".
                                   iApply Kmeth_void_direct. iIntros (rp) "Hrp".
                                   unfold PostQ.
                                   iApply ("HQ" $! rp kd_si with "[%] [Hst Hm Hu Hc_rsi Hk_rsi] Hrp").
                                   -- unfold PostP; rewrite Hh_si; refine (conj Hmv_si (conj Hrrem_s Hconf_s)).
                                   -- unfold kernel_stateR, kernel_rawR, coreR; iFrame; iPureIntro; exact Hinv_si.
                                 * destruct (Hnu_si Hu_si) as [[Hlvl_si _] _].
                                   iAssert (kernel_stateR this 1 F_orig kd_si)
                                     with "[Hst Hm Hu Hc_rsi Hk_rsi]" as "Hst_si".
                                   { unfold kernel_stateR, kernel_rawR, coreR; iFrame; iPureIntro; exact Hinv_si. }
                                   iStep (ib_wp_build_occ_stateR _ [] _ this F_orig kd_si) with "Hst_si"; [reflexivity|].
                                   iIntros (o_si [Haowf_si _]) "[Hraw_fin %Hinv_fin]".
                                   rewrite Hmv_si in Haowf_si.
                                   iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                                   iApply (Kdel_int_elim g1_p g1_f); [done|]. iFrame "Hg1".
                                   iApply (Kdel_int_elim oid1_p oid1_f); [done|]. iFrame "Hoid1".
                                   iApply (Kdel_int_elim nvs_p nvs); [done|]. iFrame "Hnvs".
                                   iApply (Kdel_int_elim fr_p fr_f); [done|]. iFrame "Hfr".
                                   iApply Kseq_elim_normal. iApply wp_block_nil.
                                   iApply Kseq_elim_normal. iApply wp_block_nil.
                                   iApply (Kdel_int_elim cel_p (e_v.(ke_num_ext_lits) + 4)); [done|]. iFrame "Hcel".
                                   iApply (Kdel_int_elim ce_p (e_v.(ke_num_ext) + 2)); [done|]. iFrame "Hce".
                                   iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kseq_elim_normal.
                                   iApply (Hnext_v _ Hinv_fin Hmv_si Hu_si Hlvl_si
                                             ltac:(simpl; rewrite Hh_si; exact Hrrem_s)
                                             ltac:(simpl; rewrite Hh_si; exact Hconf_s)
                                             Haowf_si).
                                   iFrame.
                             - iApply wp_block_nil.
                               iApply (Kdel_int_elim g1_p g1_f); [done|]. iFrame "Hg1".
                               iApply (Kdel_int_elim oid1_p oid1_f); [done|]. iFrame "Hoid1".
                               iApply (Kdel_int_elim nvs_p nvs); [done|]. iFrame "Hnvs".
                               iApply (Kdel_int_elim fr_p fr_f); [done|]. iFrame "Hfr".
                               iApply Kseq_elim_normal. iApply wp_block_nil.
                               iApply Kseq_elim_normal. iApply wp_block_nil.
                               iApply (Kdel_int_elim cel_p (e_v.(ke_num_ext_lits) + 4)); [done|]. iFrame "Hcel".
                               iApply (Kdel_int_elim ce_p (e_v.(ke_num_ext) + 2)); [done|]. iFrame "Hce".
                               iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kseq_elim_normal.
                               iApply (Hnext_v kd_v Hinv_v Hmv_v Hnu_v Hlvl_v Hrrem_v Hconf_v Haowf_v).
                               unfold kernel_rawR; iFrame. }
                           (* Prove `while (oid1 >= 0)` via `wp_block_while_fuel` with fuel `S (Z.to_nat NO_v)`: *)
                           iApply (wp_block_while_fuel tu _ _ _ _ _ I_o1 (S (Z.to_nat NO_v))
                                     with "[Hoid1 Hg1 Hfr Hv Hst Hcore Hpoff Hplen Hpgarb Hplits Hloff Hllen Hlgarb Hllits Hno Hpoh Hpoc Hpon Hloh Hloc Hlon Hnvs Hcel Hce Hvv Hel Hneed_el Hneed_e Hheur Hwatch Hext Hnc Hcc Hnl Hlc Hpred Hpglue Hppos Hprem Hlred Hlglue Hlpos Hlrem Hppb Hpnb Hlpb Hlnb HQ]").
                           **** (* Base `rf1 = 0%nat`: *)
                                unfold I_o1.
                                iDestruct 1 as (oid1 g1 fr1 (Hoid1_b & Hg1_b & Hib_fr1 & Hvr1 & Hr0 & _))
                                  "(Hoid1 & Hg1 & Hfr & Hv & Hst & Hcore & Hpoff & Hplen & Hpgarb & Hplits & Hloff & Hllen & Hlgarb & Hllits & Hno & Hpoh & Hpoc & Hpon & Hloh & Hloc & Hlon & Hout1)".
                                pose proof (Hr0 eq_refl) as Hneg1.
                                iStep (wp_cmp_local_const tu _ Bge "oid1"%pstring oid1_p 1 oid1 0 false) with "Hoid1";
                                  [reflexivity | unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_0 |
                                   unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
                                iIntros (ft1 Hft1) "Hoid1". iSplitR; [done|].
                                iApply (Hafter_oid1 oid1 g1 fr1 Hoid1_b Hg1_b Hib_fr1 Hvr1); iFrame.
                           **** (* Step `rf1 = S rf1'`: *)
                                intros rf1'. unfold I_o1.
                                iDestruct 1 as (oid1 g1 fr1 (Hoid1_b & Hg1_b & Hib_fr1 & Hvr1 & _ & Hstep1))
                                  "(Hoid1 & Hg1 & Hfr & Hv & Hst & Hcore & Hpoff & Hplen & Hpgarb & Hplits & Hloff & Hllen & Hlgarb & Hllits & Hno & Hpoh & Hpoc & Hpon & Hloh & Hloc & Hlon & Hout1)".
                                iStep (wp_cmp_local_const tu _ Bge "oid1"%pstring oid1_p 1 oid1 0 (bool_decide (oid1 >= 0)))
                                  with "Hoid1";
                                  [reflexivity | unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_0 | reflexivity |].
                                iIntros (ft1 Hft1) "Hoid1".
                                destruct (bool_decide (oid1 >= 0)) eqn:Hge1.
                                ----- apply bool_decide_eq_true_1 in Hge1.
                                      iExists true. iSplitR; [done|].
                                      iStep (wp_block_if_seq_r tu _ _ _ _ _ _ (bool_decide (g1 <= 0))
                                                (g1_p |-> primR Tint 1$m (Vint g1))) with "Hg1";
                                        [intros ?; apply wp_cmp_local_const;
                                           [reflexivity | unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_0 | reflexivity] |].
                                      iSplit; iIntros (Hg1_le) "Hg1".
                                      +++++ apply bool_decide_eq_true_1 in Hg1_le.
                                            iStep (wp_stmt_set_local_neg_const _ "oid1"%pstring [] _ oid1_p oid1 1) with "Hoid1";
                                              [reflexivity | exact int_bound_1 | exact int_bound_m1 |].
                                            iIntros "Hoid1". iApply wp_block_nil. iApply Kseq_elim_normal.
                                            iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
                                            unfold I_o1; iExists (-1), g1, fr1; iFrame; iPureIntro.
                                            refine (conj ltac:(lia) (conj Hg1_b (conj Hib_fr1 (conj Hvr1 (conj (fun _ => ltac:(lia)) (or_intror ltac:(lia))))))).
                                      +++++ apply bool_decide_eq_false_1 in Hg1_le.
                                            assert (Hoid1_rng : 0 <= oid1 < NO_v) by lia.
                                            destruct (oawf_node_rng _ _ _ Haowf_v oid1 Hoid1_rng) as [Hc1_rng Hno1_rng].
                                            set (c1_id := z_nth o_v.(l_ocid) oid1 0) in *.
                                            set (noid1 := z_nth o_v.(l_onext) oid1 (-1)) in *.
                                            assert (Hlk_c1 : o_v.(l_ocid) !! Z.to_nat oid1 = Some c1_id)
                                              by (apply lookup_lt_z_nth; lia).
                                            assert (Hlk_no1 : o_v.(l_onext) !! Z.to_nat oid1 = Some noid1)
                                              by (apply lookup_lt_z_nth; lia).
                                            set (garb1 := z_nth db_v.(l_cl_garb) c1_id 1).
                                            set (len1  := z_nth db_v.(l_cl_len)  c1_id 0).
                                            assert (Hlk_g1 : db_v.(l_cl_garb) !! Z.to_nat c1_id = Some garb1)
                                              by (apply lookup_lt_z_nth; pose proof (dbwf_len_garb _ _ _ Hdbwf_v); lia).
                                            assert (Hlk_l1 : db_v.(l_cl_len) !! Z.to_nat c1_id = Some len1)
                                              by (apply lookup_lt_z_nth; pose proof (dbwf_len_len _ _ _ Hdbwf_v); lia).
                                            assert (Hib_g1 : int_bound garb1)
                                              by (unfold garb1; eapply Forall_z_nth; [exact (dbwf_ib_garb _ _ _ Hdbwf_v) | pose proof (dbwf_len_garb _ _ _ Hdbwf_v); lia]).
                                            assert (Hib_l1 : int_bound len1)
                                              by (unfold len1; eapply Forall_z_nth; [exact (dbwf_ib_len _ _ _ Hdbwf_v) | pose proof (dbwf_len_len _ _ _ Hdbwf_v); lia]).
                                            iStep (wp_stmt_op_local_const tu _ "g1"%pstring Bsub _ _ g1_p g1 1 (g1 - 1)) with "Hg1";
                                              [exact cadical_tu_cpp17 | reflexivity |
                                               unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
                                               unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
                                            iIntros "Hg1".
                                            iStep (wp_decl_int_arr tu _ "c1"%pstring kernel_cls "occ_cid"%pstring "oid1"%pstring false)
                                              with "Hpoc Hloc Hoid1 Hst";
                                              [discriminate | reflexivity | reflexivity | lia | exact Hlk_c1 |].
                                            iIntros (c1_p) "Hpoc Hloc Hoid1 Hst Hc1".
                                            iStep (ib_wp_set_same_local_arr _ "oid1"%pstring kernel_cls "occ_next"%pstring _ _
                                                      oid1_p this o_v.(p_onext) 1 1 1 o_v.(l_onext) oid1 noid1)
                                              with "Hoid1 Hpon Hlon Hst";
                                              [reflexivity | reflexivity | lia | exact Hlk_no1 |].
                                            iIntros "Hoid1 Hpon Hlon Hst".
                                            iStep (wp_decl_int_arr tu _ "garb1"%pstring kernel_cls "cl_garb"%pstring "c1"%pstring false)
                                              with "Hpgarb Hlgarb Hc1 Hst";
                                              [discriminate | reflexivity | reflexivity | lia | exact Hlk_g1 |].
                                            iIntros (gb1_p) "Hpgarb Hlgarb Hc1 Hst Hgb1".
                                            iStep (wp_decl_int_arr tu _ "len1"%pstring kernel_cls "cl_len"%pstring "c1"%pstring false)
                                              with "Hplen Hllen Hc1 Hst";
                                              [discriminate | reflexivity | reflexivity | lia | exact Hlk_l1 |].
                                            iIntros (l1_p) "Hplen Hllen Hc1 Hst Hl1".
                                            (* Shared end-of-body for `oid1`: `if (found_repr != 0) oid1 = -1;` *)
                                            match goal with |- _ (wp_block _ ?rho_e1 (_ :: ?ss_e1) ?K_e1) => set (ρ_e10 := rho_e1); set (ss_e10 := ss_e1); set (K_e10 := K_e1) end.
                                            assert (Hend_o1 : forall (fr_n : Z),
                                              int_bound fr_n -> ValidRepr fr_n ->
                                              l1_p   |-> primR Tint 1$m (Vint len1) **
                                              gb1_p  |-> primR Tint 1$m (Vint garb1) **
                                              c1_p   |-> primR Tint 1$m (Vint c1_id) **
                                              oid1_p |-> primR Tint 1$m (Vint noid1) **
                                              g1_p   |-> primR Tint 1$m (Vint (g1 - 1)) **
                                              fr_p   |-> primR Tint 1$m (Vint fr_n) **
                                              v_p    |-> primR Tint 1$m (Vint v) **
                                              this   |-> structR kernel_cls 1$m **
                                              coreR this 1 c_v **
                                              this ,, _field (Field kernel_cls (field_name.Id "cl_off"))   |-> primR (Tptr Tint) 1$m (Vptr db_v.(p_cl_off)) **
                                              this ,, _field (Field kernel_cls (field_name.Id "cl_len"))   |-> primR (Tptr Tint) 1$m (Vptr db_v.(p_cl_len)) **
                                              this ,, _field (Field kernel_cls (field_name.Id "cl_garb"))  |-> primR (Tptr Tint) 1$m (Vptr db_v.(p_cl_garb)) **
                                              this ,, _field (Field kernel_cls (field_name.Id "db_lits"))  |-> primR (Tptr Tint) 1$m (Vptr db_v.(p_db_lits)) **
                                              db_v.(p_cl_off)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_v.(l_cl_off) **
                                              db_v.(p_cl_len)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_v.(l_cl_len) **
                                              db_v.(p_cl_garb) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_v.(l_cl_garb) **
                                              db_v.(p_db_lits) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_v.(l_db_lits) **
                                              this ,, _field (Field kernel_cls (field_name.Id "num_occ"))  |-> primR Tint 1$m (Vint NO_v) **
                                              this ,, _field (Field kernel_cls (field_name.Id "occ_head")) |-> primR (Tptr Tint) 1$m (Vptr o_v.(p_ohead)) **
                                              this ,, _field (Field kernel_cls (field_name.Id "occ_cid"))  |-> primR (Tptr Tint) 1$m (Vptr o_v.(p_ocid)) **
                                              this ,, _field (Field kernel_cls (field_name.Id "occ_next")) |-> primR (Tptr Tint) 1$m (Vptr o_v.(p_onext)) **
                                              o_v.(p_ohead) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) o_v.(l_ohead) **
                                              o_v.(p_ocid)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) o_v.(l_ocid) **
                                              o_v.(p_onext) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) o_v.(l_onext) **
                                              OutF_o1
                                              |-- wp_block tu ρ_e10 ss_e10 K_e10).
                                            { unfold ρ_e10, ss_e10, K_e10.
                                              intros fr_n Hib_frn Hvr_n.
                                              iIntros "(Hl1 & Hgb1 & Hc1 & Hoid1 & Hg1 & Hfr & Hv & Hst & Hcore & Hpoff & Hplen & Hpgarb & Hplits & Hloff & Hllen & Hlgarb & Hllits & Hno & Hpoh & Hpoc & Hpon & Hloh & Hloc & Hlon & Hout1)".
                                              iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (fr_n <> 0))
                                                        (fr_p |-> primR Tint 1$m (Vint fr_n))) with "Hfr";
                                                [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_frn | exact int_bound_0 | reflexivity] |].
                                              iSplit; iIntros (Hfrn_nz) "Hfr".
                                              - iStep (wp_stmt_set_local_neg_const _ "oid1"%pstring [] _ oid1_p noid1 1) with "Hoid1";
                                                  [reflexivity | exact int_bound_1 | exact int_bound_m1 |].
                                                iIntros "Hoid1". iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                                                iApply (Kdel_int_elim l1_p len1); [done|]. iFrame "Hl1".
                                                iApply (Kdel_int_elim gb1_p garb1); [done|]. iFrame "Hgb1".
                                                iApply (Kdel_int_elim c1_p c1_id); [done|]. iFrame "Hc1".
                                                iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
                                                unfold I_o1; iExists (-1), (g1 - 1), fr_n; iFrame; iPureIntro.
                                                refine (conj ltac:(lia) (conj ltac:(lia) (conj Hib_frn (conj Hvr_n (conj (fun _ => ltac:(lia)) (or_intror ltac:(lia))))))).
                                              - iApply wp_block_nil.
                                                iApply (Kdel_int_elim l1_p len1); [done|]. iFrame "Hl1".
                                                iApply (Kdel_int_elim gb1_p garb1); [done|]. iFrame "Hgb1".
                                                iApply (Kdel_int_elim c1_p c1_id); [done|]. iFrame "Hc1".
                                                iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
                                                unfold I_o1; iExists noid1, (g1 - 1), fr_n; iFrame; iPureIntro.
                                                assert (Hrf1 : g1 - 1 < Z.of_nat rf1' \/ noid1 < 0) by lia.
                                                refine (conj ltac:(lia) (conj ltac:(lia) (conj Hib_frn (conj Hvr_n (conj (fun Hr => ltac:(lia)) Hrf1))))). }
                                            (* `if (garb1 == 0)` *)
                                            iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (garb1 = 0))
                                                      (gb1_p |-> primR Tint 1$m (Vint garb1))) with "Hgb1";
                                              [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_g1 | exact int_bound_0 | reflexivity] |].
                                            iSplit; iIntros (Hgb1_0) "Hgb1";
                                              [|iApply (Hend_o1 fr1 Hib_fr1 Hvr1); iFrame].
                                            apply bool_decide_eq_true_1 in Hgb1_0.
                                            (* `if (len1 == 2)` *)
                                            iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (len1 = 2))
                                                      (l1_p |-> primR Tint 1$m (Vint len1))) with "Hl1";
                                              [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_l1 | exact int_bound_2 | reflexivity] |].
                                            iSplit; iIntros (Hl1_2) "Hl1";
                                              [|iApply wp_block_nil; iApply Kseq_elim_normal; iApply (Hend_o1 fr1 Hib_fr1 Hvr1); iFrame].
                                            apply bool_decide_eq_true_1 in Hl1_2.
                                            destruct (dbwf_active _ _ _ Hdbwf_v c1_id Hc1_rng Hgb1_0) as [Hoff1 [Hlen1_b [Hend1 Hcl1_v]]].
                                            set (off1 := z_nth db_v.(l_cl_off) c1_id 0) in *.
                                            pose proof (dbwf_lcnt_bnd _ _ _ Hdbwf_v); pose proof (dbwf_len_lits _ _ _ Hdbwf_v).
                                            assert (Hlk_off1 : db_v.(l_cl_off) !! Z.to_nat c1_id = Some off1)
                                              by (apply lookup_lt_z_nth; pose proof (dbwf_len_off _ _ _ Hdbwf_v); lia).
                                            set (a0 := z_nth db_v.(l_db_lits) off1 0).
                                            set (a1 := z_nth db_v.(l_db_lits) (off1 + 1) 0).
                                            assert (Hlk_a0 : db_v.(l_db_lits) !! Z.to_nat off1 = Some a0)
                                              by (apply lookup_lt_z_nth; unfold len1 in Hl1_2; lia).
                                            assert (Hlk_a1 : db_v.(l_db_lits) !! Z.to_nat (off1 + 1) = Some a1)
                                              by (apply lookup_lt_z_nth; unfold len1 in Hl1_2; lia).
                                            assert (Hcl1_eq : clause_of_db db_v c1_id = [a0; a1]).
                                            { unfold clause_of_db; fold off1 len1; rewrite Hl1_2.
                                              exact (ib_z_slice_2 _ off1 a0 a1 Hoff1 Hlk_a0 Hlk_a1). }
                                            rewrite Hcl1_eq in Hcl1_v.
                                            inversion Hcl1_v as [| x0_1 l0_1 [Hva0 Hela0] Hcl1_tl]; subst x0_1 l0_1.
                                            inversion Hcl1_tl as [| x1_1 l1_1 [Hva1 Hela1] _]; subst x1_1 l1_1.
                                            assert (Hib_a0 : int_bound a0) by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
                                            assert (Hib_a1 : int_bound a1) by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
                                            destruct (ksi_active F_orig kd_v (kinv_sem F_orig kd_v Hinv_v) Hnu_v) as [_ [Hdb_ent_v _]].
                                            pose proof (Hdb_ent_v c1_id Hc1_rng Hgb1_0) as Hent_c1; rewrite Hcl1_eq in Hent_c1.
                                            iStep (wp_decl_int_arr tu _ "off1"%pstring kernel_cls "cl_off"%pstring "c1"%pstring false)
                                              with "Hpoff Hloff Hc1 Hst";
                                              [discriminate | reflexivity | reflexivity | lia | exact Hlk_off1 |].
                                            iIntros (o1_p) "Hpoff Hloff Hc1 Hst Ho1".
                                            iStep (wp_decl_int_op_var_const tu _ "off1_1"%pstring "off1"%pstring Badd _ _
                                                      o1_p 1 off1 1 (off1 + 1)) with "Ho1";
                                              [discriminate | reflexivity |
                                               unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
                                               unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
                                            iIntros (o11_p) "Ho1 Ho11".
                                            iStep (wp_decl_int_arr tu _ "a0"%pstring kernel_cls "db_lits"%pstring "off1"%pstring false)
                                              with "Hplits Hllits Ho1 Hst";
                                              [discriminate | reflexivity | reflexivity | lia | exact Hlk_a0 |].
                                            iIntros (a0_p) "Hplits Hllits Ho1 Hst Ha0".
                                            iStep (wp_decl_int_arr tu _ "a1"%pstring kernel_cls "db_lits"%pstring "off1_1"%pstring false)
                                              with "Hplits Hllits Ho11 Hst";
                                              [discriminate | reflexivity | reflexivity | lia | exact Hlk_a1 |].
                                            iIntros (a1_p) "Hplits Hllits Ho11 Hst Ha1".
                                            iApply (wp_decl_int_const tu); [exact int_bound_0|]. iIntros (cand_p) "Hcand".
                                            (* `if (a0 == -v) cand = a1; else if (a1 == -v) cand = a0;` *)
                                            match goal with |- _ (wp_block _ ?rho_cd (_ :: ?ss_cd) ?K_cd) => set (ρ_cd0 := rho_cd); set (ss_cd0 := ss_cd); set (K_cd0 := K_cd) end.
                                            assert (Hafter_cand : forall (cand_z : Z),
                                              int_bound cand_z ->
                                              (cand_z <> 0 ->
                                               CdclModel.valid_lit_n N cand_z /\
                                               elim_of_core c_v (SatModel.lit_var cand_z) = false /\
                                               SatModel.entails (F_irred_of kd_v) [-v; cand_z]) ->
                                              cand_p |-> primR Tint 1$m (Vint cand_z) **
                                              a1_p   |-> primR Tint 1$m (Vint a1) **
                                              a0_p   |-> primR Tint 1$m (Vint a0) **
                                              o11_p  |-> primR Tint 1$m (Vint (off1 + 1)) **
                                              o1_p   |-> primR Tint 1$m (Vint off1) **
                                              l1_p   |-> primR Tint 1$m (Vint len1) **
                                              gb1_p  |-> primR Tint 1$m (Vint garb1) **
                                              c1_p   |-> primR Tint 1$m (Vint c1_id) **
                                              oid1_p |-> primR Tint 1$m (Vint noid1) **
                                              g1_p   |-> primR Tint 1$m (Vint (g1 - 1)) **
                                              fr_p   |-> primR Tint 1$m (Vint fr1) **
                                              v_p    |-> primR Tint 1$m (Vint v) **
                                              this   |-> structR kernel_cls 1$m **
                                              coreR this 1 c_v **
                                              this ,, _field (Field kernel_cls (field_name.Id "cl_off"))   |-> primR (Tptr Tint) 1$m (Vptr db_v.(p_cl_off)) **
                                              this ,, _field (Field kernel_cls (field_name.Id "cl_len"))   |-> primR (Tptr Tint) 1$m (Vptr db_v.(p_cl_len)) **
                                              this ,, _field (Field kernel_cls (field_name.Id "cl_garb"))  |-> primR (Tptr Tint) 1$m (Vptr db_v.(p_cl_garb)) **
                                              this ,, _field (Field kernel_cls (field_name.Id "db_lits"))  |-> primR (Tptr Tint) 1$m (Vptr db_v.(p_db_lits)) **
                                              db_v.(p_cl_off)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_v.(l_cl_off) **
                                              db_v.(p_cl_len)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_v.(l_cl_len) **
                                              db_v.(p_cl_garb) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_v.(l_cl_garb) **
                                              db_v.(p_db_lits) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_v.(l_db_lits) **
                                              this ,, _field (Field kernel_cls (field_name.Id "num_occ"))  |-> primR Tint 1$m (Vint NO_v) **
                                              this ,, _field (Field kernel_cls (field_name.Id "occ_head")) |-> primR (Tptr Tint) 1$m (Vptr o_v.(p_ohead)) **
                                              this ,, _field (Field kernel_cls (field_name.Id "occ_cid"))  |-> primR (Tptr Tint) 1$m (Vptr o_v.(p_ocid)) **
                                              this ,, _field (Field kernel_cls (field_name.Id "occ_next")) |-> primR (Tptr Tint) 1$m (Vptr o_v.(p_onext)) **
                                              o_v.(p_ohead) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) o_v.(l_ohead) **
                                              o_v.(p_ocid)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) o_v.(l_ocid) **
                                              o_v.(p_onext) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) o_v.(l_onext) **
                                              OutF_o1
                                              |-- wp_block tu ρ_cd0 ss_cd0 K_cd0).
                                            { unfold ρ_cd0, ss_cd0, K_cd0.
                                              intros cand_z Hib_cz Hcz_ok.
                                              iIntros "(Hcand & Ha1 & Ha0 & Ho11 & Ho1 & Hl1 & Hgb1 & Hc1 & Hoid1 & Hg1 & Hfr & Hv & Hst & Hcore & Hpoff & Hplen & Hpgarb & Hplits & Hloff & Hllen & Hlgarb & Hllits & Hno & Hpoh & Hpoc & Hpon & Hloh & Hloc & Hlon & Hout1)".
                                              assert (Hpop_c1 : forall (fr_n : Z),
                                                int_bound fr_n -> ValidRepr fr_n ->
                                                cand_p |-> primR Tint 1$m (Vint cand_z) **
                                                a1_p   |-> primR Tint 1$m (Vint a1) **
                                                a0_p   |-> primR Tint 1$m (Vint a0) **
                                                o11_p  |-> primR Tint 1$m (Vint (off1 + 1)) **
                                                o1_p   |-> primR Tint 1$m (Vint off1) **
                                                l1_p   |-> primR Tint 1$m (Vint len1) **
                                                gb1_p  |-> primR Tint 1$m (Vint garb1) **
                                                c1_p   |-> primR Tint 1$m (Vint c1_id) **
                                                oid1_p |-> primR Tint 1$m (Vint noid1) **
                                                g1_p   |-> primR Tint 1$m (Vint (g1 - 1)) **
                                                fr_p   |-> primR Tint 1$m (Vint fr_n) **
                                                v_p    |-> primR Tint 1$m (Vint v) **
                                                this   |-> structR kernel_cls 1$m **
                                                coreR this 1 c_v **
                                                this ,, _field (Field kernel_cls (field_name.Id "cl_off"))   |-> primR (Tptr Tint) 1$m (Vptr db_v.(p_cl_off)) **
                                                this ,, _field (Field kernel_cls (field_name.Id "cl_len"))   |-> primR (Tptr Tint) 1$m (Vptr db_v.(p_cl_len)) **
                                                this ,, _field (Field kernel_cls (field_name.Id "cl_garb"))  |-> primR (Tptr Tint) 1$m (Vptr db_v.(p_cl_garb)) **
                                                this ,, _field (Field kernel_cls (field_name.Id "db_lits"))  |-> primR (Tptr Tint) 1$m (Vptr db_v.(p_db_lits)) **
                                                db_v.(p_cl_off)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_v.(l_cl_off) **
                                                db_v.(p_cl_len)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_v.(l_cl_len) **
                                                db_v.(p_cl_garb) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_v.(l_cl_garb) **
                                                db_v.(p_db_lits) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_v.(l_db_lits) **
                                                this ,, _field (Field kernel_cls (field_name.Id "num_occ"))  |-> primR Tint 1$m (Vint NO_v) **
                                                this ,, _field (Field kernel_cls (field_name.Id "occ_head")) |-> primR (Tptr Tint) 1$m (Vptr o_v.(p_ohead)) **
                                                this ,, _field (Field kernel_cls (field_name.Id "occ_cid"))  |-> primR (Tptr Tint) 1$m (Vptr o_v.(p_ocid)) **
                                                this ,, _field (Field kernel_cls (field_name.Id "occ_next")) |-> primR (Tptr Tint) 1$m (Vptr o_v.(p_onext)) **
                                                o_v.(p_ohead) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) o_v.(l_ohead) **
                                                o_v.(p_ocid)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) o_v.(l_ocid) **
                                                o_v.(p_onext) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) o_v.(l_onext) **
                                                OutF_o1
                                                |-- wp_block tu ρ_cd0 [] K_cd0).
                                              { intros fr_n Hib_frn Hvr_n.
                                                iIntros "(Hcand & Ha1 & Ha0 & Ho11 & Ho1 & Hrest_e1)".
                                                iApply wp_block_nil.
                                                iApply (Kdel_int_elim cand_p cand_z); [done|]. iFrame "Hcand".
                                                iApply (Kdel_int_elim a1_p a1); [done|]. iFrame "Ha1".
                                                iApply (Kdel_int_elim a0_p a0); [done|]. iFrame "Ha0".
                                                iApply (Kdel_int_elim o11_p (off1 + 1)); [done|]. iFrame "Ho11".
                                                iApply (Kdel_int_elim o1_p off1); [done|]. iFrame "Ho1".
                                                iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kseq_elim_normal.
                                                iApply (Hend_o1 fr_n Hib_frn Hvr_n with "Hrest_e1"). }
                                              (* `if (cand != 0)` *)
                                              iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (cand_z <> 0))
                                                        (cand_p |-> primR Tint 1$m (Vint cand_z))) with "Hcand";
                                                [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_cz | exact int_bound_0 | reflexivity] |].
                                              iSplit; iIntros (Hcz_nz) "Hcand";
                                                [|iApply (Hpop_c1 fr1 Hib_fr1 Hvr1); iFrame].
                                              apply bool_decide_eq_true_1 in Hcz_nz.
                                              destruct (Hcz_ok Hcz_nz) as (Hv_cz & Hel_cz & Hent_nv_cz).
                                              assert (Hib_ncz : int_bound (-cand_z))
                                                by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
                                              set (cv := Z.abs cand_z).
                                              assert (Hcv_bnd : 1 <= cv <= N)
                                                by (unfold cv, CdclModel.valid_lit_n in *; lia).
                                              assert (Hib_cv : int_bound cv)
                                                by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                                              (* `int cv = abs_lit(cand);` *)
                                              iStep (wp_decl_mcall1_local _ "cv"%pstring "cand"%pstring fn_abs_lit m_abs_lit _ _
                                                        this cand_p 1 1 cand_z cv emp (this |-> structR kernel_cls 1$m))
                                                with "Hst Hcand";
                                                [discriminate | reflexivity | reflexivity | exact m_abs_lit_in_tu | reflexivity | done | |].
                                              - intros p1 Qm. iIntros "(Hst & Hp1 & _ & HQm)".
                                                iApply (wp_m_abs_lit this p1 1 cand_z with "[$Hp1 Hst HQm]");
                                                  [unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia|].
                                                iIntros (rp) "Hp1 Hrp". iApply ("HQm" with "Hp1 Hst Hrp").
                                              - iSplitR; [done|]. iIntros (cv_p) "Hst Hcand Hcv".
                                                (* `if (cv != v)` *)
                                                iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (cv <> v))
                                                          (cv_p |-> primR Tint 1$m (Vint cv) ** v_p |-> primR Tint 1$m (Vint v)))
                                                  with "Hcv Hv";
                                                  [intros ?; apply wp_cmp_locals; [reflexivity | reflexivity | exact Hib_cv | exact Hib_v | reflexivity] |].
                                                iSplit; iIntros (Hcv_ne) "[Hcv Hv]";
                                                  [|iApply wp_block_nil; iApply (Kdel_int_elim cv_p cv); [done|]; iFrame "Hcv";
                                                    iApply Kseq_elim_normal; iApply (Hpop_c1 fr1 Hib_fr1 Hvr1); iFrame].
                                                apply bool_decide_eq_true_1 in Hcv_ne.
                                                (* `int cel = var_elim_buf[cv]; int cvv = val(cv);` *)
                                                unfold coreR, int_arrR.
                                                iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hp & Helim & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
                                                set (cel := z_nth c_v.(l_velim) cv 0).
                                                assert (Hlk_cel : c_v.(l_velim) !! Z.to_nat cv = Some cel)
                                                  by (apply lookup_lt_z_nth; pose proof (cwf_len_velim _ _ Hcwf_v); lia).
                                                assert (Hib_cel : int_bound cel)
                                                  by (destruct (Forall_z_nth _ _ cv 0 (cwf_ib_velim _ _ Hcwf_v) ltac:(pose proof (cwf_len_velim _ _ Hcwf_v); lia)) as [H_cel | H_cel]; unfold cel, int_bound; lia).
                                                iStep (wp_decl_int_arr tu _ "cel"%pstring kernel_cls "var_elim_buf"%pstring "cv"%pstring false)
                                                  with "Hpe Hvelim Hcv Hst";
                                                  [discriminate | reflexivity | reflexivity | lia | exact Hlk_cel |].
                                                iIntros (cel2_p) "Hpe Hvelim Hcv Hst Hcel2".
                                                iAssert (coreR this 1 c_v)
                                                  with "[Hm Hu Hl Hts Hp Helim Hpv Hpl Hpt Hpr Hpp Hpe Hptr Hpc Hvals Hvlevel Hvtrail Hvreason Hvphase Hvelim Htrail Hctrl]"
                                                  as "Hcore".
                                                { unfold coreR, int_arrR; iFrame. }
                                                set (cvv := assign_of_core c_v cv).
                                                assert (Hvcv : CdclModel.valid_lit_n N cv) by (unfold CdclModel.valid_lit_n; lia).
                                                pose proof (proj1 (cwf_vals_sym _ _ Hcwf_v cv ltac:(rewrite Hmv_v; exact Hvcv))) as Hcvv_tri;
                                                  fold cvv in Hcvv_tri.
                                                assert (Hib_cvv : int_bound cvv)
                                                  by (destruct Hcvv_tri as [-> | [-> | ->]]; unfold int_bound; lia).
                                                iStep (wp_decl_mcall1_local _ "cvv"%pstring "cv"%pstring fn_val m_val _ _
                                                          this cv_p 1 1 cv cvv (coreR this 1 c_v)
                                                          (this |-> structR kernel_cls 1$m ** coreR this 1 c_v))
                                                  with "Hst Hcv Hcore";
                                                  [discriminate | reflexivity | reflexivity | exact m_val_in_tu | reflexivity | done | |].
                                                + intros p1 Qm. iIntros "(Hst & Hp1 & Hcore & HQm)".
                                                  iApply (wp_m_val this p1 1 1 1 NC_v cv c_v with "[$Hst $Hcore $Hp1 HQm]");
                                                    [exact Hcwf_v | rewrite Hmv_v; exact Hvcv |].
                                                  iIntros (rp) "Hst Hcore Hp1 Hrp". iApply ("HQm" with "Hp1 [$Hst $Hcore] Hrp").
                                                + iIntros (cvv_p) "[Hst Hcore] Hcv Hcvv".
                                                  iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (cel = 0))
                                                            (cel2_p |-> primR Tint 1$m (Vint cel))) with "Hcel2";
                                                    [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_cel | exact int_bound_0 | reflexivity] |].
                                                  iSplit; iIntros (Hcel_0) "Hcel2";
                                                    [|iApply wp_block_nil;
                                                      iApply (Kdel_int_elim cvv_p cvv); [done|]; iFrame "Hcvv";
                                                      iApply (Kdel_int_elim cel2_p cel); [done|]; iFrame "Hcel2";
                                                      iApply Kseq_elim_normal; iApply wp_block_nil;
                                                      iApply (Kdel_int_elim cv_p cv); [done|]; iFrame "Hcv";
                                                      iApply Kseq_elim_normal; iApply (Hpop_c1 fr1 Hib_fr1 Hvr1); iFrame].
                                                  iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (cvv = 0))
                                                            (cvv_p |-> primR Tint 1$m (Vint cvv))) with "Hcvv";
                                                    [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_cvv | exact int_bound_0 | reflexivity] |].
                                                  iSplit; iIntros (Hcvv_0) "Hcvv";
                                                    [|iApply wp_block_nil; iApply Kseq_elim_normal; iApply wp_block_nil;
                                                      iApply (Kdel_int_elim cvv_p cvv); [done|]; iFrame "Hcvv";
                                                      iApply (Kdel_int_elim cel2_p cel); [done|]; iFrame "Hcel2";
                                                      iApply Kseq_elim_normal; iApply wp_block_nil;
                                                      iApply (Kdel_int_elim cv_p cv); [done|]; iFrame "Hcv";
                                                      iApply Kseq_elim_normal; iApply (Hpop_c1 fr1 Hib_fr1 Hvr1); iFrame].
                                                  (* `int pos_v_slot = lit_index(v); int oid2 = occ_head[pos_v_slot]; int g2 = num_occ;` *)
                                                  set (pvs := CdclModel.model_lit_index v).
                                                  pose proof (CdclModel.model_lit_index_bounds N v Hvv) as Hpvs_b; fold pvs in Hpvs_b.
                                                  iStep (wp_decl_mcall1_local _ "pos_v_slot"%pstring "v"%pstring fn_lit_index m_lit_index _ _
                                                            this v_p 1 1 v pvs emp (this |-> structR kernel_cls 1$m))
                                                    with "Hst Hv";
                                                    [discriminate | reflexivity | reflexivity | exact m_lit_index_in_tu | reflexivity | done | |].
                                                  * intros p1 Qm. iIntros "(Hst & Hp1 & _ & HQm)".
                                                    iApply (wp_m_lit_index this p1 1 v with "[$Hp1 Hst HQm]");
                                                      [unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia|].
                                                    iIntros (rp) "Hp1 Hrp". iApply ("HQm" with "Hp1 Hst Hrp").
                                                  * iSplitR; [done|]. iIntros (pvs_p) "Hst Hv Hpvs".
                                                    set (oid2_0 := z_nth o_v.(l_ohead) pvs (-1)).
                                                    pose proof (oawf_head_rng _ _ _ Haowf_v pvs Hpvs_b) as Hoid2_0b; fold NO_v oid2_0 in Hoid2_0b.
                                                    assert (Hlk_oh_pvs : o_v.(l_ohead) !! Z.to_nat pvs = Some oid2_0)
                                                      by (apply lookup_lt_z_nth; lia).
                                                    iStep (wp_decl_int_arr tu _ "oid2"%pstring kernel_cls "occ_head"%pstring "pos_v_slot"%pstring false)
                                                      with "Hpoh Hloh Hpvs Hst";
                                                      [discriminate | reflexivity | reflexivity | lia | exact Hlk_oh_pvs |].
                                                    iIntros (oid2_p) "Hpoh Hloh Hpvs Hst Hoid2".
                                                    iStep (wp_decl_int_field tu _ "g2"%pstring kernel_cls "num_occ"%pstring _ _
                                                              this 1 1 NO_v) with "Hno Hst"; [reflexivity|].
                                                    iIntros (g2_p) "Hno Hst Hg2".
                                                    set (OutF_o2 :=
                                                      (pvs_p  |-> primR Tint 1$m (Vint pvs) **
                                                       cvv_p  |-> primR Tint 1$m (Vint cvv) **
                                                       cel2_p |-> primR Tint 1$m (Vint cel) **
                                                       cv_p   |-> primR Tint 1$m (Vint cv) **
                                                       a1_p   |-> primR Tint 1$m (Vint a1) **
                                                       a0_p   |-> primR Tint 1$m (Vint a0) **
                                                       o11_p  |-> primR Tint 1$m (Vint (off1 + 1)) **
                                                       o1_p   |-> primR Tint 1$m (Vint off1) **
                                                       l1_p   |-> primR Tint 1$m (Vint len1) **
                                                       gb1_p  |-> primR Tint 1$m (Vint garb1) **
                                                       c1_p   |-> primR Tint 1$m (Vint c1_id) **
                                                       oid1_p |-> primR Tint 1$m (Vint noid1) **
                                                       g1_p   |-> primR Tint 1$m (Vint (g1 - 1)) **
                                                       coreR this 1 c_v **
                                                       this ,, _field (Field kernel_cls (field_name.Id "num_occ"))  |-> primR Tint 1$m (Vint NO_v) **
                                                       this ,, _field (Field kernel_cls (field_name.Id "occ_head")) |-> primR (Tptr Tint) 1$m (Vptr o_v.(p_ohead)) **
                                                       o_v.(p_ohead) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) o_v.(l_ohead) **
                                                       OutF_o1)%I).
                                                    set (I_o2 := fun (rf2 : nat) =>
                                                      (Exists (oid2 g2 fr2 : Z),
                                                         [| -1 <= oid2 < NO_v /\ 0 <= g2 <= NO_v /\
                                                            int_bound fr2 /\ ValidRepr fr2 /\
                                                            (rf2 = 0%nat -> oid2 < 0) /\
                                                            (g2 < Z.of_nat rf2 \/ oid2 < 0) |] **
                                                         oid2_p |-> primR Tint 1$m (Vint oid2) **
                                                         g2_p   |-> primR Tint 1$m (Vint g2) **
                                                         fr_p   |-> primR Tint 1$m (Vint fr2) **
                                                         cand_p |-> primR Tint 1$m (Vint cand_z) **
                                                         v_p    |-> primR Tint 1$m (Vint v) **
                                                         this   |-> structR kernel_cls 1$m **
                                                         this ,, _field (Field kernel_cls (field_name.Id "cl_off"))   |-> primR (Tptr Tint) 1$m (Vptr db_v.(p_cl_off)) **
                                                         this ,, _field (Field kernel_cls (field_name.Id "cl_len"))   |-> primR (Tptr Tint) 1$m (Vptr db_v.(p_cl_len)) **
                                                         this ,, _field (Field kernel_cls (field_name.Id "cl_garb"))  |-> primR (Tptr Tint) 1$m (Vptr db_v.(p_cl_garb)) **
                                                         this ,, _field (Field kernel_cls (field_name.Id "db_lits"))  |-> primR (Tptr Tint) 1$m (Vptr db_v.(p_db_lits)) **
                                                         db_v.(p_cl_off)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_v.(l_cl_off) **
                                                         db_v.(p_cl_len)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_v.(l_cl_len) **
                                                         db_v.(p_cl_garb) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_v.(l_cl_garb) **
                                                         db_v.(p_db_lits) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_v.(l_db_lits) **
                                                         this ,, _field (Field kernel_cls (field_name.Id "occ_cid"))  |-> primR (Tptr Tint) 1$m (Vptr o_v.(p_ocid)) **
                                                         this ,, _field (Field kernel_cls (field_name.Id "occ_next")) |-> primR (Tptr Tint) 1$m (Vptr o_v.(p_onext)) **
                                                         o_v.(p_ocid)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) o_v.(l_ocid) **
                                                         o_v.(p_onext) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) o_v.(l_onext) **
                                                         OutF_o2)%I).
                                                    match goal with |- _ (wp_block _ ?rho_w2 (_ :: ?ss_w2) ?K_w2) => set (ρ_w20 := rho_w2); set (ss_w20 := ss_w2); set (K_w20 := K_w2) end.
                                                    assert (Hfinish_o2 : forall (oid2_f g2_f fr2_f : Z),
                                                      int_bound fr2_f -> ValidRepr fr2_f ->
                                                      oid2_p |-> primR Tint 1$m (Vint oid2_f) **
                                                      g2_p   |-> primR Tint 1$m (Vint g2_f) **
                                                      fr_p   |-> primR Tint 1$m (Vint fr2_f) **
                                                      cand_p |-> primR Tint 1$m (Vint cand_z) **
                                                      v_p    |-> primR Tint 1$m (Vint v) **
                                                      this   |-> structR kernel_cls 1$m **
                                                      this ,, _field (Field kernel_cls (field_name.Id "cl_off"))   |-> primR (Tptr Tint) 1$m (Vptr db_v.(p_cl_off)) **
                                                      this ,, _field (Field kernel_cls (field_name.Id "cl_len"))   |-> primR (Tptr Tint) 1$m (Vptr db_v.(p_cl_len)) **
                                                      this ,, _field (Field kernel_cls (field_name.Id "cl_garb"))  |-> primR (Tptr Tint) 1$m (Vptr db_v.(p_cl_garb)) **
                                                      this ,, _field (Field kernel_cls (field_name.Id "db_lits"))  |-> primR (Tptr Tint) 1$m (Vptr db_v.(p_db_lits)) **
                                                      db_v.(p_cl_off)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_v.(l_cl_off) **
                                                      db_v.(p_cl_len)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_v.(l_cl_len) **
                                                      db_v.(p_cl_garb) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_v.(l_cl_garb) **
                                                      db_v.(p_db_lits) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_v.(l_db_lits) **
                                                      this ,, _field (Field kernel_cls (field_name.Id "occ_cid"))  |-> primR (Tptr Tint) 1$m (Vptr o_v.(p_ocid)) **
                                                      this ,, _field (Field kernel_cls (field_name.Id "occ_next")) |-> primR (Tptr Tint) 1$m (Vptr o_v.(p_onext)) **
                                                      o_v.(p_ocid)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) o_v.(l_ocid) **
                                                      o_v.(p_onext) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) o_v.(l_onext) **
                                                      OutF_o2
                                                      |-- wp_block tu ρ_w20 ss_w20 K_w20).
                                                    { unfold ρ_w20, ss_w20, K_w20, OutF_o2.
                                                      intros oid2_f g2_f fr2_f Hib_fr2 Hvr2.
                                                      iIntros "(Hoid2 & Hg2 & Hfr & Hcand & Hv & Hst & Hpoff & Hplen & Hpgarb & Hplits & Hloff & Hllen & Hlgarb & Hllits & Hpoc & Hpon & Hloc & Hlon & Hpvs & Hcvv & Hcel2 & Hcv & Ha1 & Ha0 & Ho11 & Ho1 & Hl1 & Hgb1 & Hc1 & Hoid1 & Hg1 & Hcore & Hno & Hpoh & Hloh & Hout1)".
                                                      iApply wp_block_nil.
                                                      iApply (Kdel_int_elim g2_p g2_f); [done|]. iFrame "Hg2".
                                                      iApply (Kdel_int_elim oid2_p oid2_f); [done|]. iFrame "Hoid2".
                                                      iApply (Kdel_int_elim pvs_p pvs); [done|]. iFrame "Hpvs".
                                                      iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                                                      iApply (Kdel_int_elim cvv_p cvv); [done|]. iFrame "Hcvv".
                                                      iApply (Kdel_int_elim cel2_p cel); [done|]. iFrame "Hcel2".
                                                      iApply Kseq_elim_normal. iApply wp_block_nil.
                                                      iApply (Kdel_int_elim cv_p cv); [done|]. iFrame "Hcv".
                                                      iApply Kseq_elim_normal.
                                                      iApply (Hpop_c1 fr2_f Hib_fr2 Hvr2); iFrame. }
                                                    iApply (wp_block_while_fuel tu _ _ _ _ _ I_o2 (S (Z.to_nat NO_v))
                                                              with "[Hoid2 Hg2 Hfr Hcand Hv Hst Hpoff Hplen Hpgarb Hplits Hloff Hllen Hlgarb Hllits Hpoc Hpon Hloc Hlon Hpvs Hcvv Hcel2 Hcv Ha1 Ha0 Ho11 Ho1 Hl1 Hgb1 Hc1 Hoid1 Hg1 Hcore Hno Hpoh Hloh Hout1]").
                                                    +++ (* Base `rf2 = 0%nat`: *)
                                                        unfold I_o2.
                                                        iDestruct 1 as (oid2 g2 fr2 (Hoid2_b & _ & Hib_fr2 & Hvr2 & Hr2_0 & _))
                                                          "(Hoid2 & Hg2 & Hfr & Hcand & Hv & Hst & Hpoff & Hplen & Hpgarb & Hplits & Hloff & Hllen & Hlgarb & Hllits & Hpoc & Hpon & Hloc & Hlon & Hout2)".
                                                        pose proof (Hr2_0 eq_refl) as Hneg2.
                                                        iStep (wp_cmp_local_const tu _ Bge "oid2"%pstring oid2_p 1 oid2 0 false) with "Hoid2";
                                                          [reflexivity | unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_0 |
                                                           unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
                                                        iIntros (ft2 Hft2) "Hoid2". iSplitR; [done|].
                                                        iApply (Hfinish_o2 oid2 g2 fr2 Hib_fr2 Hvr2); iFrame.
                                                    +++ (* Step `rf2 = S rf2'`: *)
                                                        intros rf2'. unfold I_o2.
                                                        iDestruct 1 as (oid2 g2 fr2 (Hoid2_b & Hg2_b & Hib_fr2 & Hvr2 & _ & Hstep2))
                                                          "(Hoid2 & Hg2 & Hfr & Hcand & Hv & Hst & Hpoff & Hplen & Hpgarb & Hplits & Hloff & Hllen & Hlgarb & Hllits & Hpoc & Hpon & Hloc & Hlon & Hout2)".
                                                        iStep (wp_cmp_local_const tu _ Bge "oid2"%pstring oid2_p 1 oid2 0 (bool_decide (oid2 >= 0)))
                                                          with "Hoid2";
                                                          [reflexivity | unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_0 | reflexivity |].
                                                        iIntros (ft2 Hft2) "Hoid2".
                                                        destruct (bool_decide (oid2 >= 0)) eqn:Hge2.
                                                        *** apply bool_decide_eq_true_1 in Hge2.
                                                            iExists true. iSplitR; [done|].
                                                            iStep (wp_block_if_seq_r tu _ _ _ _ _ _ (bool_decide (g2 <= 0))
                                                                      (g2_p |-> primR Tint 1$m (Vint g2))) with "Hg2";
                                                              [intros ?; apply wp_cmp_local_const;
                                                                 [reflexivity | unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_0 | reflexivity] |].
                                                            iSplit; iIntros (Hg2_le) "Hg2".
                                                            ---- apply bool_decide_eq_true_1 in Hg2_le.
                                                                 iStep (wp_stmt_set_local_neg_const _ "oid2"%pstring [] _ oid2_p oid2 1) with "Hoid2";
                                                                   [reflexivity | exact int_bound_1 | exact int_bound_m1 |].
                                                                 iIntros "Hoid2". iApply wp_block_nil. iApply Kseq_elim_normal.
                                                                 iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
                                                                 unfold I_o2; iExists (-1), g2, fr2; iFrame; iPureIntro.
                                                                 refine (conj ltac:(lia) (conj Hg2_b (conj Hib_fr2 (conj Hvr2 (conj (fun _ => ltac:(lia)) (or_intror ltac:(lia))))))).
                                                            ---- apply bool_decide_eq_false_1 in Hg2_le.
                                                                 assert (Hoid2_rng : 0 <= oid2 < NO_v) by lia.
                                                                 destruct (oawf_node_rng _ _ _ Haowf_v oid2 Hoid2_rng) as [Hc2_rng Hno2_rng].
                                                                 set (c2_id := z_nth o_v.(l_ocid) oid2 0) in *.
                                                                 set (noid2 := z_nth o_v.(l_onext) oid2 (-1)) in *.
                                                                 assert (Hlk_c2 : o_v.(l_ocid) !! Z.to_nat oid2 = Some c2_id) by (apply lookup_lt_z_nth; lia).
                                                                 assert (Hlk_no2 : o_v.(l_onext) !! Z.to_nat oid2 = Some noid2) by (apply lookup_lt_z_nth; lia).
                                                                 set (garb2 := z_nth db_v.(l_cl_garb) c2_id 1).
                                                                 set (len2  := z_nth db_v.(l_cl_len)  c2_id 0).
                                                                 assert (Hlk_g2 : db_v.(l_cl_garb) !! Z.to_nat c2_id = Some garb2)
                                                                   by (apply lookup_lt_z_nth; pose proof (dbwf_len_garb _ _ _ Hdbwf_v); lia).
                                                                 assert (Hlk_l2 : db_v.(l_cl_len) !! Z.to_nat c2_id = Some len2)
                                                                   by (apply lookup_lt_z_nth; pose proof (dbwf_len_len _ _ _ Hdbwf_v); lia).
                                                                 assert (Hib_g2 : int_bound garb2)
                                                                   by (unfold garb2; eapply Forall_z_nth; [exact (dbwf_ib_garb _ _ _ Hdbwf_v) | pose proof (dbwf_len_garb _ _ _ Hdbwf_v); lia]).
                                                                 assert (Hib_l2 : int_bound len2)
                                                                   by (unfold len2; eapply Forall_z_nth; [exact (dbwf_ib_len _ _ _ Hdbwf_v) | pose proof (dbwf_len_len _ _ _ Hdbwf_v); lia]).
                                                                 iStep (wp_stmt_op_local_const tu _ "g2"%pstring Bsub _ _ g2_p g2 1 (g2 - 1)) with "Hg2";
                                                                   [exact cadical_tu_cpp17 | reflexivity |
                                                                    unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
                                                                    unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
                                                                 iIntros "Hg2".
                                                                 iStep (wp_decl_int_arr tu _ "c2"%pstring kernel_cls "occ_cid"%pstring "oid2"%pstring false)
                                                                   with "Hpoc Hloc Hoid2 Hst";
                                                                   [discriminate | reflexivity | reflexivity | lia | exact Hlk_c2 |].
                                                                 iIntros (c2_p) "Hpoc Hloc Hoid2 Hst Hc2".
                                                                 iStep (ib_wp_set_same_local_arr _ "oid2"%pstring kernel_cls "occ_next"%pstring _ _
                                                                           oid2_p this o_v.(p_onext) 1 1 1 o_v.(l_onext) oid2 noid2)
                                                                   with "Hoid2 Hpon Hlon Hst";
                                                                   [reflexivity | reflexivity | lia | exact Hlk_no2 |].
                                                                 iIntros "Hoid2 Hpon Hlon Hst".
                                                                 iStep (wp_decl_int_arr tu _ "garb2"%pstring kernel_cls "cl_garb"%pstring "c2"%pstring false)
                                                                   with "Hpgarb Hlgarb Hc2 Hst";
                                                                   [discriminate | reflexivity | reflexivity | lia | exact Hlk_g2 |].
                                                                 iIntros (gb2_p) "Hpgarb Hlgarb Hc2 Hst Hgb2".
                                                                 iStep (wp_decl_int_arr tu _ "len2"%pstring kernel_cls "cl_len"%pstring "c2"%pstring false)
                                                                   with "Hplen Hllen Hc2 Hst";
                                                                   [discriminate | reflexivity | reflexivity | lia | exact Hlk_l2 |].
                                                                 iIntros (l2_p) "Hplen Hllen Hc2 Hst Hl2".
                                                                 match goal with |- _ (wp_block _ ?rho_e2 _ ?K_e2) => set (ρ_e20 := rho_e2); set (K_e20 := K_e2) end.
                                                                 assert (Hend_o2 : forall (fr2_n : Z),
                                                                   int_bound fr2_n -> ValidRepr fr2_n ->
                                                                   l2_p   |-> primR Tint 1$m (Vint len2) **
                                                                   gb2_p  |-> primR Tint 1$m (Vint garb2) **
                                                                   c2_p   |-> primR Tint 1$m (Vint c2_id) **
                                                                   oid2_p |-> primR Tint 1$m (Vint noid2) **
                                                                   g2_p   |-> primR Tint 1$m (Vint (g2 - 1)) **
                                                                   fr_p   |-> primR Tint 1$m (Vint fr2_n) **
                                                                   cand_p |-> primR Tint 1$m (Vint cand_z) **
                                                                   v_p    |-> primR Tint 1$m (Vint v) **
                                                                   this   |-> structR kernel_cls 1$m **
                                                                   this ,, _field (Field kernel_cls (field_name.Id "cl_off"))   |-> primR (Tptr Tint) 1$m (Vptr db_v.(p_cl_off)) **
                                                                   this ,, _field (Field kernel_cls (field_name.Id "cl_len"))   |-> primR (Tptr Tint) 1$m (Vptr db_v.(p_cl_len)) **
                                                                   this ,, _field (Field kernel_cls (field_name.Id "cl_garb"))  |-> primR (Tptr Tint) 1$m (Vptr db_v.(p_cl_garb)) **
                                                                   this ,, _field (Field kernel_cls (field_name.Id "db_lits"))  |-> primR (Tptr Tint) 1$m (Vptr db_v.(p_db_lits)) **
                                                                   db_v.(p_cl_off)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_v.(l_cl_off) **
                                                                   db_v.(p_cl_len)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_v.(l_cl_len) **
                                                                   db_v.(p_cl_garb) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_v.(l_cl_garb) **
                                                                   db_v.(p_db_lits) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_v.(l_db_lits) **
                                                                   this ,, _field (Field kernel_cls (field_name.Id "occ_cid"))  |-> primR (Tptr Tint) 1$m (Vptr o_v.(p_ocid)) **
                                                                   this ,, _field (Field kernel_cls (field_name.Id "occ_next")) |-> primR (Tptr Tint) 1$m (Vptr o_v.(p_onext)) **
                                                                   o_v.(p_ocid)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) o_v.(l_ocid) **
                                                                   o_v.(p_onext) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) o_v.(l_onext) **
                                                                   OutF_o2
                                                                   |-- wp_block tu ρ_e20 [] K_e20).
                                                                 { unfold ρ_e20, K_e20.
                                                                   intros fr2_n Hib_fr2n Hvr2n.
                                                                   iIntros "(Hl2 & Hgb2 & Hc2 & Hoid2 & Hg2 & Hfr & Hcand & Hv & Hst & Hpoff & Hplen & Hpgarb & Hplits & Hloff & Hllen & Hlgarb & Hllits & Hpoc & Hpon & Hloc & Hlon & Hout2)".
                                                                   iApply wp_block_nil.
                                                                   iApply (Kdel_int_elim l2_p len2); [done|]. iFrame "Hl2".
                                                                   iApply (Kdel_int_elim gb2_p garb2); [done|]. iFrame "Hgb2".
                                                                   iApply (Kdel_int_elim c2_p c2_id); [done|]. iFrame "Hc2".
                                                                   iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
                                                                   unfold I_o2; iExists noid2, (g2 - 1), fr2_n; iFrame; iPureIntro.
                                                                   assert (Hrf2 : g2 - 1 < Z.of_nat rf2' \/ noid2 < 0) by lia.
                                                                   refine (conj ltac:(lia) (conj ltac:(lia) (conj Hib_fr2n (conj Hvr2n (conj (fun _ => ltac:(lia)) Hrf2))))). }
                                                                 iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (garb2 = 0))
                                                                           (gb2_p |-> primR Tint 1$m (Vint garb2))) with "Hgb2";
                                                                   [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_g2 | exact int_bound_0 | reflexivity] |].
                                                                 iSplit; iIntros (Hgb2_0) "Hgb2";
                                                                   [|iApply (Hend_o2 fr2 Hib_fr2 Hvr2); iFrame].
                                                                 apply bool_decide_eq_true_1 in Hgb2_0.
                                                                 iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (len2 = 2))
                                                                           (l2_p |-> primR Tint 1$m (Vint len2))) with "Hl2";
                                                                   [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_l2 | exact int_bound_2 | reflexivity] |].
                                                                 iSplit; iIntros (Hl2_2) "Hl2";
                                                                   [|iApply wp_block_nil; iApply Kseq_elim_normal; iApply (Hend_o2 fr2 Hib_fr2 Hvr2); iFrame].
                                                                 apply bool_decide_eq_true_1 in Hl2_2.
                                                                 destruct (dbwf_active _ _ _ Hdbwf_v c2_id Hc2_rng Hgb2_0) as [Hoff2 [Hlen2_b [Hend2 Hcl2_v]]].
                                                                 set (off2 := z_nth db_v.(l_cl_off) c2_id 0) in *.
                                                                 fold len2 in Hlen2_b, Hend2.
                                                                 pose proof (dbwf_lcnt_bnd _ _ _ Hdbwf_v); pose proof (dbwf_len_lits _ _ _ Hdbwf_v).
                                                                 assert (Hlk_off2 : db_v.(l_cl_off) !! Z.to_nat c2_id = Some off2)
                                                                   by (apply lookup_lt_z_nth; pose proof (dbwf_len_off _ _ _ Hdbwf_v); lia).
                                                                 set (b0 := z_nth db_v.(l_db_lits) off2 0).
                                                                 set (b1 := z_nth db_v.(l_db_lits) (off2 + 1) 0).
                                                                 assert (Hlk_b0 : db_v.(l_db_lits) !! Z.to_nat off2 = Some b0)
                                                                   by (apply lookup_lt_z_nth; pose proof (dbwf_active _ _ _ Hdbwf_v c2_id Hc2_rng Hgb2_0) as [_ [_ [He2 _]]]; unfold len2 in Hl2_2; lia).
                                                                 assert (Hlk_b1 : db_v.(l_db_lits) !! Z.to_nat (off2 + 1) = Some b1)
                                                                   by (apply lookup_lt_z_nth; pose proof (dbwf_active _ _ _ Hdbwf_v c2_id Hc2_rng Hgb2_0) as [_ [_ [He2 _]]]; unfold len2 in Hl2_2; lia).
                                                                 assert (Hcl2_eq : clause_of_db db_v c2_id = [b0; b1]).
                                                                 { unfold clause_of_db; fold off2 len2; rewrite Hl2_2.
                                                                   exact (ib_z_slice_2 _ off2 b0 b1 Hoff2 Hlk_b0 Hlk_b1). }
                                                                 rewrite Hcl2_eq in Hcl2_v.
                                                                 inversion Hcl2_v as [| x0_2 l0_2 [Hvb0 _] Hcl2_tl]; subst x0_2 l0_2.
                                                                 inversion Hcl2_tl as [| x1_2 l1_2 [Hvb1 _] _]; subst x1_2 l1_2.
                                                                 assert (Hib_b0 : int_bound b0) by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
                                                                 assert (Hib_b1 : int_bound b1) by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
                                                                 pose proof (Hdb_ent_v c2_id Hc2_rng Hgb2_0) as Hent_c2; rewrite Hcl2_eq in Hent_c2.
                                                                 iStep (wp_decl_int_arr tu _ "off2"%pstring kernel_cls "cl_off"%pstring "c2"%pstring false)
                                                                   with "Hpoff Hloff Hc2 Hst";
                                                                   [discriminate | reflexivity | reflexivity | lia | exact Hlk_off2 |].
                                                                 iIntros (o2_p) "Hpoff Hloff Hc2 Hst Ho2".
                                                                 iStep (wp_decl_int_op_var_const tu _ "off2_1"%pstring "off2"%pstring Badd _ _
                                                                           o2_p 1 off2 1 (off2 + 1)) with "Ho2";
                                                                   [discriminate | reflexivity |
                                                                    unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
                                                                    unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
                                                                 iIntros (o21_p) "Ho2 Ho21".
                                                                 iStep (wp_decl_int_arr tu _ "b0"%pstring kernel_cls "db_lits"%pstring "off2"%pstring false)
                                                                   with "Hplits Hllits Ho2 Hst";
                                                                   [discriminate | reflexivity | reflexivity | lia | exact Hlk_b0 |].
                                                                 iIntros (b0_p) "Hplits Hllits Ho2 Hst Hb0".
                                                                 iStep (wp_decl_int_arr tu _ "b1"%pstring kernel_cls "db_lits"%pstring "off2_1"%pstring false)
                                                                   with "Hplits Hllits Ho21 Hst";
                                                                   [discriminate | reflexivity | reflexivity | lia | exact Hlk_b1 |].
                                                                 iIntros (b1_p) "Hplits Hllits Ho21 Hst Hb1".
                                                                 assert (Hpop_c2 : forall (fr2_n : Z),
                                                                   int_bound fr2_n -> ValidRepr fr2_n ->
                                                                   b1_p   |-> primR Tint 1$m (Vint b1) **
                                                                   b0_p   |-> primR Tint 1$m (Vint b0) **
                                                                   o21_p  |-> primR Tint 1$m (Vint (off2 + 1)) **
                                                                   o2_p   |-> primR Tint 1$m (Vint off2) **
                                                                   l2_p   |-> primR Tint 1$m (Vint len2) **
                                                                   gb2_p  |-> primR Tint 1$m (Vint garb2) **
                                                                   c2_p   |-> primR Tint 1$m (Vint c2_id) **
                                                                   oid2_p |-> primR Tint 1$m (Vint noid2) **
                                                                   g2_p   |-> primR Tint 1$m (Vint (g2 - 1)) **
                                                                   fr_p   |-> primR Tint 1$m (Vint fr2_n) **
                                                                   cand_p |-> primR Tint 1$m (Vint cand_z) **
                                                                   v_p    |-> primR Tint 1$m (Vint v) **
                                                                   this   |-> structR kernel_cls 1$m **
                                                                   this ,, _field (Field kernel_cls (field_name.Id "cl_off"))   |-> primR (Tptr Tint) 1$m (Vptr db_v.(p_cl_off)) **
                                                                   this ,, _field (Field kernel_cls (field_name.Id "cl_len"))   |-> primR (Tptr Tint) 1$m (Vptr db_v.(p_cl_len)) **
                                                                   this ,, _field (Field kernel_cls (field_name.Id "cl_garb"))  |-> primR (Tptr Tint) 1$m (Vptr db_v.(p_cl_garb)) **
                                                                   this ,, _field (Field kernel_cls (field_name.Id "db_lits"))  |-> primR (Tptr Tint) 1$m (Vptr db_v.(p_db_lits)) **
                                                                   db_v.(p_cl_off)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_v.(l_cl_off) **
                                                                   db_v.(p_cl_len)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_v.(l_cl_len) **
                                                                   db_v.(p_cl_garb) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_v.(l_cl_garb) **
                                                                   db_v.(p_db_lits) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_v.(l_db_lits) **
                                                                   this ,, _field (Field kernel_cls (field_name.Id "occ_cid"))  |-> primR (Tptr Tint) 1$m (Vptr o_v.(p_ocid)) **
                                                                   this ,, _field (Field kernel_cls (field_name.Id "occ_next")) |-> primR (Tptr Tint) 1$m (Vptr o_v.(p_onext)) **
                                                                   o_v.(p_ocid)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) o_v.(l_ocid) **
                                                                   o_v.(p_onext) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) o_v.(l_onext) **
                                                                   OutF_o2
                                                                   |-- wp_block tu (Rbind "b1"%pstring b1_p (Rbind "b0"%pstring b0_p (Rbind "off2_1"%pstring o21_p (Rbind "off2"%pstring o2_p ρ_e20))))
                                                                         []
                                                                         (Kdel_int b1_p (Kdel_int b0_p (Kdel_int o21_p (Kdel_int o2_p
                                                                           (Kseq (wp_block tu ρ_e20 []) (Kseq (wp_block tu ρ_e20 []) K_e20))))))).
                                                                 { intros fr2_n Hib_fr2n Hvr2n.
                                                                   iIntros "(Hb1 & Hb0 & Ho21 & Ho2 & Hrest2)".
                                                                   iApply wp_block_nil.
                                                                   iApply (Kdel_int_elim b1_p b1); [done|]. iFrame "Hb1".
                                                                   iApply (Kdel_int_elim b0_p b0); [done|]. iFrame "Hb0".
                                                                   iApply (Kdel_int_elim o21_p (off2 + 1)); [done|]. iFrame "Ho21".
                                                                   iApply (Kdel_int_elim o2_p off2); [done|]. iFrame "Ho2".
                                                                   iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kseq_elim_normal.
                                                                   iApply (Hend_o2 fr2_n Hib_fr2n Hvr2n with "Hrest2"). }
                                                                 (* `if (b0 == v) { if (b1 == -cand) found_repr = cand; } else if (b1 == v) { if (b0 == -cand) found_repr = cand; }` *)
                                                                 iStep (ib_wp_block_if_elif_r _ _ _ _ [] _ (bool_decide (b0 = v))
                                                                           (b0_p |-> primR Tint 1$m (Vint b0) ** v_p |-> primR Tint 1$m (Vint v)))
                                                                   with "Hb0 Hv";
                                                                   [intros ?; apply wp_cmp_locals; [reflexivity | reflexivity | exact Hib_b0 | exact Hib_v | reflexivity] |].
                                                                 iSplit; iIntros (Hb0_v) "[Hb0 Hv]".
                                                                 ++++ apply bool_decide_eq_true_1 in Hb0_v.
                                                                      iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (b1 = -cand_z))
                                                                                (b1_p |-> primR Tint 1$m (Vint b1) ** cand_p |-> primR Tint 1$m (Vint cand_z)))
                                                                        with "Hb1 Hcand";
                                                                        [intros ?; apply wp_cmp_local_neg_local;
                                                                           [reflexivity | reflexivity | exact Hib_b1 | exact Hib_cz | exact Hib_ncz | reflexivity] |].
                                                                      iSplit; iIntros (Hb1_nc) "[Hb1 Hcand]".
                                                                      **** apply bool_decide_eq_true_1 in Hb1_nc.
                                                                           assert (Hvr_cz : ValidRepr cand_z).
                                                                           { intros _. rewrite Hb0_v Hb1_nc in Hent_c2.
                                                                             refine (conj Hv_cz (conj Hcv_ne (conj Hel_cz (conj Hent_c2 Hent_nv_cz)))). }
                                                                           iStep (wp_stmt_set_local_var tu _ "found_repr"%pstring "cand"%pstring [] _ fr_p cand_p 1 fr2 cand_z)
                                                                             with "Hfr Hcand"; [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
                                                                           iIntros "Hfr Hcand". iApply wp_block_nil. iApply Kseq_elim_normal.
                                                                           iApply wp_block_nil. iApply Kseq_elim_normal.
                                                                           iApply (Hpop_c2 cand_z Hib_cz Hvr_cz); iFrame.
                                                                      **** iApply wp_block_nil. iApply Kseq_elim_normal.
                                                                           iApply (Hpop_c2 fr2 Hib_fr2 Hvr2); iFrame.
                                                                 ++++ iApply (ib_wp_if_skip_r _ _ _ [] _ (bool_decide (b1 = v))
                                                                                (b1_p |-> primR Tint 1$m (Vint b1) ** v_p |-> primR Tint 1$m (Vint v))
                                                                                with "[$Hb1 $Hv Hb0 Ho21 Ho2 Hl2 Hgb2 Hc2 Hoid2 Hg2 Hfr Hcand Hst Hpoff Hplen Hpgarb Hplits Hloff Hllen Hlgarb Hllits Hpoc Hpon Hloc Hlon Hout2]");
                                                                        [intros ?; apply wp_cmp_locals; [reflexivity | reflexivity | exact Hib_b1 | exact Hib_v | reflexivity] |].
                                                                      iSplit; iIntros (Hb1_v) "[Hb1 Hv]";
                                                                        [|iApply (Hpop_c2 fr2 Hib_fr2 Hvr2); iFrame].
                                                                      apply bool_decide_eq_true_1 in Hb1_v.
                                                                      iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (b0 = -cand_z))
                                                                                (b0_p |-> primR Tint 1$m (Vint b0) ** cand_p |-> primR Tint 1$m (Vint cand_z)))
                                                                        with "Hb0 Hcand";
                                                                        [intros ?; apply wp_cmp_local_neg_local;
                                                                           [reflexivity | reflexivity | exact Hib_b0 | exact Hib_cz | exact Hib_ncz | reflexivity] |].
                                                                      iSplit; iIntros (Hb0_nc) "[Hb0 Hcand]".
                                                                      **** apply bool_decide_eq_true_1 in Hb0_nc.
                                                                           assert (Hvr_cz : ValidRepr cand_z).
                                                                           { intros _. rewrite Hb0_nc Hb1_v in Hent_c2.
                                                                             refine (conj Hv_cz (conj Hcv_ne (conj Hel_cz (conj (ib_entails_swap_2 _ _ _ Hent_c2) Hent_nv_cz)))). }
                                                                           iStep (wp_stmt_set_local_var tu _ "found_repr"%pstring "cand"%pstring [] _ fr_p cand_p 1 fr2 cand_z)
                                                                             with "Hfr Hcand"; [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
                                                                           iIntros "Hfr Hcand". iApply wp_block_nil. iApply Kseq_elim_normal.
                                                                           iApply wp_block_nil. iApply Kseq_elim_normal.
                                                                           iApply (Hpop_c2 cand_z Hib_cz Hvr_cz); iFrame.
                                                                      **** iApply wp_block_nil. iApply Kseq_elim_normal.
                                                                           iApply (Hpop_c2 fr2 Hib_fr2 Hvr2); iFrame.
                                                        *** apply bool_decide_eq_false_1 in Hge2.
                                                            iExists false. iSplitR; [done|].
                                                            iApply (Hfinish_o2 oid2 g2 fr2 Hib_fr2 Hvr2); iFrame.
                                                    +++ (* Establish `I_o2`: *)
                                                        unfold I_o2, OutF_o2; iExists oid2_0, NO_v, fr1; iFrame; iPureIntro.
                                                        refine (conj Hoid2_0b (conj ltac:(lia) (conj Hib_fr1 (conj Hvr1 (conj (fun _ => ltac:(lia)) (or_introl ltac:(lia))))))). }
                                            (* Evaluate `if (a0 == -v) cand = a1; else if (a1 == -v) cand = a0;` and pass to `Hafter_cand`: *)
                                            iStep (ib_wp_block_if_elif_r _ _ _ _ _ _ (bool_decide (a0 = -v))
                                                      (a0_p |-> primR Tint 1$m (Vint a0) ** v_p |-> primR Tint 1$m (Vint v)))
                                              with "Ha0 Hv";
                                              [intros ?; apply wp_cmp_local_neg_local;
                                                 [reflexivity | reflexivity | exact Hib_a0 | exact Hib_v | exact Hib_nv | reflexivity] |].
                                            iSplit; iIntros (Ha0_nv) "[Ha0 Hv]".
                                            ****** apply bool_decide_eq_true_1 in Ha0_nv.
                                                   iStep (wp_stmt_set_local_var tu _ "cand"%pstring "a1"%pstring [] _ cand_p a1_p 1 0 a1)
                                                     with "Hcand Ha1"; [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
                                                   iIntros "Hcand Ha1". iApply wp_block_nil. iApply Kseq_elim_normal.
                                                   iApply (Hafter_cand a1 Hib_a1);
                                                     [intros _; rewrite Ha0_nv in Hent_c1; refine (conj Hva1 (conj Hela1 Hent_c1)) | iFrame].
                                            ****** iApply (ib_wp_if_skip_r _ _ _ _ _ (bool_decide (a1 = -v))
                                                             (a1_p |-> primR Tint 1$m (Vint a1) ** v_p |-> primR Tint 1$m (Vint v))
                                                             with "[$Ha1 $Hv Hcand Ha0 Ho11 Ho1 Hl1 Hgb1 Hc1 Hoid1 Hg1 Hfr Hst Hcore Hpoff Hplen Hpgarb Hplits Hloff Hllen Hlgarb Hllits Hno Hpoh Hpoc Hpon Hloh Hloc Hlon Hout1]");
                                                     [intros ?; apply wp_cmp_local_neg_local;
                                                        [reflexivity | reflexivity | exact Hib_a1 | exact Hib_v | exact Hib_nv | reflexivity] |].
                                                   iSplit; iIntros (Ha1_nv) "[Ha1 Hv]".
                                                   ------- apply bool_decide_eq_true_1 in Ha1_nv.
                                                           iStep (wp_stmt_set_local_var tu _ "cand"%pstring "a0"%pstring [] _ cand_p a0_p 1 0 a0)
                                                             with "Hcand Ha0"; [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
                                                           iIntros "Hcand Ha0". iApply wp_block_nil. iApply Kseq_elim_normal.
                                                           iApply (Hafter_cand a0 Hib_a0);
                                                             [intros _; rewrite Ha1_nv in Hent_c1; refine (conj Hva0 (conj Hela0 (ib_entails_swap_2 _ _ _ Hent_c1))) | iFrame].
                                                   ------- iApply (Hafter_cand 0 int_bound_0 (fun Hb => ltac:(congruence))); iFrame.
                                ----- apply bool_decide_eq_false_1 in Hge1.
                                      iExists false. iSplitR; [done|].
                                      iApply (Hafter_oid1 oid1 g1 fr1 Hoid1_b Hg1_b Hib_fr1 Hvr1); iFrame.
                           **** (* Establish `I_o1`: *)
                                unfold I_o1, OutF_o1; iExists oid1_0, NO_v, 0; iFrame; iPureIntro.
                                refine (conj Hoid1_0b (conj ltac:(lia) (conj int_bound_0
                                         (conj (fun Hb => ltac:(congruence))
                                         (conj (fun _ => ltac:(lia)) (or_introl ltac:(lia))))))).
                   --- iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply (Kdel_int_elim cel_p (e_v.(ke_num_ext_lits) + 4)); [done|]. iFrame "Hcel".
                       iApply (Kdel_int_elim ce_p (e_v.(ke_num_ext) + 2)); [done|]. iFrame "Hce".
                       iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kseq_elim_normal.
                       iApply (Hnext_v kd_v Hinv_v Hmv_v Hnu_v Hlvl_v Hrrem_v Hconf_v Haowf_v).
                       unfold kernel_rawR, extR; iFrame.
                ** iApply wp_block_nil.
                   iApply (Kdel_int_elim cel_p (e_v.(ke_num_ext_lits) + 4)); [done|]. iFrame "Hcel".
                   iApply (Kdel_int_elim ce_p (e_v.(ke_num_ext) + 2)); [done|]. iFrame "Hce".
                   iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kseq_elim_normal.
                   iApply (Hnext_v kd_v Hinv_v Hmv_v Hnu_v Hlvl_v Hrrem_v Hconf_v Haowf_v).
                   unfold kernel_rawR, extR; iFrame.
          -- (* Establish `I_v`: *)
             unfold I_v; iExists kd2, 1; iFrame; iPureIntro; simpl.
             rewrite Hmv1 in Haowf2; rewrite Hmv1 Hh1.
             refine (conj ltac:(lia) (conj ltac:(lia) (conj Hinv2 (conj eq_refl
                      (conj Hu1 (conj Hlvl1 (conj eq_refl (conj eq_refl Haowf2)))))))).
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** *** 3.5 `CdclKernel::subsume_round()` (`wp_m_subsume_round`)            *)
  (* ------------------------------------------------------------------------ *)

  Local Lemma ib_NoDup_map_filter {A B : Type} (f : A -> B) (p : A -> bool) (xs : list A) :
    NoDup (List.map f xs) ->
    NoDup (List.map f (List.filter p xs)).
  Proof.
    induction xs as [|a xs IH]; simpl; intros Hnd; [constructor|].
    inversion Hnd as [| ? ? Hna Hnd_tl]; subst.
    destruct (p a) eqn:Hpa; simpl; [|exact (IH Hnd_tl)].
    constructor; [|exact (IH Hnd_tl)].
    intros Hin; apply in_map_iff in Hin as [x [Hfx Hx]].
    apply filter_In in Hx as [Hx _].
    apply Hna, in_map_iff; exists x; refine (conj Hfx Hx).
  Qed.

  Local Lemma ib_forward_subsume_preserves_inv
      (F_orig : SatModel.cnf) (kd : KernelData) (c1 c2 : Z) :
    KernelInv F_orig kd ->
    kd.(kd_core).(kc_unsat) = false ->
    SimplifiedInv kd ->
    0 <= c1 < kd.(kd_db).(kdb_num_clauses) ->
    0 <= c2 < kd.(kd_db).(kdb_num_clauses) ->
    c2 <> c1 ->
    z_nth kd.(kd_db).(l_cl_garb) c1 1 = 0 ->
    z_nth kd.(kd_db).(l_cl_garb) c2 1 = 0 ->
    incl (clause_of_db kd.(kd_db) c1) (clause_of_db kd.(kd_db) c2) ->
    let db0 := kd.(kd_db) in
    let red' :=
      if Z.eqb (z_nth db0.(l_cl_red) c2 1) 0
      then <[Z.to_nat c1 := 0]> db0.(l_cl_red)
      else db0.(l_cl_red) in
    let db' :=
      {| kdb_num_clauses := db0.(kdb_num_clauses);
         kdb_clause_cap  := db0.(kdb_clause_cap);
         kdb_num_lits    := db0.(kdb_num_lits);
         kdb_lits_cap    := db0.(kdb_lits_cap);
         p_cl_off  := db0.(p_cl_off);  l_cl_off  := db0.(l_cl_off);
         p_cl_len  := db0.(p_cl_len);  l_cl_len  := db0.(l_cl_len);
         p_cl_red  := db0.(p_cl_red);  l_cl_red  := red';
         p_cl_garb := db0.(p_cl_garb); l_cl_garb := <[Z.to_nat c2 := 1]> db0.(l_cl_garb);
         p_cl_glue := db0.(p_cl_glue); l_cl_glue := db0.(l_cl_glue);
         p_cl_pos  := db0.(p_cl_pos);  l_cl_pos  := db0.(l_cl_pos);
         p_remap   := db0.(p_remap);   l_remap   := db0.(l_remap);
         p_db_lits := db0.(p_db_lits); l_db_lits := db0.(l_db_lits) |} in
    let kd' :=
      {| kd_core  := kd.(kd_core);
         kd_heur  := kd.(kd_heur);
         kd_db    := db';
         kd_watch := kd.(kd_watch);
         kd_occ   := kd.(kd_occ);
         kd_ext   := kd.(kd_ext) |} in
    KernelInv F_orig kd' /\
    SimplifiedInv kd'.
  Proof.
    intros Hinv Hnu Hsi Hc1 Hc2 Hne Hg1 Hg2 Hincl db0 red' db' kd'.
    fold db0 in Hc1, Hc2, Hg1, Hg2, Hincl.
    destruct Hsi as (Hlvl0 & Hprop & Hcl_si).
    pose proof (kinv_db F_orig kd Hinv) as Hdb0; fold db0 in Hdb0.
    pose proof (dbwf_cnt_bnd  _ _ _ Hdb0).
    pose proof (dbwf_len_red  _ _ _ Hdb0).
    pose proof (dbwf_len_garb _ _ _ Hdb0).
    set (db_mid :=
      {| kdb_num_clauses := db0.(kdb_num_clauses);
         kdb_clause_cap  := db0.(kdb_clause_cap);
         kdb_num_lits    := db0.(kdb_num_lits);
         kdb_lits_cap    := db0.(kdb_lits_cap);
         p_cl_off  := db0.(p_cl_off);  l_cl_off  := db0.(l_cl_off);
         p_cl_len  := db0.(p_cl_len);  l_cl_len  := db0.(l_cl_len);
         p_cl_red  := db0.(p_cl_red);  l_cl_red  := red';
         p_cl_garb := db0.(p_cl_garb); l_cl_garb := db0.(l_cl_garb);
         p_cl_glue := db0.(p_cl_glue); l_cl_glue := db0.(l_cl_glue);
         p_cl_pos  := db0.(p_cl_pos);  l_cl_pos  := db0.(l_cl_pos);
         p_remap   := db0.(p_remap);   l_remap   := db0.(l_remap);
         p_db_lits := db0.(p_db_lits); l_db_lits := db0.(l_db_lits) |}).
    set (kd_mid :=
      {| kd_core := kd.(kd_core); kd_heur := kd.(kd_heur); kd_db := db_mid;
         kd_watch := kd.(kd_watch); kd_occ := kd.(kd_occ); kd_ext := kd.(kd_ext) |}).
    assert (Hinv_mid : KernelInv F_orig kd_mid).
    { unfold kd_mid, db_mid, red'.
      destruct (Z.eqb (z_nth db0.(l_cl_red) c2 1) 0).
      - exact (proj2 (kernel_promote_irred_preserves_inv F_orig kd c1 Hinv Hnu Hc1 Hg1)).
      - destruct kd as [? ? [] ? ? ?]; exact Hinv. }
    assert (Hinv' : KernelInv F_orig kd').
    { refine (proj2 (kernel_mark_garb_entailed_preserves_inv F_orig kd_mid c2 Hinv_mid Hnu Hlvl0 Hc2 Hg2 _)).
      intros Hr2_mid V HV'.
      simpl in Hr2_mid; unfold red' in Hr2_mid.
      assert (Hr1_0 : z_nth red' c1 1 = 0).
      { unfold red' in Hr2_mid |- *.
        destruct (Z.eqb (z_nth db0.(l_cl_red) c2 1) 0) eqn:Heqb2;
          [apply z_nth_insert_eq; lia | apply Z.eqb_neq in Heqb2; exfalso; exact (Heqb2 Hr2_mid)]. }
      assert (Hc1_irr : In (clause_of_db db' c1) (F_irred_of kd')).
      { unfold F_irred_of; apply in_or_app; right.
        apply ib_in_active_irred_clauses_iff; exists c1; simpl.
        split; [exact Hc1 | split; [rewrite z_nth_insert_ne; [exact Hg1 | lia..] | refine (conj Hr1_0 eq_refl)]]. }
      unfold SatModel.sat_cnf in HV'; rewrite List.Forall_forall in HV'.
      pose proof (HV' _ Hc1_irr) as Hsat1.
      unfold SatModel.sat_clause in Hsat1 |- *; rewrite !Exists_exists in Hsat1 *.
      destruct Hsat1 as [x [Hx Hevx]]; exists x; refine (conj (Hincl x Hx) Hevx). }
    split; [exact Hinv'|].
    unfold SimplifiedInv; simpl; refine (conj Hlvl0 (conj Hprop _)).
    intros j Hj Hgj; destruct (Z.eq_dec j c2) as [-> | Hne_jc2];
      [rewrite z_nth_insert_eq in Hgj; lia | rewrite z_nth_insert_ne in Hgj; [exact (Hcl_si j Hj Hgj) | lia..]].
  Qed.

  Local Lemma ib_ssr_entails_and_nonempty
      (F_orig : SatModel.cnf) (kd : KernelData) (c1 c2 : Z) :
    KernelInv F_orig kd ->
    kd.(kd_core).(kc_unsat) = false ->
    SimplifiedInv kd ->
    0 <= c1 < kd.(kd_db).(kdb_num_clauses) ->
    0 <= c2 < kd.(kd_db).(kdb_num_clauses) ->
    z_nth kd.(kd_db).(l_cl_garb) c1 1 = 0 ->
    z_nth kd.(kd_db).(l_cl_garb) c2 1 = 0 ->
    let db    := kd.(kd_db) in
    let off1  := z_nth db.(l_cl_off) c1 0 in
    let len1  := z_nth db.(l_cl_len) c1 0 in
    let pivot := z_nth db.(l_db_lits) off1 0 in
    let cl2   := clause_of_db db c2 in
    let written := List.filter (fun l => negb (Z.eqb l (-pivot))) cl2 in
    (forall j : Z, 1 <= j < len1 -> In (z_nth db.(l_db_lits) (off1 + j) 0) cl2) ->
    (1 <= length written)%nat /\
    SatModel.entails (F_irred_of kd) written /\
    NoDup (List.map SatModel.lit_var written) /\
    List.Forall (fun l => assign_of_core kd.(kd_core) l = 0) written.
  Proof.
    intros Hinv Hnu [_ [_ Hcl_si]] Hc1 Hc2 Hg1 Hg2 db off1 len1 pivot cl2 written Hrest_in.
    fold db in Hc1, Hc2, Hg1, Hg2.
    pose proof (kinv_db F_orig kd Hinv) as Hdb; fold db in Hdb.
    pose proof (dbwf_cnt_bnd _ _ _ Hdb) as Hcnt_b0; pose proof (dbwf_lcnt_bnd _ _ _ Hdb); pose proof (dbwf_len_lits _ _ _ Hdb).
    destruct (dbwf_active _ _ _ Hdb c1 Hc1 Hg1) as [Hoff1 [Hlen1 [Hend1 Hcl1_v]]].
    fold off1 len1 in Hoff1, Hlen1, Hend1.
    destruct (Hcl_si c1 Hc1 Hg1) as [Hnd1 _].
    destruct (Hcl_si c2 Hc2 Hg2) as [Hnd2 Hfa2].
    set (cl1 := clause_of_db db c1) in *.
    assert (Hlen_cl1 : length cl1 = Z.to_nat len1)
      by (unfold cl1, clause_of_db; fold off1 len1; apply z_slice_length; lia).
    assert (Hcl1_lk : forall j : Z, 0 <= j < len1 ->
      cl1 !! Z.to_nat j = Some (z_nth db.(l_db_lits) (off1 + j) 0)).
    { intros j Hj; unfold cl1, clause_of_db; fold off1 len1; unfold z_slice.
      rewrite lookup_take_lt; [|lia]; rewrite lookup_drop.
      replace (Z.to_nat off1 + Z.to_nat j)%nat with (Z.to_nat (off1 + j)) by lia.
      apply lookup_lt_z_nth; lia. }
    assert (Hcl1_0 : cl1 !! 0%nat = Some pivot)
      by (pose proof (Hcl1_lk 0 ltac:(lia)) as Hlk0; replace (off1 + 0) with off1 in Hlk0 by lia; exact Hlk0).
    assert (Hv_piv : CdclModel.valid_lit_n kd.(kd_core).(kc_max_var) pivot).
    { rewrite List.Forall_forall in Hcl1_v; apply Hcl1_v, In_iff_lookup; exists 0%nat; exact Hcl1_0. }
    assert (Hvar_npiv : SatModel.lit_var (-pivot) = SatModel.lit_var pivot)
      by (unfold SatModel.lit_var; lia).
    assert (Hidx_not_npiv : forall j : Z, 1 <= j < len1 ->
      z_nth db.(l_db_lits) (off1 + j) 0 <> -pivot).
    { intros j Hj Heq.
      pose proof (Hcl1_lk j ltac:(lia)) as Hlk_j.
      assert (Hmap0 : List.map SatModel.lit_var cl1 !! 0%nat = Some (SatModel.lit_var pivot))
        by (rewrite list_lookup_fmap Hcl1_0; reflexivity).
      assert (Hmapj : List.map SatModel.lit_var cl1 !! Z.to_nat j = Some (SatModel.lit_var pivot))
        by (rewrite list_lookup_fmap Hlk_j Heq; cbn; rewrite Hvar_npiv; reflexivity).
      fold db in Hnd1; fold cl1 in Hnd1.
      destruct (List.map SatModel.lit_var cl1) as [|v0 vs]; [discriminate|].
      inversion Hmap0; subst v0; inversion Hnd1 as [| ? ? Hnin0 _]; subst.
      destruct (Z.to_nat j) as [|jz] eqn:Hjz; [lia|].
      simpl in Hmapj; apply Hnin0, In_iff_lookup; exists jz; exact Hmapj. }
    split.
    - set (q1 := z_nth db.(l_db_lits) (off1 + 1) 0).
      assert (Hq1_in : In q1 written).
      { unfold written; apply filter_In; split; [exact (Hrest_in 1 ltac:(lia))|].
        apply negb_true_iff, Z.eqb_neq, (Hidx_not_npiv 1 ltac:(lia)). }
      destruct written as [|w ws]; [inversion Hq1_in | simpl; lia].
    - split.
      + destruct (ksi_active F_orig kd (kinv_sem F_orig kd Hinv) Hnu) as [_ [Hdb_ent _]].
        intros V HV.
        pose proof (Hdb_ent c1 Hc1 Hg1 V HV) as Hs1; fold cl1 in Hs1.
        pose proof (Hdb_ent c2 Hc2 Hg2 V HV) as Hs2; fold cl2 in Hs2.
        unfold SatModel.sat_clause in Hs1, Hs2 |- *; rewrite !Exists_exists in Hs1 Hs2 *.
        destruct (SatModel.eval_lit V (-pivot)) eqn:Hev_np.
        * pose proof (SatModel.eval_lit_neg V pivot (proj1 Hv_piv)) as Hneg.
          unfold SatModel.lit_neg in Hneg; rewrite Hneg in Hev_np.
          assert (Hev_p : SatModel.eval_lit V pivot = false)
            by (destruct (SatModel.eval_lit V pivot); simpl in Hev_np; congruence).
          destruct Hs1 as [x [Hx_in Hev_x]].
          apply In_iff_lookup in Hx_in as [idx Hidx].
          pose proof (lookup_lt_Some _ _ _ Hidx) as Hidx_lt; rewrite Hlen_cl1 in Hidx_lt.
          destruct idx as [|idx'];
            [rewrite Hcl1_0 in Hidx; inversion Hidx; subst x; congruence|].
          set (j := Z.of_nat (S idx')).
          pose proof (Hcl1_lk j ltac:(unfold j; lia)) as Hlk_j.
          replace (Z.to_nat j) with (S idx') in Hlk_j by (unfold j; lia).
          rewrite Hidx in Hlk_j; inversion Hlk_j as [Hx_eq].
          exists x; split; [|exact Hev_x].
          unfold written; apply filter_In; split;
            [rewrite Hx_eq; exact (Hrest_in j ltac:(unfold j; lia)) |
             apply negb_true_iff, Z.eqb_neq; rewrite Hx_eq; exact (Hidx_not_npiv j ltac:(unfold j; lia))].
        * destruct Hs2 as [x [Hx_in Hev_x]].
          exists x; split; [|exact Hev_x].
          unfold written; apply filter_In; split; [exact Hx_in|].
          apply negb_true_iff, Z.eqb_neq; intros ->; congruence.
      + split; [exact (ib_NoDup_map_filter _ _ _ Hnd2)|].
        apply List.Forall_forall; intros l Hl.
        unfold written in Hl; apply filter_In in Hl as [Hl _].
        rewrite List.Forall_forall in Hfa2; exact (Hfa2 l Hl).
  Qed.

  (** Shared nested literal-inclusion scan loop used in both forward subsumption
      (`flag_nm = "all_in"`, `k1_init = 0`) and SSR (`flag_nm = "rest_in"`, `k1_init = 1`): *)
  Local Lemma ib_wp_subclause_scan_loop (ρ : region) (flag_nm : ident)
      (ss : list Stmt) (K : Kpred)
      (this flag_p k1_p len1_p off1_p len2_p off2_p lits_p : ptr)
      (k1_init len1 off1 len2 off2 : Z) (lits : list Z) :
    _this ρ = this ->
    _local ρ flag_nm        = flag_p ->
    _local ρ "k1"%pstring   = k1_p ->
    _local ρ "len1"%pstring = len1_p ->
    _local ρ "off1"%pstring = off1_p ->
    _local ρ "len2"%pstring = len2_p ->
    _local ρ "off2"%pstring = off2_p ->
    flag_nm <> "idx1"%pstring ->
    flag_nm <> "lit1"%pstring ->
    flag_nm <> "found"%pstring ->
    flag_nm <> "k2"%pstring ->
    0 <= k1_init <= len1 ->
    2 <= len1 <= MAX_KERNEL_VARS + 1 ->
    2 <= len2 <= MAX_KERNEL_VARS + 1 ->
    0 <= off1 -> off1 + len1 <= Z.of_nat (length lits) ->
    0 <= off2 -> off2 + len2 <= Z.of_nat (length lits) ->
    Z.of_nat (length lits) <= MAX_ARENA_CAP ->
    List.Forall int_bound lits ->
    flag_p |-> primR Tbool 1$m (Vbool true) **
    k1_p   |-> primR Tint 1$m (Vint k1_init) **
    len1_p |-> primR Tint 1$m (Vint len1) **
    off1_p |-> primR Tint 1$m (Vint off1) **
    len2_p |-> primR Tint 1$m (Vint len2) **
    off2_p |-> primR Tint 1$m (Vint off2) **
    this   |-> structR kernel_cls 1$m **
    this ,, _field (Field kernel_cls (field_name.Id "db_lits")) |-> primR (Tptr Tint) 1$m (Vptr lits_p) **
    lits_p |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) lits **
    (Forall flag_fin : bool,
       [| flag_fin = true ->
          forall j : Z, k1_init <= j < len1 ->
            In (z_nth lits (off1 + j) 0) (z_slice lits off2 len2) |] -*
       flag_p |-> primR Tbool 1$m (Vbool flag_fin) -*
       k1_p   |-> primR Tint 1$m (Vint len1) -*
       len1_p |-> primR Tint 1$m (Vint len1) -*
       off1_p |-> primR Tint 1$m (Vint off1) -*
       len2_p |-> primR Tint 1$m (Vint len2) -*
       off2_p |-> primR Tint 1$m (Vint off2) -*
       this   |-> structR kernel_cls 1$m -*
       this ,, _field (Field kernel_cls (field_name.Id "db_lits")) |-> primR (Tptr Tint) 1$m (Vptr lits_p) -*
       lits_p |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) lits -*
       wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Swhile None
             (Ebinop Blt (Ecast Cl2r (Evar "k1"%pstring Tint)) (Ecast Cl2r (Evar "len1"%pstring Tint)) Tbool)
             (Sseq [Sdecl [Dvar "idx1"%pstring Tint (Some (Ebinop Badd (Ecast Cl2r (Evar "off1"%pstring Tint)) (Ecast Cl2r (Evar "k1"%pstring Tint)) Tint))];
                    Sdecl [Dvar "lit1"%pstring Tint (Some (Ecast Cl2r (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "db_lits") false (Tptr Tint))) (Ecast Cl2r (Evar "idx1"%pstring Tint)) Tint)))];
                    Sdecl [Dvar "found"%pstring Tbool (Some (Ebool false))];
                    Sdecl [Dvar "k2"%pstring Tint (Some (Eint 0 Tint))];
                    Swhile None
                      (Ebinop Blt (Ecast Cl2r (Evar "k2"%pstring Tint)) (Ecast Cl2r (Evar "len2"%pstring Tint)) Tbool)
                      (Sseq [Sdecl [Dvar "idx2"%pstring Tint (Some (Ebinop Badd (Ecast Cl2r (Evar "off2"%pstring Tint)) (Ecast Cl2r (Evar "k2"%pstring Tint)) Tint))];
                             Sdecl [Dvar "lit2"%pstring Tint (Some (Ecast Cl2r (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "db_lits") false (Tptr Tint))) (Ecast Cl2r (Evar "idx2"%pstring Tint)) Tint)))];
                             Sif None None
                               (Ebinop Beq (Ecast Cl2r (Evar "lit2"%pstring Tint)) (Ecast Cl2r (Evar "lit1"%pstring Tint)) Tbool)
                               (Sseq [Sexpr (Eassign (Evar "found"%pstring Tbool) (Ebool true) Tbool)]) Sskip;
                             Sexpr (Eassign (Evar "k2"%pstring Tint) (Ebinop Badd (Ecast Cl2r (Evar "k2"%pstring Tint)) (Eint 1 Tint) Tint) Tint)]);
                    Sif None None
                      (Eunop Unot (Ecast Cl2r (Evar "found"%pstring Tbool)) Tbool)
                      (Sseq [Sexpr (Eassign (Evar flag_nm Tbool) (Ebool false) Tbool)]) Sskip;
                    Sexpr (Eassign (Evar "k1"%pstring Tint) (Ebinop Badd (Ecast Cl2r (Evar "k1"%pstring Tint)) (Eint 1 Tint) Tint) Tint)]) :: ss) K.
  Proof.
    intros Hth Hlfl Hlk1 Hll1 Hlo1 Hll2 Hlo2 Hne_i1 Hne_l1 Hne_fd Hne_k2
           Hk1_b Hl1_b Hl2_b Ho1 Ho1e Ho2 Ho2e Hll_cap Hib_lits.
    iIntros "(Hfl & Hk1 & Hlen1 & Hoff1 & Hlen2 & Hoff2 & Hst & Hplits & Hllits & Hnext)".
    set (I_k1 := fun (rk1 : nat) =>
      (Exists (k1 : Z) (fl_b : bool),
         [| k1 = len1 - Z.of_nat rk1 /\ k1_init <= k1 <= len1 /\
            (fl_b = true ->
             forall j : Z, k1_init <= j < k1 ->
               In (z_nth lits (off1 + j) 0) (z_slice lits off2 len2)) |] **
         flag_p |-> primR Tbool 1$m (Vbool fl_b) **
         k1_p   |-> primR Tint 1$m (Vint k1) **
         len1_p |-> primR Tint 1$m (Vint len1) **
         off1_p |-> primR Tint 1$m (Vint off1) **
         len2_p |-> primR Tint 1$m (Vint len2) **
         off2_p |-> primR Tint 1$m (Vint off2) **
         this   |-> structR kernel_cls 1$m **
         this ,, _field (Field kernel_cls (field_name.Id "db_lits")) |-> primR (Tptr Tint) 1$m (Vptr lits_p) **
         lits_p |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) lits **
         (Forall flag_fin : bool,
            [| flag_fin = true ->
               forall j : Z, k1_init <= j < len1 ->
                 In (z_nth lits (off1 + j) 0) (z_slice lits off2 len2) |] -*
            flag_p |-> primR Tbool 1$m (Vbool flag_fin) -*
            k1_p   |-> primR Tint 1$m (Vint len1) -*
            len1_p |-> primR Tint 1$m (Vint len1) -*
            off1_p |-> primR Tint 1$m (Vint off1) -*
            len2_p |-> primR Tint 1$m (Vint len2) -*
            off2_p |-> primR Tint 1$m (Vint off2) -*
            this   |-> structR kernel_cls 1$m -*
            this ,, _field (Field kernel_cls (field_name.Id "db_lits")) |-> primR (Tptr Tint) 1$m (Vptr lits_p) -*
            lits_p |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) lits -*
            wp_block tu ρ ss K))%I).
    iApply (wp_block_while_fuel tu _ _ _ _ _ I_k1 (Z.to_nat (len1 - k1_init))
              with "[Hfl Hk1 Hlen1 Hoff1 Hlen2 Hoff2 Hst Hplits Hllits Hnext]").
    - unfold I_k1.
      iDestruct 1 as (k1 fl_b (Hk1_eq & Hk1_rng & Hfl_ok))
        "(Hfl & Hk1 & Hlen1 & Hoff1 & Hlen2 & Hoff2 & Hst & Hplits & Hllits & Hnext)".
      replace k1 with len1 in * by lia; clear k1 Hk1_eq Hk1_rng.
      iStep (wp_cmp_locals tu _ Blt "k1"%pstring "len1"%pstring k1_p len1_p 1 1 len1 len1 false)
        with "Hk1 Hlen1";
        [exact Hlk1 | exact Hll1 |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
      iIntros (ft1 Hft1) "[Hk1 Hlen1]". iSplitR; [done|].
      iApply ("Hnext" $! fl_b Hfl_ok with "Hfl Hk1 Hlen1 Hoff1 Hlen2 Hoff2 Hst Hplits Hllits").
    - intros rk1'. unfold I_k1.
      iDestruct 1 as (k1 fl_b (Hk1_eq & Hk1_rng & Hfl_ok))
        "(Hfl & Hk1 & Hlen1 & Hoff1 & Hlen2 & Hoff2 & Hst & Hplits & Hllits & Hnext)".
      assert (Hk1_lt : k1_init <= k1 < len1) by lia.
      iStep (wp_cmp_locals tu _ Blt "k1"%pstring "len1"%pstring k1_p len1_p 1 1 k1 len1 true)
        with "Hk1 Hlen1";
        [exact Hlk1 | exact Hll1 |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
      iIntros (ft1 Hft1) "[Hk1 Hlen1]". iExists true. iSplitR; [done|].
      set (idx1 := off1 + k1).
      set (lit1 := z_nth lits idx1 0).
      assert (Hlk_idx1 : lits !! Z.to_nat idx1 = Some lit1) by (apply lookup_lt_z_nth; unfold idx1; lia).
      assert (Hib_lit1 : int_bound lit1) by (unfold lit1; eapply Forall_z_nth; [exact Hib_lits | unfold idx1; lia]).
      iStep (wp_decl_int_op_vars tu _ "idx1"%pstring "off1"%pstring "k1"%pstring Badd _ _
                off1_p k1_p 1 1 off1 k1 idx1) with "Hoff1 Hk1";
        [discriminate | discriminate | exact Hlo1 | exact Hlk1 |
         unfold int_bound, MAX_ARENA_CAP in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold idx1, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
      iIntros (idx1_p) "Hoff1 Hk1 Hidx1".
      iStep (wp_decl_int_arr tu _ "lit1"%pstring kernel_cls "db_lits"%pstring "idx1"%pstring false)
        with "Hplits Hllits Hidx1 Hst";
        [discriminate | exact Hth | reflexivity | unfold idx1; lia | exact Hlk_idx1 |].
      iIntros (lit1_p) "Hplits Hllits Hidx1 Hst Hlit1".
      iApply (wp_decl_bool_const tu); iIntros (fd_p) "Hfd".
      iApply (wp_decl_int_const tu); [exact int_bound_0|]. iIntros (k2_p) "Hk2".
      set (ρ_in := Rbind "k2"%pstring k2_p (Rbind "found"%pstring fd_p
                     (Rbind "lit1"%pstring lit1_p (Rbind "idx1"%pstring idx1_p ρ)))).
      assert (Hth_in : _this ρ_in = this) by exact Hth.
      assert (Hlfl_in : _local ρ_in flag_nm = flag_p)
        by (unfold ρ_in, _local in *; cbn [get_location]; repeat (case_decide; [congruence|]); exact Hlfl).
      assert (Hlk1_in : _local ρ_in "k1"%pstring = k1_p)
        by (unfold ρ_in, _local in *; cbn [get_location]; repeat (case_decide; [discriminate|]); exact Hlk1).
      assert (Hll2_in : _local ρ_in "len2"%pstring = len2_p)
        by (unfold ρ_in, _local in *; cbn [get_location]; repeat (case_decide; [discriminate|]); exact Hll2).
      assert (Hlo2_in : _local ρ_in "off2"%pstring = off2_p)
        by (unfold ρ_in, _local in *; cbn [get_location]; repeat (case_decide; [discriminate|]); exact Hlo2).
      set (I_k2 := fun (rk2 : nat) =>
        (Exists (k2 : Z) (fd_b : bool),
           [| k2 = len2 - Z.of_nat rk2 /\ 0 <= k2 <= len2 /\
              (fd_b = true -> In lit1 (z_slice lits off2 len2)) |] **
           k2_p   |-> primR Tint 1$m (Vint k2) **
           fd_p   |-> primR Tbool 1$m (Vbool fd_b) **
           lit1_p |-> primR Tint 1$m (Vint lit1) **
           idx1_p |-> primR Tint 1$m (Vint idx1) **
           flag_p |-> primR Tbool 1$m (Vbool fl_b) **
           k1_p   |-> primR Tint 1$m (Vint k1) **
           len1_p |-> primR Tint 1$m (Vint len1) **
           off1_p |-> primR Tint 1$m (Vint off1) **
           len2_p |-> primR Tint 1$m (Vint len2) **
           off2_p |-> primR Tint 1$m (Vint off2) **
           this   |-> structR kernel_cls 1$m **
           this ,, _field (Field kernel_cls (field_name.Id "db_lits")) |-> primR (Tptr Tint) 1$m (Vptr lits_p) **
           lits_p |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) lits **
           (Forall flag_fin : bool,
              [| flag_fin = true ->
                 forall j : Z, k1_init <= j < len1 ->
                   In (z_nth lits (off1 + j) 0) (z_slice lits off2 len2) |] -*
              flag_p |-> primR Tbool 1$m (Vbool flag_fin) -*
              k1_p   |-> primR Tint 1$m (Vint len1) -*
              len1_p |-> primR Tint 1$m (Vint len1) -*
              off1_p |-> primR Tint 1$m (Vint off1) -*
              len2_p |-> primR Tint 1$m (Vint len2) -*
              off2_p |-> primR Tint 1$m (Vint off2) -*
              this   |-> structR kernel_cls 1$m -*
              this ,, _field (Field kernel_cls (field_name.Id "db_lits")) |-> primR (Tptr Tint) 1$m (Vptr lits_p) -*
              lits_p |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) lits -*
              wp_block tu ρ ss K))%I).
      iApply (wp_block_while_fuel tu _ _ _ _ _ I_k2 (Z.to_nat len2)
                with "[Hk2 Hfd Hlit1 Hidx1 Hfl Hk1 Hlen1 Hoff1 Hlen2 Hoff2 Hst Hplits Hllits Hnext]").
      + (* Base `k2 = len2`: `if (!found) flag_nm = false; k1 = k1 + 1;` *)
        unfold I_k2.
        iDestruct 1 as (k2 fd_b (Hk2_eq & Hk2_rng & Hfd_ok))
          "(Hk2 & Hfd & Hlit1 & Hidx1 & Hfl & Hk1 & Hlen1 & Hoff1 & Hlen2 & Hoff2 & Hst & Hplits & Hllits & Hnext)".
        replace k2 with len2 in * by lia; clear k2 Hk2_eq Hk2_rng.
        iStep (wp_cmp_locals tu _ Blt "k2"%pstring "len2"%pstring k2_p len2_p 1 1 len2 len2 false)
          with "Hk2 Hlen2";
          [reflexivity | exact Hll2_in |
           unfold int_bound, MAX_KERNEL_VARS in *; lia |
           unfold int_bound, MAX_KERNEL_VARS in *; lia |
           unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
        iIntros (ft2 Hft2) "[Hk2 Hlen2]". iSplitR; [done|].
        iStep (wp_block_if_then_r tu _ _ _ _ _ (negb fd_b)
                  (fd_p |-> primR Tbool 1$m (Vbool fd_b))) with "Hfd";
          [intros ?; apply wp_cmp_not_local_bool; reflexivity |].
        iSplit; iIntros (Hnfd) "Hfd".
        * iStep (wp_stmt_set_local_bool tu _ flag_nm [] _ flag_p fl_b false) with "Hfl";
            [exact cadical_tu_cpp17 | exact Hlfl_in |].
          iIntros "Hfl". iApply wp_block_nil. iApply Kseq_elim_normal.
          iStep (wp_stmt_op_local_const tu _ "k1"%pstring Badd [] _ k1_p k1 1 (k1 + 1)) with "Hk1";
            [exact cadical_tu_cpp17 | exact Hlk1_in |
             unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
             unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
          iIntros "Hk1". iApply wp_block_nil.
          iApply (Kdel_int_elim k2_p len2); [done|]. iFrame "Hk2".
          iApply (Kdel_bool_elim fd_p fd_b); [done|]. iFrame "Hfd".
          iApply (Kdel_int_elim lit1_p lit1); [done|]. iFrame "Hlit1".
          iApply (Kdel_int_elim idx1_p idx1); [done|]. iFrame "Hidx1".
          iApply Kloop_elim_normal. iNext.
          unfold I_k1; iExists (k1 + 1), false; iFrame; iPureIntro.
          refine (conj ltac:(lia) (conj ltac:(lia) (fun Hb => ltac:(discriminate)))).
        * destruct fd_b; [|discriminate].
          pose proof (Hfd_ok eq_refl) as Hlit1_in.
          iStep (wp_stmt_op_local_const tu _ "k1"%pstring Badd [] _ k1_p k1 1 (k1 + 1)) with "Hk1";
            [exact cadical_tu_cpp17 | exact Hlk1_in |
             unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
             unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
          iIntros "Hk1". iApply wp_block_nil.
          iApply (Kdel_int_elim k2_p len2); [done|]. iFrame "Hk2".
          iApply (Kdel_bool_elim fd_p true); [done|]. iFrame "Hfd".
          iApply (Kdel_int_elim lit1_p lit1); [done|]. iFrame "Hlit1".
          iApply (Kdel_int_elim idx1_p idx1); [done|]. iFrame "Hidx1".
          iApply Kloop_elim_normal. iNext.
          unfold I_k1; iExists (k1 + 1), fl_b; iFrame; iPureIntro.
          refine (conj ltac:(lia) (conj ltac:(lia) _)).
          intros Hfl1 j Hj; destruct (Z.eq_dec j k1) as [-> | Hne_jk1];
            [exact Hlit1_in | exact (Hfl_ok Hfl1 j ltac:(lia))].
      + (* Step `0 <= k2 < len2`: *)
        intros rk2'. unfold I_k2.
        iDestruct 1 as (k2 fd_b (Hk2_eq & Hk2_rng & Hfd_ok))
          "(Hk2 & Hfd & Hlit1 & Hidx1 & Hfl & Hk1 & Hlen1 & Hoff1 & Hlen2 & Hoff2 & Hst & Hplits & Hllits & Hnext)".
        assert (Hk2_lt : 0 <= k2 < len2) by lia.
        iStep (wp_cmp_locals tu _ Blt "k2"%pstring "len2"%pstring k2_p len2_p 1 1 k2 len2 true)
          with "Hk2 Hlen2";
          [reflexivity | exact Hll2_in |
           unfold int_bound, MAX_KERNEL_VARS in *; lia |
           unfold int_bound, MAX_KERNEL_VARS in *; lia |
           unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
        iIntros (ft2 Hft2) "[Hk2 Hlen2]". iExists true. iSplitR; [done|].
        set (idx2 := off2 + k2).
        set (lit2 := z_nth lits idx2 0).
        assert (Hlk_idx2 : lits !! Z.to_nat idx2 = Some lit2) by (apply lookup_lt_z_nth; unfold idx2; lia).
        assert (Hib_lit2 : int_bound lit2) by (unfold lit2; eapply Forall_z_nth; [exact Hib_lits | unfold idx2; lia]).
        assert (Hlit2_in : In lit2 (z_slice lits off2 len2))
          by exact (lookup_in_z_slice lits off2 len2 k2 lit2 Ho2 Hk2_lt Hlk_idx2).
        iStep (wp_decl_int_op_vars tu _ "idx2"%pstring "off2"%pstring "k2"%pstring Badd _ _
                  off2_p k2_p 1 1 off2 k2 idx2) with "Hoff2 Hk2";
          [discriminate | discriminate | exact Hlo2_in | reflexivity |
           unfold int_bound, MAX_ARENA_CAP in *; lia |
           unfold int_bound, MAX_KERNEL_VARS in *; lia |
           unfold idx2, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
        iIntros (idx2_p) "Hoff2 Hk2 Hidx2".
        iStep (wp_decl_int_arr tu _ "lit2"%pstring kernel_cls "db_lits"%pstring "idx2"%pstring false)
          with "Hplits Hllits Hidx2 Hst";
          [discriminate | exact Hth_in | reflexivity | unfold idx2; lia | exact Hlk_idx2 |].
        iIntros (lit2_p) "Hplits Hllits Hidx2 Hst Hlit2".
        iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (lit2 = lit1))
                  (lit2_p |-> primR Tint 1$m (Vint lit2) ** lit1_p |-> primR Tint 1$m (Vint lit1)))
          with "Hlit2 Hlit1";
          [intros ?; apply wp_cmp_locals; [reflexivity | reflexivity | exact Hib_lit2 | exact Hib_lit1 | reflexivity] |].
        iSplit; iIntros (Heq21) "[Hlit2 Hlit1]".
        * apply bool_decide_eq_true_1 in Heq21.
          iStep (wp_stmt_set_local_bool tu _ "found"%pstring [] _ fd_p fd_b true) with "Hfd";
            [exact cadical_tu_cpp17 | reflexivity |].
          iIntros "Hfd". iApply wp_block_nil. iApply Kseq_elim_normal.
          iStep (wp_stmt_op_local_const tu _ "k2"%pstring Badd [] _ k2_p k2 1 (k2 + 1)) with "Hk2";
            [exact cadical_tu_cpp17 | reflexivity |
             unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
             unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
          iIntros "Hk2". iApply wp_block_nil.
          iApply (Kdel_int_elim lit2_p lit2); [done|]. iFrame "Hlit2".
          iApply (Kdel_int_elim idx2_p idx2); [done|]. iFrame "Hidx2".
          iApply Kloop_elim_normal. iNext.
          unfold I_k2; iExists (k2 + 1), true; iFrame; iPureIntro.
          refine (conj ltac:(lia) (conj ltac:(lia) (fun _ => eq_ind lit2 (fun z => In z (z_slice lits off2 len2)) Hlit2_in lit1 Heq21))).
        * iStep (wp_stmt_op_local_const tu _ "k2"%pstring Badd [] _ k2_p k2 1 (k2 + 1)) with "Hk2";
            [exact cadical_tu_cpp17 | reflexivity |
             unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
             unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
          iIntros "Hk2". iApply wp_block_nil.
          iApply (Kdel_int_elim lit2_p lit2); [done|]. iFrame "Hlit2".
          iApply (Kdel_int_elim idx2_p idx2); [done|]. iFrame "Hidx2".
          iApply Kloop_elim_normal. iNext.
          unfold I_k2; iExists (k2 + 1), fd_b; iFrame; iPureIntro.
          refine (conj ltac:(lia) (conj ltac:(lia) Hfd_ok)).
      + unfold I_k2; iExists 0, false; iFrame; iPureIntro.
        refine (conj ltac:(lia) (conj ltac:(lia) (fun Hb => ltac:(discriminate)))).
    - unfold I_k1; iExists k1_init, true; iFrame; iPureIntro.
      refine (conj ltac:(lia) (conj ltac:(lia) (fun _ j Hj => ltac:(lia)))).
  Qed.

  Theorem wp_m_subsume_round (this : ptr) (F_orig : SatModel.cnf) (kd0 : KernelData)
      (Q : ptr -> epred) :
    kernel_stateR this 1 F_orig kd0 **
    (Forall (rp : ptr) (kd' : KernelData),
       [| kd'.(kd_core).(kc_max_var) = kd0.(kd_core).(kc_max_var) /\
          kd'.(kd_heur).(kh_restarts_rem) = kd0.(kd_heur).(kh_restarts_rem) /\
          kd'.(kd_heur).(kh_conflicts)    = kd0.(kd_heur).(kh_conflicts) |] -*
       kernel_stateR this 1 F_orig kd' -*
       rp |-> primR Tvoid 1$m Vvoid -*
       Q rp)
    |-- wp_method tu m_subsume_round [this] Q.
  Proof.
    set (PostP := fun (kd' : KernelData) =>
      kd'.(kd_core).(kc_max_var) = kd0.(kd_core).(kc_max_var) /\
      kd'.(kd_heur).(kh_restarts_rem) = kd0.(kd_heur).(kh_restarts_rem) /\
      kd'.(kd_heur).(kh_conflicts)    = kd0.(kd_heur).(kh_conflicts)).
    set (PostQ :=
      (Forall (rp : ptr) (kd' : KernelData),
         [| PostP kd' |] -*
         kernel_stateR this 1 F_orig kd' -*
         rp |-> primR Tvoid 1$m Vvoid -* Q rp)%I).
    apply (wp_method_block0 tu kernel_cls QM Tvoid _ this); [reflexivity|].
    iIntros "(_ & [Hst0 HQ])".
    change (Forall (rp : ptr) (kd' : KernelData), _)%I with PostQ.
    set (N := kd0.(kd_core).(kc_max_var)) in *.
    (* 1. `this->simplify_root_clauses(); if (this->unsat) return; this->build_irred_occ();` *)
    iStep (ib_wp_simplify_stateR _ _ _ this F_orig kd0) with "Hst0"; [reflexivity|].
    iIntros (kd1 (Hmv1 & Hh1 & _ & _ & _ & _ & _ & Hnu_si1)) "[Hraw1 %Hinv1]".
    pose proof (cwf_vars_bnd _ _ (kinv_core F_orig kd1 Hinv1)) as HN_b; rewrite Hmv1 in HN_b.
    unfold kernel_rawR, coreR.
    iDestruct "Hraw1" as "(Hst & (Hm & Hu & Hc_r1) & Hheur & Hdb & Hwatch & Hocc & Hext)".
    iStep (wp_block_if_then_r tu _ _ _ _ _ kd1.(kd_core).(kc_unsat)
              (this ,, _field (Field kernel_cls (field_name.Id "unsat")) |-> primR Tbool 1$m (Vbool kd1.(kd_core).(kc_unsat)) **
               this |-> structR kernel_cls 1$m))
      with "Hu Hst";
      [intros ?; apply (wp_op_field_bool_only _ _ kernel_cls "unsat"%pstring false); reflexivity |].
    iSplit; iIntros (Hu1) "[Hu Hst]".
    - iApply wp_block_return_void; [reflexivity|].
      iApply Kseq_elim_ret_void. iApply Kmeth_void_direct. iIntros (rp) "Hrp".
      unfold PostQ.
      iApply ("HQ" $! rp kd1 with "[%] [Hst Hm Hu Hc_r1 Hheur Hdb Hwatch Hocc Hext] Hrp").
      + unfold PostP; rewrite Hh1; refine (conj Hmv1 (conj eq_refl eq_refl)).
      + unfold kernel_stateR, kernel_rawR, coreR; iFrame; iPureIntro; exact Hinv1.
    - destruct (Hnu_si1 Hu1) as [Hsi1 _].
      iAssert (kernel_stateR this 1 F_orig kd1)
        with "[Hst Hm Hu Hc_r1 Hheur Hdb Hwatch Hocc Hext]" as "Hst1".
      { unfold kernel_stateR, kernel_rawR, coreR; iFrame; iPureIntro; exact Hinv1. }
      iStep (ib_wp_build_occ_stateR _ _ _ this F_orig kd1) with "Hst1"; [reflexivity|].
      iIntros (o2 [Haowf2 _]) "[Hraw2 %Hinv2]".
      rewrite Hmv1 in Haowf2.
      set (NC := kd1.(kd_db).(kdb_num_clauses)) in *.
      pose proof (dbwf_cnt_bnd  _ _ _ (kinv_db F_orig kd1 Hinv1)) as Hnc_b; fold NC in Hnc_b.
      pose proof (dbwf_ccap_bnd _ _ _ (kinv_db F_orig kd1 Hinv1)) as Hcc_b.
      (* 2. `int one = 1; int zero = 0; int budget = 20000; int c1 = 0;` *)
      iApply (wp_decl_int_const tu); [exact int_bound_1|]. iIntros (one_p) "Hone".
      iApply (wp_decl_int_const tu); [exact int_bound_0|]. iIntros (zero_p) "Hzero".
      iApply (wp_decl_int_const tu); [unfold int_bound; lia|]. iIntros (bd_p) "Hbd".
      iApply (wp_decl_int_const tu); [exact int_bound_0|]. iIntros (c1_p) "Hc1".
      (* 3. Outer clause loop `while (c1 < this->num_clauses)` *)
      set (I_c1 := fun (rc1 : nat) =>
        (Exists (kd_c : KernelData) (c1 bd : Z),
           [| 0 <= c1 <= NC /\ 0 <= bd <= 20000 /\
              (rc1 = 0%nat -> c1 = NC) /\ NC - c1 <= Z.of_nat rc1 /\
              KernelInv F_orig kd_c /\
              kd_c.(kd_core).(kc_max_var) = N /\
              kd_c.(kd_core).(kc_unsat)   = false /\
              SimplifiedInv kd_c /\
              kd_c.(kd_heur) = kd0.(kd_heur) /\
              kd_c.(kd_db).(kdb_num_clauses) = NC /\
              OccActiveWF N NC kd_c.(kd_occ) |] **
           c1_p   |-> primR Tint 1$m (Vint c1) **
           bd_p   |-> primR Tint 1$m (Vint bd) **
           zero_p |-> primR Tint 1$m (Vint 0) **
           one_p  |-> primR Tint 1$m (Vint 1) **
           kernel_rawR this 1 kd_c **
           PostQ)%I).
      iApply (wp_block_while_fuel tu _ _ _ _ _ I_c1 (S (Z.to_nat NC))
                with "[Hc1 Hbd Hzero Hone Hraw2 HQ]").
      + (* Base `rc1 = 0%nat` (`c1 = NC`): `this->rebuild_watches();` *)
        unfold I_c1.
        iDestruct 1 as (kd_c c1 bd (Hc1_b & Hbd_b & Hr0 & _ & Hinv_c & Hmv_c & _ & _ & Hh_c & Hnc_c & _))
          "(Hc1 & Hbd & Hzero & Hone & Hraw_c & HQ)".
        pose proof (Hr0 eq_refl) as ->; clear Hr0 Hc1_b.
        unfold kernel_rawR, dbR.
        iDestruct "Hraw_c" as "(Hst & Hcore & Hheur & (Hnc & Hdb_rc) & Hwatch & Hocc & Hext)".
        iEval (rewrite Hnc_c) in "Hnc".
        iStep (wp_cmp_local_field tu _ Blt "c1"%pstring kernel_cls "num_clauses"%pstring
                  c1_p this 1 1 1 NC NC false) with "Hc1 Hnc Hst";
          [reflexivity | reflexivity |
           unfold int_bound, MAX_ARENA_CAP in *; lia |
           unfold int_bound, MAX_ARENA_CAP in *; lia |
           unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
        iIntros (ft_c1 Hft_c1) "(Hc1 & Hnc & Hst)". iSplitR; [done|].
        iEval (rewrite -Hnc_c) in "Hnc".
        iStepL (ib_wp_rebuild_watches_raw _ [] _ this F_orig kd_c)
          with "Hst Hcore Hheur Hnc Hdb_rc Hwatch Hocc Hext";
          [reflexivity | exact Hinv_c | unfold kernel_rawR, dbR; iFrame |].
        iIntros (kd_fin (Hinv_f & Hc_f & Hh_f & _)) "Hraw_f".
        iApply wp_block_nil.
        iApply (Kdel_int_elim c1_p NC); [done|]. iFrame "Hc1".
        iApply (Kdel_int_elim bd_p bd); [done|]. iFrame "Hbd".
        iApply (Kdel_int_elim zero_p 0); [done|]. iFrame "Hzero".
        iApply (Kdel_int_elim one_p 1); [done|]. iFrame "Hone".
        iApply Kmeth_void_direct. iIntros (rp) "Hrp".
        unfold PostQ.
        iApply ("HQ" $! rp kd_fin with "[%] [$Hraw_f] Hrp"); [|iPureIntro; exact Hinv_f].
        unfold PostP; rewrite Hc_f Hh_f Hmv_c Hh_c; refine (conj eq_refl (conj eq_refl eq_refl)).
      + (* Step `rc1 = S rc1'`: *)
        intros rc1'. unfold I_c1.
        iDestruct 1 as (kd_c c1 bd (Hc1_b & Hbd_b & _ & Hrc1 & Hinv_c & Hmv_c & Hnu_c & Hsi_c & Hh_c & Hnc_c & Haowf_c))
          "(Hc1 & Hbd & Hzero & Hone & Hraw_c & HQ)".
        unfold kernel_rawR, dbR.
        iDestruct "Hraw_c" as "(Hst & Hcore & Hheur & (Hnc & Hdb_rc) & Hwatch & Hocc & Hext)".
        iEval (rewrite Hnc_c) in "Hnc".
        iStep (wp_cmp_local_field tu _ Blt "c1"%pstring kernel_cls "num_clauses"%pstring
                  c1_p this 1 1 1 c1 NC (bool_decide (c1 < NC))) with "Hc1 Hnc Hst";
          [reflexivity | reflexivity |
           unfold int_bound, MAX_ARENA_CAP in *; lia |
           unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
        iIntros (ft_c1 Hft_c1) "(Hc1 & Hnc & Hst)".
        destruct (bool_decide (c1 < NC)) eqn:Hlt_c1.
        * (* `c1 < NC`: *)
          apply bool_decide_eq_true_1 in Hlt_c1.
          assert (Hc1_rng : 0 <= c1 < NC) by lia.
          iExists true. iSplitR; [done|].
          iStep (wp_block_if_seq_r tu _ _ _ _ _ _ (bool_decide (bd <= 0))
                    (bd_p |-> primR Tint 1$m (Vint bd))) with "Hbd";
            [intros ?; apply wp_cmp_local_const; [reflexivity | unfold int_bound; lia | exact int_bound_0 | reflexivity] |].
          iSplit; iIntros (Hbd_le) "Hbd".
          -- (* `budget <= 0`: `c1 = this->num_clauses;` *)
             iStep (wp_stmt_set_local_field _ "c1"%pstring kernel_cls "num_clauses"%pstring [] _
                       c1_p this 1 1 c1 NC) with "Hc1 Hnc Hst";
               [reflexivity | reflexivity |].
             iIntros "Hc1 Hnc Hst". iEval (rewrite -Hnc_c) in "Hnc".
             iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
             iApply Kloop_elim_normal. iNext.
             unfold I_c1, kernel_rawR, dbR; iExists kd_c, NC, bd; iFrame; iPureIntro.
             refine (conj ltac:(lia) (conj Hbd_b (conj (fun _ => eq_refl) (conj ltac:(lia)
                      (conj Hinv_c (conj Hmv_c (conj Hnu_c (conj Hsi_c (conj Hh_c (conj Hnc_c Haowf_c)))))))))).
          -- (* `budget > 0`: *)
             apply bool_decide_eq_false_1 in Hbd_le.
             pose proof (kinv_db F_orig kd_c Hinv_c) as Hdbwf_c; rewrite Hmv_c in Hdbwf_c.
             pose proof (dbwf_cnt_bnd _ _ _ Hdbwf_c) as Hcnt_c.
             set (db_c := kd_c.(kd_db)) in *.
             assert (db_c.(kdb_num_clauses) = kd_c.(kd_db).(kdb_num_clauses) /\ db_c.(kdb_clause_cap) = kd_c.(kd_db).(kdb_clause_cap) /\ db_c.(kdb_lits_cap) = kd_c.(kd_db).(kdb_lits_cap)) by auto.
             set (garb1 := z_nth db_c.(l_cl_garb) c1 1).
             set (len1  := z_nth db_c.(l_cl_len)  c1 0).
             assert (Hlk_g1 : db_c.(l_cl_garb) !! Z.to_nat c1 = Some garb1)
               by (apply lookup_lt_z_nth; pose proof (dbwf_len_garb _ _ _ Hdbwf_c); lia).
             assert (Hlk_l1 : db_c.(l_cl_len) !! Z.to_nat c1 = Some len1)
               by (apply lookup_lt_z_nth; pose proof (dbwf_len_len _ _ _ Hdbwf_c); lia).
             assert (Hib_g1 : int_bound garb1)
               by (unfold garb1; eapply Forall_z_nth; [exact (dbwf_ib_garb _ _ _ Hdbwf_c) | pose proof (dbwf_len_garb _ _ _ Hdbwf_c); lia]).
             assert (Hib_l1 : int_bound len1)
               by (unfold len1; eapply Forall_z_nth; [exact (dbwf_ib_len _ _ _ Hdbwf_c) | pose proof (dbwf_len_len _ _ _ Hdbwf_c); lia]).
             unfold int_arrR.
             iDestruct "Hdb_rc" as "(Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
             iStep (wp_decl_int_arr tu _ "garb1"%pstring kernel_cls "cl_garb"%pstring "c1"%pstring false)
               with "Hpgarb Hlgarb Hc1 Hst";
               [discriminate | reflexivity | reflexivity | lia | exact Hlk_g1 |].
             iIntros (gb1_p) "Hpgarb Hlgarb Hc1 Hst Hgb1".
             iStep (wp_decl_int_arr tu _ "len1"%pstring kernel_cls "cl_len"%pstring "c1"%pstring false)
               with "Hplen Hllen Hc1 Hst";
               [discriminate | reflexivity | reflexivity | lia | exact Hlk_l1 |].
             iIntros (l1_p) "Hplen Hllen Hc1 Hst Hl1".
             iEval (rewrite -Hnc_c) in "Hnc".
             iAssert (kernel_rawR this 1 kd_c)
               with "[Hst Hcore Hheur Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch Hocc Hext]"
               as "Hraw_c".
             { unfold kernel_rawR, dbR, int_arrR; iFrame. }
             (* Shared step-end advancing `c1 = c1 + 1` into `I_c1 rc1'`: *)
             match goal with |- _ (wp_block _ ?rho_sc1 (_ :: ?ss_sc1) ?K_sc1) => set (ρ_sc10 := rho_sc1); set (ss_sc10 := ss_sc1); set (K_sc10 := K_sc1) end.
             assert (Hnext_c1 : forall (kd_n : KernelData) (bd_n : Z),
               0 <= bd_n <= 20000 ->
               KernelInv F_orig kd_n ->
               kd_n.(kd_core).(kc_max_var) = N ->
               kd_n.(kd_core).(kc_unsat)   = false ->
               SimplifiedInv kd_n ->
               kd_n.(kd_heur) = kd0.(kd_heur) ->
               kd_n.(kd_db).(kdb_num_clauses) = NC ->
               OccActiveWF N NC kd_n.(kd_occ) ->
               l1_p   |-> primR Tint 1$m (Vint len1) **
               gb1_p  |-> primR Tint 1$m (Vint garb1) **
               c1_p   |-> primR Tint 1$m (Vint c1) **
               bd_p   |-> primR Tint 1$m (Vint bd_n) **
               zero_p |-> primR Tint 1$m (Vint 0) **
               one_p  |-> primR Tint 1$m (Vint 1) **
               kernel_rawR this 1 kd_n ** PostQ
               |-- wp_block tu ρ_sc10 ss_sc10 K_sc10).
             { unfold ρ_sc10, ss_sc10, K_sc10.
               intros kd_n bd_n Hbd_n Hinv_n Hmv_n Hnu_n Hsi_n Hh_n Hnc_n Haowf_n.
               iIntros "(Hl1 & Hgb1 & Hc1 & Hbd & Hzero & Hone & Hraw_n & HQ)".
               iStep (wp_stmt_op_local_const tu _ "c1"%pstring Badd [] _ c1_p c1 1 (c1 + 1)) with "Hc1";
                 [exact cadical_tu_cpp17 | reflexivity |
                  unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
                  unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
               iIntros "Hc1". iApply wp_block_nil.
               iApply (Kdel_int_elim l1_p len1); [done|]. iFrame "Hl1".
               iApply (Kdel_int_elim gb1_p garb1); [done|]. iFrame "Hgb1".
               iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
               unfold I_c1, kernel_rawR, dbR, int_arrR; iExists kd_n, (c1 + 1), bd_n; iFrame; iPureIntro.
               refine (conj ltac:(lia) (conj Hbd_n (conj (fun Hr => ltac:(lia)) (conj ltac:(lia)
                        (conj Hinv_n (conj Hmv_n (conj Hnu_n (conj Hsi_n (conj Hh_n (conj Hnc_n Haowf_n)))))))))). }
             (* `if (garb1 == 0) { if (len1 >= 2) { if (len1 <= 8) { ... } } }` *)
             iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (garb1 = 0))
                       (gb1_p |-> primR Tint 1$m (Vint garb1))) with "Hgb1";
               [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_g1 | exact int_bound_0 | reflexivity] |].
             iSplit; iIntros (Hg1_0) "Hgb1";
               [|iApply (Hnext_c1 kd_c bd Hbd_b Hinv_c Hmv_c Hnu_c Hsi_c Hh_c Hnc_c Haowf_c); iFrame].
             apply bool_decide_eq_true_1 in Hg1_0.
             iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (len1 >= 2))
                       (l1_p |-> primR Tint 1$m (Vint len1))) with "Hl1";
               [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_l1 | exact int_bound_2 | reflexivity] |].
             iSplit; iIntros (Hl1_ge2) "Hl1";
               [|iApply wp_block_nil; iApply Kseq_elim_normal;
                 iApply (Hnext_c1 kd_c bd Hbd_b Hinv_c Hmv_c Hnu_c Hsi_c Hh_c Hnc_c Haowf_c); iFrame].
             apply bool_decide_eq_true_1 in Hl1_ge2.
             iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (len1 <= 8))
                       (l1_p |-> primR Tint 1$m (Vint len1))) with "Hl1";
               [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_l1 | unfold int_bound; lia | reflexivity] |].
             iSplit; iIntros (Hl1_le8) "Hl1";
               [|iApply wp_block_nil; iApply Kseq_elim_normal; iApply wp_block_nil; iApply Kseq_elim_normal;
                 iApply (Hnext_c1 kd_c bd Hbd_b Hinv_c Hmv_c Hnu_c Hsi_c Hh_c Hnc_c Haowf_c); iFrame].
             apply bool_decide_eq_true_1 in Hl1_le8.
             (* Unpack active clause `c1`: `off1 = cl_off[c1]; pivot = db_lits[off1]; p_slot = lit_index(pivot); oid = occ_head[p_slot]; g = num_occ;` *)
             destruct (dbwf_active _ _ _ Hdbwf_c c1 ltac:(lia) Hg1_0)
               as [Hoff1 [Hlen1_b [Hend1 Hcl1_v]]].
             set (off1  := z_nth db_c.(l_cl_off) c1 0) in *.
             set (pivot := z_nth db_c.(l_db_lits) off1 0).
             pose proof (dbwf_lcnt_bnd _ _ _ Hdbwf_c) as Hnl_cb.
             pose proof (dbwf_lcap_bnd _ _ _ Hdbwf_c) as Hlc_cb.
             pose proof (dbwf_len_lits _ _ _ Hdbwf_c) as Hll_c.
             assert (Hlk_off1 : db_c.(l_cl_off) !! Z.to_nat c1 = Some off1)
               by (apply lookup_lt_z_nth; pose proof (dbwf_len_off _ _ _ Hdbwf_c); lia).
             assert (Hlk_piv : db_c.(l_db_lits) !! Z.to_nat off1 = Some pivot)
               by (apply lookup_lt_z_nth; lia).
             assert (Hpiv_in : In pivot (clause_of_db db_c c1)).
             { unfold clause_of_db; fold off1 len1.
               apply (lookup_in_z_slice db_c.(l_db_lits) off1 len1 0 pivot Hoff1 ltac:(lia)).
               replace (off1 + 0) with off1 by lia; exact Hlk_piv. }
             assert (Hv_piv : CdclModel.valid_lit_n N pivot)
               by (rewrite List.Forall_forall in Hcl1_v; exact (proj1 (Hcl1_v pivot Hpiv_in))).
             pose proof (CdclModel.valid_lit_n_neg N pivot Hv_piv) as Hvn_piv.
             assert (Hib_piv  : int_bound pivot)    by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
             assert (Hib_npiv : int_bound (-pivot)) by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
             set (p_slot := CdclModel.model_lit_index pivot).
             pose proof (CdclModel.model_lit_index_bounds N pivot Hv_piv) as Hps_b; fold p_slot in Hps_b.
             pose proof (kinv_occ F_orig kd_c Hinv_c) as Howf_c; rewrite Hmv_c in Howf_c.
             set (o_c  := kd_c.(kd_occ)) in *.
             set (NO_c := o_c.(ko_num_occ)) in *.
             pose proof (owf_cnt_bnd  _ _ _ _ Howf_c) as Hno_cb; fold NO_c in Hno_cb.
             pose proof (owf_len_head _ _ _ _ Howf_c) as Hloh_c.
             set (oid0 := z_nth o_c.(l_ohead) p_slot (-1)).
             pose proof (oawf_head_rng _ _ _ Haowf_c p_slot Hps_b) as Hoid0_b; fold NO_c oid0 in Hoid0_b.
             assert (Hlk_oh_ps : o_c.(l_ohead) !! Z.to_nat p_slot = Some oid0)
               by (apply lookup_lt_z_nth; lia).
             unfold kernel_rawR, dbR, occR, int_arrR.
             iDestruct "Hraw_c" as "(Hst & Hcore & Hheur & (Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits) & Hwatch & (Hno & Hpoh & Hpoc & Hpon & Hppb & Hpnb & Hloh & Hloc & Hlon & Hlpb & Hlnb) & Hext)".
             iStep (wp_decl_int_arr tu _ "off1"%pstring kernel_cls "cl_off"%pstring "c1"%pstring false)
               with "Hpoff Hloff Hc1 Hst";
               [discriminate | reflexivity | reflexivity | lia | exact Hlk_off1 |].
             iIntros (off1_p) "Hpoff Hloff Hc1 Hst Hoff1".
             iStep (wp_decl_int_arr tu _ "pivot"%pstring kernel_cls "db_lits"%pstring "off1"%pstring false)
               with "Hplits Hllits Hoff1 Hst";
               [discriminate | reflexivity | reflexivity | lia | exact Hlk_piv |].
             iIntros (piv_p) "Hplits Hllits Hoff1 Hst Hpiv".
             iStep (wp_decl_mcall1_local _ "p_slot"%pstring "pivot"%pstring fn_lit_index m_lit_index _ _
                       this piv_p 1 1 pivot p_slot emp (this |-> structR kernel_cls 1$m))
               with "Hst Hpiv";
               [discriminate | reflexivity | reflexivity | exact m_lit_index_in_tu | reflexivity | done | |].
             ++ intros p1 Qm. iIntros "(Hst & Hp1 & _ & HQm)".
                iApply (wp_m_lit_index this p1 1 pivot with "[$Hp1 Hst HQm]");
                  [unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia|].
                iIntros (rp) "Hp1 Hrp". iApply ("HQm" with "Hp1 Hst Hrp").
             ++ iSplitR; [done|]. iIntros (ps_p) "Hst Hpiv Hps".
                iStep (wp_decl_int_arr tu _ "oid"%pstring kernel_cls "occ_head"%pstring "p_slot"%pstring false)
                  with "Hpoh Hloh Hps Hst";
                  [discriminate | reflexivity | reflexivity | lia | exact Hlk_oh_ps |].
                iIntros (oid_p) "Hpoh Hloh Hps Hst Hoid".
                iStep (wp_decl_int_field tu _ "g"%pstring kernel_cls "num_occ"%pstring _ _
                          this 1 1 NO_c) with "Hno Hst"; [reflexivity|].
                iIntros (g_p) "Hno Hst Hg".
                iAssert (kernel_rawR this 1 kd_c)
                  with "[Hst Hcore Hheur Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch Hno Hpoh Hpoc Hpon Hppb Hpnb Hloh Hloc Hlon Hlpb Hlnb Hext]"
                  as "Hraw_c".
                { unfold kernel_rawR, dbR, occR, int_arrR; iFrame. }
                (* ---- Phase A: Forward Subsumption `while (oid >= 0)` ---- *)
                set (I_oid := fun (rfo : nat) =>
                  (Exists (kd_o : KernelData) (oid g bd_o : Z),
                     [| -1 <= oid < NO_c /\ 0 <= g <= NO_c /\ 0 <= bd_o <= 20000 /\
                        KernelInv F_orig kd_o /\
                        kd_o.(kd_core) = kd_c.(kd_core) /\
                        kd_o.(kd_heur) = kd0.(kd_heur) /\
                        kd_o.(kd_occ)  = o_c /\
                        kd_o.(kd_db).(kdb_num_clauses) = NC /\
                        kd_o.(kd_db).(l_cl_off)  = db_c.(l_cl_off) /\
                        kd_o.(kd_db).(l_cl_len)  = db_c.(l_cl_len) /\
                        kd_o.(kd_db).(l_db_lits) = db_c.(l_db_lits) /\
                        z_nth kd_o.(kd_db).(l_cl_garb) c1 1 = 0 /\
                        SimplifiedInv kd_o /\
                        (rfo = 0%nat -> oid < 0) /\
                        (g < Z.of_nat rfo \/ oid < 0) |] **
                     oid_p  |-> primR Tint 1$m (Vint oid) **
                     g_p    |-> primR Tint 1$m (Vint g) **
                     ps_p   |-> primR Tint 1$m (Vint p_slot) **
                     piv_p  |-> primR Tint 1$m (Vint pivot) **
                     off1_p |-> primR Tint 1$m (Vint off1) **
                     l1_p   |-> primR Tint 1$m (Vint len1) **
                     gb1_p  |-> primR Tint 1$m (Vint garb1) **
                     c1_p   |-> primR Tint 1$m (Vint c1) **
                     bd_p   |-> primR Tint 1$m (Vint bd_o) **
                     zero_p |-> primR Tint 1$m (Vint 0) **
                     one_p  |-> primR Tint 1$m (Vint 1) **
                     kernel_rawR this 1 kd_o **
                     PostQ)%I).
                (* Continuation after `while (oid >= 0)`: Phase B (Self-Subsuming Resolution `while (noid >= 0)`)! *)
                match goal with |- _ (wp_block _ ?rho_ssr (_ :: ?ss_ssr) ?K_ssr) => set (ρ_ssr0 := rho_ssr); set (ss_ssr0 := ss_ssr); set (K_ssr0 := K_ssr) end.
                assert (Hphase_ssr : forall (kd_a : KernelData) (oid_f g_f bd_a : Z),
                  0 <= bd_a <= 20000 ->
                  KernelInv F_orig kd_a ->
                  kd_a.(kd_core) = kd_c.(kd_core) ->
                  kd_a.(kd_heur) = kd0.(kd_heur) ->
                  kd_a.(kd_occ)  = o_c ->
                  kd_a.(kd_db).(kdb_num_clauses) = NC ->
                  kd_a.(kd_db).(l_cl_off)  = db_c.(l_cl_off) ->
                  kd_a.(kd_db).(l_cl_len)  = db_c.(l_cl_len) ->
                  kd_a.(kd_db).(l_db_lits) = db_c.(l_db_lits) ->
                  z_nth kd_a.(kd_db).(l_cl_garb) c1 1 = 0 ->
                  SimplifiedInv kd_a ->
                  oid_p  |-> primR Tint 1$m (Vint oid_f) **
                  g_p    |-> primR Tint 1$m (Vint g_f) **
                  ps_p   |-> primR Tint 1$m (Vint p_slot) **
                  piv_p  |-> primR Tint 1$m (Vint pivot) **
                  off1_p |-> primR Tint 1$m (Vint off1) **
                  l1_p   |-> primR Tint 1$m (Vint len1) **
                  gb1_p  |-> primR Tint 1$m (Vint garb1) **
                  c1_p   |-> primR Tint 1$m (Vint c1) **
                  bd_p   |-> primR Tint 1$m (Vint bd_a) **
                  zero_p |-> primR Tint 1$m (Vint 0) **
                  one_p  |-> primR Tint 1$m (Vint 1) **
                  kernel_rawR this 1 kd_a ** PostQ
                  |-- wp_block tu ρ_ssr0 ss_ssr0 K_ssr0).
                { unfold ρ_ssr0, ss_ssr0, K_ssr0.
                  intros kd_a oid_f g_f bd_a Hbd_a Hinv_a Hc_a Hh_a Ho_a Hnc_a Hoff_a Hlen_a Hlits_a Hg1_a Hsi_a.
                  iIntros "(Hoid & Hg & Hps & Hpiv & Hoff1 & Hl1 & Hgb1 & Hc1 & Hbd & Hzero & Hone & Hraw_a & HQ)".
                  (* `int np_slot = lit_index(-pivot); int noid = occ_head[np_slot]; int ng = num_occ;` *)
                  set (np_slot := CdclModel.model_lit_index (-pivot)).
                  pose proof (CdclModel.model_lit_index_bounds N (-pivot) Hvn_piv) as Hnps_b; fold np_slot in Hnps_b.
                  set (noid0 := z_nth o_c.(l_ohead) np_slot (-1)).
                  pose proof (oawf_head_rng _ _ _ Haowf_c np_slot Hnps_b) as Hnoid0_b; fold NO_c noid0 in Hnoid0_b.
                  assert (Hlk_oh_nps : o_c.(l_ohead) !! Z.to_nat np_slot = Some noid0)
                    by (apply lookup_lt_z_nth; lia).
                  unfold kernel_rawR, occR, int_arrR.
                  iDestruct "Hraw_a" as "(Hst & Hcore & Hheur & Hdb & Hwatch & (Hno & Hpoh & Hpoc & Hpon & Hppb & Hpnb & Hloh & Hloc & Hlon & Hlpb & Hlnb) & Hext)".
                  iEval (rewrite Ho_a) in "Hno Hpoh Hpoc Hpon Hppb Hpnb Hloh Hloc Hlon Hlpb Hlnb".
                  iStep (wp_decl_mcall1_neg_local _ "np_slot"%pstring "pivot"%pstring fn_lit_index m_lit_index _ _
                            this piv_p 1 1 pivot np_slot emp (this |-> structR kernel_cls 1$m))
                    with "Hst Hpiv";
                    [discriminate | reflexivity | reflexivity | exact Hib_piv | exact Hib_npiv |
                     exact m_lit_index_in_tu | reflexivity | done | |].
                  - intros p1 Qm. iIntros "(Hst & Hp1 & _ & HQm)".
                    iApply (wp_m_lit_index this p1 1 (-pivot) with "[$Hp1 Hst HQm]");
                      [unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia|].
                    iIntros (rp) "Hp1 Hrp". iApply ("HQm" with "Hp1 Hst Hrp").
                  - iSplitR; [done|]. iIntros (nps_p) "Hst Hpiv Hnps".
                    iStep (wp_decl_int_arr tu _ "noid"%pstring kernel_cls "occ_head"%pstring "np_slot"%pstring false)
                      with "Hpoh Hloh Hnps Hst";
                      [discriminate | reflexivity | reflexivity | lia | exact Hlk_oh_nps |].
                    iIntros (noid_p) "Hpoh Hloh Hnps Hst Hnoid".
                    iStep (wp_decl_int_field tu _ "ng"%pstring kernel_cls "num_occ"%pstring _ _
                              this 1 1 NO_c) with "Hno Hst"; [reflexivity|].
                    iIntros (ng_p) "Hno Hst Hng".
                    iEval (unfold NO_c; rewrite -Ho_a) in "Hno Hpoh Hpoc Hpon Hppb Hpnb Hloh Hloc Hlon Hlpb Hlnb".
                    iAssert (kernel_rawR this 1 kd_a)
                      with "[Hst Hcore Hheur Hdb Hwatch Hno Hpoh Hpoc Hpon Hppb Hpnb Hloh Hloc Hlon Hlpb Hlnb Hext]"
                      as "Hraw_a".
                    { unfold kernel_rawR, occR, int_arrR; iFrame. }
                    set (I_no := fun (rfn : nat) =>
                      (Exists (kd_n : KernelData) (noid ng bd_n : Z),
                         [| -1 <= noid < MAX_ARENA_CAP /\
                            (0 <= noid -> noid < kd_n.(kd_occ).(ko_num_occ)) /\
                            0 <= ng <= MAX_ARENA_CAP /\ 0 <= bd_n <= 20000 /\
                            KernelInv F_orig kd_n /\
                            kd_n.(kd_core).(kc_max_var) = N /\
                            kd_n.(kd_core).(kc_unsat)   = false /\
                            SimplifiedInv kd_n /\
                            kd_n.(kd_heur) = kd0.(kd_heur) /\
                            kd_n.(kd_db).(kdb_num_clauses) = NC /\
                            OccActiveWF N NC kd_n.(kd_occ) /\
                            (0 <= noid ->
                             z_nth kd_n.(kd_db).(l_cl_garb) c1 1 = 0 /\
                             z_nth kd_n.(kd_db).(l_cl_off)  c1 0 = off1 /\
                             z_nth kd_n.(kd_db).(l_cl_len)  c1 0 = len1 /\
                             z_nth kd_n.(kd_db).(l_db_lits) off1 0 = pivot) /\
                            (rfn = 0%nat -> noid < 0) /\
                            (ng < Z.of_nat rfn \/ noid < 0) |] **
                         noid_p |-> primR Tint 1$m (Vint noid) **
                         ng_p   |-> primR Tint 1$m (Vint ng) **
                         nps_p  |-> primR Tint 1$m (Vint np_slot) **
                         oid_p  |-> primR Tint 1$m (Vint oid_f) **
                         g_p    |-> primR Tint 1$m (Vint g_f) **
                         ps_p   |-> primR Tint 1$m (Vint p_slot) **
                         piv_p  |-> primR Tint 1$m (Vint pivot) **
                         off1_p |-> primR Tint 1$m (Vint off1) **
                         l1_p   |-> primR Tint 1$m (Vint len1) **
                         gb1_p  |-> primR Tint 1$m (Vint garb1) **
                         c1_p   |-> primR Tint 1$m (Vint c1) **
                         bd_p   |-> primR Tint 1$m (Vint bd_n) **
                         zero_p |-> primR Tint 1$m (Vint 0) **
                         one_p  |-> primR Tint 1$m (Vint 1) **
                         kernel_rawR this 1 kd_n **
                         PostQ)%I).
                    match goal with |- _ (wp_block _ ?rho_eno _ ?K_eno) => set (ρ_eno0 := rho_eno); set (K_eno0 := K_eno) end.
                    assert (Hexit_no : forall (kd_n : KernelData) (noid_f ng_f bd_n : Z),
                      0 <= bd_n <= 20000 ->
                      KernelInv F_orig kd_n ->
                      kd_n.(kd_core).(kc_max_var) = N ->
                      kd_n.(kd_core).(kc_unsat)   = false ->
                      SimplifiedInv kd_n ->
                      kd_n.(kd_heur) = kd0.(kd_heur) ->
                      kd_n.(kd_db).(kdb_num_clauses) = NC ->
                      OccActiveWF N NC kd_n.(kd_occ) ->
                      noid_p |-> primR Tint 1$m (Vint noid_f) **
                      ng_p   |-> primR Tint 1$m (Vint ng_f) **
                      nps_p  |-> primR Tint 1$m (Vint np_slot) **
                      oid_p  |-> primR Tint 1$m (Vint oid_f) **
                      g_p    |-> primR Tint 1$m (Vint g_f) **
                      ps_p   |-> primR Tint 1$m (Vint p_slot) **
                      piv_p  |-> primR Tint 1$m (Vint pivot) **
                      off1_p |-> primR Tint 1$m (Vint off1) **
                      l1_p   |-> primR Tint 1$m (Vint len1) **
                      gb1_p  |-> primR Tint 1$m (Vint garb1) **
                      c1_p   |-> primR Tint 1$m (Vint c1) **
                      bd_p   |-> primR Tint 1$m (Vint bd_n) **
                      zero_p |-> primR Tint 1$m (Vint 0) **
                      one_p  |-> primR Tint 1$m (Vint 1) **
                      kernel_rawR this 1 kd_n ** PostQ
                      |-- wp_block tu ρ_eno0 [] K_eno0).
                    { unfold ρ_eno0, K_eno0.
                      intros kd_n noid_f ng_f bd_n Hbd_n Hinv_n Hmv_n Hnu_n Hsi_n Hh_n Hnc_n Haowf_n.
                      iIntros "(Hnoid & Hng & Hnps & Hoid & Hg & Hps & Hpiv & Hoff1 & Hl1 & Hgb1 & Hc1 & Hbd & Hzero & Hone & Hraw_n & HQ)".
                      iApply wp_block_nil.
                      iApply (Kdel_int_elim ng_p ng_f); [done|]. iFrame "Hng".
                      iApply (Kdel_int_elim noid_p noid_f); [done|]. iFrame "Hnoid".
                      iApply (Kdel_int_elim nps_p np_slot); [done|]. iFrame "Hnps".
                      iApply (Kdel_int_elim g_p g_f); [done|]. iFrame "Hg".
                      iApply (Kdel_int_elim oid_p oid_f); [done|]. iFrame "Hoid".
                      iApply (Kdel_int_elim ps_p p_slot); [done|]. iFrame "Hps".
                      iApply (Kdel_int_elim piv_p pivot); [done|]. iFrame "Hpiv".
                      iApply (Kdel_int_elim off1_p off1); [done|]. iFrame "Hoff1".
                      iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kseq_elim_normal.
                      iApply wp_block_nil. iApply Kseq_elim_normal.
                      iApply (Hnext_c1 kd_n bd_n Hbd_n Hinv_n Hmv_n Hnu_n Hsi_n Hh_n Hnc_n Haowf_n); iFrame. }
                    iApply (wp_block_while_fuel tu _ _ _ _ _ I_no (S (Z.to_nat NO_c))
                              with "[Hnoid Hng Hnps Hoid Hg Hps Hpiv Hoff1 Hl1 Hgb1 Hc1 Hbd Hzero Hone Hraw_a HQ]").
                    + (* Base `rfn = 0%nat`: *)
                      unfold I_no.
                      iDestruct 1 as (kd_n noid ng bd_n (Hnoid_b & _ & _ & Hbd_n & Hinv_n & Hmv_n & Hnu_n & Hsi_n & Hh_n & Hnc_n & Haowf_n & _ & Hrn0 & _))
                        "(Hnoid & Hng & Hnps & Hoid & Hg & Hps & Hpiv & Hoff1 & Hl1 & Hgb1 & Hc1 & Hbd & Hzero & Hone & Hraw_n & HQ)".
                      pose proof (Hrn0 eq_refl) as Hneg_n.
                      iStep (wp_cmp_local_const tu _ Bge "noid"%pstring noid_p 1 noid 0 false) with "Hnoid";
                        [reflexivity | unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_0 |
                         unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
                      iIntros (ftn Hftn) "Hnoid". iSplitR; [done|].
                      iApply (Hexit_no kd_n noid ng bd_n Hbd_n Hinv_n Hmv_n Hnu_n Hsi_n Hh_n Hnc_n Haowf_n); iFrame.
                    + (* Step `rfn = S rfn'`: *)
                      intros rfn'. unfold I_no.
                      iDestruct 1 as (kd_n noid ng bd_n (Hnoid_b & Hnoid_lt & Hng_b & Hbd_n & Hinv_n & Hmv_n & Hnu_n & Hsi_n & Hh_n & Hnc_n & Haowf_n & Hc1_act & _ & Hstep_n))
                        "(Hnoid & Hng & Hnps & Hoid & Hg & Hps & Hpiv & Hoff1 & Hl1 & Hgb1 & Hc1 & Hbd & Hzero & Hone & Hraw_n & HQ)".
                      iStep (wp_cmp_local_const tu _ Bge "noid"%pstring noid_p 1 noid 0 (bool_decide (noid >= 0))) with "Hnoid";
                        [reflexivity | unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_0 | reflexivity |].
                      iIntros (ftn Hftn) "Hnoid".
                      destruct (bool_decide (noid >= 0)) eqn:Hge_no.
                      * apply bool_decide_eq_true_1 in Hge_no.
                        iExists true. iSplitR; [done|].
                        (* `if (ng <= 0) noid = -1; else if (budget <= 0) noid = -1; else { ... }` *)
                        iStep (ib_wp_block_if_elif_r _ _ _ _ [] _ (bool_decide (ng <= 0))
                                  (ng_p |-> primR Tint 1$m (Vint ng))) with "Hng";
                          [intros ?; apply wp_cmp_local_const;
                             [reflexivity | unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_0 | reflexivity] |].
                        iSplit; iIntros (Hng_le) "Hng".
                        -- iStep (wp_stmt_set_local_neg_const _ "noid"%pstring [] _ noid_p noid 1) with "Hnoid";
                             [reflexivity | exact int_bound_1 | exact int_bound_m1 |].
                           iIntros "Hnoid". iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                           iApply Kloop_elim_normal. iNext.
                           unfold I_no; iExists kd_n, (-1), ng, bd_n; iFrame; iPureIntro.
                           refine (conj (conj ltac:(lia) ltac:(unfold MAX_ARENA_CAP; lia))
                                    (conj (fun Hb => ltac:(lia)) (conj Hng_b (conj Hbd_n (conj Hinv_n (conj Hmv_n
                                    (conj Hnu_n (conj Hsi_n (conj Hh_n (conj Hnc_n (conj Haowf_n
                                    (conj (fun Hb => ltac:(lia)) (conj (fun _ => ltac:(lia)) (or_intror ltac:(lia))))))))))))))).
                        -- apply bool_decide_eq_false_1 in Hng_le.
                           iApply (ib_wp_if_seq_r _ _ _ _ [] _ (bool_decide (bd_n <= 0))
                                     (bd_p |-> primR Tint 1$m (Vint bd_n))
                                     with "[$Hbd Hnoid Hng Hnps Hoid Hg Hps Hpiv Hoff1 Hl1 Hgb1 Hc1 Hzero Hone Hraw_n HQ]");
                             [intros ?; apply wp_cmp_local_const; [reflexivity | unfold int_bound; lia | exact int_bound_0 | reflexivity] |].
                           iSplit; iIntros (Hbdn_le) "Hbd".
                           ++ iStep (wp_stmt_set_local_neg_const _ "noid"%pstring [] _ noid_p noid 1) with "Hnoid";
                                [reflexivity | exact int_bound_1 | exact int_bound_m1 |].
                              iIntros "Hnoid". iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                              iApply Kloop_elim_normal. iNext.
                              unfold I_no; iExists kd_n, (-1), ng, bd_n; iFrame; iPureIntro.
                              refine (conj (conj ltac:(lia) ltac:(unfold MAX_ARENA_CAP; lia))
                                       (conj (fun Hb => ltac:(lia)) (conj Hng_b (conj Hbd_n (conj Hinv_n (conj Hmv_n
                                       (conj Hnu_n (conj Hsi_n (conj Hh_n (conj Hnc_n (conj Haowf_n
                                       (conj (fun Hb => ltac:(lia)) (conj (fun _ => ltac:(lia)) (or_intror ltac:(lia))))))))))))))).
                           ++ apply bool_decide_eq_false_1 in Hbdn_le.
                              pose proof (Hnoid_lt ltac:(lia)) as Hnoid_hi.
                              destruct (Hc1_act ltac:(lia)) as (Hg1_n & Ho1_n & Hl1_n & Hpiv_n).
                              set (db_n := kd_n.(kd_db)) in *.
                              set (o_n  := kd_n.(kd_occ)) in *.
                              set (c_n  := kd_n.(kd_core)) in *.
                              assert (db_n.(kdb_num_clauses) = kd_n.(kd_db).(kdb_num_clauses) /\ db_n.(kdb_clause_cap) = kd_n.(kd_db).(kdb_clause_cap) /\ db_n.(kdb_lits_cap) = kd_n.(kd_db).(kdb_lits_cap) /\ c_n.(kc_max_var) = kd_n.(kd_core).(kc_max_var) /\ c_n.(kc_trail_sz) = kd_n.(kd_core).(kc_trail_sz) /\ o_n.(ko_num_occ) = kd_n.(kd_occ).(ko_num_occ)) by (repeat split).
                              pose proof (kinv_core F_orig kd_n Hinv_n) as Hcwf_n; rewrite Hnc_n in Hcwf_n; fold c_n in Hcwf_n.
                              pose proof (kinv_db   F_orig kd_n Hinv_n) as Hdbwf_n; rewrite Hmv_n in Hdbwf_n; fold c_n db_n in Hdbwf_n.
                              pose proof (kinv_occ  F_orig kd_n Hinv_n) as Howf_n; rewrite Hmv_n in Howf_n; fold db_n o_n in Howf_n.
                              pose proof (owf_cnt_bnd  _ _ _ _ Howf_n) as Hno_nb.
                              pose proof (owf_len_cid  _ _ _ _ Howf_n) as Hloc_n.
                              pose proof (owf_len_next _ _ _ _ Howf_n) as Hlon_n.
                              pose proof (dbwf_cnt_bnd  _ _ _ Hdbwf_n) as Hnc_nb.
                              pose proof (dbwf_ccap_bnd _ _ _ Hdbwf_n) as Hcc_nb.
                              pose proof (dbwf_lcap_bnd _ _ _ Hdbwf_n) as Hlc_nb.
                              pose proof (dbwf_lcnt_bnd _ _ _ Hdbwf_n) as Hnl_nb.
                              pose proof (dbwf_len_lits _ _ _ Hdbwf_n) as Hll_n.
                              destruct (oawf_node_rng _ _ _ Haowf_n noid ltac:(lia)) as [Hc2_rng Hnno_rng].
                              set (c2    := z_nth o_n.(l_ocid)  noid 0) in *.
                              set (nnoid := z_nth o_n.(l_onext) noid (-1)) in *.
                              assert (Hlk_c2  : o_n.(l_ocid)  !! Z.to_nat noid = Some c2)    by (apply lookup_lt_z_nth; lia).
                              assert (Hlk_nno : o_n.(l_onext) !! Z.to_nat noid = Some nnoid) by (apply lookup_lt_z_nth; lia).
                              unfold kernel_rawR, occR, int_arrR.
                              iDestruct "Hraw_n" as "(Hst & Hcore & Hheur & Hdb & Hwatch & (Hno & Hpoh & Hpoc & Hpon & Hppb & Hpnb & Hloh & Hloc & Hlon & Hlpb & Hlnb) & Hext)".
                              iStep (wp_stmt_op_local_const tu _ "ng"%pstring Bsub _ _ ng_p ng 1 (ng - 1)) with "Hng";
                                [exact cadical_tu_cpp17 | reflexivity |
                                 unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
                                 unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
                              iIntros "Hng".
                              iStep (wp_stmt_op_local_const tu _ "budget"%pstring Bsub _ _ bd_p bd_n 1 (bd_n - 1)) with "Hbd";
                                [exact cadical_tu_cpp17 | reflexivity |
                                 unfold int_bound; lia | exact int_bound_1 |
                                 unfold int_bound; lia | reflexivity |].
                              iIntros "Hbd".
                              iStep (wp_decl_int_arr tu _ "c2"%pstring kernel_cls "occ_cid"%pstring "noid"%pstring false)
                                with "Hpoc Hloc Hnoid Hst";
                                [discriminate | reflexivity | reflexivity | lia | exact Hlk_c2 |].
                              iIntros (c2_p) "Hpoc Hloc Hnoid Hst Hc2".
                              iStep (ib_wp_set_same_local_arr _ "noid"%pstring kernel_cls "occ_next"%pstring _ _
                                        noid_p this o_n.(p_onext) 1 1 1 o_n.(l_onext) noid nnoid)
                                with "Hnoid Hpon Hlon Hst";
                                [reflexivity | reflexivity | lia | exact Hlk_nno |].
                              iIntros "Hnoid Hpon Hlon Hst".
                              iAssert (kernel_rawR this 1 kd_n)
                                with "[Hst Hcore Hheur Hdb Hwatch Hno Hpoh Hpoc Hpon Hppb Hpnb Hloh Hloc Hlon Hlpb Hlnb Hext]"
                                as "Hraw_n".
                              { unfold kernel_rawR, occR, int_arrR; iFrame. }
                              (* Shared normal step-end for `I_no rfn'` (without resetting `noid = -1`): *)
                              match goal with |- _ (wp_block _ ?rho_sn _ ?K_sn) => set (ρ_sn0 := rho_sn); set (K_sn0 := K_sn) end.
                              assert (Hcont_no : forall (kd_m : KernelData) (noid_m : Z),
                                -1 <= noid_m < MAX_ARENA_CAP ->
                                (0 <= noid_m -> noid_m < kd_m.(kd_occ).(ko_num_occ) /\ ng - 1 < Z.of_nat rfn') ->
                                KernelInv F_orig kd_m ->
                                kd_m.(kd_core).(kc_max_var) = N ->
                                kd_m.(kd_core).(kc_unsat)   = false ->
                                SimplifiedInv kd_m ->
                                kd_m.(kd_heur) = kd0.(kd_heur) ->
                                kd_m.(kd_db).(kdb_num_clauses) = NC ->
                                OccActiveWF N NC kd_m.(kd_occ) ->
                                (0 <= noid_m ->
                                 z_nth kd_m.(kd_db).(l_cl_garb) c1 1 = 0 /\
                                 z_nth kd_m.(kd_db).(l_cl_off)  c1 0 = off1 /\
                                 z_nth kd_m.(kd_db).(l_cl_len)  c1 0 = len1 /\
                                 z_nth kd_m.(kd_db).(l_db_lits) off1 0 = pivot) ->
                                c2_p   |-> primR Tint 1$m (Vint c2) **
                                noid_p |-> primR Tint 1$m (Vint noid_m) **
                                ng_p   |-> primR Tint 1$m (Vint (ng - 1)) **
                                nps_p  |-> primR Tint 1$m (Vint np_slot) **
                                oid_p  |-> primR Tint 1$m (Vint oid_f) **
                                g_p    |-> primR Tint 1$m (Vint g_f) **
                                ps_p   |-> primR Tint 1$m (Vint p_slot) **
                                piv_p  |-> primR Tint 1$m (Vint pivot) **
                                off1_p |-> primR Tint 1$m (Vint off1) **
                                l1_p   |-> primR Tint 1$m (Vint len1) **
                                gb1_p  |-> primR Tint 1$m (Vint garb1) **
                                c1_p   |-> primR Tint 1$m (Vint c1) **
                                bd_p   |-> primR Tint 1$m (Vint (bd_n - 1)) **
                                zero_p |-> primR Tint 1$m (Vint 0) **
                                one_p  |-> primR Tint 1$m (Vint 1) **
                                kernel_rawR this 1 kd_m ** PostQ
                                |-- wp_block tu ρ_sn0 [] K_sn0).
                              { unfold ρ_sn0, K_sn0.
                                intros kd_m noid_m Hnm_b Hnm_pos Hinv_m Hmv_m Hnu_m Hsi_m Hh_m Hnc_m Haowf_m Hc1_m.
                                iIntros "(Hc2 & Hnoid & Hng & Hnps & Hoid & Hg & Hps & Hpiv & Hoff1 & Hl1 & Hgb1 & Hc1 & Hbd & Hzero & Hone & Hraw_m & HQ)".
                                iApply wp_block_nil.
                                iApply (Kdel_int_elim c2_p c2); [done|]. iFrame "Hc2".
                                iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
                                unfold I_no, kernel_rawR, occR, int_arrR; iExists kd_m, noid_m, (ng - 1), (bd_n - 1); iFrame; iPureIntro.
                                assert (Hrfn_ok : (rfn' = 0%nat -> noid_m < 0) /\ (ng - 1 < Z.of_nat rfn' \/ noid_m < 0)).
                                { destruct (Z_lt_ge_dec noid_m 0) as [Hneg | Hpos];
                                    [refine (conj (fun _ => Hneg) (or_intror Hneg)) |
                                     destruct (Hnm_pos ltac:(lia)) as [_ Hlt_r]; refine (conj (fun Hr => ltac:(lia)) (or_introl Hlt_r))]. }
                                refine (conj Hnm_b (conj (fun Hp => proj1 (Hnm_pos Hp))
                                         (conj ltac:(lia) (conj ltac:(lia) (conj Hinv_m (conj Hmv_m (conj Hnu_m
                                         (conj Hsi_m (conj Hh_m (conj Hnc_m (conj Haowf_m
                                         (conj Hc1_m Hrfn_ok)))))))))))). }
                              (* `if (c2 != c1)` *)
                              iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (c2 <> c1))
                                        (c2_p |-> primR Tint 1$m (Vint c2) ** c1_p |-> primR Tint 1$m (Vint c1)))
                                with "Hc2 Hc1";
                                [intros ?; apply wp_cmp_locals;
                                   [reflexivity | reflexivity |
                                    unfold int_bound, MAX_ARENA_CAP in *; lia |
                                    unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity] |].
                              iSplit; iIntros (Hc2_ne) "[Hc2 Hc1]";
                                [|iApply (Hcont_no kd_n nnoid ltac:(lia) (fun _ => conj ltac:(lia) ltac:(lia))
                                            Hinv_n Hmv_n Hnu_n Hsi_n Hh_n Hnc_n Haowf_n (fun _ => conj Hg1_n (conj Ho1_n (conj Hl1_n Hpiv_n)))); iFrame].
                              apply bool_decide_eq_true_1 in Hc2_ne.
                              set (garb2 := z_nth db_n.(l_cl_garb) c2 1).
                              set (len2  := z_nth db_n.(l_cl_len)  c2 0).
                              assert (Hlk_g2 : db_n.(l_cl_garb) !! Z.to_nat c2 = Some garb2)
                                by (apply lookup_lt_z_nth; pose proof (dbwf_len_garb _ _ _ Hdbwf_n); lia).
                              assert (Hlk_l2 : db_n.(l_cl_len) !! Z.to_nat c2 = Some len2)
                                by (apply lookup_lt_z_nth; pose proof (dbwf_len_len _ _ _ Hdbwf_n); lia).
                              assert (Hib_g2 : int_bound garb2)
                                by (unfold garb2; eapply Forall_z_nth; [exact (dbwf_ib_garb _ _ _ Hdbwf_n) | pose proof (dbwf_len_garb _ _ _ Hdbwf_n); lia]).
                              assert (Hib_l2 : int_bound len2)
                                by (unfold len2; eapply Forall_z_nth; [exact (dbwf_ib_len _ _ _ Hdbwf_n) | pose proof (dbwf_len_len _ _ _ Hdbwf_n); lia]).
                              unfold kernel_rawR, dbR, int_arrR.
                              iDestruct "Hraw_n" as "(Hst & Hcore & Hheur & (Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits) & Hwatch & Hocc & Hext)".
                              iStep (wp_decl_int_arr tu _ "garb2"%pstring kernel_cls "cl_garb"%pstring "c2"%pstring false)
                                with "Hpgarb Hlgarb Hc2 Hst";
                                [discriminate | reflexivity | reflexivity | lia | exact Hlk_g2 |].
                              iIntros (gb2_p) "Hpgarb Hlgarb Hc2 Hst Hgb2".
                              iStep (wp_decl_int_arr tu _ "len2"%pstring kernel_cls "cl_len"%pstring "c2"%pstring false)
                                with "Hplen Hllen Hc2 Hst";
                                [discriminate | reflexivity | reflexivity | lia | exact Hlk_l2 |].
                              iIntros (l2_p) "Hplen Hllen Hc2 Hst Hl2".
                              iAssert (kernel_rawR this 1 kd_n)
                                with "[Hst Hcore Hheur Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch Hocc Hext]"
                                as "Hraw_n".
                              { unfold kernel_rawR, dbR, int_arrR; iFrame. }
                              iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (garb2 = 0))
                                        (gb2_p |-> primR Tint 1$m (Vint garb2))) with "Hgb2";
                                [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_g2 | exact int_bound_0 | reflexivity] |].
                              iSplit; iIntros (Hg2_0) "Hgb2";
                                [|iApply wp_block_nil;
                                  iApply (Kdel_int_elim l2_p len2); [done|]; iFrame "Hl2";
                                  iApply (Kdel_int_elim gb2_p garb2); [done|]; iFrame "Hgb2";
                                  iApply Kseq_elim_normal;
                                  iApply (Hcont_no kd_n nnoid ltac:(lia) (fun _ => conj ltac:(lia) ltac:(lia))
                                            Hinv_n Hmv_n Hnu_n Hsi_n Hh_n Hnc_n Haowf_n (fun _ => conj Hg1_n (conj Ho1_n (conj Hl1_n Hpiv_n)))); iFrame].
                              apply bool_decide_eq_true_1 in Hg2_0.
                              iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (len2 >= len1))
                                        (l2_p |-> primR Tint 1$m (Vint len2) ** l1_p |-> primR Tint 1$m (Vint len1)))
                                with "Hl2 Hl1";
                                [intros ?; apply wp_cmp_locals; [reflexivity | reflexivity | exact Hib_l2 | exact Hib_l1 | reflexivity] |].
                              iSplit; iIntros (Hl2_ge1) "[Hl2 Hl1]";
                                [|iApply wp_block_nil; iApply Kseq_elim_normal; iApply wp_block_nil;
                                  iApply (Kdel_int_elim l2_p len2); [done|]; iFrame "Hl2";
                                  iApply (Kdel_int_elim gb2_p garb2); [done|]; iFrame "Hgb2";
                                  iApply Kseq_elim_normal;
                                  iApply (Hcont_no kd_n nnoid ltac:(lia) (fun _ => conj ltac:(lia) ltac:(lia))
                                            Hinv_n Hmv_n Hnu_n Hsi_n Hh_n Hnc_n Haowf_n (fun _ => conj Hg1_n (conj Ho1_n (conj Hl1_n Hpiv_n)))); iFrame].
                              apply bool_decide_eq_true_1 in Hl2_ge1.
                              destruct (dbwf_active _ _ _ Hdbwf_n c1 ltac:(lia) Hg1_n) as [Ho1_ge [Hl1_nb [He1_n _]]].
                              rewrite !Ho1_n !Hl1_n in Ho1_ge Hl1_nb He1_n.
                              destruct (dbwf_active _ _ _ Hdbwf_n c2 ltac:(lia) Hg2_0) as [Ho2_ge [Hl2_nb [He2_n Hcl2_vn]]].
                              set (off2 := z_nth db_n.(l_cl_off) c2 0) in *.
                              assert (Hlk_off2 : db_n.(l_cl_off) !! Z.to_nat c2 = Some off2)
                                by (apply lookup_lt_z_nth; pose proof (dbwf_len_off _ _ _ Hdbwf_n); lia).
                              unfold kernel_rawR, dbR, int_arrR.
                              iDestruct "Hraw_n" as "(Hst & Hcore & Hheur & (Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits) & Hwatch & Hocc & Hext)".
                              iStep (wp_decl_int_arr tu _ "off2"%pstring kernel_cls "cl_off"%pstring "c2"%pstring false)
                                with "Hpoff Hloff Hc2 Hst";
                                [discriminate | reflexivity | reflexivity | lia | exact Hlk_off2 |].
                              iIntros (off2_p) "Hpoff Hloff Hc2 Hst Hoff2".
                              iApply (wp_decl_bool_const tu); iIntros (ri_p) "Hri".
                              iApply (wp_decl_int_const tu); [exact int_bound_1|]. iIntros (k1_p) "Hk1".
                              iApply (ib_wp_subclause_scan_loop _ "rest_in"%pstring _ _
                                        this ri_p k1_p l1_p off1_p l2_p off2_p db_n.(p_db_lits)
                                        1 len1 off1 len2 off2 db_n.(l_db_lits)
                                        with "[$Hri $Hk1 $Hl1 $Hoff1 $Hl2 $Hoff2 $Hst $Hplits $Hllits Hcore Hheur Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hwatch Hocc Hext Hgb2 Hc2 Hnoid Hng Hnps Hoid Hg Hps Hpiv Hgb1 Hc1 Hbd Hzero Hone HQ]");
                                [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity |
                                 discriminate | discriminate | discriminate | discriminate |
                                 lia | lia | lia | exact Ho1_ge | lia | exact Ho2_ge | lia | lia |
                                 exact (dbwf_ib_lits _ _ _ Hdbwf_n) |].
                              iIntros (ri_fin Hri_ok) "Hri Hk1 Hl1 Hoff1 Hl2 Hoff2 Hst Hplits Hllits".
                              iStep (wp_block_if_then_r tu _ _ _ _ _ ri_fin
                                        (ri_p |-> primR Tbool 1$m (Vbool ri_fin))) with "Hri";
                                [intros ?; apply wp_op_local_bool_only; reflexivity |].
                              iSplit; iIntros (Hri_t) "Hri".
                              *** (* `rest_in == true`: compact `c2` removing `-pivot`! *)
                                  pose proof (Hri_ok Hri_t) as Hrest_in.
                                  iApply (wp_decl_bool_const tu); iIntros (rnp_p) "Hrnp".
                                  iApply (wp_decl_int_const tu); [exact int_bound_0|]. iIntros (wk_p) "Hwk".
                                  iApply (wp_decl_int_const tu); [exact int_bound_0|]. iIntros (k2_p) "Hk2".
                                  set (orig_lits2 := db_n.(l_db_lits)) in *.
                                  set (OutF_ssr :=
                                    (ri_p   |-> primR Tbool 1$m (Vbool ri_fin) **
                                     k1_p   |-> primR Tint 1$m (Vint len1) **
                                     gb2_p  |-> primR Tint 1$m (Vint garb2) **
                                     c2_p   |-> primR Tint 1$m (Vint c2) **
                                     noid_p |-> primR Tint 1$m (Vint nnoid) **
                                     ng_p   |-> primR Tint 1$m (Vint (ng - 1)) **
                                     nps_p  |-> primR Tint 1$m (Vint np_slot) **
                                     oid_p  |-> primR Tint 1$m (Vint oid_f) **
                                     g_p    |-> primR Tint 1$m (Vint g_f) **
                                     ps_p   |-> primR Tint 1$m (Vint p_slot) **
                                     off1_p |-> primR Tint 1$m (Vint off1) **
                                     l1_p   |-> primR Tint 1$m (Vint len1) **
                                     gb1_p  |-> primR Tint 1$m (Vint garb1) **
                                     c1_p   |-> primR Tint 1$m (Vint c1) **
                                     bd_p   |-> primR Tint 1$m (Vint (bd_n - 1)) **
                                     zero_p |-> primR Tint 1$m (Vint 0) **
                                     one_p  |-> primR Tint 1$m (Vint 1) **
                                     coreR this 1 c_n ** heurR this 1 kd_n.(kd_heur) **
                                     this ,, _field (Field kernel_cls (field_name.Id "num_clauses")) |-> primR Tint 1$m (Vint db_n.(kdb_num_clauses)) **
                                     this ,, _field (Field kernel_cls (field_name.Id "clause_cap"))  |-> primR Tint 1$m (Vint db_n.(kdb_clause_cap)) **
                                     this ,, _field (Field kernel_cls (field_name.Id "num_lits"))    |-> primR Tint 1$m (Vint db_n.(kdb_num_lits)) **
                                     this ,, _field (Field kernel_cls (field_name.Id "lits_cap"))    |-> primR Tint 1$m (Vint db_n.(kdb_lits_cap)) **
                                     this ,, _field (Field kernel_cls (field_name.Id "cl_off"))      |-> primR (Tptr Tint) 1$m (Vptr db_n.(p_cl_off)) **
                                     this ,, _field (Field kernel_cls (field_name.Id "cl_len"))      |-> primR (Tptr Tint) 1$m (Vptr db_n.(p_cl_len)) **
                                     this ,, _field (Field kernel_cls (field_name.Id "cl_red"))      |-> primR (Tptr Tint) 1$m (Vptr db_n.(p_cl_red)) **
                                     this ,, _field (Field kernel_cls (field_name.Id "cl_garb"))     |-> primR (Tptr Tint) 1$m (Vptr db_n.(p_cl_garb)) **
                                     this ,, _field (Field kernel_cls (field_name.Id "cl_glue"))     |-> primR (Tptr Tint) 1$m (Vptr db_n.(p_cl_glue)) **
                                     this ,, _field (Field kernel_cls (field_name.Id "cl_pos"))      |-> primR (Tptr Tint) 1$m (Vptr db_n.(p_cl_pos)) **
                                     this ,, _field (Field kernel_cls (field_name.Id "remap_buf"))   |-> primR (Tptr Tint) 1$m (Vptr db_n.(p_remap)) **
                                     db_n.(p_cl_off)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_n.(l_cl_off) **
                                     db_n.(p_cl_len)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_n.(l_cl_len) **
                                     db_n.(p_cl_red)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_n.(l_cl_red) **
                                     db_n.(p_cl_garb) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_n.(l_cl_garb) **
                                     db_n.(p_cl_glue) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_n.(l_cl_glue) **
                                     db_n.(p_cl_pos)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_n.(l_cl_pos) **
                                     db_n.(p_remap)   |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) db_n.(l_remap) **
                                     watchR this 1 kd_n.(kd_watch) ** occR this 1 o_n ** extR this 1 kd_n.(kd_ext) **
                                     PostQ)%I).
                                  set (I_k2_ssr := fun (rk2 : nat) =>
                                    (Exists (k2 wk : Z) (rnp : bool) (lits_k2 : list Z),
                                       [| k2 = len2 - Z.of_nat rk2 /\ 0 <= k2 <= len2 /\ 0 <= wk <= k2 /\
                                          Z.of_nat (length lits_k2) = db_n.(kdb_lits_cap) /\
                                          List.Forall int_bound lits_k2 /\
                                          (forall idx : Z, 0 <= idx -> (idx < off2 \/ off2 + wk <= idx) ->
                                             lits_k2 !! Z.to_nat idx = orig_lits2 !! Z.to_nat idx) /\
                                          (rnp = false -> wk = k2 /\ lits_k2 = orig_lits2) /\
                                          z_slice lits_k2 off2 wk =
                                            List.filter (fun l => negb (Z.eqb l (-pivot))) (z_slice orig_lits2 off2 k2) |] **
                                       k2_p   |-> primR Tint 1$m (Vint k2) **
                                       wk_p   |-> primR Tint 1$m (Vint wk) **
                                       rnp_p  |-> primR Tbool 1$m (Vbool rnp) **
                                       l2_p   |-> primR Tint 1$m (Vint len2) **
                                       off2_p |-> primR Tint 1$m (Vint off2) **
                                       piv_p  |-> primR Tint 1$m (Vint pivot) **
                                       this   |-> structR kernel_cls 1$m **
                                       this ,, _field (Field kernel_cls (field_name.Id "db_lits")) |-> primR (Tptr Tint) 1$m (Vptr db_n.(p_db_lits)) **
                                       db_n.(p_db_lits) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) lits_k2 **
                                       OutF_ssr)%I).
                                  iApply (wp_block_while_fuel tu _ _ _ _ _ I_k2_ssr (Z.to_nat len2)
                                            with "[Hk2 Hwk Hrnp Hl2 Hoff2 Hpiv Hst Hplits Hllits Hri Hk1 Hgb2 Hc2 Hnoid Hng Hnps Hoid Hg Hps Hoff1 Hl1 Hgb1 Hc1 Hbd Hzero Hone Hcore Hheur Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hwatch Hocc Hext HQ]").
                                  ---- (* Base `k2 = len2`: `if (removed_np) { if (write_k == 1) ... else if (write_k >= 2) ... }` *)
                                       unfold I_k2_ssr, OutF_ssr.
                                       iDestruct 1 as (k2 wk rnp lits_f (Hk2_eq & Hk2_b & Hwk_b & Hll_f & Hib_f & Hout_f & Hrnp_f & Hsl_f))
                                         "(Hk2 & Hwk & Hrnp & Hl2 & Hoff2 & Hpiv & Hst & Hplits & Hllits & Hri & Hk1 & Hgb2 & Hc2 & Hnoid & Hng & Hnps & Hoid & Hg & Hps & Hoff1 & Hl1 & Hgb1 & Hc1 & Hbd & Hzero & Hone & Hcore & Hheur & Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hwatch & Hocc & Hext & HQ)".
                                       replace k2 with len2 in * by lia; clear k2 Hk2_eq Hk2_b.
                                       iStep (wp_cmp_locals tu _ Blt "k2"%pstring "len2"%pstring k2_p l2_p 1 1 len2 len2 false)
                                         with "Hk2 Hl2";
                                         [reflexivity | reflexivity |
                                          unfold int_bound, MAX_KERNEL_VARS in *; lia |
                                          unfold int_bound, MAX_KERNEL_VARS in *; lia |
                                          unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
                                       iIntros (ftk2 Hftk2) "[Hk2 Hl2]". iSplitR; [done|].
                                       (* Shared pop of `k2`, `wk`, `rnp`, `k1`, `ri`, `off2`, `len2`, `gb2` into `Hcont_no`: *)
                                       match goal with |- _ (wp_block _ ?rho_pssr _ ?K_pssr) => set (ρ_pssr0 := rho_pssr); set (K_pssr0 := K_pssr) end.
                                       assert (Hpop_ssr : forall (kd_m : KernelData) (noid_m wk_m : Z) (rnp_m : bool),
                                         -1 <= noid_m < MAX_ARENA_CAP ->
                                         (0 <= noid_m -> noid_m < kd_m.(kd_occ).(ko_num_occ) /\ ng - 1 < Z.of_nat rfn') ->
                                         KernelInv F_orig kd_m ->
                                         kd_m.(kd_core).(kc_max_var) = N ->
                                         kd_m.(kd_core).(kc_unsat)   = false ->
                                         SimplifiedInv kd_m ->
                                         kd_m.(kd_heur) = kd0.(kd_heur) ->
                                         kd_m.(kd_db).(kdb_num_clauses) = NC ->
                                         OccActiveWF N NC kd_m.(kd_occ) ->
                                         (0 <= noid_m ->
                                          z_nth kd_m.(kd_db).(l_cl_garb) c1 1 = 0 /\
                                          z_nth kd_m.(kd_db).(l_cl_off)  c1 0 = off1 /\
                                          z_nth kd_m.(kd_db).(l_cl_len)  c1 0 = len1 /\
                                          z_nth kd_m.(kd_db).(l_db_lits) off1 0 = pivot) ->
                                         k2_p   |-> primR Tint 1$m (Vint len2) **
                                         wk_p   |-> primR Tint 1$m (Vint wk_m) **
                                         rnp_p  |-> primR Tbool 1$m (Vbool rnp_m) **
                                         k1_p   |-> primR Tint 1$m (Vint len1) **
                                         ri_p   |-> primR Tbool 1$m (Vbool ri_fin) **
                                         off2_p |-> primR Tint 1$m (Vint off2) **
                                         l2_p   |-> primR Tint 1$m (Vint len2) **
                                         gb2_p  |-> primR Tint 1$m (Vint garb2) **
                                         c2_p   |-> primR Tint 1$m (Vint c2) **
                                         noid_p |-> primR Tint 1$m (Vint noid_m) **
                                         ng_p   |-> primR Tint 1$m (Vint (ng - 1)) **
                                         nps_p  |-> primR Tint 1$m (Vint np_slot) **
                                         oid_p  |-> primR Tint 1$m (Vint oid_f) **
                                         g_p    |-> primR Tint 1$m (Vint g_f) **
                                         ps_p   |-> primR Tint 1$m (Vint p_slot) **
                                         piv_p  |-> primR Tint 1$m (Vint pivot) **
                                         off1_p |-> primR Tint 1$m (Vint off1) **
                                         l1_p   |-> primR Tint 1$m (Vint len1) **
                                         gb1_p  |-> primR Tint 1$m (Vint garb1) **
                                         c1_p   |-> primR Tint 1$m (Vint c1) **
                                         bd_p   |-> primR Tint 1$m (Vint (bd_n - 1)) **
                                         zero_p |-> primR Tint 1$m (Vint 0) **
                                         one_p  |-> primR Tint 1$m (Vint 1) **
                                         kernel_rawR this 1 kd_m ** PostQ
                                         |-- wp_block tu ρ_pssr0 [] K_pssr0).
                                       { unfold ρ_pssr0, K_pssr0.
                                         intros kd_m noid_m wk_m rnp_m Hnm_b Hnm_pos Hinv_m Hmv_m Hnu_m Hsi_m Hh_m Hnc_m Haowf_m Hc1_m.
                                         iIntros "(Hk2 & Hwk & Hrnp & Hk1 & Hri & Hoff2 & Hl2 & Hgb2 & Hrest_m)".
                                         iApply wp_block_nil.
                                         iApply (Kdel_int_elim k2_p len2); [done|]. iFrame "Hk2".
                                         iApply (Kdel_int_elim wk_p wk_m); [done|]. iFrame "Hwk".
                                         iApply (Kdel_bool_elim rnp_p rnp_m); [done|]. iFrame "Hrnp".
                                         iApply Kseq_elim_normal. iApply wp_block_nil.
                                         iApply (Kdel_int_elim k1_p len1); [done|]. iFrame "Hk1".
                                         iApply (Kdel_bool_elim ri_p ri_fin); [done|]. iFrame "Hri".
                                         iApply (Kdel_int_elim off2_p off2); [done|]. iFrame "Hoff2".
                                         iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kseq_elim_normal.
                                         iApply wp_block_nil.
                                         iApply (Kdel_int_elim l2_p len2); [done|]. iFrame "Hl2".
                                         iApply (Kdel_int_elim gb2_p garb2); [done|]. iFrame "Hgb2".
                                         iApply Kseq_elim_normal.
                                         iApply (Hcont_no kd_m noid_m Hnm_b Hnm_pos Hinv_m Hmv_m Hnu_m Hsi_m Hh_m Hnc_m Haowf_m Hc1_m with "Hrest_m"). }
                                       iStep (wp_block_if_then_r tu _ _ _ _ _ rnp
                                                 (rnp_p |-> primR Tbool 1$m (Vbool rnp))) with "Hrnp";
                                         [intros ?; apply wp_op_local_bool_only; reflexivity |].
                                       iSplit; iIntros (Hrnp_v) "Hrnp".
                                       ++++ (* `removed_np == true`: *)
                                            assert (Hrest_in_n : forall j : Z, 1 <= j < z_nth db_n.(l_cl_len) c1 0 ->
                                              In (z_nth db_n.(l_db_lits) (z_nth db_n.(l_cl_off) c1 0 + j) 0) (clause_of_db db_n c2))
                                              by (rewrite Ho1_n Hl1_n; exact Hrest_in).
                                            destruct (ib_ssr_entails_and_nonempty F_orig kd_n c1 c2 Hinv_n Hnu_n Hsi_n
                                                        ltac:(lia) ltac:(lia) Hg1_n Hg2_0 Hrest_in_n)
                                              as (Hlen_wr & Hent_wr & Hnd_wr & Hfa0_wr).
                                            cbv zeta in Hlen_wr, Hent_wr, Hnd_wr, Hfa0_wr.
                                            change (l_db_lits (kd_db kd_n)) with orig_lits2 in Hlen_wr, Hent_wr, Hnd_wr, Hfa0_wr.
                                            rewrite !Ho1_n !Hpiv_n in Hlen_wr Hent_wr Hnd_wr Hfa0_wr.
                                            change (clause_of_db (kd_db kd_n) c2) with (z_slice orig_lits2 off2 len2) in Hlen_wr, Hent_wr, Hnd_wr, Hfa0_wr.
                                            rewrite -!Hsl_f in Hlen_wr Hent_wr Hnd_wr Hfa0_wr.
                                            assert (Hwk_len : length (z_slice lits_f off2 wk) = Z.to_nat wk)
                                              by (apply z_slice_length; lia).
                                            assert (Hwk_ge1 : 1 <= wk) by lia.
                                            assert (Hincl_wr : incl (z_slice lits_f off2 wk) (clause_of_db db_n c2)).
                                            { rewrite Hsl_f; intros x Hx; apply filter_In in Hx as [Hx _]; exact Hx. }
                                            assert (Hout_len2 : forall idx : Z, 0 <= idx -> (idx < off2 \/ off2 + len2 <= idx) ->
                                              lits_f !! Z.to_nat idx = orig_lits2 !! Z.to_nat idx)
                                              by (intros idx Hidx Hbd; apply (Hout_f idx Hidx); lia).
                                            (* `if (write_k == 1) ... else if (write_k >= 2) ...` *)
                                            iStep (ib_wp_block_if_elif_r _ _ _ _ [] _ (bool_decide (wk = 1))
                                                      (wk_p |-> primR Tint 1$m (Vint wk))) with "Hwk";
                                              [intros ?; apply wp_cmp_local_const;
                                                 [reflexivity | unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 | reflexivity] |].
                                            iSplit; iIntros (Hwk_1) "Hwk".
                                            **** (* `write_k == 1`: unit SSR clause `[u]`! *)
                                                 apply bool_decide_eq_true_1 in Hwk_1; subst wk.
                                                 set (u := z_nth lits_f off2 0).
                                                 assert (Hlk_u : lits_f !! Z.to_nat off2 = Some u) by (apply lookup_lt_z_nth; lia).
                                                 pose proof (ib_z_slice_1 lits_f off2 u Ho2_ge Hlk_u) as Hsl_u.
                                                 assert (Hu_in_c2 : In u (clause_of_db db_n c2))
                                                   by (apply Hincl_wr; rewrite Hsl_u; left; reflexivity).
                                                 rewrite !Hsl_u in Hent_wr Hfa0_wr.
                                                 inversion Hfa0_wr as [| x0_w l0_w Hu_a0 _]; subst x0_w l0_w.
                                                 rewrite List.Forall_forall in Hcl2_vn.
                                                 destruct (Hcl2_vn u Hu_in_c2) as [Hvu Helu].
                                                 destruct Hsi_n as [Hlvl_n _].
                                                 destruct (ib_unit_compacted_clause_assign_preserves_inv F_orig kd_n c2 u lits_f
                                                             Hinv_n Hnu_n Hlvl_n ltac:(lia) Hg2_0 Hu_in_c2 Hu_a0 Hent_wr
                                                             Hll_f Hib_f Hout_len2)
                                                   as [Hinv_u _].
                                                 iStep (wp_decl_int_arr tu _ "u"%pstring kernel_cls "db_lits"%pstring "off2"%pstring false)
                                                   with "Hplits Hllits Hoff2 Hst";
                                                   [discriminate | reflexivity | reflexivity | lia | exact Hlk_u |].
                                                 iIntros (u_p) "Hplits Hllits Hoff2 Hst Hu_loc".
                                                 iStep (wp_stmt_set_arr_vars tu _ kernel_cls "cl_garb"%pstring "c2"%pstring "one"%pstring)
                                                   with "Hpgarb Hlgarb Hst Hc2 Hone";
                                                   [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_g2 |].
                                                 iIntros "Hpgarb Hlgarb Hst Hc2 Hone".
                                                 iStep (wp_decl_mcall1_local _ "uv"%pstring "u"%pstring fn_val m_val _ _
                                                           this u_p 1 1 u 0 (coreR this 1 c_n)
                                                           (this |-> structR kernel_cls 1$m ** coreR this 1 c_n))
                                                   with "Hst Hu_loc Hcore";
                                                   [discriminate | reflexivity | reflexivity | exact m_val_in_tu | reflexivity | done | |].
                                                 ----- intros p1 Qm. iIntros "(Hst & Hp1 & Hcore & HQm)".
                                                       iApply (wp_m_val this p1 1 1 1 NC u c_n with "[$Hst $Hcore $Hp1 HQm]");
                                                         [exact Hcwf_n | rewrite Hmv_n; exact Hvu |].
                                                       iIntros (rp) "Hst Hcore Hp1 Hrp".
                                                       rewrite Hu_a0; iApply ("HQm" with "Hp1 [$Hst $Hcore] Hrp").
                                                 ----- iIntros (uv_p) "[Hst Hcore] Hu_loc Huv".
                                                       iStep (wp_block_if_then_r tu _ _ _ _ _ false
                                                                 (uv_p |-> primR Tint 1$m (Vint 0))) with "Huv";
                                                         [intros ?; apply wp_cmp_local_const; [reflexivity | exact int_bound_0 | exact int_bound_0 | reflexivity] |].
                                                       iSplit; [iIntros (Hbad); discriminate | iIntros (_) "Huv"].
                                                       iStep (wp_block_if_then_r tu _ _ _ _ _ true
                                                                 (uv_p |-> primR Tint 1$m (Vint 0))) with "Huv";
                                                         [intros ?; apply wp_cmp_local_const; [reflexivity | exact int_bound_0 | exact int_bound_0 | reflexivity] |].
                                                       iSplit; [|iIntros (Hbad); discriminate].
                                                       iIntros (_) "Huv".
                                                       iStep (ib_wp_assign_lit_neg1 _ "u"%pstring [] _ this u_p 1 1 NC c_n u)
                                                         with "Hst Hcore Hu_loc";
                                                         [reflexivity | reflexivity | exact Hcwf_n | rewrite Hmv_n; exact Hvu | exact Helu | exact Hu_a0 |].
                                                       iIntros "Hst Hc_u Hu_loc".
                                                       iApply wp_block_nil. iApply Kseq_elim_normal.
                                                       set (kd_u :=
                                                         {| kd_core := core_assign_lit c_n u (-1); kd_heur := kd_n.(kd_heur);
                                                            kd_db := {| kdb_num_clauses := db_n.(kdb_num_clauses); kdb_clause_cap := db_n.(kdb_clause_cap);
                                                                        kdb_num_lits := db_n.(kdb_num_lits); kdb_lits_cap := db_n.(kdb_lits_cap);
                                                                        p_cl_off := db_n.(p_cl_off); l_cl_off := db_n.(l_cl_off);
                                                                        p_cl_len := db_n.(p_cl_len); l_cl_len := db_n.(l_cl_len);
                                                                        p_cl_red := db_n.(p_cl_red); l_cl_red := db_n.(l_cl_red);
                                                                        p_cl_garb := db_n.(p_cl_garb); l_cl_garb := <[Z.to_nat c2 := 1]> db_n.(l_cl_garb);
                                                                        p_cl_glue := db_n.(p_cl_glue); l_cl_glue := db_n.(l_cl_glue);
                                                                        p_cl_pos := db_n.(p_cl_pos); l_cl_pos := db_n.(l_cl_pos);
                                                                        p_remap := db_n.(p_remap); l_remap := db_n.(l_remap);
                                                                        p_db_lits := db_n.(p_db_lits); l_db_lits := lits_f |};
                                                            kd_watch := kd_n.(kd_watch); kd_occ := o_n; kd_ext := kd_n.(kd_ext) |}).
                                                       iAssert (kernel_stateR this 1 F_orig kd_u)
                                                         with "[Hst Hc_u Hheur Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hwatch Hocc Hext]"
                                                         as "Hst_u".
                                                       { unfold kernel_stateR, kernel_rawR, dbR, int_arrR, kd_u; simpl; iFrame; iPureIntro; exact Hinv_u. }
                                                       iStep (ib_wp_simplify_stateR _ _ _ this F_orig kd_u) with "Hst_u"; [reflexivity|].
                                                       iIntros (kd_si (Hmv_si & Hh_si & _ & _ & Hnc_si & _ & _ & Hnu_si)) "[Hraw_si %Hinv_si]".
                                                       simpl in Hmv_si, Hh_si, Hnc_si; rewrite Hmv_n in Hmv_si; rewrite Hh_n in Hh_si; rewrite Hnc_n in Hnc_si.
                                                       unfold kernel_rawR, coreR.
                                                       iDestruct "Hraw_si" as "(Hst & (Hm & Hu_f & Hc_rsi) & Hk_rsi)".
                                                       iStep (wp_block_if_then_r tu _ _ _ _ _ kd_si.(kd_core).(kc_unsat)
                                                                 (this ,, _field (Field kernel_cls (field_name.Id "unsat")) |-> primR Tbool 1$m (Vbool kd_si.(kd_core).(kc_unsat)) **
                                                                  this |-> structR kernel_cls 1$m))
                                                         with "Hu_f Hst";
                                                         [intros ?; apply (wp_op_field_bool_only _ _ kernel_cls "unsat"%pstring false); reflexivity |].
                                                       iSplit; iIntros (Hu_si) "[Hu_f Hst]".
                                                       +++++ (* `unsat == true`: early return from `subsume_round()`! *)
                                                             iApply wp_block_return_void; [reflexivity|].
                                                             iApply Kseq_elim_ret_void.
                                                             iApply (Kdel_int_elim uv_p 0); [done|]. iFrame "Huv".
                                                             iApply (Kdel_int_elim u_p u); [done|]. iFrame "Hu_loc".
                                                             iApply Kseq_elim_ret_void. iApply Kseq_elim_ret_void.
                                                             unfold K_pssr0.
                                                             iApply (Kdel_int_elim k2_p len2); [done|]. iFrame "Hk2".
                                                             iApply (Kdel_int_elim wk_p 1); [done|]. iFrame "Hwk".
                                                             iApply (Kdel_bool_elim rnp_p rnp); [done|]. iFrame "Hrnp".
                                                             iApply Kseq_elim_ret_void.
                                                             iApply (Kdel_int_elim k1_p len1); [done|]. iFrame "Hk1".
                                                             iApply (Kdel_bool_elim ri_p ri_fin); [done|]. iFrame "Hri".
                                                             iApply (Kdel_int_elim off2_p off2); [done|]. iFrame "Hoff2".
                                                             iApply Kseq_elim_ret_void. iApply Kseq_elim_ret_void.
                                                             iApply (Kdel_int_elim l2_p len2); [done|]. iFrame "Hl2".
                                                             iApply (Kdel_int_elim gb2_p garb2); [done|]. iFrame "Hgb2".
                                                             iApply Kseq_elim_ret_void.
                                                             unfold K_sn0.
                                                             iApply (Kdel_int_elim c2_p c2); [done|]. iFrame "Hc2".
                                                             iApply Kseq_elim_ret_void. iApply Kloop_elim_ret_void.
                                                             unfold K_eno0.
                                                             iApply (Kdel_int_elim ng_p (ng - 1)); [done|]. iFrame "Hng".
                                                             iApply (Kdel_int_elim noid_p nnoid); [done|]. iFrame "Hnoid".
                                                             iApply (Kdel_int_elim nps_p np_slot); [done|]. iFrame "Hnps".
                                                             iApply (Kdel_int_elim g_p g_f); [done|]. iFrame "Hg".
                                                             iApply (Kdel_int_elim oid_p oid_f); [done|]. iFrame "Hoid".
                                                             iApply (Kdel_int_elim ps_p p_slot); [done|]. iFrame "Hps".
                                                             iApply (Kdel_int_elim piv_p pivot); [done|]. iFrame "Hpiv".
                                                             iApply (Kdel_int_elim off1_p off1); [done|]. iFrame "Hoff1".
                                                             iApply Kseq_elim_ret_void. iApply Kseq_elim_ret_void. iApply Kseq_elim_ret_void.
                                                             unfold K_sc10.
                                                             iApply (Kdel_int_elim l1_p len1); [done|]. iFrame "Hl1".
                                                             iApply (Kdel_int_elim gb1_p garb1); [done|]. iFrame "Hgb1".
                                                             iApply Kseq_elim_ret_void. iApply Kloop_elim_ret_void. iApply Kseq_elim_ret_void.
                                                             iApply (Kdel_int_elim c1_p c1); [done|]. iFrame "Hc1".
                                                             iApply (Kdel_int_elim bd_p (bd_n - 1)); [done|]. iFrame "Hbd".
                                                             iApply (Kdel_int_elim zero_p 0); [done|]. iFrame "Hzero".
                                                             iApply (Kdel_int_elim one_p 1); [done|]. iFrame "Hone".
                                                             iApply Kmeth_void_direct. iIntros (rp) "Hrp".
                                                             unfold PostQ.
                                                             iApply ("HQ" $! rp kd_si with "[%] [Hst Hm Hu_f Hc_rsi Hk_rsi] Hrp").
                                                             ***** unfold PostP; rewrite Hh_si; refine (conj Hmv_si (conj eq_refl eq_refl)).
                                                             ***** unfold kernel_stateR, kernel_rawR, coreR; iFrame; iPureIntro; exact Hinv_si.
                                                       +++++ (* `unsat == false`: `build_irred_occ(); noid = -1;` *)
                                                             destruct (Hnu_si Hu_si) as [Hsi_si _].
                                                             iAssert (kernel_stateR this 1 F_orig kd_si)
                                                               with "[Hst Hm Hu_f Hc_rsi Hk_rsi]" as "Hst_si".
                                                             { unfold kernel_stateR, kernel_rawR, coreR; iFrame; iPureIntro; exact Hinv_si. }
                                                             iStep (ib_wp_build_occ_stateR _ _ _ this F_orig kd_si) with "Hst_si"; [reflexivity|].
                                                             iIntros (o_si [Haowf_si _]) "[Hraw_fin %Hinv_fin]".
                                                             rewrite Hmv_si Hnc_si in Haowf_si.
                                                             iStep (wp_stmt_set_local_neg_const _ "noid"%pstring [] _ noid_p nnoid 1) with "Hnoid";
                                                               [reflexivity | exact int_bound_1 | exact int_bound_m1 |].
                                                             iIntros "Hnoid". iApply wp_block_nil.
                                                             iApply (Kdel_int_elim uv_p 0); [done|]. iFrame "Huv".
                                                             iApply (Kdel_int_elim u_p u); [done|]. iFrame "Hu_loc".
                                                             iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kseq_elim_normal.
                                                             iApply (Hpop_ssr _ (-1) 1 rnp
                                                                       (conj ltac:(lia) ltac:(unfold MAX_ARENA_CAP; lia))
                                                                       (fun Hb => ltac:(lia))
                                                                       Hinv_fin Hmv_si Hu_si Hsi_si Hh_si Hnc_si Haowf_si
                                                                       (fun Hb => ltac:(lia)));
                                                               iFrame.
                                            **** (* `write_k >= 2`: `cl_len[c2] = write_k;` *)
                                                 apply bool_decide_eq_false_1 in Hwk_1.
                                                 assert (Hwk_2 : 2 <= wk <= len2) by lia.
                                                 iApply (ib_wp_if_skip_r _ _ _ [] _ (bool_decide (wk >= 2))
                                                           (wk_p |-> primR Tint 1$m (Vint wk))
                                                           with "[$Hwk Hk2 Hrnp Hl2 Hoff2 Hpiv Hst Hplits Hllits Hri Hk1 Hgb2 Hc2 Hnoid Hng Hnps Hoid Hg Hps Hoff1 Hl1 Hgb1 Hc1 Hbd Hzero Hone Hcore Hheur Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hwatch Hocc Hext HQ]");
                                                   [intros ?; apply wp_cmp_local_const;
                                                      [reflexivity | unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_2 | reflexivity] |].
                                                 iSplit; iIntros (Hwk_ge2_b) "Hwk"; [|apply bool_decide_eq_false_1 in Hwk_ge2_b; lia].
                                                 destruct Hsi_n as (Hlvl_n & Hprop_n & Hcl_si_n).
                                                 assert (Hout_sh2 : forall idx : Z,
                                                   (0 <= idx < off2 \/ off2 + wk <= idx < db_n.(kdb_lits_cap)) ->
                                                   lits_f !! Z.to_nat idx = orig_lits2 !! Z.to_nat idx)
                                                   by (intros idx Hbd; apply Hout_f; lia).
                                                 destruct (kernel_shrink_clause_preserves_inv F_orig kd_n c2 wk lits_f
                                                             Hinv_n Hnu_n Hlvl_n ltac:(lia) Hg2_0 Hwk_2 Hll_f Hib_f
                                                             Hout_sh2 Hincl_wr Hent_wr)
                                                   as [_ [Hinv_sh2 [Hcl_sh2_c2 Hcl_sh2_oth]]].
                                                 assert (Hsi_sh2 : SimplifiedInv
                                                   {| kd_core := c_n; kd_heur := kd_n.(kd_heur);
                                                      kd_db := {| kdb_num_clauses := db_n.(kdb_num_clauses); kdb_clause_cap := db_n.(kdb_clause_cap);
                                                                  kdb_num_lits := db_n.(kdb_num_lits); kdb_lits_cap := db_n.(kdb_lits_cap);
                                                                  p_cl_off := db_n.(p_cl_off); l_cl_off := db_n.(l_cl_off);
                                                                  p_cl_len := db_n.(p_cl_len); l_cl_len := <[Z.to_nat c2 := wk]> db_n.(l_cl_len);
                                                                  p_cl_red := db_n.(p_cl_red); l_cl_red := db_n.(l_cl_red);
                                                                  p_cl_garb := db_n.(p_cl_garb); l_cl_garb := db_n.(l_cl_garb);
                                                                  p_cl_glue := db_n.(p_cl_glue); l_cl_glue := db_n.(l_cl_glue);
                                                                  p_cl_pos := db_n.(p_cl_pos); l_cl_pos := db_n.(l_cl_pos);
                                                                  p_remap := db_n.(p_remap); l_remap := db_n.(l_remap);
                                                                  p_db_lits := db_n.(p_db_lits); l_db_lits := lits_f |};
                                                      kd_watch := kd_n.(kd_watch); kd_occ := o_n; kd_ext := kd_n.(kd_ext) |}).
                                                 { unfold SimplifiedInv; simpl; refine (conj Hlvl_n (conj Hprop_n _)).
                                                   intros j Hj Hgj; destruct (Z.eq_dec j c2) as [-> | Hnej];
                                                     [change (clause_of_db _ c2) with (clause_of_db {| kdb_num_clauses := db_n.(kdb_num_clauses); kdb_clause_cap := db_n.(kdb_clause_cap); kdb_num_lits := db_n.(kdb_num_lits); kdb_lits_cap := db_n.(kdb_lits_cap); p_cl_off := db_n.(p_cl_off); l_cl_off := db_n.(l_cl_off); p_cl_len := db_n.(p_cl_len); l_cl_len := <[Z.to_nat c2 := wk]> db_n.(l_cl_len); p_cl_red := db_n.(p_cl_red); l_cl_red := db_n.(l_cl_red); p_cl_garb := db_n.(p_cl_garb); l_cl_garb := db_n.(l_cl_garb); p_cl_glue := db_n.(p_cl_glue); l_cl_glue := db_n.(l_cl_glue); p_cl_pos := db_n.(p_cl_pos); l_cl_pos := db_n.(l_cl_pos); p_remap := db_n.(p_remap); l_remap := db_n.(l_remap); p_db_lits := db_n.(p_db_lits); l_db_lits := lits_f |} c2);
                                                      rewrite Hcl_sh2_c2; refine (conj Hnd_wr Hfa0_wr) |
                                                      change (clause_of_db _ j) with (clause_of_db {| kdb_num_clauses := db_n.(kdb_num_clauses); kdb_clause_cap := db_n.(kdb_clause_cap); kdb_num_lits := db_n.(kdb_num_lits); kdb_lits_cap := db_n.(kdb_lits_cap); p_cl_off := db_n.(p_cl_off); l_cl_off := db_n.(l_cl_off); p_cl_len := db_n.(p_cl_len); l_cl_len := <[Z.to_nat c2 := wk]> db_n.(l_cl_len); p_cl_red := db_n.(p_cl_red); l_cl_red := db_n.(l_cl_red); p_cl_garb := db_n.(p_cl_garb); l_cl_garb := db_n.(l_cl_garb); p_cl_glue := db_n.(p_cl_glue); l_cl_glue := db_n.(l_cl_glue); p_cl_pos := db_n.(p_cl_pos); l_cl_pos := db_n.(l_cl_pos); p_remap := db_n.(p_remap); l_remap := db_n.(l_remap); p_db_lits := db_n.(p_db_lits); l_db_lits := lits_f |} j);
                                                      rewrite (Hcl_sh2_oth j Hj Hnej Hgj); exact (Hcl_si_n j Hj Hgj)]. }
                                                 assert (Hpiv_sh2 : z_nth lits_f off1 0 = pivot).
                                                 { assert (Hdisj12 : off1 + len1 <= off2 \/ off2 + len2 <= off1).
                                                   { rewrite -Ho1_n -Hl1_n; destruct (Z_lt_ge_dec c1 c2) as [Hlt12 | Hge12];
                                                       [left; exact (dbwf_disjoint _ _ _ Hdbwf_n c1 c2 (proj1 Hc1_rng) Hlt12 ltac:(lia) Hg1_n Hg2_0) |
                                                        right; exact (dbwf_disjoint _ _ _ Hdbwf_n c2 c1 (proj1 Hc2_rng) ltac:(lia) ltac:(lia) Hg2_0 Hg1_n)]. }
                                                   apply z_nth_lookup; [exact Ho1_ge|].
                                                   rewrite (Hout_f off1 Ho1_ge ltac:(lia)).
                                                   rewrite -Hpiv_n; apply lookup_lt_z_nth; lia. }
                                                 iStep (wp_stmt_set_arr_vars tu _ kernel_cls "cl_len"%pstring "c2"%pstring "write_k"%pstring)
                                                   with "Hplen Hllen Hst Hc2 Hwk";
                                                   [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_l2 |].
                                                 iIntros "Hplen Hllen Hst Hc2 Hwk".
                                                 iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kseq_elim_normal.
                                                 match type of Hsi_sh2 with SimplifiedInv ?kd_sh2 =>
                                                   iApply (Hpop_ssr kd_sh2 nnoid wk rnp
                                                             ltac:(lia) (fun _ => conj ltac:(simpl; lia) ltac:(lia))
                                                             Hinv_sh2 Hmv_n Hnu_n Hsi_sh2 Hh_n Hnc_n Haowf_n)
                                                 end.
                                                 ----- intros _; simpl; rewrite z_nth_insert_ne; [refine (conj Hg1_n (conj Ho1_n (conj Hl1_n Hpiv_sh2))) | lia..].
                                                 ----- unfold kernel_rawR, dbR, int_arrR; simpl; iFrame.
                                       ++++ (* `removed_np == false`: `lits_f = orig_lits2`, nothing modified! *)
                                            destruct (Hrnp_f Hrnp_v) as [_ ->].
                                            iApply (Hpop_ssr kd_n nnoid wk rnp
                                                      ltac:(lia) (fun _ => conj ltac:(lia) ltac:(lia))
                                                      Hinv_n Hmv_n Hnu_n Hsi_n Hh_n Hnc_n Haowf_n
                                                      (fun _ => conj Hg1_n (conj Ho1_n (conj Hl1_n Hpiv_n)))).
                                            unfold kernel_rawR, dbR, int_arrR; iFrame.
                                  ---- (* Step `0 <= k2 < len2` of `I_k2_ssr`: *)
                                       intros rk2'. unfold I_k2_ssr.
                                       iDestruct 1 as (k2 wk rnp lits_k2 (Hk2_eq & Hk2_b & Hwk_b & Hll_k2 & Hib_k2 & Hout_k2 & Hrnp_k2 & Hsl_k2))
                                         "(Hk2 & Hwk & Hrnp & Hl2 & Hoff2 & Hpiv & Hst & Hplits & Hllits & Hout_s)".
                                       assert (Hk2_lt : 0 <= k2 < len2) by lia.
                                       iStep (wp_cmp_locals tu _ Blt "k2"%pstring "len2"%pstring k2_p l2_p 1 1 k2 len2 true)
                                         with "Hk2 Hl2";
                                         [reflexivity | reflexivity |
                                          unfold int_bound, MAX_KERNEL_VARS in *; lia |
                                          unfold int_bound, MAX_KERNEL_VARS in *; lia |
                                          unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
                                       iIntros (ftk2 Hftk2) "[Hk2 Hl2]". iExists true. iSplitR; [done|].
                                       set (idx2 := off2 + k2).
                                       set (lit2 := z_nth orig_lits2 idx2 0).
                                       assert (Hlk_orig2 : orig_lits2 !! Z.to_nat idx2 = Some lit2)
                                         by (apply lookup_lt_z_nth; unfold idx2; lia).
                                       assert (Hlk_k2 : lits_k2 !! Z.to_nat idx2 = Some lit2)
                                         by (rewrite (Hout_k2 idx2 ltac:(unfold idx2; lia) (or_intror ltac:(unfold idx2; lia))); exact Hlk_orig2).
                                       assert (Hib_lit2 : int_bound lit2)
                                         by (unfold lit2; eapply Forall_z_nth; [exact (dbwf_ib_lits _ _ _ Hdbwf_n) | unfold idx2; lia]).
                                       assert (Hsl_orig_snoc : z_slice orig_lits2 off2 (k2 + 1) = z_slice orig_lits2 off2 k2 ++ [lit2])
                                         by exact (z_slice_snoc orig_lits2 off2 k2 lit2 Ho2_ge ltac:(lia) Hlk_orig2).
                                       iStep (wp_decl_int_op_vars tu _ "idx2"%pstring "off2"%pstring "k2"%pstring Badd _ _
                                                 off2_p k2_p 1 1 off2 k2 idx2) with "Hoff2 Hk2";
                                         [discriminate | discriminate | reflexivity | reflexivity |
                                          unfold int_bound, MAX_ARENA_CAP in *; lia |
                                          unfold int_bound, MAX_KERNEL_VARS in *; lia |
                                          unfold idx2, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
                                       iIntros (idx2_p) "Hoff2 Hk2 Hidx2".
                                       iStep (wp_decl_int_arr tu _ "lit2"%pstring kernel_cls "db_lits"%pstring "idx2"%pstring false)
                                         with "Hplits Hllits Hidx2 Hst";
                                         [discriminate | reflexivity | reflexivity | unfold idx2; lia | exact Hlk_k2 |].
                                       iIntros (lit2_p) "Hplits Hllits Hidx2 Hst Hlit2".
                                       iStep (wp_block_if_seq_r tu _ _ _ _ _ _ (bool_decide (lit2 <> -pivot))
                                                 (lit2_p |-> primR Tint 1$m (Vint lit2) ** piv_p |-> primR Tint 1$m (Vint pivot)))
                                         with "Hlit2 Hpiv";
                                         [intros ?; apply wp_cmp_local_neg_local;
                                            [reflexivity | reflexivity | exact Hib_lit2 | exact Hib_piv | exact Hib_npiv | reflexivity] |].
                                       iSplit; iIntros (Hne_np) "[Hlit2 Hpiv]".
                                       ++++ apply bool_decide_eq_true_1 in Hne_np.
                                            set (dst := off2 + wk).
                                            assert (Hlk_dst : lits_k2 !! Z.to_nat dst = Some (z_nth lits_k2 dst 0))
                                              by (apply lookup_lt_z_nth; unfold dst; lia).
                                            iStep (wp_decl_int_op_vars tu _ "dst"%pstring "off2"%pstring "write_k"%pstring Badd _ _
                                                      off2_p wk_p 1 1 off2 wk dst) with "Hoff2 Hwk";
                                              [discriminate | discriminate | reflexivity | reflexivity |
                                               unfold int_bound, MAX_ARENA_CAP in *; lia |
                                               unfold int_bound, MAX_KERNEL_VARS in *; lia |
                                               unfold dst, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
                                            iIntros (dst_p) "Hoff2 Hwk Hdst".
                                            iStep (wp_stmt_set_arr_vars tu _ kernel_cls "db_lits"%pstring "dst"%pstring "lit2"%pstring)
                                              with "Hplits Hllits Hst Hdst Hlit2";
                                              [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | unfold dst; lia | exact Hlk_dst |].
                                            iIntros "Hplits Hllits Hst Hdst Hlit2".
                                            iStep (wp_stmt_op_local_const tu _ "write_k"%pstring Badd [] _ wk_p wk 1 (wk + 1)) with "Hwk";
                                              [exact cadical_tu_cpp17 | reflexivity |
                                               unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
                                               unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
                                            iIntros "Hwk". iApply wp_block_nil.
                                            iApply (Kdel_int_elim dst_p dst); [done|]. iFrame "Hdst".
                                            iApply Kseq_elim_normal.
                                            iStep (wp_stmt_op_local_const tu _ "k2"%pstring Badd [] _ k2_p k2 1 (k2 + 1)) with "Hk2";
                                              [exact cadical_tu_cpp17 | reflexivity |
                                               unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
                                               unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
                                            iIntros "Hk2". iApply wp_block_nil.
                                            iApply (Kdel_int_elim lit2_p lit2); [done|]. iFrame "Hlit2".
                                            iApply (Kdel_int_elim idx2_p idx2); [done|]. iFrame "Hidx2".
                                            iApply Kloop_elim_normal. iNext.
                                            set (lits_nx := <[Z.to_nat dst := lit2]> lits_k2).
                                            unfold I_k2_ssr; iExists (k2 + 1), (wk + 1), rnp, lits_nx; iFrame; iPureIntro.
                                            refine (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia)
                                                     (conj (ltac:(unfold lits_nx; rewrite length_insert; exact Hll_k2))
                                                     (conj (Forall_insert_Z _ _ _ _ Hib_k2 Hib_lit2) (conj _ (conj _ _))))))).
                                            **** intros idx Hidx Hbd; unfold lits_nx; rewrite list_lookup_insert_ne;
                                                   [apply (Hout_k2 idx Hidx); lia | unfold dst; lia].
                                            **** intros Hrnp0; destruct (Hrnp_k2 Hrnp0) as [-> ->].
                                                 split; [reflexivity | unfold lits_nx, dst; exact (list_insert_id orig_lits2 (Z.to_nat idx2) lit2 Hlk_orig2)].
                                            **** unfold lits_nx; rewrite (z_slice_snoc (<[Z.to_nat dst := lit2]> lits_k2) off2 wk lit2 Ho2_ge ltac:(lia));
                                                   [|unfold dst; apply list_lookup_insert_eq; lia].
                                                 rewrite (z_slice_insert_outside lits_k2 off2 wk dst lit2 Ho2_ge ltac:(lia) ltac:(unfold dst; lia) ltac:(unfold dst; lia)).
                                                 rewrite Hsl_k2 Hsl_orig_snoc filter_app; cbn [List.filter].
                                                 replace (lit2 =? -pivot) with false by (symmetry; apply Z.eqb_neq; exact Hne_np); reflexivity.
                                       ++++ apply bool_decide_eq_false_1 in Hne_np.
                                            iStep (wp_stmt_set_local_bool tu _ "removed_np"%pstring [] _ rnp_p rnp true) with "Hrnp";
                                              [exact cadical_tu_cpp17 | reflexivity |].
                                            iIntros "Hrnp". iApply wp_block_nil. iApply Kseq_elim_normal.
                                            iStep (wp_stmt_op_local_const tu _ "k2"%pstring Badd [] _ k2_p k2 1 (k2 + 1)) with "Hk2";
                                              [exact cadical_tu_cpp17 | reflexivity |
                                               unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
                                               unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
                                            iIntros "Hk2". iApply wp_block_nil.
                                            iApply (Kdel_int_elim lit2_p lit2); [done|]. iFrame "Hlit2".
                                            iApply (Kdel_int_elim idx2_p idx2); [done|]. iFrame "Hidx2".
                                            iApply Kloop_elim_normal. iNext.
                                            unfold I_k2_ssr; iExists (k2 + 1), wk, true, lits_k2; iFrame; iPureIntro.
                                            refine (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia)
                                                     (conj Hll_k2 (conj Hib_k2 (conj Hout_k2 (conj (fun Hb => ltac:(discriminate)) _))))))).
                                            rewrite Hsl_k2 Hsl_orig_snoc filter_app; cbn [List.filter].
                                            replace (lit2 =? -pivot) with true by (symmetry; apply Z.eqb_eq; lia); simpl; rewrite app_nil_r; reflexivity.
                                  ---- (* Establish `I_k2_ssr`: *)
                                       unfold I_k2_ssr, OutF_ssr; iExists 0, 0, false, orig_lits2; iFrame; iPureIntro.
                                       rewrite !z_slice_0; simpl.
                                       refine (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia)
                                                (conj Hll_n (conj (dbwf_ib_lits _ _ _ Hdbwf_n)
                                                (conj (fun _ _ _ => eq_refl) (conj (fun _ => conj eq_refl eq_refl) eq_refl))))))).
                              *** (* `rest_in == false`: *)
                                  iApply wp_block_nil.
                                  iApply (Kdel_int_elim k1_p len1); [done|]. iFrame "Hk1".
                                  iApply (Kdel_bool_elim ri_p ri_fin); [done|]. iFrame "Hri".
                                  iApply (Kdel_int_elim off2_p off2); [done|]. iFrame "Hoff2".
                                  iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kseq_elim_normal.
                                  iApply wp_block_nil.
                                  iApply (Kdel_int_elim l2_p len2); [done|]. iFrame "Hl2".
                                  iApply (Kdel_int_elim gb2_p garb2); [done|]. iFrame "Hgb2".
                                  iApply Kseq_elim_normal.
                                  iApply (Hcont_no kd_n nnoid ltac:(lia) (fun _ => conj ltac:(lia) ltac:(lia))
                                            Hinv_n Hmv_n Hnu_n Hsi_n Hh_n Hnc_n Haowf_n
                                            (fun _ => conj Hg1_n (conj Ho1_n (conj Hl1_n Hpiv_n)))).
                                  unfold kernel_rawR, dbR, int_arrR; iFrame.
                      * apply bool_decide_eq_false_1 in Hge_no.
                        iExists false. iSplitR; [done|].
                        iApply (Hexit_no kd_n noid ng bd_n Hbd_n Hinv_n Hmv_n Hnu_n Hsi_n Hh_n Hnc_n Haowf_n); iFrame.
                    + (* Establish `I_no`: *)
                      unfold I_no; iExists kd_a, noid0, NO_c, bd_a; iFrame; iPureIntro.
                      rewrite Ho_a Hoff_a Hlen_a Hlits_a Hc_a.
                      refine (conj ltac:(lia) (conj (fun _ => ltac:(lia)) (conj ltac:(lia) (conj Hbd_a
                               (conj Hinv_a (conj Hmv_c (conj Hnu_c (conj Hsi_a (conj Hh_a (conj Hnc_a
                               (conj Haowf_c (conj (fun _ => conj Hg1_a (conj eq_refl (conj eq_refl eq_refl)))
                               (conj (fun _ => ltac:(lia)) (or_introl ltac:(lia))))))))))))))). }
                (* Prove Phase A `while (oid >= 0)` via `wp_block_while_fuel` with fuel `S (Z.to_nat NO_c)`: *)
                iApply (wp_block_while_fuel tu _ _ _ _ _ I_oid (S (Z.to_nat NO_c))
                          with "[Hoid Hg Hps Hpiv Hoff1 Hl1 Hgb1 Hc1 Hbd Hzero Hone Hraw_c HQ]").
                ---- (* Base `rfo = 0%nat`: *)
                   unfold I_oid.
                   iDestruct 1 as (kd_o oid g bd_o (Hoid_b & _ & Hbd_o & Hinv_o & Hc_o & Hh_o & Ho_o & Hnc_o & Hoff_o & Hlen_o & Hlits_o & Hg1_o & Hsi_o & Hro0 & _))
                     "(Hoid & Hg & Hps & Hpiv & Hoff1 & Hl1 & Hgb1 & Hc1 & Hbd & Hzero & Hone & Hraw_o & HQ)".
                   pose proof (Hro0 eq_refl) as Hneg_o.
                   iStep (wp_cmp_local_const tu _ Bge "oid"%pstring oid_p 1 oid 0 false) with "Hoid";
                     [reflexivity | unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_0 |
                      unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
                   iIntros (fto Hfto) "Hoid". iSplitR; [done|].
                   iApply (Hphase_ssr kd_o oid g bd_o Hbd_o Hinv_o Hc_o Hh_o Ho_o Hnc_o Hoff_o Hlen_o Hlits_o Hg1_o Hsi_o); iFrame.
                ---- (* Step `rfo = S rfo'`: *)
                   intros rfo'. unfold I_oid.
                   iDestruct 1 as (kd_o oid g bd_o (Hoid_b & Hg_b & Hbd_o & Hinv_o & Hc_o & Hh_o & Ho_o & Hnc_o & Hoff_o & Hlen_o & Hlits_o & Hg1_o & Hsi_o & _ & Hstep_o))
                     "(Hoid & Hg & Hps & Hpiv & Hoff1 & Hl1 & Hgb1 & Hc1 & Hbd & Hzero & Hone & Hraw_o & HQ)".
                   iStep (wp_cmp_local_const tu _ Bge "oid"%pstring oid_p 1 oid 0 (bool_decide (oid >= 0))) with "Hoid";
                     [reflexivity | unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_0 | reflexivity |].
                   iIntros (fto Hfto) "Hoid".
                   destruct (bool_decide (oid >= 0)) eqn:Hge_o.
                   ++++ apply bool_decide_eq_true_1 in Hge_o.
                      iExists true. iSplitR; [done|].
                      iStep (ib_wp_block_if_elif_r _ _ _ _ [] _ (bool_decide (g <= 0))
                                (g_p |-> primR Tint 1$m (Vint g))) with "Hg";
                        [intros ?; apply wp_cmp_local_const;
                           [reflexivity | unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_0 | reflexivity] |].
                      iSplit; iIntros (Hg_le) "Hg".
                      ** iStep (wp_stmt_set_local_neg_const _ "oid"%pstring [] _ oid_p oid 1) with "Hoid";
                           [reflexivity | exact int_bound_1 | exact int_bound_m1 |].
                         iIntros "Hoid". iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                         iApply Kloop_elim_normal. iNext.
                         unfold I_oid; iExists kd_o, (-1), g, bd_o; iFrame; iPureIntro.
                         refine (conj ltac:(lia) (conj Hg_b (conj Hbd_o (conj Hinv_o (conj Hc_o (conj Hh_o
                                  (conj Ho_o (conj Hnc_o (conj Hoff_o (conj Hlen_o (conj Hlits_o
                                  (conj Hg1_o (conj Hsi_o (conj (fun _ => ltac:(lia)) (or_intror ltac:(lia)))))))))))))))).
                      ** apply bool_decide_eq_false_1 in Hg_le.
                         iApply (ib_wp_if_seq_r _ _ _ _ [] _ (bool_decide (bd_o <= 0))
                                   (bd_p |-> primR Tint 1$m (Vint bd_o))
                                   with "[$Hbd Hoid Hg Hps Hpiv Hoff1 Hl1 Hgb1 Hc1 Hzero Hone Hraw_o HQ]");
                           [intros ?; apply wp_cmp_local_const; [reflexivity | unfold int_bound; lia | exact int_bound_0 | reflexivity] |].
                         iSplit; iIntros (Hbdo_le) "Hbd".
                         --- iStep (wp_stmt_set_local_neg_const _ "oid"%pstring [] _ oid_p oid 1) with "Hoid";
                               [reflexivity | exact int_bound_1 | exact int_bound_m1 |].
                             iIntros "Hoid". iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                             iApply Kloop_elim_normal. iNext.
                             unfold I_oid; iExists kd_o, (-1), g, bd_o; iFrame; iPureIntro.
                             refine (conj ltac:(lia) (conj Hg_b (conj Hbd_o (conj Hinv_o (conj Hc_o (conj Hh_o
                                      (conj Ho_o (conj Hnc_o (conj Hoff_o (conj Hlen_o (conj Hlits_o
                                      (conj Hg1_o (conj Hsi_o (conj (fun _ => ltac:(lia)) (or_intror ltac:(lia)))))))))))))))).
                         --- apply bool_decide_eq_false_1 in Hbdo_le.
                             destruct (oawf_node_rng _ _ _ Haowf_c oid ltac:(lia)) as [Hc2_rng Hno_rng].
                             set (c2   := z_nth o_c.(l_ocid)  oid 0) in *.
                             set (noid := z_nth o_c.(l_onext) oid (-1)) in *.
                             pose proof (owf_len_cid  _ _ _ _ Howf_c); pose proof (owf_len_next _ _ _ _ Howf_c).
                             assert (Hlk_c2 : o_c.(l_ocid)  !! Z.to_nat oid = Some c2)   by (apply lookup_lt_z_nth; lia).
                             assert (Hlk_no : o_c.(l_onext) !! Z.to_nat oid = Some noid) by (apply lookup_lt_z_nth; lia).
                             unfold kernel_rawR, occR, int_arrR.
                             iDestruct "Hraw_o" as "(Hst & Hcore & Hheur & Hdb & Hwatch & (Hno & Hpoh & Hpoc & Hpon & Hppb & Hpnb & Hloh & Hloc & Hlon & Hlpb & Hlnb) & Hext)".
                             iEval (rewrite Ho_o) in "Hno Hpoh Hpoc Hpon Hppb Hpnb Hloh Hloc Hlon Hlpb Hlnb".
                             iStep (wp_stmt_op_local_const tu _ "g"%pstring Bsub _ _ g_p g 1 (g - 1)) with "Hg";
                               [exact cadical_tu_cpp17 | reflexivity |
                                unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
                                unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
                             iIntros "Hg".
                             iStep (wp_stmt_op_local_const tu _ "budget"%pstring Bsub _ _ bd_p bd_o 1 (bd_o - 1)) with "Hbd";
                               [exact cadical_tu_cpp17 | reflexivity |
                                unfold int_bound; lia | exact int_bound_1 |
                                unfold int_bound; lia | reflexivity |].
                             iIntros "Hbd".
                             iStep (wp_decl_int_arr tu _ "c2"%pstring kernel_cls "occ_cid"%pstring "oid"%pstring false)
                               with "Hpoc Hloc Hoid Hst";
                               [discriminate | reflexivity | reflexivity | lia | exact Hlk_c2 |].
                             iIntros (c2_p) "Hpoc Hloc Hoid Hst Hc2".
                             iStep (ib_wp_set_same_local_arr _ "oid"%pstring kernel_cls "occ_next"%pstring _ _
                                       oid_p this o_c.(p_onext) 1 1 1 o_c.(l_onext) oid noid)
                               with "Hoid Hpon Hlon Hst";
                               [reflexivity | reflexivity | lia | exact Hlk_no |].
                             iIntros "Hoid Hpon Hlon Hst".
                             iEval (rewrite -Ho_o) in "Hno Hpoh Hpoc Hpon Hppb Hpnb Hloh Hloc Hlon Hlpb Hlnb".
                             iAssert (kernel_rawR this 1 kd_o)
                               with "[Hst Hcore Hheur Hdb Hwatch Hno Hpoh Hpoc Hpon Hppb Hpnb Hloh Hloc Hlon Hlpb Hlnb Hext]"
                               as "Hraw_o".
                             { unfold kernel_rawR, occR, int_arrR; iFrame. }
                             match goal with |- _ (wp_block _ ?rho_so _ ?K_so) => set (ρ_so0 := rho_so); set (K_so0 := K_so) end.
                             assert (Hcont_o : forall (kd_p : KernelData),
                               KernelInv F_orig kd_p ->
                               kd_p.(kd_core) = kd_c.(kd_core) ->
                               kd_p.(kd_heur) = kd0.(kd_heur) ->
                               kd_p.(kd_occ)  = o_c ->
                               kd_p.(kd_db).(kdb_num_clauses) = NC ->
                               kd_p.(kd_db).(l_cl_off)  = db_c.(l_cl_off) ->
                               kd_p.(kd_db).(l_cl_len)  = db_c.(l_cl_len) ->
                               kd_p.(kd_db).(l_db_lits) = db_c.(l_db_lits) ->
                               z_nth kd_p.(kd_db).(l_cl_garb) c1 1 = 0 ->
                               SimplifiedInv kd_p ->
                               c2_p   |-> primR Tint 1$m (Vint c2) **
                               oid_p  |-> primR Tint 1$m (Vint noid) **
                               g_p    |-> primR Tint 1$m (Vint (g - 1)) **
                               ps_p   |-> primR Tint 1$m (Vint p_slot) **
                               piv_p  |-> primR Tint 1$m (Vint pivot) **
                               off1_p |-> primR Tint 1$m (Vint off1) **
                               l1_p   |-> primR Tint 1$m (Vint len1) **
                               gb1_p  |-> primR Tint 1$m (Vint garb1) **
                               c1_p   |-> primR Tint 1$m (Vint c1) **
                               bd_p   |-> primR Tint 1$m (Vint (bd_o - 1)) **
                               zero_p |-> primR Tint 1$m (Vint 0) **
                               one_p  |-> primR Tint 1$m (Vint 1) **
                               kernel_rawR this 1 kd_p ** PostQ
                               |-- wp_block tu ρ_so0 [] K_so0).
                             { unfold ρ_so0, K_so0.
                               intros kd_p Hinv_p Hc_p Hh_p Ho_p Hnc_p Hoff_p Hlen_p Hlits_p Hg1_p Hsi_p.
                               iIntros "(Hc2 & Hoid & Hg & Hps & Hpiv & Hoff1 & Hl1 & Hgb1 & Hc1 & Hbd & Hzero & Hone & Hraw_p & HQ)".
                               iApply wp_block_nil.
                               iApply (Kdel_int_elim c2_p c2); [done|]. iFrame "Hc2".
                               iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
                               unfold I_oid, kernel_rawR, occR, int_arrR; iExists kd_p, noid, (g - 1), (bd_o - 1); iFrame; iPureIntro.
                               assert (Hrfo_ok : g - 1 < Z.of_nat rfo' \/ noid < 0) by lia.
                               refine (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia) (conj Hinv_p (conj Hc_p
                                        (conj Hh_p (conj Ho_p (conj Hnc_p (conj Hoff_p (conj Hlen_p
                                        (conj Hlits_p (conj Hg1_p (conj Hsi_p (conj (fun _ => ltac:(lia)) Hrfo_ok)))))))))))))). }
                             iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (c2 <> c1))
                                       (c2_p |-> primR Tint 1$m (Vint c2) ** c1_p |-> primR Tint 1$m (Vint c1)))
                               with "Hc2 Hc1";
                               [intros ?; apply wp_cmp_locals;
                                  [reflexivity | reflexivity |
                                   unfold int_bound, MAX_ARENA_CAP in *; lia |
                                   unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity] |].
                             iSplit; iIntros (Hc2_ne) "[Hc2 Hc1]";
                               [|iApply (Hcont_o kd_o Hinv_o Hc_o Hh_o Ho_o Hnc_o Hoff_o Hlen_o Hlits_o Hg1_o Hsi_o); iFrame].
                             apply bool_decide_eq_true_1 in Hc2_ne.
                             pose proof (kinv_db F_orig kd_o Hinv_o) as Hdbwf_o; rewrite Hc_o Hmv_c in Hdbwf_o.
                             pose proof (dbwf_cnt_bnd _ _ _ Hdbwf_o) as Hnc_ob.
                             pose proof (dbwf_ccap_bnd _ _ _ Hdbwf_o) as Hcc_ob.
                             set (db_o := kd_o.(kd_db)) in *.
                             assert (db_o.(kdb_num_clauses) = kd_o.(kd_db).(kdb_num_clauses) /\ db_o.(kdb_clause_cap) = kd_o.(kd_db).(kdb_clause_cap) /\ db_o.(kdb_lits_cap) = kd_o.(kd_db).(kdb_lits_cap)) by auto.
                             set (garb2 := z_nth db_o.(l_cl_garb) c2 1).
                             set (len2  := z_nth db_o.(l_cl_len)  c2 0).
                             assert (Hlk_g2 : db_o.(l_cl_garb) !! Z.to_nat c2 = Some garb2)
                               by (apply lookup_lt_z_nth; pose proof (dbwf_len_garb _ _ _ Hdbwf_o); lia).
                             assert (Hlk_l2 : db_o.(l_cl_len) !! Z.to_nat c2 = Some len2)
                               by (apply lookup_lt_z_nth; pose proof (dbwf_len_len _ _ _ Hdbwf_o); lia).
                             assert (Hib_g2 : int_bound garb2)
                               by (unfold garb2; eapply Forall_z_nth; [exact (dbwf_ib_garb _ _ _ Hdbwf_o) | pose proof (dbwf_len_garb _ _ _ Hdbwf_o); lia]).
                             assert (Hib_l2 : int_bound len2)
                               by (unfold len2; eapply Forall_z_nth; [exact (dbwf_ib_len _ _ _ Hdbwf_o) | pose proof (dbwf_len_len _ _ _ Hdbwf_o); lia]).
                             unfold kernel_rawR, dbR, int_arrR.
                             iDestruct "Hraw_o" as "(Hst & Hcore & Hheur & (Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits) & Hwatch & Hocc & Hext)".
                             iStep (wp_decl_int_arr tu _ "garb2"%pstring kernel_cls "cl_garb"%pstring "c2"%pstring false)
                               with "Hpgarb Hlgarb Hc2 Hst";
                               [discriminate | reflexivity | reflexivity | lia | exact Hlk_g2 |].
                             iIntros (gb2_p) "Hpgarb Hlgarb Hc2 Hst Hgb2".
                             iStep (wp_decl_int_arr tu _ "len2"%pstring kernel_cls "cl_len"%pstring "c2"%pstring false)
                               with "Hplen Hllen Hc2 Hst";
                               [discriminate | reflexivity | reflexivity | lia | exact Hlk_l2 |].
                             iIntros (l2_p) "Hplen Hllen Hc2 Hst Hl2".
                             iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (garb2 = 0))
                                       (gb2_p |-> primR Tint 1$m (Vint garb2))) with "Hgb2";
                               [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_g2 | exact int_bound_0 | reflexivity] |].
                             iSplit; iIntros (Hg2_0) "Hgb2";
                               [|iApply wp_block_nil;
                                 iApply (Kdel_int_elim l2_p len2); [done|]; iFrame "Hl2";
                                 iApply (Kdel_int_elim gb2_p garb2); [done|]; iFrame "Hgb2";
                                 iApply Kseq_elim_normal;
                                 iApply (Hcont_o kd_o Hinv_o Hc_o Hh_o Ho_o Hnc_o Hoff_o Hlen_o Hlits_o Hg1_o Hsi_o);
                                 unfold kernel_rawR, dbR, int_arrR; iFrame].
                             apply bool_decide_eq_true_1 in Hg2_0.
                             iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (len2 >= len1))
                                       (l2_p |-> primR Tint 1$m (Vint len2) ** l1_p |-> primR Tint 1$m (Vint len1)))
                               with "Hl2 Hl1";
                               [intros ?; apply wp_cmp_locals; [reflexivity | reflexivity | exact Hib_l2 | exact Hib_l1 | reflexivity] |].
                             iSplit; iIntros (Hl2_ge1) "[Hl2 Hl1]";
                               [|iApply wp_block_nil; iApply Kseq_elim_normal; iApply wp_block_nil;
                                 iApply (Kdel_int_elim l2_p len2); [done|]; iFrame "Hl2";
                                 iApply (Kdel_int_elim gb2_p garb2); [done|]; iFrame "Hgb2";
                                 iApply Kseq_elim_normal;
                                 iApply (Hcont_o kd_o Hinv_o Hc_o Hh_o Ho_o Hnc_o Hoff_o Hlen_o Hlits_o Hg1_o Hsi_o);
                                 unfold kernel_rawR, dbR, int_arrR; iFrame].
                             apply bool_decide_eq_true_1 in Hl2_ge1.
                             destruct (dbwf_active _ _ _ Hdbwf_o c2 ltac:(lia) Hg2_0) as [Ho2_ge [Hl2_ob [He2_o _]]].
                             pose proof (dbwf_lcnt_bnd _ _ _ Hdbwf_o); pose proof (dbwf_lcap_bnd _ _ _ Hdbwf_o);
                             pose proof (dbwf_len_lits _ _ _ Hdbwf_o).
                             set (off2 := z_nth db_o.(l_cl_off) c2 0) in *.
                             assert (Hlk_off2 : db_o.(l_cl_off) !! Z.to_nat c2 = Some off2)
                               by (apply lookup_lt_z_nth; pose proof (dbwf_len_off _ _ _ Hdbwf_o); lia).
                             iStep (wp_decl_int_arr tu _ "off2"%pstring kernel_cls "cl_off"%pstring "c2"%pstring false)
                               with "Hpoff Hloff Hc2 Hst";
                               [discriminate | reflexivity | reflexivity | lia | exact Hlk_off2 |].
                             iIntros (off2_p) "Hpoff Hloff Hc2 Hst Hoff2".
                             iApply (wp_decl_bool_const tu); iIntros (ai_p) "Hai".
                             iApply (wp_decl_int_const tu); [exact int_bound_0|]. iIntros (k1_p) "Hk1".
                             iEval (rewrite Hlits_o) in "Hllits".
                             iApply (ib_wp_subclause_scan_loop _ "all_in"%pstring _ _
                                       this ai_p k1_p l1_p off1_p l2_p off2_p db_o.(p_db_lits)
                                       0 len1 off1 len2 off2 db_c.(l_db_lits)
                                       with "[$Hai $Hk1 $Hl1 $Hoff1 $Hl2 $Hoff2 $Hst $Hplits $Hllits Hcore Hheur Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hwatch Hocc Hext Hgb2 Hc2 Hoid Hg Hps Hpiv Hgb1 Hc1 Hbd Hzero Hone HQ]");
                               [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity |
                                discriminate | discriminate | discriminate | discriminate |
                                lia | lia | lia | exact Hoff1 | lia | exact Ho2_ge | rewrite -Hlits_o; lia | lia |
                                exact (dbwf_ib_lits _ _ _ Hdbwf_c) |].
                             iIntros (ai_fin Hai_ok) "Hai Hk1 Hl1 Hoff1 Hl2 Hoff2 Hst Hplits Hllits".
                             iEval (rewrite -Hlits_o) in "Hllits".
                             iStep (wp_block_if_then_r tu _ _ _ _ _ ai_fin
                                       (ai_p |-> primR Tbool 1$m (Vbool ai_fin))) with "Hai";
                               [intros ?; apply wp_op_local_bool_only; reflexivity |].
                             iSplit; iIntros (Hai_t) "Hai".
                             +++ (* `all_in == true`: `int red2 = cl_red[c2]; if (red2 == 0) cl_red[c1] = zero; cl_garb[c2] = one;` *)
                                 pose proof (Hai_ok Hai_t) as Hall_in.
                                 assert (Hincl_12 : incl (clause_of_db db_o c1) (clause_of_db db_o c2)).
                                 { intros x Hx; unfold clause_of_db in Hx |- *;
                                     rewrite Hoff_o Hlen_o Hlits_o in Hx; rewrite Hlits_o.
                                   destruct (z_slice_in_lookup db_c.(l_db_lits) off1 len1 x Hoff1 ltac:(lia) Hx) as [j [Hj Hlk_j]].
                                   assert (Hx_eq : z_nth db_c.(l_db_lits) (off1 + j) 0 = x)
                                     by (apply z_nth_lookup; [lia | exact Hlk_j]).
                                   rewrite -Hx_eq; exact (Hall_in j Hj). }
                                 destruct (ib_forward_subsume_preserves_inv F_orig kd_o c1 c2
                                             Hinv_o ltac:(rewrite Hc_o; exact Hnu_c) Hsi_o
                                             ltac:(lia) ltac:(lia) Hc2_ne Hg1_o Hg2_0 Hincl_12)
                                   as [Hinv_fs Hsi_fs].
                                 set (red2 := z_nth db_o.(l_cl_red) c2 1).
                                 assert (Hlk_r2 : db_o.(l_cl_red) !! Z.to_nat c2 = Some red2)
                                   by (apply lookup_lt_z_nth; pose proof (dbwf_len_red _ _ _ Hdbwf_o); lia).
                                 assert (Hlk_r1 : db_o.(l_cl_red) !! Z.to_nat c1 = Some (z_nth db_o.(l_cl_red) c1 1))
                                   by (apply lookup_lt_z_nth; pose proof (dbwf_len_red _ _ _ Hdbwf_o); lia).
                                 assert (Hib_r2 : int_bound red2)
                                   by (unfold red2; eapply Forall_z_nth; [exact (dbwf_ib_red _ _ _ Hdbwf_o) | pose proof (dbwf_len_red _ _ _ Hdbwf_o); lia]).
                                 set (red_fs := if Z.eqb red2 0 then <[Z.to_nat c1 := 0]> db_o.(l_cl_red) else db_o.(l_cl_red)).
                                 iStep (wp_decl_int_arr tu _ "red2"%pstring kernel_cls "cl_red"%pstring "c2"%pstring false)
                                   with "Hpred Hlred Hc2 Hst";
                                   [discriminate | reflexivity | reflexivity | lia | exact Hlk_r2 |].
                                 iIntros (r2_p) "Hpred Hlred Hc2 Hst Hr2".
                                 iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (red2 = 0))
                                           (r2_p |-> primR Tint 1$m (Vint red2))) with "Hr2";
                                   [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_r2 | exact int_bound_0 | reflexivity] |].
                                 iSplit; iIntros (Hr2_0) "Hr2".
                                 *** apply bool_decide_eq_true_1 in Hr2_0.
                                     assert (Hred_eq : red_fs = <[Z.to_nat c1 := 0]> db_o.(l_cl_red))
                                       by (unfold red_fs; rewrite Hr2_0 Z.eqb_refl; reflexivity).
                                     iStep (wp_stmt_set_arr_vars tu _ kernel_cls "cl_red"%pstring "c1"%pstring "zero"%pstring)
                                       with "Hpred Hlred Hst Hc1 Hzero";
                                       [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_r1 |].
                                     iIntros "Hpred Hlred Hst Hc1 Hzero".
                                     iEval (rewrite -Hred_eq) in "Hlred".
                                     iApply wp_block_nil. iApply Kseq_elim_normal.
                                     iStep (wp_stmt_set_arr_vars tu _ kernel_cls "cl_garb"%pstring "c2"%pstring "one"%pstring)
                                       with "Hpgarb Hlgarb Hst Hc2 Hone";
                                       [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_g2 |].
                                     iIntros "Hpgarb Hlgarb Hst Hc2 Hone".
                                     iApply wp_block_nil.
                                     iApply (Kdel_int_elim r2_p red2); [done|]. iFrame "Hr2".
                                     iApply Kseq_elim_normal. iApply wp_block_nil.
                                     iApply (Kdel_int_elim k1_p len1); [done|]. iFrame "Hk1".
                                     iApply (Kdel_bool_elim ai_p ai_fin); [done|]. iFrame "Hai".
                                     iApply (Kdel_int_elim off2_p off2); [done|]. iFrame "Hoff2".
                                     iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kseq_elim_normal.
                                     iApply wp_block_nil.
                                     iApply (Kdel_int_elim l2_p len2); [done|]. iFrame "Hl2".
                                     iApply (Kdel_int_elim gb2_p garb2); [done|]. iFrame "Hgb2".
                                     iApply Kseq_elim_normal.
                                     iApply (Hcont_o _ Hinv_fs Hc_o Hh_o Ho_o Hnc_o Hoff_o Hlen_o Hlits_o
                                               ltac:(simpl; rewrite z_nth_insert_ne; [exact Hg1_o | pose proof (dbwf_len_garb _ _ _ Hdbwf_o); lia..])
                                               Hsi_fs).
                                     unfold kernel_rawR, dbR, int_arrR; simpl; iFrame.
                                 *** apply bool_decide_eq_false_1 in Hr2_0.
                                     assert (Hred_eq : red_fs = db_o.(l_cl_red))
                                       by (unfold red_fs; replace (red2 =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hr2_0); reflexivity).
                                     iEval (rewrite -Hred_eq) in "Hlred".
                                     iStep (wp_stmt_set_arr_vars tu _ kernel_cls "cl_garb"%pstring "c2"%pstring "one"%pstring)
                                       with "Hpgarb Hlgarb Hst Hc2 Hone";
                                       [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_g2 |].
                                     iIntros "Hpgarb Hlgarb Hst Hc2 Hone".
                                     iApply wp_block_nil.
                                     iApply (Kdel_int_elim r2_p red2); [done|]. iFrame "Hr2".
                                     iApply Kseq_elim_normal. iApply wp_block_nil.
                                     iApply (Kdel_int_elim k1_p len1); [done|]. iFrame "Hk1".
                                     iApply (Kdel_bool_elim ai_p ai_fin); [done|]. iFrame "Hai".
                                     iApply (Kdel_int_elim off2_p off2); [done|]. iFrame "Hoff2".
                                     iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kseq_elim_normal.
                                     iApply wp_block_nil.
                                     iApply (Kdel_int_elim l2_p len2); [done|]. iFrame "Hl2".
                                     iApply (Kdel_int_elim gb2_p garb2); [done|]. iFrame "Hgb2".
                                     iApply Kseq_elim_normal.
                                     iApply (Hcont_o _ Hinv_fs Hc_o Hh_o Ho_o Hnc_o Hoff_o Hlen_o Hlits_o
                                               ltac:(simpl; rewrite z_nth_insert_ne; [exact Hg1_o | pose proof (dbwf_len_garb _ _ _ Hdbwf_o); lia..])
                                               Hsi_fs).
                                     unfold kernel_rawR, dbR, int_arrR; simpl; iFrame.
                             +++ (* `all_in == false`: *)
                                 iApply wp_block_nil.
                                 iApply (Kdel_int_elim k1_p len1); [done|]. iFrame "Hk1".
                                 iApply (Kdel_bool_elim ai_p ai_fin); [done|]. iFrame "Hai".
                                 iApply (Kdel_int_elim off2_p off2); [done|]. iFrame "Hoff2".
                                 iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kseq_elim_normal.
                                 iApply wp_block_nil.
                                 iApply (Kdel_int_elim l2_p len2); [done|]. iFrame "Hl2".
                                 iApply (Kdel_int_elim gb2_p garb2); [done|]. iFrame "Hgb2".
                                 iApply Kseq_elim_normal.
                                 iApply (Hcont_o kd_o Hinv_o Hc_o Hh_o Ho_o Hnc_o Hoff_o Hlen_o Hlits_o Hg1_o Hsi_o).
                                 unfold kernel_rawR, dbR, int_arrR; iFrame.
                   ++++ apply bool_decide_eq_false_1 in Hge_o.
                      iExists false. iSplitR; [done|].
                      iApply (Hphase_ssr kd_o oid g bd_o Hbd_o Hinv_o Hc_o Hh_o Ho_o Hnc_o Hoff_o Hlen_o Hlits_o Hg1_o Hsi_o); iFrame.
                ---- (* Establish `I_oid`: *)
                   unfold I_oid; iExists kd_c, oid0, NO_c, bd; iFrame; iPureIntro.
                   refine (conj Hoid0_b (conj ltac:(lia) (conj Hbd_b (conj Hinv_c (conj eq_refl
                            (conj Hh_c (conj eq_refl (conj Hnc_c (conj eq_refl (conj eq_refl
                            (conj eq_refl (conj Hg1_0 (conj Hsi_c (conj (fun _ => ltac:(lia)) (or_introl ltac:(lia)))))))))))))))).
        * (* `c1 >= NC` (`c1 = NC`): exit `while (c1 < num_clauses)` and run `rebuild_watches();`! *)
          apply bool_decide_eq_false_1 in Hlt_c1.
          assert (Hc1_eq : c1 = NC) by lia; subst c1.
          iExists false. iSplitR; [done|].
          iEval (rewrite -Hnc_c) in "Hnc".
          iStepL (ib_wp_rebuild_watches_raw _ [] _ this F_orig kd_c)
            with "Hst Hcore Hheur Hnc Hdb_rc Hwatch Hocc Hext";
            [reflexivity | exact Hinv_c | unfold kernel_rawR, dbR; iFrame |].
          iIntros (kd_fin (Hinv_f & Hc_f & Hh_f & _)) "Hraw_f".
          iApply wp_block_nil.
          iApply (Kdel_int_elim c1_p NC); [done|]. iFrame "Hc1".
          iApply (Kdel_int_elim bd_p bd); [done|]. iFrame "Hbd".
          iApply (Kdel_int_elim zero_p 0); [done|]. iFrame "Hzero".
          iApply (Kdel_int_elim one_p 1); [done|]. iFrame "Hone".
          iApply Kmeth_void_direct. iIntros (rp) "Hrp".
          unfold PostQ.
          iApply ("HQ" $! rp kd_fin with "[%] [$Hraw_f] Hrp"); [|iPureIntro; exact Hinv_f].
          unfold PostP; rewrite Hc_f Hh_f Hmv_c Hh_c; refine (conj eq_refl (conj eq_refl eq_refl)).
      + (* Establish `I_c1`: *)
        unfold I_c1;
        iExists {| kd_core := kd1.(kd_core); kd_heur := kd1.(kd_heur); kd_db := kd1.(kd_db);
                   kd_watch := kd1.(kd_watch); kd_occ := o2; kd_ext := kd1.(kd_ext) |}, 0, 20000;
        iFrame; iPureIntro; simpl.
        rewrite Hmv1.
        assert (Hsi2 : SimplifiedInv
          {| kd_core := kd1.(kd_core); kd_heur := kd1.(kd_heur); kd_db := kd1.(kd_db);
             kd_watch := kd1.(kd_watch); kd_occ := o2; kd_ext := kd1.(kd_ext) |}) by exact Hsi1.
        refine (conj ltac:(lia) (conj ltac:(lia) (conj (fun Hr => ltac:(lia)) (conj ltac:(lia)
                 (conj Hinv2 (conj eq_refl (conj Hu1 (conj Hsi2 (conj Hh1 (conj eq_refl Haowf2)))))))))).
  Qed.

End InprocBaseMethodProofs.

