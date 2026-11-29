(*
 * Layer 3: Concrete BRiCk Verification of Core CDCL Methods
 *
 * Verifies all 7 core CDCL methods of `CaDiCaL::CdclKernel` directly over the
 * `cpp2v`-generated C++17 AST `cadical_core_cpp.source` with ZERO `Admitted`,
 * ZERO assumed `*_spec` hypotheses, and ZERO `iLöb` (every loop proved via
 * explicit finite-fuel structural induction `wp_block_while_fuel`):
 *
 *   1. `CdclKernel::compute_luby(int)`   (`wp_m_compute_luby`)
 *   2. `CdclKernel::restart()`           (`wp_m_restart`)
 *   3. `CdclKernel::reduce_learned()`    (`wp_m_reduce_learned`)
 *   4. `CdclKernel::decide()`            (`wp_m_decide`)
 *   5. `CdclKernel::lit_redundant(int)`  (`wp_m_lit_redundant`)
 *   6. `CdclKernel::propagate()`         (`wp_m_propagate`)
 *   7. `CdclKernel::analyze(int)`        (`wp_m_analyze`)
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
  BrickTac KernelArena TrailProof ArenaExtendProof.

Open Scope Z_scope.
#[local] Arguments conj {_ _} & _ _.
#[local] Arguments or_introl {_ _} & _.
#[local] Arguments or_intror {_ _} & _.

(* ========================================================================== *)
(** ** 1. Reusable 3-Address ANF Combinators for CDCL & Inprocessing          *)
(* ========================================================================== *)

Section CdclCombinators.
  Context `{Σ : cpp_logic} {σ : genv}.

  Let tu := cadical_core_cpp.source.
  #[local] Abbreviation _field := (@o_field σ).

  (** `x = -c;` *)
  Lemma wp_stmt_set_local_neg_const (ρ : region)
      (x : ident) (ss : list Stmt) (K : Kpred) (addr : ptr) (old_z c : Z) :
    _local ρ x = addr -> int_bound c -> int_bound (-c) ->
    addr |-> primR Tint 1$m (Vint old_z) **
    (addr |-> primR Tint 1$m (Vint (-c)) -* wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Eassign (Evar x Tint) (Eunop Uminus (Eint c Tint) Tint) Tint) :: ss) K.
  Proof.
    intros Hloc Hc Hnc. iIntros "[Ha Hnext]".
    iApply (wp_block_assign_local_int_r tu ρ x _ ss K addr old_z (-c) emp with "[$Ha Hnext]");
      [exact cadical_tu_cpp17 | exact Hloc | |
       iSplitR; [done | iIntros "Ha _"; iApply ("Hnext" with "Ha")]].
    intros Kr. apply (wp_op_neg_int_ft tu ρ _ c);
      [reflexivity | exact Hc | exact Hnc | intros ?; apply wp_op_int_ft; exact Hc].
  Qed.

  (** `x = c <op> x;` *)
  Lemma wp_stmt_op_const_local (ρ : region)
      (x : ident) (op : BinOp) (ss : list Stmt) (K : Kpred)
      (px : ptr) (c z res : Z) :
    _local ρ x = px ->
    int_bound c -> int_bound z -> int_bound res ->
    match op with Badd => res = c + z | Bsub => res = c - z | Bmul => res = c * z | Bdiv => z <> 0 /\ res = Z.quot c z | _ => False end ->
    px |-> primR Tint 1$m (Vint z) **
    (px |-> primR Tint 1$m (Vint res) -* wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Eassign (Evar x Tint)
            (Ebinop op (Eint c Tint) (Ecast Cl2r (Evar x Tint)) Tint) Tint) :: ss) K.
  Proof.
    intros Hlx Hc Hz Hr Hop. iIntros "[Hx Hnext]".
    iApply (wp_block_assign_local_int_r tu ρ x _ ss K px z res emp with "[$Hx Hnext]");
      [exact cadical_tu_cpp17 | exact Hlx | |
       iSplitR; [done | iIntros "Hx _"; iApply ("Hnext" with "Hx")]].
    intros Kr. apply (wp_op_bin_int tu ρ op _ _ c z res _);
      [reflexivity | reflexivity | exact Hc | exact Hz | exact Hr | exact Hop |
       intros K1; apply wp_op_int_ft; exact Hc |
       intros K2; apply (wp_op_local_int_ft tu ρ x px 1 z emp); exact Hlx].
  Qed.

  (** `x = c1 * x + c2;` *)
  Lemma wp_stmt_mul_add_local (ρ : region)
      (x : ident) (ss : list Stmt) (K : Kpred)
      (px : ptr) (c1 z c2 res : Z) :
    _local ρ x = px ->
    int_bound c1 -> int_bound z -> int_bound (c1 * z) -> int_bound c2 -> int_bound res ->
    res = c1 * z + c2 ->
    px |-> primR Tint 1$m (Vint z) **
    (px |-> primR Tint 1$m (Vint res) -* wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Eassign (Evar x Tint)
            (Ebinop Badd (Ebinop Bmul (Eint c1 Tint) (Ecast Cl2r (Evar x Tint)) Tint)
                         (Eint c2 Tint) Tint) Tint) :: ss) K.
  Proof.
    intros Hlx Hc1 Hz Hmz Hc2 Hr Heq. iIntros "[Hx Hnext]".
    iApply (wp_block_assign_local_int_r tu ρ x _ ss K px z res emp with "[$Hx Hnext]");
      [exact cadical_tu_cpp17 | exact Hlx | |
       iSplitR; [done | iIntros "Hx _"; iApply ("Hnext" with "Hx")]].
    intros Kr. apply (wp_op_bin_int tu ρ Badd _ _ (c1 * z) c2 res _);
      [reflexivity | reflexivity | exact Hmz | exact Hc2 | exact Hr | exact Heq | |
       intros K2; apply wp_op_int_ft; exact Hc2].
    intros K1. apply (wp_op_bin_int tu ρ Bmul _ _ c1 z (c1 * z) _);
      [reflexivity | reflexivity | exact Hc1 | exact Hz | exact Hmz | reflexivity |
       intros Ka; apply wp_op_int_ft; exact Hc1 |
       intros Kb; apply (wp_op_local_int_ft tu ρ x px 1 z emp); exact Hlx].
  Qed.

  (** `int x = (y - c1) / c2;` *)
  Lemma wp_decl_sub_div_local (ρ : region)
      (x y : ident) (ss : list Stmt) (K : Kpred)
      (py : ptr) (qy : Qp) (zy c1 c2 res : Z) :
    x <> y -> _local ρ y = py ->
    int_bound zy -> int_bound c1 -> int_bound (zy - c1) -> int_bound c2 -> int_bound res ->
    c2 <> 0 -> res = Z.quot (zy - c1) c2 ->
    py |-> primR Tint qy$m (Vint zy) **
    (Forall addr : ptr,
       py |-> primR Tint qy$m (Vint zy) -*
       addr |-> primR Tint 1$m (Vint res) -*
       wp_block tu (Rbind x addr ρ) ss (Kdel_int addr K))
    |-- wp_block tu ρ
          (Sdecl [Dvar x Tint
            (Some (Ebinop Bdiv
              (Ebinop Bsub (Ecast Cl2r (Evar y Tint)) (Eint c1 Tint) Tint)
              (Eint c2 Tint) Tint))] :: ss) K.
  Proof.
    intros Hne Hly Hzy Hc1 Hsub Hc2 Hr Hnz Heq. iIntros "[Hy Hnext]".
    iApply (wp_block_decl_int_r tu ρ x _ ss K res (py |-> primR Tint qy$m (Vint zy)) with "[$Hy Hnext]");
      [reflexivity | | iIntros (addr) "Hy Ha"; iApply ("Hnext" with "Hy Ha")].
    intros addr Kop.
    assert (Hly' : _local (Rbind x addr ρ) y = py) by
      (unfold _local in *; cbn [get_location]; case_decide; [congruence | exact Hly]).
    apply (wp_op_bin_int tu (Rbind x addr ρ) Bdiv _ _ (zy - c1) c2 res _);
      [reflexivity | reflexivity | exact Hsub | exact Hc2 | exact Hr | refine (conj Hnz Heq) | |
       intros K2; apply wp_op_int_ft; exact Hc2].
    intros K1. apply (wp_op_bin_int tu (Rbind x addr ρ) Bsub _ _ zy c1 (zy - c1) _);
      [reflexivity | reflexivity | exact Hzy | exact Hc1 | exact Hsub | reflexivity |
       intros Ka; apply wp_op_local_int_only; exact Hly' |
       intros Kb; apply wp_op_int_ft; exact Hc1].
  Qed.

  (** `int x = c <op> y;` *)
  Lemma wp_decl_int_op_const_var (ρ : region)
      (x y : ident) (op : BinOp) (ss : list Stmt) (K : Kpred)
      (py : ptr) (qy : Qp) (c zy res : Z) :
    x <> y -> _local ρ y = py ->
    int_bound c -> int_bound zy -> int_bound res ->
    match op with Badd => res = c + zy | Bsub => res = c - zy | Bmul => res = c * zy | Bdiv => zy <> 0 /\ res = Z.quot c zy | _ => False end ->
    py |-> primR Tint qy$m (Vint zy) **
    (Forall addr : ptr,
       py |-> primR Tint qy$m (Vint zy) -*
       addr |-> primR Tint 1$m (Vint res) -*
       wp_block tu (Rbind x addr ρ) ss (Kdel_int addr K))
    |-- wp_block tu ρ
          (Sdecl [Dvar x Tint (Some (Ebinop op (Eint c Tint) (Ecast Cl2r (Evar y Tint)) Tint))] :: ss) K.
  Proof.
    intros Hne Hly Hc Hzy Hr Hop. iIntros "[Hy Hnext]".
    iApply (wp_block_decl_int_r tu ρ x _ ss K res (py |-> primR Tint qy$m (Vint zy)) with "[$Hy Hnext]");
      [destruct op; try contradiction; reflexivity | |
       iIntros (addr) "Hy Ha"; iApply ("Hnext" with "Hy Ha")].
    intros addr Kop.
    assert (Hly' : _local (Rbind x addr ρ) y = py) by
      (unfold _local in *; cbn [get_location]; case_decide; [congruence | exact Hly]).
    apply (wp_op_bin_int tu (Rbind x addr ρ) op _ _ c zy res _);
      [reflexivity | reflexivity | exact Hc | exact Hzy | exact Hr | exact Hop |
       intros K1; apply wp_op_int_ft; exact Hc |
       intros K2; apply wp_op_local_int_only; exact Hly'].
  Qed.

  Lemma wp_arg_read_single (tu0 : translation_unit) (ρ : region)
      (ak : ArgKind) (e : Expr) (P : mpred)
      (K : ptr -> FreeTemps.t -> epred) :
    type_of e = ak_type ak ->
    (forall Ke,
       P ** (Forall fte : FreeTemps.t, [| ft_nop tu0 fte |] -* P -* Ke (ak_val ak) fte)
       |-- wp_operand tu0 ρ e Ke) ->
    P **
    (Forall (p : ptr) (ft : FreeTemps.t),
       [| ft_nop tu0 ft |] -*
       p |-> primR (ak_type ak) 1$m (ak_val ak) -*
       P -* K p ft)
    |-- (Forall p : ptr,
           wp_initialize tu0 ρ (ak_type ak) p e (fun free =>
             K p (if is_trivially_destructible tu0 (ak_type ak)
                  then free
                  else FreeTemps.delete None (ak_type ak) p >*> free)%free)).
  Proof.
    intros Hty He.
    destruct ak as [z | b]; simpl in *;
      (iIntros "[HP HK]"; iIntros (p);
       iApply wp_initialize_unqualified_intro_val;
         [unfold can_init; rewrite Hty; reflexivity | reflexivity | reflexivity |];
       simpl;
       iApply (He with "[$HP HK]");
       iIntros (fte Hfte) "HP Hfuzz";
       iEval (rewrite tptsto_fuzzyR_Vxxx_primR; [|done]) in "Hfuzz";
       simpl;
       iApply ("HK" $! p fte with "[%] Hfuzz HP");
       exact Hfte).
  Qed.

  Lemma as_func_norm_1 (rk : RetKind) (ak1 : ArgKind) :
    args_for <$>
      as_function (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite (rk_type rk) [ak_type ak1]))) =
    Some ([ak_type ak1], Ar_Definite).
  Proof. destruct rk, ak1; reflexivity. Qed.

  (** `int x = this->fn(this->fnm);` *)
  Lemma wp_decl_mcall1_field (ρ : region) (x : ident) (fnm : PrimString.string)
      (fn : obj_name) (m : Method) (ss : list Stmt) (K : Kpred)
      (this : ptr) (qs qf : Qp) (zf res_z : Z) (P Qpost : mpred) :
    _this ρ = this ->
    tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed kernel_cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint]))) ->
    is_Some m.(m_body) ->
    (forall (p1 : ptr) (Qm : ptr -> epred),
       this |-> structR kernel_cls qs$m **
       p1 |-> primR Tint 1$m (Vint zf) **
       this ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint zf) ** P **
       (Forall rp : ptr,
          p1 |-> primR Tint 1$m (Vint zf) -*
          Qpost -*
          rp |-> primR Tint 1$m (Vint res_z) -*
          Qm rp)
       |-- wp_method tu m [this; p1] Qm) ->
    this |-> structR kernel_cls qs$m **
    this ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint zf) ** P **
    (Forall addr : ptr,
       Qpost -*
       addr |-> primR Tint 1$m (Vint res_z) -*
       wp_block tu (Rbind x addr ρ) ss (Kdel_int addr K))
    |-- wp_block tu ρ
          (Sdecl [Dvar x Tint
            (Some (Emember_call true
              (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint])))
              (Ethis (Tptr (Tnamed kernel_cls)))
              [Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id fnm) false Tint)]))] :: ss) K.
  Proof.
    intros Hth Hsym Hty Hbdy Hmwp.
    apply (wp_block_decl_int tu ρ x _ ss K _); [reflexivity|].
    intros addr Kop. iIntros "[(Hst & Hf & HP & Hnext) HKop]".
    iApply wp_operand_models; iIntros "#Hmod".
    iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall. rewrite cadical_tu_cpp17. iIntros "_".
    rewrite (as_func_norm_1 (RKInt res_z) (AKInt zf)).
    unfold wp_args. cbn [check_arity setup_args split_at length combine map app eval evaluation_order.order_of evaluation_order.since_cpp17].
    iApply (wp_this_read_arrow _ _ _ _ _ false with "[$Hst Hf HP Hnext HKop]"); [exact Hth|].
    iIntros "Hst". unfold WPE.nd_seqs. cbn [length WPE.nd_seqs'].
    iIntros (pre post q Heq).
    destruct pre as [|x0 [|x1 ?]]; inversion Heq; subst post q; simpl.
    iApply (wp_arg_read_single tu (Rbind x addr ρ) (AKInt zf) _
              (this ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint zf) **
               this |-> structR kernel_cls qs$m ** P)
              with "[$Hf $Hst $HP Hnext HKop]");
      [reflexivity |
       intros K1; apply (wp_op_field_int_ft _ _ kernel_cls fnm false this qf qs zf P); exact Hth |].
    iIntros (p1 ft1 Hft1) "Hp1 (Hf & Hst & HP)".
    cbn [split_at app]; cbv beta iota zeta. iNext.
    iApply (denoteModule_wp_mfptr tu fn m kernel_cls Tint [Tint] [this; p1]
              with "[$Hmod Hst Hp1 Hf HP Hnext HKop]");
      [exact Hsym | exact Hty | exact Hbdy |].
    iApply (Hmwp p1 with "[$Hst $Hp1 $Hf $HP Hnext HKop]").
    iIntros (rp) "Hp1 HQpost Hrp".
    change (FreeTemps.seqs_rev (early_destroy tu
              (zip_with (fun '(ty, _) p => (ty, p))
                [(Tint, Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id fnm) false Tint))] [p1])))
      with (FreeTemps.delete None Tint p1 >*> FreeTemps.id)%free.
    iApply interp_intro_seq. iApply interp_intro_delete.
    iApply (ak_destroy_val tu (AKInt zf) p1). iFrame "Hp1".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists (Vint res_z).
    iDestruct (rk_primR_fuzzy (RKInt res_z) rp with "Hrp") as "Hrp". simpl.
    iSplitL "Hrp"; [iExact "Hrp"|].
    iApply ("HKop" $! res_z _ with "[%] [HQpost Hnext]");
      [exact (ft_nop_seq tu _ _ (ft_nop_seq tu _ _ (ft_nop_id tu) Hft1) (ft_nop_id tu)) |].
    iIntros "Ha"; iApply ("Hnext" $! addr with "HQpost Ha").
  Qed.

  (** `this->fnm = this->fnm <op> y;` *)
  Lemma wp_stmt_op_field_var (ρ : region)
      (cls : globname) (fnm : PrimString.string) (y : ident) (op : BinOp)
      (ss : list Stmt) (K : Kpred) (this py : ptr) (qs qy : Qp) (zf zy res : Z) :
    _this ρ = this -> _local ρ y = py ->
    int_bound zf -> int_bound zy -> int_bound res ->
    match op with Badd => res = zf + zy | Bsub => res = zf - zy | Bmul => res = zf * zy | Bdiv => zy <> 0 /\ res = Z.quot zf zy | _ => False end ->
    this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint 1$m (Vint zf) **
    this |-> structR cls qs$m **
    py |-> primR Tint qy$m (Vint zy) **
    (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint 1$m (Vint res) -*
     this |-> structR cls qs$m -*
     py |-> primR Tint qy$m (Vint zy) -* wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Eassign
            (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id fnm) false Tint)
            (Ebinop op
              (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id fnm) false Tint))
              (Ecast Cl2r (Evar y Tint)) Tint) Tint) :: ss) K.
  Proof.
    intros Hth Hly Hzf Hzy Hr Hop. iIntros "(Hf & Hst & Hy & Hnext)".
    iApply (wp_block_assign_field_int_r tu ρ cls fnm _ ss K this qs zf res
              (py |-> primR Tint qy$m (Vint zy)) with "[$Hf $Hst $Hy Hnext]");
      [exact cadical_tu_cpp17 | exact Hth | |
       iIntros "Hf Hst Hy"; iApply ("Hnext" with "Hf Hst Hy")].
    intros Kr. apply (wp_op_bin_int tu ρ op _ _ zf zy res _);
      [reflexivity | reflexivity | exact Hzf | exact Hzy | exact Hr | exact Hop |
       intros K1; apply (wp_op_field_int_ft tu ρ cls fnm false this 1 qs zf _); exact Hth |].
    intros K2. iIntros "[(Hf & Hst & Hy) HK2]".
    iApply (wp_op_local_int with "[$Hy Hf Hst HK2]"); [exact Hly|].
    iIntros "Hy". iApply ("HK2" with "[%] [$Hf $Hst $Hy]"); exact (ft_nop_id tu).
  Qed.

  (** `x = this->arr[idx_nm];` *)
  Lemma wp_stmt_set_local_arr (ρ : region)
      (x : ident) (cls : globname) (arr_nm : PrimString.string) (idx_nm : ident)
      (ss : list Stmt) (K : Kpred)
      (px this arr_p idx_p : ptr) (qf qa qi qs : Qp)
      (xs : list Z) (old_z idx z : Z) :
    x <> idx_nm ->
    _local ρ x = px -> _this ρ = this -> _local ρ idx_nm = idx_p ->
    0 <= idx -> xs !! Z.to_nat idx = Some z ->
    px |-> primR Tint 1$m (Vint old_z) **
    this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
    arr_p |-> arrayR Tint (fun w => primR Tint qa$m (Vint w)) xs **
    idx_p |-> primR Tint qi$m (Vint idx) **
    this |-> structR cls qs$m **
    (px |-> primR Tint 1$m (Vint z) -*
     this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) -*
     arr_p |-> arrayR Tint (fun w => primR Tint qa$m (Vint w)) xs -*
     idx_p |-> primR Tint qi$m (Vint idx) -*
     this |-> structR cls qs$m -*
     wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Eassign (Evar x Tint)
            (Ecast Cl2r (Esubscript
              (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id arr_nm) false (Tptr Tint)))
              (Ecast Cl2r (Evar idx_nm Tint)) Tint)) Tint) :: ss) K.
  Proof.
    intros Hne Hlx Hth Hli Hge Hlook.
    iIntros "(Hx & Hfp & Harr & Hidx & Hst & Hnext)".
    iApply (wp_block_assign_local_int_r tu ρ x _ ss K px old_z z
              (this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
               arr_p |-> arrayR Tint (fun w => primR Tint qa$m (Vint w)) xs **
               idx_p |-> primR Tint qi$m (Vint idx) **
               this |-> structR cls qs$m)
              with "[$Hx $Hfp $Harr $Hidx $Hst Hnext]");
      [exact cadical_tu_cpp17 | exact Hlx | |
       iIntros "Hx (Hfp & Harr & Hidx & Hst)"; iApply ("Hnext" with "Hx Hfp Harr Hidx Hst")].
    intros Kr. iIntros "[[Hx (Hfp & Harr & Hidx & Hst)] HKr]".
    iApply (wp_op_arr_local_int_ft tu ρ cls arr_nm idx_nm false this arr_p idx_p qf qa qi qs xs idx z
              with "[$Hfp $Harr $Hidx $Hst Hx HKr]");
      [exact Hth | exact Hli | exact Hge | exact Hlook |].
    iIntros (ft Hft) "(Hfp & Harr & Hidx & Hst)".
    iApply ("HKr" with "[%] [$Hx $Hfp $Harr $Hidx $Hst]"); exact Hft.
  Qed.

  (** `int x = this->fn(a1_nm, c2, a3_nm);` *)
  Lemma wp_decl_mcall3_local_const_local (ρ : region) (x a1_nm a3_nm : ident)
      (fn : obj_name) (m : Method) (ss : list Stmt) (K : Kpred)
      (this p1_loc p3_loc : ptr) (qs q1 q3 : Qp) (z1 c2 z3 res_z : Z) (P Qpost : mpred) :
    x <> a1_nm -> x <> a3_nm ->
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
    (Forall addr : ptr,
       Qpost -*
       p1_loc |-> primR Tint q1$m (Vint z1) -*
       p3_loc |-> primR Tint q3$m (Vint z3) -*
       addr |-> primR Tint 1$m (Vint res_z) -*
       wp_block tu (Rbind x addr ρ) ss (Kdel_int addr K))
    |-- wp_block tu ρ
          (Sdecl [Dvar x Tint
            (Some (Emember_call true
              (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint; Tint; Tint])))
              (Ethis (Tptr (Tnamed kernel_cls)))
              [Ecast Cl2r (Evar a1_nm Tint); Eint c2 Tint; Ecast Cl2r (Evar a3_nm Tint)]))] :: ss) K.
  Proof.
    intros Hne1 Hne3 Hth Hl1 Hl3 Hc2 Hsym Hty Hbdy Hmwp.
    iIntros "(Hst & Ha1 & Ha3 & HP & Hnext)".
    iApply (wp_block_decl_int_m tu ρ x _ ss K res_z
              (this |-> structR kernel_cls qs$m **
               p1_loc |-> primR Tint q1$m (Vint z1) **
               p3_loc |-> primR Tint q3$m (Vint z3) ** P)
              (Qpost ** p1_loc |-> primR Tint q1$m (Vint z1) ** p3_loc |-> primR Tint q3$m (Vint z3))
              with "[$Hst $Ha1 $Ha3 $HP Hnext]").
    - reflexivity.
    - intros addr Kop. iIntros "[(Hst & Ha1 & Ha3 & HP) HKop]".
      assert (Hl1' : _local (Rbind x addr ρ) a1_nm = p1_loc) by
        (unfold _local in *; cbn [get_location]; case_decide; [congruence | exact Hl1]).
      assert (Hl3' : _local (Rbind x addr ρ) a3_nm = p3_loc) by
        (unfold _local in *; cbn [get_location]; case_decide; [congruence | exact Hl3]).
      iApply wp_operand_models; iIntros "Hmod".
      iApply (wp_op_mcall3 tu (Rbind x addr ρ) kernel_cls fn m
                (AKInt z1) (AKInt c2) (AKInt z3) (RKInt res_z) _ _ _ this qs
                (p1_loc |-> primR Tint q1$m (Vint z1) **
                 p3_loc |-> primR Tint q3$m (Vint z3) ** P)
                (Qpost ** p1_loc |-> primR Tint q1$m (Vint z1) ** p3_loc |-> primR Tint q3$m (Vint z3))
                with "[$Hmod $Hst $Ha1 $Ha3 $HP HKop]");
        [exact cadical_tu_cpp17 | exact Hth | exact Hsym | exact Hty | exact Hbdy |
         reflexivity | reflexivity | reflexivity |
         intros K1; apply (wp_op_local_int_ft _ _ a1_nm p1_loc q1 z1 _); exact Hl1' |
         intros K2; apply wp_op_int_ft; exact Hc2 | | |
         iIntros (ft Hft) "HQ"; iApply ("HKop" with "[%] HQ"); exact Hft].
      + intros K3. iIntros "[(Ha1 & Ha3 & HP) HK3]".
        iApply (wp_op_local_int with "[$Ha3 Ha1 HP HK3]"); [exact Hl3'|].
        iIntros "Ha3". iApply ("HK3" with "[%] [$Ha1 $Ha3 $HP]"); exact (ft_nop_id tu).
      + intros pa1 pa2 pa3 Qm. iIntros "(Hst & Hpa1 & Hpa2 & Hpa3 & (Ha1 & Ha3 & HP) & HQm)".
        iApply (Hmwp pa1 pa2 pa3 with "[$Hst $Hpa1 $Hpa2 $Hpa3 $HP Ha1 Ha3 HQm]").
        iIntros (rp) "Hpa1 Hpa2 Hpa3 HQpost Hrp".
        iApply ("HQm" with "Hpa1 Hpa2 Hpa3 [$HQpost $Ha1 $Ha3] Hrp").
    - iIntros (addr) "(HQpost & Ha1 & Ha3) Ha". iApply ("Hnext" with "HQpost Ha1 Ha3 Ha").
  Qed.

  (** `int x = this->fn(a1_nm, c2, c3);` *)
  Lemma wp_decl_mcall3_local_consts (ρ : region) (x a1_nm : ident)
      (fn : obj_name) (m : Method) (ss : list Stmt) (K : Kpred)
      (this p1_loc : ptr) (qs q1 : Qp) (z1 c2 c3 res_z : Z) (P Qpost : mpred) :
    x <> a1_nm ->
    _this ρ = this -> _local ρ a1_nm = p1_loc ->
    int_bound c2 -> int_bound c3 ->
    tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed kernel_cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint; Tint; Tint]))) ->
    is_Some m.(m_body) ->
    (forall (pa1 pa2 pa3 : ptr) (Qm : ptr -> epred),
       this |-> structR kernel_cls qs$m **
       pa1 |-> primR Tint 1$m (Vint z1) **
       pa2 |-> primR Tint 1$m (Vint c2) **
       pa3 |-> primR Tint 1$m (Vint c3) ** P **
       (Forall rp : ptr,
          pa1 |-> primR Tint 1$m (Vint z1) -*
          pa2 |-> primR Tint 1$m (Vint c2) -*
          pa3 |-> primR Tint 1$m (Vint c3) -*
          Qpost -*
          rp |-> primR Tint 1$m (Vint res_z) -*
          Qm rp)
       |-- wp_method tu m [this; pa1; pa2; pa3] Qm) ->
    this |-> structR kernel_cls qs$m **
    p1_loc |-> primR Tint q1$m (Vint z1) ** P **
    (Forall addr : ptr,
       Qpost -*
       p1_loc |-> primR Tint q1$m (Vint z1) -*
       addr |-> primR Tint 1$m (Vint res_z) -*
       wp_block tu (Rbind x addr ρ) ss (Kdel_int addr K))
    |-- wp_block tu ρ
          (Sdecl [Dvar x Tint
            (Some (Emember_call true
              (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint; Tint; Tint])))
              (Ethis (Tptr (Tnamed kernel_cls)))
              [Ecast Cl2r (Evar a1_nm Tint); Eint c2 Tint; Eint c3 Tint]))] :: ss) K.
  Proof.
    intros Hne1 Hth Hl1 Hc2 Hc3 Hsym Hty Hbdy Hmwp.
    iIntros "(Hst & Ha1 & HP & Hnext)".
    iApply (wp_block_decl_int_m tu ρ x _ ss K res_z
              (this |-> structR kernel_cls qs$m ** p1_loc |-> primR Tint q1$m (Vint z1) ** P)
              (Qpost ** p1_loc |-> primR Tint q1$m (Vint z1))
              with "[$Hst $Ha1 $HP Hnext]").
    - reflexivity.
    - intros addr Kop. iIntros "[(Hst & Ha1 & HP) HKop]".
      assert (Hl1' : _local (Rbind x addr ρ) a1_nm = p1_loc) by
        (unfold _local in *; cbn [get_location]; case_decide; [congruence | exact Hl1]).
      iApply wp_operand_models; iIntros "Hmod".
      iApply (wp_op_mcall3 tu (Rbind x addr ρ) kernel_cls fn m
                (AKInt z1) (AKInt c2) (AKInt c3) (RKInt res_z) _ _ _ this qs
                (p1_loc |-> primR Tint q1$m (Vint z1) ** P)
                (Qpost ** p1_loc |-> primR Tint q1$m (Vint z1))
                with "[$Hmod $Hst $Ha1 $HP HKop]");
        [exact cadical_tu_cpp17 | exact Hth | exact Hsym | exact Hty | exact Hbdy |
         reflexivity | reflexivity | reflexivity |
         intros K1; apply (wp_op_local_int_ft _ _ a1_nm p1_loc q1 z1 _); exact Hl1' |
         intros K2; apply wp_op_int_ft; exact Hc2 |
         intros K3; apply wp_op_int_ft; exact Hc3 | |
         iIntros (ft Hft) "HQ"; iApply ("HKop" with "[%] HQ"); exact Hft].
      intros pa1 pa2 pa3 Qm. iIntros "(Hst & Hpa1 & Hpa2 & Hpa3 & (Ha1 & HP) & HQm)".
      iApply (Hmwp pa1 pa2 pa3 with "[$Hst $Hpa1 $Hpa2 $Hpa3 $HP Ha1 HQm]").
      iIntros (rp) "Hpa1 Hpa2 Hpa3 HQpost Hrp".
      iApply ("HQm" with "Hpa1 Hpa2 Hpa3 [$HQpost $Ha1] Hrp").
    - iIntros (addr) "[HQpost Ha1] Ha". iApply ("Hnext" with "HQpost Ha1 Ha").
  Qed.

  (** Negated boolean condition evaluators (`!b_var`, `!this->fnm`): *)
  Lemma wp_cmp_not_local_bool (ρ : region) (x : ident) (px : ptr) (q : Qp) (b : bool) K :
    _local ρ x = px ->
    px |-> primR Tbool q$m (Vbool b) **
    (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -*
       px |-> primR Tbool q$m (Vbool b) -* K (Vbool (negb b)) ft)
    |-- wp_operand tu ρ (Eunop Unot (Ecast Cl2r (Evar x Tbool)) Tbool) K.
  Proof.
    intros Hlx.
    apply (wp_op_not_bool_ft tu ρ _ b); [reflexivity|].
    intros Ke; apply wp_op_local_bool_only; exact Hlx.
  Qed.

  Lemma wp_cmp_not_field_bool (ρ : region) (cls : globname) (fnm : PrimString.string)
      (this : ptr) (qf qs : Qp) (b : bool) K :
    _this ρ = this ->
    (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tbool qf$m (Vbool b) **
     this |-> structR cls qs$m) **
    (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -*
       (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tbool qf$m (Vbool b) **
        this |-> structR cls qs$m) -* K (Vbool (negb b)) ft)
    |-- wp_operand tu ρ
          (Eunop Unot
            (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id fnm) false Tbool))
            Tbool) K.
  Proof.
    intros Hth.
    apply (wp_op_not_bool_ft tu ρ _ b); [reflexivity|].
    intros Ke; apply (wp_op_field_bool_only tu ρ cls fnm false); exact Hth.
  Qed.

  (** `int x = y;` *)
  Lemma wp_decl_int_var (ρ : region) (x y : ident) (ss : list Stmt) (K : Kpred)
      (py : ptr) (qy : Qp) (zy : Z) :
    x <> y -> _local ρ y = py ->
    py |-> primR Tint qy$m (Vint zy) **
    (Forall addr : ptr,
       py |-> primR Tint qy$m (Vint zy) -*
       addr |-> primR Tint 1$m (Vint zy) -*
       wp_block tu (Rbind x addr ρ) ss (Kdel_int addr K))
    |-- wp_block tu ρ (Sdecl [Dvar x Tint (Some (Ecast Cl2r (Evar y Tint)))] :: ss) K.
  Proof.
    intros Hne Hly. iIntros "[Hy Hnext]".
    iApply (wp_block_decl_int_r tu ρ x _ ss K zy (py |-> primR Tint qy$m (Vint zy)) with "[$Hy Hnext]");
      [reflexivity | | iIntros (addr) "Hy Ha"; iApply ("Hnext" with "Hy Ha")].
    intros addr Kop; apply wp_op_local_int_only.
    unfold _local in *; cbn [get_location]; case_decide; [congruence | exact Hly].
  Qed.

  (** `int x = -y;` *)
  Lemma wp_decl_int_neg_var (ρ : region) (x y : ident) (ss : list Stmt) (K : Kpred)
      (py : ptr) (qy : Qp) (zy : Z) :
    x <> y -> _local ρ y = py -> int_bound zy -> int_bound (-zy) ->
    py |-> primR Tint qy$m (Vint zy) **
    (Forall addr : ptr,
       py |-> primR Tint qy$m (Vint zy) -*
       addr |-> primR Tint 1$m (Vint (-zy)) -*
       wp_block tu (Rbind x addr ρ) ss (Kdel_int addr K))
    |-- wp_block tu ρ
          (Sdecl [Dvar x Tint (Some (Eunop Uminus (Ecast Cl2r (Evar y Tint)) Tint))] :: ss) K.
  Proof.
    intros Hne Hly Hz Hnz. iIntros "[Hy Hnext]".
    iApply (wp_block_decl_int_r tu ρ x _ ss K (-zy) (py |-> primR Tint qy$m (Vint zy)) with "[$Hy Hnext]");
      [reflexivity | | iIntros (addr) "Hy Ha"; iApply ("Hnext" with "Hy Ha")].
    intros addr Kop.
    apply (wp_op_neg_int_ft tu (Rbind x addr ρ) _ zy);
      [reflexivity | exact Hz | exact Hnz |].
    intros Ke; apply wp_op_local_int_only.
    unfold _local in *; cbn [get_location]; case_decide; [congruence | exact Hly].
  Qed.

  (** `x = -y;` *)
  Lemma wp_stmt_set_local_neg_var (ρ : region) (x y : ident) (ss : list Stmt) (K : Kpred)
      (px py : ptr) (qy : Qp) (old_z zy : Z) :
    _local ρ x = px -> _local ρ y = py -> int_bound zy -> int_bound (-zy) ->
    px |-> primR Tint 1$m (Vint old_z) **
    py |-> primR Tint qy$m (Vint zy) **
    (px |-> primR Tint 1$m (Vint (-zy)) -*
     py |-> primR Tint qy$m (Vint zy) -* wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Eassign (Evar x Tint) (Eunop Uminus (Ecast Cl2r (Evar y Tint)) Tint) Tint) :: ss) K.
  Proof.
    intros Hlx Hly Hz Hnz. iIntros "(Hx & Hy & Hnext)".
    iApply (wp_block_assign_local_int_r tu ρ x _ ss K px old_z (-zy)
              (py |-> primR Tint qy$m (Vint zy)) with "[$Hx $Hy Hnext]");
      [exact cadical_tu_cpp17 | exact Hlx | | iIntros "Hx Hy"; iApply ("Hnext" with "Hx Hy")].
    intros Kr. apply (wp_op_neg_int_ft tu ρ _ zy);
      [reflexivity | exact Hz | exact Hnz |].
    intros Ke. iIntros "[[Hx Hy] HKe]".
    iApply (wp_op_local_int with "[$Hy Hx HKe]"); [exact Hly|].
    iIntros "Hy". iApply ("HKe" with "[%] [$Hx $Hy]"); exact (ft_nop_id tu).
  Qed.

  (** `this->fnm1 = this->fnm2 <op> y;` (distinct fields `fnm1 <> fnm2`) *)
  Lemma wp_stmt_set_field_field_var (ρ : region)
      (cls : globname) (fnm1 fnm2 : PrimString.string) (y : ident) (op : BinOp)
      (ss : list Stmt) (K : Kpred) (this py : ptr) (qs q2 qy : Qp) (old_z z2 zy res : Z) :
    _this ρ = this -> _local ρ y = py ->
    int_bound z2 -> int_bound zy -> int_bound res ->
    match op with Badd => res = z2 + zy | Bsub => res = z2 - zy | Bmul => res = z2 * zy | Bdiv => zy <> 0 /\ res = Z.quot z2 zy | _ => False end ->
    this ,, _field (Field cls (field_name.Id fnm1)) |-> primR Tint 1$m (Vint old_z) **
    this ,, _field (Field cls (field_name.Id fnm2)) |-> primR Tint q2$m (Vint z2) **
    this |-> structR cls qs$m **
    py |-> primR Tint qy$m (Vint zy) **
    (this ,, _field (Field cls (field_name.Id fnm1)) |-> primR Tint 1$m (Vint res) -*
     this ,, _field (Field cls (field_name.Id fnm2)) |-> primR Tint q2$m (Vint z2) -*
     this |-> structR cls qs$m -*
     py |-> primR Tint qy$m (Vint zy) -* wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Eassign
            (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id fnm1) false Tint)
            (Ebinop op
              (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id fnm2) false Tint))
              (Ecast Cl2r (Evar y Tint)) Tint) Tint) :: ss) K.
  Proof.
    intros Hth Hly Hz2 Hzy Hr Hop. iIntros "(Hf1 & Hf2 & Hst & Hy & Hnext)".
    iApply (wp_block_assign_field_int_r tu ρ cls fnm1 _ ss K this qs old_z res
              (this ,, _field (Field cls (field_name.Id fnm2)) |-> primR Tint q2$m (Vint z2) **
               py |-> primR Tint qy$m (Vint zy))
              with "[$Hf1 $Hst $Hf2 $Hy Hnext]");
      [exact cadical_tu_cpp17 | exact Hth | |
       iIntros "Hf1 Hst [Hf2 Hy]"; iApply ("Hnext" with "Hf1 Hf2 Hst Hy")].
    intros Kr. apply (wp_op_bin_int tu ρ op _ _ z2 zy res _);
      [reflexivity | reflexivity | exact Hz2 | exact Hzy | exact Hr | exact Hop | |].
    - intros K1. iIntros "[(Hf1 & Hst & [Hf2 Hy]) HK1]".
      iApply (wp_op_field_int _ _ cls fnm2 false with "[$Hf2 $Hst Hf1 Hy HK1]"); [exact Hth|].
      iIntros "Hf2 Hst". iApply ("HK1" with "[%] [$Hf1 $Hst $Hf2 $Hy]"); exact (ft_nop_id tu).
    - intros K2. iIntros "[(Hf1 & Hst & [Hf2 Hy]) HK2]".
      iApply (wp_op_local_int with "[$Hy Hf1 Hst Hf2 HK2]"); [exact Hly|].
      iIntros "Hy". iApply ("HK2" with "[%] [$Hf1 $Hst $Hf2 $Hy]"); exact (ft_nop_id tu).
  Qed.

  (** `this->fnm1 = this->fnm2 + c;` (distinct fields `fnm1 <> fnm2`) *)
  Lemma wp_stmt_set_field_field_const (ρ : region)
      (cls : globname) (fnm1 fnm2 : PrimString.string) (op : BinOp)
      (ss : list Stmt) (K : Kpred) (this : ptr) (qs q2 : Qp) (old_z z2 c res : Z) :
    _this ρ = this ->
    int_bound z2 -> int_bound c -> int_bound res ->
    match op with Badd => res = z2 + c | Bsub => res = z2 - c | Bmul => res = z2 * c | Bdiv => c <> 0 /\ res = Z.quot z2 c | _ => False end ->
    this ,, _field (Field cls (field_name.Id fnm1)) |-> primR Tint 1$m (Vint old_z) **
    this ,, _field (Field cls (field_name.Id fnm2)) |-> primR Tint q2$m (Vint z2) **
    this |-> structR cls qs$m **
    (this ,, _field (Field cls (field_name.Id fnm1)) |-> primR Tint 1$m (Vint res) -*
     this ,, _field (Field cls (field_name.Id fnm2)) |-> primR Tint q2$m (Vint z2) -*
     this |-> structR cls qs$m -* wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Eassign
            (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id fnm1) false Tint)
            (Ebinop op
              (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id fnm2) false Tint))
              (Eint c Tint) Tint) Tint) :: ss) K.
  Proof.
    intros Hth Hz2 Hc Hr Hop. iIntros "(Hf1 & Hf2 & Hst & Hnext)".
    iApply (wp_block_assign_field_int_r tu ρ cls fnm1 _ ss K this qs old_z res
              (this ,, _field (Field cls (field_name.Id fnm2)) |-> primR Tint q2$m (Vint z2))
              with "[$Hf1 $Hst $Hf2 Hnext]");
      [exact cadical_tu_cpp17 | exact Hth | |
       iIntros "Hf1 Hst Hf2"; iApply ("Hnext" with "Hf1 Hf2 Hst")].
    intros Kr. apply (wp_op_bin_int tu ρ op _ _ z2 c res _);
      [reflexivity | reflexivity | exact Hz2 | exact Hc | exact Hr | exact Hop | |
       intros K2; apply wp_op_int_ft; exact Hc].
    intros K1. iIntros "[(Hf1 & Hst & Hf2) HK1]".
    iApply (wp_op_field_int _ _ cls fnm2 false with "[$Hf2 $Hst Hf1 HK1]"); [exact Hth|].
    iIntros "Hf2 Hst". iApply ("HK1" with "[%] [$Hf1 $Hst $Hf2]"); exact (ft_nop_id tu).
  Qed.

  (** `return -c;` *)
  Lemma wp_block_return_neg_const_r (ρ : region)
      (ss : list Stmt) (K : Kpred) (c : Z) :
    get_return_type ρ = Tint -> int_bound c -> int_bound (-c) ->
    (Forall rp : ptr, rp |-> primR Tint 1$m (Vint (-c)) -* K (ReturnVal rp))
    |-- wp_block tu ρ (Sreturn (Some (Eunop Uminus (Eint c Tint) Tint)) :: ss) K.
  Proof.
    intros Hrty Hc Hnc. iIntros "HK".
    iApply (wp_block_return_int_r tu ρ _ ss K (-c) emp);
      [exact Hrty | reflexivity | |
       iSplitR; [done | iIntros (rp) "_ Hrp"; iApply ("HK" with "Hrp")]].
    intros Ke; apply (wp_op_neg_int_ft tu ρ _ c);
      [reflexivity | exact Hc | exact Hnc | intros ?; apply wp_op_int_ft; exact Hc].
  Qed.

  Lemma wp_return_int_const (ρ : region) (ss : list Stmt) (K : Kpred) (c : Z) :
    get_return_type ρ = Tint -> int_bound c ->
    (Forall rp : ptr, rp |-> primR Tint 1$m (Vint c) -* K (ReturnVal rp))
    |-- wp_block tu ρ (Sreturn (Some (Eint c Tint)) :: ss) K.
  Proof.
    intros Hrty Hc. iIntros "HK".
    iApply (wp_block_return_int_r tu ρ (Eint c Tint) ss K c emp);
      [exact Hrty | reflexivity | intros ?; apply wp_op_int_ft; exact Hc |].
    iSplitR; [done | iIntros (rp) "_ Hrp"; iApply ("HK" with "Hrp")].
  Qed.

  Lemma wp_return_int_var (ρ : region) (x : ident) (ss : list Stmt) (K : Kpred)
      (px : ptr) (q : Qp) (z : Z) :
    get_return_type ρ = Tint -> _local ρ x = px ->
    px |-> primR Tint q$m (Vint z) **
    (Forall rp : ptr, px |-> primR Tint q$m (Vint z) -*
       rp |-> primR Tint 1$m (Vint z) -* K (ReturnVal rp))
    |-- wp_block tu ρ (Sreturn (Some (Ecast Cl2r (Evar x Tint))) :: ss) K.
  Proof.
    intros Hrty Hlx.
    apply (wp_block_return_int_r tu ρ _ ss K z (px |-> primR Tint q$m (Vint z)));
      [exact Hrty | reflexivity | intros ?; apply wp_op_local_int_only; exact Hlx].
  Qed.

  Lemma wp_return_bool_const (ρ : region) (ss : list Stmt) (K : Kpred) (b : bool) :
    get_return_type ρ = Tbool ->
    (Forall rp : ptr, rp |-> primR Tbool 1$m (Vbool b) -* K (ReturnVal rp))
    |-- wp_block tu ρ (Sreturn (Some (Ebool b)) :: ss) K.
  Proof.
    intros Hrty. iIntros "HK".
    iApply (wp_block_return_bool_r tu ρ (Ebool b) ss K b emp);
      [exact Hrty | reflexivity | intros ?; apply wp_op_bool_ft |].
    iSplitR; [done | iIntros (rp) "_ Hrp"; iApply ("HK" with "Hrp")].
  Qed.

  (** Existential-return member-call declaration combinators (`res` chosen by callee): *)
  Lemma wp_decl_mcall0_int_ex (ρ : region) (x : ident)
      (fn : obj_name) (m : Method) (ss : list Stmt) (K : Kpred)
      (this : ptr) (qs : Qp) (P : mpred) (Qpost : Z -> mpred) :
    _this ρ = this ->
    tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed kernel_cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tint []))) ->
    is_Some m.(m_body) ->
    (forall Qm : ptr -> epred,
       this |-> structR kernel_cls qs$m ** P **
       (Forall (rp : ptr) (res_z : Z),
          Qpost res_z -* rp |-> primR Tint 1$m (Vint res_z) -* Qm rp)
       |-- wp_method tu m [this] Qm) ->
    this |-> structR kernel_cls qs$m ** P **
    (Forall (addr : ptr) (res_z : Z),
       Qpost res_z -* addr |-> primR Tint 1$m (Vint res_z) -*
       wp_block tu (Rbind x addr ρ) ss (Kdel_int addr K))
    |-- wp_block tu ρ
          (Sdecl [Dvar x Tint
            (Some (Emember_call true
              (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [])))
              (Ethis (Tptr (Tnamed kernel_cls))) []))] :: ss) K.
  Proof.
    intros Hth Hsym Hty Hbdy Hmwp.
    apply (wp_block_decl_int tu ρ x _ ss K _); [reflexivity|].
    intros addr Kop. iIntros "[(Hst & HP & Hnext) HKop]".
    iApply wp_operand_models; iIntros "#Hmod".
    iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall. rewrite cadical_tu_cpp17. iIntros "_". simpl.
    iApply (wp_this_read_arrow _ _ _ _ _ false with "[$Hst HP Hnext HKop]"); [exact Hth|].
    iIntros "Hst". simpl. iNext.
    iApply (denoteModule_wp_mfptr tu fn m kernel_cls Tint [] [this]
              with "[$Hmod Hst HP Hnext HKop]");
      [exact Hsym | exact Hty | exact Hbdy |].
    iApply (Hmwp with "[$Hst $HP Hnext HKop]").
    iIntros (rp res_z) "HQpost Hrp".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists (Vint res_z).
    iDestruct (rk_primR_fuzzy (RKInt res_z) rp with "Hrp") as "Hrp". simpl.
    iSplitL "Hrp"; [iExact "Hrp"|].
    iApply ("HKop" $! res_z _ with "[%] [HQpost Hnext]");
      [exact (ft_nop_seq tu _ _ (ft_nop_id tu) (ft_nop_id tu)) |].
    iIntros "Ha"; iApply ("Hnext" $! addr res_z with "HQpost Ha").
  Qed.

  Lemma wp_decl_mcall0_bool_ex (ρ : region) (x : ident)
      (fn : obj_name) (m : Method) (ss : list Stmt) (K : Kpred)
      (this : ptr) (qs : Qp) (P : mpred) (Qpost : bool -> mpred) :
    _this ρ = this ->
    tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed kernel_cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tbool []))) ->
    is_Some m.(m_body) ->
    (forall Qm : ptr -> epred,
       this |-> structR kernel_cls qs$m ** P **
       (Forall (rp : ptr) (res_b : bool),
          Qpost res_b -* rp |-> primR Tbool 1$m (Vbool res_b) -* Qm rp)
       |-- wp_method tu m [this] Qm) ->
    this |-> structR kernel_cls qs$m ** P **
    (Forall (addr : ptr) (res_b : bool),
       Qpost res_b -* addr |-> primR Tbool 1$m (Vbool res_b) -*
       wp_block tu (Rbind x addr ρ) ss (Kdel_bool addr K))
    |-- wp_block tu ρ
          (Sdecl [Dvar x Tbool
            (Some (Emember_call true
              (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tbool [])))
              (Ethis (Tptr (Tnamed kernel_cls))) []))] :: ss) K.
  Proof.
    intros Hth Hsym Hty Hbdy Hmwp.
    apply (wp_block_decl_bool tu ρ x _ ss K _); [reflexivity|].
    intros addr Kop. iIntros "[(Hst & HP & Hnext) HKop]".
    iApply wp_operand_models; iIntros "#Hmod".
    iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall. rewrite cadical_tu_cpp17. iIntros "_". simpl.
    iApply (wp_this_read_arrow _ _ _ _ _ false with "[$Hst HP Hnext HKop]"); [exact Hth|].
    iIntros "Hst". simpl. iNext.
    iApply (denoteModule_wp_mfptr tu fn m kernel_cls Tbool [] [this]
              with "[$Hmod Hst HP Hnext HKop]");
      [exact Hsym | exact Hty | exact Hbdy |].
    iApply (Hmwp with "[$Hst $HP Hnext HKop]").
    iIntros (rp res_b) "HQpost Hrp".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists (Vbool res_b).
    iDestruct (rk_primR_fuzzy (RKBool res_b) rp with "Hrp") as "Hrp". simpl.
    iSplitL "Hrp"; [iExact "Hrp"|].
    iApply ("HKop" $! res_b _ with "[%] [HQpost Hnext]");
      [exact (ft_nop_seq tu _ _ (ft_nop_id tu) (ft_nop_id tu)) |].
    iIntros "Ha"; iApply ("Hnext" $! addr res_b with "HQpost Ha").
  Qed.

  Lemma wp_decl_mcall1_field_ex (ρ : region) (x : ident) (fnm : PrimString.string)
      (fn : obj_name) (m : Method) (ss : list Stmt) (K : Kpred)
      (this : ptr) (qs qf : Qp) (zf : Z) (P : mpred) (Qpost : Z -> mpred) :
    _this ρ = this ->
    tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed kernel_cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint]))) ->
    is_Some m.(m_body) ->
    (forall (p1 : ptr) (Qm : ptr -> epred),
       this |-> structR kernel_cls qs$m **
       p1 |-> primR Tint 1$m (Vint zf) **
       this ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint zf) ** P **
       (Forall (rp : ptr) (res_z : Z),
          p1 |-> primR Tint 1$m (Vint zf) -*
          Qpost res_z -*
          rp |-> primR Tint 1$m (Vint res_z) -*
          Qm rp)
       |-- wp_method tu m [this; p1] Qm) ->
    this |-> structR kernel_cls qs$m **
    this ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint zf) ** P **
    (Forall (addr : ptr) (res_z : Z),
       Qpost res_z -*
       addr |-> primR Tint 1$m (Vint res_z) -*
       wp_block tu (Rbind x addr ρ) ss (Kdel_int addr K))
    |-- wp_block tu ρ
          (Sdecl [Dvar x Tint
            (Some (Emember_call true
              (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint])))
              (Ethis (Tptr (Tnamed kernel_cls)))
              [Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id fnm) false Tint)]))] :: ss) K.
  Proof.
    intros Hth Hsym Hty Hbdy Hmwp.
    apply (wp_block_decl_int tu ρ x _ ss K _); [reflexivity|].
    intros addr Kop. iIntros "[(Hst & Hf & HP & Hnext) HKop]".
    iApply wp_operand_models; iIntros "#Hmod".
    iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall. rewrite cadical_tu_cpp17. iIntros "_".
    rewrite (as_func_norm_1 (RKInt 0) (AKInt zf)).
    unfold wp_args. cbn [check_arity setup_args split_at length combine map app eval evaluation_order.order_of evaluation_order.since_cpp17].
    iApply (wp_this_read_arrow _ _ _ _ _ false with "[$Hst Hf HP Hnext HKop]"); [exact Hth|].
    iIntros "Hst". unfold WPE.nd_seqs. cbn [length WPE.nd_seqs'].
    iIntros (pre post q Heq).
    destruct pre as [|x0 [|x1 ?]]; inversion Heq; subst post q; simpl.
    iApply (wp_arg_read_single tu (Rbind x addr ρ) (AKInt zf) _
              (this ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint zf) **
               this |-> structR kernel_cls qs$m ** P)
              with "[$Hf $Hst $HP Hnext HKop]");
      [reflexivity |
       intros K1; apply (wp_op_field_int_ft _ _ kernel_cls fnm false this qf qs zf P); exact Hth |].
    iIntros (p1 ft1 Hft1) "Hp1 (Hf & Hst & HP)".
    cbn [split_at app]; cbv beta iota zeta. iNext.
    iApply (denoteModule_wp_mfptr tu fn m kernel_cls Tint [Tint] [this; p1]
              with "[$Hmod Hst Hp1 Hf HP Hnext HKop]");
      [exact Hsym | exact Hty | exact Hbdy |].
    iApply (Hmwp p1 with "[$Hst $Hp1 $Hf $HP Hnext HKop]").
    iIntros (rp res_z) "Hp1 HQpost Hrp".
    change (FreeTemps.seqs_rev (early_destroy tu
              (zip_with (fun '(ty, _) p => (ty, p))
                [(Tint, Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id fnm) false Tint))] [p1])))
      with (FreeTemps.delete None Tint p1 >*> FreeTemps.id)%free.
    iApply interp_intro_seq. iApply interp_intro_delete.
    iApply (ak_destroy_val tu (AKInt zf) p1). iFrame "Hp1".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists (Vint res_z).
    iDestruct (rk_primR_fuzzy (RKInt res_z) rp with "Hrp") as "Hrp". simpl.
    iSplitL "Hrp"; [iExact "Hrp"|].
    iApply ("HKop" $! res_z _ with "[%] [HQpost Hnext]");
      [exact (ft_nop_seq tu _ _ (ft_nop_seq tu _ _ (ft_nop_id tu) Hft1) (ft_nop_id tu)) |].
    iIntros "Ha"; iApply ("Hnext" $! addr res_z with "HQpost Ha").
  Qed.

  Lemma wp_decl_mcall1_local_bool_ex (ρ : region) (x arg_nm : ident)
      (fn : obj_name) (m : Method) (ss : list Stmt) (K : Kpred)
      (this arg_p : ptr) (qs qa : Qp) (arg_z : Z) (P : mpred) (Qpost : bool -> mpred) :
    x <> arg_nm ->
    _this ρ = this -> _local ρ arg_nm = arg_p ->
    tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed kernel_cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tbool [Tint]))) ->
    is_Some m.(m_body) ->
    (forall (p1 : ptr) (Qm : ptr -> epred),
       this |-> structR kernel_cls qs$m **
       p1 |-> primR Tint 1$m (Vint arg_z) ** P **
       (Forall (rp : ptr) (res_b : bool),
          p1 |-> primR Tint 1$m (Vint arg_z) -*
          Qpost res_b -*
          rp |-> primR Tbool 1$m (Vbool res_b) -*
          Qm rp)
       |-- wp_method tu m [this; p1] Qm) ->
    this |-> structR kernel_cls qs$m **
    arg_p |-> primR Tint qa$m (Vint arg_z) ** P **
    (Forall (addr : ptr) (res_b : bool),
       Qpost res_b -*
       arg_p |-> primR Tint qa$m (Vint arg_z) -*
       addr |-> primR Tbool 1$m (Vbool res_b) -*
       wp_block tu (Rbind x addr ρ) ss (Kdel_bool addr K))
    |-- wp_block tu ρ
          (Sdecl [Dvar x Tbool
            (Some (Emember_call true
              (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tbool [Tint])))
              (Ethis (Tptr (Tnamed kernel_cls)))
              [Ecast Cl2r (Evar arg_nm Tint)]))] :: ss) K.
  Proof.
    intros Hne Hth Harg Hsym Hty Hbdy Hmwp.
    apply (wp_block_decl_bool tu ρ x _ ss K _); [reflexivity|].
    intros addr Kop. iIntros "[(Hst & Harg & HP & Hnext) HKop]".
    assert (Harg' : _local (Rbind x addr ρ) arg_nm = arg_p) by
      (unfold _local in *; cbn [get_location]; case_decide; [congruence | exact Harg]).
    iApply wp_operand_models; iIntros "#Hmod".
    iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall. rewrite cadical_tu_cpp17. iIntros "_".
    rewrite (as_func_norm_1 (RKBool false) (AKInt arg_z)).
    unfold wp_args. cbn [check_arity setup_args split_at length combine map app eval evaluation_order.order_of evaluation_order.since_cpp17].
    iApply (wp_this_read_arrow _ _ _ _ _ false with "[$Hst Harg HP Hnext HKop]"); [exact Hth|].
    iIntros "Hst". unfold WPE.nd_seqs. cbn [length WPE.nd_seqs'].
    iIntros (pre post q Heq).
    destruct pre as [|x0 [|x1 ?]]; inversion Heq; subst post q; simpl.
    iApply (wp_arg_read_single tu (Rbind x addr ρ) (AKInt arg_z) _
              (arg_p |-> primR Tint qa$m (Vint arg_z) ** P)
              with "[$Harg $HP Hst Hnext HKop]");
      [reflexivity |
       intros K1; apply (wp_op_local_int_ft _ _ arg_nm arg_p qa arg_z P); exact Harg' |].
    iIntros (p1 ft1 Hft1) "Hp1 [Harg HP]".
    cbn [split_at app]; cbv beta iota zeta. iNext.
    iApply (denoteModule_wp_mfptr tu fn m kernel_cls Tbool [Tint] [this; p1]
              with "[$Hmod Hst Hp1 HP Harg Hnext HKop]");
      [exact Hsym | exact Hty | exact Hbdy |].
    iApply (Hmwp p1 with "[$Hst $Hp1 $HP Harg Hnext HKop]").
    iIntros (rp res_b) "Hp1 HQpost Hrp".
    change (FreeTemps.seqs_rev (early_destroy tu
              (zip_with (fun '(ty, _) p => (ty, p)) [(Tint, Ecast Cl2r (Evar arg_nm Tint))] [p1])))
      with (FreeTemps.delete None Tint p1 >*> FreeTemps.id)%free.
    iApply interp_intro_seq. iApply interp_intro_delete.
    iApply (ak_destroy_val tu (AKInt arg_z) p1). iFrame "Hp1".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists (Vbool res_b).
    iDestruct (rk_primR_fuzzy (RKBool res_b) rp with "Hrp") as "Hrp". simpl.
    iSplitL "Hrp"; [iExact "Hrp"|].
    iApply ("HKop" $! res_b _ with "[%] [HQpost Harg Hnext]");
      [exact (ft_nop_seq tu _ _ (ft_nop_seq tu _ _ (ft_nop_id tu) Hft1) (ft_nop_id tu)) |].
    iIntros "Ha"; iApply ("Hnext" $! addr res_b with "HQpost Harg Ha").
  Qed.

End CdclCombinators.

(* ========================================================================== *)
(** ** 2. Pure Global Invariant & Termination Lemmas for Core CDCL            *)
(* ========================================================================== *)

Lemma level0_falsified_entails_neg (F_orig : SatModel.cnf) (kd : KernelData) (q : Z) :
  KernelInv F_orig kd ->
  kd.(kd_core).(kc_unsat) = false ->
  CdclModel.valid_lit_n kd.(kd_core).(kc_max_var) q ->
  assign_of_core kd.(kd_core) q = -1 ->
  vlevel_of_core kd.(kd_core) (SatModel.lit_var q) = 0 ->
  SatModel.entails (F_irred_of kd) [-q].
Proof.
  intros Hinv Hnu Hvq Haq Hlvl0.
  set (c := kd.(kd_core)) in *.
  pose proof (kinv_core F_orig kd Hinv) as Hcwf; fold c in Hcwf.
  pose proof (CdclModel.valid_lit_n_var _ _ Hvq) as Hvar_q.
  assert (Hqv_nz : assign_of_core c (SatModel.lit_var q) <> 0).
  { destruct (cwf_vals_sym _ _ Hcwf q Hvq) as [_ Hsy].
    unfold SatModel.lit_var; destruct Hvq as [Hnz _].
    destruct (Z_lt_ge_dec 0 q);
      [replace (Z.abs q) with q by lia; lia | replace (Z.abs q) with (-q) by lia; lia]. }
  destruct (cwf_assigned_on_trail _ _ Hcwf _ Hvar_q Hqv_nz) as [_ [Hvt_q Htr_q]].
  set (iq := vtrail_of_core c (SatModel.lit_var q)) in *.
  assert (Htr_nq : z_nth c.(l_trail) iq 0 = -q).
  { rewrite (z_nth_lookup _ _ 0 _ (proj1 Hvt_q) Htr_q).
    destruct (cwf_vals_sym _ _ Hcwf q Hvq) as [_ Hsy].
    unfold SatModel.lit_var; destruct Hvq as [Hnz _].
    destruct (Z_lt_ge_dec 0 q);
      [replace (Z.abs q) with q by lia; rewrite Haq /=; reflexivity |
       replace (Z.abs q) with (-q) by lia; rewrite Hsy Haq /=; lia]. }
  pose proof (reason_inv_trail_entails F_orig kd Hinv Hnu iq Hvt_q) as Hent.
  cbv zeta in Hent; fold c in Hent.
  rewrite Htr_nq in Hent.
  replace (SatModel.lit_var (-q)) with (SatModel.lit_var q) in Hent
    by (unfold SatModel.lit_var; lia).
  rewrite Hlvl0 in Hent.
  exact Hent.
Qed.

(** Level-0 conflict -> `SatModel.unsatisfiable F_orig`: *)
Lemma kernel_level0_conflict_unsat (F_orig : SatModel.cnf) (kd : KernelData) (cid : Z) :
  KernelInv F_orig kd ->
  kd.(kd_core).(kc_unsat) = false ->
  0 <= cid < kd.(kd_db).(kdb_num_clauses) ->
  z_nth kd.(kd_db).(l_cl_garb) cid 1 = 0 ->
  List.Forall (fun l => assign_of_core kd.(kd_core) l = -1 /\
                        vlevel_of_core kd.(kd_core) (SatModel.lit_var l) = 0)
              (clause_of_db kd.(kd_db) cid) ->
  SatModel.unsatisfiable F_orig.
Proof.
  intros Hinv Hnu Hcid Hg0 Hall.
  destruct (ksi_active F_orig kd (kinv_sem F_orig kd Hinv) Hnu) as [Hpre [Hdb_ent _]].
  pose proof (kinv_db F_orig kd Hinv) as Hdbwf.
  destruct (dbwf_active _ _ _ Hdbwf cid Hcid Hg0) as [_ [_ [_ Hcl_v]]].
  apply (InprocessingModel.pre_inproc_unsat_final F_orig (F_irred_of kd) (stk_of_ext kd.(kd_ext)) Hpre).
  apply (CdclModel.level0_conflict_unsat (F_irred_of kd) (clause_of_db kd.(kd_db) cid)
           (Hdb_ent cid Hcid Hg0)).
  apply List.Forall_forall. intros l Hl_in.
  rewrite !List.Forall_forall in Hcl_v Hall.
  destruct (Hcl_v l Hl_in) as [Hvl _].
  destruct (Hall l Hl_in) as [Hal Hlvl0].
  split; [exact (proj1 Hvl)|].
  exact (level0_falsified_entails_neg F_orig kd l Hinv Hnu Hvl Hal Hlvl0).
Qed.

(** Global `KernelInv` preservation across `backtrack(new_level)`
    when `new_level = 0 \/ new_level < kd0.(kd_core).(kc_level)`: *)
Lemma kernel_backtrack_preserves_inv
    (F_orig : SatModel.cnf) (kd0 : KernelData) (new_level : Z) (c' : CoreData) :
  KernelInv F_orig kd0 ->
  0 <= new_level <= kd0.(kd_core).(kc_level) ->
  (new_level = 0 \/ new_level < kd0.(kd_core).(kc_level)) ->
  CoreWF kd0.(kd_db).(kdb_num_clauses) c' ->
  c'.(kc_max_var) = kd0.(kd_core).(kc_max_var) ->
  c'.(kc_unsat) = kd0.(kd_core).(kc_unsat) ->
  c'.(kc_level) = new_level ->
  (forall v : Z, elim_of_core c' v = elim_of_core kd0.(kd_core) v) ->
  (forall v : Z, vlevel_of_core c' v = vlevel_of_core kd0.(kd_core) v) ->
  level0_trail_lits c' = level0_trail_lits kd0.(kd_core) ->
  (new_level < kd0.(kd_core).(kc_level) ->
     c'.(kc_trail_sz) = control_of_core kd0.(kd_core) (new_level + 1) /\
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
        vtrail_of_core c' (SatModel.lit_var l) = vtrail_of_core kd0.(kd_core) (SatModel.lit_var l))) ->
  let kd' := {| kd_core  := c';
                kd_heur  := kd0.(kd_heur);
                kd_db    := kd0.(kd_db);
                kd_watch := kd0.(kd_watch);
                kd_occ   := kd0.(kd_occ);
                kd_ext   := kd0.(kd_ext) |} in
  F_irred_of kd' = F_irred_of kd0 /\ KernelInv F_orig kd'.
Proof.
  intros Hinv Hnl_bnd Hnl_cases Hcwf' Hmv Huns Hlvl Helim Hvlevel Hlvl0 Hlt_spec kd'.
  set (c0 := kd0.(kd_core)) in *.
  assert (HF_eq : F_irred_of kd' = F_irred_of kd0).
  { unfold F_irred_of, level0_unit_clauses; simpl. rewrite Hlvl0. reflexivity. }
  split; [exact HF_eq|].
  constructor; simpl.
  - exact Hcwf'.
  - rewrite Hmv; exact (kinv_heur F_orig kd0 Hinv).
  - rewrite Hmv.
    exact (DbWF_ext_elim c0.(kc_max_var) (elim_of_core c0) (elim_of_core c') kd0.(kd_db)
             (fun v => eq_sym (Helim v)) (kinv_db F_orig kd0 Hinv)).
  - rewrite Hmv; exact (kinv_watch F_orig kd0 Hinv).
  - rewrite Hmv; exact (kinv_occ F_orig kd0 Hinv).
  - rewrite Hmv; exact (kinv_ext F_orig kd0 Hinv).
  - constructor; simpl.
    + rewrite Huns; exact (ksi_unsat F_orig kd0 (kinv_sem F_orig kd0 Hinv)).
    + rewrite Huns; intros Hnu.
      destruct (ksi_active F_orig kd0 (kinv_sem F_orig kd0 Hinv) Hnu) as [Hpre [Hdb_ent Hreas]].
      unfold F_irred_of in *; simpl in *.
      rewrite HF_eq.
      split; [exact Hpre | split; [exact Hdb_ent |]].
      (* Prove `ReasonInv kd'`: *)
      unfold ReasonInv; simpl.
      intros idx Hidx Hd_pos.
      destruct Hnl_cases as [-> | Hnl_lt].
      * (* `new_level = 0`: every trail entry has `vlevel <= 0`! *)
        destruct (cwf_trail_entries _ _ Hcwf' idx Hidx) as [li [Hli [_ [_ [_ [_ Hlvli]]]]]].
        assert (Hz : z_nth c'.(l_trail) idx 0 = li) by (apply z_nth_lookup; [lia | exact Hli]).
        rewrite !Hz !Hlvl in Hlvli Hd_pos. lia.
      * (* `new_level < c0.(kc_level)`: *)
        destruct (Hlt_spec Hnl_lt) as [Htsz_eq [Htr_pres Hass_pres]].
        pose proof (kinv_core F_orig kd0 Hinv) as Hcwf0; fold c0 in Hcwf0.
        destruct (cwf_control_levels _ _ Hcwf0 (new_level + 1) ltac:(lia)) as [Hctrl_bnd _].
        assert (Hidx0 : 0 <= idx < c0.(kc_trail_sz)) by lia.
        destruct (Htr_pres idx Hidx) as [Hz_eq [Hvr_eq Hct_eq]].
        rewrite !Hz_eq !Hvlevel in Hd_pos *.
        rewrite Hvr_eq.
        pose proof (Hreas idx Hidx0 Hd_pos) as Hr0.
        cbv zeta in Hr0; fold c0 in Hr0.
        destruct (0 <=? vreason_of_core c0 (SatModel.lit_var (z_nth c0.(l_trail) idx 0))) eqn:Hrc_b.
        -- destruct Hr0 as [Hrc_bnd [Hg0 [Hin_rc Hoth]]].
           split; [exact Hrc_bnd | split; [exact Hg0 | split; [exact Hin_rc |]]].
           intros q Hq_in Hq_ne.
           destruct (Hoth q Hq_in Hq_ne) as [Hq_m1 Hq_vt].
           pose proof (kinv_db F_orig kd0 Hinv) as Hdbwf0.
           destruct (dbwf_active _ _ _ Hdbwf0 _ Hrc_bnd Hg0) as [_ [_ [_ Hrc_v]]].
           rewrite List.Forall_forall in Hrc_v.
           pose proof (proj1 (Hrc_v q Hq_in)) as Hvq.
           destruct (Hass_pres q Hvq ltac:(lia) ltac:(lia)) as [Ha' Hvt'].
           rewrite Ha' Hvt'. refine (conj Hq_m1 Hq_vt).
        -- destruct Hr0 as [Heq_ctrl | Hent0].
           ++ left. rewrite Hct_eq. exact Heq_ctrl.
           ++ right. unfold F_irred_of in *; simpl in *.
              rewrite HF_eq.
              assert (Hd_le_nl : vlevel_of_core c0 (SatModel.lit_var (z_nth c0.(l_trail) idx 0)) <= new_level).
              { destruct (cwf_trail_entries _ _ Hcwf' idx Hidx) as [li [Hli [_ [_ [_ [_ Hlvli]]]]]].
                assert (Hz' : z_nth c'.(l_trail) idx 0 = li) by (apply z_nth_lookup; [lia | exact Hli]).
                rewrite -Hz' Hz_eq Hvlevel Hlvl in Hlvli. exact (proj2 Hlvli). }
              assert (Hneg_eq :
                neg_decisions_up_to c' (vlevel_of_core c0 (SatModel.lit_var (z_nth c0.(l_trail) idx 0))) =
                neg_decisions_up_to c0 (vlevel_of_core c0 (SatModel.lit_var (z_nth c0.(l_trail) idx 0)))).
              { unfold neg_decisions_up_to. apply map_ext_in. intros dl Hdl.
                apply in_seq in Hdl.
                destruct (cwf_control_levels _ _ Hcwf' (Z.of_nat dl) ltac:(lia)) as [Hcd'_bnd _].
                destruct (cwf_control_levels _ _ Hcwf0 (Z.of_nat dl) ltac:(lia)) as [Hcd0_bnd [Hcd0_lvl _]].
                destruct (Htr_pres (control_of_core c0 (Z.of_nat dl))) as [Hz_dl [_ Hct_dl]].
                - destruct (cwf_control_levels _ _ Hcwf0 (new_level + 1) ltac:(lia)) as [_ [_ Hiff_nl]].
                  rewrite Htsz_eq. split; [exact (proj1 Hcd0_bnd)|].
                  apply (proj2 (Hiff_nl _ Hcd0_bnd)). lia.
                - rewrite Hcd0_lvl in Hct_dl.
                  rewrite -Hct_dl.
                  destruct (Htr_pres (control_of_core c' (Z.of_nat dl)) Hcd'_bnd) as [Hz_dl' _].
                  rewrite Hz_dl' Hct_dl. reflexivity. }
              rewrite Hneg_eq. exact Hent0.
Qed.

(** Swapping two literal positions `0 <= i, j < len` of an active clause `cid`
    (with arbitrary updated `cl_pos` and `WatchWF` watches) preserves `KernelInv`,
    `kernel_cdcl_rank`, and `kernel_solver_fuel`: *)
Lemma z_slice_swap_incl (xs : list Z) (off len i j : Z) :
  0 <= off -> 0 <= len ->
  off + len <= Z.of_nat (length xs) ->
  0 <= i < len -> 0 <= j < len ->
  let li := z_nth xs (off + i) 0 in
  let lj := z_nth xs (off + j) 0 in
  let xs' := <[Z.to_nat (off + j) := li]> (<[Z.to_nat (off + i) := lj]> xs) in
  incl (z_slice xs' off len) (z_slice xs off len) /\
  incl (z_slice xs off len) (z_slice xs' off len).
Proof.
  intros Hoff Hlen Hend Hi Hj li lj xs'.
  assert (Hlk_i : xs !! Z.to_nat (off + i) = Some li) by (unfold li; apply lookup_lt_z_nth; lia).
  assert (Hlk_j : xs !! Z.to_nat (off + j) = Some lj) by (unfold lj; apply lookup_lt_z_nth; lia).
  assert (Hlen_xs' : length xs' = length xs) by (unfold xs'; rewrite !length_insert; reflexivity).
  split.
  - intros x Hx.
    apply In_iff_lookup in Hx as [kn Hkn].
    unfold z_slice in Hkn.
    apply lookup_take_Some in Hkn as [Hkn_drop Hkn_lt].
    rewrite lookup_drop in Hkn_drop.
    set (k := Z.of_nat kn).
    replace (Z.to_nat off + kn)%nat with (Z.to_nat (off + k)) in Hkn_drop by (unfold k; lia).
    destruct (Z.eq_dec k j) as [-> | Hnej].
    + unfold xs' in Hkn_drop.
      rewrite list_lookup_insert_eq in Hkn_drop; [|rewrite length_insert; lia].
      inversion Hkn_drop; subst x.
      exact (lookup_in_z_slice xs off len i li Hoff Hi Hlk_i).
    + unfold xs' in Hkn_drop.
      rewrite list_lookup_insert_ne in Hkn_drop; [|lia].
      destruct (Z.eq_dec k i) as [-> | Hnei].
      * rewrite list_lookup_insert_eq in Hkn_drop; [|lia].
        inversion Hkn_drop; subst x.
        exact (lookup_in_z_slice xs off len j lj Hoff Hj Hlk_j).
      * rewrite list_lookup_insert_ne in Hkn_drop; [|lia].
        exact (lookup_in_z_slice xs off len k x Hoff ltac:(unfold k; lia) Hkn_drop).
  - intros x Hx.
    apply In_iff_lookup in Hx as [kn Hkn].
    unfold z_slice in Hkn.
    apply lookup_take_Some in Hkn as [Hkn_drop Hkn_lt].
    rewrite lookup_drop in Hkn_drop.
    set (k := Z.of_nat kn).
    replace (Z.to_nat off + kn)%nat with (Z.to_nat (off + k)) in Hkn_drop by (unfold k; lia).
    destruct (Z.eq_dec k i) as [-> | Hnei].
    + rewrite Hlk_i in Hkn_drop; inversion Hkn_drop; subst x.
      apply (lookup_in_z_slice xs' off len j li Hoff Hj).
      unfold xs'; apply list_lookup_insert_eq; rewrite length_insert; lia.
    + destruct (Z.eq_dec k j) as [-> | Hnej].
      * rewrite Hlk_j in Hkn_drop; inversion Hkn_drop; subst x.
        apply (lookup_in_z_slice xs' off len i lj Hoff Hi).
        unfold xs'; rewrite list_lookup_insert_ne; [|lia].
        apply list_lookup_insert_eq; lia.
      * apply (lookup_in_z_slice xs' off len k x Hoff ltac:(unfold k; lia)).
        unfold xs'; rewrite !list_lookup_insert_ne; [exact Hkn_drop | lia..].
Qed.

Lemma kernel_swap_clause_lits_preserves_inv
    (F_orig : SatModel.cnf) (kd0 : KernelData) (cid i j : Z)
    (pos' : list Z) (w' : WatchData) :
  KernelInv F_orig kd0 ->
  0 <= cid < kd0.(kd_db).(kdb_num_clauses) ->
  z_nth kd0.(kd_db).(l_cl_garb) cid 1 = 0 ->
  let db0 := kd0.(kd_db) in
  let off := z_nth db0.(l_cl_off) cid 0 in
  let len := z_nth db0.(l_cl_len) cid 0 in
  0 <= i < len ->
  0 <= j < len ->
  Z.of_nat (length pos') = db0.(kdb_clause_cap) ->
  List.Forall int_bound pos' ->
  WatchWF kd0.(kd_core).(kc_max_var) db0.(kdb_num_clauses) w' ->
  let li := z_nth db0.(l_db_lits) (off + i) 0 in
  let lj := z_nth db0.(l_db_lits) (off + j) 0 in
  let lits' := <[Z.to_nat (off + j) := li]> (<[Z.to_nat (off + i) := lj]> db0.(l_db_lits)) in
  let db' := {| kdb_num_clauses := db0.(kdb_num_clauses);
                kdb_clause_cap  := db0.(kdb_clause_cap);
                kdb_num_lits    := db0.(kdb_num_lits);
                kdb_lits_cap    := db0.(kdb_lits_cap);
                p_cl_off  := db0.(p_cl_off);  l_cl_off  := db0.(l_cl_off);
                p_cl_len  := db0.(p_cl_len);  l_cl_len  := db0.(l_cl_len);
                p_cl_red  := db0.(p_cl_red);  l_cl_red  := db0.(l_cl_red);
                p_cl_garb := db0.(p_cl_garb); l_cl_garb := db0.(l_cl_garb);
                p_cl_glue := db0.(p_cl_glue); l_cl_glue := db0.(l_cl_glue);
                p_cl_pos  := db0.(p_cl_pos);  l_cl_pos  := pos';
                p_remap   := db0.(p_remap);   l_remap   := db0.(l_remap);
                p_db_lits := db0.(p_db_lits); l_db_lits := lits' |} in
  let kd' := {| kd_core  := kd0.(kd_core);
                kd_heur  := kd0.(kd_heur);
                kd_db    := db';
                kd_watch := w';
                kd_occ   := kd0.(kd_occ);
                kd_ext   := kd0.(kd_ext) |} in
  KernelInv F_orig kd' /\
  (forall c2 : Z, 0 <= c2 < db0.(kdb_num_clauses) -> c2 <> cid ->
     z_nth db0.(l_cl_garb) c2 1 = 0 ->
     clause_of_db db' c2 = clause_of_db db0 c2) /\
  incl (clause_of_db db' cid) (clause_of_db db0 cid) /\
  incl (clause_of_db db0 cid) (clause_of_db db' cid).
Proof.
  intros Hinv Hcid Hg0 db0 off len Hi Hj Hlpos Hibpos Hwwf' li lj lits' db' kd'.
  pose proof (kinv_db F_orig kd0 Hinv) as Hdb0; fold db0 in Hdb0.
  pose proof (dbwf_lcnt_bnd _ _ _ Hdb0) as Hnl_bnd.
  pose proof (dbwf_len_lits _ _ _ Hdb0) as Hllits0.
  pose proof (dbwf_ib_lits _ _ _ Hdb0) as Hiblits0.
  destruct (dbwf_active _ _ _ Hdb0 cid Hcid Hg0) as [Hoff [Hlen [Hend Hv_cid]]].
  fold off len in Hoff, Hlen, Hend.
  assert (Hib_li : int_bound li) by (unfold li; eapply Forall_z_nth; [exact Hiblits0 | lia]).
  assert (Hib_lj : int_bound lj) by (unfold lj; eapply Forall_z_nth; [exact Hiblits0 | lia]).
  assert (Hib_lits' : List.Forall int_bound lits').
  { unfold lits'. apply Forall_insert_Z; [apply Forall_insert_Z; [exact Hiblits0 | exact Hib_lj] | exact Hib_li]. }
  assert (Hother_cl : forall c2 : Z, 0 <= c2 < db0.(kdb_num_clauses) -> c2 <> cid ->
    z_nth db0.(l_cl_garb) c2 1 = 0 -> clause_of_db db' c2 = clause_of_db db0 c2).
  { intros c2 Hc2 Hne Hg2.
    destruct (dbwf_active _ _ _ Hdb0 c2 Hc2 Hg2) as [Ho2 [Hl2 [He2 _]]].
    assert (Hdisj : z_nth db0.(l_cl_off) c2 0 + z_nth db0.(l_cl_len) c2 0 <= off \/
                    off + len <= z_nth db0.(l_cl_off) c2 0).
    { destruct (Z_lt_ge_dec c2 cid) as [Hlt | Hge].
      - left. exact (dbwf_disjoint _ _ _ Hdb0 c2 cid (proj1 Hc2) Hlt (proj2 Hcid) Hg2 Hg0).
      - right. assert (Hlt : cid < c2) by lia.
        exact (dbwf_disjoint _ _ _ Hdb0 cid c2 (proj1 Hcid) Hlt (proj2 Hc2) Hg0 Hg2). }
    unfold clause_of_db, db', lits'; cbn [l_db_lits l_cl_off l_cl_len].
    rewrite !z_slice_insert_outside; [reflexivity | lia..]. }
  destruct (z_slice_swap_incl db0.(l_db_lits) off len i j Hoff ltac:(lia) ltac:(lia) Hi Hj)
    as [Hincl1 Hincl2].
  change (z_slice lits' off len) with (clause_of_db db' cid) in Hincl1, Hincl2.
  change (z_slice db0.(l_db_lits) off len) with (clause_of_db db0 cid) in Hincl1, Hincl2.
  assert (Hact_incl : forall c2 : Z, 0 <= c2 < db0.(kdb_num_clauses) ->
    z_nth db0.(l_cl_garb) c2 1 = 0 ->
    incl (clause_of_db db' c2) (clause_of_db db0 c2) /\
    incl (clause_of_db db0 c2) (clause_of_db db' c2)).
  { intros c2 Hc2 Hg2.
    destruct (Z.eq_dec c2 cid) as [-> | Hne].
    - refine (conj Hincl1 Hincl2).
    - rewrite (Hother_cl c2 Hc2 Hne Hg2). split; intros x Hx; exact Hx. }
  assert (Hdb' : DbWF kd0.(kd_core).(kc_max_var) (elim_of_core kd0.(kd_core)) db').
  { pose proof (dbwf_active _ _ _ Hdb0) as Hact0.
    pose proof (dbwf_disjoint _ _ _ Hdb0) as Hdisj0.
    unfold db'; constructor; cbn [kdb_num_clauses kdb_clause_cap kdb_num_lits kdb_lits_cap
                                  l_cl_off l_cl_len l_cl_red l_cl_garb l_cl_glue l_cl_pos l_remap l_db_lits];
      try exact (dbwf_cnt_bnd _ _ _ Hdb0);
      try exact (dbwf_ccap_bnd _ _ _ Hdb0);
      try exact Hnl_bnd;
      try exact (dbwf_lcap_bnd _ _ _ Hdb0);
      try exact (dbwf_len_off _ _ _ Hdb0);
      try exact (dbwf_len_len _ _ _ Hdb0);
      try exact (dbwf_len_red _ _ _ Hdb0);
      try exact (dbwf_len_garb _ _ _ Hdb0);
      try exact (dbwf_len_glue _ _ _ Hdb0);
      try exact Hlpos;
      try exact (dbwf_len_rem _ _ _ Hdb0);
      try exact (dbwf_ib_off _ _ _ Hdb0);
      try exact (dbwf_ib_len _ _ _ Hdb0);
      try exact (dbwf_ib_red _ _ _ Hdb0);
      try exact (dbwf_ib_garb _ _ _ Hdb0);
      try exact (dbwf_ib_glue _ _ _ Hdb0);
      try exact Hibpos;
      try exact (dbwf_ib_rem _ _ _ Hdb0);
      try exact Hib_lits';
      try exact Hdisj0.
    - unfold lits'; rewrite !length_insert; exact Hllits0.
    - intros c2 Hc2 Hg2; cbv zeta.
      destruct (Hact0 c2 Hc2 Hg2) as [Ho2 [Hl2 [He2 Hv2]]].
      destruct (Hact_incl c2 Hc2 Hg2) as [Hi_2 _].
      split; [exact Ho2 | split; [exact Hl2 | split; [exact He2 |]]].
      rewrite !List.Forall_forall in Hv2 *.
      intros x Hx; apply Hv2, Hi_2; exact Hx. }
  assert (Hequiv_F : InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd')).
  { intros V.
    assert (Hcids_eq : active_irred_cids db' = active_irred_cids db0) by reflexivity.
    unfold F_irred_of, SatModel.sat_cnf; cbn [kd_core kd_db].
    rewrite !Forall_app.
    assert (Hirr_iff :
      List.Forall (SatModel.sat_clause V) (active_irred_clauses db0) <->
      List.Forall (SatModel.sat_clause V) (active_irred_clauses db')).
    { unfold active_irred_clauses; rewrite Hcids_eq !Forall_map !List.Forall_forall.
      split; intros Hall c2 Hc2_in;
        pose proof (Hall c2 Hc2_in) as Hsat2;
        unfold active_irred_cids in Hc2_in;
        apply filter_In in Hc2_in as [Hc2_seq Hirr2];
        apply in_map_iff in Hc2_seq as [kn [<- Hkn]]; apply in_seq in Hkn;
        unfold clause_irred_b, clause_active_b in Hirr2;
        apply andb_true_iff in Hirr2 as [Hact2 _];
        apply andb_true_iff in Hact2 as [_ Hg2_b];
        apply Z.eqb_eq in Hg2_b;
        destruct (Hact_incl (Z.of_nat kn) ltac:(lia) Hg2_b) as [Hi1 Hi2];
        unfold SatModel.sat_clause in *;
        apply Exists_exists in Hsat2 as [w [Hw_in Hw_ev]];
        apply Exists_exists; exists w; split; try exact Hw_ev;
        [apply Hi2 | apply Hi1]; exact Hw_in. }
    tauto. }
  assert (Hinv' : KernelInv F_orig kd').
  { constructor; simpl;
      [exact (kinv_core F_orig kd0 Hinv) |
       exact (kinv_heur F_orig kd0 Hinv) |
       exact Hdb' | exact Hwwf' |
       exact (kinv_occ F_orig kd0 Hinv) |
       exact (kinv_ext F_orig kd0 Hinv) |].
    constructor; simpl.
    - exact (ksi_unsat F_orig kd0 (kinv_sem F_orig kd0 Hinv)).
    - intros Hnu.
      destruct (ksi_active F_orig kd0 (kinv_sem F_orig kd0 Hinv) Hnu) as [Hpre [Hdb_ent Hreas]].
      split.
      + exact (InprocessingModel.equiv_cnf_preserves_inv F_orig (F_irred_of kd0) (F_irred_of kd')
                 (stk_of_ext kd0.(kd_ext)) Hpre Hequiv_F).
      + split.
        * intros c2 Hc2 Hg2.
          destruct (Hact_incl c2 Hc2 Hg2) as [_ Hi2].
          intros V HV'.
          apply (proj2 (Hequiv_F V)) in HV'.
          exact (CdclModel.clause_incl_entails (F_irred_of kd0) (clause_of_db db0 c2)
                   (clause_of_db db' c2) Hi2 (Hdb_ent c2 Hc2 Hg2) V HV').
        * unfold ReasonInv; simpl.
          intros idx Hidx Hd_pos.
          pose proof (Hreas idx Hidx Hd_pos) as Hr0; cbv zeta in Hr0.
          destruct (0 <=? vreason_of_core (kd_core kd0) (SatModel.lit_var (z_nth (l_trail (kd_core kd0)) idx 0))) eqn:Hrc_b.
          -- destruct Hr0 as [Hrc_bnd [Hrc_g [Hin_r Hoth_r]]].
             destruct (Hact_incl _ Hrc_bnd Hrc_g) as [Hi1 Hi2].
             split; [exact Hrc_bnd | split; [exact Hrc_g | split; [apply Hi2; exact Hin_r |]]].
             intros q Hq_in Hq_ne. exact (Hoth_r q (Hi1 q Hq_in) Hq_ne).
          -- destruct Hr0 as [Hctrl | Hent0]; [left; exact Hctrl | right].
             intros V HV'. apply Hent0, (proj2 (Hequiv_F V)), HV'. }
  refine (conj Hinv' (conj Hother_cl (conj Hincl1 Hincl2))).
Qed.

(** Unit propagation (`assign_lit(l0, cid)`) preserves `KernelInv` and decreases
    `kernel_solver_fuel`: *)
Lemma kernel_unit_prop_preserves_inv
    (F_orig : SatModel.cnf) (kd0 : KernelData) (l0 cid : Z) (w' : WatchData) :
  KernelInv F_orig kd0 ->
  kd0.(kd_core).(kc_unsat) = false ->
  0 <= cid < kd0.(kd_db).(kdb_num_clauses) ->
  z_nth kd0.(kd_db).(l_cl_garb) cid 1 = 0 ->
  In l0 (clause_of_db kd0.(kd_db) cid) ->
  assign_of_core kd0.(kd_core) l0 = 0 ->
  (forall q : Z, In q (clause_of_db kd0.(kd_db) cid) -> q <> l0 ->
     assign_of_core kd0.(kd_core) q = -1) ->
  WatchWF kd0.(kd_core).(kc_max_var) kd0.(kd_db).(kdb_num_clauses) w' ->
  let c'  := core_assign_lit kd0.(kd_core) l0 cid in
  let kd' := {| kd_core  := c';
                kd_heur  := kd0.(kd_heur);
                kd_db    := kd0.(kd_db);
                kd_watch := w';
                kd_occ   := kd0.(kd_occ);
                kd_ext   := kd0.(kd_ext) |} in
  KernelInv F_orig kd' /\
  (kernel_solver_fuel kd' < kernel_solver_fuel kd0)%nat.
Proof.
  intros Hinv Hnu Hcid Hg0 Hl0_in Ha0 Hothers Hwwf' c' kd'.
  set (c0  := kd0.(kd_core)) in *.
  set (db0 := kd0.(kd_db)) in *.
  set (N   := c0.(kc_max_var)) in *.
  pose proof (kinv_core F_orig kd0 Hinv) as Hcwf0; fold c0 db0 in Hcwf0.
  pose proof (kinv_db   F_orig kd0 Hinv) as Hdb0;  fold c0 db0 N in Hdb0.
  destruct (dbwf_active _ _ _ Hdb0 cid Hcid Hg0) as [_ [_ [_ Hcl_v]]].
  rewrite List.Forall_forall in Hcl_v.
  destruct (Hcl_v l0 Hl0_in) as [Hvl0 Hel0].
  pose proof (core_assign_lit_wf _ c0 l0 cid Hcwf0 Hvl0 Hel0 Ha0 (or_intror Hcid)) as Hcwf'.
  destruct (ksi_active F_orig kd0 (kinv_sem F_orig kd0 Hinv) Hnu) as [Hpre0 [Hdb_ent0 Hreas0]].
  assert (Helim_eq : forall v : Z, elim_of_core c' v = elim_of_core c0 v)
    by (intros v; reflexivity).
  (* Equivalence of `F_irred_of kd0` and `F_irred_of kd'` (even at level 0!): *)
  assert (Hequiv_F : InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd')).
  { assert (Htr_c' : trail_list c' = trail_list c0 ++ [l0]).
    { pose proof (cwf_unassigned_room _ _ _ Hcwf0 Hvl0 Hel0 Ha0) as Hroom.
      pose proof (cwf_tsz_bnd _ _ Hcwf0). pose proof (cwf_len_trail _ _ Hcwf0).
      unfold trail_list, c'; simpl.
      replace (Z.to_nat (kc_trail_sz c0 + 1)) with (S (Z.to_nat (kc_trail_sz c0))) by lia.
      rewrite (take_S_lookup_Z (<[Z.to_nat (kc_trail_sz c0) := l0]> (l_trail c0))
                 (Z.to_nat (kc_trail_sz c0)) l0);
        [rewrite take_insert_ge_Z; [reflexivity | lia] | apply list_lookup_insert_eq; lia]. }
    assert (Hlvl_old : forall x, In x (trail_list c0) ->
      vlevel_of_core c' (SatModel.lit_var x) = vlevel_of_core c0 (SatModel.lit_var x)).
    { intros x Hx.
      unfold trail_list in Hx; apply In_iff_lookup in Hx as [idx Hidx].
      apply lookup_take_Some in Hidx as [Hidx_tr Hidx_lt].
      pose proof (cwf_tsz_bnd _ _ Hcwf0).
      destruct (cwf_trail_entries _ _ Hcwf0 (Z.of_nat idx) ltac:(lia))
        as [li [Hli [Hvli [_ [Hali _]]]]].
      rewrite !Nat2Z.id in Hli; rewrite Hidx_tr in Hli; inversion Hli; subst li.
      assert (Hvar_ne : SatModel.lit_var x <> SatModel.lit_var l0).
      { intros Heq. destruct (cwf_vals_sym _ _ Hcwf0 x Hvli) as [_ Hsy].
        destruct (cwf_vals_sym _ _ Hcwf0 l0 Hvl0) as [_ Hsy0].
        unfold SatModel.lit_var in Heq. destruct Hvli as [Hnzx _]; destruct Hvl0 as [Hnzl0 _].
        assert (Heq_pm : x = l0 \/ x = -l0) by lia; destruct Heq_pm as [-> | ->]; lia. }
      pose proof (CdclModel.valid_lit_n_var _ _ Hvli).
      pose proof (CdclModel.valid_lit_n_var _ _ Hvl0).
      pose proof (cwf_len_vlevel _ _ Hcwf0).
      unfold vlevel_of_core, c'; simpl; fold N.
      replace ((1 <=? SatModel.lit_var x) && (SatModel.lit_var x <=? N)) with true by lia.
      change (Z.abs l0) with (SatModel.lit_var l0).
      apply z_nth_insert_ne; lia. }
    assert (Hlvl_l0 : vlevel_of_core c' (SatModel.lit_var l0) = c0.(kc_level)).
    { pose proof (CdclModel.valid_lit_n_var _ _ Hvl0).
      pose proof (cwf_len_vlevel _ _ Hcwf0).
      unfold vlevel_of_core, c'; simpl; fold N.
      replace ((1 <=? SatModel.lit_var l0) && (SatModel.lit_var l0 <=? N)) with true by lia.
      change (Z.abs l0) with (SatModel.lit_var l0).
      apply z_nth_insert_eq; lia. }
    destruct (Z.eq_dec c0.(kc_level) 0) as [Hlvl0 | Hlvl_pos].
    - (* Level 0: `level0_trail_lits c' = level0_trail_lits c0 ++ [l0]`, and `F_irred_of kd0` entails `[l0]`! *)
      assert (Hl0_u : level0_trail_lits c' = level0_trail_lits c0 ++ [l0]).
      { unfold level0_trail_lits. rewrite Htr_c' filter_app; cbn [List.filter].
        rewrite Hlvl_l0 Hlvl0 Z.eqb_refl.
        f_equal. apply filter_ext_in; intros x Hx. rewrite (Hlvl_old x Hx); reflexivity. }
      assert (Hent_l0 : SatModel.entails (F_irred_of kd0) [l0]).
      { intros V HV.
        pose proof (Hdb_ent0 cid Hcid Hg0 V HV) as Hsat_c.
        unfold SatModel.sat_clause in Hsat_c.
        apply Exists_exists in Hsat_c as [q [Hq_in Hq_ev]].
        destruct (Z.eq_dec q l0) as [-> | Hq_ne]; [constructor 1; exact Hq_ev|].
        exfalso.
        pose proof (Hothers q Hq_in Hq_ne) as Hq_m1.
        pose proof (proj1 (Hcl_v q Hq_in)) as Hvq.
        assert (Hq_lvl0 : vlevel_of_core c0 (SatModel.lit_var q) = 0).
        { pose proof (CdclModel.valid_lit_n_var _ _ Hvq) as Hvq_var.
          assert (Hq_vnz : assign_of_core c0 (SatModel.lit_var q) <> 0).
          { destruct (cwf_vals_sym _ _ Hcwf0 q Hvq) as [_ Hsy].
            unfold SatModel.lit_var; destruct Hvq as [Hnz _].
            destruct (Z_lt_ge_dec 0 q);
              [replace (Z.abs q) with q by lia; lia | replace (Z.abs q) with (-q) by lia; lia]. }
          destruct (cwf_assigned_on_trail _ _ Hcwf0 _ Hvq_var Hq_vnz) as [_ [Hvt_q Htr_q]].
          destruct (cwf_trail_entries _ _ Hcwf0 _ Hvt_q) as [lq [Hlq [_ [_ [_ [_ Hlvl_lq]]]]]].
          rewrite Htr_q in Hlq; inversion Hlq; subst lq.
          destruct (Z.eqb (assign_of_core c0 (SatModel.lit_var q)) 1);
            replace (SatModel.lit_var (- SatModel.lit_var q)) with (SatModel.lit_var q) in * by (unfold SatModel.lit_var; lia);
            replace (SatModel.lit_var (SatModel.lit_var q)) with (SatModel.lit_var q) in * by (unfold SatModel.lit_var; lia);
            lia. }
        pose proof (level0_falsified_entails_neg F_orig kd0 q Hinv Hnu Hvq Hq_m1 Hq_lvl0 V HV) as Hnq.
        inversion Hnq as [? ? Hev_nq | ? ? Hnil]; subst; [|inversion Hnil].
        destruct Hvq as [Hq_nz _].
        pose proof (SatModel.eval_lit_neg V q Hq_nz) as Hneg.
        unfold SatModel.lit_neg in Hneg; rewrite Hq_ev in Hneg; simpl in Hneg; congruence. }
      intros V. unfold F_irred_of, level0_unit_clauses, SatModel.sat_cnf; simpl.
      rewrite Hl0_u map_app !Forall_app.
      split.
      + intros [Hu Hirr].
        pose proof (Hent_l0 V (proj2 (Forall_app _ _ _) (conj Hu Hirr))) as Hsat_l0.
        split; [|exact Hirr]. split; [exact Hu | constructor; [exact Hsat_l0 | constructor]].
      + intros [[Hu _] Hirr]. refine (conj Hu Hirr).
    - (* Level > 0: `level0_trail_lits c' = level0_trail_lits c0` -> `F_irred_of kd' = F_irred_of kd0`! *)
      assert (Hl0_u : level0_trail_lits c' = level0_trail_lits c0).
      { unfold level0_trail_lits. rewrite Htr_c' filter_app; cbn [List.filter].
        rewrite Hlvl_l0.
        replace (kc_level c0 =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hlvl_pos).
        rewrite app_nil_r. apply filter_ext_in; intros x Hx; rewrite (Hlvl_old x Hx); reflexivity. }
      unfold F_irred_of, level0_unit_clauses; simpl. rewrite Hl0_u.
      apply InprocessingModel.equiv_cnf_refl. }
  split.
  - constructor; simpl;
      [exact Hcwf' | exact (kinv_heur F_orig kd0 Hinv) | exact Hdb0 | exact Hwwf' |
       exact (kinv_occ F_orig kd0 Hinv) | exact (kinv_ext F_orig kd0 Hinv) |].
    constructor; simpl.
    + exact (ksi_unsat F_orig kd0 (kinv_sem F_orig kd0 Hinv)).
    + intros _.
      split.
      * exact (InprocessingModel.equiv_cnf_preserves_inv F_orig (F_irred_of kd0) (F_irred_of kd')
                 (stk_of_ext kd0.(kd_ext)) Hpre0 Hequiv_F).
      * split.
        -- intros c2 Hc2 Hg2 V HV'.
           apply (Hdb_ent0 c2 Hc2 Hg2 V), (proj2 (Hequiv_F V)), HV'.
        -- unfold ReasonInv; simpl.
           intros idx Hidx Hd_pos.
           pose proof (cwf_unassigned_room _ _ _ Hcwf0 Hvl0 Hel0 Ha0) as Hroom.
           pose proof (cwf_tsz_bnd _ _ Hcwf0).
           pose proof (cwf_len_trail _ _ Hcwf0).
           pose proof (cwf_len_vlevel _ _ Hcwf0).
           pose proof (cwf_len_vtrail _ _ Hcwf0).
           pose proof (cwf_len_vreason _ _ Hcwf0).
           pose proof (CdclModel.valid_lit_n_var _ _ Hvl0) as Hvar_l0.
           destruct (Z.eq_dec idx c0.(kc_trail_sz)) as [-> | Hidx_old].
           ++ (* Newly propagated literal `l0` at `idx = c0.(kc_trail_sz)`: *)
              unfold c' in Hd_pos |- *; cbn [l_trail] in Hd_pos |- *.
              rewrite !z_nth_insert_eq in Hd_pos *; [|lia..].
              unfold vlevel_of_core, c' in Hd_pos; simpl in Hd_pos; fold N in Hd_pos.
              replace ((1 <=? SatModel.lit_var l0) && (SatModel.lit_var l0 <=? N)) with true in Hd_pos by lia.
              change (Z.abs l0) with (SatModel.lit_var l0) in Hd_pos.
              rewrite z_nth_insert_eq in Hd_pos; [|lia].
              unfold vreason_of_core, c'; simpl.
              change (Z.abs l0) with (SatModel.lit_var l0).
              rewrite z_nth_insert_eq; [|lia].
              replace (0 <? kc_level c0) with true by lia.
              replace (0 <=? cid) with true by lia.
              split; [exact Hcid | split; [exact Hg0 | split; [exact Hl0_in |]]].
              intros q Hq_in Hq_ne.
              pose proof (Hothers q Hq_in Hq_ne) as Hq_m1.
              pose proof (proj1 (Hcl_v q Hq_in)) as Hvq.
              pose proof (CdclModel.valid_lit_n_var _ _ Hvq) as Hvar_q.
              assert (Hvar_ne : SatModel.lit_var q <> SatModel.lit_var l0).
              { intros Heq. destruct (cwf_vals_sym _ _ Hcwf0 q Hvq) as [_ Hsyq].
                destruct (cwf_vals_sym _ _ Hcwf0 l0 Hvl0) as [_ Hsyl0].
                unfold SatModel.lit_var in Heq. destruct Hvq as [Hnzq _]; destruct Hvl0 as [Hnzl0 _].
                assert (Heq_pm : q = l0 \/ q = -l0) by lia; destruct Heq_pm as [-> | ->]; lia. }
              rewrite (assign_of_core_update c0 l0 cid q (proj1 (cwf_vars_bnd _ _ Hcwf0)) (cwf_len_vals _ _ Hcwf0) Hvl0 Hvq).
              destruct (Z.eqb_spec q l0); [congruence|].
              destruct (Z.eqb_spec q (-l0)) as [-> | _]; [unfold SatModel.lit_var in Hvar_ne; lia|].
              split; [exact Hq_m1|].
              unfold vtrail_of_core, c'; simpl; change (Z.abs l0) with (SatModel.lit_var l0).
              rewrite z_nth_insert_ne; [|lia..].
              assert (Hq_vnz : assign_of_core c0 (SatModel.lit_var q) <> 0).
              { destruct (cwf_vals_sym _ _ Hcwf0 q Hvq) as [_ Hsyq].
                unfold SatModel.lit_var; destruct Hvq as [Hnzq _].
                destruct (Z_lt_ge_dec 0 q);
                  [replace (Z.abs q) with q by lia; lia | replace (Z.abs q) with (-q) by lia; lia]. }
              destruct (cwf_assigned_on_trail _ _ Hcwf0 _ Hvar_q Hq_vnz) as [_ [Hvt_q _]].
              exact (proj2 Hvt_q).
           ++ (* Existing trail index `0 <= idx < c0.(kc_trail_sz)`: *)
              assert (Hidx0 : 0 <= idx < c0.(kc_trail_sz)) by lia.
              destruct (cwf_trail_entries _ _ Hcwf0 idx Hidx0)
                as [li [Hli [Hvli [_ [Hali [Hvti Hlvli]]]]]].
              assert (Hz0 : z_nth c0.(l_trail) idx 0 = li) by (apply z_nth_lookup; [lia | exact Hli]).
              assert (Hz' : z_nth c'.(l_trail) idx 0 = li).
              { unfold c'; simpl; rewrite z_nth_insert_ne; [exact Hz0 | lia..]. }
              pose proof (CdclModel.valid_lit_n_var _ _ Hvli) as Hvar_li.
              assert (Hvar_ne : SatModel.lit_var li <> SatModel.lit_var l0).
              { intros Heq. destruct (cwf_vals_sym _ _ Hcwf0 li Hvli) as [_ Hsyli].
                destruct (cwf_vals_sym _ _ Hcwf0 l0 Hvl0) as [_ Hsyl0].
                unfold SatModel.lit_var in Heq. destruct Hvli; destruct Hvl0.
                assert (Heq_pm : li = l0 \/ li = -l0) by lia; destruct Heq_pm as [-> | ->]; lia. }
              assert (Hlvl_li : vlevel_of_core c' (SatModel.lit_var li) = vlevel_of_core c0 (SatModel.lit_var li)).
              { unfold vlevel_of_core, c'; simpl; fold N.
                replace ((1 <=? SatModel.lit_var li) && (SatModel.lit_var li <=? N)) with true by lia.
                change (Z.abs l0) with (SatModel.lit_var l0).
                apply z_nth_insert_ne; lia. }
              assert (Hvr_li : vreason_of_core c' (SatModel.lit_var li) = vreason_of_core c0 (SatModel.lit_var li)).
              { unfold vreason_of_core, c'; simpl.
                change (Z.abs l0) with (SatModel.lit_var l0).
                apply z_nth_insert_ne; lia. }
              rewrite !Hz' !Hlvl_li in Hd_pos *.
              rewrite Hvr_li.
              pose proof (Hreas0 idx Hidx0 ltac:(rewrite Hz0; exact Hd_pos)) as Hr0.
              cbv zeta in Hr0; fold c0 db0 in Hr0; rewrite Hz0 in Hr0.
              destruct (0 <=? vreason_of_core c0 (SatModel.lit_var li)) eqn:Hrc_b.
              ** destruct Hr0 as [Hrc_bnd [Hrc_g [Hin_r Hoth_r]]].
                 split; [exact Hrc_bnd | split; [exact Hrc_g | split; [exact Hin_r |]]].
                 intros q Hq_in Hq_ne.
                 destruct (Hoth_r q Hq_in Hq_ne) as [Hq_m1 Hq_vt].
                 destruct (dbwf_active _ _ _ Hdb0 _ Hrc_bnd Hrc_g) as [_ [_ [_ Hrc_v]]].
                 rewrite List.Forall_forall in Hrc_v.
                 pose proof (proj1 (Hrc_v q Hq_in)) as Hvq.
                 pose proof (CdclModel.valid_lit_n_var _ _ Hvq) as Hvar_q.
                 assert (Hvar_ql0 : SatModel.lit_var q <> SatModel.lit_var l0).
                 { intros Heq. destruct (cwf_vals_sym _ _ Hcwf0 q Hvq); destruct (cwf_vals_sym _ _ Hcwf0 l0 Hvl0).
                   unfold SatModel.lit_var in Heq; destruct Hvq; destruct Hvl0.
                   assert (Heq_pm : q = l0 \/ q = -l0) by lia; destruct Heq_pm as [-> | ->]; lia. }
                 rewrite (assign_of_core_update c0 l0 cid q (proj1 (cwf_vars_bnd _ _ Hcwf0)) (cwf_len_vals _ _ Hcwf0) Hvl0 Hvq).
                 destruct (Z.eqb_spec q l0); [unfold SatModel.lit_var in Hvar_ql0; subst; lia|].
                 destruct (Z.eqb_spec q (-l0)); [unfold SatModel.lit_var in Hvar_ql0; subst; lia|].
                 split; [exact Hq_m1|].
                 unfold vtrail_of_core, c'; simpl.
                 change (Z.abs l0) with (SatModel.lit_var l0).
                 rewrite z_nth_insert_ne; [exact Hq_vt | lia..].
              ** destruct Hr0 as [Hctrl | Hent0].
                 --- left; exact Hctrl.
                 --- right.
                     assert (Hneg_eq :
                       neg_decisions_up_to c' (vlevel_of_core c0 (SatModel.lit_var li)) =
                       neg_decisions_up_to c0 (vlevel_of_core c0 (SatModel.lit_var li))).
                     { unfold neg_decisions_up_to, control_of_core, c'; simpl.
                       apply map_ext_in; intros dl Hdl; apply in_seq in Hdl.
                       destruct (cwf_control_levels _ _ Hcwf0 (Z.of_nat dl) ltac:(lia)) as [Hcd_b _].
                       unfold control_of_core in Hcd_b.
                       rewrite z_nth_insert_ne; [reflexivity | lia..]. }
                     rewrite Hneg_eq. intros V HV'.
                     apply Hent0, (proj2 (Hequiv_F V)), HV'.
  - (* Strict decrease of `kernel_solver_fuel`: *)
    pose proof (level_counts_of_assign_lit _ c0 l0 cid Hcwf0 Hvl0 Hel0 Ha0) as Hcnt.
    cbv zeta in Hcnt; destruct Hcnt as [Hcnt_d0 Hcnt_ne]; fold c' in Hcnt_d0, Hcnt_ne.
    unfold kernel_solver_fuel; cbn [kd_core kd_heur]; fold c0 c'.
    change (kc_max_var c') with N; change (kc_max_var c0) with N.
    apply (TerminationModel.solver_fuel_cdcl_lt (Z.to_nat N) (Z.to_nat kd0.(kd_heur).(kh_restarts_rem))
             (Z.to_nat c0.(kc_level))).
    + pose proof (cwf_lvl_bnd _ _ Hcwf0); pose proof (cwf_vars_bnd _ _ Hcwf0); lia.
    + exact (level_counts_of_bound _ c' (Z.to_nat c0.(kc_level)) Hcwf').
    + rewrite Hcnt_d0; lia.
    + intros d Hd_lt. apply Hcnt_ne; lia.
Qed.

(** Decision step (`decide()` returning `dlit <> 0`) preserves `KernelInv` and
    strictly decreases `kernel_solver_fuel`: *)
Lemma kernel_decide_preserves_inv
    (F_orig : SatModel.cnf) (kd0 : KernelData) (dlit : Z) :
  KernelInv F_orig kd0 ->
  kd0.(kd_core).(kc_unsat) = false ->
  CdclModel.valid_lit_n kd0.(kd_core).(kc_max_var) dlit ->
  elim_of_core kd0.(kd_core) (SatModel.lit_var dlit) = false ->
  assign_of_core kd0.(kd_core) dlit = 0 ->
  let c'  := core_assign_lit (core_bump_level kd0.(kd_core)) dlit (-1) in
  let kd' := {| kd_core  := c';
                kd_heur  := kd0.(kd_heur);
                kd_db    := kd0.(kd_db);
                kd_watch := kd0.(kd_watch);
                kd_occ   := kd0.(kd_occ);
                kd_ext   := kd0.(kd_ext) |} in
  KernelInv F_orig kd' /\
  (kernel_solver_fuel kd' < kernel_solver_fuel kd0)%nat.
Proof.
  intros Hinv Hnu Hvlit Helim Ha0 c' kd'.
  set (c0  := kd0.(kd_core)) in *.
  set (db0 := kd0.(kd_db)) in *.
  set (N   := c0.(kc_max_var)) in *.
  pose proof (kinv_core F_orig kd0 Hinv) as Hcwf0; fold c0 db0 in Hcwf0.
  pose proof (kinv_db   F_orig kd0 Hinv) as Hdb0;  fold c0 db0 N in Hdb0.
  pose proof (core_decision_wf _ c0 dlit Hcwf0 Hvlit Helim Ha0) as Hcwf'; fold c' in Hcwf'.
  pose proof (cwf_unassigned_room _ _ _ Hcwf0 Hvlit Helim Ha0) as Hroom.
  pose proof (cwf_level_le_trail_sz _ _ Hcwf0) as Hlvl_tsz.
  pose proof (cwf_vars_bnd _ _ Hcwf0) as HN.
  pose proof (cwf_lvl_bnd _ _ Hcwf0) as Hlb.
  pose proof (cwf_tsz_bnd _ _ Hcwf0) as Htb.
  pose proof (cwf_len_trail _ _ Hcwf0) as Hlen_tr.
  pose proof (cwf_len_vlevel _ _ Hcwf0) as Hlen_vl.
  pose proof (cwf_len_vtrail _ _ Hcwf0) as Hlen_vt.
  pose proof (cwf_len_vreason _ _ Hcwf0) as Hlen_vr.
  pose proof (cwf_len_control _ _ Hcwf0) as Hlen_ct.
  pose proof (CdclModel.valid_lit_n_var _ _ Hvlit) as Hvar_d.
  assert (HF_eq : F_irred_of kd' = F_irred_of kd0).
  { assert (Htr_c' : trail_list c' = trail_list c0 ++ [dlit]).
    { unfold trail_list, c'; simpl.
      replace (Z.to_nat (kc_trail_sz c0 + 1)) with (S (Z.to_nat (kc_trail_sz c0))) by lia.
      rewrite (take_S_lookup_Z (<[Z.to_nat (kc_trail_sz c0) := dlit]> (l_trail c0))
                 (Z.to_nat (kc_trail_sz c0)) dlit);
        [rewrite take_insert_ge_Z; [reflexivity | lia] | apply list_lookup_insert_eq; lia]. }
    assert (Hlvl0_eq : level0_trail_lits c' = level0_trail_lits c0).
    { unfold level0_trail_lits. rewrite Htr_c' filter_app; cbn [List.filter].
      assert (Hlvl_d : vlevel_of_core c' (SatModel.lit_var dlit) = c0.(kc_level) + 1).
      { unfold vlevel_of_core, c'; simpl; fold N.
        replace ((1 <=? SatModel.lit_var dlit) && (SatModel.lit_var dlit <=? N)) with true by lia.
        change (Z.abs dlit) with (SatModel.lit_var dlit).
        apply z_nth_insert_eq; lia. }
      rewrite Hlvl_d.
      replace (kc_level c0 + 1 =? 0) with false by lia.
      rewrite app_nil_r. apply filter_ext_in; intros x Hx.
      unfold trail_list in Hx; apply In_iff_lookup in Hx as [idx Hidx].
      apply lookup_take_Some in Hidx as [Hidx_tr Hidx_lt].
      destruct (cwf_trail_entries _ _ Hcwf0 (Z.of_nat idx) ltac:(lia))
        as [li [Hli [Hvli [_ [Hali _]]]]].
      rewrite !Nat2Z.id in Hli; rewrite Hidx_tr in Hli; inversion Hli; subst li.
      assert (Hvar_ne : SatModel.lit_var x <> SatModel.lit_var dlit).
      { intros Heq. destruct (cwf_vals_sym _ _ Hcwf0 x Hvli); destruct (cwf_vals_sym _ _ Hcwf0 dlit Hvlit).
        unfold SatModel.lit_var in Heq; destruct Hvli; destruct Hvlit.
        assert (Heq_pm : x = dlit \/ x = -dlit) by lia; destruct Heq_pm as [-> | ->]; lia. }
      pose proof (CdclModel.valid_lit_n_var _ _ Hvli).
      unfold vlevel_of_core, c'; simpl; fold N.
      replace ((1 <=? SatModel.lit_var x) && (SatModel.lit_var x <=? N)) with true by lia.
      change (Z.abs dlit) with (SatModel.lit_var dlit).
      rewrite z_nth_insert_ne; [reflexivity | lia..]. }
    unfold F_irred_of, level0_unit_clauses; simpl; rewrite Hlvl0_eq; reflexivity. }
  split.
  - constructor; simpl;
      [exact Hcwf' | exact (kinv_heur F_orig kd0 Hinv) | exact Hdb0 |
       exact (kinv_watch F_orig kd0 Hinv) | exact (kinv_occ F_orig kd0 Hinv) |
       exact (kinv_ext F_orig kd0 Hinv) |].
    constructor; simpl.
    + exact (ksi_unsat F_orig kd0 (kinv_sem F_orig kd0 Hinv)).
    + intros _.
      destruct (ksi_active F_orig kd0 (kinv_sem F_orig kd0 Hinv) Hnu) as [Hpre0 [Hdb_ent0 Hreas0]].
      unfold F_irred_of in *; simpl in *.
      rewrite HF_eq.
      split; [exact Hpre0 | split; [exact Hdb_ent0 |]].
      unfold ReasonInv; simpl.
      intros idx Hidx Hd_pos.
      destruct (Z.eq_dec idx c0.(kc_trail_sz)) as [-> | Hidx_old].
      * (* New decision literal at `idx = c0.(kc_trail_sz)`: *)
        unfold c'; cbn [l_trail].
        rewrite z_nth_insert_eq; [|lia].
        unfold vreason_of_core, c'; simpl.
        change (Z.abs dlit) with (SatModel.lit_var dlit).
        rewrite z_nth_insert_eq; [|lia].
        replace (0 <? kc_level c0 + 1) with true by lia.
        replace (0 <=? -1) with false by reflexivity.
        left.
        unfold vlevel_of_core, control_of_core; simpl; fold N.
        replace ((1 <=? SatModel.lit_var dlit) && (SatModel.lit_var dlit <=? N)) with true by lia.
        change (Z.abs dlit) with (SatModel.lit_var dlit).
        rewrite !z_nth_insert_eq; [reflexivity | lia..].
      * (* Existing trail index `0 <= idx < c0.(kc_trail_sz)`: *)
        assert (Hidx0 : 0 <= idx < c0.(kc_trail_sz)) by lia.
        destruct (cwf_trail_entries _ _ Hcwf0 idx Hidx0)
          as [li [Hli [Hvli [_ [Hali [_ Hlvli]]]]]].
        assert (Hz0 : z_nth c0.(l_trail) idx 0 = li) by (apply z_nth_lookup; [lia | exact Hli]).
        assert (Hz' : z_nth c'.(l_trail) idx 0 = li)
          by (unfold c'; simpl; rewrite z_nth_insert_ne; [exact Hz0 | lia..]).
        pose proof (CdclModel.valid_lit_n_var _ _ Hvli) as Hvar_li.
        assert (Hvar_ne : SatModel.lit_var li <> SatModel.lit_var dlit).
        { intros Heq. destruct (cwf_vals_sym _ _ Hcwf0 li Hvli); destruct (cwf_vals_sym _ _ Hcwf0 dlit Hvlit).
          unfold SatModel.lit_var in Heq; destruct Hvli; destruct Hvlit.
          assert (Heq_pm : li = dlit \/ li = -dlit) by lia; destruct Heq_pm as [-> | ->]; lia. }
        assert (Hlvl_li : vlevel_of_core c' (SatModel.lit_var li) = vlevel_of_core c0 (SatModel.lit_var li)).
        { unfold vlevel_of_core, c'; simpl; fold N.
          replace ((1 <=? SatModel.lit_var li) && (SatModel.lit_var li <=? N)) with true by lia.
          change (Z.abs dlit) with (SatModel.lit_var dlit).
          apply z_nth_insert_ne; lia. }
        assert (Hvr_li : vreason_of_core c' (SatModel.lit_var li) = vreason_of_core c0 (SatModel.lit_var li)).
        { unfold vreason_of_core, c'; simpl.
          change (Z.abs dlit) with (SatModel.lit_var dlit).
          apply z_nth_insert_ne; lia. }
        rewrite !Hz' !Hlvl_li in Hd_pos *.
        rewrite Hvr_li.
        pose proof (Hreas0 idx Hidx0 ltac:(rewrite Hz0; exact Hd_pos)) as Hr0.
        cbv zeta in Hr0; fold c0 db0 in Hr0; rewrite Hz0 in Hr0.
        destruct (0 <=? vreason_of_core c0 (SatModel.lit_var li)) eqn:Hrc_b.
        -- destruct Hr0 as [Hrc_bnd [Hrc_g [Hin_r Hoth_r]]].
           split; [exact Hrc_bnd | split; [exact Hrc_g | split; [exact Hin_r |]]].
           intros q Hq_in Hq_ne.
           destruct (Hoth_r q Hq_in Hq_ne) as [Hq_m1 Hq_vt].
           destruct (dbwf_active _ _ _ Hdb0 _ Hrc_bnd Hrc_g) as [_ [_ [_ Hrc_v]]].
           rewrite List.Forall_forall in Hrc_v.
           pose proof (proj1 (Hrc_v q Hq_in)) as Hvq.
           pose proof (CdclModel.valid_lit_n_var _ _ Hvq) as Hvar_q.
           assert (Hvar_qd : SatModel.lit_var q <> SatModel.lit_var dlit).
           { intros Heq. destruct (cwf_vals_sym _ _ Hcwf0 q Hvq); destruct (cwf_vals_sym _ _ Hcwf0 dlit Hvlit).
             unfold SatModel.lit_var in Heq; destruct Hvq; destruct Hvlit.
             assert (Heq_pm : q = dlit \/ q = -dlit) by lia; destruct Heq_pm as [-> | ->]; lia. }
           rewrite (assign_of_core_update (core_bump_level c0) dlit (-1) q (proj1 HN) (cwf_len_vals _ _ Hcwf0) Hvlit Hvq).
           change (assign_of_core (core_bump_level c0) q) with (assign_of_core c0 q).
           destruct (Z.eqb_spec q dlit); [unfold SatModel.lit_var in Hvar_qd; subst; lia|].
           destruct (Z.eqb_spec q (-dlit)); [unfold SatModel.lit_var in Hvar_qd; subst; lia|].
           split; [exact Hq_m1|].
           unfold vtrail_of_core, c'; simpl.
           change (Z.abs dlit) with (SatModel.lit_var dlit).
           rewrite z_nth_insert_ne; [exact Hq_vt | lia..].
        -- destruct Hr0 as [Hctrl | Hent0].
           ++ left. unfold control_of_core, c'; simpl.
              rewrite z_nth_insert_ne; [exact Hctrl | lia..].
           ++ right.
              unfold F_irred_of in *; simpl in *.
              rewrite HF_eq.
              assert (Hneg_eq :
                neg_decisions_up_to c' (vlevel_of_core c0 (SatModel.lit_var li)) =
                neg_decisions_up_to c0 (vlevel_of_core c0 (SatModel.lit_var li))).
              { unfold neg_decisions_up_to, control_of_core, c'; simpl.
                apply map_ext_in; intros dl Hdl; apply in_seq in Hdl.
                rewrite (z_nth_insert_ne c0.(l_control)); [|lia..].
                destruct (cwf_control_levels _ _ Hcwf0 (Z.of_nat dl) ltac:(lia)) as [Hcd_b _].
                unfold control_of_core in Hcd_b.
                rewrite z_nth_insert_ne; [reflexivity | lia..]. }
              rewrite Hneg_eq. exact Hent0.
  - (* Strict decrease of `kernel_solver_fuel`: *)
    pose proof (level_counts_of_decision _ c0 dlit Hcwf0 Hvlit Helim Ha0) as Hrk_lt.
    cbv zeta in Hrk_lt; fold c' in Hrk_lt.
    unfold kernel_solver_fuel, TerminationModel.solver_fuel; cbn [kd_core kd_heur]; fold c0 c'.
    change (kc_max_var c') with (kc_max_var c0) in *.
    apply Nat.add_lt_mono_l. exact Hrk_lt.
Qed.

(** When every non-eliminated variable `1..N` is assigned, `trail_sz + eliminated_vars = max_var`: *)
Lemma all_active_assigned_implies_sum_eq (num_clauses : Z) (c : CoreData) :
  CoreWF num_clauses c ->
  (forall v : Z, 1 <= v <= c.(kc_max_var) ->
     elim_of_core c v = false -> assign_of_core c v <> 0) ->
  c.(kc_trail_sz) + c.(kc_eliminated_vars) = c.(kc_max_var).
Proof.
  intros Hwf Hall.
  set (N := Z.to_nat c.(kc_max_var)).
  set (t_vars := List.map (fun i => Z.to_nat (SatModel.lit_var (z_nth c.(l_trail) (Z.of_nat i) 0)))
                          (seq 0 (Z.to_nat c.(kc_trail_sz)))).
  set (e_vars := List.filter (fun vn => elim_of_core c (Z.of_nat vn)) (seq 1 N)).
  assert (Hincl : incl (seq 1 N) (t_vars ++ e_vars)).
  { intros vn Hvn. apply in_seq in Hvn.
    destruct (elim_of_core c (Z.of_nat vn)) eqn:Hel.
    - apply in_or_app; right. unfold e_vars; apply filter_In; refine (conj (proj2 (in_seq _ _ _) Hvn) Hel).
    - apply in_or_app; left.
      pose proof (cwf_vars_bnd _ _ Hwf).
      assert (Hv_bnd : 1 <= Z.of_nat vn <= c.(kc_max_var)) by (unfold N in Hvn; lia).
      pose proof (Hall (Z.of_nat vn) Hv_bnd Hel) as Hanz.
      destruct (cwf_assigned_on_trail _ _ Hwf _ Hv_bnd Hanz) as [_ [Hvt Htr]].
      unfold t_vars; apply in_map_iff.
      exists (Z.to_nat (vtrail_of_core c (Z.of_nat vn))).
      split.
      + replace (Z.of_nat (Z.to_nat (vtrail_of_core c (Z.of_nat vn))))
          with (vtrail_of_core c (Z.of_nat vn)) by lia.
        rewrite (z_nth_lookup _ _ 0 _ (proj1 Hvt) Htr).
        unfold SatModel.lit_var.
        destruct (Z.eqb (assign_of_core c (Z.of_nat vn)) 1); lia.
      + apply in_seq; lia. }
  pose proof (NoDup_incl_length (seq_NoDup N 1) Hincl) as Hlen.
  rewrite length_seq length_app in Hlen.
  unfold t_vars in Hlen; rewrite length_map length_seq in Hlen.
  pose proof (cwf_elim_count _ _ Hwf) as Hec; fold N e_vars in Hec.
  pose proof (cwf_tsz_bnd _ _ Hwf).
  pose proof (cwf_elim_bnd _ _ Hwf).
  pose proof (cwf_vars_bnd _ _ Hwf).
  pose proof (cwf_sum_bnd _ _ Hwf).
  unfold N in Hlen. lia.
Qed.


(** Active reason-clause lookup when `vreason_of_core c v >= 0`: *)
Lemma kernel_reason_active_of_nonneg (F_orig : SatModel.cnf) (kd : KernelData) (v : Z) :
  KernelInv F_orig kd ->
  kd.(kd_core).(kc_unsat) = false ->
  1 <= v <= kd.(kd_core).(kc_max_var) ->
  0 <= vreason_of_core kd.(kd_core) v ->
  let rcid := vreason_of_core kd.(kd_core) v in
  0 <= rcid < kd.(kd_db).(kdb_num_clauses) /\
  z_nth kd.(kd_db).(l_cl_garb) rcid 1 = 0 /\
  assign_of_core kd.(kd_core) v <> 0 /\
  0 < vlevel_of_core kd.(kd_core) v.
Proof.
  intros Hinv Hnu Hv Hrc_ge rcid.
  set (c := kd.(kd_core)) in *.
  pose proof (kinv_core F_orig kd Hinv) as Hcwf; fold c in Hcwf.
  destruct (ksi_active F_orig kd (kinv_sem F_orig kd Hinv) Hnu) as [_ [_ Hreas]].
  assert (Hanz : assign_of_core c v <> 0).
  { intros Ha0. pose proof (cwf_unassigned_reason _ _ Hcwf v Hv (or_introl Ha0)). lia. }
  assert (Hlvl_nz : vlevel_of_core c v <> 0).
  { intros Hl0. pose proof (cwf_unassigned_reason _ _ Hcwf v Hv (or_intror Hl0)). lia. }
  destruct (cwf_assigned_on_trail _ _ Hcwf v Hv Hanz) as [_ [Hvt Htr]].
  set (idx := vtrail_of_core c v) in *.
  destruct (cwf_trail_entries _ _ Hcwf idx Hvt) as [li [Hli [_ [_ [_ [_ Hlvli]]]]]].
  assert (Hli_eq : li = if assign_of_core c v =? 1 then v else -v) by congruence.
  assert (Hv_li : SatModel.lit_var li = v)
    by (rewrite Hli_eq; destruct (assign_of_core c v =? 1); unfold SatModel.lit_var; lia).
  rewrite Hv_li in Hlvli.
  assert (Hd_pos : 0 < vlevel_of_core c v) by lia.
  assert (Hz_tr : z_nth c.(l_trail) idx 0 = li) by (apply z_nth_lookup; [lia | exact Hli]).
  pose proof (Hreas idx Hvt) as Hr.
  cbv zeta in Hr; fold c in Hr. rewrite Hz_tr Hv_li in Hr.
  specialize (Hr Hd_pos). fold rcid in Hr.
  replace (0 <=? rcid) with true in Hr by lia.
  destruct Hr as [Hbnd [Hgarb _]].
  refine (conj Hbnd (conj Hgarb (conj Hanz Hd_pos))).
Qed.


Lemma falsified_clause_neg_decisions_entail
    (F_orig : SatModel.cnf) (kd : KernelData) (uip_lit : Z) (L : list Z) :
  KernelInv F_orig kd ->
  kd.(kd_core).(kc_unsat) = false ->
  List.Forall (fun q => CdclModel.valid_lit_n kd.(kd_core).(kc_max_var) q /\
                        assign_of_core kd.(kd_core) q = -1 /\
                        vlevel_of_core kd.(kd_core) (SatModel.lit_var q) <= kd.(kd_core).(kc_level)) L ->
  SatModel.entails (F_irred_of kd) (uip_lit :: L) ->
  SatModel.entails (F_irred_of kd) (uip_lit :: neg_decisions_up_to kd.(kd_core) kd.(kd_core).(kc_level)).
Proof.
  intros Hinv Hnu Hall Hent V HV.
  set (c := kd.(kd_core)) in *.
  pose proof (kinv_core F_orig kd Hinv) as Hcwf; fold c in Hcwf.
  destruct (InprocessingModel.eval_clause_b V (uip_lit :: neg_decisions_up_to c c.(kc_level))) eqn:Hev.
  - exact (proj1 (InprocessingModel.eval_clause_b_spec V _) Hev).
  - exfalso.
    pose proof (proj1 (InprocessingModel.eval_clause_b_false_iff V _) Hev) as Hall_f.
    pose proof (Hent V HV) as Hsat.
    unfold SatModel.sat_clause in Hsat.
    apply Exists_exists in Hsat as [q [Hq_in Hq_ev]].
    destruct Hq_in as [<- | Hq_L];
      [rewrite (Hall_f uip_lit (or_introl eq_refl)) in Hq_ev; discriminate |].
    rewrite List.Forall_forall in Hall.
    destruct (Hall q Hq_L) as [Hvq [Haq Hlvl_q]].
    pose proof (CdclModel.valid_lit_n_var _ _ Hvq) as Hvar_q.
    assert (Hq_vnz : assign_of_core c (SatModel.lit_var q) <> 0).
    { destruct (cwf_vals_sym _ _ Hcwf q Hvq) as [_ Hsy].
      unfold SatModel.lit_var; destruct Hvq as [Hnz _].
      destruct (Z_lt_ge_dec 0 q);
        [replace (Z.abs q) with q by lia; lia | replace (Z.abs q) with (-q) by lia; lia]. }
    destruct (cwf_assigned_on_trail _ _ Hcwf _ Hvar_q Hq_vnz) as [_ [Hvt_q Htr_q]].
    set (iq := vtrail_of_core c (SatModel.lit_var q)) in *.
    assert (Htr_nq : z_nth c.(l_trail) iq 0 = -q).
    { rewrite (z_nth_lookup _ _ 0 _ (proj1 Hvt_q) Htr_q).
      destruct (cwf_vals_sym _ _ Hcwf q Hvq) as [_ Hsy].
      unfold SatModel.lit_var; destruct Hvq as [Hnz _].
      destruct (Z_lt_ge_dec 0 q);
        [replace (Z.abs q) with q by lia; rewrite Haq /=; reflexivity |
         replace (Z.abs q) with (-q) by lia; rewrite Hsy Haq /=; lia]. }
    pose proof (reason_inv_trail_entails F_orig kd Hinv Hnu iq Hvt_q V HV) as Hsat_nq.
    cbv zeta in Hsat_nq; fold c in Hsat_nq; rewrite Htr_nq in Hsat_nq.
    replace (SatModel.lit_var (-q)) with (SatModel.lit_var q) in Hsat_nq
      by (unfold SatModel.lit_var; lia).
    unfold SatModel.sat_clause in Hsat_nq.
    apply Exists_exists in Hsat_nq as [y [Hy_in Hy_ev]].
    destruct Hy_in as [<- | Hy_dec].
    + destruct Hvq as [Hq_nz _].
      pose proof (SatModel.eval_lit_neg V q Hq_nz) as Hneg.
      unfold SatModel.lit_neg in Hneg; rewrite Hq_ev in Hneg; simpl in Hneg; congruence.
    + destruct (cwf_trail_entries _ _ Hcwf iq Hvt_q) as [liq [Hliq [_ [_ [_ [_ Hlv_iq]]]]]].
      rewrite Htr_q in Hliq; inversion Hliq; subst liq.
      assert (Hlv0 : 0 <= vlevel_of_core c (SatModel.lit_var q)).
      { destruct (Z.eqb (assign_of_core c (SatModel.lit_var q)) 1);
          replace (SatModel.lit_var (- SatModel.lit_var q)) with (SatModel.lit_var q) in * by (unfold SatModel.lit_var; lia);
          replace (SatModel.lit_var (SatModel.lit_var q)) with (SatModel.lit_var q) in * by (unfold SatModel.lit_var; lia);
          lia. }
      pose proof (neg_decisions_mono c (vlevel_of_core c (SatModel.lit_var q)) c.(kc_level)
                    (conj Hlv0 Hlvl_q) y Hy_dec) as Hy_in_top.
      rewrite (Hall_f y (or_intror Hy_in_top)) in Hy_ev. discriminate.
Qed.

Lemma lit_redundant_drop_sound
    (F_orig : SatModel.cnf) (kd : KernelData) (uip_lit lit : Z) (S_rest : list Z) :
  KernelInv F_orig kd ->
  kd.(kd_core).(kc_unsat) = false ->
  CdclModel.valid_lit_n kd.(kd_core).(kc_max_var) lit ->
  assign_of_core kd.(kd_core) lit = -1 ->
  let c    := kd.(kd_core) in
  let db   := kd.(kd_db) in
  let rcid := vreason_of_core c (SatModel.lit_var lit) in
  0 <= rcid < db.(kdb_num_clauses) ->
  z_nth db.(l_cl_garb) rcid 1 = 0 ->
  (forall q : Z, In q (clause_of_db db rcid) -> q <> -lit ->
     vlevel_of_core c (SatModel.lit_var q) = 0 \/
     exists r : Z, In r S_rest /\ SatModel.lit_var r = SatModel.lit_var q) ->
  List.Forall (fun r => CdclModel.valid_lit_n c.(kc_max_var) r /\
                        assign_of_core c r = -1) S_rest ->
  SatModel.entails (F_irred_of kd) (uip_lit :: lit :: S_rest) ->
  SatModel.entails (F_irred_of kd) (uip_lit :: S_rest).
Proof.
  intros Hinv Hnu Hvlit Halit c db rcid Hrc_bnd Hrc_g Hred Hrest Hent V HV.
  pose proof (kinv_core F_orig kd Hinv) as Hcwf; fold c db in Hcwf.
  fold c in Hvlit, Halit.
  pose proof (kinv_db   F_orig kd Hinv) as Hdbwf; fold c db in Hdbwf.
  destruct (ksi_active F_orig kd (kinv_sem F_orig kd Hinv) Hnu) as [_ [Hdb_ent Hreas]].
  pose proof (Hent V HV) as Hsat_orig.
  unfold SatModel.sat_clause in Hsat_orig.
  apply Exists_exists in Hsat_orig as [x [Hx_in Hx_ev]].
  destruct Hx_in as [<- | [<- | Hx_rest]].
  - constructor 1; exact Hx_ev.
  - (* `eval_lit V lit = true`: resolve on `rcid`! *)
    pose proof (CdclModel.valid_lit_n_var _ _ Hvlit) as Hvar_lit.
    assert (Hv_nz : assign_of_core c (SatModel.lit_var lit) <> 0).
    { destruct (cwf_vals_sym _ _ Hcwf lit Hvlit) as [_ Hsy].
      unfold SatModel.lit_var; destruct Hvlit as [Hnz _].
      destruct (Z_lt_ge_dec 0 lit);
        [replace (Z.abs lit) with lit by lia; lia | replace (Z.abs lit) with (-lit) by lia; lia]. }
    assert (Hlvl_pos : 0 < vlevel_of_core c (SatModel.lit_var lit)).
    { destruct (Z_le_gt_dec (vlevel_of_core c (SatModel.lit_var lit)) 0) as [Hle0 | Hgt0]; [|lia].
      destruct (cwf_assigned_on_trail _ _ Hcwf _ Hvar_lit Hv_nz) as [_ [Hvt Htr]].
      destruct (cwf_trail_entries _ _ Hcwf _ Hvt) as [ll [Hll [_ [_ [_ [_ Hlv_ll]]]]]].
      rewrite Htr in Hll; inversion Hll; subst ll.
      assert (Hlvl0 : vlevel_of_core c (SatModel.lit_var lit) = 0).
      { destruct (Z.eqb (assign_of_core c (SatModel.lit_var lit)) 1);
          replace (SatModel.lit_var (- SatModel.lit_var lit)) with (SatModel.lit_var lit) in * by (unfold SatModel.lit_var; lia);
          replace (SatModel.lit_var (SatModel.lit_var lit)) with (SatModel.lit_var lit) in * by (unfold SatModel.lit_var; lia);
          lia. }
      pose proof (cwf_unassigned_reason _ _ Hcwf _ Hvar_lit (or_intror Hlvl0)) as Hrm1.
      fold rcid in Hrm1; lia. }
    destruct (cwf_assigned_on_trail _ _ Hcwf _ Hvar_lit Hv_nz) as [_ [Hvt Htr]].
    set (ilit := vtrail_of_core c (SatModel.lit_var lit)) in *.
    assert (Htr_nlit : z_nth c.(l_trail) ilit 0 = -lit).
    { rewrite (z_nth_lookup _ _ 0 _ (proj1 Hvt) Htr).
      destruct (cwf_vals_sym _ _ Hcwf lit Hvlit) as [_ Hsy].
      unfold SatModel.lit_var; destruct Hvlit as [Hnz _].
      destruct (Z_lt_ge_dec 0 lit);
        [replace (Z.abs lit) with lit by lia; rewrite Halit /=; reflexivity |
         replace (Z.abs lit) with (-lit) by lia; rewrite Hsy Halit /=; lia]. }
    pose proof (Hreas ilit Hvt ltac:(rewrite Htr_nlit; replace (SatModel.lit_var (-lit)) with (SatModel.lit_var lit) by (unfold SatModel.lit_var; lia); exact Hlvl_pos)) as Hr.
    cbv zeta in Hr; fold c db in Hr; rewrite Htr_nlit in Hr.
    replace (SatModel.lit_var (-lit)) with (SatModel.lit_var lit) in Hr by (unfold SatModel.lit_var; lia).
    fold rcid in Hr.
    replace (0 <=? rcid) with true in Hr by lia.
    destruct Hr as [_ [_ [_ Hothers]]].
    pose proof (Hdb_ent rcid Hrc_bnd Hrc_g V HV) as Hsat_rc.
    unfold SatModel.sat_clause in Hsat_rc.
    apply Exists_exists in Hsat_rc as [q [Hq_in Hq_ev]].
    destruct (Z.eq_dec q (-lit)) as [-> | Hq_ne].
    + destruct Hvlit as [Hlnz _].
      pose proof (SatModel.eval_lit_neg V lit Hlnz) as Hneg.
      unfold SatModel.lit_neg in Hneg; rewrite Hx_ev in Hneg; simpl in Hneg; congruence.
    + destruct (Hothers q Hq_in Hq_ne) as [Hq_m1 _].
      destruct (dbwf_active _ _ _ Hdbwf rcid Hrc_bnd Hrc_g) as [_ [_ [_ Hrc_v]]].
      rewrite List.Forall_forall in Hrc_v.
      pose proof (proj1 (Hrc_v q Hq_in)) as Hvq.
      destruct (Hred q Hq_in Hq_ne) as [Hq_lvl0 | [r [Hr_in Hvar_eq]]].
      * exfalso.
        pose proof (level0_falsified_entails_neg F_orig kd q Hinv Hnu Hvq Hq_m1 Hq_lvl0 V HV) as Hnq.
        inversion Hnq as [? ? Hev_nq | ? ? Hnil]; subst; [|inversion Hnil].
        destruct Hvq as [Hq_nz _].
        pose proof (SatModel.eval_lit_neg V q Hq_nz) as Hneg.
        unfold SatModel.lit_neg in Hneg; rewrite Hq_ev in Hneg; simpl in Hneg; congruence.
      * rewrite List.Forall_forall in Hrest.
        destruct (Hrest r Hr_in) as [Hvr Hr_m1].
        assert (Hr_eq_q : r = q).
        { destruct (InprocessingModel.lit_var_eq_cases r q (proj1 Hvr) (proj1 Hvq) Hvar_eq) as [Heq | Hneg];
            [exact Heq|].
          subst r. destruct (cwf_vals_sym _ _ Hcwf q Hvq) as [_ Hsy]. lia. }
        subst r.
        unfold SatModel.sat_clause; apply Exists_exists.
        exists q; refine (conj (or_intror Hr_in) Hq_ev).
  - unfold SatModel.sat_clause; apply Exists_exists.
    exists x; refine (conj (or_intror Hx_rest) Hx_ev).
Qed.

(** Appending an entailed learned clause (`red = 1`) preserves `KernelInv` and `F_irred_of`: *)
Lemma kernel_append_learnt_preserves_inv
    (F_orig : SatModel.cnf) (kd0 : KernelData) (db' : DbData) (w' : WatchData)
    (cl : SatModel.clause) :
  KernelInv F_orig kd0 ->
  kd0.(kd_core).(kc_unsat) = false ->
  DbWF kd0.(kd_core).(kc_max_var) (elim_of_core kd0.(kd_core)) db' ->
  WatchWF kd0.(kd_core).(kc_max_var) db'.(kdb_num_clauses) w' ->
  db'.(kdb_num_clauses) = kd0.(kd_db).(kdb_num_clauses) + 1 ->
  db'.(kdb_clause_cap)  = kd0.(kd_db).(kdb_clause_cap) ->
  db'.(kdb_lits_cap)    = kd0.(kd_db).(kdb_lits_cap) ->
  clause_of_db db' kd0.(kd_db).(kdb_num_clauses) = cl ->
  z_nth db'.(l_cl_garb) kd0.(kd_db).(kdb_num_clauses) 1 = 0 ->
  (forall j : Z, 0 <= j < kd0.(kd_db).(kdb_num_clauses) ->
     z_nth db'.(l_cl_garb) j 1 = z_nth kd0.(kd_db).(l_cl_garb) j 1 /\
     (z_nth kd0.(kd_db).(l_cl_garb) j 1 = 0 ->
        clause_of_db db' j = clause_of_db kd0.(kd_db) j)) ->
  active_irred_clauses db' = active_irred_clauses kd0.(kd_db) ->
  SatModel.entails (F_irred_of kd0) cl ->
  let kd' := {| kd_core  := kd0.(kd_core);
                kd_heur  := kd0.(kd_heur);
                kd_db    := db';
                kd_watch := w';
                kd_occ   := kd0.(kd_occ);
                kd_ext   := kd0.(kd_ext) |} in
  F_irred_of kd' = F_irred_of kd0 /\ KernelInv F_orig kd'.
Proof.
  intros Hinv Hnu Hdb' Hwwf' Hnc' Hcc' Hlc' Hcl_new Hg_new Hold Hirr_eq Hent_cl kd'.
  set (NC := kd0.(kd_db).(kdb_num_clauses)) in *.
  assert (HF_eq : F_irred_of kd' = F_irred_of kd0).
  { unfold F_irred_of; simpl; rewrite Hirr_eq; reflexivity. }
  split; [exact HF_eq|].
  pose proof (CoreWF_mono_nc NC db'.(kdb_num_clauses) kd0.(kd_core) ltac:(lia) (kinv_core F_orig kd0 Hinv))
    as Hcwf'.
  pose proof (kinv_occ F_orig kd0 Hinv) as Howf0.
  rewrite -Hcc' -Hlc' in Howf0.
  constructor; simpl;
    [exact Hcwf' | exact (kinv_heur F_orig kd0 Hinv) | exact Hdb' | exact Hwwf' |
     exact Howf0 | exact (kinv_ext F_orig kd0 Hinv) |].
  constructor; simpl.
  - exact (ksi_unsat F_orig kd0 (kinv_sem F_orig kd0 Hinv)).
  - intros _.
    destruct (ksi_active F_orig kd0 (kinv_sem F_orig kd0 Hinv) Hnu) as [Hpre0 [Hdb_ent0 Hreas0]].
    change (level0_unit_clauses (kd_core kd0) ++ active_irred_clauses db') with (F_irred_of kd').
    rewrite HF_eq.
    split; [exact Hpre0 | split].
    + intros j Hj Hg_j.
      rewrite Hnc' in Hj.
      destruct (Z.eq_dec j NC) as [-> | Hne].
      * rewrite Hcl_new. exact Hent_cl.
      * assert (Hj0 : 0 <= j < NC) by lia.
        destruct (Hold j Hj0) as [Hg_eq Hcl_eq].
        rewrite Hg_eq in Hg_j.
        rewrite (Hcl_eq Hg_j).
        exact (Hdb_ent0 j Hj0 Hg_j).
    + unfold ReasonInv; simpl.
      intros idx Hidx Hd_pos.
      pose proof (Hreas0 idx Hidx Hd_pos) as Hr0; cbv zeta in Hr0.
      destruct (0 <=? vreason_of_core (kd_core kd0) (SatModel.lit_var (z_nth (l_trail (kd_core kd0)) idx 0))) eqn:Hrc_b.
      * destruct Hr0 as [Hrc_bnd [Hrc_g [Hin_r Hoth_r]]].
        destruct (Hold _ Hrc_bnd) as [Hg_eq Hcl_eq].
        rewrite Hnc' Hg_eq (Hcl_eq Hrc_g).
        split; [lia | refine (conj Hrc_g (conj Hin_r Hoth_r))].
      * destruct Hr0 as [Hctrl | Hent0]; [left; exact Hctrl | right].
        change (level0_unit_clauses (kd_core kd0) ++ active_irred_clauses db') with (F_irred_of kd').
        rewrite HF_eq. exact Hent0.
Qed.

(** Asserting UIP assignment (`assign_lit(uip_lit, reason_cid)` after backtracking
    to `bt_lvl`) preserves `KernelInv` and increments `level_counts_of` at `bt_lvl`: *)
Lemma kernel_uip_assign_preserves_inv
    (F_orig : SatModel.cnf) (kd0 : KernelData) (uip_lit reason_cid : Z) :
  KernelInv F_orig kd0 ->
  kd0.(kd_core).(kc_unsat) = false ->
  CdclModel.valid_lit_n kd0.(kd_core).(kc_max_var) uip_lit ->
  elim_of_core kd0.(kd_core) (SatModel.lit_var uip_lit) = false ->
  assign_of_core kd0.(kd_core) uip_lit = 0 ->
  SatModel.entails (F_irred_of kd0)
    (uip_lit :: neg_decisions_up_to kd0.(kd_core) kd0.(kd_core).(kc_level)) ->
  (reason_cid = -1 \/
   (0 <= reason_cid < kd0.(kd_db).(kdb_num_clauses) /\
    z_nth kd0.(kd_db).(l_cl_garb) reason_cid 1 = 0 /\
    In uip_lit (clause_of_db kd0.(kd_db) reason_cid) /\
    (forall q : Z, In q (clause_of_db kd0.(kd_db) reason_cid) -> q <> uip_lit ->
       assign_of_core kd0.(kd_core) q = -1))) ->
  let c'  := core_assign_lit kd0.(kd_core) uip_lit reason_cid in
  let kd' := {| kd_core  := c';
                kd_heur  := kd0.(kd_heur);
                kd_db    := kd0.(kd_db);
                kd_watch := kd0.(kd_watch);
                kd_occ   := kd0.(kd_occ);
                kd_ext   := kd0.(kd_ext) |} in
  KernelInv F_orig kd' /\
  let d0 := Z.to_nat kd0.(kd_core).(kc_level) in
  level_counts_of c' d0 = S (level_counts_of kd0.(kd_core) d0) /\
  (forall d : nat, d <> d0 -> level_counts_of c' d = level_counts_of kd0.(kd_core) d).
Proof.
  intros Hinv Hnu Hvu Helu Hau Hent_u Hrc_spec c' kd'.
  set (c0  := kd0.(kd_core)) in *.
  set (db0 := kd0.(kd_db)) in *.
  set (N   := c0.(kc_max_var)) in *.
  pose proof (kinv_core F_orig kd0 Hinv) as Hcwf0; fold c0 db0 in Hcwf0.
  pose proof (kinv_db   F_orig kd0 Hinv) as Hdb0;  fold c0 db0 N in Hdb0.
  assert (Hrc_or : reason_cid = -1 \/ (0 <= reason_cid /\ reason_cid < db0.(kdb_num_clauses))).
  { destruct Hrc_spec as [-> | [Hb _]]; [left; reflexivity | right; exact Hb]. }
  pose proof (core_assign_lit_wf _ c0 uip_lit reason_cid Hcwf0 Hvu Helu Hau Hrc_or) as Hcwf'.
  destruct (level_counts_of_assign_lit _ c0 uip_lit reason_cid Hcwf0 Hvu Helu Hau) as [Hcnt_d0 Hcnt_ne].
  fold c' in Hcwf', Hcnt_d0, Hcnt_ne.
  destruct Hrc_spec as [-> | [Hrc_bnd [Hrc_g [Hu_in Hoth]]]].
  - (* `reason_cid = -1`: *)
    destruct (ksi_active F_orig kd0 (kinv_sem F_orig kd0 Hinv) Hnu) as [Hpre0 [Hdb_ent0 Hreas0]].
    pose proof (cwf_unassigned_room _ _ _ Hcwf0 Hvu Helu Hau) as Hroom.
    pose proof (cwf_tsz_bnd _ _ Hcwf0). pose proof (cwf_len_trail _ _ Hcwf0).
    pose proof (cwf_len_vlevel _ _ Hcwf0). pose proof (cwf_len_vtrail _ _ Hcwf0).
    pose proof (cwf_len_vreason _ _ Hcwf0).
    pose proof (CdclModel.valid_lit_n_var _ _ Hvu) as Hvar_u.
    assert (Htr_c' : trail_list c' = trail_list c0 ++ [uip_lit]).
    { unfold trail_list, c'; simpl.
      replace (Z.to_nat (kc_trail_sz c0 + 1)) with (S (Z.to_nat (kc_trail_sz c0))) by lia.
      rewrite (take_S_lookup_Z (<[Z.to_nat (kc_trail_sz c0) := uip_lit]> (l_trail c0))
                 (Z.to_nat (kc_trail_sz c0)) uip_lit);
        [rewrite take_insert_ge_Z; [reflexivity | lia] | apply list_lookup_insert_eq; lia]. }
    assert (Hlvl_old : forall x, In x (trail_list c0) ->
      vlevel_of_core c' (SatModel.lit_var x) = vlevel_of_core c0 (SatModel.lit_var x)).
    { intros x Hx.
      unfold trail_list in Hx; apply In_iff_lookup in Hx as [idx Hidx].
      apply lookup_take_Some in Hidx as [Hidx_tr Hidx_lt].
      destruct (cwf_trail_entries _ _ Hcwf0 (Z.of_nat idx) ltac:(lia))
        as [li [Hli [Hvli [_ [Hali _]]]]].
      rewrite !Nat2Z.id in Hli; rewrite Hidx_tr in Hli; inversion Hli; subst li.
      assert (Hvar_ne : SatModel.lit_var x <> SatModel.lit_var uip_lit).
      { intros Heq. destruct (cwf_vals_sym _ _ Hcwf0 x Hvli); destruct (cwf_vals_sym _ _ Hcwf0 uip_lit Hvu).
        unfold SatModel.lit_var in Heq; destruct Hvli; destruct Hvu.
        assert (Hx_pm : x = uip_lit \/ x = -uip_lit) by lia; destruct Hx_pm as [-> | ->]; lia. }
      pose proof (CdclModel.valid_lit_n_var _ _ Hvli).
      unfold vlevel_of_core, c'; simpl; fold N.
      replace ((1 <=? SatModel.lit_var x) && (SatModel.lit_var x <=? N)) with true by lia.
      change (Z.abs uip_lit) with (SatModel.lit_var uip_lit).
      apply z_nth_insert_ne; lia. }
    assert (Hlvl_u : vlevel_of_core c' (SatModel.lit_var uip_lit) = c0.(kc_level)).
    { unfold vlevel_of_core, c'; simpl; fold N.
      replace ((1 <=? SatModel.lit_var uip_lit) && (SatModel.lit_var uip_lit <=? N)) with true by lia.
      change (Z.abs uip_lit) with (SatModel.lit_var uip_lit).
      apply z_nth_insert_eq; lia. }
    assert (Hequiv_F : InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd')).
    { destruct (Z.eq_dec c0.(kc_level) 0) as [Hlvl0 | Hlvl_pos].
      - assert (Hl0_u : level0_trail_lits c' = level0_trail_lits c0 ++ [uip_lit]).
        { unfold level0_trail_lits; rewrite Htr_c' filter_app; cbn [List.filter].
          rewrite Hlvl_u Hlvl0 Z.eqb_refl.
          f_equal; apply filter_ext_in; intros x Hx; rewrite (Hlvl_old x Hx); reflexivity. }
        rewrite Hlvl0 in Hent_u; cbn [neg_decisions_up_to seq List.map] in Hent_u.
        intros V; unfold F_irred_of, level0_unit_clauses, SatModel.sat_cnf; simpl.
        rewrite Hl0_u map_app !Forall_app.
        split.
        + intros [Hu Hirr].
          pose proof (Hent_u V (proj2 (Forall_app _ _ _) (conj Hu Hirr))) as Hsat_u.
          split; [|exact Hirr]; split; [exact Hu | constructor; [exact Hsat_u | constructor]].
        + intros [[Hu _] Hirr]; refine (conj Hu Hirr).
      - assert (Hl0_u : level0_trail_lits c' = level0_trail_lits c0).
        { unfold level0_trail_lits; rewrite Htr_c' filter_app; cbn [List.filter].
          rewrite Hlvl_u; replace (kc_level c0 =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hlvl_pos).
          rewrite app_nil_r; apply filter_ext_in; intros x Hx; rewrite (Hlvl_old x Hx); reflexivity. }
        unfold F_irred_of, level0_unit_clauses; simpl; rewrite Hl0_u.
        apply InprocessingModel.equiv_cnf_refl. }
    split; [|refine (conj Hcnt_d0 Hcnt_ne)].
    constructor; simpl;
      [exact Hcwf' | exact (kinv_heur F_orig kd0 Hinv) | exact Hdb0 |
       exact (kinv_watch F_orig kd0 Hinv) | exact (kinv_occ F_orig kd0 Hinv) |
       exact (kinv_ext F_orig kd0 Hinv) |].
    constructor; simpl; [exact (ksi_unsat F_orig kd0 (kinv_sem F_orig kd0 Hinv)) |].
    intros _.
    split; [exact (InprocessingModel.equiv_cnf_preserves_inv F_orig (F_irred_of kd0) (F_irred_of kd')
                     (stk_of_ext kd0.(kd_ext)) Hpre0 Hequiv_F) | split].
    + intros c2 Hc2 Hg2 V HV'; apply (Hdb_ent0 c2 Hc2 Hg2 V), (proj2 (Hequiv_F V)), HV'.
    + unfold ReasonInv; simpl.
      intros idx Hidx Hd_pos.
      destruct (Z.eq_dec idx c0.(kc_trail_sz)) as [-> | Hidx_old].
      * unfold c' in Hd_pos |- *; cbn [l_trail] in Hd_pos |- *.
        rewrite z_nth_insert_eq in Hd_pos |- *; [|lia].
        rewrite !Hlvl_u in Hd_pos *.
        unfold vreason_of_core, c'; simpl.
        change (Z.abs uip_lit) with (SatModel.lit_var uip_lit).
        rewrite z_nth_insert_eq; [|lia].
        replace (if 0 <? kc_level c0 then -1 else -1) with (-1) by (destruct (0 <? kc_level c0); reflexivity).
        replace (0 <=? -1) with false by reflexivity.
        right.
        assert (Hneg_eq : neg_decisions_up_to c' c0.(kc_level) = neg_decisions_up_to c0 c0.(kc_level)).
        { unfold neg_decisions_up_to, control_of_core, c'; simpl.
          apply map_ext_in; intros dl Hdl; apply in_seq in Hdl.
          destruct (cwf_control_levels _ _ Hcwf0 (Z.of_nat dl) ltac:(lia)) as [Hcd_b _].
          unfold control_of_core in Hcd_b.
          rewrite z_nth_insert_ne; [reflexivity | lia..]. }
        rewrite Hneg_eq. intros V HV'; apply Hent_u, (proj2 (Hequiv_F V)), HV'.
      * assert (Hidx0 : 0 <= idx < c0.(kc_trail_sz)) by lia.
        destruct (cwf_trail_entries _ _ Hcwf0 idx Hidx0) as [li [Hli [Hvli [_ [Hali [_ Hlvli]]]]]].
        assert (Hz0 : z_nth c0.(l_trail) idx 0 = li) by (apply z_nth_lookup; [lia | exact Hli]).
        assert (Hz' : z_nth c'.(l_trail) idx 0 = li)
          by (unfold c'; simpl; rewrite z_nth_insert_ne; [exact Hz0 | lia..]).
        pose proof (CdclModel.valid_lit_n_var _ _ Hvli) as Hvar_li.
        assert (Hvar_ne : SatModel.lit_var li <> SatModel.lit_var uip_lit).
        { intros Heq; destruct (cwf_vals_sym _ _ Hcwf0 li Hvli); destruct (cwf_vals_sym _ _ Hcwf0 uip_lit Hvu).
          unfold SatModel.lit_var in Heq; destruct Hvli; destruct Hvu.
          assert (Hli_pm : li = uip_lit \/ li = -uip_lit) by lia; destruct Hli_pm as [-> | ->]; lia. }
        assert (Hlvl_li : vlevel_of_core c' (SatModel.lit_var li) = vlevel_of_core c0 (SatModel.lit_var li)).
        { unfold vlevel_of_core, c'; simpl; fold N.
          replace ((1 <=? SatModel.lit_var li) && (SatModel.lit_var li <=? N)) with true by lia.
          change (Z.abs uip_lit) with (SatModel.lit_var uip_lit); apply z_nth_insert_ne; lia. }
        assert (Hvr_li : vreason_of_core c' (SatModel.lit_var li) = vreason_of_core c0 (SatModel.lit_var li)).
        { unfold vreason_of_core, c'; simpl.
          change (Z.abs uip_lit) with (SatModel.lit_var uip_lit); apply z_nth_insert_ne; lia. }
        rewrite !Hz' !Hlvl_li in Hd_pos *; rewrite Hvr_li.
        pose proof (Hreas0 idx Hidx0 ltac:(rewrite Hz0; exact Hd_pos)) as Hr0.
        cbv zeta in Hr0; fold c0 db0 in Hr0; rewrite Hz0 in Hr0.
        destruct (0 <=? vreason_of_core c0 (SatModel.lit_var li)) eqn:Hrc_b.
        -- destruct Hr0 as [Hrc_bnd [Hrc_g [Hin_r Hoth_r]]].
           split; [exact Hrc_bnd | split; [exact Hrc_g | split; [exact Hin_r |]]].
           intros q Hq_in Hq_ne.
           destruct (Hoth_r q Hq_in Hq_ne) as [Hq_m1 Hq_vt].
           destruct (dbwf_active _ _ _ Hdb0 _ Hrc_bnd Hrc_g) as [_ [_ [_ Hrc_v]]].
           rewrite List.Forall_forall in Hrc_v.
           pose proof (proj1 (Hrc_v q Hq_in)) as Hvq.
           pose proof (CdclModel.valid_lit_n_var _ _ Hvq).
           assert (Hvar_qu : SatModel.lit_var q <> SatModel.lit_var uip_lit).
           { intros Heq; destruct (cwf_vals_sym _ _ Hcwf0 q Hvq); destruct (cwf_vals_sym _ _ Hcwf0 uip_lit Hvu).
             unfold SatModel.lit_var in Heq; destruct Hvq; destruct Hvu.
             assert (Hq_pm : q = uip_lit \/ q = -uip_lit) by lia; destruct Hq_pm as [-> | ->]; lia. }
           rewrite (assign_of_core_update c0 uip_lit (-1) q (proj1 (cwf_vars_bnd _ _ Hcwf0)) (cwf_len_vals _ _ Hcwf0) Hvu Hvq).
           destruct (Z.eqb_spec q uip_lit); [unfold SatModel.lit_var in Hvar_qu; subst; lia|].
           destruct (Z.eqb_spec q (-uip_lit)); [unfold SatModel.lit_var in Hvar_qu; subst; lia|].
           split; [exact Hq_m1|].
           unfold vtrail_of_core, c'; simpl; change (Z.abs uip_lit) with (SatModel.lit_var uip_lit).
           rewrite z_nth_insert_ne; [exact Hq_vt | lia..].
        -- destruct Hr0 as [Hctrl | Hent0]; [left; exact Hctrl | right].
           assert (Hneg_eq : neg_decisions_up_to c' (vlevel_of_core c0 (SatModel.lit_var li)) =
                             neg_decisions_up_to c0 (vlevel_of_core c0 (SatModel.lit_var li))).
           { unfold neg_decisions_up_to, control_of_core, c'; simpl.
             apply map_ext_in; intros dl Hdl; apply in_seq in Hdl.
             destruct (cwf_control_levels _ _ Hcwf0 (Z.of_nat dl) ltac:(lia)) as [Hcd_b _].
             unfold control_of_core in Hcd_b.
             rewrite z_nth_insert_ne; [reflexivity | lia..]. }
           rewrite Hneg_eq; intros V HV'; apply Hent0, (proj2 (Hequiv_F V)), HV'.
  - (* `0 <= reason_cid < kdb_num_clauses`: directly reuse `kernel_unit_prop_preserves_inv`! *)
    destruct (kernel_unit_prop_preserves_inv F_orig kd0 uip_lit reason_cid kd0.(kd_watch)
                Hinv Hnu Hrc_bnd Hrc_g Hu_in Hau Hoth (kinv_watch F_orig kd0 Hinv))
      as [Hinv' _].
    refine (conj Hinv' (conj Hcnt_d0 Hcnt_ne)).
Qed.

Lemma z_quot2_bounds (x : Z) :
  0 <= x -> 0 <= Z.quot x 2 <= x.
Proof.
  intros Hx.
  rewrite Z.quot_div_nonneg; [|exact Hx | lia].
  split; [apply Z.div_pos; lia | apply Z.div_le_upper_bound; lia].
Qed.

(** Pure helpers for `propagate()` and `analyze()`: *)
Lemma core_assign_preserves_neg_decisions (num_clauses : Z) (c : CoreData) (lit rcid d : Z) :
  CoreWF num_clauses c ->
  0 <= d <= c.(kc_level) ->
  neg_decisions_up_to (core_assign_lit c lit rcid) d = neg_decisions_up_to c d.
Proof.
  intros Hcwf Hd.
  unfold neg_decisions_up_to, control_of_core, core_assign_lit; simpl.
  apply map_ext_in; intros dl Hdl; apply in_seq in Hdl.
  destruct (cwf_control_levels _ _ Hcwf (Z.of_nat dl) ltac:(lia)) as [Hcd_b _].
  unfold control_of_core in Hcd_b.
  pose proof (cwf_len_trail _ _ Hcwf).
  pose proof (cwf_tsz_bnd _ _ Hcwf).
  rewrite z_nth_insert_ne; [reflexivity | lia..].
Qed.

Lemma level0_falsified_clause_unsat (F_orig : SatModel.cnf) (kd : KernelData) (cid : Z) :
  KernelInv F_orig kd ->
  kd.(kd_core).(kc_unsat) = false ->
  kd.(kd_core).(kc_level) = 0 ->
  0 <= cid < kd.(kd_db).(kdb_num_clauses) ->
  z_nth kd.(kd_db).(l_cl_garb) cid 1 = 0 ->
  List.Forall (fun l => assign_of_core kd.(kd_core) l = -1) (clause_of_db kd.(kd_db) cid) ->
  SatModel.unsatisfiable F_orig.
Proof.
  intros Hinv Hnu Hlvl0 Hcid Hg0 Hall.
  apply (kernel_level0_conflict_unsat F_orig kd cid Hinv Hnu Hcid Hg0).
  pose proof (kinv_core F_orig kd Hinv) as Hcwf.
  pose proof (kinv_db   F_orig kd Hinv) as Hdbwf.
  destruct (dbwf_active _ _ _ Hdbwf cid Hcid Hg0) as [_ [_ [_ Hcl_v]]].
  rewrite !List.Forall_forall in Hall Hcl_v *.
  intros l Hl_in.
  pose proof (Hall l Hl_in) as Hal.
  pose proof (proj1 (Hcl_v l Hl_in)) as Hvl.
  split; [exact Hal|].
  pose proof (CdclModel.valid_lit_n_var _ _ Hvl) as Hvar_l.
  assert (Hnz_v : assign_of_core kd.(kd_core) (SatModel.lit_var l) <> 0).
  { destruct (cwf_vals_sym _ _ Hcwf l Hvl) as [_ Hsy].
    unfold SatModel.lit_var; destruct Hvl; destruct (Z_lt_ge_dec 0 l);
      [replace (Z.abs l) with l by lia; lia | replace (Z.abs l) with (-l) by lia; lia]. }
  destruct (cwf_assigned_on_trail _ _ Hcwf _ Hvar_l Hnz_v) as [_ [Hvt Htr]].
  destruct (cwf_trail_entries _ _ Hcwf _ Hvt) as [li [Hli [_ [_ [_ [_ Hlvli]]]]]].
  rewrite Htr in Hli; inversion Hli; subst li.
  destruct (Z.eqb (assign_of_core kd.(kd_core) (SatModel.lit_var l)) 1);
    replace (SatModel.lit_var (- SatModel.lit_var l)) with (SatModel.lit_var l) in * by (unfold SatModel.lit_var; lia);
    replace (SatModel.lit_var (SatModel.lit_var l)) with (SatModel.lit_var l) in * by (unfold SatModel.lit_var; lia);
    lia.
Qed.

(* ========================================================================== *)
(** ** 3. Concrete BRiCk Proofs for Core CDCL Methods                         *)
(* ========================================================================== *)

Section CdclCoreMethodProofs.
  Context `{Σ : cpp_logic} {σ : genv}.

  Let tu := cadical_core_cpp.source.
  #[local] Abbreviation _field := (@o_field σ).

  (* ======================================================================== *)
  (** *** 3a. `CdclKernel::compute_luby(int)`                                 *)
  (* ======================================================================== *)

  Theorem wp_m_compute_luby (this idx_p : ptr) (qi : Qp) (idx : Z)
      (Q : ptr -> epred) :
    int_bound idx ->
    idx_p |-> primR Tint qi$m (Vint idx) **
    (Forall (rp : ptr) (mult : Z),
       [| 1 <= mult <= 65536 |] -*
       idx_p |-> primR Tint qi$m (Vint idx) -*
       rp |-> primR Tint 1$m (Vint mult) -*
       Q rp)
    |-- wp_method tu m_compute_luby [this; idx_p] Q.
  Proof.
    intros Hib_idx.
    apply (wp_method_block1 tu kernel_cls QM Tint "idx"%pstring (AKInt idx) _ this idx_p);
      [reflexivity|].
    iIntros "(_ & Hidx & HQ)".
    (* `int size = 1; int mult = 1; int guard1 = 28; int target = idx;` *)
    iApply (wp_decl_int_const tu); [exact int_bound_1|]. iIntros (sz_p) "Hsz".
    iApply (wp_decl_int_const tu); [exact int_bound_1|]. iIntros (mu_p) "Hmu".
    iApply (wp_decl_int_const tu); [unfold int_bound; lia|]. iIntros (g1_p) "Hg1".
    iStep (wp_decl_int_var _ "target"%pstring "idx"%pstring _ _ idx_p qi idx) with "Hidx";
      [discriminate | reflexivity |].
    iIntros (tgt_p) "Hidx Htgt".
    set (t1 := if idx <? 1 then 1 else idx).
    assert (Ht1_ge : 1 <= t1 /\ int_bound t1)
      by (unfold t1, int_bound in *; destruct (Z.ltb_spec idx 1); lia).
    assert (Hcont_t1 : forall ss_t1,
      ss_t1 =
        [Sif None None (Ebinop Bgt (Ecast Cl2r (Evar "target"%pstring Tint)) (Eint 100000000 Tint) Tbool)
           (Sseq [Sexpr (Eassign (Evar "target"%pstring Tint) (Eint 100000000 Tint) Tint)]) Sskip;
         Swhile None (Ebinop Blt (Ecast Cl2r (Evar "size"%pstring Tint)) (Ecast Cl2r (Evar "target"%pstring Tint)) Tbool)
           (Sseq [Sif None None (Ebinop Ble (Ecast Cl2r (Evar "guard1"%pstring Tint)) (Eint 0 Tint) Tbool)
                    (Sseq [Sexpr (Eassign (Evar "target"%pstring Tint) (Ecast Cl2r (Evar "size"%pstring Tint)) Tint)])
                    (Sseq [Sexpr (Eassign (Evar "guard1"%pstring Tint) (Ebinop Bsub (Ecast Cl2r (Evar "guard1"%pstring Tint)) (Eint 1 Tint) Tint) Tint);
                           Sexpr (Eassign (Evar "size"%pstring Tint) (Ebinop Badd (Ebinop Bmul (Eint 2 Tint) (Ecast Cl2r (Evar "size"%pstring Tint)) Tint) (Eint 1 Tint) Tint) Tint);
                           Sexpr (Eassign (Evar "mult"%pstring Tint) (Ebinop Bmul (Eint 2 Tint) (Ecast Cl2r (Evar "mult"%pstring Tint)) Tint) Tint)])]);
         Sdecl [Dvar "cur"%pstring Tint (Some (Ecast Cl2r (Evar "idx"%pstring Tint)))];
         Sif None None (Ebinop Blt (Ecast Cl2r (Evar "cur"%pstring Tint)) (Eint 1 Tint) Tbool)
           (Sseq [Sexpr (Eassign (Evar "cur"%pstring Tint) (Eint 1 Tint) Tint)]) Sskip;
         Sdecl [Dvar "guard2"%pstring Tint (Some (Eint 28 Tint))];
         Swhile None (Ebinop Bgt (Ecast Cl2r (Evar "size"%pstring Tint)) (Ecast Cl2r (Evar "cur"%pstring Tint)) Tbool)
           (Sseq [Sif None None (Ebinop Ble (Ecast Cl2r (Evar "guard2"%pstring Tint)) (Eint 0 Tint) Tbool)
                    (Sseq [Sexpr (Eassign (Evar "cur"%pstring Tint) (Ecast Cl2r (Evar "size"%pstring Tint)) Tint)])
                    (Sseq [Sexpr (Eassign (Evar "guard2"%pstring Tint) (Ebinop Bsub (Ecast Cl2r (Evar "guard2"%pstring Tint)) (Eint 1 Tint) Tint) Tint);
                           Sdecl [Dvar "half"%pstring Tint (Some (Ebinop Bdiv (Ebinop Bsub (Ecast Cl2r (Evar "size"%pstring Tint)) (Eint 1 Tint) Tint) (Eint 2 Tint) Tint))];
                           Sif None None (Ebinop Ble (Ecast Cl2r (Evar "half"%pstring Tint)) (Eint 0 Tint) Tbool)
                             (Sseq [Sexpr (Eassign (Evar "cur"%pstring Tint) (Ecast Cl2r (Evar "size"%pstring Tint)) Tint)])
                             (Sseq [Sexpr (Eassign (Evar "size"%pstring Tint) (Ecast Cl2r (Evar "half"%pstring Tint)) Tint);
                                    Sexpr (Eassign (Evar "mult"%pstring Tint) (Ebinop Bdiv (Ecast Cl2r (Evar "mult"%pstring Tint)) (Eint 2 Tint) Tint) Tint);
                                    Sif None None (Ebinop Bgt (Ecast Cl2r (Evar "cur"%pstring Tint)) (Ecast Cl2r (Evar "size"%pstring Tint)) Tbool)
                                      (Sseq [Sexpr (Eassign (Evar "cur"%pstring Tint) (Ebinop Bsub (Ecast Cl2r (Evar "cur"%pstring Tint)) (Ecast Cl2r (Evar "size"%pstring Tint)) Tint) Tint)]) Sskip])])]);
         Sif None None (Ebinop Blt (Ecast Cl2r (Evar "mult"%pstring Tint)) (Eint 1 Tint) Tbool)
           (Sseq [Sexpr (Eassign (Evar "mult"%pstring Tint) (Eint 1 Tint) Tint)]) Sskip;
         Sif None None (Ebinop Bgt (Ecast Cl2r (Evar "mult"%pstring Tint)) (Eint 65536 Tint) Tbool)
           (Sseq [Sexpr (Eassign (Evar "mult"%pstring Tint) (Eint 65536 Tint) Tint)]) Sskip;
         Sreturn (Some (Ecast Cl2r (Evar "mult"%pstring Tint)))] ->
      tgt_p |-> primR Tint 1$m (Vint t1) **
      g1_p  |-> primR Tint 1$m (Vint 28) **
      mu_p  |-> primR Tint 1$m (Vint 1) **
      sz_p  |-> primR Tint 1$m (Vint 1) **
      idx_p |-> primR Tint qi$m (Vint idx) **
      (Forall (rp : ptr) (mult : Z),
         [| 1 <= mult <= 65536 |] -*
         idx_p |-> primR Tint qi$m (Vint idx) -*
         rp |-> primR Tint 1$m (Vint mult) -* Q rp)
      |-- wp_block tu
            (Rbind "target"%pstring tgt_p (Rbind "guard1"%pstring g1_p
              (Rbind "mult"%pstring mu_p (Rbind "size"%pstring sz_p
                (Rbind "idx"%pstring idx_p (Remp (Some this) None Tint))))))
            ss_t1
            (Kdel_int tgt_p (Kdel_int g1_p (Kdel_int mu_p (Kdel_int sz_p (Kmeth Q)))))).
    { intros ss_t1 Hss_t1.
      iIntros "(Htgt & Hg1 & Hmu & Hsz & Hidx & HQ)".
      set (t2 := if 100000000 <? t1 then 100000000 else t1).
      assert (Ht2_bnd : 1 <= t2 <= 100000000)
        by (unfold t2; destruct (Z.ltb_spec 100000000 t1); lia).
      set (I_l1 := fun (rem1 : nat) =>
        (Exists (sz mu g1 tgt : Z),
           [| 1 <= mu <= sz /\ sz <= 200000001 /\ 1 <= tgt <= 200000001 /\
              (tgt <= 100000000 \/ sz >= tgt) /\
              0 <= g1 <= 28 /\
              (rem1 = 0%nat -> sz >= tgt) /\
              (g1 < Z.of_nat rem1 \/ sz >= tgt) |] **
           tgt_p |-> primR Tint 1$m (Vint tgt) **
           g1_p  |-> primR Tint 1$m (Vint g1) **
           mu_p  |-> primR Tint 1$m (Vint mu) **
           sz_p  |-> primR Tint 1$m (Vint sz) **
           idx_p |-> primR Tint qi$m (Vint idx) **
           (Forall (rp : ptr) (mult : Z),
              [| 1 <= mult <= 65536 |] -*
              idx_p |-> primR Tint qi$m (Vint idx) -*
              rp |-> primR Tint 1$m (Vint mult) -* Q rp))%I).
      assert (Hcont_t2 : forall ss_t2,
        ss_t2 = tail ss_t1 ->
        tgt_p |-> primR Tint 1$m (Vint t2) **
        g1_p  |-> primR Tint 1$m (Vint 28) **
        mu_p  |-> primR Tint 1$m (Vint 1) **
        sz_p  |-> primR Tint 1$m (Vint 1) **
        idx_p |-> primR Tint qi$m (Vint idx) **
        (Forall (rp : ptr) (mult : Z),
           [| 1 <= mult <= 65536 |] -*
           idx_p |-> primR Tint qi$m (Vint idx) -*
           rp |-> primR Tint 1$m (Vint mult) -* Q rp)
        |-- wp_block tu
              (Rbind "target"%pstring tgt_p (Rbind "guard1"%pstring g1_p
                (Rbind "mult"%pstring mu_p (Rbind "size"%pstring sz_p
                  (Rbind "idx"%pstring idx_p (Remp (Some this) None Tint))))))
              ss_t2
              (Kdel_int tgt_p (Kdel_int g1_p (Kdel_int mu_p (Kdel_int sz_p (Kmeth Q)))))).
      { intros ss_t2 ->; rewrite Hss_t1; cbn [tail].
        (* Shared post-Loop-1 continuation `Hexit_l1`: *)
        assert (Hexit_l1 : forall (sz mu g1 tgt : Z),
          1 <= mu <= sz -> sz <= 200000001 -> 1 <= tgt <= 200000001 -> 0 <= g1 <= 28 ->
          tgt_p |-> primR Tint 1$m (Vint tgt) **
          g1_p  |-> primR Tint 1$m (Vint g1) **
          mu_p  |-> primR Tint 1$m (Vint mu) **
          sz_p  |-> primR Tint 1$m (Vint sz) **
          idx_p |-> primR Tint qi$m (Vint idx) **
          (Forall (rp : ptr) (mult : Z),
             [| 1 <= mult <= 65536 |] -*
             idx_p |-> primR Tint qi$m (Vint idx) -*
             rp |-> primR Tint 1$m (Vint mult) -* Q rp)
          |-- wp_block tu
                (Rbind "target"%pstring tgt_p (Rbind "guard1"%pstring g1_p
                  (Rbind "mult"%pstring mu_p (Rbind "size"%pstring sz_p
                    (Rbind "idx"%pstring idx_p (Remp (Some this) None Tint))))))
                (tail (tail ss_t1))
                (Kdel_int tgt_p (Kdel_int g1_p (Kdel_int mu_p (Kdel_int sz_p (Kmeth Q)))))).
        { intros sz mu g1 tgt Hms Hsz_b Htgt_b Hg1_b. rewrite Hss_t1; cbn [tail].
          iIntros "(Htgt & Hg1 & Hmu & Hsz & Hidx & HQ)".
          iStep (wp_decl_int_var _ "cur"%pstring "idx"%pstring _ _ idx_p qi idx) with "Hidx";
            [discriminate | reflexivity |].
          iIntros (cur_p) "Hidx Hcur".
          set (c_init := if idx <? 1 then 1 else idx).
          assert (Hcinit_b : 1 <= c_init /\ int_bound c_init)
            by (unfold c_init, int_bound in *; destruct (Z.ltb_spec idx 1); lia).
          assert (Hafter_cur : forall ss_c,
            ss_c =
              [Sdecl [Dvar "guard2"%pstring Tint (Some (Eint 28 Tint))];
               Swhile None (Ebinop Bgt (Ecast Cl2r (Evar "size"%pstring Tint)) (Ecast Cl2r (Evar "cur"%pstring Tint)) Tbool)
                 (Sseq [Sif None None (Ebinop Ble (Ecast Cl2r (Evar "guard2"%pstring Tint)) (Eint 0 Tint) Tbool)
                          (Sseq [Sexpr (Eassign (Evar "cur"%pstring Tint) (Ecast Cl2r (Evar "size"%pstring Tint)) Tint)])
                          (Sseq [Sexpr (Eassign (Evar "guard2"%pstring Tint) (Ebinop Bsub (Ecast Cl2r (Evar "guard2"%pstring Tint)) (Eint 1 Tint) Tint) Tint);
                                 Sdecl [Dvar "half"%pstring Tint (Some (Ebinop Bdiv (Ebinop Bsub (Ecast Cl2r (Evar "size"%pstring Tint)) (Eint 1 Tint) Tint) (Eint 2 Tint) Tint))];
                                 Sif None None (Ebinop Ble (Ecast Cl2r (Evar "half"%pstring Tint)) (Eint 0 Tint) Tbool)
                                   (Sseq [Sexpr (Eassign (Evar "cur"%pstring Tint) (Ecast Cl2r (Evar "size"%pstring Tint)) Tint)])
                                   (Sseq [Sexpr (Eassign (Evar "size"%pstring Tint) (Ecast Cl2r (Evar "half"%pstring Tint)) Tint);
                                          Sexpr (Eassign (Evar "mult"%pstring Tint) (Ebinop Bdiv (Ecast Cl2r (Evar "mult"%pstring Tint)) (Eint 2 Tint) Tint) Tint);
                                          Sif None None (Ebinop Bgt (Ecast Cl2r (Evar "cur"%pstring Tint)) (Ecast Cl2r (Evar "size"%pstring Tint)) Tbool)
                                            (Sseq [Sexpr (Eassign (Evar "cur"%pstring Tint) (Ebinop Bsub (Ecast Cl2r (Evar "cur"%pstring Tint)) (Ecast Cl2r (Evar "size"%pstring Tint)) Tint) Tint)]) Sskip])])]);
               Sif None None (Ebinop Blt (Ecast Cl2r (Evar "mult"%pstring Tint)) (Eint 1 Tint) Tbool)
                 (Sseq [Sexpr (Eassign (Evar "mult"%pstring Tint) (Eint 1 Tint) Tint)]) Sskip;
               Sif None None (Ebinop Bgt (Ecast Cl2r (Evar "mult"%pstring Tint)) (Eint 65536 Tint) Tbool)
                 (Sseq [Sexpr (Eassign (Evar "mult"%pstring Tint) (Eint 65536 Tint) Tint)]) Sskip;
               Sreturn (Some (Ecast Cl2r (Evar "mult"%pstring Tint)))] ->
            cur_p |-> primR Tint 1$m (Vint c_init) **
            tgt_p |-> primR Tint 1$m (Vint tgt) **
            g1_p  |-> primR Tint 1$m (Vint g1) **
            mu_p  |-> primR Tint 1$m (Vint mu) **
            sz_p  |-> primR Tint 1$m (Vint sz) **
            idx_p |-> primR Tint qi$m (Vint idx) **
            (Forall (rp : ptr) (mult : Z),
               [| 1 <= mult <= 65536 |] -*
               idx_p |-> primR Tint qi$m (Vint idx) -*
               rp |-> primR Tint 1$m (Vint mult) -* Q rp)
            |-- wp_block tu
                  (Rbind "cur"%pstring cur_p (Rbind "target"%pstring tgt_p (Rbind "guard1"%pstring g1_p
                    (Rbind "mult"%pstring mu_p (Rbind "size"%pstring sz_p
                      (Rbind "idx"%pstring idx_p (Remp (Some this) None Tint)))))))
                  ss_c
                  (Kdel_int cur_p (Kdel_int tgt_p (Kdel_int g1_p (Kdel_int mu_p (Kdel_int sz_p (Kmeth Q))))))).
          { intros ss_c ->.
            iIntros "(Hcur & Htgt & Hg1 & Hmu & Hsz & Hidx & HQ)".
            iApply (wp_decl_int_const tu); [unfold int_bound; lia|]. iIntros (g2_p) "Hg2".
            assert (Hexit_l2 : forall (sz2 mu2 cur2 g2 : Z),
              1 <= sz2 <= 200000001 -> 0 <= mu2 <= 200000001 ->
              1 <= cur2 <= 2147483647 -> 0 <= g2 <= 28 ->
              g2_p  |-> primR Tint 1$m (Vint g2) **
              cur_p |-> primR Tint 1$m (Vint cur2) **
              tgt_p |-> primR Tint 1$m (Vint tgt) **
              g1_p  |-> primR Tint 1$m (Vint g1) **
              mu_p  |-> primR Tint 1$m (Vint mu2) **
              sz_p  |-> primR Tint 1$m (Vint sz2) **
              idx_p |-> primR Tint qi$m (Vint idx) **
              (Forall (rp : ptr) (mult : Z),
                 [| 1 <= mult <= 65536 |] -*
                 idx_p |-> primR Tint qi$m (Vint idx) -*
                 rp |-> primR Tint 1$m (Vint mult) -* Q rp)
              |-- wp_block tu
                    (Rbind "guard2"%pstring g2_p (Rbind "cur"%pstring cur_p
                      (Rbind "target"%pstring tgt_p (Rbind "guard1"%pstring g1_p
                        (Rbind "mult"%pstring mu_p (Rbind "size"%pstring sz_p
                          (Rbind "idx"%pstring idx_p (Remp (Some this) None Tint))))))))
                    [Sif None None (Ebinop Blt (Ecast Cl2r (Evar "mult"%pstring Tint)) (Eint 1 Tint) Tbool)
                       (Sseq [Sexpr (Eassign (Evar "mult"%pstring Tint) (Eint 1 Tint) Tint)]) Sskip;
                     Sif None None (Ebinop Bgt (Ecast Cl2r (Evar "mult"%pstring Tint)) (Eint 65536 Tint) Tbool)
                       (Sseq [Sexpr (Eassign (Evar "mult"%pstring Tint) (Eint 65536 Tint) Tint)]) Sskip;
                     Sreturn (Some (Ecast Cl2r (Evar "mult"%pstring Tint)))]
                    (Kdel_int g2_p (Kdel_int cur_p (Kdel_int tgt_p
                      (Kdel_int g1_p (Kdel_int mu_p (Kdel_int sz_p (Kmeth Q)))))))).
            { intros sz2 mu2 cur2 g2 Hsz2 Hmu2 Hcur2 Hg2.
              iIntros "(Hg2 & Hcur & Htgt & Hg1 & Hmu & Hsz & Hidx & HQ)".
              set (m_cl1 := if mu2 <? 1 then 1 else mu2).
              assert (Hmcl1 : 1 <= m_cl1 <= 200000001)
                by (unfold m_cl1; destruct (Z.ltb_spec mu2 1); lia).
              set (m_cl2 := if 65536 <? m_cl1 then 65536 else m_cl1).
              assert (Hmcl2 : 1 <= m_cl2 <= 65536)
                by (unfold m_cl2; destruct (Z.ltb_spec 65536 m_cl1); lia).
              assert (Hfin1 : forall ss_f1,
                ss_f1 =
                  [Sif None None (Ebinop Bgt (Ecast Cl2r (Evar "mult"%pstring Tint)) (Eint 65536 Tint) Tbool)
                     (Sseq [Sexpr (Eassign (Evar "mult"%pstring Tint) (Eint 65536 Tint) Tint)]) Sskip;
                   Sreturn (Some (Ecast Cl2r (Evar "mult"%pstring Tint)))] ->
                mu_p  |-> primR Tint 1$m (Vint m_cl1) **
                g2_p  |-> primR Tint 1$m (Vint g2) **
                cur_p |-> primR Tint 1$m (Vint cur2) **
                tgt_p |-> primR Tint 1$m (Vint tgt) **
                g1_p  |-> primR Tint 1$m (Vint g1) **
                sz_p  |-> primR Tint 1$m (Vint sz2) **
                idx_p |-> primR Tint qi$m (Vint idx) **
                (Forall (rp : ptr) (mult : Z),
                   [| 1 <= mult <= 65536 |] -*
                   idx_p |-> primR Tint qi$m (Vint idx) -*
                   rp |-> primR Tint 1$m (Vint mult) -* Q rp)
                |-- wp_block tu
                      (Rbind "guard2"%pstring g2_p (Rbind "cur"%pstring cur_p
                        (Rbind "target"%pstring tgt_p (Rbind "guard1"%pstring g1_p
                          (Rbind "mult"%pstring mu_p (Rbind "size"%pstring sz_p
                            (Rbind "idx"%pstring idx_p (Remp (Some this) None Tint))))))))
                      ss_f1
                      (Kdel_int g2_p (Kdel_int cur_p (Kdel_int tgt_p
                        (Kdel_int g1_p (Kdel_int mu_p (Kdel_int sz_p (Kmeth Q)))))))).
              { intros ss_f1 ->.
                iIntros "(Hmu & Hg2 & Hcur & Htgt & Hg1 & Hsz & Hidx & HQ)".
                assert (Hfin2 :
                  mu_p  |-> primR Tint 1$m (Vint m_cl2) **
                  g2_p  |-> primR Tint 1$m (Vint g2) **
                  cur_p |-> primR Tint 1$m (Vint cur2) **
                  tgt_p |-> primR Tint 1$m (Vint tgt) **
                  g1_p  |-> primR Tint 1$m (Vint g1) **
                  sz_p  |-> primR Tint 1$m (Vint sz2) **
                  idx_p |-> primR Tint qi$m (Vint idx) **
                  (Forall (rp : ptr) (mult : Z),
                     [| 1 <= mult <= 65536 |] -*
                     idx_p |-> primR Tint qi$m (Vint idx) -*
                     rp |-> primR Tint 1$m (Vint mult) -* Q rp)
                  |-- wp_block tu
                        (Rbind "guard2"%pstring g2_p (Rbind "cur"%pstring cur_p
                          (Rbind "target"%pstring tgt_p (Rbind "guard1"%pstring g1_p
                            (Rbind "mult"%pstring mu_p (Rbind "size"%pstring sz_p
                              (Rbind "idx"%pstring idx_p (Remp (Some this) None Tint))))))))
                        [Sreturn (Some (Ecast Cl2r (Evar "mult"%pstring Tint)))]
                        (Kdel_int g2_p (Kdel_int cur_p (Kdel_int tgt_p
                          (Kdel_int g1_p (Kdel_int mu_p (Kdel_int sz_p (Kmeth Q)))))))).
                { iIntros "(Hmu & Hg2 & Hcur & Htgt & Hg1 & Hsz & Hidx & HQ)".
                  iStep (wp_return_int_var _ "mult"%pstring _ _ mu_p 1 m_cl2) with "Hmu";
                    [reflexivity | reflexivity |].
                  iIntros (rp) "Hmu Hrp".
                  iApply (Kdel_int_elim g2_p g2); [done|]. iFrame "Hg2".
                  iApply (Kdel_int_elim cur_p cur2); [done|]. iFrame "Hcur".
                  iApply (Kdel_int_elim tgt_p tgt); [done|]. iFrame "Htgt".
                  iApply (Kdel_int_elim g1_p g1); [done|]. iFrame "Hg1".
                  iApply (Kdel_int_elim mu_p m_cl2); [done|]. iFrame "Hmu".
                  iApply (Kdel_int_elim sz_p sz2); [done|]. iFrame "Hsz".
                  iApply Kmeth_val_ret.
                  iApply ("HQ" $! rp m_cl2 with "[%] Hidx Hrp"); exact Hmcl2. }
                iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (m_cl1 > 65536))
                          (mu_p |-> primR Tint 1$m (Vint m_cl1))) with "Hmu";
                  [intros ?; apply wp_cmp_local_const;
                     [reflexivity | unfold int_bound; lia | unfold int_bound; lia | reflexivity] |].
                iSplit; iIntros (Hc_m2) "Hmu".
                - apply bool_decide_eq_true_1 in Hc_m2.
                  assert (Heq_m2 : m_cl2 = 65536) by (unfold m_cl2; replace (65536 <? m_cl1) with true by lia; reflexivity).
                  iStep (wp_stmt_set_local_const tu _ "mult"%pstring [] _ mu_p m_cl1 65536) with "Hmu";
                    [exact cadical_tu_cpp17 | reflexivity | unfold int_bound; lia |].
                  iIntros "Hmu". iEval (rewrite -Heq_m2) in "Hmu".
                  iApply wp_block_nil. iApply Kseq_elim_normal. iApply Hfin2. iFrame.
                - apply bool_decide_eq_false_1 in Hc_m2.
                  assert (Heq_m2 : m_cl2 = m_cl1) by (unfold m_cl2; replace (65536 <? m_cl1) with false by lia; reflexivity).
                  iEval (rewrite -Heq_m2) in "Hmu". iApply Hfin2. iFrame. }
              iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (mu2 < 1))
                        (mu_p |-> primR Tint 1$m (Vint mu2))) with "Hmu";
                [intros ?; apply wp_cmp_local_const;
                   [reflexivity | unfold int_bound; lia | exact int_bound_1 | reflexivity] |].
              iSplit; iIntros (Hc_m1) "Hmu".
              + apply bool_decide_eq_true_1 in Hc_m1.
                assert (Heq_m1 : m_cl1 = 1) by (unfold m_cl1; replace (mu2 <? 1) with true by lia; reflexivity).
                iStep (wp_stmt_set_local_const tu _ "mult"%pstring [] _ mu_p mu2 1) with "Hmu";
                  [exact cadical_tu_cpp17 | reflexivity | exact int_bound_1 |].
                iIntros "Hmu". iEval (rewrite -Heq_m1) in "Hmu".
                iApply wp_block_nil. iApply Kseq_elim_normal. iApply (Hfin1 _ eq_refl). iFrame.
              + apply bool_decide_eq_false_1 in Hc_m1.
                assert (Heq_m1 : m_cl1 = mu2) by (unfold m_cl1; replace (mu2 <? 1) with false by lia; reflexivity).
                iEval (rewrite -Heq_m1) in "Hmu". iApply (Hfin1 _ eq_refl). iFrame. }
            set (I_l2 := fun (rem2 : nat) =>
              (Exists (sz2 mu2 cur2 g2 : Z),
                 [| 1 <= sz2 <= 200000001 /\ 0 <= mu2 <= 200000001 /\
                    1 <= cur2 <= 2147483647 /\ 0 <= g2 <= 28 /\
                    (rem2 = 0%nat -> sz2 <= cur2) /\
                    (g2 < Z.of_nat rem2 \/ sz2 <= cur2) |] **
                 g2_p  |-> primR Tint 1$m (Vint g2) **
                 cur_p |-> primR Tint 1$m (Vint cur2) **
                 tgt_p |-> primR Tint 1$m (Vint tgt) **
                 g1_p  |-> primR Tint 1$m (Vint g1) **
                 mu_p  |-> primR Tint 1$m (Vint mu2) **
                 sz_p  |-> primR Tint 1$m (Vint sz2) **
                 idx_p |-> primR Tint qi$m (Vint idx) **
                 (Forall (rp : ptr) (mult : Z),
                    [| 1 <= mult <= 65536 |] -*
                    idx_p |-> primR Tint qi$m (Vint idx) -*
                    rp |-> primR Tint 1$m (Vint mult) -* Q rp))%I).
            iApply (wp_block_while_fuel tu _ _ _ _ _ I_l2 29%nat
                      with "[Hg2 Hcur Htgt Hg1 Hmu Hsz Hidx HQ]").
            - (* Base `rem2 = 0`: `sz2 <= cur2` *)
              unfold I_l2.
              iDestruct 1 as (sz2 mu2 cur2 g2 [Hsz2 [Hmu2 [Hcur2 [Hg2 [Hbase2 _]]]]])
                "(Hg2 & Hcur & Htgt & Hg1 & Hmu & Hsz & Hidx & HQ)".
              pose proof (Hbase2 eq_refl) as Hle2.
              iStep (wp_cmp_locals tu _ Bgt "size"%pstring "cur"%pstring sz_p cur_p 1 1 sz2 cur2 false)
                with "Hsz Hcur";
                [reflexivity | reflexivity | unfold int_bound; lia | unfold int_bound; lia |
                 unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
              iIntros (ft2 Hft2) "[Hsz Hcur]". iSplitR; [done|].
              iApply (Hexit_l2 sz2 mu2 cur2 g2 Hsz2 Hmu2 Hcur2 Hg2). iFrame.
            - (* Step `rem2 = S rem2'`: *)
              intros rem2'. unfold I_l2.
              iDestruct 1 as (sz2 mu2 cur2 g2 [Hsz2 [Hmu2 [Hcur2 [Hg2 [Hbase2 Hstep2]]]]])
                "(Hg2 & Hcur & Htgt & Hg1 & Hmu & Hsz & Hidx & HQ)".
              iStep (wp_cmp_locals tu _ Bgt "size"%pstring "cur"%pstring sz_p cur_p 1 1
                        sz2 cur2 (bool_decide (sz2 > cur2))) with "Hsz Hcur";
                [reflexivity | reflexivity | unfold int_bound; lia | unfold int_bound; lia | reflexivity |].
              iIntros (ft2 Hft2) "[Hsz Hcur]".
              destruct (bool_decide (sz2 > cur2)) eqn:Hgt2.
              + apply bool_decide_eq_true_1 in Hgt2.
                assert (Hg2_lt : g2 < Z.of_nat (S rem2')) by lia.
                iExists true. iSplitR; [done|].
                iStep (wp_block_if_seq_r tu _ _ _ _ _ _ (bool_decide (g2 <= 0))
                          (g2_p |-> primR Tint 1$m (Vint g2))) with "Hg2";
                  [intros ?; apply wp_cmp_local_const;
                     [reflexivity | unfold int_bound; lia | exact int_bound_0 | reflexivity] |].
                iSplit; iIntros (Hg2_le) "Hg2".
                * apply bool_decide_eq_true_1 in Hg2_le.
                  iStep (wp_stmt_set_local_var tu _ "cur"%pstring "size"%pstring [] _
                            cur_p sz_p 1 cur2 sz2) with "Hcur Hsz";
                    [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
                  iIntros "Hcur Hsz". iApply wp_block_nil. iApply Kseq_elim_normal.
                  iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
                  unfold I_l2. iExists sz2, mu2, sz2, g2. iFrame. iPureIntro.
                  split; [lia | split; [lia | split; [lia | split; [lia | split; [lia | right; lia]]]]].
                * apply bool_decide_eq_false_1 in Hg2_le.
                  assert (Hg2_pos : 1 <= g2) by lia.
                  iStep (wp_stmt_op_local_const tu _ "guard2"%pstring Bsub _ _ g2_p g2 1 (g2 - 1)) with "Hg2";
                    [exact cadical_tu_cpp17 | reflexivity |
                     unfold int_bound; lia | exact int_bound_1 | unfold int_bound; lia | reflexivity |].
                  iIntros "Hg2".
                  set (half := Z.quot (sz2 - 1) 2).
                  assert (Hsz2_m1 : 0 <= sz2 - 1) by lia.
                  pose proof (z_quot2_bounds (sz2 - 1) Hsz2_m1) as Hhalf_b; fold half in Hhalf_b.
                  iStep (wp_decl_sub_div_local _ "half"%pstring "size"%pstring _ _ sz_p 1 sz2 1 2 half)
                    with "Hsz";
                    [discriminate | reflexivity |
                     unfold int_bound; lia | exact int_bound_1 | unfold int_bound; lia |
                     exact int_bound_2 | unfold int_bound; lia | lia | reflexivity |].
                  iIntros (hf_p) "Hsz Hhf".
                  iStep (wp_block_if_seq_r tu _ _ _ _ _ _ (bool_decide (half <= 0))
                            (hf_p |-> primR Tint 1$m (Vint half))) with "Hhf";
                    [intros ?; apply wp_cmp_local_const;
                       [reflexivity | unfold int_bound; lia | exact int_bound_0 | reflexivity] |].
                  iSplit; iIntros (Hhf_le) "Hhf".
                  -- apply bool_decide_eq_true_1 in Hhf_le.
                     iStep (wp_stmt_set_local_var tu _ "cur"%pstring "size"%pstring [] _
                               cur_p sz_p 1 cur2 sz2) with "Hcur Hsz";
                       [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
                     iIntros "Hcur Hsz".
                     iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                     iApply (Kdel_int_elim hf_p half); [done|]. iFrame "Hhf".
                     iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
                     unfold I_l2. iExists sz2, mu2, sz2, (g2 - 1). iFrame. iPureIntro.
                     split; [lia | split; [lia | split; [lia | split; [lia | split; [lia | right; lia]]]]].
                  -- apply bool_decide_eq_false_1 in Hhf_le.
                     set (mu_n := Z.quot mu2 2).
                     pose proof (z_quot2_bounds mu2 (proj1 Hmu2)) as Hmun_b; fold mu_n in Hmun_b.
                     iStep (wp_stmt_set_local_var tu _ "size"%pstring "half"%pstring _ _
                               sz_p hf_p 1 sz2 half) with "Hsz Hhf";
                       [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
                     iIntros "Hsz Hhf".
                     iStep (wp_stmt_op_local_const tu _ "mult"%pstring Bdiv _ _
                               mu_p mu2 2 mu_n) with "Hmu";
                       [exact cadical_tu_cpp17 | reflexivity |
                        unfold int_bound; lia | exact int_bound_2 | unfold int_bound; lia |
                        split; [lia | reflexivity] |].
                     iIntros "Hmu".
                     iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (cur2 > half))
                               (cur_p |-> primR Tint 1$m (Vint cur2) **
                                sz_p  |-> primR Tint 1$m (Vint half))) with "Hcur Hsz";
                       [intros ?; apply wp_cmp_locals;
                          [reflexivity | reflexivity | unfold int_bound; lia | unfold int_bound; lia | reflexivity] |].
                     iSplit; iIntros (Hc_gt) "[Hcur Hsz]".
                     ++ apply bool_decide_eq_true_1 in Hc_gt.
                        iStep (wp_stmt_op_local_var tu _ "cur"%pstring "size"%pstring Bsub [] _
                                  cur_p sz_p 1 cur2 half (cur2 - half)) with "Hcur Hsz";
                          [exact cadical_tu_cpp17 | reflexivity | reflexivity |
                           unfold int_bound; lia | unfold int_bound; lia | unfold int_bound; lia | reflexivity |].
                        iIntros "Hcur Hsz".
                        iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                        iApply Kseq_elim_normal. iApply wp_block_nil.
                        iApply (Kdel_int_elim hf_p half); [done|]. iFrame "Hhf".
                        iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
                        unfold I_l2. iExists half, mu_n, (cur2 - half), (g2 - 1). iFrame. iPureIntro.
                        split; [lia | split; [lia | split; [lia | split; [lia |
                          split; [intros Heq_z0; lia | left; lia]]]]].
                     ++ apply bool_decide_eq_false_1 in Hc_gt.
                        iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                        iApply (Kdel_int_elim hf_p half); [done|]. iFrame "Hhf".
                        iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
                        unfold I_l2. iExists half, mu_n, cur2, (g2 - 1). iFrame. iPureIntro.
                        split; [lia | split; [lia | split; [lia | split; [lia |
                          split; [intros Heq_z0; lia | left; lia]]]]].
              + apply bool_decide_eq_false_1 in Hgt2.
                iExists false. iSplitR; [done|].
                iApply (Hexit_l2 sz2 mu2 cur2 g2 Hsz2 Hmu2 Hcur2 Hg2). iFrame.
            - (* Establish `I_l2`: *)
              unfold I_l2. iExists sz, mu, c_init, 28. iFrame. iPureIntro.
              unfold int_bound in Hcinit_b.
              split; [lia | split; [lia | split; [lia | split; [lia | split; [intros Heq_z0; lia | left; lia]]]]]. }
          iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (idx < 1))
                    (cur_p |-> primR Tint 1$m (Vint idx))) with "Hcur";
            [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_idx | exact int_bound_1 | reflexivity] |].
          iSplit; iIntros (Hc_cur) "Hcur".
          + apply bool_decide_eq_true_1 in Hc_cur.
            assert (Heq_c : c_init = 1) by (unfold c_init; replace (idx <? 1) with true by lia; reflexivity).
            iStep (wp_stmt_set_local_const tu _ "cur"%pstring [] _ cur_p idx 1) with "Hcur";
              [exact cadical_tu_cpp17 | reflexivity | exact int_bound_1 |].
            iIntros "Hcur". iEval (rewrite -Heq_c) in "Hcur".
            iApply wp_block_nil. iApply Kseq_elim_normal. iApply (Hafter_cur _ eq_refl). iFrame.
          + apply bool_decide_eq_false_1 in Hc_cur.
            assert (Heq_c : c_init = idx) by (unfold c_init; replace (idx <? 1) with false by lia; reflexivity).
            iEval (rewrite -Heq_c) in "Hcur". iApply (Hafter_cur _ eq_refl). iFrame. }
        rewrite Hss_t1 in Hexit_l1; cbn [tail] in Hexit_l1.
        iIntros "(Htgt & Hg1 & Hmu & Hsz & Hidx & HQ)".
        iApply (wp_block_while_fuel tu _ _ _ _ _ I_l1 29%nat
                  with "[Htgt Hg1 Hmu Hsz Hidx HQ]").
        - (* Base `rem1 = 0`: `sz >= tgt` *)
          unfold I_l1.
          iDestruct 1 as (sz mu g1 tgt [Hms [Hsz_b [Htgt_b [_ [Hg1_b [Hbase _]]]]]])
            "(Htgt & Hg1 & Hmu & Hsz & Hidx & HQ)".
          pose proof (Hbase eq_refl) as Hge.
          iStep (wp_cmp_locals tu _ Blt "size"%pstring "target"%pstring sz_p tgt_p 1 1 sz tgt false)
            with "Hsz Htgt";
            [reflexivity | reflexivity | unfold int_bound; lia | unfold int_bound; lia |
             unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
          iIntros (ft1 Hft1) "[Hsz Htgt]". iSplitR; [done|].
          iApply (Hexit_l1 sz mu g1 tgt Hms Hsz_b Htgt_b Hg1_b). iFrame.
        - (* Step `rem1 = S rem1'`: *)
          intros rem1'. unfold I_l1.
          iDestruct 1 as (sz mu g1 tgt [Hms [Hsz_b [Htgt_b [Htgt_or [Hg1_b [Hbase Hstep]]]]]])
            "(Htgt & Hg1 & Hmu & Hsz & Hidx & HQ)".
          iStep (wp_cmp_locals tu _ Blt "size"%pstring "target"%pstring sz_p tgt_p 1 1
                    sz tgt (bool_decide (sz < tgt))) with "Hsz Htgt";
            [reflexivity | reflexivity | unfold int_bound; lia | unfold int_bound; lia | reflexivity |].
          iIntros (ft1 Hft1) "[Hsz Htgt]".
          destruct (bool_decide (sz < tgt)) eqn:Hlt1.
          + apply bool_decide_eq_true_1 in Hlt1.
            assert (Hg1_lt : g1 < Z.of_nat (S rem1')) by lia.
            assert (Htgt_le_1e8 : tgt <= 100000000) by lia.
            iExists true. iSplitR; [done|].
            iStep (wp_block_if_seq_r tu _ _ _ _ _ _ (bool_decide (g1 <= 0))
                      (g1_p |-> primR Tint 1$m (Vint g1))) with "Hg1";
              [intros ?; apply wp_cmp_local_const;
                 [reflexivity | unfold int_bound; lia | exact int_bound_0 | reflexivity] |].
            iSplit; iIntros (Hg1_le) "Hg1".
            * apply bool_decide_eq_true_1 in Hg1_le.
              iStep (wp_stmt_set_local_var tu _ "target"%pstring "size"%pstring [] _
                        tgt_p sz_p 1 tgt sz) with "Htgt Hsz";
                [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
              iIntros "Htgt Hsz". iApply wp_block_nil. iApply Kseq_elim_normal.
              iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
              unfold I_l1. iExists sz, mu, g1, sz. iFrame. iPureIntro.
              split; [lia | split; [lia | split; [lia | split; [right; lia |
                split; [lia | split; [intros _; lia | right; lia]]]]]].
            * apply bool_decide_eq_false_1 in Hg1_le.
              iStep (wp_stmt_op_local_const tu _ "guard1"%pstring Bsub _ _ g1_p g1 1 (g1 - 1)) with "Hg1";
                [exact cadical_tu_cpp17 | reflexivity |
                 unfold int_bound; lia | exact int_bound_1 | unfold int_bound; lia | reflexivity |].
              iIntros "Hg1".
              iStep (wp_stmt_mul_add_local _ "size"%pstring _ _ sz_p 2 sz 1 (2 * sz + 1)) with "Hsz";
                [reflexivity | exact int_bound_2 | unfold int_bound; lia | unfold int_bound; lia |
                 exact int_bound_1 | unfold int_bound; lia | reflexivity |].
              iIntros "Hsz".
              iStep (wp_stmt_op_const_local _ "mult"%pstring Bmul [] _ mu_p 2 mu (2 * mu)) with "Hmu";
                [reflexivity | exact int_bound_2 | unfold int_bound; lia | unfold int_bound; lia | reflexivity |].
              iIntros "Hmu".
              iApply wp_block_nil. iApply Kseq_elim_normal.
              iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
              unfold I_l1. iExists (2 * sz + 1), (2 * mu), (g1 - 1), tgt. iFrame. iPureIntro.
              split; [lia | split; [lia | split; [lia | split; [left; lia |
                split; [lia | split; [intros Heq_z0; lia | left; lia]]]]]].
          + apply bool_decide_eq_false_1 in Hlt1.
            iExists false. iSplitR; [done|].
            iApply (Hexit_l1 sz mu g1 tgt Hms Hsz_b Htgt_b Hg1_b). iFrame.
        - (* Establish `I_l1`: *)
          unfold I_l1. iExists 1, 1, 28, t2. iFrame. iPureIntro.
          split; [lia | split; [lia | split; [lia | split; [left; lia |
            split; [lia | split; [intros Heq_z0; lia | left; lia]]]]]]. }
      rewrite Hss_t1 in Hcont_t2; cbn [tail] in Hcont_t2.
      rewrite Hss_t1.
      iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (t1 > 100000000))
                (tgt_p |-> primR Tint 1$m (Vint t1))) with "Htgt";
        [intros ?; apply wp_cmp_local_const;
           [reflexivity | exact (proj2 Ht1_ge) | unfold int_bound; lia | reflexivity] |].
      iSplit; iIntros (Hc_t2) "Htgt".
      + apply bool_decide_eq_true_1 in Hc_t2.
        assert (Heq_t2 : t2 = 100000000) by (unfold t2; replace (100000000 <? t1) with true by lia; reflexivity).
        iStep (wp_stmt_set_local_const tu _ "target"%pstring [] _ tgt_p t1 100000000) with "Htgt";
          [exact cadical_tu_cpp17 | reflexivity | unfold int_bound; lia |].
        iIntros "Htgt". iEval (rewrite -Heq_t2) in "Htgt".
        iApply wp_block_nil. iApply Kseq_elim_normal. iApply (Hcont_t2 _ eq_refl). iFrame.
      + apply bool_decide_eq_false_1 in Hc_t2.
        assert (Heq_t2 : t2 = t1) by (unfold t2; replace (100000000 <? t1) with false by lia; reflexivity).
        iEval (rewrite -Heq_t2) in "Htgt". iApply (Hcont_t2 _ eq_refl). iFrame. }
    iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (idx < 1))
              (tgt_p |-> primR Tint 1$m (Vint idx))) with "Htgt";
      [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_idx | exact int_bound_1 | reflexivity] |].
    iSplit; iIntros (Hc_t1) "Htgt".
    - apply bool_decide_eq_true_1 in Hc_t1.
      assert (Heq_t1 : t1 = 1) by (unfold t1; replace (idx <? 1) with true by lia; reflexivity).
      iStep (wp_stmt_set_local_const tu _ "target"%pstring [] _ tgt_p idx 1) with "Htgt";
        [exact cadical_tu_cpp17 | reflexivity | exact int_bound_1 |].
      iIntros "Htgt". iEval (rewrite -Heq_t1) in "Htgt".
      iApply wp_block_nil. iApply Kseq_elim_normal. iApply (Hcont_t1 _ eq_refl). iFrame.
    - apply bool_decide_eq_false_1 in Hc_t1.
      assert (Heq_t1 : t1 = idx) by (unfold t1; replace (idx <? 1) with false by lia; reflexivity).
      iEval (rewrite -Heq_t1) in "Htgt". iApply (Hcont_t1 _ eq_refl). iFrame.
  Qed.

  (* ======================================================================== *)
  (** *** 3b. `CdclKernel::restart()`                                         *)
  (* ======================================================================== *)

  Theorem wp_m_restart (this : ptr) (F_orig : SatModel.cnf) (kd0 : KernelData)
      (Q : ptr -> epred) :
    kernel_stateR this 1 F_orig kd0 **
    (Forall (rp : ptr) (kd' : KernelData),
       [| kd'.(kd_core).(kc_max_var)    = kd0.(kd_core).(kc_max_var) /\
          kd'.(kd_core).(kc_unsat)      = kd0.(kd_core).(kc_unsat) /\
          kd'.(kd_core).(kc_level)      = 0 /\
          kd'.(kd_heur).(kh_restarts_rem) = kd0.(kd_heur).(kh_restarts_rem) /\
          F_irred_of kd' = F_irred_of kd0 |] -*
       kernel_stateR this 1 F_orig kd' -*
       rp |-> primR Tvoid 1$m Vvoid -*
       Q rp)
    |-- wp_method tu m_restart [this] Q.
  Proof.
    apply (wp_method_block0 tu kernel_cls QM Tvoid _ this); [reflexivity|].
    unfold kernel_stateR, kernel_rawR.
    iIntros "(_ & [[(Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext) %Hinv] HQ])".
    set (c0 := kd0.(kd_core)).
    set (h0 := kd0.(kd_heur)).
    set (NC := kd0.(kd_db).(kdb_num_clauses)).
    pose proof (kinv_core F_orig kd0 Hinv) as Hcwf0; fold c0 NC in Hcwf0.
    pose proof (kinv_heur F_orig kd0 Hinv) as Hhwf0; fold c0 h0 in Hhwf0.
    pose proof (cwf_lvl_bnd _ _ Hcwf0) as Hlvl0_b.
    pose proof (hwf_ridx_bnd _ _ Hhwf0) as Hridx_b.
    pose proof (hwf_confl_bnd _ _ Hhwf0) as Hconfl_b.
    (* 1. `this->backtrack(0);` *)
    iStep (wp_expr_mcall1_const _ fn_backtrack m_backtrack _ _ this 1 0
              (coreR this 1 c0)
              (Exists c1 : CoreData,
                 [| CoreWF NC c1 /\
                    c1.(kc_max_var) = c0.(kc_max_var) /\
                    c1.(kc_unsat)   = c0.(kc_unsat) /\
                    c1.(kc_level)   = 0 /\
                    (forall v : Z, elim_of_core c1 v = elim_of_core c0 v) /\
                    (forall v : Z, vlevel_of_core c1 v = vlevel_of_core c0 v) /\
                    level0_trail_lits c1 = level0_trail_lits c0 /\
                    (0 < c0.(kc_level) ->
                       c1.(kc_trail_sz) = control_of_core c0 (0 + 1) /\
                       (forall idx : Z, 0 <= idx < c1.(kc_trail_sz) ->
                          z_nth c1.(l_trail) idx 0 = z_nth c0.(l_trail) idx 0 /\
                          vreason_of_core c1 (SatModel.lit_var (z_nth c0.(l_trail) idx 0)) =
                          vreason_of_core c0 (SatModel.lit_var (z_nth c0.(l_trail) idx 0)) /\
                          control_of_core c1 (vlevel_of_core c0 (SatModel.lit_var (z_nth c0.(l_trail) idx 0))) =
                          control_of_core c0 (vlevel_of_core c0 (SatModel.lit_var (z_nth c0.(l_trail) idx 0)))) /\
                       (forall l : Z, CdclModel.valid_lit_n c0.(kc_max_var) l ->
                          assign_of_core c0 l <> 0 ->
                          vtrail_of_core c0 (SatModel.lit_var l) < c1.(kc_trail_sz) ->
                          assign_of_core c1 l = assign_of_core c0 l /\
                          vtrail_of_core c1 (SatModel.lit_var l) = vtrail_of_core c0 (SatModel.lit_var l))) |] **
                 this |-> structR kernel_cls 1$m **
                 coreR this 1 c1))
      with "Hst Hcore";
      [reflexivity | exact int_bound_0 | exact m_backtrack_in_tu | reflexivity | done | |].
    - intros p1 Qm. iIntros "(Hst & Hp1 & Hcore & HQm)".
      iApply (wp_m_backtrack this p1 1 1 NC 0 c0 with "[$Hst $Hcore $Hp1 HQm]");
        [exact Hcwf0 | lia |].
      iIntros (rp c1) "(%Hcwf1 & %Hmv1 & %Hu1 & %Hl1 & _ & %Hel1 & %Hvl1 & %Hl0_1 & _ & %Hlt1) Hst Hcore Hp1 Hrp".
      iApply ("HQm" with "Hp1 [Hst Hcore] Hrp").
      iExists c1. iFrame "Hst Hcore". iPureIntro.
      refine (conj Hcwf1 (conj Hmv1 (conj Hu1 (conj Hl1 (conj Hel1 (conj Hvl1 (conj Hl0_1 Hlt1))))))).
    - iDestruct 1 as (c1 (Hcwf1 & Hmv1 & Hu1 & Hl1 & Hel1 & Hvl1 & Hl0_1 & Hlt1)) "[Hst Hcore]".
      assert (Hbt_bnd : 0 <= 0 <= c0.(kc_level)) by lia.
      destruct (kernel_backtrack_preserves_inv F_orig kd0 0 c1 Hinv Hbt_bnd
                  (or_introl eq_refl) Hcwf1 Hmv1 Hu1 Hl1 Hel1 Hvl1 Hl0_1 Hlt1)
        as [HF_eq1 Hinv1].
      (* 2. `int lu = this->compute_luby(this->restart_idx);` *)
      unfold heurR.
      iDestruct "Hheur" as "(Hcf & Hridx & Hnres & Hnred & Hninp & Hrrem & Hbump & Hstmp & Hps & Hpa & Hpls & Hplr & Hls & Hla & Hlls & Hllr)".
      iStep (wp_decl_mcall1_field_ex _ "lu"%pstring "restart_idx"%pstring
                fn_compute_luby m_compute_luby _ _ this 1 1 h0.(kh_restart_idx) emp
                (fun lu =>
                   [| 1 <= lu <= 65536 |] **
                   this |-> structR kernel_cls 1$m **
                   this ,, _field (Field kernel_cls (field_name.Id "restart_idx")) |-> primR Tint 1$m (Vint h0.(kh_restart_idx))))
        with "Hst Hridx";
        [reflexivity | exact m_compute_luby_in_tu | reflexivity | done | |].
      + intros p1 Qm. iIntros "(Hst & Hp1 & Hridx & _ & HQm)".
        iApply (wp_m_compute_luby this p1 1 h0.(kh_restart_idx) with "[$Hp1 Hst Hridx HQm]");
          [unfold int_bound; lia|].
        iIntros (rp lu Hlu_b) "Hp1 Hrp".
        iApply ("HQm" $! rp lu with "Hp1 [$Hst $Hridx] Hrp"); iPureIntro; exact Hlu_b.
      + iSplitR; [done|].
        iIntros (lu_p lu) "[%Hlu_b [Hst Hridx]] Hlu".
        (* 3. `if (this->restart_idx < 100000000) this->restart_idx = this->restart_idx + 1;` *)
        set (ridx' := if h0.(kh_restart_idx) <? 100000000 then h0.(kh_restart_idx) + 1 else h0.(kh_restart_idx)).
        assert (Hridx'_b : 1 <= ridx' <= 100000000)
          by (unfold ridx'; destruct (Z.ltb_spec h0.(kh_restart_idx) 100000000); lia).
        assert (Hcont_ridx : forall ss_r,
          ss_r =
            [Sdecl [Dvar "delta"%pstring Tint (Some (Ebinop Bmul (Eint 64 Tint) (Ecast Cl2r (Evar "lu"%pstring Tint)) Tint))];
             Sif None None (Ebinop Blt (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "conflicts") false Tint)) (Eint 1000000000 Tint) Tbool)
               (Sseq [Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "next_restart") false Tint)
                        (Ebinop Badd (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "conflicts") false Tint))
                                     (Ecast Cl2r (Evar "delta"%pstring Tint)) Tint) Tint)]) Sskip] ->
          this ,, _field (Field kernel_cls (field_name.Id "restart_idx")) |-> primR Tint 1$m (Vint ridx') **
          this ,, _field (Field kernel_cls (field_name.Id "conflicts"))   |-> primR Tint 1$m (Vint h0.(kh_conflicts)) **
          this ,, _field (Field kernel_cls (field_name.Id "next_restart")) |-> primR Tint 1$m (Vint h0.(kh_next_restart)) **
          this |-> structR kernel_cls 1$m **
          lu_p |-> primR Tint 1$m (Vint lu) **
          coreR this 1 c1 **
          this ,, _field (Field kernel_cls (field_name.Id "next_reduce"))   |-> primR Tint 1$m (Vint h0.(kh_next_reduce)) **
          this ,, _field (Field kernel_cls (field_name.Id "next_inprobe"))  |-> primR Tint 1$m (Vint h0.(kh_next_inprobe)) **
          this ,, _field (Field kernel_cls (field_name.Id "restarts_rem"))  |-> primR Tint 1$m (Vint h0.(kh_restarts_rem)) **
          this ,, _field (Field kernel_cls (field_name.Id "bump_tick"))     |-> primR Tint 1$m (Vint h0.(kh_bump_tick)) **
          this ,, _field (Field kernel_cls (field_name.Id "stamp_counter")) |-> primR Tint 1$m (Vint h0.(kh_stamp_counter)) **
          this ,, _field (Field kernel_cls (field_name.Id "var_seen"))      |-> primR (Tptr Tint) 1$m (Vptr h0.(p_vseen)) **
          this ,, _field (Field kernel_cls (field_name.Id "var_activity"))  |-> primR (Tptr Tint) 1$m (Vptr h0.(p_vact)) **
          this ,, _field (Field kernel_cls (field_name.Id "lvl_stamp_buf")) |-> primR (Tptr Tint) 1$m (Vptr h0.(p_lstamp)) **
          this ,, _field (Field kernel_cls (field_name.Id "learnt_buf"))    |-> primR (Tptr Tint) 1$m (Vptr h0.(p_learnt)) **
          int_arrR 1 h0.(p_vseen)  h0.(l_vseen) **
          int_arrR 1 h0.(p_vact)   h0.(l_vact) **
          int_arrR 1 h0.(p_lstamp) h0.(l_lstamp) **
          int_arrR 1 h0.(p_learnt) h0.(l_learnt) **
          dbR this 1 kd0.(kd_db) **
          watchR this 1 kd0.(kd_watch) **
          occR this 1 kd0.(kd_occ) **
          extR this 1 kd0.(kd_ext) **
          (Forall (rp : ptr) (kd' : KernelData),
             [| kd'.(kd_core).(kc_max_var)    = kd0.(kd_core).(kc_max_var) /\
                kd'.(kd_core).(kc_unsat)      = kd0.(kd_core).(kc_unsat) /\
                kd'.(kd_core).(kc_level)      = 0 /\
                kd'.(kd_heur).(kh_restarts_rem) = kd0.(kd_heur).(kh_restarts_rem) /\
                F_irred_of kd' = F_irred_of kd0 |] -*
             kernel_stateR this 1 F_orig kd' -*
             rp |-> primR Tvoid 1$m Vvoid -* Q rp)
          |-- wp_block tu
                (Rbind "lu"%pstring lu_p (Remp (Some this) None Tvoid))
                ss_r
                (Kdel_int lu_p (Kmeth Q))).
        { intros ss_r ->.
          iIntros "(Hridx & Hcf & Hnres & Hst & Hlu & Hcore & Hnred & Hninp & Hrrem & Hbump & Hstmp & Hps & Hpa & Hpls & Hplr & Hls & Hla & Hlls & Hllr & Hdb & Hwatch & Hocc & Hext & HQ)".
          (* 4. `int delta = 64 * lu;` *)
          set (delta := 64 * lu).
          iStep (wp_decl_int_op_const_var _ "delta"%pstring "lu"%pstring Bmul _ _ lu_p 1 64 lu delta)
            with "Hlu";
            [discriminate | reflexivity | unfold int_bound; lia | unfold int_bound; lia |
             unfold delta, int_bound; lia | reflexivity |].
          iIntros (dl_p) "Hlu Hdl".
          (* 5. `if (this->conflicts < 1000000000) this->next_restart = this->conflicts + delta;` *)
          set (nres' := if h0.(kh_conflicts) <? 1000000000 then h0.(kh_conflicts) + delta else h0.(kh_next_restart)).
          assert (Hnres'_b : 0 <= nres' <= 1100000000)
            by (pose proof (hwf_nres_bnd _ _ Hhwf0); unfold nres', delta;
                destruct (Z.ltb_spec h0.(kh_conflicts) 1000000000); lia).
          set (h' :=
            {| kh_conflicts     := h0.(kh_conflicts);
               kh_restart_idx   := ridx';
               kh_next_restart  := nres';
               kh_next_reduce   := h0.(kh_next_reduce);
               kh_next_inprobe  := h0.(kh_next_inprobe);
               kh_restarts_rem  := h0.(kh_restarts_rem);
               kh_bump_tick     := h0.(kh_bump_tick);
               kh_stamp_counter := h0.(kh_stamp_counter);
               p_vseen  := h0.(p_vseen);  l_vseen  := h0.(l_vseen);
               p_vact   := h0.(p_vact);   l_vact   := h0.(l_vact);
               p_lstamp := h0.(p_lstamp); l_lstamp := h0.(l_lstamp);
               p_learnt := h0.(p_learnt); l_learnt := h0.(l_learnt) |}).
          set (kd' :=
            {| kd_core  := c1;
               kd_heur  := h';
               kd_db    := kd0.(kd_db);
               kd_watch := kd0.(kd_watch);
               kd_occ   := kd0.(kd_occ);
               kd_ext   := kd0.(kd_ext) |}).
          assert (Hinv' : KernelInv F_orig kd').
          { constructor; simpl.
            - exact Hcwf1.
            - rewrite Hmv1; constructor; simpl; try exact Hridx'_b; try exact Hnres'_b;
                [exact (hwf_confl_bnd _ _ Hhwf0) | exact (hwf_nred_bnd _ _ Hhwf0) |
                 exact (hwf_ninp_bnd _ _ Hhwf0)  | exact (hwf_rrem_bnd _ _ Hhwf0) |
                 exact (hwf_bump_bnd _ _ Hhwf0)  | exact (hwf_stmp_bnd _ _ Hhwf0) |
                 exact (hwf_len_vseen _ _ Hhwf0) | exact (hwf_len_vact _ _ Hhwf0) |
                 exact (hwf_len_lstamp _ _ Hhwf0)| exact (hwf_len_learnt _ _ Hhwf0) |
                 exact (hwf_vseen_zero _ _ Hhwf0)| exact (hwf_ib_vact _ _ Hhwf0) |
                 exact (hwf_ib_lstamp _ _ Hhwf0) | exact (hwf_ib_learnt _ _ Hhwf0)].
            - exact (kinv_db F_orig _ Hinv1).
            - exact (kinv_watch F_orig _ Hinv1).
            - exact (kinv_occ F_orig _ Hinv1).
            - exact (kinv_ext F_orig _ Hinv1).
            - destruct (kinv_sem F_orig _ Hinv1) as [Hku Hka]; constructor; [exact Hku | exact Hka]. }
          iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (h0.(kh_conflicts) < 1000000000))
                    (this ,, _field (Field kernel_cls (field_name.Id "conflicts")) |-> primR Tint 1$m (Vint h0.(kh_conflicts)) **
                     this |-> structR kernel_cls 1$m))
            with "Hcf Hst";
            [intros ?; apply wp_cmp_field_const;
               [reflexivity | unfold int_bound; lia | unfold int_bound; lia | reflexivity] |].
          iSplit; iIntros (Hcf_lt) "[Hcf Hst]".
          - apply bool_decide_eq_true_1 in Hcf_lt.
            assert (Heq_nr : nres' = h0.(kh_conflicts) + delta)
              by (unfold nres'; replace (kh_conflicts h0 <? 1000000000) with true by lia; reflexivity).
            iStep (wp_stmt_set_field_field_var _ kernel_cls "next_restart"%pstring "conflicts"%pstring "delta"%pstring Badd [] _
                      this dl_p 1 1 1 h0.(kh_next_restart) h0.(kh_conflicts) delta (h0.(kh_conflicts) + delta))
              with "Hnres Hcf Hst Hdl";
              [reflexivity | reflexivity |
               pose proof (hwf_confl_bnd _ _ Hhwf0); unfold int_bound; lia |
               unfold delta, int_bound; lia | unfold delta, int_bound; lia | reflexivity |].
            iIntros "Hnres Hcf Hst Hdl". iEval (rewrite -Heq_nr) in "Hnres".
            iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
            iApply (Kdel_int_elim dl_p delta); [done|]. iFrame "Hdl".
            iApply (Kdel_int_elim lu_p lu); [done|]. iFrame "Hlu".
            iApply Kmeth_void_direct. iIntros (rp) "Hrp".
            iApply ("HQ" $! rp kd' with "[%] [Hst Hcore Hcf Hridx Hnres Hnred Hninp Hrrem Hbump Hstmp Hps Hpa Hpls Hplr Hls Hla Hlls Hllr Hdb Hwatch Hocc Hext] Hrp").
            + refine (conj Hmv1 (conj Hu1 (conj Hl1 (conj eq_refl HF_eq1)))).
            + unfold kernel_stateR, kernel_rawR, heurR; simpl; iFrame. iPureIntro; exact Hinv'.
          - apply bool_decide_eq_false_1 in Hcf_lt.
            assert (Heq_nr : nres' = h0.(kh_next_restart))
              by (unfold nres'; replace (kh_conflicts h0 <? 1000000000) with false by lia; reflexivity).
            iEval (rewrite -Heq_nr) in "Hnres".
            iApply wp_block_nil.
            iApply (Kdel_int_elim dl_p delta); [done|]. iFrame "Hdl".
            iApply (Kdel_int_elim lu_p lu); [done|]. iFrame "Hlu".
            iApply Kmeth_void_direct. iIntros (rp) "Hrp".
            iApply ("HQ" $! rp kd' with "[%] [Hst Hcore Hcf Hridx Hnres Hnred Hninp Hrrem Hbump Hstmp Hps Hpa Hpls Hplr Hls Hla Hlls Hllr Hdb Hwatch Hocc Hext] Hrp").
            + refine (conj Hmv1 (conj Hu1 (conj Hl1 (conj eq_refl HF_eq1)))).
            + unfold kernel_stateR, kernel_rawR, heurR; simpl; iFrame. iPureIntro; exact Hinv'. }
        iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (h0.(kh_restart_idx) < 100000000))
                  (this ,, _field (Field kernel_cls (field_name.Id "restart_idx")) |-> primR Tint 1$m (Vint h0.(kh_restart_idx)) **
                   this |-> structR kernel_cls 1$m))
          with "Hridx Hst";
          [intros ?; apply wp_cmp_field_const;
             [reflexivity | unfold int_bound; lia | unfold int_bound; lia | reflexivity] |].
        iSplit; iIntros (Hr_lt) "[Hridx Hst]".
        * apply bool_decide_eq_true_1 in Hr_lt.
          assert (Heq_ri : ridx' = h0.(kh_restart_idx) + 1)
            by (unfold ridx'; replace (kh_restart_idx h0 <? 100000000) with true by lia; reflexivity).
          iStep (wp_stmt_op_field_const tu _ kernel_cls "restart_idx"%pstring Badd [] _
                    this 1 h0.(kh_restart_idx) 1 (h0.(kh_restart_idx) + 1))
            with "Hridx Hst";
            [exact cadical_tu_cpp17 | reflexivity |
             unfold int_bound; lia | exact int_bound_1 | unfold int_bound; lia | reflexivity |].
          iIntros "Hridx Hst". iEval (rewrite -Heq_ri) in "Hridx".
          iApply wp_block_nil. iApply Kseq_elim_normal. iApply (Hcont_ridx _ eq_refl). iFrame.
        * apply bool_decide_eq_false_1 in Hr_lt.
          assert (Heq_ri : ridx' = h0.(kh_restart_idx))
            by (unfold ridx'; replace (kh_restart_idx h0 <? 100000000) with false by lia; reflexivity).
          iEval (rewrite -Heq_ri) in "Hridx". iApply (Hcont_ridx _ eq_refl). iFrame.
  Qed.

  (* ======================================================================== *)
  (** *** 3c. `CdclKernel::reduce_learned()`                                  *)
  (* ======================================================================== *)

  Theorem wp_m_reduce_learned (this : ptr) (F_orig : SatModel.cnf) (kd0 : KernelData)
      (Q : ptr -> epred) :
    kernel_stateR this 1 F_orig kd0 **
    (Forall (rp : ptr) (kd' : KernelData),
       [| kd'.(kd_core).(kc_max_var)    = kd0.(kd_core).(kc_max_var) /\
          kd'.(kd_core).(kc_unsat)      = kd0.(kd_core).(kc_unsat) /\
          kd'.(kd_core).(kc_level)      = kd0.(kd_core).(kc_level) /\
          kd'.(kd_heur).(kh_restarts_rem) = kd0.(kd_heur).(kh_restarts_rem) /\
          F_irred_of kd' = F_irred_of kd0 /\
          kernel_cdcl_rank kd'   = kernel_cdcl_rank kd0 /\
          kernel_solver_fuel kd' = kernel_solver_fuel kd0 |] -*
       kernel_stateR this 1 F_orig kd' -*
       rp |-> primR Tvoid 1$m Vvoid -*
       Q rp)
    |-- wp_method tu m_reduce_learned [this] Q.
  Proof.
    apply (wp_method_block0 tu kernel_cls QM Tvoid _ this); [reflexivity|].
    unfold kernel_stateR, kernel_rawR.
    iIntros "(_ & [[(Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext) %Hinv] HQ])".
    (* 1. `this->compact_clauses(false);` *)
    iStep (wp_expr_mcall1_bool_const _ fn_compact_clauses m_compact_clauses _ _ this 1 false
              (coreR this 1 kd0.(kd_core) ** heurR this 1 kd0.(kd_heur) **
               dbR this 1 kd0.(kd_db) ** watchR this 1 kd0.(kd_watch) **
               occR this 1 kd0.(kd_occ) ** extR this 1 kd0.(kd_ext) **
               [| KernelInv F_orig kd0 |])
              (Exists kd1 : KernelData,
                 [| kd1.(kd_core).(kc_max_var) = kd0.(kd_core).(kc_max_var) /\
                    kd1.(kd_core).(kc_unsat)   = kd0.(kd_core).(kc_unsat) /\
                    kd1.(kd_core).(kc_level)   = kd0.(kd_core).(kc_level) /\
                    kd1.(kd_heur)              = kd0.(kd_heur) /\
                    F_irred_of kd1             = F_irred_of kd0 /\
                    kernel_cdcl_rank kd1       = kernel_cdcl_rank kd0 /\
                    kernel_solver_fuel kd1     = kernel_solver_fuel kd0 |] **
                 kernel_stateR this 1 F_orig kd1))
      with "Hst Hcore Hheur Hdb Hwatch Hocc Hext";
      [reflexivity | exact m_compact_clauses_in_tu | reflexivity | done | |].
    - intros p1 Qm. iIntros "(Hst & Hp1 & (Hcore & Hheur & Hdb & Hwatch & Hocc & Hext & %Hinv0) & HQm)".
      iApply (wp_m_compact_clauses this p1 1 F_orig kd0 false
                with "[Hst Hcore Hheur Hdb Hwatch Hocc Hext $Hp1 HQm]").
      + iSplitL "Hst Hcore Hheur Hdb Hwatch Hocc Hext".
        * unfold kernel_stateR, kernel_rawR; iFrame; iPureIntro; exact Hinv0.
        * iIntros (rp kd1) "(%Hmv & %Hu & %Hl & _ & _ & _ & _ & _ & _ & %Hh & _ & _ & %HF & %Hrk & %Hfu & _) Hks1 Hp1 Hrp".
          iApply ("HQm" with "Hp1 [Hks1] Hrp").
          iExists kd1; iFrame "Hks1"; iPureIntro.
          refine (conj Hmv (conj Hu (conj Hl (conj Hh (conj HF (conj Hrk Hfu)))))).
    - iSplitR; [iPureIntro; exact Hinv|].
      iDestruct 1 as (kd1 (Hmv1 & Hu1 & Hl1 & Hh1 & HF1 & Hrk1 & Hfu1)) "[Hraw1 %Hinv1]".
      unfold kernel_rawR, heurR.
      iDestruct "Hraw1" as "(Hst & Hcore & (Hcf & Hridx & Hnres & Hnred & Hninp & Hrrem & Hbump & Hstmp & Hps & Hpa & Hpls & Hplr & Hls & Hla & Hlls & Hllr) & Hdb & Hwatch & Hocc & Hext)".
      set (h1 := kd1.(kd_heur)).
      pose proof (kinv_heur F_orig kd1 Hinv1) as Hhwf1; fold h1 in Hhwf1.
      pose proof (hwf_confl_bnd _ _ Hhwf1) as Hcf_b.
      pose proof (hwf_nred_bnd _ _ Hhwf1) as Hnr_b.
      (* 2. `if (this->conflicts < 1000000000) this->next_reduce = this->conflicts + 2500;` *)
      set (nred' := if h1.(kh_conflicts) <? 1000000000 then h1.(kh_conflicts) + 2500 else h1.(kh_next_reduce)).
      assert (Hnred'_b : 0 <= nred' <= 1100000000)
        by (unfold nred'; destruct (Z.ltb_spec h1.(kh_conflicts) 1000000000); lia).
      set (h' :=
        {| kh_conflicts     := h1.(kh_conflicts);
           kh_restart_idx   := h1.(kh_restart_idx);
           kh_next_restart  := h1.(kh_next_restart);
           kh_next_reduce   := nred';
           kh_next_inprobe  := h1.(kh_next_inprobe);
           kh_restarts_rem  := h1.(kh_restarts_rem);
           kh_bump_tick     := h1.(kh_bump_tick);
           kh_stamp_counter := h1.(kh_stamp_counter);
           p_vseen  := h1.(p_vseen);  l_vseen  := h1.(l_vseen);
           p_vact   := h1.(p_vact);   l_vact   := h1.(l_vact);
           p_lstamp := h1.(p_lstamp); l_lstamp := h1.(l_lstamp);
           p_learnt := h1.(p_learnt); l_learnt := h1.(l_learnt) |}).
      set (kd' :=
        {| kd_core  := kd1.(kd_core);
           kd_heur  := h';
           kd_db    := kd1.(kd_db);
           kd_watch := kd1.(kd_watch);
           kd_occ   := kd1.(kd_occ);
           kd_ext   := kd1.(kd_ext) |}).
      assert (Hinv' : KernelInv F_orig kd').
      { constructor; simpl.
        - exact (kinv_core F_orig kd1 Hinv1).
        - constructor; simpl; try exact Hnred'_b;
            [exact (hwf_confl_bnd _ _ Hhwf1) | exact (hwf_ridx_bnd _ _ Hhwf1) |
             exact (hwf_nres_bnd _ _ Hhwf1)  | exact (hwf_ninp_bnd _ _ Hhwf1) |
             exact (hwf_rrem_bnd _ _ Hhwf1)  | exact (hwf_bump_bnd _ _ Hhwf1) |
             exact (hwf_stmp_bnd _ _ Hhwf1)  | exact (hwf_len_vseen _ _ Hhwf1) |
             exact (hwf_len_vact _ _ Hhwf1)  | exact (hwf_len_lstamp _ _ Hhwf1) |
             exact (hwf_len_learnt _ _ Hhwf1)| exact (hwf_vseen_zero _ _ Hhwf1) |
             exact (hwf_ib_vact _ _ Hhwf1)   | exact (hwf_ib_lstamp _ _ Hhwf1) |
             exact (hwf_ib_learnt _ _ Hhwf1)].
        - exact (kinv_db F_orig kd1 Hinv1).
        - exact (kinv_watch F_orig kd1 Hinv1).
        - exact (kinv_occ F_orig kd1 Hinv1).
        - exact (kinv_ext F_orig kd1 Hinv1).
        - destruct (kinv_sem F_orig kd1 Hinv1) as [Hku Hka]; constructor; [exact Hku | exact Hka]. }
      assert (Hpost_pure :
        kd'.(kd_core).(kc_max_var)    = kd0.(kd_core).(kc_max_var) /\
        kd'.(kd_core).(kc_unsat)      = kd0.(kd_core).(kc_unsat) /\
        kd'.(kd_core).(kc_level)      = kd0.(kd_core).(kc_level) /\
        kd'.(kd_heur).(kh_restarts_rem) = kd0.(kd_heur).(kh_restarts_rem) /\
        F_irred_of kd' = F_irred_of kd0 /\
        kernel_cdcl_rank kd'   = kernel_cdcl_rank kd0 /\
        kernel_solver_fuel kd' = kernel_solver_fuel kd0).
      { unfold kd', h', F_irred_of, kernel_cdcl_rank, kernel_solver_fuel in *; simpl.
        fold h1.
        refine (conj Hmv1 (conj Hu1 (conj Hl1 (conj (f_equal kh_restarts_rem Hh1) (conj HF1 (conj Hrk1 Hfu1)))))). }
      iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (h1.(kh_conflicts) < 1000000000))
                (this ,, _field (Field kernel_cls (field_name.Id "conflicts")) |-> primR Tint 1$m (Vint h1.(kh_conflicts)) **
                 this |-> structR kernel_cls 1$m))
        with "Hcf Hst";
        [intros ?; apply wp_cmp_field_const;
           [reflexivity | unfold int_bound; lia | unfold int_bound; lia | reflexivity] |].
      iSplit; iIntros (Hcf_lt) "[Hcf Hst]".
      + apply bool_decide_eq_true_1 in Hcf_lt.
        assert (Heq_nr : nred' = h1.(kh_conflicts) + 2500)
          by (unfold nred'; replace (kh_conflicts h1 <? 1000000000) with true by lia; reflexivity).
        iStep (wp_stmt_set_field_field_const _ kernel_cls "next_reduce"%pstring "conflicts"%pstring Badd [] _
                  this 1 1 h1.(kh_next_reduce) h1.(kh_conflicts) 2500 (h1.(kh_conflicts) + 2500))
          with "Hnred Hcf Hst";
          [reflexivity | unfold int_bound; lia | unfold int_bound; lia | unfold int_bound; lia | reflexivity |].
        iIntros "Hnred Hcf Hst". iEval (rewrite -Heq_nr) in "Hnred".
        iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
        iApply Kmeth_void_direct. iIntros (rp) "Hrp".
        iApply ("HQ" $! rp kd' with "[%] [Hst Hcore Hcf Hridx Hnres Hnred Hninp Hrrem Hbump Hstmp Hps Hpa Hpls Hplr Hls Hla Hlls Hllr Hdb Hwatch Hocc Hext] Hrp");
          [exact Hpost_pure | unfold kernel_stateR, kernel_rawR, heurR; simpl; iFrame; iPureIntro; exact Hinv'].
      + apply bool_decide_eq_false_1 in Hcf_lt.
        assert (Heq_nr : nred' = h1.(kh_next_reduce))
          by (unfold nred'; replace (kh_conflicts h1 <? 1000000000) with false by lia; reflexivity).
        iEval (rewrite -Heq_nr) in "Hnred".
        iApply wp_block_nil. iApply Kmeth_void_direct. iIntros (rp) "Hrp".
        iApply ("HQ" $! rp kd' with "[%] [Hst Hcore Hcf Hridx Hnres Hnred Hninp Hrrem Hbump Hstmp Hps Hpa Hpls Hplr Hls Hla Hlls Hllr Hdb Hwatch Hocc Hext] Hrp");
          [exact Hpost_pure | unfold kernel_stateR, kernel_rawR, heurR; simpl; iFrame; iPureIntro; exact Hinv'].
  Qed.

  (* ======================================================================== *)
  (** *** 3d. `CdclKernel::decide()`                                          *)
  (* ======================================================================== *)

  Theorem wp_m_decide (this : ptr) (F_orig : SatModel.cnf) (kd0 : KernelData)
      (Q : ptr -> epred) :
    kd0.(kd_core).(kc_unsat) = false ->
    kernel_stateR this 1 F_orig kd0 **
    (Forall (rp : ptr) (ret : Z) (kd' : KernelData),
       [| (ret = 0 /\ kd' = kd0 /\
           kd0.(kd_core).(kc_trail_sz) + kd0.(kd_core).(kc_eliminated_vars) =
             kd0.(kd_core).(kc_max_var)) \/
          (ret <> 0 /\
           kd'.(kd_core).(kc_max_var)      = kd0.(kd_core).(kc_max_var) /\
           kd'.(kd_core).(kc_unsat)        = false /\
           kd'.(kd_heur).(kh_restarts_rem) = kd0.(kd_heur).(kh_restarts_rem) /\
           F_irred_of kd' = F_irred_of kd0 /\
           (kernel_solver_fuel kd' < kernel_solver_fuel kd0)%nat) |] -*
       kernel_stateR this 1 F_orig kd' -*
       rp |-> primR Tint 1$m (Vint ret) -*
       Q rp)
    |-- wp_method tu m_decide [this] Q.
  Proof.
    intros Hnu.
    apply (wp_method_block0 tu kernel_cls QM Tint _ this); [reflexivity|].
    unfold kernel_stateR, kernel_rawR.
    iIntros "(_ & [[(Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext) %Hinv] HQ])".
    set (c0 := kd0.(kd_core)).
    set (h0 := kd0.(kd_heur)).
    set (N  := c0.(kc_max_var)).
    set (NC := kd0.(kd_db).(kdb_num_clauses)).
    pose proof (kinv_core F_orig kd0 Hinv) as Hcwf0; fold c0 NC in Hcwf0.
    pose proof (kinv_heur F_orig kd0 Hinv) as Hhwf0; fold c0 N h0 in Hhwf0.
    pose proof (cwf_vars_bnd _ _ Hcwf0) as HN_b; fold N in HN_b.
    pose proof (cwf_len_velim _ _ Hcwf0) as Hlen_ve; fold N in Hlen_ve.
    pose proof (hwf_len_vact _ _ Hhwf0) as Hlen_va.
    (* `int best_v = 0; int best_act = -1; int v = 1;` *)
    iApply (wp_decl_int_const tu); [exact int_bound_0|]. iIntros (bv_p) "Hbv".
    iApply (wp_decl_int_neg_const tu); [exact int_bound_1 | unfold int_bound; lia |].
    iIntros (ba_p) "Hba".
    iApply (wp_decl_int_const tu); [exact int_bound_1|]. iIntros (v_p) "Hv".
    set (I_dec := fun (rem : nat) =>
      (Exists (v best_v best_act : Z),
         [| v = N + 1 - Z.of_nat rem /\
            1 <= v <= N + 1 /\
            -1 <= best_act <= 1000000001 /\
            ((best_v = 0 /\ best_act = -1 /\
              forall u : Z, 1 <= u < v -> elim_of_core c0 u = false -> assign_of_core c0 u <> 0) \/
             (1 <= best_v < v /\
              elim_of_core c0 best_v = false /\
              assign_of_core c0 best_v = 0)) |] **
         v_p  |-> primR Tint 1$m (Vint v) **
         ba_p |-> primR Tint 1$m (Vint best_act) **
         bv_p |-> primR Tint 1$m (Vint best_v) **
         this |-> structR kernel_cls 1$m **
         coreR this 1 c0 **
         heurR this 1 h0 **
         dbR this 1 kd0.(kd_db) **
         watchR this 1 kd0.(kd_watch) **
         occR this 1 kd0.(kd_occ) **
         extR this 1 kd0.(kd_ext) **
         (Forall (rp : ptr) (ret : Z) (kd' : KernelData),
            [| (ret = 0 /\ kd' = kd0 /\
                kd0.(kd_core).(kc_trail_sz) + kd0.(kd_core).(kc_eliminated_vars) =
                  kd0.(kd_core).(kc_max_var)) \/
               (ret <> 0 /\
                kd'.(kd_core).(kc_max_var)      = kd0.(kd_core).(kc_max_var) /\
                kd'.(kd_core).(kc_unsat)        = false /\
                kd'.(kd_heur).(kh_restarts_rem) = kd0.(kd_heur).(kh_restarts_rem) /\
                F_irred_of kd' = F_irred_of kd0 /\
                (kernel_solver_fuel kd' < kernel_solver_fuel kd0)%nat) |] -*
            kernel_stateR this 1 F_orig kd' -*
            rp |-> primR Tint 1$m (Vint ret) -* Q rp))%I).
    iApply (wp_block_while_fuel tu _ _ _ _ _ I_dec (Z.to_nat N)
              with "[Hv Hba Hbv Hst Hcore Hheur Hdb Hwatch Hocc Hext HQ]").
    - (* Base `rem = 0` (`v = N + 1`): *)
      unfold I_dec.
      iDestruct 1 as (v best_v best_act [Hv_eq [Hv_b [Hba_b Hdisj]]])
        "(Hv & Hba & Hbv & Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext & HQ)".
      assert (Hv_top : v = N + 1) by lia.
      unfold coreR, int_arrR.
      iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
      iStep (wp_cmp_local_field tu _ Ble "v"%pstring kernel_cls "max_var"%pstring
                v_p this 1 1 1 v N false) with "Hv Hm Hst";
        [reflexivity | reflexivity |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
      iIntros (ft0 Hft0) "(Hv & Hm & Hst)". iSplitR; [done|].
      assert (Hib_bv : int_bound best_v)
        by (destruct Hdisj as [[-> _] | [Hb _]]; unfold int_bound, MAX_KERNEL_VARS in *; lia).
      iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (best_v = 0))
                (bv_p |-> primR Tint 1$m (Vint best_v))) with "Hbv";
        [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_bv | exact int_bound_0 | reflexivity] |].
      iSplit; iIntros (Hbv0) "Hbv".
      + (* `best_v == 0` -> all non-eliminated vars are assigned; return `0`! *)
        apply bool_decide_eq_true_1 in Hbv0.
        destruct Hdisj as [[_ [_ Hall_u]] | [Hbad _]]; [|lia].
        assert (Hall_N : forall u : Z, 1 <= u <= c0.(kc_max_var) ->
                           elim_of_core c0 u = false -> assign_of_core c0 u <> 0).
        { intros u Hu Helu. apply Hall_u; [fold N in Hu; lia | exact Helu]. }
        pose proof (all_active_assigned_implies_sum_eq NC c0 Hcwf0 Hall_N) as Hsum_eq.
        iApply wp_return_int_const; [reflexivity | exact int_bound_0 |].
        iIntros (rp) "Hrp".
        iApply Kseq_elim_ret_val.
        iApply (Kdel_int_elim v_p v); [done|]. iFrame "Hv".
        iApply (Kdel_int_elim ba_p best_act); [done|]. iFrame "Hba".
        iApply (Kdel_int_elim bv_p best_v); [done|]. iFrame "Hbv".
        iApply Kmeth_val_ret.
        iApply ("HQ" $! rp 0 kd0 with "[%] [Hst Hm Hu Hl Hts Hp He Hpv Hpl Hpt Hpr Hpp Hpe Hptr Hpc Hvals Hvlevel Hvtrail Hvreason Hvphase Hvelim Htrail Hctrl Hheur Hdb Hwatch Hocc Hext] Hrp").
        * left; refine (conj eq_refl (conj eq_refl Hsum_eq)).
        * unfold kernel_stateR, kernel_rawR, coreR, int_arrR; iFrame; iPureIntro; exact Hinv.
      + (* `best_v != 0` (`1 <= best_v <= N`, unassigned active variable): *)
        apply bool_decide_eq_false_1 in Hbv0.
        destruct Hdisj as [[Hbad _] | [Hbv_b [Hel_bv Ha_bv]]]; [congruence|].
        assert (Hbv_le : 1 <= best_v <= N) by lia.
        assert (Hvv_bv : CdclModel.valid_lit_n N best_v) by (unfold CdclModel.valid_lit_n; lia).
        assert (Hel_bv_lv : elim_of_core c0 (SatModel.lit_var best_v) = false)
          by (replace (SatModel.lit_var best_v) with best_v by (unfold SatModel.lit_var; lia); exact Hel_bv).
        pose proof (cwf_unassigned_room _ _ _ Hcwf0 Hvv_bv Hel_bv_lv Ha_bv) as Htsz_lt; fold N in Htsz_lt.
        pose proof (cwf_level_le_trail_sz _ _ Hcwf0) as Hlvl_tsz.
        pose proof (cwf_lvl_bnd _ _ Hcwf0) as Hlvl_b.
        pose proof (cwf_elim_bnd _ _ Hcwf0) as Helim_b.
        pose proof (cwf_tsz_bnd _ _ Hcwf0) as Htsz_b.
        pose proof (cwf_len_control _ _ Hcwf0) as Hlen_ctrl; fold N in Hlen_ctrl.
        pose proof (cwf_len_vphase _ _ Hcwf0) as Hlen_vp; fold N in Hlen_vp.
        set (next_lvl := c0.(kc_level) + 1).
        assert (Hnl_bnd : 1 <= next_lvl <= N) by (unfold next_lvl; lia).
        assert (Hlk_ctrl : c0.(l_control) !! Z.to_nat next_lvl = Some (z_nth c0.(l_control) next_lvl 0))
          by (apply lookup_lt_z_nth; lia).
        set (ph := z_nth c0.(l_vphase) best_v 1).
        assert (Hlk_ph : c0.(l_vphase) !! Z.to_nat best_v = Some ph)
          by (apply lookup_lt_z_nth; lia).
        assert (Hph_or : ph = -1 \/ ph = 1)
          by (unfold ph; eapply Forall_z_nth; [exact (cwf_ib_vphase _ _ Hcwf0) | lia]).
        (* `int next_lvl = this->level + 1; this->level = next_lvl; this->control_buf[next_lvl] = this->trail_sz;` *)
        iStep (wp_decl_int_op_field_const tu _ "next_lvl"%pstring kernel_cls "level"%pstring Badd _ _
                  this 1 1 c0.(kc_level) 1 next_lvl) with "Hl Hst";
          [reflexivity |
           unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
           unfold next_lvl, int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
        iIntros (nl_p) "Hl Hst Hnl".
        iStep (wp_stmt_set_field_var tu _ kernel_cls "level"%pstring "next_lvl"%pstring _ _
                  this nl_p 1 1 c0.(kc_level) next_lvl) with "Hl Hst Hnl";
          [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
        iIntros "Hl Hst Hnl".
        iStep (wp_stmt_set_arr_field tu _ kernel_cls "control_buf"%pstring "next_lvl"%pstring "trail_sz"%pstring _ _
                  this c0.(p_control) nl_p 1 1 1 1 c0.(l_control) next_lvl
                  (z_nth c0.(l_control) next_lvl 0) c0.(kc_trail_sz))
          with "Hpc Hctrl Hst Hnl Hts";
          [exact cadical_tu_cpp17 | reflexivity | reflexivity | lia | exact Hlk_ctrl |].
        iIntros "Hpc Hctrl Hst Hnl Hts".
        (* `int ph = this->var_phase[best_v]; int dlit = -best_v; if (ph >= 0) dlit = best_v;` *)
        iStep (wp_decl_int_arr tu _ "ph"%pstring kernel_cls "var_phase"%pstring "best_v"%pstring false)
          with "Hpp Hvphase Hbv Hst";
          [discriminate | reflexivity | reflexivity | lia | exact Hlk_ph |].
        iIntros (ph_p) "Hpp Hvphase Hbv Hst Hph".
        iStep (wp_decl_int_neg_var _ "dlit"%pstring "best_v"%pstring _ _ bv_p 1 best_v) with "Hbv";
          [discriminate | reflexivity |
           unfold int_bound, MAX_KERNEL_VARS in *; lia |
           unfold int_bound, MAX_KERNEL_VARS in *; lia |].
        iIntros (dlit_p) "Hbv Hdlit".
        set (dlit := if 0 <=? ph then best_v else -best_v).
        assert (Hv_dlit : CdclModel.valid_lit_n N dlit)
          by (unfold dlit, CdclModel.valid_lit_n; destruct (0 <=? ph); lia).
        assert (Hvar_dlit : SatModel.lit_var dlit = best_v)
          by (unfold dlit, SatModel.lit_var; destruct (0 <=? ph); lia).
        assert (Hel_dlit : elim_of_core c0 (SatModel.lit_var dlit) = false)
          by (rewrite Hvar_dlit; exact Hel_bv).
        assert (Ha_dlit : assign_of_core c0 dlit = 0).
        { destruct (cwf_vals_sym _ _ Hcwf0 best_v Hvv_bv) as [_ Hsy].
          unfold dlit; destruct (0 <=? ph); [exact Ha_bv | rewrite Hsy Ha_bv; reflexivity]. }
        destruct (kernel_decide_preserves_inv F_orig kd0 dlit Hinv Hnu Hv_dlit Hel_dlit Ha_dlit)
          as [Hinv_dec Hfuel_dec].
        set (cb := core_bump_level c0).
        set (c_dec := core_assign_lit cb dlit (-1)).
        set (kd_dec :=
          {| kd_core  := c_dec;
             kd_heur  := h0;
             kd_db    := kd0.(kd_db);
             kd_watch := kd0.(kd_watch);
             kd_occ   := kd0.(kd_occ);
             kd_ext   := kd0.(kd_ext) |}).
        assert (HF_dec : F_irred_of kd_dec = F_irred_of kd0).
        { unfold F_irred_of, level0_unit_clauses, level0_trail_lits, kd_dec, c_dec, cb; simpl.
          f_equal.
          unfold trail_list; simpl.
          replace (Z.to_nat (kc_trail_sz c0 + 1)) with (S (Z.to_nat (kc_trail_sz c0))) by lia.
          rewrite (take_S_lookup_Z (<[Z.to_nat (kc_trail_sz c0) := dlit]> (l_trail c0))
                     (Z.to_nat (kc_trail_sz c0)) dlit);
            [|apply list_lookup_insert_eq; pose proof (cwf_len_trail _ _ Hcwf0); lia].
          rewrite take_insert_ge_Z; [|lia].
          rewrite filter_app; cbn [List.filter].
          unfold vlevel_of_core; simpl.
          replace ((1 <=? SatModel.lit_var dlit) && (SatModel.lit_var dlit <=? kc_max_var c0))
            with true by (rewrite Hvar_dlit; fold N; lia).
          change (Z.abs dlit) with (SatModel.lit_var dlit).
          rewrite z_nth_insert_eq; [|pose proof (cwf_len_vlevel _ _ Hcwf0); rewrite Hvar_dlit; fold N; lia].
          replace (kc_level c0 + 1 =? 0) with false by lia.
          rewrite app_nil_r. f_equal. fold c0. apply filter_ext_in.
          intros x Hx; apply In_iff_lookup in Hx as [idx Hidx];
            apply lookup_take_Some in Hidx as [Hidx_tr Hidx_lt].
          destruct (cwf_trail_entries _ _ Hcwf0 (Z.of_nat idx) ltac:(lia))
            as [li [Hli [Hvli [_ [Hali _]]]]].
          rewrite !Nat2Z.id in Hli; rewrite Hidx_tr in Hli; inversion Hli; subst li.
          assert (Hne_x : SatModel.lit_var x <> SatModel.lit_var dlit).
          { intros Heq; rewrite Hvar_dlit in Heq.
            destruct (cwf_vals_sym _ _ Hcwf0 best_v Hvv_bv) as [_ Hsy].
            unfold SatModel.lit_var in Heq; destruct Hvli.
            assert (Hx_pm : x = best_v \/ x = -best_v) by lia;
              destruct Hx_pm as [-> | ->]; lia. }
          pose proof (CdclModel.valid_lit_n_var _ _ Hvli).
          change (Z.abs x) with (SatModel.lit_var x).
          replace ((1 <=? SatModel.lit_var x) && (SatModel.lit_var x <=? kc_max_var c0))
            with true by (fold N; lia).
          change (Z.abs dlit) with (SatModel.lit_var dlit).
          rewrite z_nth_insert_ne;
            [reflexivity | pose proof (cwf_len_vlevel _ _ Hcwf0); unfold N in *; lia..]. }
        assert (Hafter_ph : forall ss_d,
          ss_d =
            [Sexpr (Emember_call true
               (inl (fn_assign_lit, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint; Tint])))
               (Ethis (Tptr (Tnamed kernel_cls)))
               [Ecast Cl2r (Evar "dlit"%pstring Tint); Eunop Uminus (Eint 1 Tint) Tint]);
             Sreturn (Some (Ecast Cl2r (Evar "dlit"%pstring Tint)))] ->
          dlit_p |-> primR Tint 1$m (Vint dlit) **
          ph_p   |-> primR Tint 1$m (Vint ph) **
          nl_p   |-> primR Tint 1$m (Vint next_lvl) **
          v_p    |-> primR Tint 1$m (Vint v) **
          ba_p   |-> primR Tint 1$m (Vint best_act) **
          bv_p   |-> primR Tint 1$m (Vint best_v) **
          this |-> structR kernel_cls 1$m **
          coreR this 1 cb **
          heurR this 1 h0 **
          dbR this 1 kd0.(kd_db) **
          watchR this 1 kd0.(kd_watch) **
          occR this 1 kd0.(kd_occ) **
          extR this 1 kd0.(kd_ext) **
          (Forall (rp : ptr) (ret : Z) (kd' : KernelData),
             [| (ret = 0 /\ kd' = kd0 /\
                 kd0.(kd_core).(kc_trail_sz) + kd0.(kd_core).(kc_eliminated_vars) =
                   kd0.(kd_core).(kc_max_var)) \/
                (ret <> 0 /\
                 kd'.(kd_core).(kc_max_var)      = kd0.(kd_core).(kc_max_var) /\
                 kd'.(kd_core).(kc_unsat)        = false /\
                 kd'.(kd_heur).(kh_restarts_rem) = kd0.(kd_heur).(kh_restarts_rem) /\
                 F_irred_of kd' = F_irred_of kd0 /\
                 (kernel_solver_fuel kd' < kernel_solver_fuel kd0)%nat) |] -*
             kernel_stateR this 1 F_orig kd' -*
             rp |-> primR Tint 1$m (Vint ret) -* Q rp)
          |-- wp_block tu
                (Rbind "dlit"%pstring dlit_p (Rbind "ph"%pstring ph_p (Rbind "next_lvl"%pstring nl_p
                  (Rbind "v"%pstring v_p (Rbind "best_act"%pstring ba_p (Rbind "best_v"%pstring bv_p
                    (Remp (Some this) None Tint)))))))
                ss_d
                (Kdel_int dlit_p (Kdel_int ph_p (Kdel_int nl_p
                  (Kdel_int v_p (Kdel_int ba_p (Kdel_int bv_p (Kmeth Q)))))))).
        { intros ss_d ->.
          iIntros "(Hdlit & Hph & Hnl & Hv & Hba & Hbv & Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext & HQ)".
          iStep (wp_expr_mcall2_local_neg_const _ "dlit"%pstring fn_assign_lit m_assign_lit _ _
                    this dlit_p 1 1 dlit 1
                    (coreR this 1 cb)
                    (this |-> structR kernel_cls 1$m ** coreR this 1 c_dec))
            with "Hst Hdlit Hcore";
            [reflexivity | reflexivity | exact int_bound_1 | unfold int_bound; lia |
             exact m_assign_lit_in_tu | reflexivity | done | |].
          - intros pa1 pa2 Qm. iIntros "(Hst & Hpa1 & Hpa2 & Hcore & HQm)".
            iApply (wp_m_assign_lit this pa1 pa2 1 1 1 cb dlit (-1)
                      with "[$Hst $Hcore $Hpa1 $Hpa2 HQm]");
              [exact HN_b | simpl; lia | simpl; lia |
               exact (cwf_len_vals _ _ Hcwf0) | exact (cwf_len_vlevel _ _ Hcwf0) |
               exact (cwf_len_vtrail _ _ Hcwf0) | exact (cwf_len_vreason _ _ Hcwf0) |
               exact Hlen_vp | exact (cwf_len_trail _ _ Hcwf0) |
               exact Hv_dlit | unfold int_bound; lia |].
            iIntros (rp) "Hst Hcore Hpa1 Hpa2 Hrp".
            iApply ("HQm" with "Hpa1 Hpa2 [$Hst $Hcore] Hrp").
          - iIntros "[Hst Hcore] Hdlit".
            iStep (wp_return_int_var _ "dlit"%pstring _ _ dlit_p 1 dlit) with "Hdlit";
              [reflexivity | reflexivity |].
            iIntros (rp) "Hdlit Hrp".
            iApply (Kdel_int_elim dlit_p dlit); [done|]. iFrame "Hdlit".
            iApply (Kdel_int_elim ph_p ph); [done|]. iFrame "Hph".
            iApply (Kdel_int_elim nl_p next_lvl); [done|]. iFrame "Hnl".
            iApply (Kdel_int_elim v_p v); [done|]. iFrame "Hv".
            iApply (Kdel_int_elim ba_p best_act); [done|]. iFrame "Hba".
            iApply (Kdel_int_elim bv_p best_v); [done|]. iFrame "Hbv".
            iApply Kmeth_val_ret.
            iApply ("HQ" $! rp dlit kd_dec with "[%] [Hst Hcore Hheur Hdb Hwatch Hocc Hext] Hrp").
            + right. refine (conj (proj1 Hv_dlit) (conj eq_refl (conj Hnu (conj eq_refl (conj HF_dec Hfuel_dec))))).
            + unfold kernel_stateR, kernel_rawR; simpl; iFrame; iPureIntro; exact Hinv_dec. }
        iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (ph >= 0))
                  (ph_p |-> primR Tint 1$m (Vint ph))) with "Hph";
          [intros ?; apply wp_cmp_local_const;
             [reflexivity | destruct Hph_or as [-> | ->]; unfold int_bound; lia | exact int_bound_0 | reflexivity] |].
        iSplit; iIntros (Hph_ge) "Hph".
        * apply bool_decide_eq_true_1 in Hph_ge.
          assert (Heq_dl : dlit = best_v) by (unfold dlit; replace (0 <=? ph) with true by lia; reflexivity).
          iStep (wp_stmt_set_local_var tu _ "dlit"%pstring "best_v"%pstring [] _
                    dlit_p bv_p 1 (-best_v) best_v) with "Hdlit Hbv";
            [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
          iIntros "Hdlit Hbv". iEval (rewrite -Heq_dl) in "Hdlit".
          iApply wp_block_nil. iApply Kseq_elim_normal.
          iApply (Hafter_ph _ eq_refl).
          unfold coreR, cb, int_arrR; simpl; iFrame.
        * apply bool_decide_eq_false_1 in Hph_ge.
          assert (Heq_dl : dlit = -best_v) by (unfold dlit; replace (0 <=? ph) with false by lia; reflexivity).
          iEval (rewrite -Heq_dl) in "Hdlit".
          iApply (Hafter_ph _ eq_refl).
          unfold coreR, cb, int_arrR; simpl; iFrame.
    - (* Step `1 <= v <= N` of variable scan loop: *)
      intros rem'. unfold I_dec.
      iDestruct 1 as (v best_v best_act [Hv_eq [Hv_b [Hba_b Hdisj]]])
        "(Hv & Hba & Hbv & Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext & HQ)".
      assert (Hv_le : 1 <= v <= N) by lia.
      unfold coreR, heurR, int_arrR.
      iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
      iDestruct "Hheur" as "(Hcf & Hridx & Hnres & Hnred & Hninp & Hrrem & Hbump & Hstmp & Hps & Hpa & Hpls & Hplr & Hls & Hla & Hlls & Hllr)".
      iStep (wp_cmp_local_field tu _ Ble "v"%pstring kernel_cls "max_var"%pstring
                v_p this 1 1 1 v N true) with "Hv Hm Hst";
        [reflexivity | reflexivity |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
      iIntros (ft1 Hft1) "(Hv & Hm & Hst)". iExists true. iSplitR; [done|].
      set (el := z_nth c0.(l_velim) v 0).
      assert (Hlk_el : c0.(l_velim) !! Z.to_nat v = Some el) by (apply lookup_lt_z_nth; lia).
      assert (Hel_or : el = 0 \/ el = 1)
        by (unfold el; eapply Forall_z_nth; [exact (cwf_ib_velim _ _ Hcwf0) | lia]).
      assert (Hel_iff : elim_of_core c0 v = false <-> el = 0).
      { unfold elim_of_core; fold N el.
        replace ((1 <=? v) && (v <=? N)) with true by lia.
        destruct Hel_or as [-> | ->]; simpl; split; congruence || lia. }
      iStep (wp_decl_int_arr tu _ "el"%pstring kernel_cls "var_elim_buf"%pstring "v"%pstring false)
        with "Hpe Hvelim Hv Hst";
        [discriminate | reflexivity | reflexivity | lia | exact Hlk_el |].
      iIntros (el_p) "Hpe Hvelim Hv Hst Hel".
      (* Shared loop-tail `v = v + 1` continuation: *)
      assert (Hstep_v : forall (bv' ba' : Z),
        -1 <= ba' <= 1000000001 ->
        ((bv' = 0 /\ ba' = -1 /\
          forall u : Z, 1 <= u < v + 1 -> elim_of_core c0 u = false -> assign_of_core c0 u <> 0) \/
         (1 <= bv' < v + 1 /\ elim_of_core c0 bv' = false /\ assign_of_core c0 bv' = 0)) ->
        el_p |-> primR Tint 1$m (Vint el) **
        v_p  |-> primR Tint 1$m (Vint v) **
        ba_p |-> primR Tint 1$m (Vint ba') **
        bv_p |-> primR Tint 1$m (Vint bv') **
        this |-> structR kernel_cls 1$m **
        coreR this 1 c0 **
        heurR this 1 h0 **
        dbR this 1 kd0.(kd_db) **
        watchR this 1 kd0.(kd_watch) **
        occR this 1 kd0.(kd_occ) **
        extR this 1 kd0.(kd_ext) **
        (Forall (rp : ptr) (ret : Z) (kd' : KernelData),
           [| (ret = 0 /\ kd' = kd0 /\
               kd0.(kd_core).(kc_trail_sz) + kd0.(kd_core).(kc_eliminated_vars) =
                 kd0.(kd_core).(kc_max_var)) \/
              (ret <> 0 /\
               kd'.(kd_core).(kc_max_var)      = kd0.(kd_core).(kc_max_var) /\
               kd'.(kd_core).(kc_unsat)        = false /\
               kd'.(kd_heur).(kh_restarts_rem) = kd0.(kd_heur).(kh_restarts_rem) /\
               F_irred_of kd' = F_irred_of kd0 /\
               (kernel_solver_fuel kd' < kernel_solver_fuel kd0)%nat) |] -*
           kernel_stateR this 1 F_orig kd' -*
           rp |-> primR Tint 1$m (Vint ret) -* Q rp)
        |-- wp_block tu
              (Rbind "el"%pstring el_p (Rbind "v"%pstring v_p
                (Rbind "best_act"%pstring ba_p (Rbind "best_v"%pstring bv_p
                  (Remp (Some this) None Tint)))))
              [Sexpr (Eassign (Evar "v"%pstring Tint)
                 (Ebinop Badd (Ecast Cl2r (Evar "v"%pstring Tint)) (Eint 1 Tint) Tint) Tint)]
              (Kdel_int el_p (Kloop (|> I_dec rem')
                (Kseq (wp_block tu
                         (Rbind "v"%pstring v_p (Rbind "best_act"%pstring ba_p
                           (Rbind "best_v"%pstring bv_p (Remp (Some this) None Tint))))
                         [Sif None None (Ebinop Beq (Ecast Cl2r (Evar "best_v"%pstring Tint)) (Eint 0 Tint) Tbool)
                            (Sseq [Sreturn (Some (Eint 0 Tint))]) Sskip;
                          Sdecl [Dvar "next_lvl"%pstring Tint (Some (Ebinop Badd (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "level") false Tint)) (Eint 1 Tint) Tint))];
                          Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "level") false Tint) (Ecast Cl2r (Evar "next_lvl"%pstring Tint)) Tint);
                          Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "control_buf") false (Tptr Tint))) (Ecast Cl2r (Evar "next_lvl"%pstring Tint)) Tint) (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "trail_sz") false Tint)) Tint);
                          Sdecl [Dvar "ph"%pstring Tint (Some (Ecast Cl2r (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "var_phase") false (Tptr Tint))) (Ecast Cl2r (Evar "best_v"%pstring Tint)) Tint)))];
                          Sdecl [Dvar "dlit"%pstring Tint (Some (Eunop Uminus (Ecast Cl2r (Evar "best_v"%pstring Tint)) Tint))];
                          Sif None None (Ebinop Bge (Ecast Cl2r (Evar "ph"%pstring Tint)) (Eint 0 Tint) Tbool)
                            (Sseq [Sexpr (Eassign (Evar "dlit"%pstring Tint) (Ecast Cl2r (Evar "best_v"%pstring Tint)) Tint)]) Sskip;
                          Sexpr (Emember_call true (inl (fn_assign_lit, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint; Tint]))) (Ethis (Tptr (Tnamed kernel_cls))) [Ecast Cl2r (Evar "dlit"%pstring Tint); Eunop Uminus (Eint 1 Tint) Tint]);
                          Sreturn (Some (Ecast Cl2r (Evar "dlit"%pstring Tint)))])
                      (Kdel_int v_p (Kdel_int ba_p (Kdel_int bv_p (Kmeth Q)))))))).
      { intros bv' ba' Hba'_b Hdisj'.
        iIntros "(Hel & Hv & Hba & Hbv & Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext & HQ)".
        iStep (wp_stmt_op_local_const tu _ "v"%pstring Badd [] _ v_p v 1 (v + 1)) with "Hv";
          [exact cadical_tu_cpp17 | reflexivity |
           unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
           unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
        iIntros "Hv". iApply wp_block_nil.
        iApply (Kdel_int_elim el_p el); [done|]. iFrame "Hel".
        iApply Kloop_elim_normal. iNext.
        unfold I_dec. iExists (v + 1), bv', ba'. iFrame. iPureIntro.
        split; [lia | split; [lia | refine (conj Hba'_b Hdisj')]]. }
      iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (el = 0))
                (el_p |-> primR Tint 1$m (Vint el))) with "Hel";
        [intros ?; apply wp_cmp_local_const;
           [reflexivity | destruct Hel_or as [-> | ->]; unfold int_bound; lia | exact int_bound_0 | reflexivity] |].
      iSplit; iIntros (Hel_cond) "Hel".
      + apply bool_decide_eq_true_1 in Hel_cond.
        pose proof (proj2 Hel_iff Hel_cond) as Hel_false.
        assert (Hvv : CdclModel.valid_lit_n N v) by (unfold CdclModel.valid_lit_n; lia).
        set (vv := assign_of_core c0 v).
        destruct (cwf_vals_sym _ _ Hcwf0 v Hvv) as [Hvv_tri _]; fold vv in Hvv_tri.
        (* `int vv = this->val(v);` *)
        iAssert (coreR this 1 c0)%I
          with "[Hm Hu Hl Hts Hp He Hpv Hpl Hpt Hpr Hpp Hpe Hptr Hpc Hvals Hvlevel Hvtrail Hvreason Hvphase Hvelim Htrail Hctrl]"
          as "Hcore0"; [unfold coreR, int_arrR; iFrame|].
        iStep (wp_decl_mcall1_local _ "vv"%pstring "v"%pstring fn_val m_val _ _
                  this v_p 1 1 v vv
                  (coreR this 1 c0)
                  (this |-> structR kernel_cls 1$m ** coreR this 1 c0))
          with "Hst Hv Hcore0";
          [discriminate | reflexivity | reflexivity | exact m_val_in_tu | reflexivity | done | |].
        * intros p1 Qm. iIntros "(Hst & Hp1 & Hcore & HQm)".
          iApply (wp_m_val this p1 1 1 1 NC v c0 with "[$Hst $Hcore $Hp1 HQm]");
            [exact Hcwf0 | exact Hvv |].
          iIntros (rp) "Hst Hcore Hp1 Hrp". iApply ("HQm" with "Hp1 [$Hst $Hcore] Hrp").
        * iIntros (vv_p) "[Hst Hcore] Hv Hvv".
          iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (vv = 0))
                    (vv_p |-> primR Tint 1$m (Vint vv))) with "Hvv";
            [intros ?; apply wp_cmp_local_const;
               [reflexivity | destruct Hvv_tri as [-> | [-> | ->]]; unfold int_bound; lia | exact int_bound_0 | reflexivity] |].
          iSplit; iIntros (Hvv0) "Hvv".
          -- apply bool_decide_eq_true_1 in Hvv0.
             set (act := z_nth h0.(l_vact) v 0).
             assert (Hlk_act : h0.(l_vact) !! Z.to_nat v = Some act) by (apply lookup_lt_z_nth; lia).
             assert (Hact_b : 0 <= act <= 1000000001)
               by (unfold act; eapply Forall_z_nth; [exact (hwf_ib_vact _ _ Hhwf0) | lia]).
             iStep (wp_decl_int_arr tu _ "act"%pstring kernel_cls "var_activity"%pstring "v"%pstring false)
               with "Hpa Hla Hv Hst";
               [discriminate | reflexivity | reflexivity | lia | exact Hlk_act |].
             iIntros (act_p) "Hpa Hla Hv Hst Hact".
             iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (act > best_act))
                       (act_p |-> primR Tint 1$m (Vint act) **
                        ba_p  |-> primR Tint 1$m (Vint best_act))) with "Hact Hba";
               [intros ?; apply wp_cmp_locals;
                  [reflexivity | reflexivity | unfold int_bound; lia | unfold int_bound; lia | reflexivity] |].
             iSplit; iIntros (Hact_gt) "[Hact Hba]".
             ++ apply bool_decide_eq_true_1 in Hact_gt.
                iStep (wp_stmt_set_local_var tu _ "best_act"%pstring "act"%pstring _ _
                          ba_p act_p 1 best_act act) with "Hba Hact";
                  [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
                iIntros "Hba Hact".
                iStep (wp_stmt_set_local_var tu _ "best_v"%pstring "v"%pstring [] _
                          bv_p v_p 1 best_v v) with "Hbv Hv";
                  [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
                iIntros "Hbv Hv".
                iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                iApply (Kdel_int_elim act_p act); [done|]. iFrame "Hact".
                iApply Kseq_elim_normal. iApply wp_block_nil.
                iApply (Kdel_int_elim vv_p vv); [done|]. iFrame "Hvv".
                iApply Kseq_elim_normal.
                iApply (Hstep_v v act ltac:(lia)).
                { right; split; [lia | refine (conj Hel_false Hvv0)]. }
                unfold heurR, int_arrR; iFrame.
             ++ apply bool_decide_eq_false_1 in Hact_gt.
                assert (Hdisj_keep :
                  1 <= best_v < v + 1 /\ elim_of_core c0 best_v = false /\ assign_of_core c0 best_v = 0).
                { destruct Hdisj as [[_ [Hba_m1 _]] | [Hbv_lt Hbv_ok]]; [lia | split; [lia | exact Hbv_ok]]. }
                iApply wp_block_nil.
                iApply (Kdel_int_elim act_p act); [done|]. iFrame "Hact".
                iApply Kseq_elim_normal. iApply wp_block_nil.
                iApply (Kdel_int_elim vv_p vv); [done|]. iFrame "Hvv".
                iApply Kseq_elim_normal.
                iApply (Hstep_v best_v best_act Hba_b (or_intror Hdisj_keep)).
                unfold heurR, int_arrR; iFrame.
          -- apply bool_decide_eq_false_1 in Hvv0.
             assert (Hdisj_nz :
               (best_v = 0 /\ best_act = -1 /\
                forall u : Z, 1 <= u < v + 1 -> elim_of_core c0 u = false -> assign_of_core c0 u <> 0) \/
               (1 <= best_v < v + 1 /\ elim_of_core c0 best_v = false /\ assign_of_core c0 best_v = 0)).
             { destruct Hdisj as [[-> [-> Hall_u]] | [Hbv_lt Hbv_ok]].
               - left; split; [reflexivity | split; [reflexivity |]].
                 intros u Hu Helu. destruct (Z.eq_dec u v) as [-> | Hne]; [exact Hvv0 | apply Hall_u; [lia | exact Helu]].
               - right; split; [lia | exact Hbv_ok]. }
             iApply wp_block_nil.
             iApply (Kdel_int_elim vv_p vv); [done|]. iFrame "Hvv".
             iApply Kseq_elim_normal.
             iApply (Hstep_v best_v best_act Hba_b Hdisj_nz).
             unfold heurR, int_arrR; iFrame.
      + apply bool_decide_eq_false_1 in Hel_cond.
        assert (Hel_true : elim_of_core c0 v = true).
        { destruct (elim_of_core c0 v) eqn:Hev; [reflexivity | exfalso; exact (Hel_cond (proj1 Hel_iff eq_refl))]. }
        assert (Hdisj_el :
          (best_v = 0 /\ best_act = -1 /\
           forall u : Z, 1 <= u < v + 1 -> elim_of_core c0 u = false -> assign_of_core c0 u <> 0) \/
          (1 <= best_v < v + 1 /\ elim_of_core c0 best_v = false /\ assign_of_core c0 best_v = 0)).
        { destruct Hdisj as [[-> [-> Hall_u]] | [Hbv_lt Hbv_ok]].
          - left; split; [reflexivity | split; [reflexivity |]].
            intros u Hu Helu. destruct (Z.eq_dec u v) as [-> | Hne]; [congruence | apply Hall_u; [lia | exact Helu]].
          - right; split; [lia | exact Hbv_ok]. }
        iApply (Hstep_v best_v best_act Hba_b Hdisj_el).
        unfold coreR, heurR, int_arrR; iFrame.
    - (* Establish `I_dec`: *)
      unfold I_dec. iExists 1, 0, (-1). iFrame. iPureIntro.
      split; [lia | split; [lia | split; [lia | left; split; [reflexivity | split; [reflexivity | intros u Hu; lia]]]]].
  Qed.

  (* ======================================================================== *)
  (** *** 3e. `CdclKernel::lit_redundant(int)`                                *)
  (* ======================================================================== *)

  Theorem wp_m_lit_redundant (this lit_p vseen_p : ptr)
      (qs qc qd qps qvs ql : Qp)
      (F_orig : SatModel.cnf) (kd_base : KernelData)
      (l_vseen : list Z) (lit : Z) (Q : ptr -> epred) :
    KernelInv F_orig kd_base ->
    kd_base.(kd_core).(kc_unsat) = false ->
    let c  := kd_base.(kd_core) in
    let db := kd_base.(kd_db) in
    let N  := c.(kc_max_var) in
    Z.of_nat (length l_vseen) = N + 1 ->
    List.Forall int_bound l_vseen ->
    CdclModel.valid_lit_n N lit ->
    this |-> structR kernel_cls qs$m **
    coreR this qc c **
    dbR this qd db **
    this ,, _field (Field kernel_cls (field_name.Id "var_seen")) |-> primR (Tptr Tint) qps$m (Vptr vseen_p) **
    int_arrR qvs vseen_p l_vseen **
    lit_p |-> primR Tint ql$m (Vint lit) **
    (Forall (rp : ptr) (ret : bool),
       [| ret = true ->
          let rcid := vreason_of_core c (SatModel.lit_var lit) in
          0 <= rcid < db.(kdb_num_clauses) /\
          z_nth db.(l_cl_garb) rcid 1 = 0 /\
          (forall q : Z, In q (clause_of_db db rcid) -> q <> -lit ->
             vlevel_of_core c (SatModel.lit_var q) = 0 \/
             z_nth l_vseen (SatModel.lit_var q) 0 <> 0) |] -*
       this |-> structR kernel_cls qs$m -*
       coreR this qc c -*
       dbR this qd db -*
       this ,, _field (Field kernel_cls (field_name.Id "var_seen")) |-> primR (Tptr Tint) qps$m (Vptr vseen_p) -*
       int_arrR qvs vseen_p l_vseen -*
       lit_p |-> primR Tint ql$m (Vint lit) -*
       rp |-> primR Tbool 1$m (Vbool ret) -*
       Q rp)
    |-- wp_method tu m_lit_redundant [this; lit_p] Q.
  Proof.
    intros Hinv Hnu c db N Hlen_vs Hib_vs Hvlit.
    pose proof (kinv_core F_orig kd_base Hinv) as Hcwf; fold c db in Hcwf.
    pose proof (kinv_db   F_orig kd_base Hinv) as Hdbwf; fold c db N in Hdbwf.
    pose proof (cwf_vars_bnd _ _ Hcwf) as HN_b; fold N in HN_b.
    pose proof (CdclModel.valid_lit_n_var _ _ Hvlit) as Hvar_lit.
    set (v := Z.abs lit).
    change (SatModel.lit_var lit) with v in Hvar_lit.
    set (rcid := z_nth c.(l_vreason) v (-1)).
    pose proof (cwf_len_vreason _ _ Hcwf) as Hlen_vr; fold N in Hlen_vr.
    assert (Hlk_rcid : c.(l_vreason) !! Z.to_nat v = Some rcid) by (apply lookup_lt_z_nth; lia).
    assert (Hrc_or : rcid = -1 \/ (0 <= rcid /\ rcid < db.(kdb_num_clauses)))
      by (unfold rcid; eapply Forall_z_nth; [exact (cwf_ib_vreason _ _ Hcwf) | lia]).
    pose proof (dbwf_cnt_bnd _ _ _ Hdbwf) as Hnc_b.
    pose proof (dbwf_cnt_bnd _ _ _ Hdbwf) as Hcnt_b.
    pose proof (dbwf_ccap_bnd _ _ _ Hdbwf) as Hcc_b.
    assert (Hib_rcid : int_bound rcid)
      by (destruct Hrc_or as [-> | Hb]; unfold int_bound, MAX_ARENA_CAP in *; lia).
    apply (wp_method_block1 tu kernel_cls QM Tbool "lit"%pstring (AKInt lit) _ this lit_p);
      [reflexivity|].
    unfold coreR, dbR, int_arrR.
    iIntros "(_ & Hst & (Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl) & (Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits) & Hps & Hlvs & Hlit & HQ)".
    (* `int v = this->abs_lit(lit); int rcid = this->var_reason[v];` *)
    iStep (wp_decl_mcall1_local _ "v"%pstring "lit"%pstring fn_abs_lit m_abs_lit _ _
              this lit_p qs ql lit v emp (this |-> structR kernel_cls qs$m))
      with "Hst Hlit";
      [discriminate | reflexivity | reflexivity | exact m_abs_lit_in_tu | reflexivity | done | |].
    - intros p1 Qm. iIntros "(Hst & Hp1 & _ & HQm)".
      iApply (wp_m_abs_lit this p1 1 lit with "[$Hp1 Hst HQm]");
        [unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia|].
      iIntros (rp) "Hp1 Hrp". iApply ("HQm" with "Hp1 Hst Hrp").
    - iSplitR; [done|]. iIntros (v_p) "Hst Hlit Hv".
      iStep (wp_decl_int_arr tu _ "rcid"%pstring kernel_cls "var_reason"%pstring "v"%pstring false)
        with "Hpr Hvreason Hv Hst";
        [discriminate | reflexivity | reflexivity | lia | exact Hlk_rcid |].
      iIntros (rcid_p) "Hpr Hvreason Hv Hst Hrcid".
      (* `if (rcid < 0) return false;` *)
      iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (rcid < 0))
                (rcid_p |-> primR Tint 1$m (Vint rcid))) with "Hrcid";
        [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_rcid | exact int_bound_0 | reflexivity] |].
      iSplit; iIntros (Hrc_lt0) "Hrcid".
      + iApply (wp_return_bool_const _ _ _ false); [reflexivity|].
        iIntros (rp) "Hrp".
        iApply Kseq_elim_ret_val.
        iApply (Kdel_int_elim rcid_p rcid); [done|]. iFrame "Hrcid".
        iApply (Kdel_int_elim v_p v); [done|]. iFrame "Hv".
        iApply Kmeth_val_ret.
        iApply ("HQ" $! rp false with "[%] Hst [Hm Hu Hl Hts Hp He Hpv Hpl Hpt Hpr Hpp Hpe Hptr Hpc Hvals Hvlevel Hvtrail Hvreason Hvphase Hvelim Htrail Hctrl] [Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits] Hps Hlvs Hlit Hrp");
          [intros Hbad; discriminate | unfold coreR, int_arrR; iFrame | unfold dbR, int_arrR; iFrame].
      + apply bool_decide_eq_false_1 in Hrc_lt0.
        assert (Hrc_ge0 : 0 <= vreason_of_core c v) by (unfold vreason_of_core; fold rcid; lia).
        destruct (kernel_reason_active_of_nonneg F_orig kd_base v Hinv Hnu Hvar_lit Hrc_ge0)
          as [Hrc_bnd [Hrc_g _]].
        fold c db rcid in Hrc_bnd, Hrc_g.
        destruct (dbwf_active _ _ _ Hdbwf rcid Hrc_bnd Hrc_g)
          as [Hoff_ge [Hlen_b [Hoff_end Hcl_v]]].
        set (off := z_nth db.(l_cl_off) rcid 0) in *.
        set (len := z_nth db.(l_cl_len) rcid 0) in *.
        pose proof (dbwf_lcnt_bnd _ _ _ Hdbwf) as Hnl_b.
        pose proof (dbwf_lcap_bnd _ _ _ Hdbwf) as Hlc_b.
        pose proof (dbwf_len_off _ _ _ Hdbwf) as Hlen_off.
        pose proof (dbwf_len_len _ _ _ Hdbwf) as Hlen_len.
        pose proof (dbwf_len_lits _ _ _ Hdbwf) as Hlen_lits.
        pose proof (cwf_len_vlevel _ _ Hcwf) as Hlen_vl; fold N in Hlen_vl.
        assert (Hlk_off : db.(l_cl_off) !! Z.to_nat rcid = Some off) by (apply lookup_lt_z_nth; lia).
        assert (Hlk_len : db.(l_cl_len) !! Z.to_nat rcid = Some len) by (apply lookup_lt_z_nth; lia).
        (* `int neg_lit = -lit; int off = cl_off[rcid]; int len = cl_len[rcid]; int k = 0;` *)
        iStep (wp_decl_int_neg_var _ "neg_lit"%pstring "lit"%pstring _ _ lit_p ql lit) with "Hlit";
          [discriminate | reflexivity |
           unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia |
           unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia |].
        iIntros (nl_p) "Hlit Hnlit".
        iStep (wp_decl_int_arr tu _ "off"%pstring kernel_cls "cl_off"%pstring "rcid"%pstring false)
          with "Hpoff Hloff Hrcid Hst";
          [discriminate | reflexivity | reflexivity | lia | exact Hlk_off |].
        iIntros (off_p) "Hpoff Hloff Hrcid Hst Hoff".
        iStep (wp_decl_int_arr tu _ "len"%pstring kernel_cls "cl_len"%pstring "rcid"%pstring false)
          with "Hplen Hllen Hrcid Hst";
          [discriminate | reflexivity | reflexivity | lia | exact Hlk_len |].
        iIntros (len_p) "Hplen Hllen Hrcid Hst Hlen".
        iApply (wp_decl_int_const tu); [exact int_bound_0|]. iIntros (k_p) "Hk".
        set (I_lr := fun (rem : nat) =>
          (Exists (k : Z),
             [| k = len - Z.of_nat rem /\ 0 <= k <= len /\
                forall j : Z, 0 <= j < k ->
                  let q := z_nth db.(l_db_lits) (off + j) 0 in
                  q <> -lit ->
                  vlevel_of_core c (SatModel.lit_var q) = 0 \/
                  z_nth l_vseen (SatModel.lit_var q) 0 <> 0 |] **
             k_p    |-> primR Tint 1$m (Vint k) **
             len_p  |-> primR Tint 1$m (Vint len) **
             off_p  |-> primR Tint 1$m (Vint off) **
             nl_p   |-> primR Tint 1$m (Vint (-lit)) **
             rcid_p |-> primR Tint 1$m (Vint rcid) **
             v_p    |-> primR Tint 1$m (Vint v) **
             this |-> structR kernel_cls qs$m **
             coreR this qc c **
             dbR this qd db **
             this ,, _field (Field kernel_cls (field_name.Id "var_seen")) |-> primR (Tptr Tint) qps$m (Vptr vseen_p) **
             int_arrR qvs vseen_p l_vseen **
             lit_p |-> primR Tint ql$m (Vint lit) **
             (Forall (rp : ptr) (ret : bool),
                [| ret = true ->
                   let rcid0 := vreason_of_core c (SatModel.lit_var lit) in
                   0 <= rcid0 < db.(kdb_num_clauses) /\
                   z_nth db.(l_cl_garb) rcid0 1 = 0 /\
                   (forall q : Z, In q (clause_of_db db rcid0) -> q <> -lit ->
                      vlevel_of_core c (SatModel.lit_var q) = 0 \/
                      z_nth l_vseen (SatModel.lit_var q) 0 <> 0) |] -*
                this |-> structR kernel_cls qs$m -*
                coreR this qc c -*
                dbR this qd db -*
                this ,, _field (Field kernel_cls (field_name.Id "var_seen")) |-> primR (Tptr Tint) qps$m (Vptr vseen_p) -*
                int_arrR qvs vseen_p l_vseen -*
                lit_p |-> primR Tint ql$m (Vint lit) -*
                rp |-> primR Tbool 1$m (Vbool ret) -* Q rp))%I).
        iApply (wp_block_while_fuel tu _ _ _ _ _ I_lr (Z.to_nat len)
                  with "[Hk Hlen Hoff Hnlit Hrcid Hv Hst Hm Hu Hl Hts Hp He Hpv Hpl Hpt Hpr Hpp Hpe Hptr Hpc Hvals Hvlevel Hvtrail Hvreason Hvphase Hvelim Htrail Hctrl Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hps Hlvs Hlit HQ]").
        * (* Base `rem = 0` (`k = len`): return `true`! *)
          unfold I_lr.
          iDestruct 1 as (k [Hk_eq [Hk_b Hprefix]])
            "(Hk & Hlen & Hoff & Hnlit & Hrcid & Hv & Hst & Hcore & Hdb & Hps & Hlvs & Hlit & HQ)".
          assert (Hk_top : k = len) by lia.
          iStep (wp_cmp_locals tu _ Blt "k"%pstring "len"%pstring k_p len_p 1 1 k len false)
            with "Hk Hlen";
            [reflexivity | reflexivity |
             unfold int_bound, MAX_KERNEL_VARS in *; lia |
             unfold int_bound, MAX_KERNEL_VARS in *; lia |
             unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
          iIntros (ft0 Hft0) "[Hk Hlen]". iSplitR; [done|].
          iApply (wp_return_bool_const _ _ _ true); [reflexivity|].
          iIntros (rp) "Hrp".
          iApply (Kdel_int_elim k_p k); [done|]. iFrame "Hk".
          iApply (Kdel_int_elim len_p len); [done|]. iFrame "Hlen".
          iApply (Kdel_int_elim off_p off); [done|]. iFrame "Hoff".
          iApply (Kdel_int_elim nl_p (-lit)); [done|]. iFrame "Hnlit".
          iApply (Kdel_int_elim rcid_p rcid); [done|]. iFrame "Hrcid".
          iApply (Kdel_int_elim v_p v); [done|]. iFrame "Hv".
          iApply Kmeth_val_ret.
          iApply ("HQ" $! rp true with "[%] Hst Hcore Hdb Hps Hlvs Hlit Hrp").
          intros _. change (vreason_of_core c (SatModel.lit_var lit)) with rcid.
          split; [exact Hrc_bnd | split; [exact Hrc_g |]].
          intros q Hq_in Hq_ne.
          unfold clause_of_db in Hq_in; fold off len in Hq_in.
          apply In_iff_lookup in Hq_in as [idx Hidx].
          unfold z_slice in Hidx.
          apply lookup_take_Some in Hidx as [Hidx_dr Hidx_lt].
          rewrite lookup_drop in Hidx_dr.
          assert (Hj_lt : 0 <= Z.of_nat idx < k) by lia.
          assert (Hq_eq : z_nth db.(l_db_lits) (off + Z.of_nat idx) 0 = q).
          { apply z_nth_lookup; [lia|].
            replace (Z.to_nat (off + Z.of_nat idx)) with (Z.to_nat off + idx)%nat by lia.
            exact Hidx_dr. }
          pose proof (Hprefix (Z.of_nat idx) Hj_lt) as Hpj; cbv zeta in Hpj.
          rewrite Hq_eq in Hpj. exact (Hpj Hq_ne).
        * (* Step `0 <= k < len`: *)
          intros rem'. unfold I_lr.
          iDestruct 1 as (k [Hk_eq [Hk_b Hprefix]])
            "(Hk & Hlen & Hoff & Hnlit & Hrcid & Hv & Hst & Hcore & Hdb & Hps & Hlvs & Hlit & HQ)".
          assert (Hk_lt : 0 <= k < len) by lia.
          iStep (wp_cmp_locals tu _ Blt "k"%pstring "len"%pstring k_p len_p 1 1 k len true)
            with "Hk Hlen";
            [reflexivity | reflexivity |
             unfold int_bound, MAX_KERNEL_VARS in *; lia |
             unfold int_bound, MAX_KERNEL_VARS in *; lia |
             unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
          iIntros (ft1 Hft1) "[Hk Hlen]". iExists true. iSplitR; [done|].
          set (kp := off + k).
          set (qlit := z_nth db.(l_db_lits) kp 0).
          assert (Hlk_qlit : db.(l_db_lits) !! Z.to_nat kp = Some qlit)
            by (apply lookup_lt_z_nth; unfold kp; lia).
          assert (Hv_qlit : CdclModel.valid_lit_n N qlit).
          { rewrite List.Forall_forall in Hcl_v.
            exact (proj1 (Hcl_v qlit (lookup_in_z_slice db.(l_db_lits) off len k qlit Hoff_ge Hk_lt Hlk_qlit))). }
          unfold coreR, dbR, int_arrR.
          iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
          iDestruct "Hdb" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
          iStep (wp_decl_int_op_vars tu _ "kp"%pstring "off"%pstring "k"%pstring Badd _ _
                    off_p k_p 1 1 off k kp) with "Hoff Hk";
            [discriminate | discriminate | reflexivity | reflexivity |
             unfold int_bound, MAX_ARENA_CAP in *; lia |
             unfold int_bound, MAX_KERNEL_VARS in *; lia |
             unfold kp, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
          iIntros (kp_p) "Hoff Hk Hkp".
          iStep (wp_decl_int_arr tu _ "qlit"%pstring kernel_cls "db_lits"%pstring "kp"%pstring false)
            with "Hplits Hllits Hkp Hst";
            [discriminate | reflexivity | reflexivity | unfold kp; lia | exact Hlk_qlit |].
          iIntros (qlit_p) "Hplits Hllits Hkp Hst Hqlit".
          (* Shared `k = k + 1` continuation when `qlit` passes redundancy check: *)
          assert (Hstep_k :
            (qlit <> -lit ->
             vlevel_of_core c (SatModel.lit_var qlit) = 0 \/
             z_nth l_vseen (SatModel.lit_var qlit) 0 <> 0) ->
            qlit_p |-> primR Tint 1$m (Vint qlit) **
            kp_p   |-> primR Tint 1$m (Vint kp) **
            k_p    |-> primR Tint 1$m (Vint k) **
            len_p  |-> primR Tint 1$m (Vint len) **
            off_p  |-> primR Tint 1$m (Vint off) **
            nl_p   |-> primR Tint 1$m (Vint (-lit)) **
            rcid_p |-> primR Tint 1$m (Vint rcid) **
            v_p    |-> primR Tint 1$m (Vint v) **
            this |-> structR kernel_cls qs$m **
            coreR this qc c **
            dbR this qd db **
            this ,, _field (Field kernel_cls (field_name.Id "var_seen")) |-> primR (Tptr Tint) qps$m (Vptr vseen_p) **
            int_arrR qvs vseen_p l_vseen **
            lit_p |-> primR Tint ql$m (Vint lit) **
            (Forall (rp : ptr) (ret : bool),
               [| ret = true ->
                  let rcid0 := vreason_of_core c (SatModel.lit_var lit) in
                  0 <= rcid0 < db.(kdb_num_clauses) /\
                  z_nth db.(l_cl_garb) rcid0 1 = 0 /\
                  (forall q : Z, In q (clause_of_db db rcid0) -> q <> -lit ->
                     vlevel_of_core c (SatModel.lit_var q) = 0 \/
                     z_nth l_vseen (SatModel.lit_var q) 0 <> 0) |] -*
               this |-> structR kernel_cls qs$m -*
               coreR this qc c -*
               dbR this qd db -*
               this ,, _field (Field kernel_cls (field_name.Id "var_seen")) |-> primR (Tptr Tint) qps$m (Vptr vseen_p) -*
               int_arrR qvs vseen_p l_vseen -*
               lit_p |-> primR Tint ql$m (Vint lit) -*
               rp |-> primR Tbool 1$m (Vbool ret) -* Q rp)
            |-- wp_block tu
                  (Rbind "qlit"%pstring qlit_p (Rbind "kp"%pstring kp_p
                    (Rbind "k"%pstring k_p (Rbind "len"%pstring len_p (Rbind "off"%pstring off_p
                      (Rbind "neg_lit"%pstring nl_p (Rbind "rcid"%pstring rcid_p (Rbind "v"%pstring v_p
                        (Rbind "lit"%pstring lit_p (Remp (Some this) None Tbool))))))))))
                  [Sexpr (Eassign (Evar "k"%pstring Tint)
                     (Ebinop Badd (Ecast Cl2r (Evar "k"%pstring Tint)) (Eint 1 Tint) Tint) Tint)]
                  (Kdel_int qlit_p (Kdel_int kp_p
                    (Kloop (|> I_lr rem')
                      (Kseq (wp_block tu
                               (Rbind "k"%pstring k_p (Rbind "len"%pstring len_p (Rbind "off"%pstring off_p
                                 (Rbind "neg_lit"%pstring nl_p (Rbind "rcid"%pstring rcid_p (Rbind "v"%pstring v_p
                                   (Rbind "lit"%pstring lit_p (Remp (Some this) None Tbool))))))))
                               [Sreturn (Some (Ebool true))])
                            (Kdel_int k_p (Kdel_int len_p (Kdel_int off_p (Kdel_int nl_p
                              (Kdel_int rcid_p (Kdel_int v_p (Kmeth Q)))))))))))).
          { intros Hqlit_ok.
            iIntros "(Hqlit & Hkp & Hk & Hlen & Hoff & Hnlit & Hrcid & Hv & Hst & Hcore & Hdb & Hps & Hlvs & Hlit & HQ)".
            iStep (wp_stmt_op_local_const tu _ "k"%pstring Badd [] _ k_p k 1 (k + 1)) with "Hk";
              [exact cadical_tu_cpp17 | reflexivity |
               unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
               unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
            iIntros "Hk". iApply wp_block_nil.
            iApply (Kdel_int_elim qlit_p qlit); [done|]. iFrame "Hqlit".
            iApply (Kdel_int_elim kp_p kp); [done|]. iFrame "Hkp".
            iApply Kloop_elim_normal. iNext.
            unfold I_lr. iExists (k + 1). iFrame. iPureIntro.
            split; [lia | split; [lia |]].
            intros j Hj Hjne.
            destruct (Z.eq_dec j k) as [-> | Hjk];
              [exact (Hqlit_ok Hjne) | exact (Hprefix j ltac:(lia) Hjne)]. }
          iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (qlit <> -lit))
                    (qlit_p |-> primR Tint 1$m (Vint qlit) **
                     nl_p   |-> primR Tint 1$m (Vint (-lit)))) with "Hqlit Hnlit";
            [intros ?; apply wp_cmp_locals;
               [reflexivity | reflexivity |
                unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia |
                unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia | reflexivity] |].
          iSplit; iIntros (Hq_ne_b) "[Hqlit Hnlit]".
          -- apply bool_decide_eq_true_1 in Hq_ne_b.
             set (qv := Z.abs qlit).
             pose proof (CdclModel.valid_lit_n_var _ _ Hv_qlit) as Hqv_b.
             change (SatModel.lit_var qlit) with qv in Hqv_b.
             set (qlvl := z_nth c.(l_vlevel) qv 0).
             assert (Hlk_qlvl : c.(l_vlevel) !! Z.to_nat qv = Some qlvl) by (apply lookup_lt_z_nth; lia).
             assert (Hqlvl_b : 0 <= qlvl <= N)
               by (unfold qlvl; eapply Forall_z_nth; [exact (cwf_ib_vlevel _ _ Hcwf) | lia]).
             assert (Hqlvl_eq : qlvl = vlevel_of_core c qv).
             { unfold vlevel_of_core; fold N qlvl; replace ((1 <=? qv) && (qv <=? N)) with true by lia; reflexivity. }
             iStep (wp_decl_mcall1_local _ "qv"%pstring "qlit"%pstring fn_abs_lit m_abs_lit _ _
                       this qlit_p qs 1 qlit qv emp (this |-> structR kernel_cls qs$m))
               with "Hst Hqlit";
               [discriminate | reflexivity | reflexivity | exact m_abs_lit_in_tu | reflexivity | done | |].
             ++ intros p1 Qm. iIntros "(Hst & Hp1 & _ & HQm)".
                iApply (wp_m_abs_lit this p1 1 qlit with "[$Hp1 Hst HQm]");
                  [unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia|].
                iIntros (rp) "Hp1 Hrp". iApply ("HQm" with "Hp1 Hst Hrp").
             ++ iSplitR; [done|]. iIntros (qv_p) "Hst Hqlit Hqv".
                iStep (wp_decl_int_arr tu _ "qlvl"%pstring kernel_cls "var_level"%pstring "qv"%pstring false)
                  with "Hpl Hvlevel Hqv Hst";
                  [discriminate | reflexivity | reflexivity | lia | exact Hlk_qlvl |].
                iIntros (qlvl_p) "Hpl Hvlevel Hqv Hst Hqlvl".
                iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (qlvl > 0))
                          (qlvl_p |-> primR Tint 1$m (Vint qlvl))) with "Hqlvl";
                  [intros ?; apply wp_cmp_local_const;
                     [reflexivity | unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_0 | reflexivity] |].
                iSplit; iIntros (Hqlvl_gt) "Hqlvl".
                ** apply bool_decide_eq_true_1 in Hqlvl_gt.
                   set (qseen := z_nth l_vseen qv 0).
                   assert (Hlk_qs : l_vseen !! Z.to_nat qv = Some qseen) by (apply lookup_lt_z_nth; lia).
                   assert (Hib_qs : int_bound qseen)
                     by (unfold qseen; eapply Forall_z_nth; [exact Hib_vs | lia]).
                   iStep (wp_decl_int_arr tu _ "qseen"%pstring kernel_cls "var_seen"%pstring "qv"%pstring false)
                     with "Hps Hlvs Hqv Hst";
                     [discriminate | reflexivity | reflexivity | lia | exact Hlk_qs |].
                   iIntros (qs_p) "Hps Hlvs Hqv Hst Hqseen".
                   iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (qseen = 0))
                             (qs_p |-> primR Tint 1$m (Vint qseen))) with "Hqseen";
                     [intros ?; apply wp_cmp_local_const;
                        [reflexivity | exact Hib_qs | exact int_bound_0 | reflexivity] |].
                   iSplit; iIntros (Hqs0) "Hqseen".
                   --- (* `qseen == 0` -> early `return false;`! *)
                       iApply (wp_return_bool_const _ _ _ false); [reflexivity|].
                       iIntros (rp) "Hrp".
                       iApply Kseq_elim_ret_val.
                       iApply (Kdel_int_elim qs_p qseen); [done|]. iFrame "Hqseen".
                       iApply Kseq_elim_ret_val.
                       iApply (Kdel_int_elim qlvl_p qlvl); [done|]. iFrame "Hqlvl".
                       iApply (Kdel_int_elim qv_p qv); [done|]. iFrame "Hqv".
                       iApply Kseq_elim_ret_val.
                       iApply (Kdel_int_elim qlit_p qlit); [done|]. iFrame "Hqlit".
                       iApply (Kdel_int_elim kp_p kp); [done|]. iFrame "Hkp".
                       iApply Kloop_elim_ret_val. iApply Kseq_elim_ret_val.
                       iApply (Kdel_int_elim k_p k); [done|]. iFrame "Hk".
                       iApply (Kdel_int_elim len_p len); [done|]. iFrame "Hlen".
                       iApply (Kdel_int_elim off_p off); [done|]. iFrame "Hoff".
                       iApply (Kdel_int_elim nl_p (-lit)); [done|]. iFrame "Hnlit".
                       iApply (Kdel_int_elim rcid_p rcid); [done|]. iFrame "Hrcid".
                       iApply (Kdel_int_elim v_p v); [done|]. iFrame "Hv".
                       iApply Kmeth_val_ret.
                       iApply ("HQ" $! rp false with "[%] Hst [Hm Hu Hl Hts Hp He Hpv Hpl Hpt Hpr Hpp Hpe Hptr Hpc Hvals Hvlevel Hvtrail Hvreason Hvphase Hvelim Htrail Hctrl] [Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits] Hps Hlvs Hlit Hrp");
                         [intros Hbad; discriminate | unfold coreR, int_arrR; iFrame | unfold dbR, int_arrR; iFrame].
                   --- (* `qseen != 0`: *)
                       apply bool_decide_eq_false_1 in Hqs0.
                       iApply wp_block_nil.
                       iApply (Kdel_int_elim qs_p qseen); [done|]. iFrame "Hqseen".
                       iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply (Kdel_int_elim qlvl_p qlvl); [done|]. iFrame "Hqlvl".
                       iApply (Kdel_int_elim qv_p qv); [done|]. iFrame "Hqv".
                       iApply Kseq_elim_normal.
                       iApply (Hstep_k (fun _ => or_intror Hqs0)).
                       unfold coreR, dbR, int_arrR; iFrame.
                ** apply bool_decide_eq_false_1 in Hqlvl_gt.
                   assert (Hqlvl0 : vlevel_of_core c (SatModel.lit_var qlit) = 0)
                     by (change (SatModel.lit_var qlit) with qv; lia).
                   iApply wp_block_nil.
                   iApply (Kdel_int_elim qlvl_p qlvl); [done|]. iFrame "Hqlvl".
                   iApply (Kdel_int_elim qv_p qv); [done|]. iFrame "Hqv".
                   iApply Kseq_elim_normal.
                   iApply (Hstep_k (fun _ => or_introl Hqlvl0)).
                   unfold coreR, dbR, int_arrR; iFrame.
          -- apply bool_decide_eq_false_1 in Hq_ne_b.
             iApply (Hstep_k (fun Hne => False_ind _ (Hq_ne_b Hne))).
             unfold coreR, dbR, int_arrR; iFrame.
        * (* Establish `I_lr`: *)
          unfold I_lr, coreR, dbR, int_arrR. iExists 0. iFrame. iPureIntro.
          split; [lia | split; [lia | intros j Hj; lia]].
  Qed.

  (* ======================================================================== *)
  (** *** 3f. Pure Helpers & `CdclKernel::propagate()`                        *)
  (* ======================================================================== *)

  Definition core_inc_propagated (c : CoreData) : CoreData :=
    {| kc_max_var         := c.(kc_max_var);
       kc_unsat           := c.(kc_unsat);
       kc_level           := c.(kc_level);
       kc_trail_sz        := c.(kc_trail_sz);
       kc_propagated      := c.(kc_propagated) + 1;
       kc_eliminated_vars := c.(kc_eliminated_vars);
       p_vals    := c.(p_vals);    l_vals    := c.(l_vals);
       p_vlevel  := c.(p_vlevel);  l_vlevel  := c.(l_vlevel);
       p_vtrail  := c.(p_vtrail);  l_vtrail  := c.(l_vtrail);
       p_vreason := c.(p_vreason); l_vreason := c.(l_vreason);
       p_vphase  := c.(p_vphase);  l_vphase  := c.(l_vphase);
       p_velim   := c.(p_velim);   l_velim   := c.(l_velim);
       p_trail   := c.(p_trail);   l_trail   := c.(l_trail);
       p_control := c.(p_control); l_control := c.(l_control) |}.

  Lemma kernel_inc_propagated_preserves_inv (F_orig : SatModel.cnf) (kd : KernelData) :
    KernelInv F_orig kd ->
    kd.(kd_core).(kc_propagated) < kd.(kd_core).(kc_trail_sz) ->
    let kd' := {| kd_core  := core_inc_propagated kd.(kd_core);
                  kd_heur  := kd.(kd_heur);
                  kd_db    := kd.(kd_db);
                  kd_watch := kd.(kd_watch);
                  kd_occ   := kd.(kd_occ);
                  kd_ext   := kd.(kd_ext) |} in
    KernelInv F_orig kd' /\
    F_irred_of kd' = F_irred_of kd /\
    neg_decisions_up_to kd'.(kd_core) kd'.(kd_core).(kc_level) =
      neg_decisions_up_to kd.(kd_core) kd.(kd_core).(kc_level) /\
    kernel_solver_fuel kd' = kernel_solver_fuel kd.
  Proof.
    intros Hinv Hlt kd'.
    pose proof (kinv_core F_orig kd Hinv) as Hcwf.
    pose proof (cwf_prop_bnd _ _ Hcwf).
    assert (Hcwf' : CoreWF kd.(kd_db).(kdb_num_clauses) (core_inc_propagated kd.(kd_core))).
    { pose proof (cwf_vars_bnd _ _ Hcwf); pose proof (cwf_lvl_bnd _ _ Hcwf);
      pose proof (cwf_tsz_bnd _ _ Hcwf); pose proof (cwf_elim_bnd _ _ Hcwf);
      pose proof (cwf_sum_bnd _ _ Hcwf); pose proof (cwf_len_vals _ _ Hcwf);
      pose proof (cwf_len_vlevel _ _ Hcwf); pose proof (cwf_len_vtrail _ _ Hcwf);
      pose proof (cwf_len_vreason _ _ Hcwf); pose proof (cwf_len_vphase _ _ Hcwf);
      pose proof (cwf_len_velim _ _ Hcwf); pose proof (cwf_len_trail _ _ Hcwf);
      pose proof (cwf_len_control _ _ Hcwf); pose proof (cwf_ib_vals _ _ Hcwf);
      pose proof (cwf_ib_vlevel _ _ Hcwf); pose proof (cwf_ib_vtrail _ _ Hcwf);
      pose proof (cwf_ib_vreason _ _ Hcwf); pose proof (cwf_vreason_0 _ _ Hcwf);
      pose proof (cwf_ib_vphase _ _ Hcwf); pose proof (cwf_ib_velim _ _ Hcwf);
      pose proof (cwf_ib_trail _ _ Hcwf); pose proof (cwf_ib_control _ _ Hcwf);
      pose proof (cwf_vals_sym _ _ Hcwf); pose proof (cwf_elim_count _ _ Hcwf);
      pose proof (cwf_trail_entries _ _ Hcwf); pose proof (cwf_assigned_on_trail _ _ Hcwf);
      pose proof (cwf_unassigned_reason _ _ Hcwf); pose proof (cwf_control_levels _ _ Hcwf).
      constructor; simpl; try lia; assumption. }
    split.
    - constructor; simpl;
        [exact Hcwf' | exact (kinv_heur F_orig kd Hinv) | exact (kinv_db F_orig kd Hinv) |
         exact (kinv_watch F_orig kd Hinv) | exact (kinv_occ F_orig kd Hinv) |
         exact (kinv_ext F_orig kd Hinv) |
         destruct (kinv_sem F_orig kd Hinv) as [Hku Hka]; constructor; [exact Hku | exact Hka]].
    - refine (conj eq_refl (conj eq_refl eq_refl)).
  Qed.

  Lemma kernel_watch_update_preserves_inv (F_orig : SatModel.cnf) (kd : KernelData) (w' : WatchData) :
    KernelInv F_orig kd ->
    WatchWF kd.(kd_core).(kc_max_var) kd.(kd_db).(kdb_num_clauses) w' ->
    KernelInv F_orig
      {| kd_core  := kd.(kd_core);
         kd_heur  := kd.(kd_heur);
         kd_db    := kd.(kd_db);
         kd_watch := w';
         kd_occ   := kd.(kd_occ);
         kd_ext   := kd.(kd_ext) |}.
  Proof.
    intros Hinv Hwwf'.
    constructor; simpl;
      [exact (kinv_core F_orig kd Hinv) | exact (kinv_heur F_orig kd Hinv) |
       exact (kinv_db F_orig kd Hinv) | exact Hwwf' |
       exact (kinv_occ F_orig kd Hinv) | exact (kinv_ext F_orig kd Hinv) |
       destruct (kinv_sem F_orig kd Hinv) as [Hku Hka]; constructor; [exact Hku | exact Hka]].
  Qed.

  Definition watch_set_head (w : WatchData) (s h : Z) : WatchData :=
    {| kw_num_watches := w.(kw_num_watches);
       kw_watch_cap   := w.(kw_watch_cap);
       p_whead := w.(p_whead); l_whead := <[Z.to_nat s := h]> w.(l_whead);
       p_wblit := w.(p_wblit); l_wblit := w.(l_wblit);
       p_wcid  := w.(p_wcid);  l_wcid  := w.(l_wcid);
       p_wnext := w.(p_wnext); l_wnext := w.(l_wnext) |}.

  Lemma watch_set_head_wf (N NC : Z) (w : WatchData) (s h : Z) :
    0 <= N <= MAX_KERNEL_VARS ->
    WatchWF N NC w ->
    0 <= s < 2 * N ->
    -1 <= h < w.(kw_num_watches) ->
    WatchWF N NC (watch_set_head w s h).
  Proof.
    intros HN Hwf Hs Hh.
    pose proof (wwf_cnt_bnd _ _ _ Hwf); pose proof (wwf_cap_bnd _ _ _ Hwf);
    pose proof (wwf_len_head _ _ _ Hwf); pose proof (wwf_len_blit _ _ _ Hwf);
    pose proof (wwf_len_cid _ _ _ Hwf); pose proof (wwf_len_next _ _ _ Hwf);
    pose proof (wwf_ib_head _ _ _ Hwf); pose proof (wwf_ib_blit _ _ _ Hwf);
    pose proof (wwf_ib_cid _ _ _ Hwf); pose proof (wwf_ib_next _ _ _ Hwf);
    pose proof (wwf_head_rng _ _ _ Hwf) as Hhr;
    pose proof (wwf_node_rng _ _ _ Hwf) as Hnr.
    constructor; simpl; try assumption.
    - rewrite length_insert; assumption.
    - apply Forall_insert_Z; [assumption | unfold int_bound, MAX_ARENA_CAP in *; lia].
    - intros s' Hs'. destruct (Z.eq_dec s' s) as [-> | Hne];
        [rewrite z_nth_insert_eq; lia | rewrite z_nth_insert_ne; [exact (Hhr s' Hs') | lia..]].
  Qed.

  Definition watch_relink_keep_blit (w : WatchData) (wid s cur_h : Z) : WatchData :=
    {| kw_num_watches := w.(kw_num_watches);
       kw_watch_cap   := w.(kw_watch_cap);
       p_whead := w.(p_whead); l_whead := <[Z.to_nat s := wid]> w.(l_whead);
       p_wblit := w.(p_wblit); l_wblit := w.(l_wblit);
       p_wcid  := w.(p_wcid);  l_wcid  := w.(l_wcid);
       p_wnext := w.(p_wnext); l_wnext := <[Z.to_nat wid := cur_h]> w.(l_wnext) |}.

  Lemma watch_relink_keep_blit_wf (N NC : Z) (w : WatchData) (wid s cur_h : Z) :
    0 <= N <= MAX_KERNEL_VARS ->
    WatchWF N NC w ->
    0 <= wid < w.(kw_num_watches) ->
    0 <= s < 2 * N ->
    -1 <= cur_h < w.(kw_num_watches) ->
    WatchWF N NC (watch_relink_keep_blit w wid s cur_h).
  Proof.
    intros HN Hwf Hwid Hs Hch.
    pose proof (wwf_cnt_bnd _ _ _ Hwf); pose proof (wwf_cap_bnd _ _ _ Hwf);
    pose proof (wwf_len_head _ _ _ Hwf); pose proof (wwf_len_blit _ _ _ Hwf);
    pose proof (wwf_len_cid _ _ _ Hwf); pose proof (wwf_len_next _ _ _ Hwf);
    pose proof (wwf_ib_head _ _ _ Hwf); pose proof (wwf_ib_blit _ _ _ Hwf);
    pose proof (wwf_ib_cid _ _ _ Hwf); pose proof (wwf_ib_next _ _ _ Hwf);
    pose proof (wwf_head_rng _ _ _ Hwf) as Hhr;
    pose proof (wwf_node_rng _ _ _ Hwf) as Hnr.
    constructor; simpl; try assumption.
    - rewrite length_insert; assumption.
    - rewrite length_insert; assumption.
    - apply Forall_insert_Z; [assumption | unfold int_bound, MAX_ARENA_CAP in *; lia].
    - apply Forall_insert_Z; [assumption | unfold int_bound, MAX_ARENA_CAP in *; lia].
    - intros s' Hs'. destruct (Z.eq_dec s' s) as [-> | Hne];
        [rewrite z_nth_insert_eq; lia | rewrite z_nth_insert_ne; [exact (Hhr s' Hs') | lia..]].
    - intros u Hu. destruct (Hnr u Hu) as [Hb_u [Hc_u Hn_u]].
      split; [exact Hb_u | split; [exact Hc_u|]].
      destruct (Z.eq_dec u wid) as [-> | Hne];
        [rewrite z_nth_insert_eq; lia | rewrite z_nth_insert_ne; [exact Hn_u | lia..]].
  Qed.

  Definition watch_relink (w : WatchData) (wid s new_blit cur_h : Z) : WatchData :=
    {| kw_num_watches := w.(kw_num_watches);
       kw_watch_cap   := w.(kw_watch_cap);
       p_whead := w.(p_whead); l_whead := <[Z.to_nat s := wid]> w.(l_whead);
       p_wblit := w.(p_wblit); l_wblit := <[Z.to_nat wid := new_blit]> w.(l_wblit);
       p_wcid  := w.(p_wcid);  l_wcid  := w.(l_wcid);
       p_wnext := w.(p_wnext); l_wnext := <[Z.to_nat wid := cur_h]> w.(l_wnext) |}.

  Lemma watch_relink_wf (N NC : Z) (w : WatchData) (wid s new_blit cur_h : Z) :
    0 <= N <= MAX_KERNEL_VARS ->
    WatchWF N NC w ->
    0 <= wid < w.(kw_num_watches) ->
    0 <= s < 2 * N ->
    CdclModel.valid_lit_n N new_blit ->
    -1 <= cur_h < w.(kw_num_watches) ->
    WatchWF N NC (watch_relink w wid s new_blit cur_h).
  Proof.
    intros HN Hwf Hwid Hs Hvb Hch.
    pose proof (wwf_cnt_bnd _ _ _ Hwf); pose proof (wwf_cap_bnd _ _ _ Hwf);
    pose proof (wwf_len_head _ _ _ Hwf); pose proof (wwf_len_blit _ _ _ Hwf);
    pose proof (wwf_len_cid _ _ _ Hwf); pose proof (wwf_len_next _ _ _ Hwf);
    pose proof (wwf_ib_head _ _ _ Hwf); pose proof (wwf_ib_blit _ _ _ Hwf);
    pose proof (wwf_ib_cid _ _ _ Hwf); pose proof (wwf_ib_next _ _ _ Hwf);
    pose proof (wwf_head_rng _ _ _ Hwf) as Hhr;
    pose proof (wwf_node_rng _ _ _ Hwf) as Hnr.
    constructor; simpl; try assumption.
    - rewrite length_insert; assumption.
    - rewrite length_insert; assumption.
    - rewrite length_insert; assumption.
    - apply Forall_insert_Z; [assumption | unfold int_bound, MAX_ARENA_CAP in *; lia].
    - apply Forall_insert_Z; [assumption | unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia].
    - apply Forall_insert_Z; [assumption | unfold int_bound, MAX_ARENA_CAP in *; lia].
    - intros s' Hs'. destruct (Z.eq_dec s' s) as [-> | Hne];
        [rewrite z_nth_insert_eq; lia | rewrite z_nth_insert_ne; [exact (Hhr s' Hs') | lia..]].
    - intros u Hu. destruct (Hnr u Hu) as [Hb_u [Hc_u Hn_u]].
      destruct (Z.eq_dec u wid) as [-> | Hne].
      + rewrite !z_nth_insert_eq; [|lia..].
        split; [exact Hvb | split; [exact Hc_u | lia]].
      + rewrite !z_nth_insert_ne; [refine (conj Hb_u (conj Hc_u Hn_u)) | lia..].
  Qed.

  Lemma swap_equiv_irred (F_orig : SatModel.cnf) (kd0 : KernelData) (cid i j : Z)
      (pos' : list Z) (w' : WatchData) :
    KernelInv F_orig kd0 ->
    0 <= cid < kd0.(kd_db).(kdb_num_clauses) ->
    z_nth kd0.(kd_db).(l_cl_garb) cid 1 = 0 ->
    let db0 := kd0.(kd_db) in
    let off := z_nth db0.(l_cl_off) cid 0 in
    let len := z_nth db0.(l_cl_len) cid 0 in
    0 <= i < len -> 0 <= j < len ->
    let li := z_nth db0.(l_db_lits) (off + i) 0 in
    let lj := z_nth db0.(l_db_lits) (off + j) 0 in
    let lits' := <[Z.to_nat (off + j) := li]> (<[Z.to_nat (off + i) := lj]> db0.(l_db_lits)) in
    let db' := {| kdb_num_clauses := db0.(kdb_num_clauses);
                  kdb_clause_cap  := db0.(kdb_clause_cap);
                  kdb_num_lits    := db0.(kdb_num_lits);
                  kdb_lits_cap    := db0.(kdb_lits_cap);
                  p_cl_off  := db0.(p_cl_off);  l_cl_off  := db0.(l_cl_off);
                  p_cl_len  := db0.(p_cl_len);  l_cl_len  := db0.(l_cl_len);
                  p_cl_red  := db0.(p_cl_red);  l_cl_red  := db0.(l_cl_red);
                  p_cl_garb := db0.(p_cl_garb); l_cl_garb := db0.(l_cl_garb);
                  p_cl_glue := db0.(p_cl_glue); l_cl_glue := db0.(l_cl_glue);
                  p_cl_pos  := db0.(p_cl_pos);  l_cl_pos  := pos';
                  p_remap   := db0.(p_remap);   l_remap   := db0.(l_remap);
                  p_db_lits := db0.(p_db_lits); l_db_lits := lits' |} in
    let kd' := {| kd_core  := kd0.(kd_core);
                  kd_heur  := kd0.(kd_heur);
                  kd_db    := db';
                  kd_watch := w';
                  kd_occ   := kd0.(kd_occ);
                  kd_ext   := kd0.(kd_ext) |} in
    Z.of_nat (length pos') = db0.(kdb_clause_cap) ->
    List.Forall int_bound pos' ->
    WatchWF kd0.(kd_core).(kc_max_var) db0.(kdb_num_clauses) w' ->
    InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd').
  Proof.
    intros Hinv Hcid Hg0 db0 off len Hi Hj li lj lits' db' kd' Hlpos Hibpos Hwwf'.
    destruct (kernel_swap_clause_lits_preserves_inv F_orig kd0 cid i j pos' w'
                Hinv Hcid Hg0 Hi Hj Hlpos Hibpos Hwwf')
      as [_ [Hoth [Hinc1 Hinc2]]];
      cbv zeta in Hoth, Hinc1, Hinc2;
      fold db0 off li lj lits' db' in Hoth, Hinc1, Hinc2.
    assert (Hcids_eq : active_irred_cids db' = active_irred_cids db0) by reflexivity.
    intros V; unfold F_irred_of, active_irred_clauses, SatModel.sat_cnf; simpl.
    rewrite Hcids_eq !Forall_app !Forall_map !List.Forall_forall.
    change (kd_db kd0) with db0 in Hcid.
    fold db0.
    split.
    - intros [Hu Hirr]; split; [exact Hu | intros c2 Hc2].
      pose proof (Hirr c2 Hc2) as Hsat2.
      apply filter_In in Hc2 as [Hc2_seq Hc2_irr].
      apply in_map_iff in Hc2_seq as [n [<- Hn]]; apply in_seq in Hn.
      unfold clause_irred_b, clause_active_b in Hc2_irr.
      apply andb_true_iff in Hc2_irr as [Hc2_act _].
      apply andb_true_iff in Hc2_act as [_ Hc2_g0]; apply Z.eqb_eq in Hc2_g0.
      destruct (Z.eq_dec (Z.of_nat n) cid) as [Heq_nc | Hne].
      + rewrite !Heq_nc in Hsat2 *;
          unfold SatModel.sat_clause in *; rewrite !Exists_exists in Hsat2 *;
          destruct Hsat2 as [x [Hx Hev]]; exists x; split; [exact (Hinc2 x Hx) | exact Hev].
      + rewrite (Hoth (Z.of_nat n) ltac:(lia) Hne Hc2_g0); exact Hsat2.
    - intros [Hu Hirr]; split; [exact Hu | intros c2 Hc2].
      pose proof (Hirr c2 Hc2) as Hsat2.
      apply filter_In in Hc2 as [Hc2_seq Hc2_irr].
      apply in_map_iff in Hc2_seq as [n [<- Hn]]; apply in_seq in Hn.
      unfold clause_irred_b, clause_active_b in Hc2_irr.
      apply andb_true_iff in Hc2_irr as [Hc2_act _].
      apply andb_true_iff in Hc2_act as [_ Hc2_g0]; apply Z.eqb_eq in Hc2_g0.
      destruct (Z.eq_dec (Z.of_nat n) cid) as [Heq_nc | Hne].
      + rewrite !Heq_nc in Hsat2 *;
          unfold SatModel.sat_clause in *; rewrite !Exists_exists in Hsat2 *;
          destruct Hsat2 as [x [Hx Hev]]; exists x; split; [exact (Hinc1 x Hx) | exact Hev].
      + rewrite -(Hoth (Z.of_nat n) ltac:(lia) Hne Hc2_g0); exact Hsat2.
  Qed.

  Lemma unit_prop_preserves_extra (F_orig : SatModel.cnf) (kd0 : KernelData) (l0 cid : Z) (w' : WatchData) :
    KernelInv F_orig kd0 ->
    kd0.(kd_core).(kc_unsat) = false ->
    0 <= cid < kd0.(kd_db).(kdb_num_clauses) ->
    z_nth kd0.(kd_db).(l_cl_garb) cid 1 = 0 ->
    In l0 (clause_of_db kd0.(kd_db) cid) ->
    assign_of_core kd0.(kd_core) l0 = 0 ->
    (forall q : Z, In q (clause_of_db kd0.(kd_db) cid) -> q <> l0 ->
       assign_of_core kd0.(kd_core) q = -1) ->
    WatchWF kd0.(kd_core).(kc_max_var) kd0.(kd_db).(kdb_num_clauses) w' ->
    let c'  := core_assign_lit kd0.(kd_core) l0 cid in
    let kd' := {| kd_core  := c';
                  kd_heur  := kd0.(kd_heur);
                  kd_db    := kd0.(kd_db);
                  kd_watch := w';
                  kd_occ   := kd0.(kd_occ);
                  kd_ext   := kd0.(kd_ext) |} in
    InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd') /\
    neg_decisions_up_to c' c'.(kc_level) =
      neg_decisions_up_to kd0.(kd_core) kd0.(kd_core).(kc_level) /\
    (forall q : Z, CdclModel.valid_lit_n kd0.(kd_core).(kc_max_var) q ->
       assign_of_core kd0.(kd_core) q <> 0 ->
       assign_of_core c' q = assign_of_core kd0.(kd_core) q).
  Proof.
    intros Hinv Hnu Hcid Hg0 Hl0_in Ha0 Hothers Hwwf' c' kd'.
    set (c0  := kd0.(kd_core)) in *.
    set (db0 := kd0.(kd_db)) in *.
    set (N   := c0.(kc_max_var)) in *.
    pose proof (kinv_core F_orig kd0 Hinv) as Hcwf0; fold c0 db0 in Hcwf0.
    pose proof (kinv_db   F_orig kd0 Hinv) as Hdb0;  fold c0 db0 N in Hdb0.
    destruct (dbwf_active _ _ _ Hdb0 cid Hcid Hg0) as [_ [_ [_ Hcl_v]]].
    rewrite List.Forall_forall in Hcl_v.
    destruct (Hcl_v l0 Hl0_in) as [Hvl0 Hel0].
    pose proof (cwf_unassigned_room _ _ _ Hcwf0 Hvl0 Hel0 Ha0) as Hroom.
    pose proof (cwf_tsz_bnd _ _ Hcwf0); pose proof (cwf_len_trail _ _ Hcwf0);
    pose proof (cwf_len_vlevel _ _ Hcwf0); pose proof (cwf_vars_bnd _ _ Hcwf0);
    pose proof (cwf_len_vals _ _ Hcwf0).
    pose proof (CdclModel.valid_lit_n_var _ _ Hvl0) as Hvar_l0.
    assert (Hass_keep : forall q : Z, CdclModel.valid_lit_n N q ->
      assign_of_core c0 q <> 0 -> assign_of_core c' q = assign_of_core c0 q).
    { intros q Hvq Hq_nz.
      rewrite (assign_of_core_update c0 l0 cid q (proj1 (cwf_vars_bnd _ _ Hcwf0)) (cwf_len_vals _ _ Hcwf0) Hvl0 Hvq).
      destruct (Z.eqb_spec q l0) as [-> | _]; [congruence|].
      destruct (Z.eqb_spec q (-l0)) as [-> | _]; [|reflexivity].
      destruct (cwf_vals_sym _ _ Hcwf0 l0 Hvl0) as [_ Hsy]; rewrite Hsy Ha0 in Hq_nz; lia. }
    assert (Hneg_eq : neg_decisions_up_to c' c'.(kc_level) = neg_decisions_up_to c0 c0.(kc_level)).
    { unfold neg_decisions_up_to, control_of_core, c'; simpl.
      apply map_ext_in; intros dl Hdl; apply in_seq in Hdl.
      destruct (cwf_control_levels _ _ Hcwf0 (Z.of_nat dl) ltac:(lia)) as [Hcd_b _].
      unfold control_of_core in Hcd_b.
      rewrite z_nth_insert_ne; [reflexivity | lia..]. }
    assert (Htr_c' : trail_list c' = trail_list c0 ++ [l0]).
    { unfold trail_list, c'; simpl.
      replace (Z.to_nat (kc_trail_sz c0 + 1)) with (S (Z.to_nat (kc_trail_sz c0))) by lia.
      rewrite (take_S_lookup_Z (<[Z.to_nat (kc_trail_sz c0) := l0]> (l_trail c0))
                 (Z.to_nat (kc_trail_sz c0)) l0);
        [rewrite take_insert_ge_Z; [reflexivity | lia] | apply list_lookup_insert_eq; lia]. }
    assert (Hlvl_old : forall x, In x (trail_list c0) ->
      vlevel_of_core c' (SatModel.lit_var x) = vlevel_of_core c0 (SatModel.lit_var x)).
    { intros x Hx.
      unfold trail_list in Hx; apply In_iff_lookup in Hx as [idx Hidx].
      apply lookup_take_Some in Hidx as [Hidx_tr Hidx_lt].
      destruct (cwf_trail_entries _ _ Hcwf0 (Z.of_nat idx) ltac:(lia))
        as [li [Hli [Hvli [_ [Hali _]]]]].
      rewrite !Nat2Z.id in Hli; rewrite Hidx_tr in Hli; inversion Hli; subst li.
      assert (Hvar_ne : SatModel.lit_var x <> SatModel.lit_var l0).
      { intros Heq. destruct (cwf_vals_sym _ _ Hcwf0 x Hvli); destruct (cwf_vals_sym _ _ Hcwf0 l0 Hvl0).
        unfold SatModel.lit_var in Heq; destruct Hvli; destruct Hvl0.
        assert (Hx_pm : x = l0 \/ x = -l0) by lia; destruct Hx_pm as [-> | ->]; lia. }
      pose proof (CdclModel.valid_lit_n_var _ _ Hvli).
      unfold vlevel_of_core, c'; simpl; fold N.
      replace ((1 <=? SatModel.lit_var x) && (SatModel.lit_var x <=? N)) with true by lia.
      change (Z.abs l0) with (SatModel.lit_var l0); apply z_nth_insert_ne; lia. }
    assert (Hlvl_l0 : vlevel_of_core c' (SatModel.lit_var l0) = c0.(kc_level)).
    { unfold vlevel_of_core, c'; simpl; fold N.
      replace ((1 <=? SatModel.lit_var l0) && (SatModel.lit_var l0 <=? N)) with true by lia.
      change (Z.abs l0) with (SatModel.lit_var l0); apply z_nth_insert_eq; lia. }
    assert (Hequiv_F : InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd')).
    { destruct (Z.eq_dec c0.(kc_level) 0) as [Hlvl0 | Hlvl_pos].
      - destruct (ksi_active F_orig kd0 (kinv_sem F_orig kd0 Hinv) Hnu) as [_ [Hdb_ent0 _]].
        assert (Hl0_u : level0_trail_lits c' = level0_trail_lits c0 ++ [l0]).
        { unfold level0_trail_lits; rewrite Htr_c' filter_app; cbn [List.filter].
          rewrite Hlvl_l0 Hlvl0 Z.eqb_refl.
          f_equal; apply filter_ext_in; intros x Hx; rewrite (Hlvl_old x Hx); reflexivity. }
        intros V; unfold F_irred_of, level0_unit_clauses, SatModel.sat_cnf; simpl.
        rewrite Hl0_u map_app !Forall_app.
        split.
        + intros [Hu Hirr].
          assert (HV0 : SatModel.sat_cnf V (F_irred_of kd0))
            by (unfold F_irred_of, SatModel.sat_cnf; apply (proj2 (Forall_app _ _ _)); refine (conj Hu Hirr)).
          pose proof (Hdb_ent0 cid Hcid Hg0 V HV0) as Hsat_cid.
          unfold SatModel.sat_clause in Hsat_cid; apply Exists_exists in Hsat_cid as [q [Hq_in Hq_ev]].
          assert (Hev_l0 : SatModel.eval_lit V l0 = true).
          { destruct (Z.eq_dec q l0) as [-> | Hne]; [exact Hq_ev|].
            exfalso. pose proof (Hothers q Hq_in Hne) as Hq_m1.
            pose proof (proj1 (Hcl_v q Hq_in)) as Hvq.
            pose proof (CdclModel.valid_lit_n_var _ _ Hvq) as Hvar_q.
            assert (Hqv_nz : assign_of_core c0 (SatModel.lit_var q) <> 0).
            { destruct (cwf_vals_sym _ _ Hcwf0 q Hvq); unfold SatModel.lit_var; destruct Hvq;
                destruct (Z_lt_ge_dec 0 q);
                [replace (Z.abs q) with q by lia; lia | replace (Z.abs q) with (-q) by lia; lia]. }
            destruct (cwf_assigned_on_trail _ _ Hcwf0 _ Hvar_q Hqv_nz) as [_ [Hvt_q Htr_q]].
            destruct (cwf_trail_entries _ _ Hcwf0 _ Hvt_q) as [liq [Hliq [_ [_ [_ [_ Hlv_iq]]]]]].
            rewrite Htr_q in Hliq; inversion Hliq; subst liq.
            assert (Hq_lv0 : vlevel_of_core c0 (SatModel.lit_var q) = 0).
            { destruct (Z.eqb (assign_of_core c0 (SatModel.lit_var q)) 1);
                replace (SatModel.lit_var (- SatModel.lit_var q)) with (SatModel.lit_var q) in * by (unfold SatModel.lit_var; lia);
                replace (SatModel.lit_var (SatModel.lit_var q)) with (SatModel.lit_var q) in * by (unfold SatModel.lit_var; lia);
                lia. }
            pose proof (level0_falsified_entails_neg F_orig kd0 q Hinv Hnu Hvq Hq_m1 Hq_lv0 V HV0) as Hnq.
            inversion Hnq as [? ? Hev_nq | ? ? Hnil]; subst; [|inversion Hnil].
            destruct Hvq as [Hq_nz _].
            pose proof (SatModel.eval_lit_neg V q Hq_nz) as Hneg.
            unfold SatModel.lit_neg in Hneg; rewrite Hq_ev in Hneg; simpl in Hneg; congruence. }
          split; [|exact Hirr]; split;
            [exact Hu | constructor; [constructor 1; exact Hev_l0 | constructor]].
        + intros [[Hu _] Hirr]; refine (conj Hu Hirr).
      - assert (Hl0_u : level0_trail_lits c' = level0_trail_lits c0).
        { unfold level0_trail_lits; rewrite Htr_c' filter_app; cbn [List.filter].
          rewrite Hlvl_l0; replace (kc_level c0 =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hlvl_pos).
          rewrite app_nil_r; apply filter_ext_in; intros x Hx; rewrite (Hlvl_old x Hx); reflexivity. }
        unfold F_irred_of, level0_unit_clauses; simpl; rewrite Hl0_u.
        apply InprocessingModel.equiv_cnf_refl. }
    refine (conj Hequiv_F (conj Hneg_eq Hass_keep)).
  Qed.

  Theorem wp_m_propagate (this : ptr) (F_orig : SatModel.cnf) (kd0 : KernelData)
      (Q : ptr -> epred) :
    kd0.(kd_core).(kc_unsat) = false ->
    kernel_stateR this 1 F_orig kd0 **
    (Forall (rp : ptr) (ret : Z) (kd' : KernelData),
       [| kd'.(kd_core).(kc_max_var)         = kd0.(kd_core).(kc_max_var) /\
          kd'.(kd_core).(kc_unsat)           = false /\
          kd'.(kd_core).(kc_level)           = kd0.(kd_core).(kc_level) /\
          kd0.(kd_core).(kc_trail_sz)       <= kd'.(kd_core).(kc_trail_sz) /\
          kd'.(kd_core).(kc_eliminated_vars) = kd0.(kd_core).(kc_eliminated_vars) /\
          (forall v : Z, elim_of_core kd'.(kd_core) v = elim_of_core kd0.(kd_core) v) /\
          kd'.(kd_heur) = kd0.(kd_heur) /\
          kd'.(kd_occ)  = kd0.(kd_occ) /\
          kd'.(kd_ext)  = kd0.(kd_ext) /\
          neg_decisions_up_to kd'.(kd_core) kd'.(kd_core).(kc_level) =
            neg_decisions_up_to kd0.(kd_core) kd0.(kd_core).(kc_level) /\
          InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd') /\
          (kernel_solver_fuel kd' <= kernel_solver_fuel kd0)%nat /\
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
    (* `int neg_one = -1;` *)
    iApply (wp_decl_int_neg_const tu); [exact int_bound_1 | unfold int_bound; lia |].
    iIntros (m1_p) "Hm1".
    set (I_out := fun (rem_out : nat) =>
      (Exists (kd : KernelData),
         [| KernelInv F_orig kd /\
            kd.(kd_core).(kc_max_var)         = N /\
            kd.(kd_core).(kc_unsat)           = false /\
            kd.(kd_core).(kc_level)           = kd0.(kd_core).(kc_level) /\
            kd0.(kd_core).(kc_trail_sz)      <= kd.(kd_core).(kc_trail_sz) /\
            kd.(kd_core).(kc_eliminated_vars) = kd0.(kd_core).(kc_eliminated_vars) /\
            (forall v : Z, elim_of_core kd.(kd_core) v = elim_of_core kd0.(kd_core) v) /\
            kd.(kd_heur) = kd0.(kd_heur) /\
            kd.(kd_occ)  = kd0.(kd_occ) /\
            kd.(kd_ext)  = kd0.(kd_ext) /\
            neg_decisions_up_to kd.(kd_core) kd.(kd_core).(kc_level) =
              neg_decisions_up_to kd0.(kd_core) kd0.(kd_core).(kc_level) /\
            InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd) /\
            (kernel_solver_fuel kd <= kernel_solver_fuel kd0)%nat /\
            N - kd.(kd_core).(kc_propagated) <= Z.of_nat rem_out |] **
         m1_p |-> primR Tint 1$m (Vint (-1)) **
         kernel_rawR this 1 kd **
         (Forall (rp : ptr) (ret : Z) (kd' : KernelData),
            [| kd'.(kd_core).(kc_max_var)         = N /\
               kd'.(kd_core).(kc_unsat)           = false /\
               kd'.(kd_core).(kc_level)           = kd0.(kd_core).(kc_level) /\
               kd0.(kd_core).(kc_trail_sz)       <= kd'.(kd_core).(kc_trail_sz) /\
               kd'.(kd_core).(kc_eliminated_vars) = kd0.(kd_core).(kc_eliminated_vars) /\
               (forall v : Z, elim_of_core kd'.(kd_core) v = elim_of_core kd0.(kd_core) v) /\
               kd'.(kd_heur) = kd0.(kd_heur) /\
               kd'.(kd_occ)  = kd0.(kd_occ) /\
               kd'.(kd_ext)  = kd0.(kd_ext) /\
               neg_decisions_up_to kd'.(kd_core) kd'.(kd_core).(kc_level) =
                 neg_decisions_up_to kd0.(kd_core) kd0.(kd_core).(kc_level) /\
               InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd') /\
               (kernel_solver_fuel kd' <= kernel_solver_fuel kd0)%nat /\
               ((ret = -1 /\ kd'.(kd_core).(kc_propagated) = kd'.(kd_core).(kc_trail_sz)) \/
                (0 <= ret /\ ret < kd'.(kd_db).(kdb_num_clauses) /\
                 z_nth kd'.(kd_db).(l_cl_garb) ret 1 = 0 /\
                 List.Forall (fun l => assign_of_core kd'.(kd_core) l = -1)
                             (clause_of_db kd'.(kd_db) ret))) |] -*
            kernel_stateR this 1 F_orig kd' -*
            rp |-> primR Tint 1$m (Vint ret) -* Q rp))%I).
    iApply (wp_block_while_fuel tu _ _ _ _ _ I_out (Z.to_nat (N - kd0.(kd_core).(kc_propagated)))
              with "[Hm1 Hraw0 HQ]").
    - (* Base `rem_out = 0`: `propagated = N = trail_sz`, `return -1;` *)
      unfold I_out.
      iDestruct 1 as (kd (Hinv & Hmv & Hnu & Hlv & Htsz_ge & Helim & Hel_eq & Hh & Ho & He & Hnd & HeqF & Hfu & Hrem0))
        "(Hm1 & Hraw & HQ)".
      pose proof (kinv_core F_orig kd Hinv) as Hcwf.
      pose proof (cwf_prop_bnd _ _ Hcwf); pose proof (cwf_tsz_bnd _ _ Hcwf).
      assert (Heq_pt : kd.(kd_core).(kc_propagated) = kd.(kd_core).(kc_trail_sz)) by lia.
      unfold kernel_rawR, coreR.
      iDestruct "Hraw" as "(Hst & (Hm & Hu & Hl & Hts & Hp & Hc_rest) & Hk_rest)".
      iStep (wp_cmp_fields tu _ Blt kernel_cls "propagated"%pstring "trail_sz"%pstring
                this 1 1 1 kd.(kd_core).(kc_propagated) kd.(kd_core).(kc_trail_sz) false)
        with "Hp Hst Hts";
        [reflexivity |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
      iIntros (ft0 Hft0) "(Hp & Hst & Hts)". iSplitR; [done|].
      iApply wp_block_return_neg_const_r; [reflexivity | exact int_bound_1 | unfold int_bound; lia |].
      iIntros (rp) "Hrp".
      iApply (Kdel_int_elim m1_p (-1)); [done|]. iFrame "Hm1".
      iApply Kmeth_val_ret.
      iApply ("HQ" $! rp (-1) kd with "[%] [Hst Hm Hu Hl Hts Hp Hc_rest Hk_rest] Hrp").
      + refine (conj Hmv (conj Hnu (conj Hlv (conj Htsz_ge (conj Helim (conj Hel_eq
                (conj Hh (conj Ho (conj He (conj Hnd (conj HeqF (conj Hfu (or_introl (conj eq_refl Heq_pt)))))))))))))).
      + unfold kernel_stateR, kernel_rawR, coreR; iFrame; iPureIntro; exact Hinv.
    - (* Step `rem_out = S rem_out'`: *)
      intros rem_out'. unfold I_out.
      iDestruct 1 as (kd1 (Hinv1 & Hmv1 & Hnu1 & Hlv1 & Htsz1 & Helim1 & Hel_eq1 & Hh1 & Ho1 & He1 & Hnd1 & HeqF1 & Hfu1 & Hrem1))
        "(Hm1 & Hraw1 & HQ)".
      pose proof (kinv_core F_orig kd1 Hinv1) as Hcwf1.
      pose proof (kinv_watch F_orig kd1 Hinv1) as Hwwf1.
      pose proof (cwf_prop_bnd _ _ Hcwf1) as Hp1_b.
      pose proof (cwf_tsz_bnd  _ _ Hcwf1) as Hts1_b.
      pose proof (cwf_len_trail _ _ Hcwf1) as Hltr1.
      set (p_idx := kd1.(kd_core).(kc_propagated)).
      set (tsz1  := kd1.(kd_core).(kc_trail_sz)).
      unfold kernel_rawR, coreR.
      iDestruct "Hraw1" as "(Hst & (Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl) & Hheur & Hdb & Hwatch & Hocc & Hext)".
      iStep (wp_cmp_fields tu _ Blt kernel_cls "propagated"%pstring "trail_sz"%pstring
                this 1 1 1 p_idx tsz1 (bool_decide (p_idx < tsz1)))
        with "Hp Hst Hts";
        [reflexivity |
         unfold p_idx, int_bound, MAX_KERNEL_VARS in *; lia |
         unfold tsz1, int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
      iIntros (ft_o Hft_o) "(Hp & Hst & Hts)".
      destruct (bool_decide (p_idx < tsz1)) eqn:Hlt_pt.
      + (* `propagated < trail_sz`: pop next literal to propagate! *)
        apply bool_decide_eq_true_1 in Hlt_pt.
        iExists true. iSplitR; [done|].
        destruct (cwf_trail_entries _ _ Hcwf1 p_idx (conj (proj1 Hp1_b) Hlt_pt))
          as [tlit [Hlk_tlit [Hvtlit [_ [Ha_tlit _]]]]].
        rewrite Hmv1 in Hvtlit.
        set (flit := -tlit).
        pose proof (CdclModel.valid_lit_n_neg N tlit Hvtlit) as Hvflit; fold flit in Hvflit.
        assert (Ha_flit1 : assign_of_core kd1.(kd_core) flit = -1).
        { destruct (cwf_vals_sym _ _ Hcwf1 tlit ltac:(rewrite Hmv1; exact Hvtlit)) as [_ Hsy].
          unfold flit; rewrite Hsy Ha_tlit; reflexivity. }
        set (false_s := CdclModel.model_lit_index flit).
        pose proof (CdclModel.model_lit_index_bounds N flit Hvflit) as Hfs_b; fold false_s in Hfs_b.
        destruct (kernel_inc_propagated_preserves_inv F_orig kd1 Hinv1 Hlt_pt)
          as [Hinv_inc [HF_inc [Hnd_inc Hfu_inc]]].
        pose proof (wwf_cnt_bnd _ _ _ Hwwf1) as Hnw1_b.
        pose proof (wwf_cap_bnd _ _ _ Hwwf1) as Hwc1_b.
        pose proof (wwf_len_head _ _ _ Hwwf1) as Hlwh1; rewrite Hmv1 in Hlwh1.
        pose proof (wwf_head_rng _ _ _ Hwwf1 false_s ltac:(lia)) as Hwid0_b.
        set (wid0 := z_nth kd1.(kd_watch).(l_whead) false_s (-1)) in *.
        assert (Hlk_wh0 : kd1.(kd_watch).(l_whead) !! Z.to_nat false_s = Some wid0)
          by (apply lookup_lt_z_nth; lia).
        pose proof (watch_set_head_wf N kd1.(kd_db).(kdb_num_clauses) kd1.(kd_watch) false_s (-1)
                      HN_b ltac:(rewrite -Hmv1; exact Hwwf1) Hfs_b ltac:(lia)) as Hwwf_clr.
        iStep (wp_decl_int_field tu _ "p_idx"%pstring kernel_cls "propagated"%pstring _ _
                  this 1 1 p_idx) with "Hp Hst"; [reflexivity|].
        iIntros (pidx_p) "Hp Hst Hpidx".
        iStep (wp_stmt_set_field_var_const tu _ kernel_cls "propagated"%pstring "p_idx"%pstring Badd _ _
                  this pidx_p 1 1 p_idx p_idx 1 (p_idx + 1))
          with "Hp Hst Hpidx";
          [exact cadical_tu_cpp17 | reflexivity | reflexivity |
           unfold p_idx, int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
           unfold p_idx, tsz1, int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
        iIntros "Hp Hst Hpidx".
        unfold int_arrR.
        iStep (wp_decl_int_arr tu _ "true_lit"%pstring kernel_cls "trail_buf"%pstring "p_idx"%pstring false)
          with "Hptr Htrail Hpidx Hst";
          [discriminate | reflexivity | reflexivity | unfold p_idx; lia | exact Hlk_tlit |].
        iIntros (tl_p) "Hptr Htrail Hpidx Hst Htl".
        iStep (wp_decl_int_neg_var _ "false_lit"%pstring "true_lit"%pstring _ _ tl_p 1 tlit) with "Htl";
          [discriminate | reflexivity |
           unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia |
           unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia |].
        iIntros (fl_p) "Htl Hfl".
        iStep (wp_decl_mcall1_local _ "false_s"%pstring "false_lit"%pstring fn_lit_index m_lit_index _ _
                  this fl_p 1 1 flit false_s emp (this |-> structR kernel_cls 1$m))
          with "Hst Hfl";
          [discriminate | reflexivity | reflexivity | exact m_lit_index_in_tu | reflexivity | done | |].
        * intros p1 Qm. iIntros "(Hst & Hp1 & _ & HQm)".
          iApply (wp_m_lit_index this p1 1 flit with "[$Hp1 Hst HQm]");
            [unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia |].
          iIntros (rp) "Hp1 Hrp". iApply ("HQm" with "Hp1 Hst Hrp").
        * iSplitR; [done|]. iIntros (fs_p) "Hst Hfl Hfs".
          unfold watchR, int_arrR.
          iDestruct "Hwatch" as "(Hnw & Hwc & Hpwh & Hpwb & Hpwc & Hpwn & Hlwh & Hlwb & Hlwc & Hlwn)".
          iStep (wp_decl_int_arr tu _ "wid"%pstring kernel_cls "watch_head"%pstring "false_s"%pstring false)
            with "Hpwh Hlwh Hfs Hst";
            [discriminate | reflexivity | reflexivity | lia | exact Hlk_wh0 |].
          iIntros (wid_p) "Hpwh Hlwh Hfs Hst Hwid".
          iStep (wp_stmt_set_arr_vars tu _ kernel_cls "watch_head"%pstring "false_s"%pstring "neg_one"%pstring)
            with "Hpwh Hlwh Hst Hfs Hm1";
            [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_wh0 |].
          iIntros "Hpwh Hlwh Hst Hfs Hm1".
          set (NW := kd1.(kd_watch).(kw_num_watches)).
          iStep (wp_decl_int_field tu _ "guard"%pstring kernel_cls "num_watches"%pstring _ _
                    this 1 1 NW) with "Hnw Hst"; [reflexivity|].
          iIntros (gd_p) "Hnw Hst Hgd".
          (* Inner watch loop invariant `I_w`: *)
          set (I_w := fun (rem_w : nat) =>
            (Exists (kd_w : KernelData) (wid guard : Z),
               [| KernelInv F_orig kd_w /\
                  kd_w.(kd_core).(kc_max_var)         = N /\
                  kd_w.(kd_core).(kc_unsat)           = false /\
                  kd_w.(kd_core).(kc_level)           = kd0.(kd_core).(kc_level) /\
                  kd0.(kd_core).(kc_trail_sz)        <= kd_w.(kd_core).(kc_trail_sz) /\
                  kd_w.(kd_core).(kc_propagated)      = p_idx + 1 /\
                  kd_w.(kd_core).(kc_eliminated_vars) = kd0.(kd_core).(kc_eliminated_vars) /\
                  (forall v : Z, elim_of_core kd_w.(kd_core) v = elim_of_core kd0.(kd_core) v) /\
                  assign_of_core kd_w.(kd_core) flit  = -1 /\
                  kd_w.(kd_heur) = kd0.(kd_heur) /\
                  kd_w.(kd_occ)  = kd0.(kd_occ) /\
                  kd_w.(kd_ext)  = kd0.(kd_ext) /\
                  kd_w.(kd_db).(kdb_num_clauses)  = kd1.(kd_db).(kdb_num_clauses) /\
                  kd_w.(kd_watch).(kw_num_watches) = NW /\
                  neg_decisions_up_to kd_w.(kd_core) kd_w.(kd_core).(kc_level) =
                    neg_decisions_up_to kd0.(kd_core) kd0.(kd_core).(kc_level) /\
                  InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd_w) /\
                  (kernel_solver_fuel kd_w <= kernel_solver_fuel kd0)%nat /\
                  -1 <= wid < NW /\
                  0 <= guard <= NW /\
                  (rem_w = 0%nat -> wid < 0) /\
                  (guard < Z.of_nat rem_w \/ wid < 0) |] **
               gd_p   |-> primR Tint 1$m (Vint guard) **
               wid_p  |-> primR Tint 1$m (Vint wid) **
               fs_p   |-> primR Tint 1$m (Vint false_s) **
               fl_p   |-> primR Tint 1$m (Vint flit) **
               tl_p   |-> primR Tint 1$m (Vint tlit) **
               pidx_p |-> primR Tint 1$m (Vint p_idx) **
               m1_p   |-> primR Tint 1$m (Vint (-1)) **
               kernel_rawR this 1 kd_w **
               (Forall (rp : ptr) (ret : Z) (kd' : KernelData),
                  [| kd'.(kd_core).(kc_max_var)         = N /\
                     kd'.(kd_core).(kc_unsat)           = false /\
                     kd'.(kd_core).(kc_level)           = kd0.(kd_core).(kc_level) /\
                     kd0.(kd_core).(kc_trail_sz)       <= kd'.(kd_core).(kc_trail_sz) /\
                     kd'.(kd_core).(kc_eliminated_vars) = kd0.(kd_core).(kc_eliminated_vars) /\
                     (forall v : Z, elim_of_core kd'.(kd_core) v = elim_of_core kd0.(kd_core) v) /\
                     kd'.(kd_heur) = kd0.(kd_heur) /\
                     kd'.(kd_occ)  = kd0.(kd_occ) /\
                     kd'.(kd_ext)  = kd0.(kd_ext) /\
                     neg_decisions_up_to kd'.(kd_core) kd'.(kd_core).(kc_level) =
                       neg_decisions_up_to kd0.(kd_core) kd0.(kd_core).(kc_level) /\
                     InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd') /\
                     (kernel_solver_fuel kd' <= kernel_solver_fuel kd0)%nat /\
                     ((ret = -1 /\ kd'.(kd_core).(kc_propagated) = kd'.(kd_core).(kc_trail_sz)) \/
                      (0 <= ret /\ ret < kd'.(kd_db).(kdb_num_clauses) /\
                       z_nth kd'.(kd_db).(l_cl_garb) ret 1 = 0 /\
                       List.Forall (fun l => assign_of_core kd'.(kd_core) l = -1)
                                   (clause_of_db kd'.(kd_db) ret))) |] -*
                  kernel_stateR this 1 F_orig kd' -*
                  rp |-> primR Tint 1$m (Vint ret) -* Q rp))%I).
          (* Shared inner-loop exit helper (used at `rem_w = 0` and `wid < 0` in `S rem_w'`): *)
          assert (Hexit_w : forall (kd_w : KernelData) (wid guard : Z),
            KernelInv F_orig kd_w ->
            kd_w.(kd_core).(kc_max_var)         = N ->
            kd_w.(kd_core).(kc_unsat)           = false ->
            kd_w.(kd_core).(kc_level)           = kd0.(kd_core).(kc_level) ->
            kd0.(kd_core).(kc_trail_sz)        <= kd_w.(kd_core).(kc_trail_sz) ->
            kd_w.(kd_core).(kc_propagated)      = p_idx + 1 ->
            kd_w.(kd_core).(kc_eliminated_vars) = kd0.(kd_core).(kc_eliminated_vars) ->
            (forall v : Z, elim_of_core kd_w.(kd_core) v = elim_of_core kd0.(kd_core) v) ->
            kd_w.(kd_heur) = kd0.(kd_heur) ->
            kd_w.(kd_occ)  = kd0.(kd_occ) ->
            kd_w.(kd_ext)  = kd0.(kd_ext) ->
            neg_decisions_up_to kd_w.(kd_core) kd_w.(kd_core).(kc_level) =
              neg_decisions_up_to kd0.(kd_core) kd0.(kd_core).(kc_level) ->
            InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd_w) ->
            (kernel_solver_fuel kd_w <= kernel_solver_fuel kd0)%nat ->
            gd_p   |-> primR Tint 1$m (Vint guard) **
            wid_p  |-> primR Tint 1$m (Vint wid) **
            fs_p   |-> primR Tint 1$m (Vint false_s) **
            fl_p   |-> primR Tint 1$m (Vint flit) **
            tl_p   |-> primR Tint 1$m (Vint tlit) **
            pidx_p |-> primR Tint 1$m (Vint p_idx) **
            m1_p   |-> primR Tint 1$m (Vint (-1)) **
            kernel_rawR this 1 kd_w **
            (Forall (rp : ptr) (ret : Z) (kd' : KernelData),
               [| kd'.(kd_core).(kc_max_var)         = N /\
                  kd'.(kd_core).(kc_unsat)           = false /\
                  kd'.(kd_core).(kc_level)           = kd0.(kd_core).(kc_level) /\
                  kd0.(kd_core).(kc_trail_sz)       <= kd'.(kd_core).(kc_trail_sz) /\
                  kd'.(kd_core).(kc_eliminated_vars) = kd0.(kd_core).(kc_eliminated_vars) /\
                  (forall v : Z, elim_of_core kd'.(kd_core) v = elim_of_core kd0.(kd_core) v) /\
                  kd'.(kd_heur) = kd0.(kd_heur) /\
                  kd'.(kd_occ)  = kd0.(kd_occ) /\
                  kd'.(kd_ext)  = kd0.(kd_ext) /\
                  neg_decisions_up_to kd'.(kd_core) kd'.(kd_core).(kc_level) =
                    neg_decisions_up_to kd0.(kd_core) kd0.(kd_core).(kc_level) /\
                  InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd') /\
                  (kernel_solver_fuel kd' <= kernel_solver_fuel kd0)%nat /\
                  ((ret = -1 /\ kd'.(kd_core).(kc_propagated) = kd'.(kd_core).(kc_trail_sz)) \/
                   (0 <= ret /\ ret < kd'.(kd_db).(kdb_num_clauses) /\
                    z_nth kd'.(kd_db).(l_cl_garb) ret 1 = 0 /\
                    List.Forall (fun l => assign_of_core kd'.(kd_core) l = -1)
                                (clause_of_db kd'.(kd_db) ret))) |] -*
               kernel_stateR this 1 F_orig kd' -*
               rp |-> primR Tint 1$m (Vint ret) -* Q rp)
            |-- wp_block tu
                  (Rbind "guard"%pstring gd_p (Rbind "wid"%pstring wid_p
                    (Rbind "false_s"%pstring fs_p (Rbind "false_lit"%pstring fl_p
                      (Rbind "true_lit"%pstring tl_p (Rbind "p_idx"%pstring pidx_p
                        (Rbind "neg_one"%pstring m1_p (Remp (Some this) None Tint))))))))
                  []
                  (Kdel_int gd_p (Kdel_int wid_p (Kdel_int fs_p (Kdel_int fl_p
                    (Kdel_int tl_p (Kdel_int pidx_p
                      (Kloop (|> I_out rem_out')
                        (Kseq (wp_block tu (Rbind "neg_one"%pstring m1_p (Remp (Some this) None Tint))
                                [Sreturn (Some (Eunop Uminus (Eint 1 Tint) Tint))])
                          (Kdel_int m1_p (Kmeth Q))))))))))).
          { intros kd_w wid guard Hkw Hkm Hku Hkl Hkts Hkp Hke Hkel Hkh Hko Hkext Hknd HkeqF Hkfu.
            iIntros "(Hgd & Hwid & Hfs & Hfl & Htl & Hpidx & Hm1 & Hraw & HQ)".
            iApply wp_block_nil.
            iApply (Kdel_int_elim gd_p guard); [done|]. iFrame "Hgd".
            iApply (Kdel_int_elim wid_p wid); [done|]. iFrame "Hwid".
            iApply (Kdel_int_elim fs_p false_s); [done|]. iFrame "Hfs".
            iApply (Kdel_int_elim fl_p flit); [done|]. iFrame "Hfl".
            iApply (Kdel_int_elim tl_p tlit); [done|]. iFrame "Htl".
            iApply (Kdel_int_elim pidx_p p_idx); [done|]. iFrame "Hpidx".
            iApply Kloop_elim_normal. iNext.
            unfold I_out. iExists kd_w. iFrame. iPureIntro.
            refine (conj Hkw (conj Hkm (conj Hku (conj Hkl (conj Hkts (conj Hke (conj Hkel
                     (conj Hkh (conj Hko (conj Hkext (conj Hknd (conj HkeqF (conj Hkfu _))))))))))))).
            lia. }
          iApply (wp_block_while_fuel tu _ _ _ _ _ I_w (S (Z.to_nat NW))
                    with "[Hgd Hwid Hfs Hfl Htl Hpidx Hm1 Hst Hm Hu Hl Hts Hp He Hpv Hpl Hpt Hpr Hpp Hpe Hptr Hpc Hvals Hvlevel Hvtrail Hvreason Hvphase Hvelim Htrail Hctrl Hheur Hdb Hnw Hwc Hpwh Hpwb Hpwc Hpwn Hlwh Hlwb Hlwc Hlwn Hocc Hext HQ]").
          -- (* Base `rem_w = 0`: `wid < 0` *)
             unfold I_w.
             iDestruct 1 as (kd_w wid guard (Hkw & Hkm & Hku & Hkl & Hkts & Hkp & Hke & Hkel & _ & Hkh & Hko & Hkext & _ & _ & Hknd & HkeqF & Hkfu & Hwid_b & Hgd_b & Hw0 & _))
               "(Hgd & Hwid & Hfs & Hfl & Htl & Hpidx & Hm1 & Hraw & HQ)".
             pose proof (Hw0 eq_refl) as Hwid_neg.
             iStep (wp_cmp_local_const tu _ Bge "wid"%pstring wid_p 1 wid 0 false) with "Hwid";
               [reflexivity |
                unfold NW, int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_0 |
                unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
             iIntros (ft_w Hft_w) "Hwid". iSplitR; [done|].
             iApply (Hexit_w kd_w wid guard Hkw Hkm Hku Hkl Hkts Hkp Hke Hkel Hkh Hko Hkext Hknd HkeqF Hkfu).
             iFrame.
          -- (* Step `rem_w = S rem_w'`: *)
             intros rem_w'. unfold I_w.
             iDestruct 1 as (kd_w wid guard (Hkw & Hkm & Hku & Hkl & Hkts & Hkp & Hke & Hkel & Ha_fl & Hkh & Hko & Hkext & Hnc_eq & Hnw_eq & Hknd & HkeqF & Hkfu & Hwid_b & Hgd_b & Hw0 & Hwstep))
               "(Hgd & Hwid & Hfs & Hfl & Htl & Hpidx & Hm1 & Hraw & HQ)".
             iStep (wp_cmp_local_const tu _ Bge "wid"%pstring wid_p 1 wid 0 (bool_decide (wid >= 0))) with "Hwid";
               [reflexivity | unfold NW, int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_0 | reflexivity |].
             iIntros (ft_w Hft_w) "Hwid".
             destruct (bool_decide (wid >= 0)) eqn:Hwid_ge.
             ++ apply bool_decide_eq_true_1 in Hwid_ge.
                assert (Hwid_rng : 0 <= wid < NW) by lia.
                assert (Hgd_lt : guard < Z.of_nat (S rem_w')) by lia.
                iExists true. iSplitR; [done|].
                iStep (wp_block_if_seq_r tu _ _ _ _ _ _ (bool_decide (guard <= 0))
                          (gd_p |-> primR Tint 1$m (Vint guard))) with "Hgd";
                  [intros ?; apply wp_cmp_local_const;
                     [reflexivity | unfold NW, int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_0 | reflexivity] |].
                iSplit; iIntros (Hgd_le) "Hgd".
                ** (* `guard <= 0` -> `wid = -1;` *)
                   apply bool_decide_eq_true_1 in Hgd_le.
                   iStep (wp_stmt_set_local_neg_const _ "wid"%pstring [] _ wid_p wid 1) with "Hwid";
                     [reflexivity | exact int_bound_1 | unfold int_bound; lia |].
                   iIntros "Hwid". iApply wp_block_nil. iApply Kseq_elim_normal.
                   iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
                   unfold I_w. iExists kd_w, (-1), guard. iFrame. iPureIntro.
                   refine (conj Hkw (conj Hkm (conj Hku (conj Hkl (conj Hkts (conj Hkp (conj Hke
                            (conj Hkel (conj Ha_fl (conj Hkh (conj Hko (conj Hkext (conj Hnc_eq
                            (conj Hnw_eq (conj Hknd (conj HkeqF (conj Hkfu _))))))))))))))))); lia.
                ** (* `guard > 0`: inspect watch node `wid`! *)
                   apply bool_decide_eq_false_1 in Hgd_le.
                   assert (Hgd_pos : 1 <= guard) by lia.
                   pose proof (kinv_core  F_orig kd_w Hkw) as Hcwf_w.
                   pose proof (kinv_db    F_orig kd_w Hkw) as Hdbwf_w.
                   pose proof (kinv_watch F_orig kd_w Hkw) as Hwwf_w.
                   rewrite !Hkm in Hdbwf_w Hwwf_w.
                   set (w_cur  := kd_w.(kd_watch)) in *.
                   set (db_cur := kd_w.(kd_db)) in *.
                   set (c_cur  := kd_w.(kd_core)) in *.
                   set (NC_cur := db_cur.(kdb_num_clauses)) in *.
                   destruct (wwf_node_rng _ _ _ Hwwf_w wid ltac:(lia))
                     as [Hv_blit [Hcid_rng Hnwid_rng]].
                   set (nwid := z_nth w_cur.(l_wnext) wid (-1)) in *.
                   set (blit := z_nth w_cur.(l_wblit) wid 1) in *.
                   set (cid  := z_nth w_cur.(l_wcid)  wid 0) in *.
                   pose proof (wwf_len_next _ _ _ Hwwf_w) as Hlwn_w.
                   pose proof (wwf_len_blit _ _ _ Hwwf_w) as Hlwb_w.
                   pose proof (wwf_len_cid  _ _ _ Hwwf_w) as Hlwc_w.
                   pose proof (wwf_len_head _ _ _ Hwwf_w) as Hlwh_w.
                   pose proof (wwf_cnt_bnd  _ _ _ Hwwf_w) as Hnw_cap.
                   pose proof (dbwf_cnt_bnd _ _ _ Hdbwf_w) as Hnc_cap.
                   pose proof (dbwf_ccap_bnd _ _ _ Hdbwf_w) as Hccap_w.
                   pose proof (dbwf_lcnt_bnd _ _ _ Hdbwf_w) as Hnl_cap.
                   pose proof (dbwf_lcap_bnd _ _ _ Hdbwf_w) as Hlcap_w.
                   pose proof (dbwf_len_garb _ _ _ Hdbwf_w) as Hlgarb_w.
                   pose proof (dbwf_len_off  _ _ _ Hdbwf_w) as Hloff_w.
                   pose proof (dbwf_len_len  _ _ _ Hdbwf_w) as Hllen_w.
                   pose proof (dbwf_len_pos  _ _ _ Hdbwf_w) as Hlpos_w.
                   pose proof (dbwf_len_lits _ _ _ Hdbwf_w) as Hllits_w.
                   assert (Hlk_nwid : w_cur.(l_wnext) !! Z.to_nat wid = Some nwid) by (apply lookup_lt_z_nth; lia).
                   assert (Hlk_blit : w_cur.(l_wblit) !! Z.to_nat wid = Some blit) by (apply lookup_lt_z_nth; lia).
                   assert (Hlk_cid  : w_cur.(l_wcid)  !! Z.to_nat wid = Some cid)  by (apply lookup_lt_z_nth; lia).
                   set (garb := z_nth db_cur.(l_cl_garb) cid 1).
                   assert (Hlk_garb : db_cur.(l_cl_garb) !! Z.to_nat cid = Some garb) by (apply lookup_lt_z_nth; lia).
                   assert (Hib_garb : int_bound garb)
                     by (unfold garb; eapply Forall_z_nth; [exact (dbwf_ib_garb _ _ _ Hdbwf_w) | lia]).
                   unfold kernel_rawR, dbR, watchR, int_arrR; fold c_cur db_cur w_cur NC_cur.
                   iDestruct "Hraw" as "(Hst & Hcore & Hheur & (Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits) & (Hnw & Hwc & Hpwh & Hpwb & Hpwc & Hpwn & Hlwh & Hlwb & Hlwc & Hlwn) & Hocc & Hext)".
                   iStep (wp_stmt_op_local_const tu _ "guard"%pstring Bsub _ _ gd_p guard 1 (guard - 1)) with "Hgd";
                     [exact cadical_tu_cpp17 | reflexivity |
                      unfold NW, int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
                      unfold NW, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
                   iIntros "Hgd".
                   iStep (wp_decl_int_arr tu _ "next_wid"%pstring kernel_cls "watch_next"%pstring "wid"%pstring false)
                     with "Hpwn Hlwn Hwid Hst";
                     [discriminate | reflexivity | reflexivity | lia | exact Hlk_nwid |].
                   iIntros (nw_p) "Hpwn Hlwn Hwid Hst Hnwid".
                   iStep (wp_decl_int_arr tu _ "blit"%pstring kernel_cls "watch_blit"%pstring "wid"%pstring false)
                     with "Hpwb Hlwb Hwid Hst";
                     [discriminate | reflexivity | reflexivity | lia | exact Hlk_blit |].
                   iIntros (bl_p) "Hpwb Hlwb Hwid Hst Hblit".
                   iStep (wp_decl_int_arr tu _ "cid"%pstring kernel_cls "watch_cid"%pstring "wid"%pstring false)
                     with "Hpwc Hlwc Hwid Hst";
                     [discriminate | reflexivity | reflexivity | lia | exact Hlk_cid |].
                   iIntros (cid_p) "Hpwc Hlwc Hwid Hst Hcid".
                   iStep (wp_decl_int_arr tu _ "garb"%pstring kernel_cls "cl_garb"%pstring "cid"%pstring false)
                     with "Hpgarb Hlgarb Hcid Hst";
                     [discriminate | reflexivity | reflexivity | lia | exact Hlk_garb |].
                   iIntros (gb_p) "Hpgarb Hlgarb Hcid Hst Hgarb".
                   iStep (wp_block_if_seq_r tu _ _ _ _ _ _ (bool_decide (garb <> 0))
                             (gb_p |-> primR Tint 1$m (Vint garb))) with "Hgarb";
                     [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_garb | exact int_bound_0 | reflexivity] |].
                   iSplit; iIntros (Hgb_nz) "Hgarb".
                   --- (* Branch 1: `garb != 0` -> drop watch node, `wid = next_wid;` *)
                       iStep (wp_stmt_set_local_var tu _ "wid"%pstring "next_wid"%pstring [] _ wid_p nw_p 1 wid nwid)
                         with "Hwid Hnwid";
                         [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
                       iIntros "Hwid Hnwid". iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply (Kdel_int_elim gb_p garb); [done|]. iFrame "Hgarb".
                       iApply (Kdel_int_elim cid_p cid); [done|]. iFrame "Hcid".
                       iApply (Kdel_int_elim bl_p blit); [done|]. iFrame "Hblit".
                       iApply (Kdel_int_elim nw_p nwid); [done|]. iFrame "Hnwid".
                       iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
                       unfold I_w, kernel_rawR, dbR, watchR, int_arrR.
                       iExists kd_w, nwid, (guard - 1). iFrame. iPureIntro.
                       refine (conj Hkw (conj Hkm (conj Hku (conj Hkl (conj Hkts (conj Hkp (conj Hke
                                (conj Hkel (conj Ha_fl (conj Hkh (conj Hko (conj Hkext (conj Hnc_eq
                                (conj Hnw_eq (conj Hknd (conj HkeqF (conj Hkfu _)))))))))))))))));
                         split; [lia | split; [lia | split; [intros Heq_z0; lia | left; lia]]].
                   --- (* `garb == 0`: active clause `cid`! *)
                       apply bool_decide_eq_false_1 in Hgb_nz.
                       assert (Hg0 : z_nth db_cur.(l_cl_garb) cid 1 = 0) by (unfold garb in Hgb_nz; lia).
                       set (bval := assign_of_core c_cur blit).
                       pose proof (proj1 (cwf_vals_sym _ _ Hcwf_w blit ltac:(rewrite Hkm; exact Hv_blit))) as Hbval_tri;
                         fold bval in Hbval_tri.
                       iStep (wp_decl_mcall1_local _ "bval"%pstring "blit"%pstring fn_val m_val _ _
                                 this bl_p 1 1 blit bval
                                 (coreR this 1 c_cur)
                                 (this |-> structR kernel_cls 1$m ** coreR this 1 c_cur))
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
                           *** (* Branch 2: `bval > 0` -> keep watch on `false_s`, `wid = next_wid;` *)
                               set (cur_h := z_nth w_cur.(l_whead) false_s (-1)).
                               pose proof (wwf_head_rng _ _ _ Hwwf_w false_s Hfs_b) as Hch_b; fold cur_h in Hch_b.
                               assert (Hlk_ch : w_cur.(l_whead) !! Z.to_nat false_s = Some cur_h) by (apply lookup_lt_z_nth; lia).
                               assert (Hlk_wn : w_cur.(l_wnext) !! Z.to_nat wid = Some nwid) by exact Hlk_nwid.
                               pose proof (watch_relink_keep_blit_wf N NC_cur w_cur wid false_s cur_h
                                             HN_b Hwwf_w ltac:(lia) Hfs_b Hch_b) as Hwwf_b2.
                               pose proof (kernel_watch_update_preserves_inv F_orig kd_w
                                             (watch_relink_keep_blit w_cur wid false_s cur_h)
                                             Hkw ltac:(rewrite Hkm; exact Hwwf_b2)) as Hkw_b2.
                               iStep (wp_decl_int_arr tu _ "cur_h"%pstring kernel_cls "watch_head"%pstring "false_s"%pstring false)
                                 with "Hpwh Hlwh Hfs Hst";
                                 [discriminate | reflexivity | reflexivity | lia | exact Hlk_ch |].
                               iIntros (ch_p) "Hpwh Hlwh Hfs Hst Hch".
                               iStep (wp_stmt_set_arr_vars tu _ kernel_cls "watch_next"%pstring "wid"%pstring "cur_h"%pstring)
                                 with "Hpwn Hlwn Hst Hwid Hch";
                                 [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_wn |].
                               iIntros "Hpwn Hlwn Hst Hwid Hch".
                               iStep (wp_stmt_set_arr_vars tu _ kernel_cls "watch_head"%pstring "false_s"%pstring "wid"%pstring)
                                 with "Hpwh Hlwh Hst Hfs Hwid";
                                 [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_ch |].
                               iIntros "Hpwh Hlwh Hst Hfs Hwid".
                               iStep (wp_stmt_set_local_var tu _ "wid"%pstring "next_wid"%pstring [] _ wid_p nw_p 1 wid nwid)
                                 with "Hwid Hnwid";
                                 [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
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
                               iFrame. iPureIntro. simpl.
                               refine (conj Hkw_b2 (conj Hkm (conj Hku (conj Hkl (conj Hkts (conj Hkp (conj Hke
                                        (conj Hkel (conj Ha_fl (conj Hkh (conj Hko (conj Hkext (conj Hnc_eq
                                        (conj Hnw_eq (conj Hknd (conj HkeqF (conj Hkfu _)))))))))))))))));
                                 split; [lia | split; [lia | split; [intros Heq_z0; lia | left; lia]]].
                           *** (* `bval <= 0`: inspect `l0 = db_lits[off]` and `l1 = db_lits[off + 1]`! *)
                               destruct (dbwf_active _ _ _ Hdbwf_w cid Hcid_rng Hg0)
                                 as [Hoff_ge [Hlen_b [Hoff_end Hcl_v]]].
                               set (off := z_nth db_cur.(l_cl_off) cid 0) in *.
                               set (len := z_nth db_cur.(l_cl_len) cid 0) in *.
                               set (off1 := off + 1).
                               set (l0_init := z_nth db_cur.(l_db_lits) off 0).
                               set (l1_init := z_nth db_cur.(l_db_lits) off1 0).
                               assert (Hlk_off : db_cur.(l_cl_off) !! Z.to_nat cid = Some off) by (apply lookup_lt_z_nth; lia).
                               assert (Hlk_len : db_cur.(l_cl_len) !! Z.to_nat cid = Some len) by (apply lookup_lt_z_nth; lia).
                               assert (Hlk_l0i : db_cur.(l_db_lits) !! Z.to_nat off = Some l0_init) by (apply lookup_lt_z_nth; lia).
                               assert (Hlk_l1i : db_cur.(l_db_lits) !! Z.to_nat off1 = Some l1_init)
                                 by (apply lookup_lt_z_nth; unfold off1; lia).
                               assert (Hvl0_i : CdclModel.valid_lit_n N l0_init).
                               { rewrite List.Forall_forall in Hcl_v.
                                 exact (proj1 (Hcl_v l0_init
                                          (lookup_in_z_slice db_cur.(l_db_lits) off len 0 l0_init Hoff_ge ltac:(lia)
                                             ltac:(replace (off + 0) with off by lia; exact Hlk_l0i)))). }
                               assert (Hvl1_i : CdclModel.valid_lit_n N l1_init).
                               { rewrite List.Forall_forall in Hcl_v.
                                 exact (proj1 (Hcl_v l1_init
                                          (lookup_in_z_slice db_cur.(l_db_lits) off len 1 l1_init Hoff_ge ltac:(lia) Hlk_l1i))). }
                               iStep (wp_decl_int_arr tu _ "off"%pstring kernel_cls "cl_off"%pstring "cid"%pstring false)
                                 with "Hpoff Hloff Hcid Hst";
                                 [discriminate | reflexivity | reflexivity | lia | exact Hlk_off |].
                               iIntros (off_p) "Hpoff Hloff Hcid Hst Hoff".
                               iStep (wp_decl_int_arr tu _ "len"%pstring kernel_cls "cl_len"%pstring "cid"%pstring false)
                                 with "Hplen Hllen Hcid Hst";
                                 [discriminate | reflexivity | reflexivity | lia | exact Hlk_len |].
                               iIntros (len_p) "Hplen Hllen Hcid Hst Hlen".
                               iStep (wp_decl_int_op_var_const tu _ "off1"%pstring "off"%pstring Badd _ _
                                         off_p 1 off 1 off1) with "Hoff";
                                 [discriminate | reflexivity |
                                  unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
                                  unfold off1, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
                               iIntros (off1_p) "Hoff Hoff1".
                               iStep (wp_decl_int_arr tu _ "l0"%pstring kernel_cls "db_lits"%pstring "off"%pstring false)
                                 with "Hplits Hllits Hoff Hst";
                                 [discriminate | reflexivity | reflexivity | lia | exact Hlk_l0i |].
                               iIntros (l0_p) "Hplits Hllits Hoff Hst Hl0".
                               iStep (wp_decl_int_arr tu _ "l1"%pstring kernel_cls "db_lits"%pstring "off1"%pstring false)
                                 with "Hplits Hllits Hoff1 Hst";
                                 [discriminate | reflexivity | reflexivity | unfold off1; lia | exact Hlk_l1i |].
                               iIntros (l1_p) "Hplits Hllits Hoff1 Hst Hl1".
                               (* Normalize `if (l0 == false_lit)` via shared post-swap state `(kd_sw, l0, l1)`: *)
                               set (do_sw := bool_decide (l0_init = flit)).
                               set (lits_sw :=
                                 if do_sw
                                 then <[Z.to_nat off1 := l0_init]> (<[Z.to_nat off := l1_init]> db_cur.(l_db_lits))
                                 else db_cur.(l_db_lits)).
                               set (db_sw :=
                                 {| kdb_num_clauses := db_cur.(kdb_num_clauses);
                                    kdb_clause_cap  := db_cur.(kdb_clause_cap);
                                    kdb_num_lits    := db_cur.(kdb_num_lits);
                                    kdb_lits_cap    := db_cur.(kdb_lits_cap);
                                    p_cl_off  := db_cur.(p_cl_off);  l_cl_off  := db_cur.(l_cl_off);
                                    p_cl_len  := db_cur.(p_cl_len);  l_cl_len  := db_cur.(l_cl_len);
                                    p_cl_red  := db_cur.(p_cl_red);  l_cl_red  := db_cur.(l_cl_red);
                                    p_cl_garb := db_cur.(p_cl_garb); l_cl_garb := db_cur.(l_cl_garb);
                                    p_cl_glue := db_cur.(p_cl_glue); l_cl_glue := db_cur.(l_cl_glue);
                                    p_cl_pos  := db_cur.(p_cl_pos);  l_cl_pos  := db_cur.(l_cl_pos);
                                    p_remap   := db_cur.(p_remap);   l_remap   := db_cur.(l_remap);
                                    p_db_lits := db_cur.(p_db_lits); l_db_lits := lits_sw |}).
                               set (kd_sw :=
                                 {| kd_core  := c_cur;
                                    kd_heur  := kd_w.(kd_heur);
                                    kd_db    := db_sw;
                                    kd_watch := w_cur;
                                    kd_occ   := kd_w.(kd_occ);
                                    kd_ext   := kd_w.(kd_ext) |}).
                               set (l0 := if do_sw then l1_init else l0_init).
                               set (l1 := if do_sw then flit else l1_init).
                               assert (Hsw_ok :
                                 KernelInv F_orig kd_sw /\
                                 InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd_sw) /\
                                 z_nth lits_sw off 0 = l0 /\
                                 z_nth lits_sw off1 0 = l1 /\
                                 CdclModel.valid_lit_n N l0 /\
                                 CdclModel.valid_lit_n N l1).
                               { unfold kd_sw, db_sw, lits_sw, l0, l1, do_sw.
                                 destruct (bool_decide (l0_init = flit)) eqn:Hsw_b.
                                 - apply bool_decide_eq_true_1 in Hsw_b.
                                   pose proof (dbwf_ib_pos _ _ _ Hdbwf_w) as Hib_pos_w.
                                   destruct (kernel_swap_clause_lits_preserves_inv F_orig kd_w cid 0 1
                                               db_cur.(l_cl_pos) w_cur Hkw Hcid_rng Hg0
                                               ltac:(unfold len, db_cur in *; lia) ltac:(unfold len, db_cur in *; lia) Hlpos_w Hib_pos_w
                                               ltac:(rewrite Hkm; exact Hwwf_w)) as [Hinv_s _].
                                   pose proof (swap_equiv_irred F_orig kd_w cid 0 1
                                                 db_cur.(l_cl_pos) w_cur Hkw Hcid_rng Hg0
                                                 ltac:(unfold len, db_cur in *; lia) ltac:(unfold len, db_cur in *; lia) Hlpos_w Hib_pos_w
                                                 ltac:(rewrite Hkm; exact Hwwf_w)) as Heq_s.
                                   cbv zeta in Hinv_s, Heq_s; fold db_cur off in Hinv_s, Heq_s.
                                   replace (off + 0) with off in Hinv_s, Heq_s by lia.
                                   fold off1 l0_init l1_init in Hinv_s, Heq_s.
                                   split; [exact Hinv_s|].
                                   split; [exact (InprocessingModel.equiv_cnf_trans _ _ _ HkeqF Heq_s)|].
                                   split; [rewrite z_nth_insert_ne; [apply z_nth_insert_eq; rewrite ?length_insert; unfold off1 in *; lia | rewrite ?length_insert; unfold off1 in *; lia..]|].
                                   split; [rewrite z_nth_insert_eq; [congruence | rewrite ?length_insert; unfold off1 in *; lia]|].
                                   refine (conj Hvl1_i Hvflit).
                                 - unfold c_cur, w_cur, db_cur, l0_init, l1_init;
                                   destruct kd_w as [? ? [? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ?] ? ? ?];
                                   refine (conj Hkw (conj HkeqF (conj eq_refl (conj eq_refl (conj Hvl0_i Hvl1_i))))). }
                               destruct Hsw_ok as (Hinv_sw & HeqF_sw & Hsw_l0 & Hsw_l1 & Hvl0 & Hvl1).
                               assert (Hafter_sw0 : forall {ρ_sw1 ρ_sw2 ρ_sw3 ρ_sw4 ρ_sw5 : region} ss_sw0,
                                 ss_sw0 =
                                   [Sif None None (Ebinop Bneq (Ecast Cl2r (Evar "l1"%pstring Tint)) (Ecast Cl2r (Evar "false_lit"%pstring Tint)) Tbool)
                                      (Sseq [Sdecl [Dvar "cur_h"%pstring Tint (Some (Ecast Cl2r (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "watch_head") false (Tptr Tint))) (Ecast Cl2r (Evar "false_s"%pstring Tint)) Tint)))];
                                             Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "watch_next") false (Tptr Tint))) (Ecast Cl2r (Evar "wid"%pstring Tint)) Tint) (Ecast Cl2r (Evar "cur_h"%pstring Tint)) Tint);
                                             Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "watch_head") false (Tptr Tint))) (Ecast Cl2r (Evar "false_s"%pstring Tint)) Tint) (Ecast Cl2r (Evar "wid"%pstring Tint)) Tint);
                                             Sexpr (Eassign (Evar "wid"%pstring Tint) (Ecast Cl2r (Evar "next_wid"%pstring Tint)) Tint)])
                                      (Sseq
                                        [Sdecl [Dvar "v0"%pstring Tint (Some (Emember_call true (inl (fn_val, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint]))) (Ethis (Tptr (Tnamed kernel_cls))) [Ecast Cl2r (Evar "l0"%pstring Tint)]))];
                                         Sif None None (Ebinop Bgt (Ecast Cl2r (Evar "v0"%pstring Tint)) (Eint 0 Tint) Tbool)
                                           (Sseq [Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "watch_blit") false (Tptr Tint))) (Ecast Cl2r (Evar "wid"%pstring Tint)) Tint) (Ecast Cl2r (Evar "l0"%pstring Tint)) Tint);
                                                  Sdecl [Dvar "cur_h"%pstring Tint (Some (Ecast Cl2r (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "watch_head") false (Tptr Tint))) (Ecast Cl2r (Evar "false_s"%pstring Tint)) Tint)))];
                                                  Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "watch_next") false (Tptr Tint))) (Ecast Cl2r (Evar "wid"%pstring Tint)) Tint) (Ecast Cl2r (Evar "cur_h"%pstring Tint)) Tint);
                                                  Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "watch_head") false (Tptr Tint))) (Ecast Cl2r (Evar "false_s"%pstring Tint)) Tint) (Ecast Cl2r (Evar "wid"%pstring Tint)) Tint);
                                                  Sexpr (Eassign (Evar "wid"%pstring Tint) (Ecast Cl2r (Evar "next_wid"%pstring Tint)) Tint)])
                                           (Sseq
                                             [Sdecl [Dvar "start_pos"%pstring Tint (Some (Ecast Cl2r (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "cl_pos") false (Tptr Tint))) (Ecast Cl2r (Evar "cid"%pstring Tint)) Tint)))];
                                              Sif None None (Ebinop Blt (Ecast Cl2r (Evar "start_pos"%pstring Tint)) (Eint 2 Tint) Tbool)
                                                (Sseq [Sexpr (Eassign (Evar "start_pos"%pstring Tint) (Eint 2 Tint) Tint)]) Sskip;
                                              Sif None None (Ebinop Bgt (Ecast Cl2r (Evar "start_pos"%pstring Tint)) (Ecast Cl2r (Evar "len"%pstring Tint)) Tbool)
                                                (Sseq [Sexpr (Eassign (Evar "start_pos"%pstring Tint) (Eint 2 Tint) Tint)]) Sskip;
                                              Sdecl [Dvar "found_k"%pstring Tint (Some (Eunop Uminus (Eint 1 Tint) Tint))];
                                              Sdecl [Dvar "k"%pstring Tint (Some (Ecast Cl2r (Evar "start_pos"%pstring Tint)))];
                                              Swhile None (Ebinop Blt (Ecast Cl2r (Evar "k"%pstring Tint)) (Ecast Cl2r (Evar "len"%pstring Tint)) Tbool)
                                                (Sseq [Sdecl [Dvar "kp"%pstring Tint (Some (Ebinop Badd (Ecast Cl2r (Evar "off"%pstring Tint)) (Ecast Cl2r (Evar "k"%pstring Tint)) Tint))];
                                                       Sdecl [Dvar "lk"%pstring Tint (Some (Ecast Cl2r (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "db_lits") false (Tptr Tint))) (Ecast Cl2r (Evar "kp"%pstring Tint)) Tint)))];
                                                       Sdecl [Dvar "vk"%pstring Tint (Some (Emember_call true (inl (fn_val, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint]))) (Ethis (Tptr (Tnamed kernel_cls))) [Ecast Cl2r (Evar "lk"%pstring Tint)]))];
                                                       Sif None None (Ebinop Bge (Ecast Cl2r (Evar "vk"%pstring Tint)) (Eint 0 Tint) Tbool)
                                                         (Sseq [Sexpr (Eassign (Evar "found_k"%pstring Tint) (Ecast Cl2r (Evar "k"%pstring Tint)) Tint);
                                                                Sexpr (Eassign (Evar "k"%pstring Tint) (Ecast Cl2r (Evar "len"%pstring Tint)) Tint)])
                                                         (Sseq [Sexpr (Eassign (Evar "k"%pstring Tint) (Ebinop Badd (Ecast Cl2r (Evar "k"%pstring Tint)) (Eint 1 Tint) Tint) Tint)])]);
                                              Sif None None (Ebinop Blt (Ecast Cl2r (Evar "found_k"%pstring Tint)) (Eint 0 Tint) Tbool)
                                                (Sseq [Sexpr (Eassign (Evar "k"%pstring Tint) (Eint 2 Tint) Tint);
                                                       Swhile None (Ebinop Blt (Ecast Cl2r (Evar "k"%pstring Tint)) (Ecast Cl2r (Evar "start_pos"%pstring Tint)) Tbool)
                                                         (Sseq [Sdecl [Dvar "kp"%pstring Tint (Some (Ebinop Badd (Ecast Cl2r (Evar "off"%pstring Tint)) (Ecast Cl2r (Evar "k"%pstring Tint)) Tint))];
                                                                Sdecl [Dvar "lk"%pstring Tint (Some (Ecast Cl2r (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "db_lits") false (Tptr Tint))) (Ecast Cl2r (Evar "kp"%pstring Tint)) Tint)))];
                                                                Sdecl [Dvar "vk"%pstring Tint (Some (Emember_call true (inl (fn_val, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint]))) (Ethis (Tptr (Tnamed kernel_cls))) [Ecast Cl2r (Evar "lk"%pstring Tint)]))];
                                                                Sif None None (Ebinop Bge (Ecast Cl2r (Evar "vk"%pstring Tint)) (Eint 0 Tint) Tbool)
                                                                  (Sseq [Sexpr (Eassign (Evar "found_k"%pstring Tint) (Ecast Cl2r (Evar "k"%pstring Tint)) Tint);
                                                                         Sexpr (Eassign (Evar "k"%pstring Tint) (Ecast Cl2r (Evar "start_pos"%pstring Tint)) Tint)])
                                                                  (Sseq [Sexpr (Eassign (Evar "k"%pstring Tint) (Ebinop Badd (Ecast Cl2r (Evar "k"%pstring Tint)) (Eint 1 Tint) Tint) Tint)])])])
                                                Sskip;
                                              Sif None None (Ebinop Bge (Ecast Cl2r (Evar "found_k"%pstring Tint)) (Eint 2 Tint) Tbool)
                                                (Sseq [Sdecl [Dvar "fp"%pstring Tint (Some (Ebinop Badd (Ecast Cl2r (Evar "off"%pstring Tint)) (Ecast Cl2r (Evar "found_k"%pstring Tint)) Tint))];
                                                       Sdecl [Dvar "new_wlit"%pstring Tint (Some (Ecast Cl2r (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "db_lits") false (Tptr Tint))) (Ecast Cl2r (Evar "fp"%pstring Tint)) Tint)))];
                                                       Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "db_lits") false (Tptr Tint))) (Ecast Cl2r (Evar "off1"%pstring Tint)) Tint) (Ecast Cl2r (Evar "new_wlit"%pstring Tint)) Tint);
                                                       Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "db_lits") false (Tptr Tint))) (Ecast Cl2r (Evar "fp"%pstring Tint)) Tint) (Ecast Cl2r (Evar "false_lit"%pstring Tint)) Tint);
                                                       Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "cl_pos") false (Tptr Tint))) (Ecast Cl2r (Evar "cid"%pstring Tint)) Tint) (Ecast Cl2r (Evar "found_k"%pstring Tint)) Tint);
                                                       Sdecl [Dvar "new_s"%pstring Tint (Some (Emember_call true (inl (fn_lit_index, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint]))) (Ethis (Tptr (Tnamed kernel_cls))) [Ecast Cl2r (Evar "new_wlit"%pstring Tint)]))];
                                                       Sdecl [Dvar "new_h"%pstring Tint (Some (Ecast Cl2r (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "watch_head") false (Tptr Tint))) (Ecast Cl2r (Evar "new_s"%pstring Tint)) Tint)))];
                                                       Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "watch_blit") false (Tptr Tint))) (Ecast Cl2r (Evar "wid"%pstring Tint)) Tint) (Ecast Cl2r (Evar "l0"%pstring Tint)) Tint);
                                                       Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "watch_next") false (Tptr Tint))) (Ecast Cl2r (Evar "wid"%pstring Tint)) Tint) (Ecast Cl2r (Evar "new_h"%pstring Tint)) Tint);
                                                       Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "watch_head") false (Tptr Tint))) (Ecast Cl2r (Evar "new_s"%pstring Tint)) Tint) (Ecast Cl2r (Evar "wid"%pstring Tint)) Tint);
                                                       Sexpr (Eassign (Evar "wid"%pstring Tint) (Ecast Cl2r (Evar "next_wid"%pstring Tint)) Tint)])
                                                (Sseq [Sdecl [Dvar "cur_h"%pstring Tint (Some (Ecast Cl2r (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "watch_head") false (Tptr Tint))) (Ecast Cl2r (Evar "false_s"%pstring Tint)) Tint)))];
                                                       Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "watch_blit") false (Tptr Tint))) (Ecast Cl2r (Evar "wid"%pstring Tint)) Tint) (Ecast Cl2r (Evar "l0"%pstring Tint)) Tint);
                                                       Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "watch_next") false (Tptr Tint))) (Ecast Cl2r (Evar "wid"%pstring Tint)) Tint) (Ecast Cl2r (Evar "cur_h"%pstring Tint)) Tint);
                                                       Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "watch_head") false (Tptr Tint))) (Ecast Cl2r (Evar "false_s"%pstring Tint)) Tint) (Ecast Cl2r (Evar "wid"%pstring Tint)) Tint);
                                                       Sif None None (Ebinop Blt (Ecast Cl2r (Evar "v0"%pstring Tint)) (Eint 0 Tint) Tbool)
                                                         (Sseq [Sdecl [Dvar "rem"%pstring Tint (Some (Ecast Cl2r (Evar "next_wid"%pstring Tint)))];
                                                                Sdecl [Dvar "g2"%pstring Tint (Some (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "num_watches") false Tint)))];
                                                                Swhile None (Ebinop Bge (Ecast Cl2r (Evar "rem"%pstring Tint)) (Eint 0 Tint) Tbool)
                                                                  (Sseq [Sif None None (Ebinop Ble (Ecast Cl2r (Evar "g2"%pstring Tint)) (Eint 0 Tint) Tbool)
                                                                           (Sseq [Sexpr (Eassign (Evar "rem"%pstring Tint) (Eunop Uminus (Eint 1 Tint) Tint) Tint)])
                                                                           (Sseq [Sexpr (Eassign (Evar "g2"%pstring Tint) (Ebinop Bsub (Ecast Cl2r (Evar "g2"%pstring Tint)) (Eint 1 Tint) Tint) Tint);
                                                                                  Sdecl [Dvar "nrem"%pstring Tint (Some (Ecast Cl2r (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "watch_next") false (Tptr Tint))) (Ecast Cl2r (Evar "rem"%pstring Tint)) Tint)))];
                                                                                  Sdecl [Dvar "h2"%pstring Tint (Some (Ecast Cl2r (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "watch_head") false (Tptr Tint))) (Ecast Cl2r (Evar "false_s"%pstring Tint)) Tint)))];
                                                                                  Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "watch_next") false (Tptr Tint))) (Ecast Cl2r (Evar "rem"%pstring Tint)) Tint) (Ecast Cl2r (Evar "h2"%pstring Tint)) Tint);
                                                                                  Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "watch_head") false (Tptr Tint))) (Ecast Cl2r (Evar "false_s"%pstring Tint)) Tint) (Ecast Cl2r (Evar "rem"%pstring Tint)) Tint);
                                                                                  Sexpr (Eassign (Evar "rem"%pstring Tint) (Ecast Cl2r (Evar "nrem"%pstring Tint)) Tint)])]);
                                                                Sreturn (Some (Ecast Cl2r (Evar "cid"%pstring Tint)))])
                                                         (Sseq [Sexpr (Emember_call true (inl (fn_assign_lit, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint; Tint]))) (Ethis (Tptr (Tnamed kernel_cls))) [Ecast Cl2r (Evar "l0"%pstring Tint); Ecast Cl2r (Evar "cid"%pstring Tint)]);
                                                                Sexpr (Eassign (Evar "wid"%pstring Tint) (Ecast Cl2r (Evar "next_wid"%pstring Tint)) Tint)])])])])] ->
                                 l1_p   |-> primR Tint 1$m (Vint l1) **
                                 l0_p   |-> primR Tint 1$m (Vint l0) **
                                 off1_p |-> primR Tint 1$m (Vint off1) **
                                 len_p  |-> primR Tint 1$m (Vint len) **
                                 off_p  |-> primR Tint 1$m (Vint off) **
                                 bv_p   |-> primR Tint 1$m (Vint bval) **
                                 gb_p   |-> primR Tint 1$m (Vint garb) **
                                 cid_p  |-> primR Tint 1$m (Vint cid) **
                                 bl_p   |-> primR Tint 1$m (Vint blit) **
                                 nw_p   |-> primR Tint 1$m (Vint nwid) **
                                 gd_p   |-> primR Tint 1$m (Vint (guard - 1)) **
                                 wid_p  |-> primR Tint 1$m (Vint wid) **
                                 fs_p   |-> primR Tint 1$m (Vint false_s) **
                                 fl_p   |-> primR Tint 1$m (Vint flit) **
                                 tl_p   |-> primR Tint 1$m (Vint tlit) **
                                 pidx_p |-> primR Tint 1$m (Vint p_idx) **
                                 m1_p   |-> primR Tint 1$m (Vint (-1)) **
                                 this |-> structR kernel_cls 1$m **
                                 coreR this 1 c_cur **
                                 heurR this 1 kd_w.(kd_heur) **
                                 dbR this 1 db_sw **
                                 watchR this 1 w_cur **
                                 occR this 1 kd_w.(kd_occ) **
                                 extR this 1 kd_w.(kd_ext) **
                                 (Forall (rp : ptr) (ret : Z) (kd' : KernelData),
                                    [| kd'.(kd_core).(kc_max_var)         = N /\
                                       kd'.(kd_core).(kc_unsat)           = false /\
                                       kd'.(kd_core).(kc_level)           = kd0.(kd_core).(kc_level) /\
                                       kd0.(kd_core).(kc_trail_sz)       <= kd'.(kd_core).(kc_trail_sz) /\
                                       kd'.(kd_core).(kc_eliminated_vars) = kd0.(kd_core).(kc_eliminated_vars) /\
                                       (forall v : Z, elim_of_core kd'.(kd_core) v = elim_of_core kd0.(kd_core) v) /\
                                       kd'.(kd_heur) = kd0.(kd_heur) /\
                                       kd'.(kd_occ)  = kd0.(kd_occ) /\
                                       kd'.(kd_ext)  = kd0.(kd_ext) /\
                                       neg_decisions_up_to kd'.(kd_core) kd'.(kd_core).(kc_level) =
                                         neg_decisions_up_to kd0.(kd_core) kd0.(kd_core).(kc_level) /\
                                       InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd') /\
                                       (kernel_solver_fuel kd' <= kernel_solver_fuel kd0)%nat /\
                                       ((ret = -1 /\ kd'.(kd_core).(kc_propagated) = kd'.(kd_core).(kc_trail_sz)) \/
                                        (0 <= ret /\ ret < kd'.(kd_db).(kdb_num_clauses) /\
                                         z_nth kd'.(kd_db).(l_cl_garb) ret 1 = 0 /\
                                         List.Forall (fun l => assign_of_core kd'.(kd_core) l = -1)
                                                     (clause_of_db kd'.(kd_db) ret))) |] -*
                                    kernel_stateR this 1 F_orig kd' -*
                                    rp |-> primR Tint 1$m (Vint ret) -* Q rp)
                                 |-- wp_block tu
                                       (Rbind "l1"%pstring l1_p (Rbind "l0"%pstring l0_p (Rbind "off1"%pstring off1_p
                                         (Rbind "len"%pstring len_p (Rbind "off"%pstring off_p (Rbind "bval"%pstring bv_p
                                           (Rbind "garb"%pstring gb_p (Rbind "cid"%pstring cid_p (Rbind "blit"%pstring bl_p
                                             (Rbind "next_wid"%pstring nw_p (Rbind "guard"%pstring gd_p (Rbind "wid"%pstring wid_p
                                               (Rbind "false_s"%pstring fs_p (Rbind "false_lit"%pstring fl_p
                                                 (Rbind "true_lit"%pstring tl_p (Rbind "p_idx"%pstring pidx_p
                                                   (Rbind "neg_one"%pstring m1_p (Remp (Some this) None Tint))))))))))))))))))
                                       ss_sw0
                                       (Kdel_int l1_p (Kdel_int l0_p (Kdel_int off1_p (Kdel_int len_p (Kdel_int off_p
                                         (Kseq (wp_block tu ρ_sw1 [])
                                           (Kdel_int bv_p
                                             (Kseq (wp_block tu ρ_sw2 [])
                                               (Kdel_int gb_p (Kdel_int cid_p (Kdel_int bl_p (Kdel_int nw_p
                                                 (Kseq (wp_block tu ρ_sw3 [])
                                                   (Kloop (|> I_w rem_w')
                                                     (Kseq (wp_block tu ρ_sw4 [])
                                                       (Kdel_int gd_p (Kdel_int wid_p (Kdel_int fs_p (Kdel_int fl_p
                                                         (Kdel_int tl_p (Kdel_int pidx_p
                                                           (Kloop (|> I_out rem_out')
                                                             (Kseq (wp_block tu ρ_sw5 [Sreturn (Some (Eunop Uminus (Eint 1 Tint) Tint))])
                                                               (Kdel_int m1_p (Kmeth Q)))))))))))))))))))))))))).
                               { intros ρ_sw1 ρ_sw2 ρ_sw3 ρ_sw4 ρ_sw5 ss_sw0 ->.
                                 iIntros "(Hl1 & Hl0 & Hoff1 & Hlen & Hoff & Hbval & Hgarb & Hcid & Hblit & Hnwid & Hgd & Hwid & Hfs & Hfl & Htl & Hpidx & Hm1 & Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext & HQ)".
                                 pose proof (kinv_db F_orig kd_sw Hinv_sw) as Hdbwf_sw;
                                 change (kd_core kd_sw) with c_cur in Hdbwf_sw;
                                 change (kd_db kd_sw) with db_sw in Hdbwf_sw;
                                 rewrite Hkm in Hdbwf_sw.
                                 iStep (wp_block_if_seq_r tu _ _ _ _ _ _ (bool_decide (l1 <> flit))
                                           (l1_p |-> primR Tint 1$m (Vint l1) ** fl_p |-> primR Tint 1$m (Vint flit)))
                                   with "Hl1 Hfl";
                                   [intros ?; apply wp_cmp_locals;
                                      [reflexivity | reflexivity |
                                       unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia |
                                       unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia | reflexivity] |].
                                 iSplit; iIntros (Hl1_ne) "[Hl1 Hfl]".
                                 - (* Branch 3: `l1 != false_lit` -> keep watch on `false_s`, `wid = next_wid;` *)
                                   set (cur_h := z_nth w_cur.(l_whead) false_s (-1)).
                                   pose proof (wwf_head_rng _ _ _ Hwwf_w false_s Hfs_b) as Hch_b; fold cur_h in Hch_b.
                                   assert (Hlk_ch : w_cur.(l_whead) !! Z.to_nat false_s = Some cur_h) by (apply lookup_lt_z_nth; lia).
                                   pose proof (watch_relink_keep_blit_wf N NC_cur w_cur wid false_s cur_h
                                                 HN_b Hwwf_w ltac:(lia) Hfs_b Hch_b) as Hwwf_b3.
                                   pose proof (kernel_watch_update_preserves_inv F_orig kd_sw
                                                 (watch_relink_keep_blit w_cur wid false_s cur_h)
                                                 Hinv_sw ltac:(rewrite Hkm; exact Hwwf_b3)) as Hkw_b3.
                                   unfold watchR, int_arrR.
                                   iDestruct "Hwatch" as "(Hnw & Hwc & Hpwh & Hpwb & Hpwc & Hpwn & Hlwh & Hlwb & Hlwc & Hlwn)".
                                   iStep (wp_decl_int_arr tu _ "cur_h"%pstring kernel_cls "watch_head"%pstring "false_s"%pstring false)
                                     with "Hpwh Hlwh Hfs Hst";
                                     [discriminate | reflexivity | reflexivity | lia | exact Hlk_ch |].
                                   iIntros (ch_p) "Hpwh Hlwh Hfs Hst Hch".
                                   iStep (wp_stmt_set_arr_vars tu _ kernel_cls "watch_next"%pstring "wid"%pstring "cur_h"%pstring)
                                     with "Hpwn Hlwn Hst Hwid Hch";
                                     [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_nwid |].
                                   iIntros "Hpwn Hlwn Hst Hwid Hch".
                                   iStep (wp_stmt_set_arr_vars tu _ kernel_cls "watch_head"%pstring "false_s"%pstring "wid"%pstring)
                                     with "Hpwh Hlwh Hst Hfs Hwid";
                                     [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_ch |].
                                   iIntros "Hpwh Hlwh Hst Hfs Hwid".
                                   iStep (wp_stmt_set_local_var tu _ "wid"%pstring "next_wid"%pstring [] _ wid_p nw_p 1 wid nwid)
                                     with "Hwid Hnwid";
                                     [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
                                   iIntros "Hwid Hnwid". iApply wp_block_nil.
                                   iApply (Kdel_int_elim ch_p cur_h); [done|]. iFrame "Hch".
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
                                   unfold I_w, kernel_rawR, watchR, int_arrR; simpl.
                                   iExists {| kd_core := c_cur; kd_heur := kd_w.(kd_heur); kd_db := db_sw;
                                              kd_watch := watch_relink_keep_blit w_cur wid false_s cur_h;
                                              kd_occ := kd_w.(kd_occ); kd_ext := kd_w.(kd_ext) |}, nwid, (guard - 1).
                                   iFrame. iPureIntro. simpl.
                                   refine (conj Hkw_b3 (conj Hkm (conj Hku (conj Hkl (conj Hkts (conj Hkp (conj Hke
                                            (conj Hkel (conj Ha_fl (conj Hkh (conj Hko (conj Hkext (conj Hnc_eq
                                            (conj Hnw_eq (conj Hknd (conj HeqF_sw (conj Hkfu _)))))))))))))))));
                                     split; [lia | split; [lia | split; [intros Heq_z0; lia | left; lia]]].
                                 - (* `l1 == false_lit`! *)
                                   apply bool_decide_eq_false_1 in Hl1_ne.
                                   assert (Hl1_eq : l1 = flit) by lia.
                                   set (v0 := assign_of_core c_cur l0).
                                   pose proof (proj1 (cwf_vals_sym _ _ Hcwf_w l0 ltac:(rewrite Hkm; exact Hvl0))) as Hv0_tri;
                                     fold v0 in Hv0_tri.
                                   iStep (wp_decl_mcall1_local _ "v0"%pstring "l0"%pstring fn_val m_val _ _
                                             this l0_p 1 1 l0 v0
                                             (coreR this 1 c_cur)
                                             (this |-> structR kernel_cls 1$m ** coreR this 1 c_cur))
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
                                     * (* Branch 4: `v0 > 0` -> update `watch_blit[wid] = l0`, relink to `false_s`! *)
                                       set (cur_h := z_nth w_cur.(l_whead) false_s (-1)).
                                       pose proof (wwf_head_rng _ _ _ Hwwf_w false_s Hfs_b) as Hch_b; fold cur_h in Hch_b.
                                       assert (Hlk_ch : w_cur.(l_whead) !! Z.to_nat false_s = Some cur_h) by (apply lookup_lt_z_nth; lia).
                                       pose proof (watch_relink_wf N NC_cur w_cur wid false_s l0 cur_h
                                                     HN_b Hwwf_w ltac:(lia) Hfs_b Hvl0 Hch_b) as Hwwf_b4.
                                       pose proof (kernel_watch_update_preserves_inv F_orig kd_sw
                                                     (watch_relink w_cur wid false_s l0 cur_h)
                                                     Hinv_sw ltac:(rewrite Hkm; exact Hwwf_b4)) as Hkw_b4.
                                       unfold watchR, int_arrR.
                                       iDestruct "Hwatch" as "(Hnw & Hwc & Hpwh & Hpwb & Hpwc & Hpwn & Hlwh & Hlwb & Hlwc & Hlwn)".
                                       iStep (wp_stmt_set_arr_vars tu _ kernel_cls "watch_blit"%pstring "wid"%pstring "l0"%pstring)
                                         with "Hpwb Hlwb Hst Hwid Hl0";
                                         [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_blit |].
                                       iIntros "Hpwb Hlwb Hst Hwid Hl0".
                                       iStep (wp_decl_int_arr tu _ "cur_h"%pstring kernel_cls "watch_head"%pstring "false_s"%pstring false)
                                         with "Hpwh Hlwh Hfs Hst";
                                         [discriminate | reflexivity | reflexivity | lia | exact Hlk_ch |].
                                       iIntros (ch_p) "Hpwh Hlwh Hfs Hst Hch".
                                       iStep (wp_stmt_set_arr_vars tu _ kernel_cls "watch_next"%pstring "wid"%pstring "cur_h"%pstring)
                                         with "Hpwn Hlwn Hst Hwid Hch";
                                         [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_nwid |].
                                       iIntros "Hpwn Hlwn Hst Hwid Hch".
                                       iStep (wp_stmt_set_arr_vars tu _ kernel_cls "watch_head"%pstring "false_s"%pstring "wid"%pstring)
                                         with "Hpwh Hlwh Hst Hfs Hwid";
                                         [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_ch |].
                                       iIntros "Hpwh Hlwh Hst Hfs Hwid".
                                       iStep (wp_stmt_set_local_var tu _ "wid"%pstring "next_wid"%pstring [] _ wid_p nw_p 1 wid nwid)
                                         with "Hwid Hnwid";
                                         [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
                                       iIntros "Hwid Hnwid". iApply wp_block_nil.
                                       iApply (Kdel_int_elim ch_p cur_h); [done|]. iFrame "Hch".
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
                                       unfold I_w, kernel_rawR, watchR, int_arrR; simpl.
                                       iExists {| kd_core := c_cur; kd_heur := kd_w.(kd_heur); kd_db := db_sw;
                                                  kd_watch := watch_relink w_cur wid false_s l0 cur_h;
                                                  kd_occ := kd_w.(kd_occ); kd_ext := kd_w.(kd_ext) |}, nwid, (guard - 1).
                                       iFrame. iPureIntro. simpl.
                                       refine (conj Hkw_b4 (conj Hkm (conj Hku (conj Hkl (conj Hkts (conj Hkp (conj Hke
                                                (conj Hkel (conj Ha_fl (conj Hkh (conj Hko (conj Hkext (conj Hnc_eq
                                                (conj Hnw_eq (conj Hknd (conj HeqF_sw (conj Hkfu _)))))))))))))))));
                                         split; [lia | split; [lia | split; [intros Heq_z0; lia | left; lia]]].
                                     * (* `v0 <= 0` (`v0 = -1 \/ v0 = 0`): scan `start_pos .. len` & `2 .. start_pos`! *)
                                       apply bool_decide_eq_false_1 in Hv0_gt.
                                       pose proof (dbwf_cnt_bnd _ _ _ Hdbwf_sw);
                                       pose proof (dbwf_len_pos _ _ _ Hdbwf_sw).
                                       set (sp0 := z_nth db_sw.(l_cl_pos) cid 2).
                                       assert (Hlk_sp0 : db_sw.(l_cl_pos) !! Z.to_nat cid = Some sp0)
                                         by (apply lookup_lt_z_nth; unfold db_sw, db_cur in *; simpl in *; lia).
                                       assert (Hib_sp0 : int_bound sp0)
                                         by (unfold sp0; eapply Forall_z_nth; [exact (dbwf_ib_pos _ _ _ Hdbwf_sw) | unfold db_sw, db_cur in *; simpl in *; lia]).
                                       unfold dbR, int_arrR.
                                       iDestruct "Hdb" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
                                       iStep (wp_decl_int_arr tu _ "start_pos"%pstring kernel_cls "cl_pos"%pstring "cid"%pstring false)
                                         with "Hppos Hlpos Hcid Hst";
                                         [discriminate | reflexivity | reflexivity | lia | exact Hlk_sp0 |].
                                       iIntros (sp_p) "Hppos Hlpos Hcid Hst Hsp".
                                       set (sp1 := if sp0 <? 2 then 2 else sp0).
                                       assert (Hsp1_b : 2 <= sp1 /\ int_bound sp1)
                                         by (unfold sp1, int_bound in *; destruct (Z.ltb_spec sp0 2); lia).
                                       set (sp2 := if len <? sp1 then 2 else sp1).
                                       assert (Hsp2_b : 2 <= sp2 <= len)
                                         by (unfold sp2; destruct (Z.ltb_spec len sp1); lia).
                                       (* Shared continuation after clamping `start_pos` to `sp2` (`2 <= sp2 <= len`): *)
                                       assert (Hafter_sp2 : forall {ρ_sp1 ρ_sp2 : region} ss_sp2,
                                         ss_sp2 =
                                           [Sdecl [Dvar "found_k"%pstring Tint (Some (Eunop Uminus (Eint 1 Tint) Tint))];
                                            Sdecl [Dvar "k"%pstring Tint (Some (Ecast Cl2r (Evar "start_pos"%pstring Tint)))];
                                            Swhile None (Ebinop Blt (Ecast Cl2r (Evar "k"%pstring Tint)) (Ecast Cl2r (Evar "len"%pstring Tint)) Tbool)
                                              (Sseq [Sdecl [Dvar "kp"%pstring Tint (Some (Ebinop Badd (Ecast Cl2r (Evar "off"%pstring Tint)) (Ecast Cl2r (Evar "k"%pstring Tint)) Tint))];
                                                     Sdecl [Dvar "lk"%pstring Tint (Some (Ecast Cl2r (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "db_lits") false (Tptr Tint))) (Ecast Cl2r (Evar "kp"%pstring Tint)) Tint)))];
                                                     Sdecl [Dvar "vk"%pstring Tint (Some (Emember_call true (inl (fn_val, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint]))) (Ethis (Tptr (Tnamed kernel_cls))) [Ecast Cl2r (Evar "lk"%pstring Tint)]))];
                                                     Sif None None (Ebinop Bge (Ecast Cl2r (Evar "vk"%pstring Tint)) (Eint 0 Tint) Tbool)
                                                       (Sseq [Sexpr (Eassign (Evar "found_k"%pstring Tint) (Ecast Cl2r (Evar "k"%pstring Tint)) Tint);
                                                              Sexpr (Eassign (Evar "k"%pstring Tint) (Ecast Cl2r (Evar "len"%pstring Tint)) Tint)])
                                                       (Sseq [Sexpr (Eassign (Evar "k"%pstring Tint) (Ebinop Badd (Ecast Cl2r (Evar "k"%pstring Tint)) (Eint 1 Tint) Tint) Tint)])]);
                                            Sif None None (Ebinop Blt (Ecast Cl2r (Evar "found_k"%pstring Tint)) (Eint 0 Tint) Tbool)
                                              (Sseq [Sexpr (Eassign (Evar "k"%pstring Tint) (Eint 2 Tint) Tint);
                                                     Swhile None (Ebinop Blt (Ecast Cl2r (Evar "k"%pstring Tint)) (Ecast Cl2r (Evar "start_pos"%pstring Tint)) Tbool)
                                                       (Sseq [Sdecl [Dvar "kp"%pstring Tint (Some (Ebinop Badd (Ecast Cl2r (Evar "off"%pstring Tint)) (Ecast Cl2r (Evar "k"%pstring Tint)) Tint))];
                                                              Sdecl [Dvar "lk"%pstring Tint (Some (Ecast Cl2r (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "db_lits") false (Tptr Tint))) (Ecast Cl2r (Evar "kp"%pstring Tint)) Tint)))];
                                                              Sdecl [Dvar "vk"%pstring Tint (Some (Emember_call true (inl (fn_val, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint]))) (Ethis (Tptr (Tnamed kernel_cls))) [Ecast Cl2r (Evar "lk"%pstring Tint)]))];
                                                              Sif None None (Ebinop Bge (Ecast Cl2r (Evar "vk"%pstring Tint)) (Eint 0 Tint) Tbool)
                                                                (Sseq [Sexpr (Eassign (Evar "found_k"%pstring Tint) (Ecast Cl2r (Evar "k"%pstring Tint)) Tint);
                                                                       Sexpr (Eassign (Evar "k"%pstring Tint) (Ecast Cl2r (Evar "start_pos"%pstring Tint)) Tint)])
                                                                (Sseq [Sexpr (Eassign (Evar "k"%pstring Tint) (Ebinop Badd (Ecast Cl2r (Evar "k"%pstring Tint)) (Eint 1 Tint) Tint) Tint)])])])
                                              Sskip;
                                            Sif None None (Ebinop Bge (Ecast Cl2r (Evar "found_k"%pstring Tint)) (Eint 2 Tint) Tbool)
                                              (Sseq [Sdecl [Dvar "fp"%pstring Tint (Some (Ebinop Badd (Ecast Cl2r (Evar "off"%pstring Tint)) (Ecast Cl2r (Evar "found_k"%pstring Tint)) Tint))];
                                                     Sdecl [Dvar "new_wlit"%pstring Tint (Some (Ecast Cl2r (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "db_lits") false (Tptr Tint))) (Ecast Cl2r (Evar "fp"%pstring Tint)) Tint)))];
                                                     Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "db_lits") false (Tptr Tint))) (Ecast Cl2r (Evar "off1"%pstring Tint)) Tint) (Ecast Cl2r (Evar "new_wlit"%pstring Tint)) Tint);
                                                     Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "db_lits") false (Tptr Tint))) (Ecast Cl2r (Evar "fp"%pstring Tint)) Tint) (Ecast Cl2r (Evar "false_lit"%pstring Tint)) Tint);
                                                     Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "cl_pos") false (Tptr Tint))) (Ecast Cl2r (Evar "cid"%pstring Tint)) Tint) (Ecast Cl2r (Evar "found_k"%pstring Tint)) Tint);
                                                     Sdecl [Dvar "new_s"%pstring Tint (Some (Emember_call true (inl (fn_lit_index, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint]))) (Ethis (Tptr (Tnamed kernel_cls))) [Ecast Cl2r (Evar "new_wlit"%pstring Tint)]))];
                                                     Sdecl [Dvar "new_h"%pstring Tint (Some (Ecast Cl2r (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "watch_head") false (Tptr Tint))) (Ecast Cl2r (Evar "new_s"%pstring Tint)) Tint)))];
                                                     Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "watch_blit") false (Tptr Tint))) (Ecast Cl2r (Evar "wid"%pstring Tint)) Tint) (Ecast Cl2r (Evar "l0"%pstring Tint)) Tint);
                                                     Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "watch_next") false (Tptr Tint))) (Ecast Cl2r (Evar "wid"%pstring Tint)) Tint) (Ecast Cl2r (Evar "new_h"%pstring Tint)) Tint);
                                                     Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "watch_head") false (Tptr Tint))) (Ecast Cl2r (Evar "new_s"%pstring Tint)) Tint) (Ecast Cl2r (Evar "wid"%pstring Tint)) Tint);
                                                     Sexpr (Eassign (Evar "wid"%pstring Tint) (Ecast Cl2r (Evar "next_wid"%pstring Tint)) Tint)])
                                              (Sseq [Sdecl [Dvar "cur_h"%pstring Tint (Some (Ecast Cl2r (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "watch_head") false (Tptr Tint))) (Ecast Cl2r (Evar "false_s"%pstring Tint)) Tint)))];
                                                     Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "watch_blit") false (Tptr Tint))) (Ecast Cl2r (Evar "wid"%pstring Tint)) Tint) (Ecast Cl2r (Evar "l0"%pstring Tint)) Tint);
                                                     Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "watch_next") false (Tptr Tint))) (Ecast Cl2r (Evar "wid"%pstring Tint)) Tint) (Ecast Cl2r (Evar "cur_h"%pstring Tint)) Tint);
                                                     Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "watch_head") false (Tptr Tint))) (Ecast Cl2r (Evar "false_s"%pstring Tint)) Tint) (Ecast Cl2r (Evar "wid"%pstring Tint)) Tint);
                                                     Sif None None (Ebinop Blt (Ecast Cl2r (Evar "v0"%pstring Tint)) (Eint 0 Tint) Tbool)
                                                       (Sseq [Sdecl [Dvar "rem"%pstring Tint (Some (Ecast Cl2r (Evar "next_wid"%pstring Tint)))];
                                                              Sdecl [Dvar "g2"%pstring Tint (Some (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "num_watches") false Tint)))];
                                                              Swhile None (Ebinop Bge (Ecast Cl2r (Evar "rem"%pstring Tint)) (Eint 0 Tint) Tbool)
                                                                (Sseq [Sif None None (Ebinop Ble (Ecast Cl2r (Evar "g2"%pstring Tint)) (Eint 0 Tint) Tbool)
                                                                         (Sseq [Sexpr (Eassign (Evar "rem"%pstring Tint) (Eunop Uminus (Eint 1 Tint) Tint) Tint)])
                                                                         (Sseq [Sexpr (Eassign (Evar "g2"%pstring Tint) (Ebinop Bsub (Ecast Cl2r (Evar "g2"%pstring Tint)) (Eint 1 Tint) Tint) Tint);
                                                                                Sdecl [Dvar "nrem"%pstring Tint (Some (Ecast Cl2r (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "watch_next") false (Tptr Tint))) (Ecast Cl2r (Evar "rem"%pstring Tint)) Tint)))];
                                                                                Sdecl [Dvar "h2"%pstring Tint (Some (Ecast Cl2r (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "watch_head") false (Tptr Tint))) (Ecast Cl2r (Evar "false_s"%pstring Tint)) Tint)))];
                                                                                Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "watch_next") false (Tptr Tint))) (Ecast Cl2r (Evar "rem"%pstring Tint)) Tint) (Ecast Cl2r (Evar "h2"%pstring Tint)) Tint);
                                                                                Sexpr (Eassign (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "watch_head") false (Tptr Tint))) (Ecast Cl2r (Evar "false_s"%pstring Tint)) Tint) (Ecast Cl2r (Evar "rem"%pstring Tint)) Tint);
                                                                                Sexpr (Eassign (Evar "rem"%pstring Tint) (Ecast Cl2r (Evar "nrem"%pstring Tint)) Tint)])]);
                                                              Sreturn (Some (Ecast Cl2r (Evar "cid"%pstring Tint)))])
                                                       (Sseq [Sexpr (Emember_call true (inl (fn_assign_lit, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint; Tint]))) (Ethis (Tptr (Tnamed kernel_cls))) [Ecast Cl2r (Evar "l0"%pstring Tint); Ecast Cl2r (Evar "cid"%pstring Tint)]);
                                                              Sexpr (Eassign (Evar "wid"%pstring Tint) (Ecast Cl2r (Evar "next_wid"%pstring Tint)) Tint)])])] ->
                                         sp_p   |-> primR Tint 1$m (Vint sp2) **
                                         v0_p   |-> primR Tint 1$m (Vint v0) **
                                         l1_p   |-> primR Tint 1$m (Vint l1) **
                                         l0_p   |-> primR Tint 1$m (Vint l0) **
                                         off1_p |-> primR Tint 1$m (Vint off1) **
                                         len_p  |-> primR Tint 1$m (Vint len) **
                                         off_p  |-> primR Tint 1$m (Vint off) **
                                         bv_p   |-> primR Tint 1$m (Vint bval) **
                                         gb_p   |-> primR Tint 1$m (Vint garb) **
                                         cid_p  |-> primR Tint 1$m (Vint cid) **
                                         bl_p   |-> primR Tint 1$m (Vint blit) **
                                         nw_p   |-> primR Tint 1$m (Vint nwid) **
                                         gd_p   |-> primR Tint 1$m (Vint (guard - 1)) **
                                         wid_p  |-> primR Tint 1$m (Vint wid) **
                                         fs_p   |-> primR Tint 1$m (Vint false_s) **
                                         fl_p   |-> primR Tint 1$m (Vint flit) **
                                         tl_p   |-> primR Tint 1$m (Vint tlit) **
                                         pidx_p |-> primR Tint 1$m (Vint p_idx) **
                                         m1_p   |-> primR Tint 1$m (Vint (-1)) **
                                         this |-> structR kernel_cls 1$m **
                                         coreR this 1 c_cur **
                                         heurR this 1 kd_w.(kd_heur) **
                                         dbR this 1 db_sw **
                                         watchR this 1 w_cur **
                                         occR this 1 kd_w.(kd_occ) **
                                         extR this 1 kd_w.(kd_ext) **
                                         (Forall (rp : ptr) (ret : Z) (kd' : KernelData),
                                            [| kd'.(kd_core).(kc_max_var)         = N /\
                                               kd'.(kd_core).(kc_unsat)           = false /\
                                               kd'.(kd_core).(kc_level)           = kd0.(kd_core).(kc_level) /\
                                               kd0.(kd_core).(kc_trail_sz)       <= kd'.(kd_core).(kc_trail_sz) /\
                                               kd'.(kd_core).(kc_eliminated_vars) = kd0.(kd_core).(kc_eliminated_vars) /\
                                               (forall v : Z, elim_of_core kd'.(kd_core) v = elim_of_core kd0.(kd_core) v) /\
                                               kd'.(kd_heur) = kd0.(kd_heur) /\
                                               kd'.(kd_occ)  = kd0.(kd_occ) /\
                                               kd'.(kd_ext)  = kd0.(kd_ext) /\
                                               neg_decisions_up_to kd'.(kd_core) kd'.(kd_core).(kc_level) =
                                                 neg_decisions_up_to kd0.(kd_core) kd0.(kd_core).(kc_level) /\
                                               InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd') /\
                                               (kernel_solver_fuel kd' <= kernel_solver_fuel kd0)%nat /\
                                               ((ret = -1 /\ kd'.(kd_core).(kc_propagated) = kd'.(kd_core).(kc_trail_sz)) \/
                                                (0 <= ret /\ ret < kd'.(kd_db).(kdb_num_clauses) /\
                                                 z_nth kd'.(kd_db).(l_cl_garb) ret 1 = 0 /\
                                                 List.Forall (fun l => assign_of_core kd'.(kd_core) l = -1)
                                                             (clause_of_db kd'.(kd_db) ret))) |] -*
                                            kernel_stateR this 1 F_orig kd' -*
                                            rp |-> primR Tint 1$m (Vint ret) -* Q rp)
                                         |-- wp_block tu
                                               (Rbind "start_pos"%pstring sp_p (Rbind "v0"%pstring v0_p
                                                 (Rbind "l1"%pstring l1_p (Rbind "l0"%pstring l0_p (Rbind "off1"%pstring off1_p
                                                   (Rbind "len"%pstring len_p (Rbind "off"%pstring off_p (Rbind "bval"%pstring bv_p
                                                     (Rbind "garb"%pstring gb_p (Rbind "cid"%pstring cid_p (Rbind "blit"%pstring bl_p
                                                       (Rbind "next_wid"%pstring nw_p (Rbind "guard"%pstring gd_p (Rbind "wid"%pstring wid_p
                                                         (Rbind "false_s"%pstring fs_p (Rbind "false_lit"%pstring fl_p
                                                           (Rbind "true_lit"%pstring tl_p (Rbind "p_idx"%pstring pidx_p
                                                             (Rbind "neg_one"%pstring m1_p (Remp (Some this) None Tint))))))))))))))))))))
                                               ss_sp2
                                               (Kdel_int sp_p
                                                 (Kseq (wp_block tu ρ_sp1 [])
                                                   (Kdel_int v0_p
                                                     (Kseq (wp_block tu ρ_sp2 [])
                                                       (Kdel_int l1_p (Kdel_int l0_p (Kdel_int off1_p (Kdel_int len_p (Kdel_int off_p
                                                         (Kseq (wp_block tu ρ_sw1 [])
                                                           (Kdel_int bv_p
                                                             (Kseq (wp_block tu ρ_sw2 [])
                                                               (Kdel_int gb_p (Kdel_int cid_p (Kdel_int bl_p (Kdel_int nw_p
                                                                 (Kseq (wp_block tu ρ_sw3 [])
                                                                   (Kloop (|> I_w rem_w')
                                                                     (Kseq (wp_block tu ρ_sw4 [])
                                                                       (Kdel_int gd_p (Kdel_int wid_p (Kdel_int fs_p (Kdel_int fl_p
                                                                         (Kdel_int tl_p (Kdel_int pidx_p
                                                                           (Kloop (|> I_out rem_out')
                                                                             (Kseq (wp_block tu ρ_sw5 [Sreturn (Some (Eunop Uminus (Eint 1 Tint) Tint))])
                                                                               (Kdel_int m1_p (Kmeth Q)))))))))))))))))))))))))))))).
                                       { intros ρ_sp1 ρ_sp2 ss_sp2 Hss_sp2. rewrite Hss_sp2.
                                         iIntros "(Hsp & Hv0 & Hl1 & Hl0 & Hoff1 & Hlen & Hoff & Hbval & Hgarb & Hcid & Hblit & Hnwid & Hgd & Hwid & Hfs & Hfl & Htl & Hpidx & Hm1 & Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext & HQ)".
                                         destruct (dbwf_active _ _ _ Hdbwf_sw cid Hcid_rng Hg0)
                                           as [Hoff_sw [Hlen_sw [Hend_sw Hcl_v_sw]]].
                                         change (z_nth (l_cl_off db_sw) cid 0) with off in Hoff_sw, Hend_sw.
                                         change (z_nth (l_cl_len db_sw) cid 0) with len in Hlen_sw, Hend_sw.
                                         pose proof (dbwf_len_lits _ _ _ Hdbwf_sw) as Hllits_sw;
                                         change (l_db_lits db_sw) with lits_sw in Hllits_sw;
                                         pose proof (dbwf_lcnt_bnd _ _ _ Hdbwf_sw) as Hlcnt_sw;
                                         pose proof (dbwf_lcap_bnd _ _ _ Hdbwf_sw) as Hlcap_sw;
                                         pose proof (dbwf_ccap_bnd _ _ _ Hdbwf_sw) as Hccap_sw.
                                         iApply (wp_decl_int_neg_const tu); [exact int_bound_1 | unfold int_bound; lia |].
                                         iIntros (fk_p) "Hfk".
                                         iStep (wp_decl_int_var _ "k"%pstring "start_pos"%pstring _ _ sp_p 1 sp2) with "Hsp";
                                           [discriminate | reflexivity |].
                                         iIntros (k_p) "Hsp Hk".
                                         (* Post-both-scans continuation `Hafter_scans` (once `fk = -1` with all `2..len-1` falsified OR `2 <= fk < len`): *)
                                         assert (Hafter_scans : forall (fk k_fin : Z) ss_fk,
                                           ss_fk = tail (tail (tail (tail ss_sp2))) ->
                                           int_bound k_fin ->
                                           ((fk = -1 /\ forall j : Z, 2 <= j < len ->
                                               assign_of_core c_cur (z_nth lits_sw (off + j) 0) = -1) \/
                                            (2 <= fk < len)) ->
                                           k_p    |-> primR Tint 1$m (Vint k_fin) **
                                           fk_p   |-> primR Tint 1$m (Vint fk) **
                                           sp_p   |-> primR Tint 1$m (Vint sp2) **
                                           v0_p   |-> primR Tint 1$m (Vint v0) **
                                           l1_p   |-> primR Tint 1$m (Vint l1) **
                                           l0_p   |-> primR Tint 1$m (Vint l0) **
                                           off1_p |-> primR Tint 1$m (Vint off1) **
                                           len_p  |-> primR Tint 1$m (Vint len) **
                                           off_p  |-> primR Tint 1$m (Vint off) **
                                           bv_p   |-> primR Tint 1$m (Vint bval) **
                                           gb_p   |-> primR Tint 1$m (Vint garb) **
                                           cid_p  |-> primR Tint 1$m (Vint cid) **
                                           bl_p   |-> primR Tint 1$m (Vint blit) **
                                           nw_p   |-> primR Tint 1$m (Vint nwid) **
                                           gd_p   |-> primR Tint 1$m (Vint (guard - 1)) **
                                           wid_p  |-> primR Tint 1$m (Vint wid) **
                                           fs_p   |-> primR Tint 1$m (Vint false_s) **
                                           fl_p   |-> primR Tint 1$m (Vint flit) **
                                           tl_p   |-> primR Tint 1$m (Vint tlit) **
                                           pidx_p |-> primR Tint 1$m (Vint p_idx) **
                                           m1_p   |-> primR Tint 1$m (Vint (-1)) **
                                           this |-> structR kernel_cls 1$m **
                                           coreR this 1 c_cur **
                                           heurR this 1 kd_w.(kd_heur) **
                                           dbR this 1 db_sw **
                                           watchR this 1 w_cur **
                                           occR this 1 kd_w.(kd_occ) **
                                           extR this 1 kd_w.(kd_ext) **
                                           (Forall (rp : ptr) (ret : Z) (kd' : KernelData),
                                              [| kd'.(kd_core).(kc_max_var)         = N /\
                                                 kd'.(kd_core).(kc_unsat)           = false /\
                                                 kd'.(kd_core).(kc_level)           = kd0.(kd_core).(kc_level) /\
                                                 kd0.(kd_core).(kc_trail_sz)       <= kd'.(kd_core).(kc_trail_sz) /\
                                                 kd'.(kd_core).(kc_eliminated_vars) = kd0.(kd_core).(kc_eliminated_vars) /\
                                                 (forall v : Z, elim_of_core kd'.(kd_core) v = elim_of_core kd0.(kd_core) v) /\
                                                 kd'.(kd_heur) = kd0.(kd_heur) /\
                                                 kd'.(kd_occ)  = kd0.(kd_occ) /\
                                                 kd'.(kd_ext)  = kd0.(kd_ext) /\
                                                 neg_decisions_up_to kd'.(kd_core) kd'.(kd_core).(kc_level) =
                                                   neg_decisions_up_to kd0.(kd_core) kd0.(kd_core).(kc_level) /\
                                                 InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd') /\
                                                 (kernel_solver_fuel kd' <= kernel_solver_fuel kd0)%nat /\
                                                 ((ret = -1 /\ kd'.(kd_core).(kc_propagated) = kd'.(kd_core).(kc_trail_sz)) \/
                                                  (0 <= ret /\ ret < kd'.(kd_db).(kdb_num_clauses) /\
                                                   z_nth kd'.(kd_db).(l_cl_garb) ret 1 = 0 /\
                                                   List.Forall (fun l => assign_of_core kd'.(kd_core) l = -1)
                                                               (clause_of_db kd'.(kd_db) ret))) |] -*
                                              kernel_stateR this 1 F_orig kd' -*
                                              rp |-> primR Tint 1$m (Vint ret) -* Q rp)
                                           |-- wp_block tu
                                                 (Rbind "k"%pstring k_p (Rbind "found_k"%pstring fk_p
                                                   (Rbind "start_pos"%pstring sp_p (Rbind "v0"%pstring v0_p
                                                     (Rbind "l1"%pstring l1_p (Rbind "l0"%pstring l0_p (Rbind "off1"%pstring off1_p
                                                       (Rbind "len"%pstring len_p (Rbind "off"%pstring off_p (Rbind "bval"%pstring bv_p
                                                         (Rbind "garb"%pstring gb_p (Rbind "cid"%pstring cid_p (Rbind "blit"%pstring bl_p
                                                           (Rbind "next_wid"%pstring nw_p (Rbind "guard"%pstring gd_p (Rbind "wid"%pstring wid_p
                                                             (Rbind "false_s"%pstring fs_p (Rbind "false_lit"%pstring fl_p
                                                               (Rbind "true_lit"%pstring tl_p (Rbind "p_idx"%pstring pidx_p
                                                                 (Rbind "neg_one"%pstring m1_p (Remp (Some this) None Tint))))))))))))))))))))))
                                                 ss_fk
                                                 (Kdel_int k_p (Kdel_int fk_p (Kdel_int sp_p
                                                   (Kseq (wp_block tu ρ_sp1 [])
                                                     (Kdel_int v0_p
                                                       (Kseq (wp_block tu ρ_sp2 [])
                                                         (Kdel_int l1_p (Kdel_int l0_p (Kdel_int off1_p (Kdel_int len_p (Kdel_int off_p
                                                           (Kseq (wp_block tu ρ_sw1 [])
                                                             (Kdel_int bv_p
                                                               (Kseq (wp_block tu ρ_sw2 [])
                                                                 (Kdel_int gb_p (Kdel_int cid_p (Kdel_int bl_p (Kdel_int nw_p
                                                                   (Kseq (wp_block tu ρ_sw3 [])
                                                                     (Kloop (|> I_w rem_w')
                                                                       (Kseq (wp_block tu ρ_sw4 [])
                                                                         (Kdel_int gd_p (Kdel_int wid_p (Kdel_int fs_p (Kdel_int fl_p
                                                                           (Kdel_int tl_p (Kdel_int pidx_p
                                                                             (Kloop (|> I_out rem_out')
                                                                               (Kseq (wp_block tu ρ_sw5 [Sreturn (Some (Eunop Uminus (Eint 1 Tint) Tint))])
                                                                                 (Kdel_int m1_p (Kmeth Q)))))))))))))))))))))))))))))))).
                                         { intros fk k_fin ss_fk -> Hib_kfin Hfk_cases; rewrite Hss_sp2; cbn [tail].
                                           iIntros "(Hk & Hfk & Hsp & Hv0 & Hl1 & Hl0 & Hoff1 & Hlen & Hoff & Hbval & Hgarb & Hcid & Hblit & Hnwid & Hgd & Hwid & Hfs & Hfl & Htl & Hpidx & Hm1 & Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext & HQ)".
                                           assert (Hib_fk : int_bound fk)
                                             by (destruct Hfk_cases as [[-> _] | ?]; unfold int_bound, MAX_KERNEL_VARS in *; lia).
                                           iStep (wp_block_if_seq_r tu _ _ _ _ _ _ (bool_decide (fk >= 2))
                                                     (fk_p |-> primR Tint 1$m (Vint fk))) with "Hfk";
                                             [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_fk | exact int_bound_2 | reflexivity] |].
                                           iSplit; iIntros (Hfk_ge2) "Hfk".
                                           - (* Branch 5: `found_k >= 2` -> swap `off1` and `off + found_k`, move watch to `new_wlit`! *)
                                             apply bool_decide_eq_true_1 in Hfk_ge2.
                                             destruct Hfk_cases as [[-> _] | Hfk_rng]; [lia|].
                                             set (fp := off + fk).
                                             set (nwlit := z_nth lits_sw fp 0).
                                             assert (Hlk_fp : lits_sw !! Z.to_nat fp = Some nwlit)
                                               by (apply lookup_lt_z_nth; unfold fp; lia).
                                             assert (Hlk_o1 : lits_sw !! Z.to_nat off1 = Some flit)
                                               by (rewrite -Hl1_eq -Hsw_l1; apply lookup_lt_z_nth; unfold off1; lia).
                                             assert (Hv_nwlit : CdclModel.valid_lit_n N nwlit).
                                             { rewrite List.Forall_forall in Hcl_v_sw.
                                               exact (proj1 (Hcl_v_sw nwlit
                                                        (lookup_in_z_slice lits_sw off len fk nwlit Hoff_sw ltac:(lia) Hlk_fp))). }
                                             set (new_s := CdclModel.model_lit_index nwlit).
                                             pose proof (CdclModel.model_lit_index_bounds N nwlit Hv_nwlit) as Hns_b; fold new_s in Hns_b.
                                             set (new_h := z_nth w_cur.(l_whead) new_s (-1)).
                                             pose proof (wwf_head_rng _ _ _ Hwwf_w new_s Hns_b) as Hnh_b; fold new_h in Hnh_b.
                                             assert (Hlk_nh : w_cur.(l_whead) !! Z.to_nat new_s = Some new_h) by (apply lookup_lt_z_nth; lia).
                                             assert (Hlk_pos_cid : db_sw.(l_cl_pos) !! Z.to_nat cid = Some sp0) by exact Hlk_sp0.
                                             set (pos_b5 := <[Z.to_nat cid := fk]> db_sw.(l_cl_pos)).
                                             set (w_b5   := watch_relink w_cur wid new_s l0 new_h).
                                             pose proof (watch_relink_wf N NC_cur w_cur wid new_s l0 new_h
                                                           HN_b Hwwf_w ltac:(lia) Hns_b Hvl0 Hnh_b) as Hwwf_b5.
                                             assert (Hlpos_b5 : Z.of_nat (length pos_b5) = db_sw.(kdb_clause_cap))
                                               by (unfold pos_b5; rewrite length_insert; exact (dbwf_len_pos _ _ _ Hdbwf_sw)).
                                             assert (Hibpos_b5 : List.Forall int_bound pos_b5)
                                               by (unfold pos_b5; apply Forall_insert_Z; [exact (dbwf_ib_pos _ _ _ Hdbwf_sw) | exact Hib_fk]).
                                             destruct (kernel_swap_clause_lits_preserves_inv F_orig kd_sw cid 1 fk
                                                         pos_b5 w_b5 Hinv_sw Hcid_rng Hg0
                                                         ltac:(unfold len, kd_sw, db_sw, db_cur in *; simpl in *; lia)
                                                         ltac:(unfold len, kd_sw, db_sw, db_cur in *; simpl in *; lia)
                                                         Hlpos_b5 Hibpos_b5 ltac:(rewrite Hkm; exact Hwwf_b5))
                                               as [Hinv_b5 _].
                                             pose proof (swap_equiv_irred F_orig kd_sw cid 1 fk
                                                           pos_b5 w_b5 Hinv_sw Hcid_rng Hg0
                                                           ltac:(unfold len, kd_sw, db_sw, db_cur in *; simpl in *; lia)
                                                           ltac:(unfold len, kd_sw, db_sw, db_cur in *; simpl in *; lia)
                                                           Hlpos_b5 Hibpos_b5 ltac:(rewrite Hkm; exact Hwwf_b5)) as Heq_b5.
                                             cbv zeta in Hinv_b5, Heq_b5.
                                             change (kd_core kd_sw) with c_cur in Hinv_b5, Heq_b5;
                                             change (kd_db kd_sw) with db_sw in Hinv_b5, Heq_b5.
                                             change (z_nth (l_cl_off db_sw) cid 0) with off in Hinv_b5, Heq_b5.
                                             change (l_db_lits db_sw) with lits_sw in Hinv_b5, Heq_b5.
                                             fold off1 fp nwlit in Hinv_b5, Heq_b5.
                                             rewrite !Hsw_l1 !Hl1_eq in Hinv_b5 Heq_b5.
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
                                               with "Hplits Hllits Hfp Hst";
                                               [discriminate | reflexivity | reflexivity | unfold fp; lia | exact Hlk_fp |].
                                             iIntros (nwl_p) "Hplits Hllits Hfp Hst Hnwl".
                                             iStep (wp_stmt_set_arr_vars tu _ kernel_cls "db_lits"%pstring "off1"%pstring "new_wlit"%pstring)
                                               with "Hplits Hllits Hst Hoff1 Hnwl";
                                               [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | unfold off1; lia | exact Hlk_o1 |].
                                             iIntros "Hplits Hllits Hst Hoff1 Hnwl".
                                             iStep (wp_stmt_set_arr_vars tu _ kernel_cls "db_lits"%pstring "fp"%pstring "false_lit"%pstring)
                                               with "Hplits Hllits Hst Hfp Hfl";
                                               [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | unfold fp; lia | exact Hlk_fp2 |].
                                             iIntros "Hplits Hllits Hst Hfp Hfl".
                                             iStep (wp_stmt_set_arr_vars tu _ kernel_cls "cl_pos"%pstring "cid"%pstring "found_k"%pstring)
                                               with "Hppos Hlpos Hst Hcid Hfk";
                                               [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_pos_cid |].
                                             iIntros "Hppos Hlpos Hst Hcid Hfk".
                                             iStep (wp_decl_mcall1_local _ "new_s"%pstring "new_wlit"%pstring fn_lit_index m_lit_index _ _
                                                       this nwl_p 1 1 nwlit new_s emp (this |-> structR kernel_cls 1$m))
                                               with "Hst Hnwl";
                                               [discriminate | reflexivity | reflexivity | exact m_lit_index_in_tu | reflexivity | done | |].
                                             + intros p1 Qm. iIntros "(Hst & Hp1 & _ & HQm)".
                                               iApply (wp_m_lit_index this p1 1 nwlit with "[$Hp1 Hst HQm]");
                                                 [unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia |].
                                               iIntros (rp) "Hp1 Hrp". iApply ("HQm" with "Hp1 Hst Hrp").
                                             + iSplitR; [done|]. iIntros (ns_p) "Hst Hnwl Hns".
                                               iStep (wp_decl_int_arr tu _ "new_h"%pstring kernel_cls "watch_head"%pstring "new_s"%pstring false)
                                                 with "Hpwh Hlwh Hns Hst";
                                                 [discriminate | reflexivity | reflexivity | lia | exact Hlk_nh |].
                                               iIntros (nh_p) "Hpwh Hlwh Hns Hst Hnh".
                                               iStep (wp_stmt_set_arr_vars tu _ kernel_cls "watch_blit"%pstring "wid"%pstring "l0"%pstring)
                                                 with "Hpwb Hlwb Hst Hwid Hl0";
                                                 [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_blit |].
                                               iIntros "Hpwb Hlwb Hst Hwid Hl0".
                                               iStep (wp_stmt_set_arr_vars tu _ kernel_cls "watch_next"%pstring "wid"%pstring "new_h"%pstring)
                                                 with "Hpwn Hlwn Hst Hwid Hnh";
                                                 [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_nwid |].
                                               iIntros "Hpwn Hlwn Hst Hwid Hnh".
                                               iStep (wp_stmt_set_arr_vars tu _ kernel_cls "watch_head"%pstring "new_s"%pstring "wid"%pstring)
                                                 with "Hpwh Hlwh Hst Hns Hwid";
                                                 [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_nh |].
                                               iIntros "Hpwh Hlwh Hst Hns Hwid".
                                               iStep (wp_stmt_set_local_var tu _ "wid"%pstring "next_wid"%pstring [] _ wid_p nw_p 1 wid nwid)
                                                 with "Hwid Hnwid";
                                                 [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
                                               iIntros "Hwid Hnwid". iApply wp_block_nil.
                                               iApply (Kdel_int_elim nh_p new_h); [done|]. iFrame "Hnh".
                                               iApply (Kdel_int_elim ns_p new_s); [done|]. iFrame "Hns".
                                               iApply (Kdel_int_elim nwl_p nwlit); [done|]. iFrame "Hnwl".
                                               iApply (Kdel_int_elim fp_p fp); [done|]. iFrame "Hfp".
                                               iApply Kseq_elim_normal. iApply wp_block_nil.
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
                                                 refine (conj Hinv_b5 (conj Hkm (conj Hku (conj Hkl (conj Hkts (conj Hkp (conj Hke
                                                          (conj Hkel (conj Ha_fl (conj Hkh (conj Hko (conj Hkext (conj Hnc_eq
                                                          (conj Hnw_eq (conj Hknd (conj (InprocessingModel.equiv_cnf_trans _ _ _ HeqF_sw Heq_b5)
                                                                (conj Hkfu _)))))))))))))))));
                                                   split; [lia | split; [lia | split; [intros Heq_z0; lia | left; lia]]]. }
                                               unfold kernel_rawR, dbR, watchR, int_arrR, pos_b5, w_b5, db_sw, watch_relink; simpl.
                                               iFrame.
                                           - (* `found_k < 2` (`fk = -1`): all literals at indices `1..len-1` are `-1`! *)
                                             apply bool_decide_eq_false_1 in Hfk_ge2.
                                             destruct Hfk_cases as [[-> Hall_ge2] | Hbad]; [|lia].
                                             set (cur_h := z_nth w_cur.(l_whead) false_s (-1)).
                                             pose proof (wwf_head_rng _ _ _ Hwwf_w false_s Hfs_b) as Hch_b; fold cur_h in Hch_b.
                                             assert (Hlk_ch : w_cur.(l_whead) !! Z.to_nat false_s = Some cur_h) by (apply lookup_lt_z_nth; lia).
                                             set (w_b6 := watch_relink w_cur wid false_s l0 cur_h).
                                             pose proof (watch_relink_wf N NC_cur w_cur wid false_s l0 cur_h
                                                           HN_b Hwwf_w ltac:(lia) Hfs_b Hvl0 Hch_b) as Hwwf_b6.
                                             pose proof (kernel_watch_update_preserves_inv F_orig kd_sw w_b6
                                                           Hinv_sw ltac:(rewrite Hkm; exact Hwwf_b6)) as Hkw_b6.
                                             unfold watchR, int_arrR.
                                             iDestruct "Hwatch" as "(Hnw & Hwc & Hpwh & Hpwb & Hpwc & Hpwn & Hlwh & Hlwb & Hlwc & Hlwn)".
                                             iStep (wp_decl_int_arr tu _ "cur_h"%pstring kernel_cls "watch_head"%pstring "false_s"%pstring false)
                                               with "Hpwh Hlwh Hfs Hst";
                                               [discriminate | reflexivity | reflexivity | lia | exact Hlk_ch |].
                                             iIntros (ch_p) "Hpwh Hlwh Hfs Hst Hch".
                                             iStep (wp_stmt_set_arr_vars tu _ kernel_cls "watch_blit"%pstring "wid"%pstring "l0"%pstring)
                                               with "Hpwb Hlwb Hst Hwid Hl0";
                                               [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_blit |].
                                             iIntros "Hpwb Hlwb Hst Hwid Hl0".
                                             iStep (wp_stmt_set_arr_vars tu _ kernel_cls "watch_next"%pstring "wid"%pstring "cur_h"%pstring)
                                               with "Hpwn Hlwn Hst Hwid Hch";
                                               [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_nwid |].
                                             iIntros "Hpwn Hlwn Hst Hwid Hch".
                                             iStep (wp_stmt_set_arr_vars tu _ kernel_cls "watch_head"%pstring "false_s"%pstring "wid"%pstring)
                                               with "Hpwh Hlwh Hst Hfs Hwid";
                                               [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_ch |].
                                             iIntros "Hpwh Hlwh Hst Hfs Hwid".
                                             iStep (wp_block_if_seq_r tu _ _ _ _ _ _ (bool_decide (v0 < 0))
                                                       (v0_p |-> primR Tint 1$m (Vint v0))) with "Hv0";
                                               [intros ?; apply wp_cmp_local_const;
                                                  [reflexivity | destruct Hv0_tri as [-> | [-> | ->]]; unfold int_bound; lia | exact int_bound_0 | reflexivity] |].
                                             iSplit; iIntros (Hv0_lt) "Hv0".
                                             + (* Branch 6a (`v0 < 0`): CONFLICT on `cid`! Relink remaining `rem = next_wid` and `return cid;`! *)
                                               apply bool_decide_eq_true_1 in Hv0_lt.
                                               assert (Hv0_m1 : assign_of_core c_cur l0 = -1)
                                                 by (unfold v0 in Hv0_lt; destruct Hv0_tri as [He | [He | He]]; lia).
                                               assert (Hall_cid_false :
                                                 List.Forall (fun q => assign_of_core c_cur q = -1) (clause_of_db db_sw cid)).
                                               { apply List.Forall_forall; intros q Hq_in.
                                                 unfold clause_of_db in Hq_in;
                                                   change (z_nth (l_cl_off db_sw) cid 0) with off in Hq_in;
                                                   change (z_nth (l_cl_len db_sw) cid 0) with len in Hq_in;
                                                   change (l_db_lits db_sw) with lits_sw in Hq_in.
                                                 apply In_iff_lookup in Hq_in as [idx Hidx].
                                                 pose proof (lookup_lt_Some _ _ _ Hidx) as Hidx_lt.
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
                                               iStep (wp_decl_int_field tu _ "g2"%pstring kernel_cls "num_watches"%pstring _ _
                                                         this 1 1 w_cur.(kw_num_watches)) with "Hnw Hst"; [reflexivity|].
                                               iIntros (g2_p) "Hnw Hst Hg2".
                                               set (I_rem := fun (r_fuel : nat) =>
                                                 (Exists (w_r : WatchData) (rem_v g2_v : Z),
                                                    [| WatchWF N NC_cur w_r /\
                                                       w_r.(kw_num_watches) = NW /\
                                                       -1 <= rem_v < NW /\
                                                       0 <= g2_v <= NW /\
                                                       (r_fuel = 0%nat -> rem_v < 0) /\
                                                       (g2_v < Z.of_nat r_fuel \/ rem_v < 0) |] **
                                                    g2_p  |-> primR Tint 1$m (Vint g2_v) **
                                                    rem_p |-> primR Tint 1$m (Vint rem_v) **
                                                    fs_p  |-> primR Tint 1$m (Vint false_s) **
                                                    cid_p |-> primR Tint 1$m (Vint cid) **
                                                    ch_p  |-> primR Tint 1$m (Vint cur_h) **
                                                    k_p   |-> primR Tint 1$m (Vint k_fin) **
                                                    fk_p  |-> primR Tint 1$m (Vint (-1)) **
                                                    sp_p  |-> primR Tint 1$m (Vint sp2) **
                                                    v0_p  |-> primR Tint 1$m (Vint v0) **
                                                    l1_p  |-> primR Tint 1$m (Vint l1) **
                                                    l0_p  |-> primR Tint 1$m (Vint l0) **
                                                    off1_p |-> primR Tint 1$m (Vint off1) **
                                                    len_p |-> primR Tint 1$m (Vint len) **
                                                    off_p |-> primR Tint 1$m (Vint off) **
                                                    bv_p  |-> primR Tint 1$m (Vint bval) **
                                                    gb_p  |-> primR Tint 1$m (Vint garb) **
                                                    bl_p  |-> primR Tint 1$m (Vint blit) **
                                                    nw_p  |-> primR Tint 1$m (Vint nwid) **
                                                    gd_p  |-> primR Tint 1$m (Vint (guard - 1)) **
                                                    wid_p |-> primR Tint 1$m (Vint wid) **
                                                    fl_p  |-> primR Tint 1$m (Vint flit) **
                                                    tl_p  |-> primR Tint 1$m (Vint tlit) **
                                                    pidx_p |-> primR Tint 1$m (Vint p_idx) **
                                                    m1_p  |-> primR Tint 1$m (Vint (-1)) **
                                                    this |-> structR kernel_cls 1$m **
                                                    coreR this 1 c_cur **
                                                    heurR this 1 kd_w.(kd_heur) **
                                                    dbR this 1 db_sw **
                                                    watchR this 1 w_r **
                                                    occR this 1 kd_w.(kd_occ) **
                                                    extR this 1 kd_w.(kd_ext) **
                                                    (Forall (rp : ptr) (ret : Z) (kd' : KernelData),
                                                       [| kd'.(kd_core).(kc_max_var)         = N /\
                                                          kd'.(kd_core).(kc_unsat)           = false /\
                                                          kd'.(kd_core).(kc_level)           = kd0.(kd_core).(kc_level) /\
                                                          kd0.(kd_core).(kc_trail_sz)       <= kd'.(kd_core).(kc_trail_sz) /\
                                                          kd'.(kd_core).(kc_eliminated_vars) = kd0.(kd_core).(kc_eliminated_vars) /\
                                                          (forall v : Z, elim_of_core kd'.(kd_core) v = elim_of_core kd0.(kd_core) v) /\
                                                          kd'.(kd_heur) = kd0.(kd_heur) /\
                                                          kd'.(kd_occ)  = kd0.(kd_occ) /\
                                                          kd'.(kd_ext)  = kd0.(kd_ext) /\
                                                          neg_decisions_up_to kd'.(kd_core) kd'.(kd_core).(kc_level) =
                                                            neg_decisions_up_to kd0.(kd_core) kd0.(kd_core).(kc_level) /\
                                                          InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd') /\
                                                          (kernel_solver_fuel kd' <= kernel_solver_fuel kd0)%nat /\
                                                          ((ret = -1 /\ kd'.(kd_core).(kc_propagated) = kd'.(kd_core).(kc_trail_sz)) \/
                                                           (0 <= ret /\ ret < kd'.(kd_db).(kdb_num_clauses) /\
                                                            z_nth kd'.(kd_db).(l_cl_garb) ret 1 = 0 /\
                                                            List.Forall (fun l => assign_of_core kd'.(kd_core) l = -1)
                                                                        (clause_of_db kd'.(kd_db) ret))) |] -*
                                                       kernel_stateR this 1 F_orig kd' -*
                                                       rp |-> primR Tint 1$m (Vint ret) -* Q rp))%I).
                                               assert (Hret_cid : forall {ρ_rc1 ρ_rc2 : region} (w_r : WatchData) (rem_v g2_v : Z),
                                                 WatchWF N NC_cur w_r ->
                                                 g2_p  |-> primR Tint 1$m (Vint g2_v) **
                                                 rem_p |-> primR Tint 1$m (Vint rem_v) **
                                                 fs_p  |-> primR Tint 1$m (Vint false_s) **
                                                 cid_p |-> primR Tint 1$m (Vint cid) **
                                                 ch_p  |-> primR Tint 1$m (Vint cur_h) **
                                                 k_p   |-> primR Tint 1$m (Vint k_fin) **
                                                 fk_p  |-> primR Tint 1$m (Vint (-1)) **
                                                 sp_p  |-> primR Tint 1$m (Vint sp2) **
                                                 v0_p  |-> primR Tint 1$m (Vint v0) **
                                                 l1_p  |-> primR Tint 1$m (Vint l1) **
                                                 l0_p  |-> primR Tint 1$m (Vint l0) **
                                                 off1_p |-> primR Tint 1$m (Vint off1) **
                                                 len_p |-> primR Tint 1$m (Vint len) **
                                                 off_p |-> primR Tint 1$m (Vint off) **
                                                 bv_p  |-> primR Tint 1$m (Vint bval) **
                                                 gb_p  |-> primR Tint 1$m (Vint garb) **
                                                 bl_p  |-> primR Tint 1$m (Vint blit) **
                                                 nw_p  |-> primR Tint 1$m (Vint nwid) **
                                                 gd_p  |-> primR Tint 1$m (Vint (guard - 1)) **
                                                 wid_p |-> primR Tint 1$m (Vint wid) **
                                                 fl_p  |-> primR Tint 1$m (Vint flit) **
                                                 tl_p  |-> primR Tint 1$m (Vint tlit) **
                                                 pidx_p |-> primR Tint 1$m (Vint p_idx) **
                                                 m1_p  |-> primR Tint 1$m (Vint (-1)) **
                                                 this |-> structR kernel_cls 1$m **
                                                 coreR this 1 c_cur **
                                                 heurR this 1 kd_w.(kd_heur) **
                                                 dbR this 1 db_sw **
                                                 watchR this 1 w_r **
                                                 occR this 1 kd_w.(kd_occ) **
                                                 extR this 1 kd_w.(kd_ext) **
                                                 (Forall (rp : ptr) (ret : Z) (kd' : KernelData),
                                                    [| kd'.(kd_core).(kc_max_var)         = N /\
                                                       kd'.(kd_core).(kc_unsat)           = false /\
                                                       kd'.(kd_core).(kc_level)           = kd0.(kd_core).(kc_level) /\
                                                       kd0.(kd_core).(kc_trail_sz)       <= kd'.(kd_core).(kc_trail_sz) /\
                                                       kd'.(kd_core).(kc_eliminated_vars) = kd0.(kd_core).(kc_eliminated_vars) /\
                                                       (forall v : Z, elim_of_core kd'.(kd_core) v = elim_of_core kd0.(kd_core) v) /\
                                                       kd'.(kd_heur) = kd0.(kd_heur) /\
                                                       kd'.(kd_occ)  = kd0.(kd_occ) /\
                                                       kd'.(kd_ext)  = kd0.(kd_ext) /\
                                                       neg_decisions_up_to kd'.(kd_core) kd'.(kd_core).(kc_level) =
                                                         neg_decisions_up_to kd0.(kd_core) kd0.(kd_core).(kc_level) /\
                                                       InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd') /\
                                                       (kernel_solver_fuel kd' <= kernel_solver_fuel kd0)%nat /\
                                                       ((ret = -1 /\ kd'.(kd_core).(kc_propagated) = kd'.(kd_core).(kc_trail_sz)) \/
                                                        (0 <= ret /\ ret < kd'.(kd_db).(kdb_num_clauses) /\
                                                         z_nth kd'.(kd_db).(l_cl_garb) ret 1 = 0 /\
                                                         List.Forall (fun l => assign_of_core kd'.(kd_core) l = -1)
                                                                     (clause_of_db kd'.(kd_db) ret))) |] -*
                                                    kernel_stateR this 1 F_orig kd' -*
                                                    rp |-> primR Tint 1$m (Vint ret) -* Q rp)
                                                 |-- wp_block tu
                                                       (Rbind "g2"%pstring g2_p (Rbind "rem"%pstring rem_p
                                                         (Rbind "cur_h"%pstring ch_p (Rbind "k"%pstring k_p
                                                           (Rbind "found_k"%pstring fk_p (Rbind "start_pos"%pstring sp_p
                                                             (Rbind "v0"%pstring v0_p (Rbind "l1"%pstring l1_p
                                                               (Rbind "l0"%pstring l0_p (Rbind "off1"%pstring off1_p
                                                                 (Rbind "len"%pstring len_p (Rbind "off"%pstring off_p
                                                                   (Rbind "bval"%pstring bv_p (Rbind "garb"%pstring gb_p
                                                                     (Rbind "cid"%pstring cid_p (Rbind "blit"%pstring bl_p
                                                                       (Rbind "next_wid"%pstring nw_p (Rbind "guard"%pstring gd_p
                                                                         (Rbind "wid"%pstring wid_p (Rbind "false_s"%pstring fs_p
                                                                           (Rbind "false_lit"%pstring fl_p (Rbind "true_lit"%pstring tl_p
                                                                             (Rbind "p_idx"%pstring pidx_p (Rbind "neg_one"%pstring m1_p
                                                                               (Remp (Some this) None Tint)))))))))))))))))))))))))
                                                       [Sreturn (Some (Ecast Cl2r (Evar "cid"%pstring Tint)))]
                                                       (Kdel_int g2_p (Kdel_int rem_p
                                                         (Kseq (wp_block tu ρ_rc1 [])
                                                           (Kdel_int ch_p
                                                             (Kseq (wp_block tu ρ_rc2 [])
                                                               (Kdel_int k_p (Kdel_int fk_p (Kdel_int sp_p
                                                                 (Kseq (wp_block tu ρ_sp1 [])
                                                                   (Kdel_int v0_p
                                                                     (Kseq (wp_block tu ρ_sp2 [])
                                                                       (Kdel_int l1_p (Kdel_int l0_p (Kdel_int off1_p (Kdel_int len_p (Kdel_int off_p
                                                                         (Kseq (wp_block tu ρ_sw1 [])
                                                                           (Kdel_int bv_p
                                                                             (Kseq (wp_block tu ρ_sw2 [])
                                                                               (Kdel_int gb_p (Kdel_int cid_p (Kdel_int bl_p (Kdel_int nw_p
                                                                                 (Kseq (wp_block tu ρ_sw3 [])
                                                                                   (Kloop (|> I_w rem_w')
                                                                                     (Kseq (wp_block tu ρ_sw4 [])
                                                                                       (Kdel_int gd_p (Kdel_int wid_p (Kdel_int fs_p (Kdel_int fl_p
                                                                                         (Kdel_int tl_p (Kdel_int pidx_p
                                                                                           (Kloop (|> I_out rem_out')
                                                                                             (Kseq (wp_block tu ρ_sw5 [Sreturn (Some (Eunop Uminus (Eint 1 Tint) Tint))])
                                                                                               (Kdel_int m1_p (Kmeth Q))))))))))))))))))))))))))))))))))))).
                                               { intros ρ_rc1 ρ_rc2 w_r rem_v g2_v Hwwf_r.
                                                 iIntros "(Hg2 & Hrem & Hfs & Hcid & Hch & Hk & Hfk & Hsp & Hv0 & Hl1 & Hl0 & Hoff1 & Hlen & Hoff & Hbval & Hgarb & Hblit & Hnwid & Hgd & Hwid & Hfl & Htl & Hpidx & Hm1 & Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext & HQ)".
                                                 pose proof (kernel_watch_update_preserves_inv F_orig kd_sw w_r
                                                               Hinv_sw ltac:(rewrite Hkm; exact Hwwf_r)) as Hinv_fin.
                                                 iStep (wp_return_int_var _ "cid"%pstring _ _ cid_p 1 cid) with "Hcid";
                                                   [reflexivity | reflexivity |].
                                                 iIntros (rp) "Hcid Hrp".
                                                 iApply (Kdel_int_elim g2_p g2_v); [done|]. iFrame "Hg2".
                                                 iApply (Kdel_int_elim rem_p rem_v); [done|]. iFrame "Hrem".
                                                 iApply Kseq_elim_ret_val.
                                                 iApply (Kdel_int_elim ch_p cur_h); [done|]. iFrame "Hch".
                                                 iApply Kseq_elim_ret_val.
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
                                                 iApply Kseq_elim_ret_val.
                                                 iApply Kloop_elim_ret_val.
                                                 iApply Kseq_elim_ret_val.
                                                 iApply (Kdel_int_elim gd_p (guard - 1)); [done|]. iFrame "Hgd".
                                                 iApply (Kdel_int_elim wid_p wid); [done|]. iFrame "Hwid".
                                                 iApply (Kdel_int_elim fs_p false_s); [done|]. iFrame "Hfs".
                                                 iApply (Kdel_int_elim fl_p flit); [done|]. iFrame "Hfl".
                                                 iApply (Kdel_int_elim tl_p tlit); [done|]. iFrame "Htl".
                                                 iApply (Kdel_int_elim pidx_p p_idx); [done|]. iFrame "Hpidx".
                                                 iApply Kloop_elim_ret_val.
                                                 iApply Kseq_elim_ret_val.
                                                 iApply (Kdel_int_elim m1_p (-1)); [done|]. iFrame "Hm1".
                                                 iApply Kmeth_val_ret.
                                                 set (kd_fin := {| kd_core := c_cur; kd_heur := kd_w.(kd_heur); kd_db := db_sw;
                                                                   kd_watch := w_r; kd_occ := kd_w.(kd_occ); kd_ext := kd_w.(kd_ext) |}).
                                                 iApply ("HQ" $! rp cid kd_fin with "[%] [Hst Hcore Hheur Hdb Hwatch Hocc Hext] Hrp").
                                                 - refine (conj Hkm (conj Hku (conj Hkl (conj Hkts (conj Hke (conj Hkel
                                                            (conj Hkh (conj Hko (conj Hkext (conj Hknd (conj HeqF_sw (conj Hkfu _)))))))))))).
                                                   right; refine (conj (proj1 Hcid_rng) (conj (proj2 Hcid_rng) (conj Hg0 Hall_cid_false))).
                                                 - unfold kernel_stateR, kernel_rawR; simpl; iFrame; iPureIntro; exact Hinv_fin. }
                                               iApply (wp_block_while_fuel tu _ _ _ _ _ I_rem (S (Z.to_nat NW))
                                                         with "[Hg2 Hrem Hfs Hcid Hch Hk Hfk Hsp Hv0 Hl1 Hl0 Hoff1 Hlen Hoff Hbval Hgarb Hblit Hnwid Hgd Hwid Hfl Htl Hpidx Hm1 Hst Hcore Hheur Hdb Hnw Hwc Hpwh Hpwb Hpwc Hpwn Hlwh Hlwb Hlwc Hlwn Hocc Hext HQ]").
                                               * unfold I_rem.
                                                 iDestruct 1 as (w_r rem_v g2_v (Hwwf_r & Hnw_r & Hrem_b & Hg2_b & Hr0 & _))
                                                   "(Hg2 & Hrem & Hrest)".
                                                 pose proof (Hr0 eq_refl) as Hrem_neg.
                                                 iStep (wp_cmp_local_const tu _ Bge "rem"%pstring rem_p 1 rem_v 0 false) with "Hrem";
                                                   [reflexivity | unfold NW, int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_0 |
                                                    unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
                                                 iIntros (ft_r Hft_r) "Hrem". iSplitR; [done|].
                                                 iApply (Hret_cid _ _ w_r rem_v g2_v Hwwf_r). iFrame.
                                               * intros r_fuel'. unfold I_rem.
                                                 iDestruct 1 as (w_r rem_v g2_v (Hwwf_r & Hnw_r & Hrem_b & Hg2_b & Hr0 & Hrstep))
                                                   "(Hg2 & Hrem & Hfs & Hcid & Hch & Hk & Hfk & Hsp & Hv0 & Hl1 & Hl0 & Hoff1 & Hlen & Hoff & Hbval & Hgarb & Hblit & Hnwid & Hgd & Hwid & Hfl & Htl & Hpidx & Hm1 & Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext & HQ)".
                                                 iStep (wp_cmp_local_const tu _ Bge "rem"%pstring rem_p 1 rem_v 0 (bool_decide (rem_v >= 0))) with "Hrem";
                                                   [reflexivity | unfold NW, int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_0 | reflexivity |].
                                                 iIntros (ft_r Hft_r) "Hrem".
                                                 destruct (bool_decide (rem_v >= 0)) eqn:Hr_ge.
                                                 -- apply bool_decide_eq_true_1 in Hr_ge.
                                                    assert (Hg2_lt : g2_v < Z.of_nat (S r_fuel')) by lia.
                                                    iExists true. iSplitR; [done|].
                                                    iStep (wp_block_if_seq_r tu _ _ _ _ _ _ (bool_decide (g2_v <= 0))
                                                              (g2_p |-> primR Tint 1$m (Vint g2_v))) with "Hg2";
                                                      [intros ?; apply wp_cmp_local_const;
                                                         [reflexivity | unfold NW, int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_0 | reflexivity] |].
                                                    iSplit; iIntros (Hg2_le) "Hg2".
                                                    ++ apply bool_decide_eq_true_1 in Hg2_le.
                                                       iStep (wp_stmt_set_local_neg_const _ "rem"%pstring [] _ rem_p rem_v 1) with "Hrem";
                                                         [reflexivity | exact int_bound_1 | unfold int_bound; lia |].
                                                       iIntros "Hrem". iApply wp_block_nil. iApply Kseq_elim_normal.
                                                       iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
                                                       unfold I_rem. iExists w_r, (-1), g2_v. iFrame. iPureIntro.
                                                       split; [exact Hwwf_r | split; [exact Hnw_r | split; [lia | split; [exact Hg2_b | split; [intros _; lia | right; lia]]]]].
                                                    ++ apply bool_decide_eq_false_1 in Hg2_le.
                                                       destruct (wwf_node_rng _ _ _ Hwwf_r rem_v ltac:(lia)) as [_ [_ Hnrem_b]].
                                                       pose proof (wwf_head_rng _ _ _ Hwwf_r false_s Hfs_b) as Hh2_b.
                                                       pose proof (wwf_cnt_bnd _ _ _ Hwwf_r); pose proof (wwf_len_next _ _ _ Hwwf_r); pose proof (wwf_len_head _ _ _ Hwwf_r).
                                                       set (nrem := z_nth w_r.(l_wnext) rem_v (-1)) in *.
                                                       set (h2   := z_nth w_r.(l_whead) false_s (-1)) in *.
                                                       assert (Hlk_nr : w_r.(l_wnext) !! Z.to_nat rem_v = Some nrem) by (apply lookup_lt_z_nth; lia).
                                                       assert (Hlk_h2 : w_r.(l_whead) !! Z.to_nat false_s = Some h2) by (apply lookup_lt_z_nth; lia).
                                                       pose proof (watch_relink_keep_blit_wf N NC_cur w_r rem_v false_s h2
                                                                     HN_b Hwwf_r ltac:(lia) Hfs_b Hh2_b) as Hwwf_r'.
                                                       unfold watchR, int_arrR.
                                                       iDestruct "Hwatch" as "(Hnw & Hwc & Hpwh & Hpwb & Hpwc & Hpwn & Hlwh & Hlwb & Hlwc & Hlwn)".
                                                       iStep (wp_stmt_op_local_const tu _ "g2"%pstring Bsub _ _ g2_p g2_v 1 (g2_v - 1)) with "Hg2";
                                                         [exact cadical_tu_cpp17 | reflexivity |
                                                          unfold NW, int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
                                                          unfold NW, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
                                                       iIntros "Hg2".
                                                       iStep (wp_decl_int_arr tu _ "nrem"%pstring kernel_cls "watch_next"%pstring "rem"%pstring false)
                                                         with "Hpwn Hlwn Hrem Hst";
                                                         [discriminate | reflexivity | reflexivity | lia | exact Hlk_nr |].
                                                       iIntros (nr_p) "Hpwn Hlwn Hrem Hst Hnr".
                                                       iStep (wp_decl_int_arr tu _ "h2"%pstring kernel_cls "watch_head"%pstring "false_s"%pstring false)
                                                         with "Hpwh Hlwh Hfs Hst";
                                                         [discriminate | reflexivity | reflexivity | lia | exact Hlk_h2 |].
                                                       iIntros (h2_p) "Hpwh Hlwh Hfs Hst Hh2".
                                                       iStep (wp_stmt_set_arr_vars tu _ kernel_cls "watch_next"%pstring "rem"%pstring "h2"%pstring)
                                                         with "Hpwn Hlwn Hst Hrem Hh2";
                                                         [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_nr |].
                                                       iIntros "Hpwn Hlwn Hst Hrem Hh2".
                                                       iStep (wp_stmt_set_arr_vars tu _ kernel_cls "watch_head"%pstring "false_s"%pstring "rem"%pstring)
                                                         with "Hpwh Hlwh Hst Hfs Hrem";
                                                         [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_h2 |].
                                                       iIntros "Hpwh Hlwh Hst Hfs Hrem".
                                                       iStep (wp_stmt_set_local_var tu _ "rem"%pstring "nrem"%pstring [] _ rem_p nr_p 1 rem_v nrem)
                                                         with "Hrem Hnr";
                                                         [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
                                                       iIntros "Hrem Hnr". iApply wp_block_nil.
                                                       iApply (Kdel_int_elim h2_p h2); [done|]. iFrame "Hh2".
                                                       iApply (Kdel_int_elim nr_p nrem); [done|]. iFrame "Hnr".
                                                       iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
                                                       unfold I_rem, watchR, int_arrR; simpl.
                                                       iExists (watch_relink_keep_blit w_r rem_v false_s h2), nrem, (g2_v - 1).
                                                       iFrame. iPureIntro; simpl.
                                                       split; [exact Hwwf_r' | split; [exact Hnw_r | split; [lia | split; [lia |
                                                         split; [intros Heq_z0; lia | left; lia]]]]].
                                                 -- iExists false. iSplitR; [done|].
                                                    iApply (Hret_cid _ _ w_r rem_v g2_v Hwwf_r). iFrame.
                                               * unfold I_rem, watchR, w_b6, watch_relink, int_arrR; simpl.
                                                 iExists w_b6, nwid, NW.
                                                 iEval (rewrite Hnw_eq) in "Hg2".
                                                 iFrame. iPureIntro; simpl.
                                                 split; [exact Hwwf_b6 | split; [exact Hnw_eq | split; [lia | split; [lia |
                                                   split; [intros ?; lia | left; lia]]]]].
                                             + (* Branch 6b (`v0 == 0`): UNIT PROPAGATION `this->assign_lit(l0, cid); wid = next_wid;`! *)
                                               apply bool_decide_eq_false_1 in Hv0_lt.
                                               assert (Hv0_0 : assign_of_core c_cur l0 = 0)
                                                 by (unfold v0 in Hv0_lt; lia).
                                               assert (Hl0_in : In l0 (clause_of_db db_sw cid)).
                                               { unfold clause_of_db;
                                                   change (z_nth (l_cl_off db_sw) cid 0) with off;
                                                   change (z_nth (l_cl_len db_sw) cid 0) with len;
                                                   change (l_db_lits db_sw) with lits_sw.
                                                 apply (lookup_in_z_slice lits_sw off len 0 l0 Hoff_sw ltac:(lia)).
                                                 replace (off + 0) with off by lia; rewrite -Hsw_l0; apply lookup_lt_z_nth; lia. }
                                               assert (Hoth_false : forall q : Z,
                                                 In q (clause_of_db db_sw cid) -> q <> l0 -> assign_of_core c_cur q = -1).
                                               { intros q Hq_in Hq_ne.
                                                 unfold clause_of_db in Hq_in;
                                                   change (z_nth (l_cl_off db_sw) cid 0) with off in Hq_in;
                                                   change (z_nth (l_cl_len db_sw) cid 0) with len in Hq_in;
                                                   change (l_db_lits db_sw) with lits_sw in Hq_in.
                                                 apply In_iff_lookup in Hq_in as [idx Hidx].
                                                 pose proof (lookup_lt_Some _ _ _ Hidx) as Hidx_lt.
                                                 rewrite (z_slice_length lits_sw off len Hoff_sw ltac:(lia) ltac:(lia)) in Hidx_lt.
                                                 unfold z_slice in Hidx; rewrite lookup_take_lt in Hidx; [|exact Hidx_lt]; rewrite lookup_drop in Hidx.
                                                 assert (Hq_znth : z_nth lits_sw (off + Z.of_nat idx) 0 = q)
                                                   by (apply z_nth_lookup; [lia | replace (Z.to_nat (off + Z.of_nat idx)) with (Z.to_nat off + idx)%nat by lia; exact Hidx]).
                                                 rewrite -!Hq_znth in Hq_ne *.
                                                 destruct idx as [|[|idx']];
                                                   [replace (off + Z.of_nat 0) with off in Hq_ne by lia; rewrite Hsw_l0 in Hq_ne; congruence |
                                                    change (off + Z.of_nat 1) with off1; rewrite Hsw_l1 Hl1_eq; exact Ha_fl |
                                                    exact (Hall_ge2 (Z.of_nat (S (S idx'))) ltac:(lia))]. }
                                               assert (Hel_l0 : elim_of_core c_cur (SatModel.lit_var l0) = false).
                                               { rewrite List.Forall_forall in Hcl_v_sw; exact (proj2 (Hcl_v_sw l0 Hl0_in)). }
                                               pose proof (cwf_unassigned_room _ _ _ Hcwf_w ltac:(rewrite Hkm; exact Hvl0) Hel_l0 Hv0_0) as Hroom_up.
                                               destruct (kernel_unit_prop_preserves_inv F_orig kd_sw l0 cid w_b6
                                                           Hinv_sw Hku Hcid_rng Hg0 Hl0_in Hv0_0 Hoth_false
                                                           ltac:(rewrite Hkm; exact Hwwf_b6))
                                                 as [Hinv_up Hfu_up].
                                               destruct (unit_prop_preserves_extra F_orig kd_sw l0 cid w_b6
                                                           Hinv_sw Hku Hcid_rng Hg0 Hl0_in Hv0_0 Hoth_false
                                                           ltac:(rewrite Hkm; exact Hwwf_b6))
                                                 as [HeqF_up [Hnd_up Hass_up]].
                                               change (kd_core kd_sw) with c_cur in Hinv_up, Hfu_up, HeqF_up, Hnd_up, Hass_up;
                                               change (kd_db kd_sw) with db_sw in Hinv_up, Hfu_up, HeqF_up.
                                               pose proof (Hass_up flit ltac:(rewrite Hkm; exact Hvflit) ltac:(lia)) as Ha_fl_up.
                                               iStep (wp_expr_mcall2_locals _ "l0"%pstring "cid"%pstring fn_assign_lit m_assign_lit _ _
                                                         this l0_p cid_p 1 1 1 l0 cid
                                                         (coreR this 1 c_cur)
                                                         (this |-> structR kernel_cls 1$m ** coreR this 1 (core_assign_lit c_cur l0 cid)))
                                                 with "Hst Hl0 Hcid Hcore";
                                                 [reflexivity | reflexivity | reflexivity | exact m_assign_lit_in_tu | reflexivity | done | |].
                                               * intros pa1 pa2 Qm. iIntros "(Hst & Hpa1 & Hpa2 & Hcore & HQm)".
                                                 iApply (wp_m_assign_lit this pa1 pa2 1 1 1 c_cur l0 cid with "[$Hst $Hcore $Hpa1 $Hpa2 HQm]");
                                                   [exact (cwf_vars_bnd _ _ Hcwf_w) | exact (cwf_lvl_bnd _ _ Hcwf_w) |
                                                    pose proof (cwf_tsz_bnd _ _ Hcwf_w); pose proof (cwf_elim_bnd _ _ Hcwf_w); lia |
                                                    exact (cwf_len_vals _ _ Hcwf_w) | exact (cwf_len_vlevel _ _ Hcwf_w) |
                                                    exact (cwf_len_vtrail _ _ Hcwf_w) | exact (cwf_len_vreason _ _ Hcwf_w) |
                                                    exact (cwf_len_vphase _ _ Hcwf_w) | exact (cwf_len_trail _ _ Hcwf_w) |
                                                    rewrite Hkm; exact Hvl0 | unfold int_bound, MAX_ARENA_CAP in *; lia |].
                                                 iIntros (rp) "Hst Hc_up Hpa1 Hpa2 Hrp".
                                                 iApply ("HQm" with "Hpa1 Hpa2 [$Hst $Hc_up] Hrp").
                                               * iIntros "[Hst Hc_up] Hl0 Hcid".
                                                 iStep (wp_stmt_set_local_var tu _ "wid"%pstring "next_wid"%pstring [] _ wid_p nw_p 1 wid nwid)
                                                   with "Hwid Hnwid";
                                                   [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
                                                 iIntros "Hwid Hnwid". iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                                                 iApply (Kdel_int_elim ch_p cur_h); [done|]. iFrame "Hch".
                                                 iApply Kseq_elim_normal. iApply wp_block_nil.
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
                                                 iFrame. iPureIntro; simpl.
                                                 split; [exact Hinv_up | split; [exact Hkm | split; [exact Hku | split; [exact Hkl |
                                                   split; [lia | split; [exact Hkp | split; [exact Hke | split; [exact Hkel |
                                                   split; [rewrite Ha_fl_up; exact Ha_fl | split; [exact Hkh | split; [exact Hko | split; [exact Hkext |
                                                   split; [exact Hnc_eq | split; [exact Hnw_eq |
                                                   split; [rewrite Hnd_up; exact Hknd |
                                                   split; [exact (InprocessingModel.equiv_cnf_trans _ _ _ HeqF_sw HeqF_up) |
                                                   split; [unfold kernel_solver_fuel in Hfu_up, Hkfu |- *; simpl in Hfu_up, Hkfu |- *; fold c_cur in Hkfu; lia |
                                                   split; [lia | split; [lia | split; [intros Heq_z0; lia | left; lia]]]]]]]]]]]]]]]]]]]]. }
                                         rewrite Hss_sp2 in Hafter_scans; cbn [tail] in Hafter_scans.
                                         (* Now step Scan Loop 1 (`sp2 .. len`) and Scan Loop 2 (`2 .. sp2`) into `Hafter_scans`: *)
                                         set (I_k1 := fun (rk1 : nat) =>
                                           (Exists (k fk : Z),
                                              [| sp2 <= k <= len /\
                                                 (rk1 = 0%nat -> k = len) /\
                                                 len - k <= Z.of_nat rk1 /\
                                                 ((fk = -1 /\ forall j : Z, sp2 <= j < k ->
                                                     assign_of_core c_cur (z_nth lits_sw (off + j) 0) = -1) \/
                                                  (2 <= fk < len /\ k = len)) |] **
                                              k_p    |-> primR Tint 1$m (Vint k) **
                                              fk_p   |-> primR Tint 1$m (Vint fk) **
                                              sp_p   |-> primR Tint 1$m (Vint sp2) **
                                              v0_p   |-> primR Tint 1$m (Vint v0) **
                                              l1_p   |-> primR Tint 1$m (Vint l1) **
                                              l0_p   |-> primR Tint 1$m (Vint l0) **
                                              off1_p |-> primR Tint 1$m (Vint off1) **
                                              len_p  |-> primR Tint 1$m (Vint len) **
                                              off_p  |-> primR Tint 1$m (Vint off) **
                                              bv_p   |-> primR Tint 1$m (Vint bval) **
                                              gb_p   |-> primR Tint 1$m (Vint garb) **
                                              cid_p  |-> primR Tint 1$m (Vint cid) **
                                              bl_p   |-> primR Tint 1$m (Vint blit) **
                                              nw_p   |-> primR Tint 1$m (Vint nwid) **
                                              gd_p   |-> primR Tint 1$m (Vint (guard - 1)) **
                                              wid_p  |-> primR Tint 1$m (Vint wid) **
                                              fs_p   |-> primR Tint 1$m (Vint false_s) **
                                              fl_p   |-> primR Tint 1$m (Vint flit) **
                                              tl_p   |-> primR Tint 1$m (Vint tlit) **
                                              pidx_p |-> primR Tint 1$m (Vint p_idx) **
                                              m1_p   |-> primR Tint 1$m (Vint (-1)) **
                                              this |-> structR kernel_cls 1$m **
                                              coreR this 1 c_cur **
                                              heurR this 1 kd_w.(kd_heur) **
                                              dbR this 1 db_sw **
                                              watchR this 1 w_cur **
                                              occR this 1 kd_w.(kd_occ) **
                                              extR this 1 kd_w.(kd_ext) **
                                              (Forall (rp : ptr) (ret : Z) (kd' : KernelData),
                                                 [| kd'.(kd_core).(kc_max_var)         = N /\
                                                    kd'.(kd_core).(kc_unsat)           = false /\
                                                    kd'.(kd_core).(kc_level)           = kd0.(kd_core).(kc_level) /\
                                                    kd0.(kd_core).(kc_trail_sz)       <= kd'.(kd_core).(kc_trail_sz) /\
                                                    kd'.(kd_core).(kc_eliminated_vars) = kd0.(kd_core).(kc_eliminated_vars) /\
                                                    (forall v : Z, elim_of_core kd'.(kd_core) v = elim_of_core kd0.(kd_core) v) /\
                                                    kd'.(kd_heur) = kd0.(kd_heur) /\
                                                    kd'.(kd_occ)  = kd0.(kd_occ) /\
                                                    kd'.(kd_ext)  = kd0.(kd_ext) /\
                                                    neg_decisions_up_to kd'.(kd_core) kd'.(kd_core).(kc_level) =
                                                      neg_decisions_up_to kd0.(kd_core) kd0.(kd_core).(kc_level) /\
                                                    InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd') /\
                                                    (kernel_solver_fuel kd' <= kernel_solver_fuel kd0)%nat /\
                                                    ((ret = -1 /\ kd'.(kd_core).(kc_propagated) = kd'.(kd_core).(kc_trail_sz)) \/
                                                     (0 <= ret /\ ret < kd'.(kd_db).(kdb_num_clauses) /\
                                                      z_nth kd'.(kd_db).(l_cl_garb) ret 1 = 0 /\
                                                      List.Forall (fun l => assign_of_core kd'.(kd_core) l = -1)
                                                                  (clause_of_db kd'.(kd_db) ret))) |] -*
                                                 kernel_stateR this 1 F_orig kd' -*
                                                 rp |-> primR Tint 1$m (Vint ret) -* Q rp))%I).
                                         (* Continuation after Scan Loop 1 (`if (found_k < 0) ...` + `Hafter_scans`): *)
                                         assert (Hafter_k1 : forall (k1_fin fk1 : Z) ss_k2,
                                           ss_k2 = tail (tail (tail ss_sp2)) ->
                                           sp2 <= k1_fin <= len ->
                                           ((fk1 = -1 /\ forall j : Z, sp2 <= j < len ->
                                               assign_of_core c_cur (z_nth lits_sw (off + j) 0) = -1) \/
                                            (2 <= fk1 < len)) ->
                                           k_p    |-> primR Tint 1$m (Vint k1_fin) **
                                           fk_p   |-> primR Tint 1$m (Vint fk1) **
                                           sp_p   |-> primR Tint 1$m (Vint sp2) **
                                           v0_p   |-> primR Tint 1$m (Vint v0) **
                                           l1_p   |-> primR Tint 1$m (Vint l1) **
                                           l0_p   |-> primR Tint 1$m (Vint l0) **
                                           off1_p |-> primR Tint 1$m (Vint off1) **
                                           len_p  |-> primR Tint 1$m (Vint len) **
                                           off_p  |-> primR Tint 1$m (Vint off) **
                                           bv_p   |-> primR Tint 1$m (Vint bval) **
                                           gb_p   |-> primR Tint 1$m (Vint garb) **
                                           cid_p  |-> primR Tint 1$m (Vint cid) **
                                           bl_p   |-> primR Tint 1$m (Vint blit) **
                                           nw_p   |-> primR Tint 1$m (Vint nwid) **
                                           gd_p   |-> primR Tint 1$m (Vint (guard - 1)) **
                                           wid_p  |-> primR Tint 1$m (Vint wid) **
                                           fs_p   |-> primR Tint 1$m (Vint false_s) **
                                           fl_p   |-> primR Tint 1$m (Vint flit) **
                                           tl_p   |-> primR Tint 1$m (Vint tlit) **
                                           pidx_p |-> primR Tint 1$m (Vint p_idx) **
                                           m1_p   |-> primR Tint 1$m (Vint (-1)) **
                                           this |-> structR kernel_cls 1$m **
                                           coreR this 1 c_cur **
                                           heurR this 1 kd_w.(kd_heur) **
                                           dbR this 1 db_sw **
                                           watchR this 1 w_cur **
                                           occR this 1 kd_w.(kd_occ) **
                                           extR this 1 kd_w.(kd_ext) **
                                           (Forall (rp : ptr) (ret : Z) (kd' : KernelData),
                                              [| kd'.(kd_core).(kc_max_var)         = N /\
                                                 kd'.(kd_core).(kc_unsat)           = false /\
                                                 kd'.(kd_core).(kc_level)           = kd0.(kd_core).(kc_level) /\
                                                 kd0.(kd_core).(kc_trail_sz)       <= kd'.(kd_core).(kc_trail_sz) /\
                                                 kd'.(kd_core).(kc_eliminated_vars) = kd0.(kd_core).(kc_eliminated_vars) /\
                                                 (forall v : Z, elim_of_core kd'.(kd_core) v = elim_of_core kd0.(kd_core) v) /\
                                                 kd'.(kd_heur) = kd0.(kd_heur) /\
                                                 kd'.(kd_occ)  = kd0.(kd_occ) /\
                                                 kd'.(kd_ext)  = kd0.(kd_ext) /\
                                                 neg_decisions_up_to kd'.(kd_core) kd'.(kd_core).(kc_level) =
                                                   neg_decisions_up_to kd0.(kd_core) kd0.(kd_core).(kc_level) /\
                                                 InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd') /\
                                                 (kernel_solver_fuel kd' <= kernel_solver_fuel kd0)%nat /\
                                                 ((ret = -1 /\ kd'.(kd_core).(kc_propagated) = kd'.(kd_core).(kc_trail_sz)) \/
                                                  (0 <= ret /\ ret < kd'.(kd_db).(kdb_num_clauses) /\
                                                   z_nth kd'.(kd_db).(l_cl_garb) ret 1 = 0 /\
                                                   List.Forall (fun l => assign_of_core kd'.(kd_core) l = -1)
                                                               (clause_of_db kd'.(kd_db) ret))) |] -*
                                              kernel_stateR this 1 F_orig kd' -*
                                              rp |-> primR Tint 1$m (Vint ret) -* Q rp)
                                           |-- wp_block tu
                                                 (Rbind "k"%pstring k_p (Rbind "found_k"%pstring fk_p
                                                   (Rbind "start_pos"%pstring sp_p (Rbind "v0"%pstring v0_p
                                                     (Rbind "l1"%pstring l1_p (Rbind "l0"%pstring l0_p (Rbind "off1"%pstring off1_p
                                                       (Rbind "len"%pstring len_p (Rbind "off"%pstring off_p (Rbind "bval"%pstring bv_p
                                                         (Rbind "garb"%pstring gb_p (Rbind "cid"%pstring cid_p (Rbind "blit"%pstring bl_p
                                                           (Rbind "next_wid"%pstring nw_p (Rbind "guard"%pstring gd_p (Rbind "wid"%pstring wid_p
                                                             (Rbind "false_s"%pstring fs_p (Rbind "false_lit"%pstring fl_p
                                                               (Rbind "true_lit"%pstring tl_p (Rbind "p_idx"%pstring pidx_p
                                                                 (Rbind "neg_one"%pstring m1_p (Remp (Some this) None Tint))))))))))))))))))))))
                                                 ss_k2
                                                 (Kdel_int k_p (Kdel_int fk_p (Kdel_int sp_p
                                                   (Kseq (wp_block tu ρ_sp1 [])
                                                     (Kdel_int v0_p
                                                       (Kseq (wp_block tu ρ_sp2 [])
                                                         (Kdel_int l1_p (Kdel_int l0_p (Kdel_int off1_p (Kdel_int len_p (Kdel_int off_p
                                                           (Kseq (wp_block tu ρ_sw1 [])
                                                             (Kdel_int bv_p
                                                               (Kseq (wp_block tu ρ_sw2 [])
                                                                 (Kdel_int gb_p (Kdel_int cid_p (Kdel_int bl_p (Kdel_int nw_p
                                                                   (Kseq (wp_block tu ρ_sw3 [])
                                                                     (Kloop (|> I_w rem_w')
                                                                       (Kseq (wp_block tu ρ_sw4 [])
                                                                         (Kdel_int gd_p (Kdel_int wid_p (Kdel_int fs_p (Kdel_int fl_p
                                                                           (Kdel_int tl_p (Kdel_int pidx_p
                                                                             (Kloop (|> I_out rem_out')
                                                                               (Kseq (wp_block tu ρ_sw5 [Sreturn (Some (Eunop Uminus (Eint 1 Tint) Tint))])
                                                                                 (Kdel_int m1_p (Kmeth Q)))))))))))))))))))))))))))))))).
                                         { intros k1_fin fk1 ss_k2 -> Hk1_b Hfk1_c; rewrite Hss_sp2; cbn [tail].
                                           iIntros "(Hk & Hfk & Hsp & Hv0 & Hl1 & Hl0 & Hoff1 & Hlen & Hoff & Hbval & Hgarb & Hcid & Hblit & Hnwid & Hgd & Hwid & Hfs & Hfl & Htl & Hpidx & Hm1 & Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext & HQ)".
                                           assert (Hib_fk1 : int_bound fk1)
                                             by (destruct Hfk1_c as [[-> _] | ?]; unfold int_bound, MAX_KERNEL_VARS in *; lia).
                                           iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (fk1 < 0))
                                                     (fk_p |-> primR Tint 1$m (Vint fk1))) with "Hfk";
                                             [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_fk1 | exact int_bound_0 | reflexivity] |].
                                           iSplit; iIntros (Hfk1_lt) "Hfk".
                                           - (* `fk1 < 0` (`fk1 = -1`): run Scan Loop 2 (`k = 2 .. sp2`)! *)
                                             apply bool_decide_eq_true_1 in Hfk1_lt.
                                             destruct Hfk1_c as [[-> Hall_hi] | Hbad]; [|lia].
                                             iStep (wp_stmt_set_local_const tu _ "k"%pstring _ _ k_p k1_fin 2) with "Hk";
                                               [exact cadical_tu_cpp17 | reflexivity | exact int_bound_2 |].
                                             iIntros "Hk".
                                             set (I_k2 := fun (rk2 : nat) =>
                                               (Exists (k fk : Z),
                                                  [| 2 <= k <= sp2 /\
                                                     (rk2 = 0%nat -> k = sp2) /\
                                                     sp2 - k <= Z.of_nat rk2 /\
                                                     ((fk = -1 /\ forall j : Z, 2 <= j < k ->
                                                         assign_of_core c_cur (z_nth lits_sw (off + j) 0) = -1) \/
                                                      (2 <= fk < sp2 /\ k = sp2)) |] **
                                                  k_p    |-> primR Tint 1$m (Vint k) **
                                                  fk_p   |-> primR Tint 1$m (Vint fk) **
                                                  sp_p   |-> primR Tint 1$m (Vint sp2) **
                                                  v0_p   |-> primR Tint 1$m (Vint v0) **
                                                  l1_p   |-> primR Tint 1$m (Vint l1) **
                                                  l0_p   |-> primR Tint 1$m (Vint l0) **
                                                  off1_p |-> primR Tint 1$m (Vint off1) **
                                                  len_p  |-> primR Tint 1$m (Vint len) **
                                                  off_p  |-> primR Tint 1$m (Vint off) **
                                                  bv_p   |-> primR Tint 1$m (Vint bval) **
                                                  gb_p   |-> primR Tint 1$m (Vint garb) **
                                                  cid_p  |-> primR Tint 1$m (Vint cid) **
                                                  bl_p   |-> primR Tint 1$m (Vint blit) **
                                                  nw_p   |-> primR Tint 1$m (Vint nwid) **
                                                  gd_p   |-> primR Tint 1$m (Vint (guard - 1)) **
                                                  wid_p  |-> primR Tint 1$m (Vint wid) **
                                                  fs_p   |-> primR Tint 1$m (Vint false_s) **
                                                  fl_p   |-> primR Tint 1$m (Vint flit) **
                                                  tl_p   |-> primR Tint 1$m (Vint tlit) **
                                                  pidx_p |-> primR Tint 1$m (Vint p_idx) **
                                                  m1_p   |-> primR Tint 1$m (Vint (-1)) **
                                                  this |-> structR kernel_cls 1$m **
                                                  coreR this 1 c_cur **
                                                  heurR this 1 kd_w.(kd_heur) **
                                                  dbR this 1 db_sw **
                                                  watchR this 1 w_cur **
                                                  occR this 1 kd_w.(kd_occ) **
                                                  extR this 1 kd_w.(kd_ext) **
                                                  (Forall (rp : ptr) (ret : Z) (kd' : KernelData),
                                                     [| kd'.(kd_core).(kc_max_var)         = N /\
                                                        kd'.(kd_core).(kc_unsat)           = false /\
                                                        kd'.(kd_core).(kc_level)           = kd0.(kd_core).(kc_level) /\
                                                        kd0.(kd_core).(kc_trail_sz)       <= kd'.(kd_core).(kc_trail_sz) /\
                                                        kd'.(kd_core).(kc_eliminated_vars) = kd0.(kd_core).(kc_eliminated_vars) /\
                                                        (forall v : Z, elim_of_core kd'.(kd_core) v = elim_of_core kd0.(kd_core) v) /\
                                                        kd'.(kd_heur) = kd0.(kd_heur) /\
                                                        kd'.(kd_occ)  = kd0.(kd_occ) /\
                                                        kd'.(kd_ext)  = kd0.(kd_ext) /\
                                                        neg_decisions_up_to kd'.(kd_core) kd'.(kd_core).(kc_level) =
                                                          neg_decisions_up_to kd0.(kd_core) kd0.(kd_core).(kc_level) /\
                                                        InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd') /\
                                                        (kernel_solver_fuel kd' <= kernel_solver_fuel kd0)%nat /\
                                                        ((ret = -1 /\ kd'.(kd_core).(kc_propagated) = kd'.(kd_core).(kc_trail_sz)) \/
                                                         (0 <= ret /\ ret < kd'.(kd_db).(kdb_num_clauses) /\
                                                          z_nth kd'.(kd_db).(l_cl_garb) ret 1 = 0 /\
                                                          List.Forall (fun l => assign_of_core kd'.(kd_core) l = -1)
                                                                      (clause_of_db kd'.(kd_db) ret))) |] -*
                                                     kernel_stateR this 1 F_orig kd' -*
                                                     rp |-> primR Tint 1$m (Vint ret) -* Q rp))%I).
                                             iApply (wp_block_while_fuel tu _ _ _ _ _ I_k2 (Z.to_nat (sp2 - 2))
                                                       with "[Hk Hfk Hsp Hv0 Hl1 Hl0 Hoff1 Hlen Hoff Hbval Hgarb Hcid Hblit Hnwid Hgd Hwid Hfs Hfl Htl Hpidx Hm1 Hst Hcore Hheur Hdb Hwatch Hocc Hext HQ]").
                                             + unfold I_k2.
                                               iDestruct 1 as (k fk (Hk_b2 & Hk2_0 & _ & Hfk2_c)) "(Hk & Hfk & Hsp & Hrest)".
                                               pose proof (Hk2_0 eq_refl) as Hk_sp.
                                               iStep (wp_cmp_locals tu _ Blt "k"%pstring "start_pos"%pstring k_p sp_p 1 1 k sp2 false)
                                                 with "Hk Hsp";
                                                 [reflexivity | reflexivity |
                                                  unfold int_bound, MAX_KERNEL_VARS in *; lia |
                                                  unfold int_bound, MAX_KERNEL_VARS in *; lia |
                                                  unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
                                               iIntros (ft_k2 Hft_k2) "[Hk Hsp]". iSplitR; [done|].
                                               iApply wp_block_nil. iApply Kseq_elim_normal.
                                               iApply (Hafter_scans fk k _ eq_refl);
                                                 [unfold int_bound, MAX_KERNEL_VARS in *; lia | | iFrame].
                                               destruct Hfk2_c as [[-> Hall_lo] | [Hfk_b _]];
                                                 [left; split; [reflexivity | intros j Hj; destruct (Z_lt_ge_dec j sp2); [exact (Hall_lo j ltac:(lia)) | exact (Hall_hi j ltac:(lia))]] |
                                                  right; lia].
                                             + intros rk2'. unfold I_k2.
                                               iDestruct 1 as (k fk (Hk_b2 & _ & Hk2_rem & Hfk2_c))
                                                 "(Hk & Hfk & Hsp & Hv0 & Hl1 & Hl0 & Hoff1 & Hlen & Hoff & Hbval & Hgarb & Hcid & Hblit & Hnwid & Hgd & Hwid & Hfs & Hfl & Htl & Hpidx & Hm1 & Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext & HQ)".
                                               iStep (wp_cmp_locals tu _ Blt "k"%pstring "start_pos"%pstring k_p sp_p 1 1 k sp2 (bool_decide (k < sp2)))
                                                 with "Hk Hsp";
                                                 [reflexivity | reflexivity |
                                                  unfold int_bound, MAX_KERNEL_VARS in *; lia |
                                                  unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
                                               iIntros (ft_k2 Hft_k2) "[Hk Hsp]".
                                               destruct (bool_decide (k < sp2)) eqn:Hk_lt_sp.
                                               * apply bool_decide_eq_true_1 in Hk_lt_sp.
                                                 destruct Hfk2_c as [[-> Hall_lo] | [_ Hkeq]]; [|lia].
                                                 iExists true. iSplitR; [done|].
                                                 set (kp := off + k).
                                                 set (lk := z_nth lits_sw kp 0).
                                                 assert (Hlk_kp : lits_sw !! Z.to_nat kp = Some lk) by (apply lookup_lt_z_nth; unfold kp; lia).
                                                 assert (Hv_lk : CdclModel.valid_lit_n N lk).
                                                 { rewrite List.Forall_forall in Hcl_v_sw;
                                                   exact (proj1 (Hcl_v_sw lk (lookup_in_z_slice lits_sw off len k lk Hoff_sw ltac:(lia) Hlk_kp))). }
                                                 set (vk := assign_of_core c_cur lk).
                                                 pose proof (proj1 (cwf_vals_sym _ _ Hcwf_w lk ltac:(rewrite Hkm; exact Hv_lk))) as Hvk_tri; fold vk in Hvk_tri.
                                                 unfold dbR, int_arrR.
                                                 iDestruct "Hdb" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
                                                 iStep (wp_decl_int_op_vars tu _ "kp"%pstring "off"%pstring "k"%pstring Badd _ _
                                                           off_p k_p 1 1 off k kp) with "Hoff Hk";
                                                   [discriminate | discriminate | reflexivity | reflexivity |
                                                    unfold int_bound, MAX_ARENA_CAP in *; lia |
                                                    unfold int_bound, MAX_KERNEL_VARS in *; lia |
                                                    unfold kp, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
                                                 iIntros (kp_p) "Hoff Hk Hkp".
                                                 iStep (wp_decl_int_arr tu _ "lk"%pstring kernel_cls "db_lits"%pstring "kp"%pstring false)
                                                   with "Hplits Hllits Hkp Hst";
                                                   [discriminate | reflexivity | reflexivity | unfold kp; lia | exact Hlk_kp |].
                                                 iIntros (lk_p) "Hplits Hllits Hkp Hst Hlk".
                                                 iStep (wp_decl_mcall1_local _ "vk"%pstring "lk"%pstring fn_val m_val _ _
                                                           this lk_p 1 1 lk vk
                                                           (coreR this 1 c_cur)
                                                           (this |-> structR kernel_cls 1$m ** coreR this 1 c_cur))
                                                   with "Hst Hlk Hcore";
                                                   [discriminate | reflexivity | reflexivity | exact m_val_in_tu | reflexivity | done | |].
                                                 -- intros p1 Qm. iIntros "(Hst & Hp1 & Hcore & HQm)".
                                                    iApply (wp_m_val this p1 1 1 1 NC_cur lk c_cur with "[$Hst $Hcore $Hp1 HQm]");
                                                      [exact Hcwf_w | rewrite Hkm; exact Hv_lk |].
                                                    iIntros (rp) "Hst Hcore Hp1 Hrp". iApply ("HQm" with "Hp1 [$Hst $Hcore] Hrp").
                                                 -- iIntros (vk_p) "[Hst Hcore] Hlk Hvk".
                                                    iStep (wp_block_if_seq_r tu _ _ _ _ _ _ (bool_decide (vk >= 0))
                                                              (vk_p |-> primR Tint 1$m (Vint vk))) with "Hvk";
                                                      [intros ?; apply wp_cmp_local_const;
                                                         [reflexivity | destruct Hvk_tri as [-> | [-> | ->]]; unfold int_bound; lia | exact int_bound_0 | reflexivity] |].
                                                    iSplit; iIntros (Hvk_ge) "Hvk".
                                                    ++ iStep (wp_stmt_set_local_var tu _ "found_k"%pstring "k"%pstring _ _ fk_p k_p 1 (-1) k)
                                                         with "Hfk Hk";
                                                         [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
                                                       iIntros "Hfk Hk".
                                                       iStep (wp_stmt_set_local_var tu _ "k"%pstring "start_pos"%pstring [] _ k_p sp_p 1 k sp2)
                                                         with "Hk Hsp";
                                                         [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
                                                       iIntros "Hk Hsp". iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                                                       iApply (Kdel_int_elim vk_p vk); [done|]. iFrame "Hvk".
                                                       iApply (Kdel_int_elim lk_p lk); [done|]. iFrame "Hlk".
                                                       iApply (Kdel_int_elim kp_p kp); [done|]. iFrame "Hkp".
                                                       iApply Kloop_elim_normal. iNext.
                                                       unfold I_k2, dbR, int_arrR. iExists sp2, k. iFrame. iPureIntro.
                                                       split; [lia | split; [intros _; reflexivity | split; [lia | right; lia]]].
                                                    ++ apply bool_decide_eq_false_1 in Hvk_ge.
                                                       assert (Hvk_m1 : assign_of_core c_cur lk = -1)
                                                         by (unfold vk in Hvk_ge; destruct Hvk_tri as [He | [He | He]]; lia).
                                                       iStep (wp_stmt_op_local_const tu _ "k"%pstring Badd [] _ k_p k 1 (k + 1)) with "Hk";
                                                         [exact cadical_tu_cpp17 | reflexivity |
                                                          unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
                                                          unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
                                                       iIntros "Hk". iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                                                       iApply (Kdel_int_elim vk_p vk); [done|]. iFrame "Hvk".
                                                       iApply (Kdel_int_elim lk_p lk); [done|]. iFrame "Hlk".
                                                       iApply (Kdel_int_elim kp_p kp); [done|]. iFrame "Hkp".
                                                       iApply Kloop_elim_normal. iNext.
                                                       unfold I_k2, dbR, int_arrR. iExists (k + 1), (-1). iFrame. iPureIntro.
                                                       split; [lia | split; [intros Heq_z0; lia | split; [lia | left; split; [reflexivity|]]]].
                                                       intros j Hj; destruct (Z.eq_dec j k) as [-> | Hne];
                                                         [exact Hvk_m1 | exact (Hall_lo j ltac:(lia))].
                                               * apply bool_decide_eq_false_1 in Hk_lt_sp.
                                                 assert (Hk_eq_sp : k = sp2) by lia. subst k.
                                                 iExists false. iSplitR; [done|].
                                                 iApply wp_block_nil. iApply Kseq_elim_normal.
                                                 iApply (Hafter_scans fk sp2 _ eq_refl);
                                                   [unfold int_bound, MAX_KERNEL_VARS in *; lia | | iFrame].
                                                 destruct Hfk2_c as [[-> Hall_lo] | [Hfk_b _]];
                                                   [left; split; [reflexivity | intros j Hj; destruct (Z_lt_ge_dec j sp2); [exact (Hall_lo j ltac:(lia)) | exact (Hall_hi j ltac:(lia))]] |
                                                    right; lia].
                                             + unfold I_k2. iExists 2, (-1). iFrame. iPureIntro.
                                               split; [lia | split; [intros Heq0; lia | split; [lia | left; split; [reflexivity | intros j Hj; lia]]]].
                                           - (* `fk1 >= 0` -> skip Scan Loop 2 (`2 <= fk1 < len`)! *)
                                             apply bool_decide_eq_false_1 in Hfk1_lt.
                                             destruct Hfk1_c as [[-> _] | Hfk1_rng]; [lia|].
                                             iApply (Hafter_scans fk1 k1_fin _ eq_refl);
                                               [unfold int_bound, MAX_KERNEL_VARS in *; lia | right; exact Hfk1_rng | iFrame]. }
                                         rewrite Hss_sp2 in Hafter_k1; cbn [tail] in Hafter_k1.
                                         (* Run Scan Loop 1 (`sp2 .. len`): *)
                                         iApply (wp_block_while_fuel tu _ _ _ _ _ I_k1 (Z.to_nat (len - sp2))
                                                   with "[Hk Hfk Hsp Hv0 Hl1 Hl0 Hoff1 Hlen Hoff Hbval Hgarb Hcid Hblit Hnwid Hgd Hwid Hfs Hfl Htl Hpidx Hm1 Hst Hcore Hheur Hdb Hwatch Hocc Hext HQ]").
                                         + unfold I_k1.
                                           iDestruct 1 as (k fk (Hk_b1 & Hk1_0 & _ & Hfk1_c)) "(Hk & Hfk & Hsp & Hv0 & Hl1 & Hl0 & Hoff1 & Hlen & Hrest)".
                                           pose proof (Hk1_0 eq_refl) as Hk_len. subst k.
                                           iStep (wp_cmp_locals tu _ Blt "k"%pstring "len"%pstring k_p len_p 1 1 len len false)
                                             with "Hk Hlen";
                                             [reflexivity | reflexivity |
                                              unfold int_bound, MAX_KERNEL_VARS in *; lia |
                                              unfold int_bound, MAX_KERNEL_VARS in *; lia |
                                              unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
                                           iIntros (ft_k1 Hft_k1) "[Hk Hlen]". iSplitR; [done|].
                                           iApply (Hafter_k1 len fk _ eq_refl); [lia | | iFrame].
                                           destruct Hfk1_c as [Hok | [Hfk_b _]]; [left; exact Hok | right; exact Hfk_b].
                                         + intros rk1'. unfold I_k1.
                                           iDestruct 1 as (k fk (Hk_b1 & _ & Hk1_rem & Hfk1_c))
                                             "(Hk & Hfk & Hsp & Hv0 & Hl1 & Hl0 & Hoff1 & Hlen & Hoff & Hbval & Hgarb & Hcid & Hblit & Hnwid & Hgd & Hwid & Hfs & Hfl & Htl & Hpidx & Hm1 & Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext & HQ)".
                                           iStep (wp_cmp_locals tu _ Blt "k"%pstring "len"%pstring k_p len_p 1 1 k len (bool_decide (k < len)))
                                             with "Hk Hlen";
                                             [reflexivity | reflexivity |
                                              unfold int_bound, MAX_KERNEL_VARS in *; lia |
                                              unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
                                           iIntros (ft_k1 Hft_k1) "[Hk Hlen]".
                                           destruct (bool_decide (k < len)) eqn:Hk_lt_len.
                                           * apply bool_decide_eq_true_1 in Hk_lt_len.
                                             destruct Hfk1_c as [[-> Hall_hi] | [_ Hkeq]]; [|lia].
                                             iExists true. iSplitR; [done|].
                                             set (kp := off + k).
                                             set (lk := z_nth lits_sw kp 0).
                                             assert (Hlk_kp : lits_sw !! Z.to_nat kp = Some lk) by (apply lookup_lt_z_nth; unfold kp; lia).
                                             assert (Hv_lk : CdclModel.valid_lit_n N lk).
                                             { rewrite List.Forall_forall in Hcl_v_sw;
                                               exact (proj1 (Hcl_v_sw lk (lookup_in_z_slice lits_sw off len k lk Hoff_sw ltac:(lia) Hlk_kp))). }
                                             set (vk := assign_of_core c_cur lk).
                                             pose proof (proj1 (cwf_vals_sym _ _ Hcwf_w lk ltac:(rewrite Hkm; exact Hv_lk))) as Hvk_tri; fold vk in Hvk_tri.
                                             unfold dbR, int_arrR.
                                             iDestruct "Hdb" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
                                             iStep (wp_decl_int_op_vars tu _ "kp"%pstring "off"%pstring "k"%pstring Badd _ _
                                                       off_p k_p 1 1 off k kp) with "Hoff Hk";
                                               [discriminate | discriminate | reflexivity | reflexivity |
                                                unfold int_bound, MAX_ARENA_CAP in *; lia |
                                                unfold int_bound, MAX_KERNEL_VARS in *; lia |
                                                unfold kp, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
                                             iIntros (kp_p) "Hoff Hk Hkp".
                                             iStep (wp_decl_int_arr tu _ "lk"%pstring kernel_cls "db_lits"%pstring "kp"%pstring false)
                                               with "Hplits Hllits Hkp Hst";
                                               [discriminate | reflexivity | reflexivity | unfold kp; lia | exact Hlk_kp |].
                                             iIntros (lk_p) "Hplits Hllits Hkp Hst Hlk".
                                             iStep (wp_decl_mcall1_local _ "vk"%pstring "lk"%pstring fn_val m_val _ _
                                                       this lk_p 1 1 lk vk
                                                       (coreR this 1 c_cur)
                                                       (this |-> structR kernel_cls 1$m ** coreR this 1 c_cur))
                                               with "Hst Hlk Hcore";
                                               [discriminate | reflexivity | reflexivity | exact m_val_in_tu | reflexivity | done | |].
                                             -- intros p1 Qm. iIntros "(Hst & Hp1 & Hcore & HQm)".
                                                iApply (wp_m_val this p1 1 1 1 NC_cur lk c_cur with "[$Hst $Hcore $Hp1 HQm]");
                                                  [exact Hcwf_w | rewrite Hkm; exact Hv_lk |].
                                                iIntros (rp) "Hst Hcore Hp1 Hrp". iApply ("HQm" with "Hp1 [$Hst $Hcore] Hrp").
                                             -- iIntros (vk_p) "[Hst Hcore] Hlk Hvk".
                                                iStep (wp_block_if_seq_r tu _ _ _ _ _ _ (bool_decide (vk >= 0))
                                                          (vk_p |-> primR Tint 1$m (Vint vk))) with "Hvk";
                                                  [intros ?; apply wp_cmp_local_const;
                                                     [reflexivity | destruct Hvk_tri as [-> | [-> | ->]]; unfold int_bound; lia | exact int_bound_0 | reflexivity] |].
                                                iSplit; iIntros (Hvk_ge) "Hvk".
                                                ++ iStep (wp_stmt_set_local_var tu _ "found_k"%pstring "k"%pstring _ _ fk_p k_p 1 (-1) k)
                                                     with "Hfk Hk";
                                                     [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
                                                   iIntros "Hfk Hk".
                                                   iStep (wp_stmt_set_local_var tu _ "k"%pstring "len"%pstring [] _ k_p len_p 1 k len)
                                                     with "Hk Hlen";
                                                     [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
                                                   iIntros "Hk Hlen". iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                                                   iApply (Kdel_int_elim vk_p vk); [done|]. iFrame "Hvk".
                                                   iApply (Kdel_int_elim lk_p lk); [done|]. iFrame "Hlk".
                                                   iApply (Kdel_int_elim kp_p kp); [done|]. iFrame "Hkp".
                                                   iApply Kloop_elim_normal. iNext.
                                                   unfold I_k1, dbR, int_arrR. iExists len, k. iFrame. iPureIntro.
                                                   split; [lia | split; [intros _; reflexivity | split; [lia | right; lia]]].
                                                ++ apply bool_decide_eq_false_1 in Hvk_ge.
                                                   assert (Hvk_m1 : assign_of_core c_cur lk = -1)
                                                     by (unfold vk in Hvk_ge; destruct Hvk_tri as [He | [He | He]]; lia).
                                                   iStep (wp_stmt_op_local_const tu _ "k"%pstring Badd [] _ k_p k 1 (k + 1)) with "Hk";
                                                     [exact cadical_tu_cpp17 | reflexivity |
                                                      unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
                                                      unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
                                                   iIntros "Hk". iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                                                   iApply (Kdel_int_elim vk_p vk); [done|]. iFrame "Hvk".
                                                   iApply (Kdel_int_elim lk_p lk); [done|]. iFrame "Hlk".
                                                   iApply (Kdel_int_elim kp_p kp); [done|]. iFrame "Hkp".
                                                   iApply Kloop_elim_normal. iNext.
                                                   unfold I_k1, dbR, int_arrR. iExists (k + 1), (-1). iFrame. iPureIntro.
                                                   split; [lia | split; [intros Heq_z0; lia | split; [lia | left; split; [reflexivity|]]]].
                                                   intros j Hj; destruct (Z.eq_dec j k) as [-> | Hne];
                                                     [exact Hvk_m1 | exact (Hall_hi j ltac:(lia))].
                                           * apply bool_decide_eq_false_1 in Hk_lt_len.
                                             assert (Hk_eq_len : k = len) by lia. subst k.
                                             iExists false. iSplitR; [done|].
                                             iApply (Hafter_k1 len fk _ eq_refl); [lia | | iFrame].
                                             destruct Hfk1_c as [Hok | [Hfk_b _]]; [left; exact Hok | right; exact Hfk_b].
                                         + unfold I_k1. iExists sp2, (-1). iFrame. iPureIntro.
                                           split; [lia | split; [intros Heq0; lia | split; [lia | left; split; [reflexivity | intros j Hj; lia]]]]. }
                                       (* Cleanly step `if (start_pos < 2)` then `if (start_pos > len)`: *)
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
                                            [intros ?; apply wp_cmp_locals;
                                               [reflexivity | reflexivity | exact int_bound_2 |
                                                unfold int_bound, MAX_KERNEL_VARS in *; lia |
                                                unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia]] |].
                                          iSplit; [iIntros (Hbad); discriminate | iIntros (_) "[Hsp Hlen]"].
                                          iEval (rewrite -Heq_sp2) in "Hsp".
                                          iApply (Hafter_sp2 _ _ _ eq_refl).
                                          unfold dbR, int_arrR; iFrame.
                                       -- apply bool_decide_eq_false_1 in Hsp0_lt.
                                          assert (Heq_sp1 : sp1 = sp0) by (unfold sp1; replace (sp0 <? 2) with false by lia; reflexivity).
                                          iEval (rewrite -Heq_sp1) in "Hsp".
                                          iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (sp1 > len))
                                                    (sp_p |-> primR Tint 1$m (Vint sp1) ** len_p |-> primR Tint 1$m (Vint len)))
                                            with "Hsp Hlen";
                                            [intros ?; apply wp_cmp_locals;
                                               [reflexivity | reflexivity | exact (proj2 Hsp1_b) |
                                                unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity] |].
                                          iSplit; iIntros (Hsp1_gt) "[Hsp Hlen]".
                                          ++ apply bool_decide_eq_true_1 in Hsp1_gt.
                                             assert (Heq_sp2 : sp2 = 2) by (unfold sp2; replace (len <? sp1) with true by lia; reflexivity).
                                             iStep (wp_stmt_set_local_const tu _ "start_pos"%pstring [] _ sp_p sp1 2) with "Hsp";
                                               [exact cadical_tu_cpp17 | reflexivity | exact int_bound_2 |].
                                             iIntros "Hsp". iEval (rewrite -Heq_sp2) in "Hsp".
                                             iApply wp_block_nil. iApply Kseq_elim_normal.
                                             iApply (Hafter_sp2 _ _ _ eq_refl).
                                             unfold dbR, int_arrR; iFrame.
                                          ++ apply bool_decide_eq_false_1 in Hsp1_gt.
                                             assert (Heq_sp2 : sp2 = sp1) by (unfold sp2; replace (len <? sp1) with false by lia; reflexivity).
                                             iEval (rewrite -Heq_sp2) in "Hsp".
                                             iApply (Hafter_sp2 _ _ _ eq_refl).
                                             unfold dbR, int_arrR; iFrame. }
                               (* Step `if (l0 == false_lit)` into `Hafter_sw0`: *)
                               iStep (wp_block_if_then_r tu _ _ _ _ _ do_sw
                                         (l0_p |-> primR Tint 1$m (Vint l0_init) ** fl_p |-> primR Tint 1$m (Vint flit)))
                                 with "Hl0 Hfl";
                                 [intros ?; apply wp_cmp_locals;
                                    [reflexivity | reflexivity |
                                     unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia |
                                     unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia | reflexivity] |].
                               iSplit; iIntros (Hsw_cond) "[Hl0 Hfl]".
                               ---- (* `l0_init = flit`: perform 4-statement swap! *)
                                  assert (Hlk_o1_post : (<[Z.to_nat off := l1_init]> db_cur.(l_db_lits)) !! Z.to_nat off1 = Some l1_init)
                                    by (rewrite list_lookup_insert_ne; [exact Hlk_l1i | unfold off1; lia]).
                                  iStep (wp_stmt_set_arr_vars tu _ kernel_cls "db_lits"%pstring "off"%pstring "l1"%pstring)
                                    with "Hplits Hllits Hst Hoff Hl1";
                                    [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_l0i |].
                                  iIntros "Hplits Hllits Hst Hoff Hl1".
                                  iStep (wp_stmt_set_arr_vars tu _ kernel_cls "db_lits"%pstring "off1"%pstring "l0"%pstring)
                                    with "Hplits Hllits Hst Hoff1 Hl0";
                                    [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | unfold off1; lia | exact Hlk_o1_post |].
                                  iIntros "Hplits Hllits Hst Hoff1 Hl0".
                                  iStep (wp_stmt_set_local_var tu _ "l0"%pstring "l1"%pstring _ _ l0_p l1_p 1 l0_init l1_init)
                                    with "Hl0 Hl1";
                                    [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
                                  iIntros "Hl0 Hl1".
                                  iStep (wp_stmt_set_local_var tu _ "l1"%pstring "false_lit"%pstring [] _ l1_p fl_p 1 l1_init flit)
                                    with "Hl1 Hfl";
                                    [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
                                  iIntros "Hl1 Hfl".
                                  iApply wp_block_nil. iApply Kseq_elim_normal.
                                  unfold l0, l1, lits_sw in Hafter_sw0; rewrite Hsw_cond in Hafter_sw0.
                                  iApply (Hafter_sw0 _ _ _ _ _ _ eq_refl).
                                  unfold dbR, db_sw, lits_sw, watchR, int_arrR; rewrite Hsw_cond; simpl; iFrame.
                               ---- (* `l0_init <> flit`: no swap! *)
                                  unfold l0, l1, lits_sw in Hafter_sw0; rewrite Hsw_cond in Hafter_sw0.
                                  iApply (Hafter_sw0 _ _ _ _ _ _ eq_refl).
                                  unfold dbR, db_sw, lits_sw, watchR, int_arrR; rewrite Hsw_cond; simpl; iFrame.
             ++ (* `wid < 0`: exit inner watch loop! *)
                iExists false. iSplitR; [done|].
                iApply (Hexit_w kd_w wid guard Hkw Hkm Hku Hkl Hkts Hkp Hke Hkel Hkh Hko Hkext Hknd HkeqF Hkfu).
                iFrame.
          -- (* Establish `I_w`: *)
             unfold I_w.
             set (kd_init_w :=
               {| kd_core  := core_inc_propagated kd1.(kd_core);
                  kd_heur  := kd1.(kd_heur);
                  kd_db    := kd1.(kd_db);
                  kd_watch := watch_set_head kd1.(kd_watch) false_s (-1);
                  kd_occ   := kd1.(kd_occ);
                  kd_ext   := kd1.(kd_ext) |}).
             pose proof (kernel_watch_update_preserves_inv F_orig
                           {| kd_core := core_inc_propagated kd1.(kd_core); kd_heur := kd1.(kd_heur);
                              kd_db := kd1.(kd_db); kd_watch := kd1.(kd_watch);
                              kd_occ := kd1.(kd_occ); kd_ext := kd1.(kd_ext) |}
                           (watch_set_head kd1.(kd_watch) false_s (-1))
                           Hinv_inc ltac:(simpl; rewrite Hmv1; exact Hwwf_clr)) as Hinv_init_w.
             iExists kd_init_w, wid0, NW.
             unfold kernel_rawR, kd_init_w, coreR, core_inc_propagated, watchR, watch_set_head, int_arrR; simpl.
             iFrame. iPureIntro; simpl.
             split; [exact Hinv_init_w | split; [exact Hmv1 | split; [exact Hnu1 | split; [exact Hlv1 |
               split; [exact Htsz1 | split; [reflexivity | split; [exact Helim1 | split; [exact Hel_eq1 |
               split; [exact Ha_flit1 | split; [exact Hh1 | split; [exact Ho1 | split; [exact He1 |
               split; [reflexivity | split; [reflexivity |
               split; [rewrite Hnd_inc; exact Hnd1 |
               split; [unfold F_irred_of in HF_inc |- *; simpl in HF_inc |- *; rewrite HF_inc; exact HeqF1 |
               split; [unfold kernel_solver_fuel in Hfu_inc |- *; simpl in Hfu_inc |- *; rewrite Hfu_inc; exact Hfu1 |
               split; [exact Hwid0_b | split; [lia | split; [intros ?; lia | left; lia]]]]]]]]]]]]]]]]]]]].
      + (* `propagated >= trail_sz`: early exit `return -1;`! *)
        apply bool_decide_eq_false_1 in Hlt_pt.
        assert (Heq_pt : p_idx = tsz1) by (unfold p_idx, tsz1 in *; lia).
        iExists false. iSplitR; [done|].
        iApply wp_block_return_neg_const_r; [reflexivity | exact int_bound_1 | unfold int_bound; lia |].
        iIntros (rp) "Hrp".
        iApply (Kdel_int_elim m1_p (-1)); [done|]. iFrame "Hm1".
        iApply Kmeth_val_ret.
        iApply ("HQ" $! rp (-1) kd1 with "[%] [Hst Hm Hu Hl Hts Hp He Hpv Hpl Hpt Hpr Hpp Hpe Hptr Hpc Hvals Hvlevel Hvtrail Hvreason Hvphase Hvelim Htrail Hctrl Hheur Hdb Hwatch Hocc Hext] Hrp").
        * refine (conj Hmv1 (conj Hnu1 (conj Hlv1 (conj Htsz1 (conj Helim1 (conj Hel_eq1
                  (conj Hh1 (conj Ho1 (conj He1 (conj Hnd1 (conj HeqF1 (conj Hfu1 (or_introl (conj eq_refl Heq_pt)))))))))))))).
        * unfold kernel_stateR, kernel_rawR, coreR; iFrame; iPureIntro; exact Hinv1.
    - (* Establish `I_out`: *)
      unfold I_out. iExists kd0. iFrame. iPureIntro.
      split; [exact Hinv0 | split; [reflexivity | split; [exact Hnu0 | split; [reflexivity |
        split; [lia | split; [reflexivity | split; [intros; reflexivity |
        split; [reflexivity | split; [reflexivity | split; [reflexivity |
        split; [reflexivity | split; [apply InprocessingModel.equiv_cnf_refl |
        split; [lia | lia]]]]]]]]]]]]].
  Qed.

  (* ======================================================================== *)
  (** *** 3g. Pure Helpers & `CdclKernel::analyze(int)`                       *)
  (* ======================================================================== *)

  Lemma list_filter_length_le {A : Type} (p : A -> bool) (xs : list A) :
    (length (List.filter p xs) <= length xs)%nat.
  Proof.
    induction xs as [|x xs' IH]; cbn [List.filter length]; [lia|].
    destruct (p x); cbn [length]; lia.
  Qed.

  Lemma NoDup_app_iff_In {A : Type} (l1 l2 : list A) :
    NoDup (l1 ++ l2) <->
    NoDup l1 /\ (forall x : A, In x l1 -> ~ In x l2) /\ NoDup l2.
  Proof.
    induction l1 as [|a l1' IH]; cbn [app].
    - split.
      + intros H; split; [constructor | refine (conj (fun _ Hx => False_ind _ Hx) H)].
      + intros (_ & _ & H); exact H.
    - split.
      + intros Hnd; inversion Hnd as [|? ? Hnin Hnd']; subst.
        apply IH in Hnd' as (H1 & Hdisj & H2).
        split; [constructor; [intros Hx; apply Hnin, in_or_app; left; exact Hx | exact H1] |
                split; [|exact H2]].
        intros x [<- | Hx] Hy;
          [apply Hnin, in_or_app; right; exact Hy | exact (Hdisj x Hx Hy)].
      + intros (H1 & Hdisj & H2); inversion H1 as [|? ? Hnin1 H1']; subst.
        constructor.
        * intros Hin; apply in_app_or in Hin as [Hin | Hin];
            [exact (Hnin1 Hin) | exact (Hdisj a (or_introl eq_refl) Hin)].
        * apply IH; split; [exact H1' | split;
            [intros x Hx; exact (Hdisj x (or_intror Hx)) | exact H2]].
  Qed.

  Lemma drop_lookup_cons {A : Type} (xs : list A) (i : nat) (x : A) :
    xs !! i = Some x -> drop i xs = x :: drop (S i) xs.
  Proof.
    revert i. induction xs as [|a xs' IH]; intros [|i] Hlk; simpl in *;
      [inversion Hlk; reflexivity | discriminate | inversion Hlk; reflexivity | exact (IH i Hlk)].
  Qed.

  Lemma z_slice_cons (xs : list Z) (off len : Z) :
    0 <= off -> 1 <= len ->
    off + len <= Z.of_nat (length xs) ->
    z_slice xs off len = z_nth xs off 0 :: z_slice xs (off + 1) (len - 1).
  Proof.
    intros Hoff Hlen Hend.
    unfold z_slice.
    assert (Hlk : xs !! Z.to_nat off = Some (z_nth xs off 0))
      by (apply lookup_lt_z_nth; lia).
    rewrite (drop_lookup_cons xs (Z.to_nat off) (z_nth xs off 0) Hlk).
    replace (Z.to_nat len) with (S (Z.to_nat (len - 1))) by lia.
    replace (S (Z.to_nat off)) with (Z.to_nat (off + 1)) by lia.
    reflexivity.
  Qed.

  Lemma take_learnt_buf_cons (lb : list Z) (len : Z) :
    1 <= len <= Z.of_nat (length lb) ->
    take (Z.to_nat len) lb = z_nth lb 0 0 :: z_slice lb 1 (len - 1).
  Proof.
    intros Hb.
    change (take (Z.to_nat len) lb) with (z_slice lb 0 len).
    exact (z_slice_cons lb 0 len ltac:(lia) (proj1 Hb) ltac:(lia)).
  Qed.

  Lemma hwf_ib_vseen (N : Z) (h : HeurData) :
    HeurWF N h -> List.Forall int_bound h.(l_vseen).
  Proof.
    intros Hhwf.
    eapply List.Forall_impl; [|exact (hwf_vseen_zero _ _ Hhwf)].
    intros x <-; exact int_bound_0.
  Qed.

  Lemma cwf_assigned_vlevel_le (num_clauses : Z) (c : CoreData) (q : Z) :
    CoreWF num_clauses c ->
    CdclModel.valid_lit_n c.(kc_max_var) q ->
    assign_of_core c q <> 0 ->
    0 <= vtrail_of_core c (SatModel.lit_var q) < c.(kc_trail_sz) /\
    0 <= vlevel_of_core c (SatModel.lit_var q) <= c.(kc_level).
  Proof.
    intros Hcwf Hvq Haq.
    pose proof (CdclModel.valid_lit_n_var _ _ Hvq) as Hqv_b.
    assert (Ha_v : assign_of_core c (SatModel.lit_var q) <> 0).
    { destruct (cwf_vals_sym _ _ Hcwf q Hvq) as [_ Hsy].
      unfold SatModel.lit_var; destruct Hvq as [Hnz _].
      destruct (Z_lt_ge_dec 0 q);
        [replace (Z.abs q) with q by lia; exact Haq |
         replace (Z.abs q) with (-q) by lia; lia]. }
    destruct (cwf_assigned_on_trail _ _ Hcwf _ Hqv_b Ha_v) as [_ [Hvt Htr]].
    destruct (cwf_trail_entries _ _ Hcwf _ Hvt) as [lq [Hlq [_ [_ [_ [_ Hlvl]]]]]].
    rewrite Htr in Hlq; inversion Hlq; subst lq.
    assert (Hvar_eq : SatModel.lit_var (if assign_of_core c (SatModel.lit_var q) =? 1
                                        then SatModel.lit_var q else - SatModel.lit_var q) =
                      SatModel.lit_var q)
      by (destruct (assign_of_core c (SatModel.lit_var q) =? 1); unfold SatModel.lit_var; lia).
    rewrite Hvar_eq in Hlvl.
    refine (conj Hvt Hlvl).
  Qed.

  Definition falsified_lit_of (c : CoreData) (v : Z) : Z :=
    if Z.eqb (assign_of_core c v) 1 then -v else v.

  Definition seen_at_lvl (c : CoreData) (vseen : list Z) : list nat :=
    List.filter (fun vn =>
      negb (Z.eqb (z_nth vseen (Z.of_nat vn) 0) 0) &&
      Z.eqb (vlevel_of_core c (Z.of_nat vn)) c.(kc_level))
      (seq 1 (Z.to_nat c.(kc_max_var))).

  Definition active_seen_neg_lits (c : CoreData) (vseen : list Z) : SatModel.clause :=
    List.map (fun vn => falsified_lit_of c (Z.of_nat vn)) (seen_at_lvl c vseen).

  Lemma falsified_lit_of_eq (num_clauses : Z) (c : CoreData) (qlit : Z) :
    CoreWF num_clauses c ->
    CdclModel.valid_lit_n c.(kc_max_var) qlit ->
    assign_of_core c qlit = -1 ->
    falsified_lit_of c (SatModel.lit_var qlit) = qlit.
  Proof.
    intros Hcwf Hvq Haq.
    unfold falsified_lit_of, SatModel.lit_var.
    destruct Hvq as [Hnz Hbnd].
    destruct (Z_lt_ge_dec 0 qlit) as [Hpos | Hneg].
    - replace (Z.abs qlit) with qlit by lia.
      rewrite Haq /=. reflexivity.
    - replace (Z.abs qlit) with (-qlit) by lia.
      destruct (cwf_vals_sym _ _ Hcwf qlit (conj Hnz Hbnd)) as [_ Hsy].
      rewrite Hsy Haq /=. lia.
  Qed.

  Lemma falsified_lit_of_true (num_clauses : Z) (c : CoreData) (plit : Z) :
    CoreWF num_clauses c ->
    CdclModel.valid_lit_n c.(kc_max_var) plit ->
    assign_of_core c plit = 1 ->
    falsified_lit_of c (SatModel.lit_var plit) = -plit.
  Proof.
    intros Hcwf Hvp Hap.
    pose proof (CdclModel.valid_lit_n_neg _ plit Hvp) as Hvnp.
    destruct (cwf_vals_sym _ _ Hcwf plit Hvp) as [_ Hsy].
    assert (Hanp : assign_of_core c (-plit) = -1) by lia.
    replace (SatModel.lit_var plit) with (SatModel.lit_var (-plit))
      by (unfold SatModel.lit_var; lia).
    exact (falsified_lit_of_eq num_clauses c (-plit) Hcwf Hvnp Hanp).
  Qed.

  Lemma seen_at_lvl_all_zero (c : CoreData) (vseen : list Z) :
    List.Forall (eq 0) vseen ->
    seen_at_lvl c vseen = [] /\ active_seen_neg_lits c vseen = [].
  Proof.
    intros Hz.
    assert (Hs : seen_at_lvl c vseen = []).
    { unfold seen_at_lvl.
      induction (seq 1 (Z.to_nat (kc_max_var c))) as [|vn rest IH]; [reflexivity|].
      cbn [List.filter].
      assert (Hzn : z_nth vseen (Z.of_nat vn) 0 = 0).
      { unfold z_nth. replace (Z.to_nat (Z.of_nat vn)) with vn by lia.
        destruct (vseen !! vn) as [x|] eqn:Hlk; [|reflexivity].
        rewrite List.Forall_forall in Hz.
        symmetry; apply (Hz x), In_iff_lookup; exists vn; exact Hlk. }
      rewrite Hzn /=; exact IH. }
    unfold active_seen_neg_lits; rewrite Hs; refine (conj eq_refl eq_refl).
  Qed.

  Lemma seen_at_lvl_set_low (c : CoreData) (vseen : list Z) (qv val : Z) :
    Z.of_nat (length vseen) = c.(kc_max_var) + 1 ->
    1 <= qv <= c.(kc_max_var) ->
    vlevel_of_core c qv <> c.(kc_level) ->
    seen_at_lvl c (<[Z.to_nat qv := val]> vseen) = seen_at_lvl c vseen /\
    active_seen_neg_lits c (<[Z.to_nat qv := val]> vseen) = active_seen_neg_lits c vseen.
  Proof.
    intros Hlen Hqv Hne.
    assert (Hs : seen_at_lvl c (<[Z.to_nat qv := val]> vseen) = seen_at_lvl c vseen).
    { unfold seen_at_lvl. apply filter_ext_in; intros vn Hvn; apply in_seq in Hvn.
      destruct (Z.eq_dec (Z.of_nat vn) qv) as [Heq | Hneq].
      - rewrite Heq. replace (vlevel_of_core c qv =? kc_level c) with false
          by (symmetry; apply Z.eqb_neq; exact Hne).
        rewrite !Bool.andb_false_r; reflexivity.
      - rewrite z_nth_insert_ne; [reflexivity | lia..]. }
    unfold active_seen_neg_lits; rewrite Hs; refine (conj eq_refl eq_refl).
  Qed.

  Lemma filter_count_split_1 {A : Type} (p1 p2 : A -> bool) (x0 : A) (xs : list A) :
    NoDup xs ->
    In x0 xs ->
    p1 x0 = false ->
    p2 x0 = true ->
    (forall x, In x xs -> x <> x0 -> p2 x = p1 x) ->
    length (List.filter p2 xs) = S (length (List.filter p1 xs)) /\
    (forall y, In y (List.filter p1 xs) -> In y (List.filter p2 xs)) /\
    In x0 (List.filter p2 xs).
  Proof.
    intros Hnd Hin Hp1 Hp2 Hext.
    split; [|split].
    - induction xs as [|a xs' IH]; [inversion Hin|].
      inversion Hnd as [|? ? Ha_nin Hnd']; subst; cbn [List.filter].
      destruct Hin as [-> | Hin'].
      + rewrite Hp2 Hp1 /=. f_equal.
        apply f_equal, filter_ext_in; intros x Hx.
        apply Hext; [right; exact Hx | intros ->; contradiction].
      + assert (Hne : a <> x0) by (intros ->; contradiction).
        rewrite (Hext a (or_introl eq_refl) Hne).
        destruct (p1 a); simpl; [f_equal |];
          (apply IH; [exact Hnd' | exact Hin' |
                      intros x Hx Hxne; apply Hext; [right; exact Hx | exact Hxne]]).
    - intros y Hy; apply filter_In in Hy as [Hy_in Hy_p1].
      apply filter_In; split; [exact Hy_in|].
      assert (Hy_ne : y <> x0) by (intros ->; congruence).
      rewrite (Hext y Hy_in Hy_ne); exact Hy_p1.
    - apply filter_In; refine (conj Hin Hp2).
  Qed.

  Lemma seen_at_lvl_set_1_same (c : CoreData) (vseen : list Z) (qv : Z) :
    Z.of_nat (length vseen) = c.(kc_max_var) + 1 ->
    1 <= qv <= c.(kc_max_var) ->
    z_nth vseen qv 0 = 0 ->
    vlevel_of_core c qv = c.(kc_level) ->
    let vseen' := <[Z.to_nat qv := 1]> vseen in
    length (seen_at_lvl c vseen') = S (length (seen_at_lvl c vseen)) /\
    (forall l, In l (active_seen_neg_lits c vseen) -> In l (active_seen_neg_lits c vseen')) /\
    In (falsified_lit_of c qv) (active_seen_neg_lits c vseen').
  Proof.
    intros Hlen Hqv Hz0 Hlvl vseen'.
    unfold seen_at_lvl, active_seen_neg_lits.
    set (qvn := Z.to_nat qv).
    assert (Hqvn_in : In qvn (seq 1 (Z.to_nat (kc_max_var c))))
      by (apply in_seq; unfold qvn; lia).
    assert (Hqvn_id : Z.of_nat qvn = qv) by (unfold qvn; lia).
    destruct (filter_count_split_1
                (fun vn => negb (z_nth vseen (Z.of_nat vn) 0 =? 0) && (vlevel_of_core c (Z.of_nat vn) =? kc_level c))
                (fun vn => negb (z_nth vseen' (Z.of_nat vn) 0 =? 0) && (vlevel_of_core c (Z.of_nat vn) =? kc_level c))
                qvn (seq 1 (Z.to_nat (kc_max_var c))))
      as [Hcnt [Hsub Hin_q]].
    - apply seq_NoDup.
    - exact Hqvn_in.
    - rewrite Hqvn_id Hz0 /=; reflexivity.
    - unfold vseen'; rewrite Hqvn_id z_nth_insert_eq; [|lia].
      rewrite Hlvl Z.eqb_refl /=; reflexivity.
    - intros vn Hvn Hne. apply in_seq in Hvn.
      unfold vseen'; rewrite z_nth_insert_ne; [reflexivity | unfold qvn in Hne; lia..].
    - split; [exact Hcnt | split].
      + intros l Hl; apply in_map_iff in Hl as [vn [<- Hvn]].
        apply in_map_iff; exists vn; refine (conj eq_refl (Hsub vn Hvn)).
      + rewrite -Hqvn_id; apply (in_map (fun vn : nat => falsified_lit_of c (Z.of_nat vn))), Hin_q.
  Qed.

  Lemma seen_at_lvl_clear_same (c : CoreData) (vseen : list Z) (pv : Z) :
    Z.of_nat (length vseen) = c.(kc_max_var) + 1 ->
    1 <= pv <= c.(kc_max_var) ->
    z_nth vseen pv 0 <> 0 ->
    vlevel_of_core c pv = c.(kc_level) ->
    let vseen' := <[Z.to_nat pv := 0]> vseen in
    length (seen_at_lvl c vseen) = S (length (seen_at_lvl c vseen')) /\
    (forall l, In l (active_seen_neg_lits c vseen) ->
       l = falsified_lit_of c pv \/ In l (active_seen_neg_lits c vseen')).
  Proof.
    intros Hlen Hpv Hnz Hlvl vseen'.
    unfold seen_at_lvl, active_seen_neg_lits.
    set (pvn := Z.to_nat pv).
    assert (Hpvn_in : In pvn (seq 1 (Z.to_nat (kc_max_var c)))) by (apply in_seq; unfold pvn; lia).
    assert (Hpvn_id : Z.of_nat pvn = pv) by (unfold pvn; lia).
    destruct (filter_count_split_1
                (fun vn => negb (z_nth vseen' (Z.of_nat vn) 0 =? 0) && (vlevel_of_core c (Z.of_nat vn) =? kc_level c))
                (fun vn => negb (z_nth vseen (Z.of_nat vn) 0 =? 0) && (vlevel_of_core c (Z.of_nat vn) =? kc_level c))
                pvn (seq 1 (Z.to_nat (kc_max_var c))))
      as [Hcnt _].
    - apply seq_NoDup.
    - exact Hpvn_in.
    - unfold vseen'; rewrite Hpvn_id z_nth_insert_eq; [reflexivity | lia].
    - rewrite Hpvn_id Hlvl Z.eqb_refl.
      destruct (Z.eqb_spec (z_nth vseen pv 0) 0); [congruence | reflexivity].
    - intros vn Hvn Hne. apply in_seq in Hvn.
      unfold vseen'; rewrite z_nth_insert_ne; [reflexivity | unfold pvn in Hne; lia..].
    - split; [exact Hcnt|].
      intros l Hl; apply in_map_iff in Hl as [vn [<- Hvn]].
      apply filter_In in Hvn as [Hvn_seq Hvn_b].
      destruct (Nat.eq_dec vn pvn) as [-> | Hne].
      + left; rewrite Hpvn_id; reflexivity.
      + right; apply in_map_iff; exists vn; split; [reflexivity|].
        apply filter_In; split; [exact Hvn_seq|].
        apply in_seq in Hvn_seq.
        unfold vseen'; rewrite z_nth_insert_ne; [exact Hvn_b | unfold pvn in Hne; lia..].
  Qed.

  Lemma seen_at_lvl_trail_max_exists (num_clauses : Z) (c : CoreData) (vseen : list Z) (t_idx : Z) :
    CoreWF num_clauses c ->
    t_idx <= c.(kc_trail_sz) ->
    (1 <= length (seen_at_lvl c vseen))%nat ->
    (forall v : Z, 1 <= v <= c.(kc_max_var) ->
       z_nth vseen v 0 <> 0 ->
       vlevel_of_core c v = c.(kc_level) ->
       assign_of_core c v <> 0 /\ vtrail_of_core c v < t_idx) ->
    exists p_idx : Z,
      0 <= p_idx < t_idx /\
      (let plit := z_nth c.(l_trail) p_idx 0 in
       let pv   := SatModel.lit_var plit in
       z_nth vseen pv 0 <> 0 /\
       vlevel_of_core c pv = c.(kc_level) /\
       (forall j : Z, p_idx < j < t_idx ->
          let cv := SatModel.lit_var (z_nth c.(l_trail) j 0) in
          z_nth vseen cv 0 = 0 \/ vlevel_of_core c cv <> c.(kc_level)) /\
       (forall v : Z, 1 <= v <= c.(kc_max_var) -> v <> pv ->
          z_nth vseen v 0 <> 0 ->
          vlevel_of_core c v = c.(kc_level) ->
          vtrail_of_core c v < p_idx)).
  Proof.
    intros Hcwf Ht_le Hne_len Hseen_tr.
    assert (HBound : 0 <= t_idx).
    { destruct (seen_at_lvl c vseen) as [|vn0 rest] eqn:Hs; [simpl in Hne_len; lia|].
      assert (Hin0 : In vn0 (seen_at_lvl c vseen)) by (rewrite Hs; left; reflexivity).
      apply filter_In in Hin0 as [Hseq0 Hb0]; apply in_seq in Hseq0.
      apply andb_true_iff in Hb0 as [Hnz0 Hlvl0].
      apply negb_true_iff, Z.eqb_neq in Hnz0; apply Z.eqb_eq in Hlvl0.
      destruct (Hseen_tr (Z.of_nat vn0) ltac:(lia) Hnz0 Hlvl0) as [Ha0 Hvt0].
      destruct (cwf_assigned_on_trail _ _ Hcwf (Z.of_nat vn0) ltac:(lia) Ha0) as [_ [Hvtr0 _]].
      lia. }
    remember (Z.to_nat t_idx) as n eqn:Hn.
    revert t_idx HBound Ht_le Hseen_tr Hn.
    induction n as [|n' IH]; intros t_idx HBound Ht_le Hseen_tr Hn.
    - exfalso.
      assert (Ht0 : t_idx = 0) by lia.
      destruct (seen_at_lvl c vseen) as [|vn0 rest] eqn:Hs; [simpl in Hne_len; lia|].
      assert (Hin0 : In vn0 (seen_at_lvl c vseen)) by (rewrite Hs; left; reflexivity).
      apply filter_In in Hin0 as [Hseq0 Hb0]; apply in_seq in Hseq0.
      apply andb_true_iff in Hb0 as [Hnz0 Hlvl0].
      apply negb_true_iff, Z.eqb_neq in Hnz0; apply Z.eqb_eq in Hlvl0.
      destruct (Hseen_tr (Z.of_nat vn0) ltac:(lia) Hnz0 Hlvl0) as [Ha0 Hvt0].
      destruct (cwf_assigned_on_trail _ _ Hcwf (Z.of_nat vn0) ltac:(lia) Ha0) as [_ [Hvtr0 _]].
      lia.
    - set (cand_idx := t_idx - 1).
      assert (Hc_rng : 0 <= cand_idx < c.(kc_trail_sz)) by (unfold cand_idx; lia).
      destruct (cwf_trail_entries _ _ Hcwf cand_idx Hc_rng)
        as [clit [Hlk_cl [Hv_cl [_ [Ha_cl [Hvt_cl _]]]]]].
      assert (Hz_cl : z_nth c.(l_trail) cand_idx 0 = clit)
        by (apply z_nth_lookup; [lia | exact Hlk_cl]).
      set (cv := SatModel.lit_var clit).
      destruct (Z.eq_dec (z_nth vseen cv 0) 0) as [Hcv0 | Hcv_nz];
        [|destruct (Z.eq_dec (vlevel_of_core c cv) c.(kc_level)) as [Hcv_lvl | Hcv_nlvl]].
      + destruct (IH cand_idx ltac:(unfold cand_idx; lia) ltac:(unfold cand_idx; lia))
          as [p_idx [Hp_rng [Hp_nz [Hp_lvl [Hp_hi Hp_lt]]]]]; [|unfold cand_idx; lia|].
        * intros v Hv Hvz Hvl.
          destruct (Hseen_tr v Hv Hvz Hvl) as [Hav Hvt].
          split; [exact Hav|].
          assert (Hne_vt : vtrail_of_core c v <> cand_idx).
          { intros Heq_vt.
            destruct (cwf_assigned_on_trail _ _ Hcwf v Hv Hav) as [_ [_ Htr_v]].
            rewrite Heq_vt in Htr_v; rewrite Htr_v in Hlk_cl; inversion Hlk_cl as [Heq_l].
            assert (Hv_eq_cv : v = cv)
              by (unfold cv; rewrite -Heq_l;
                  destruct (Z.eqb (assign_of_core c v) 1); unfold SatModel.lit_var; lia).
            congruence. }
          unfold cand_idx; lia.
        * exists p_idx; split; [unfold cand_idx in Hp_rng; lia|].
          cbv zeta in *; split; [exact Hp_nz | split; [exact Hp_lvl | split; [|exact Hp_lt]]].
          intros j Hj. destruct (Z.eq_dec j cand_idx) as [-> | Hjne];
            [rewrite Hz_cl; left; exact Hcv0 | apply Hp_hi; unfold cand_idx in *; lia].
      + exists cand_idx; split; [unfold cand_idx; lia|].
        cbv zeta; rewrite Hz_cl; fold cv.
        split; [exact Hcv_nz | split; [exact Hcv_lvl | split]].
        * intros j Hj; unfold cand_idx in Hj; lia.
        * intros v Hv Hne_cv Hvz Hvl.
          destruct (Hseen_tr v Hv Hvz Hvl) as [Hav Hvt].
          assert (Hne_vt : vtrail_of_core c v <> cand_idx).
          { intros Heq_vt.
            destruct (cwf_assigned_on_trail _ _ Hcwf v Hv Hav) as [_ [_ Htr_v]].
            rewrite Heq_vt in Htr_v; rewrite Htr_v in Hlk_cl; inversion Hlk_cl as [Heq_l].
            apply Hne_cv; unfold cv; rewrite -Heq_l.
            destruct (Z.eqb (assign_of_core c v) 1); unfold SatModel.lit_var; lia. }
          unfold cand_idx in *; lia.
      + destruct (IH cand_idx ltac:(unfold cand_idx; lia) ltac:(unfold cand_idx; lia))
          as [p_idx [Hp_rng [Hp_nz [Hp_lvl [Hp_hi Hp_lt]]]]]; [|unfold cand_idx; lia|].
        * intros v Hv Hvz Hvl.
          destruct (Hseen_tr v Hv Hvz Hvl) as [Hav Hvt].
          split; [exact Hav|].
          assert (Hne_vt : vtrail_of_core c v <> cand_idx).
          { intros Heq_vt.
            destruct (cwf_assigned_on_trail _ _ Hcwf v Hv Hav) as [_ [_ Htr_v]].
            rewrite Heq_vt in Htr_v; rewrite Htr_v in Hlk_cl; inversion Hlk_cl as [Heq_l].
            assert (Hv_eq_cv : v = cv)
              by (unfold cv; rewrite -Heq_l;
                  destruct (Z.eqb (assign_of_core c v) 1); unfold SatModel.lit_var; lia).
            congruence. }
          unfold cand_idx; lia.
        * exists p_idx; split; [unfold cand_idx in Hp_rng; lia|].
          cbv zeta in *; split; [exact Hp_nz | split; [exact Hp_lvl | split; [|exact Hp_lt]]].
          intros j Hj. destruct (Z.eq_dec j cand_idx) as [-> | Hjne];
            [rewrite Hz_cl; right; exact Hcv_nlvl | apply Hp_hi; unfold cand_idx in *; lia].
  Qed.

  Lemma NoDup_map_Z_to_nat_pos (xs : list Z) :
    (forall x : Z, In x xs -> 1 <= x) ->
    NoDup xs ->
    NoDup (List.map Z.to_nat xs).
  Proof.
    intros Hpos Hnd.
    induction Hnd as [|x xs' Hnin Hnd' IH]; cbn [List.map]; constructor.
    - intros Hin; apply in_map_iff in Hin as [y [Heq Hy]].
      pose proof (Hpos x (or_introl eq_refl)) as Hx1.
      pose proof (Hpos y (or_intror Hy)) as Hy1.
      assert (y = x) by lia; subst y; contradiction.
    - apply IH; intros y Hy; exact (Hpos y (or_intror Hy)).
  Qed.

  Record UipCoreInv (N : Z) (c : CoreData) (vseen learnt_cur : list Z)
      (learnt_len at_level t_idx : Z) : Prop := {
    uci_len_vs : Z.of_nat (length vseen) = N + 1;
    uci_vs0    : z_nth vseen 0 0 = 0;
    uci_ib_vs  : List.Forall int_bound vseen;
    uci_len_lb : Z.of_nat (length learnt_cur) = N + 2;
    uci_ib_lb  : List.Forall int_bound learnt_cur;
    uci_llen_b : 1 <= learnt_len <= N;
    uci_at_eq  : at_level = Z.of_nat (length (seen_at_lvl c vseen));
    uci_seen_props :
      forall v : Z, 1 <= v <= N ->
        z_nth vseen v 0 <> 0 ->
        elim_of_core c v = false /\
        assign_of_core c v <> 0 /\
        0 < vlevel_of_core c v <= c.(kc_level) /\
        (vlevel_of_core c v = c.(kc_level) -> vtrail_of_core c v < t_idx) /\
        (vlevel_of_core c v < c.(kc_level) ->
           In (falsified_lit_of c v) (z_slice learnt_cur 1 (learnt_len - 1)));
    uci_learnt_props :
      List.Forall (fun l =>
        CdclModel.valid_lit_n N l /\
        elim_of_core c (SatModel.lit_var l) = false /\
        assign_of_core c l = -1 /\
        0 < vlevel_of_core c (SatModel.lit_var l) < c.(kc_level) /\
        z_nth vseen (SatModel.lit_var l) 0 <> 0)
        (z_slice learnt_cur 1 (learnt_len - 1));
    uci_learnt_nodup :
      NoDup (List.map SatModel.lit_var (z_slice learnt_cur 1 (learnt_len - 1)));
  }.

  Lemma uci_at_bounds (N : Z) (c : CoreData) (vseen learnt_cur : list Z)
      (learnt_len at_level t_idx : Z) :
    N = c.(kc_max_var) ->
    0 <= N ->
    UipCoreInv N c vseen learnt_cur learnt_len at_level t_idx ->
    0 <= at_level <= N.
  Proof.
    intros -> HN Huci.
    rewrite (uci_at_eq _ _ _ _ _ _ _ Huci).
    split; [lia|].
    unfold seen_at_lvl.
    pose proof (list_filter_length_le
                  (fun vn => negb (z_nth vseen (Z.of_nat vn) 0 =? 0) &&
                             (vlevel_of_core c (Z.of_nat vn) =? kc_level c))
                  (seq 1 (Z.to_nat (kc_max_var c)))) as Hle.
    rewrite length_seq in Hle. lia.
  Qed.

  Lemma uci_init (c : CoreData) (h : HeurData) :
    1 <= c.(kc_level) ->
    c.(kc_level) <= c.(kc_max_var) ->
    HeurWF c.(kc_max_var) h ->
    UipCoreInv c.(kc_max_var) c h.(l_vseen) h.(l_learnt) 1 0 c.(kc_trail_sz).
  Proof.
    intros Hlvl_pos Hlvl_b Hhwf.
    set (N := c.(kc_max_var)) in *.
    pose proof (hwf_vseen_zero _ _ Hhwf) as Hz_all.
    assert (Hz_at : forall i : Z, z_nth h.(l_vseen) i 0 = 0).
    { intros i; unfold z_nth.
      destruct (h.(l_vseen) !! Z.to_nat i) as [x|] eqn:Hlk; [|reflexivity].
      rewrite List.Forall_forall in Hz_all.
      symmetry; apply (Hz_all x), In_iff_lookup; exists (Z.to_nat i); exact Hlk. }
    constructor.
    - exact (hwf_len_vseen _ _ Hhwf).
    - exact (Hz_at 0).
    - exact (hwf_ib_vseen _ _ Hhwf).
    - exact (hwf_len_learnt _ _ Hhwf).
    - exact (hwf_ib_learnt _ _ Hhwf).
    - lia.
    - rewrite (proj1 (seen_at_lvl_all_zero c h.(l_vseen) Hz_all)); reflexivity.
    - intros v Hv Hnz; rewrite (Hz_at v) in Hnz; congruence.
    - replace (1 - 1) with 0 by lia; rewrite z_slice_0; constructor.
    - replace (1 - 1) with 0 by lia; rewrite z_slice_0; constructor.
  Qed.

  Lemma uci_learnt_room (num_clauses : Z) (c : CoreData) (vseen learnt_cur : list Z)
      (learnt_len at_level t_idx qv : Z) :
    CoreWF num_clauses c ->
    1 <= c.(kc_level) ->
    UipCoreInv c.(kc_max_var) c vseen learnt_cur learnt_len at_level t_idx ->
    1 <= qv <= c.(kc_max_var) ->
    z_nth vseen qv 0 = 0 ->
    vlevel_of_core c qv < c.(kc_level) ->
    learnt_len + 1 <= c.(kc_max_var).
  Proof.
    intros Hcwf Hlvl_pos Huci Hqv Hz0 Hqlvl_lt.
    set (N := c.(kc_max_var)) in *.
    pose proof (cwf_lvl_bnd _ _ Hcwf) as Hlvl_b; fold N in Hlvl_b.
    destruct (cwf_control_levels _ _ Hcwf c.(kc_level) ltac:(lia))
      as [Hctrl_b Hdv_lvl].
    set (dlit := z_nth c.(l_trail) (control_of_core c c.(kc_level)) 0) in *.
    set (dv   := SatModel.lit_var dlit) in *.
    destruct (cwf_trail_entries _ _ Hcwf _ Hctrl_b) as [li [Hli [Hvli _]]].
    assert (Hdl_eq : dlit = li) by (apply z_nth_lookup; [lia | exact Hli]).
    subst li; fold N in Hvli.
    pose proof (CdclModel.valid_lit_n_var _ _ Hvli) as Hdv_b; fold dv in Hdv_b.
    set (vs_list := List.map SatModel.lit_var (z_slice learnt_cur 1 (learnt_len - 1))).
    pose proof (uci_learnt_props _ _ _ _ _ _ _ Huci) as Hall_l.
    pose proof (uci_learnt_nodup _ _ _ _ _ _ _ Huci) as Hnd_l; fold vs_list in Hnd_l.
    pose proof (uci_llen_b _ _ _ _ _ _ _ Huci) as Hll_b.
    assert (Hlen_vs : length vs_list = Z.to_nat (learnt_len - 1)).
    { unfold vs_list; rewrite length_map z_slice_length;
        [reflexivity | lia | lia | rewrite (uci_len_lb _ _ _ _ _ _ _ Huci); lia]. }
    assert (Hqv_nin : ~ In qv vs_list).
    { intros Hin; unfold vs_list in Hin; apply in_map_iff in Hin as [l [Heq Hl]].
      rewrite List.Forall_forall in Hall_l.
      destruct (Hall_l l Hl) as (_ & _ & _ & _ & Hnz). congruence. }
    assert (Hdv_ne_qv : dv <> qv) by (intros ->; lia).
    assert (Hdv_nin : ~ In dv vs_list).
    { intros Hin; unfold vs_list in Hin; apply in_map_iff in Hin as [l [Heq Hl]].
      rewrite List.Forall_forall in Hall_l.
      destruct (Hall_l l Hl) as (_ & _ & _ & Hlv_lt & _). rewrite Heq in Hlv_lt; lia. }
    set (cand_nat := List.map Z.to_nat (dv :: qv :: vs_list)).
    assert (Hnd_nat : NoDup cand_nat).
    { apply NoDup_map_Z_to_nat_pos.
      - intros u [<- | [<- | Hu]]; [lia | lia |].
        unfold vs_list in Hu; apply in_map_iff in Hu as [l [<- Hl]].
        rewrite List.Forall_forall in Hall_l.
        pose proof (CdclModel.valid_lit_n_var _ _ (proj1 (Hall_l l Hl))). lia.
      - constructor; [intros [Heq | Hin]; [exact (Hdv_ne_qv (eq_sym Heq)) | exact (Hdv_nin Hin)] |
                      constructor; [exact Hqv_nin | exact Hnd_l]]. }
    assert (Hincl_nat : incl cand_nat (seq 1 (Z.to_nat N))).
    { intros k Hk; unfold cand_nat in Hk; apply in_map_iff in Hk as [u [<- Hu]].
      apply in_seq.
      destruct Hu as [<- | [<- | Hu]]; [lia | lia |].
      unfold vs_list in Hu; apply in_map_iff in Hu as [l [<- Hl]].
      rewrite List.Forall_forall in Hall_l.
      pose proof (CdclModel.valid_lit_n_var _ _ (proj1 (Hall_l l Hl))). lia. }
    pose proof (NoDup_incl_length Hnd_nat Hincl_nat) as Hlen_le.
    unfold cand_nat in Hlen_le; cbn [length List.map] in Hlen_le.
    rewrite length_map Hlen_vs length_seq in Hlen_le.
    lia.
  Qed.

  Lemma uci_step_at_level (num_clauses : Z) (c : CoreData) (vseen learnt_cur : list Z)
      (learnt_len at_level t_idx qlit : Z) :
    CoreWF num_clauses c ->
    1 <= c.(kc_level) ->
    UipCoreInv c.(kc_max_var) c vseen learnt_cur learnt_len at_level t_idx ->
    CdclModel.valid_lit_n c.(kc_max_var) qlit ->
    elim_of_core c (SatModel.lit_var qlit) = false ->
    assign_of_core c qlit = -1 ->
    z_nth vseen (SatModel.lit_var qlit) 0 = 0 ->
    vlevel_of_core c (SatModel.lit_var qlit) = c.(kc_level) ->
    vtrail_of_core c (SatModel.lit_var qlit) < t_idx ->
    let qv     := SatModel.lit_var qlit in
    let vseen' := <[Z.to_nat qv := 1]> vseen in
    UipCoreInv c.(kc_max_var) c vseen' learnt_cur learnt_len (at_level + 1) t_idx /\
    (forall l : Z, In l (active_seen_neg_lits c vseen ++ z_slice learnt_cur 1 (learnt_len - 1)) ->
       In l (active_seen_neg_lits c vseen' ++ z_slice learnt_cur 1 (learnt_len - 1))) /\
    In qlit (active_seen_neg_lits c vseen' ++ z_slice learnt_cur 1 (learnt_len - 1)).
  Proof.
    intros Hcwf Hlvl_pos Huci Hv_q Hel_q Ha_q Hz0 Hqlvl Hvt_q qv vseen'.
    set (N := c.(kc_max_var)) in *.
    pose proof (CdclModel.valid_lit_n_var _ _ Hv_q) as Hqv_b; fold qv in Hqv_b, Hel_q, Hz0, Hqlvl, Hvt_q.
    pose proof (uci_len_vs _ _ _ _ _ _ _ Huci) as Hlvs.
    destruct (seen_at_lvl_set_1_same c vseen qv Hlvs Hqv_b Hz0 Hqlvl)
      as [Hcnt [Hmono Hin_fl]]; fold vseen' in Hcnt, Hmono, Hin_fl.
    assert (Ha_qv_nz : assign_of_core c qv <> 0).
    { destruct (cwf_vals_sym _ _ Hcwf qlit Hv_q) as [_ Hsy].
      unfold qv, SatModel.lit_var; destruct Hv_q as [Hnz _].
      destruct (Z_lt_ge_dec 0 qlit);
        [replace (Z.abs qlit) with qlit by lia; lia | replace (Z.abs qlit) with (-qlit) by lia; lia]. }
    split.
    - constructor.
      + unfold vseen'; rewrite length_insert; exact Hlvs.
      + unfold vseen'; rewrite z_nth_insert_ne; [exact (uci_vs0 _ _ _ _ _ _ _ Huci) | lia..].
      + unfold vseen'; apply Forall_insert_Z; [exact (uci_ib_vs _ _ _ _ _ _ _ Huci) | exact int_bound_1].
      + exact (uci_len_lb _ _ _ _ _ _ _ Huci).
      + exact (uci_ib_lb _ _ _ _ _ _ _ Huci).
      + exact (uci_llen_b _ _ _ _ _ _ _ Huci).
      + rewrite Hcnt (uci_at_eq _ _ _ _ _ _ _ Huci); lia.
      + intros v Hv Hnz'.
        unfold vseen' in Hnz'.
        destruct (Z.eq_dec v qv) as [-> | Hne].
        * split; [exact Hel_q | split; [exact Ha_qv_nz | split; [lia | split; [intros _; exact Hvt_q | intros Hbad; lia]]]].
        * rewrite z_nth_insert_ne in Hnz'; [|lia..].
          exact (uci_seen_props _ _ _ _ _ _ _ Huci v Hv Hnz').
      + eapply List.Forall_impl; [|exact (uci_learnt_props _ _ _ _ _ _ _ Huci)].
        intros l (H1 & H2 & H3 & H4 & H5); simpl.
        refine (conj H1 (conj H2 (conj H3 (conj H4 _)))).
        unfold vseen'; destruct (Z.eq_dec (SatModel.lit_var l) qv) as [Heq | Hne];
          [rewrite Heq in H4; lia |
           rewrite z_nth_insert_ne; [exact H5 | pose proof (CdclModel.valid_lit_n_var _ _ H1); lia..]].
      + exact (uci_learnt_nodup _ _ _ _ _ _ _ Huci).
    - split.
      + intros l Hl; apply in_app_or in Hl as [Hl | Hl]; apply in_or_app;
          [left; exact (Hmono l Hl) | right; exact Hl].
      + apply in_or_app; left.
        rewrite -(falsified_lit_of_eq num_clauses c qlit Hcwf Hv_q Ha_q); exact Hin_fl.
  Qed.

  Lemma uci_step_below_level (num_clauses : Z) (c : CoreData) (vseen learnt_cur : list Z)
      (learnt_len at_level t_idx qlit : Z) :
    CoreWF num_clauses c ->
    1 <= c.(kc_level) ->
    UipCoreInv c.(kc_max_var) c vseen learnt_cur learnt_len at_level t_idx ->
    CdclModel.valid_lit_n c.(kc_max_var) qlit ->
    elim_of_core c (SatModel.lit_var qlit) = false ->
    assign_of_core c qlit = -1 ->
    z_nth vseen (SatModel.lit_var qlit) 0 = 0 ->
    0 < vlevel_of_core c (SatModel.lit_var qlit) < c.(kc_level) ->
    let qv          := SatModel.lit_var qlit in
    let vseen'      := <[Z.to_nat qv := 1]> vseen in
    let learnt_cur' := <[Z.to_nat learnt_len := qlit]> learnt_cur in
    learnt_len + 1 <= c.(kc_max_var) /\
    UipCoreInv c.(kc_max_var) c vseen' learnt_cur' (learnt_len + 1) at_level t_idx /\
    (forall l : Z, In l (active_seen_neg_lits c vseen ++ z_slice learnt_cur 1 (learnt_len - 1)) ->
       In l (active_seen_neg_lits c vseen' ++ z_slice learnt_cur' 1 ((learnt_len + 1) - 1))) /\
    In qlit (active_seen_neg_lits c vseen' ++ z_slice learnt_cur' 1 ((learnt_len + 1) - 1)).
  Proof.
    intros Hcwf Hlvl_pos Huci Hv_q Hel_q Ha_q Hz0 Hqlvl qv vseen' learnt_cur'.
    set (N := c.(kc_max_var)) in *.
    pose proof (cwf_vars_bnd _ _ Hcwf) as HN_b; fold N in HN_b.
    pose proof (CdclModel.valid_lit_n_var _ _ Hv_q) as Hqv_b; fold qv in Hqv_b, Hel_q, Hz0, Hqlvl.
    pose proof (uci_learnt_room num_clauses c vseen learnt_cur learnt_len at_level t_idx qv
                  Hcwf Hlvl_pos Huci Hqv_b Hz0 (proj2 Hqlvl)) as Hroom; fold N in Hroom.
    pose proof (uci_len_vs _ _ _ _ _ _ _ Huci) as Hlvs.
    pose proof (uci_len_lb _ _ _ _ _ _ _ Huci) as Hllb.
    pose proof (uci_llen_b _ _ _ _ _ _ _ Huci) as Hll_b.
    destruct (seen_at_lvl_set_low c vseen qv 1 Hlvs Hqv_b ltac:(lia)) as [Hs_eq Has_eq];
      fold vseen' in Hs_eq, Has_eq.
    assert (Hsl_eq : z_slice learnt_cur' 1 ((learnt_len + 1) - 1) =
                     z_slice learnt_cur 1 (learnt_len - 1) ++ [qlit]).
    { replace ((learnt_len + 1) - 1) with ((learnt_len - 1) + 1) by lia.
      rewrite (z_slice_snoc learnt_cur' 1 (learnt_len - 1) qlit ltac:(lia) ltac:(lia)).
      - rewrite (z_slice_insert_outside learnt_cur 1 (learnt_len - 1) learnt_len qlit
                   ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
        reflexivity.
      - replace (1 + (learnt_len - 1)) with learnt_len by lia.
        unfold learnt_cur'; apply list_lookup_insert_eq; lia. }
    assert (Ha_qv_nz : assign_of_core c qv <> 0).
    { destruct (cwf_vals_sym _ _ Hcwf qlit Hv_q) as [_ Hsy].
      unfold qv, SatModel.lit_var; destruct Hv_q as [Hnz _].
      destruct (Z_lt_ge_dec 0 qlit);
        [replace (Z.abs qlit) with qlit by lia; lia | replace (Z.abs qlit) with (-qlit) by lia; lia]. }
    assert (Hib_q : int_bound qlit) by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
    split; [exact Hroom | split; [|split]].
    - constructor.
      + unfold vseen'; rewrite length_insert; exact Hlvs.
      + unfold vseen'; rewrite z_nth_insert_ne; [exact (uci_vs0 _ _ _ _ _ _ _ Huci) | lia..].
      + unfold vseen'; apply Forall_insert_Z; [exact (uci_ib_vs _ _ _ _ _ _ _ Huci) | exact int_bound_1].
      + unfold learnt_cur'; rewrite length_insert; exact Hllb.
      + unfold learnt_cur'; apply Forall_insert_Z; [exact (uci_ib_lb _ _ _ _ _ _ _ Huci) | exact Hib_q].
      + lia.
      + rewrite Hs_eq; exact (uci_at_eq _ _ _ _ _ _ _ Huci).
      + intros v Hv Hnz'.
        unfold vseen' in Hnz'.
        rewrite Hsl_eq.
        destruct (Z.eq_dec v qv) as [-> | Hne].
        * split; [exact Hel_q | split; [exact Ha_qv_nz | split; [lia | split; [intros Hbad; lia |]]]].
          intros _; apply in_or_app; right; left.
          symmetry; exact (falsified_lit_of_eq num_clauses c qlit Hcwf Hv_q Ha_q).
        * rewrite z_nth_insert_ne in Hnz'; [|lia..].
          destruct (uci_seen_props _ _ _ _ _ _ _ Huci v Hv Hnz') as (H1 & H2 & H3 & H4 & H5).
          refine (conj H1 (conj H2 (conj H3 (conj H4 _)))).
          intros Hlt; apply in_or_app; left; exact (H5 Hlt).
      + rewrite Hsl_eq List.Forall_app; split.
        * eapply List.Forall_impl; [|exact (uci_learnt_props _ _ _ _ _ _ _ Huci)].
          intros l (H1 & H2 & H3 & H4 & H5); simpl.
          refine (conj H1 (conj H2 (conj H3 (conj H4 _)))).
          pose proof (CdclModel.valid_lit_n_var _ _ H1).
          unfold vseen'; destruct (Z.eq_dec (SatModel.lit_var l) qv) as [-> | Hne];
            [rewrite z_nth_insert_eq; lia | rewrite z_nth_insert_ne; [exact H5 | lia..]].
        * constructor; [|constructor].
          refine (conj Hv_q (conj Hel_q (conj Ha_q (conj Hqlvl _)))).
          unfold vseen'; fold qv; rewrite z_nth_insert_eq; lia.
      + rewrite Hsl_eq map_app.
        pose proof (uci_learnt_props _ _ _ _ _ _ _ Huci) as Hall_old.
        pose proof (uci_learnt_nodup _ _ _ _ _ _ _ Huci) as Hnd_old.
        assert (Hqv_nin : ~ In qv (List.map SatModel.lit_var (z_slice learnt_cur 1 (learnt_len - 1)))).
        { intros Hin; apply in_map_iff in Hin as [l [Heq Hl]].
          rewrite List.Forall_forall in Hall_old.
          destruct (Hall_old l Hl) as (_ & _ & _ & _ & Hnz); congruence. }
        apply NoDup_app_iff_In; split; [exact Hnd_old | split].
        * intros x Hx [<- | []]; exact (Hqv_nin Hx).
        * cbn [List.map]; constructor; [intros [] | constructor].
    - intros l Hl; rewrite Has_eq Hsl_eq.
      apply in_app_or in Hl as [Hl | Hl]; apply in_or_app;
        [left; exact Hl | right; apply in_or_app; left; exact Hl].
    - rewrite Hsl_eq; apply in_or_app; right; apply in_or_app; right; left; reflexivity.
  Qed.

  Lemma uci_seen_already_in (num_clauses : Z) (c : CoreData) (vseen learnt_cur : list Z)
      (learnt_len at_level t_idx qlit : Z) :
    CoreWF num_clauses c ->
    UipCoreInv c.(kc_max_var) c vseen learnt_cur learnt_len at_level t_idx ->
    CdclModel.valid_lit_n c.(kc_max_var) qlit ->
    assign_of_core c qlit = -1 ->
    z_nth vseen (SatModel.lit_var qlit) 0 <> 0 ->
    In qlit (active_seen_neg_lits c vseen ++ z_slice learnt_cur 1 (learnt_len - 1)).
  Proof.
    intros Hcwf Huci Hv_q Ha_q Hnz.
    set (qv := SatModel.lit_var qlit) in *.
    pose proof (CdclModel.valid_lit_n_var _ _ Hv_q) as Hqv_b; fold qv in Hqv_b.
    destruct (uci_seen_props _ _ _ _ _ _ _ Huci qv Hqv_b Hnz)
      as (_ & _ & Hlvl_b & _ & Hlow).
    rewrite -(falsified_lit_of_eq num_clauses c qlit Hcwf Hv_q Ha_q); fold qv.
    destruct (Z.eq_dec (vlevel_of_core c qv) c.(kc_level)) as [Heq | Hne].
    - apply in_or_app; left.
      unfold active_seen_neg_lits, seen_at_lvl.
      replace qv with (Z.of_nat (Z.to_nat qv)) by lia.
      apply (in_map (fun vn : nat => falsified_lit_of c (Z.of_nat vn))), filter_In; split; [apply in_seq; lia|].
      replace (Z.of_nat (Z.to_nat qv)) with qv by lia.
      rewrite Heq Z.eqb_refl Bool.andb_true_r.
      apply negb_true_iff, Z.eqb_neq; exact Hnz.
    - apply in_or_app; right; apply Hlow; lia.
  Qed.

  Lemma analyze_scan_entails (F_orig : SatModel.cnf) (kd : KernelData)
      (cl_src target : SatModel.clause) (skip_lit : option Z) :
    KernelInv F_orig kd ->
    kd.(kd_core).(kc_unsat) = false ->
    SatModel.entails (F_irred_of kd) cl_src ->
    (match skip_lit with
     | None => True
     | Some plit => plit <> 0 /\ SatModel.entails (F_irred_of kd) ((-plit) :: target)
     end) ->
    (forall q : Z, In q cl_src ->
       skip_lit = Some q \/
       (CdclModel.valid_lit_n kd.(kd_core).(kc_max_var) q /\
        assign_of_core kd.(kd_core) q = -1 /\
        vlevel_of_core kd.(kd_core) (SatModel.lit_var q) = 0) \/
       In q target) ->
    SatModel.entails (F_irred_of kd) target.
  Proof.
    intros Hinv Hnu Hent_src Hskip Hcov V HV.
    pose proof (Hent_src V HV) as Hsat_src.
    unfold SatModel.sat_clause in Hsat_src.
    apply Exists_exists in Hsat_src as [q [Hq_in Hq_ev]].
    destruct (Hcov q Hq_in) as [Hsk_eq | [[Hvq [Haq Hlv0]] | Hin_t]].
    - subst skip_lit. destruct Hskip as [Hp_nz Hent_np].
      pose proof (Hent_np V HV) as Hsat_np.
      inversion Hsat_np as [? ? Hev_nq | ? ? Hsat_t]; subst; [|exact Hsat_t].
      exfalso. pose proof (SatModel.eval_lit_neg V q Hp_nz) as Hneg.
      unfold SatModel.lit_neg in Hneg; rewrite Hq_ev in Hneg; simpl in Hneg; congruence.
    - exfalso.
      pose proof (level0_falsified_entails_neg F_orig kd q Hinv Hnu Hvq Haq Hlv0 V HV) as Hnq.
      inversion Hnq as [? ? Hev_nq | ? ? Hnil]; subst; [|inversion Hnil].
      destruct Hvq as [Hq_nz _].
      pose proof (SatModel.eval_lit_neg V q Hq_nz) as Hneg.
      unfold SatModel.lit_neg in Hneg; rewrite Hq_ev in Hneg; simpl in Hneg; congruence.
    - unfold SatModel.sat_clause; apply Exists_exists; exists q; refine (conj Hin_t Hq_ev).
  Qed.

  Lemma uci_pivot_step (F_orig : SatModel.cnf) (kd : KernelData)
      (vseen learnt_cur : list Z) (learnt_len at_level t_idx p_idx : Z) :
    KernelInv F_orig kd ->
    kd.(kd_core).(kc_unsat) = false ->
    let c := kd.(kd_core) in
    1 <= c.(kc_level) ->
    t_idx <= c.(kc_trail_sz) ->
    UipCoreInv c.(kc_max_var) c vseen learnt_cur learnt_len at_level t_idx ->
    SatModel.entails (F_irred_of kd)
      (active_seen_neg_lits c vseen ++ z_slice learnt_cur 1 (learnt_len - 1)) ->
    0 <= p_idx < t_idx ->
    let plit   := z_nth c.(l_trail) p_idx 0 in
    let pv     := SatModel.lit_var plit in
    let vseen' := <[Z.to_nat pv := 0]> vseen in
    z_nth vseen pv 0 <> 0 ->
    vlevel_of_core c pv = c.(kc_level) ->
    (forall v : Z, 1 <= v <= c.(kc_max_var) -> v <> pv ->
       z_nth vseen v 0 <> 0 ->
       vlevel_of_core c v = c.(kc_level) ->
       vtrail_of_core c v < p_idx) ->
    CdclModel.valid_lit_n c.(kc_max_var) plit /\
    CdclModel.valid_lit_n c.(kc_max_var) (-plit) /\
    elim_of_core c pv = false /\
    assign_of_core c (-plit) = -1 /\
    vtrail_of_core c pv = p_idx /\
    1 <= at_level /\
    UipCoreInv c.(kc_max_var) c vseen' learnt_cur learnt_len (at_level - 1) p_idx /\
    SatModel.entails (F_irred_of kd)
      ((-plit) :: active_seen_neg_lits c vseen' ++ z_slice learnt_cur 1 (learnt_len - 1)) /\
    (at_level - 1 = 0 ->
       active_seen_neg_lits c vseen' = [] /\
       SatModel.entails (F_irred_of kd) ((-plit) :: z_slice learnt_cur 1 (learnt_len - 1))) /\
    (1 <= at_level - 1 ->
       let rcid := vreason_of_core c pv in
       if 0 <=? rcid then
         0 <= rcid < kd.(kd_db).(kdb_num_clauses) /\
         z_nth kd.(kd_db).(l_cl_garb) rcid 1 = 0 /\
         In plit (clause_of_db kd.(kd_db) rcid) /\
         (forall q : Z, In q (clause_of_db kd.(kd_db) rcid) -> q <> plit ->
            assign_of_core c q = -1 /\
            vtrail_of_core c (SatModel.lit_var q) < p_idx /\
            SatModel.lit_var q <> pv)
       else
         SatModel.entails (F_irred_of kd) (plit :: neg_decisions_up_to c c.(kc_level)) /\
         (forall dl : Z, 1 <= dl <= c.(kc_level) ->
            let d_pos  := control_of_core c dl in
            let d_true := z_nth c.(l_trail) d_pos 0 in
            0 <= d_pos < p_idx /\
            CdclModel.valid_lit_n c.(kc_max_var) (-d_true) /\
            elim_of_core c (SatModel.lit_var (-d_true)) = false /\
            assign_of_core c (-d_true) = -1 /\
            vlevel_of_core c (SatModel.lit_var (-d_true)) = dl /\
            SatModel.lit_var (-d_true) <> pv)).
  Proof.
    intros Hinv Hnu c Hlvl_pos Ht_le Huci Hent Hp_rng plit pv vseen' Hpv_nz Hpv_lvl Hp_lt.
    set (N  := c.(kc_max_var)) in *.
    set (db := kd.(kd_db)) in *.
    pose proof (kinv_core F_orig kd Hinv) as Hcwf; fold c db in Hcwf.
    destruct (ksi_active F_orig kd (kinv_sem F_orig kd Hinv) Hnu) as [_ [_ Hreas]];
      unfold ReasonInv in Hreas; fold c db in Hreas.
    destruct (cwf_trail_entries _ _ Hcwf p_idx ltac:(lia))
      as [li [Hli [Hvli [Helli [Hali [Hvtli _]]]]]].
    assert (Hpl_eq : plit = li) by (unfold plit; apply z_nth_lookup; [lia | exact Hli]).
    subst li; fold N pv in Hvli, Helli, Hvtli.
    pose proof (CdclModel.valid_lit_n_neg _ plit Hvli) as Hvnpli.
    pose proof (CdclModel.valid_lit_n_var _ _ Hvli) as Hpv_b; fold pv in Hpv_b.
    destruct (cwf_vals_sym _ _ Hcwf plit Hvli) as [_ Hsy_p].
    assert (Ha_npli : assign_of_core c (-plit) = -1) by lia.
    pose proof (uci_len_vs _ _ _ _ _ _ _ Huci) as Hlvs.
    destruct (seen_at_lvl_clear_same c vseen pv Hlvs Hpv_b Hpv_nz Hpv_lvl)
      as [Hcnt Hsub]; fold vseen' in Hcnt, Hsub.
    pose proof (uci_at_eq _ _ _ _ _ _ _ Huci) as Hat_eq.
    assert (Hat_ge1 : 1 <= at_level) by lia.
    assert (Huci' : UipCoreInv N c vseen' learnt_cur learnt_len (at_level - 1) p_idx).
    { constructor.
      - unfold vseen'; rewrite length_insert; exact Hlvs.
      - unfold vseen'; rewrite z_nth_insert_ne; [exact (uci_vs0 _ _ _ _ _ _ _ Huci) | lia..].
      - unfold vseen'; apply Forall_insert_Z; [exact (uci_ib_vs _ _ _ _ _ _ _ Huci) | exact int_bound_0].
      - exact (uci_len_lb _ _ _ _ _ _ _ Huci).
      - exact (uci_ib_lb _ _ _ _ _ _ _ Huci).
      - exact (uci_llen_b _ _ _ _ _ _ _ Huci).
      - lia.
      - intros v Hv Hnz'.
        unfold vseen' in Hnz'.
        destruct (Z.eq_dec v pv) as [-> | Hne];
          [rewrite z_nth_insert_eq in Hnz'; [congruence | lia] |].
        rewrite z_nth_insert_ne in Hnz'; [|lia..].
        destruct (uci_seen_props _ _ _ _ _ _ _ Huci v Hv Hnz') as (H1 & H2 & H3 & _ & H5).
        refine (conj H1 (conj H2 (conj H3 (conj _ H5)))).
        intros Hvl_eq; exact (Hp_lt v Hv Hne Hnz' Hvl_eq).
      - eapply List.Forall_impl; [|exact (uci_learnt_props _ _ _ _ _ _ _ Huci)].
        intros l (H1 & H2 & H3 & H4 & H5); simpl.
        refine (conj H1 (conj H2 (conj H3 (conj H4 _)))).
        pose proof (CdclModel.valid_lit_n_var _ _ H1).
        unfold vseen'; destruct (Z.eq_dec (SatModel.lit_var l) pv) as [Heq | Hne];
          [rewrite Heq in H4; lia | rewrite z_nth_insert_ne; [exact H5 | lia..]].
      - exact (uci_learnt_nodup _ _ _ _ _ _ _ Huci). }
    assert (Hent' : SatModel.entails (F_irred_of kd)
      ((-plit) :: active_seen_neg_lits c vseen' ++ z_slice learnt_cur 1 (learnt_len - 1))).
    { eapply CdclModel.clause_incl_entails; [|exact Hent].
      intros l Hl; apply in_app_or in Hl as [Hl | Hl].
      - destruct (Hsub l Hl) as [-> | Hl'];
          [rewrite (falsified_lit_of_true _ c plit Hcwf Hvli Hali); left; reflexivity |
           right; apply in_or_app; left; exact Hl'].
      - right; apply in_or_app; right; exact Hl. }
    split; [exact Hvli | split; [exact Hvnpli | split; [exact Helli | split; [exact Ha_npli |
      split; [exact Hvtli | split; [exact Hat_ge1 | split; [exact Huci' | split; [exact Hent' | split]]]]]]]].
    - intros Hat0.
      assert (Hlen0 : length (seen_at_lvl c vseen') = 0%nat) by lia.
      destruct (seen_at_lvl c vseen') as [|? ?] eqn:Hs'; [|discriminate].
      assert (Has_nil : active_seen_neg_lits c vseen' = [])
        by (unfold active_seen_neg_lits; rewrite Hs'; reflexivity).
      rewrite Has_nil /= in Hent'.
      refine (conj Has_nil Hent').
    - intros Hat_pos.
      assert (Hex_w : exists w : Z, 1 <= w <= N /\ z_nth vseen' w 0 <> 0 /\ vlevel_of_core c w = c.(kc_level)).
      { destruct (seen_at_lvl c vseen') as [|wn rest] eqn:Hs'; [simpl in Hcnt; lia|].
        assert (Hin_w : In wn (seen_at_lvl c vseen')) by (rewrite Hs'; left; reflexivity).
        apply filter_In in Hin_w as [Hseq_w Hb_w]; apply in_seq in Hseq_w.
        apply andb_true_iff in Hb_w as [Hnz_w Hlvl_w].
        apply negb_true_iff, Z.eqb_neq in Hnz_w; apply Z.eqb_eq in Hlvl_w.
        exists (Z.of_nat wn); split; [lia | refine (conj Hnz_w Hlvl_w)]. }
      destruct Hex_w as [w [Hw_b [Hw_nz' Hw_lvl]]].
      destruct (uci_seen_props _ _ _ _ _ _ _ Huci' w Hw_b Hw_nz') as (_ & Hw_anz & _ & Hw_vt_lt & _).
      pose proof (Hw_vt_lt Hw_lvl) as Hwt_lt_p.
      destruct (cwf_assigned_on_trail _ _ Hcwf w Hw_b Hw_anz) as [_ [Hw_tr_b Hw_tr_lk]].
      assert (Hw_ge_ctrl : forall dl : Z, 1 <= dl <= c.(kc_level) -> control_of_core c dl <= vtrail_of_core c w).
      { intros dl Hdl.
        destruct (cwf_control_levels _ _ Hcwf dl Hdl) as [_ [_ Hiff]].
        destruct (Z_lt_ge_dec (vtrail_of_core c w) (control_of_core c dl)) as [Hlt_c | Hge_c]; [|lia].
        pose proof (proj1 (Hiff (vtrail_of_core c w) Hw_tr_b) Hlt_c) as Hvl_lt.
        rewrite (z_nth_lookup _ _ 0 _ (proj1 Hw_tr_b) Hw_tr_lk) in Hvl_lt.
        assert (Hvw_eq : SatModel.lit_var (if assign_of_core c w =? 1 then w else -w) = w)
          by (destruct (assign_of_core c w =? 1); unfold SatModel.lit_var; lia).
        rewrite Hvw_eq Hw_lvl in Hvl_lt; lia. }
      pose proof (Hreas p_idx ltac:(lia) ltac:(fold plit pv; lia)) as Hr.
      cbv zeta in Hr; fold c db plit pv in Hr.
      cbv zeta; set (rcid := vreason_of_core c pv) in *.
      destruct (0 <=? rcid) eqn:Hrc_b.
      + destruct Hr as [Hrc_rng [Hrc_g [Hp_in Hoth]]].
        split; [exact Hrc_rng | split; [exact Hrc_g | split; [exact Hp_in |]]].
        intros q Hq_in Hq_ne.
        destruct (Hoth q Hq_in Hq_ne) as [Hq_m1 Hq_vt].
        split; [exact Hq_m1 | split; [exact Hq_vt | intros Heq_v; rewrite Heq_v Hvtli in Hq_vt; lia]].
      + destruct Hr as [Hbad_ctrl | Hent_dec].
        * exfalso; pose proof (Hw_ge_ctrl c.(kc_level) ltac:(lia)); rewrite Hpv_lvl in Hbad_ctrl; lia.
        * rewrite Hpv_lvl in Hent_dec; split; [exact Hent_dec|].
          intros dl Hdl; set (d_pos := control_of_core c dl); set (d_true := z_nth c.(l_trail) d_pos 0).
          destruct (cwf_control_levels _ _ Hcwf dl Hdl) as [Hd_rng [Hd_lvl _]]; fold d_pos d_true in Hd_rng, Hd_lvl.
          pose proof (Hw_ge_ctrl dl Hdl) as Hd_le_w.
          destruct (cwf_trail_entries _ _ Hcwf d_pos Hd_rng)
            as [dl_li [Hdl_lk [Hdl_v [Hdl_el [Hdl_a [Hdl_vt _]]]]]].
          assert (Hdt_eq : d_true = dl_li) by (unfold d_true; apply z_nth_lookup; [lia | exact Hdl_lk]).
          subst dl_li.
          pose proof (CdclModel.valid_lit_n_neg _ d_true Hdl_v) as Hvndt.
          destruct (cwf_vals_sym _ _ Hcwf d_true Hdl_v) as [_ Hsy_d].
          replace (SatModel.lit_var (-d_true)) with (SatModel.lit_var d_true) by (unfold SatModel.lit_var; lia).
          split; [lia | split; [exact Hvndt | split; [exact Hdl_el | split; [lia | split; [exact Hd_lvl |]]]]].
          intros Heq_dv; rewrite Heq_dv Hvtli in Hdl_vt; lia.
  Qed.

  (** Unified pre-scan invariant for Iteration 1 (`skip_lit = None`) and
      Subsequent iterations (`skip_lit = Some plit`) of `while (!done_uip)`: *)
  Definition UipScanPre (F_orig : SatModel.cnf) (kd : KernelData)
      (vseen learnt_cur : list Z) (learnt_len at_level t_idx cur_cid skip_v : Z) : Prop :=
    let c  := kd.(kd_core) in
    let db := kd.(kd_db) in
    let N  := c.(kc_max_var) in
    exists skip_lit : option Z,
      (match skip_lit with
       | None =>
           skip_v = 0 /\ 0 <= cur_cid /\
           exists j0 : Z,
             0 <= j0 < z_nth db.(l_cl_len) cur_cid 0 /\
             vlevel_of_core c (SatModel.lit_var
               (z_nth db.(l_db_lits) (z_nth db.(l_cl_off) cur_cid 0 + j0) 0)) = c.(kc_level)
       | Some plit =>
           plit <> 0 /\
           skip_v = SatModel.lit_var plit /\
           1 <= at_level /\
           SatModel.entails (F_irred_of kd)
             ((-plit) :: active_seen_neg_lits c vseen ++ z_slice learnt_cur 1 (learnt_len - 1))
       end) /\
      if 0 <=? cur_cid then
        0 <= cur_cid < db.(kdb_num_clauses) /\
        z_nth db.(l_cl_garb) cur_cid 1 = 0 /\
        (forall q : Z, In q (clause_of_db db cur_cid) ->
           (SatModel.lit_var q = skip_v -> skip_lit = Some q) /\
           (SatModel.lit_var q <> skip_v ->
              assign_of_core c q = -1 /\
              vtrail_of_core c (SatModel.lit_var q) < t_idx))
      else
        exists plit : Z,
          skip_lit = Some plit /\
          SatModel.entails (F_irred_of kd) (plit :: neg_decisions_up_to c c.(kc_level)) /\
          (forall dl : Z, 1 <= dl <= c.(kc_level) ->
             let d_pos  := control_of_core c dl in
             let d_true := z_nth c.(l_trail) d_pos 0 in
             0 <= d_pos < t_idx /\
             CdclModel.valid_lit_n N (-d_true) /\
             elim_of_core c (SatModel.lit_var (-d_true)) = false /\
             assign_of_core c (-d_true) = -1 /\
             vlevel_of_core c (SatModel.lit_var (-d_true)) = dl /\
             SatModel.lit_var (-d_true) <> skip_v).

  (** Phase 2 pure bridge: optional `backtrack(max_lvl)` (`max_lvl >= 1`) establishes
      `KernelInv F_orig kd1`, `UipCoreInv`, and `UipScanPre`: *)
  Lemma analyze_init_uip_state (F_orig : SatModel.cnf) (kd0 : KernelData)
      (confl_cid max_lvl : Z) (c1 : CoreData) :
    KernelInv F_orig kd0 ->
    kd0.(kd_core).(kc_unsat) = false ->
    0 <= confl_cid < kd0.(kd_db).(kdb_num_clauses) ->
    z_nth kd0.(kd_db).(l_cl_garb) confl_cid 1 = 0 ->
    List.Forall (fun l => assign_of_core kd0.(kd_core) l = -1)
                (clause_of_db kd0.(kd_db) confl_cid) ->
    1 <= max_lvl <= kd0.(kd_core).(kc_level) ->
    (forall j : Z, 0 <= j < z_nth kd0.(kd_db).(l_cl_len) confl_cid 0 ->
       vlevel_of_core kd0.(kd_core)
         (SatModel.lit_var (z_nth kd0.(kd_db).(l_db_lits)
                              (z_nth kd0.(kd_db).(l_cl_off) confl_cid 0 + j) 0)) <= max_lvl) ->
    (exists j0 : Z,
       0 <= j0 < z_nth kd0.(kd_db).(l_cl_len) confl_cid 0 /\
       vlevel_of_core kd0.(kd_core)
         (SatModel.lit_var (z_nth kd0.(kd_db).(l_db_lits)
                              (z_nth kd0.(kd_db).(l_cl_off) confl_cid 0 + j0) 0)) = max_lvl) ->
    CoreWF kd0.(kd_db).(kdb_num_clauses) c1 ->
    c1.(kc_max_var) = kd0.(kd_core).(kc_max_var) ->
    c1.(kc_unsat) = kd0.(kd_core).(kc_unsat) ->
    c1.(kc_level) = max_lvl ->
    (forall v : Z, elim_of_core c1 v = elim_of_core kd0.(kd_core) v) ->
    (forall v : Z, vlevel_of_core c1 v = vlevel_of_core kd0.(kd_core) v) ->
    level0_trail_lits c1 = level0_trail_lits kd0.(kd_core) ->
    (forall d : nat, (d <= Z.to_nat max_lvl)%nat ->
       level_counts_of c1 d = level_counts_of kd0.(kd_core) d) ->
    (max_lvl = kd0.(kd_core).(kc_level) -> c1 = kd0.(kd_core)) ->
    (max_lvl < kd0.(kd_core).(kc_level) ->
       c1.(kc_trail_sz) = control_of_core kd0.(kd_core) (max_lvl + 1) /\
       (forall idx : Z, 0 <= idx < c1.(kc_trail_sz) ->
          z_nth c1.(l_trail) idx 0 = z_nth kd0.(kd_core).(l_trail) idx 0 /\
          vreason_of_core c1 (SatModel.lit_var (z_nth kd0.(kd_core).(l_trail) idx 0)) =
          vreason_of_core kd0.(kd_core) (SatModel.lit_var (z_nth kd0.(kd_core).(l_trail) idx 0)) /\
          control_of_core c1 (vlevel_of_core kd0.(kd_core) (SatModel.lit_var (z_nth kd0.(kd_core).(l_trail) idx 0))) =
          control_of_core kd0.(kd_core) (vlevel_of_core kd0.(kd_core) (SatModel.lit_var (z_nth kd0.(kd_core).(l_trail) idx 0)))) /\
       (forall l : Z, CdclModel.valid_lit_n kd0.(kd_core).(kc_max_var) l ->
          assign_of_core kd0.(kd_core) l <> 0 ->
          vtrail_of_core kd0.(kd_core) (SatModel.lit_var l) < c1.(kc_trail_sz) ->
          assign_of_core c1 l = assign_of_core kd0.(kd_core) l /\
          vtrail_of_core c1 (SatModel.lit_var l) = vtrail_of_core kd0.(kd_core) (SatModel.lit_var l))) ->
    let kd1 := {| kd_core  := c1;
                  kd_heur  := kd0.(kd_heur);
                  kd_db    := kd0.(kd_db);
                  kd_watch := kd0.(kd_watch);
                  kd_occ   := kd0.(kd_occ);
                  kd_ext   := kd0.(kd_ext) |} in
    KernelInv F_orig kd1 /\
    UipCoreInv c1.(kc_max_var) c1 kd0.(kd_heur).(l_vseen) kd0.(kd_heur).(l_learnt) 1 0 c1.(kc_trail_sz) /\
    UipScanPre F_orig kd1 kd0.(kd_heur).(l_vseen) kd0.(kd_heur).(l_learnt) 1 0 c1.(kc_trail_sz) confl_cid 0.
  Proof.
    intros Hinv0 Hnu0 Hcid Hg0 Hall_f0 Hml_b Hml_ub Hml_wit Hcwf1 Hmv1 Hu1 Hl1
           Hel1 Hvl1 Hl0_1 Hcnt1 Heq_same Hlt_bt kd1.
    set (c0  := kd0.(kd_core)) in *.
    set (db0 := kd0.(kd_db)) in *.
    set (N   := c0.(kc_max_var)) in *.
    pose proof (kinv_core F_orig kd0 Hinv0) as Hcwf0; fold c0 db0 in Hcwf0.
    pose proof (kinv_db   F_orig kd0 Hinv0) as Hdb0;  fold c0 db0 N in Hdb0.
    destruct (dbwf_active _ _ _ Hdb0 confl_cid Hcid Hg0) as [Hoff0 [Hlen0 [_ Hcl_v0]]].
    assert (Hinv1 : KernelInv F_orig kd1).
    { destruct (Z.eq_dec max_lvl c0.(kc_level)) as [Heq | Hne].
      - pose proof (Heq_same Heq) as ->.
        replace kd1 with kd0 by (destruct kd0; reflexivity); exact Hinv0.
      - assert (Hor_lvl : max_lvl = 0 \/ max_lvl < c0.(kc_level)) by lia.
        exact (proj2 (kernel_backtrack_preserves_inv F_orig kd0 max_lvl c1
                        Hinv0 ltac:(unfold c0 in *; lia) Hor_lvl
                        Hcwf1 Hmv1 Hu1 Hl1 Hel1 Hvl1 Hl0_1 Hlt_bt)). }
    pose proof (uci_init c1 kd0.(kd_heur) ltac:(lia) ltac:(pose proof (cwf_lvl_bnd _ _ Hcwf1); lia)
                  (kinv_heur F_orig kd1 Hinv1)) as Huci1.
    split; [exact Hinv1 | split; [exact Huci1 |]].
    exists None; simpl.
    split.
    - split; [reflexivity | split; [lia |]].
      destruct Hml_wit as [j0 [Hj0_b Hj0_eq]].
      exists j0; rewrite Hvl1 Hl1; refine (conj Hj0_b Hj0_eq).
    - replace (0 <=? confl_cid) with true by lia.
      split; [exact Hcid | split; [exact Hg0 |]].
      intros q Hq_in.
      rewrite !List.Forall_forall in Hcl_v0 Hall_f0.
      pose proof (proj1 (Hcl_v0 q Hq_in)) as Hvq0; fold N in Hvq0.
      pose proof (CdclModel.valid_lit_n_var _ _ Hvq0) as Hqv_b.
      pose proof (Hall_f0 q Hq_in) as Haq0.
      split; [intros Hbad; lia | intros _].
      assert (Haq1 : assign_of_core c1 q = -1).
      { destruct (Z.eq_dec max_lvl c0.(kc_level)) as [Heq | Hne];
          [rewrite (Heq_same Heq); exact Haq0 |].
        assert (Hlt_ml : max_lvl < c0.(kc_level)) by lia.
        destruct (Hlt_bt Hlt_ml) as [Htsz1 [_ Hass_pres]].
        destruct (cwf_assigned_vlevel_le _ c0 q Hcwf0 Hvq0 ltac:(lia)) as [Hvt_q0 _].
        unfold clause_of_db in Hq_in; fold db0 in Hq_in.
        destruct (z_slice_in_lookup db0.(l_db_lits) (z_nth db0.(l_cl_off) confl_cid 0)
                    (z_nth db0.(l_cl_len) confl_cid 0) q Hoff0 ltac:(lia) Hq_in) as [j [Hj_b Hj_lk]].
        assert (Hq_eq : z_nth db0.(l_db_lits) (z_nth db0.(l_cl_off) confl_cid 0 + j) 0 = q)
          by (apply z_nth_lookup; [lia | exact Hj_lk]).
        pose proof (Hml_ub j Hj_b) as Hqlv_le; rewrite Hq_eq in Hqlv_le.
        assert (Ha_qv0 : assign_of_core c0 (SatModel.lit_var q) <> 0).
        { destruct (cwf_vals_sym _ _ Hcwf0 q Hvq0) as [_ Hsy]; unfold SatModel.lit_var;
            destruct Hvq0; destruct (Z_lt_ge_dec 0 q);
            [replace (Z.abs q) with q by lia; lia | replace (Z.abs q) with (-q) by lia; lia]. }
        destruct (cwf_assigned_on_trail _ _ Hcwf0 _ Hqv_b Ha_qv0) as [_ [_ Htr_qv0]].
        destruct (cwf_control_levels _ _ Hcwf0 (max_lvl + 1) ltac:(lia)) as [_ [_ Hiff_ctrl]].
        assert (Hvt_lt : vtrail_of_core c0 (SatModel.lit_var q) < c1.(kc_trail_sz)).
        { rewrite Htsz1; apply (proj2 (Hiff_ctrl _ Hvt_q0)).
          rewrite (z_nth_lookup _ _ 0 _ (proj1 Hvt_q0) Htr_qv0).
          assert (Hvq_eq : SatModel.lit_var (if assign_of_core c0 (SatModel.lit_var q) =? 1
                                             then SatModel.lit_var q else - SatModel.lit_var q) =
                           SatModel.lit_var q)
            by (destruct (assign_of_core c0 (SatModel.lit_var q) =? 1); unfold SatModel.lit_var; lia).
          rewrite Hvq_eq; lia. }
        rewrite (proj1 (Hass_pres q Hvq0 ltac:(unfold c0 in *; lia) Hvt_lt)); exact Haq0. }
      split; [exact Haq1|].
      exact (proj2 (proj1 (cwf_assigned_vlevel_le _ c1 q Hcwf1 (ltac:(rewrite Hmv1; exact Hvq0)) ltac:(lia)))).
  Qed.

  (** Post-scan soundness for `cur_cid >= 0`: *)
  Lemma uip_scan_clause_finish (F_orig : SatModel.cnf) (kd : KernelData)
      (vs0 lb0 vs1 lb1 : list Z) (ll0 al0 ll1 al1 t_idx cur_cid : Z)
      (skip_lit : option Z) :
    KernelInv F_orig kd ->
    kd.(kd_core).(kc_unsat) = false ->
    let c  := kd.(kd_core) in
    let db := kd.(kd_db) in
    let N  := c.(kc_max_var) in
    1 <= c.(kc_level) ->
    0 <= cur_cid < db.(kdb_num_clauses) ->
    z_nth db.(l_cl_garb) cur_cid 1 = 0 ->
    UipCoreInv N c vs1 lb1 ll1 al1 t_idx ->
    al0 <= al1 ->
    (forall l : Z, In l (active_seen_neg_lits c vs0 ++ z_slice lb0 1 (ll0 - 1)) ->
       In l (active_seen_neg_lits c vs1 ++ z_slice lb1 1 (ll1 - 1))) ->
    (match skip_lit with
     | None =>
         exists j0 : Z,
           0 <= j0 < z_nth db.(l_cl_len) cur_cid 0 /\
           vlevel_of_core c (SatModel.lit_var
             (z_nth db.(l_db_lits) (z_nth db.(l_cl_off) cur_cid 0 + j0) 0)) = c.(kc_level)
     | Some plit =>
         plit <> 0 /\
         1 <= al0 /\
         SatModel.entails (F_irred_of kd)
           ((-plit) :: active_seen_neg_lits c vs0 ++ z_slice lb0 1 (ll0 - 1))
     end) ->
    (forall j : Z, 0 <= j < z_nth db.(l_cl_len) cur_cid 0 ->
       let q := z_nth db.(l_db_lits) (z_nth db.(l_cl_off) cur_cid 0 + j) 0 in
       skip_lit = Some q \/
       (CdclModel.valid_lit_n N q /\ assign_of_core c q = -1 /\
        vlevel_of_core c (SatModel.lit_var q) = 0) \/
       In q (active_seen_neg_lits c vs1 ++ z_slice lb1 1 (ll1 - 1))) ->
    1 <= al1 /\
    SatModel.entails (F_irred_of kd)
      (active_seen_neg_lits c vs1 ++ z_slice lb1 1 (ll1 - 1)).
  Proof.
    intros Hinv Hnu c db N Hlvl_pos Hcid Hg0 Huci1 Hal_le Hmono Hsk Hcov.
    destruct (ksi_active F_orig kd (kinv_sem F_orig kd Hinv) Hnu) as [_ [Hdb_ent _]].
    destruct (dbwf_active _ _ _ (kinv_db F_orig kd Hinv) cur_cid Hcid Hg0)
      as [Hoff [Hlen _]]; fold db in Hoff, Hlen.
    split.
    - destruct skip_lit as [plit |].
      + destruct Hsk as [_ [Hal0 _]]; lia.
      + destruct Hsk as [j0 [Hj0_b Hj0_lvl]].
        destruct (Hcov j0 Hj0_b) as [Hbad | [[_ [_ Hbad0]] | Hin_t]];
          [discriminate | lia |].
        apply in_app_or in Hin_t as [Hin_as | Hin_lb].
        * unfold active_seen_neg_lits in Hin_as.
          apply in_map_iff in Hin_as as [vn [_ Hvn]].
          pose proof (uci_at_eq _ _ _ _ _ _ _ Huci1) as Hat1.
          destruct (seen_at_lvl c vs1); [inversion Hvn | cbn [length] in Hat1; lia].
        * exfalso. pose proof (uci_learnt_props _ _ _ _ _ _ _ Huci1) as Hall_l.
          rewrite List.Forall_forall in Hall_l.
          destruct (Hall_l _ Hin_lb) as (_ & _ & _ & Hlt_l & _); lia.
    - apply (analyze_scan_entails F_orig kd (clause_of_db db cur_cid)
               (active_seen_neg_lits c vs1 ++ z_slice lb1 1 (ll1 - 1)) skip_lit
               Hinv Hnu (Hdb_ent cur_cid Hcid Hg0)).
      + destruct skip_lit as [plit |]; [|exact I].
        destruct Hsk as [Hp_nz [_ Hent0]].
        split; [exact Hp_nz|].
        eapply CdclModel.clause_incl_entails; [|exact Hent0].
        intros x [<- | Hx]; [left; reflexivity | right; exact (Hmono x Hx)].
      + intros q Hq_in. unfold clause_of_db in Hq_in.
        destruct (z_slice_in_lookup db.(l_db_lits) (z_nth db.(l_cl_off) cur_cid 0)
                    (z_nth db.(l_cl_len) cur_cid 0) q Hoff ltac:(lia) Hq_in) as [j [Hj_b Hj_lk]].
        assert (Hq_eq : z_nth db.(l_db_lits) (z_nth db.(l_cl_off) cur_cid 0 + j) 0 = q)
          by (apply z_nth_lookup; [lia | exact Hj_lk]).
        pose proof (Hcov j Hj_b) as Hj_cov; cbv zeta in Hj_cov; rewrite Hq_eq in Hj_cov.
        exact Hj_cov.
  Qed.

  (** Post-scan soundness for `cur_cid < 0` (scanning `neg_decisions_up_to c c.(kc_level)`): *)
  Lemma uip_scan_decisions_finish (F_orig : SatModel.cnf) (kd : KernelData)
      (vs0 lb0 vs1 lb1 : list Z) (ll0 al0 ll1 al1 : Z) (plit : Z) :
    KernelInv F_orig kd ->
    kd.(kd_core).(kc_unsat) = false ->
    let c := kd.(kd_core) in
    plit <> 0 ->
    1 <= al0 ->
    al0 <= al1 ->
    (forall l : Z, In l (active_seen_neg_lits c vs0 ++ z_slice lb0 1 (ll0 - 1)) ->
       In l (active_seen_neg_lits c vs1 ++ z_slice lb1 1 (ll1 - 1))) ->
    SatModel.entails (F_irred_of kd)
      ((-plit) :: active_seen_neg_lits c vs0 ++ z_slice lb0 1 (ll0 - 1)) ->
    SatModel.entails (F_irred_of kd) (plit :: neg_decisions_up_to c c.(kc_level)) ->
    (forall dl : Z, 1 <= dl <= c.(kc_level) ->
       In (- z_nth c.(l_trail) (control_of_core c dl) 0)
          (active_seen_neg_lits c vs1 ++ z_slice lb1 1 (ll1 - 1))) ->
    1 <= al1 /\
    SatModel.entails (F_irred_of kd)
      (active_seen_neg_lits c vs1 ++ z_slice lb1 1 (ll1 - 1)).
  Proof.
    intros Hinv Hnu c Hp_nz Hal0 Hal_le Hmono Hent_np Hent_dec Hcov.
    split; [lia|].
    apply (analyze_scan_entails F_orig kd (plit :: neg_decisions_up_to c c.(kc_level))
             (active_seen_neg_lits c vs1 ++ z_slice lb1 1 (ll1 - 1)) (Some plit)
             Hinv Hnu Hent_dec).
    - split; [exact Hp_nz|].
      eapply CdclModel.clause_incl_entails; [|exact Hent_np].
      intros x [<- | Hx]; [left; reflexivity | right; exact (Hmono x Hx)].
    - intros q [<- | Hq_dec]; [left; reflexivity|].
      right; right.
      unfold neg_decisions_up_to in Hq_dec.
      apply in_map_iff in Hq_dec as [dln [<- Hdln]].
      apply in_seq in Hdln.
      exact (Hcov (Z.of_nat dln) ltac:(lia)).
  Qed.

  (** Bridge from `uci_pivot_step` (`1 <= at_level - 1`) back to `UipScanPre`: *)
  Lemma uip_pivot_to_scan_pre (F_orig : SatModel.cnf) (kd : KernelData)
      (vs' lb : list Z) (ll al' p_idx plit : Z) :
    KernelInv F_orig kd ->
    let c    := kd.(kd_core) in
    let db   := kd.(kd_db) in
    let pv   := SatModel.lit_var plit in
    let rcid := vreason_of_core c pv in
    CdclModel.valid_lit_n c.(kc_max_var) plit ->
    1 <= al' ->
    SatModel.entails (F_irred_of kd)
      ((-plit) :: active_seen_neg_lits c vs' ++ z_slice lb 1 (ll - 1)) ->
    (if 0 <=? rcid then
       0 <= rcid < db.(kdb_num_clauses) /\
       z_nth db.(l_cl_garb) rcid 1 = 0 /\
       In plit (clause_of_db db rcid) /\
       (forall q : Z, In q (clause_of_db db rcid) -> q <> plit ->
          assign_of_core c q = -1 /\
          vtrail_of_core c (SatModel.lit_var q) < p_idx /\
          SatModel.lit_var q <> pv)
     else
       SatModel.entails (F_irred_of kd) (plit :: neg_decisions_up_to c c.(kc_level)) /\
       (forall dl : Z, 1 <= dl <= c.(kc_level) ->
          let d_pos  := control_of_core c dl in
          let d_true := z_nth c.(l_trail) d_pos 0 in
          0 <= d_pos < p_idx /\
          CdclModel.valid_lit_n c.(kc_max_var) (-d_true) /\
          elim_of_core c (SatModel.lit_var (-d_true)) = false /\
          assign_of_core c (-d_true) = -1 /\
          vlevel_of_core c (SatModel.lit_var (-d_true)) = dl /\
          SatModel.lit_var (-d_true) <> pv)) ->
    int_bound rcid /\
    UipScanPre F_orig kd vs' lb ll al' p_idx rcid pv.
  Proof.
    intros Hinv c db pv rcid Hv_p Hal' Hent_np Hbr.
    pose proof (kinv_core F_orig kd Hinv) as Hcwf; fold c db in Hcwf.
    pose proof (kinv_db   F_orig kd Hinv) as Hdbwf; fold c db in Hdbwf.
    pose proof (CdclModel.valid_lit_n_var _ _ Hv_p) as Hpv_b; fold pv in Hpv_b.
    assert (Hrc_or : rcid = -1 \/ (0 <= rcid /\ rcid < db.(kdb_num_clauses))).
    { unfold rcid, vreason_of_core.
      eapply Forall_z_nth; [exact (cwf_ib_vreason _ _ Hcwf) |
                            pose proof (cwf_len_vreason _ _ Hcwf); lia]. }
    assert (Hib_rc : int_bound rcid).
    { pose proof (dbwf_cnt_bnd _ _ _ Hdbwf); pose proof (dbwf_ccap_bnd _ _ _ Hdbwf).
      destruct Hrc_or as [-> | Hb]; unfold int_bound, MAX_ARENA_CAP in *; lia. }
    split; [exact Hib_rc|].
    exists (Some plit); simpl.
    split; [refine (conj (proj1 Hv_p) (conj eq_refl (conj Hal' Hent_np))) |].
    fold c db pv rcid.
    destruct (0 <=? rcid) eqn:Hrc_b.
    - destruct Hbr as [Hrc_rng [Hrc_g [Hp_in Hoth]]].
      split; [exact Hrc_rng | split; [exact Hrc_g |]].
      intros q Hq_in.
      split.
      + intros Heq_v.
        destruct (Z.eq_dec q plit) as [-> | Hne]; [reflexivity|].
        exfalso; exact (proj2 (proj2 (Hoth q Hq_in Hne)) Heq_v).
      + intros Hne_v.
        assert (Hne_q : q <> plit) by (intros ->; exact (Hne_v eq_refl)).
        destruct (Hoth q Hq_in Hne_q) as [Haq Hvtq].
        refine (conj Haq (proj1 Hvtq)).
    - exists plit; refine (conj eq_refl Hbr).
  Qed.

  (** Phase 5 Minimization loop invariant (`read_j = 1 .. learnt_len`): *)
  Record MinLoopInv (F_orig : SatModel.cnf) (kd : KernelData)
      (uip_lit learnt_len read_j write_j : Z)
      (vseen learnt_cur : list Z) : Prop := {
    mli_idx_b  : 1 <= write_j <= read_j /\ read_j <= learnt_len <= kd.(kd_core).(kc_max_var);
    mli_len_vs : Z.of_nat (length vseen) = kd.(kd_core).(kc_max_var) + 1;
    mli_vs0    : z_nth vseen 0 0 = 0;
    mli_ib_vs  : List.Forall int_bound vseen;
    mli_len_lb : Z.of_nat (length learnt_cur) = kd.(kd_core).(kc_max_var) + 2;
    mli_ib_lb  : List.Forall int_bound learnt_cur;
    mli_lb0    : z_nth learnt_cur 0 0 = uip_lit;
    mli_lits_wf :
      let c := kd.(kd_core) in
      List.Forall (fun l =>
        CdclModel.valid_lit_n c.(kc_max_var) l /\
        elim_of_core c (SatModel.lit_var l) = false /\
        assign_of_core c l = -1 /\
        0 < vlevel_of_core c (SatModel.lit_var l) < c.(kc_level))
        (z_slice learnt_cur 1 (write_j - 1) ++
         z_slice learnt_cur read_j (learnt_len - read_j));
    mli_nodup :
      NoDup (List.map SatModel.lit_var
        (z_slice learnt_cur 1 (write_j - 1) ++
         z_slice learnt_cur read_j (learnt_len - read_j)));
    mli_seen_iff :
      forall v : Z, 1 <= v <= kd.(kd_core).(kc_max_var) ->
        (z_nth vseen v 0 <> 0 <->
         exists r : Z,
           In r (z_slice learnt_cur 1 (write_j - 1) ++
                 z_slice learnt_cur read_j (learnt_len - read_j)) /\
           SatModel.lit_var r = v);
    mli_entails :
      SatModel.entails (F_irred_of kd)
        (uip_lit :: z_slice learnt_cur 1 (write_j - 1) ++
                    z_slice learnt_cur read_j (learnt_len - read_j));
  }.

  Lemma uip_done_to_min_inv (F_orig : SatModel.cnf) (kd : KernelData)
      (vseen' learnt_cur : list Z) (learnt_len p_idx uip_lit : Z) :
    KernelInv F_orig kd ->
    let c := kd.(kd_core) in
    let N := c.(kc_max_var) in
    CdclModel.valid_lit_n N uip_lit ->
    UipCoreInv N c vseen' learnt_cur learnt_len 0 p_idx ->
    SatModel.entails (F_irred_of kd) (uip_lit :: z_slice learnt_cur 1 (learnt_len - 1)) ->
    MinLoopInv F_orig kd uip_lit learnt_len 1 1 vseen' (<[0%nat := uip_lit]> learnt_cur).
  Proof.
    intros Hinv c N Hv_uip Huci Hent.
    pose proof (cwf_vars_bnd _ _ (kinv_core F_orig kd Hinv)) as HN_b; fold c N in HN_b.
    pose proof (uci_len_lb _ _ _ _ _ _ _ Huci) as Hllb.
    pose proof (uci_llen_b _ _ _ _ _ _ _ Huci) as Hll_b.
    assert (Hib_uip : int_bound uip_lit)
      by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
    set (lb' := <[0%nat := uip_lit]> learnt_cur).
    assert (Hsl0 : z_slice lb' 1 (1 - 1) = [])
      by (replace (1 - 1) with 0 by lia; apply z_slice_0).
    assert (Hsl_rem : z_slice lb' 1 (learnt_len - 1) = z_slice learnt_cur 1 (learnt_len - 1)).
    { unfold lb'; change 0%nat with (Z.to_nat 0); apply z_slice_insert_outside; lia. }
    constructor; fold c N.
    - lia.
    - exact (uci_len_vs _ _ _ _ _ _ _ Huci).
    - exact (uci_vs0 _ _ _ _ _ _ _ Huci).
    - exact (uci_ib_vs _ _ _ _ _ _ _ Huci).
    - unfold lb'; rewrite length_insert; exact Hllb.
    - unfold lb'; apply Forall_insert_Z; [exact (uci_ib_lb _ _ _ _ _ _ _ Huci) | exact Hib_uip].
    - unfold lb'; change 0%nat with (Z.to_nat 0); apply z_nth_insert_eq; lia.
    - fold c; rewrite Hsl0 Hsl_rem /=.
      eapply List.Forall_impl; [|exact (uci_learnt_props _ _ _ _ _ _ _ Huci)].
      intros l (H1 & H2 & H3 & H4 & _); refine (conj H1 (conj H2 (conj H3 H4))).
    - rewrite Hsl0 Hsl_rem /=; exact (uci_learnt_nodup _ _ _ _ _ _ _ Huci).
    - fold N; rewrite Hsl0 Hsl_rem /=.
      intros v Hv; split.
      + intros Hnz.
        destruct (uci_seen_props _ _ _ _ _ _ _ Huci v Hv Hnz)
          as (_ & _ & Hvl_b & _ & Hlow).
        assert (Hvl_lt : vlevel_of_core c v < c.(kc_level)).
        { destruct (Z.eq_dec (vlevel_of_core c v) c.(kc_level)) as [Heq_lvl | Hne_lvl]; [|lia].
          exfalso.
          pose proof (uci_at_eq _ _ _ _ _ _ _ Huci) as Hat0.
          assert (Hin_s : In (Z.to_nat v) (seen_at_lvl c vseen')).
          { unfold seen_at_lvl; apply filter_In; split; [apply in_seq; lia|].
            replace (Z.of_nat (Z.to_nat v)) with v by lia.
            rewrite Heq_lvl Z.eqb_refl Bool.andb_true_r.
            apply negb_true_iff, Z.eqb_neq; exact Hnz. }
          destruct (seen_at_lvl c vseen'); [inversion Hin_s | cbn [length] in Hat0; lia]. }
        exists (falsified_lit_of c v); split; [exact (Hlow Hvl_lt)|].
        unfold falsified_lit_of, SatModel.lit_var.
        destruct (Z.eqb (assign_of_core c v) 1); lia.
      + intros [r [Hr_in <-]].
        pose proof (uci_learnt_props _ _ _ _ _ _ _ Huci) as Hall_l.
        rewrite List.Forall_forall in Hall_l.
        exact (proj2 (proj2 (proj2 (proj2 (Hall_l r Hr_in))))).
    - rewrite Hsl0 Hsl_rem /=; exact Hent.
  Qed.

  Lemma min_inv_elem_props (F_orig : SatModel.cnf) (kd : KernelData)
      (uip_lit learnt_len read_j write_j : Z) (vseen lb : list Z) :
    MinLoopInv F_orig kd uip_lit learnt_len read_j write_j vseen lb ->
    read_j < learnt_len ->
    let c   := kd.(kd_core) in
    let lit := z_nth lb read_j 0 in
    z_slice lb read_j (learnt_len - read_j) =
      lit :: z_slice lb (read_j + 1) (learnt_len - (read_j + 1)) /\
    CdclModel.valid_lit_n c.(kc_max_var) lit /\
    elim_of_core c (SatModel.lit_var lit) = false /\
    assign_of_core c lit = -1 /\
    0 < vlevel_of_core c (SatModel.lit_var lit) < c.(kc_level).
  Proof.
    intros Hmli Hlt c lit.
    pose proof (mli_idx_b _ _ _ _ _ _ _ _ Hmli) as Hidx.
    pose proof (mli_len_lb _ _ _ _ _ _ _ _ Hmli) as Hllb.
    assert (Hcons : z_slice lb read_j (learnt_len - read_j) =
                    lit :: z_slice lb (read_j + 1) (learnt_len - (read_j + 1))).
    { replace (learnt_len - (read_j + 1)) with ((learnt_len - read_j) - 1) by lia.
      exact (z_slice_cons lb read_j (learnt_len - read_j) ltac:(lia) ltac:(lia) ltac:(lia)). }
    pose proof (mli_lits_wf _ _ _ _ _ _ _ _ Hmli) as Hwf_l; cbv zeta in Hwf_l; fold c in Hwf_l.
    rewrite Hcons List.Forall_app in Hwf_l.
    destruct Hwf_l as [_ Hwf_rem].
    inversion Hwf_rem as [|? ? Hlit_p _]; subst.
    refine (conj Hcons Hlit_p).
  Qed.

  Lemma min_inv_keep (F_orig : SatModel.cnf) (kd : KernelData)
      (uip_lit learnt_len read_j write_j : Z) (vseen lb : list Z) :
    MinLoopInv F_orig kd uip_lit learnt_len read_j write_j vseen lb ->
    read_j < learnt_len ->
    let lit := z_nth lb read_j 0 in
    let lb' := <[Z.to_nat write_j := lit]> lb in
    MinLoopInv F_orig kd uip_lit learnt_len (read_j + 1) (write_j + 1) vseen lb'.
  Proof.
    intros Hmli Hlt lit lb'.
    pose proof (mli_idx_b _ _ _ _ _ _ _ _ Hmli) as Hidx.
    pose proof (mli_len_lb _ _ _ _ _ _ _ _ Hmli) as Hllb.
    pose proof (mli_ib_lb _ _ _ _ _ _ _ _ Hmli) as Hib_lb.
    destruct (min_inv_elem_props F_orig kd uip_lit learnt_len read_j write_j vseen lb Hmli Hlt)
      as [Hrem_cons _]; fold lit in Hrem_cons.
    assert (Hib_lit : int_bound lit)
      by (unfold lit; eapply Forall_z_nth; [exact Hib_lb | lia]).
    assert (Hkept' : z_slice lb' 1 ((write_j + 1) - 1) = z_slice lb 1 (write_j - 1) ++ [lit]).
    { replace ((write_j + 1) - 1) with ((write_j - 1) + 1) by lia.
      rewrite (z_slice_snoc lb' 1 (write_j - 1) lit ltac:(lia) ltac:(lia)).
      - rewrite z_slice_insert_outside; [reflexivity | lia..].
      - replace (1 + (write_j - 1)) with write_j by lia.
        unfold lb'; apply list_lookup_insert_eq; lia. }
    assert (Hrem' : z_slice lb' (read_j + 1) (learnt_len - (read_j + 1)) =
                    z_slice lb (read_j + 1) (learnt_len - (read_j + 1))).
    { unfold lb'; apply z_slice_insert_outside; lia. }
    assert (Hlist_eq :
      z_slice lb' 1 ((write_j + 1) - 1) ++ z_slice lb' (read_j + 1) (learnt_len - (read_j + 1)) =
      z_slice lb 1 (write_j - 1) ++ z_slice lb read_j (learnt_len - read_j)).
    { rewrite Hkept' Hrem' -app_assoc /= -Hrem_cons; reflexivity. }
    constructor.
    - lia.
    - exact (mli_len_vs _ _ _ _ _ _ _ _ Hmli).
    - exact (mli_vs0 _ _ _ _ _ _ _ _ Hmli).
    - exact (mli_ib_vs _ _ _ _ _ _ _ _ Hmli).
    - unfold lb'; rewrite length_insert; exact Hllb.
    - unfold lb'; apply Forall_insert_Z; [exact Hib_lb | exact Hib_lit].
    - unfold lb'; rewrite z_nth_insert_ne; [exact (mli_lb0 _ _ _ _ _ _ _ _ Hmli) | lia..].
    - cbv zeta; rewrite Hlist_eq; exact (mli_lits_wf _ _ _ _ _ _ _ _ Hmli).
    - rewrite Hlist_eq; exact (mli_nodup _ _ _ _ _ _ _ _ Hmli).
    - intros v Hv; rewrite Hlist_eq; exact (mli_seen_iff _ _ _ _ _ _ _ _ Hmli v Hv).
    - rewrite Hlist_eq; exact (mli_entails _ _ _ _ _ _ _ _ Hmli).
  Qed.

  Lemma min_inv_drop (F_orig : SatModel.cnf) (kd : KernelData)
      (uip_lit learnt_len read_j write_j : Z) (vseen lb : list Z) :
    KernelInv F_orig kd ->
    kd.(kd_core).(kc_unsat) = false ->
    MinLoopInv F_orig kd uip_lit learnt_len read_j write_j vseen lb ->
    read_j < learnt_len ->
    let c    := kd.(kd_core) in
    let db   := kd.(kd_db) in
    let lit  := z_nth lb read_j 0 in
    let rv   := SatModel.lit_var lit in
    let rcid := vreason_of_core c rv in
    0 <= rcid < db.(kdb_num_clauses) ->
    z_nth db.(l_cl_garb) rcid 1 = 0 ->
    (forall q : Z, In q (clause_of_db db rcid) -> q <> -lit ->
       vlevel_of_core c (SatModel.lit_var q) = 0 \/
       z_nth vseen (SatModel.lit_var q) 0 <> 0) ->
    MinLoopInv F_orig kd uip_lit learnt_len (read_j + 1) write_j (<[Z.to_nat rv := 0]> vseen) lb.
  Proof.
    intros Hinv Hnu Hmli Hlt c db lit rv rcid Hrc_bnd Hrc_g Hred.
    set (N := c.(kc_max_var)) in *.
    pose proof (kinv_core F_orig kd Hinv) as Hcwf; fold c db in Hcwf.
    pose proof (kinv_db   F_orig kd Hinv) as Hdbwf; fold c db N in Hdbwf.
    destruct (ksi_active F_orig kd (kinv_sem F_orig kd Hinv) Hnu) as [_ [_ Hreas]];
      unfold ReasonInv in Hreas; fold c db in Hreas.
    pose proof (mli_idx_b _ _ _ _ _ _ _ _ Hmli) as Hidx; fold c N in Hidx.
    pose proof (mli_len_vs _ _ _ _ _ _ _ _ Hmli) as Hlvs; fold c N in Hlvs.
    destruct (min_inv_elem_props F_orig kd uip_lit learnt_len read_j write_j vseen lb Hmli Hlt)
      as [Hrem_cons [Hv_lit [Hel_lit [Ha_lit Hlvl_lit]]]]; fold c N lit rv in Hrem_cons, Hv_lit, Hel_lit, Ha_lit, Hlvl_lit.
    pose proof (CdclModel.valid_lit_n_var _ _ Hv_lit) as Hrv_b; fold rv in Hrv_b.
    set (kept := z_slice lb 1 (write_j - 1)).
    set (rem_tl := z_slice lb (read_j + 1) (learnt_len - (read_j + 1))).
    set (S_rest := kept ++ rem_tl).
    set (vseen' := <[Z.to_nat rv := 0]> vseen).
    pose proof (mli_lits_wf _ _ _ _ _ _ _ _ Hmli) as Hwf_all; cbv zeta in Hwf_all; fold c N kept in Hwf_all.
    rewrite Hrem_cons List.Forall_app in Hwf_all.
    destruct Hwf_all as [Hwf_k Hwf_lr].
    inversion Hwf_lr as [|? ? _ Hwf_tl]; subst; fold rem_tl in Hwf_tl.
    assert (Hwf_rest : List.Forall (fun l =>
      CdclModel.valid_lit_n N l /\
      elim_of_core c (SatModel.lit_var l) = false /\
      assign_of_core c l = -1 /\
      0 < vlevel_of_core c (SatModel.lit_var l) < c.(kc_level)) S_rest)
      by (unfold S_rest; apply List.Forall_app; refine (conj Hwf_k Hwf_tl)).
    pose proof (mli_nodup _ _ _ _ _ _ _ _ Hmli) as Hnd_all; fold kept in Hnd_all.
    rewrite Hrem_cons map_app in Hnd_all.
    cbn [List.map] in Hnd_all; fold rv rem_tl in Hnd_all.
    apply NoDup_app_iff_In in Hnd_all as (Hnd_k & Hdisj_k & Hnd_lr).
    inversion Hnd_lr as [|? ? Hrv_nin_tl Hnd_tl]; subst.
    assert (Hrv_nin_rest : ~ In rv (List.map SatModel.lit_var S_rest)).
    { unfold S_rest; rewrite map_app; intros Hin; apply in_app_or in Hin as [Hk | Htl];
        [exact (Hdisj_k rv Hk (or_introl eq_refl)) | exact (Hrv_nin_tl Htl)]. }
    assert (Hnd_rest : NoDup (List.map SatModel.lit_var S_rest)).
    { unfold S_rest; rewrite map_app; apply NoDup_app_iff_In.
      split; [exact Hnd_k | split; [intros x Hx Hy; exact (Hdisj_k x Hx (or_intror Hy)) | exact Hnd_tl]]. }
    assert (Hseen_iff' : forall v : Z, 1 <= v <= N ->
      (z_nth vseen' v 0 <> 0 <-> exists r : Z, In r S_rest /\ SatModel.lit_var r = v)).
    { intros v Hv.
      destruct (Z.eq_dec v rv) as [-> | Hne].
      - unfold vseen'; rewrite z_nth_insert_eq; [|lia].
        split; [intros Hbad; congruence | intros [r [Hr Hvar]]; exfalso; apply Hrv_nin_rest; rewrite -Hvar; exact (in_map SatModel.lit_var S_rest r Hr)].
      - unfold vseen'; rewrite z_nth_insert_ne; [|lia..].
        pose proof (mli_seen_iff _ _ _ _ _ _ _ _ Hmli v Hv) as Hiff0; fold kept in Hiff0.
        rewrite Hrem_cons in Hiff0.
        split.
        + intros Hnz; apply Hiff0 in Hnz as [r [Hr Hvar]].
          exists r; split; [|exact Hvar].
          unfold S_rest; apply in_app_or in Hr as [Hk | [-> | Htl]];
            [apply in_or_app; left; exact Hk | exfalso; exact (Hne (eq_sym Hvar)) | apply in_or_app; right; exact Htl].
        + intros [r [Hr Hvar]]; apply Hiff0; exists r; split; [|exact Hvar].
          unfold S_rest in Hr; apply in_app_or in Hr as [Hk | Htl];
            [apply in_or_app; left; exact Hk | apply in_or_app; right; right; exact Htl]. }
    assert (Hent_reord : SatModel.entails (F_irred_of kd) (uip_lit :: lit :: S_rest)).
    { eapply CdclModel.clause_incl_entails; [|exact (mli_entails _ _ _ _ _ _ _ _ Hmli)].
      fold kept; rewrite Hrem_cons; intros x [<- | Hx]; [left; reflexivity|].
      apply in_app_or in Hx as [Hk | [<- | Htl]].
      - right; right; unfold S_rest; apply in_or_app; left; exact Hk.
      - right; left; reflexivity.
      - right; right; unfold S_rest; apply in_or_app; right; exact Htl. }
    assert (Ha_rv : assign_of_core c rv <> 0).
    { destruct (cwf_vals_sym _ _ Hcwf lit Hv_lit) as [_ Hsy]; unfold rv, SatModel.lit_var;
        destruct Hv_lit; destruct (Z_lt_ge_dec 0 lit);
        [replace (Z.abs lit) with lit by lia; lia | replace (Z.abs lit) with (-lit) by lia; lia]. }
    destruct (cwf_assigned_on_trail _ _ Hcwf rv Hrv_b Ha_rv) as [_ [Hvt_rv Htr_rv]].
    set (ilit := vtrail_of_core c rv) in *.
    assert (Htr_nlit : z_nth c.(l_trail) ilit 0 = -lit).
    { rewrite (z_nth_lookup _ _ 0 _ (proj1 Hvt_rv) Htr_rv).
      destruct (cwf_vals_sym _ _ Hcwf lit Hv_lit) as [_ Hsy]; unfold rv, SatModel.lit_var;
        destruct Hv_lit; destruct (Z_lt_ge_dec 0 lit);
        [replace (Z.abs lit) with lit by lia; rewrite Ha_lit /=; reflexivity |
         replace (Z.abs lit) with (-lit) by lia; rewrite Hsy Ha_lit /=; lia]. }
    pose proof (Hreas ilit Hvt_rv ltac:(rewrite Htr_nlit;
      replace (SatModel.lit_var (-lit)) with rv by (unfold rv, SatModel.lit_var; lia); lia)) as Hr_inv.
    cbv zeta in Hr_inv; fold c db in Hr_inv; rewrite Htr_nlit in Hr_inv.
    replace (SatModel.lit_var (-lit)) with rv in Hr_inv by (unfold rv, SatModel.lit_var; lia).
    fold rcid in Hr_inv; replace (0 <=? rcid) with true in Hr_inv by lia.
    destruct Hr_inv as [_ [_ [_ Hrc_others]]].
    assert (Hent_drop : SatModel.entails (F_irred_of kd) (uip_lit :: S_rest)).
    { apply (lit_redundant_drop_sound F_orig kd uip_lit lit S_rest
               Hinv Hnu Hv_lit Ha_lit Hrc_bnd Hrc_g).
      - intros q Hq_in Hq_ne.
        destruct (Hred q Hq_in Hq_ne) as [Hlvl0 | Hq_nz]; [left; exact Hlvl0 | right].
        destruct (dbwf_active _ _ _ Hdbwf rcid Hrc_bnd Hrc_g) as [_ [_ [_ Hrc_v]]].
        rewrite List.Forall_forall in Hrc_v.
        pose proof (CdclModel.valid_lit_n_var _ _ (proj1 (Hrc_v q Hq_in))) as Hqv_b.
        pose proof (proj2 (Hrc_others q Hq_in Hq_ne)) as Hvt_lt.
        assert (Hqv_ne_rv : SatModel.lit_var q <> rv)
          by (intros Heq_v; rewrite Heq_v in Hvt_lt; unfold ilit in Hvt_lt; lia).
        apply (proj1 (Hseen_iff' (SatModel.lit_var q) Hqv_b)).
        unfold vseen'; rewrite z_nth_insert_ne; [exact Hq_nz | lia..].
      - eapply List.Forall_impl; [|exact Hwf_rest].
        intros r (H1 & _ & H3 & _); refine (conj H1 H3).
      - exact Hent_reord. }
    constructor; fold c N kept rem_tl S_rest vseen'.
    - lia.
    - unfold vseen'; rewrite length_insert; exact Hlvs.
    - unfold vseen'; rewrite z_nth_insert_ne; [exact (mli_vs0 _ _ _ _ _ _ _ _ Hmli) | lia..].
    - unfold vseen'; apply Forall_insert_Z; [exact (mli_ib_vs _ _ _ _ _ _ _ _ Hmli) | exact int_bound_0].
    - exact (mli_len_lb _ _ _ _ _ _ _ _ Hmli).
    - exact (mli_ib_lb _ _ _ _ _ _ _ _ Hmli).
    - exact (mli_lb0 _ _ _ _ _ _ _ _ Hmli).
    - exact Hwf_rest.
    - exact Hnd_rest.
    - exact Hseen_iff'.
    - exact Hent_drop.
  Qed.

  Lemma clear_vseen_all_zero (N learnt_len' : Z) (vs_min vs_fin lb_min : list Z) :
    0 <= N ->
    1 <= learnt_len' <= N ->
    Z.of_nat (length vs_fin) = N + 1 ->
    Z.of_nat (length lb_min) = N + 2 ->
    z_nth vs_fin 0 0 = 0 ->
    (forall v : Z, 1 <= v <= N ->
       z_nth vs_min v 0 <> 0 ->
       exists r : Z, In r (z_slice lb_min 1 (learnt_len' - 1)) /\ SatModel.lit_var r = v) ->
    (forall v : Z, 1 <= v <= N -> z_nth vs_fin v 0 <> 0 -> z_nth vs_min v 0 <> 0) ->
    (forall j : Z, 1 <= j < learnt_len' ->
       z_nth vs_fin (SatModel.lit_var (z_nth lb_min j 0)) 0 = 0) ->
    List.Forall (eq 0) vs_fin.
  Proof.
    intros HN Hll Hlvs Hllb Hvs0 Hiff Hsub Hclr.
    apply List.Forall_forall; intros x Hx.
    apply In_iff_lookup in Hx as [i Hi].
    pose proof (lookup_lt_Some _ _ _ Hi) as Hi_lt.
    assert (Hzx : z_nth vs_fin (Z.of_nat i) 0 = x)
      by (unfold z_nth; rewrite Nat2Z.id Hi; reflexivity).
    symmetry; rewrite -Hzx.
    destruct (Nat.eq_dec i 0%nat) as [-> | Hi_pos]; [exact Hvs0|].
    assert (Hv_b : 1 <= Z.of_nat i <= N) by lia.
    destruct (Z.eq_dec (z_nth vs_fin (Z.of_nat i) 0) 0) as [Hz0 | Hnz]; [exact Hz0|].
    exfalso.
    destruct (Hiff (Z.of_nat i) Hv_b (Hsub (Z.of_nat i) Hv_b Hnz)) as [r [Hr_in Hvar_r]].
    destruct (z_slice_in_lookup lb_min 1 (learnt_len' - 1) r ltac:(lia) ltac:(lia) Hr_in)
      as [k [Hk_b Hk_lk]].
    assert (Hr_eq : z_nth lb_min (1 + k) 0 = r) by (apply z_nth_lookup; [lia | exact Hk_lk]).
    pose proof (Hclr (1 + k) ltac:(lia)) as Hclr_k.
    rewrite Hr_eq Hvar_r in Hclr_k; congruence.
  Qed.

  Lemma bt_lvl_swap_props (F_orig : SatModel.cnf) (kd : KernelData)
      (uip_lit learnt_len' bt_lvl : Z) (lb_min lb_fin : list Z) :
    let c := kd.(kd_core) in
    let N := c.(kc_max_var) in
    1 <= c.(kc_level) ->
    1 <= learnt_len' <= N ->
    Z.of_nat (length lb_min) = N + 2 ->
    List.Forall int_bound lb_min ->
    z_nth lb_min 0 0 = uip_lit ->
    List.Forall (fun l =>
      CdclModel.valid_lit_n N l /\
      elim_of_core c (SatModel.lit_var l) = false /\
      assign_of_core c l = -1 /\
      0 < vlevel_of_core c (SatModel.lit_var l) < c.(kc_level))
      (z_slice lb_min 1 (learnt_len' - 1)) ->
    SatModel.entails (F_irred_of kd) (uip_lit :: z_slice lb_min 1 (learnt_len' - 1)) ->
    ((learnt_len' = 1 /\ bt_lvl = 0 /\ lb_fin = lb_min) \/
     (2 <= learnt_len' /\
      exists best_idx : Z,
        1 <= best_idx < learnt_len' /\
        bt_lvl = vlevel_of_core c (SatModel.lit_var (z_nth lb_min best_idx 0)) /\
        (forall i : Z, 1 <= i < learnt_len' ->
           vlevel_of_core c (SatModel.lit_var (z_nth lb_min i 0)) <= bt_lvl) /\
        (lb_fin = lb_min \/
         lb_fin = <[Z.to_nat best_idx := z_nth lb_min 1 0]>
                    (<[1%nat := z_nth lb_min best_idx 0]> lb_min)))) ->
    0 <= bt_lvl < c.(kc_level) /\
    (learnt_len' = 1 -> bt_lvl = 0) /\
    Z.of_nat (length lb_fin) = N + 2 /\
    List.Forall int_bound lb_fin /\
    z_nth lb_fin 0 0 = uip_lit /\
    List.Forall (fun l =>
      CdclModel.valid_lit_n N l /\
      elim_of_core c (SatModel.lit_var l) = false /\
      assign_of_core c l = -1 /\
      vlevel_of_core c (SatModel.lit_var l) <= bt_lvl)
      (z_slice lb_fin 1 (learnt_len' - 1)) /\
    SatModel.entails (F_irred_of kd) (uip_lit :: z_slice lb_fin 1 (learnt_len' - 1)).
  Proof.
    intros c N Hlvl_pos Hll Hllb Hib_lb Hlb0 Hwf_min Hent_min Hcases.
    destruct Hcases as [[-> [-> ->]] | [Hll_ge2 [best_idx [Hb_rng [Hbt_eq [Hbt_max Hlb_or]]]]]].
    - replace (1 - 1) with 0 in * by lia; rewrite !z_slice_0 in Hent_min *.
      split; [lia | split; [intros _; reflexivity | split; [exact Hllb |
        split; [exact Hib_lb | split; [exact Hlb0 | split; [constructor | exact Hent_min]]]]]].
    - assert (Hbest_in : In (z_nth lb_min best_idx 0) (z_slice lb_min 1 (learnt_len' - 1))).
      { apply (lookup_in_z_slice lb_min 1 (learnt_len' - 1) (best_idx - 1)); [lia | lia |].
        replace (1 + (best_idx - 1)) with best_idx by lia.
        apply lookup_lt_z_nth; lia. }
      pose proof Hwf_min as Hwf_f; rewrite List.Forall_forall in Hwf_f.
      destruct (Hwf_f _ Hbest_in) as (_ & _ & _ & Hbt_lvl_b).
      rewrite -Hbt_eq in Hbt_lvl_b.
      assert (Hwf_ub : List.Forall (fun l =>
        CdclModel.valid_lit_n N l /\
        elim_of_core c (SatModel.lit_var l) = false /\
        assign_of_core c l = -1 /\
        vlevel_of_core c (SatModel.lit_var l) <= bt_lvl)
        (z_slice lb_min 1 (learnt_len' - 1))).
      { apply List.Forall_forall; intros q Hq.
        destruct (Hwf_f q Hq) as (H1 & H2 & H3 & _).
        destruct (z_slice_in_lookup lb_min 1 (learnt_len' - 1) q ltac:(lia) ltac:(lia) Hq)
          as [k [Hk_b Hk_lk]].
        assert (Hq_eq : z_nth lb_min (1 + k) 0 = q) by (apply z_nth_lookup; [lia | exact Hk_lk]).
        pose proof (Hbt_max (1 + k) ltac:(lia)) as Hub_k; rewrite Hq_eq in Hub_k.
        refine (conj H1 (conj H2 (conj H3 Hub_k))). }
      destruct Hlb_or as [-> | ->].
      + split; [lia | split; [lia | split; [exact Hllb | split; [exact Hib_lb |
          split; [exact Hlb0 | refine (conj Hwf_ub Hent_min)]]]]].
      + assert (Hib1 : int_bound (z_nth lb_min 1 0))
          by (eapply Forall_z_nth; [exact Hib_lb | lia]).
        assert (Hibb : int_bound (z_nth lb_min best_idx 0))
          by (eapply Forall_z_nth; [exact Hib_lb | lia]).
        destruct (z_slice_swap_incl lb_min 1 (learnt_len' - 1) 0 (best_idx - 1)
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
          as [Hincl1 Hincl2].
        cbv zeta in Hincl1, Hincl2.
        replace (1 + 0) with 1 in Hincl1, Hincl2 by lia.
        replace (1 + (best_idx - 1)) with best_idx in Hincl1, Hincl2 by lia.
        change (Z.to_nat 1) with 1%nat in Hincl1, Hincl2.
        split; [lia | split; [lia | split; [rewrite !length_insert; exact Hllb | split]]].
        * apply Forall_insert_Z; [apply Forall_insert_Z; [exact Hib_lb | exact Hibb] | exact Hib1].
        * split.
          -- rewrite z_nth_insert_ne; [|lia..].
             change (<[1%nat := z_nth lb_min best_idx 0]> lb_min)
               with (<[Z.to_nat 1 := z_nth lb_min best_idx 0]> lb_min).
             rewrite z_nth_insert_ne; [exact Hlb0 | lia..].
          -- split.
             ++ rewrite !List.Forall_forall in Hwf_ub *.
                intros q Hq; exact (Hwf_ub q (Hincl1 q Hq)).
             ++ eapply CdclModel.clause_incl_entails; [|exact Hent_min].
                intros q [<- | Hq]; [left; reflexivity | right; exact (Hincl2 q Hq)].
  Qed.

  Lemma kernel_set_unsat_preserves_inv (F_orig : SatModel.cnf) (kd : KernelData) :
    KernelInv F_orig kd ->
    SatModel.unsatisfiable F_orig ->
    let c0 := kd.(kd_core) in
    let c' := {| kc_max_var         := c0.(kc_max_var);
                 kc_unsat           := true;
                 kc_level           := c0.(kc_level);
                 kc_trail_sz        := c0.(kc_trail_sz);
                 kc_propagated      := c0.(kc_propagated);
                 kc_eliminated_vars := c0.(kc_eliminated_vars);
                 p_vals    := c0.(p_vals);    l_vals    := c0.(l_vals);
                 p_vlevel  := c0.(p_vlevel);  l_vlevel  := c0.(l_vlevel);
                 p_vtrail  := c0.(p_vtrail);  l_vtrail  := c0.(l_vtrail);
                 p_vreason := c0.(p_vreason); l_vreason := c0.(l_vreason);
                 p_vphase  := c0.(p_vphase);  l_vphase  := c0.(l_vphase);
                 p_velim   := c0.(p_velim);   l_velim   := c0.(l_velim);
                 p_trail   := c0.(p_trail);   l_trail   := c0.(l_trail);
                 p_control := c0.(p_control); l_control := c0.(l_control) |} in
    let kd' := {| kd_core  := c';
                  kd_heur  := kd.(kd_heur);
                  kd_db    := kd.(kd_db);
                  kd_watch := kd.(kd_watch);
                  kd_occ   := kd.(kd_occ);
                  kd_ext   := kd.(kd_ext) |} in
    KernelInv F_orig kd'.
  Proof.
    intros Hinv Hunsat c0 c' kd'.
    pose proof (kinv_core F_orig kd Hinv) as Hcwf0; fold c0 in Hcwf0.
    assert (Hcwf' : CoreWF kd.(kd_db).(kdb_num_clauses) c').
    { destruct Hcwf0; constructor; simpl in *; assumption. }
    constructor; simpl;
      [exact Hcwf' |
       exact (kinv_heur F_orig kd Hinv) |
       exact (kinv_db F_orig kd Hinv) |
       exact (kinv_watch F_orig kd Hinv) |
       exact (kinv_occ F_orig kd Hinv) |
       exact (kinv_ext F_orig kd Hinv) |].
    constructor; simpl; [intros _; exact Hunsat | intros Hbad; discriminate].
  Qed.

  Lemma analyze_heur_update_inv (F_orig : SatModel.cnf) (kd1 : KernelData)
      (tick_fin cur_stamp : Z) (vs_fin vact_fin ls_fin lb_fin : list Z) :
    KernelInv F_orig kd1 ->
    let N  := kd1.(kd_core).(kc_max_var) in
    let h0 := kd1.(kd_heur) in
    0 <= tick_fin <= 1000000001 ->
    0 <= cur_stamp <= 1000000001 ->
    Z.of_nat (length vs_fin) = N + 1 ->
    List.Forall (eq 0) vs_fin ->
    Z.of_nat (length vact_fin) = N + 1 ->
    List.Forall (fun a => 0 <= a <= 1000000001) vact_fin ->
    Z.of_nat (length ls_fin) = N + 1 ->
    List.Forall int_bound ls_fin ->
    Z.of_nat (length lb_fin) = N + 2 ->
    List.Forall int_bound lb_fin ->
    let h_fin := {| kh_conflicts     := h0.(kh_conflicts);
                    kh_restart_idx   := h0.(kh_restart_idx);
                    kh_next_restart  := h0.(kh_next_restart);
                    kh_next_reduce   := h0.(kh_next_reduce);
                    kh_next_inprobe  := h0.(kh_next_inprobe);
                    kh_restarts_rem  := h0.(kh_restarts_rem);
                    kh_bump_tick     := tick_fin;
                    kh_stamp_counter := cur_stamp;
                    p_vseen  := h0.(p_vseen);  l_vseen  := vs_fin;
                    p_vact   := h0.(p_vact);   l_vact   := vact_fin;
                    p_lstamp := h0.(p_lstamp); l_lstamp := ls_fin;
                    p_learnt := h0.(p_learnt); l_learnt := lb_fin |} in
    let kd_h := {| kd_core  := kd1.(kd_core);
                   kd_heur  := h_fin;
                   kd_db    := kd1.(kd_db);
                   kd_watch := kd1.(kd_watch);
                   kd_occ   := kd1.(kd_occ);
                   kd_ext   := kd1.(kd_ext) |} in
    F_irred_of kd_h = F_irred_of kd1 /\
    KernelInv F_orig kd_h.
  Proof.
    intros Hinv1 N h0 Htick Hstmp Hlvs Hzvs Hlvact Hibvact Hlls Hibls Hllb Hiblb h_fin kd_h.
    pose proof (kinv_heur F_orig kd1 Hinv1) as Hhwf0; fold N h0 in Hhwf0.
    split; [reflexivity|].
    constructor; simpl;
      [exact (kinv_core F_orig kd1 Hinv1) | |
       exact (kinv_db F_orig kd1 Hinv1) |
       exact (kinv_watch F_orig kd1 Hinv1) |
       exact (kinv_occ F_orig kd1 Hinv1) |
       exact (kinv_ext F_orig kd1 Hinv1) |
       destruct (kinv_sem F_orig kd1 Hinv1) as [Hku Hka]; constructor; [exact Hku | unfold F_irred_of, active_irred_clauses, clause_of_db, ReasonInv in *; exact Hka]].
    constructor; simpl;
      [exact (hwf_confl_bnd _ _ Hhwf0) |
       exact (hwf_ridx_bnd _ _ Hhwf0) |
       exact (hwf_nres_bnd _ _ Hhwf0) |
       exact (hwf_nred_bnd _ _ Hhwf0) |
       exact (hwf_ninp_bnd _ _ Hhwf0) |
       exact (hwf_rrem_bnd _ _ Hhwf0) |
       exact Htick | exact Hstmp |
       exact Hlvs | exact Hlvact | exact Hlls | exact Hllb |
       exact Hzvs | exact Hibvact | exact Hibls | exact Hiblb].
  Qed.

  Lemma level_counts_of_ext (c1 c2 : CoreData) (d : nat) :
    c1.(kc_trail_sz) = c2.(kc_trail_sz) ->
    c1.(l_trail) = c2.(l_trail) ->
    (forall v : Z, vlevel_of_core c1 v = vlevel_of_core c2 v) ->
    level_counts_of c1 d = level_counts_of c2 d.
  Proof.
    intros Htsz Htr Hvl.
    unfold level_counts_of, trail_list.
    rewrite Htsz Htr.
    f_equal; apply filter_ext_in; intros x _; rewrite Hvl; reflexivity.
  Qed.

  Lemma analyze_bt_post_props (F_orig : SatModel.cnf) (kd_h : KernelData)
      (uip_lit learnt_len' bt_lvl : Z) (lb_fin : list Z) (c_bt : CoreData) :
    KernelInv F_orig kd_h ->
    kd_h.(kd_core).(kc_unsat) = false ->
    let c1 := kd_h.(kd_core) in
    let N  := c1.(kc_max_var) in
    0 <= bt_lvl < c1.(kc_level) ->
    CdclModel.valid_lit_n N uip_lit ->
    elim_of_core c1 (SatModel.lit_var uip_lit) = false ->
    vlevel_of_core c1 (SatModel.lit_var uip_lit) = c1.(kc_level) ->
    List.Forall (fun l =>
      CdclModel.valid_lit_n N l /\
      elim_of_core c1 (SatModel.lit_var l) = false /\
      assign_of_core c1 l = -1 /\
      vlevel_of_core c1 (SatModel.lit_var l) <= bt_lvl)
      (z_slice lb_fin 1 (learnt_len' - 1)) ->
    SatModel.entails (F_irred_of kd_h) (uip_lit :: z_slice lb_fin 1 (learnt_len' - 1)) ->
    CoreWF kd_h.(kd_db).(kdb_num_clauses) c_bt ->
    c_bt.(kc_max_var) = N ->
    c_bt.(kc_unsat) = c1.(kc_unsat) ->
    c_bt.(kc_level) = bt_lvl ->
    (forall v : Z, elim_of_core c_bt v = elim_of_core c1 v) ->
    (forall v : Z, vlevel_of_core c_bt v = vlevel_of_core c1 v) ->
    level0_trail_lits c_bt = level0_trail_lits c1 ->
    (bt_lvl < c1.(kc_level) ->
       c_bt.(kc_trail_sz) = control_of_core c1 (bt_lvl + 1) /\
       (forall idx : Z, 0 <= idx < c_bt.(kc_trail_sz) ->
          z_nth c_bt.(l_trail) idx 0 = z_nth c1.(l_trail) idx 0 /\
          vreason_of_core c_bt (SatModel.lit_var (z_nth c1.(l_trail) idx 0)) =
          vreason_of_core c1 (SatModel.lit_var (z_nth c1.(l_trail) idx 0)) /\
          control_of_core c_bt (vlevel_of_core c1 (SatModel.lit_var (z_nth c1.(l_trail) idx 0))) =
          control_of_core c1 (vlevel_of_core c1 (SatModel.lit_var (z_nth c1.(l_trail) idx 0)))) /\
       (forall l : Z, CdclModel.valid_lit_n N l ->
          assign_of_core c1 l <> 0 ->
          vtrail_of_core c1 (SatModel.lit_var l) < c_bt.(kc_trail_sz) ->
          assign_of_core c_bt l = assign_of_core c1 l /\
          vtrail_of_core c_bt (SatModel.lit_var l) = vtrail_of_core c1 (SatModel.lit_var l))) ->
    let kd_bt := {| kd_core  := c_bt;
                    kd_heur  := kd_h.(kd_heur);
                    kd_db    := kd_h.(kd_db);
                    kd_watch := kd_h.(kd_watch);
                    kd_occ   := kd_h.(kd_occ);
                    kd_ext   := kd_h.(kd_ext) |} in
    KernelInv F_orig kd_bt /\
    c_bt.(kc_unsat) = false /\
    elim_of_core c_bt (SatModel.lit_var uip_lit) = false /\
    assign_of_core c_bt uip_lit = 0 /\
    List.Forall (fun q =>
      CdclModel.valid_lit_n N q /\
      elim_of_core c_bt (SatModel.lit_var q) = false /\
      assign_of_core c_bt q = -1 /\
      vlevel_of_core c_bt (SatModel.lit_var q) <= bt_lvl)
      (z_slice lb_fin 1 (learnt_len' - 1)) /\
    SatModel.entails (F_irred_of kd_bt) (uip_lit :: z_slice lb_fin 1 (learnt_len' - 1)).
  Proof.
    intros Hinv_h Hnu_h c1 N Hbt_b Hv_u Hel_u Hlvl_u Hwf_sl Hent_h
           Hcwf_bt Hmv_bt Hu_bt Hl_bt Hel_bt Hvl_bt Hl0_bt Hlt_spec kd_bt.
    pose proof (kinv_core F_orig kd_h Hinv_h) as Hcwf1; fold c1 in Hcwf1.
    destruct (kernel_backtrack_preserves_inv F_orig kd_h bt_lvl c_bt
                Hinv_h ltac:(unfold c1 in *; lia) (or_intror (proj2 Hbt_b))
                Hcwf_bt Hmv_bt Hu_bt Hl_bt Hel_bt Hvl_bt Hl0_bt Hlt_spec)
      as [HF_bt Hinv_bt]; fold kd_bt in HF_bt, Hinv_bt.
    assert (Ha_u0 : assign_of_core c_bt uip_lit = 0).
    { destruct (Z.eq_dec (assign_of_core c_bt uip_lit) 0) as [Hz0 | Hnz]; [exact Hz0|].
      exfalso.
      destruct (cwf_assigned_vlevel_le _ c_bt uip_lit Hcwf_bt (ltac:(rewrite Hmv_bt; exact Hv_u)) Hnz)
        as [_ Hlv_le].
      rewrite Hvl_bt Hl_bt Hlvl_u in Hlv_le; lia. }
    destruct (Hlt_spec (proj2 Hbt_b)) as [Htsz_bt [_ Hass_pres]].
    destruct (cwf_control_levels _ _ Hcwf1 (bt_lvl + 1) ltac:(lia)) as [_ [_ Hctrl_iff]].
    assert (Hwf_sl_bt : List.Forall (fun q =>
      CdclModel.valid_lit_n N q /\
      elim_of_core c_bt (SatModel.lit_var q) = false /\
      assign_of_core c_bt q = -1 /\
      vlevel_of_core c_bt (SatModel.lit_var q) <= bt_lvl)
      (z_slice lb_fin 1 (learnt_len' - 1))).
    { eapply List.Forall_impl; [|exact Hwf_sl].
      intros q (Hvq & Helq & Haq & Hvlq).
      rewrite Hel_bt Hvl_bt.
      refine (conj Hvq (conj Helq (conj _ Hvlq))).
      destruct (cwf_assigned_vlevel_le _ c1 q Hcwf1 Hvq ltac:(lia)) as [Hvt_q _].
      pose proof (CdclModel.valid_lit_n_var _ _ Hvq) as Hqv_b.
      assert (Ha_qv : assign_of_core c1 (SatModel.lit_var q) <> 0).
      { destruct (cwf_vals_sym _ _ Hcwf1 q Hvq) as [_ Hsy]; unfold SatModel.lit_var;
          destruct Hvq; destruct (Z_lt_ge_dec 0 q);
          [replace (Z.abs q) with q by lia; lia | replace (Z.abs q) with (-q) by lia; lia]. }
      destruct (cwf_assigned_on_trail _ _ Hcwf1 _ Hqv_b Ha_qv) as [_ [_ Htr_qv]].
      assert (Hvt_lt : vtrail_of_core c1 (SatModel.lit_var q) < c_bt.(kc_trail_sz)).
      { rewrite Htsz_bt; apply (proj2 (Hctrl_iff _ Hvt_q)).
        rewrite (z_nth_lookup _ _ 0 _ (proj1 Hvt_q) Htr_qv).
        assert (Hvq_eq : SatModel.lit_var (if assign_of_core c1 (SatModel.lit_var q) =? 1
                                           then SatModel.lit_var q else - SatModel.lit_var q) =
                         SatModel.lit_var q)
          by (destruct (assign_of_core c1 (SatModel.lit_var q) =? 1); unfold SatModel.lit_var; lia).
        rewrite Hvq_eq; lia. }
      rewrite (proj1 (Hass_pres q Hvq ltac:(lia) Hvt_lt)); exact Haq. }
    rewrite HF_bt Hel_bt Hu_bt.
    refine (conj Hinv_bt (conj Hnu_h (conj Hel_u (conj Ha_u0 (conj Hwf_sl_bt Hent_h))))).
  Qed.

  Lemma analyze_append_learnt_props (F_orig : SatModel.cnf) (kd_post : KernelData)
      (uip_lit learnt_len' : Z) (lb_fin : list Z) (db_app : DbData) (w_app : WatchData) :
    KernelInv F_orig kd_post ->
    kd_post.(kd_core).(kc_unsat) = false ->
    let c_post  := kd_post.(kd_core) in
    let db_post := kd_post.(kd_db) in
    let N       := c_post.(kc_max_var) in
    let cid     := db_post.(kdb_num_clauses) in
    2 <= learnt_len' <= N ->
    Z.of_nat (length lb_fin) = N + 2 ->
    z_nth lb_fin 0 0 = uip_lit ->
    CdclModel.valid_lit_n N uip_lit ->
    elim_of_core c_post (SatModel.lit_var uip_lit) = false ->
    assign_of_core c_post uip_lit = 0 ->
    List.Forall (fun q =>
      CdclModel.valid_lit_n N q /\
      elim_of_core c_post (SatModel.lit_var q) = false /\
      assign_of_core c_post q = -1 /\
      vlevel_of_core c_post (SatModel.lit_var q) <= c_post.(kc_level))
      (z_slice lb_fin 1 (learnt_len' - 1)) ->
    SatModel.entails (F_irred_of kd_post) (uip_lit :: z_slice lb_fin 1 (learnt_len' - 1)) ->
    DbWF N (elim_of_core c_post) db_app ->
    WatchWF N db_app.(kdb_num_clauses) w_app ->
    db_app.(kdb_num_clauses) = cid + 1 ->
    db_app.(kdb_clause_cap)  = db_post.(kdb_clause_cap) ->
    db_app.(kdb_lits_cap)    = db_post.(kdb_lits_cap) ->
    clause_of_db db_app cid  = take (Z.to_nat learnt_len') lb_fin ->
    z_nth db_app.(l_cl_garb) cid 1 = 0 ->
    (forall j : Z, 0 <= j < cid ->
       z_nth db_app.(l_cl_garb) j 1 = z_nth db_post.(l_cl_garb) j 1 /\
       (z_nth db_post.(l_cl_garb) j 1 = 0 -> clause_of_db db_app j = clause_of_db db_post j)) ->
    active_irred_clauses db_app = active_irred_clauses db_post ->
    let kd_app := {| kd_core  := c_post;
                     kd_heur  := kd_post.(kd_heur);
                     kd_db    := db_app;
                     kd_watch := w_app;
                     kd_occ   := kd_post.(kd_occ);
                     kd_ext   := kd_post.(kd_ext) |} in
    KernelInv F_orig kd_app /\
    F_irred_of kd_app = F_irred_of kd_post /\
    int_bound cid /\
    0 <= cid < db_app.(kdb_num_clauses) /\
    z_nth db_app.(l_cl_garb) cid 1 = 0 /\
    In uip_lit (clause_of_db db_app cid) /\
    (forall q : Z, In q (clause_of_db db_app cid) -> q <> uip_lit ->
       assign_of_core c_post q = -1).
  Proof.
    intros Hinv_p Hnu_p c_post db_post N cid Hll Hllb Hlb0 Hv_u Hel_u Ha_u Hwf_sl Hent_p
           Hdb_a Hw_a Hnc_a Hcc_a Hlc_a Hcl_a Hg_a Hold_a Hirr_a kd_app.
    pose proof (kinv_db F_orig kd_post Hinv_p) as Hdb_p; fold c_post db_post N in Hdb_p.
    pose proof (dbwf_cnt_bnd _ _ _ Hdb_p) as Hcnt_b; fold cid in Hcnt_b.
    pose proof (dbwf_ccap_bnd _ _ _ Hdb_p) as Hccap_b.
    assert (Htake_eq : take (Z.to_nat learnt_len') lb_fin =
                       uip_lit :: z_slice lb_fin 1 (learnt_len' - 1)).
    { rewrite (take_learnt_buf_cons lb_fin learnt_len' ltac:(lia)) Hlb0; reflexivity. }
    destruct (kernel_append_learnt_preserves_inv F_orig kd_post db_app w_app
                (take (Z.to_nat learnt_len') lb_fin)
                Hinv_p Hnu_p Hdb_a Hw_a Hnc_a Hcc_a Hlc_a Hcl_a Hg_a Hold_a Hirr_a
                (ltac:(rewrite Htake_eq; exact Hent_p)))
      as [HF_a Hinv_a]; fold kd_app in HF_a, Hinv_a.
    split; [exact Hinv_a | split; [exact HF_a | split]].
    - unfold int_bound, MAX_ARENA_CAP in *; lia.
    - split; [lia | split; [exact Hg_a |]].
      rewrite Hcl_a Htake_eq.
      split; [left; reflexivity|].
      intros q [<- | Hq_tl] Hne; [congruence|].
      rewrite List.Forall_forall in Hwf_sl.
      exact (proj1 (proj2 (proj2 (Hwf_sl q Hq_tl)))).
  Qed.

  Lemma analyze_uip_assign_fuel_lt (F_orig : SatModel.cnf) (kd0 kd_pre : KernelData)
      (uip_lit reason_cid bt_lvl : Z) (L_tail : list Z) :
    KernelInv F_orig kd0 ->
    KernelInv F_orig kd_pre ->
    kd_pre.(kd_core).(kc_unsat) = false ->
    kd_pre.(kd_core).(kc_max_var) = kd0.(kd_core).(kc_max_var) ->
    kd_pre.(kd_core).(kc_level) = bt_lvl ->
    0 <= bt_lvl <= kd0.(kd_core).(kc_max_var) ->
    kd_pre.(kd_heur).(kh_restarts_rem) = kd0.(kd_heur).(kh_restarts_rem) ->
    (forall d : nat, (d <= Z.to_nat bt_lvl)%nat ->
       level_counts_of kd_pre.(kd_core) d = level_counts_of kd0.(kd_core) d) ->
    CdclModel.valid_lit_n kd_pre.(kd_core).(kc_max_var) uip_lit ->
    elim_of_core kd_pre.(kd_core) (SatModel.lit_var uip_lit) = false ->
    assign_of_core kd_pre.(kd_core) uip_lit = 0 ->
    List.Forall (fun q =>
      CdclModel.valid_lit_n kd_pre.(kd_core).(kc_max_var) q /\
      assign_of_core kd_pre.(kd_core) q = -1 /\
      vlevel_of_core kd_pre.(kd_core) (SatModel.lit_var q) <= bt_lvl) L_tail ->
    SatModel.entails (F_irred_of kd_pre) (uip_lit :: L_tail) ->
    (reason_cid = -1 \/
     (0 <= reason_cid < kd_pre.(kd_db).(kdb_num_clauses) /\
      z_nth kd_pre.(kd_db).(l_cl_garb) reason_cid 1 = 0 /\
      In uip_lit (clause_of_db kd_pre.(kd_db) reason_cid) /\
      (forall q : Z, In q (clause_of_db kd_pre.(kd_db) reason_cid) -> q <> uip_lit ->
         assign_of_core kd_pre.(kd_core) q = -1))) ->
    0 <= kd_pre.(kd_core).(kc_trail_sz) < kd_pre.(kd_core).(kc_max_var) /\
    let kd_final := {| kd_core  := core_assign_lit kd_pre.(kd_core) uip_lit reason_cid;
                       kd_heur  := kd_pre.(kd_heur);
                       kd_db    := kd_pre.(kd_db);
                       kd_watch := kd_pre.(kd_watch);
                       kd_occ   := kd_pre.(kd_occ);
                       kd_ext   := kd_pre.(kd_ext) |} in
    KernelInv F_orig kd_final /\
    kd_final.(kd_core).(kc_max_var) = kd0.(kd_core).(kc_max_var) /\
    (kd_final.(kd_core).(kc_unsat) = true \/
     (kd_final.(kd_core).(kc_unsat) = false /\
      (kernel_solver_fuel kd_final < kernel_solver_fuel kd0)%nat)).
  Proof.
    intros Hinv0 Hinv_p Hnu_p Hmv_p Hlvl_p Hbt_b Hrrem_p Hcnt_p
           Hv_u Hel_u Ha_u Hwf_tl Hent_tl Hrc_spec.
    pose proof (kinv_core F_orig kd_pre Hinv_p) as Hcwf_p.
    pose proof (cwf_unassigned_room _ _ _ Hcwf_p Hv_u Hel_u Ha_u) as Hroom.
    pose proof (cwf_tsz_bnd _ _ Hcwf_p) as Htsz_b.
    pose proof (cwf_elim_bnd _ _ Hcwf_p) as Helim_b.
    assert (Htsz_lt : 0 <= kd_pre.(kd_core).(kc_trail_sz) < kd_pre.(kd_core).(kc_max_var)) by lia.
    split; [exact Htsz_lt|].
    intros kd_final.
    pose proof (falsified_clause_neg_decisions_entail F_orig kd_pre uip_lit L_tail
                  Hinv_p Hnu_p (ltac:(rewrite Hlvl_p; exact Hwf_tl)) Hent_tl) as Hent_dec.
    destruct (kernel_uip_assign_preserves_inv F_orig kd_pre uip_lit reason_cid
                Hinv_p Hnu_p Hv_u Hel_u Ha_u Hent_dec Hrc_spec)
      as [Hinv_f [Hcnt_d0 Hcnt_ne]]; fold kd_final in Hinv_f.
    split; [exact Hinv_f|].
    split; [simpl; exact Hmv_p|].
    right; split; [simpl; exact Hnu_p|].
    unfold kernel_solver_fuel; simpl.
    rewrite Hmv_p Hrrem_p.
    rewrite !Hlvl_p in Hcnt_d0 Hcnt_ne.
    pose proof (level_counts_of_bound _ kd_final.(kd_core) (Z.to_nat bt_lvl)
                  (kinv_core F_orig kd_final Hinv_f)) as Hcnt_ub.
    simpl in Hcnt_ub; rewrite Hmv_p in Hcnt_ub.
    apply (TerminationModel.solver_fuel_cdcl_lt
             (Z.to_nat kd0.(kd_core).(kc_max_var))
             (Z.to_nat kd0.(kd_heur).(kh_restarts_rem))
             (Z.to_nat bt_lvl)).
    - lia.
    - exact Hcnt_ub.
    - rewrite Hcnt_d0 (Hcnt_p (Z.to_nat bt_lvl) (Nat.le_refl _)); lia.
    - intros d Hd_lt.
      rewrite (Hcnt_ne d ltac:(lia)) (Hcnt_p d ltac:(lia)); reflexivity.
  Qed.


  (* ======================================================================== *)
  (** **** Modular Sub-Block Lemmas for `CdclKernel::analyze(int)`            *)
  (* ======================================================================== *)

  Local Ltac solve_local :=
    first [ reflexivity
          | assumption
          | unfold _local in *; cbn [get_location];
            repeat (case_decide; [first [discriminate | reflexivity] | try congruence]);
            first [reflexivity | assumption] ].

  Local Fixpoint analyze_nth_stmt (n : nat) (ss : list Stmt) : Stmt :=
    match n, ss with
    | 0%nat, s :: _ => s
    | S n', _ :: ss' => analyze_nth_stmt n' ss'
    | _, [] => Sskip
    end.

  Local Definition analyze_body_stmts : list Stmt :=
    Eval cbv [m_analyze m_body] in
    match m_analyze.(m_body) with
    | Some (UserDefined (Sseq ss)) => ss
    | _ => []
    end.

  Local Definition analyze_s_max_lvl : Stmt :=
    Eval cbv [analyze_body_stmts analyze_nth_stmt] in analyze_nth_stmt 4 analyze_body_stmts.

  Local Definition analyze_s_uip : Stmt :=
    Eval cbv [analyze_body_stmts analyze_nth_stmt] in analyze_nth_stmt 16 analyze_body_stmts.

  Local Definition analyze_uip_cl_ss : list Stmt :=
    Eval cbv [analyze_s_uip] in
    match analyze_s_uip with
    | Swhile _ _ (Sseq (Sif _ _ _ (Sseq cl_ss) _ :: _)) => cl_ss
    | _ => []
    end.

  Local Definition analyze_uip_dec_ss : list Stmt :=
    Eval cbv [analyze_s_uip] in
    match analyze_s_uip with
    | Swhile _ _ (Sseq (Sif _ _ _ _ (Sseq dec_ss) :: _)) => dec_ss
    | _ => []
    end.

  Local Definition analyze_s_uip_trail : Stmt :=
    Eval cbv [analyze_s_uip analyze_nth_stmt] in
    match analyze_s_uip with
    | Swhile _ _ (Sseq uip_ss) => analyze_nth_stmt 4 uip_ss
    | _ => Sskip
    end.

  Local Definition analyze_s_minimize : Stmt :=
    Eval cbv [analyze_body_stmts analyze_nth_stmt] in analyze_nth_stmt 19 analyze_body_stmts.

  Local Definition analyze_s_clear : Stmt :=
    Eval cbv [analyze_body_stmts analyze_nth_stmt] in analyze_nth_stmt 22 analyze_body_stmts.

  Local Definition analyze_s_bt_lvl : Stmt :=
    Eval cbv [analyze_body_stmts analyze_nth_stmt] in analyze_nth_stmt 24 analyze_body_stmts.

  Local Definition analyze_s_stamp_rst : Stmt :=
    Eval cbv [analyze_body_stmts analyze_nth_stmt] in analyze_nth_stmt 25 analyze_body_stmts.

  Local Definition analyze_s_glue : Stmt :=
    Eval cbv [analyze_body_stmts analyze_nth_stmt] in analyze_nth_stmt 30 analyze_body_stmts.

  Local Definition analyze_s_finish : Stmt :=
    Eval cbv [analyze_body_stmts analyze_nth_stmt] in analyze_nth_stmt 32 analyze_body_stmts.


  (** Sub-block 1: Phase 1 `while (k0 < clen0)` computing `max_lvl`: *)
  Local Lemma wp_analyze_max_lvl (ρ : region) (ss : list Stmt) (K : Kpred)
      (this coff0_p clen0_p ml_p k0_p : ptr)
      (F_orig : SatModel.cnf) (kd0 : KernelData) (confl_cid coff0 clen0 : Z) :
    _this ρ = this ->
    _local ρ "coff0"%pstring = coff0_p ->
    _local ρ "clen0"%pstring = clen0_p ->
    _local ρ "max_lvl"%pstring = ml_p ->
    _local ρ "k0"%pstring = k0_p ->
    KernelInv F_orig kd0 ->
    0 <= confl_cid < kd0.(kd_db).(kdb_num_clauses) ->
    z_nth kd0.(kd_db).(l_cl_garb) confl_cid 1 = 0 ->
    List.Forall (fun l => assign_of_core kd0.(kd_core) l = -1)
                (clause_of_db kd0.(kd_db) confl_cid) ->
    coff0 = z_nth kd0.(kd_db).(l_cl_off) confl_cid 0 ->
    clen0 = z_nth kd0.(kd_db).(l_cl_len) confl_cid 0 ->
    coff0_p |-> primR Tint 1$m (Vint coff0) **
    clen0_p |-> primR Tint 1$m (Vint clen0) **
    ml_p    |-> primR Tint 1$m (Vint 0) **
    k0_p    |-> primR Tint 1$m (Vint 0) **
    this    |-> structR kernel_cls 1$m **
    coreR this 1 kd0.(kd_core) **
    dbR   this 1 kd0.(kd_db) **
    (Forall max_lvl : Z,
       [| 0 <= max_lvl <= kd0.(kd_core).(kc_level) /\
          (forall j : Z, 0 <= j < clen0 ->
             vlevel_of_core kd0.(kd_core)
               (SatModel.lit_var (z_nth kd0.(kd_db).(l_db_lits) (coff0 + j) 0)) <= max_lvl) /\
          (max_lvl = 0 \/
           exists j0 : Z, 0 <= j0 < clen0 /\
             vlevel_of_core kd0.(kd_core)
               (SatModel.lit_var (z_nth kd0.(kd_db).(l_db_lits) (coff0 + j0) 0)) = max_lvl) |] -*
       coff0_p |-> primR Tint 1$m (Vint coff0) -*
       clen0_p |-> primR Tint 1$m (Vint clen0) -*
       ml_p    |-> primR Tint 1$m (Vint max_lvl) -*
       k0_p    |-> primR Tint 1$m (Vint clen0) -*
       this    |-> structR kernel_cls 1$m -*
       coreR this 1 kd0.(kd_core) -*
       dbR   this 1 kd0.(kd_db) -*
       wp_block tu ρ ss K)
    |-- wp_block tu ρ (analyze_s_max_lvl :: ss) K.
  Proof.
    intros Hth Hlc0 Hll0 Hlml Hlk0 Hinv Hcid Hg0 Hall_f -> ->.
    set (c0    := kd0.(kd_core)) in *.
    set (db0   := kd0.(kd_db)) in *.
    set (N     := c0.(kc_max_var)) in *.
    set (coff0 := z_nth db0.(l_cl_off) confl_cid 0) in *.
    set (clen0 := z_nth db0.(l_cl_len) confl_cid 0) in *.
    pose proof (kinv_core F_orig kd0 Hinv) as Hcwf0; fold c0 db0 in Hcwf0.
    pose proof (kinv_db   F_orig kd0 Hinv) as Hdb0;  fold c0 db0 N in Hdb0.
    pose proof (cwf_vars_bnd _ _ Hcwf0) as HN_b; fold N in HN_b.
    pose proof (cwf_lvl_bnd _ _ Hcwf0) as Hlvl_b; fold N in Hlvl_b.
    pose proof (cwf_len_vlevel _ _ Hcwf0) as Hlen_vl; fold N in Hlen_vl.
    pose proof (dbwf_lcnt_bnd _ _ _ Hdb0) as Hnl_b.
    pose proof (dbwf_lcap_bnd _ _ _ Hdb0) as Hlc_b.
    pose proof (dbwf_len_lits _ _ _ Hdb0) as Hlen_lits.
    destruct (dbwf_active _ _ _ Hdb0 confl_cid Hcid Hg0)
      as [Hoff0_b [Hclen0_b [Hend0 Hcl_v0]]]; fold coff0 clen0 in Hoff0_b, Hclen0_b, Hend0.
    iIntros "(Hcoff0 & Hclen0 & Hml & Hk0 & Hst & Hcore & Hdb & Hnext)".
    set (I_ml := fun (rem : nat) =>
      (Exists (k0 max_lvl : Z),
         [| k0 = clen0 - Z.of_nat rem /\
            0 <= k0 <= clen0 /\
            0 <= max_lvl <= c0.(kc_level) /\
            (forall j : Z, 0 <= j < k0 ->
               vlevel_of_core c0 (SatModel.lit_var (z_nth db0.(l_db_lits) (coff0 + j) 0)) <= max_lvl) /\
            (max_lvl = 0 \/
             exists j0 : Z, 0 <= j0 < k0 /\
               vlevel_of_core c0 (SatModel.lit_var (z_nth db0.(l_db_lits) (coff0 + j0) 0)) = max_lvl) |] **
         coff0_p |-> primR Tint 1$m (Vint coff0) **
         clen0_p |-> primR Tint 1$m (Vint clen0) **
         ml_p    |-> primR Tint 1$m (Vint max_lvl) **
         k0_p    |-> primR Tint 1$m (Vint k0) **
         this    |-> structR kernel_cls 1$m **
         coreR this 1 c0 **
         dbR   this 1 db0 **
         (Forall max_lvl' : Z,
            [| 0 <= max_lvl' <= c0.(kc_level) /\
               (forall j : Z, 0 <= j < clen0 ->
                  vlevel_of_core c0 (SatModel.lit_var (z_nth db0.(l_db_lits) (coff0 + j) 0)) <= max_lvl') /\
               (max_lvl' = 0 \/
                exists j0 : Z, 0 <= j0 < clen0 /\
                  vlevel_of_core c0 (SatModel.lit_var (z_nth db0.(l_db_lits) (coff0 + j0) 0)) = max_lvl') |] -*
            coff0_p |-> primR Tint 1$m (Vint coff0) -*
            clen0_p |-> primR Tint 1$m (Vint clen0) -*
            ml_p    |-> primR Tint 1$m (Vint max_lvl') -*
            k0_p    |-> primR Tint 1$m (Vint clen0) -*
            this    |-> structR kernel_cls 1$m -*
            coreR this 1 c0 -*
            dbR   this 1 db0 -*
            wp_block tu ρ ss K))%I).
    unfold analyze_s_max_lvl.
    iApply (wp_block_while_fuel tu _ _ _ _ _ I_ml (Z.to_nat clen0)
              with "[Hcoff0 Hclen0 Hml Hk0 Hst Hcore Hdb Hnext]").
    - (* Base `rem = 0` (`k0 = clen0`): *)
      unfold I_ml.
      iDestruct 1 as (k0 max_lvl [Hk_eq [Hk_b [Hml_b [Hub Hwit]]]])
        "(Hcoff0 & Hclen0 & Hml & Hk0 & Hst & Hcore & Hdb & Hnext)".
      replace k0 with clen0 in * by lia.
      iStep (wp_cmp_locals tu _ Blt "k0"%pstring "clen0"%pstring k0_p clen0_p 1 1 clen0 clen0 false)
        with "Hk0 Hclen0";
        [solve_local | solve_local |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
      iIntros (ft0 Hft0) "[Hk0 Hclen0]". iSplitR; [done|].
      iApply ("Hnext" $! max_lvl with "[%] Hcoff0 Hclen0 Hml Hk0 Hst Hcore Hdb").
      refine (conj Hml_b (conj Hub Hwit)).
    - (* Step `0 <= k0 < clen0`: *)
      intros rem'. unfold I_ml.
      iDestruct 1 as (k0 max_lvl [Hk_eq [Hk_b [Hml_b [Hub Hwit]]]])
        "(Hcoff0 & Hclen0 & Hml & Hk0 & Hst & Hcore & Hdb & Hnext)".
      assert (Hk_lt : 0 <= k0 < clen0) by lia.
      iStep (wp_cmp_locals tu _ Blt "k0"%pstring "clen0"%pstring k0_p clen0_p 1 1 k0 clen0 true)
        with "Hk0 Hclen0";
        [solve_local | solve_local |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
      iIntros (ft1 Hft1) "[Hk0 Hclen0]". iExists true. iSplitR; [done|].
      set (p0 := coff0 + k0).
      set (l0 := z_nth db0.(l_db_lits) p0 0).
      assert (Hlk_l0 : db0.(l_db_lits) !! Z.to_nat p0 = Some l0)
        by (apply lookup_lt_z_nth; unfold p0; lia).
      assert (Hin_l0 : In l0 (clause_of_db db0 confl_cid))
        by (exact (lookup_in_z_slice db0.(l_db_lits) coff0 clen0 k0 l0 Hoff0_b Hk_lt Hlk_l0)).
      pose proof Hcl_v0 as Hcl_vf; rewrite List.Forall_forall in Hcl_vf.
      pose proof Hall_f as Hall_ff; rewrite List.Forall_forall in Hall_ff.
      pose proof (proj1 (Hcl_vf l0 Hin_l0)) as Hv_l0; fold N in Hv_l0.
      pose proof (Hall_ff l0 Hin_l0) as Ha_l0.
      set (v0 := Z.abs l0).
      pose proof (CdclModel.valid_lit_n_var _ _ Hv_l0) as Hv0_b; change (SatModel.lit_var l0) with v0 in Hv0_b.
      destruct (cwf_assigned_vlevel_le _ c0 l0 Hcwf0 Hv_l0 ltac:(lia)) as [_ Hlv0_b].
      change (SatModel.lit_var l0) with v0 in Hlv0_b.
      set (lv0 := z_nth c0.(l_vlevel) v0 0).
      assert (Hlk_lv0 : c0.(l_vlevel) !! Z.to_nat v0 = Some lv0) by (apply lookup_lt_z_nth; lia).
      assert (Hlv0_eq : lv0 = vlevel_of_core c0 v0)
        by (unfold vlevel_of_core; fold N lv0; replace ((1 <=? v0) && (v0 <=? N)) with true by lia; reflexivity).
      unfold coreR, dbR, int_arrR.
      iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
      iDestruct "Hdb" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
      iStep (wp_decl_int_op_vars tu _ "p0"%pstring "coff0"%pstring "k0"%pstring Badd _ _
                coff0_p k0_p 1 1 coff0 k0 p0) with "Hcoff0 Hk0";
        [discriminate | discriminate | solve_local | solve_local |
         unfold int_bound, MAX_ARENA_CAP in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold p0, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
      iIntros (p0_p) "Hcoff0 Hk0 Hp0".
      iStep (wp_decl_int_arr tu _ "l0"%pstring kernel_cls "db_lits"%pstring "p0"%pstring false)
        with "Hplits Hllits Hp0 Hst";
        [discriminate | solve_local | solve_local | unfold p0; lia | exact Hlk_l0 |].
      iIntros (l0_p) "Hplits Hllits Hp0 Hst Hl0".
      iStep (wp_decl_mcall1_local _ "v0"%pstring "l0"%pstring fn_abs_lit m_abs_lit _ _
                this l0_p 1 1 l0 v0 emp (this |-> structR kernel_cls 1$m))
        with "Hst Hl0";
        [discriminate | solve_local | solve_local | exact m_abs_lit_in_tu | reflexivity | done | |].
      + intros pa1 Qm. iIntros "(Hst & Hpa1 & _ & HQm)".
        iApply (wp_m_abs_lit this pa1 1 l0 with "[$Hpa1 Hst HQm]");
          [unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia|].
        iIntros (rp) "Hpa1 Hrp". iApply ("HQm" with "Hpa1 Hst Hrp").
      + iSplitR; [done|]. iIntros (v0_p) "Hst Hl0 Hv0".
        iStep (wp_decl_int_arr tu _ "lv0"%pstring kernel_cls "var_level"%pstring "v0"%pstring false)
          with "Hpl Hvlevel Hv0 Hst";
          [discriminate | solve_local | solve_local | lia | exact Hlk_lv0 |].
        iIntros (lv0_p) "Hpl Hvlevel Hv0 Hst Hlv0".
        set (ml' := if max_lvl <? lv0 then lv0 else max_lvl).
        assert (Hml'_props :
          0 <= ml' <= c0.(kc_level) /\
          (forall j : Z, 0 <= j < k0 + 1 ->
             vlevel_of_core c0 (SatModel.lit_var (z_nth db0.(l_db_lits) (coff0 + j) 0)) <= ml') /\
          (ml' = 0 \/
           exists j0 : Z, 0 <= j0 < k0 + 1 /\
             vlevel_of_core c0 (SatModel.lit_var (z_nth db0.(l_db_lits) (coff0 + j0) 0)) = ml')).
        { unfold ml'. destruct (Z.ltb_spec max_lvl lv0).
          - split; [lia | split].
            + intros j Hj; destruct (Z.eq_dec j k0) as [-> | Hne];
                [fold p0 l0; change (SatModel.lit_var l0) with v0; lia | pose proof (Hub j ltac:(lia)); lia].
            + right; exists k0; split; [lia | fold p0 l0; change (SatModel.lit_var l0) with v0; symmetry; exact Hlv0_eq].
          - split; [lia | split].
            + intros j Hj; destruct (Z.eq_dec j k0) as [-> | Hne];
                [fold p0 l0; change (SatModel.lit_var l0) with v0; lia | exact (Hub j ltac:(lia))].
            + destruct Hwit as [H0 | [j0 [Hj0_b Hj0_eq]]]; [left; exact H0 | right; exists j0; split; [lia | exact Hj0_eq]]. }
        iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (lv0 > max_lvl))
                  (lv0_p |-> primR Tint 1$m (Vint lv0) **
                   ml_p  |-> primR Tint 1$m (Vint max_lvl)))
          with "Hlv0 Hml";
          [intros ?; apply wp_cmp_locals;
             [solve_local | solve_local |
              unfold int_bound, MAX_KERNEL_VARS in *; lia |
              unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity] |].
        iSplit; iIntros (Hgt_b) "[Hlv0 Hml]".
        * apply bool_decide_eq_true_1 in Hgt_b.
          assert (Hml'_eq : ml' = lv0) by (unfold ml'; replace (max_lvl <? lv0) with true by lia; reflexivity).
          iStep (wp_stmt_set_local_var tu _ "max_lvl"%pstring "lv0"%pstring [] _
                    ml_p lv0_p 1 max_lvl lv0) with "Hml Hlv0";
            [exact cadical_tu_cpp17 | solve_local | solve_local |].
          iIntros "Hml Hlv0". iEval (rewrite -Hml'_eq) in "Hml".
          iApply wp_block_nil. iApply Kseq_elim_normal.
          iStep (wp_stmt_op_local_const tu _ "k0"%pstring Badd [] _ k0_p k0 1 (k0 + 1)) with "Hk0";
            [exact cadical_tu_cpp17 | solve_local |
             unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
             unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
          iIntros "Hk0". iApply wp_block_nil.
          iApply (Kdel_int_elim lv0_p lv0); [done|]. iFrame "Hlv0".
          iApply (Kdel_int_elim v0_p v0); [done|]. iFrame "Hv0".
          iApply (Kdel_int_elim l0_p l0); [done|]. iFrame "Hl0".
          iApply (Kdel_int_elim p0_p p0); [done|]. iFrame "Hp0".
          iApply Kloop_elim_normal. iNext.
          unfold I_ml, coreR, dbR, int_arrR. iExists (k0 + 1), ml'. iFrame.
          iPureIntro; split; [lia | split; [lia | exact Hml'_props]].
        * apply bool_decide_eq_false_1 in Hgt_b.
          assert (Hml'_eq : ml' = max_lvl) by (unfold ml'; replace (max_lvl <? lv0) with false by lia; reflexivity).
          iEval (rewrite -Hml'_eq) in "Hml".
          iStep (wp_stmt_op_local_const tu _ "k0"%pstring Badd [] _ k0_p k0 1 (k0 + 1)) with "Hk0";
            [exact cadical_tu_cpp17 | solve_local |
             unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
             unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
          iIntros "Hk0". iApply wp_block_nil.
          iApply (Kdel_int_elim lv0_p lv0); [done|]. iFrame "Hlv0".
          iApply (Kdel_int_elim v0_p v0); [done|]. iFrame "Hv0".
          iApply (Kdel_int_elim l0_p l0); [done|]. iFrame "Hl0".
          iApply (Kdel_int_elim p0_p p0); [done|]. iFrame "Hp0".
          iApply Kloop_elim_normal. iNext.
          unfold I_ml, coreR, dbR, int_arrR. iExists (k0 + 1), ml'. iFrame.
          iPureIntro; split; [lia | split; [lia | exact Hml'_props]].
    - (* Establish `I_ml`: *)
      unfold I_ml. iExists 0, 0. iFrame. iPureIntro.
      split; [lia | split; [lia | split; [lia | split; [intros j Hj; lia | left; reflexivity]]]].
  Qed.

  (** Sub-block 2: `cur_cid >= 0` clause-scan block inside `while (!done_uip)`: *)
  Local Lemma wp_analyze_uip_scan_cl (ρ : region) (K_cl : Kpred)
      (this one_p ll_p al_p ccid_p skv_p vseen_p vact_p learnt_p : ptr)
      (F_orig : SatModel.cnf) (kd1 : KernelData)
      (vs0 lb0 vact0 : list Z) (tick0 ll0 al0 t_idx cur_cid skip_v : Z) :
    _this ρ = this ->
    _local ρ "one"%pstring = one_p ->
    _local ρ "learnt_len"%pstring = ll_p ->
    _local ρ "at_level"%pstring = al_p ->
    _local ρ "cur_cid"%pstring = ccid_p ->
    _local ρ "skip_v"%pstring = skv_p ->
    KernelInv F_orig kd1 ->
    kd1.(kd_core).(kc_unsat) = false ->
    let c1  := kd1.(kd_core) in
    let db1 := kd1.(kd_db) in
    let N   := c1.(kc_max_var) in
    1 <= c1.(kc_level) ->
    0 <= cur_cid ->
    int_bound skip_v ->
    0 <= tick0 <= 1000000001 ->
    Z.of_nat (length vact0) = N + 1 ->
    List.Forall (fun a => 0 <= a <= 1000000001) vact0 ->
    UipCoreInv N c1 vs0 lb0 ll0 al0 t_idx ->
    UipScanPre F_orig kd1 vs0 lb0 ll0 al0 t_idx cur_cid skip_v ->
    one_p  |-> primR Tint 1$m (Vint 1) **
    ll_p   |-> primR Tint 1$m (Vint ll0) **
    al_p   |-> primR Tint 1$m (Vint al0) **
    ccid_p |-> primR Tint 1$m (Vint cur_cid) **
    skv_p  |-> primR Tint 1$m (Vint skip_v) **
    this   |-> structR kernel_cls 1$m **
    coreR this 1 c1 **
    dbR   this 1 db1 **
    this ,, _field (Field kernel_cls (field_name.Id "bump_tick"))    |-> primR Tint 1$m (Vint tick0) **
    this ,, _field (Field kernel_cls (field_name.Id "var_seen"))     |-> primR (Tptr Tint) 1$m (Vptr vseen_p) **
    this ,, _field (Field kernel_cls (field_name.Id "var_activity")) |-> primR (Tptr Tint) 1$m (Vptr vact_p) **
    this ,, _field (Field kernel_cls (field_name.Id "learnt_buf"))   |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
    int_arrR 1 vseen_p  vs0 **
    int_arrR 1 vact_p   vact0 **
    int_arrR 1 learnt_p lb0 **
    (Forall (vs1 lb1 vact1 : list Z) (tick1 ll1 al1 : Z),
       [| 0 <= tick1 <= 1000000001 /\
          Z.of_nat (length vact1) = N + 1 /\
          List.Forall (fun a => 0 <= a <= 1000000001) vact1 /\
          1 <= al1 /\
          UipCoreInv N c1 vs1 lb1 ll1 al1 t_idx /\
          SatModel.entails (F_irred_of kd1)
            (active_seen_neg_lits c1 vs1 ++ z_slice lb1 1 (ll1 - 1)) |] -*
       one_p  |-> primR Tint 1$m (Vint 1) -*
       ll_p   |-> primR Tint 1$m (Vint ll1) -*
       al_p   |-> primR Tint 1$m (Vint al1) -*
       ccid_p |-> primR Tint 1$m (Vint cur_cid) -*
       skv_p  |-> primR Tint 1$m (Vint skip_v) -*
       this   |-> structR kernel_cls 1$m -*
       coreR this 1 c1 -*
       dbR   this 1 db1 -*
       this ,, _field (Field kernel_cls (field_name.Id "bump_tick"))    |-> primR Tint 1$m (Vint tick1) -*
       this ,, _field (Field kernel_cls (field_name.Id "var_seen"))     |-> primR (Tptr Tint) 1$m (Vptr vseen_p) -*
       this ,, _field (Field kernel_cls (field_name.Id "var_activity")) |-> primR (Tptr Tint) 1$m (Vptr vact_p) -*
       this ,, _field (Field kernel_cls (field_name.Id "learnt_buf"))   |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
       int_arrR 1 vseen_p  vs1 -*
       int_arrR 1 vact_p   vact1 -*
       int_arrR 1 learnt_p lb1 -*
       K_cl Normal)
    |-- wp_block tu ρ analyze_uip_cl_ss K_cl.
  Proof.
    intros Hth Hlone Hlll Hlal Hlcc Hlsk Hinv Hnu c1 db1 N Hlvl_pos Hcid_ge Hib_sk
           Htick0 Hlvact0 Hibvact0 Huci0 Hpre.
    pose proof (kinv_core F_orig kd1 Hinv) as Hcwf; fold c1 db1 in Hcwf.
    pose proof (kinv_db   F_orig kd1 Hinv) as Hdbwf; fold c1 db1 N in Hdbwf.
    pose proof (cwf_vars_bnd _ _ Hcwf) as HN_b; fold N in HN_b.
    pose proof (cwf_lvl_bnd _ _ Hcwf) as Hlvl_b; fold N in Hlvl_b.
    pose proof (cwf_len_vlevel _ _ Hcwf) as Hlen_vl; fold N in Hlen_vl.
    pose proof (dbwf_lcnt_bnd _ _ _ Hdbwf) as Hnl_b.
    pose proof (dbwf_lcap_bnd _ _ _ Hdbwf) as Hlc_b.
    pose proof (dbwf_len_off _ _ _ Hdbwf) as Hlen_off.
    pose proof (dbwf_len_len _ _ _ Hdbwf) as Hlen_len.
    pose proof (dbwf_len_lits _ _ _ Hdbwf) as Hlen_lits.
    pose proof (dbwf_cnt_bnd _ _ _ Hdbwf) as Hcnt_b.
    pose proof (dbwf_ccap_bnd _ _ _ Hdbwf) as Hcc_b.
    destruct Hpre as [skip_lit [Hsk_pre Hcid_pre]]; fold c1 db1 N in Hsk_pre, Hcid_pre.
    replace (0 <=? cur_cid) with true in Hcid_pre by lia.
    destruct Hcid_pre as [Hcid_rng [Hg0 Hcl_props]].
    destruct (dbwf_active _ _ _ Hdbwf cur_cid Hcid_rng Hg0)
      as [Hoff_b [Hlen_b [Hend_b Hcl_v]]].
    set (off := z_nth db1.(l_cl_off) cur_cid 0) in *.
    set (len := z_nth db1.(l_cl_len) cur_cid 0) in *.
    assert (Hlk_off : db1.(l_cl_off) !! Z.to_nat cur_cid = Some off) by (apply lookup_lt_z_nth; lia).
    assert (Hlk_len : db1.(l_cl_len) !! Z.to_nat cur_cid = Some len) by (apply lookup_lt_z_nth; lia).
    unfold analyze_uip_cl_ss.
    iIntros "(Hone & Hll & Hal & Hccid & Hskv & Hst & Hcore & Hdb & Hbump & Hps & Hpa & Hplr & Hlvs & Hla & Hllb & HK)".
    unfold dbR, int_arrR.
    iDestruct "Hdb" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
    iStep (wp_decl_int_arr tu _ "off"%pstring kernel_cls "cl_off"%pstring "cur_cid"%pstring false)
      with "Hpoff Hloff Hccid Hst";
      [discriminate | solve_local | solve_local | lia | exact Hlk_off |].
    iIntros (off_p) "Hpoff Hloff Hccid Hst Hoff".
    iStep (wp_decl_int_arr tu _ "len"%pstring kernel_cls "cl_len"%pstring "cur_cid"%pstring false)
      with "Hplen Hllen Hccid Hst";
      [discriminate | solve_local | solve_local | lia | exact Hlk_len |].
    iIntros (len_p) "Hplen Hllen Hccid Hst Hlen".
    iApply (wp_decl_int_const tu); [exact int_bound_0|]. iIntros (k_p) "Hk".
    set (I_k := fun (rem : nat) =>
      (Exists (k : Z) (vs_c lb_c vact_c : list Z) (tick_c ll_c al_c : Z),
         [| k = len - Z.of_nat rem /\ 0 <= k <= len /\
            0 <= tick_c <= 1000000001 /\
            Z.of_nat (length vact_c) = N + 1 /\
            List.Forall (fun a => 0 <= a <= 1000000001) vact_c /\
            al0 <= al_c /\
            UipCoreInv N c1 vs_c lb_c ll_c al_c t_idx /\
            (forall l : Z, In l (active_seen_neg_lits c1 vs0 ++ z_slice lb0 1 (ll0 - 1)) ->
               In l (active_seen_neg_lits c1 vs_c ++ z_slice lb_c 1 (ll_c - 1))) /\
            (forall j : Z, 0 <= j < k ->
               let q := z_nth db1.(l_db_lits) (off + j) 0 in
               skip_lit = Some q \/
               (CdclModel.valid_lit_n N q /\ assign_of_core c1 q = -1 /\
                vlevel_of_core c1 (SatModel.lit_var q) = 0) \/
               In q (active_seen_neg_lits c1 vs_c ++ z_slice lb_c 1 (ll_c - 1))) |] **
         k_p    |-> primR Tint 1$m (Vint k) **
         len_p  |-> primR Tint 1$m (Vint len) **
         off_p  |-> primR Tint 1$m (Vint off) **
         one_p  |-> primR Tint 1$m (Vint 1) **
         ll_p   |-> primR Tint 1$m (Vint ll_c) **
         al_p   |-> primR Tint 1$m (Vint al_c) **
         ccid_p |-> primR Tint 1$m (Vint cur_cid) **
         skv_p  |-> primR Tint 1$m (Vint skip_v) **
         this   |-> structR kernel_cls 1$m **
         coreR this 1 c1 **
         dbR   this 1 db1 **
         this ,, _field (Field kernel_cls (field_name.Id "bump_tick"))    |-> primR Tint 1$m (Vint tick_c) **
         this ,, _field (Field kernel_cls (field_name.Id "var_seen"))     |-> primR (Tptr Tint) 1$m (Vptr vseen_p) **
         this ,, _field (Field kernel_cls (field_name.Id "var_activity")) |-> primR (Tptr Tint) 1$m (Vptr vact_p) **
         this ,, _field (Field kernel_cls (field_name.Id "learnt_buf"))   |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
         int_arrR 1 vseen_p  vs_c **
         int_arrR 1 vact_p   vact_c **
         int_arrR 1 learnt_p lb_c **
         (Forall (vs1 lb1 vact1 : list Z) (tick1 ll1 al1 : Z),
            [| 0 <= tick1 <= 1000000001 /\
               Z.of_nat (length vact1) = N + 1 /\
               List.Forall (fun a => 0 <= a <= 1000000001) vact1 /\
               1 <= al1 /\
               UipCoreInv N c1 vs1 lb1 ll1 al1 t_idx /\
               SatModel.entails (F_irred_of kd1)
                 (active_seen_neg_lits c1 vs1 ++ z_slice lb1 1 (ll1 - 1)) |] -*
            one_p  |-> primR Tint 1$m (Vint 1) -*
            ll_p   |-> primR Tint 1$m (Vint ll1) -*
            al_p   |-> primR Tint 1$m (Vint al1) -*
            ccid_p |-> primR Tint 1$m (Vint cur_cid) -*
            skv_p  |-> primR Tint 1$m (Vint skip_v) -*
            this   |-> structR kernel_cls 1$m -*
            coreR this 1 c1 -*
            dbR   this 1 db1 -*
            this ,, _field (Field kernel_cls (field_name.Id "bump_tick"))    |-> primR Tint 1$m (Vint tick1) -*
            this ,, _field (Field kernel_cls (field_name.Id "var_seen"))     |-> primR (Tptr Tint) 1$m (Vptr vseen_p) -*
            this ,, _field (Field kernel_cls (field_name.Id "var_activity")) |-> primR (Tptr Tint) 1$m (Vptr vact_p) -*
            this ,, _field (Field kernel_cls (field_name.Id "learnt_buf"))   |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
            int_arrR 1 vseen_p  vs1 -*
            int_arrR 1 vact_p   vact1 -*
            int_arrR 1 learnt_p lb1 -*
            K_cl Normal))%I).
    iApply (wp_block_while_fuel tu _ _ _ _ _ I_k (Z.to_nat len)
              with "[Hk Hlen Hoff Hone Hll Hal Hccid Hskv Hst Hcore Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hbump Hps Hpa Hplr Hlvs Hla Hllb HK]").
    - (* Base `rem = 0` (`k = len`): *)
      unfold I_k.
      iDestruct 1 as (k vs_c lb_c vact_c tick_c ll_c al_c
        [Hk_eq [Hk_b [Htick_c [Hlva_c [Hibva_c [Hal_le [Huci_c [Hmono_c Hcov_c]]]]]]]])
        "(Hk & Hlen & Hoff & Hone & Hll & Hal & Hccid & Hskv & Hst & Hcore & Hdb & Hbump & Hps & Hpa & Hplr & Hlvs & Hla & Hllb & HK)".
      replace k with len in * by lia.
      iStep (wp_cmp_locals tu _ Blt "k"%pstring "len"%pstring k_p len_p 1 1 len len false)
        with "Hk Hlen";
        [solve_local | solve_local |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
      iIntros (ft0 Hft0) "[Hk Hlen]". iSplitR; [done|].
      iApply wp_block_nil.
      iApply (Kdel_int_elim k_p len); [done|]. iFrame "Hk".
      iApply (Kdel_int_elim len_p len); [done|]. iFrame "Hlen".
      iApply (Kdel_int_elim off_p off); [done|]. iFrame "Hoff".
      assert (Hsk_fin :
        match skip_lit with
        | None =>
            exists j0 : Z,
              0 <= j0 < len /\
              vlevel_of_core c1 (SatModel.lit_var (z_nth db1.(l_db_lits) (off + j0) 0)) = c1.(kc_level)
        | Some plit =>
            plit <> 0 /\ 1 <= al0 /\
            SatModel.entails (F_irred_of kd1)
              ((-plit) :: active_seen_neg_lits c1 vs0 ++ z_slice lb0 1 (ll0 - 1))
        end).
      { destruct skip_lit as [plit |]; [refine (conj (proj1 Hsk_pre) (proj2 (proj2 Hsk_pre))) |
                                        exact (proj2 (proj2 Hsk_pre))]. }
      destruct (uip_scan_clause_finish F_orig kd1 vs0 lb0 vs_c lb_c ll0 al0 ll_c al_c t_idx cur_cid skip_lit
                  Hinv Hnu Hlvl_pos Hcid_rng Hg0 Huci_c Hal_le Hmono_c Hsk_fin Hcov_c)
        as [Hal1 Hent1]; fold c1 N in Hal1, Hent1.
      iApply ("HK" $! vs_c lb_c vact_c tick_c ll_c al_c
                with "[%] Hone Hll Hal Hccid Hskv Hst Hcore Hdb Hbump Hps Hpa Hplr Hlvs Hla Hllb").
      refine (conj Htick_c (conj Hlva_c (conj Hibva_c (conj Hal1 (conj Huci_c Hent1))))).
    - (* Step `0 <= k < len`: *)
      intros rem'. unfold I_k.
      iDestruct 1 as (k vs_c lb_c vact_c tick_c ll_c al_c
        [Hk_eq [Hk_b [Htick_c [Hlva_c [Hibva_c [Hal_le [Huci_c [Hmono_c Hcov_c]]]]]]]])
        "(Hk & Hlen & Hoff & Hone & Hll & Hal & Hccid & Hskv & Hst & Hcore & Hdb & Hbump & Hps & Hpa & Hplr & Hlvs & Hla & Hllb & HK)".
      assert (Hk_lt : 0 <= k < len) by lia.
      iStep (wp_cmp_locals tu _ Blt "k"%pstring "len"%pstring k_p len_p 1 1 k len true)
        with "Hk Hlen";
        [solve_local | solve_local |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
      iIntros (ft1 Hft1) "[Hk Hlen]". iExists true. iSplitR; [done|].
      set (kp   := off + k).
      set (qlit := z_nth db1.(l_db_lits) kp 0).
      assert (Hlk_q : db1.(l_db_lits) !! Z.to_nat kp = Some qlit) by (apply lookup_lt_z_nth; unfold kp; lia).
      assert (Hin_q : In qlit (clause_of_db db1 cur_cid))
        by (exact (lookup_in_z_slice db1.(l_db_lits) off len k qlit Hoff_b Hk_lt Hlk_q)).
      pose proof Hcl_v as Hcl_vf; rewrite List.Forall_forall in Hcl_vf.
      destruct (Hcl_vf qlit Hin_q) as [Hv_q Hel_q]; fold N in Hv_q; fold c1 in Hel_q.
      destruct (Hcl_props qlit Hin_q) as [Hq_eq_sk Hq_ne_sk].
      set (qv := Z.abs qlit).
      pose proof (CdclModel.valid_lit_n_var _ _ Hv_q) as Hqv_b; change (SatModel.lit_var qlit) with qv in Hqv_b.
      pose proof (uci_len_vs _ _ _ _ _ _ _ Huci_c) as Hlvs_c.
      pose proof (uci_ib_vs _ _ _ _ _ _ _ Huci_c) as Hibvs_c.
      pose proof (uci_len_lb _ _ _ _ _ _ _ Huci_c) as Hllb_c.
      pose proof (uci_llen_b _ _ _ _ _ _ _ Huci_c) as Hll_b_c.
      pose proof (uci_at_bounds N c1 vs_c lb_c ll_c al_c t_idx eq_refl (proj1 HN_b) Huci_c) as Hal_b_c.
      unfold coreR, dbR, int_arrR.
      iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
      iDestruct "Hdb" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
      iStep (wp_decl_int_op_vars tu _ "kp"%pstring "off"%pstring "k"%pstring Badd _ _
                off_p k_p 1 1 off k kp) with "Hoff Hk";
        [discriminate | discriminate | solve_local | solve_local |
         unfold int_bound, MAX_ARENA_CAP in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold kp, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
      iIntros (kp_p) "Hoff Hk Hkp".
      iStep (wp_decl_int_arr tu _ "qlit"%pstring kernel_cls "db_lits"%pstring "kp"%pstring false)
        with "Hplits Hllits Hkp Hst";
        [discriminate | solve_local | solve_local | unfold kp; lia | exact Hlk_q |].
      iIntros (qlit_p) "Hplits Hllits Hkp Hst Hqlit".
      iStep (wp_decl_mcall1_local _ "qv"%pstring "qlit"%pstring fn_abs_lit m_abs_lit _ _
                this qlit_p 1 1 qlit qv emp (this |-> structR kernel_cls 1$m))
        with "Hst Hqlit";
        [discriminate | solve_local | solve_local | exact m_abs_lit_in_tu | reflexivity | done | |].
      + intros pa1 Qm. iIntros "(Hst & Hpa1 & _ & HQm)".
        iApply (wp_m_abs_lit this pa1 1 qlit with "[$Hpa1 Hst HQm]");
          [unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia|].
        iIntros (rp) "Hpa1 Hrp". iApply ("HQm" with "Hpa1 Hst Hrp").
      + iSplitR; [done|]. iIntros (qv_p) "Hst Hqlit Hqv".
        (* Shared loop-step continuation `k = k + 1`: *)
        match goal with
        | |- _ (wp_block _ ?ρ_cur (_ :: ?ss_k) ?K_kbody) =>
          assert (Hstep_k : forall (vs_n lb_n vact_n : list Z) (tick_n ll_n al_n : Z),
            0 <= tick_n <= 1000000001 ->
            Z.of_nat (length vact_n) = N + 1 ->
            List.Forall (fun a => 0 <= a <= 1000000001) vact_n ->
            al_c <= al_n ->
            UipCoreInv N c1 vs_n lb_n ll_n al_n t_idx ->
            (forall l : Z, In l (active_seen_neg_lits c1 vs_c ++ z_slice lb_c 1 (ll_c - 1)) ->
               In l (active_seen_neg_lits c1 vs_n ++ z_slice lb_n 1 (ll_n - 1))) ->
            (skip_lit = Some qlit \/
             (CdclModel.valid_lit_n N qlit /\ assign_of_core c1 qlit = -1 /\
              vlevel_of_core c1 (SatModel.lit_var qlit) = 0) \/
             In qlit (active_seen_neg_lits c1 vs_n ++ z_slice lb_n 1 (ll_n - 1))) ->
            qv_p   |-> primR Tint 1$m (Vint qv) **
            qlit_p |-> primR Tint 1$m (Vint qlit) **
            kp_p   |-> primR Tint 1$m (Vint kp) **
            k_p    |-> primR Tint 1$m (Vint k) **
            len_p  |-> primR Tint 1$m (Vint len) **
            off_p  |-> primR Tint 1$m (Vint off) **
            one_p  |-> primR Tint 1$m (Vint 1) **
            ll_p   |-> primR Tint 1$m (Vint ll_n) **
            al_p   |-> primR Tint 1$m (Vint al_n) **
            ccid_p |-> primR Tint 1$m (Vint cur_cid) **
            skv_p  |-> primR Tint 1$m (Vint skip_v) **
            this   |-> structR kernel_cls 1$m **
            coreR this 1 c1 **
            dbR   this 1 db1 **
            this ,, _field (Field kernel_cls (field_name.Id "bump_tick"))    |-> primR Tint 1$m (Vint tick_n) **
            this ,, _field (Field kernel_cls (field_name.Id "var_seen"))     |-> primR (Tptr Tint) 1$m (Vptr vseen_p) **
            this ,, _field (Field kernel_cls (field_name.Id "var_activity")) |-> primR (Tptr Tint) 1$m (Vptr vact_p) **
            this ,, _field (Field kernel_cls (field_name.Id "learnt_buf"))   |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
            int_arrR 1 vseen_p  vs_n **
            int_arrR 1 vact_p   vact_n **
            int_arrR 1 learnt_p lb_n **
            (Forall (vs1 lb1 vact1 : list Z) (tick1 ll1 al1 : Z),
               [| 0 <= tick1 <= 1000000001 /\
                  Z.of_nat (length vact1) = N + 1 /\
                  List.Forall (fun a => 0 <= a <= 1000000001) vact1 /\
                  1 <= al1 /\
                  UipCoreInv N c1 vs1 lb1 ll1 al1 t_idx /\
                  SatModel.entails (F_irred_of kd1)
                    (active_seen_neg_lits c1 vs1 ++ z_slice lb1 1 (ll1 - 1)) |] -*
               one_p  |-> primR Tint 1$m (Vint 1) -*
               ll_p   |-> primR Tint 1$m (Vint ll1) -*
               al_p   |-> primR Tint 1$m (Vint al1) -*
               ccid_p |-> primR Tint 1$m (Vint cur_cid) -*
               skv_p  |-> primR Tint 1$m (Vint skip_v) -*
               this   |-> structR kernel_cls 1$m -*
               coreR this 1 c1 -*
               dbR   this 1 db1 -*
               this ,, _field (Field kernel_cls (field_name.Id "bump_tick"))    |-> primR Tint 1$m (Vint tick1) -*
               this ,, _field (Field kernel_cls (field_name.Id "var_seen"))     |-> primR (Tptr Tint) 1$m (Vptr vseen_p) -*
               this ,, _field (Field kernel_cls (field_name.Id "var_activity")) |-> primR (Tptr Tint) 1$m (Vptr vact_p) -*
               this ,, _field (Field kernel_cls (field_name.Id "learnt_buf"))   |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
               int_arrR 1 vseen_p  vs1 -*
               int_arrR 1 vact_p   vact1 -*
               int_arrR 1 learnt_p lb1 -*
               K_cl Normal)
            |-- wp_block tu ρ_cur ss_k K_kbody)
        end.
        { intros vs_n lb_n vact_n tick_n ll_n al_n Htn Hvan Hibvan Haln Hucin Hmonon Hqn.
          iIntros "(Hqv & Hqlit & Hkp & Hk & Hlen & Hoff & Hone & Hll & Hal & Hccid & Hskv & Hst & Hcore & Hdb & Hbump & Hps & Hpa & Hplr & Hlvs & Hla & Hllb & HK)".
          iStep (wp_stmt_op_local_const tu _ "k"%pstring Badd [] _ k_p k 1 (k + 1)) with "Hk";
            [exact cadical_tu_cpp17 | solve_local |
             unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
             unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
          iIntros "Hk". iApply wp_block_nil.
          iApply (Kdel_int_elim qv_p qv); [done|]. iFrame "Hqv".
          iApply (Kdel_int_elim qlit_p qlit); [done|]. iFrame "Hqlit".
          iApply (Kdel_int_elim kp_p kp); [done|]. iFrame "Hkp".
          iApply Kloop_elim_normal. iNext.
          unfold I_k. iExists (k + 1), vs_n, lb_n, vact_n, tick_n, ll_n, al_n. iFrame.
          iPureIntro.
          split; [lia | split; [lia | split; [exact Htn | split; [exact Hvan |
            split; [exact Hibvan | split; [lia | split; [exact Hucin | split]]]]]]].
          - intros l Hl; exact (Hmonon l (Hmono_c l Hl)).
          - intros j Hj. destruct (Z.eq_dec j k) as [-> | Hjk]; [exact Hqn |].
            destruct (Hcov_c j ltac:(lia)) as [Hs | [Hz | Hin]];
              [left; exact Hs | right; left; exact Hz | right; right; exact (Hmonon _ Hin)]. }
        iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (qv <> skip_v))
                  (qv_p  |-> primR Tint 1$m (Vint qv) **
                   skv_p |-> primR Tint 1$m (Vint skip_v)))
          with "Hqv Hskv";
          [intros ?; apply wp_cmp_locals;
             [solve_local | solve_local |
              unfold int_bound, MAX_KERNEL_VARS in *; lia | exact Hib_sk | reflexivity] |].
        iSplit; iIntros (Hqv_ne_b) "[Hqv Hskv]".
        * apply bool_decide_eq_true_1 in Hqv_ne_b.
          destruct (Hq_ne_sk Hqv_ne_b) as [Ha_q Hvt_q].
          destruct (cwf_assigned_vlevel_le _ c1 qlit Hcwf Hv_q ltac:(lia)) as [_ Hqlvl_b].
          change (SatModel.lit_var qlit) with qv in Hvt_q, Hqlvl_b.
          set (seen := z_nth vs_c qv 0).
          assert (Hlk_seen : vs_c !! Z.to_nat qv = Some seen) by (apply lookup_lt_z_nth; lia).
          assert (Hib_seen : int_bound seen) by (unfold seen; eapply Forall_z_nth; [exact Hibvs_c | lia]).
          iStep (wp_decl_int_arr tu _ "seen"%pstring kernel_cls "var_seen"%pstring "qv"%pstring false)
            with "Hps Hlvs Hqv Hst";
            [discriminate | solve_local | solve_local | lia | exact Hlk_seen |].
          iIntros (seen_p) "Hps Hlvs Hqv Hst Hseen".
          iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (seen = 0))
                    (seen_p |-> primR Tint 1$m (Vint seen)))
            with "Hseen";
            [intros ?; apply wp_cmp_local_const;
               [solve_local | exact Hib_seen | exact int_bound_0 | reflexivity] |].
          iSplit; iIntros (Hseen0) "Hseen".
          -- apply bool_decide_eq_true_1 in Hseen0.
             set (qlvl := z_nth c1.(l_vlevel) qv 0).
             assert (Hlk_qlvl : c1.(l_vlevel) !! Z.to_nat qv = Some qlvl) by (apply lookup_lt_z_nth; lia).
             assert (Hqlvl_eq : qlvl = vlevel_of_core c1 qv)
               by (unfold vlevel_of_core; fold N qlvl; replace ((1 <=? qv) && (qv <=? N)) with true by lia; reflexivity).
             iStep (wp_decl_int_arr tu _ "qlvl"%pstring kernel_cls "var_level"%pstring "qv"%pstring false)
               with "Hpl Hvlevel Hqv Hst";
               [discriminate | solve_local | solve_local | lia | exact Hlk_qlvl |].
             iIntros (qlvl_p) "Hpl Hvlevel Hqv Hst Hqlvl".
             iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (qlvl > 0))
                       (qlvl_p |-> primR Tint 1$m (Vint qlvl)))
               with "Hqlvl";
               [intros ?; apply wp_cmp_local_const;
                  [solve_local | unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_0 | reflexivity] |].
             iSplit; iIntros (Hqlvl_gt) "Hqlvl".
             ++ apply bool_decide_eq_true_1 in Hqlvl_gt.
                iStep (wp_stmt_set_arr_vars tu _ kernel_cls "var_seen"%pstring "qv"%pstring "one"%pstring)
                  with "Hps Hlvs Hst Hqv Hone";
                  [exact cadical_tu_cpp17 | solve_local | solve_local | solve_local | lia | exact Hlk_seen |].
                iIntros "Hps Hlvs Hst Hqv Hone".
                iStep (wp_expr_mcall1_local _ "qv"%pstring fn_bump_var m_bump_var _ _
                          this qv_p 1 1 qv
                          (this ,, _field (Field kernel_cls (field_name.Id "max_var"))      |-> primR Tint 1$m (Vint N) **
                           this ,, _field (Field kernel_cls (field_name.Id "bump_tick"))    |-> primR Tint 1$m (Vint tick_c) **
                           this ,, _field (Field kernel_cls (field_name.Id "var_activity")) |-> primR (Tptr Tint) 1$m (Vptr vact_p) **
                           int_arrR 1 vact_p vact_c)
                          (Exists (tick_n : Z) (vact_n : list Z),
                             [| 0 <= tick_n <= 1000000001 /\
                                Z.of_nat (length vact_n) = N + 1 /\
                                List.Forall (fun a => 0 <= a <= 1000000001) vact_n |] **
                             this |-> structR kernel_cls 1$m **
                             this ,, _field (Field kernel_cls (field_name.Id "max_var"))      |-> primR Tint 1$m (Vint N) **
                             this ,, _field (Field kernel_cls (field_name.Id "bump_tick"))    |-> primR Tint 1$m (Vint tick_n) **
                             this ,, _field (Field kernel_cls (field_name.Id "var_activity")) |-> primR (Tptr Tint) 1$m (Vptr vact_p) **
                             int_arrR 1 vact_p vact_n))
                  with "Hst Hqv Hm Hbump Hpa Hla";
                  [solve_local | solve_local | exact m_bump_var_in_tu | reflexivity | done | |].
                ** intros pa1 Qm. iIntros "(Hst & Hpa1 & (Hm & Hbump & Hpa & Hla) & HQm)".
                   iApply (wp_m_bump_var_raw this pa1 vact_p 1 1 1 1 N qv tick_c vact_c
                             with "[$Hst $Hm $Hbump $Hpa $Hla $Hpa1 HQm]");
                     [exact HN_b | exact Hqv_b | exact Htick_c | exact Hlva_c | exact Hibva_c |].
                   iIntros (rp tick_n vact_n Hbn) "Hst Hm Hbump Hpa Hla Hpa1 Hrp".
                   iApply ("HQm" with "Hpa1 [Hst Hm Hbump Hpa Hla] Hrp").
                   iExists tick_n, vact_n; iFrame; iPureIntro; exact Hbn.
                ** iDestruct 1 as (tick_n vact_n [Htick_n [Hlva_n Hibva_n]]) "(Hst & Hm & Hbump & Hpa & Hla)".
                   iIntros "Hqv".
                   iStep (wp_block_if_seq_r tu _ _ _ _ _ _ (bool_decide (qlvl >= c1.(kc_level)))
                             (qlvl_p |-> primR Tint 1$m (Vint qlvl) **
                              this ,, _field (Field kernel_cls (field_name.Id "level")) |-> primR Tint 1$m (Vint c1.(kc_level)) **
                              this |-> structR kernel_cls 1$m))
                     with "Hqlvl Hl Hst";
                     [intros ?; apply wp_cmp_local_field;
                        [solve_local | solve_local |
                         unfold int_bound, MAX_KERNEL_VARS in *; lia |
                         unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity] |].
                   iSplit; iIntros (Hqlvl_ge) "(Hqlvl & Hl & Hst)".
                   --- apply bool_decide_eq_true_1 in Hqlvl_ge.
                       assert (Hqlvl_top : vlevel_of_core c1 (SatModel.lit_var qlit) = c1.(kc_level))
                         by (change (SatModel.lit_var qlit) with qv; lia).
                       destruct (uci_step_at_level _ c1 vs_c lb_c ll_c al_c t_idx qlit
                                   Hcwf Hlvl_pos Huci_c Hv_q Hel_q Ha_q Hseen0 Hqlvl_top Hvt_q)
                         as [Huci_n [Hmono_n Hin_n]].
                       pose proof (uci_at_bounds N c1 (<[Z.to_nat qv := 1]> vs_c) lb_c ll_c (al_c + 1) t_idx
                                     eq_refl (proj1 HN_b) Huci_n) as Hal_b_n.
                       iStep (wp_stmt_op_local_const tu _ "at_level"%pstring Badd [] _
                                 al_p al_c 1 (al_c + 1)) with "Hal";
                         [exact cadical_tu_cpp17 | solve_local |
                          unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
                          unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
                       iIntros "Hal".
                       iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply (Kdel_int_elim qlvl_p qlvl); [done|]. iFrame "Hqlvl".
                       iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply (Kdel_int_elim seen_p seen); [done|]. iFrame "Hseen".
                       iApply Kseq_elim_normal.
                       iApply (Hstep_k (<[Z.to_nat qv := 1]> vs_c) lb_c vact_n tick_n ll_c (al_c + 1)
                                 Htick_n Hlva_n Hibva_n ltac:(lia) Huci_n Hmono_n (or_intror (or_intror Hin_n))).
                       unfold coreR, dbR, int_arrR; iFrame.
                   --- apply bool_decide_eq_false_1 in Hqlvl_ge.
                       assert (Hqlvl_low : 0 < vlevel_of_core c1 (SatModel.lit_var qlit) < c1.(kc_level))
                         by (change (SatModel.lit_var qlit) with qv; lia).
                       destruct (uci_step_below_level _ c1 vs_c lb_c ll_c al_c t_idx qlit
                                   Hcwf Hlvl_pos Huci_c Hv_q Hel_q Ha_q Hseen0 Hqlvl_low)
                         as [Hroom_n [Huci_n [Hmono_n Hin_n]]].
                       assert (Hlk_lb : lb_c !! Z.to_nat ll_c = Some (z_nth lb_c ll_c 0))
                         by (apply lookup_lt_z_nth; lia).
                       iStep (wp_stmt_set_arr_vars tu _ kernel_cls "learnt_buf"%pstring "learnt_len"%pstring "qlit"%pstring)
                         with "Hplr Hllb Hst Hll Hqlit";
                         [exact cadical_tu_cpp17 | solve_local | solve_local | solve_local | lia | exact Hlk_lb |].
                       iIntros "Hplr Hllb Hst Hll Hqlit".
                       iStep (wp_stmt_op_local_const tu _ "learnt_len"%pstring Badd [] _
                                 ll_p ll_c 1 (ll_c + 1)) with "Hll";
                         [exact cadical_tu_cpp17 | solve_local |
                          unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
                          unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
                       iIntros "Hll".
                       iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply (Kdel_int_elim qlvl_p qlvl); [done|]. iFrame "Hqlvl".
                       iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply (Kdel_int_elim seen_p seen); [done|]. iFrame "Hseen".
                       iApply Kseq_elim_normal.
                       iApply (Hstep_k (<[Z.to_nat qv := 1]> vs_c) (<[Z.to_nat ll_c := qlit]> lb_c)
                                 vact_n tick_n (ll_c + 1) al_c
                                 Htick_n Hlva_n Hibva_n ltac:(lia) Huci_n Hmono_n (or_intror (or_intror Hin_n))).
                       unfold coreR, dbR, int_arrR; iFrame.
             ++ apply bool_decide_eq_false_1 in Hqlvl_gt.
                assert (Hqlvl0 : vlevel_of_core c1 (SatModel.lit_var qlit) = 0)
                  by (change (SatModel.lit_var qlit) with qv; lia).
                iApply wp_block_nil.
                iApply (Kdel_int_elim qlvl_p qlvl); [done|]. iFrame "Hqlvl".
                iApply Kseq_elim_normal. iApply wp_block_nil.
                iApply (Kdel_int_elim seen_p seen); [done|]. iFrame "Hseen".
                iApply Kseq_elim_normal.
                iApply (Hstep_k vs_c lb_c vact_c tick_c ll_c al_c
                          Htick_c Hlva_c Hibva_c ltac:(lia) Huci_c (fun _ H => H)
                          (or_intror (or_introl (conj Hv_q (conj Ha_q Hqlvl0))))).
                unfold coreR, dbR, int_arrR; iFrame.
          -- apply bool_decide_eq_false_1 in Hseen0.
             pose proof (uci_seen_already_in _ c1 vs_c lb_c ll_c al_c t_idx qlit
                           Hcwf Huci_c Hv_q Ha_q Hseen0) as Hin_seen.
             iApply wp_block_nil.
             iApply (Kdel_int_elim seen_p seen); [done|]. iFrame "Hseen".
             iApply Kseq_elim_normal.
             iApply (Hstep_k vs_c lb_c vact_c tick_c ll_c al_c
                       Htick_c Hlva_c Hibva_c ltac:(lia) Huci_c (fun _ H => H)
                       (or_intror (or_intror Hin_seen))).
             unfold coreR, dbR, int_arrR; iFrame.
        * apply bool_decide_eq_false_1 in Hqv_ne_b.
          assert (Hqv_eq : SatModel.lit_var qlit = skip_v) by (change (SatModel.lit_var qlit) with qv; lia).
          iApply (Hstep_k vs_c lb_c vact_c tick_c ll_c al_c
                    Htick_c Hlva_c Hibva_c ltac:(lia) Huci_c (fun _ H => H)
                    (or_introl (Hq_eq_sk Hqv_eq))).
          unfold coreR, dbR, int_arrR; iFrame.
    - (* Establish `I_k`: *)
      unfold I_k, dbR, int_arrR. iExists 0, vs0, lb0, vact0, tick0, ll0, al0. iFrame.
      iPureIntro.
      split; [lia | split; [lia | split; [exact Htick0 | split; [exact Hlvact0 |
        split; [exact Hibvact0 | split; [lia | split; [exact Huci0 |
        split; [intros ? H; exact H | intros j Hj; lia]]]]]]]].
  Qed.

  (** Sub-block 3: `cur_cid < 0` decision-scan block inside `while (!done_uip)`: *)
  Local Lemma wp_analyze_uip_scan_dec (ρ : region) (K_dec : Kpred)
      (this one_p ll_p al_p ccid_p skv_p vseen_p vact_p learnt_p : ptr)
      (F_orig : SatModel.cnf) (kd1 : KernelData)
      (vs0 lb0 vact0 : list Z) (tick0 ll0 al0 t_idx cur_cid skip_v : Z) :
    _this ρ = this ->
    _local ρ "one"%pstring = one_p ->
    _local ρ "learnt_len"%pstring = ll_p ->
    _local ρ "at_level"%pstring = al_p ->
    _local ρ "cur_cid"%pstring = ccid_p ->
    _local ρ "skip_v"%pstring = skv_p ->
    KernelInv F_orig kd1 ->
    kd1.(kd_core).(kc_unsat) = false ->
    let c1  := kd1.(kd_core) in
    let db1 := kd1.(kd_db) in
    let N   := c1.(kc_max_var) in
    1 <= c1.(kc_level) ->
    cur_cid < 0 ->
    int_bound skip_v ->
    0 <= tick0 <= 1000000001 ->
    Z.of_nat (length vact0) = N + 1 ->
    List.Forall (fun a => 0 <= a <= 1000000001) vact0 ->
    UipCoreInv N c1 vs0 lb0 ll0 al0 t_idx ->
    UipScanPre F_orig kd1 vs0 lb0 ll0 al0 t_idx cur_cid skip_v ->
    one_p  |-> primR Tint 1$m (Vint 1) **
    ll_p   |-> primR Tint 1$m (Vint ll0) **
    al_p   |-> primR Tint 1$m (Vint al0) **
    ccid_p |-> primR Tint 1$m (Vint cur_cid) **
    skv_p  |-> primR Tint 1$m (Vint skip_v) **
    this   |-> structR kernel_cls 1$m **
    coreR this 1 c1 **
    dbR   this 1 db1 **
    this ,, _field (Field kernel_cls (field_name.Id "bump_tick"))    |-> primR Tint 1$m (Vint tick0) **
    this ,, _field (Field kernel_cls (field_name.Id "var_seen"))     |-> primR (Tptr Tint) 1$m (Vptr vseen_p) **
    this ,, _field (Field kernel_cls (field_name.Id "var_activity")) |-> primR (Tptr Tint) 1$m (Vptr vact_p) **
    this ,, _field (Field kernel_cls (field_name.Id "learnt_buf"))   |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
    int_arrR 1 vseen_p  vs0 **
    int_arrR 1 vact_p   vact0 **
    int_arrR 1 learnt_p lb0 **
    (Forall (vs1 lb1 vact1 : list Z) (tick1 ll1 al1 : Z),
       [| 0 <= tick1 <= 1000000001 /\
          Z.of_nat (length vact1) = N + 1 /\
          List.Forall (fun a => 0 <= a <= 1000000001) vact1 /\
          1 <= al1 /\
          UipCoreInv N c1 vs1 lb1 ll1 al1 t_idx /\
          SatModel.entails (F_irred_of kd1)
            (active_seen_neg_lits c1 vs1 ++ z_slice lb1 1 (ll1 - 1)) |] -*
       one_p  |-> primR Tint 1$m (Vint 1) -*
       ll_p   |-> primR Tint 1$m (Vint ll1) -*
       al_p   |-> primR Tint 1$m (Vint al1) -*
       ccid_p |-> primR Tint 1$m (Vint cur_cid) -*
       skv_p  |-> primR Tint 1$m (Vint skip_v) -*
       this   |-> structR kernel_cls 1$m -*
       coreR this 1 c1 -*
       dbR   this 1 db1 -*
       this ,, _field (Field kernel_cls (field_name.Id "bump_tick"))    |-> primR Tint 1$m (Vint tick1) -*
       this ,, _field (Field kernel_cls (field_name.Id "var_seen"))     |-> primR (Tptr Tint) 1$m (Vptr vseen_p) -*
       this ,, _field (Field kernel_cls (field_name.Id "var_activity")) |-> primR (Tptr Tint) 1$m (Vptr vact_p) -*
       this ,, _field (Field kernel_cls (field_name.Id "learnt_buf"))   |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
       int_arrR 1 vseen_p  vs1 -*
       int_arrR 1 vact_p   vact1 -*
       int_arrR 1 learnt_p lb1 -*
       K_dec Normal)
    |-- wp_block tu ρ analyze_uip_dec_ss K_dec.
  Proof.
    intros Hth Hlone Hlll Hlal Hlcc Hlsk Hinv Hnu c1 db1 N Hlvl_pos Hcid_lt Hib_sk
           Htick0 Hlvact0 Hibvact0 Huci0 Hpre.
    pose proof (kinv_core F_orig kd1 Hinv) as Hcwf; fold c1 db1 in Hcwf.
    pose proof (cwf_vars_bnd _ _ Hcwf) as HN_b; fold N in HN_b.
    pose proof (cwf_lvl_bnd _ _ Hcwf) as Hlvl_b; fold N in Hlvl_b.
    pose proof (cwf_tsz_bnd _ _ Hcwf) as Htsz_b; fold N in Htsz_b.
    pose proof (cwf_len_trail _ _ Hcwf) as Hlen_tr; fold N in Hlen_tr.
    pose proof (cwf_len_control _ _ Hcwf) as Hlen_ct; fold N in Hlen_ct.
    destruct Hpre as [skip_lit [Hsk_pre Hcid_pre]]; fold c1 db1 N in Hsk_pre, Hcid_pre.
    replace (0 <=? cur_cid) with false in Hcid_pre by lia.
    destruct Hcid_pre as [plit [-> [Hent_dec Hdec_props]]].
    destruct Hsk_pre as [Hp_nz [_ [Hal0 Hent_np]]].
    unfold analyze_uip_dec_ss.
    iIntros "(Hone & Hll & Hal & Hccid & Hskv & Hst & Hcore & Hdb & Hbump & Hps & Hpa & Hplr & Hlvs & Hla & Hllb & HK)".
    iApply (wp_decl_int_const tu); [exact int_bound_1|]. iIntros (dl_p) "Hdl".
    set (I_dl := fun (rem : nat) =>
      (Exists (dl : Z) (vs_c lb_c vact_c : list Z) (tick_c ll_c al_c : Z),
         [| dl = c1.(kc_level) + 1 - Z.of_nat rem /\
            1 <= dl <= c1.(kc_level) + 1 /\
            0 <= tick_c <= 1000000001 /\
            Z.of_nat (length vact_c) = N + 1 /\
            List.Forall (fun a => 0 <= a <= 1000000001) vact_c /\
            al0 <= al_c /\
            UipCoreInv N c1 vs_c lb_c ll_c al_c t_idx /\
            (forall l : Z, In l (active_seen_neg_lits c1 vs0 ++ z_slice lb0 1 (ll0 - 1)) ->
               In l (active_seen_neg_lits c1 vs_c ++ z_slice lb_c 1 (ll_c - 1))) /\
            (forall j : Z, 1 <= j < dl ->
               In (- z_nth c1.(l_trail) (control_of_core c1 j) 0)
                  (active_seen_neg_lits c1 vs_c ++ z_slice lb_c 1 (ll_c - 1))) |] **
         dl_p   |-> primR Tint 1$m (Vint dl) **
         one_p  |-> primR Tint 1$m (Vint 1) **
         ll_p   |-> primR Tint 1$m (Vint ll_c) **
         al_p   |-> primR Tint 1$m (Vint al_c) **
         ccid_p |-> primR Tint 1$m (Vint cur_cid) **
         skv_p  |-> primR Tint 1$m (Vint skip_v) **
         this   |-> structR kernel_cls 1$m **
         coreR this 1 c1 **
         dbR   this 1 db1 **
         this ,, _field (Field kernel_cls (field_name.Id "bump_tick"))    |-> primR Tint 1$m (Vint tick_c) **
         this ,, _field (Field kernel_cls (field_name.Id "var_seen"))     |-> primR (Tptr Tint) 1$m (Vptr vseen_p) **
         this ,, _field (Field kernel_cls (field_name.Id "var_activity")) |-> primR (Tptr Tint) 1$m (Vptr vact_p) **
         this ,, _field (Field kernel_cls (field_name.Id "learnt_buf"))   |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
         int_arrR 1 vseen_p  vs_c **
         int_arrR 1 vact_p   vact_c **
         int_arrR 1 learnt_p lb_c **
         (Forall (vs1 lb1 vact1 : list Z) (tick1 ll1 al1 : Z),
            [| 0 <= tick1 <= 1000000001 /\
               Z.of_nat (length vact1) = N + 1 /\
               List.Forall (fun a => 0 <= a <= 1000000001) vact1 /\
               1 <= al1 /\
               UipCoreInv N c1 vs1 lb1 ll1 al1 t_idx /\
               SatModel.entails (F_irred_of kd1)
                 (active_seen_neg_lits c1 vs1 ++ z_slice lb1 1 (ll1 - 1)) |] -*
            one_p  |-> primR Tint 1$m (Vint 1) -*
            ll_p   |-> primR Tint 1$m (Vint ll1) -*
            al_p   |-> primR Tint 1$m (Vint al1) -*
            ccid_p |-> primR Tint 1$m (Vint cur_cid) -*
            skv_p  |-> primR Tint 1$m (Vint skip_v) -*
            this   |-> structR kernel_cls 1$m -*
            coreR this 1 c1 -*
            dbR   this 1 db1 -*
            this ,, _field (Field kernel_cls (field_name.Id "bump_tick"))    |-> primR Tint 1$m (Vint tick1) -*
            this ,, _field (Field kernel_cls (field_name.Id "var_seen"))     |-> primR (Tptr Tint) 1$m (Vptr vseen_p) -*
            this ,, _field (Field kernel_cls (field_name.Id "var_activity")) |-> primR (Tptr Tint) 1$m (Vptr vact_p) -*
            this ,, _field (Field kernel_cls (field_name.Id "learnt_buf"))   |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
            int_arrR 1 vseen_p  vs1 -*
            int_arrR 1 vact_p   vact1 -*
            int_arrR 1 learnt_p lb1 -*
            K_dec Normal))%I).
    iApply (wp_block_while_fuel tu _ _ _ _ _ I_dl (Z.to_nat c1.(kc_level))
              with "[Hdl Hone Hll Hal Hccid Hskv Hst Hcore Hdb Hbump Hps Hpa Hplr Hlvs Hla Hllb HK]").
    - (* Base `rem = 0` (`dl = c1.(kc_level) + 1`): *)
      unfold I_dl.
      iDestruct 1 as (dl vs_c lb_c vact_c tick_c ll_c al_c
        [Hdl_eq [Hdl_b [Htick_c [Hlva_c [Hibva_c [Hal_le [Huci_c [Hmono_c Hcov_c]]]]]]]])
        "(Hdl & Hone & Hll & Hal & Hccid & Hskv & Hst & Hcore & Hdb & Hbump & Hps & Hpa & Hplr & Hlvs & Hla & Hllb & HK)".
      replace dl with (c1.(kc_level) + 1) in * by lia.
      unfold coreR.
      iDestruct "Hcore" as "(Hm & Hu & Hl & Hcore_rest)".
      iStep (wp_cmp_local_field tu _ Ble "dl"%pstring kernel_cls "level"%pstring
                dl_p this 1 1 1 (c1.(kc_level) + 1) c1.(kc_level) false)
        with "Hdl Hl Hst";
        [solve_local | solve_local |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
      iIntros (ft0 Hft0) "(Hdl & Hl & Hst)". iSplitR; [done|].
      iApply wp_block_nil.
      iApply (Kdel_int_elim dl_p (c1.(kc_level) + 1)); [done|]. iFrame "Hdl".
      destruct (uip_scan_decisions_finish F_orig kd1 vs0 lb0 vs_c lb_c ll0 al0 ll_c al_c plit
                  Hinv Hnu Hp_nz Hal0 Hal_le Hmono_c Hent_np Hent_dec
                  (fun j Hj => Hcov_c j ltac:(unfold c1 in *; lia)))
        as [Hal1 Hent1]; fold c1 in Hent1.
      iApply ("HK" $! vs_c lb_c vact_c tick_c ll_c al_c
                with "[%] Hone Hll Hal Hccid Hskv Hst [$Hm $Hu $Hl $Hcore_rest] Hdb Hbump Hps Hpa Hplr Hlvs Hla Hllb").
      refine (conj Htick_c (conj Hlva_c (conj Hibva_c (conj Hal1 (conj Huci_c Hent1))))).
    - (* Step `1 <= dl <= c1.(kc_level)`: *)
      intros rem'. unfold I_dl.
      iDestruct 1 as (dl vs_c lb_c vact_c tick_c ll_c al_c
        [Hdl_eq [Hdl_b [Htick_c [Hlva_c [Hibva_c [Hal_le [Huci_c [Hmono_c Hcov_c]]]]]]]])
        "(Hdl & Hone & Hll & Hal & Hccid & Hskv & Hst & Hcore & Hdb & Hbump & Hps & Hpa & Hplr & Hlvs & Hla & Hllb & HK)".
      assert (Hdl_le : 1 <= dl <= c1.(kc_level)) by lia.
      unfold coreR, int_arrR.
      iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
      iStep (wp_cmp_local_field tu _ Ble "dl"%pstring kernel_cls "level"%pstring
                dl_p this 1 1 1 dl c1.(kc_level) true)
        with "Hdl Hl Hst";
        [solve_local | solve_local |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
      iIntros (ft1 Hft1) "(Hdl & Hl & Hst)". iExists true. iSplitR; [done|].
      destruct (Hdec_props dl Hdl_le)
        as [Hdpos_lt [Hv_q [Hel_q [Ha_q [Hlvl_q Hne_sk]]]]]; fold c1 N in Hv_q, Hel_q, Ha_q, Hlvl_q.
      destruct (cwf_control_levels _ _ Hcwf dl Hdl_le) as [Hdpos_tr _].
      set (d_pos  := control_of_core c1 dl) in *.
      set (d_true := z_nth c1.(l_trail) d_pos 0) in *.
      set (qlit   := -d_true) in *.
      set (qv     := Z.abs qlit).
      pose proof (CdclModel.valid_lit_n_var _ _ Hv_q) as Hqv_b; change (SatModel.lit_var qlit) with qv in Hqv_b.
      destruct (cwf_assigned_vlevel_le _ c1 qlit Hcwf Hv_q ltac:(lia)) as [Hvt_q_tr _].
      assert (Hvt_q_lt : vtrail_of_core c1 (SatModel.lit_var qlit) < t_idx).
      { destruct (cwf_trail_entries _ _ Hcwf d_pos Hdpos_tr) as [dli [Hdli [_ [_ [_ [Hvt_dli _]]]]]].
        assert (Hdt_eq : d_true = dli) by (unfold d_true; apply z_nth_lookup; [lia | exact Hdli]).
        subst dli; unfold qlit; replace (SatModel.lit_var (-d_true)) with (SatModel.lit_var d_true) by (unfold SatModel.lit_var; lia).
        lia. }
      assert (Hlk_dpos : c1.(l_control) !! Z.to_nat dl = Some d_pos)
        by (unfold d_pos, control_of_core; apply lookup_lt_z_nth; lia).
      assert (Hlk_dtrue : c1.(l_trail) !! Z.to_nat d_pos = Some d_true)
        by (unfold d_true; apply lookup_lt_z_nth; lia).
      pose proof (uci_len_vs _ _ _ _ _ _ _ Huci_c) as Hlvs_c.
      pose proof (uci_ib_vs _ _ _ _ _ _ _ Huci_c) as Hibvs_c.
      pose proof (uci_len_lb _ _ _ _ _ _ _ Huci_c) as Hllb_c.
      pose proof (uci_llen_b _ _ _ _ _ _ _ Huci_c) as Hll_b_c.
      pose proof (uci_at_bounds N c1 vs_c lb_c ll_c al_c t_idx eq_refl (proj1 HN_b) Huci_c) as Hal_b_c.
      iStep (wp_decl_int_arr tu _ "d_pos"%pstring kernel_cls "control_buf"%pstring "dl"%pstring false)
        with "Hpc Hctrl Hdl Hst";
        [discriminate | solve_local | solve_local | lia | exact Hlk_dpos |].
      iIntros (dpos_p) "Hpc Hctrl Hdl Hst Hdpos".
      iStep (wp_decl_int_arr tu _ "d_true"%pstring kernel_cls "trail_buf"%pstring "d_pos"%pstring false)
        with "Hptr Htrail Hdpos Hst";
        [discriminate | solve_local | solve_local | lia | exact Hlk_dtrue |].
      iIntros (dt_p) "Hptr Htrail Hdpos Hst Hdtrue".
      iStep (wp_decl_int_neg_var _ "qlit"%pstring "d_true"%pstring _ _ dt_p 1 d_true)
        with "Hdtrue";
        [discriminate | solve_local |
         unfold qlit, CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia |
         unfold qlit, CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia |].
      iIntros (qlit_p) "Hdtrue Hqlit".
      iStep (wp_decl_mcall1_local _ "qv"%pstring "qlit"%pstring fn_abs_lit m_abs_lit _ _
                this qlit_p 1 1 qlit qv emp (this |-> structR kernel_cls 1$m))
        with "Hst Hqlit";
        [discriminate | solve_local | solve_local | exact m_abs_lit_in_tu | reflexivity | done | |].
      + intros pa1 Qm. iIntros "(Hst & Hpa1 & _ & HQm)".
        iApply (wp_m_abs_lit this pa1 1 qlit with "[$Hpa1 Hst HQm]");
          [unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia|].
        iIntros (rp) "Hpa1 Hrp". iApply ("HQm" with "Hpa1 Hst Hrp").
      + iSplitR; [done|]. iIntros (qv_p) "Hst Hqlit Hqv".
        match goal with
        | |- _ (wp_block _ ?ρ_cur (_ :: ?ss_dl) ?K_dlbody) =>
          assert (Hstep_dl : forall (vs_n lb_n vact_n : list Z) (tick_n ll_n al_n : Z),
            0 <= tick_n <= 1000000001 ->
            Z.of_nat (length vact_n) = N + 1 ->
            List.Forall (fun a => 0 <= a <= 1000000001) vact_n ->
            al_c <= al_n ->
            UipCoreInv N c1 vs_n lb_n ll_n al_n t_idx ->
            (forall l : Z, In l (active_seen_neg_lits c1 vs_c ++ z_slice lb_c 1 (ll_c - 1)) ->
               In l (active_seen_neg_lits c1 vs_n ++ z_slice lb_n 1 (ll_n - 1))) ->
            In qlit (active_seen_neg_lits c1 vs_n ++ z_slice lb_n 1 (ll_n - 1)) ->
            qv_p   |-> primR Tint 1$m (Vint qv) **
            qlit_p |-> primR Tint 1$m (Vint qlit) **
            dt_p   |-> primR Tint 1$m (Vint d_true) **
            dpos_p |-> primR Tint 1$m (Vint d_pos) **
            dl_p   |-> primR Tint 1$m (Vint dl) **
            one_p  |-> primR Tint 1$m (Vint 1) **
            ll_p   |-> primR Tint 1$m (Vint ll_n) **
            al_p   |-> primR Tint 1$m (Vint al_n) **
            ccid_p |-> primR Tint 1$m (Vint cur_cid) **
            skv_p  |-> primR Tint 1$m (Vint skip_v) **
            this   |-> structR kernel_cls 1$m **
            coreR this 1 c1 **
            dbR   this 1 db1 **
            this ,, _field (Field kernel_cls (field_name.Id "bump_tick"))    |-> primR Tint 1$m (Vint tick_n) **
            this ,, _field (Field kernel_cls (field_name.Id "var_seen"))     |-> primR (Tptr Tint) 1$m (Vptr vseen_p) **
            this ,, _field (Field kernel_cls (field_name.Id "var_activity")) |-> primR (Tptr Tint) 1$m (Vptr vact_p) **
            this ,, _field (Field kernel_cls (field_name.Id "learnt_buf"))   |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
            int_arrR 1 vseen_p  vs_n **
            int_arrR 1 vact_p   vact_n **
            int_arrR 1 learnt_p lb_n **
            (Forall (vs1 lb1 vact1 : list Z) (tick1 ll1 al1 : Z),
               [| 0 <= tick1 <= 1000000001 /\
                  Z.of_nat (length vact1) = N + 1 /\
                  List.Forall (fun a => 0 <= a <= 1000000001) vact1 /\
                  1 <= al1 /\
                  UipCoreInv N c1 vs1 lb1 ll1 al1 t_idx /\
                  SatModel.entails (F_irred_of kd1)
                    (active_seen_neg_lits c1 vs1 ++ z_slice lb1 1 (ll1 - 1)) |] -*
               one_p  |-> primR Tint 1$m (Vint 1) -*
               ll_p   |-> primR Tint 1$m (Vint ll1) -*
               al_p   |-> primR Tint 1$m (Vint al1) -*
               ccid_p |-> primR Tint 1$m (Vint cur_cid) -*
               skv_p  |-> primR Tint 1$m (Vint skip_v) -*
               this   |-> structR kernel_cls 1$m -*
               coreR this 1 c1 -*
               dbR   this 1 db1 -*
               this ,, _field (Field kernel_cls (field_name.Id "bump_tick"))    |-> primR Tint 1$m (Vint tick1) -*
               this ,, _field (Field kernel_cls (field_name.Id "var_seen"))     |-> primR (Tptr Tint) 1$m (Vptr vseen_p) -*
               this ,, _field (Field kernel_cls (field_name.Id "var_activity")) |-> primR (Tptr Tint) 1$m (Vptr vact_p) -*
               this ,, _field (Field kernel_cls (field_name.Id "learnt_buf"))   |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
               int_arrR 1 vseen_p  vs1 -*
               int_arrR 1 vact_p   vact1 -*
               int_arrR 1 learnt_p lb1 -*
               K_dec Normal)
            |-- wp_block tu ρ_cur ss_dl K_dlbody)
        end.
        { intros vs_n lb_n vact_n tick_n ll_n al_n Htn Hvan Hibvan Haln Hucin Hmonon Hqn.
          iIntros "(Hqv & Hqlit & Hdtrue & Hdpos & Hdl & Hone & Hll & Hal & Hccid & Hskv & Hst & Hcore & Hdb & Hbump & Hps & Hpa & Hplr & Hlvs & Hla & Hllb & HK)".
          iStep (wp_stmt_op_local_const tu _ "dl"%pstring Badd [] _ dl_p dl 1 (dl + 1)) with "Hdl";
            [exact cadical_tu_cpp17 | solve_local |
             unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
             unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
          iIntros "Hdl". iApply wp_block_nil.
          iApply (Kdel_int_elim qv_p qv); [done|]. iFrame "Hqv".
          iApply (Kdel_int_elim qlit_p qlit); [done|]. iFrame "Hqlit".
          iApply (Kdel_int_elim dt_p d_true); [done|]. iFrame "Hdtrue".
          iApply (Kdel_int_elim dpos_p d_pos); [done|]. iFrame "Hdpos".
          iApply Kloop_elim_normal. iNext.
          unfold I_dl. iExists (dl + 1), vs_n, lb_n, vact_n, tick_n, ll_n, al_n. iFrame.
          iPureIntro.
          split; [lia | split; [lia | split; [exact Htn | split; [exact Hvan |
            split; [exact Hibvan | split; [lia | split; [exact Hucin | split]]]]]]].
          - intros l Hl; exact (Hmonon l (Hmono_c l Hl)).
          - intros j Hj. destruct (Z.eq_dec j dl) as [-> | Hjdl];
              [exact Hqn | exact (Hmonon _ (Hcov_c j ltac:(lia)))]. }
        iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (qv <> skip_v))
                  (qv_p  |-> primR Tint 1$m (Vint qv) **
                   skv_p |-> primR Tint 1$m (Vint skip_v)))
          with "Hqv Hskv";
          [intros ?; apply wp_cmp_locals;
             [solve_local | solve_local |
              unfold int_bound, MAX_KERNEL_VARS in *; lia | exact Hib_sk | reflexivity] |].
        iSplit; iIntros (Hqv_ne_b) "[Hqv Hskv]".
        * set (seen := z_nth vs_c qv 0).
          assert (Hlk_seen : vs_c !! Z.to_nat qv = Some seen) by (apply lookup_lt_z_nth; lia).
          assert (Hib_seen : int_bound seen) by (unfold seen; eapply Forall_z_nth; [exact Hibvs_c | lia]).
          iStep (wp_decl_int_arr tu _ "seen"%pstring kernel_cls "var_seen"%pstring "qv"%pstring false)
            with "Hps Hlvs Hqv Hst";
            [discriminate | solve_local | solve_local | lia | exact Hlk_seen |].
          iIntros (seen_p) "Hps Hlvs Hqv Hst Hseen".
          iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (seen = 0))
                    (seen_p |-> primR Tint 1$m (Vint seen)))
            with "Hseen";
            [intros ?; apply wp_cmp_local_const;
               [solve_local | exact Hib_seen | exact int_bound_0 | reflexivity] |].
          iSplit; iIntros (Hseen0) "Hseen".
          -- apply bool_decide_eq_true_1 in Hseen0.
             iStep (wp_stmt_set_arr_vars tu _ kernel_cls "var_seen"%pstring "qv"%pstring "one"%pstring)
               with "Hps Hlvs Hst Hqv Hone";
               [exact cadical_tu_cpp17 | solve_local | solve_local | solve_local | lia | exact Hlk_seen |].
             iIntros "Hps Hlvs Hst Hqv Hone".
             iStep (wp_expr_mcall1_local _ "qv"%pstring fn_bump_var m_bump_var _ _
                       this qv_p 1 1 qv
                       (this ,, _field (Field kernel_cls (field_name.Id "max_var"))      |-> primR Tint 1$m (Vint N) **
                        this ,, _field (Field kernel_cls (field_name.Id "bump_tick"))    |-> primR Tint 1$m (Vint tick_c) **
                        this ,, _field (Field kernel_cls (field_name.Id "var_activity")) |-> primR (Tptr Tint) 1$m (Vptr vact_p) **
                        int_arrR 1 vact_p vact_c)
                       (Exists (tick_n : Z) (vact_n : list Z),
                          [| 0 <= tick_n <= 1000000001 /\
                             Z.of_nat (length vact_n) = N + 1 /\
                             List.Forall (fun a => 0 <= a <= 1000000001) vact_n |] **
                          this |-> structR kernel_cls 1$m **
                          this ,, _field (Field kernel_cls (field_name.Id "max_var"))      |-> primR Tint 1$m (Vint N) **
                          this ,, _field (Field kernel_cls (field_name.Id "bump_tick"))    |-> primR Tint 1$m (Vint tick_n) **
                          this ,, _field (Field kernel_cls (field_name.Id "var_activity")) |-> primR (Tptr Tint) 1$m (Vptr vact_p) **
                          int_arrR 1 vact_p vact_n))
               with "Hst Hqv Hm Hbump Hpa Hla";
               [solve_local | solve_local | exact m_bump_var_in_tu | reflexivity | done | |].
             ++ intros pa1 Qm. iIntros "(Hst & Hpa1 & (Hm & Hbump & Hpa & Hla) & HQm)".
                iApply (wp_m_bump_var_raw this pa1 vact_p 1 1 1 1 N qv tick_c vact_c
                          with "[$Hst $Hm $Hbump $Hpa $Hla $Hpa1 HQm]");
                  [exact HN_b | exact Hqv_b | exact Htick_c | exact Hlva_c | exact Hibva_c |].
                iIntros (rp tick_n vact_n Hbn) "Hst Hm Hbump Hpa Hla Hpa1 Hrp".
                iApply ("HQm" with "Hpa1 [Hst Hm Hbump Hpa Hla] Hrp").
                iExists tick_n, vact_n; iFrame; iPureIntro; exact Hbn.
             ++ iDestruct 1 as (tick_n vact_n [Htick_n [Hlva_n Hibva_n]]) "(Hst & Hm & Hbump & Hpa & Hla)".
                iIntros "Hqv".
                iStep (wp_block_if_seq_r tu _ _ _ _ _ _ (bool_decide (dl >= c1.(kc_level)))
                          (dl_p |-> primR Tint 1$m (Vint dl) **
                           this ,, _field (Field kernel_cls (field_name.Id "level")) |-> primR Tint 1$m (Vint c1.(kc_level)) **
                           this |-> structR kernel_cls 1$m))
                  with "Hdl Hl Hst";
                  [intros ?; apply wp_cmp_local_field;
                     [solve_local | solve_local |
                      unfold int_bound, MAX_KERNEL_VARS in *; lia |
                      unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity] |].
                iSplit; iIntros (Hdl_ge) "(Hdl & Hl & Hst)".
                ** apply bool_decide_eq_true_1 in Hdl_ge.
                   assert (Hlvl_top : vlevel_of_core c1 (SatModel.lit_var qlit) = c1.(kc_level)) by lia.
                   destruct (uci_step_at_level _ c1 vs_c lb_c ll_c al_c t_idx qlit
                               Hcwf Hlvl_pos Huci_c Hv_q Hel_q Ha_q Hseen0 Hlvl_top Hvt_q_lt)
                     as [Huci_n [Hmono_n Hin_n]].
                   pose proof (uci_at_bounds N c1 (<[Z.to_nat qv := 1]> vs_c) lb_c ll_c (al_c + 1) t_idx
                                 eq_refl (proj1 HN_b) Huci_n) as Hal_b_n.
                   iStep (wp_stmt_op_local_const tu _ "at_level"%pstring Badd [] _
                             al_p al_c 1 (al_c + 1)) with "Hal";
                     [exact cadical_tu_cpp17 | solve_local |
                      unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
                      unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
                   iIntros "Hal".
                   iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                   iApply Kseq_elim_normal. iApply wp_block_nil.
                   iApply (Kdel_int_elim seen_p seen); [done|]. iFrame "Hseen".
                   iApply Kseq_elim_normal.
                   iApply (Hstep_dl (<[Z.to_nat qv := 1]> vs_c) lb_c vact_n tick_n ll_c (al_c + 1)
                             Htick_n Hlva_n Hibva_n ltac:(lia) Huci_n Hmono_n Hin_n).
                   unfold coreR, int_arrR; iFrame.
                ** apply bool_decide_eq_false_1 in Hdl_ge.
                   assert (Hlvl_low : 0 < vlevel_of_core c1 (SatModel.lit_var qlit) < c1.(kc_level)) by lia.
                   destruct (uci_step_below_level _ c1 vs_c lb_c ll_c al_c t_idx qlit
                               Hcwf Hlvl_pos Huci_c Hv_q Hel_q Ha_q Hseen0 Hlvl_low)
                     as [Hroom_n [Huci_n [Hmono_n Hin_n]]].
                   assert (Hlk_lb : lb_c !! Z.to_nat ll_c = Some (z_nth lb_c ll_c 0))
                     by (apply lookup_lt_z_nth; lia).
                   iStep (wp_stmt_set_arr_vars tu _ kernel_cls "learnt_buf"%pstring "learnt_len"%pstring "qlit"%pstring)
                     with "Hplr Hllb Hst Hll Hqlit";
                     [exact cadical_tu_cpp17 | solve_local | solve_local | solve_local | lia | exact Hlk_lb |].
                   iIntros "Hplr Hllb Hst Hll Hqlit".
                   iStep (wp_stmt_op_local_const tu _ "learnt_len"%pstring Badd [] _
                             ll_p ll_c 1 (ll_c + 1)) with "Hll";
                     [exact cadical_tu_cpp17 | solve_local |
                      unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
                      unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
                   iIntros "Hll".
                   iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                   iApply Kseq_elim_normal. iApply wp_block_nil.
                   iApply (Kdel_int_elim seen_p seen); [done|]. iFrame "Hseen".
                   iApply Kseq_elim_normal.
                   iApply (Hstep_dl (<[Z.to_nat qv := 1]> vs_c) (<[Z.to_nat ll_c := qlit]> lb_c)
                             vact_n tick_n (ll_c + 1) al_c
                             Htick_n Hlva_n Hibva_n ltac:(lia) Huci_n Hmono_n Hin_n).
                   unfold coreR, int_arrR; iFrame.
          -- apply bool_decide_eq_false_1 in Hseen0.
             pose proof (uci_seen_already_in _ c1 vs_c lb_c ll_c al_c t_idx qlit
                           Hcwf Huci_c Hv_q Ha_q Hseen0) as Hin_seen.
             iApply wp_block_nil.
             iApply (Kdel_int_elim seen_p seen); [done|]. iFrame "Hseen".
             iApply Kseq_elim_normal.
             iApply (Hstep_dl vs_c lb_c vact_c tick_c ll_c al_c
                       Htick_c Hlva_c Hibva_c ltac:(lia) Huci_c (fun _ H => H) Hin_seen).
             unfold coreR, int_arrR; iFrame.
        * apply bool_decide_eq_false_1 in Hqv_ne_b.
          exfalso; apply Hne_sk; change (SatModel.lit_var qlit) with qv; lia.
    - (* Establish `I_dl`: *)
      unfold I_dl. iExists 1, vs0, lb0, vact0, tick0, ll0, al0. iFrame.
      iPureIntro.
      split; [lia | split; [lia | split; [exact Htick0 | split; [exact Hlvact0 |
        split; [exact Hibvact0 | split; [lia | split; [exact Huci0 |
        split; [intros ? H; exact H | intros j Hj; lia]]]]]]]].
  Qed.

  (** Sub-block 4: `while (!found_trail)` backward trail walk to highest seen literal: *)
  Local Lemma wp_analyze_uip_trail (ρ : region) (ss : list Stmt) (K : Kpred)
      (this tidx_p ft_p plit_p pv_p vseen_p : ptr)
      (num_clauses : Z) (c1 : CoreData) (vs1 lb1 : list Z) (ll1 al1 t_idx : Z) :
    _this ρ = this ->
    _local ρ "t_idx"%pstring = tidx_p ->
    _local ρ "found_trail"%pstring = ft_p ->
    _local ρ "pivot_lit"%pstring = plit_p ->
    _local ρ "pivot_v"%pstring = pv_p ->
    CoreWF num_clauses c1 ->
    t_idx <= c1.(kc_trail_sz) ->
    1 <= al1 ->
    UipCoreInv c1.(kc_max_var) c1 vs1 lb1 ll1 al1 t_idx ->
    tidx_p |-> primR Tint 1$m (Vint t_idx) **
    ft_p   |-> primR Tbool 1$m (Vbool false) **
    plit_p |-> primR Tint 1$m (Vint 0) **
    pv_p   |-> primR Tint 1$m (Vint 0) **
    this   |-> structR kernel_cls 1$m **
    coreR this 1 c1 **
    this ,, _field (Field kernel_cls (field_name.Id "var_seen")) |-> primR (Tptr Tint) 1$m (Vptr vseen_p) **
    int_arrR 1 vseen_p vs1 **
    (Forall p_idx : Z,
       let plit := z_nth c1.(l_trail) p_idx 0 in
       let pv   := SatModel.lit_var plit in
       [| 0 <= p_idx < t_idx /\
          z_nth vs1 pv 0 <> 0 /\
          vlevel_of_core c1 pv = c1.(kc_level) /\
          (forall v : Z, 1 <= v <= c1.(kc_max_var) -> v <> pv ->
             z_nth vs1 v 0 <> 0 ->
             vlevel_of_core c1 v = c1.(kc_level) ->
             vtrail_of_core c1 v < p_idx) |] -*
       tidx_p |-> primR Tint 1$m (Vint p_idx) -*
       ft_p   |-> primR Tbool 1$m (Vbool true) -*
       plit_p |-> primR Tint 1$m (Vint plit) -*
       pv_p   |-> primR Tint 1$m (Vint pv) -*
       this   |-> structR kernel_cls 1$m -*
       coreR this 1 c1 -*
       this ,, _field (Field kernel_cls (field_name.Id "var_seen")) |-> primR (Tptr Tint) 1$m (Vptr vseen_p) -*
       int_arrR 1 vseen_p vs1 -*
       wp_block tu ρ ss K)
    |-- wp_block tu ρ (analyze_s_uip_trail :: ss) K.
  Proof.
    intros Hth Hlti Hlft Hlpl Hlpv Hcwf Ht_le Hal1 Huci.
    set (N := c1.(kc_max_var)) in *.
    pose proof (cwf_vars_bnd _ _ Hcwf) as HN_b; fold N in HN_b.
    pose proof (cwf_lvl_bnd _ _ Hcwf) as Hlvl_b; fold N in Hlvl_b.
    pose proof (cwf_tsz_bnd _ _ Hcwf) as Htsz_b; fold N in Htsz_b.
    pose proof (cwf_len_trail _ _ Hcwf) as Hlen_tr; fold N in Hlen_tr.
    pose proof (cwf_len_vlevel _ _ Hcwf) as Hlen_vl; fold N in Hlen_vl.
    pose proof (uci_len_vs _ _ _ _ _ _ _ Huci) as Hlvs.
    pose proof (uci_ib_vs _ _ _ _ _ _ _ Huci) as Hibvs.
    pose proof (uci_at_eq _ _ _ _ _ _ _ Huci) as Hat_eq.
    destruct (seen_at_lvl_trail_max_exists num_clauses c1 vs1 t_idx Hcwf Ht_le ltac:(lia))
      as [p_idx [Hp_rng [Hp_nz [Hp_lvl [Hp_hi Hp_lt]]]]].
    { intros v Hv Hvz Hvl.
      destruct (uci_seen_props _ _ _ _ _ _ _ Huci v Hv Hvz) as (_ & Hav & _ & Hvt & _).
      refine (conj Hav (Hvt Hvl)). }
    set (plit := z_nth c1.(l_trail) p_idx 0) in *.
    set (pv   := SatModel.lit_var plit) in *.
    iIntros "(Htidx & Hft & Hplit & Hpv & Hst & Hcore & Hps & Hlvs & Hnext)".
    set (I_tr := fun (rem_tr : nat) =>
      (Exists (t_c pl_c pv_c : Z) (ft_c : bool),
         [| match rem_tr with
            | 0%nat => ft_c = true /\ t_c = p_idx /\ pl_c = plit /\ pv_c = pv
            | S r'  => ft_c = false /\ t_c = p_idx + Z.of_nat (S r') /\ t_c <= t_idx
            end |] **
         tidx_p |-> primR Tint 1$m (Vint t_c) **
         ft_p   |-> primR Tbool 1$m (Vbool ft_c) **
         plit_p |-> primR Tint 1$m (Vint pl_c) **
         pv_p   |-> primR Tint 1$m (Vint pv_c) **
         this   |-> structR kernel_cls 1$m **
         coreR this 1 c1 **
         this ,, _field (Field kernel_cls (field_name.Id "var_seen")) |-> primR (Tptr Tint) 1$m (Vptr vseen_p) **
         int_arrR 1 vseen_p vs1 **
         (Forall p_idx' : Z,
            let plit' := z_nth c1.(l_trail) p_idx' 0 in
            let pv'   := SatModel.lit_var plit' in
            [| 0 <= p_idx' < t_idx /\
               z_nth vs1 pv' 0 <> 0 /\
               vlevel_of_core c1 pv' = c1.(kc_level) /\
               (forall v : Z, 1 <= v <= N -> v <> pv' ->
                  z_nth vs1 v 0 <> 0 ->
                  vlevel_of_core c1 v = c1.(kc_level) ->
                  vtrail_of_core c1 v < p_idx') |] -*
            tidx_p |-> primR Tint 1$m (Vint p_idx') -*
            ft_p   |-> primR Tbool 1$m (Vbool true) -*
            plit_p |-> primR Tint 1$m (Vint plit') -*
            pv_p   |-> primR Tint 1$m (Vint pv') -*
            this   |-> structR kernel_cls 1$m -*
            coreR this 1 c1 -*
            this ,, _field (Field kernel_cls (field_name.Id "var_seen")) |-> primR (Tptr Tint) 1$m (Vptr vseen_p) -*
            int_arrR 1 vseen_p vs1 -*
            wp_block tu ρ ss K))%I).
    unfold analyze_s_uip_trail.
    iApply (wp_block_while_fuel tu _ _ _ _ _ I_tr (Z.to_nat (t_idx - p_idx))
              with "[Htidx Hft Hplit Hpv Hst Hcore Hps Hlvs Hnext]").
    - (* Base `rem_tr = 0` (`found_trail = true`, `t_c = p_idx`): *)
      unfold I_tr.
      iDestruct 1 as (t_c pl_c pv_c ft_c [-> [-> [-> ->]]])
        "(Htidx & Hft & Hplit & Hpv & Hst & Hcore & Hps & Hlvs & Hnext)".
      iStep (wp_cmp_not_local_bool _ "found_trail"%pstring ft_p 1 true) with "Hft";
        [solve_local |].
      iIntros (ft0 Hft0) "Hft". iSplitR; [done|].
      iApply ("Hnext" $! p_idx with "[%] Htidx Hft Hplit Hpv Hst Hcore Hps Hlvs").
      refine (conj Hp_rng (conj Hp_nz (conj Hp_lvl Hp_lt))).
    - (* Step `rem_tr = S r'`: *)
      intros r'. unfold I_tr.
      iDestruct 1 as (t_c pl_c pv_c ft_c [-> [Ht_eq Ht_ub]])
        "(Htidx & Hft & Hplit & Hpv & Hst & Hcore & Hps & Hlvs & Hnext)".
      iStep (wp_cmp_not_local_bool _ "found_trail"%pstring ft_p 1 false) with "Hft";
        [solve_local |].
      iIntros (ft1 Hft1) "Hft". iExists true. iSplitR; [done|].
      iStep (wp_block_if_seq_r tu _ _ _ _ _ _ (bool_decide (t_c <= 0))
                (tidx_p |-> primR Tint 1$m (Vint t_c)))
        with "Htidx";
        [intros ?; apply wp_cmp_local_const;
           [solve_local | unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_0 | reflexivity] |].
      iSplit; iIntros (Ht_le0) "Htidx";
        [apply bool_decide_eq_true_1 in Ht_le0; lia |].
      apply bool_decide_eq_false_1 in Ht_le0.
      set (cidx := t_c - 1).
      assert (Hcidx_tr : 0 <= cidx < c1.(kc_trail_sz)) by (unfold cidx; lia).
      destruct (cwf_trail_entries _ _ Hcwf cidx Hcidx_tr)
        as [cli [Hlk_cli [Hv_cli [_ [_ [_ Hlvl_cli]]]]]]; fold N in Hv_cli.
      set (cand_lit := z_nth c1.(l_trail) cidx 0).
      assert (Hcl_eq : cand_lit = cli) by (unfold cand_lit; apply z_nth_lookup; [lia | exact Hlk_cli]).
      subst cli.
      assert (Hlk_cl : c1.(l_trail) !! Z.to_nat cidx = Some cand_lit) by exact Hlk_cli.
      set (cand_v := Z.abs cand_lit).
      pose proof (CdclModel.valid_lit_n_var _ _ Hv_cli) as Hcv_b; change (SatModel.lit_var cand_lit) with cand_v in Hcv_b.
      set (cseen := z_nth vs1 cand_v 0).
      assert (Hlk_cs : vs1 !! Z.to_nat cand_v = Some cseen) by (apply lookup_lt_z_nth; lia).
      assert (Hib_cs : int_bound cseen) by (unfold cseen; eapply Forall_z_nth; [exact Hibvs | lia]).
      unfold coreR, int_arrR.
      iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hp & He & Hpv_f & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
      iStep (wp_stmt_op_local_const tu _ "t_idx"%pstring Bsub _ _ tidx_p t_c 1 cidx) with "Htidx";
        [exact cadical_tu_cpp17 | solve_local |
         unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
         unfold cidx, int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
      iIntros "Htidx".
      iStep (wp_decl_int_arr tu _ "cand_lit"%pstring kernel_cls "trail_buf"%pstring "t_idx"%pstring false)
        with "Hptr Htrail Htidx Hst";
        [discriminate | solve_local | solve_local | unfold cidx; lia | exact Hlk_cl |].
      iIntros (clit_p) "Hptr Htrail Htidx Hst Hclit".
      iStep (wp_decl_mcall1_local _ "cand_v"%pstring "cand_lit"%pstring fn_abs_lit m_abs_lit _ _
                this clit_p 1 1 cand_lit cand_v emp (this |-> structR kernel_cls 1$m))
        with "Hst Hclit";
        [discriminate | solve_local | solve_local | exact m_abs_lit_in_tu | reflexivity | done | |].
      + intros pa1 Qm. iIntros "(Hst & Hpa1 & _ & HQm)".
        iApply (wp_m_abs_lit this pa1 1 cand_lit with "[$Hpa1 Hst HQm]");
          [unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia|].
        iIntros (rp) "Hpa1 Hrp". iApply ("HQm" with "Hpa1 Hst Hrp").
      + iSplitR; [done|]. iIntros (cv_p) "Hst Hclit Hcv".
        iStep (wp_decl_int_arr tu _ "cseen"%pstring kernel_cls "var_seen"%pstring "cand_v"%pstring false)
          with "Hps Hlvs Hcv Hst";
          [discriminate | solve_local | solve_local | lia | exact Hlk_cs |].
        iIntros (cs_p) "Hps Hlvs Hcv Hst Hcseen".
        iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (cseen <> 0))
                  (cs_p |-> primR Tint 1$m (Vint cseen)))
          with "Hcseen";
          [intros ?; apply wp_cmp_local_const;
             [solve_local | exact Hib_cs | exact int_bound_0 | reflexivity] |].
        iSplit; iIntros (Hcs_nz) "Hcseen".
        * apply bool_decide_eq_true_1 in Hcs_nz.
          set (clvl := z_nth c1.(l_vlevel) cand_v 0).
          assert (Hlk_clvl : c1.(l_vlevel) !! Z.to_nat cand_v = Some clvl) by (apply lookup_lt_z_nth; lia).
          assert (Hclvl_eq : clvl = vlevel_of_core c1 cand_v)
            by (unfold vlevel_of_core; fold N clvl; replace ((1 <=? cand_v) && (cand_v <=? N)) with true by lia; reflexivity).
          assert (Hclvl_b : 0 <= clvl <= N)
            by (unfold clvl; eapply Forall_z_nth; [exact (cwf_ib_vlevel _ _ Hcwf) | lia]).
          iStep (wp_decl_int_arr tu _ "clvl"%pstring kernel_cls "var_level"%pstring "cand_v"%pstring false)
            with "Hpl Hvlevel Hcv Hst";
            [discriminate | solve_local | solve_local | lia | exact Hlk_clvl |].
          iIntros (clvl_p) "Hpl Hvlevel Hcv Hst Hclvl".
          iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (clvl = c1.(kc_level)))
                    (clvl_p |-> primR Tint 1$m (Vint clvl) **
                     this ,, _field (Field kernel_cls (field_name.Id "level")) |-> primR Tint 1$m (Vint c1.(kc_level)) **
                     this |-> structR kernel_cls 1$m))
            with "Hclvl Hl Hst";
            [intros ?; apply wp_cmp_local_field;
               [solve_local | solve_local |
                unfold int_bound, MAX_KERNEL_VARS in *; lia |
                unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity] |].
          iSplit; iIntros (Hclvl_top) "(Hclvl & Hl & Hst)".
          -- apply bool_decide_eq_true_1 in Hclvl_top.
             assert (Hr0 : r' = 0%nat).
             { destruct r' as [|r'']; [reflexivity|].
               exfalso; destruct (Hp_hi cidx ltac:(unfold cidx; lia)) as [Hz_bad | Hlvl_bad];
                 [fold cand_lit in Hz_bad; change (SatModel.lit_var cand_lit) with cand_v in Hz_bad; unfold cseen in Hcs_nz; congruence |
                  fold cand_lit in Hlvl_bad; change (SatModel.lit_var cand_lit) with cand_v in Hlvl_bad; congruence]. }
             subst r'.
             assert (Hcidx_eq : cidx = p_idx) by (unfold cidx; lia).
             assert (Hclit_eq : cand_lit = plit) by (unfold cand_lit, plit; rewrite Hcidx_eq; reflexivity).
             assert (Hcv_eq : cand_v = pv) by (unfold cand_v, pv, SatModel.lit_var; rewrite Hclit_eq; reflexivity).
             iStep (wp_stmt_set_local_var tu _ "pivot_lit"%pstring "cand_lit"%pstring _ _
                       plit_p clit_p 1 pl_c cand_lit) with "Hplit Hclit";
               [exact cadical_tu_cpp17 | solve_local | solve_local |].
             iIntros "Hplit Hclit".
             iStep (wp_stmt_set_local_var tu _ "pivot_v"%pstring "cand_v"%pstring _ _
                       pv_p cv_p 1 pv_c cand_v) with "Hpv Hcv";
               [exact cadical_tu_cpp17 | solve_local | solve_local |].
             iIntros "Hpv Hcv".
             iStep (wp_stmt_set_local_bool tu _ "found_trail"%pstring [] _ ft_p false true) with "Hft";
               [exact cadical_tu_cpp17 | solve_local |].
             iIntros "Hft".
             iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
             iApply (Kdel_int_elim clvl_p clvl); [done|]. iFrame "Hclvl".
             iApply Kseq_elim_normal. iApply wp_block_nil.
             iApply (Kdel_int_elim cs_p cseen); [done|]. iFrame "Hcseen".
             iApply (Kdel_int_elim cv_p cand_v); [done|]. iFrame "Hcv".
             iApply (Kdel_int_elim clit_p cand_lit); [done|]. iFrame "Hclit".
             iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
             unfold I_tr, coreR, int_arrR. iExists cidx, cand_lit, cand_v, true. iFrame.
             iPureIntro; refine (conj eq_refl (conj Hcidx_eq (conj Hclit_eq Hcv_eq))).
          -- apply bool_decide_eq_false_1 in Hclvl_top.
             destruct r' as [|r''];
               [exfalso; assert (Hcidx_eq : t_c - 1 = p_idx) by lia;
                unfold cand_v, cand_lit, cidx in Hclvl_eq; rewrite Hcidx_eq in Hclvl_eq;
                fold plit in Hclvl_eq; change (Z.abs plit) with pv in Hclvl_eq; lia |].
             iApply wp_block_nil.
             iApply (Kdel_int_elim clvl_p clvl); [done|]. iFrame "Hclvl".
             iApply Kseq_elim_normal. iApply wp_block_nil.
             iApply (Kdel_int_elim cs_p cseen); [done|]. iFrame "Hcseen".
             iApply (Kdel_int_elim cv_p cand_v); [done|]. iFrame "Hcv".
             iApply (Kdel_int_elim clit_p cand_lit); [done|]. iFrame "Hclit".
             iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
             unfold I_tr, coreR, int_arrR. iExists cidx, pl_c, pv_c, false. iFrame.
             iPureIntro; unfold cidx; split; [reflexivity | lia].
        * apply bool_decide_eq_false_1 in Hcs_nz.
          destruct r' as [|r''];
            [exfalso; assert (Hcidx_eq : t_c - 1 = p_idx) by lia;
             unfold cseen, cand_v, cand_lit, cidx in Hcs_nz; rewrite Hcidx_eq in Hcs_nz;
             fold plit in Hcs_nz; change (Z.abs plit) with pv in Hcs_nz; lia |].
          iApply wp_block_nil.
          iApply (Kdel_int_elim cs_p cseen); [done|]. iFrame "Hcseen".
          iApply (Kdel_int_elim cv_p cand_v); [done|]. iFrame "Hcv".
          iApply (Kdel_int_elim clit_p cand_lit); [done|]. iFrame "Hclit".
          iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
          unfold I_tr, coreR, int_arrR. iExists cidx, pl_c, pv_c, false. iFrame.
          iPureIntro; unfold cidx; split; [reflexivity | lia].
    - (* Establish `I_tr`: *)
      unfold I_tr. iExists t_idx, 0, 0, false. iFrame. iPureIntro.
      destruct (Z.to_nat (t_idx - p_idx)) as [|r0] eqn:Hrem0; [lia|].
      split; [reflexivity | lia].
  Qed.

  (** Sub-block 5: Outer 1-UIP resolution loop `while (!done_uip)`: *)
  Local Lemma wp_analyze_uip_loop (ρ : region) (ss : list Stmt) (K : Kpred)
      (this one_p zero_p ll_p al_p ccid_p skv_p tidx_p uip_p duip_p
       vseen_p vact_p learnt_p : ptr)
      (F_orig : SatModel.cnf) (kd1 : KernelData) (confl_cid : Z) :
    _this ρ = this ->
    _local ρ "one"%pstring = one_p ->
    _local ρ "zero"%pstring = zero_p ->
    _local ρ "learnt_len"%pstring = ll_p ->
    _local ρ "at_level"%pstring = al_p ->
    _local ρ "cur_cid"%pstring = ccid_p ->
    _local ρ "skip_v"%pstring = skv_p ->
    _local ρ "t_idx"%pstring = tidx_p ->
    _local ρ "uip_lit"%pstring = uip_p ->
    _local ρ "done_uip"%pstring = duip_p ->
    KernelInv F_orig kd1 ->
    kd1.(kd_core).(kc_unsat) = false ->
    let c1  := kd1.(kd_core) in
    let db1 := kd1.(kd_db) in
    let h0  := kd1.(kd_heur) in
    let N   := c1.(kc_max_var) in
    1 <= c1.(kc_level) ->
    0 <= confl_cid < db1.(kdb_num_clauses) ->
    UipCoreInv N c1 h0.(l_vseen) h0.(l_learnt) 1 0 c1.(kc_trail_sz) ->
    UipScanPre F_orig kd1 h0.(l_vseen) h0.(l_learnt) 1 0 c1.(kc_trail_sz) confl_cid 0 ->
    one_p  |-> primR Tint 1$m (Vint 1) **
    zero_p |-> primR Tint 1$m (Vint 0) **
    ll_p   |-> primR Tint 1$m (Vint 1) **
    al_p   |-> primR Tint 1$m (Vint 0) **
    ccid_p |-> primR Tint 1$m (Vint confl_cid) **
    skv_p  |-> primR Tint 1$m (Vint 0) **
    tidx_p |-> primR Tint 1$m (Vint c1.(kc_trail_sz)) **
    uip_p  |-> primR Tint 1$m (Vint 0) **
    duip_p |-> primR Tbool 1$m (Vbool false) **
    this   |-> structR kernel_cls 1$m **
    coreR this 1 c1 **
    dbR   this 1 db1 **
    this ,, _field (Field kernel_cls (field_name.Id "bump_tick"))    |-> primR Tint 1$m (Vint h0.(kh_bump_tick)) **
    this ,, _field (Field kernel_cls (field_name.Id "var_seen"))     |-> primR (Tptr Tint) 1$m (Vptr vseen_p) **
    this ,, _field (Field kernel_cls (field_name.Id "var_activity")) |-> primR (Tptr Tint) 1$m (Vptr vact_p) **
    this ,, _field (Field kernel_cls (field_name.Id "learnt_buf"))   |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
    int_arrR 1 vseen_p  h0.(l_vseen) **
    int_arrR 1 vact_p   h0.(l_vact) **
    int_arrR 1 learnt_p h0.(l_learnt) **
    (Forall (vs_u lb_u vact_u : list Z) (tick_u ll_u al_u ccid_u skv_u tidx_u uip_lit : Z),
       [| 0 <= tick_u <= 1000000001 /\
          Z.of_nat (length vact_u) = N + 1 /\
          List.Forall (fun a => 0 <= a <= 1000000001) vact_u /\
          CdclModel.valid_lit_n N uip_lit /\
          elim_of_core c1 (SatModel.lit_var uip_lit) = false /\
          vlevel_of_core c1 (SatModel.lit_var uip_lit) = c1.(kc_level) /\
          MinLoopInv F_orig kd1 uip_lit ll_u 1 1 vs_u lb_u |] -*
       one_p  |-> primR Tint 1$m (Vint 1) -*
       zero_p |-> primR Tint 1$m (Vint 0) -*
       ll_p   |-> primR Tint 1$m (Vint ll_u) -*
       al_p   |-> primR Tint 1$m (Vint al_u) -*
       ccid_p |-> primR Tint 1$m (Vint ccid_u) -*
       skv_p  |-> primR Tint 1$m (Vint skv_u) -*
       tidx_p |-> primR Tint 1$m (Vint tidx_u) -*
       uip_p  |-> primR Tint 1$m (Vint uip_lit) -*
       duip_p |-> primR Tbool 1$m (Vbool true) -*
       this   |-> structR kernel_cls 1$m -*
       coreR this 1 c1 -*
       dbR   this 1 db1 -*
       this ,, _field (Field kernel_cls (field_name.Id "bump_tick"))    |-> primR Tint 1$m (Vint tick_u) -*
       this ,, _field (Field kernel_cls (field_name.Id "var_seen"))     |-> primR (Tptr Tint) 1$m (Vptr vseen_p) -*
       this ,, _field (Field kernel_cls (field_name.Id "var_activity")) |-> primR (Tptr Tint) 1$m (Vptr vact_p) -*
       this ,, _field (Field kernel_cls (field_name.Id "learnt_buf"))   |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
       int_arrR 1 vseen_p  vs_u -*
       int_arrR 1 vact_p   vact_u -*
       int_arrR 1 learnt_p lb_u -*
       wp_block tu ρ ss K)
    |-- wp_block tu ρ (analyze_s_uip :: ss) K.
  Proof.
    intros Hth Hlone Hlzero Hlll Hlal Hlcc Hlsk Hlti Hluip Hldu Hinv Hnu c1 db1 h0 N
           Hlvl_pos Hcid0 Huci0 Hpre0.
    pose proof (kinv_core F_orig kd1 Hinv) as Hcwf; fold c1 db1 in Hcwf.
    pose proof (kinv_heur F_orig kd1 Hinv) as Hhwf; fold c1 h0 N in Hhwf.
    pose proof (kinv_db   F_orig kd1 Hinv) as Hdbwf; fold c1 db1 N in Hdbwf.
    pose proof (cwf_vars_bnd _ _ Hcwf) as HN_b; fold N in HN_b.
    pose proof (cwf_tsz_bnd _ _ Hcwf) as Htsz_b; fold N in Htsz_b.
    pose proof (cwf_len_vreason _ _ Hcwf) as Hlen_vr; fold N in Hlen_vr.
    pose proof (dbwf_cnt_bnd _ _ _ Hdbwf) as Hcnt_b.
    pose proof (dbwf_ccap_bnd _ _ _ Hdbwf) as Hcc_b.
    iIntros "(Hone & Hzero & Hll & Hal & Hccid & Hskv & Htidx & Huip & Hduip & Hst & Hcore & Hdb & Hbump & Hps & Hpa & Hplr & Hlvs & Hla & Hllb & Hnext)".
    set (I_uip := fun (rem_u : nat) =>
      (Exists (vs_c lb_c vact_c : list Z) (tick_c ll_c al_c ccid_c skv_c tidx_c uip_c : Z) (duip : bool),
         [| 0 <= tick_c <= 1000000001 /\
            Z.of_nat (length vact_c) = N + 1 /\
            List.Forall (fun a => 0 <= a <= 1000000001) vact_c /\
            int_bound ccid_c /\ int_bound skv_c /\
            if duip then
              CdclModel.valid_lit_n N uip_c /\
              elim_of_core c1 (SatModel.lit_var uip_c) = false /\
              vlevel_of_core c1 (SatModel.lit_var uip_c) = c1.(kc_level) /\
              MinLoopInv F_orig kd1 uip_c ll_c 1 1 vs_c lb_c
            else
              (1 <= rem_u)%nat /\
              0 <= tidx_c <= c1.(kc_trail_sz) /\
              tidx_c < Z.of_nat rem_u /\
              UipCoreInv N c1 vs_c lb_c ll_c al_c tidx_c /\
              UipScanPre F_orig kd1 vs_c lb_c ll_c al_c tidx_c ccid_c skv_c |] **
         one_p  |-> primR Tint 1$m (Vint 1) **
         zero_p |-> primR Tint 1$m (Vint 0) **
         ll_p   |-> primR Tint 1$m (Vint ll_c) **
         al_p   |-> primR Tint 1$m (Vint al_c) **
         ccid_p |-> primR Tint 1$m (Vint ccid_c) **
         skv_p  |-> primR Tint 1$m (Vint skv_c) **
         tidx_p |-> primR Tint 1$m (Vint tidx_c) **
         uip_p  |-> primR Tint 1$m (Vint uip_c) **
         duip_p |-> primR Tbool 1$m (Vbool duip) **
         this   |-> structR kernel_cls 1$m **
         coreR this 1 c1 **
         dbR   this 1 db1 **
         this ,, _field (Field kernel_cls (field_name.Id "bump_tick"))    |-> primR Tint 1$m (Vint tick_c) **
         this ,, _field (Field kernel_cls (field_name.Id "var_seen"))     |-> primR (Tptr Tint) 1$m (Vptr vseen_p) **
         this ,, _field (Field kernel_cls (field_name.Id "var_activity")) |-> primR (Tptr Tint) 1$m (Vptr vact_p) **
         this ,, _field (Field kernel_cls (field_name.Id "learnt_buf"))   |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
         int_arrR 1 vseen_p  vs_c **
         int_arrR 1 vact_p   vact_c **
         int_arrR 1 learnt_p lb_c **
         (Forall (vs_u lb_u vact_u : list Z) (tick_u ll_u al_u ccid_u skv_u tidx_u uip_lit : Z),
            [| 0 <= tick_u <= 1000000001 /\
               Z.of_nat (length vact_u) = N + 1 /\
               List.Forall (fun a => 0 <= a <= 1000000001) vact_u /\
               CdclModel.valid_lit_n N uip_lit /\
               elim_of_core c1 (SatModel.lit_var uip_lit) = false /\
               vlevel_of_core c1 (SatModel.lit_var uip_lit) = c1.(kc_level) /\
               MinLoopInv F_orig kd1 uip_lit ll_u 1 1 vs_u lb_u |] -*
            one_p  |-> primR Tint 1$m (Vint 1) -*
            zero_p |-> primR Tint 1$m (Vint 0) -*
            ll_p   |-> primR Tint 1$m (Vint ll_u) -*
            al_p   |-> primR Tint 1$m (Vint al_u) -*
            ccid_p |-> primR Tint 1$m (Vint ccid_u) -*
            skv_p  |-> primR Tint 1$m (Vint skv_u) -*
            tidx_p |-> primR Tint 1$m (Vint tidx_u) -*
            uip_p  |-> primR Tint 1$m (Vint uip_lit) -*
            duip_p |-> primR Tbool 1$m (Vbool true) -*
            this   |-> structR kernel_cls 1$m -*
            coreR this 1 c1 -*
            dbR   this 1 db1 -*
            this ,, _field (Field kernel_cls (field_name.Id "bump_tick"))    |-> primR Tint 1$m (Vint tick_u) -*
            this ,, _field (Field kernel_cls (field_name.Id "var_seen"))     |-> primR (Tptr Tint) 1$m (Vptr vseen_p) -*
            this ,, _field (Field kernel_cls (field_name.Id "var_activity")) |-> primR (Tptr Tint) 1$m (Vptr vact_p) -*
            this ,, _field (Field kernel_cls (field_name.Id "learnt_buf"))   |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
            int_arrR 1 vseen_p  vs_u -*
            int_arrR 1 vact_p   vact_u -*
            int_arrR 1 learnt_p lb_u -*
            wp_block tu ρ ss K))%I).
    unfold analyze_s_uip.
    iApply (wp_block_while_fuel tu _ _ _ _ _ I_uip (S (Z.to_nat c1.(kc_trail_sz)))
              with "[Hone Hzero Hll Hal Hccid Hskv Htidx Huip Hduip Hst Hcore Hdb Hbump Hps Hpa Hplr Hlvs Hla Hllb Hnext]").
    - (* Base `rem_u = 0`: `duip` must be `true`! *)
      unfold I_uip.
      iDestruct 1 as (vs_c lb_c vact_c tick_c ll_c al_c ccid_c skv_c tidx_c uip_c duip
        [Htick_c [Hlva_c [Hibva_c [Hib_cc [Hib_sk Hdu_br]]]]])
        "(Hone & Hzero & Hll & Hal & Hccid & Hskv & Htidx & Huip & Hduip & Hst & Hcore & Hdb & Hbump & Hps & Hpa & Hplr & Hlvs & Hla & Hllb & Hnext)".
      destruct duip; [|lia].
      iStep (wp_cmp_not_local_bool _ "done_uip"%pstring duip_p 1 true) with "Hduip";
        [solve_local |].
      iIntros (ft0 Hft0) "Hduip". iSplitR; [done|].
      iApply ("Hnext" $! vs_c lb_c vact_c tick_c ll_c al_c ccid_c skv_c tidx_c uip_c
                with "[%] Hone Hzero Hll Hal Hccid Hskv Htidx Huip Hduip Hst Hcore Hdb Hbump Hps Hpa Hplr Hlvs Hla Hllb").
      refine (conj Htick_c (conj Hlva_c (conj Hibva_c Hdu_br))).
    - (* Step `rem_u = S rem_u'`: *)
      intros rem_u'. unfold I_uip.
      iDestruct 1 as (vs_c lb_c vact_c tick_c ll_c al_c ccid_c skv_c tidx_c uip_c duip
        [Htick_c [Hlva_c [Hibva_c [Hib_cc [Hib_sk Hdu_br]]]]])
        "(Hone & Hzero & Hll & Hal & Hccid & Hskv & Htidx & Huip & Hduip & Hst & Hcore & Hdb & Hbump & Hps & Hpa & Hplr & Hlvs & Hla & Hllb & Hnext)".
      iStep (wp_cmp_not_local_bool _ "done_uip"%pstring duip_p 1 duip) with "Hduip";
        [solve_local |].
      iIntros (ft1 Hft1) "Hduip".
      destruct duip.
      + iExists false. iSplitR; [done|].
        iApply ("Hnext" $! vs_c lb_c vact_c tick_c ll_c al_c ccid_c skv_c tidx_c uip_c
                  with "[%] Hone Hzero Hll Hal Hccid Hskv Htidx Huip Hduip Hst Hcore Hdb Hbump Hps Hpa Hplr Hlvs Hla Hllb").
        refine (conj Htick_c (conj Hlva_c (conj Hibva_c Hdu_br))).
      + destruct Hdu_br as [_ [Ht_rng [Ht_lt_rem [Huci_c Hpre_c]]]].
        iExists true. iSplitR; [done|].
        (* Join continuation right after `if (cur_cid >= 0)` scan: *)
        match goal with
        | |- _ (wp_block _ ?ρ_ub (Sif _ _ _ _ _ :: ?ss_after_scan) ?K_ubody) =>
          assert (Hafter_scan : forall (vs1 lb1 vact1 : list Z) (tick1 ll1 al1 : Z),
            0 <= tick1 <= 1000000001 ->
            Z.of_nat (length vact1) = N + 1 ->
            List.Forall (fun a => 0 <= a <= 1000000001) vact1 ->
            1 <= al1 ->
            UipCoreInv N c1 vs1 lb1 ll1 al1 tidx_c ->
            SatModel.entails (F_irred_of kd1)
              (active_seen_neg_lits c1 vs1 ++ z_slice lb1 1 (ll1 - 1)) ->
            one_p  |-> primR Tint 1$m (Vint 1) **
            zero_p |-> primR Tint 1$m (Vint 0) **
            ll_p   |-> primR Tint 1$m (Vint ll1) **
            al_p   |-> primR Tint 1$m (Vint al1) **
            ccid_p |-> primR Tint 1$m (Vint ccid_c) **
            skv_p  |-> primR Tint 1$m (Vint skv_c) **
            tidx_p |-> primR Tint 1$m (Vint tidx_c) **
            uip_p  |-> primR Tint 1$m (Vint uip_c) **
            duip_p |-> primR Tbool 1$m (Vbool false) **
            this   |-> structR kernel_cls 1$m **
            coreR this 1 c1 **
            dbR   this 1 db1 **
            this ,, _field (Field kernel_cls (field_name.Id "bump_tick"))    |-> primR Tint 1$m (Vint tick1) **
            this ,, _field (Field kernel_cls (field_name.Id "var_seen"))     |-> primR (Tptr Tint) 1$m (Vptr vseen_p) **
            this ,, _field (Field kernel_cls (field_name.Id "var_activity")) |-> primR (Tptr Tint) 1$m (Vptr vact_p) **
            this ,, _field (Field kernel_cls (field_name.Id "learnt_buf"))   |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
            int_arrR 1 vseen_p  vs1 **
            int_arrR 1 vact_p   vact1 **
            int_arrR 1 learnt_p lb1 **
            (Forall (vs_u lb_u vact_u : list Z) (tick_u ll_u al_u ccid_u skv_u tidx_u uip_lit : Z),
               [| 0 <= tick_u <= 1000000001 /\
                  Z.of_nat (length vact_u) = N + 1 /\
                  List.Forall (fun a => 0 <= a <= 1000000001) vact_u /\
                  CdclModel.valid_lit_n N uip_lit /\
                  elim_of_core c1 (SatModel.lit_var uip_lit) = false /\
                  vlevel_of_core c1 (SatModel.lit_var uip_lit) = c1.(kc_level) /\
                  MinLoopInv F_orig kd1 uip_lit ll_u 1 1 vs_u lb_u |] -*
               one_p  |-> primR Tint 1$m (Vint 1) -*
               zero_p |-> primR Tint 1$m (Vint 0) -*
               ll_p   |-> primR Tint 1$m (Vint ll_u) -*
               al_p   |-> primR Tint 1$m (Vint al_u) -*
               ccid_p |-> primR Tint 1$m (Vint ccid_u) -*
               skv_p  |-> primR Tint 1$m (Vint skv_u) -*
               tidx_p |-> primR Tint 1$m (Vint tidx_u) -*
               uip_p  |-> primR Tint 1$m (Vint uip_lit) -*
               duip_p |-> primR Tbool 1$m (Vbool true) -*
               this   |-> structR kernel_cls 1$m -*
               coreR this 1 c1 -*
               dbR   this 1 db1 -*
               this ,, _field (Field kernel_cls (field_name.Id "bump_tick"))    |-> primR Tint 1$m (Vint tick_u) -*
               this ,, _field (Field kernel_cls (field_name.Id "var_seen"))     |-> primR (Tptr Tint) 1$m (Vptr vseen_p) -*
               this ,, _field (Field kernel_cls (field_name.Id "var_activity")) |-> primR (Tptr Tint) 1$m (Vptr vact_p) -*
               this ,, _field (Field kernel_cls (field_name.Id "learnt_buf"))   |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
               int_arrR 1 vseen_p  vs_u -*
               int_arrR 1 vact_p   vact_u -*
               int_arrR 1 learnt_p lb_u -*
               wp_block tu ρ ss K)
            |-- wp_block tu ρ_ub ss_after_scan K_ubody)
        end.
        { intros vs1 lb1 vact1 tick1 ll1 al1 Htick1 Hlva1 Hibva1 Hal1 Huci1 Hent1.
          iIntros "(Hone & Hzero & Hll & Hal & Hccid & Hskv & Htidx & Huip & Hduip & Hst & Hcore & Hdb & Hbump & Hps & Hpa & Hplr & Hlvs & Hla & Hllb & Hnext)".
          pose proof (uci_at_bounds N c1 vs1 lb1 ll1 al1 tidx_c eq_refl (proj1 HN_b) Huci1) as Hal1_b.
          iApply (wp_decl_bool_const tu); iIntros (ft_p) "Hft".
          iApply (wp_decl_int_const tu); [exact int_bound_0|]. iIntros (plit_p) "Hplit".
          iApply (wp_decl_int_const tu); [exact int_bound_0|]. iIntros (pv_p) "Hpv".
          iStep (wp_analyze_uip_trail _ _ _ this tidx_p ft_p plit_p pv_p vseen_p
                    db1.(kdb_num_clauses) c1 vs1 lb1 ll1 al1 tidx_c)
            with "Htidx Hft Hplit Hpv Hst Hcore Hps Hlvs";
            [solve_local | solve_local | solve_local | solve_local | solve_local |
             exact Hcwf | exact (proj2 Ht_rng) | exact Hal1 | exact Huci1 |].
          iIntros (p_idx) "(%Hp_rng & %Hp_nz & %Hp_lvl & %Hp_lt) Htidx Hft Hplit Hpv Hst Hcore Hps Hlvs".
          set (plit := z_nth c1.(l_trail) p_idx 0).
          set (pv   := SatModel.lit_var plit).
          destruct (uci_pivot_step F_orig kd1 vs1 lb1 ll1 al1 tidx_c p_idx
                      Hinv Hnu Hlvl_pos (proj2 Ht_rng) Huci1 Hent1 Hp_rng Hp_nz Hp_lvl Hp_lt)
            as (Hv_p & Hv_np & Hel_p & _ & _ & _ & Huci_p & Hent_np & Hdone_br & Hcont_br).
          fold c1 db1 N plit pv in Hv_p, Hv_np, Hel_p, Huci_p, Hent_np, Hdone_br, Hcont_br.
          pose proof (CdclModel.valid_lit_n_var _ _ Hv_p) as Hpv_b; fold pv in Hpv_b.
          pose proof (uci_len_vs _ _ _ _ _ _ _ Huci1) as Hlvs1.
          pose proof (uci_len_lb _ _ _ _ _ _ _ Huci1) as Hllb1.
          set (al' := al1 - 1).
          iStep (wp_stmt_op_local_const tu _ "at_level"%pstring Bsub _ _ al_p al1 1 al') with "Hal";
            [exact cadical_tu_cpp17 | solve_local |
             unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
             unfold al', int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
          iIntros "Hal".
          unfold coreR, int_arrR.
          iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hp & He & Hpv_f & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
          iStep (wp_expr_mcall1_local _ "pivot_v"%pstring fn_bump_var m_bump_var _ _
                    this pv_p 1 1 pv
                    (this ,, _field (Field kernel_cls (field_name.Id "max_var"))      |-> primR Tint 1$m (Vint N) **
                     this ,, _field (Field kernel_cls (field_name.Id "bump_tick"))    |-> primR Tint 1$m (Vint tick1) **
                     this ,, _field (Field kernel_cls (field_name.Id "var_activity")) |-> primR (Tptr Tint) 1$m (Vptr vact_p) **
                     vact_p |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) vact1)
                    (Exists (tick2 : Z) (vact2 : list Z),
                       [| 0 <= tick2 <= 1000000001 /\
                          Z.of_nat (length vact2) = N + 1 /\
                          List.Forall (fun a => 0 <= a <= 1000000001) vact2 |] **
                       this |-> structR kernel_cls 1$m **
                       this ,, _field (Field kernel_cls (field_name.Id "max_var"))      |-> primR Tint 1$m (Vint N) **
                       this ,, _field (Field kernel_cls (field_name.Id "bump_tick"))    |-> primR Tint 1$m (Vint tick2) **
                       this ,, _field (Field kernel_cls (field_name.Id "var_activity")) |-> primR (Tptr Tint) 1$m (Vptr vact_p) **
                       vact_p |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) vact2))
            with "Hst Hpv Hm Hbump Hpa Hla";
            [solve_local | solve_local | exact m_bump_var_in_tu | reflexivity | done | |].
          - intros pa1 Qm. iIntros "(Hst & Hpa1 & (Hm & Hbump & Hpa & Hla) & HQm)".
            iApply (wp_m_bump_var_raw this pa1 vact_p 1 1 1 1 N pv tick1 vact1
                      with "[$Hst $Hm $Hbump $Hpa $Hla $Hpa1 HQm]");
              [exact HN_b | exact Hpv_b | exact Htick1 | exact Hlva1 | exact Hibva1 |].
            iIntros (rp tick2 vact2 Hb2) "Hst Hm Hbump Hpa Hla Hpa1 Hrp".
            iApply ("HQm" with "Hpa1 [Hst Hm Hbump Hpa Hla] Hrp").
            iExists tick2, vact2; iFrame; iPureIntro; exact Hb2.
          - iDestruct 1 as (tick2 vact2 [Htick2 [Hlva2 Hibva2]]) "(Hst & Hm & Hbump & Hpa & Hla)".
            iIntros "Hpv".
            assert (Hlk_vs_pv : vs1 !! Z.to_nat pv = Some (z_nth vs1 pv 0)) by (apply lookup_lt_z_nth; lia).
            iStep (wp_block_if_seq_r tu _ _ _ _ _ _ (bool_decide (al' <= 0))
                      (al_p |-> primR Tint 1$m (Vint al')))
              with "Hal";
              [intros ?; apply wp_cmp_local_const;
                 [solve_local | unfold al', int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_0 | reflexivity] |].
            iSplit; iIntros (Hal_le0) "Hal".
            + apply bool_decide_eq_true_1 in Hal_le0.
              assert (Hal0_eq : al' = 0) by (unfold al' in *; lia).
              destruct (Hdone_br Hal0_eq) as [_ Hent_uip].
              assert (Hlk_lb0 : lb1 !! 0%nat = Some (z_nth lb1 0 0))
                by (change 0%nat with (Z.to_nat 0); apply lookup_lt_z_nth; lia).
              iStep (wp_stmt_set_local_neg_var _ "uip_lit"%pstring "pivot_lit"%pstring _ _
                        uip_p plit_p 1 uip_c plit)
                with "Huip Hplit";
                [solve_local | solve_local |
                 unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia |
                 unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia |].
              iIntros "Huip Hplit".
              iApply (wp_decl_int_const tu); [exact int_bound_0|]. iIntros (zidx_p) "Hzidx".
              iStep (wp_stmt_set_arr_vars tu _ kernel_cls "learnt_buf"%pstring "zidx"%pstring "uip_lit"%pstring)
                with "Hplr Hllb Hst Hzidx Huip";
                [exact cadical_tu_cpp17 | solve_local | solve_local | solve_local | lia | exact Hlk_lb0 |].
              iIntros "Hplr Hllb Hst Hzidx Huip".
              iStep (wp_stmt_set_arr_vars tu _ kernel_cls "var_seen"%pstring "pivot_v"%pstring "zero"%pstring)
                with "Hps Hlvs Hst Hpv Hzero";
                [exact cadical_tu_cpp17 | solve_local | solve_local | solve_local | lia | exact Hlk_vs_pv |].
              iIntros "Hps Hlvs Hst Hpv Hzero".
              iStep (wp_stmt_set_local_bool tu _ "done_uip"%pstring [] _ duip_p false true) with "Hduip";
                [exact cadical_tu_cpp17 | solve_local |].
              iIntros "Hduip".
              iApply wp_block_nil.
              iApply (Kdel_int_elim zidx_p 0); [done|]. iFrame "Hzidx".
              iApply Kseq_elim_normal. iApply wp_block_nil.
              iApply (Kdel_int_elim pv_p pv); [done|]. iFrame "Hpv".
              iApply (Kdel_int_elim plit_p plit); [done|]. iFrame "Hplit".
              iApply (Kdel_bool_elim ft_p true); [done|]. iFrame "Hft".
              iApply Kloop_elim_normal. iNext.
              unfold I_uip, coreR, int_arrR.
              iExists (<[Z.to_nat pv := 0]> vs1), (<[0%nat := -plit]> lb1), vact2,
                      tick2, ll1, al', ccid_c, skv_c, p_idx, (-plit), true.
              iFrame. iPureIntro.
              assert (Hvar_np : SatModel.lit_var (-plit) = pv) by (unfold pv, SatModel.lit_var; lia).
              rewrite Hvar_np.
              unfold al' in Hal0_eq; rewrite Hal0_eq in Huci_p.
              pose proof (uip_done_to_min_inv F_orig kd1 (<[Z.to_nat pv := 0]> vs1) lb1 ll1 p_idx (-plit)
                            Hinv Hv_np Huci_p Hent_uip) as Hmli_init.
              refine (conj Htick2 (conj Hlva2 (conj Hibva2 (conj Hib_cc (conj Hib_sk
                      (conj Hv_np (conj Hel_p (conj Hp_lvl Hmli_init)))))))).
            + apply bool_decide_eq_false_1 in Hal_le0.
              assert (Hal_ge1 : 1 <= al') by (unfold al' in *; lia).
              destruct (uip_pivot_to_scan_pre F_orig kd1 (<[Z.to_nat pv := 0]> vs1) lb1 ll1 al' p_idx plit
                          Hinv Hv_p Hal_ge1 Hent_np (Hcont_br Hal_ge1))
                as [Hib_rc Hpre_next]; fold c1 db1 pv in Hib_rc, Hpre_next.
              set (rcid := vreason_of_core c1 pv) in *.
              assert (Hlk_vr : c1.(l_vreason) !! Z.to_nat pv = Some rcid)
                by (unfold rcid, vreason_of_core; apply lookup_lt_z_nth; lia).
              iStep (wp_decl_int_arr tu _ "rcid"%pstring kernel_cls "var_reason"%pstring "pivot_v"%pstring false)
                with "Hpr Hvreason Hpv Hst";
                [discriminate | solve_local | solve_local | lia | exact Hlk_vr |].
              iIntros (rcid_p) "Hpr Hvreason Hpv Hst Hrcid".
              iStep (wp_stmt_set_arr_vars tu _ kernel_cls "var_seen"%pstring "pivot_v"%pstring "zero"%pstring)
                with "Hps Hlvs Hst Hpv Hzero";
                [exact cadical_tu_cpp17 | solve_local | solve_local | solve_local | lia | exact Hlk_vs_pv |].
              iIntros "Hps Hlvs Hst Hpv Hzero".
              iStep (wp_stmt_set_local_var tu _ "skip_v"%pstring "pivot_v"%pstring _ _
                        skv_p pv_p 1 skv_c pv) with "Hskv Hpv";
                [exact cadical_tu_cpp17 | solve_local | solve_local |].
              iIntros "Hskv Hpv".
              iStep (wp_stmt_set_local_var tu _ "cur_cid"%pstring "rcid"%pstring [] _
                        ccid_p rcid_p 1 ccid_c rcid) with "Hccid Hrcid";
                [exact cadical_tu_cpp17 | solve_local | solve_local |].
              iIntros "Hccid Hrcid".
              iApply wp_block_nil.
              iApply (Kdel_int_elim rcid_p rcid); [done|]. iFrame "Hrcid".
              iApply Kseq_elim_normal. iApply wp_block_nil.
              iApply (Kdel_int_elim pv_p pv); [done|]. iFrame "Hpv".
              iApply (Kdel_int_elim plit_p plit); [done|]. iFrame "Hplit".
              iApply (Kdel_bool_elim ft_p true); [done|]. iFrame "Hft".
              iApply Kloop_elim_normal. iNext.
              unfold I_uip, coreR, int_arrR.
              iExists (<[Z.to_nat pv := 0]> vs1), lb1, vact2,
                      tick2, ll1, al', rcid, pv, p_idx, uip_c, false.
              iFrame. iPureIntro.
              assert (Hib_pv : int_bound pv) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
              refine (conj Htick2 (conj Hlva2 (conj Hibva2 (conj Hib_rc (conj Hib_pv _))))).
              split; [lia | split; [lia | split; [lia | refine (conj Huci_p Hpre_next)]]]. }
        iStep (wp_block_if_seq_r tu _ _ _ _ _ _ (bool_decide (ccid_c >= 0))
                  (ccid_p |-> primR Tint 1$m (Vint ccid_c)))
          with "Hccid";
          [intros ?; apply wp_cmp_local_const;
             [solve_local | exact Hib_cc | exact int_bound_0 | reflexivity] |].
        iSplit; iIntros (Hcc_ge0) "Hccid".
        * apply bool_decide_eq_true_1 in Hcc_ge0.
          iStep (wp_analyze_uip_scan_cl _ _ this one_p ll_p al_p ccid_p skv_p vseen_p vact_p learnt_p
                    F_orig kd1 vs_c lb_c vact_c tick_c ll_c al_c tidx_c ccid_c skv_c)
            with "Hone Hll Hal Hccid Hskv Hst Hcore Hdb Hbump Hps Hpa Hplr Hlvs Hla Hllb";
            [solve_local | solve_local | solve_local | solve_local | solve_local | solve_local |
             exact Hinv | exact Hnu | exact Hlvl_pos | lia | exact Hib_sk |
             exact Htick_c | exact Hlva_c | exact Hibva_c | exact Huci_c | exact Hpre_c |].
          iIntros (vs1 lb1 vact1 tick1 ll1 al1) "(%Ht1 & %Hlv1 & %Hib1 & %Hal1 & %Huci1 & %Hent1) Hone Hll Hal Hccid Hskv Hst Hcore Hdb Hbump Hps Hpa Hplr Hlvs Hla Hllb".
          iApply Kseq_elim_normal.
          iApply (Hafter_scan vs1 lb1 vact1 tick1 ll1 al1 Ht1 Hlv1 Hib1 Hal1 Huci1 Hent1).
          iFrame.
        * apply bool_decide_eq_false_1 in Hcc_ge0.
          iStep (wp_analyze_uip_scan_dec _ _ this one_p ll_p al_p ccid_p skv_p vseen_p vact_p learnt_p
                    F_orig kd1 vs_c lb_c vact_c tick_c ll_c al_c tidx_c ccid_c skv_c)
            with "Hone Hll Hal Hccid Hskv Hst Hcore Hdb Hbump Hps Hpa Hplr Hlvs Hla Hllb";
            [solve_local | solve_local | solve_local | solve_local | solve_local | solve_local |
             exact Hinv | exact Hnu | exact Hlvl_pos | lia | exact Hib_sk |
             exact Htick_c | exact Hlva_c | exact Hibva_c | exact Huci_c | exact Hpre_c |].
          iIntros (vs1 lb1 vact1 tick1 ll1 al1) "(%Ht1 & %Hlv1 & %Hib1 & %Hal1 & %Huci1 & %Hent1) Hone Hll Hal Hccid Hskv Hst Hcore Hdb Hbump Hps Hpa Hplr Hlvs Hla Hllb".
          iApply Kseq_elim_normal.
          iApply (Hafter_scan vs1 lb1 vact1 tick1 ll1 al1 Ht1 Hlv1 Hib1 Hal1 Huci1 Hent1).
          iFrame.
    - (* Establish `I_uip`: *)
      unfold I_uip.
      iExists h0.(l_vseen), h0.(l_learnt), h0.(l_vact),
              h0.(kh_bump_tick), 1, 0, confl_cid, 0, c1.(kc_trail_sz), 0, false.
      iFrame. iPureIntro.
      pose proof (dbwf_cnt_bnd _ _ _ Hdbwf).
      assert (Hib_cid0 : int_bound confl_cid) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
      refine (conj (hwf_bump_bnd _ _ Hhwf)
             (conj (hwf_len_vact _ _ Hhwf)
             (conj (hwf_ib_vact _ _ Hhwf)
             (conj Hib_cid0 (conj int_bound_0 _))))).
      split; [lia | split; [lia | split; [lia | refine (conj Huci0 Hpre0)]]].
  Qed.

  (** Helper combinator for `if (x > this->fnm) { b = target_b; }`: *)
  Local Lemma wp_stmt_if_gt_set_bool (ρ : region)
      (x_nm : ident) (fnm : PrimString.string) (b_nm : ident)
      (ss : list Stmt) (K : Kpred)
      (this px pb : ptr) (qf qs qx : Qp)
      (zx zf : Z) (old_b target_b : bool) :
    _this ρ = this ->
    _local ρ x_nm = px ->
    _local ρ b_nm = pb ->
    int_bound zx ->
    int_bound zf ->
    px |-> primR Tint qx$m (Vint zx) **
    this ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint zf) **
    this |-> structR kernel_cls qs$m **
    pb |-> primR Tbool 1$m (Vbool old_b) **
    (let res_b := if bool_decide (zx > zf) then target_b else old_b in
     px |-> primR Tint qx$m (Vint zx) -*
     this ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint zf) -*
     this |-> structR kernel_cls qs$m -*
     pb |-> primR Tbool 1$m (Vbool res_b) -*
     wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sif None None
            (Ebinop Bgt (Ecast Cl2r (Evar x_nm Tint))
              (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id fnm) false Tint))
              Tbool)
            (Sseq [Sexpr (Eassign (Evar b_nm Tbool) (Ebool target_b) Tbool)])
            Sskip :: ss) K.
  Proof.
    intros Hth Hlx Hlb Hzx Hzf.
    iIntros "(Hx & Hf & Hst & Hb & Hnext)".
    iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (zx > zf))
              (px |-> primR Tint qx$m (Vint zx) **
               this ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint zf) **
               this |-> structR kernel_cls qs$m))
      with "Hx Hf Hst";
      [intros ?; apply wp_cmp_local_field;
         [exact Hlx | exact Hth | exact Hzx | exact Hzf | reflexivity] |].
    iSplit; iIntros (Hcmp) "(Hx & Hf & Hst)"; iEval (cbv zeta; rewrite Hcmp) in "Hnext".
    - iStep (wp_stmt_set_local_bool tu _ b_nm [] _ pb old_b target_b) with "Hb";
        [exact cadical_tu_cpp17 | exact Hlb |].
      iIntros "Hb". iApply wp_block_nil. iApply Kseq_elim_normal.
      iApply ("Hnext" with "Hx Hf Hst Hb").
    - iApply ("Hnext" with "Hx Hf Hst Hb").
  Qed.

  (** Sub-block 6: Phase 5 learned-clause minimization `while (read_j < learnt_len)`: *)
  Local Lemma wp_analyze_minimize (ρ : region) (ss : list Stmt) (K : Kpred)
      (this zero_p ll_p wj_p rj_p vseen_p learnt_p : ptr)
      (F_orig : SatModel.cnf) (kd1 : KernelData)
      (vs_u lb_u : list Z) (uip_lit ll_u : Z) :
    _this ρ = this ->
    _local ρ "zero"%pstring = zero_p ->
    _local ρ "learnt_len"%pstring = ll_p ->
    _local ρ "write_j"%pstring = wj_p ->
    _local ρ "read_j"%pstring = rj_p ->
    KernelInv F_orig kd1 ->
    kd1.(kd_core).(kc_unsat) = false ->
    MinLoopInv F_orig kd1 uip_lit ll_u 1 1 vs_u lb_u ->
    zero_p |-> primR Tint 1$m (Vint 0) **
    ll_p   |-> primR Tint 1$m (Vint ll_u) **
    wj_p   |-> primR Tint 1$m (Vint 1) **
    rj_p   |-> primR Tint 1$m (Vint 1) **
    this   |-> structR kernel_cls 1$m **
    coreR this 1 kd1.(kd_core) **
    dbR   this 1 kd1.(kd_db) **
    this ,, _field (Field kernel_cls (field_name.Id "var_seen"))   |-> primR (Tptr Tint) 1$m (Vptr vseen_p) **
    this ,, _field (Field kernel_cls (field_name.Id "learnt_buf")) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
    int_arrR 1 vseen_p  vs_u **
    int_arrR 1 learnt_p lb_u **
    (Forall (wj_min : Z) (vs_min lb_min : list Z),
       [| MinLoopInv F_orig kd1 uip_lit ll_u ll_u wj_min vs_min lb_min |] -*
       zero_p |-> primR Tint 1$m (Vint 0) -*
       ll_p   |-> primR Tint 1$m (Vint ll_u) -*
       wj_p   |-> primR Tint 1$m (Vint wj_min) -*
       rj_p   |-> primR Tint 1$m (Vint ll_u) -*
       this   |-> structR kernel_cls 1$m -*
       coreR this 1 kd1.(kd_core) -*
       dbR   this 1 kd1.(kd_db) -*
       this ,, _field (Field kernel_cls (field_name.Id "var_seen"))   |-> primR (Tptr Tint) 1$m (Vptr vseen_p) -*
       this ,, _field (Field kernel_cls (field_name.Id "learnt_buf")) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
       int_arrR 1 vseen_p  vs_min -*
       int_arrR 1 learnt_p lb_min -*
       wp_block tu ρ ss K)
    |-- wp_block tu ρ (analyze_s_minimize :: ss) K.
  Proof.
    intros Hth Hlzero Hlll Hlwj Hlrj Hinv Hnu Hmli0.
    set (c1  := kd1.(kd_core)) in *.
    set (db1 := kd1.(kd_db)) in *.
    set (N   := c1.(kc_max_var)) in *.
    pose proof (cwf_vars_bnd _ _ (kinv_core F_orig kd1 Hinv)) as HN_b; fold c1 N in HN_b.
    pose proof (mli_idx_b _ _ _ _ _ _ _ _ Hmli0) as Hll_u_b; fold c1 N in Hll_u_b.
    iIntros "(Hzero & Hll & Hwj & Hrj & Hst & Hcore & Hdb & Hps & Hplr & Hlvs & Hllb & Hnext)".
    set (I_min := fun (rem_m : nat) =>
      (Exists (rj_c wj_c : Z) (vs_c lb_c : list Z),
         [| rj_c = ll_u - Z.of_nat rem_m /\
            MinLoopInv F_orig kd1 uip_lit ll_u rj_c wj_c vs_c lb_c |] **
         zero_p |-> primR Tint 1$m (Vint 0) **
         ll_p   |-> primR Tint 1$m (Vint ll_u) **
         wj_p   |-> primR Tint 1$m (Vint wj_c) **
         rj_p   |-> primR Tint 1$m (Vint rj_c) **
         this   |-> structR kernel_cls 1$m **
         coreR this 1 c1 **
         dbR   this 1 db1 **
         this ,, _field (Field kernel_cls (field_name.Id "var_seen"))   |-> primR (Tptr Tint) 1$m (Vptr vseen_p) **
         this ,, _field (Field kernel_cls (field_name.Id "learnt_buf")) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
         int_arrR 1 vseen_p  vs_c **
         int_arrR 1 learnt_p lb_c **
         (Forall (wj_min : Z) (vs_min lb_min : list Z),
            [| MinLoopInv F_orig kd1 uip_lit ll_u ll_u wj_min vs_min lb_min |] -*
            zero_p |-> primR Tint 1$m (Vint 0) -*
            ll_p   |-> primR Tint 1$m (Vint ll_u) -*
            wj_p   |-> primR Tint 1$m (Vint wj_min) -*
            rj_p   |-> primR Tint 1$m (Vint ll_u) -*
            this   |-> structR kernel_cls 1$m -*
            coreR this 1 c1 -*
            dbR   this 1 db1 -*
            this ,, _field (Field kernel_cls (field_name.Id "var_seen"))   |-> primR (Tptr Tint) 1$m (Vptr vseen_p) -*
            this ,, _field (Field kernel_cls (field_name.Id "learnt_buf")) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
            int_arrR 1 vseen_p  vs_min -*
            int_arrR 1 learnt_p lb_min -*
            wp_block tu ρ ss K))%I).
    unfold analyze_s_minimize.
    iApply (wp_block_while_fuel tu _ _ _ _ _ I_min (Z.to_nat (ll_u - 1))
              with "[Hzero Hll Hwj Hrj Hst Hcore Hdb Hps Hplr Hlvs Hllb Hnext]").
    - (* Base `rem_m = 0` (`rj_c = ll_u`): *)
      unfold I_min.
      iDestruct 1 as (rj_c wj_c vs_c lb_c [Hrj_eq Hmli_c])
        "(Hzero & Hll & Hwj & Hrj & Hst & Hcore & Hdb & Hps & Hplr & Hlvs & Hllb & Hnext)".
      replace rj_c with ll_u in * by lia.
      iStep (wp_cmp_locals tu _ Blt "read_j"%pstring "learnt_len"%pstring rj_p ll_p 1 1 ll_u ll_u false)
        with "Hrj Hll";
        [solve_local | solve_local |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
      iIntros (ft0 Hft0) "[Hrj Hll]". iSplitR; [done|].
      iApply ("Hnext" $! wj_c vs_c lb_c with "[%] Hzero Hll Hwj Hrj Hst Hcore Hdb Hps Hplr Hlvs Hllb").
      exact Hmli_c.
    - (* Step `rem_m = S rem_m'` (`1 <= rj_c < ll_u`): *)
      intros rem_m'. unfold I_min.
      iDestruct 1 as (rj_c wj_c vs_c lb_c [Hrj_eq Hmli_c])
        "(Hzero & Hll & Hwj & Hrj & Hst & Hcore & Hdb & Hps & Hplr & Hlvs & Hllb & Hnext)".
      pose proof (mli_idx_b _ _ _ _ _ _ _ _ Hmli_c) as Hidx_c; fold c1 N in Hidx_c.
      pose proof (mli_len_vs _ _ _ _ _ _ _ _ Hmli_c) as Hlvs_c; fold c1 N in Hlvs_c.
      pose proof (mli_ib_vs _ _ _ _ _ _ _ _ Hmli_c) as Hibvs_c.
      pose proof (mli_len_lb _ _ _ _ _ _ _ _ Hmli_c) as Hllb_c; fold c1 N in Hllb_c.
      assert (Hrj_lt : rj_c < ll_u) by lia.
      destruct (min_inv_elem_props F_orig kd1 uip_lit ll_u rj_c wj_c vs_c lb_c Hmli_c Hrj_lt)
        as [_ [Hv_lit _]]; fold c1 N in Hv_lit.
      set (lit := z_nth lb_c rj_c 0) in *.
      assert (Hlk_lit : lb_c !! Z.to_nat rj_c = Some lit)
        by (unfold lit; apply lookup_lt_z_nth; lia).
      iStep (wp_cmp_locals tu _ Blt "read_j"%pstring "learnt_len"%pstring rj_p ll_p 1 1 rj_c ll_u true)
        with "Hrj Hll";
        [solve_local | solve_local |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
      iIntros (ft1 Hft1) "[Hrj Hll]". iExists true. iSplitR; [done|].
      iEval (unfold int_arrR) in "Hllb".
      iStep (wp_decl_int_arr tu _ "lit"%pstring kernel_cls "learnt_buf"%pstring "read_j"%pstring false)
        with "Hplr Hllb Hrj Hst";
        [discriminate | solve_local | solve_local | lia | exact Hlk_lit |].
      iIntros (lit_p) "Hplr Hllb Hrj Hst Hlit".
      iStep (wp_decl_mcall1_local_bool_ex _ "red"%pstring "lit"%pstring fn_lit_redundant m_lit_redundant _ _
                this lit_p 1 1 lit
                (coreR this 1 c1 ** dbR this 1 db1 **
                 this ,, _field (Field kernel_cls (field_name.Id "var_seen")) |-> primR (Tptr Tint) 1$m (Vptr vseen_p) **
                 int_arrR 1 vseen_p vs_c)
                (fun red_b : bool =>
                   [| red_b = true ->
                      let rcid := vreason_of_core c1 (SatModel.lit_var lit) in
                      0 <= rcid < db1.(kdb_num_clauses) /\
                      z_nth db1.(l_cl_garb) rcid 1 = 0 /\
                      (forall q : Z, In q (clause_of_db db1 rcid) -> q <> -lit ->
                         vlevel_of_core c1 (SatModel.lit_var q) = 0 \/
                         z_nth vs_c (SatModel.lit_var q) 0 <> 0) |] **
                   this |-> structR kernel_cls 1$m **
                   coreR this 1 c1 ** dbR this 1 db1 **
                   this ,, _field (Field kernel_cls (field_name.Id "var_seen")) |-> primR (Tptr Tint) 1$m (Vptr vseen_p) **
                   int_arrR 1 vseen_p vs_c))
        with "Hst Hlit Hcore Hdb Hps Hlvs";
        [discriminate | solve_local | solve_local | exact m_lit_redundant_in_tu | reflexivity | done | |].
      + intros pa1 Qm. iIntros "(Hst & Hpa1 & (Hcore & Hdb & Hps & Hlvs) & HQm)".
        iApply (wp_m_lit_redundant this pa1 vseen_p 1 1 1 1 1 1 F_orig kd1 vs_c lit
                  with "[$Hst $Hcore $Hdb $Hps $Hlvs $Hpa1 HQm]");
          [exact Hinv | exact Hnu | exact Hlvs_c | exact Hibvs_c | exact Hv_lit |].
        iIntros (rp ret Hret) "Hst Hcore Hdb Hps Hlvs Hpa1 Hrp".
        iApply ("HQm" $! rp ret with "Hpa1 [Hst Hcore Hdb Hps Hlvs] Hrp").
        iFrame; iPureIntro; exact Hret.
      + iIntros (red_p red_b) "(%Hred_spec & Hst & Hcore & Hdb & Hps & Hlvs) Hlit Hred".
        iStep (wp_block_if_seq_r tu _ _ _ _ _ _ (negb red_b)
                  (red_p |-> primR Tbool 1$m (Vbool red_b)))
          with "Hred";
          [intros ?; apply wp_cmp_not_local_bool; solve_local |].
        iSplit; iIntros (Hneg_red) "Hred".
        * (* `!red` (`red_b = false`): keep `lit` at `write_j`! *)
          destruct red_b; [discriminate|].
          pose proof (min_inv_keep F_orig kd1 uip_lit ll_u rj_c wj_c vs_c lb_c Hmli_c Hrj_lt) as Hmli_n.
          assert (Hlk_wj : lb_c !! Z.to_nat wj_c = Some (z_nth lb_c wj_c 0))
            by (apply lookup_lt_z_nth; lia).
          iStep (wp_stmt_set_arr_vars tu _ kernel_cls "learnt_buf"%pstring "write_j"%pstring "lit"%pstring)
            with "Hplr Hllb Hst Hwj Hlit";
            [exact cadical_tu_cpp17 | solve_local | solve_local | solve_local | lia | exact Hlk_wj |].
          iIntros "Hplr Hllb Hst Hwj Hlit".
          iStep (wp_stmt_op_local_const tu _ "write_j"%pstring Badd [] _ wj_p wj_c 1 (wj_c + 1))
            with "Hwj";
            [exact cadical_tu_cpp17 | solve_local |
             unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
             unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
          iIntros "Hwj".
          iApply wp_block_nil. iApply Kseq_elim_normal.
          iStep (wp_stmt_op_local_const tu _ "read_j"%pstring Badd [] _ rj_p rj_c 1 (rj_c + 1))
            with "Hrj";
            [exact cadical_tu_cpp17 | solve_local |
             unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
             unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
          iIntros "Hrj". iApply wp_block_nil.
          iApply (Kdel_bool_elim red_p false); [done|]. iFrame "Hred".
          iApply (Kdel_int_elim lit_p lit); [done|]. iFrame "Hlit".
          iApply Kloop_elim_normal. iNext.
          unfold I_min, int_arrR. iExists (rj_c + 1), (wj_c + 1), vs_c, (<[Z.to_nat wj_c := lit]> lb_c).
          iFrame. iPureIntro; split; [lia | exact Hmli_n].
        * (* `red` (`red_b = true`): drop `lit` and clear `var_seen[rv] = 0`! *)
          destruct red_b; [|discriminate].
          destruct (Hred_spec eq_refl) as [Hrc_bnd [Hrc_g Hrc_all]].
          pose proof (min_inv_drop F_orig kd1 uip_lit ll_u rj_c wj_c vs_c lb_c
                        Hinv Hnu Hmli_c Hrj_lt Hrc_bnd Hrc_g Hrc_all) as Hmli_n.
          set (rv := Z.abs lit).
          pose proof (CdclModel.valid_lit_n_var _ _ Hv_lit) as Hrv_b;
            change (SatModel.lit_var lit) with rv in Hrv_b, Hmli_n.
          assert (Hlk_rv : vs_c !! Z.to_nat rv = Some (z_nth vs_c rv 0))
            by (apply lookup_lt_z_nth; lia).
          iStep (wp_decl_mcall1_local _ "rv"%pstring "lit"%pstring fn_abs_lit m_abs_lit _ _
                    this lit_p 1 1 lit rv emp (this |-> structR kernel_cls 1$m))
            with "Hst Hlit";
            [discriminate | solve_local | solve_local | exact m_abs_lit_in_tu | reflexivity | done | |].
          -- intros pa1 Qm. iIntros "(Hst & Hpa1 & _ & HQm)".
             iApply (wp_m_abs_lit this pa1 1 lit with "[$Hpa1 Hst HQm]");
               [unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia|].
             iIntros (rp) "Hpa1 Hrp". iApply ("HQm" with "Hpa1 Hst Hrp").
          -- iSplitR; [done|]. iIntros (rv_p) "Hst Hlit Hrv".
             iEval (unfold int_arrR) in "Hlvs".
             iStep (wp_stmt_set_arr_vars tu _ kernel_cls "var_seen"%pstring "rv"%pstring "zero"%pstring)
               with "Hps Hlvs Hst Hrv Hzero";
               [exact cadical_tu_cpp17 | solve_local | solve_local | solve_local | lia | exact Hlk_rv |].
             iIntros "Hps Hlvs Hst Hrv Hzero".
             iApply wp_block_nil.
             iApply (Kdel_int_elim rv_p rv); [done|]. iFrame "Hrv".
             iApply Kseq_elim_normal.
             iStep (wp_stmt_op_local_const tu _ "read_j"%pstring Badd [] _ rj_p rj_c 1 (rj_c + 1))
               with "Hrj";
               [exact cadical_tu_cpp17 | solve_local |
                unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
                unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
             iIntros "Hrj". iApply wp_block_nil.
             iApply (Kdel_bool_elim red_p true); [done|]. iFrame "Hred".
             iApply (Kdel_int_elim lit_p lit); [done|]. iFrame "Hlit".
             iApply Kloop_elim_normal. iNext.
             unfold I_min, int_arrR. iExists (rj_c + 1), wj_c, (<[Z.to_nat rv := 0]> vs_c), lb_c.
             iFrame. iPureIntro; split; [lia | exact Hmli_n].
    - (* Establish `I_min`: *)
      unfold I_min. iExists 1, 1, vs_u, lb_u. iFrame.
      iPureIntro; split; [lia | exact Hmli0].
  Qed.

  (** Sub-block 7: Phase 5 `while (clr_j < learnt_len)` clearing remaining `var_seen`: *)
  Local Lemma wp_analyze_clear (ρ : region) (ss : list Stmt) (K : Kpred)
      (this zero_p ll_p cj_p vseen_p learnt_p : ptr)
      (N ll' : Z) (vs_min lb_min : list Z) :
    _this ρ = this ->
    _local ρ "zero"%pstring = zero_p ->
    _local ρ "learnt_len"%pstring = ll_p ->
    _local ρ "clr_j"%pstring = cj_p ->
    0 <= N <= MAX_KERNEL_VARS ->
    1 <= ll' <= N ->
    Z.of_nat (length vs_min) = N + 1 ->
    z_nth vs_min 0 0 = 0 ->
    List.Forall int_bound vs_min ->
    Z.of_nat (length lb_min) = N + 2 ->
    List.Forall (CdclModel.valid_lit_n N) (z_slice lb_min 1 (ll' - 1)) ->
    (forall v : Z, 1 <= v <= N ->
       z_nth vs_min v 0 <> 0 ->
       exists r : Z, In r (z_slice lb_min 1 (ll' - 1)) /\ SatModel.lit_var r = v) ->
    zero_p |-> primR Tint 1$m (Vint 0) **
    ll_p   |-> primR Tint 1$m (Vint ll') **
    cj_p   |-> primR Tint 1$m (Vint 1) **
    this   |-> structR kernel_cls 1$m **
    this ,, _field (Field kernel_cls (field_name.Id "var_seen"))   |-> primR (Tptr Tint) 1$m (Vptr vseen_p) **
    this ,, _field (Field kernel_cls (field_name.Id "learnt_buf")) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
    int_arrR 1 vseen_p  vs_min **
    int_arrR 1 learnt_p lb_min **
    (Forall vs_fin : list Z,
       [| Z.of_nat (length vs_fin) = N + 1 /\
          List.Forall (eq 0) vs_fin |] -*
       zero_p |-> primR Tint 1$m (Vint 0) -*
       ll_p   |-> primR Tint 1$m (Vint ll') -*
       cj_p   |-> primR Tint 1$m (Vint ll') -*
       this   |-> structR kernel_cls 1$m -*
       this ,, _field (Field kernel_cls (field_name.Id "var_seen"))   |-> primR (Tptr Tint) 1$m (Vptr vseen_p) -*
       this ,, _field (Field kernel_cls (field_name.Id "learnt_buf")) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
       int_arrR 1 vseen_p  vs_fin -*
       int_arrR 1 learnt_p lb_min -*
       wp_block tu ρ ss K)
    |-- wp_block tu ρ (analyze_s_clear :: ss) K.
  Proof.
    intros Hth Hlzero Hlll Hlcj HN_b Hll_b Hlvs0 Hvs0 Hibvs0 Hllb0 Hval_sl Hseen_iff.
    iIntros "(Hzero & Hll & Hcj & Hst & Hps & Hplr & Hlvs & Hllb & Hnext)".
    set (I_clr := fun (rem_c : nat) =>
      (Exists (cj : Z) (vs_c : list Z),
         [| cj = ll' - Z.of_nat rem_c /\
            1 <= cj <= ll' /\
            Z.of_nat (length vs_c) = N + 1 /\
            z_nth vs_c 0 0 = 0 /\
            List.Forall int_bound vs_c /\
            (forall v : Z, 1 <= v <= N -> z_nth vs_c v 0 <> 0 -> z_nth vs_min v 0 <> 0) /\
            (forall j : Z, 1 <= j < cj ->
               z_nth vs_c (SatModel.lit_var (z_nth lb_min j 0)) 0 = 0) |] **
         zero_p |-> primR Tint 1$m (Vint 0) **
         ll_p   |-> primR Tint 1$m (Vint ll') **
         cj_p   |-> primR Tint 1$m (Vint cj) **
         this   |-> structR kernel_cls 1$m **
         this ,, _field (Field kernel_cls (field_name.Id "var_seen"))   |-> primR (Tptr Tint) 1$m (Vptr vseen_p) **
         this ,, _field (Field kernel_cls (field_name.Id "learnt_buf")) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
         int_arrR 1 vseen_p  vs_c **
         int_arrR 1 learnt_p lb_min **
         (Forall vs_fin : list Z,
            [| Z.of_nat (length vs_fin) = N + 1 /\
               List.Forall (eq 0) vs_fin |] -*
            zero_p |-> primR Tint 1$m (Vint 0) -*
            ll_p   |-> primR Tint 1$m (Vint ll') -*
            cj_p   |-> primR Tint 1$m (Vint ll') -*
            this   |-> structR kernel_cls 1$m -*
            this ,, _field (Field kernel_cls (field_name.Id "var_seen"))   |-> primR (Tptr Tint) 1$m (Vptr vseen_p) -*
            this ,, _field (Field kernel_cls (field_name.Id "learnt_buf")) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
            int_arrR 1 vseen_p  vs_fin -*
            int_arrR 1 learnt_p lb_min -*
            wp_block tu ρ ss K))%I).
    unfold analyze_s_clear.
    iApply (wp_block_while_fuel tu _ _ _ _ _ I_clr (Z.to_nat (ll' - 1))
              with "[Hzero Hll Hcj Hst Hps Hplr Hlvs Hllb Hnext]").
    - (* Base `rem_c = 0` (`cj = ll'`): *)
      unfold I_clr.
      iDestruct 1 as (cj vs_c [Hcj_eq [Hcj_b [Hlvs_c [Hvs0_c [Hib_c [Hsub_c Hclr_c]]]]]])
        "(Hzero & Hll & Hcj & Hst & Hps & Hplr & Hlvs & Hllb & Hnext)".
      replace cj with ll' in * by lia.
      iStep (wp_cmp_locals tu _ Blt "clr_j"%pstring "learnt_len"%pstring cj_p ll_p 1 1 ll' ll' false)
        with "Hcj Hll";
        [solve_local | solve_local |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
      iIntros (ft0 Hft0) "[Hcj Hll]". iSplitR; [done|].
      pose proof (clear_vseen_all_zero N ll' vs_min vs_c lb_min
                    (proj1 HN_b) Hll_b Hlvs_c Hllb0 Hvs0_c Hseen_iff Hsub_c Hclr_c) as Hall0.
      iApply ("Hnext" $! vs_c with "[%] Hzero Hll Hcj Hst Hps Hplr Hlvs Hllb").
      refine (conj Hlvs_c Hall0).
    - (* Step `rem_c = S rem_c'` (`1 <= cj < ll'`): *)
      intros rem_c'. unfold I_clr.
      iDestruct 1 as (cj vs_c [Hcj_eq [Hcj_b [Hlvs_c [Hvs0_c [Hib_c [Hsub_c Hclr_c]]]]]])
        "(Hzero & Hll & Hcj & Hst & Hps & Hplr & Hlvs & Hllb & Hnext)".
      assert (Hcj_lt : 1 <= cj < ll') by lia.
      set (clit := z_nth lb_min cj 0).
      assert (Hlk_clit : lb_min !! Z.to_nat cj = Some clit)
        by (unfold clit; apply lookup_lt_z_nth; lia).
      assert (Hin_clit : In clit (z_slice lb_min 1 (ll' - 1))).
      { apply (lookup_in_z_slice lb_min 1 (ll' - 1) (cj - 1) clit); [lia | lia |].
        replace (1 + (cj - 1)) with cj by lia; exact Hlk_clit. }
      pose proof Hval_sl as Hval_f; rewrite List.Forall_forall in Hval_f.
      pose proof (Hval_f clit Hin_clit) as Hv_clit.
      set (cv := Z.abs clit).
      pose proof (CdclModel.valid_lit_n_var _ _ Hv_clit) as Hcv_b;
        change (SatModel.lit_var clit) with cv in Hcv_b.
      assert (Hlk_cv : vs_c !! Z.to_nat cv = Some (z_nth vs_c cv 0))
        by (apply lookup_lt_z_nth; lia).
      iStep (wp_cmp_locals tu _ Blt "clr_j"%pstring "learnt_len"%pstring cj_p ll_p 1 1 cj ll' true)
        with "Hcj Hll";
        [solve_local | solve_local |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
      iIntros (ft1 Hft1) "[Hcj Hll]". iExists true. iSplitR; [done|].
      unfold int_arrR.
      iStep (wp_decl_int_arr tu _ "clit"%pstring kernel_cls "learnt_buf"%pstring "clr_j"%pstring false)
        with "Hplr Hllb Hcj Hst";
        [discriminate | solve_local | solve_local | lia | exact Hlk_clit |].
      iIntros (clit_p) "Hplr Hllb Hcj Hst Hclit".
      iStep (wp_decl_mcall1_local _ "cv"%pstring "clit"%pstring fn_abs_lit m_abs_lit _ _
                this clit_p 1 1 clit cv emp (this |-> structR kernel_cls 1$m))
        with "Hst Hclit";
        [discriminate | solve_local | solve_local | exact m_abs_lit_in_tu | reflexivity | done | |].
      + intros pa1 Qm. iIntros "(Hst & Hpa1 & _ & HQm)".
        iApply (wp_m_abs_lit this pa1 1 clit with "[$Hpa1 Hst HQm]");
          [unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia|].
        iIntros (rp) "Hpa1 Hrp". iApply ("HQm" with "Hpa1 Hst Hrp").
      + iSplitR; [done|]. iIntros (cv_p) "Hst Hclit Hcv".
        iStep (wp_stmt_set_arr_vars tu _ kernel_cls "var_seen"%pstring "cv"%pstring "zero"%pstring)
          with "Hps Hlvs Hst Hcv Hzero";
          [exact cadical_tu_cpp17 | solve_local | solve_local | solve_local | lia | exact Hlk_cv |].
        iIntros "Hps Hlvs Hst Hcv Hzero".
        iStep (wp_stmt_op_local_const tu _ "clr_j"%pstring Badd [] _ cj_p cj 1 (cj + 1))
          with "Hcj";
          [exact cadical_tu_cpp17 | solve_local |
           unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
           unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
        iIntros "Hcj". iApply wp_block_nil.
        iApply (Kdel_int_elim cv_p cv); [done|]. iFrame "Hcv".
        iApply (Kdel_int_elim clit_p clit); [done|]. iFrame "Hclit".
        iApply Kloop_elim_normal. iNext.
        unfold I_clr, int_arrR. iExists (cj + 1), (<[Z.to_nat cv := 0]> vs_c).
        iFrame. iPureIntro.
        split; [lia | split; [lia | split; [rewrite length_insert; exact Hlvs_c | split]]].
        * rewrite z_nth_insert_ne; [exact Hvs0_c | lia..].
        * split; [apply Forall_insert_Z; [exact Hib_c | exact int_bound_0] | split].
          -- intros v Hv Hnz'.
             destruct (Z.eq_dec v cv) as [-> | Hne];
               [rewrite z_nth_insert_eq in Hnz'; [congruence | lia] |
                rewrite z_nth_insert_ne in Hnz'; [exact (Hsub_c v Hv Hnz') | lia..]].
          -- intros j Hj.
             set (vj := SatModel.lit_var (z_nth lb_min j 0)).
             assert (Hvj_ge0 : 0 <= vj) by (unfold vj, SatModel.lit_var; lia).
             destruct (Z.eq_dec vj cv) as [-> | Hne_v].
             ++ apply z_nth_insert_eq; lia.
             ++ assert (Hj_ne : j <> cj)
                  by (intros ->; apply Hne_v; unfold vj, cv, clit, SatModel.lit_var; reflexivity).
                rewrite z_nth_insert_ne; [exact (Hclr_c j ltac:(lia)) | lia..].
    - (* Establish `I_clr`: *)
      unfold I_clr. iExists 1, vs_min. iFrame. iPureIntro.
      split; [lia | split; [lia | split; [exact Hlvs0 | split; [exact Hvs0 |
        split; [exact Hibvs0 | split; [intros ? ? H; exact H | intros j Hj; lia]]]]]].
  Qed.

  (** Sub-block 8: Phase 6 `bt_lvl` calculation & index-1 swap (`if (learnt_len >= 2)`): *)
  Local Lemma wp_analyze_bt_lvl (ρ : region) (ss : list Stmt) (K : Kpred)
      (this ll_p btl_p learnt_p : ptr)
      (F_orig : SatModel.cnf) (kd1 : KernelData)
      (uip_lit ll' : Z) (lb_min : list Z) :
    _this ρ = this ->
    _local ρ "learnt_len"%pstring = ll_p ->
    _local ρ "bt_lvl"%pstring = btl_p ->
    KernelInv F_orig kd1 ->
    let c1 := kd1.(kd_core) in
    let N  := c1.(kc_max_var) in
    1 <= c1.(kc_level) ->
    1 <= ll' <= N ->
    Z.of_nat (length lb_min) = N + 2 ->
    List.Forall int_bound lb_min ->
    z_nth lb_min 0 0 = uip_lit ->
    List.Forall (fun l =>
      CdclModel.valid_lit_n N l /\
      elim_of_core c1 (SatModel.lit_var l) = false /\
      assign_of_core c1 l = -1 /\
      0 < vlevel_of_core c1 (SatModel.lit_var l) < c1.(kc_level))
      (z_slice lb_min 1 (ll' - 1)) ->
    SatModel.entails (F_irred_of kd1) (uip_lit :: z_slice lb_min 1 (ll' - 1)) ->
    ll_p  |-> primR Tint 1$m (Vint ll') **
    btl_p |-> primR Tint 1$m (Vint 0) **
    this  |-> structR kernel_cls 1$m **
    coreR this 1 c1 **
    this ,, _field (Field kernel_cls (field_name.Id "learnt_buf")) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
    int_arrR 1 learnt_p lb_min **
    (Forall (bt_lvl : Z) (lb_fin : list Z),
       [| 0 <= bt_lvl < c1.(kc_level) /\
          (ll' = 1 -> bt_lvl = 0) /\
          Z.of_nat (length lb_fin) = N + 2 /\
          List.Forall int_bound lb_fin /\
          z_nth lb_fin 0 0 = uip_lit /\
          List.Forall (fun l =>
            CdclModel.valid_lit_n N l /\
            elim_of_core c1 (SatModel.lit_var l) = false /\
            assign_of_core c1 l = -1 /\
            vlevel_of_core c1 (SatModel.lit_var l) <= bt_lvl)
            (z_slice lb_fin 1 (ll' - 1)) /\
          SatModel.entails (F_irred_of kd1) (uip_lit :: z_slice lb_fin 1 (ll' - 1)) |] -*
       ll_p  |-> primR Tint 1$m (Vint ll') -*
       btl_p |-> primR Tint 1$m (Vint bt_lvl) -*
       this  |-> structR kernel_cls 1$m -*
       coreR this 1 c1 -*
       this ,, _field (Field kernel_cls (field_name.Id "learnt_buf")) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
       int_arrR 1 learnt_p lb_fin -*
       wp_block tu ρ ss K)
    |-- wp_block tu ρ (analyze_s_bt_lvl :: ss) K.
  Proof.
    intros Hth Hlll Hlbtl Hinv c1 N Hlvl_pos Hll_b Hllb Hib_lb Hlb0 Hwf_sl Hent_min.
    pose proof (kinv_core F_orig kd1 Hinv) as Hcwf; fold c1 in Hcwf.
    pose proof (cwf_vars_bnd _ _ Hcwf) as HN_b; fold N in HN_b.
    pose proof (cwf_lvl_bnd _ _ Hcwf) as Hlvl_b; fold N in Hlvl_b.
    pose proof (cwf_len_vlevel _ _ Hcwf) as Hlen_vl; fold N in Hlen_vl.
    assert (Hi_sl : forall i : Z, 1 <= i < ll' ->
      CdclModel.valid_lit_n N (z_nth lb_min i 0)).
    { intros i Hi.
      assert (Hin_i : In (z_nth lb_min i 0) (z_slice lb_min 1 (ll' - 1))).
      { apply (lookup_in_z_slice lb_min 1 (ll' - 1) (i - 1)); [lia | lia |].
        replace (1 + (i - 1)) with i by lia; apply lookup_lt_z_nth; lia. }
      pose proof Hwf_sl as Hwf_f; rewrite List.Forall_forall in Hwf_f.
      exact (proj1 (Hwf_f _ Hin_i)). }
    iIntros "(Hll & Hbtl & Hst & Hcore & Hplr & Hllb & Hnext)".
    unfold analyze_s_bt_lvl.
    iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (ll' >= 2))
              (ll_p |-> primR Tint 1$m (Vint ll')))
      with "Hll";
      [intros ?; apply wp_cmp_local_const;
         [solve_local | unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_2 | reflexivity] |].
    iSplit; iIntros (Hge2) "Hll".
    - (* `ll' >= 2`: find max-level index `best_idx` and swap into `learnt_buf[1]`! *)
      apply bool_decide_eq_true_1 in Hge2.
      set (flit := z_nth lb_min 1 0).
      assert (Hlk_flit : lb_min !! Z.to_nat 1 = Some flit) by (unfold flit; apply lookup_lt_z_nth; lia).
      pose proof (Hi_sl 1 ltac:(lia)) as Hv_flit; fold flit in Hv_flit.
      set (fv := Z.abs flit).
      pose proof (CdclModel.valid_lit_n_var _ _ Hv_flit) as Hfv_b;
        change (SatModel.lit_var flit) with fv in Hfv_b.
      set (flvl := z_nth c1.(l_vlevel) fv 0).
      assert (Hlk_flvl : c1.(l_vlevel) !! Z.to_nat fv = Some flvl) by (apply lookup_lt_z_nth; lia).
      assert (Hflvl_eq : flvl = vlevel_of_core c1 (SatModel.lit_var flit)).
      { change (SatModel.lit_var flit) with fv; unfold vlevel_of_core; fold N flvl.
        replace ((1 <=? fv) && (fv <=? N)) with true by lia; reflexivity. }
      unfold coreR, int_arrR.
      iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
      iApply (wp_decl_int_const tu); [exact int_bound_1|]. iIntros (bidx_p) "Hbidx".
      iStep (wp_decl_int_arr_const tu _ "first_lit"%pstring kernel_cls "learnt_buf"%pstring false)
        with "Hplr Hllb Hst";
        [solve_local | lia | exact int_bound_1 | exact Hlk_flit |].
      iIntros (flit_p) "Hplr Hllb Hst Hflit".
      iStep (wp_decl_mcall1_local _ "first_v"%pstring "first_lit"%pstring fn_abs_lit m_abs_lit _ _
                this flit_p 1 1 flit fv emp (this |-> structR kernel_cls 1$m))
        with "Hst Hflit";
        [discriminate | solve_local | solve_local | exact m_abs_lit_in_tu | reflexivity | done | |].
      + intros pa1 Qm. iIntros "(Hst & Hpa1 & _ & HQm)".
        iApply (wp_m_abs_lit this pa1 1 flit with "[$Hpa1 Hst HQm]");
          [unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia|].
        iIntros (rp) "Hpa1 Hrp". iApply ("HQm" with "Hpa1 Hst Hrp").
      + iSplitR; [done|]. iIntros (fv_p) "Hst Hflit Hfv".
        iStep (wp_stmt_set_local_arr _ "bt_lvl"%pstring kernel_cls "var_level"%pstring "first_v"%pstring)
          with "Hbtl Hpl Hvlevel Hfv Hst";
          [discriminate | solve_local | solve_local | solve_local | lia | exact Hlk_flvl |].
        iIntros "Hbtl Hpl Hvlevel Hfv Hst".
        iApply (wp_decl_int_const tu); [exact int_bound_2|]. iIntros (j_p) "Hj".
        set (I_bt := fun (rem_j : nat) =>
          (Exists (j best_idx bt_c : Z),
             [| j = ll' - Z.of_nat rem_j /\
                2 <= j <= ll' /\
                1 <= best_idx < j /\
                bt_c = vlevel_of_core c1 (SatModel.lit_var (z_nth lb_min best_idx 0)) /\
                (forall i : Z, 1 <= i < j ->
                   vlevel_of_core c1 (SatModel.lit_var (z_nth lb_min i 0)) <= bt_c) |] **
             j_p    |-> primR Tint 1$m (Vint j) **
             fv_p   |-> primR Tint 1$m (Vint fv) **
             flit_p |-> primR Tint 1$m (Vint flit) **
             bidx_p |-> primR Tint 1$m (Vint best_idx) **
             ll_p   |-> primR Tint 1$m (Vint ll') **
             btl_p  |-> primR Tint 1$m (Vint bt_c) **
             this   |-> structR kernel_cls 1$m **
             coreR this 1 c1 **
             this ,, _field (Field kernel_cls (field_name.Id "learnt_buf")) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
             int_arrR 1 learnt_p lb_min **
             (Forall (bt_lvl : Z) (lb_fin : list Z),
                [| 0 <= bt_lvl < c1.(kc_level) /\
                   (ll' = 1 -> bt_lvl = 0) /\
                   Z.of_nat (length lb_fin) = N + 2 /\
                   List.Forall int_bound lb_fin /\
                   z_nth lb_fin 0 0 = uip_lit /\
                   List.Forall (fun l =>
                     CdclModel.valid_lit_n N l /\
                     elim_of_core c1 (SatModel.lit_var l) = false /\
                     assign_of_core c1 l = -1 /\
                     vlevel_of_core c1 (SatModel.lit_var l) <= bt_lvl)
                     (z_slice lb_fin 1 (ll' - 1)) /\
                   SatModel.entails (F_irred_of kd1) (uip_lit :: z_slice lb_fin 1 (ll' - 1)) |] -*
                ll_p  |-> primR Tint 1$m (Vint ll') -*
                btl_p |-> primR Tint 1$m (Vint bt_lvl) -*
                this  |-> structR kernel_cls 1$m -*
                coreR this 1 c1 -*
                this ,, _field (Field kernel_cls (field_name.Id "learnt_buf")) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
                int_arrR 1 learnt_p lb_fin -*
                wp_block tu ρ ss K))%I).
        iApply (wp_block_while_fuel tu _ _ _ _ _ I_bt (Z.to_nat (ll' - 2))
                  with "[Hj Hfv Hflit Hbidx Hll Hbtl Hst Hm Hu Hl Hts Hp He Hpv Hpl Hpt Hpr Hpp Hpe Hptr Hpc Hvals Hvlevel Hvtrail Hvreason Hvphase Hvelim Htrail Hctrl Hplr Hllb Hnext]").
        * (* Base `rem_j = 0` (`j = ll'`): *)
          unfold I_bt.
          iDestruct 1 as (j best_idx bt_c [Hj_eq [Hj_b [Hbidx_b [Hbt_eq Hbt_max]]]])
            "(Hj & Hfv & Hflit & Hbidx & Hll & Hbtl & Hst & Hcore & Hplr & Hllb & Hnext)".
          replace j with ll' in * by lia.
          iStep (wp_cmp_locals tu _ Blt "j"%pstring "learnt_len"%pstring j_p ll_p 1 1 ll' ll' false)
            with "Hj Hll";
            [solve_local | solve_local |
             unfold int_bound, MAX_KERNEL_VARS in *; lia |
             unfold int_bound, MAX_KERNEL_VARS in *; lia |
             unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
          iIntros (ft0 Hft0) "[Hj Hll]". iSplitR; [done|].
          iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (best_idx <> 1))
                    (bidx_p |-> primR Tint 1$m (Vint best_idx)))
            with "Hbidx";
            [intros ?; apply wp_cmp_local_const;
               [solve_local | unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 | reflexivity] |].
          iSplit; iIntros (Hb_ne1) "Hbidx".
          -- (* `best_idx != 1`: swap `learnt_buf[1]` and `learnt_buf[best_idx]`! *)
             apply bool_decide_eq_true_1 in Hb_ne1.
             set (blit := z_nth lb_min best_idx 0).
             assert (Hlk_blit : lb_min !! Z.to_nat best_idx = Some blit)
               by (unfold blit; apply lookup_lt_z_nth; lia).
             assert (Hlk_blit_post : (<[Z.to_nat 1 := blit]> lb_min) !! Z.to_nat best_idx = Some blit)
               by (rewrite list_lookup_insert_ne; [exact Hlk_blit | lia]).
             unfold int_arrR.
             iApply (wp_decl_int_const tu); [exact int_bound_1|]. iIntros (idx1_p) "Hidx1".
             iStep (wp_decl_int_arr tu _ "tmp"%pstring kernel_cls "learnt_buf"%pstring "idx1"%pstring false)
               with "Hplr Hllb Hidx1 Hst";
               [discriminate | solve_local | solve_local | lia | exact Hlk_flit |].
             iIntros (tmp_p) "Hplr Hllb Hidx1 Hst Htmp".
             iStep (wp_decl_int_arr tu _ "best_lit"%pstring kernel_cls "learnt_buf"%pstring "best_idx"%pstring false)
               with "Hplr Hllb Hbidx Hst";
               [discriminate | solve_local | solve_local | lia | exact Hlk_blit |].
             iIntros (blit_p) "Hplr Hllb Hbidx Hst Hblit".
             iStep (wp_stmt_set_arr_vars tu _ kernel_cls "learnt_buf"%pstring "idx1"%pstring "best_lit"%pstring)
               with "Hplr Hllb Hst Hidx1 Hblit";
               [exact cadical_tu_cpp17 | solve_local | solve_local | solve_local | lia | exact Hlk_flit |].
             iIntros "Hplr Hllb Hst Hidx1 Hblit".
             iStep (wp_stmt_set_arr_vars tu _ kernel_cls "learnt_buf"%pstring "best_idx"%pstring "tmp"%pstring)
               with "Hplr Hllb Hst Hbidx Htmp";
               [exact cadical_tu_cpp17 | solve_local | solve_local | solve_local | lia | exact Hlk_blit_post |].
             iIntros "Hplr Hllb Hst Hbidx Htmp".
             iApply wp_block_nil.
             iApply (Kdel_int_elim blit_p blit); [done|]. iFrame "Hblit".
             iApply (Kdel_int_elim tmp_p flit); [done|]. iFrame "Htmp".
             iApply (Kdel_int_elim idx1_p 1); [done|]. iFrame "Hidx1".
             iApply Kseq_elim_normal. iApply wp_block_nil.
             iApply (Kdel_int_elim j_p ll'); [done|]. iFrame "Hj".
             iApply (Kdel_int_elim fv_p fv); [done|]. iFrame "Hfv".
             iApply (Kdel_int_elim flit_p flit); [done|]. iFrame "Hflit".
             iApply (Kdel_int_elim bidx_p best_idx); [done|]. iFrame "Hbidx".
             iApply Kseq_elim_normal.
             set (lb_sw := <[Z.to_nat best_idx := flit]> (<[1%nat := blit]> lb_min)).
             pose proof (bt_lvl_swap_props F_orig kd1 uip_lit ll' bt_c lb_min lb_sw
                           Hlvl_pos Hll_b Hllb Hib_lb Hlb0 Hwf_sl Hent_min
                           (or_intror (conj (Z.ge_le _ _ Hge2) (ex_intro _ best_idx
                             (conj Hbidx_b (conj Hbt_eq (conj Hbt_max (or_intror eq_refl))))))))
               as Hsw_props.
             iEval (change (Z.to_nat 1) with 1%nat) in "Hllb".
             iApply ("Hnext" $! bt_c lb_sw with "[%] Hll Hbtl Hst Hcore Hplr Hllb");
               exact Hsw_props.
          -- (* `best_idx == 1`: no swap needed! *)
             iApply wp_block_nil.
             iApply (Kdel_int_elim j_p ll'); [done|]. iFrame "Hj".
             iApply (Kdel_int_elim fv_p fv); [done|]. iFrame "Hfv".
             iApply (Kdel_int_elim flit_p flit); [done|]. iFrame "Hflit".
             iApply (Kdel_int_elim bidx_p best_idx); [done|]. iFrame "Hbidx".
             iApply Kseq_elim_normal.
             pose proof (bt_lvl_swap_props F_orig kd1 uip_lit ll' bt_c lb_min lb_min
                           Hlvl_pos Hll_b Hllb Hib_lb Hlb0 Hwf_sl Hent_min
                           (or_intror (conj (Z.ge_le _ _ Hge2) (ex_intro _ best_idx
                             (conj Hbidx_b (conj Hbt_eq (conj Hbt_max (or_introl eq_refl))))))))
               as Hnosw_props.
             iApply ("Hnext" $! bt_c lb_min with "[%] Hll Hbtl Hst Hcore Hplr Hllb");
               exact Hnosw_props.
        * (* Step `rem_j = S rem_j'` (`2 <= j < ll'`): *)
          intros rem_j'. unfold I_bt.
          iDestruct 1 as (j best_idx bt_c [Hj_eq [Hj_b [Hbidx_b [Hbt_eq Hbt_max]]]])
            "(Hj & Hfv & Hflit & Hbidx & Hll & Hbtl & Hst & Hcore & Hplr & Hllb & Hnext)".
          assert (Hj_lt : 2 <= j < ll') by lia.
          set (jlit := z_nth lb_min j 0).
          assert (Hlk_jlit : lb_min !! Z.to_nat j = Some jlit) by (unfold jlit; apply lookup_lt_z_nth; lia).
          pose proof (Hi_sl j ltac:(lia)) as Hv_jlit; fold jlit in Hv_jlit.
          set (jv := Z.abs jlit).
          pose proof (CdclModel.valid_lit_n_var _ _ Hv_jlit) as Hjv_b;
            change (SatModel.lit_var jlit) with jv in Hjv_b.
          set (jlvl := z_nth c1.(l_vlevel) jv 0).
          assert (Hlk_jlvl : c1.(l_vlevel) !! Z.to_nat jv = Some jlvl) by (apply lookup_lt_z_nth; lia).
          assert (Hjlvl_eq : jlvl = vlevel_of_core c1 (SatModel.lit_var jlit)).
          { change (SatModel.lit_var jlit) with jv; unfold vlevel_of_core; fold N jlvl.
            replace ((1 <=? jv) && (jv <=? N)) with true by lia; reflexivity. }
          assert (Hjlvl_b : 0 <= jlvl <= N)
            by (unfold jlvl; eapply Forall_z_nth; [exact (cwf_ib_vlevel _ _ Hcwf) | lia]).
          assert (Hbtc_b : 0 <= bt_c <= N).
          { pose proof (CdclModel.valid_lit_n_var _ _ (Hi_sl best_idx ltac:(lia))) as Hbv_b.
            rewrite Hbt_eq; unfold vlevel_of_core; fold N.
            replace ((1 <=? SatModel.lit_var (z_nth lb_min best_idx 0)) &&
                     (SatModel.lit_var (z_nth lb_min best_idx 0) <=? N)) with true by lia.
            eapply Forall_z_nth; [exact (cwf_ib_vlevel _ _ Hcwf) | lia]. }
          iStep (wp_cmp_locals tu _ Blt "j"%pstring "learnt_len"%pstring j_p ll_p 1 1 j ll' true)
            with "Hj Hll";
            [solve_local | solve_local |
             unfold int_bound, MAX_KERNEL_VARS in *; lia |
             unfold int_bound, MAX_KERNEL_VARS in *; lia |
             unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
          iIntros (ft1 Hft1) "[Hj Hll]". iExists true. iSplitR; [done|].
          unfold coreR, int_arrR.
          iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
          iStep (wp_decl_int_arr tu _ "jlit"%pstring kernel_cls "learnt_buf"%pstring "j"%pstring false)
            with "Hplr Hllb Hj Hst";
            [discriminate | solve_local | solve_local | lia | exact Hlk_jlit |].
          iIntros (jlit_p) "Hplr Hllb Hj Hst Hjlit".
          iStep (wp_decl_mcall1_local _ "jv"%pstring "jlit"%pstring fn_abs_lit m_abs_lit _ _
                    this jlit_p 1 1 jlit jv emp (this |-> structR kernel_cls 1$m))
            with "Hst Hjlit";
            [discriminate | solve_local | solve_local | exact m_abs_lit_in_tu | reflexivity | done | |].
          -- intros pa1 Qm. iIntros "(Hst & Hpa1 & _ & HQm)".
             iApply (wp_m_abs_lit this pa1 1 jlit with "[$Hpa1 Hst HQm]");
               [unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia|].
             iIntros (rp) "Hpa1 Hrp". iApply ("HQm" with "Hpa1 Hst Hrp").
          -- iSplitR; [done|]. iIntros (jv_p) "Hst Hjlit Hjv".
             iStep (wp_decl_int_arr tu _ "jlvl"%pstring kernel_cls "var_level"%pstring "jv"%pstring false)
               with "Hpl Hvlevel Hjv Hst";
               [discriminate | solve_local | solve_local | lia | exact Hlk_jlvl |].
             iIntros (jlvl_p) "Hpl Hvlevel Hjv Hst Hjlvl".
             iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (jlvl > bt_c))
                       (jlvl_p |-> primR Tint 1$m (Vint jlvl) **
                        btl_p  |-> primR Tint 1$m (Vint bt_c)))
               with "Hjlvl Hbtl";
               [intros ?; apply wp_cmp_locals;
                  [solve_local | solve_local |
                   unfold int_bound, MAX_KERNEL_VARS in *; lia |
                   unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity] |].
             iSplit; iIntros (Hgt_bt) "[Hjlvl Hbtl]".
             ++ apply bool_decide_eq_true_1 in Hgt_bt.
                iStep (wp_stmt_set_local_var tu _ "bt_lvl"%pstring "jlvl"%pstring _ _
                          btl_p jlvl_p 1 bt_c jlvl)
                  with "Hbtl Hjlvl";
                  [exact cadical_tu_cpp17 | solve_local | solve_local |].
                iIntros "Hbtl Hjlvl".
                iStep (wp_stmt_set_local_var tu _ "best_idx"%pstring "j"%pstring [] _
                          bidx_p j_p 1 best_idx j)
                  with "Hbidx Hj";
                  [exact cadical_tu_cpp17 | solve_local | solve_local |].
                iIntros "Hbidx Hj".
                iApply wp_block_nil. iApply Kseq_elim_normal.
                iStep (wp_stmt_op_local_const tu _ "j"%pstring Badd [] _ j_p j 1 (j + 1))
                  with "Hj";
                  [exact cadical_tu_cpp17 | solve_local |
                   unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
                   unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
                iIntros "Hj". iApply wp_block_nil.
                iApply (Kdel_int_elim jlvl_p jlvl); [done|]. iFrame "Hjlvl".
                iApply (Kdel_int_elim jv_p jv); [done|]. iFrame "Hjv".
                iApply (Kdel_int_elim jlit_p jlit); [done|]. iFrame "Hjlit".
                iApply Kloop_elim_normal. iNext.
                unfold I_bt, coreR, int_arrR. iExists (j + 1), j, jlvl. iFrame.
                iPureIntro; split; [lia | split; [lia | split; [lia | split; [exact Hjlvl_eq |]]]].
                intros i Hi; destruct (Z.eq_dec i j) as [-> | Hne];
                  [fold jlit; lia | pose proof (Hbt_max i ltac:(lia)); lia].
             ++ apply bool_decide_eq_false_1 in Hgt_bt.
                iStep (wp_stmt_op_local_const tu _ "j"%pstring Badd [] _ j_p j 1 (j + 1))
                  with "Hj";
                  [exact cadical_tu_cpp17 | solve_local |
                   unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
                   unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
                iIntros "Hj". iApply wp_block_nil.
                iApply (Kdel_int_elim jlvl_p jlvl); [done|]. iFrame "Hjlvl".
                iApply (Kdel_int_elim jv_p jv); [done|]. iFrame "Hjv".
                iApply (Kdel_int_elim jlit_p jlit); [done|]. iFrame "Hjlit".
                iApply Kloop_elim_normal. iNext.
                unfold I_bt, coreR, int_arrR. iExists (j + 1), best_idx, bt_c. iFrame.
                iPureIntro; split; [lia | split; [lia | split; [lia | split; [exact Hbt_eq |]]]].
                intros i Hi; destruct (Z.eq_dec i j) as [-> | Hne];
                  [fold jlit; lia | exact (Hbt_max i ltac:(lia))].
        * (* Establish `I_bt`: *)
          unfold I_bt, coreR, int_arrR. iExists 2, 1, flvl. iFrame.
          iPureIntro; split; [lia | split; [lia | split; [lia | split; [exact Hflvl_eq |]]]].
          intros i Hi; replace i with 1 by lia; fold flit; lia.
    - (* `ll' < 2` (`ll' = 1`): `bt_lvl = 0`, `lb_fin = lb_min`! *)
      apply bool_decide_eq_false_1 in Hge2.
      assert (Hll1 : ll' = 1) by lia.
      pose proof (bt_lvl_swap_props F_orig kd1 uip_lit ll' 0 lb_min lb_min
                    Hlvl_pos Hll_b Hllb Hib_lb Hlb0 Hwf_sl Hent_min
                    (or_introl (conj Hll1 (conj eq_refl eq_refl)))) as Hunit_props.
      iApply ("Hnext" $! 0 lb_min with "[%] Hll Hbtl Hst Hcore Hplr Hllb");
        exact Hunit_props.
  Qed.

  (** Sub-block 9: Phase 7 `stamp_counter >= 1000000000` overflow guard: *)
  Local Lemma wp_analyze_stamp_rst (ρ : region) (ss : list Stmt) (K : Kpred)
      (this zero_p lstamp_p : ptr)
      (N st0 : Z) (ls0 : list Z) :
    _this ρ = this ->
    _local ρ "zero"%pstring = zero_p ->
    0 <= N <= MAX_KERNEL_VARS ->
    0 <= st0 <= 1000000001 ->
    Z.of_nat (length ls0) = N + 1 ->
    List.Forall int_bound ls0 ->
    zero_p |-> primR Tint 1$m (Vint 0) **
    this   |-> structR kernel_cls 1$m **
    this ,, _field (Field kernel_cls (field_name.Id "max_var"))       |-> primR Tint 1$m (Vint N) **
    this ,, _field (Field kernel_cls (field_name.Id "stamp_counter")) |-> primR Tint 1$m (Vint st0) **
    this ,, _field (Field kernel_cls (field_name.Id "lvl_stamp_buf")) |-> primR (Tptr Tint) 1$m (Vptr lstamp_p) **
    int_arrR 1 lstamp_p ls0 **
    (Forall (st_mid : Z) (ls_mid : list Z),
       [| 0 <= st_mid < 1000000000 /\
          Z.of_nat (length ls_mid) = N + 1 /\
          List.Forall int_bound ls_mid |] -*
       zero_p |-> primR Tint 1$m (Vint 0) -*
       this   |-> structR kernel_cls 1$m -*
       this ,, _field (Field kernel_cls (field_name.Id "max_var"))       |-> primR Tint 1$m (Vint N) -*
       this ,, _field (Field kernel_cls (field_name.Id "stamp_counter")) |-> primR Tint 1$m (Vint st_mid) -*
       this ,, _field (Field kernel_cls (field_name.Id "lvl_stamp_buf")) |-> primR (Tptr Tint) 1$m (Vptr lstamp_p) -*
       int_arrR 1 lstamp_p ls_mid -*
       wp_block tu ρ ss K)
    |-- wp_block tu ρ (analyze_s_stamp_rst :: ss) K.
  Proof.
    intros Hth Hlzero HN_b Hst0_b Hlls0 Hib_ls0.
    iIntros "(Hzero & Hst & Hm & Hstmp & Hpls & Hlls & Hnext)".
    unfold analyze_s_stamp_rst.
    iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (st0 >= 1000000000))
              (this ,, _field (Field kernel_cls (field_name.Id "stamp_counter")) |-> primR Tint 1$m (Vint st0) **
               this |-> structR kernel_cls 1$m))
      with "Hstmp Hst";
      [intros ?; apply wp_cmp_field_const;
         [solve_local | unfold int_bound; lia | unfold int_bound; lia | reflexivity] |].
    iSplit; iIntros (Hge_st) "[Hstmp Hst]".
    - (* `st0 >= 1000000000`: zero `lvl_stamp_buf[0 .. N]` and reset `stamp_counter = 1`! *)
      iApply (wp_decl_int_const tu); [exact int_bound_0|]. iIntros (sv_p) "Hsv".
      set (I_sv := fun (rem_sv : nat) =>
        (Exists (sv : Z) (ls_c : list Z),
           [| sv = N + 1 - Z.of_nat rem_sv /\
              0 <= sv <= N + 1 /\
              Z.of_nat (length ls_c) = N + 1 /\
              List.Forall int_bound ls_c |] **
           sv_p   |-> primR Tint 1$m (Vint sv) **
           zero_p |-> primR Tint 1$m (Vint 0) **
           this   |-> structR kernel_cls 1$m **
           this ,, _field (Field kernel_cls (field_name.Id "max_var"))       |-> primR Tint 1$m (Vint N) **
           this ,, _field (Field kernel_cls (field_name.Id "stamp_counter")) |-> primR Tint 1$m (Vint st0) **
           this ,, _field (Field kernel_cls (field_name.Id "lvl_stamp_buf")) |-> primR (Tptr Tint) 1$m (Vptr lstamp_p) **
           int_arrR 1 lstamp_p ls_c **
           (Forall (st_mid : Z) (ls_mid : list Z),
              [| 0 <= st_mid < 1000000000 /\
                 Z.of_nat (length ls_mid) = N + 1 /\
                 List.Forall int_bound ls_mid |] -*
              zero_p |-> primR Tint 1$m (Vint 0) -*
              this   |-> structR kernel_cls 1$m -*
              this ,, _field (Field kernel_cls (field_name.Id "max_var"))       |-> primR Tint 1$m (Vint N) -*
              this ,, _field (Field kernel_cls (field_name.Id "stamp_counter")) |-> primR Tint 1$m (Vint st_mid) -*
              this ,, _field (Field kernel_cls (field_name.Id "lvl_stamp_buf")) |-> primR (Tptr Tint) 1$m (Vptr lstamp_p) -*
              int_arrR 1 lstamp_p ls_mid -*
              wp_block tu ρ ss K))%I).
      iApply (wp_block_while_fuel tu _ _ _ _ _ I_sv (Z.to_nat (N + 1))
                with "[Hsv Hzero Hst Hm Hstmp Hpls Hlls Hnext]").
      + (* Base `rem_sv = 0` (`sv = N + 1`): *)
        unfold I_sv.
        iDestruct 1 as (sv ls_c [Hsv_eq [Hsv_b [Hlls_c Hib_c]]])
          "(Hsv & Hzero & Hst & Hm & Hstmp & Hpls & Hlls & Hnext)".
        replace sv with (N + 1) in * by lia.
        iStep (wp_cmp_local_field tu _ Ble "sv"%pstring kernel_cls "max_var"%pstring
                  sv_p this 1 1 1 (N + 1) N false)
          with "Hsv Hm Hst";
          [solve_local | solve_local |
           unfold int_bound, MAX_KERNEL_VARS in *; lia |
           unfold int_bound, MAX_KERNEL_VARS in *; lia |
           unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
        iIntros (ft0 Hft0) "(Hsv & Hm & Hst)". iSplitR; [done|].
        iStep (wp_stmt_set_field_const tu _ kernel_cls "stamp_counter"%pstring [] _ this 1 st0 1)
          with "Hstmp Hst";
          [exact cadical_tu_cpp17 | solve_local | exact int_bound_1 |].
        iIntros "Hstmp Hst".
        iApply wp_block_nil.
        iApply (Kdel_int_elim sv_p (N + 1)); [done|]. iFrame "Hsv".
        iApply Kseq_elim_normal.
        iApply ("Hnext" $! 1 ls_c with "[%] Hzero Hst Hm Hstmp Hpls Hlls").
        split; [lia | refine (conj Hlls_c Hib_c)].
      + (* Step `0 <= sv <= N`: *)
        intros rem_sv'. unfold I_sv.
        iDestruct 1 as (sv ls_c [Hsv_eq [Hsv_b [Hlls_c Hib_c]]])
          "(Hsv & Hzero & Hst & Hm & Hstmp & Hpls & Hlls & Hnext)".
        assert (Hsv_le : 0 <= sv <= N) by lia.
        assert (Hlk_sv : ls_c !! Z.to_nat sv = Some (z_nth ls_c sv 0))
          by (apply lookup_lt_z_nth; lia).
        iStep (wp_cmp_local_field tu _ Ble "sv"%pstring kernel_cls "max_var"%pstring
                  sv_p this 1 1 1 sv N true)
          with "Hsv Hm Hst";
          [solve_local | solve_local |
           unfold int_bound, MAX_KERNEL_VARS in *; lia |
           unfold int_bound, MAX_KERNEL_VARS in *; lia |
           unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
        iIntros (ft1 Hft1) "(Hsv & Hm & Hst)". iExists true. iSplitR; [done|].
        unfold int_arrR.
        iStep (wp_stmt_set_arr_vars tu _ kernel_cls "lvl_stamp_buf"%pstring "sv"%pstring "zero"%pstring)
          with "Hpls Hlls Hst Hsv Hzero";
          [exact cadical_tu_cpp17 | solve_local | solve_local | solve_local | lia | exact Hlk_sv |].
        iIntros "Hpls Hlls Hst Hsv Hzero".
        iStep (wp_stmt_op_local_const tu _ "sv"%pstring Badd [] _ sv_p sv 1 (sv + 1))
          with "Hsv";
          [exact cadical_tu_cpp17 | solve_local |
           unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
           unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
        iIntros "Hsv". iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
        unfold I_sv, int_arrR. iExists (sv + 1), (<[Z.to_nat sv := 0]> ls_c). iFrame.
        iPureIntro; split; [lia | split; [lia | split; [rewrite length_insert; exact Hlls_c |]]].
        apply Forall_insert_Z; [exact Hib_c | exact int_bound_0].
      + (* Establish `I_sv`: *)
        unfold I_sv. iExists 0, ls0. iFrame. iPureIntro.
        split; [lia | split; [lia | refine (conj Hlls0 Hib_ls0)]].
    - (* `st0 < 1000000000`: *)
      apply bool_decide_eq_false_1 in Hge_st.
      iApply ("Hnext" $! st0 ls0 with "[%] Hzero Hst Hm Hstmp Hpls Hlls").
      split; [lia | refine (conj Hlls0 Hib_ls0)].
  Qed.

  (** Sub-block 10: Phase 7 LBD `glue` calculation `while (gj < learnt_len)`: *)
  Local Lemma wp_analyze_glue (ρ : region) (ss : list Stmt) (K : Kpred)
      (this ll_p cst_p glue_p gj_p lstamp_p learnt_p : ptr)
      (num_clauses : Z) (c1 : CoreData) (ll' cur_stamp : Z)
      (ls_mid lb_fin : list Z) :
    _this ρ = this ->
    _local ρ "learnt_len"%pstring = ll_p ->
    _local ρ "cur_stamp"%pstring = cst_p ->
    _local ρ "glue"%pstring = glue_p ->
    _local ρ "gj"%pstring = gj_p ->
    CoreWF num_clauses c1 ->
    let N := c1.(kc_max_var) in
    1 <= ll' <= N ->
    int_bound cur_stamp ->
    Z.of_nat (length ls_mid) = N + 1 ->
    List.Forall int_bound ls_mid ->
    Z.of_nat (length lb_fin) = N + 2 ->
    List.Forall (CdclModel.valid_lit_n N) (z_slice lb_fin 1 (ll' - 1)) ->
    ll_p   |-> primR Tint 1$m (Vint ll') **
    cst_p  |-> primR Tint 1$m (Vint cur_stamp) **
    glue_p |-> primR Tint 1$m (Vint 1) **
    gj_p   |-> primR Tint 1$m (Vint 1) **
    this   |-> structR kernel_cls 1$m **
    coreR this 1 c1 **
    this ,, _field (Field kernel_cls (field_name.Id "lvl_stamp_buf")) |-> primR (Tptr Tint) 1$m (Vptr lstamp_p) **
    this ,, _field (Field kernel_cls (field_name.Id "learnt_buf"))    |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
    int_arrR 1 lstamp_p ls_mid **
    int_arrR 1 learnt_p lb_fin **
    (Forall (glue_fin : Z) (ls_fin : list Z),
       [| 1 <= glue_fin <= ll' /\
          Z.of_nat (length ls_fin) = N + 1 /\
          List.Forall int_bound ls_fin |] -*
       ll_p   |-> primR Tint 1$m (Vint ll') -*
       cst_p  |-> primR Tint 1$m (Vint cur_stamp) -*
       glue_p |-> primR Tint 1$m (Vint glue_fin) -*
       gj_p   |-> primR Tint 1$m (Vint ll') -*
       this   |-> structR kernel_cls 1$m -*
       coreR this 1 c1 -*
       this ,, _field (Field kernel_cls (field_name.Id "lvl_stamp_buf")) |-> primR (Tptr Tint) 1$m (Vptr lstamp_p) -*
       this ,, _field (Field kernel_cls (field_name.Id "learnt_buf"))    |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
       int_arrR 1 lstamp_p ls_fin -*
       int_arrR 1 learnt_p lb_fin -*
       wp_block tu ρ ss K)
    |-- wp_block tu ρ (analyze_s_glue :: ss) K.
  Proof.
    intros Hth Hlll Hlcst Hlgl Hlgj Hcwf N Hll_b Hib_cst Hlls0 Hib_ls0 Hllb Hval_sl.
    pose proof (cwf_vars_bnd _ _ Hcwf) as HN_b; fold N in HN_b.
    pose proof (cwf_len_vlevel _ _ Hcwf) as Hlen_vl; fold N in Hlen_vl.
    iIntros "(Hll & Hcst & Hglue & Hgj & Hst & Hcore & Hpls & Hplr & Hlls & Hllb & Hnext)".
    set (I_gl := fun (rem_g : nat) =>
      (Exists (gj glue_c : Z) (ls_c : list Z),
         [| gj = ll' - Z.of_nat rem_g /\
            1 <= gj <= ll' /\
            1 <= glue_c <= gj /\
            Z.of_nat (length ls_c) = N + 1 /\
            List.Forall int_bound ls_c |] **
         ll_p   |-> primR Tint 1$m (Vint ll') **
         cst_p  |-> primR Tint 1$m (Vint cur_stamp) **
         glue_p |-> primR Tint 1$m (Vint glue_c) **
         gj_p   |-> primR Tint 1$m (Vint gj) **
         this   |-> structR kernel_cls 1$m **
         coreR this 1 c1 **
         this ,, _field (Field kernel_cls (field_name.Id "lvl_stamp_buf")) |-> primR (Tptr Tint) 1$m (Vptr lstamp_p) **
         this ,, _field (Field kernel_cls (field_name.Id "learnt_buf"))    |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
         int_arrR 1 lstamp_p ls_c **
         int_arrR 1 learnt_p lb_fin **
         (Forall (glue_fin : Z) (ls_fin : list Z),
            [| 1 <= glue_fin <= ll' /\
               Z.of_nat (length ls_fin) = N + 1 /\
               List.Forall int_bound ls_fin |] -*
            ll_p   |-> primR Tint 1$m (Vint ll') -*
            cst_p  |-> primR Tint 1$m (Vint cur_stamp) -*
            glue_p |-> primR Tint 1$m (Vint glue_fin) -*
            gj_p   |-> primR Tint 1$m (Vint ll') -*
            this   |-> structR kernel_cls 1$m -*
            coreR this 1 c1 -*
            this ,, _field (Field kernel_cls (field_name.Id "lvl_stamp_buf")) |-> primR (Tptr Tint) 1$m (Vptr lstamp_p) -*
            this ,, _field (Field kernel_cls (field_name.Id "learnt_buf"))    |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
            int_arrR 1 lstamp_p ls_fin -*
            int_arrR 1 learnt_p lb_fin -*
            wp_block tu ρ ss K))%I).
    unfold analyze_s_glue.
    iApply (wp_block_while_fuel tu _ _ _ _ _ I_gl (Z.to_nat (ll' - 1))
              with "[Hll Hcst Hglue Hgj Hst Hcore Hpls Hplr Hlls Hllb Hnext]").
    - (* Base `rem_g = 0` (`gj = ll'`): *)
      unfold I_gl.
      iDestruct 1 as (gj glue_c ls_c [Hgj_eq [Hgj_b [Hgl_b [Hlls_c Hib_c]]]])
        "(Hll & Hcst & Hglue & Hgj & Hst & Hcore & Hpls & Hplr & Hlls & Hllb & Hnext)".
      replace gj with ll' in * by lia.
      iStep (wp_cmp_locals tu _ Blt "gj"%pstring "learnt_len"%pstring gj_p ll_p 1 1 ll' ll' false)
        with "Hgj Hll";
        [solve_local | solve_local |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
      iIntros (ft0 Hft0) "[Hgj Hll]". iSplitR; [done|].
      iApply ("Hnext" $! glue_c ls_c with "[%] Hll Hcst Hglue Hgj Hst Hcore Hpls Hplr Hlls Hllb").
      refine (conj Hgl_b (conj Hlls_c Hib_c)).
    - (* Step `1 <= gj < ll'`: *)
      intros rem_g'. unfold I_gl.
      iDestruct 1 as (gj glue_c ls_c [Hgj_eq [Hgj_b [Hgl_b [Hlls_c Hib_c]]]])
        "(Hll & Hcst & Hglue & Hgj & Hst & Hcore & Hpls & Hplr & Hlls & Hllb & Hnext)".
      assert (Hgj_lt : 1 <= gj < ll') by lia.
      set (glit := z_nth lb_fin gj 0).
      assert (Hlk_glit : lb_fin !! Z.to_nat gj = Some glit) by (unfold glit; apply lookup_lt_z_nth; lia).
      assert (Hin_glit : In glit (z_slice lb_fin 1 (ll' - 1))).
      { apply (lookup_in_z_slice lb_fin 1 (ll' - 1) (gj - 1) glit); [lia | lia |].
        replace (1 + (gj - 1)) with gj by lia; exact Hlk_glit. }
      pose proof Hval_sl as Hval_f; rewrite List.Forall_forall in Hval_f.
      pose proof (Hval_f glit Hin_glit) as Hv_glit.
      set (gv := Z.abs glit).
      pose proof (CdclModel.valid_lit_n_var _ _ Hv_glit) as Hgv_b;
        change (SatModel.lit_var glit) with gv in Hgv_b.
      set (glvl := z_nth c1.(l_vlevel) gv 0).
      assert (Hlk_glvl : c1.(l_vlevel) !! Z.to_nat gv = Some glvl) by (apply lookup_lt_z_nth; lia).
      assert (Hglvl_b : 0 <= glvl <= N)
        by (unfold glvl; eapply Forall_z_nth; [exact (cwf_ib_vlevel _ _ Hcwf) | lia]).
      set (prev_st := z_nth ls_c glvl 0).
      assert (Hlk_pst : ls_c !! Z.to_nat glvl = Some prev_st) by (unfold prev_st; apply lookup_lt_z_nth; lia).
      assert (Hib_pst : int_bound prev_st) by (unfold prev_st; eapply Forall_z_nth; [exact Hib_c | lia]).
      iStep (wp_cmp_locals tu _ Blt "gj"%pstring "learnt_len"%pstring gj_p ll_p 1 1 gj ll' true)
        with "Hgj Hll";
        [solve_local | solve_local |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
      iIntros (ft1 Hft1) "[Hgj Hll]". iExists true. iSplitR; [done|].
      unfold coreR, int_arrR.
      iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
      iStep (wp_decl_int_arr tu _ "glit"%pstring kernel_cls "learnt_buf"%pstring "gj"%pstring false)
        with "Hplr Hllb Hgj Hst";
        [discriminate | solve_local | solve_local | lia | exact Hlk_glit |].
      iIntros (glit_p) "Hplr Hllb Hgj Hst Hglit".
      iStep (wp_decl_mcall1_local _ "gv"%pstring "glit"%pstring fn_abs_lit m_abs_lit _ _
                this glit_p 1 1 glit gv emp (this |-> structR kernel_cls 1$m))
        with "Hst Hglit";
        [discriminate | solve_local | solve_local | exact m_abs_lit_in_tu | reflexivity | done | |].
      + intros pa1 Qm. iIntros "(Hst & Hpa1 & _ & HQm)".
        iApply (wp_m_abs_lit this pa1 1 glit with "[$Hpa1 Hst HQm]");
          [unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia|].
        iIntros (rp) "Hpa1 Hrp". iApply ("HQm" with "Hpa1 Hst Hrp").
      + iSplitR; [done|]. iIntros (gv_p) "Hst Hglit Hgv".
        iStep (wp_decl_int_arr tu _ "glvl"%pstring kernel_cls "var_level"%pstring "gv"%pstring false)
          with "Hpl Hvlevel Hgv Hst";
          [discriminate | solve_local | solve_local | lia | exact Hlk_glvl |].
        iIntros (glvl_p) "Hpl Hvlevel Hgv Hst Hglvl".
        iStep (wp_decl_int_arr tu _ "prev_st"%pstring kernel_cls "lvl_stamp_buf"%pstring "glvl"%pstring false)
          with "Hpls Hlls Hglvl Hst";
          [discriminate | solve_local | solve_local | lia | exact Hlk_pst |].
        iIntros (pst_p) "Hpls Hlls Hglvl Hst Hpst".
        iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (prev_st <> cur_stamp))
                  (pst_p |-> primR Tint 1$m (Vint prev_st) **
                   cst_p |-> primR Tint 1$m (Vint cur_stamp)))
          with "Hpst Hcst";
          [intros ?; apply wp_cmp_locals;
             [solve_local | solve_local | exact Hib_pst | exact Hib_cst | reflexivity] |].
        iSplit; iIntros (Hne_st) "[Hpst Hcst]".
        * iStep (wp_stmt_set_arr_vars tu _ kernel_cls "lvl_stamp_buf"%pstring "glvl"%pstring "cur_stamp"%pstring)
            with "Hpls Hlls Hst Hglvl Hcst";
            [exact cadical_tu_cpp17 | solve_local | solve_local | solve_local | lia | exact Hlk_pst |].
          iIntros "Hpls Hlls Hst Hglvl Hcst".
          iStep (wp_stmt_op_local_const tu _ "glue"%pstring Badd [] _ glue_p glue_c 1 (glue_c + 1))
            with "Hglue";
            [exact cadical_tu_cpp17 | solve_local |
             unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
             unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
          iIntros "Hglue".
          iApply wp_block_nil. iApply Kseq_elim_normal.
          iStep (wp_stmt_op_local_const tu _ "gj"%pstring Badd [] _ gj_p gj 1 (gj + 1))
            with "Hgj";
            [exact cadical_tu_cpp17 | solve_local |
             unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
             unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
          iIntros "Hgj". iApply wp_block_nil.
          iApply (Kdel_int_elim pst_p prev_st); [done|]. iFrame "Hpst".
          iApply (Kdel_int_elim glvl_p glvl); [done|]. iFrame "Hglvl".
          iApply (Kdel_int_elim gv_p gv); [done|]. iFrame "Hgv".
          iApply (Kdel_int_elim glit_p glit); [done|]. iFrame "Hglit".
          iApply Kloop_elim_normal. iNext.
          unfold I_gl, coreR, int_arrR. iExists (gj + 1), (glue_c + 1), (<[Z.to_nat glvl := cur_stamp]> ls_c).
          iFrame. iPureIntro.
          split; [lia | split; [lia | split; [lia | split; [rewrite length_insert; exact Hlls_c |]]]].
          apply Forall_insert_Z; [exact Hib_c | exact Hib_cst].
        * iStep (wp_stmt_op_local_const tu _ "gj"%pstring Badd [] _ gj_p gj 1 (gj + 1))
            with "Hgj";
            [exact cadical_tu_cpp17 | solve_local |
             unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
             unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
          iIntros "Hgj". iApply wp_block_nil.
          iApply (Kdel_int_elim pst_p prev_st); [done|]. iFrame "Hpst".
          iApply (Kdel_int_elim glvl_p glvl); [done|]. iFrame "Hglvl".
          iApply (Kdel_int_elim gv_p gv); [done|]. iFrame "Hgv".
          iApply (Kdel_int_elim glit_p glit); [done|]. iFrame "Hglit".
          iApply Kloop_elim_normal. iNext.
          unfold I_gl, coreR, int_arrR. iExists (gj + 1), glue_c, ls_c.
          iFrame. iPureIntro; split; [lia | split; [lia | split; [lia | refine (conj Hlls_c Hib_c)]]].
    - (* Establish `I_gl`: *)
      unfold I_gl. iExists 1, 1, ls_mid. iFrame.
      iPureIntro; split; [lia | split; [lia | split; [lia | refine (conj Hlls0 Hib_ls0)]]].
  Qed.

  (** Sub-block 11: Phase 8 final `if (learnt_len == 1)` vs optional `compact_clauses(true)`
      + `append_learnt_buf` + `assign_lit(uip_lit, ...)`: *)
  Local Lemma wp_analyze_finish (ρ : region) (K : Kpred)
      (this ll_p uip_p glue_p : ptr)
      (F_orig : SatModel.cnf) (kd0 kd_bt : KernelData)
      (uip_lit ll' bt_lvl glue_fin : Z) (lb_fin : list Z) :
    _this ρ = this ->
    _local ρ "learnt_len"%pstring = ll_p ->
    _local ρ "uip_lit"%pstring = uip_p ->
    _local ρ "glue"%pstring = glue_p ->
    KernelInv F_orig kd0 ->
    KernelInv F_orig kd_bt ->
    let N := kd0.(kd_core).(kc_max_var) in
    kd_bt.(kd_core).(kc_unsat) = false ->
    kd_bt.(kd_core).(kc_max_var) = N ->
    kd_bt.(kd_core).(kc_level) = bt_lvl ->
    0 <= bt_lvl <= N ->
    kd_bt.(kd_heur).(kh_restarts_rem) = kd0.(kd_heur).(kh_restarts_rem) ->
    kd_bt.(kd_heur).(l_learnt) = lb_fin ->
    (forall d : nat, (d <= Z.to_nat bt_lvl)%nat ->
       level_counts_of kd_bt.(kd_core) d = level_counts_of kd0.(kd_core) d) ->
    1 <= ll' <= N ->
    1 <= glue_fin <= ll' ->
    Z.of_nat (length lb_fin) = N + 2 ->
    List.Forall int_bound lb_fin ->
    z_nth lb_fin 0 0 = uip_lit ->
    CdclModel.valid_lit_n N uip_lit ->
    elim_of_core kd_bt.(kd_core) (SatModel.lit_var uip_lit) = false ->
    assign_of_core kd_bt.(kd_core) uip_lit = 0 ->
    List.Forall (fun q =>
      CdclModel.valid_lit_n N q /\
      elim_of_core kd_bt.(kd_core) (SatModel.lit_var q) = false /\
      assign_of_core kd_bt.(kd_core) q = -1 /\
      vlevel_of_core kd_bt.(kd_core) (SatModel.lit_var q) <= bt_lvl)
      (z_slice lb_fin 1 (ll' - 1)) ->
    SatModel.entails (F_irred_of kd_bt) (uip_lit :: z_slice lb_fin 1 (ll' - 1)) ->
    ll_p   |-> primR Tint 1$m (Vint ll') **
    uip_p  |-> primR Tint 1$m (Vint uip_lit) **
    glue_p |-> primR Tint 1$m (Vint glue_fin) **
    kernel_rawR this 1 kd_bt **
    (Forall kd_final : KernelData,
       [| kd_final.(kd_core).(kc_max_var) = N /\
          (kd_final.(kd_core).(kc_unsat) = true \/
           (kd_final.(kd_core).(kc_unsat) = false /\
            (kernel_solver_fuel kd_final < kernel_solver_fuel kd0)%nat)) |] -*
       ll_p   |-> primR Tint 1$m (Vint ll') -*
       uip_p  |-> primR Tint 1$m (Vint uip_lit) -*
       glue_p |-> primR Tint 1$m (Vint glue_fin) -*
       kernel_stateR this 1 F_orig kd_final -*
       K Normal)
    |-- wp_block tu ρ [analyze_s_finish] K.
  Proof.
    intros Hth Hlll Hluip Hlgl Hinv0 Hinv_bt N Hnu_bt Hmv_bt Hlvl_bt Hbt_b
           Hrrem_bt Hlb_bt Hcnt_bt Hll_b Hgl_b Hllb Hib_lb Hlb0
           Hv_u Hel_u Ha_u Hwf_sl Hent_bt.
    pose proof (cwf_vars_bnd _ _ (kinv_core F_orig kd0 Hinv0)) as HN_b; fold N in HN_b.
    iIntros "(Hll & Huip & Hglue & Hraw & HK)".
    unfold analyze_s_finish.
    iStep (wp_block_if_seq_r tu _ _ _ _ _ _ (bool_decide (ll' = 1))
              (ll_p |-> primR Tint 1$m (Vint ll')))
      with "Hll";
      [intros ?; apply wp_cmp_local_const;
         [solve_local | unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 | reflexivity] |].
    iSplit; iIntros (Hll1_b) "Hll".
    - (* `ll' == 1`: `assign_lit(uip_lit, -1)`! *)
      assert (Hwf_tl_bt : List.Forall (fun q =>
        CdclModel.valid_lit_n kd_bt.(kd_core).(kc_max_var) q /\
        assign_of_core kd_bt.(kd_core) q = -1 /\
        vlevel_of_core kd_bt.(kd_core) (SatModel.lit_var q) <= bt_lvl)
        (z_slice lb_fin 1 (ll' - 1))).
      { rewrite Hmv_bt; eapply List.Forall_impl; [|exact Hwf_sl].
        intros q (H1 & _ & H3 & H4); refine (conj H1 (conj H3 H4)). }
      destruct (analyze_uip_assign_fuel_lt F_orig kd0 kd_bt uip_lit (-1) bt_lvl
                  (z_slice lb_fin 1 (ll' - 1))
                  Hinv0 Hinv_bt Hnu_bt Hmv_bt Hlvl_bt Hbt_b Hrrem_bt Hcnt_bt
                  (ltac:(rewrite Hmv_bt; exact Hv_u)) Hel_u Ha_u Hwf_tl_bt Hent_bt (or_introl eq_refl))
        as [Htsz_lt [Hinv_f [Hmv_f Hfuel_f]]].
      pose proof (kinv_core F_orig kd_bt Hinv_bt) as Hcwf_bt.
      unfold kernel_rawR.
      iDestruct "Hraw" as "(Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext)".
      iStep (wp_expr_mcall2_local_neg_const _ "uip_lit"%pstring fn_assign_lit m_assign_lit [] _
                this uip_p 1 1 uip_lit 1
                (coreR this 1 kd_bt.(kd_core))
                (this |-> structR kernel_cls 1$m **
                 coreR this 1 (core_assign_lit kd_bt.(kd_core) uip_lit (-1))))
        with "Hst Huip Hcore";
        [solve_local | solve_local | exact int_bound_1 | exact int_bound_m1 |
         exact m_assign_lit_in_tu | reflexivity | done | |].
      + intros pa1 pa2 Qm. iIntros "(Hst & Hpa1 & Hpa2 & Hcore & HQm)".
        iApply (wp_m_assign_lit this pa1 pa2 1 1 1 kd_bt.(kd_core) uip_lit (-1)
                  with "[$Hst $Hcore $Hpa1 $Hpa2 HQm]");
          [exact (cwf_vars_bnd _ _ Hcwf_bt) | exact (cwf_lvl_bnd _ _ Hcwf_bt) | exact Htsz_lt |
           exact (cwf_len_vals _ _ Hcwf_bt) | exact (cwf_len_vlevel _ _ Hcwf_bt) |
           exact (cwf_len_vtrail _ _ Hcwf_bt) | exact (cwf_len_vreason _ _ Hcwf_bt) |
           exact (cwf_len_vphase _ _ Hcwf_bt) | exact (cwf_len_trail _ _ Hcwf_bt) |
           rewrite Hmv_bt; exact Hv_u | exact int_bound_m1 |].
        iIntros (rp) "Hst Hcore Hpa1 Hpa2 Hrp".
        iApply ("HQm" with "Hpa1 Hpa2 [$Hst $Hcore] Hrp").
      + iIntros "[Hst Hcore] Huip".
        iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
        iApply ("HK" $! {| kd_core  := core_assign_lit kd_bt.(kd_core) uip_lit (-1);
                           kd_heur  := kd_bt.(kd_heur);
                           kd_db    := kd_bt.(kd_db);
                           kd_watch := kd_bt.(kd_watch);
                           kd_occ   := kd_bt.(kd_occ);
                           kd_ext   := kd_bt.(kd_ext) |}
                  with "[%] Hll Huip Hglue [Hst Hcore Hheur Hdb Hwatch Hocc Hext]");
          [refine (conj Hmv_f Hfuel_f) |
           unfold kernel_stateR, kernel_rawR; iFrame; iPureIntro; exact Hinv_f].
    - (* `ll' != 1` (`2 <= ll' <= N`): check arena room, optionally `compact_clauses(true)`,
         append learned clause if room suffices, and `assign_lit(uip_lit, ...)`! *)
      apply bool_decide_eq_false_1 in Hll1_b.
      assert (Hll_ge2 : 2 <= ll' <= N) by lia.
      pose proof (kinv_db    F_orig kd_bt Hinv_bt) as Hdb_bt.
      pose proof (kinv_watch F_orig kd_bt Hinv_bt) as Hw_bt.
      pose proof (dbwf_cnt_bnd  _ _ _ Hdb_bt) as Hnc_bt_b.
      pose proof (dbwf_ccap_bnd _ _ _ Hdb_bt) as Hcc_bt_b.
      pose proof (dbwf_lcnt_bnd _ _ _ Hdb_bt) as Hnl_bt_b.
      pose proof (dbwf_lcap_bnd _ _ _ Hdb_bt) as Hlc_bt_b.
      pose proof (wwf_cnt_bnd   _ _ _ Hw_bt)  as Hnw_bt_b.
      pose proof (wwf_cap_bnd   _ _ _ Hw_bt)  as Hwc_bt_b.
      set (need_c := kd_bt.(kd_db).(kdb_num_clauses) + 1).
      set (need_l := kd_bt.(kd_db).(kdb_num_lits) + ll').
      set (need_w := kd_bt.(kd_watch).(kw_num_watches) + 2).
      unfold kernel_rawR, dbR, watchR.
      iDestruct "Hraw" as "(Hst & Hcore & Hheur & (Hnc & Hcc & Hnl & Hlc & Hdb_rest) & (Hnw & Hwc & Hw_rest) & Hocc & Hext)".
      iStep (wp_decl_int_op_field_const tu _ "need_c"%pstring kernel_cls "num_clauses"%pstring Badd _ _
                this 1 1 kd_bt.(kd_db).(kdb_num_clauses) 1 need_c)
        with "Hnc Hst";
        [solve_local | unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
         unfold need_c, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
      iIntros (needc_p) "Hnc Hst Hneedc".
      iStep (wp_decl_int_op_field_var tu _ "need_l"%pstring kernel_cls "num_lits"%pstring "learnt_len"%pstring Badd _ _
                this ll_p 1 1 1 kd_bt.(kd_db).(kdb_num_lits) ll' need_l)
        with "Hnl Hst Hll";
        [discriminate | solve_local | solve_local |
         unfold int_bound, MAX_ARENA_CAP in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold need_l, int_bound, MAX_ARENA_CAP, MAX_KERNEL_VARS in *; lia | reflexivity |].
      iIntros (needl_p) "Hnl Hst Hll Hneedl".
      iStep (wp_decl_int_op_field_const tu _ "need_w"%pstring kernel_cls "num_watches"%pstring Badd _ _
                this 1 1 kd_bt.(kd_watch).(kw_num_watches) 2 need_w)
        with "Hnw Hst";
        [solve_local | unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_2 |
         unfold need_w, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
      iIntros (needw_p) "Hnw Hst Hneedw".
      iApply (wp_decl_bool_const tu); iIntros (ncmp_p) "Hncmp".
      iStep (wp_stmt_if_gt_set_bool _ "need_c"%pstring "clause_cap"%pstring "need_compact"%pstring _ _
                this needc_p ncmp_p 1 1 1 need_c kd_bt.(kd_db).(kdb_clause_cap) false true)
        with "Hneedc Hcc Hst Hncmp";
        [solve_local | solve_local | solve_local |
         unfold need_c, int_bound, MAX_ARENA_CAP in *; lia |
         unfold int_bound, MAX_ARENA_CAP in *; lia |].
      iIntros "Hneedc Hcc Hst Hncmp".
      set (nc1 := if bool_decide (need_c > kd_bt.(kd_db).(kdb_clause_cap)) then true else false).
      iStep (wp_stmt_if_gt_set_bool _ "need_l"%pstring "lits_cap"%pstring "need_compact"%pstring _ _
                this needl_p ncmp_p 1 1 1 need_l kd_bt.(kd_db).(kdb_lits_cap) nc1 true)
        with "Hneedl Hlc Hst Hncmp";
        [solve_local | solve_local | solve_local |
         unfold need_l, int_bound, MAX_ARENA_CAP, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_ARENA_CAP in *; lia |].
      iIntros "Hneedl Hlc Hst Hncmp".
      set (nc2 := if bool_decide (need_l > kd_bt.(kd_db).(kdb_lits_cap)) then true else nc1).
      iStep (wp_stmt_if_gt_set_bool _ "need_w"%pstring "watch_cap"%pstring "need_compact"%pstring _ _
                this needw_p ncmp_p 1 1 1 need_w kd_bt.(kd_watch).(kw_watch_cap) nc2 true)
        with "Hneedw Hwc Hst Hncmp";
        [solve_local | solve_local | solve_local |
         unfold need_w, int_bound, MAX_ARENA_CAP in *; lia |
         unfold int_bound, MAX_ARENA_CAP in *; lia |].
      iIntros "Hneedw Hwc Hst Hncmp".
      set (nc3 := if bool_decide (need_w > kd_bt.(kd_watch).(kw_watch_cap)) then true else nc2).
      (* Join continuation right after `if (need_compact) compact_clauses(true);`: *)
      match goal with
      | |- _ (wp_block _ ?ρ_nc (Sif _ _ _ _ _ :: ?ss_post_cmp) ?K_nc) =>
        assert (Hafter_cmp : forall kd_post : KernelData,
          KernelInv F_orig kd_post ->
          kd_post.(kd_core).(kc_unsat) = false ->
          kd_post.(kd_core).(kc_max_var) = N ->
          kd_post.(kd_core).(kc_level) = bt_lvl ->
          kd_post.(kd_heur) = kd_bt.(kd_heur) ->
          F_irred_of kd_post = F_irred_of kd_bt ->
          (forall l : Z, assign_of_core kd_post.(kd_core) l = assign_of_core kd_bt.(kd_core) l) ->
          (forall v : Z, elim_of_core kd_post.(kd_core) v = elim_of_core kd_bt.(kd_core) v) ->
          (forall v : Z, vlevel_of_core kd_post.(kd_core) v = vlevel_of_core kd_bt.(kd_core) v) ->
          (forall d : nat, (d <= Z.to_nat bt_lvl)%nat ->
             level_counts_of kd_post.(kd_core) d = level_counts_of kd0.(kd_core) d) ->
          ncmp_p  |-> primR Tbool 1$m (Vbool nc3) **
          needw_p |-> primR Tint 1$m (Vint need_w) **
          needl_p |-> primR Tint 1$m (Vint need_l) **
          needc_p |-> primR Tint 1$m (Vint need_c) **
          ll_p    |-> primR Tint 1$m (Vint ll') **
          uip_p   |-> primR Tint 1$m (Vint uip_lit) **
          glue_p  |-> primR Tint 1$m (Vint glue_fin) **
          kernel_rawR this 1 kd_post **
          (Forall kd_final : KernelData,
             [| kd_final.(kd_core).(kc_max_var) = N /\
                (kd_final.(kd_core).(kc_unsat) = true \/
                 (kd_final.(kd_core).(kc_unsat) = false /\
                  (kernel_solver_fuel kd_final < kernel_solver_fuel kd0)%nat)) |] -*
             ll_p   |-> primR Tint 1$m (Vint ll') -*
             uip_p  |-> primR Tint 1$m (Vint uip_lit) -*
             glue_p |-> primR Tint 1$m (Vint glue_fin) -*
             kernel_stateR this 1 F_orig kd_final -*
             K Normal)
          |-- wp_block tu ρ_nc ss_post_cmp K_nc)
      end.
      { intros kd_post Hinv_p Hnu_p Hmv_p Hlvl_p Hheur_p HF_p Hass_p Hel_p Hvl_p Hcnt_p.
        pose proof (kinv_core  F_orig kd_post Hinv_p) as Hcwf_p.
        pose proof (kinv_db    F_orig kd_post Hinv_p) as Hdb_p.
        pose proof (kinv_watch F_orig kd_post Hinv_p) as Hw_p.
        pose proof (dbwf_cnt_bnd  _ _ _ Hdb_p) as Hnc_p_b.
        pose proof (dbwf_ccap_bnd _ _ _ Hdb_p) as Hcc_p_b.
        pose proof (dbwf_lcnt_bnd _ _ _ Hdb_p) as Hnl_p_b.
        pose proof (dbwf_lcap_bnd _ _ _ Hdb_p) as Hlc_p_b.
        pose proof (wwf_cnt_bnd   _ _ _ Hw_p)  as Hnw_p_b.
        pose proof (wwf_cap_bnd   _ _ _ Hw_p)  as Hwc_p_b.
        assert (Hrrem_p : kd_post.(kd_heur).(kh_restarts_rem) = kd0.(kd_heur).(kh_restarts_rem))
          by (rewrite Hheur_p; exact Hrrem_bt).
        assert (Hlb_p : kd_post.(kd_heur).(l_learnt) = lb_fin)
          by (rewrite Hheur_p; exact Hlb_bt).
        assert (Hel_u_p : elim_of_core kd_post.(kd_core) (SatModel.lit_var uip_lit) = false)
          by (rewrite Hel_p; exact Hel_u).
        assert (Ha_u_p : assign_of_core kd_post.(kd_core) uip_lit = 0)
          by (rewrite Hass_p; exact Ha_u).
        assert (Hwf_sl_p : List.Forall (fun q =>
          CdclModel.valid_lit_n kd_post.(kd_core).(kc_max_var) q /\
          elim_of_core kd_post.(kd_core) (SatModel.lit_var q) = false /\
          assign_of_core kd_post.(kd_core) q = -1 /\
          vlevel_of_core kd_post.(kd_core) (SatModel.lit_var q) <= kd_post.(kd_core).(kc_level))
          (z_slice lb_fin 1 (ll' - 1))).
        { rewrite Hmv_p Hlvl_p; eapply List.Forall_impl; [|exact Hwf_sl].
          intros q (H1 & H2 & H3 & H4); rewrite Hel_p Hass_p Hvl_p.
          refine (conj H1 (conj H2 (conj H3 H4))). }
        assert (Hent_p : SatModel.entails (F_irred_of kd_post) (uip_lit :: z_slice lb_fin 1 (ll' - 1)))
          by (rewrite HF_p; exact Hent_bt).
        set (fit_c := kd_post.(kd_db).(kdb_num_clauses) + 1).
        set (fit_l := kd_post.(kd_db).(kdb_num_lits) + ll').
        set (fit_w := kd_post.(kd_watch).(kw_num_watches) + 2).
        iIntros "(Hncmp & Hneedw & Hneedl & Hneedc & Hll & Huip & Hglue & Hraw & HK)".
        unfold kernel_rawR, dbR, watchR.
        iDestruct "Hraw" as "(Hst & Hcore & Hheur & (Hnc & Hcc & Hnl & Hlc & Hdb_rest) & (Hnw & Hwc & Hw_rest) & Hocc & Hext)".
        iStep (wp_decl_int_op_field_const tu _ "fit_c"%pstring kernel_cls "num_clauses"%pstring Badd _ _
                  this 1 1 kd_post.(kd_db).(kdb_num_clauses) 1 fit_c)
          with "Hnc Hst";
          [solve_local | unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
           unfold fit_c, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
        iIntros (fitc_p) "Hnc Hst Hfitc".
        iStep (wp_decl_int_op_field_var tu _ "fit_l"%pstring kernel_cls "num_lits"%pstring "learnt_len"%pstring Badd _ _
                  this ll_p 1 1 1 kd_post.(kd_db).(kdb_num_lits) ll' fit_l)
          with "Hnl Hst Hll";
          [discriminate | solve_local | solve_local |
           unfold int_bound, MAX_ARENA_CAP in *; lia |
           unfold int_bound, MAX_KERNEL_VARS in *; lia |
           unfold fit_l, int_bound, MAX_ARENA_CAP, MAX_KERNEL_VARS in *; lia | reflexivity |].
        iIntros (fitl_p) "Hnl Hst Hll Hfitl".
        iStep (wp_decl_int_op_field_const tu _ "fit_w"%pstring kernel_cls "num_watches"%pstring Badd _ _
                  this 1 1 kd_post.(kd_watch).(kw_num_watches) 2 fit_w)
          with "Hnw Hst";
          [solve_local | unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_2 |
           unfold fit_w, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
        iIntros (fitw_p) "Hnw Hst Hfitw".
        iApply (wp_decl_bool_const tu); iIntros (capp_p) "Hcapp".
        iStep (wp_stmt_if_gt_set_bool _ "fit_c"%pstring "clause_cap"%pstring "can_append"%pstring _ _
                  this fitc_p capp_p 1 1 1 fit_c kd_post.(kd_db).(kdb_clause_cap) true false)
          with "Hfitc Hcc Hst Hcapp";
          [solve_local | solve_local | solve_local |
           unfold fit_c, int_bound, MAX_ARENA_CAP in *; lia |
           unfold int_bound, MAX_ARENA_CAP in *; lia |].
        iIntros "Hfitc Hcc Hst Hcapp".
        set (ca1 := if bool_decide (fit_c > kd_post.(kd_db).(kdb_clause_cap)) then false else true).
        iStep (wp_stmt_if_gt_set_bool _ "fit_l"%pstring "lits_cap"%pstring "can_append"%pstring _ _
                  this fitl_p capp_p 1 1 1 fit_l kd_post.(kd_db).(kdb_lits_cap) ca1 false)
          with "Hfitl Hlc Hst Hcapp";
          [solve_local | solve_local | solve_local |
           unfold fit_l, int_bound, MAX_ARENA_CAP, MAX_KERNEL_VARS in *; lia |
           unfold int_bound, MAX_ARENA_CAP in *; lia |].
        iIntros "Hfitl Hlc Hst Hcapp".
        set (ca2 := if bool_decide (fit_l > kd_post.(kd_db).(kdb_lits_cap)) then false else ca1).
        iStep (wp_stmt_if_gt_set_bool _ "fit_w"%pstring "watch_cap"%pstring "can_append"%pstring _ _
                  this fitw_p capp_p 1 1 1 fit_w kd_post.(kd_watch).(kw_watch_cap) ca2 false)
          with "Hfitw Hwc Hst Hcapp";
          [solve_local | solve_local | solve_local |
           unfold fit_w, int_bound, MAX_ARENA_CAP in *; lia |
           unfold int_bound, MAX_ARENA_CAP in *; lia |].
        iIntros "Hfitw Hwc Hst Hcapp".
        set (ca3 := if bool_decide (fit_w > kd_post.(kd_watch).(kw_watch_cap)) then false else ca2).
        iStep (wp_block_if_seq_r tu _ _ _ _ _ _ ca3
                  (capp_p |-> primR Tbool 1$m (Vbool ca3)))
          with "Hcapp";
          [intros ?; apply wp_op_local_bool_only; solve_local |].
        iSplit; iIntros (Hca3) "Hcapp".
        - (* `can_append = true`: `append_learnt_buf(ll', 1, glue_fin)` then `assign_lit(uip_lit, new_cid)`! *)
          assert (Hfit_ok :
            kd_post.(kd_db).(kdb_num_clauses) < kd_post.(kd_db).(kdb_clause_cap) /\
            kd_post.(kd_db).(kdb_num_lits) + ll' <= kd_post.(kd_db).(kdb_lits_cap)).
          { unfold ca3, ca2, ca1, fit_c, fit_l, fit_w in Hca3.
            destruct (bool_decide_reflect (kd_post.(kd_watch).(kw_num_watches) + 2 > kd_post.(kd_watch).(kw_watch_cap))); [discriminate|].
            destruct (bool_decide_reflect (kd_post.(kd_db).(kdb_num_lits) + ll' > kd_post.(kd_db).(kdb_lits_cap))); [discriminate|].
            destruct (bool_decide_reflect (kd_post.(kd_db).(kdb_num_clauses) + 1 > kd_post.(kd_db).(kdb_clause_cap))); [discriminate|].
            lia. }
          assert (Hvalid_take :
            List.Forall (fun l => CdclModel.valid_lit_n kd_post.(kd_core).(kc_max_var) l /\
                                  elim_of_core kd_post.(kd_core) (SatModel.lit_var l) = false)
                        (take (Z.to_nat ll') lb_fin)).
          { rewrite (take_learnt_buf_cons lb_fin ll' ltac:(lia)) Hlb0.
            constructor; [rewrite Hmv_p; refine (conj Hv_u Hel_u_p)|].
            eapply List.Forall_impl; [|exact Hwf_sl_p].
            intros q (H1 & H2 & _); refine (conj H1 H2). }
          unfold heurR.
          iDestruct "Hheur" as "(Hcf & Hridx & Hnres & Hnred & Hninp & Hrrem & Hbump & Hstmp & Hps & Hpa & Hpls & Hplr & Hlvs & Hla & Hlls & Hllb)".
          iEval (rewrite Hlb_p) in "Hllb".
          set (new_cid := kd_post.(kd_db).(kdb_num_clauses)).
          iStep (wp_decl_mcall3_local_const_local _ "new_cid"%pstring "learnt_len"%pstring "glue"%pstring
                    fn_append_learnt_buf m_append_learnt_buf _ _
                    this ll_p glue_p 1 1 1 ll' 1 glue_fin new_cid
                    (this ,, _field (Field kernel_cls (field_name.Id "learnt_buf")) |-> primR (Tptr Tint) 1$m (Vptr kd_post.(kd_heur).(p_learnt)) **
                     int_arrR 1 kd_post.(kd_heur).(p_learnt) lb_fin **
                     dbR this 1 kd_post.(kd_db) **
                     watchR this 1 kd_post.(kd_watch))
                    (Exists (db_app : DbData) (w_app : WatchData),
                       [| DbWF kd_post.(kd_core).(kc_max_var) (elim_of_core kd_post.(kd_core)) db_app /\
                          WatchWF kd_post.(kd_core).(kc_max_var) db_app.(kdb_num_clauses) w_app /\
                          db_app.(kdb_num_clauses) = new_cid + 1 /\
                          db_app.(kdb_clause_cap)  = kd_post.(kd_db).(kdb_clause_cap) /\
                          db_app.(kdb_lits_cap)    = kd_post.(kd_db).(kdb_lits_cap) /\
                          clause_of_db db_app new_cid = take (Z.to_nat ll') lb_fin /\
                          z_nth db_app.(l_cl_garb) new_cid 1 = 0 /\
                          (forall j : Z, 0 <= j < new_cid ->
                             z_nth db_app.(l_cl_garb) j 1 = z_nth kd_post.(kd_db).(l_cl_garb) j 1 /\
                             (z_nth kd_post.(kd_db).(l_cl_garb) j 1 = 0 ->
                                clause_of_db db_app j = clause_of_db kd_post.(kd_db) j)) /\
                          active_irred_clauses db_app = active_irred_clauses kd_post.(kd_db) |] **
                       this |-> structR kernel_cls 1$m **
                       this ,, _field (Field kernel_cls (field_name.Id "learnt_buf")) |-> primR (Tptr Tint) 1$m (Vptr kd_post.(kd_heur).(p_learnt)) **
                       int_arrR 1 kd_post.(kd_heur).(p_learnt) lb_fin **
                       dbR this 1 db_app **
                       watchR this 1 w_app))
            with "Hst Hll Hglue Hplr Hllb Hnc Hcc Hnl Hlc Hdb_rest Hnw Hwc Hw_rest";
            [discriminate | discriminate | solve_local | solve_local | solve_local |
             exact int_bound_1 | exact m_append_learnt_buf_in_tu | reflexivity | done | |].
          + intros pa1 pa2 pa3 Qm.
            iIntros "(Hst & Hpa1 & Hpa2 & Hpa3 & (Hplr & Hllb & Hdb & Hwatch) & HQm)".
            iApply (wp_m_append_learnt_buf this pa1 pa2 pa3 kd_post.(kd_heur).(p_learnt)
                      1 1 1 1 1 1
                      kd_post.(kd_core).(kc_max_var) ll' 1 glue_fin
                      (elim_of_core kd_post.(kd_core)) lb_fin kd_post.(kd_db) kd_post.(kd_watch)
                      with "[$Hst $Hplr $Hllb $Hdb $Hwatch $Hpa1 $Hpa2 $Hpa3 HQm]");
              [rewrite Hmv_p; exact HN_b | exact Hdb_p | exact Hw_p |
               rewrite Hmv_p; exact Hllb | exact Hib_lb |
               exact (proj1 Hfit_ok) | exact (proj2 Hfit_ok) |
               rewrite Hmv_p; lia | exact int_bound_1 |
               unfold int_bound, MAX_KERNEL_VARS in *; lia | exact Hvalid_take |].
            iIntros (rp db_app w_app Happ) "Hst Hplr Hllb Hdb Hwatch Hpa1 Hpa2 Hpa3 Hrp".
            iApply ("HQm" with "Hpa1 Hpa2 Hpa3 [Hst Hplr Hllb Hdb Hwatch] Hrp").
            iExists db_app, w_app; iFrame.
            iPureIntro.
            cbv zeta in Happ.
            destruct Happ as (Ha1 & Ha2 & Ha3 & Ha4 & _ & Ha6 & Ha7 & Ha8 & _ & Ha10 & Ha11 & _).
            refine (conj Ha1 (conj Ha2 (conj Ha3 (conj Ha4 (conj Ha6 (conj Ha7 (conj Ha8 (conj _ (Ha11 ltac:(lia)))))))))).
            intros j Hj; destruct (Ha10 j Hj) as (Hg_j & _ & Hcl_j); refine (conj Hg_j Hcl_j).
          + iIntros (ncid_p).
            iDestruct 1 as (db_app w_app [Hdb_a [Hw_a [Hnc_a [Hcc_a [Hlc_a [Hcl_a [Hg_a [Hold_a Hirr_a]]]]]]]])
              "(Hst & Hplr & Hllb & Hdb & Hwatch)".
            iIntros "Hll Hglue Hncid".
            destruct (analyze_append_learnt_props F_orig kd_post uip_lit ll' lb_fin db_app w_app
                        Hinv_p Hnu_p
                        (ltac:(pose proof Hll_ge2 as H_1; rewrite -Hmv_p in H_1; exact H_1))
                        (ltac:(pose proof Hllb as H_2; rewrite -Hmv_p in H_2; exact H_2))
                        Hlb0
                        (ltac:(pose proof Hv_u as H_3; rewrite -Hmv_p in H_3; exact H_3))
                        Hel_u_p Ha_u_p Hwf_sl_p Hent_p
                        Hdb_a Hw_a Hnc_a Hcc_a Hlc_a Hcl_a Hg_a Hold_a Hirr_a)
              as [Hinv_app [HF_app [Hib_ncid Hrc_app]]].
            set (kd_app := {| kd_core  := kd_post.(kd_core);
                              kd_heur  := kd_post.(kd_heur);
                              kd_db    := db_app;
                              kd_watch := w_app;
                              kd_occ   := kd_post.(kd_occ);
                              kd_ext   := kd_post.(kd_ext) |}) in *.
            assert (Hwf_tl_app : List.Forall (fun q =>
              CdclModel.valid_lit_n kd_app.(kd_core).(kc_max_var) q /\
              assign_of_core kd_app.(kd_core) q = -1 /\
              vlevel_of_core kd_app.(kd_core) (SatModel.lit_var q) <= bt_lvl)
              (z_slice lb_fin 1 (ll' - 1))).
            { simpl; rewrite -Hlvl_p; eapply List.Forall_impl; [|exact Hwf_sl_p].
              intros q (H1 & _ & H3 & H4); refine (conj H1 (conj H3 H4)). }
            destruct (analyze_uip_assign_fuel_lt F_orig kd0 kd_app uip_lit new_cid bt_lvl
                        (z_slice lb_fin 1 (ll' - 1))
                        Hinv0 Hinv_app Hnu_p Hmv_p Hlvl_p Hbt_b Hrrem_p Hcnt_p
                        (ltac:(simpl; rewrite Hmv_p; exact Hv_u)) Hel_u_p Ha_u_p Hwf_tl_app
                        (ltac:(rewrite HF_app; exact Hent_p)) (or_intror Hrc_app))
              as [Htsz_lt [Hinv_f [Hmv_f Hfuel_f]]].
            iStep (wp_expr_mcall2_locals _ "uip_lit"%pstring "new_cid"%pstring fn_assign_lit m_assign_lit [] _
                      this uip_p ncid_p 1 1 1 uip_lit new_cid
                      (coreR this 1 kd_post.(kd_core))
                      (this |-> structR kernel_cls 1$m **
                       coreR this 1 (core_assign_lit kd_post.(kd_core) uip_lit new_cid)))
              with "Hst Huip Hncid Hcore";
              [solve_local | solve_local | solve_local | exact m_assign_lit_in_tu | reflexivity | done | |].
            * intros pa1 pa2 Qm. iIntros "(Hst & Hpa1 & Hpa2 & Hcore & HQm)".
              iApply (wp_m_assign_lit this pa1 pa2 1 1 1 kd_post.(kd_core) uip_lit new_cid
                        with "[$Hst $Hcore $Hpa1 $Hpa2 HQm]");
                [exact (cwf_vars_bnd _ _ Hcwf_p) | exact (cwf_lvl_bnd _ _ Hcwf_p) | exact Htsz_lt |
                 exact (cwf_len_vals _ _ Hcwf_p) | exact (cwf_len_vlevel _ _ Hcwf_p) |
                 exact (cwf_len_vtrail _ _ Hcwf_p) | exact (cwf_len_vreason _ _ Hcwf_p) |
                 exact (cwf_len_vphase _ _ Hcwf_p) | exact (cwf_len_trail _ _ Hcwf_p) |
                 rewrite Hmv_p; exact Hv_u | exact Hib_ncid |].
              iIntros (rp) "Hst Hcore Hpa1 Hpa2 Hrp".
              iApply ("HQm" with "Hpa1 Hpa2 [$Hst $Hcore] Hrp").
            * iIntros "[Hst Hcore] Huip Hncid".
              iEval (rewrite -Hlb_p) in "Hllb".
              iApply wp_block_nil.
              iApply (Kdel_int_elim ncid_p new_cid); [done|]. iFrame "Hncid".
              iApply Kseq_elim_normal. iApply wp_block_nil.
              iApply (Kdel_bool_elim capp_p ca3); [done|]. iFrame "Hcapp".
              iApply (Kdel_int_elim fitw_p fit_w); [done|]. iFrame "Hfitw".
              iApply (Kdel_int_elim fitl_p fit_l); [done|]. iFrame "Hfitl".
              iApply (Kdel_int_elim fitc_p fit_c); [done|]. iFrame "Hfitc".
              iApply (Kdel_bool_elim ncmp_p nc3); [done|]. iFrame "Hncmp".
              iApply (Kdel_int_elim needw_p need_w); [done|]. iFrame "Hneedw".
              iApply (Kdel_int_elim needl_p need_l); [done|]. iFrame "Hneedl".
              iApply (Kdel_int_elim needc_p need_c); [done|]. iFrame "Hneedc".
              iApply Kseq_elim_normal. iApply wp_block_nil.
              iApply ("HK" $! {| kd_core  := core_assign_lit kd_post.(kd_core) uip_lit new_cid;
                                 kd_heur  := kd_post.(kd_heur);
                                 kd_db    := db_app;
                                 kd_watch := w_app;
                                 kd_occ   := kd_post.(kd_occ);
                                 kd_ext   := kd_post.(kd_ext) |}
                        with "[%] Hll Huip Hglue [Hst Hcore Hcf Hridx Hnres Hnred Hninp Hrrem Hbump Hstmp Hps Hpa Hpls Hplr Hlvs Hla Hlls Hllb Hdb Hwatch Hocc Hext]");
                [refine (conj Hmv_f Hfuel_f) |
                 unfold kernel_stateR, kernel_rawR, heurR; iFrame; iPureIntro; exact Hinv_f].
        - (* `can_append = false`: fallback `assign_lit(uip_lit, -1)`! *)
          assert (Hwf_tl_p : List.Forall (fun q =>
            CdclModel.valid_lit_n kd_post.(kd_core).(kc_max_var) q /\
            assign_of_core kd_post.(kd_core) q = -1 /\
            vlevel_of_core kd_post.(kd_core) (SatModel.lit_var q) <= bt_lvl)
            (z_slice lb_fin 1 (ll' - 1))).
          { rewrite -Hlvl_p; eapply List.Forall_impl; [|exact Hwf_sl_p].
            intros q (H1 & _ & H3 & H4); refine (conj H1 (conj H3 H4)). }
          destruct (analyze_uip_assign_fuel_lt F_orig kd0 kd_post uip_lit (-1) bt_lvl
                      (z_slice lb_fin 1 (ll' - 1))
                      Hinv0 Hinv_p Hnu_p Hmv_p Hlvl_p Hbt_b Hrrem_p Hcnt_p
                      (ltac:(rewrite Hmv_p; exact Hv_u)) Hel_u_p Ha_u_p Hwf_tl_p Hent_p (or_introl eq_refl))
            as [Htsz_lt [Hinv_f [Hmv_f Hfuel_f]]].
          iStep (wp_expr_mcall2_local_neg_const _ "uip_lit"%pstring fn_assign_lit m_assign_lit [] _
                    this uip_p 1 1 uip_lit 1
                    (coreR this 1 kd_post.(kd_core))
                    (this |-> structR kernel_cls 1$m **
                     coreR this 1 (core_assign_lit kd_post.(kd_core) uip_lit (-1))))
            with "Hst Huip Hcore";
            [solve_local | solve_local | exact int_bound_1 | exact int_bound_m1 |
             exact m_assign_lit_in_tu | reflexivity | done | |].
          + intros pa1 pa2 Qm. iIntros "(Hst & Hpa1 & Hpa2 & Hcore & HQm)".
            iApply (wp_m_assign_lit this pa1 pa2 1 1 1 kd_post.(kd_core) uip_lit (-1)
                      with "[$Hst $Hcore $Hpa1 $Hpa2 HQm]");
              [exact (cwf_vars_bnd _ _ Hcwf_p) | exact (cwf_lvl_bnd _ _ Hcwf_p) | exact Htsz_lt |
               exact (cwf_len_vals _ _ Hcwf_p) | exact (cwf_len_vlevel _ _ Hcwf_p) |
               exact (cwf_len_vtrail _ _ Hcwf_p) | exact (cwf_len_vreason _ _ Hcwf_p) |
               exact (cwf_len_vphase _ _ Hcwf_p) | exact (cwf_len_trail _ _ Hcwf_p) |
               rewrite Hmv_p; exact Hv_u | exact int_bound_m1 |].
            iIntros (rp) "Hst Hcore Hpa1 Hpa2 Hrp".
            iApply ("HQm" with "Hpa1 Hpa2 [$Hst $Hcore] Hrp").
          + iIntros "[Hst Hcore] Huip".
            iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
            iApply (Kdel_bool_elim capp_p ca3); [done|]. iFrame "Hcapp".
            iApply (Kdel_int_elim fitw_p fit_w); [done|]. iFrame "Hfitw".
            iApply (Kdel_int_elim fitl_p fit_l); [done|]. iFrame "Hfitl".
            iApply (Kdel_int_elim fitc_p fit_c); [done|]. iFrame "Hfitc".
            iApply (Kdel_bool_elim ncmp_p nc3); [done|]. iFrame "Hncmp".
            iApply (Kdel_int_elim needw_p need_w); [done|]. iFrame "Hneedw".
            iApply (Kdel_int_elim needl_p need_l); [done|]. iFrame "Hneedl".
            iApply (Kdel_int_elim needc_p need_c); [done|]. iFrame "Hneedc".
            iApply Kseq_elim_normal. iApply wp_block_nil.
            iApply ("HK" $! {| kd_core  := core_assign_lit kd_post.(kd_core) uip_lit (-1);
                               kd_heur  := kd_post.(kd_heur);
                               kd_db    := kd_post.(kd_db);
                               kd_watch := kd_post.(kd_watch);
                               kd_occ   := kd_post.(kd_occ);
                               kd_ext   := kd_post.(kd_ext) |}
                      with "[%] Hll Huip Hglue [Hst Hcore Hheur Hnc Hcc Hnl Hlc Hdb_rest Hnw Hwc Hw_rest Hocc Hext]");
              [refine (conj Hmv_f Hfuel_f) |
               unfold kernel_stateR, kernel_rawR, dbR, watchR; iFrame; iPureIntro; exact Hinv_f]. }
      (* Step `if (need_compact) compact_clauses(true);` into `Hafter_cmp`: *)
      iStep (wp_block_if_then_r tu _ _ _ _ _ nc3
                (ncmp_p |-> primR Tbool 1$m (Vbool nc3)))
        with "Hncmp";
        [intros ?; apply wp_op_local_bool_only; solve_local |].
      iSplit; iIntros (Hnc3) "Hncmp".
      + iStep (wp_expr_mcall1_bool_const _ fn_compact_clauses m_compact_clauses [] _
                  this 1 true
                  (coreR this 1 kd_bt.(kd_core) ** heurR this 1 kd_bt.(kd_heur) **
                   dbR this 1 kd_bt.(kd_db) ** watchR this 1 kd_bt.(kd_watch) **
                   occR this 1 kd_bt.(kd_occ) ** extR this 1 kd_bt.(kd_ext))
                  (Exists kd_cmp : KernelData,
                     [| kd_cmp.(kd_core).(kc_max_var)   = kd_bt.(kd_core).(kc_max_var) /\
                        kd_cmp.(kd_core).(kc_unsat)     = kd_bt.(kd_core).(kc_unsat) /\
                        kd_cmp.(kd_core).(kc_level)     = kd_bt.(kd_core).(kc_level) /\
                        kd_cmp.(kd_core).(kc_trail_sz)  = kd_bt.(kd_core).(kc_trail_sz) /\
                        (forall l : Z, assign_of_core kd_cmp.(kd_core) l = assign_of_core kd_bt.(kd_core) l) /\
                        (forall v : Z, elim_of_core kd_cmp.(kd_core) v = elim_of_core kd_bt.(kd_core) v) /\
                        (forall v : Z, vlevel_of_core kd_cmp.(kd_core) v = vlevel_of_core kd_bt.(kd_core) v) /\
                        kd_cmp.(kd_heur) = kd_bt.(kd_heur) /\
                        F_irred_of kd_cmp = F_irred_of kd_bt /\
                        kd_cmp.(kd_core).(l_trail) = kd_bt.(kd_core).(l_trail) |] **
                     kernel_stateR this 1 F_orig kd_cmp))
          with "Hst Hcore Hheur Hnc Hcc Hnl Hlc Hdb_rest Hnw Hwc Hw_rest Hocc Hext";
          [solve_local | exact m_compact_clauses_in_tu | reflexivity | done | |].
        * intros pa1 Qm. iIntros "(Hst & Hpa1 & (Hcore & Hheur & Hdb & Hwatch & Hocc & Hext) & HQm)".
          iApply (wp_m_compact_clauses this pa1 1 F_orig kd_bt true
                    with "[Hst Hcore Hheur Hdb Hwatch Hocc Hext $Hpa1 HQm]").
          -- iSplitL "Hst Hcore Hheur Hdb Hwatch Hocc Hext";
               [unfold kernel_stateR, kernel_rawR; iFrame; iPureIntro; exact Hinv_bt |].
             iIntros (rp kd_cmp Hcmp) "Hks Hpa1 Hrp".
             iApply ("HQm" with "Hpa1 [Hks] Hrp").
             iExists kd_cmp; iFrame "Hks"; iPureIntro.
             destruct Hcmp as (Hc1 & Hc2 & Hc3 & Hc4 & _ & _ & Hc7 & Hc8 & Hc9 & Hc10 & _ & _ & Hc13 & _ & _ & Hc16 & _).
             refine (conj Hc1 (conj Hc2 (conj Hc3 (conj Hc4 (conj Hc7 (conj Hc8 (conj Hc9 (conj Hc10 (conj Hc13 Hc16))))))))).
        * iDestruct 1 as (kd_cmp [Hcmv [Hcu [Hclv [Hctsz [Hcass [Hcel [Hcvl [Hch [HcF Hctr]]]]]]]]])
            "[Hraw_cmp %Hinv_cmp]".
          iApply wp_block_nil. iApply Kseq_elim_normal.
          iApply (Hafter_cmp kd_cmp Hinv_cmp
                    (ltac:(congruence)) (ltac:(congruence)) (ltac:(congruence))
                    Hch HcF Hcass Hcel Hcvl).
          -- intros d Hd.
             rewrite (level_counts_of_ext kd_cmp.(kd_core) kd_bt.(kd_core) d Hctsz Hctr Hcvl).
             exact (Hcnt_bt d Hd).
          -- iFrame.
      + iApply (Hafter_cmp kd_bt Hinv_bt Hnu_bt Hmv_bt Hlvl_bt eq_refl eq_refl
                  (fun _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl) Hcnt_bt).
        unfold kernel_rawR, dbR, watchR; iFrame.
  Qed.

  (* ======================================================================== *)
  (** **** Main Theorem: `CdclKernel::analyze(int)` (`wp_m_analyze`)          *)
  (* ======================================================================== *)

  Theorem wp_m_analyze (this confl_p : ptr) (qc : Qp)
      (F_orig : SatModel.cnf) (kd0 : KernelData) (confl_cid : Z)
      (Q : ptr -> epred) :
    kd0.(kd_core).(kc_unsat) = false ->
    0 <= confl_cid < kd0.(kd_db).(kdb_num_clauses) ->
    z_nth kd0.(kd_db).(l_cl_garb) confl_cid 1 = 0 ->
    List.Forall (fun l => assign_of_core kd0.(kd_core) l = -1)
                (clause_of_db kd0.(kd_db) confl_cid) ->
    kernel_stateR this 1 F_orig kd0 **
    confl_p |-> primR Tint qc$m (Vint confl_cid) **
    (Forall (rp : ptr) (kd' : KernelData),
       [| kd'.(kd_core).(kc_max_var) = kd0.(kd_core).(kc_max_var) /\
          (kd'.(kd_core).(kc_unsat) = true \/
           (kd'.(kd_core).(kc_unsat) = false /\
            (kernel_solver_fuel kd' < kernel_solver_fuel kd0)%nat)) |] -*
       kernel_stateR this 1 F_orig kd' -*
       confl_p |-> primR Tint qc$m (Vint confl_cid) -*
       rp |-> primR Tvoid 1$m Vvoid -*
       Q rp)
    |-- wp_method tu m_analyze [this; confl_p] Q.
  Proof.
    intros Hnu0 Hcid0 Hg0 Hall_f0.
    set (c0    := kd0.(kd_core)) in *.
    set (h0    := kd0.(kd_heur)) in *.
    set (db0   := kd0.(kd_db)) in *.
    set (N     := c0.(kc_max_var)) in *.
    set (coff0 := z_nth db0.(l_cl_off) confl_cid 0).
    set (clen0 := z_nth db0.(l_cl_len) confl_cid 0).
    apply (wp_method_block1 tu kernel_cls QM Tvoid "confl_cid"%pstring (AKInt confl_cid)
             _ this confl_p); [reflexivity|].
    unfold kernel_stateR, kernel_rawR.
    iIntros "(_ & [(Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext) %Hinv0] & Hconfl & HQ)".
    pose proof (kinv_core F_orig kd0 Hinv0) as Hcwf0; fold c0 db0 in Hcwf0.
    pose proof (kinv_heur F_orig kd0 Hinv0) as Hhwf0; fold c0 h0 N in Hhwf0.
    pose proof (kinv_db   F_orig kd0 Hinv0) as Hdb0;  fold c0 db0 N in Hdb0.
    pose proof (cwf_vars_bnd _ _ Hcwf0) as HN_b; fold N in HN_b.
    pose proof (cwf_lvl_bnd  _ _ Hcwf0) as Hlvl0_b; fold N in Hlvl0_b.
    pose proof (dbwf_len_off _ _ _ Hdb0) as Hlen_off0.
    pose proof (dbwf_len_len _ _ _ Hdb0) as Hlen_len0.
    pose proof (dbwf_cnt_bnd _ _ _ Hdb0) as Hnc0_b.
    destruct (dbwf_active _ _ _ Hdb0 confl_cid Hcid0 Hg0)
      as [Hoff0_b [Hclen0_b _]]; fold coff0 clen0 in Hoff0_b, Hclen0_b.
    assert (Hlk_coff0 : db0.(l_cl_off) !! Z.to_nat confl_cid = Some coff0)
      by (unfold coff0; apply lookup_lt_z_nth; lia).
    assert (Hlk_clen0 : db0.(l_cl_len) !! Z.to_nat confl_cid = Some clen0)
      by (unfold clen0; apply lookup_lt_z_nth; lia).
    (* Phase 1: `int coff0 = cl_off[confl_cid]; int clen0 = cl_len[confl_cid]; int max_lvl = 0; int k0 = 0;` *)
    unfold dbR, int_arrR.
    iDestruct "Hdb" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
    iStep (wp_decl_int_arr tu _ "coff0"%pstring kernel_cls "cl_off"%pstring "confl_cid"%pstring false)
      with "Hpoff Hloff Hconfl Hst";
      [discriminate | solve_local | solve_local | lia | exact Hlk_coff0 |].
    iIntros (coff0_p) "Hpoff Hloff Hconfl Hst Hcoff0".
    iStep (wp_decl_int_arr tu _ "clen0"%pstring kernel_cls "cl_len"%pstring "confl_cid"%pstring false)
      with "Hplen Hllen Hconfl Hst";
      [discriminate | solve_local | solve_local | lia | exact Hlk_clen0 |].
    iIntros (clen0_p) "Hplen Hllen Hconfl Hst Hclen0".
    iApply (wp_decl_int_const tu); [exact int_bound_0|]. iIntros (ml_p) "Hml".
    iApply (wp_decl_int_const tu); [exact int_bound_0|]. iIntros (k0_p) "Hk0".
    iAssert (dbR this 1 db0)
      with "[Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits]"
      as "Hdb"; [unfold dbR, int_arrR; iFrame|].
    iStep (wp_analyze_max_lvl _ _ _ this coff0_p clen0_p ml_p k0_p F_orig kd0 confl_cid coff0 clen0)
      with "Hcoff0 Hclen0 Hml Hk0 Hst Hcore Hdb";
      [solve_local | solve_local | solve_local | solve_local | solve_local |
       exact Hinv0 | exact Hcid0 | exact Hg0 | exact Hall_f0 | reflexivity | reflexivity |].
    iIntros (max_lvl) "(%Hml_b & %Hml_ub & %Hml_wit) Hcoff0 Hclen0 Hml Hk0 Hst Hcore Hdb".
    fold c0 db0 in Hml_b, Hml_ub, Hml_wit.
    (* Phase 2a: `if (max_lvl == 0) { backtrack(0); unsat = true; return; }` *)
    iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (max_lvl = 0))
              (ml_p |-> primR Tint 1$m (Vint max_lvl)))
      with "Hml";
      [intros ?; apply wp_cmp_local_const;
         [solve_local | unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_0 | reflexivity] |].
    iSplit; iIntros (Hml0_b) "Hml".
    - (* `max_lvl == 0`: level-0 conflict -> UNSAT! *)
      apply bool_decide_eq_true_1 in Hml0_b.
      assert (Hall_lvl0 : List.Forall (fun l =>
        assign_of_core c0 l = -1 /\ vlevel_of_core c0 (SatModel.lit_var l) = 0)
        (clause_of_db db0 confl_cid)).
      { apply List.Forall_forall; intros q Hq_in.
        pose proof Hall_f0 as Hall_ff; rewrite List.Forall_forall in Hall_ff.
        pose proof (Hall_ff q Hq_in) as Haq0; fold c0 in Haq0.
        split; [exact Haq0|].
        destruct (dbwf_active _ _ _ Hdb0 confl_cid Hcid0 Hg0) as [_ [_ [_ Hcl_v0]]].
        rewrite List.Forall_forall in Hcl_v0.
        pose proof (proj1 (Hcl_v0 q Hq_in)) as Hvq0; fold c0 N in Hvq0.
        destruct (cwf_assigned_vlevel_le _ c0 q Hcwf0 Hvq0 ltac:(lia)) as [_ Hq_ge0].
        unfold clause_of_db in Hq_in; fold coff0 clen0 in Hq_in.
        destruct (z_slice_in_lookup db0.(l_db_lits) coff0 clen0 q Hoff0_b ltac:(lia) Hq_in) as [j [Hj_b Hj_lk]].
        assert (Hq_eq : z_nth db0.(l_db_lits) (coff0 + j) 0 = q)
          by (apply z_nth_lookup; [lia | exact Hj_lk]).
        pose proof (Hml_ub j Hj_b) as Hq_le0; fold c0 db0 in Hq_le0; rewrite Hq_eq in Hq_le0.
        lia. }
      pose proof (kernel_level0_conflict_unsat F_orig kd0 confl_cid Hinv0 Hnu0 Hcid0 Hg0 Hall_lvl0)
        as Hunsat_orig.
      iStep (wp_expr_mcall1_const _ fn_backtrack m_backtrack _ _ this 1 0
                (coreR this 1 c0)
                (Exists c_bt0 : CoreData,
                   [| CoreWF db0.(kdb_num_clauses) c_bt0 /\
                      c_bt0.(kc_max_var) = N /\
                      c_bt0.(kc_unsat) = c0.(kc_unsat) /\
                      c_bt0.(kc_level) = 0 /\
                      (forall v : Z, elim_of_core c_bt0 v = elim_of_core c0 v) /\
                      (forall v : Z, vlevel_of_core c_bt0 v = vlevel_of_core c0 v) /\
                      level0_trail_lits c_bt0 = level0_trail_lits c0 /\
                      (0 < c0.(kc_level) ->
                         c_bt0.(kc_trail_sz) = control_of_core c0 (0 + 1) /\
                         (forall idx : Z, 0 <= idx < c_bt0.(kc_trail_sz) ->
                            z_nth c_bt0.(l_trail) idx 0 = z_nth c0.(l_trail) idx 0 /\
                            vreason_of_core c_bt0 (SatModel.lit_var (z_nth c0.(l_trail) idx 0)) =
                            vreason_of_core c0 (SatModel.lit_var (z_nth c0.(l_trail) idx 0)) /\
                            control_of_core c_bt0 (vlevel_of_core c0 (SatModel.lit_var (z_nth c0.(l_trail) idx 0))) =
                            control_of_core c0 (vlevel_of_core c0 (SatModel.lit_var (z_nth c0.(l_trail) idx 0)))) /\
                         (forall l : Z, CdclModel.valid_lit_n N l ->
                            assign_of_core c0 l <> 0 ->
                            vtrail_of_core c0 (SatModel.lit_var l) < c_bt0.(kc_trail_sz) ->
                            assign_of_core c_bt0 l = assign_of_core c0 l /\
                            vtrail_of_core c_bt0 (SatModel.lit_var l) = vtrail_of_core c0 (SatModel.lit_var l))) |] **
                   this |-> structR kernel_cls 1$m **
                   coreR this 1 c_bt0))
        with "Hst Hcore";
        [solve_local | exact int_bound_0 | exact m_backtrack_in_tu | reflexivity | done | |].
      + intros pa1 Qm. iIntros "(Hst & Hpa1 & Hcore & HQm)".
        iApply (wp_m_backtrack this pa1 1 1 db0.(kdb_num_clauses) 0 c0
                  with "[$Hst $Hcore $Hpa1 HQm]");
          [exact Hcwf0 | lia |].
        iIntros (rp c_bt0 Hbt0) "Hst Hcore Hpa1 Hrp".
        iApply ("HQm" with "Hpa1 [Hst Hcore] Hrp").
        iExists c_bt0; iFrame; iPureIntro.
        destruct Hbt0 as (Hb1 & Hb2 & Hb3 & Hb4 & _ & Hb6 & Hb7 & Hb8 & _ & Hb10).
        refine (conj Hb1 (conj Hb2 (conj Hb3 (conj Hb4 (conj Hb6 (conj Hb7 (conj Hb8 Hb10))))))).
      + iDestruct 1 as (c_bt0 [Hcwf_b0 [Hmv_b0 [Hu_b0 [Hlv_b0 [Hel_b0 [Hvl_b0 [Hl0_b0 Hlt_b0]]]]]]])
          "[Hst Hcore]".
        pose proof (proj2 (kernel_backtrack_preserves_inv F_orig kd0 0 c_bt0
                             Hinv0 ltac:(unfold c0 in *; lia) (or_introl eq_refl)
                             Hcwf_b0 Hmv_b0 Hu_b0 Hlv_b0 Hel_b0 Hvl_b0 Hl0_b0 Hlt_b0))
          as Hinv_bt0.
        pose proof (kernel_set_unsat_preserves_inv F_orig
                      {| kd_core := c_bt0; kd_heur := h0; kd_db := db0;
                         kd_watch := kd0.(kd_watch); kd_occ := kd0.(kd_occ); kd_ext := kd0.(kd_ext) |}
                      Hinv_bt0 Hunsat_orig) as Hinv_unsat.
        unfold coreR.
        iDestruct "Hcore" as "(Hm & Hu & Hcore_rest)".
        iStep (wp_stmt_set_field_bool_const tu _ kernel_cls "unsat"%pstring _ _ this 1 c_bt0.(kc_unsat) true)
          with "Hu Hst";
          [exact cadical_tu_cpp17 | solve_local |].
        iIntros "Hu Hst".
        iApply wp_block_return_void; [reflexivity|].
        iApply Kseq_elim_ret_void.
        iApply (Kdel_int_elim k0_p clen0); [done|]. iFrame "Hk0".
        iApply (Kdel_int_elim ml_p max_lvl); [done|]. iFrame "Hml".
        iApply (Kdel_int_elim clen0_p clen0); [done|]. iFrame "Hclen0".
        iApply (Kdel_int_elim coff0_p coff0); [done|]. iFrame "Hcoff0".
        iApply Kmeth_void_ret_direct. iIntros (rp) "Hrp".
        set (c_uns := {| kc_max_var         := c_bt0.(kc_max_var);
                         kc_unsat           := true;
                         kc_level           := c_bt0.(kc_level);
                         kc_trail_sz        := c_bt0.(kc_trail_sz);
                         kc_propagated      := c_bt0.(kc_propagated);
                         kc_eliminated_vars := c_bt0.(kc_eliminated_vars);
                         p_vals    := c_bt0.(p_vals);    l_vals    := c_bt0.(l_vals);
                         p_vlevel  := c_bt0.(p_vlevel);  l_vlevel  := c_bt0.(l_vlevel);
                         p_vtrail  := c_bt0.(p_vtrail);  l_vtrail  := c_bt0.(l_vtrail);
                         p_vreason := c_bt0.(p_vreason); l_vreason := c_bt0.(l_vreason);
                         p_vphase  := c_bt0.(p_vphase);  l_vphase  := c_bt0.(l_vphase);
                         p_velim   := c_bt0.(p_velim);   l_velim   := c_bt0.(l_velim);
                         p_trail   := c_bt0.(p_trail);   l_trail   := c_bt0.(l_trail);
                         p_control := c_bt0.(p_control); l_control := c_bt0.(l_control) |}).
        set (kd_uns := {| kd_core  := c_uns;
                          kd_heur  := h0;
                          kd_db    := db0;
                          kd_watch := kd0.(kd_watch);
                          kd_occ   := kd0.(kd_occ);
                          kd_ext   := kd0.(kd_ext) |}).
        iApply ("HQ" $! rp kd_uns
                  with "[%] [Hst Hm Hu Hcore_rest Hheur Hdb Hwatch Hocc Hext] Hconfl Hrp").
        * refine (conj Hmv_b0 (or_introl eq_refl)).
        * unfold kernel_stateR, kernel_rawR, coreR; simpl; iFrame; iPureIntro; exact Hinv_unsat.
    - (* `max_lvl >= 1`: optional `if (max_lvl < level) backtrack(max_lvl);` *)
      apply bool_decide_eq_false_1 in Hml0_b.
      assert (Hml_ge1 : 1 <= max_lvl <= c0.(kc_level)) by lia.
      assert (Hml_ex : exists j0 : Z,
        0 <= j0 < clen0 /\
        vlevel_of_core c0 (SatModel.lit_var (z_nth db0.(l_db_lits) (coff0 + j0) 0)) = max_lvl).
      { destruct Hml_wit as [Hbad | Hex]; [congruence | exact Hex]. }
      match goal with
      | |- _ (wp_block _ ?ρ_bt1 (Sif _ _ _ _ _ :: ?ss_uip_start) ?K_bt1) =>
        assert (Hafter_bt1 : forall c1 : CoreData,
          let kd1 := {| kd_core  := c1;
                        kd_heur  := h0;
                        kd_db    := db0;
                        kd_watch := kd0.(kd_watch);
                        kd_occ   := kd0.(kd_occ);
                        kd_ext   := kd0.(kd_ext) |} in
          KernelInv F_orig kd1 ->
          c1.(kc_max_var) = N ->
          c1.(kc_unsat) = false ->
          c1.(kc_level) = max_lvl ->
          (forall d : nat, (d <= Z.to_nat max_lvl)%nat ->
             level_counts_of c1 d = level_counts_of c0 d) ->
          UipCoreInv N c1 h0.(l_vseen) h0.(l_learnt) 1 0 c1.(kc_trail_sz) ->
          UipScanPre F_orig kd1 h0.(l_vseen) h0.(l_learnt) 1 0 c1.(kc_trail_sz) confl_cid 0 ->
          coff0_p |-> primR Tint 1$m (Vint coff0) **
          clen0_p |-> primR Tint 1$m (Vint clen0) **
          ml_p    |-> primR Tint 1$m (Vint max_lvl) **
          k0_p    |-> primR Tint 1$m (Vint clen0) **
          confl_p |-> primR Tint qc$m (Vint confl_cid) **
          this    |-> structR kernel_cls 1$m **
          coreR  this 1 c1 **
          heurR  this 1 h0 **
          dbR    this 1 db0 **
          watchR this 1 kd0.(kd_watch) **
          occR   this 1 kd0.(kd_occ) **
          extR   this 1 kd0.(kd_ext) **
          (Forall (rp : ptr) (kd' : KernelData),
             [| kd'.(kd_core).(kc_max_var) = N /\
                (kd'.(kd_core).(kc_unsat) = true \/
                 (kd'.(kd_core).(kc_unsat) = false /\
                  (kernel_solver_fuel kd' < kernel_solver_fuel kd0)%nat)) |] -*
             kernel_stateR this 1 F_orig kd' -*
             confl_p |-> primR Tint qc$m (Vint confl_cid) -*
             rp |-> primR Tvoid 1$m Vvoid -*
             Q rp)
          |-- wp_block tu ρ_bt1 ss_uip_start K_bt1)
      end.
      { intros c1 kd1 Hinv1 Hmv1 Hnu1 Hlvl1 Hcnt1 Huci1 Hpre1.
        pose proof (kinv_core F_orig kd1 Hinv1) as Hcwf1; simpl in Hcwf1.
        iIntros "(Hcoff0 & Hclen0 & Hml & Hk0 & Hconfl & Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext & HQ)".
        (* Declare 1-UIP locals: `one`, `zero`, `learnt_len`, `at_level`, `cur_cid`, `skip_v`, `t_idx`, `uip_lit`, `done_uip`: *)
        iApply (wp_decl_int_const tu); [exact int_bound_1|]. iIntros (one_p) "Hone".
        iApply (wp_decl_int_const tu); [exact int_bound_0|]. iIntros (zero_p) "Hzero".
        iApply (wp_decl_int_const tu); [exact int_bound_1|]. iIntros (ll_p) "Hll".
        iApply (wp_decl_int_const tu); [exact int_bound_0|]. iIntros (al_p) "Hal".
        iStep (wp_decl_int_var _ "cur_cid"%pstring "confl_cid"%pstring _ _ confl_p qc confl_cid)
          with "Hconfl";
          [discriminate | solve_local |].
        iIntros (ccid_p) "Hconfl Hccid".
        iApply (wp_decl_int_const tu); [exact int_bound_0|]. iIntros (skv_p) "Hskv".
        unfold coreR.
        iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hcore_rest)".
        iStep (wp_decl_int_field tu _ "t_idx"%pstring kernel_cls "trail_sz"%pstring)
          with "Hts Hst";
          [solve_local |].
        iIntros (tidx_p) "Hts Hst Htidx".
        iAssert (coreR this 1 c1) with "[Hm Hu Hl Hts Hcore_rest]" as "Hcore";
          [unfold coreR; iFrame|].
        iApply (wp_decl_int_const tu); [exact int_bound_0|]. iIntros (uip_p) "Huip".
        iApply (wp_decl_bool_const tu); iIntros (duip_p) "Hduip".
        (* Phase 3 & 4: 1-UIP outer loop `while (!done_uip)`: *)
        unfold heurR.
        iDestruct "Hheur" as "(Hcf & Hridx & Hnres & Hnred & Hninp & Hrrem & Hbump & Hstmp & Hps & Hpa & Hpls & Hplr & Hlvs & Hla & Hlls & Hllb)".
        iStep (wp_analyze_uip_loop _ _ _ this one_p zero_p ll_p al_p ccid_p skv_p tidx_p uip_p duip_p
                  h0.(p_vseen) h0.(p_vact) h0.(p_learnt) F_orig kd1 confl_cid)
          with "Hone Hzero Hll Hal Hccid Hskv Htidx Huip Hduip Hst Hcore Hdb Hbump Hps Hpa Hplr Hlvs Hla Hllb";
          [solve_local | solve_local | solve_local | solve_local | solve_local |
           solve_local | solve_local | solve_local | solve_local | solve_local |
           exact Hinv1 | exact Hnu1 | simpl; lia | exact Hcid0 |
           simpl; rewrite Hmv1; exact Huci1 | exact Hpre1 |].
        iIntros (vs_u lb_u vact_u tick_u ll_u al_u ccid_u skv_u tidx_u uip_lit)
          "(%Htick_u & %Hlva_u & %Hibva_u & %Hv_uip & %Hel_uip & %Hlvl_uip & %Hmli_u) Hone Hzero Hll Hal Hccid Hskv Htidx Huip Hduip Hst Hcore Hdb Hbump Hps Hpa Hplr Hlvs Hla Hllb".
        simpl in Hlva_u, Hv_uip, Hel_uip, Hlvl_uip; rewrite !Hmv1 in Hlva_u Hv_uip.
        (* Phase 5a: Minimization `int write_j = 1; int read_j = 1; while (read_j < learnt_len)`: *)
        iApply (wp_decl_int_const tu); [exact int_bound_1|]. iIntros (wj_p) "Hwj".
        iApply (wp_decl_int_const tu); [exact int_bound_1|]. iIntros (rj_p) "Hrj".
        iStep (wp_analyze_minimize _ _ _ this zero_p ll_p wj_p rj_p h0.(p_vseen) h0.(p_learnt)
                  F_orig kd1 vs_u lb_u uip_lit ll_u)
          with "Hzero Hll Hwj Hrj Hst Hcore Hdb Hps Hplr Hlvs Hllb";
          [solve_local | solve_local | solve_local | solve_local | solve_local |
           exact Hinv1 | exact Hnu1 | exact Hmli_u |].
        iIntros (ll' vs_min lb_min Hmli_min)
          "Hzero Hll Hwj Hrj Hst Hcore Hdb Hps Hplr Hlvs Hllb".
        pose proof (mli_idx_b  _ _ _ _ _ _ _ _ Hmli_min) as Hidx_min; simpl in Hidx_min; rewrite Hmv1 in Hidx_min.
        pose proof (mli_len_vs _ _ _ _ _ _ _ _ Hmli_min) as Hlvs_min; simpl in Hlvs_min; rewrite Hmv1 in Hlvs_min.
        pose proof (mli_vs0    _ _ _ _ _ _ _ _ Hmli_min) as Hvs0_min.
        pose proof (mli_ib_vs  _ _ _ _ _ _ _ _ Hmli_min) as Hibvs_min.
        pose proof (mli_len_lb _ _ _ _ _ _ _ _ Hmli_min) as Hllb_min; simpl in Hllb_min; rewrite Hmv1 in Hllb_min.
        pose proof (mli_ib_lb  _ _ _ _ _ _ _ _ Hmli_min) as Hiblb_min.
        pose proof (mli_lb0    _ _ _ _ _ _ _ _ Hmli_min) as Hlb0_min.
        pose proof (mli_lits_wf _ _ _ _ _ _ _ _ Hmli_min) as Hwf_min; cbv zeta in Hwf_min; simpl in Hwf_min; rewrite Hmv1 in Hwf_min.
        pose proof (mli_seen_iff _ _ _ _ _ _ _ _ Hmli_min) as Hiff_min; simpl in Hiff_min; rewrite Hmv1 in Hiff_min.
        pose proof (mli_entails _ _ _ _ _ _ _ _ Hmli_min) as Hent_min.
        replace (ll_u - ll_u) with 0 in Hwf_min, Hiff_min, Hent_min by lia.
        rewrite !z_slice_0 !app_nil_r in Hwf_min Hiff_min Hent_min.
        (* `learnt_len = write_j; int clr_j = 1; while (clr_j < learnt_len)`: *)
        iStep (wp_stmt_set_local_var tu _ "learnt_len"%pstring "write_j"%pstring _ _
                  ll_p wj_p 1 ll_u ll')
          with "Hll Hwj";
          [exact cadical_tu_cpp17 | solve_local | solve_local |].
        iIntros "Hll Hwj".
        iApply (wp_decl_int_const tu); [exact int_bound_1|]. iIntros (cj_p) "Hcj".
        assert (Hval_min : List.Forall (CdclModel.valid_lit_n N) (z_slice lb_min 1 (ll' - 1))).
        { eapply List.Forall_impl; [|exact Hwf_min]; intros q Hq; exact (proj1 Hq). }
        iStep (wp_analyze_clear _ _ _ this zero_p ll_p cj_p h0.(p_vseen) h0.(p_learnt)
                  N ll' vs_min lb_min)
          with "Hzero Hll Hcj Hst Hps Hplr Hlvs Hllb";
          [solve_local | solve_local | solve_local | solve_local |
           exact HN_b | lia | exact Hlvs_min | exact Hvs0_min | exact Hibvs_min |
           exact Hllb_min | exact Hval_min |
           intros v Hv Hnz; exact (proj1 (Hiff_min v Hv) Hnz) |].
        iIntros (vs_fin [Hlvs_fin Hzvs_fin]) "Hzero Hll Hcj Hst Hps Hplr Hlvs Hllb".
        (* Phase 6: `int bt_lvl = 0; if (learnt_len >= 2) ...`: *)
        iApply (wp_decl_int_const tu); [exact int_bound_0|]. iIntros (btl_p) "Hbtl".
        iStep (wp_analyze_bt_lvl _ _ _ this ll_p btl_p h0.(p_learnt)
                  F_orig kd1 uip_lit ll' lb_min)
          with "Hll Hbtl Hst Hcore Hplr Hllb";
          [solve_local | solve_local | solve_local |
           exact Hinv1 | simpl; lia | simpl; rewrite Hmv1; lia |
           simpl; rewrite Hmv1; exact Hllb_min | exact Hiblb_min | exact Hlb0_min |
           simpl; rewrite Hmv1; exact Hwf_min | exact Hent_min |].
        iIntros (bt_lvl lb_fin)
          "(%Hbt_b & %Hbt_unit & %Hllb_fin & %Hiblb_fin & %Hlb0_fin & %Hwf_fin & %Hent_fin) Hll Hbtl Hst Hcore Hplr Hllb".
        simpl in Hbt_b, Hllb_fin, Hwf_fin; rewrite !Hmv1 in Hllb_fin Hwf_fin.
        (* Phase 7: LBD stamp reset + increment + `glue` loop: *)
        unfold coreR.
        iDestruct "Hcore" as "(Hm & Hcore_rest2)".
        iEval (rewrite Hmv1) in "Hm".
        iStep (wp_analyze_stamp_rst _ _ _ this zero_p h0.(p_lstamp)
                  N h0.(kh_stamp_counter) h0.(l_lstamp))
          with "Hzero Hst Hm Hstmp Hpls Hlls";
          [solve_local | solve_local | exact HN_b | exact (hwf_stmp_bnd _ _ Hhwf0) |
           exact (hwf_len_lstamp _ _ Hhwf0) | exact (hwf_ib_lstamp _ _ Hhwf0) |].
        iIntros (st_mid ls_mid [Hst_mid_b [Hlls_mid Hibls_mid]])
          "Hzero Hst Hm Hstmp Hpls Hlls".
        iEval (rewrite -Hmv1) in "Hm".
        iAssert (coreR this 1 c1) with "[Hm Hcore_rest2]" as "Hcore";
          [unfold coreR; iFrame|].
        set (cur_stamp := st_mid + 1).
        assert (Hib_cst : int_bound cur_stamp) by (unfold cur_stamp, int_bound; lia).
        iStep (wp_stmt_op_field_const tu _ kernel_cls "stamp_counter"%pstring Badd _ _
                  this 1 st_mid 1 cur_stamp)
          with "Hstmp Hst";
          [exact cadical_tu_cpp17 | solve_local |
           unfold int_bound; lia | exact int_bound_1 | exact Hib_cst | reflexivity |].
        iIntros "Hstmp Hst".
        iStep (wp_decl_int_field tu _ "cur_stamp"%pstring kernel_cls "stamp_counter"%pstring)
          with "Hstmp Hst";
          [solve_local |].
        iIntros (cst_p) "Hstmp Hst Hcst".
        iApply (wp_decl_int_const tu); [exact int_bound_1|]. iIntros (glue_p) "Hglue".
        iApply (wp_decl_int_const tu); [exact int_bound_1|]. iIntros (gj_p) "Hgj".
        assert (Hval_fin : List.Forall (CdclModel.valid_lit_n c1.(kc_max_var)) (z_slice lb_fin 1 (ll' - 1))).
        { rewrite Hmv1; eapply List.Forall_impl; [|exact Hwf_fin]; intros q Hq; exact (proj1 Hq). }
        iStep (wp_analyze_glue _ _ _ this ll_p cst_p glue_p gj_p h0.(p_lstamp) h0.(p_learnt)
                  db0.(kdb_num_clauses) c1 ll' cur_stamp ls_mid lb_fin)
          with "Hll Hcst Hglue Hgj Hst Hcore Hpls Hplr Hlls Hllb";
          [solve_local | solve_local | solve_local | solve_local | solve_local |
           exact Hcwf1 | rewrite Hmv1; lia | exact Hib_cst |
           rewrite Hmv1; exact Hlls_mid | exact Hibls_mid |
           rewrite Hmv1; exact Hllb_fin | exact Hval_fin |].
        iIntros (glue_fin ls_fin [Hgl_fin_b [Hlls_fin Hibls_fin]])
          "Hll Hcst Hglue Hgj Hst Hcore Hpls Hplr Hlls Hllb".
        rewrite Hmv1 in Hlls_fin.
        assert (Hcst_b : 0 <= cur_stamp <= 1000000001) by (unfold cur_stamp; lia).
        destruct (analyze_heur_update_inv F_orig kd1 tick_u cur_stamp vs_fin vact_u ls_fin lb_fin
                    Hinv1 Htick_u Hcst_b
                    (ltac:(pose proof Hlvs_fin as H_1; rewrite -Hmv1 in H_1; exact H_1)) Hzvs_fin
                    (ltac:(pose proof Hlva_u as H_2; rewrite -Hmv1 in H_2; exact H_2)) Hibva_u
                    (ltac:(pose proof Hlls_fin as H_3; rewrite -Hmv1 in H_3; exact H_3)) Hibls_fin
                    (ltac:(pose proof Hllb_fin as H_4; rewrite -Hmv1 in H_4; exact H_4)) Hiblb_fin)
          as [HF_h Hinv_h].
        set (h_fin := {| kh_conflicts     := h0.(kh_conflicts);
                         kh_restart_idx   := h0.(kh_restart_idx);
                         kh_next_restart  := h0.(kh_next_restart);
                         kh_next_reduce   := h0.(kh_next_reduce);
                         kh_next_inprobe  := h0.(kh_next_inprobe);
                         kh_restarts_rem  := h0.(kh_restarts_rem);
                         kh_bump_tick     := tick_u;
                         kh_stamp_counter := cur_stamp;
                         p_vseen  := h0.(p_vseen);  l_vseen  := vs_fin;
                         p_vact   := h0.(p_vact);   l_vact   := vact_u;
                         p_lstamp := h0.(p_lstamp); l_lstamp := ls_fin;
                         p_learnt := h0.(p_learnt); l_learnt := lb_fin |}).
        set (kd_h := {| kd_core  := c1;
                        kd_heur  := h_fin;
                        kd_db    := db0;
                        kd_watch := kd0.(kd_watch);
                        kd_occ   := kd0.(kd_occ);
                        kd_ext   := kd0.(kd_ext) |}).
        iAssert (heurR this 1 h_fin)
          with "[Hcf Hridx Hnres Hnred Hninp Hrrem Hbump Hstmp Hps Hpa Hpls Hplr Hlvs Hla Hlls Hllb]"
          as "Hheur"; [unfold heurR; simpl; iFrame|].
        (* Phase 8a: `backtrack(bt_lvl);` *)
        iStep (wp_expr_mcall1_local _ "bt_lvl"%pstring fn_backtrack m_backtrack _ _
                  this btl_p 1 1 bt_lvl
                  (coreR this 1 c1)
                  (Exists c_bt : CoreData,
                     [| CoreWF db0.(kdb_num_clauses) c_bt /\
                        c_bt.(kc_max_var) = N /\
                        c_bt.(kc_unsat) = c1.(kc_unsat) /\
                        c_bt.(kc_level) = bt_lvl /\
                        (forall v : Z, elim_of_core c_bt v = elim_of_core c1 v) /\
                        (forall v : Z, vlevel_of_core c_bt v = vlevel_of_core c1 v) /\
                        level0_trail_lits c_bt = level0_trail_lits c1 /\
                        (forall d : nat, (d <= Z.to_nat bt_lvl)%nat ->
                           level_counts_of c_bt d = level_counts_of c1 d) /\
                        (bt_lvl < c1.(kc_level) ->
                           c_bt.(kc_trail_sz) = control_of_core c1 (bt_lvl + 1) /\
                           (forall idx : Z, 0 <= idx < c_bt.(kc_trail_sz) ->
                              z_nth c_bt.(l_trail) idx 0 = z_nth c1.(l_trail) idx 0 /\
                              vreason_of_core c_bt (SatModel.lit_var (z_nth c1.(l_trail) idx 0)) =
                              vreason_of_core c1 (SatModel.lit_var (z_nth c1.(l_trail) idx 0)) /\
                              control_of_core c_bt (vlevel_of_core c1 (SatModel.lit_var (z_nth c1.(l_trail) idx 0))) =
                              control_of_core c1 (vlevel_of_core c1 (SatModel.lit_var (z_nth c1.(l_trail) idx 0)))) /\
                           (forall l : Z, CdclModel.valid_lit_n N l ->
                              assign_of_core c1 l <> 0 ->
                              vtrail_of_core c1 (SatModel.lit_var l) < c_bt.(kc_trail_sz) ->
                              assign_of_core c_bt l = assign_of_core c1 l /\
                              vtrail_of_core c_bt (SatModel.lit_var l) = vtrail_of_core c1 (SatModel.lit_var l))) |] **
                     this |-> structR kernel_cls 1$m **
                     coreR this 1 c_bt))
          with "Hst Hbtl Hcore";
          [solve_local | solve_local | exact m_backtrack_in_tu | reflexivity | done | |].
        + intros pa1 Qm. iIntros "(Hst & Hpa1 & Hcore & HQm)".
          iApply (wp_m_backtrack this pa1 1 1 db0.(kdb_num_clauses) bt_lvl c1
                    with "[$Hst $Hcore $Hpa1 HQm]");
            [exact Hcwf1 | lia |].
          iIntros (rp c_bt Hbt_res) "Hst Hcore Hpa1 Hrp".
          iApply ("HQm" with "Hpa1 [Hst Hcore] Hrp").
          iExists c_bt; iFrame; iPureIntro.
          destruct Hbt_res as (Hb1 & Hb2 & Hb3 & Hb4 & _ & Hb6 & Hb7 & Hb8 & Hb9 & Hb10).
          rewrite !Hmv1 in Hb2 Hb10.
          refine (conj Hb1 (conj Hb2 (conj Hb3 (conj Hb4 (conj Hb6 (conj Hb7 (conj Hb8 (conj Hb9 Hb10)))))))).
        + iDestruct 1 as (c_bt [Hcwf_bt [Hmv_bt [Hu_bt [Hlvl_bt [Hel_bt [Hvl_bt [Hl0_bt [Hcnt_bt1 Hlt_bt]]]]]]]])
            "[Hst Hcore]".
          iIntros "Hbtl".
          destruct (analyze_bt_post_props F_orig kd_h uip_lit ll' bt_lvl lb_fin c_bt
                      Hinv_h Hnu1 Hbt_b
                      (ltac:(pose proof Hv_uip as H_1; rewrite -Hmv1 in H_1; exact H_1)) Hel_uip Hlvl_uip
                      (ltac:(pose proof Hwf_fin as H_2; rewrite -Hmv1 in H_2; exact H_2))
                      (ltac:(pose proof Hent_fin as H_3; rewrite -HF_h in H_3; exact H_3))
                      Hcwf_bt (ltac:(pose proof Hmv_bt as H_4; rewrite -Hmv1 in H_4; exact H_4))
                      Hu_bt Hlvl_bt Hel_bt Hvl_bt Hl0_bt
                      (ltac:(pose proof Hlt_bt as H_5; rewrite -Hmv1 in H_5; exact H_5)))
            as [Hinv_bt [Hnu_bt [Hel_u_bt [Ha_u_bt [Hwf_sl_bt Hent_bt]]]]].
          set (kd_bt := {| kd_core  := c_bt;
                           kd_heur  := h_fin;
                           kd_db    := db0;
                           kd_watch := kd0.(kd_watch);
                           kd_occ   := kd0.(kd_occ);
                           kd_ext   := kd0.(kd_ext) |}) in *.
          simpl in Hwf_sl_bt; rewrite Hmv1 in Hwf_sl_bt.
          assert (Hcnt_bt0 : forall d : nat, (d <= Z.to_nat bt_lvl)%nat ->
            level_counts_of c_bt d = level_counts_of c0 d).
          { intros d Hd; rewrite (Hcnt_bt1 d Hd); apply Hcnt1; lia. }
          (* Phase 8b: Final clause append & UIP assignment (`wp_analyze_finish`): *)
          iStep (wp_analyze_finish _ _ this ll_p uip_p glue_p F_orig kd0 kd_bt
                    uip_lit ll' bt_lvl glue_fin lb_fin)
            with "Hll Huip Hglue Hst Hcore Hheur Hdb Hwatch Hocc Hext";
            [solve_local | solve_local | solve_local | solve_local |
             exact Hinv0 | exact Hinv_bt | exact Hnu_bt | exact Hmv_bt | exact Hlvl_bt |
             unfold N, c0 in *; lia | reflexivity | reflexivity | exact Hcnt_bt0 |
             unfold N, c0 in *; lia | exact Hgl_fin_b | exact Hllb_fin | exact Hiblb_fin | exact Hlb0_fin |
             exact Hv_uip | exact Hel_u_bt | exact Ha_u_bt | exact Hwf_sl_bt | exact Hent_bt |].
          iIntros (kd_final [Hmv_fin Hfuel_fin]) "Hll Huip Hglue Hks_fin".
          (* Unwind all 20 top-level local variables in reverse declaration order: *)
          iApply (Kdel_int_elim gj_p ll'); [done|]. iFrame "Hgj".
          iApply (Kdel_int_elim glue_p glue_fin); [done|]. iFrame "Hglue".
          iApply (Kdel_int_elim cst_p cur_stamp); [done|]. iFrame "Hcst".
          iApply (Kdel_int_elim btl_p bt_lvl); [done|]. iFrame "Hbtl".
          iApply (Kdel_int_elim cj_p ll'); [done|]. iFrame "Hcj".
          iApply (Kdel_int_elim rj_p ll_u); [done|]. iFrame "Hrj".
          iApply (Kdel_int_elim wj_p ll'); [done|]. iFrame "Hwj".
          iApply (Kdel_bool_elim duip_p true); [done|]. iFrame "Hduip".
          iApply (Kdel_int_elim uip_p uip_lit); [done|]. iFrame "Huip".
          iApply (Kdel_int_elim tidx_p tidx_u); [done|]. iFrame "Htidx".
          iApply (Kdel_int_elim skv_p skv_u); [done|]. iFrame "Hskv".
          iApply (Kdel_int_elim ccid_p ccid_u); [done|]. iFrame "Hccid".
          iApply (Kdel_int_elim al_p al_u); [done|]. iFrame "Hal".
          iApply (Kdel_int_elim ll_p ll'); [done|]. iFrame "Hll".
          iApply (Kdel_int_elim zero_p 0); [done|]. iFrame "Hzero".
          iApply (Kdel_int_elim one_p 1); [done|]. iFrame "Hone".
          iApply (Kdel_int_elim k0_p clen0); [done|]. iFrame "Hk0".
          iApply (Kdel_int_elim ml_p max_lvl); [done|]. iFrame "Hml".
          iApply (Kdel_int_elim clen0_p clen0); [done|]. iFrame "Hclen0".
          iApply (Kdel_int_elim coff0_p coff0); [done|]. iFrame "Hcoff0".
          iApply Kmeth_void_direct. iIntros (rp) "Hrp".
          iApply ("HQ" $! rp kd_final with "[%] Hks_fin Hconfl Hrp").
          refine (conj Hmv_fin Hfuel_fin). }
      (* Step `if (max_lvl < this->level) backtrack(max_lvl);` into `Hafter_bt1`: *)
      unfold coreR.
      iDestruct "Hcore" as "(Hm & Hu & Hl & Hcore_rest)".
      iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (max_lvl < c0.(kc_level)))
                (ml_p |-> primR Tint 1$m (Vint max_lvl) **
                 this ,, _field (Field kernel_cls (field_name.Id "level")) |-> primR Tint 1$m (Vint c0.(kc_level)) **
                 this |-> structR kernel_cls 1$m))
        with "Hml Hl Hst";
        [intros ?; apply wp_cmp_local_field;
           [solve_local | solve_local |
            unfold int_bound, MAX_KERNEL_VARS in *; lia |
            unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity] |].
      iSplit; iIntros (Hml_lt_b) "(Hml & Hl & Hst)".
      + apply bool_decide_eq_true_1 in Hml_lt_b.
        iAssert (coreR this 1 c0) with "[Hm Hu Hl Hcore_rest]" as "Hcore";
          [unfold coreR; iFrame|].
        iStep (wp_expr_mcall1_local _ "max_lvl"%pstring fn_backtrack m_backtrack [] _
                  this ml_p 1 1 max_lvl
                  (coreR this 1 c0)
                  (Exists c1 : CoreData,
                     [| CoreWF db0.(kdb_num_clauses) c1 /\
                        c1.(kc_max_var) = N /\
                        c1.(kc_unsat) = c0.(kc_unsat) /\
                        c1.(kc_level) = max_lvl /\
                        (forall v : Z, elim_of_core c1 v = elim_of_core c0 v) /\
                        (forall v : Z, vlevel_of_core c1 v = vlevel_of_core c0 v) /\
                        level0_trail_lits c1 = level0_trail_lits c0 /\
                        (forall d : nat, (d <= Z.to_nat max_lvl)%nat ->
                           level_counts_of c1 d = level_counts_of c0 d) /\
                        (max_lvl < c0.(kc_level) ->
                           c1.(kc_trail_sz) = control_of_core c0 (max_lvl + 1) /\
                           (forall idx : Z, 0 <= idx < c1.(kc_trail_sz) ->
                              z_nth c1.(l_trail) idx 0 = z_nth c0.(l_trail) idx 0 /\
                              vreason_of_core c1 (SatModel.lit_var (z_nth c0.(l_trail) idx 0)) =
                              vreason_of_core c0 (SatModel.lit_var (z_nth c0.(l_trail) idx 0)) /\
                              control_of_core c1 (vlevel_of_core c0 (SatModel.lit_var (z_nth c0.(l_trail) idx 0))) =
                              control_of_core c0 (vlevel_of_core c0 (SatModel.lit_var (z_nth c0.(l_trail) idx 0)))) /\
                           (forall l : Z, CdclModel.valid_lit_n N l ->
                              assign_of_core c0 l <> 0 ->
                              vtrail_of_core c0 (SatModel.lit_var l) < c1.(kc_trail_sz) ->
                              assign_of_core c1 l = assign_of_core c0 l /\
                              vtrail_of_core c1 (SatModel.lit_var l) = vtrail_of_core c0 (SatModel.lit_var l))) |] **
                     this |-> structR kernel_cls 1$m **
                     coreR this 1 c1))
          with "Hst Hml Hcore";
          [solve_local | solve_local | exact m_backtrack_in_tu | reflexivity | done | |].
        * intros pa1 Qm. iIntros "(Hst & Hpa1 & Hcore & HQm)".
          iApply (wp_m_backtrack this pa1 1 1 db0.(kdb_num_clauses) max_lvl c0
                    with "[$Hst $Hcore $Hpa1 HQm]");
            [exact Hcwf0 | lia |].
          iIntros (rp c1 Hbt1) "Hst Hcore Hpa1 Hrp".
          iApply ("HQm" with "Hpa1 [Hst Hcore] Hrp").
          iExists c1; iFrame; iPureIntro.
          destruct Hbt1 as (Hb1 & Hb2 & Hb3 & Hb4 & _ & Hb6 & Hb7 & Hb8 & Hb9 & Hb10).
          refine (conj Hb1 (conj Hb2 (conj Hb3 (conj Hb4 (conj Hb6 (conj Hb7 (conj Hb8 (conj Hb9 Hb10)))))))).
        * iDestruct 1 as (c1 [Hcwf1 [Hmv1 [Hu1 [Hlvl1 [Hel1 [Hvl1 [Hl0_1 [Hcnt1 Hlt1]]]]]]]])
            "[Hst Hcore]".
          iIntros "Hml".
          destruct (analyze_init_uip_state F_orig kd0 confl_cid max_lvl c1
                      Hinv0 Hnu0 Hcid0 Hg0 Hall_f0 Hml_ge1 Hml_ub Hml_ex
                      Hcwf1 Hmv1 Hu1 Hlvl1 Hel1 Hvl1 Hl0_1 Hcnt1
                      (fun Hbad => False_ind _ (ltac:(unfold c0 in *; lia))) Hlt1)
            as [Hinv1 [Huci1 Hpre1]].
          rewrite Hmv1 in Huci1.
          iApply wp_block_nil. iApply Kseq_elim_normal.
          iApply (Hafter_bt1 c1 Hinv1 Hmv1 (ltac:(congruence)) Hlvl1 Hcnt1 Huci1 Hpre1).
          iFrame.
      + apply bool_decide_eq_false_1 in Hml_lt_b.
        assert (Hml_eq : max_lvl = c0.(kc_level)) by lia.
        destruct (analyze_init_uip_state F_orig kd0 confl_cid max_lvl c0
                    Hinv0 Hnu0 Hcid0 Hg0 Hall_f0 Hml_ge1 Hml_ub Hml_ex
                    Hcwf0 eq_refl eq_refl (eq_sym Hml_eq)
                    (fun _ => eq_refl) (fun _ => eq_refl) eq_refl (fun _ _ => eq_refl)
                    (fun _ => eq_refl) (fun Hbad => False_ind _ (ltac:(unfold c0 in *; lia))))
          as [Hinv1 [Huci1 Hpre1]].
        iApply (Hafter_bt1 c0 Hinv1 eq_refl Hnu0 (eq_sym Hml_eq) (fun _ _ => eq_refl) Huci1 Hpre1).
        unfold coreR; iFrame.
  Qed.

End CdclCoreMethodProofs.
