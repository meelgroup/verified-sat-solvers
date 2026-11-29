(*
 * Layer 3: Verified Core Query, Trail, Activity, Backtracking & Rank Proofs
 *          (`TrailProof.v`)
 *
 * Proves concrete BRiCk `wp_method` specifications directly against
 * `cadical_core_cpp.source` (with ZERO `Admitted`, ZERO `iLöb`, and ZERO
 * assumed `*_spec` contracts) for:
 *   1. Reusable `ft_nop` expression & scope-exit continuation combinators
 *      (`wp_block_if_seq`, `wp_block_if_then`, `Kdel_*_elim`, `Kseq_elim_*`,
 *       `Kloop_elim_*`, `wp_op_*_ft`).
 *   2. Query & literal helpers:
 *      - `CdclKernel::abs_lit(int)`
 *      - `CdclKernel::lit_index(int)`
 *      - `CdclKernel::val(int)`
 *      - `CdclKernel::all_assigned()` (both `coreR` and `cadical_inproc_kernelR`)
 *      - `CdclKernel::model_lit(int) const`
 *      - `CdclKernel::find_falsified_clause()`
 *   3. Trail, activity, and non-chronological backtracking primitives:
 *      - `CdclKernel::bump_var(int)`
 *      - `CdclKernel::assign_lit(int, int)`
 *      - `CdclKernel::unassign_lit(int)`
 *      - `CdclKernel::backtrack(int)`
 *   4. Pure invariant & termination theorems for `assign_lit` / `backtrack` /
 *      decision steps (`CoreWF`, `ReasonInv`, `F_irred_of` preservation,
 *      `ReasonInv` trail-entailment, and strict `TerminationModel.cdcl_rank`
 *      decrease).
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
From CaDiCaLVerif.cadical Require Import BrickTac KernelArena.

Open Scope Z_scope.

(* ========================================================================== *)
(** ** 1. Pure List & `z_nth` Update Lemmas                                   *)
(* ========================================================================== *)

Lemma lookup_lt_z_nth (xs : list Z) (i def : Z) :
  0 <= i < Z.of_nat (length xs) ->
  xs !! Z.to_nat i = Some (z_nth xs i def).
Proof.
  intros Hb.
  assert (Hlt : (Z.to_nat i < length xs)%nat) by lia.
  destruct (lookup_lt_is_Some_2 xs (Z.to_nat i) Hlt) as [z Hz].
  unfold z_nth. rewrite Hz. reflexivity.
Qed.

Lemma z_nth_lookup (xs : list Z) (i def v : Z) :
  0 <= i ->
  xs !! Z.to_nat i = Some v ->
  z_nth xs i def = v.
Proof.
  intros _ Hlook. unfold z_nth. rewrite Hlook. reflexivity.
Qed.

Lemma z_nth_insert_eq (xs : list Z) (i def v : Z) :
  0 <= i < Z.of_nat (length xs) ->
  z_nth (<[Z.to_nat i := v]> xs) i def = v.
Proof.
  intros Hb. unfold z_nth.
  rewrite list_lookup_insert_eq; [reflexivity | lia].
Qed.

Lemma z_nth_insert_ne (xs : list Z) (i j def v : Z) :
  0 <= i -> 0 <= j -> i <> j ->
  z_nth (<[Z.to_nat i := v]> xs) j def = z_nth xs j def.
Proof.
  intros Hi Hj Hne. unfold z_nth.
  rewrite list_lookup_insert_ne; [reflexivity | lia].
Qed.

Lemma Forall_z_nth (P : Z -> Prop) (xs : list Z) (i def : Z) :
  List.Forall P xs ->
  0 <= i < Z.of_nat (length xs) ->
  P (z_nth xs i def).
Proof.
  intros Hall Hb.
  pose proof (lookup_lt_z_nth xs i def Hb) as Hlook.
  rewrite Forall_forall in Hall.
  apply Hall, In_iff_lookup. exists (Z.to_nat i). exact Hlook.
Qed.

Lemma Forall_insert_Z (P : Z -> Prop) (xs : list Z) (idx : nat) (v : Z) :
  List.Forall P xs ->
  P v ->
  List.Forall P (<[idx := v]> xs).
Proof.
  intros Hall Hv. revert idx.
  induction Hall as [|a xs Ha Hxs IH]; intros [|idx]; simpl; constructor; auto.
Qed.

Lemma take_insert_ge_Z (xs : list Z) (n i : nat) (v : Z) :
  (n <= i)%nat ->
  take n (<[i := v]> xs) = take n xs.
Proof.
  intros Hle. apply list_eq; intros j.
  destruct (lt_dec j n) as [Hlt | Hge].
  - rewrite !lookup_take_lt; [|exact Hlt..].
    rewrite list_lookup_insert_ne; [reflexivity | lia].
  - rewrite !lookup_take_ge; [reflexivity | lia..].
Qed.

Lemma take_S_lookup_Z (xs : list Z) (n : nat) (v : Z) :
  xs !! n = Some v ->
  take (S n) xs = take n xs ++ [v].
Proof. exact (take_S_r xs n v). Qed.

(* ========================================================================== *)
(** ** 2. Reusable `ft_nop` Expression & Continuation Combinators             *)
(* ========================================================================== *)

Section StepCombinators.
  Context `{Σ : cpp_logic} {σ : genv}.

  #[local] Abbreviation _field := (@o_field σ).

  (** 2a. Scope-exit & continuation unwinding lemmas: *)
  Lemma Kdel_int_elim (addr : ptr) (z : Z) (K : Kpred) (rt : ReturnType) :
    not_nrvo rt ->
    addr |-> primR Tint 1$m (Vint z) ** K rt |-- Kdel_int addr K rt.
  Proof.
    intros Hno. unfold Kdel_int; simpl.
    iIntros "[Ha HK]". iSplitR; [done | iFrame "HK"; iExists z; iExact "Ha"].
  Qed.

  Lemma Kdel_bool_elim (addr : ptr) (b : bool) (K : Kpred) (rt : ReturnType) :
    not_nrvo rt ->
    addr |-> primR Tbool 1$m (Vbool b) ** K rt |-- Kdel_bool addr K rt.
  Proof.
    intros Hno. unfold Kdel_bool; simpl.
    iIntros "[Ha HK]". iSplitR; [done | iFrame "HK"; iExists b; iExact "Ha"].
  Qed.

  Lemma Kseq_elim_normal (tu : translation_unit) (ρ : region)
      (ss : list Stmt) (K : Kpred) :
    wp_block tu ρ ss K |-- Kseq (wp_block tu ρ ss) K Normal.
  Proof. unfold Kseq; simpl; done. Qed.

  Lemma Kseq_elim_ret_void (Qnext : Kpred -> mpred) (K : Kpred) :
    K ReturnVoid |-- Kseq Qnext K ReturnVoid.
  Proof. unfold Kseq; simpl; done. Qed.

  Lemma Kseq_elim_ret_val (Qnext : Kpred -> mpred) (K : Kpred) (rp : ptr) :
    K (ReturnVal rp) |-- Kseq Qnext K (ReturnVal rp).
  Proof. unfold Kseq; simpl; done. Qed.

  Lemma Kloop_elim_normal (I : mpred) (K : Kpred) :
    (|> I) |-- Kloop (|> I) K Normal.
  Proof. simpl. done. Qed.

  Lemma Kloop_elim_ret_void (I : mpred) (K : Kpred) :
    K ReturnVoid |-- Kloop I K ReturnVoid.
  Proof. simpl. done. Qed.

  Lemma Kloop_elim_ret_val (I : mpred) (K : Kpred) (rp : ptr) :
    K (ReturnVal rp) |-- Kloop I K (ReturnVal rp).
  Proof. simpl. done. Qed.

  (** 2b. `Sif` combinators tailored to `cpp2v`'s `(Sseq thn_ss)` / `(Sseq els_ss)`: *)
  Lemma wp_block_if_seq (tu : translation_unit) (ρ : region)
      (cond : Expr) (thn_ss els_ss ss : list Stmt) (K : Kpred)
      (b : bool) (P Qcond : mpred) :
    (forall K_c,
       P ** (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* Qcond -* K_c (Vbool b) ft)
       |-- wp_operand tu ρ cond K_c) ->
    (b = true  -> Qcond |-- wp_block tu ρ thn_ss (Kseq (wp_block tu ρ ss) K)) ->
    (b = false -> Qcond |-- wp_block tu ρ els_ss (Kseq (wp_block tu ρ ss) K)) ->
    P |-- wp_block tu ρ (Sif None None cond (Sseq thn_ss) (Sseq els_ss) :: ss) K.
  Proof.
    intros Hc Hthn Hels.
    eapply (wp_block_if tu ρ cond (Sseq thn_ss) (Sseq els_ss) ss K b P Qcond Hc).
    - intros Hb. iIntros "HQ". iApply wp_seq. iApply (Hthn Hb with "HQ").
    - intros Hb. iIntros "HQ". iApply wp_seq. iApply (Hels Hb with "HQ").
  Qed.

  Lemma wp_block_if_then (tu : translation_unit) (ρ : region)
      (cond : Expr) (thn_ss ss : list Stmt) (K : Kpred)
      (b : bool) (P Qcond : mpred) :
    (forall K_c,
       P ** (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* Qcond -* K_c (Vbool b) ft)
       |-- wp_operand tu ρ cond K_c) ->
    (b = true  -> Qcond |-- wp_block tu ρ thn_ss (Kseq (wp_block tu ρ ss) K)) ->
    (b = false -> Qcond |-- wp_block tu ρ ss K) ->
    P |-- wp_block tu ρ (Sif None None cond (Sseq thn_ss) (Sseq []) :: ss) K.
  Proof.
    intros Hc Hthn Hels.
    eapply (wp_block_if_seq tu ρ cond thn_ss [] ss K b P Qcond Hc Hthn).
    intros Hb. iIntros "HQ". iApply wp_block_nil. iApply Kseq_elim_normal.
    iApply (Hels Hb with "HQ").
  Qed.

  (** 2c. Uniform `ft_nop` read-only expression combinators: *)
  Lemma wp_op_int_ft (tu : translation_unit) (ρ : region)
      (z : Z) (P : mpred) K :
    int_bound z ->
    P ** (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* P -* K (Vint z) ft)
    |-- wp_operand tu ρ (Eint z Tint) K.
  Proof.
    intros Hb. iIntros "[HP HK]".
    iApply wp_op_int; [exact Hb|].
    iApply ("HK" with "[%] HP"); exact (ft_nop_id tu).
  Qed.

  Lemma wp_op_bool_ft (tu : translation_unit) (ρ : region)
      (b : bool) (P : mpred) K :
    P ** (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* P -* K (Vbool b) ft)
    |-- wp_operand tu ρ (Ebool b) K.
  Proof.
    iIntros "[HP HK]".
    iApply wp_op_bool.
    iApply ("HK" with "[%] HP"); exact (ft_nop_id tu).
  Qed.

  Lemma wp_op_local_int_ft (tu : translation_unit) (ρ : region)
      (nm : ident) (p : ptr) (q : Qp) (z : Z) (R : mpred) K :
    _local ρ nm = p ->
    (p |-> primR Tint q$m (Vint z) ** R) **
    (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -*
       (p |-> primR Tint q$m (Vint z) ** R) -* K (Vint z) ft)
    |-- wp_operand tu ρ (Ecast Cl2r (Evar nm Tint)) K.
  Proof.
    intros Hloc. iIntros "[[Hp HR] HK]".
    iApply (wp_op_local_int with "[$Hp HR HK]"); [exact Hloc|].
    iIntros "Hp". iApply ("HK" with "[%] [$Hp $HR]"); exact (ft_nop_id tu).
  Qed.

  Lemma wp_op_local_bool_ft (tu : translation_unit) (ρ : region)
      (nm : ident) (p : ptr) (q : Qp) (b : bool) (R : mpred) K :
    _local ρ nm = p ->
    (p |-> primR Tbool q$m (Vbool b) ** R) **
    (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -*
       (p |-> primR Tbool q$m (Vbool b) ** R) -* K (Vbool b) ft)
    |-- wp_operand tu ρ (Ecast Cl2r (Evar nm Tbool)) K.
  Proof.
    intros Hloc. iIntros "[[Hp HR] HK]".
    iApply (wp_op_local_bool with "[$Hp HR HK]"); [exact Hloc|].
    iIntros "Hp". iApply ("HK" with "[%] [$Hp $HR]"); exact (ft_nop_id tu).
  Qed.

  Lemma wp_op_field_int_ft (tu : translation_unit) (ρ : region)
      (cls : globname) (fnm : PrimString.string) (is_const : bool)
      (this : ptr) (qf qs : Qp) (z : Z) (R : mpred) K :
    _this ρ = this ->
    (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint z) **
     this |-> structR cls qs$m ** R) **
    (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -*
       (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint z) **
        this |-> structR cls qs$m ** R) -* K (Vint z) ft)
    |-- wp_operand tu ρ
          (Ecast Cl2r
            (Emember true
              (Ethis (Tptr (if is_const then Tconst (Tnamed cls) else Tnamed cls)))
              (field_name.Id fnm) false Tint)) K.
  Proof.
    intros Hthis. iIntros "[(Hf & Hst & HR) HK]".
    iApply (wp_op_field_int _ _ _ _ is_const with "[$Hf $Hst HR HK]"); [exact Hthis|].
    iIntros "Hf Hst". iApply ("HK" with "[%] [$Hf $Hst $HR]"); exact (ft_nop_id tu).
  Qed.

  Lemma wp_op_field_bool_ft (tu : translation_unit) (ρ : region)
      (cls : globname) (fnm : PrimString.string) (is_const : bool)
      (this : ptr) (qf qs : Qp) (b : bool) (R : mpred) K :
    _this ρ = this ->
    (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tbool qf$m (Vbool b) **
     this |-> structR cls qs$m ** R) **
    (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -*
       (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tbool qf$m (Vbool b) **
        this |-> structR cls qs$m ** R) -* K (Vbool b) ft)
    |-- wp_operand tu ρ
          (Ecast Cl2r
            (Emember true
              (Ethis (Tptr (if is_const then Tconst (Tnamed cls) else Tnamed cls)))
              (field_name.Id fnm) false Tbool)) K.
  Proof.
    intros Hthis. iIntros "[(Hf & Hst & HR) HK]".
    iApply (wp_op_field_bool _ _ _ _ is_const with "[$Hf $Hst HR HK]"); [exact Hthis|].
    iIntros "Hf Hst". iApply ("HK" with "[%] [$Hf $Hst $HR]"); exact (ft_nop_id tu).
  Qed.

  Lemma wp_op_neg_int_ft (tu : translation_unit) (ρ : region)
      (e : Expr) (z : Z) (P : mpred) K :
    type_of e = Tint ->
    int_bound z ->
    int_bound (-z) ->
    (forall Ke,
       P ** (Forall fte : FreeTemps.t, [| ft_nop tu fte |] -* P -* Ke (Vint z) fte)
       |-- wp_operand tu ρ e Ke) ->
    P ** (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* P -* K (Vint (-z)) ft)
    |-- wp_operand tu ρ (Eunop Uminus e Tint) K.
  Proof.
    intros Hty Hz Hnz He.
    apply int_bound_has_type in Hz.
    assert (Hnz' : has_type_prop (Vint (0 - z)) Tint) by
      (apply int_bound_has_type; unfold int_bound in *; lia).
    iIntros "[HP HK]".
    iApply wp_operand_unop.
    iApply (He with "[$HP HK]").
    iIntros (ft Hft) "HP". rewrite Hty /=.
    iExists (Vint (0 - z)).
    iSplitR; [iPureIntro; eapply eval_minus_int; [exact Hz | reflexivity | exact Hnz']|].
    replace (0 - z) with (-z) by lia.
    iApply ("HK" with "[%] HP"); exact Hft.
  Qed.

  Lemma wp_op_not_bool_ft (tu : translation_unit) (ρ : region)
      (e : Expr) (b : bool) (P : mpred) K :
    type_of e = Tbool ->
    (forall Ke,
       P ** (Forall fte : FreeTemps.t, [| ft_nop tu fte |] -* P -* Ke (Vbool b) fte)
       |-- wp_operand tu ρ e Ke) ->
    P ** (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* P -* K (Vbool (negb b)) ft)
    |-- wp_operand tu ρ (Eunop Unot e Tbool) K.
  Proof.
    intros Hty He. iIntros "[HP HK]".
    iApply wp_operand_unop.
    iApply (He with "[$HP HK]").
    iIntros (ft Hft) "HP". rewrite Hty /=.
    iExists (Vbool (negb b)).
    iSplitR; [iPureIntro; apply eval_not_bool|].
    iApply ("HK" with "[%] HP"); exact Hft.
  Qed.

  (** 2d. Single-resource & array `ft_nop` read-only combinators: *)
  Lemma wp_op_local_int_only (tu : translation_unit) (ρ : region)
      (nm : ident) (p : ptr) (q : Qp) (z : Z) K :
    _local ρ nm = p ->
    p |-> primR Tint q$m (Vint z) **
    (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -*
       p |-> primR Tint q$m (Vint z) -* K (Vint z) ft)
    |-- wp_operand tu ρ (Ecast Cl2r (Evar nm Tint)) K.
  Proof.
    intros Hloc. iIntros "[Hp HK]".
    iApply (wp_op_local_int with "[$Hp HK]"); [exact Hloc|].
    iIntros "Hp". iApply ("HK" with "[%] Hp"); exact (ft_nop_id tu).
  Qed.

  Lemma wp_op_local_bool_only (tu : translation_unit) (ρ : region)
      (nm : ident) (p : ptr) (q : Qp) (b : bool) K :
    _local ρ nm = p ->
    p |-> primR Tbool q$m (Vbool b) **
    (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -*
       p |-> primR Tbool q$m (Vbool b) -* K (Vbool b) ft)
    |-- wp_operand tu ρ (Ecast Cl2r (Evar nm Tbool)) K.
  Proof.
    intros Hloc. iIntros "[Hp HK]".
    iApply (wp_op_local_bool with "[$Hp HK]"); [exact Hloc|].
    iIntros "Hp". iApply ("HK" with "[%] Hp"); exact (ft_nop_id tu).
  Qed.

  Lemma wp_op_field_int_only (tu : translation_unit) (ρ : region)
      (cls : globname) (fnm : PrimString.string) (is_const : bool)
      (this : ptr) (qf qs : Qp) (z : Z) K :
    _this ρ = this ->
    (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint z) **
     this |-> structR cls qs$m) **
    (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -*
       (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint z) **
        this |-> structR cls qs$m) -* K (Vint z) ft)
    |-- wp_operand tu ρ
          (Ecast Cl2r (Emember true
            (Ethis (Tptr (if is_const then Tconst (Tnamed cls) else Tnamed cls)))
            (field_name.Id fnm) false Tint)) K.
  Proof.
    intros Hthis. iIntros "[[Hf Hst] HK]".
    iApply (wp_op_field_int _ _ _ _ is_const with "[$Hf $Hst HK]"); [exact Hthis|].
    iIntros "Hf Hst". iApply ("HK" with "[%] [$Hf $Hst]"); exact (ft_nop_id tu).
  Qed.

  Lemma wp_op_field_bool_only (tu : translation_unit) (ρ : region)
      (cls : globname) (fnm : PrimString.string) (is_const : bool)
      (this : ptr) (qf qs : Qp) (b : bool) K :
    _this ρ = this ->
    (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tbool qf$m (Vbool b) **
     this |-> structR cls qs$m) **
    (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -*
       (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tbool qf$m (Vbool b) **
        this |-> structR cls qs$m) -* K (Vbool b) ft)
    |-- wp_operand tu ρ
          (Ecast Cl2r (Emember true
            (Ethis (Tptr (if is_const then Tconst (Tnamed cls) else Tnamed cls)))
            (field_name.Id fnm) false Tbool)) K.
  Proof.
    intros Hthis. iIntros "[[Hf Hst] HK]".
    iApply (wp_op_field_bool _ _ _ _ is_const with "[$Hf $Hst HK]"); [exact Hthis|].
    iIntros "Hf Hst". iApply ("HK" with "[%] [$Hf $Hst]"); exact (ft_nop_id tu).
  Qed.

  Lemma wp_op_arr_local_int_ft (tu : translation_unit) (ρ : region)
      (cls : globname) (arr_nm : PrimString.string) (idx_nm : ident)
      (is_const : bool) (this arr_p idx_p : ptr)
      (qf qa qi qs : Qp) (xs : list Z) (idx z : Z) K :
    _this ρ = this ->
    _local ρ idx_nm = idx_p ->
    0 <= idx ->
    xs !! Z.to_nat idx = Some z ->
    (this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
     arr_p |-> arrayR Tint (fun x => primR Tint qa$m (Vint x)) xs **
     idx_p |-> primR Tint qi$m (Vint idx) **
     this |-> structR cls qs$m) **
    (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -*
       (this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
        arr_p |-> arrayR Tint (fun x => primR Tint qa$m (Vint x)) xs **
        idx_p |-> primR Tint qi$m (Vint idx) **
        this |-> structR cls qs$m) -* K (Vint z) ft)
    |-- wp_operand tu ρ
          (Ecast Cl2r (Esubscript
            (Ecast Cl2r (Emember true
              (Ethis (Tptr (if is_const then Tconst (Tnamed cls) else Tnamed cls)))
              (field_name.Id arr_nm) false (Tptr Tint)))
            (Ecast Cl2r (Evar idx_nm Tint)) Tint)) K.
  Proof.
    intros Hth Hloc Hge Hlook. iIntros "[(Hfp & Harr & Hidx & Hst) HK]".
    iApply (wp_op_arr_local_int tu ρ cls arr_nm idx_nm is_const this arr_p idx_p qf qa qi qs xs idx z
              with "[$Hfp $Harr $Hidx $Hst HK]");
      [exact Hth | exact Hloc | exact Hge | exact Hlook |].
    iIntros "Hfp Harr Hidx Hst".
    iApply ("HK" with "[%] [$Hfp $Harr $Hidx $Hst]").
    exact (ft_nop_seq tu _ _ (ft_nop_id tu) (ft_nop_id tu)).
  Qed.

  Lemma wp_op_arr_const_int_ft (tu : translation_unit) (ρ : region)
      (cls : globname) (arr_nm : PrimString.string)
      (is_const : bool) (this arr_p : ptr)
      (qf qa qs : Qp) (xs : list Z) (idx z : Z) K :
    _this ρ = this ->
    0 <= idx ->
    int_bound idx ->
    xs !! Z.to_nat idx = Some z ->
    (this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
     arr_p |-> arrayR Tint (fun x => primR Tint qa$m (Vint x)) xs **
     this |-> structR cls qs$m) **
    (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -*
       (this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
        arr_p |-> arrayR Tint (fun x => primR Tint qa$m (Vint x)) xs **
        this |-> structR cls qs$m) -* K (Vint z) ft)
    |-- wp_operand tu ρ
          (Ecast Cl2r (Esubscript
            (Ecast Cl2r (Emember true
              (Ethis (Tptr (if is_const then Tconst (Tnamed cls) else Tnamed cls)))
              (field_name.Id arr_nm) false (Tptr Tint)))
            (Eint idx Tint) Tint)) K.
  Proof.
    intros Hth Hge Hib Hlook. iIntros "[(Hfp & Harr & Hst) HK]".
    iApply (wp_op_arr_int tu ρ cls arr_nm (Eint idx Tint) is_const this arr_p qf qa qs xs idx z emp
              with "[$Hfp $Harr $Hst HK]");
      [exact Hth | reflexivity | exact Hge | exact Hlook |
       intros Ki; apply wp_op_int_ft; exact Hib |].
    iSplitR; [done|].
    iIntros (ft Hft) "Hfp Harr Hst _".
    iApply ("HK" with "[%] [$Hfp $Harr $Hst]"); exact Hft.
  Qed.

  (** 2e. Zero-subgoal 3-address comparison evaluators (`wp_cmp_*`): *)
  Lemma wp_cmp_local_const (tu : translation_unit) (ρ : region)
      (op : BinOp) (nm : ident) (p : ptr) (q : Qp) (z c : Z) (b : bool) K :
    _local ρ nm = p ->
    int_bound z -> int_bound c ->
    cmp_op_bool op z c = Some b ->
    p |-> primR Tint q$m (Vint z) **
    (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -*
       p |-> primR Tint q$m (Vint z) -* K (Vbool b) ft)
    |-- wp_operand tu ρ (Ebinop op (Ecast Cl2r (Evar nm Tint)) (Eint c Tint) Tbool) K.
  Proof.
    intros Hloc Hz Hc Hcmp.
    apply (wp_op_cmp_int tu ρ op _ _ z c b (p |-> primR Tint q$m (Vint z)));
      [reflexivity | reflexivity | exact Hz | exact Hc | exact Hcmp |
       intros K1; apply wp_op_local_int_only; exact Hloc |
       intros K2; apply wp_op_int_ft; exact Hc].
  Qed.

  Lemma wp_cmp_local_neg_const (tu : translation_unit) (ρ : region)
      (op : BinOp) (nm : ident) (p : ptr) (q : Qp) (z c : Z) (b : bool) K :
    _local ρ nm = p ->
    int_bound z -> int_bound c -> int_bound (-c) ->
    cmp_op_bool op z (-c) = Some b ->
    p |-> primR Tint q$m (Vint z) **
    (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -*
       p |-> primR Tint q$m (Vint z) -* K (Vbool b) ft)
    |-- wp_operand tu ρ
          (Ebinop op (Ecast Cl2r (Evar nm Tint)) (Eunop Uminus (Eint c Tint) Tint) Tbool) K.
  Proof.
    intros Hloc Hz Hc Hnc Hcmp.
    apply (wp_op_cmp_int tu ρ op _ _ z (-c) b (p |-> primR Tint q$m (Vint z)));
      [reflexivity | reflexivity | exact Hz | exact Hnc | exact Hcmp |
       intros K1; apply wp_op_local_int_only; exact Hloc |
       intros K2; apply (wp_op_neg_int_ft tu ρ (Eint c Tint) c);
         [reflexivity | exact Hc | exact Hnc | intros K2'; apply wp_op_int_ft; exact Hc]].
  Qed.

  Lemma wp_cmp_locals (tu : translation_unit) (ρ : region)
      (op : BinOp) (nm1 nm2 : ident) (p1 p2 : ptr) (q1 q2 : Qp) (z1 z2 : Z) (b : bool) K :
    _local ρ nm1 = p1 -> _local ρ nm2 = p2 ->
    int_bound z1 -> int_bound z2 ->
    cmp_op_bool op z1 z2 = Some b ->
    (p1 |-> primR Tint q1$m (Vint z1) ** p2 |-> primR Tint q2$m (Vint z2)) **
    (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -*
       (p1 |-> primR Tint q1$m (Vint z1) ** p2 |-> primR Tint q2$m (Vint z2)) -* K (Vbool b) ft)
    |-- wp_operand tu ρ
          (Ebinop op (Ecast Cl2r (Evar nm1 Tint)) (Ecast Cl2r (Evar nm2 Tint)) Tbool) K.
  Proof.
    intros H1 H2 Hz1 Hz2 Hcmp.
    apply (wp_op_cmp_int tu ρ op _ _ z1 z2 b
             (p1 |-> primR Tint q1$m (Vint z1) ** p2 |-> primR Tint q2$m (Vint z2)));
      [reflexivity | reflexivity | exact Hz1 | exact Hz2 | exact Hcmp |
       intros K1; apply (wp_op_local_int_ft tu ρ nm1 p1 q1 z1 _); exact H1 |].
    intros K2. iIntros "[[Hp1 Hp2] HK2]".
    iApply (wp_op_local_int with "[$Hp2 Hp1 HK2]"); [exact H2|].
    iIntros "Hp2". iApply ("HK2" with "[%] [$Hp1 $Hp2]"); exact (ft_nop_id tu).
  Qed.

  Lemma wp_cmp_local_field (tu : translation_unit) (ρ : region)
      (op : BinOp) (nm : ident) (cls : globname) (fnm : PrimString.string)
      (p this : ptr) (ql qf qs : Qp) (z1 z2 : Z) (b : bool) K :
    _local ρ nm = p -> _this ρ = this ->
    int_bound z1 -> int_bound z2 ->
    cmp_op_bool op z1 z2 = Some b ->
    (p |-> primR Tint ql$m (Vint z1) **
     this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint z2) **
     this |-> structR cls qs$m) **
    (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -*
       (p |-> primR Tint ql$m (Vint z1) **
        this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint z2) **
        this |-> structR cls qs$m) -* K (Vbool b) ft)
    |-- wp_operand tu ρ
          (Ebinop op (Ecast Cl2r (Evar nm Tint))
            (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id fnm) false Tint))
            Tbool) K.
  Proof.
    intros Hl Hth Hz1 Hz2 Hcmp.
    apply (wp_op_cmp_int tu ρ op _ _ z1 z2 b
             (p |-> primR Tint ql$m (Vint z1) **
              this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint z2) **
              this |-> structR cls qs$m));
      [reflexivity | reflexivity | exact Hz1 | exact Hz2 | exact Hcmp |
       intros K1; apply (wp_op_local_int_ft tu ρ nm p ql z1 _); exact Hl |].
    intros K2. iIntros "[(Hp & Hf & Hst) HK2]".
    iApply (wp_op_field_int _ _ _ _ false with "[$Hf $Hst Hp HK2]"); [exact Hth|].
    iIntros "Hf Hst". iApply ("HK2" with "[%] [$Hp $Hf $Hst]"); exact (ft_nop_id tu).
  Qed.

  Lemma wp_cmp_field_local (tu : translation_unit) (ρ : region)
      (op : BinOp) (cls : globname) (fnm : PrimString.string) (nm : ident)
      (this p : ptr) (qf ql qs : Qp) (z1 z2 : Z) (b : bool) K :
    _this ρ = this -> _local ρ nm = p ->
    int_bound z1 -> int_bound z2 ->
    cmp_op_bool op z1 z2 = Some b ->
    (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint z1) **
     this |-> structR cls qs$m **
     p |-> primR Tint ql$m (Vint z2)) **
    (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -*
       (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint z1) **
        this |-> structR cls qs$m **
        p |-> primR Tint ql$m (Vint z2)) -* K (Vbool b) ft)
    |-- wp_operand tu ρ
          (Ebinop op
            (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id fnm) false Tint))
            (Ecast Cl2r (Evar nm Tint))
            Tbool) K.
  Proof.
    intros Hth Hl Hz1 Hz2 Hcmp.
    apply (wp_op_cmp_int tu ρ op _ _ z1 z2 b
             (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint z1) **
              this |-> structR cls qs$m **
              p |-> primR Tint ql$m (Vint z2)));
      [reflexivity | reflexivity | exact Hz1 | exact Hz2 | exact Hcmp |
       intros K1; apply (wp_op_field_int_ft tu ρ cls fnm false this qf qs z1 _); exact Hth |].
    intros K2. iIntros "[(Hf & Hst & Hp) HK2]".
    iApply (wp_op_local_int with "[$Hp Hf Hst HK2]"); [exact Hl|].
    iIntros "Hp". iApply ("HK2" with "[%] [$Hf $Hst $Hp]"); exact (ft_nop_id tu).
  Qed.

  Lemma wp_cmp_field_const (tu : translation_unit) (ρ : region)
      (op : BinOp) (cls : globname) (fnm : PrimString.string)
      (this : ptr) (qf qs : Qp) (z c : Z) (b : bool) K :
    _this ρ = this ->
    int_bound z -> int_bound c ->
    cmp_op_bool op z c = Some b ->
    (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint z) **
     this |-> structR cls qs$m) **
    (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -*
       (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint z) **
        this |-> structR cls qs$m) -* K (Vbool b) ft)
    |-- wp_operand tu ρ
          (Ebinop op
            (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id fnm) false Tint))
            (Eint c Tint) Tbool) K.
  Proof.
    intros Hth Hz Hc Hcmp.
    apply (wp_op_cmp_int tu ρ op _ _ z c b
             (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint z) **
              this |-> structR cls qs$m));
      [reflexivity | reflexivity | exact Hz | exact Hc | exact Hcmp |
       intros K1; apply (wp_op_field_int_only tu ρ cls fnm false this qf qs z); exact Hth |
       intros K2; apply wp_op_int_ft; exact Hc].
  Qed.

  Lemma wp_cmp_fields (tu : translation_unit) (ρ : region)
      (op : BinOp) (cls : globname) (fnm1 fnm2 : PrimString.string)
      (this : ptr) (q1 q2 qs : Qp) (z1 z2 : Z) (b : bool) K :
    _this ρ = this ->
    int_bound z1 -> int_bound z2 ->
    cmp_op_bool op z1 z2 = Some b ->
    (this ,, _field (Field cls (field_name.Id fnm1)) |-> primR Tint q1$m (Vint z1) **
     this |-> structR cls qs$m **
     this ,, _field (Field cls (field_name.Id fnm2)) |-> primR Tint q2$m (Vint z2)) **
    (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -*
       (this ,, _field (Field cls (field_name.Id fnm1)) |-> primR Tint q1$m (Vint z1) **
        this |-> structR cls qs$m **
        this ,, _field (Field cls (field_name.Id fnm2)) |-> primR Tint q2$m (Vint z2)) -* K (Vbool b) ft)
    |-- wp_operand tu ρ
          (Ebinop op
            (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id fnm1) false Tint))
            (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id fnm2) false Tint))
            Tbool) K.
  Proof.
    intros Hth Hz1 Hz2 Hcmp.
    apply (wp_op_cmp_int tu ρ op _ _ z1 z2 b
             (this ,, _field (Field cls (field_name.Id fnm1)) |-> primR Tint q1$m (Vint z1) **
              this |-> structR cls qs$m **
              this ,, _field (Field cls (field_name.Id fnm2)) |-> primR Tint q2$m (Vint z2)));
      [reflexivity | reflexivity | exact Hz1 | exact Hz2 | exact Hcmp |
       intros K1; apply (wp_op_field_int_ft tu ρ cls fnm1 false this q1 qs z1 _); exact Hth |].
    intros K2. iIntros "[(Hf1 & Hst & Hf2) HK2]".
    iApply (wp_op_field_int _ _ _ _ false with "[$Hf2 $Hst Hf1 HK2]"); [exact Hth|].
    iIntros "Hf2 Hst". iApply ("HK2" with "[%] [$Hf1 $Hst $Hf2]"); exact (ft_nop_id tu).
  Qed.

  (** 2f. Frame-preserving Iris block combinators (`_m` / `_r`): *)
  Lemma wp_block_decl_int_m (tu : translation_unit) (ρ : region)
      (x : ident) (init : Expr) (ss : list Stmt) (K : Kpred)
      (z : Z) (P Qpost : mpred) :
    type_of init = Tint ->
    (forall (addr : ptr) K_op,
       P ** (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* Qpost -* K_op (Vint z) ft)
       |-- wp_operand tu (Rbind x addr ρ) init K_op) ->
    P **
    (Forall addr : ptr,
       Qpost -* addr |-> primR Tint 1$m (Vint z) -*
       wp_block tu (Rbind x addr ρ) ss (Kdel_int addr K))
    |-- wp_block tu ρ (Sdecl [Dvar x Tint (Some init)] :: ss) K.
  Proof.
    intros Hty Hinit.
    apply (wp_block_decl_int tu ρ x init ss K _); [exact Hty|].
    intros addr Kop. iIntros "[[HP Hnext] HKop]".
    iApply (Hinit addr with "[$HP Hnext HKop]").
    iIntros (ft Hft) "HQpost".
    iApply ("HKop" $! z ft Hft).
    iIntros "Haddr". iApply ("Hnext" with "HQpost Haddr").
  Qed.

  Lemma wp_block_decl_int_r (tu : translation_unit) (ρ : region)
      (x : ident) (init : Expr) (ss : list Stmt) (K : Kpred)
      (z : Z) (P : mpred) :
    type_of init = Tint ->
    (forall (addr : ptr) K_op,
       P ** (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* P -* K_op (Vint z) ft)
       |-- wp_operand tu (Rbind x addr ρ) init K_op) ->
    P **
    (Forall addr : ptr,
       P -* addr |-> primR Tint 1$m (Vint z) -*
       wp_block tu (Rbind x addr ρ) ss (Kdel_int addr K))
    |-- wp_block tu ρ (Sdecl [Dvar x Tint (Some init)] :: ss) K.
  Proof. intros Hty Hinit. exact (wp_block_decl_int_m tu ρ x init ss K z P P Hty Hinit). Qed.

  Lemma wp_block_decl_bool_m (tu : translation_unit) (ρ : region)
      (x : ident) (init : Expr) (ss : list Stmt) (K : Kpred)
      (b : bool) (P Qpost : mpred) :
    type_of init = Tbool ->
    (forall (addr : ptr) K_op,
       P ** (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* Qpost -* K_op (Vbool b) ft)
       |-- wp_operand tu (Rbind x addr ρ) init K_op) ->
    P **
    (Forall addr : ptr,
       Qpost -* addr |-> primR Tbool 1$m (Vbool b) -*
       wp_block tu (Rbind x addr ρ) ss (Kdel_bool addr K))
    |-- wp_block tu ρ (Sdecl [Dvar x Tbool (Some init)] :: ss) K.
  Proof.
    intros Hty Hinit.
    apply (wp_block_decl_bool tu ρ x init ss K _); [exact Hty|].
    intros addr Kop. iIntros "[[HP Hnext] HKop]".
    iApply (Hinit addr with "[$HP Hnext HKop]").
    iIntros (ft Hft) "HQpost".
    iApply ("HKop" $! b ft Hft).
    iIntros "Haddr". iApply ("Hnext" with "HQpost Haddr").
  Qed.

  Lemma wp_block_decl_bool_r (tu : translation_unit) (ρ : region)
      (x : ident) (init : Expr) (ss : list Stmt) (K : Kpred)
      (b : bool) (P : mpred) :
    type_of init = Tbool ->
    (forall (addr : ptr) K_op,
       P ** (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* P -* K_op (Vbool b) ft)
       |-- wp_operand tu (Rbind x addr ρ) init K_op) ->
    P **
    (Forall addr : ptr,
       P -* addr |-> primR Tbool 1$m (Vbool b) -*
       wp_block tu (Rbind x addr ρ) ss (Kdel_bool addr K))
    |-- wp_block tu ρ (Sdecl [Dvar x Tbool (Some init)] :: ss) K.
  Proof. intros Hty Hinit. exact (wp_block_decl_bool_m tu ρ x init ss K b P P Hty Hinit). Qed.

  Lemma wp_block_if_seq_r (tu : translation_unit) (ρ : region)
      (cond : Expr) (thn_ss els_ss ss : list Stmt) (K : Kpred)
      (b : bool) (P : mpred) :
    (forall K_c,
       P ** (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* P -* K_c (Vbool b) ft)
       |-- wp_operand tu ρ cond K_c) ->
    P **
    bi_and ([| b = true |] -* P -* wp_block tu ρ thn_ss (Kseq (wp_block tu ρ ss) K))
           ([| b = false |] -* P -* wp_block tu ρ els_ss (Kseq (wp_block tu ρ ss) K))
    |-- wp_block tu ρ (Sif None None cond (Sseq thn_ss) (Sseq els_ss) :: ss) K.
  Proof.
    intros Hc.
    set (B := bi_and ([| b = true |] -* P -* wp_block tu ρ thn_ss (Kseq (wp_block tu ρ ss) K))
                     ([| b = false |] -* P -* wp_block tu ρ els_ss (Kseq (wp_block tu ρ ss) K))).
    apply (wp_block_if tu ρ cond (Sseq thn_ss) (Sseq els_ss) ss K b (P ** B) (P ** B)).
    - intros Kc. iIntros "[[HP Hbr] HKc]".
      iApply (Hc with "[$HP Hbr HKc]").
      iIntros (ft Hft) "HP". iApply ("HKc" with "[%] [$HP $Hbr]"); exact Hft.
    - intros Hb. unfold B. iIntros "[HP [Hthn _]]". iApply wp_seq. iApply ("Hthn" $! Hb with "HP").
    - intros Hb. unfold B. iIntros "[HP [_ Hels]]". iApply wp_seq. iApply ("Hels" $! Hb with "HP").
  Qed.

  Lemma wp_block_if_then_r (tu : translation_unit) (ρ : region)
      (cond : Expr) (thn_ss ss : list Stmt) (K : Kpred)
      (b : bool) (P : mpred) :
    (forall K_c,
       P ** (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* P -* K_c (Vbool b) ft)
       |-- wp_operand tu ρ cond K_c) ->
    P **
    bi_and ([| b = true |] -* P -* wp_block tu ρ thn_ss (Kseq (wp_block tu ρ ss) K))
           ([| b = false |] -* P -* wp_block tu ρ ss K)
    |-- wp_block tu ρ (Sif None None cond (Sseq thn_ss) (Sseq []) :: ss) K.
  Proof.
    intros Hc. iIntros "[HP Hbr]".
    iApply (wp_block_if_seq_r tu ρ cond thn_ss [] ss K b P Hc with "[$HP Hbr]").
    iSplit.
    - iDestruct "Hbr" as "[Hthn _]". iExact "Hthn".
    - iDestruct "Hbr" as "[_ Hels]". iIntros (Hb) "HP".
      iApply wp_block_nil. iApply Kseq_elim_normal. iApply ("Hels" $! Hb with "HP").
  Qed.

  Lemma wp_block_return_int_r (tu : translation_unit) (ρ : region)
      (e : Expr) (ss : list Stmt) (K : Kpred) (z : Z) (P : mpred) :
    get_return_type ρ = Tint -> type_of e = Tint ->
    (forall K_e,
       P ** (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* P -* K_e (Vint z) ft)
       |-- wp_operand tu ρ e K_e) ->
    P ** (Forall rp : ptr, P -* rp |-> primR Tint 1$m (Vint z) -* K (ReturnVal rp))
    |-- wp_block tu ρ (Sreturn (Some e) :: ss) K.
  Proof.
    intros Hrty Hty He.
    apply (wp_block_return_int tu ρ e ss K z _); [exact Hrty | exact Hty |].
    intros Ke. iIntros "[[HP HK] HKe]".
    iApply (He with "[$HP HK HKe]").
    iIntros (ft Hft) "HP". iApply ("HKe" with "[%]"); [exact Hft|].
    iIntros (rp) "Hrp". iApply ("HK" with "HP Hrp").
  Qed.

  Lemma wp_block_return_bool_r (tu : translation_unit) (ρ : region)
      (e : Expr) (ss : list Stmt) (K : Kpred) (b : bool) (P : mpred) :
    get_return_type ρ = Tbool -> type_of e = Tbool ->
    (forall K_e,
       P ** (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* P -* K_e (Vbool b) ft)
       |-- wp_operand tu ρ e K_e) ->
    P ** (Forall rp : ptr, P -* rp |-> primR Tbool 1$m (Vbool b) -* K (ReturnVal rp))
    |-- wp_block tu ρ (Sreturn (Some e) :: ss) K.
  Proof.
    intros Hrty Hty He.
    apply (wp_block_return_bool tu ρ e ss K b _); [exact Hrty | exact Hty |].
    intros Ke. iIntros "[[HP HK] HKe]".
    iApply (He with "[$HP HK HKe]").
    iIntros (ft Hft) "HP". iApply ("HKe" with "[%]"); [exact Hft|].
    iIntros (rp) "Hrp". iApply ("HK" with "HP Hrp").
  Qed.

  Lemma wp_block_assign_local_int_r (tu : translation_unit) (ρ : region)
      (x : ident) (rhs : Expr) (ss : list Stmt) (K : Kpred)
      (addr : ptr) (old_z new_z : Z) (P : mpred) :
    language_version tu = lang_version.Cpp17 ->
    _local ρ x = addr ->
    (forall K_r,
       (addr |-> primR Tint 1$m (Vint old_z) ** P) **
       (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -*
          (addr |-> primR Tint 1$m (Vint old_z) ** P) -* K_r (Vint new_z) ft)
       |-- wp_operand tu ρ rhs K_r) ->
    addr |-> primR Tint 1$m (Vint old_z) ** P **
    (addr |-> primR Tint 1$m (Vint new_z) -* P -* wp_block tu ρ ss K)
    |-- wp_block tu ρ (Sexpr (Eassign (Evar x Tint) rhs Tint) :: ss) K.
  Proof.
    intros Hver Hloc Hrhs.
    set (Nxt := (addr |-> primR Tint 1$m (Vint new_z) -* P -* wp_block tu ρ ss K)%I).
    apply (wp_block_assign_local_int tu ρ x rhs ss K addr old_z new_z (P ** Nxt) (P ** Nxt));
      [exact Hver | exact Hloc | |].
    - intros Kr. iIntros "(Haddr & [HP Hnext] & HKr)".
      iApply (Hrhs with "[$Haddr $HP Hnext HKr]").
      iIntros (ft Hft) "[Haddr HP]".
      iApply ("HKr" with "[%] Haddr [$HP $Hnext]"); exact Hft.
    - unfold Nxt. iIntros "(Haddr & HP & Hnext)". iApply ("Hnext" with "Haddr HP").
  Qed.

  Lemma wp_block_assign_local_bool_r (tu : translation_unit) (ρ : region)
      (x : ident) (rhs : Expr) (ss : list Stmt) (K : Kpred)
      (addr : ptr) (old_b new_b : bool) (P : mpred) :
    language_version tu = lang_version.Cpp17 ->
    _local ρ x = addr ->
    (forall K_r,
       (addr |-> primR Tbool 1$m (Vbool old_b) ** P) **
       (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -*
          (addr |-> primR Tbool 1$m (Vbool old_b) ** P) -* K_r (Vbool new_b) ft)
       |-- wp_operand tu ρ rhs K_r) ->
    addr |-> primR Tbool 1$m (Vbool old_b) ** P **
    (addr |-> primR Tbool 1$m (Vbool new_b) -* P -* wp_block tu ρ ss K)
    |-- wp_block tu ρ (Sexpr (Eassign (Evar x Tbool) rhs Tbool) :: ss) K.
  Proof.
    intros Hver Hloc Hrhs.
    set (Nxt := (addr |-> primR Tbool 1$m (Vbool new_b) -* P -* wp_block tu ρ ss K)%I).
    apply (wp_block_assign_local_bool tu ρ x rhs ss K addr old_b new_b (P ** Nxt) (P ** Nxt));
      [exact Hver | exact Hloc | |].
    - intros Kr. iIntros "(Haddr & [HP Hnext] & HKr)".
      iApply (Hrhs with "[$Haddr $HP Hnext HKr]").
      iIntros (ft Hft) "[Haddr HP]".
      iApply ("HKr" with "[%] Haddr [$HP $Hnext]"); exact Hft.
    - unfold Nxt. iIntros "(Haddr & HP & Hnext)". iApply ("Hnext" with "Haddr HP").
  Qed.

  Lemma wp_block_assign_field_int_r (tu : translation_unit) (ρ : region)
      (cls : globname) (fnm : PrimString.string) (rhs : Expr)
      (ss : list Stmt) (K : Kpred)
      (this : ptr) (qs : Qp) (old_z new_z : Z) (P : mpred) :
    language_version tu = lang_version.Cpp17 ->
    _this ρ = this ->
    (forall K_r,
       (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint 1$m (Vint old_z) **
        this |-> structR cls qs$m ** P) **
       (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -*
          (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint 1$m (Vint old_z) **
           this |-> structR cls qs$m ** P) -* K_r (Vint new_z) ft)
       |-- wp_operand tu ρ rhs K_r) ->
    this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint 1$m (Vint old_z) **
    this |-> structR cls qs$m ** P **
    (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint 1$m (Vint new_z) -*
     this |-> structR cls qs$m -* P -* wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Eassign
            (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id fnm) false Tint)
            rhs Tint) :: ss) K.
  Proof.
    intros Hver Hthis Hrhs.
    set (Nxt := (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint 1$m (Vint new_z) -*
                 this |-> structR cls qs$m -* P -* wp_block tu ρ ss K)%I).
    apply (wp_block_assign_field_int tu ρ cls fnm rhs ss K this qs old_z new_z (P ** Nxt) (P ** Nxt));
      [exact Hver | exact Hthis | |].
    - intros Kr. iIntros "(Hf & Hst & [HP Hnext] & HKr)".
      iApply (Hrhs with "[$Hf $Hst $HP Hnext HKr]").
      iIntros (ft Hft) "(Hf & Hst & HP)".
      iApply ("HKr" with "[%] Hf Hst [$HP $Hnext]"); exact Hft.
    - unfold Nxt. iIntros "(Hf & Hst & HP & Hnext)". iApply ("Hnext" with "Hf Hst HP").
  Qed.

  Lemma wp_block_assign_field_bool_r (tu : translation_unit) (ρ : region)
      (cls : globname) (fnm : PrimString.string) (rhs : Expr)
      (ss : list Stmt) (K : Kpred)
      (this : ptr) (qs : Qp) (old_b new_b : bool) (P : mpred) :
    language_version tu = lang_version.Cpp17 ->
    _this ρ = this ->
    (forall K_r,
       (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tbool 1$m (Vbool old_b) **
        this |-> structR cls qs$m ** P) **
       (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -*
          (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tbool 1$m (Vbool old_b) **
           this |-> structR cls qs$m ** P) -* K_r (Vbool new_b) ft)
       |-- wp_operand tu ρ rhs K_r) ->
    this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tbool 1$m (Vbool old_b) **
    this |-> structR cls qs$m ** P **
    (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tbool 1$m (Vbool new_b) -*
     this |-> structR cls qs$m -* P -* wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Eassign
            (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id fnm) false Tbool)
            rhs Tbool) :: ss) K.
  Proof.
    intros Hver Hthis Hrhs.
    set (Nxt := (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tbool 1$m (Vbool new_b) -*
                 this |-> structR cls qs$m -* P -* wp_block tu ρ ss K)%I).
    apply (wp_block_assign_field_bool tu ρ cls fnm rhs ss K this qs old_b new_b (P ** Nxt) (P ** Nxt));
      [exact Hver | exact Hthis | |].
    - intros Kr. iIntros "(Hf & Hst & [HP Hnext] & HKr)".
      iApply (Hrhs with "[$Hf $Hst $HP Hnext HKr]").
      iIntros (ft Hft) "(Hf & Hst & HP)".
      iApply ("HKr" with "[%] Hf Hst [$HP $Hnext]"); exact Hft.
    - unfold Nxt. iIntros "(Hf & Hst & HP & Hnext)". iApply ("Hnext" with "Hf Hst HP").
  Qed.

  Lemma wp_block_assign_arr_int_r (tu : translation_unit) (ρ : region)
      (cls : globname) (arr_nm : PrimString.string) (idx_e rhs : Expr)
      (ss : list Stmt) (K : Kpred)
      (this arr_p : ptr) (qf qs : Qp) (xs : list Z) (idx old_z new_z : Z)
      (P : mpred) :
    language_version tu = lang_version.Cpp17 ->
    _this ρ = this ->
    decltype.of_expr idx_e = Some Tint ->
    0 <= idx ->
    xs !! Z.to_nat idx = Some old_z ->
    (forall K_r,
       (this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
        arr_p |-> arrayR Tint (fun x => primR Tint 1$m (Vint x)) xs **
        this |-> structR cls qs$m ** P) **
       (Forall ft_r : FreeTemps.t, [| ft_nop tu ft_r |] -*
          (this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
           arr_p |-> arrayR Tint (fun x => primR Tint 1$m (Vint x)) xs **
           this |-> structR cls qs$m ** P) -* K_r (Vint new_z) ft_r)
       |-- wp_operand tu ρ rhs K_r) ->
    (forall K_i,
       P ** (Forall ft_i : FreeTemps.t, [| ft_nop tu ft_i |] -* P -* K_i (Vint idx) ft_i)
       |-- wp_operand tu ρ idx_e K_i) ->
    this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
    arr_p |-> arrayR Tint (fun x => primR Tint 1$m (Vint x)) xs **
    this |-> structR cls qs$m ** P **
    (this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) -*
     arr_p |-> arrayR Tint (fun x => primR Tint 1$m (Vint x)) (<[Z.to_nat idx := new_z]> xs) -*
     this |-> structR cls qs$m -* P -* wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Eassign
            (Esubscript
              (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id arr_nm) false (Tptr Tint)))
              idx_e Tint)
            rhs Tint) :: ss) K.
  Proof.
    intros Hver Hthis Hty_i Hge Hlook Hrhs Hidx.
    set (Nxt := (this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) -*
                 arr_p |-> arrayR Tint (fun x => primR Tint 1$m (Vint x)) (<[Z.to_nat idx := new_z]> xs) -*
                 this |-> structR cls qs$m -* P -* wp_block tu ρ ss K)%I).
    apply (wp_block_assign_arr_int tu ρ cls arr_nm idx_e rhs ss K this arr_p qf qs xs idx old_z new_z (P ** Nxt) (P ** Nxt));
      [exact Hver | exact Hthis | exact Hty_i | exact Hge | exact Hlook | | |].
    - intros Kr. iIntros "(Hfp & Harr & Hst & [HP Hnext] & HKr)".
      iApply (Hrhs with "[$Hfp $Harr $Hst $HP Hnext HKr]").
      iIntros (ft Hft) "(Hfp & Harr & Hst & HP)".
      iApply ("HKr" with "[%] Hfp Harr Hst [$HP $Hnext]"); exact Hft.
    - intros Ki. iIntros "[[HP Hnext] HKi]".
      iApply (Hidx with "[$HP Hnext HKi]").
      iIntros (ft Hft) "HP". iApply ("HKi" with "[%] [$HP $Hnext]"); exact Hft.
    - unfold Nxt. iIntros "(Hfp & Harr & Hst & HP & Hnext)". iApply ("Hnext" with "Hfp Harr Hst HP").
  Qed.

  Lemma wp_block_expr_m (tu : translation_unit) (ρ : region)
      (e : Expr) (ss : list Stmt) (K : Kpred)
      (v : val) (P Qpost : mpred) :
    valcat_of e = Prvalue ->
    is_value_type (type_of e) = true ->
    (forall K_e,
       P ** (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* Qpost -* K_e v ft)
       |-- wp_operand tu ρ e K_e) ->
    P ** (Qpost -* wp_block tu ρ ss K)
    |-- wp_block tu ρ (Sexpr e :: ss) K.
  Proof.
    intros Hvc Hvt He.
    set (Nxt := (Qpost -* wp_block tu ρ ss K)%I).
    apply (wp_block_expr_prval_val tu ρ e ss K v (P ** Nxt) (Qpost ** Nxt));
      [exact Hvc | exact Hvt | |].
    - intros Ke. iIntros "[[HP Hnext] HKe]".
      iApply (He with "[$HP Hnext HKe]").
      iIntros (ft Hft) "HQpost". iApply ("HKe" with "[%] [$HQpost $Hnext]"); exact Hft.
    - unfold Nxt. iIntros "[HQpost Hnext]". iApply ("Hnext" with "HQpost").
  Qed.

  (** 2g. Zero-subgoal 3-address ANF declaration & assignment combinators: *)
  Lemma wp_decl_int_const (tu : translation_unit) (ρ : region)
      (x : ident) (ss : list Stmt) (K : Kpred) (c : Z) :
    int_bound c ->
    (Forall addr : ptr,
       addr |-> primR Tint 1$m (Vint c) -*
       wp_block tu (Rbind x addr ρ) ss (Kdel_int addr K))
    |-- wp_block tu ρ (Sdecl [Dvar x Tint (Some (Eint c Tint))] :: ss) K.
  Proof.
    intros Hc. iIntros "Hnext".
    iApply (wp_block_decl_int_r tu ρ x (Eint c Tint) ss K c emp);
      [reflexivity | intros ? ?; apply wp_op_int_ft; exact Hc |].
    iSplitR; [done | iIntros (addr) "_ Ha"; iApply ("Hnext" with "Ha")].
  Qed.

  Lemma wp_decl_int_neg_const (tu : translation_unit) (ρ : region)
      (x : ident) (ss : list Stmt) (K : Kpred) (c : Z) :
    int_bound c -> int_bound (-c) ->
    (Forall addr : ptr,
       addr |-> primR Tint 1$m (Vint (-c)) -*
       wp_block tu (Rbind x addr ρ) ss (Kdel_int addr K))
    |-- wp_block tu ρ (Sdecl [Dvar x Tint (Some (Eunop Uminus (Eint c Tint) Tint))] :: ss) K.
  Proof.
    intros Hc Hnc. iIntros "Hnext".
    iApply (wp_block_decl_int_r tu ρ x _ ss K (-c) emp);
      [reflexivity |
       intros ? ?; apply (wp_op_neg_int_ft tu _ (Eint c Tint) c emp);
         [reflexivity | exact Hc | exact Hnc | intros ?; apply wp_op_int_ft; exact Hc] |].
    iSplitR; [done | iIntros (addr) "_ Ha"; iApply ("Hnext" with "Ha")].
  Qed.

  Lemma wp_decl_bool_const (tu : translation_unit) (ρ : region)
      (x : ident) (ss : list Stmt) (K : Kpred) (b : bool) :
    (Forall addr : ptr,
       addr |-> primR Tbool 1$m (Vbool b) -*
       wp_block tu (Rbind x addr ρ) ss (Kdel_bool addr K))
    |-- wp_block tu ρ (Sdecl [Dvar x Tbool (Some (Ebool b))] :: ss) K.
  Proof.
    iIntros "Hnext".
    iApply (wp_block_decl_bool_r tu ρ x (Ebool b) ss K b emp);
      [reflexivity | intros ? ?; apply wp_op_bool_ft |].
    iSplitR; [done | iIntros (addr) "_ Ha"; iApply ("Hnext" with "Ha")].
  Qed.

  Lemma wp_decl_int_field (tu : translation_unit) (ρ : region)
      (x : ident) (cls : globname) (fnm : PrimString.string)
      (ss : list Stmt) (K : Kpred) (this : ptr) (qf qs : Qp) (z : Z) :
    _this ρ = this ->
    this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint z) **
    this |-> structR cls qs$m **
    (Forall addr : ptr,
       this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint z) -*
       this |-> structR cls qs$m -*
       addr |-> primR Tint 1$m (Vint z) -*
       wp_block tu (Rbind x addr ρ) ss (Kdel_int addr K))
    |-- wp_block tu ρ
          (Sdecl [Dvar x Tint
            (Some (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id fnm) false Tint)))] :: ss) K.
  Proof.
    intros Hth. iIntros "(Hf & Hst & Hnext)".
    iApply (wp_block_decl_int_r tu ρ x _ ss K z
              (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint z) **
               this |-> structR cls qs$m)
              with "[$Hf $Hst Hnext]");
      [reflexivity | intros ? ?; apply (wp_op_field_int_only _ _ cls fnm false); exact Hth |].
    iIntros (addr) "[Hf Hst] Ha". iApply ("Hnext" with "Hf Hst Ha").
  Qed.

  Lemma wp_decl_int_arr (tu : translation_unit) (ρ : region)
      (x : ident) (cls : globname) (arr_nm : PrimString.string) (idx_nm : ident)
      (is_const : bool) (ss : list Stmt) (K : Kpred)
      (this arr_p idx_p : ptr) (qf qa qi qs : Qp) (xs : list Z) (idx z : Z) :
    x <> idx_nm ->
    _this ρ = this ->
    _local ρ idx_nm = idx_p ->
    0 <= idx ->
    xs !! Z.to_nat idx = Some z ->
    this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
    arr_p |-> arrayR Tint (fun w => primR Tint qa$m (Vint w)) xs **
    idx_p |-> primR Tint qi$m (Vint idx) **
    this |-> structR cls qs$m **
    (Forall addr : ptr,
       this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) -*
       arr_p |-> arrayR Tint (fun w => primR Tint qa$m (Vint w)) xs -*
       idx_p |-> primR Tint qi$m (Vint idx) -*
       this |-> structR cls qs$m -*
       addr |-> primR Tint 1$m (Vint z) -*
       wp_block tu (Rbind x addr ρ) ss (Kdel_int addr K))
    |-- wp_block tu ρ
          (Sdecl [Dvar x Tint
            (Some (Ecast Cl2r (Esubscript
              (Ecast Cl2r (Emember true
                (Ethis (Tptr (if is_const then Tconst (Tnamed cls) else Tnamed cls)))
                (field_name.Id arr_nm) false (Tptr Tint)))
              (Ecast Cl2r (Evar idx_nm Tint)) Tint)))] :: ss) K.
  Proof.
    intros Hne Hth Hloc Hge Hlook.
    iIntros "(Hfp & Harr & Hidx & Hst & Hnext)".
    iApply (wp_block_decl_int_r tu ρ x _ ss K z
              (this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
               arr_p |-> arrayR Tint (fun w => primR Tint qa$m (Vint w)) xs **
               idx_p |-> primR Tint qi$m (Vint idx) **
               this |-> structR cls qs$m)
              with "[$Hfp $Harr $Hidx $Hst Hnext]").
    - destruct is_const; reflexivity.
    - intros addr Kop.
      apply (wp_op_arr_local_int_ft tu (Rbind x addr ρ) cls arr_nm idx_nm is_const this arr_p idx_p qf qa qi qs xs idx z).
      + exact Hth.
      + unfold _local in *; cbn [get_location]; case_decide; [congruence | exact Hloc].
      + exact Hge.
      + exact Hlook.
    - iIntros (addr) "(Hfp & Harr & Hidx & Hst) Ha".
      iApply ("Hnext" with "Hfp Harr Hidx Hst Ha").
  Qed.

  Lemma wp_decl_int_arr_const (tu : translation_unit) (ρ : region)
      (x : ident) (cls : globname) (arr_nm : PrimString.string)
      (is_const : bool) (ss : list Stmt) (K : Kpred)
      (this arr_p : ptr) (qf qa qs : Qp) (xs : list Z) (idx z : Z) :
    _this ρ = this ->
    0 <= idx -> int_bound idx ->
    xs !! Z.to_nat idx = Some z ->
    this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
    arr_p |-> arrayR Tint (fun w => primR Tint qa$m (Vint w)) xs **
    this |-> structR cls qs$m **
    (Forall addr : ptr,
       this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) -*
       arr_p |-> arrayR Tint (fun w => primR Tint qa$m (Vint w)) xs -*
       this |-> structR cls qs$m -*
       addr |-> primR Tint 1$m (Vint z) -*
       wp_block tu (Rbind x addr ρ) ss (Kdel_int addr K))
    |-- wp_block tu ρ
          (Sdecl [Dvar x Tint
            (Some (Ecast Cl2r (Esubscript
              (Ecast Cl2r (Emember true
                (Ethis (Tptr (if is_const then Tconst (Tnamed cls) else Tnamed cls)))
                (field_name.Id arr_nm) false (Tptr Tint)))
              (Eint idx Tint) Tint)))] :: ss) K.
  Proof.
    intros Hth Hge Hib Hlook. iIntros "(Hfp & Harr & Hst & Hnext)".
    iApply (wp_block_decl_int_r tu ρ x _ ss K z
              (this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
               arr_p |-> arrayR Tint (fun w => primR Tint qa$m (Vint w)) xs **
               this |-> structR cls qs$m)
              with "[$Hfp $Harr $Hst Hnext]");
      [destruct is_const; reflexivity | intros ? ?; apply wp_op_arr_const_int_ft; assumption |].
    iIntros (addr) "(Hfp & Harr & Hst) Ha". iApply ("Hnext" with "Hfp Harr Hst Ha").
  Qed.

  Lemma wp_decl_int_op_var_const (tu : translation_unit) (ρ : region)
      (x y : ident) (op : BinOp) (ss : list Stmt) (K : Kpred)
      (y_p : ptr) (qy : Qp) (zy c res : Z) :
    x <> y ->
    _local ρ y = y_p ->
    int_bound zy -> int_bound c -> int_bound res ->
    match op with Badd => res = zy + c | Bsub => res = zy - c | Bmul => res = zy * c | Bdiv => c <> 0 /\ res = Z.quot zy c | _ => False end ->
    y_p |-> primR Tint qy$m (Vint zy) **
    (Forall addr : ptr,
       y_p |-> primR Tint qy$m (Vint zy) -*
       addr |-> primR Tint 1$m (Vint res) -*
       wp_block tu (Rbind x addr ρ) ss (Kdel_int addr K))
    |-- wp_block tu ρ
          (Sdecl [Dvar x Tint (Some (Ebinop op (Ecast Cl2r (Evar y Tint)) (Eint c Tint) Tint))] :: ss) K.
  Proof.
    intros Hne Hloc Hy Hc Hr Hop. iIntros "[Hy Hnext]".
    iApply (wp_block_decl_int_r tu ρ x _ ss K res (y_p |-> primR Tint qy$m (Vint zy)) with "[$Hy Hnext]").
    - destruct op; try contradiction; reflexivity.
    - intros addr Kop.
      apply (wp_op_bin_int tu (Rbind x addr ρ) op _ _ zy c res (y_p |-> primR Tint qy$m (Vint zy)));
        [reflexivity | reflexivity | exact Hy | exact Hc | exact Hr | exact Hop | |
         intros K2; apply wp_op_int_ft; exact Hc].
      intros K1; apply wp_op_local_int_only.
      unfold _local in *; cbn [get_location]; case_decide; [congruence | exact Hloc].
    - iIntros (addr) "Hy Ha". iApply ("Hnext" with "Hy Ha").
  Qed.

  Lemma wp_decl_int_op_field_const (tu : translation_unit) (ρ : region)
      (x : ident) (cls : globname) (fnm : PrimString.string) (op : BinOp)
      (ss : list Stmt) (K : Kpred) (this : ptr) (qf qs : Qp) (zf c res : Z) :
    _this ρ = this ->
    int_bound zf -> int_bound c -> int_bound res ->
    match op with Badd => res = zf + c | Bsub => res = zf - c | Bmul => res = zf * c | Bdiv => c <> 0 /\ res = Z.quot zf c | _ => False end ->
    this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint zf) **
    this |-> structR cls qs$m **
    (Forall addr : ptr,
       this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint zf) -*
       this |-> structR cls qs$m -*
       addr |-> primR Tint 1$m (Vint res) -*
       wp_block tu (Rbind x addr ρ) ss (Kdel_int addr K))
    |-- wp_block tu ρ
          (Sdecl [Dvar x Tint
            (Some (Ebinop op
              (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id fnm) false Tint))
              (Eint c Tint) Tint))] :: ss) K.
  Proof.
    intros Hth Hzf Hc Hr Hop. iIntros "(Hf & Hst & Hnext)".
    iApply (wp_block_decl_int_r tu ρ x _ ss K res
              (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint zf) **
               this |-> structR cls qs$m)
              with "[$Hf $Hst Hnext]").
    - destruct op; try contradiction; reflexivity.
    - intros addr Kop.
      apply (wp_op_bin_int tu (Rbind x addr ρ) op _ _ zf c res _);
        [reflexivity | reflexivity | exact Hzf | exact Hc | exact Hr | exact Hop |
         intros K1; apply (wp_op_field_int_only _ _ cls fnm false); exact Hth |
         intros K2; apply wp_op_int_ft; exact Hc].
    - iIntros (addr) "[Hf Hst] Ha". iApply ("Hnext" with "Hf Hst Ha").
  Qed.

  Lemma wp_decl_int_op_const_field (tu : translation_unit) (ρ : region)
      (x : ident) (cls : globname) (fnm : PrimString.string) (op : BinOp)
      (ss : list Stmt) (K : Kpred) (this : ptr) (qf qs : Qp) (c zf res : Z) :
    _this ρ = this ->
    int_bound c -> int_bound zf -> int_bound res ->
    match op with Badd => res = c + zf | Bsub => res = c - zf | Bmul => res = c * zf | Bdiv => zf <> 0 /\ res = Z.quot c zf | _ => False end ->
    this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint zf) **
    this |-> structR cls qs$m **
    (Forall addr : ptr,
       this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint zf) -*
       this |-> structR cls qs$m -*
       addr |-> primR Tint 1$m (Vint res) -*
       wp_block tu (Rbind x addr ρ) ss (Kdel_int addr K))
    |-- wp_block tu ρ
          (Sdecl [Dvar x Tint
            (Some (Ebinop op (Eint c Tint)
              (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id fnm) false Tint))
              Tint))] :: ss) K.
  Proof.
    intros Hth Hc Hzf Hr Hop. iIntros "(Hf & Hst & Hnext)".
    iApply (wp_block_decl_int_r tu ρ x _ ss K res
              (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint zf) **
               this |-> structR cls qs$m)
              with "[$Hf $Hst Hnext]").
    - destruct op; try contradiction; reflexivity.
    - intros addr Kop.
      apply (wp_op_bin_int tu (Rbind x addr ρ) op _ _ c zf res _);
        [reflexivity | reflexivity | exact Hc | exact Hzf | exact Hr | exact Hop |
         intros K1; apply wp_op_int_ft; exact Hc |
         intros K2; apply (wp_op_field_int_only _ _ cls fnm false); exact Hth].
    - iIntros (addr) "[Hf Hst] Ha". iApply ("Hnext" with "Hf Hst Ha").
  Qed.

  Lemma wp_decl_int_op_vars (tu : translation_unit) (ρ : region)
      (x y1 y2 : ident) (op : BinOp) (ss : list Stmt) (K : Kpred)
      (p1 p2 : ptr) (q1 q2 : Qp) (z1 z2 res : Z) :
    x <> y1 -> x <> y2 ->
    _local ρ y1 = p1 -> _local ρ y2 = p2 ->
    int_bound z1 -> int_bound z2 -> int_bound res ->
    match op with Badd => res = z1 + z2 | Bsub => res = z1 - z2 | Bmul => res = z1 * z2 | Bdiv => z2 <> 0 /\ res = Z.quot z1 z2 | _ => False end ->
    p1 |-> primR Tint q1$m (Vint z1) **
    p2 |-> primR Tint q2$m (Vint z2) **
    (Forall addr : ptr,
       p1 |-> primR Tint q1$m (Vint z1) -*
       p2 |-> primR Tint q2$m (Vint z2) -*
       addr |-> primR Tint 1$m (Vint res) -*
       wp_block tu (Rbind x addr ρ) ss (Kdel_int addr K))
    |-- wp_block tu ρ
          (Sdecl [Dvar x Tint
            (Some (Ebinop op (Ecast Cl2r (Evar y1 Tint)) (Ecast Cl2r (Evar y2 Tint)) Tint))] :: ss) K.
  Proof.
    intros Hne1 Hne2 Hl1 Hl2 Hz1 Hz2 Hr Hop. iIntros "(Hp1 & Hp2 & Hnext)".
    iApply (wp_block_decl_int_r tu ρ x _ ss K res
              (p1 |-> primR Tint q1$m (Vint z1) ** p2 |-> primR Tint q2$m (Vint z2))
              with "[$Hp1 $Hp2 Hnext]").
    - destruct op; try contradiction; reflexivity.
    - intros addr Kop.
      assert (Hl1' : _local (Rbind x addr ρ) y1 = p1) by
        (unfold _local in *; cbn [get_location]; case_decide; [congruence | exact Hl1]).
      assert (Hl2' : _local (Rbind x addr ρ) y2 = p2) by
        (unfold _local in *; cbn [get_location]; case_decide; [congruence | exact Hl2]).
      apply (wp_op_bin_int tu (Rbind x addr ρ) op _ _ z1 z2 res _);
        [reflexivity | reflexivity | exact Hz1 | exact Hz2 | exact Hr | exact Hop |
         intros K1; apply (wp_op_local_int_ft _ _ y1 p1 q1 z1 _); exact Hl1' |].
      intros K2. iIntros "[[Hp1 Hp2] HK2]".
      iApply (wp_op_local_int with "[$Hp2 Hp1 HK2]"); [exact Hl2'|].
      iIntros "Hp2". iApply ("HK2" with "[%] [$Hp1 $Hp2]"); exact (ft_nop_id tu).
    - iIntros (addr) "[Hp1 Hp2] Ha". iApply ("Hnext" with "Hp1 Hp2 Ha").
  Qed.

  Lemma wp_decl_int_op_fields (tu : translation_unit) (ρ : region)
      (x : ident) (cls : globname) (fnm1 fnm2 : PrimString.string) (op : BinOp)
      (ss : list Stmt) (K : Kpred) (this : ptr) (q1 q2 qs : Qp) (z1 z2 res : Z) :
    _this ρ = this ->
    int_bound z1 -> int_bound z2 -> int_bound res ->
    match op with Badd => res = z1 + z2 | Bsub => res = z1 - z2 | Bmul => res = z1 * z2 | Bdiv => z2 <> 0 /\ res = Z.quot z1 z2 | _ => False end ->
    this ,, _field (Field cls (field_name.Id fnm1)) |-> primR Tint q1$m (Vint z1) **
    this |-> structR cls qs$m **
    this ,, _field (Field cls (field_name.Id fnm2)) |-> primR Tint q2$m (Vint z2) **
    (Forall addr : ptr,
       this ,, _field (Field cls (field_name.Id fnm1)) |-> primR Tint q1$m (Vint z1) -*
       this |-> structR cls qs$m -*
       this ,, _field (Field cls (field_name.Id fnm2)) |-> primR Tint q2$m (Vint z2) -*
       addr |-> primR Tint 1$m (Vint res) -*
       wp_block tu (Rbind x addr ρ) ss (Kdel_int addr K))
    |-- wp_block tu ρ
          (Sdecl [Dvar x Tint
            (Some (Ebinop op
              (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id fnm1) false Tint))
              (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id fnm2) false Tint))
              Tint))] :: ss) K.
  Proof.
    intros Hth Hz1 Hz2 Hr Hop. iIntros "(Hf1 & Hst & Hf2 & Hnext)".
    iApply (wp_block_decl_int_r tu ρ x _ ss K res
              (this ,, _field (Field cls (field_name.Id fnm1)) |-> primR Tint q1$m (Vint z1) **
               this |-> structR cls qs$m **
               this ,, _field (Field cls (field_name.Id fnm2)) |-> primR Tint q2$m (Vint z2))
              with "[$Hf1 $Hst $Hf2 Hnext]").
    - destruct op; try contradiction; reflexivity.
    - intros addr Kop.
      apply (wp_op_bin_int tu (Rbind x addr ρ) op _ _ z1 z2 res _);
        [reflexivity | reflexivity | exact Hz1 | exact Hz2 | exact Hr | exact Hop |
         intros K1; apply (wp_op_field_int_ft _ _ cls fnm1 false this q1 qs z1 _); exact Hth |].
      intros K2. iIntros "[(Hf1 & Hst & Hf2) HK2]".
      iApply (wp_op_field_int _ _ _ _ false with "[$Hf2 $Hst Hf1 HK2]"); [exact Hth|].
      iIntros "Hf2 Hst". iApply ("HK2" with "[%] [$Hf1 $Hst $Hf2]"); exact (ft_nop_id tu).
    - iIntros (addr) "(Hf1 & Hst & Hf2) Ha". iApply ("Hnext" with "Hf1 Hst Hf2 Ha").
  Qed.

  Lemma wp_decl_int_op_field_var (tu : translation_unit) (ρ : region)
      (x : ident) (cls : globname) (fnm : PrimString.string) (y : ident) (op : BinOp)
      (ss : list Stmt) (K : Kpred) (this py : ptr) (qf qs qy : Qp) (zf zy res : Z) :
    x <> y ->
    _this ρ = this -> _local ρ y = py ->
    int_bound zf -> int_bound zy -> int_bound res ->
    match op with Badd => res = zf + zy | Bsub => res = zf - zy | Bmul => res = zf * zy | Bdiv => zy <> 0 /\ res = Z.quot zf zy | _ => False end ->
    this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint zf) **
    this |-> structR cls qs$m **
    py |-> primR Tint qy$m (Vint zy) **
    (Forall addr : ptr,
       this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint zf) -*
       this |-> structR cls qs$m -*
       py |-> primR Tint qy$m (Vint zy) -*
       addr |-> primR Tint 1$m (Vint res) -*
       wp_block tu (Rbind x addr ρ) ss (Kdel_int addr K))
    |-- wp_block tu ρ
          (Sdecl [Dvar x Tint
            (Some (Ebinop op
              (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id fnm) false Tint))
              (Ecast Cl2r (Evar y Tint)) Tint))] :: ss) K.
  Proof.
    intros Hne Hth Hly Hzf Hzy Hr Hop. iIntros "(Hf & Hst & Hy & Hnext)".
    iApply (wp_block_decl_int_r tu ρ x _ ss K res
              (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint zf) **
               this |-> structR cls qs$m **
               py |-> primR Tint qy$m (Vint zy))
              with "[$Hf $Hst $Hy Hnext]").
    - destruct op; try contradiction; reflexivity.
    - intros addr Kop.
      assert (Hly' : _local (Rbind x addr ρ) y = py) by
        (unfold _local in *; cbn [get_location]; case_decide; [congruence | exact Hly]).
      apply (wp_op_bin_int tu (Rbind x addr ρ) op _ _ zf zy res _);
        [reflexivity | reflexivity | exact Hzf | exact Hzy | exact Hr | exact Hop |
         intros K1; apply (wp_op_field_int_ft _ _ cls fnm false this qf qs zf _); exact Hth |].
      intros K2. iIntros "[(Hf & Hst & Hy) HK2]".
      iApply (wp_op_local_int with "[$Hy Hf Hst HK2]"); [exact Hly'|].
      iIntros "Hy". iApply ("HK2" with "[%] [$Hf $Hst $Hy]"); exact (ft_nop_id tu).
    - iIntros (addr) "(Hf & Hst & Hy) Ha". iApply ("Hnext" with "Hf Hst Hy Ha").
  Qed.

  (** Zero-subgoal 3-address assignments (`wp_stmt_*`): *)
  Lemma wp_stmt_set_local_const (tu : translation_unit) (ρ : region)
      (x : ident) (ss : list Stmt) (K : Kpred) (addr : ptr) (old_z new_z : Z) :
    language_version tu = lang_version.Cpp17 ->
    _local ρ x = addr -> int_bound new_z ->
    addr |-> primR Tint 1$m (Vint old_z) **
    (addr |-> primR Tint 1$m (Vint new_z) -* wp_block tu ρ ss K)
    |-- wp_block tu ρ (Sexpr (Eassign (Evar x Tint) (Eint new_z Tint) Tint) :: ss) K.
  Proof.
    intros Hver Hloc Hc. iIntros "[Ha Hnext]".
    iApply (wp_block_assign_local_int_r tu ρ x _ ss K addr old_z new_z emp with "[$Ha Hnext]");
      [exact Hver | exact Hloc | intros ?; apply wp_op_int_ft; exact Hc |].
    iSplitR; [done | iIntros "Ha _"; iApply ("Hnext" with "Ha")].
  Qed.

  Lemma wp_stmt_set_local_var (tu : translation_unit) (ρ : region)
      (x y : ident) (ss : list Stmt) (K : Kpred)
      (px py : ptr) (qy : Qp) (old_z zy : Z) :
    language_version tu = lang_version.Cpp17 ->
    _local ρ x = px -> _local ρ y = py ->
    px |-> primR Tint 1$m (Vint old_z) **
    py |-> primR Tint qy$m (Vint zy) **
    (px |-> primR Tint 1$m (Vint zy) -*
     py |-> primR Tint qy$m (Vint zy) -* wp_block tu ρ ss K)
    |-- wp_block tu ρ (Sexpr (Eassign (Evar x Tint) (Ecast Cl2r (Evar y Tint)) Tint) :: ss) K.
  Proof.
    intros Hver Hlx Hly. iIntros "(Hx & Hy & Hnext)".
    iApply (wp_block_assign_local_int_r tu ρ x _ ss K px old_z zy
              (py |-> primR Tint qy$m (Vint zy)) with "[$Hx $Hy Hnext]");
      [exact Hver | exact Hlx | | iIntros "Hx Hy"; iApply ("Hnext" with "Hx Hy")].
    intros Kr. iIntros "[[Hx Hy] HKr]".
    iApply (wp_op_local_int with "[$Hy Hx HKr]"); [exact Hly|].
    iIntros "Hy". iApply ("HKr" with "[%] [$Hx $Hy]"); exact (ft_nop_id tu).
  Qed.

  Lemma wp_stmt_neg_local (tu : translation_unit) (ρ : region)
      (x : ident) (ss : list Stmt) (K : Kpred) (px : ptr) (z : Z) :
    language_version tu = lang_version.Cpp17 ->
    _local ρ x = px -> int_bound z -> int_bound (-z) ->
    px |-> primR Tint 1$m (Vint z) **
    (px |-> primR Tint 1$m (Vint (-z)) -* wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Eassign (Evar x Tint) (Eunop Uminus (Ecast Cl2r (Evar x Tint)) Tint) Tint) :: ss) K.
  Proof.
    intros Hver Hlx Hz Hnz. iIntros "[Hx Hnext]".
    iApply (wp_block_assign_local_int_r tu ρ x _ ss K px z (-z) emp with "[$Hx Hnext]");
      [exact Hver | exact Hlx | | iSplitR; [done | iIntros "Hx _"; iApply ("Hnext" with "Hx")]].
    intros Kr. apply (wp_op_neg_int_ft tu ρ _ z); [reflexivity | exact Hz | exact Hnz |].
    intros Ke. apply (wp_op_local_int_ft tu ρ x px 1 z emp); exact Hlx.
  Qed.

  Lemma wp_stmt_op_local_const (tu : translation_unit) (ρ : region)
      (x : ident) (op : BinOp) (ss : list Stmt) (K : Kpred)
      (px : ptr) (z c res : Z) :
    language_version tu = lang_version.Cpp17 ->
    _local ρ x = px ->
    int_bound z -> int_bound c -> int_bound res ->
    match op with Badd => res = z + c | Bsub => res = z - c | Bmul => res = z * c | Bdiv => c <> 0 /\ res = Z.quot z c | _ => False end ->
    px |-> primR Tint 1$m (Vint z) **
    (px |-> primR Tint 1$m (Vint res) -* wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Eassign (Evar x Tint)
            (Ebinop op (Ecast Cl2r (Evar x Tint)) (Eint c Tint) Tint) Tint) :: ss) K.
  Proof.
    intros Hver Hlx Hz Hc Hr Hop. iIntros "[Hx Hnext]".
    iApply (wp_block_assign_local_int_r tu ρ x _ ss K px z res emp with "[$Hx Hnext]");
      [exact Hver | exact Hlx | | iSplitR; [done | iIntros "Hx _"; iApply ("Hnext" with "Hx")]].
    intros Kr. apply (wp_op_bin_int tu ρ op _ _ z c res _);
      [reflexivity | reflexivity | exact Hz | exact Hc | exact Hr | exact Hop |
       intros K1; apply (wp_op_local_int_ft tu ρ x px 1 z emp); exact Hlx |
       intros K2; apply wp_op_int_ft; exact Hc].
  Qed.

  Lemma wp_stmt_op_local_var (tu : translation_unit) (ρ : region)
      (x y : ident) (op : BinOp) (ss : list Stmt) (K : Kpred)
      (px py : ptr) (qy : Qp) (zx zy res : Z) :
    language_version tu = lang_version.Cpp17 ->
    _local ρ x = px -> _local ρ y = py ->
    int_bound zx -> int_bound zy -> int_bound res ->
    match op with Badd => res = zx + zy | Bsub => res = zx - zy | Bmul => res = zx * zy | Bdiv => zy <> 0 /\ res = Z.quot zx zy | _ => False end ->
    px |-> primR Tint 1$m (Vint zx) **
    py |-> primR Tint qy$m (Vint zy) **
    (px |-> primR Tint 1$m (Vint res) -*
     py |-> primR Tint qy$m (Vint zy) -* wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Eassign (Evar x Tint)
            (Ebinop op (Ecast Cl2r (Evar x Tint)) (Ecast Cl2r (Evar y Tint)) Tint) Tint) :: ss) K.
  Proof.
    intros Hver Hlx Hly Hzx Hzy Hr Hop. iIntros "(Hx & Hy & Hnext)".
    iApply (wp_block_assign_local_int_r tu ρ x _ ss K px zx res
              (py |-> primR Tint qy$m (Vint zy)) with "[$Hx $Hy Hnext]");
      [exact Hver | exact Hlx | | iIntros "Hx Hy"; iApply ("Hnext" with "Hx Hy")].
    intros Kr. apply (wp_op_bin_int tu ρ op _ _ zx zy res _);
      [reflexivity | reflexivity | exact Hzx | exact Hzy | exact Hr | exact Hop |
       intros K1; apply (wp_op_local_int_ft tu ρ x px 1 zx _); exact Hlx |].
    intros K2. iIntros "[[Hx Hy] HK2]".
    iApply (wp_op_local_int with "[$Hy Hx HK2]"); [exact Hly|].
    iIntros "Hy". iApply ("HK2" with "[%] [$Hx $Hy]"); exact (ft_nop_id tu).
  Qed.

  Lemma wp_stmt_set_local_bool (tu : translation_unit) (ρ : region)
      (x : ident) (ss : list Stmt) (K : Kpred) (addr : ptr) (old_b new_b : bool) :
    language_version tu = lang_version.Cpp17 ->
    _local ρ x = addr ->
    addr |-> primR Tbool 1$m (Vbool old_b) **
    (addr |-> primR Tbool 1$m (Vbool new_b) -* wp_block tu ρ ss K)
    |-- wp_block tu ρ (Sexpr (Eassign (Evar x Tbool) (Ebool new_b) Tbool) :: ss) K.
  Proof.
    intros Hver Hloc. iIntros "[Ha Hnext]".
    iApply (wp_block_assign_local_bool_r tu ρ x _ ss K addr old_b new_b emp with "[$Ha Hnext]");
      [exact Hver | exact Hloc | intros ?; apply wp_op_bool_ft |].
    iSplitR; [done | iIntros "Ha _"; iApply ("Hnext" with "Ha")].
  Qed.

  Lemma wp_stmt_set_field_const (tu : translation_unit) (ρ : region)
      (cls : globname) (fnm : PrimString.string) (ss : list Stmt) (K : Kpred)
      (this : ptr) (qs : Qp) (old_z new_z : Z) :
    language_version tu = lang_version.Cpp17 ->
    _this ρ = this -> int_bound new_z ->
    this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint 1$m (Vint old_z) **
    this |-> structR cls qs$m **
    (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint 1$m (Vint new_z) -*
     this |-> structR cls qs$m -* wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Eassign
            (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id fnm) false Tint)
            (Eint new_z Tint) Tint) :: ss) K.
  Proof.
    intros Hver Hth Hc. iIntros "(Hf & Hst & Hnext)".
    iApply (wp_block_assign_field_int_r tu ρ cls fnm _ ss K this qs old_z new_z emp with "[$Hf $Hst Hnext]");
      [exact Hver | exact Hth | intros ?; apply wp_op_int_ft; exact Hc |].
    iSplitR; [done | iIntros "Hf Hst _"; iApply ("Hnext" with "Hf Hst")].
  Qed.

  Lemma wp_stmt_set_field_bool_const (tu : translation_unit) (ρ : region)
      (cls : globname) (fnm : PrimString.string) (ss : list Stmt) (K : Kpred)
      (this : ptr) (qs : Qp) (old_b new_b : bool) :
    language_version tu = lang_version.Cpp17 ->
    _this ρ = this ->
    this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tbool 1$m (Vbool old_b) **
    this |-> structR cls qs$m **
    (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tbool 1$m (Vbool new_b) -*
     this |-> structR cls qs$m -* wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Eassign
            (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id fnm) false Tbool)
            (Ebool new_b) Tbool) :: ss) K.
  Proof.
    intros Hver Hth. iIntros "(Hf & Hst & Hnext)".
    iApply (wp_block_assign_field_bool_r tu ρ cls fnm _ ss K this qs old_b new_b emp with "[$Hf $Hst Hnext]");
      [exact Hver | exact Hth | intros ?; apply wp_op_bool_ft |].
    iSplitR; [done | iIntros "Hf Hst _"; iApply ("Hnext" with "Hf Hst")].
  Qed.

  Lemma wp_stmt_set_field_var (tu : translation_unit) (ρ : region)
      (cls : globname) (fnm : PrimString.string) (y : ident) (ss : list Stmt) (K : Kpred)
      (this py : ptr) (qs qy : Qp) (old_z zy : Z) :
    language_version tu = lang_version.Cpp17 ->
    _this ρ = this -> _local ρ y = py ->
    this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint 1$m (Vint old_z) **
    this |-> structR cls qs$m **
    py |-> primR Tint qy$m (Vint zy) **
    (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint 1$m (Vint zy) -*
     this |-> structR cls qs$m -*
     py |-> primR Tint qy$m (Vint zy) -* wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Eassign
            (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id fnm) false Tint)
            (Ecast Cl2r (Evar y Tint)) Tint) :: ss) K.
  Proof.
    intros Hver Hth Hly. iIntros "(Hf & Hst & Hy & Hnext)".
    iApply (wp_block_assign_field_int_r tu ρ cls fnm _ ss K this qs old_z zy
              (py |-> primR Tint qy$m (Vint zy)) with "[$Hf $Hst $Hy Hnext]");
      [exact Hver | exact Hth | | iIntros "Hf Hst Hy"; iApply ("Hnext" with "Hf Hst Hy")].
    intros Kr. iIntros "[(Hf & Hst & Hy) HKr]".
    iApply (wp_op_local_int with "[$Hy Hf Hst HKr]"); [exact Hly|].
    iIntros "Hy". iApply ("HKr" with "[%] [$Hf $Hst $Hy]"); exact (ft_nop_id tu).
  Qed.

  Lemma wp_stmt_set_field_same (tu : translation_unit) (ρ : region)
      (cls : globname) (fnm1 fnm2 : PrimString.string) (ss : list Stmt) (K : Kpred)
      (this : ptr) (qs q2 : Qp) (old_z z2 : Z) :
    language_version tu = lang_version.Cpp17 ->
    _this ρ = this ->
    this ,, _field (Field cls (field_name.Id fnm1)) |-> primR Tint 1$m (Vint old_z) **
    this |-> structR cls qs$m **
    this ,, _field (Field cls (field_name.Id fnm2)) |-> primR Tint q2$m (Vint z2) **
    (this ,, _field (Field cls (field_name.Id fnm1)) |-> primR Tint 1$m (Vint z2) -*
     this |-> structR cls qs$m -*
     this ,, _field (Field cls (field_name.Id fnm2)) |-> primR Tint q2$m (Vint z2) -*
     wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Eassign
            (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id fnm1) false Tint)
            (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id fnm2) false Tint))
            Tint) :: ss) K.
  Proof.
    intros Hver Hth. iIntros "(Hf1 & Hst & Hf2 & Hnext)".
    iApply (wp_block_assign_field_int_r tu ρ cls fnm1 _ ss K this qs old_z z2
              (this ,, _field (Field cls (field_name.Id fnm2)) |-> primR Tint q2$m (Vint z2))
              with "[$Hf1 $Hst $Hf2 Hnext]");
      [exact Hver | exact Hth | | iIntros "Hf1 Hst Hf2"; iApply ("Hnext" with "Hf1 Hst Hf2")].
    intros Kr. iIntros "[(Hf1 & Hst & Hf2) HKr]".
    iApply (wp_op_field_int _ _ _ _ false with "[$Hf2 $Hst Hf1 HKr]"); [exact Hth|].
    iIntros "Hf2 Hst". iApply ("HKr" with "[%] [$Hf1 $Hst $Hf2]"); exact (ft_nop_id tu).
  Qed.

  Lemma wp_stmt_set_field_var_const (tu : translation_unit) (ρ : region)
      (cls : globname) (fnm : PrimString.string) (y : ident) (op : BinOp)
      (ss : list Stmt) (K : Kpred) (this py : ptr) (qs qy : Qp) (old_z zy c res : Z) :
    language_version tu = lang_version.Cpp17 ->
    _this ρ = this -> _local ρ y = py ->
    int_bound zy -> int_bound c -> int_bound res ->
    match op with Badd => res = zy + c | Bsub => res = zy - c | Bmul => res = zy * c | Bdiv => c <> 0 /\ res = Z.quot zy c | _ => False end ->
    this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint 1$m (Vint old_z) **
    this |-> structR cls qs$m **
    py |-> primR Tint qy$m (Vint zy) **
    (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint 1$m (Vint res) -*
     this |-> structR cls qs$m -*
     py |-> primR Tint qy$m (Vint zy) -* wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Eassign
            (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id fnm) false Tint)
            (Ebinop op (Ecast Cl2r (Evar y Tint)) (Eint c Tint) Tint) Tint) :: ss) K.
  Proof.
    intros Hver Hth Hly Hy Hc Hr Hop. iIntros "(Hf & Hst & Hy & Hnext)".
    iApply (wp_block_assign_field_int_r tu ρ cls fnm _ ss K this qs old_z res
              (py |-> primR Tint qy$m (Vint zy)) with "[$Hf $Hst $Hy Hnext]");
      [exact Hver | exact Hth | | iIntros "Hf Hst Hy"; iApply ("Hnext" with "Hf Hst Hy")].
    intros Kr. apply (wp_op_bin_int tu ρ op _ _ zy c res _);
      [reflexivity | reflexivity | exact Hy | exact Hc | exact Hr | exact Hop | |
       intros K2; apply wp_op_int_ft; exact Hc].
    intros K1. iIntros "[(Hf & Hst & Hy) HK1]".
    iApply (wp_op_local_int with "[$Hy Hf Hst HK1]"); [exact Hly|].
    iIntros "Hy". iApply ("HK1" with "[%] [$Hf $Hst $Hy]"); exact (ft_nop_id tu).
  Qed.

  Lemma wp_stmt_set_field_vars (tu : translation_unit) (ρ : region)
      (cls : globname) (fnm : PrimString.string) (y1 y2 : ident) (op : BinOp)
      (ss : list Stmt) (K : Kpred) (this p1 p2 : ptr) (qs q1 q2 : Qp) (old_z z1 z2 res : Z) :
    language_version tu = lang_version.Cpp17 ->
    _this ρ = this -> _local ρ y1 = p1 -> _local ρ y2 = p2 ->
    int_bound z1 -> int_bound z2 -> int_bound res ->
    match op with Badd => res = z1 + z2 | Bsub => res = z1 - z2 | Bmul => res = z1 * z2 | Bdiv => z2 <> 0 /\ res = Z.quot z1 z2 | _ => False end ->
    this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint 1$m (Vint old_z) **
    this |-> structR cls qs$m **
    p1 |-> primR Tint q1$m (Vint z1) **
    p2 |-> primR Tint q2$m (Vint z2) **
    (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint 1$m (Vint res) -*
     this |-> structR cls qs$m -*
     p1 |-> primR Tint q1$m (Vint z1) -*
     p2 |-> primR Tint q2$m (Vint z2) -* wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Eassign
            (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id fnm) false Tint)
            (Ebinop op (Ecast Cl2r (Evar y1 Tint)) (Ecast Cl2r (Evar y2 Tint)) Tint) Tint) :: ss) K.
  Proof.
    intros Hver Hth Hl1 Hl2 Hz1 Hz2 Hr Hop. iIntros "(Hf & Hst & Hp1 & Hp2 & Hnext)".
    iApply (wp_block_assign_field_int_r tu ρ cls fnm _ ss K this qs old_z res
              (p1 |-> primR Tint q1$m (Vint z1) ** p2 |-> primR Tint q2$m (Vint z2))
              with "[$Hf $Hst $Hp1 $Hp2 Hnext]");
      [exact Hver | exact Hth | | iIntros "Hf Hst [Hp1 Hp2]"; iApply ("Hnext" with "Hf Hst Hp1 Hp2")].
    intros Kr. apply (wp_op_bin_int tu ρ op _ _ z1 z2 res _);
      [reflexivity | reflexivity | exact Hz1 | exact Hz2 | exact Hr | exact Hop | |].
    - intros K1. iIntros "[(Hf & Hst & [Hp1 Hp2]) HK1]".
      iApply (wp_op_local_int with "[$Hp1 Hf Hst Hp2 HK1]"); [exact Hl1|].
      iIntros "Hp1". iApply ("HK1" with "[%] [$Hf $Hst $Hp1 $Hp2]"); exact (ft_nop_id tu).
    - intros K2. iIntros "[(Hf & Hst & [Hp1 Hp2]) HK2]".
      iApply (wp_op_local_int with "[$Hp2 Hf Hst Hp1 HK2]"); [exact Hl2|].
      iIntros "Hp2". iApply ("HK2" with "[%] [$Hf $Hst $Hp1 $Hp2]"); exact (ft_nop_id tu).
  Qed.

  Lemma wp_stmt_op_field_const (tu : translation_unit) (ρ : region)
      (cls : globname) (fnm : PrimString.string) (op : BinOp)
      (ss : list Stmt) (K : Kpred) (this : ptr) (qs : Qp) (z c res : Z) :
    language_version tu = lang_version.Cpp17 ->
    _this ρ = this ->
    int_bound z -> int_bound c -> int_bound res ->
    match op with Badd => res = z + c | Bsub => res = z - c | Bmul => res = z * c | Bdiv => c <> 0 /\ res = Z.quot z c | _ => False end ->
    this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint 1$m (Vint z) **
    this |-> structR cls qs$m **
    (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint 1$m (Vint res) -*
     this |-> structR cls qs$m -* wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Eassign
            (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id fnm) false Tint)
            (Ebinop op
              (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id fnm) false Tint))
              (Eint c Tint) Tint) Tint) :: ss) K.
  Proof.
    intros Hver Hth Hz Hc Hr Hop. iIntros "(Hf & Hst & Hnext)".
    iApply (wp_block_assign_field_int_r tu ρ cls fnm _ ss K this qs z res emp with "[$Hf $Hst Hnext]");
      [exact Hver | exact Hth | | iSplitR; [done | iIntros "Hf Hst _"; iApply ("Hnext" with "Hf Hst")]].
    intros Kr. apply (wp_op_bin_int tu ρ op _ _ z c res _);
      [reflexivity | reflexivity | exact Hz | exact Hc | exact Hr | exact Hop |
       intros K1; apply (wp_op_field_int_ft tu ρ cls fnm false this 1 qs z emp); exact Hth |
       intros K2; apply wp_op_int_ft; exact Hc].
  Qed.

  Lemma wp_stmt_set_arr_vars (tu : translation_unit) (ρ : region)
      (cls : globname) (arr_nm : PrimString.string) (idx_nm rhs_nm : ident)
      (ss : list Stmt) (K : Kpred)
      (this arr_p idx_p rhs_p : ptr) (qf qs qi qr : Qp)
      (xs : list Z) (idx old_z new_z : Z) :
    language_version tu = lang_version.Cpp17 ->
    _this ρ = this -> _local ρ idx_nm = idx_p -> _local ρ rhs_nm = rhs_p ->
    0 <= idx -> xs !! Z.to_nat idx = Some old_z ->
    this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
    arr_p |-> arrayR Tint (fun x => primR Tint 1$m (Vint x)) xs **
    this |-> structR cls qs$m **
    idx_p |-> primR Tint qi$m (Vint idx) **
    rhs_p |-> primR Tint qr$m (Vint new_z) **
    (this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) -*
     arr_p |-> arrayR Tint (fun x => primR Tint 1$m (Vint x)) (<[Z.to_nat idx := new_z]> xs) -*
     this |-> structR cls qs$m -*
     idx_p |-> primR Tint qi$m (Vint idx) -*
     rhs_p |-> primR Tint qr$m (Vint new_z) -*
     wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Eassign
            (Esubscript
              (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id arr_nm) false (Tptr Tint)))
              (Ecast Cl2r (Evar idx_nm Tint)) Tint)
            (Ecast Cl2r (Evar rhs_nm Tint)) Tint) :: ss) K.
  Proof.
    intros Hver Hth Hli Hlr Hge Hlook.
    iIntros "(Hfp & Harr & Hst & Hidx & Hrhs & Hnext)".
    iApply (wp_block_assign_arr_int_r tu ρ cls arr_nm _ _ ss K this arr_p qf qs xs idx old_z new_z
              (idx_p |-> primR Tint qi$m (Vint idx) ** rhs_p |-> primR Tint qr$m (Vint new_z))
              with "[$Hfp $Harr $Hst $Hidx $Hrhs Hnext]");
      [exact Hver | exact Hth | reflexivity | exact Hge | exact Hlook | |
       intros Ki; apply (wp_op_local_int_ft tu ρ idx_nm idx_p qi idx _); exact Hli |
       iIntros "Hfp Harr Hst [Hidx Hrhs]"; iApply ("Hnext" with "Hfp Harr Hst Hidx Hrhs")].
    intros Kr. iIntros "[(Hfp & Harr & Hst & [Hidx Hrhs]) HKr]".
    iApply (wp_op_local_int with "[$Hrhs Hfp Harr Hst Hidx HKr]"); [exact Hlr|].
    iIntros "Hrhs". iApply ("HKr" with "[%] [$Hfp $Harr $Hst $Hidx $Hrhs]"); exact (ft_nop_id tu).
  Qed.

  Lemma wp_stmt_set_arr_const (tu : translation_unit) (ρ : region)
      (cls : globname) (arr_nm : PrimString.string) (idx_nm : ident)
      (ss : list Stmt) (K : Kpred)
      (this arr_p idx_p : ptr) (qf qs qi : Qp)
      (xs : list Z) (idx old_z new_z : Z) :
    language_version tu = lang_version.Cpp17 ->
    _this ρ = this -> _local ρ idx_nm = idx_p ->
    0 <= idx -> int_bound new_z -> xs !! Z.to_nat idx = Some old_z ->
    this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
    arr_p |-> arrayR Tint (fun x => primR Tint 1$m (Vint x)) xs **
    this |-> structR cls qs$m **
    idx_p |-> primR Tint qi$m (Vint idx) **
    (this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) -*
     arr_p |-> arrayR Tint (fun x => primR Tint 1$m (Vint x)) (<[Z.to_nat idx := new_z]> xs) -*
     this |-> structR cls qs$m -*
     idx_p |-> primR Tint qi$m (Vint idx) -*
     wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Eassign
            (Esubscript
              (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id arr_nm) false (Tptr Tint)))
              (Ecast Cl2r (Evar idx_nm Tint)) Tint)
            (Eint new_z Tint) Tint) :: ss) K.
  Proof.
    intros Hver Hth Hli Hge Hc Hlook.
    iIntros "(Hfp & Harr & Hst & Hidx & Hnext)".
    iApply (wp_block_assign_arr_int_r tu ρ cls arr_nm _ _ ss K this arr_p qf qs xs idx old_z new_z
              (idx_p |-> primR Tint qi$m (Vint idx))
              with "[$Hfp $Harr $Hst $Hidx Hnext]");
      [exact Hver | exact Hth | reflexivity | exact Hge | exact Hlook |
       intros Kr; apply wp_op_int_ft; exact Hc |
       intros Ki; apply wp_op_local_int_only; exact Hli |
       iIntros "Hfp Harr Hst Hidx"; iApply ("Hnext" with "Hfp Harr Hst Hidx")].
  Qed.

  Lemma wp_stmt_set_arr_field (tu : translation_unit) (ρ : region)
      (cls : globname) (arr_nm : PrimString.string) (idx_nm : ident) (fnm : PrimString.string)
      (ss : list Stmt) (K : Kpred)
      (this arr_p idx_p : ptr) (qf qs qi qrf : Qp)
      (xs : list Z) (idx old_z new_z : Z) :
    language_version tu = lang_version.Cpp17 ->
    _this ρ = this -> _local ρ idx_nm = idx_p ->
    0 <= idx -> xs !! Z.to_nat idx = Some old_z ->
    this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
    arr_p |-> arrayR Tint (fun x => primR Tint 1$m (Vint x)) xs **
    this |-> structR cls qs$m **
    idx_p |-> primR Tint qi$m (Vint idx) **
    this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint qrf$m (Vint new_z) **
    (this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) -*
     arr_p |-> arrayR Tint (fun x => primR Tint 1$m (Vint x)) (<[Z.to_nat idx := new_z]> xs) -*
     this |-> structR cls qs$m -*
     idx_p |-> primR Tint qi$m (Vint idx) -*
     this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint qrf$m (Vint new_z) -*
     wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Eassign
            (Esubscript
              (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id arr_nm) false (Tptr Tint)))
              (Ecast Cl2r (Evar idx_nm Tint)) Tint)
            (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id fnm) false Tint))
            Tint) :: ss) K.
  Proof.
    intros Hver Hth Hli Hge Hlook.
    iIntros "(Hfp & Harr & Hst & Hidx & Hrf & Hnext)".
    iApply (wp_block_assign_arr_int_r tu ρ cls arr_nm _ _ ss K this arr_p qf qs xs idx old_z new_z
              (idx_p |-> primR Tint qi$m (Vint idx) **
               this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint qrf$m (Vint new_z))
              with "[$Hfp $Harr $Hst $Hidx $Hrf Hnext]");
      [exact Hver | exact Hth | reflexivity | exact Hge | exact Hlook | |
       intros Ki; apply (wp_op_local_int_ft tu ρ idx_nm idx_p qi idx _); exact Hli |
       iIntros "Hfp Harr Hst [Hidx Hrf]"; iApply ("Hnext" with "Hfp Harr Hst Hidx Hrf")].
    intros Kr. iIntros "[(Hfp & Harr & Hst & [Hidx Hrf]) HKr]".
    iApply (wp_op_field_int _ _ _ _ false with "[$Hrf $Hst Hfp Harr Hidx HKr]"); [exact Hth|].
    iIntros "Hrf Hst". iApply ("HKr" with "[%] [$Hfp $Harr $Hst $Hidx $Hrf]"); exact (ft_nop_id tu).
  Qed.

End StepCombinators.

(** Frame-preserving step tactic: applies a block/operand combinator [lem],
    immediately frames ONLY the named spatial hypotheses [hyps] against its
    leading separating conjuncts (leaving all other Iris hypotheses untouched
    in context without affine-dropping them!), and rotates the continuation
    goal to the end after all pure side-conditions. *)
Tactic Notation "iStep" open_constr(lem) "with" constr(hyps) :=
  iApply lem; cycle -1; [iFrame hyps | ..]; cycle 1.

(* ========================================================================== *)
(** ** 3. Pure Trail State Transformers, `CoreWF`, Rank & Entailment          *)
(* ========================================================================== *)

Definition core_assign_lit (c : CoreData) (lit reason_cid : Z) : CoreData :=
  let v     := Z.abs lit in
  let pos_s := CdclModel.model_lit_index lit in
  let neg_s := CdclModel.model_lit_index (-lit) in
  let r     := if 0 <? c.(kc_level) then reason_cid else -1 in
  let ph    := if 0 <? lit then 1 else -1 in
  {| kc_max_var         := c.(kc_max_var);
     kc_unsat           := c.(kc_unsat);
     kc_level           := c.(kc_level);
     kc_trail_sz        := c.(kc_trail_sz) + 1;
     kc_propagated      := c.(kc_propagated);
     kc_eliminated_vars := c.(kc_eliminated_vars);
     p_vals    := c.(p_vals);
     l_vals    := <[Z.to_nat neg_s := -1]> (<[Z.to_nat pos_s := 1]> c.(l_vals));
     p_vlevel  := c.(p_vlevel);
     l_vlevel  := <[Z.to_nat v := c.(kc_level)]> c.(l_vlevel);
     p_vtrail  := c.(p_vtrail);
     l_vtrail  := <[Z.to_nat v := c.(kc_trail_sz)]> c.(l_vtrail);
     p_vreason := c.(p_vreason);
     l_vreason := <[Z.to_nat v := r]> c.(l_vreason);
     p_vphase  := c.(p_vphase);
     l_vphase  := <[Z.to_nat v := ph]> c.(l_vphase);
     p_velim   := c.(p_velim);
     l_velim   := c.(l_velim);
     p_trail   := c.(p_trail);
     l_trail   := <[Z.to_nat c.(kc_trail_sz) := lit]> c.(l_trail);
     p_control := c.(p_control);
     l_control := c.(l_control) |}.

Definition core_unassign_step (c : CoreData) (next_sz lit : Z) : CoreData :=
  let v     := Z.abs lit in
  let pos_s := CdclModel.model_lit_index lit in
  let neg_s := CdclModel.model_lit_index (-lit) in
  {| kc_max_var         := c.(kc_max_var);
     kc_unsat           := c.(kc_unsat);
     kc_level           := c.(kc_level);
     kc_trail_sz        := next_sz;
     kc_propagated      := c.(kc_propagated);
     kc_eliminated_vars := c.(kc_eliminated_vars);
     p_vals    := c.(p_vals);
     l_vals    := <[Z.to_nat neg_s := 0]> (<[Z.to_nat pos_s := 0]> c.(l_vals));
     p_vlevel  := c.(p_vlevel);
     l_vlevel  := c.(l_vlevel);
     p_vtrail  := c.(p_vtrail);
     l_vtrail  := c.(l_vtrail);
     p_vreason := c.(p_vreason);
     l_vreason := <[Z.to_nat v := -1]> c.(l_vreason);
     p_vphase  := c.(p_vphase);
     l_vphase  := c.(l_vphase);
     p_velim   := c.(p_velim);
     l_velim   := c.(l_velim);
     p_trail   := c.(p_trail);
     l_trail   := c.(l_trail);
     p_control := c.(p_control);
     l_control := c.(l_control) |}.

Lemma assign_of_core_update (c : CoreData) (lit reason_cid l : Z) :
  0 <= c.(kc_max_var) ->
  Z.of_nat (length c.(l_vals)) = 2 * c.(kc_max_var) + 2 ->
  CdclModel.valid_lit_n c.(kc_max_var) lit ->
  CdclModel.valid_lit_n c.(kc_max_var) l ->
  assign_of_core (core_assign_lit c lit reason_cid) l =
    if Z.eqb l lit then 1
    else if Z.eqb l (-lit) then -1
    else assign_of_core c l.
Proof.
  intros HN Hlen Hvlit Hvl.
  pose proof (CdclModel.model_lit_index_bounds _ _ Hvlit) as Hb_pos.
  pose proof (CdclModel.model_lit_index_bounds _ _ (CdclModel.valid_lit_n_neg _ _ Hvlit)) as Hb_neg.
  pose proof (CdclModel.model_lit_index_bounds _ _ Hvl) as Hb_l.
  destruct Hvlit as [Hnz_lit Hb_lit].
  destruct Hvl as [Hnz_l Hb_l2].
  unfold assign_of_core, core_assign_lit; simpl.
  destruct (Z.eqb_spec l 0); [lia|].
  replace (Z.abs l <=? kc_max_var c) with true by lia.
  destruct (Z.eqb_spec l lit) as [-> | Hne1].
  - rewrite z_nth_insert_ne; [|lia | lia | apply CdclModel.model_lit_index_neg_disjoint; exact Hnz_lit].
    rewrite z_nth_insert_eq; [reflexivity | lia].
  - destruct (Z.eqb_spec l (-lit)) as [-> | Hne2].
    + rewrite z_nth_insert_eq; [reflexivity | rewrite length_insert; lia].
    + rewrite z_nth_insert_ne.
      * rewrite z_nth_insert_ne; [reflexivity | lia | lia |].
        intros Heq. apply Hne1. symmetry.
        exact (CdclModel.model_lit_index_inj _ _ Hnz_lit Hnz_l Heq).
      * lia.
      * lia.
      * intros Heq. apply Hne2. symmetry.
        exact (CdclModel.model_lit_index_inj (-lit) l ltac:(lia) Hnz_l Heq).
Qed.

Lemma cwf_unassigned_room (num_clauses : Z) (c : CoreData) (lit : Z) :
  CoreWF num_clauses c ->
  CdclModel.valid_lit_n c.(kc_max_var) lit ->
  elim_of_core c (SatModel.lit_var lit) = false ->
  assign_of_core c lit = 0 ->
  c.(kc_trail_sz) + 1 + c.(kc_eliminated_vars) <= c.(kc_max_var).
Proof.
  intros Hwf Hvlit Helim Ha0.
  pose proof (cwf_sum_bnd _ _ Hwf) as Hsum.
  destruct (Z.eq_dec (c.(kc_trail_sz) + c.(kc_eliminated_vars)) c.(kc_max_var)) as [Heq | Hne]; [|lia].
  exfalso.
  pose proof (CdclModel.valid_lit_n_var _ _ Hvlit) as Hvar.
  pose proof (cwf_all_assigned_total _ _ Hwf Heq (SatModel.lit_var lit) Hvar Helim) as Hnz.
  destruct (cwf_vals_sym _ _ Hwf lit Hvlit) as [_ Hsym].
  unfold SatModel.lit_var in Hnz.
  destruct Hvlit as [Hlnz _].
  destruct (Z_lt_ge_dec 0 lit).
  - replace (Z.abs lit) with lit in Hnz by lia. congruence.
  - replace (Z.abs lit) with (-lit) in Hnz by lia. rewrite Ha0 in Hsym. lia.
Qed.

(** Mode-A `CoreWF` preservation: assigning an unassigned active literal `lit`
    at the current decision level `c.(kc_level)`: *)
Lemma core_assign_lit_wf (num_clauses : Z) (c : CoreData) (lit reason_cid : Z) :
  CoreWF num_clauses c ->
  CdclModel.valid_lit_n c.(kc_max_var) lit ->
  elim_of_core c (SatModel.lit_var lit) = false ->
  assign_of_core c lit = 0 ->
  (reason_cid = -1 \/ (0 <= reason_cid /\ reason_cid < num_clauses)) ->
  CoreWF num_clauses (core_assign_lit c lit reason_cid).
Proof.
  intros Hwf Hvlit Helim Ha0 Hrcid.
  pose proof (cwf_unassigned_room _ _ _ Hwf Hvlit Helim Ha0) as Hroom.
  pose proof (CdclModel.valid_lit_n_var _ _ Hvlit) as Hvar.
  pose proof (cwf_vars_bnd _ _ Hwf) as Hnb.
  pose proof (cwf_lvl_bnd _ _ Hwf) as Hlb.
  pose proof (cwf_tsz_bnd _ _ Hwf) as Htb.
  pose proof (cwf_prop_bnd _ _ Hwf) as Hpb.
  pose proof (cwf_elim_bnd _ _ Hwf) as Heb.
  pose proof (cwf_len_vals _ _ Hwf) as Hlen_vals.
  pose proof (cwf_len_vlevel _ _ Hwf) as Hlen_vlvl.
  pose proof (cwf_len_vtrail _ _ Hwf) as Hlen_vtr.
  pose proof (cwf_len_vreason _ _ Hwf) as Hlen_vr.
  pose proof (cwf_len_vphase _ _ Hwf) as Hlen_vph.
  pose proof (cwf_len_velim _ _ Hwf) as Hlen_vel.
  pose proof (cwf_len_trail _ _ Hwf) as Hlen_tr.
  pose proof (cwf_len_control _ _ Hwf) as Hlen_ct.
  assert (Hv_eq : Z.abs lit = SatModel.lit_var lit) by reflexivity.
  assert (Ha_v0 : assign_of_core c (SatModel.lit_var lit) = 0).
  { destruct (cwf_vals_sym _ _ Hwf lit Hvlit) as [_ Hsym].
    unfold SatModel.lit_var. destruct Hvlit as [Hnz _].
    destruct (Z_lt_ge_dec 0 lit);
      [replace (Z.abs lit) with lit by lia; exact Ha0 |
       replace (Z.abs lit) with (-lit) by lia; rewrite Ha0 in Hsym; lia]. }
  constructor; simpl; try lia.
  - rewrite !length_insert. exact Hlen_vals.
  - rewrite length_insert. exact Hlen_vlvl.
  - rewrite length_insert. exact Hlen_vtr.
  - rewrite length_insert. exact Hlen_vr.
  - rewrite length_insert. exact Hlen_vph.
  - rewrite length_insert. exact Hlen_tr.
  - apply Forall_insert_Z; [apply Forall_insert_Z; [exact (cwf_ib_vals _ _ Hwf) | apply int_bound_1] | apply int_bound_m1].
  - apply Forall_insert_Z; [exact (cwf_ib_vlevel _ _ Hwf) | lia].
  - apply Forall_insert_Z; [exact (cwf_ib_vtrail _ _ Hwf) | unfold int_bound, MAX_KERNEL_VARS in *; lia].
  - apply Forall_insert_Z; [exact (cwf_ib_vreason _ _ Hwf)|].
    destruct (0 <? kc_level c); [exact Hrcid | left; reflexivity].
  - rewrite z_nth_insert_ne; [exact (cwf_vreason_0 _ _ Hwf) | unfold CdclModel.valid_lit_n in Hvlit; lia..].
  - apply Forall_insert_Z; [exact (cwf_ib_vphase _ _ Hwf) | destruct (0 <? lit); auto].
  - exact (cwf_ib_velim _ _ Hwf).
  - apply Forall_insert_Z; [exact (cwf_ib_trail _ _ Hwf) | unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia].
  - exact (cwf_ib_control _ _ Hwf).
  - (* `cwf_vals_sym` *)
    intros l Hvl.
    pose proof (CdclModel.valid_lit_n_neg _ _ Hvl) as Hvnl.
    rewrite (assign_of_core_update c lit reason_cid l ltac:(lia) Hlen_vals Hvlit Hvl).
    rewrite (assign_of_core_update c lit reason_cid (-l) ltac:(lia) Hlen_vals Hvlit Hvnl).
    destruct (cwf_vals_sym _ _ Hwf l Hvl) as [Htri Hsym].
    destruct Hvlit as [Hlnz _]; destruct Hvl as [Hnz _].
    destruct (Z.eqb_spec l lit); destruct (Z.eqb_spec l (-lit));
      destruct (Z.eqb_spec (-l) lit); destruct (Z.eqb_spec (-l) (-lit)); lia.
  - (* `cwf_elim_count`: `elim_of_core` is syntactically identical! *)
    exact (cwf_elim_count _ _ Hwf).
  - (* `cwf_trail_entries` *)
    intros idx Hidx.
    destruct (Z.eq_dec idx c.(kc_trail_sz)) as [-> | Hne_idx].
    + exists lit.
      rewrite list_lookup_insert_eq; [|lia].
      split; [reflexivity|].
      split; [exact Hvlit|].
      split; [exact Helim|].
      split.
      * rewrite (assign_of_core_update c lit reason_cid lit ltac:(lia) Hlen_vals Hvlit Hvlit).
        rewrite Z.eqb_refl. reflexivity.
      * unfold vtrail_of_core, vlevel_of_core; simpl.
        replace ((1 <=? SatModel.lit_var lit) && (SatModel.lit_var lit <=? kc_max_var c)) with true by lia.
        rewrite Hv_eq.
        rewrite !z_nth_insert_eq; [lia | lia..].
    + assert (Hlt_old : 0 <= idx < c.(kc_trail_sz)) by lia.
      destruct (cwf_trail_entries _ _ Hwf idx Hlt_old)
        as [li [Hli [Hvli [Heli [Hali [Hti Hlvli]]]]]].
      assert (Hvar_ne : SatModel.lit_var li <> SatModel.lit_var lit).
      { intros Heq.
        destruct (cwf_vals_sym _ _ Hwf li Hvli) as [_ Hsyi].
        unfold SatModel.lit_var in Heq, Ha_v0.
        destruct Hvli as [Hnzi _].
        destruct (Z_lt_ge_dec 0 li);
          [replace (Z.abs li) with li in Heq by lia; rewrite -Heq Hali in Ha_v0; lia |
           replace (Z.abs li) with (-li) in Heq by lia; rewrite -Heq Hsyi Hali in Ha_v0; lia]. }
      exists li.
      rewrite list_lookup_insert_ne; [|lia].
      split; [exact Hli|].
      split; [exact Hvli|].
      split; [exact Heli|].
      split.
      * rewrite (assign_of_core_update c lit reason_cid li ltac:(lia) Hlen_vals Hvlit Hvli).
        destruct (Z.eqb_spec li lit) as [-> | _]; [congruence|].
        destruct (Z.eqb_spec li (-lit)) as [-> | _];
          [exfalso; apply Hvar_ne; unfold SatModel.lit_var; lia | exact Hali].
      * pose proof (CdclModel.valid_lit_n_var _ _ Hvli) as Hv_li.
        unfold vtrail_of_core, vlevel_of_core in *; simpl.
        rewrite Hv_eq.
        rewrite !z_nth_insert_ne; try lia.
  - (* `cwf_assigned_on_trail` *)
    intros v Hv Hva_nz.
    assert (Hvv : CdclModel.valid_lit_n c.(kc_max_var) v) by (unfold CdclModel.valid_lit_n; lia).
    rewrite (assign_of_core_update c lit reason_cid v ltac:(lia) Hlen_vals Hvlit Hvv) in Hva_nz *.
    destruct (Z.eq_dec v (SatModel.lit_var lit)) as [-> | Hv_ne].
    + split; [exact Helim|].
      unfold vtrail_of_core; simpl. rewrite Hv_eq.
      rewrite z_nth_insert_eq; [|lia].
      split; [lia|].
      rewrite list_lookup_insert_eq; [|lia].
      unfold SatModel.lit_var. destruct Hvlit as [Hlnz _].
      destruct (Z_lt_ge_dec 0 lit).
      * replace (Z.abs lit) with lit by lia. rewrite Z.eqb_refl. reflexivity.
      * replace (Z.abs lit) with (-lit) by lia.
        destruct (Z.eqb_spec (-lit) lit); [lia|].
        rewrite Z.eqb_refl /=. f_equal; lia.
    + destruct (Z.eqb_spec v lit) as [-> | _];
        [exfalso; apply Hv_ne; unfold SatModel.lit_var; lia|].
      destruct (Z.eqb_spec v (-lit)) as [-> | _];
        [exfalso; apply Hv_ne; unfold SatModel.lit_var; lia|].
      destruct (cwf_assigned_on_trail _ _ Hwf v Hv Hva_nz) as [Hel_v [Hvt_v Htr_v]].
      split; [exact Hel_v|].
      unfold vtrail_of_core in *; simpl. rewrite Hv_eq.
      rewrite z_nth_insert_ne; [|lia..].
      split; [lia|].
      rewrite list_lookup_insert_ne; [exact Htr_v | lia].
  - (* `cwf_unassigned_reason` *)
    intros v Hv Hcond.
    assert (Hvv : CdclModel.valid_lit_n c.(kc_max_var) v) by (unfold CdclModel.valid_lit_n; lia).
    rewrite (assign_of_core_update c lit reason_cid v ltac:(lia) Hlen_vals Hvlit Hvv) in Hcond.
    unfold vreason_of_core, vlevel_of_core in *; simpl in *.
    replace ((1 <=? v) && (v <=? kc_max_var c)) with true in Hcond by lia.
    rewrite Hv_eq in Hcond *.
    destruct (Z.eq_dec v (SatModel.lit_var lit)) as [-> | Hv_ne].
    + rewrite z_nth_insert_eq in Hcond; [|lia].
      rewrite z_nth_insert_eq; [|lia].
      destruct Hcond as [Hbad | Hlvl0].
      * exfalso. unfold SatModel.lit_var in Hbad. destruct Hvlit as [Hlnz _].
        destruct (Z_lt_ge_dec 0 lit);
          [replace (Z.abs lit) with lit in Hbad by lia; rewrite Z.eqb_refl in Hbad; lia |
           replace (Z.abs lit) with (-lit) in Hbad by lia;
           destruct (Z.eqb_spec (-lit) lit); [lia | rewrite Z.eqb_refl in Hbad; lia]].
      * rewrite Hlvl0. reflexivity.
    + rewrite z_nth_insert_ne in Hcond; [|lia..].
      rewrite z_nth_insert_ne; [|lia..].
      destruct (Z.eqb_spec v lit); [exfalso; apply Hv_ne; unfold SatModel.lit_var; lia|].
      destruct (Z.eqb_spec v (-lit)); [exfalso; apply Hv_ne; unfold SatModel.lit_var; lia|].
      pose proof (cwf_unassigned_reason _ _ Hwf v Hv) as Hur.
      unfold vreason_of_core, vlevel_of_core in Hur.
      replace ((1 <=? v) && (v <=? kc_max_var c)) with true in Hur by lia.
      exact (Hur Hcond).
  - (* `cwf_control_levels` *)
    intros d Hd.
    destruct (cwf_control_levels _ _ Hwf d Hd) as [Hcd_bnd [Hcd_lvl Hcd_iff]].
    unfold control_of_core in *; simpl.
    split; [lia|].
    assert (Htr_cd : z_nth (<[Z.to_nat (kc_trail_sz c) := lit]> (l_trail c))
                       (z_nth (l_control c) d 0) 0 =
                     z_nth (l_trail c) (z_nth (l_control c) d 0) 0).
    { apply z_nth_insert_ne; lia. }
    destruct (cwf_trail_entries _ _ Hwf (z_nth (l_control c) d 0) Hcd_bnd)
      as [lcd [Hlcd [Hvlcd [_ [Halcd _]]]]].
    assert (Hcd_eq : z_nth (l_trail c) (z_nth (l_control c) d 0) 0 = lcd)
      by (apply z_nth_lookup; [lia | exact Hlcd]).
    assert (Hv_lcd_ne : SatModel.lit_var lcd <> SatModel.lit_var lit).
    { intros Heq. destruct (cwf_vals_sym _ _ Hwf lcd Hvlcd) as [_ Hsy].
      unfold SatModel.lit_var in Heq, Ha_v0. destruct Hvlcd as [Hnz _].
      destruct (Z_lt_ge_dec 0 lcd);
        [replace (Z.abs lcd) with lcd in Heq by lia; rewrite -Heq Halcd in Ha_v0; lia |
         replace (Z.abs lcd) with (-lcd) in Heq by lia; rewrite -Heq Hsy Halcd in Ha_v0; lia]. }
    pose proof (CdclModel.valid_lit_n_var _ _ Hvlcd) as Hv_lcd_bnd.
    split.
    + rewrite Htr_cd.
      rewrite Hcd_eq in Hcd_lvl *.
      unfold vlevel_of_core in Hcd_lvl |- *; simpl.
      replace ((1 <=? SatModel.lit_var lcd) && (SatModel.lit_var lcd <=? kc_max_var c)) with true in * by lia.
      rewrite Hv_eq z_nth_insert_ne; [exact Hcd_lvl | lia..].
    + intros idx Hidx.
      destruct (Z.eq_dec idx c.(kc_trail_sz)) as [-> | Hidx_ne].
      * rewrite z_nth_insert_eq; [|lia].
        unfold vlevel_of_core; simpl.
        replace ((1 <=? SatModel.lit_var lit) && (SatModel.lit_var lit <=? kc_max_var c)) with true by lia.
        rewrite Hv_eq z_nth_insert_eq; [lia | lia].
      * assert (Hlt_idx : 0 <= idx < c.(kc_trail_sz)) by lia.
        rewrite z_nth_insert_ne; [|lia..].
        destruct (cwf_trail_entries _ _ Hwf idx Hlt_idx)
          as [li [Hli [Hvli [_ [Hali _]]]]].
        assert (Hli_eq : z_nth (l_trail c) idx 0 = li)
          by (apply z_nth_lookup; [lia | exact Hli]).
        assert (Hv_li_ne : SatModel.lit_var li <> SatModel.lit_var lit).
        { intros Heq. destruct (cwf_vals_sym _ _ Hwf li Hvli) as [_ Hsy].
          unfold SatModel.lit_var in Heq, Ha_v0. destruct Hvli as [Hnz _].
          destruct (Z_lt_ge_dec 0 li);
            [replace (Z.abs li) with li in Heq by lia; rewrite -Heq Hali in Ha_v0; lia |
             replace (Z.abs li) with (-li) in Heq by lia; rewrite -Heq Hsy Hali in Ha_v0; lia]. }
        pose proof (CdclModel.valid_lit_n_var _ _ Hvli) as Hv_li_bnd.
        pose proof (Hcd_iff idx Hlt_idx) as Hiff.
        rewrite Hli_eq in Hiff *.
        unfold vlevel_of_core in Hiff |- *; simpl.
        replace ((1 <=? SatModel.lit_var li) && (SatModel.lit_var li <=? kc_max_var c)) with true in * by lia.
        rewrite Hv_eq z_nth_insert_ne; [exact Hiff | lia..].
Qed.

(** Mode-B new decision level helper (`level := level + 1; control[level + 1] := trail_sz`): *)
Definition core_bump_level (c : CoreData) : CoreData :=
  {| kc_max_var         := c.(kc_max_var);
     kc_unsat           := c.(kc_unsat);
     kc_level           := c.(kc_level) + 1;
     kc_trail_sz        := c.(kc_trail_sz);
     kc_propagated      := c.(kc_propagated);
     kc_eliminated_vars := c.(kc_eliminated_vars);
     p_vals    := c.(p_vals);    l_vals    := c.(l_vals);
     p_vlevel  := c.(p_vlevel);  l_vlevel  := c.(l_vlevel);
     p_vtrail  := c.(p_vtrail);  l_vtrail  := c.(l_vtrail);
     p_vreason := c.(p_vreason); l_vreason := c.(l_vreason);
     p_vphase  := c.(p_vphase);  l_vphase  := c.(l_vphase);
     p_velim   := c.(p_velim);   l_velim   := c.(l_velim);
     p_trail   := c.(p_trail);   l_trail   := c.(l_trail);
     p_control := c.(p_control);
     l_control := <[Z.to_nat (c.(kc_level) + 1) := c.(kc_trail_sz)]> c.(l_control) |}.

Lemma cwf_level_le_trail_sz (num_clauses : Z) (c : CoreData) :
  CoreWF num_clauses c ->
  c.(kc_level) <= c.(kc_trail_sz).
Proof.
  intros Hwf.
  pose proof (cwf_lvl_bnd _ _ Hwf) as Hlb.
  pose proof (cwf_tsz_bnd _ _ Hwf) as Htb.
  pose proof (cwf_elim_bnd _ _ Hwf) as Heb.
  assert (Hmono : forall d : Z, 1 <= d <= c.(kc_level) -> d - 1 <= control_of_core c d).
  { intros d Hd.
    remember (Z.to_nat (d - 1)) as k eqn:Hk.
    revert d Hd Hk.
    induction k as [|k IH]; intros d Hd Hk.
    - destruct (cwf_control_levels _ _ Hwf d Hd) as [Hb _]. lia.
    - assert (Hd_prev : 1 <= d - 1 <= c.(kc_level)) by lia.
      pose proof (IH (d - 1) Hd_prev ltac:(lia)) as Hprev.
      destruct (cwf_control_levels _ _ Hwf (d - 1) Hd_prev) as [Hb_prev [Hlvl_prev _]].
      destruct (cwf_control_levels _ _ Hwf d Hd) as [Hb_d [_ Hiff_d]].
      assert (Hlt_ctrl : control_of_core c (d - 1) < control_of_core c d).
      { apply (proj2 (Hiff_d (control_of_core c (d - 1)) Hb_prev)). rewrite Hlvl_prev. lia. }
      lia. }
  destruct (Z.eq_dec c.(kc_level) 0) as [H0 | Hpos]; [lia|].
  pose proof (Hmono c.(kc_level) ltac:(lia)).
  destruct (cwf_control_levels _ _ Hwf c.(kc_level) ltac:(lia)) as [Hb _].
  lia.
Qed.

Lemma core_decision_wf (num_clauses : Z) (c : CoreData) (dlit : Z) :
  CoreWF num_clauses c ->
  CdclModel.valid_lit_n c.(kc_max_var) dlit ->
  elim_of_core c (SatModel.lit_var dlit) = false ->
  assign_of_core c dlit = 0 ->
  CoreWF num_clauses (core_assign_lit (core_bump_level c) dlit (-1)).
Proof.
  intros Hwf Hvlit Helim Ha0.
  pose proof (cwf_unassigned_room _ _ _ Hwf Hvlit Helim Ha0) as Hroom.
  pose proof (cwf_level_le_trail_sz _ _ Hwf) as Hlvl_le_tsz.
  pose proof (cwf_vars_bnd _ _ Hwf) as Hnb.
  pose proof (cwf_lvl_bnd _ _ Hwf) as Hlb.
  pose proof (cwf_tsz_bnd _ _ Hwf) as Htb.
  pose proof (cwf_prop_bnd _ _ Hwf) as Hpb.
  pose proof (cwf_elim_bnd _ _ Hwf) as Heb.
  pose proof (cwf_len_vals _ _ Hwf) as Hlen_vals.
  pose proof (cwf_len_vlevel _ _ Hwf) as Hlen_vlvl.
  pose proof (cwf_len_vtrail _ _ Hwf) as Hlen_vtr.
  pose proof (cwf_len_vreason _ _ Hwf) as Hlen_vr.
  pose proof (cwf_len_vphase _ _ Hwf) as Hlen_vph.
  pose proof (cwf_len_velim _ _ Hwf) as Hlen_vel.
  pose proof (cwf_len_trail _ _ Hwf) as Hlen_tr.
  pose proof (cwf_len_control _ _ Hwf) as Hlen_ct.
  pose proof (CdclModel.valid_lit_n_var _ _ Hvlit) as Hvar.
  assert (Hv_eq : Z.abs dlit = SatModel.lit_var dlit) by reflexivity.
  assert (Ha_v0 : assign_of_core c (SatModel.lit_var dlit) = 0).
  { destruct (cwf_vals_sym _ _ Hwf dlit Hvlit) as [_ Hsym].
    unfold SatModel.lit_var. destruct Hvlit as [Hnz _].
    destruct (Z_lt_ge_dec 0 dlit);
      [replace (Z.abs dlit) with dlit by lia; exact Ha0 |
       replace (Z.abs dlit) with (-dlit) by lia; rewrite Ha0 in Hsym; lia]. }
  constructor; simpl; try lia.
  - rewrite !length_insert. exact Hlen_vals.
  - rewrite length_insert. exact Hlen_vlvl.
  - rewrite length_insert. exact Hlen_vtr.
  - rewrite length_insert. exact Hlen_vr.
  - rewrite length_insert. exact Hlen_vph.
  - rewrite length_insert. exact Hlen_tr.
  - rewrite length_insert. exact Hlen_ct.
  - apply Forall_insert_Z; [apply Forall_insert_Z; [exact (cwf_ib_vals _ _ Hwf) | apply int_bound_1] | apply int_bound_m1].
  - apply Forall_insert_Z; [exact (cwf_ib_vlevel _ _ Hwf) | lia].
  - apply Forall_insert_Z; [exact (cwf_ib_vtrail _ _ Hwf) | unfold int_bound, MAX_KERNEL_VARS in *; lia].
  - apply Forall_insert_Z; [exact (cwf_ib_vreason _ _ Hwf) | left; destruct (0 <? kc_level c + 1); reflexivity].
  - rewrite z_nth_insert_ne; [exact (cwf_vreason_0 _ _ Hwf) | unfold CdclModel.valid_lit_n in Hvlit; lia..].
  - apply Forall_insert_Z; [exact (cwf_ib_vphase _ _ Hwf) | destruct (0 <? dlit); auto].
  - exact (cwf_ib_velim _ _ Hwf).
  - apply Forall_insert_Z; [exact (cwf_ib_trail _ _ Hwf) | unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia].
  - apply Forall_insert_Z; [exact (cwf_ib_control _ _ Hwf) | lia].
  - (* `cwf_vals_sym` *)
    intros l Hvl.
    pose proof (CdclModel.valid_lit_n_neg _ _ Hvl) as Hvnl.
    change (assign_of_core (core_assign_lit (core_bump_level c) dlit (-1)) l)
      with (assign_of_core (core_assign_lit c dlit (-1)) l).
    change (assign_of_core (core_assign_lit (core_bump_level c) dlit (-1)) (-l))
      with (assign_of_core (core_assign_lit c dlit (-1)) (-l)).
    rewrite (assign_of_core_update c dlit (-1) l ltac:(lia) Hlen_vals Hvlit Hvl).
    rewrite (assign_of_core_update c dlit (-1) (-l) ltac:(lia) Hlen_vals Hvlit Hvnl).
    destruct (cwf_vals_sym _ _ Hwf l Hvl) as [Htri Hsym].
    destruct Hvlit as [Hlnz _]; destruct Hvl as [Hnz _].
    destruct (Z.eqb_spec l dlit); destruct (Z.eqb_spec l (-dlit));
      destruct (Z.eqb_spec (-l) dlit); destruct (Z.eqb_spec (-l) (-dlit)); lia.
  - exact (cwf_elim_count _ _ Hwf).
  - (* `cwf_trail_entries` *)
    intros idx Hidx.
    destruct (Z.eq_dec idx c.(kc_trail_sz)) as [-> | Hne_idx].
    + exists dlit.
      rewrite list_lookup_insert_eq; [|lia].
      split; [reflexivity|].
      split; [exact Hvlit|].
      split; [exact Helim|].
      split.
      * change (assign_of_core (core_assign_lit c dlit (-1)) dlit = 1).
        rewrite (assign_of_core_update c dlit (-1) dlit ltac:(lia) Hlen_vals Hvlit Hvlit).
        rewrite Z.eqb_refl. reflexivity.
      * unfold vtrail_of_core, vlevel_of_core; simpl.
        replace ((1 <=? SatModel.lit_var dlit) && (SatModel.lit_var dlit <=? kc_max_var c)) with true by lia.
        rewrite Hv_eq !z_nth_insert_eq; lia.
    + assert (Hlt_old : 0 <= idx < c.(kc_trail_sz)) by lia.
      destruct (cwf_trail_entries _ _ Hwf idx Hlt_old)
        as [li [Hli [Hvli [Heli [Hali [Hti Hlvli]]]]]].
      assert (Hvar_ne : SatModel.lit_var li <> SatModel.lit_var dlit).
      { intros Heq. destruct (cwf_vals_sym _ _ Hwf li Hvli) as [_ Hsyi].
        unfold SatModel.lit_var in Heq, Ha_v0. destruct Hvli as [Hnzi _].
        destruct (Z_lt_ge_dec 0 li);
          [replace (Z.abs li) with li in Heq by lia; rewrite -Heq Hali in Ha_v0; lia |
           replace (Z.abs li) with (-li) in Heq by lia; rewrite -Heq Hsyi Hali in Ha_v0; lia]. }
      exists li.
      rewrite list_lookup_insert_ne; [|lia].
      split; [exact Hli|].
      split; [exact Hvli|].
      split; [exact Heli|].
      split.
      * change (assign_of_core (core_assign_lit c dlit (-1)) li = 1).
        rewrite (assign_of_core_update c dlit (-1) li ltac:(lia) Hlen_vals Hvlit Hvli).
        destruct (Z.eqb_spec li dlit) as [-> | _]; [congruence|].
        destruct (Z.eqb_spec li (-dlit)) as [-> | _];
          [exfalso; apply Hvar_ne; unfold SatModel.lit_var; lia | exact Hali].
      * pose proof (CdclModel.valid_lit_n_var _ _ Hvli) as Hv_li.
        unfold vtrail_of_core, vlevel_of_core in *; simpl.
        rewrite Hv_eq !z_nth_insert_ne; try lia.
  - (* `cwf_assigned_on_trail` *)
    intros v Hv Hva_nz.
    assert (Hvv : CdclModel.valid_lit_n c.(kc_max_var) v) by (unfold CdclModel.valid_lit_n; lia).
    change (assign_of_core (core_assign_lit c dlit (-1)) v <> 0) in Hva_nz.
    change (assign_of_core (core_assign_lit (core_bump_level c) dlit (-1)) v)
      with (assign_of_core (core_assign_lit c dlit (-1)) v).
    rewrite (assign_of_core_update c dlit (-1) v ltac:(lia) Hlen_vals Hvlit Hvv) in Hva_nz *.
    destruct (Z.eq_dec v (SatModel.lit_var dlit)) as [-> | Hv_ne].
    + split; [exact Helim|].
      unfold vtrail_of_core; simpl. rewrite Hv_eq z_nth_insert_eq; [|lia].
      split; [lia|].
      rewrite list_lookup_insert_eq; [|lia].
      unfold SatModel.lit_var; destruct Hvlit as [Hlnz _].
      destruct (Z_lt_ge_dec 0 dlit);
        [replace (Z.abs dlit) with dlit by lia; rewrite Z.eqb_refl; reflexivity |
         replace (Z.abs dlit) with (-dlit) by lia;
         destruct (Z.eqb_spec (-dlit) dlit); [lia | rewrite Z.eqb_refl /=; f_equal; lia]].
    + destruct (Z.eqb_spec v dlit); [exfalso; apply Hv_ne; unfold SatModel.lit_var; lia|].
      destruct (Z.eqb_spec v (-dlit)); [exfalso; apply Hv_ne; unfold SatModel.lit_var; lia|].
      destruct (cwf_assigned_on_trail _ _ Hwf v Hv Hva_nz) as [Hel_v [Hvt_v Htr_v]].
      split; [exact Hel_v|].
      unfold vtrail_of_core in *; simpl. rewrite Hv_eq z_nth_insert_ne; [|lia..].
      split; [lia | rewrite list_lookup_insert_ne; [exact Htr_v | lia]].
  - (* `cwf_unassigned_reason` *)
    intros v Hv Hcond.
    assert (Hvv : CdclModel.valid_lit_n c.(kc_max_var) v) by (unfold CdclModel.valid_lit_n; lia).
    change (assign_of_core (core_assign_lit (core_bump_level c) dlit (-1)) v)
      with (assign_of_core (core_assign_lit c dlit (-1)) v) in Hcond.
    rewrite (assign_of_core_update c dlit (-1) v ltac:(lia) Hlen_vals Hvlit Hvv) in Hcond.
    unfold vreason_of_core, vlevel_of_core in *; simpl in *.
    replace ((1 <=? v) && (v <=? kc_max_var c)) with true in Hcond by lia.
    rewrite Hv_eq in Hcond *.
    destruct (Z.eq_dec v (SatModel.lit_var dlit)) as [-> | Hv_ne].
    + rewrite z_nth_insert_eq; [destruct (0 <? kc_level c + 1); reflexivity | lia].
    + rewrite z_nth_insert_ne in Hcond; [|lia..].
      rewrite z_nth_insert_ne; [|lia..].
      destruct (Z.eqb_spec v dlit); [exfalso; apply Hv_ne; unfold SatModel.lit_var; lia|].
      destruct (Z.eqb_spec v (-dlit)); [exfalso; apply Hv_ne; unfold SatModel.lit_var; lia|].
      pose proof (cwf_unassigned_reason _ _ Hwf v Hv) as Hur.
      unfold vreason_of_core, vlevel_of_core in Hur.
      replace ((1 <=? v) && (v <=? kc_max_var c)) with true in Hur by lia.
      exact (Hur Hcond).
  - (* `cwf_control_levels` *)
    intros d Hd.
    unfold control_of_core; simpl.
    destruct (Z.eq_dec d (c.(kc_level) + 1)) as [-> | Hd_lt].
    + (* New decision level `d = kc_level + 1`: `control(d) = kc_trail_sz`! *)
      rewrite z_nth_insert_eq; [|lia].
      split; [lia|].
      rewrite z_nth_insert_eq; [|lia].
      unfold vlevel_of_core; simpl.
      replace ((1 <=? SatModel.lit_var dlit) && (SatModel.lit_var dlit <=? kc_max_var c)) with true by lia.
      rewrite Hv_eq z_nth_insert_eq; [|lia].
      split; [reflexivity|].
      intros idx Hidx.
      destruct (Z.eq_dec idx c.(kc_trail_sz)) as [-> | Hidx_lt].
      * rewrite z_nth_insert_eq; [|lia].
        replace ((1 <=? SatModel.lit_var dlit) && (SatModel.lit_var dlit <=? kc_max_var c)) with true by lia.
        rewrite z_nth_insert_eq; [lia | lia].
      * assert (Hlt_old : 0 <= idx < c.(kc_trail_sz)) by lia.
        rewrite z_nth_insert_ne; [|lia..].
        destruct (cwf_trail_entries _ _ Hwf idx Hlt_old)
          as [li [Hli [Hvli [_ [Hali [_ Hlvli]]]]]].
        assert (Hli_eq : z_nth (l_trail c) idx 0 = li)
          by (apply z_nth_lookup; [lia | exact Hli]).
        assert (Hv_li_ne : SatModel.lit_var li <> SatModel.lit_var dlit).
        { intros Heq. destruct (cwf_vals_sym _ _ Hwf li Hvli) as [_ Hsy].
          unfold SatModel.lit_var in Heq, Ha_v0. destruct Hvli as [Hnz _].
          destruct (Z_lt_ge_dec 0 li);
            [replace (Z.abs li) with li in Heq by lia; rewrite -Heq Hali in Ha_v0; lia |
             replace (Z.abs li) with (-li) in Heq by lia; rewrite -Heq Hsy Hali in Ha_v0; lia]. }
        pose proof (CdclModel.valid_lit_n_var _ _ Hvli) as Hv_li_bnd.
        rewrite Hli_eq.
        replace ((1 <=? SatModel.lit_var li) && (SatModel.lit_var li <=? kc_max_var c)) with true by lia.
        rewrite z_nth_insert_ne; [|lia..].
        unfold vlevel_of_core in Hlvli.
        replace ((1 <=? SatModel.lit_var li) && (SatModel.lit_var li <=? kc_max_var c)) with true in Hlvli by lia.
        lia.
    + (* Existing level `1 <= d <= kc_level`: *)
      assert (Hd_old : 1 <= d <= c.(kc_level)) by lia.
      rewrite z_nth_insert_ne; [|lia..].
      destruct (cwf_control_levels _ _ Hwf d Hd_old) as [Hcd_bnd [Hcd_lvl Hcd_iff]].
      unfold control_of_core in Hcd_bnd, Hcd_lvl, Hcd_iff.
      split; [lia|].
      destruct (cwf_trail_entries _ _ Hwf (z_nth (l_control c) d 0) Hcd_bnd)
        as [lcd [Hlcd [Hvlcd [_ [Halcd _]]]]].
      assert (Hcd_eq : z_nth (l_trail c) (z_nth (l_control c) d 0) 0 = lcd)
        by (apply z_nth_lookup; [lia | exact Hlcd]).
      assert (Hv_lcd_ne : SatModel.lit_var lcd <> SatModel.lit_var dlit).
      { intros Heq. destruct (cwf_vals_sym _ _ Hwf lcd Hvlcd) as [_ Hsy].
        unfold SatModel.lit_var in Heq, Ha_v0. destruct Hvlcd as [Hnz _].
        destruct (Z_lt_ge_dec 0 lcd);
          [replace (Z.abs lcd) with lcd in Heq by lia; rewrite -Heq Halcd in Ha_v0; lia |
           replace (Z.abs lcd) with (-lcd) in Heq by lia; rewrite -Heq Hsy Halcd in Ha_v0; lia]. }
      pose proof (CdclModel.valid_lit_n_var _ _ Hvlcd) as Hv_lcd_bnd.
      split.
      * rewrite z_nth_insert_ne; [|lia..].
        rewrite Hcd_eq in Hcd_lvl *.
        unfold vlevel_of_core in Hcd_lvl |- *; simpl.
        replace ((1 <=? SatModel.lit_var lcd) && (SatModel.lit_var lcd <=? kc_max_var c)) with true in * by lia.
        rewrite Hv_eq z_nth_insert_ne; [exact Hcd_lvl | lia..].
      * intros idx Hidx.
        destruct (Z.eq_dec idx c.(kc_trail_sz)) as [-> | Hidx_ne].
        -- rewrite z_nth_insert_eq; [|lia].
           unfold vlevel_of_core; simpl.
           replace ((1 <=? SatModel.lit_var dlit) && (SatModel.lit_var dlit <=? kc_max_var c)) with true by lia.
           rewrite Hv_eq z_nth_insert_eq; [lia | lia].
        -- assert (Hlt_idx : 0 <= idx < c.(kc_trail_sz)) by lia.
           rewrite z_nth_insert_ne; [|lia..].
           destruct (cwf_trail_entries _ _ Hwf idx Hlt_idx)
             as [li [Hli [Hvli [_ [Hali _]]]]].
           assert (Hli_eq : z_nth (l_trail c) idx 0 = li)
             by (apply z_nth_lookup; [lia | exact Hli]).
           assert (Hv_li_ne : SatModel.lit_var li <> SatModel.lit_var dlit).
           { intros Heq. destruct (cwf_vals_sym _ _ Hwf li Hvli) as [_ Hsy].
             unfold SatModel.lit_var in Heq, Ha_v0. destruct Hvli as [Hnz _].
             destruct (Z_lt_ge_dec 0 li);
               [replace (Z.abs li) with li in Heq by lia; rewrite -Heq Hali in Ha_v0; lia |
                replace (Z.abs li) with (-li) in Heq by lia; rewrite -Heq Hsy Hali in Ha_v0; lia]. }
           pose proof (CdclModel.valid_lit_n_var _ _ Hvli) as Hv_li_bnd.
           pose proof (Hcd_iff idx Hlt_idx) as Hiff.
           rewrite Hli_eq in Hiff *.
           unfold vlevel_of_core in Hiff |- *; simpl.
           replace ((1 <=? SatModel.lit_var li) && (SatModel.lit_var li <=? kc_max_var c)) with true in * by lia.
           rewrite Hv_eq z_nth_insert_ne; [exact Hiff | lia..].
Qed.

(** Strict `cdcl_rank` decrease on `core_assign_lit`: *)
Lemma level_counts_of_bound (num_clauses : Z) (c : CoreData) (d : nat) :
  CoreWF num_clauses c ->
  (level_counts_of c d <= Z.to_nat c.(kc_max_var))%nat.
Proof.
  intros Hwf.
  unfold level_counts_of, trail_list.
  assert (Hfilt_le : (length (filter
    (fun lit => Nat.eqb (Z.to_nat (vlevel_of_core c (SatModel.lit_var lit))) d)
    (take (Z.to_nat c.(kc_trail_sz)) c.(l_trail))) <=
    length (take (Z.to_nat c.(kc_trail_sz)) c.(l_trail)))%nat).
  { clear. induction (take (Z.to_nat (kc_trail_sz c)) (l_trail c)) as [|x xs IH]; simpl; [lia|].
    destruct (Nat.eqb _ _); simpl; lia. }
  pose proof (cwf_tsz_bnd _ _ Hwf).
  pose proof (cwf_len_trail _ _ Hwf).
  rewrite length_take in Hfilt_le. lia.
Qed.

Lemma filter_ext_in {A : Type} (f g : A -> bool) (xs : list A) :
  (forall x, In x xs -> f x = g x) ->
  filter f xs = filter g xs.
Proof.
  induction xs as [|a xs IH]; intros Hag; simpl; [reflexivity|].
  rewrite (Hag a (or_introl eq_refl)).
  rewrite (IH (fun x Hx => Hag x (or_intror Hx))).
  reflexivity.
Qed.

Lemma level_counts_of_assign_lit (num_clauses : Z) (c : CoreData)
    (lit reason_cid : Z) :
  CoreWF num_clauses c ->
  CdclModel.valid_lit_n c.(kc_max_var) lit ->
  elim_of_core c (SatModel.lit_var lit) = false ->
  assign_of_core c lit = 0 ->
  let c' := core_assign_lit c lit reason_cid in
  let d0 := Z.to_nat c.(kc_level) in
  level_counts_of c' d0 = S (level_counts_of c d0) /\
  (forall d : nat, d <> d0 -> level_counts_of c' d = level_counts_of c d).
Proof.
  intros Hwf Hvlit Helim Ha0 c' d0.
  pose proof (cwf_unassigned_room _ _ _ Hwf Hvlit Helim Ha0) as Hroom.
  pose proof (cwf_vars_bnd _ _ Hwf) as Hnb.
  pose proof (cwf_lvl_bnd _ _ Hwf) as Hlb.
  pose proof (cwf_tsz_bnd _ _ Hwf) as Htb.
  pose proof (cwf_elim_bnd _ _ Hwf) as Heb.
  pose proof (cwf_len_trail _ _ Hwf) as Hlen_tr.
  pose proof (cwf_len_vlevel _ _ Hwf) as Hlen_vl.
  pose proof (CdclModel.valid_lit_n_var _ _ Hvlit) as Hvar.
  assert (Ha_v0 : assign_of_core c (SatModel.lit_var lit) = 0).
  { destruct (cwf_vals_sym _ _ Hwf lit Hvlit) as [_ Hsym].
    unfold SatModel.lit_var. destruct Hvlit as [Hnz _].
    destruct (Z_lt_ge_dec 0 lit);
      [replace (Z.abs lit) with lit by lia; exact Ha0 |
       replace (Z.abs lit) with (-lit) by lia; rewrite Ha0 in Hsym; lia]. }
  assert (Htr_c' : trail_list c' = trail_list c ++ [lit]).
  { unfold trail_list, c'; simpl.
    replace (Z.to_nat (kc_trail_sz c + 1)) with (S (Z.to_nat (kc_trail_sz c))) by lia.
    rewrite (take_S_lookup_Z (<[Z.to_nat (kc_trail_sz c) := lit]> (l_trail c))
               (Z.to_nat (kc_trail_sz c)) lit).
    - rewrite take_insert_ge_Z; [reflexivity | lia].
    - apply list_lookup_insert_eq; lia. }
  assert (Hlvl_old : forall x, In x (trail_list c) ->
    vlevel_of_core c' (SatModel.lit_var x) = vlevel_of_core c (SatModel.lit_var x)).
  { intros x Hx.
    unfold trail_list in Hx.
    apply In_iff_lookup in Hx as [i Hi].
    apply lookup_take_Some in Hi as [Hi_tr Hi_lt].
    destruct (cwf_trail_entries _ _ Hwf (Z.of_nat i) ltac:(lia))
      as [li [Hli [Hvli [_ [Hali _]]]]].
    rewrite !Nat2Z.id in Hli. rewrite Hi_tr in Hli; inversion Hli; subst li.
    assert (Hvar_ne : SatModel.lit_var x <> SatModel.lit_var lit).
    { intros Heq. destruct (cwf_vals_sym _ _ Hwf x Hvli) as [_ Hsy].
      unfold SatModel.lit_var in Heq, Ha_v0. destruct Hvli as [Hnz _].
      destruct (Z_lt_ge_dec 0 x);
        [replace (Z.abs x) with x in Heq by lia; rewrite -Heq Hali in Ha_v0; lia |
         replace (Z.abs x) with (-x) in Heq by lia; rewrite -Heq Hsy Hali in Ha_v0; lia]. }
    pose proof (CdclModel.valid_lit_n_var _ _ Hvli) as Hvx.
    unfold vlevel_of_core, c'; simpl.
    replace ((1 <=? SatModel.lit_var x) && (SatModel.lit_var x <=? kc_max_var c)) with true by lia.
    change (Z.abs lit) with (SatModel.lit_var lit).
    apply z_nth_insert_ne; lia. }
  assert (Hlvl_lit : vlevel_of_core c' (SatModel.lit_var lit) = c.(kc_level)).
  { unfold vlevel_of_core, c'; simpl.
    replace ((1 <=? SatModel.lit_var lit) && (SatModel.lit_var lit <=? kc_max_var c)) with true by lia.
    change (Z.abs lit) with (SatModel.lit_var lit).
    apply z_nth_insert_eq; lia. }
  split.
  - unfold level_counts_of. rewrite Htr_c' filter_app /=.
    rewrite Hlvl_lit. fold d0. rewrite Nat.eqb_refl length_app /=.
    rewrite (filter_ext_in
               (fun l => Nat.eqb (Z.to_nat (vlevel_of_core c' (SatModel.lit_var l))) d0)
               (fun l => Nat.eqb (Z.to_nat (vlevel_of_core c (SatModel.lit_var l))) d0)).
    + lia.
    + intros x Hx. rewrite (Hlvl_old x Hx). reflexivity.
  - intros d Hne. unfold level_counts_of. rewrite Htr_c' filter_app /=.
    rewrite Hlvl_lit. fold d0.
    destruct (Nat.eqb_spec d0 d) as [Heq | _]; [congruence | simpl].
    rewrite app_nil_r.
    rewrite (filter_ext_in
               (fun l => Nat.eqb (Z.to_nat (vlevel_of_core c' (SatModel.lit_var l))) d)
               (fun l => Nat.eqb (Z.to_nat (vlevel_of_core c (SatModel.lit_var l))) d)).
    + reflexivity.
    + intros x Hx. rewrite (Hlvl_old x Hx). reflexivity.
Qed.

Lemma level_counts_of_decision (num_clauses : Z) (c : CoreData) (dlit : Z) :
  CoreWF num_clauses c ->
  CdclModel.valid_lit_n c.(kc_max_var) dlit ->
  elim_of_core c (SatModel.lit_var dlit) = false ->
  assign_of_core c dlit = 0 ->
  let c' := core_assign_lit (core_bump_level c) dlit (-1) in
  (TerminationModel.cdcl_rank (Z.to_nat c'.(kc_max_var)) (level_counts_of c') <
   TerminationModel.cdcl_rank (Z.to_nat c.(kc_max_var)) (level_counts_of c))%nat.
Proof.
  intros Hwf Hvlit Helim Ha0 c'.
  pose proof (core_decision_wf _ _ _ Hwf Hvlit Helim Ha0) as Hwf'.
  pose proof (cwf_unassigned_room _ _ _ Hwf Hvlit Helim Ha0) as Hroom.
  pose proof (cwf_level_le_trail_sz _ _ Hwf) as Hlvl_tsz.
  pose proof (cwf_vars_bnd _ _ Hwf) as Hnb.
  pose proof (cwf_lvl_bnd _ _ Hwf) as Hlb.
  pose proof (cwf_tsz_bnd _ _ Hwf) as Htb.
  pose proof (cwf_elim_bnd _ _ Hwf) as Heb.
  pose proof (cwf_len_trail _ _ Hwf) as Hlen_tr.
  pose proof (cwf_len_vlevel _ _ Hwf) as Hlen_vl.
  pose proof (CdclModel.valid_lit_n_var _ _ Hvlit) as Hvar.
  set (d0 := Z.to_nat (c.(kc_level) + 1)).
  change (c'.(kc_max_var)) with (c.(kc_max_var)).
  apply (TerminationModel.cdcl_rank_step_lt (Z.to_nat c.(kc_max_var)) d0); [unfold d0; lia| | |].
  - exact (level_counts_of_bound _ c' d0 Hwf').
  - (* Show `level_counts_of c d0 = 0 < level_counts_of c' d0` *)
    assert (Hc_d0_0 : level_counts_of c d0 = 0%nat).
    { unfold level_counts_of.
      destruct (filter (fun lit => Nat.eqb (Z.to_nat (vlevel_of_core c (SatModel.lit_var lit))) d0)
                       (trail_list c)) as [|x xs] eqn:Hf; [reflexivity|].
      exfalso. assert (Hx : In x (filter (fun lit => Nat.eqb (Z.to_nat (vlevel_of_core c (SatModel.lit_var lit))) d0)
                                         (trail_list c))) by (rewrite Hf; left; reflexivity).
      apply filter_In in Hx as [Hx_tr Hx_eq].
      apply Nat.eqb_eq in Hx_eq.
      unfold trail_list in Hx_tr.
      apply In_iff_lookup in Hx_tr as [i Hi].
      apply lookup_take_Some in Hi as [Hi_tr Hi_lt].
      destruct (cwf_trail_entries _ _ Hwf (Z.of_nat i) ltac:(lia))
        as [li [Hli [_ [_ [_ [_ Hlvli]]]]]].
      rewrite !Nat2Z.id in Hli. rewrite Hi_tr in Hli; inversion Hli; subst li.
      unfold d0 in Hx_eq. lia. }
    rewrite Hc_d0_0.
    (* And `dlit` in `trail_list c'` has `vlevel = kc_level + 1`! *)
    unfold level_counts_of.
    assert (Htr_c' : trail_list c' = trail_list c ++ [dlit]).
    { unfold trail_list, c'; simpl.
      replace (Z.to_nat (kc_trail_sz c + 1)) with (S (Z.to_nat (kc_trail_sz c))) by lia.
      rewrite (take_S_lookup_Z (<[Z.to_nat (kc_trail_sz c) := dlit]> (l_trail c))
                 (Z.to_nat (kc_trail_sz c)) dlit);
        [rewrite take_insert_ge_Z; [reflexivity | lia] | apply list_lookup_insert_eq; lia]. }
    rewrite Htr_c' filter_app length_app /=.
    assert (Hlvl_dlit : vlevel_of_core c' (SatModel.lit_var dlit) = c.(kc_level) + 1).
    { unfold vlevel_of_core, c'; simpl.
      replace ((1 <=? SatModel.lit_var dlit) && (SatModel.lit_var dlit <=? kc_max_var c)) with true by lia.
      change (Z.abs dlit) with (SatModel.lit_var dlit).
      apply z_nth_insert_eq; lia. }
    rewrite Hlvl_dlit /d0 Nat.eqb_refl /=. lia.
  - (* For `d < d0`, `level_counts_of c' d = level_counts_of c d`: *)
    intros d Hd_lt.
    assert (Ha_v0 : assign_of_core c (SatModel.lit_var dlit) = 0).
    { destruct (cwf_vals_sym _ _ Hwf dlit Hvlit) as [_ Hsym].
      unfold SatModel.lit_var. destruct Hvlit as [Hnz _].
      destruct (Z_lt_ge_dec 0 dlit);
        [replace (Z.abs dlit) with dlit by lia; exact Ha0 |
         replace (Z.abs dlit) with (-dlit) by lia; rewrite Ha0 in Hsym; lia]. }
    assert (Htr_c' : trail_list c' = trail_list c ++ [dlit]).
    { unfold trail_list, c'; simpl.
      replace (Z.to_nat (kc_trail_sz c + 1)) with (S (Z.to_nat (kc_trail_sz c))) by lia.
      rewrite (take_S_lookup_Z (<[Z.to_nat (kc_trail_sz c) := dlit]> (l_trail c))
                 (Z.to_nat (kc_trail_sz c)) dlit);
        [rewrite take_insert_ge_Z; [reflexivity | lia] | apply list_lookup_insert_eq; lia]. }
    unfold level_counts_of. rewrite Htr_c' filter_app /=.
    assert (Hlvl_dlit : vlevel_of_core c' (SatModel.lit_var dlit) = c.(kc_level) + 1).
    { unfold vlevel_of_core, c'; simpl.
      replace ((1 <=? SatModel.lit_var dlit) && (SatModel.lit_var dlit <=? kc_max_var c)) with true by lia.
      change (Z.abs dlit) with (SatModel.lit_var dlit).
      apply z_nth_insert_eq; lia. }
    rewrite Hlvl_dlit. fold d0.
    destruct (Nat.eqb_spec d0 d); [lia | simpl].
    rewrite app_nil_r.
    rewrite (filter_ext_in
               (fun l => Nat.eqb (Z.to_nat (vlevel_of_core c' (SatModel.lit_var l))) d)
               (fun l => Nat.eqb (Z.to_nat (vlevel_of_core c (SatModel.lit_var l))) d)); [reflexivity|].
    intros x Hx.
    unfold trail_list in Hx. apply In_iff_lookup in Hx as [i Hi].
    apply lookup_take_Some in Hi as [Hi_tr Hi_lt].
    destruct (cwf_trail_entries _ _ Hwf (Z.of_nat i) ltac:(lia))
      as [li [Hli [Hvli [_ [Hali _]]]]].
    rewrite !Nat2Z.id in Hli. rewrite Hi_tr in Hli; inversion Hli; subst li.
    assert (Hvar_ne : SatModel.lit_var x <> SatModel.lit_var dlit).
    { intros Heq. destruct (cwf_vals_sym _ _ Hwf x Hvli) as [_ Hsy].
      unfold SatModel.lit_var in Heq, Ha_v0. destruct Hvli as [Hnz _].
      destruct (Z_lt_ge_dec 0 x);
        [replace (Z.abs x) with x in Heq by lia; rewrite -Heq Hali in Ha_v0; lia |
         replace (Z.abs x) with (-x) in Heq by lia; rewrite -Heq Hsy Hali in Ha_v0; lia]. }
    pose proof (CdclModel.valid_lit_n_var _ _ Hvli) as Hvx.
    unfold vlevel_of_core, c'; simpl.
    replace ((1 <=? SatModel.lit_var x) && (SatModel.lit_var x <=? kc_max_var c)) with true by lia.
    change (Z.abs dlit) with (SatModel.lit_var dlit).
    rewrite z_nth_insert_ne; [reflexivity | lia..].
Qed.

(** Pure backtracking transition & invariants: *)
Fixpoint unassign_trail_range (c : CoreData) (target_sz : Z) (rem : nat) : CoreData :=
  match rem with
  | 0%nat => c
  | S rem' =>
      let next_sz := target_sz + Z.of_nat rem' in
      let lit := z_nth c.(l_trail) next_sz 0 in
      unassign_trail_range (core_unassign_step c next_sz lit) target_sz rem'
  end.

Definition core_backtrack_to (c : CoreData) (new_level : Z) : CoreData :=
  if c.(kc_level) <=? new_level then c
  else
    let target_sz := control_of_core c (new_level + 1) in
    let c1 := unassign_trail_range c target_sz
                (Z.to_nat (c.(kc_trail_sz) - target_sz)) in
    {| kc_max_var         := c1.(kc_max_var);
       kc_unsat           := c1.(kc_unsat);
       kc_level           := new_level;
       kc_trail_sz        := c1.(kc_trail_sz);
       kc_propagated      := Z.min c1.(kc_propagated) c1.(kc_trail_sz);
       kc_eliminated_vars := c1.(kc_eliminated_vars);
       p_vals    := c1.(p_vals);    l_vals    := c1.(l_vals);
       p_vlevel  := c1.(p_vlevel);  l_vlevel  := c1.(l_vlevel);
       p_vtrail  := c1.(p_vtrail);  l_vtrail  := c1.(l_vtrail);
       p_vreason := c1.(p_vreason); l_vreason := c1.(l_vreason);
       p_vphase  := c1.(p_vphase);  l_vphase  := c1.(l_vphase);
       p_velim   := c1.(p_velim);   l_velim   := c1.(l_velim);
       p_trail   := c1.(p_trail);   l_trail   := c1.(l_trail);
       p_control := c1.(p_control); l_control := c1.(l_control) |}.

(** Single pop step from `kc_trail_sz = next_sz + 1` down to `next_sz`
    (keeping `kc_level` & `kc_propagated` temporarily before `backtrack`
    clamps them at loop exit): *)
Record PartialPopInv (num_clauses target_sz : Z) (c0 c : CoreData) : Prop := {
  ppi_vars  : c.(kc_max_var) = c0.(kc_max_var);
  ppi_unsat : c.(kc_unsat) = c0.(kc_unsat);
  ppi_lvl   : c.(kc_level) = c0.(kc_level);
  ppi_tsz   : target_sz <= c.(kc_trail_sz) <= c0.(kc_trail_sz);
  ppi_prop  : c.(kc_propagated) = c0.(kc_propagated);
  ppi_elim  : c.(kc_eliminated_vars) = c0.(kc_eliminated_vars);
  ppi_ptrs  : c.(p_vals) = c0.(p_vals) /\ c.(p_vlevel) = c0.(p_vlevel) /\
              c.(p_vtrail) = c0.(p_vtrail) /\ c.(p_vreason) = c0.(p_vreason) /\
              c.(p_vphase) = c0.(p_vphase) /\ c.(p_velim) = c0.(p_velim) /\
              c.(p_trail) = c0.(p_trail) /\ c.(p_control) = c0.(p_control);
  ppi_arrs  : c.(l_vlevel) = c0.(l_vlevel) /\ c.(l_vtrail) = c0.(l_vtrail) /\
              c.(l_vphase) = c0.(l_vphase) /\ c.(l_velim) = c0.(l_velim) /\
              c.(l_trail) = c0.(l_trail) /\ c.(l_control) = c0.(l_control);
  ppi_len_v : Z.of_nat (length c.(l_vals)) = 2 * c0.(kc_max_var) + 2;
  ppi_len_r : Z.of_nat (length c.(l_vreason)) = c0.(kc_max_var) + 1;
  ppi_ib_v  : List.Forall int_bound c.(l_vals);
  ppi_ib_r  : List.Forall (fun r => r = -1 \/ (0 <= r /\ r < num_clauses)) c.(l_vreason);
  ppi_r0    : z_nth c.(l_vreason) 0 (-1) = -1;
  ppi_vals  :
    forall l, CdclModel.valid_lit_n c0.(kc_max_var) l ->
      assign_of_core c l =
        if (assign_of_core c0 l =? 0) then 0
        else if vtrail_of_core c0 (SatModel.lit_var l) <? c.(kc_trail_sz)
             then assign_of_core c0 l
             else 0;
  ppi_reas  :
    forall v, 1 <= v <= c0.(kc_max_var) ->
      vreason_of_core c v =
        if (assign_of_core c0 v =? 0) then -1
        else if vtrail_of_core c0 v <? c.(kc_trail_sz)
             then vreason_of_core c0 v
             else -1;
}.

Lemma partial_pop_init (num_clauses target_sz : Z) (c0 : CoreData) :
  CoreWF num_clauses c0 ->
  0 <= target_sz <= c0.(kc_trail_sz) ->
  PartialPopInv num_clauses target_sz c0 c0.
Proof.
  intros Hwf Htsz.
  constructor; auto; try lia.
  - repeat split; reflexivity.
  - repeat split; reflexivity.
  - exact (cwf_len_vals _ _ Hwf).
  - exact (cwf_len_vreason _ _ Hwf).
  - exact (cwf_ib_vals _ _ Hwf).
  - exact (cwf_ib_vreason _ _ Hwf).
  - exact (cwf_vreason_0 _ _ Hwf).
  - intros l Hvl.
    destruct (Z.eqb_spec (assign_of_core c0 l) 0) as [Ha0 | Hanz]; [exact Ha0|].
    pose proof (CdclModel.valid_lit_n_var _ _ Hvl) as Hvar.
    assert (Hv_nz : assign_of_core c0 (SatModel.lit_var l) <> 0).
    { destruct (cwf_vals_sym _ _ Hwf l Hvl) as [_ Hsym].
      unfold SatModel.lit_var; destruct Hvl as [Hlnz _].
      destruct (Z_lt_ge_dec 0 l);
        [replace (Z.abs l) with l by lia; exact Hanz |
         replace (Z.abs l) with (-l) by lia; lia]. }
    destruct (cwf_assigned_on_trail _ _ Hwf _ Hvar Hv_nz) as [_ [Hvt _]].
    replace (vtrail_of_core c0 (SatModel.lit_var l) <? kc_trail_sz c0) with true by lia.
    reflexivity.
  - intros v Hv.
    destruct (Z.eqb_spec (assign_of_core c0 v) 0) as [Ha0 | Hanz].
    + exact (cwf_unassigned_reason _ _ Hwf v Hv (or_introl Ha0)).
    + destruct (cwf_assigned_on_trail _ _ Hwf v Hv Hanz) as [_ [Hvt _]].
      replace (vtrail_of_core c0 v <? kc_trail_sz c0) with true by lia.
      reflexivity.
Qed.

Lemma partial_pop_step (num_clauses target_sz : Z) (c0 c : CoreData) :
  CoreWF num_clauses c0 ->
  0 <= target_sz ->
  PartialPopInv num_clauses target_sz c0 c ->
  target_sz < c.(kc_trail_sz) ->
  let next_sz := c.(kc_trail_sz) - 1 in
  let lit := z_nth c.(l_trail) next_sz 0 in
  PartialPopInv num_clauses target_sz c0 (core_unassign_step c next_sz lit).
Proof.
  intros Hwf Htge Hppi Hgt next_sz lit.
  pose proof (ppi_tsz _ _ _ _ Hppi) as Htsz.
  destruct (ppi_arrs _ _ _ _ Hppi) as (Hlvl & Hvtr & Hvph & Hvel & Htr & Hct).
  pose proof (cwf_vars_bnd _ _ Hwf) as Hnb.
  destruct (cwf_trail_entries _ _ Hwf next_sz ltac:(lia))
    as [li [Hli [Hvli [_ [Hali [Hvti _]]]]]].
  assert (Hlit_eq : lit = li).
  { unfold lit. rewrite Htr. apply z_nth_lookup; [lia | exact Hli]. }
  subst li.
  pose proof (CdclModel.valid_lit_n_var _ _ Hvli) as Hvar_lit.
  pose proof (CdclModel.model_lit_index_bounds _ _ Hvli) as Hb_pos.
  pose proof (CdclModel.model_lit_index_bounds _ _ (CdclModel.valid_lit_n_neg _ _ Hvli)) as Hb_neg.
  pose proof (ppi_len_v _ _ _ _ Hppi) as Hlen_v.
  pose proof (ppi_len_r _ _ _ _ Hppi) as Hlen_r.
  pose proof (ppi_vars _ _ _ _ Hppi) as Hvars.
  constructor; simpl; try lia; try exact (ppi_unsat _ _ _ _ Hppi);
    try exact (ppi_lvl _ _ _ _ Hppi); try exact (ppi_prop _ _ _ _ Hppi);
    try exact (ppi_elim _ _ _ _ Hppi); try exact (ppi_ptrs _ _ _ _ Hppi);
    try exact (ppi_arrs _ _ _ _ Hppi).
  - rewrite !length_insert. exact Hlen_v.
  - rewrite length_insert. exact Hlen_r.
  - apply Forall_insert_Z; [apply Forall_insert_Z; [exact (ppi_ib_v _ _ _ _ Hppi) | apply int_bound_0] | apply int_bound_0].
  - apply Forall_insert_Z; [exact (ppi_ib_r _ _ _ _ Hppi) | left; reflexivity].
  - rewrite z_nth_insert_ne; [exact (ppi_r0 _ _ _ _ Hppi) | lia | lia | unfold SatModel.lit_var in Hvar_lit; lia].
  - (* `ppi_vals` *)
    intros l Hvl.
    pose proof (CdclModel.model_lit_index_bounds _ _ Hvl) as Hb_idx_l.
    unfold assign_of_core at 1; simpl. rewrite Hvars.
    destruct Hvl as [Hnz_l Hb_l].
    destruct (Z.eqb_spec l 0); [lia|].
    replace (Z.abs l <=? kc_max_var c0) with true by lia.
    destruct Hvli as [Hnz_lit Hb_lit].
    destruct (Z.eq_dec (SatModel.lit_var l) (SatModel.lit_var lit)) as [Hsame_v | Hdiff_v].
    + (* `l = lit` or `l = -lit` *)
      destruct (InprocessingModel.lit_var_eq_cases l lit Hnz_l Hnz_lit Hsame_v) as [-> | ->].
      * rewrite z_nth_insert_ne; [|lia | lia | apply CdclModel.model_lit_index_neg_disjoint; exact Hnz_lit].
        rewrite z_nth_insert_eq; [|lia].
        rewrite Hvti.
        replace (next_sz <? next_sz) with false by lia.
        destruct (assign_of_core c0 lit =? 0); reflexivity.
      * rewrite z_nth_insert_eq; [|rewrite length_insert; lia].
        rewrite Hsame_v Hvti.
        replace (next_sz <? next_sz) with false by lia.
        destruct (assign_of_core c0 (-lit) =? 0); reflexivity.
    + rewrite z_nth_insert_ne; [|lia | lia | intros Heq; apply Hdiff_v; pose proof (CdclModel.model_lit_index_inj (-lit) l ltac:(lia) Hnz_l Heq); unfold SatModel.lit_var; lia].
      rewrite z_nth_insert_ne; [|lia | lia | intros Heq; apply Hdiff_v; pose proof (CdclModel.model_lit_index_inj lit l Hnz_lit Hnz_l Heq); unfold SatModel.lit_var; lia].
      change (z_nth (l_vals c) (CdclModel.model_lit_index l) 0)
        with (if Z.eqb l 0 then 0 else if Z.abs l <=? kc_max_var c then z_nth (l_vals c) (CdclModel.model_lit_index l) 0 else 0) || idtac.
      pose proof (ppi_vals _ _ _ _ Hppi l (conj Hnz_l Hb_l)) as Hprev.
      unfold assign_of_core in Hprev at 1. rewrite Hvars in Hprev.
      destruct (Z.eqb_spec l 0); [lia|].
      replace (Z.abs l <=? kc_max_var c0) with true in Hprev by lia.
      rewrite Hprev.
      destruct (Z.eqb_spec (assign_of_core c0 l) 0); [reflexivity|].
      destruct (Z.eq_dec (vtrail_of_core c0 (SatModel.lit_var l)) next_sz) as [Heq_vt | Hne_vt].
      * exfalso. apply Hdiff_v.
        pose proof (CdclModel.valid_lit_n_var _ _ (conj Hnz_l Hb_l)) as Hvl_v.
        assert (Hva_nz : assign_of_core c0 (SatModel.lit_var l) <> 0).
        { destruct (cwf_vals_sym _ _ Hwf l (conj Hnz_l Hb_l)) as [_ Hsy].
          unfold SatModel.lit_var; destruct (Z_lt_ge_dec 0 l);
            [replace (Z.abs l) with l by lia; assumption |
             replace (Z.abs l) with (-l) by lia; lia]. }
        destruct (cwf_assigned_on_trail _ _ Hwf _ Hvl_v Hva_nz) as [_ [_ Htr_l]].
        rewrite Heq_vt Hli in Htr_l. inversion Htr_l as [Heq_lit].
        destruct (Z.eqb (assign_of_core c0 (SatModel.lit_var l)) 1);
          unfold SatModel.lit_var in *; lia.
      * unfold next_sz in *.
        destruct (Z.ltb_spec (vtrail_of_core c0 (SatModel.lit_var l)) (kc_trail_sz c));
          destruct (Z.ltb_spec (vtrail_of_core c0 (SatModel.lit_var l)) (kc_trail_sz c - 1)); lia.
  - (* `ppi_reas` *)
    intros v Hv.
    unfold vreason_of_core at 1; simpl.
    change (Z.abs lit) with (SatModel.lit_var lit).
    destruct (Z.eq_dec v (SatModel.lit_var lit)) as [-> | Hne_v].
    + rewrite z_nth_insert_eq; [|lia].
      rewrite Hvti. replace (next_sz <? next_sz) with false by lia.
      destruct (assign_of_core c0 (SatModel.lit_var lit) =? 0); reflexivity.
    + rewrite z_nth_insert_ne; [|lia..].
      pose proof (ppi_reas _ _ _ _ Hppi v Hv) as Hprev.
      unfold vreason_of_core in Hprev at 1. rewrite Hprev.
      destruct (Z.eqb_spec (assign_of_core c0 v) 0) as [Ha0 | Hanz]; [reflexivity|].
      destruct (Z.eq_dec (vtrail_of_core c0 v) next_sz) as [Heq_vt | Hne_vt].
      * exfalso. apply Hne_v.
        destruct (cwf_assigned_on_trail _ _ Hwf v Hv Hanz) as [_ [_ Htr_v]].
        rewrite Heq_vt Hli in Htr_v. inversion Htr_v.
        destruct (Z.eqb (assign_of_core c0 v) 1); unfold SatModel.lit_var in *; lia.
      * unfold next_sz in *.
        destruct (Z.ltb_spec (vtrail_of_core c0 v) (kc_trail_sz c));
          destruct (Z.ltb_spec (vtrail_of_core c0 v) (kc_trail_sz c - 1)); lia.
Qed.

(** Finalize `PartialPopInv` at `c.(kc_trail_sz) = target_sz = control(new_level + 1)`
    into `CoreWF`, `level0_trail_lits` invariance, and `level_counts_of` prefix
    invariance! *)
Lemma partial_pop_finish_wf (num_clauses new_level : Z) (c0 c1 : CoreData) :
  CoreWF num_clauses c0 ->
  0 <= new_level < c0.(kc_level) ->
  let target_sz := control_of_core c0 (new_level + 1) in
  PartialPopInv num_clauses target_sz c0 c1 ->
  c1.(kc_trail_sz) = target_sz ->
  let c_fin :=
    {| kc_max_var         := c1.(kc_max_var);
       kc_unsat           := c1.(kc_unsat);
       kc_level           := new_level;
       kc_trail_sz        := c1.(kc_trail_sz);
       kc_propagated      := Z.min c1.(kc_propagated) c1.(kc_trail_sz);
       kc_eliminated_vars := c1.(kc_eliminated_vars);
       p_vals    := c1.(p_vals);    l_vals    := c1.(l_vals);
       p_vlevel  := c1.(p_vlevel);  l_vlevel  := c1.(l_vlevel);
       p_vtrail  := c1.(p_vtrail);  l_vtrail  := c1.(l_vtrail);
       p_vreason := c1.(p_vreason); l_vreason := c1.(l_vreason);
       p_vphase  := c1.(p_vphase);  l_vphase  := c1.(l_vphase);
       p_velim   := c1.(p_velim);   l_velim   := c1.(l_velim);
       p_trail   := c1.(p_trail);   l_trail   := c1.(l_trail);
       p_control := c1.(p_control); l_control := c1.(l_control) |} in
  CoreWF num_clauses c_fin /\
  level0_trail_lits c_fin = level0_trail_lits c0 /\
  (forall d : nat, (d <= Z.to_nat new_level)%nat ->
     level_counts_of c_fin d = level_counts_of c0 d).
Proof.
  intros Hwf Hnl target_sz Hppi Htsz_eq c_fin.
  destruct (cwf_control_levels _ _ Hwf (new_level + 1) ltac:(lia))
    as [Ht_bnd [Ht_lvl Ht_iff]].
  fold target_sz in Ht_bnd, Ht_lvl, Ht_iff.
  pose proof (ppi_vars _ _ _ _ Hppi) as Hvars.
  pose proof (ppi_prop _ _ _ _ Hppi) as Hprop.
  pose proof (ppi_elim _ _ _ _ Hppi) as Helim.
  destruct (ppi_arrs _ _ _ _ Hppi) as (Hlvl & Hvtr & Hvph & Hvel & Htr & Hct).
  pose proof (cwf_vars_bnd _ _ Hwf).
  pose proof (cwf_lvl_bnd _ _ Hwf).
  pose proof (cwf_tsz_bnd _ _ Hwf).
  pose proof (cwf_prop_bnd _ _ Hwf).
  pose proof (cwf_elim_bnd _ _ Hwf).
  pose proof (cwf_sum_bnd _ _ Hwf).
  assert (Hcfin_vals : forall l, CdclModel.valid_lit_n c0.(kc_max_var) l ->
    assign_of_core c_fin l =
      if (assign_of_core c0 l =? 0) then 0
      else if vtrail_of_core c0 (SatModel.lit_var l) <? target_sz
           then assign_of_core c0 l else 0).
  { intros l Hvl.
    change (assign_of_core c_fin l) with (assign_of_core c1 l).
    rewrite (ppi_vals _ _ _ _ Hppi l Hvl) Htsz_eq. reflexivity. }
  assert (Hcfin_wf : CoreWF num_clauses c_fin).
  { constructor; simpl; try lia.
    - rewrite Hvars. exact (ppi_len_v _ _ _ _ Hppi).
    - rewrite Hlvl Hvars. exact (cwf_len_vlevel _ _ Hwf).
    - rewrite Hvtr Hvars. exact (cwf_len_vtrail _ _ Hwf).
    - rewrite Hvars. exact (ppi_len_r _ _ _ _ Hppi).
    - rewrite Hvph Hvars. exact (cwf_len_vphase _ _ Hwf).
    - rewrite Hvel Hvars. exact (cwf_len_velim _ _ Hwf).
    - rewrite Htr Hvars. exact (cwf_len_trail _ _ Hwf).
    - rewrite Hct Hvars. exact (cwf_len_control _ _ Hwf).
    - exact (ppi_ib_v _ _ _ _ Hppi).
    - rewrite Hlvl Hvars. exact (cwf_ib_vlevel _ _ Hwf).
    - rewrite Hvtr. exact (cwf_ib_vtrail _ _ Hwf).
    - exact (ppi_ib_r _ _ _ _ Hppi).
    - exact (ppi_r0 _ _ _ _ Hppi).
    - rewrite Hvph. exact (cwf_ib_vphase _ _ Hwf).
    - rewrite Hvel. exact (cwf_ib_velim _ _ Hwf).
    - rewrite Htr. exact (cwf_ib_trail _ _ Hwf).
    - rewrite Hct Hvars. exact (cwf_ib_control _ _ Hwf).
    - (* `cwf_vals_sym` *)
      intros l Hvl. rewrite Hvars in Hvl.
      pose proof (CdclModel.valid_lit_n_neg _ _ Hvl) as Hvnl.
      rewrite (Hcfin_vals l Hvl) (Hcfin_vals (-l) Hvnl).
      destruct (cwf_vals_sym _ _ Hwf l Hvl) as [Htri Hsym].
      replace (SatModel.lit_var (-l)) with (SatModel.lit_var l) by (unfold SatModel.lit_var; lia).
      rewrite Hsym.
      destruct (assign_of_core c0 l =? 0) eqn:Heq0.
      + apply Z.eqb_eq in Heq0. rewrite Heq0 /=. lia.
      + apply Z.eqb_neq in Heq0.
        replace (- assign_of_core c0 l =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
        destruct (vtrail_of_core c0 (SatModel.lit_var l) <? target_sz); lia.
    - (* `cwf_elim_count` *)
      rewrite Helim Hvars.
      rewrite -(filter_ext_in
                  (fun v => elim_of_core c0 (Z.of_nat v))
                  (fun v => elim_of_core c_fin (Z.of_nat v))).
      + exact (cwf_elim_count _ _ Hwf).
      + intros vn _. unfold elim_of_core; simpl. rewrite Hvars Hvel. reflexivity.
    - (* `cwf_trail_entries` *)
      intros idx Hidx. rewrite Htsz_eq in Hidx.
      destruct (cwf_trail_entries _ _ Hwf idx ltac:(lia))
        as [li [Hli [Hvli [Heli [Hali [Hvti Hlvli]]]]]].
      exists li.
      rewrite Htr Hvars.
      split; [exact Hli|].
      split; [exact Hvli|].
      split; [unfold elim_of_core in *; simpl; rewrite Hvars Hvel; exact Heli|].
      split.
      + rewrite (Hcfin_vals li Hvli) Hali Hvti.
        replace (1 =? 0) with false by reflexivity.
        replace (idx <? target_sz) with true by lia. reflexivity.
      + unfold vtrail_of_core, vlevel_of_core in *; simpl.
        rewrite Hvars Hvtr Hlvl.
        split; [exact Hvti|].
        assert (Hli_znth : z_nth (l_trail c0) idx 0 = li) by (apply z_nth_lookup; [lia | exact Hli]).
        pose proof (proj1 (Ht_iff idx ltac:(lia)) ltac:(lia)) as Hlt_nl1.
        rewrite Hli_znth in Hlt_nl1.
        unfold vlevel_of_core in Hlt_nl1. lia.
    - (* `cwf_assigned_on_trail` *)
      intros v Hv Hva_nz. rewrite Hvars in Hv.
      assert (Hvv : CdclModel.valid_lit_n c0.(kc_max_var) v) by (unfold CdclModel.valid_lit_n; lia).
      rewrite (Hcfin_vals v Hvv) in Hva_nz *.
      destruct (Z.eqb_spec (assign_of_core c0 v) 0) as [_ | Hc0_nz]; [lia|].
      replace (SatModel.lit_var v) with v in * by (unfold SatModel.lit_var; lia).
      destruct (Z.ltb_spec (vtrail_of_core c0 v) target_sz) as [Hlt_t | _]; [|lia].
      destruct (cwf_assigned_on_trail _ _ Hwf v Hv Hc0_nz) as [Hel_v [Hvt_v Htr_v]].
      split; [unfold elim_of_core in *; simpl; rewrite Hvars Hvel; exact Hel_v|].
      unfold vtrail_of_core in *; simpl. rewrite Hvtr Htsz_eq Htr.
      exact (conj (conj (proj1 Hvt_v) Hlt_t) Htr_v).
    - (* `cwf_unassigned_reason` *)
      intros v Hv Hcond. rewrite Hvars in Hv.
      assert (Hvv : CdclModel.valid_lit_n c0.(kc_max_var) v) by (unfold CdclModel.valid_lit_n; lia).
      rewrite (Hcfin_vals v Hvv) in Hcond.
      replace (SatModel.lit_var v) with v in Hcond by (unfold SatModel.lit_var; lia).
      unfold vreason_of_core; simpl.
      change (z_nth (l_vreason c1) v (-1)) with (vreason_of_core c1 v).
      rewrite (ppi_reas _ _ _ _ Hppi v Hv) Htsz_eq.
      destruct (Z.eqb_spec (assign_of_core c0 v) 0) as [_ | Hc0_nz]; [reflexivity|].
      destruct (Z.ltb_spec (vtrail_of_core c0 v) target_sz); [|reflexivity].
      destruct Hcond as [Hbad | Hlvl0]; [congruence|].
      unfold vlevel_of_core in Hlvl0; simpl in Hlvl0. rewrite Hvars Hlvl in Hlvl0.
      exact (cwf_unassigned_reason _ _ Hwf v Hv (or_intror Hlvl0)).
    - (* `cwf_control_levels` *)
      intros d Hd.
      destruct (cwf_control_levels _ _ Hwf d ltac:(lia)) as [Hcd_bnd [Hcd_lvl Hcd_iff]].
      unfold control_of_core in *; simpl. rewrite Hct Htr Htsz_eq.
      assert (Hcd_lt_t : z_nth (l_control c0) d 0 < target_sz).
      { apply (proj2 (Ht_iff (z_nth (l_control c0) d 0) Hcd_bnd)). lia. }
      split; [lia|].
      unfold vlevel_of_core in *; simpl. rewrite Hvars Hlvl.
      split; [exact Hcd_lvl|].
      intros idx Hidx. exact (Hcd_iff idx ltac:(lia)). }
  split; [exact Hcfin_wf|].
  (* Helper: every element of `trail_list c0` at index `>= target_sz` has `vlevel >= new_level + 1`! *)
  assert (Hsplit_tr : trail_list c0 =
            trail_list c_fin ++
            drop (Z.to_nat target_sz) (take (Z.to_nat c0.(kc_trail_sz)) c0.(l_trail))).
  { unfold trail_list; simpl. rewrite Htr Htsz_eq.
    rewrite -{1}(take_drop (Z.to_nat target_sz) (take (Z.to_nat (kc_trail_sz c0)) (l_trail c0))).
    rewrite take_take Nat.min_l; [reflexivity | lia]. }
  assert (Hsuf_high : forall x,
    In x (drop (Z.to_nat target_sz) (take (Z.to_nat c0.(kc_trail_sz)) c0.(l_trail))) ->
    new_level + 1 <= vlevel_of_core c0 (SatModel.lit_var x)).
  { intros x Hx.
    apply In_iff_lookup in Hx as [j Hj].
    rewrite lookup_drop in Hj.
    apply lookup_take_Some in Hj as [Hj_tr Hj_lt].
    set (idx := Z.of_nat (Z.to_nat target_sz + j)).
    assert (Hx_znth : z_nth c0.(l_trail) idx 0 = x).
    { apply z_nth_lookup; [unfold idx; lia|]. replace (Z.to_nat idx) with (Z.to_nat target_sz + j)%nat by (unfold idx; lia). exact Hj_tr. }
    pose proof (Ht_iff idx ltac:(unfold idx; lia)) as Hiff.
    rewrite Hx_znth in Hiff.
    destruct (Z_lt_ge_dec (vlevel_of_core c0 (SatModel.lit_var x)) (new_level + 1)) as [Hlt | Hge]; [|lia].
    pose proof (proj2 Hiff Hlt). unfold idx in *. lia. }
  assert (Hlvl_eq : forall v, vlevel_of_core c_fin v = vlevel_of_core c0 v).
  { intros v; unfold vlevel_of_core; simpl; rewrite Hvars Hlvl; reflexivity. }
  split.
  - (* `level0_trail_lits c_fin = level0_trail_lits c0` *)
    unfold level0_trail_lits. rewrite Hsplit_tr filter_app.
    assert (Hsuf_nil :
      filter (fun lit => Z.eqb (vlevel_of_core c0 (SatModel.lit_var lit)) 0)
             (drop (Z.to_nat target_sz) (take (Z.to_nat (kc_trail_sz c0)) (l_trail c0))) = []).
    { destruct (filter _ _) as [|y ys] eqn:Hf; [reflexivity|].
      exfalso. assert (Hy : In y (filter (fun lit => Z.eqb (vlevel_of_core c0 (SatModel.lit_var lit)) 0)
                                         (drop (Z.to_nat target_sz) (take (Z.to_nat (kc_trail_sz c0)) (l_trail c0)))))
        by (rewrite Hf; left; reflexivity).
      apply filter_In in Hy as [Hy_in Hy_0].
      apply Z.eqb_eq in Hy_0. pose proof (Hsuf_high y Hy_in). lia. }
    rewrite Hsuf_nil app_nil_r.
    apply filter_ext_in. intros x _. rewrite Hlvl_eq. reflexivity.
  - (* `level_counts_of c_fin d = level_counts_of c0 d` for `d <= new_level` *)
    intros d Hd_le. unfold level_counts_of. rewrite Hsplit_tr filter_app.
    assert (Hsuf_nil :
      filter (fun lit => Nat.eqb (Z.to_nat (vlevel_of_core c0 (SatModel.lit_var lit))) d)
             (drop (Z.to_nat target_sz) (take (Z.to_nat (kc_trail_sz c0)) (l_trail c0))) = []).
    { destruct (filter _ _) as [|y ys] eqn:Hf; [reflexivity|].
      exfalso. assert (Hy : In y (filter (fun lit => Nat.eqb (Z.to_nat (vlevel_of_core c0 (SatModel.lit_var lit))) d)
                                         (drop (Z.to_nat target_sz) (take (Z.to_nat (kc_trail_sz c0)) (l_trail c0)))))
        by (rewrite Hf; left; reflexivity).
      apply filter_In in Hy as [Hy_in Hy_d].
      apply Nat.eqb_eq in Hy_d. pose proof (Hsuf_high y Hy_in). lia. }
    rewrite Hsuf_nil app_nil_r. f_equal.
    apply filter_ext_in. intros x _. rewrite Hlvl_eq. reflexivity.
Qed.

(** Trail level monotonicity (`idx1 <= idx2 -> vlevel(trail[idx1]) <= vlevel(trail[idx2])`)
    and `ReasonInv` trail-entailment theorem (used in `analyze`, `probe_round`,
    and `vivify_round`!): *)
Lemma cwf_trail_level_mono (num_clauses : Z) (c : CoreData) (i1 i2 : Z) :
  CoreWF num_clauses c ->
  0 <= i1 -> i1 <= i2 -> i2 < c.(kc_trail_sz) ->
  vlevel_of_core c (SatModel.lit_var (z_nth c.(l_trail) i1 0)) <=
  vlevel_of_core c (SatModel.lit_var (z_nth c.(l_trail) i2 0)).
Proof.
  intros Hwf Hi1 Hle Hi2.
  set (d1 := vlevel_of_core c (SatModel.lit_var (z_nth c.(l_trail) i1 0))).
  set (d2 := vlevel_of_core c (SatModel.lit_var (z_nth c.(l_trail) i2 0))).
  destruct (Z_le_gt_dec d1 d2) as [Hok | Hgt]; [exact Hok|].
  exfalso.
  destruct (cwf_trail_entries _ _ Hwf i1 ltac:(lia)) as [l1 [Hl1 [_ [_ [_ [_ Hlv1]]]]]].
  destruct (cwf_trail_entries _ _ Hwf i2 ltac:(lia)) as [l2 [Hl2 [_ [_ [_ [_ Hlv2]]]]]].
  assert (Hz1 : z_nth c.(l_trail) i1 0 = l1) by (apply z_nth_lookup; [lia | exact Hl1]).
  assert (Hz2 : z_nth c.(l_trail) i2 0 = l2) by (apply z_nth_lookup; [lia | exact Hl2]).
  unfold d1, d2 in *. rewrite Hz1 in Hgt; rewrite Hz2 in Hgt.
  destruct (cwf_control_levels _ _ Hwf (d2 + 1) ltac:(unfold d2; rewrite Hz2; lia)) as [_ [_ Hiff]].
  unfold d2 in Hiff; rewrite Hz2 in Hiff.
  assert (Hi2_lt : i2 < control_of_core c (vlevel_of_core c (SatModel.lit_var l2) + 1)).
  { apply (proj2 (Hiff i2 ltac:(lia))). rewrite Hz2. lia. }
  assert (Hi1_lt : i1 < control_of_core c (vlevel_of_core c (SatModel.lit_var l2) + 1)) by lia.
  pose proof (proj1 (Hiff i1 ltac:(lia)) Hi1_lt) as Hbad.
  rewrite Hz1 in Hbad. lia.
Qed.

Lemma neg_decisions_mono (c : CoreData) (d1 d2 : Z) :
  0 <= d1 <= d2 ->
  incl (neg_decisions_up_to c d1) (neg_decisions_up_to c d2).
Proof.
  intros Hle x Hx.
  unfold neg_decisions_up_to in *.
  apply in_map_iff in Hx as [k [<- Hk]].
  apply in_seq in Hk.
  apply in_map_iff. exists k. split; [reflexivity | apply in_seq; lia].
Qed.

Theorem reason_inv_trail_entails (F_orig : SatModel.cnf) (kd : KernelData) :
  KernelInv F_orig kd ->
  kd.(kd_core).(kc_unsat) = false ->
  forall idx : Z, 0 <= idx < kd.(kd_core).(kc_trail_sz) ->
    let c   := kd.(kd_core) in
    let lit := z_nth c.(l_trail) idx 0 in
    let d   := vlevel_of_core c (SatModel.lit_var lit) in
    SatModel.entails (F_irred_of kd) (lit :: neg_decisions_up_to c d).
Proof.
  intros Hinv Hnu idx0 Hidx0.
  pose proof (kinv_core F_orig kd Hinv) as Hcwf.
  destruct (ksi_active F_orig kd (kinv_sem F_orig kd Hinv) Hnu)
    as [_ [Hdb_ent Hreas]].
  remember (Z.to_nat idx0) as n eqn:Hn.
  revert idx0 Hidx0 Hn.
  induction n as [n IH] using lt_wf_ind.
  intros idx Hidx ->. cbv zeta.
  set (c := kd.(kd_core)) in *.
  set (db := kd.(kd_db)) in *.
  set (lit := z_nth c.(l_trail) idx 0).
  set (d := vlevel_of_core c (SatModel.lit_var lit)).
  destruct (cwf_trail_entries _ _ Hcwf idx Hidx)
    as [li [Hli [Hvli [_ [Hali [_ Hlvli]]]]]].
  assert (Hlit_li : lit = li) by (unfold lit; apply z_nth_lookup; [lia | exact Hli]).
  subst li.
  destruct (Z.eq_dec d 0) as [Hd0 | Hd_pos].
  - (* Level 0: `[lit]` is directly in `level0_unit_clauses c` <= `F_irred_of kd`! *)
    intros V HV.
    unfold F_irred_of, SatModel.sat_cnf in HV.
    apply Forall_app in HV as [HV_u _].
    rewrite Forall_forall in HV_u.
    assert (Hin_u : In [lit] (level0_unit_clauses c)).
    { unfold level0_unit_clauses. apply (in_map (fun x => [x])).
      unfold level0_trail_lits. apply filter_In. split.
      - unfold trail_list. apply In_iff_lookup. exists (Z.to_nat idx).
        rewrite lookup_take_lt; [exact Hli | lia].
      - apply Z.eqb_eq. exact Hd0. }
    pose proof (HV_u [lit] Hin_u) as Hsat_lit.
    inversion Hsat_lit as [? ? Hev | ? ? Hnil]; subst; [|inversion Hnil].
    constructor 1. exact Hev.
  - (* Level `d > 0`: *)
    assert (Hd_gt : 0 < d) by (unfold d; lia).
    pose proof (Hreas idx Hidx Hd_gt) as Hr.
    cbv zeta in Hr. fold c db lit d in Hr.
    destruct (0 <=? vreason_of_core c (SatModel.lit_var lit)) eqn:Hrc_b.
    + destruct Hr as [Hrc_bnd [Hrc_garb [Hlit_in Hothers]]].
      pose proof (Hdb_ent _ Hrc_bnd Hrc_garb) as Hcl_ent.
      (* Evaluate under any model `V` of `F_irred_of kd`: *)
      intros V HV.
      destruct (InprocessingModel.eval_clause_b V (lit :: neg_decisions_up_to c d)) eqn:Hev_goal.
      * exact (proj1 (InprocessingModel.eval_clause_b_spec V _) Hev_goal).
      * exfalso.
        pose proof (proj1 (InprocessingModel.eval_clause_b_false_iff V _) Hev_goal) as Hall_f.
        pose proof (Hcl_ent V HV) as Hsat_rc.
        unfold SatModel.sat_clause in Hsat_rc.
        apply Exists_exists in Hsat_rc as [q [Hq_in Hq_ev]].
        destruct (Z.eq_dec q lit) as [-> | Hq_ne].
        -- rewrite (Hall_f lit (or_introl eq_refl)) in Hq_ev. discriminate.
        -- destruct (Hothers q Hq_in Hq_ne) as [Hq_m1 Hq_idx].
           pose proof (kinv_db F_orig kd Hinv) as Hdbwf.
           destruct (dbwf_active _ _ _ Hdbwf _ Hrc_bnd Hrc_garb) as [_ [_ [_ Hrc_v]]].
           rewrite Forall_forall in Hrc_v.
           pose proof (proj1 (Hrc_v q Hq_in)) as Hvq.
           pose proof (CdclModel.valid_lit_n_var _ _ Hvq) as Hvq_var.
           assert (Hqv_nz : assign_of_core c (SatModel.lit_var q) <> 0).
           { destruct (cwf_vals_sym _ _ Hcwf q Hvq) as [_ Hsy].
             unfold SatModel.lit_var; destruct Hvq as [Hnz _].
             destruct (Z_lt_ge_dec 0 q);
               [replace (Z.abs q) with q by lia; lia |
                replace (Z.abs q) with (-q) by lia; lia]. }
           destruct (cwf_assigned_on_trail _ _ Hcwf _ Hvq_var Hqv_nz)
             as [_ [Hvt_q Htr_q]].
           set (iq := vtrail_of_core c (SatModel.lit_var q)) in *.
           assert (Htr_nq : z_nth c.(l_trail) iq 0 = -q).
           { rewrite (z_nth_lookup _ _ 0 _ (proj1 Hvt_q) Htr_q).
             destruct (cwf_vals_sym _ _ Hcwf q Hvq) as [_ Hsy].
             unfold SatModel.lit_var. destruct Hvq as [Hnz _].
             destruct (Z_lt_ge_dec 0 q).
             - replace (Z.abs q) with q by lia. rewrite Hq_m1 /=. reflexivity.
             - replace (Z.abs q) with (-q) by lia. rewrite Hsy Hq_m1 /=. lia. }
           assert (Hiq_lt_n : (Z.to_nat iq < Z.to_nat idx)%nat) by lia.
           pose proof (IH (Z.to_nat iq) Hiq_lt_n iq ltac:(lia) eq_refl) as Hent_nq.
           cbv zeta in Hent_nq. fold c in Hent_nq. rewrite Htr_nq in Hent_nq.
           replace (SatModel.lit_var (-q)) with (SatModel.lit_var q) in Hent_nq
             by (unfold SatModel.lit_var; lia).
           pose proof (cwf_trail_level_mono _ c iq idx Hcwf (proj1 Hvt_q) ltac:(lia) (proj2 Hidx)) as Hd_le.
           rewrite Htr_nq in Hd_le.
           replace (SatModel.lit_var (-q)) with (SatModel.lit_var q) in Hd_le
             by (unfold SatModel.lit_var; lia).
           fold lit d in Hd_le.
           pose proof (Hent_nq V HV) as Hsat_nq.
           unfold SatModel.sat_clause in Hsat_nq.
           apply Exists_exists in Hsat_nq as [y [Hy_in Hy_ev]].
           destruct Hy_in as [<- | Hy_dec].
           ++ destruct Hvq as [Hq_nz _].
              pose proof (SatModel.eval_lit_neg V q Hq_nz) as Hneg.
              unfold SatModel.lit_neg in Hneg. rewrite Hq_ev in Hneg. simpl in Hneg. congruence.
           ++ destruct (cwf_trail_entries _ _ Hcwf iq ltac:(lia)) as [liq [Hliq [_ [_ [_ [_ Hlv_iq]]]]]].
              assert (Hliq_eq : -q = liq).
              { rewrite -Htr_nq. apply z_nth_lookup; [lia | exact Hliq]. }
              rewrite -Hliq_eq in Hlv_iq.
              replace (SatModel.lit_var (-q)) with (SatModel.lit_var q) in Hlv_iq
                by (unfold SatModel.lit_var; lia).
              pose proof (neg_decisions_mono c (vlevel_of_core c (SatModel.lit_var q)) d
                            (conj (proj1 Hlv_iq) Hd_le) y Hy_dec) as Hy_in_d.
              rewrite (Hall_f y (or_intror Hy_in_d)) in Hy_ev. discriminate.
    + destruct Hr as [Heq_ctrl | Hent_direct]; [|exact Hent_direct].
      (* Decision literal at `idx = control_of_core c d`: `-lit` is in `neg_decisions_up_to c d`! *)
      intros V _.
      assert (Hin_neg : In (-lit) (neg_decisions_up_to c d)).
      { unfold neg_decisions_up_to. apply in_map_iff.
        exists (Z.to_nat d).
        replace (Z.of_nat (Z.to_nat d)) with d by lia.
        rewrite -Heq_ctrl. split; [reflexivity | apply in_seq; lia]. }
      destruct (SatModel.eval_lit V lit) eqn:Hev_lit.
      * constructor 1. exact Hev_lit.
      * unfold SatModel.sat_clause. apply Exists_exists.
        exists (-lit). split; [right; exact Hin_neg|].
        destruct Hvli as [Hlnz _].
        pose proof (SatModel.eval_lit_neg V lit Hlnz) as Hneg.
        unfold SatModel.lit_neg in Hneg. rewrite Hev_lit in Hneg. exact Hneg.
Qed.

(* ========================================================================== *)
(** ** 4. Concrete BRiCk Method Proofs for Query, Trail & Backtrack Methods   *)
(* ========================================================================== *)

Section TrailMethodProofs.
  Context `{Σ : cpp_logic} {σ : genv}.

  #[local] Abbreviation _field := (@o_field σ).

  Local Definition tu : translation_unit := cadical_core_cpp.source.

  (** 4a. `CdclKernel::abs_lit(int)`: *)
  Theorem wp_m_abs_lit (this lit_p : ptr) (q : Qp) (lit : Z)
      (Q : ptr -> epred) :
    -2147483647 <= lit <= 2147483647 ->
    lit_p |-> primR Tint q$m (Vint lit) **
    (Forall rp : ptr,
       lit_p |-> primR Tint q$m (Vint lit) -*
       rp |-> primR Tint 1$m (Vint (Z.abs lit)) -*
       Q rp)
    |-- wp_method tu m_abs_lit [this; lit_p] Q.
  Proof.
    intros Hb.
    assert (Hib : int_bound lit) by (unfold int_bound; lia).
    assert (Hinb : int_bound (-lit)) by (unfold int_bound; lia).
    apply (wp_method_block1 tu kernel_cls QM Tint "lit"%pstring (AKInt lit) _ this lit_p);
      [reflexivity|].
    iIntros "[_ [Hlit HQ]]".
    try iStopProof; eapply (wp_block_if_then tu _ _ _ _ _ (bool_decide (lit < 0))).
    - intros Kc.
      eapply (wp_op_cmp_int tu _ Blt _ _ lit 0 (bool_decide (lit < 0)));
        [reflexivity | reflexivity | exact Hib | exact int_bound_0 | reflexivity | |].
      + intros K1. eapply (wp_op_local_int_ft _ _ "lit"%pstring lit_p q lit); reflexivity.
      + intros K2. apply wp_op_int_ft; exact int_bound_0.
    - intros Hlt_b. apply bool_decide_eq_true_1 in Hlt_b.
      replace (Z.abs lit) with (-lit) by lia.
      try iStopProof; eapply (wp_block_return_int tu _ _ _ _ (-lit)); [reflexivity | reflexivity |].
      intros Ke. iIntros "[[Hlit HQ] HKe]".
      iApply (wp_op_neg_int_ft tu _ _ lit (lit_p |-> primR Tint q$m (Vint lit))
                with "[$Hlit HQ HKe]"); [reflexivity | exact Hib | exact Hinb | |].
      + intros Ke'.
        iIntros "[Hlit HKe']".
        iApply (wp_op_local_int with "[$Hlit HKe']"); [reflexivity|].
        iIntros "Hlit". iApply ("HKe'" with "[%] Hlit"); exact (ft_nop_id tu).
      + iIntros (ft Hft) "Hlit".
        iApply ("HKe" with "[%]"); [exact Hft|].
        iIntros (rp) "Hrp". iApply Kseq_elim_ret_val. iApply Kmeth_val_ret.
        iApply ("HQ" with "Hlit Hrp").
    - intros Hge_b. apply bool_decide_eq_false_1 in Hge_b.
      replace (Z.abs lit) with lit by lia.
      try iStopProof; eapply (wp_block_return_int tu _ _ _ _ lit); [reflexivity | reflexivity |].
      intros Ke. iIntros "[[Hlit HQ] HKe]".
      iApply (wp_op_local_int with "[$Hlit HQ HKe]"); [reflexivity|].
      iIntros "Hlit".
      iApply ("HKe" with "[%]"); [exact (ft_nop_id tu)|].
      iIntros (rp) "Hrp". iApply Kmeth_val_ret.
      iApply ("HQ" with "Hlit Hrp").
  Qed.

  (** 4b. `CdclKernel::lit_index(int)`: *)
  Theorem wp_m_lit_index (this lit_p : ptr) (q : Qp) (lit : Z)
      (Q : ptr -> epred) :
    -1073741823 <= lit <= 1073741823 ->
    lit_p |-> primR Tint q$m (Vint lit) **
    (Forall rp : ptr,
       lit_p |-> primR Tint q$m (Vint lit) -*
       rp |-> primR Tint 1$m (Vint (CdclModel.model_lit_index lit)) -*
       Q rp)
    |-- wp_method tu m_lit_index [this; lit_p] Q.
  Proof.
    intros Hb.
    assert (Hib : int_bound lit) by (unfold int_bound; lia).
    apply (wp_method_block1 tu kernel_cls QM Tint "lit"%pstring (AKInt lit) _ this lit_p);
      [reflexivity|].
    iIntros "[_ [Hlit HQ]]".
    try iStopProof; eapply (wp_block_if_then tu _ _ _ _ _ (bool_decide (lit > 0))).
    - intros Kc.
      eapply (wp_op_cmp_int tu _ Bgt _ _ lit 0 (bool_decide (lit > 0)));
        [reflexivity | reflexivity | exact Hib | exact int_bound_0 | reflexivity | |].
      + intros K1. eapply (wp_op_local_int_ft _ _ "lit"%pstring lit_p q lit); reflexivity.
      + intros K2. apply wp_op_int_ft; exact int_bound_0.
    - intros Hgt_b. apply bool_decide_eq_true_1 in Hgt_b.
      unfold CdclModel.model_lit_index.
      replace (0 <? lit) with true by lia.
      try iStopProof; eapply (wp_block_return_int tu _ _ _ _ (2 * lit - 2)); [reflexivity | reflexivity |].
      intros Ke. iIntros "[[Hlit HQ] HKe]".
      iApply (wp_op_bin_int tu _ Bsub _ _ (2 * lit) 2 (2 * lit - 2)
                (lit_p |-> primR Tint q$m (Vint lit))
                with "[$Hlit HQ HKe]");
        [reflexivity | reflexivity | unfold int_bound; lia | exact int_bound_2 | unfold int_bound; lia | reflexivity | | |].
      + intros K1.
        eapply (wp_op_bin_int tu _ Bmul _ _ 2 lit (2 * lit));
          [reflexivity | reflexivity | exact int_bound_2 | exact Hib | unfold int_bound; lia | reflexivity | |].
        * intros Ka. apply wp_op_int_ft; exact int_bound_2.
        * intros Kb. iIntros "[Hlit HKb]".
          iApply (wp_op_local_int with "[$Hlit HKb]"); [reflexivity|].
          iIntros "Hlit". iApply ("HKb" with "[%] Hlit"); exact (ft_nop_id tu).
      + intros K2. apply wp_op_int_ft; exact int_bound_2.
      + iIntros (ft Hft) "Hlit".
        iApply ("HKe" with "[%]"); [exact Hft|].
        iIntros (rp) "Hrp". iApply Kseq_elim_ret_val. iApply Kmeth_val_ret.
        iApply ("HQ" with "Hlit Hrp").
    - intros Hle_b. apply bool_decide_eq_false_1 in Hle_b.
      unfold CdclModel.model_lit_index.
      replace (0 <? lit) with false by lia.
      try iStopProof; eapply (wp_block_return_int tu _ _ _ _ (-2 * lit - 1)); [reflexivity | reflexivity |].
      intros Ke. iIntros "[[Hlit HQ] HKe]".
      iApply (wp_op_bin_int tu _ Bsub _ _ (-2 * lit) 1 (-2 * lit - 1)
                (lit_p |-> primR Tint q$m (Vint lit))
                with "[$Hlit HQ HKe]");
        [reflexivity | reflexivity | unfold int_bound; lia | exact int_bound_1 | unfold int_bound; lia | reflexivity | | |].
      + intros K1.
        eapply (wp_op_bin_int tu _ Bmul _ _ (-2) lit (-2 * lit));
          [reflexivity | reflexivity | exact int_bound_m2 | exact Hib | unfold int_bound; lia | reflexivity | |].
        * intros Ka.
          eapply (wp_op_neg_int_ft tu _ _ 2); [reflexivity | exact int_bound_2 | exact int_bound_m2 |].
          intros Ka'. apply wp_op_int_ft; exact int_bound_2.
        * intros Kb. iIntros "[Hlit HKb]".
          iApply (wp_op_local_int with "[$Hlit HKb]"); [reflexivity|].
          iIntros "Hlit". iApply ("HKb" with "[%] Hlit"); exact (ft_nop_id tu).
      + intros K2. apply wp_op_int_ft; exact int_bound_1.
      + iIntros (ft Hft) "Hlit".
        iApply ("HKe" with "[%]"); [exact Hft|].
        iIntros (rp) "Hrp". iApply Kmeth_val_ret.
        iApply ("HQ" with "Hlit Hrp").
  Qed.

  (** Helper member-call declaration & void-call combinators over `tu`: *)
  Lemma wp_decl_mcall1_local (ρ : region) (x arg_nm : ident)
      (fn : obj_name) (m : Method) (ss : list Stmt) (K : Kpred)
      (this arg_p : ptr) (qs qa : Qp) (arg_z res_z : Z) (P Qpost : mpred) :
    x <> arg_nm ->
    _this ρ = this -> _local ρ arg_nm = arg_p ->
    tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed kernel_cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint]))) ->
    is_Some m.(m_body) ->
    (forall (p1 : ptr) (Qm : ptr -> epred),
       this |-> structR kernel_cls qs$m **
       p1 |-> primR Tint 1$m (Vint arg_z) ** P **
       (Forall rp : ptr,
          p1 |-> primR Tint 1$m (Vint arg_z) -*
          Qpost -*
          rp |-> primR Tint 1$m (Vint res_z) -*
          Qm rp)
       |-- wp_method tu m [this; p1] Qm) ->
    this |-> structR kernel_cls qs$m **
    arg_p |-> primR Tint qa$m (Vint arg_z) ** P **
    (Forall addr : ptr,
       Qpost -*
       arg_p |-> primR Tint qa$m (Vint arg_z) -*
       addr |-> primR Tint 1$m (Vint res_z) -*
       wp_block tu (Rbind x addr ρ) ss (Kdel_int addr K))
    |-- wp_block tu ρ
          (Sdecl [Dvar x Tint
            (Some (Emember_call true
              (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint])))
              (Ethis (Tptr (Tnamed kernel_cls)))
              [Ecast Cl2r (Evar arg_nm Tint)]))] :: ss) K.
  Proof.
    intros Hne Hth Harg Hsym Hty Hbdy Hmwp.
    iIntros "(Hst & Harg & HP & Hnext)".
    iApply (wp_block_decl_int_m tu ρ x _ ss K res_z
              (this |-> structR kernel_cls qs$m ** arg_p |-> primR Tint qa$m (Vint arg_z) ** P)
              (Qpost ** arg_p |-> primR Tint qa$m (Vint arg_z))
              with "[$Hst $Harg $HP Hnext]").
    - reflexivity.
    - intros addr Kop. iIntros "[(Hst & Harg & HP) HKop]".
      assert (Harg' : _local (Rbind x addr ρ) arg_nm = arg_p) by
        (unfold _local in *; cbn [get_location]; case_decide; [congruence | exact Harg]).
      iApply wp_operand_models; iIntros "Hmod".
      iApply (wp_op_mcall1_ft tu (Rbind x addr ρ) kernel_cls fn m
                (AKInt arg_z) (RKInt res_z) _ this qs
                (arg_p |-> primR Tint qa$m (Vint arg_z) ** P)
                (Qpost ** arg_p |-> primR Tint qa$m (Vint arg_z))
                with "[$Hmod $Hst $Harg $HP HKop]");
        [exact cadical_tu_cpp17 | exact Hth | exact Hsym | exact Hty | exact Hbdy | reflexivity |
         intros K1; apply (wp_op_local_int_ft _ _ arg_nm arg_p qa arg_z P); exact Harg' | |
         iIntros (ft Hft) "HQ"; iApply ("HKop" with "[%] HQ"); exact Hft].
      intros p1 Qm. iIntros "(Hst & Hp1 & [Harg HP] & HQm)".
      iApply (Hmwp p1 with "[$Hst $Hp1 $HP Harg HQm]").
      iIntros (rp) "Hp1 HQpost Hrp". iApply ("HQm" with "Hp1 [$HQpost $Harg] Hrp").
    - iIntros (addr) "[HQpost Harg] Ha". iApply ("Hnext" with "HQpost Harg Ha").
  Qed.

  Lemma wp_decl_mcall1_neg_local (ρ : region) (x arg_nm : ident)
      (fn : obj_name) (m : Method) (ss : list Stmt) (K : Kpred)
      (this arg_p : ptr) (qs qa : Qp) (arg_z res_z : Z) (P Qpost : mpred) :
    x <> arg_nm ->
    _this ρ = this -> _local ρ arg_nm = arg_p ->
    int_bound arg_z -> int_bound (-arg_z) ->
    tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed kernel_cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint]))) ->
    is_Some m.(m_body) ->
    (forall (p1 : ptr) (Qm : ptr -> epred),
       this |-> structR kernel_cls qs$m **
       p1 |-> primR Tint 1$m (Vint (-arg_z)) ** P **
       (Forall rp : ptr,
          p1 |-> primR Tint 1$m (Vint (-arg_z)) -*
          Qpost -*
          rp |-> primR Tint 1$m (Vint res_z) -*
          Qm rp)
       |-- wp_method tu m [this; p1] Qm) ->
    this |-> structR kernel_cls qs$m **
    arg_p |-> primR Tint qa$m (Vint arg_z) ** P **
    (Forall addr : ptr,
       Qpost -*
       arg_p |-> primR Tint qa$m (Vint arg_z) -*
       addr |-> primR Tint 1$m (Vint res_z) -*
       wp_block tu (Rbind x addr ρ) ss (Kdel_int addr K))
    |-- wp_block tu ρ
          (Sdecl [Dvar x Tint
            (Some (Emember_call true
              (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint])))
              (Ethis (Tptr (Tnamed kernel_cls)))
              [Eunop Uminus (Ecast Cl2r (Evar arg_nm Tint)) Tint]))] :: ss) K.
  Proof.
    intros Hne Hth Harg Hib Hinb Hsym Hty Hbdy Hmwp.
    iIntros "(Hst & Harg & HP & Hnext)".
    iApply (wp_block_decl_int_m tu ρ x _ ss K res_z
              (this |-> structR kernel_cls qs$m ** arg_p |-> primR Tint qa$m (Vint arg_z) ** P)
              (Qpost ** arg_p |-> primR Tint qa$m (Vint arg_z))
              with "[$Hst $Harg $HP Hnext]").
    - reflexivity.
    - intros addr Kop. iIntros "[(Hst & Harg & HP) HKop]".
      assert (Harg' : _local (Rbind x addr ρ) arg_nm = arg_p) by
        (unfold _local in *; cbn [get_location]; case_decide; [congruence | exact Harg]).
      iApply wp_operand_models; iIntros "Hmod".
      iApply (wp_op_mcall1_ft tu (Rbind x addr ρ) kernel_cls fn m
                (AKInt (-arg_z)) (RKInt res_z) _ this qs
                (arg_p |-> primR Tint qa$m (Vint arg_z) ** P)
                (Qpost ** arg_p |-> primR Tint qa$m (Vint arg_z))
                with "[$Hmod $Hst $Harg $HP HKop]");
        [exact cadical_tu_cpp17 | exact Hth | exact Hsym | exact Hty | exact Hbdy | reflexivity |
         intros K1; apply (wp_op_neg_int_ft _ _ _ arg_z);
           [reflexivity | exact Hib | exact Hinb |
            intros K1'; apply (wp_op_local_int_ft _ _ arg_nm arg_p qa arg_z P); exact Harg'] | |
         iIntros (ft Hft) "HQ"; iApply ("HKop" with "[%] HQ"); exact Hft].
      intros p1 Qm. iIntros "(Hst & Hp1 & [Harg HP] & HQm)".
      iApply (Hmwp p1 with "[$Hst $Hp1 $HP Harg HQm]").
      iIntros (rp) "Hp1 HQpost Hrp". iApply ("HQm" with "Hp1 [$HQpost $Harg] Hrp").
    - iIntros (addr) "[HQpost Harg] Ha". iApply ("Hnext" with "HQpost Harg Ha").
  Qed.

  Lemma wp_decl_mcall1_local_bool (ρ : region) (x arg_nm : ident)
      (fn : obj_name) (m : Method) (ss : list Stmt) (K : Kpred)
      (this arg_p : ptr) (qs qa : Qp) (arg_z : Z) (res_b : bool) (P Qpost : mpred) :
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
       (Forall rp : ptr,
          p1 |-> primR Tint 1$m (Vint arg_z) -*
          Qpost -*
          rp |-> primR Tbool 1$m (Vbool res_b) -*
          Qm rp)
       |-- wp_method tu m [this; p1] Qm) ->
    this |-> structR kernel_cls qs$m **
    arg_p |-> primR Tint qa$m (Vint arg_z) ** P **
    (Forall addr : ptr,
       Qpost -*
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
    iIntros "(Hst & Harg & HP & Hnext)".
    iApply (wp_block_decl_bool_m tu ρ x _ ss K res_b
              (this |-> structR kernel_cls qs$m ** arg_p |-> primR Tint qa$m (Vint arg_z) ** P)
              (Qpost ** arg_p |-> primR Tint qa$m (Vint arg_z))
              with "[$Hst $Harg $HP Hnext]").
    - reflexivity.
    - intros addr Kop. iIntros "[(Hst & Harg & HP) HKop]".
      assert (Harg' : _local (Rbind x addr ρ) arg_nm = arg_p) by
        (unfold _local in *; cbn [get_location]; case_decide; [congruence | exact Harg]).
      iApply wp_operand_models; iIntros "Hmod".
      iApply (wp_op_mcall1_ft tu (Rbind x addr ρ) kernel_cls fn m
                (AKInt arg_z) (RKBool res_b) _ this qs
                (arg_p |-> primR Tint qa$m (Vint arg_z) ** P)
                (Qpost ** arg_p |-> primR Tint qa$m (Vint arg_z))
                with "[$Hmod $Hst $Harg $HP HKop]");
        [exact cadical_tu_cpp17 | exact Hth | exact Hsym | exact Hty | exact Hbdy | reflexivity |
         intros K1; apply (wp_op_local_int_ft _ _ arg_nm arg_p qa arg_z P); exact Harg' | |
         iIntros (ft Hft) "HQ"; iApply ("HKop" with "[%] HQ"); exact Hft].
      intros p1 Qm. iIntros "(Hst & Hp1 & [Harg HP] & HQm)".
      iApply (Hmwp p1 with "[$Hst $Hp1 $HP Harg HQm]").
      iIntros (rp) "Hp1 HQpost Hrp". iApply ("HQm" with "Hp1 [$HQpost $Harg] Hrp").
    - iIntros (addr) "[HQpost Harg] Ha". iApply ("Hnext" with "HQpost Harg Ha").
  Qed.

  Lemma wp_decl_mcall0_int (ρ : region) (x : ident)
      (fn : obj_name) (m : Method) (ss : list Stmt) (K : Kpred)
      (this : ptr) (qs : Qp) (res_z : Z) (P Qpost : mpred) :
    _this ρ = this ->
    tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed kernel_cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tint []))) ->
    is_Some m.(m_body) ->
    (forall Qm : ptr -> epred,
       this |-> structR kernel_cls qs$m ** P **
       (Forall rp : ptr, Qpost -* rp |-> primR Tint 1$m (Vint res_z) -* Qm rp)
       |-- wp_method tu m [this] Qm) ->
    this |-> structR kernel_cls qs$m ** P **
    (Forall addr : ptr,
       Qpost -* addr |-> primR Tint 1$m (Vint res_z) -*
       wp_block tu (Rbind x addr ρ) ss (Kdel_int addr K))
    |-- wp_block tu ρ
          (Sdecl [Dvar x Tint
            (Some (Emember_call true
              (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [])))
              (Ethis (Tptr (Tnamed kernel_cls))) []))] :: ss) K.
  Proof.
    intros Hth Hsym Hty Hbdy Hmwp.
    iIntros "(Hst & HP & Hnext)".
    iApply (wp_block_decl_int_m tu ρ x _ ss K res_z
              (this |-> structR kernel_cls qs$m ** P) Qpost
              with "[$Hst $HP Hnext]").
    - reflexivity.
    - intros addr Kop. iIntros "[[Hst HP] HKop]".
      iApply wp_operand_models; iIntros "Hmod".
      iApply (wp_op_mcall0_ft tu (Rbind x addr ρ) kernel_cls fn m (RKInt res_z) this qs P Qpost
                with "[$Hmod $Hst $HP HKop]");
        [exact cadical_tu_cpp17 | exact Hth | exact Hsym | exact Hty | exact Hbdy | exact Hmwp |
         iIntros (ft Hft) "HQ"; iApply ("HKop" with "[%] HQ"); exact Hft].
    - iIntros (addr) "HQpost Ha". iApply ("Hnext" with "HQpost Ha").
  Qed.

  Lemma wp_decl_mcall0_bool (ρ : region) (x : ident)
      (fn : obj_name) (m : Method) (ss : list Stmt) (K : Kpred)
      (this : ptr) (qs : Qp) (res_b : bool) (P Qpost : mpred) :
    _this ρ = this ->
    tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed kernel_cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tbool []))) ->
    is_Some m.(m_body) ->
    (forall Qm : ptr -> epred,
       this |-> structR kernel_cls qs$m ** P **
       (Forall rp : ptr, Qpost -* rp |-> primR Tbool 1$m (Vbool res_b) -* Qm rp)
       |-- wp_method tu m [this] Qm) ->
    this |-> structR kernel_cls qs$m ** P **
    (Forall addr : ptr,
       Qpost -* addr |-> primR Tbool 1$m (Vbool res_b) -*
       wp_block tu (Rbind x addr ρ) ss (Kdel_bool addr K))
    |-- wp_block tu ρ
          (Sdecl [Dvar x Tbool
            (Some (Emember_call true
              (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tbool [])))
              (Ethis (Tptr (Tnamed kernel_cls))) []))] :: ss) K.
  Proof.
    intros Hth Hsym Hty Hbdy Hmwp.
    iIntros "(Hst & HP & Hnext)".
    iApply (wp_block_decl_bool_m tu ρ x _ ss K res_b
              (this |-> structR kernel_cls qs$m ** P) Qpost
              with "[$Hst $HP Hnext]").
    - reflexivity.
    - intros addr Kop. iIntros "[[Hst HP] HKop]".
      iApply wp_operand_models; iIntros "Hmod".
      iApply (wp_op_mcall0_ft tu (Rbind x addr ρ) kernel_cls fn m (RKBool res_b) this qs P Qpost
                with "[$Hmod $Hst $HP HKop]");
        [exact cadical_tu_cpp17 | exact Hth | exact Hsym | exact Hty | exact Hbdy | exact Hmwp |
         iIntros (ft Hft) "HQ"; iApply ("HKop" with "[%] HQ"); exact Hft].
    - iIntros (addr) "HQpost Ha". iApply ("Hnext" with "HQpost Ha").
  Qed.

  Lemma wp_expr_mcall0 (ρ : region)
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
    iApply wp_operand_models; iIntros "Hmod".
    iApply (wp_op_mcall0_ft tu ρ kernel_cls fn m RKVoid this qs P Qpost
              with "[$Hmod $Hst $HP HKe]");
      [exact cadical_tu_cpp17 | exact Hth | exact Hsym | exact Hty | exact Hbdy | exact Hmwp |
       iIntros (ft Hft) "HQ"; iApply ("HKe" with "[%] HQ"); exact Hft].
  Qed.

  Lemma wp_expr_mcall1_local (ρ : region) (arg_nm : ident)
      (fn : obj_name) (m : Method) (ss : list Stmt) (K : Kpred)
      (this arg_p : ptr) (qs qa : Qp) (arg_z : Z) (P Qpost : mpred) :
    _this ρ = this -> _local ρ arg_nm = arg_p ->
    tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed kernel_cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint]))) ->
    is_Some m.(m_body) ->
    (forall (p1 : ptr) (Qm : ptr -> epred),
       this |-> structR kernel_cls qs$m **
       p1 |-> primR Tint 1$m (Vint arg_z) ** P **
       (Forall rp : ptr,
          p1 |-> primR Tint 1$m (Vint arg_z) -*
          Qpost -*
          rp |-> primR Tvoid 1$m Vvoid -*
          Qm rp)
       |-- wp_method tu m [this; p1] Qm) ->
    this |-> structR kernel_cls qs$m **
    arg_p |-> primR Tint qa$m (Vint arg_z) ** P **
    (Qpost -* arg_p |-> primR Tint qa$m (Vint arg_z) -* wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Emember_call true
            (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint])))
            (Ethis (Tptr (Tnamed kernel_cls)))
            [Ecast Cl2r (Evar arg_nm Tint)]) :: ss) K.
  Proof.
    intros Hth Harg Hsym Hty Hbdy Hmwp.
    iIntros "(Hst & Harg & HP & Hnext)".
    iApply (wp_block_expr_m tu ρ _ ss K Vvoid
              (this |-> structR kernel_cls qs$m ** arg_p |-> primR Tint qa$m (Vint arg_z) ** P)
              (Qpost ** arg_p |-> primR Tint qa$m (Vint arg_z))
              with "[$Hst $Harg $HP Hnext]");
      [reflexivity | reflexivity | | iIntros "[HQ Harg]"; iApply ("Hnext" with "HQ Harg")].
    intros Ke. iIntros "[(Hst & Harg & HP) HKe]".
    iApply wp_operand_models; iIntros "Hmod".
    iApply (wp_op_mcall1_ft tu ρ kernel_cls fn m (AKInt arg_z) RKVoid _ this qs
              (arg_p |-> primR Tint qa$m (Vint arg_z) ** P)
              (Qpost ** arg_p |-> primR Tint qa$m (Vint arg_z))
              with "[$Hmod $Hst $Harg $HP HKe]");
      [exact cadical_tu_cpp17 | exact Hth | exact Hsym | exact Hty | exact Hbdy | reflexivity |
       intros K1; apply (wp_op_local_int_ft _ _ arg_nm arg_p qa arg_z P); exact Harg | |
       iIntros (ft Hft) "HQ"; iApply ("HKe" with "[%] HQ"); exact Hft].
    intros p1 Qm. iIntros "(Hst & Hp1 & [Harg HP] & HQm)".
    iApply (Hmwp p1 with "[$Hst $Hp1 $HP Harg HQm]").
    iIntros (rp) "Hp1 HQpost Hrp". iApply ("HQm" with "Hp1 [$HQpost $Harg] Hrp").
  Qed.

  Lemma wp_expr_mcall1_const (ρ : region)
      (fn : obj_name) (m : Method) (ss : list Stmt) (K : Kpred)
      (this : ptr) (qs : Qp) (c : Z) (P Qpost : mpred) :
    _this ρ = this -> int_bound c ->
    tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed kernel_cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint]))) ->
    is_Some m.(m_body) ->
    (forall (p1 : ptr) (Qm : ptr -> epred),
       this |-> structR kernel_cls qs$m **
       p1 |-> primR Tint 1$m (Vint c) ** P **
       (Forall rp : ptr,
          p1 |-> primR Tint 1$m (Vint c) -*
          Qpost -*
          rp |-> primR Tvoid 1$m Vvoid -*
          Qm rp)
       |-- wp_method tu m [this; p1] Qm) ->
    this |-> structR kernel_cls qs$m ** P ** (Qpost -* wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Emember_call true
            (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint])))
            (Ethis (Tptr (Tnamed kernel_cls)))
            [Eint c Tint]) :: ss) K.
  Proof.
    intros Hth Hc Hsym Hty Hbdy Hmwp.
    iIntros "(Hst & HP & Hnext)".
    iApply (wp_block_expr_m tu ρ _ ss K Vvoid
              (this |-> structR kernel_cls qs$m ** P) Qpost
              with "[$Hst $HP Hnext]");
      [reflexivity | reflexivity | | iExact "Hnext"].
    intros Ke. iIntros "[[Hst HP] HKe]".
    iApply wp_operand_models; iIntros "Hmod".
    iApply (wp_op_mcall1_ft tu ρ kernel_cls fn m (AKInt c) RKVoid _ this qs P Qpost
              with "[$Hmod $Hst $HP HKe]");
      [exact cadical_tu_cpp17 | exact Hth | exact Hsym | exact Hty | exact Hbdy | reflexivity |
       intros K1; apply wp_op_int_ft; exact Hc | exact Hmwp |
       iIntros (ft Hft) "HQ"; iApply ("HKe" with "[%] HQ"); exact Hft].
  Qed.

  Lemma wp_expr_mcall1_bool_local (ρ : region) (arg_nm : ident)
      (fn : obj_name) (m : Method) (ss : list Stmt) (K : Kpred)
      (this arg_p : ptr) (qs qa : Qp) (arg_b : bool) (P Qpost : mpred) :
    _this ρ = this -> _local ρ arg_nm = arg_p ->
    tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed kernel_cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tbool]))) ->
    is_Some m.(m_body) ->
    (forall (p1 : ptr) (Qm : ptr -> epred),
       this |-> structR kernel_cls qs$m **
       p1 |-> primR Tbool 1$m (Vbool arg_b) ** P **
       (Forall rp : ptr,
          p1 |-> primR Tbool 1$m (Vbool arg_b) -*
          Qpost -*
          rp |-> primR Tvoid 1$m Vvoid -*
          Qm rp)
       |-- wp_method tu m [this; p1] Qm) ->
    this |-> structR kernel_cls qs$m **
    arg_p |-> primR Tbool qa$m (Vbool arg_b) ** P **
    (Qpost -* arg_p |-> primR Tbool qa$m (Vbool arg_b) -* wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Emember_call true
            (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tbool])))
            (Ethis (Tptr (Tnamed kernel_cls)))
            [Ecast Cl2r (Evar arg_nm Tbool)]) :: ss) K.
  Proof.
    intros Hth Harg Hsym Hty Hbdy Hmwp.
    iIntros "(Hst & Harg & HP & Hnext)".
    iApply (wp_block_expr_m tu ρ _ ss K Vvoid
              (this |-> structR kernel_cls qs$m ** arg_p |-> primR Tbool qa$m (Vbool arg_b) ** P)
              (Qpost ** arg_p |-> primR Tbool qa$m (Vbool arg_b))
              with "[$Hst $Harg $HP Hnext]");
      [reflexivity | reflexivity | | iIntros "[HQ Harg]"; iApply ("Hnext" with "HQ Harg")].
    intros Ke. iIntros "[(Hst & Harg & HP) HKe]".
    iApply wp_operand_models; iIntros "Hmod".
    iApply (wp_op_mcall1_ft tu ρ kernel_cls fn m (AKBool arg_b) RKVoid _ this qs
              (arg_p |-> primR Tbool qa$m (Vbool arg_b) ** P)
              (Qpost ** arg_p |-> primR Tbool qa$m (Vbool arg_b))
              with "[$Hmod $Hst $Harg $HP HKe]");
      [exact cadical_tu_cpp17 | exact Hth | exact Hsym | exact Hty | exact Hbdy | reflexivity |
       intros K1; apply (wp_op_local_bool_ft _ _ arg_nm arg_p qa arg_b P); exact Harg | |
       iIntros (ft Hft) "HQ"; iApply ("HKe" with "[%] HQ"); exact Hft].
    intros p1 Qm. iIntros "(Hst & Hp1 & [Harg HP] & HQm)".
    iApply (Hmwp p1 with "[$Hst $Hp1 $HP Harg HQm]").
    iIntros (rp) "Hp1 HQpost Hrp". iApply ("HQm" with "Hp1 [$HQpost $Harg] Hrp").
  Qed.

  Lemma wp_expr_mcall1_bool_const (ρ : region)
      (fn : obj_name) (m : Method) (ss : list Stmt) (K : Kpred)
      (this : ptr) (qs : Qp) (b : bool) (P Qpost : mpred) :
    _this ρ = this ->
    tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed kernel_cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tbool]))) ->
    is_Some m.(m_body) ->
    (forall (p1 : ptr) (Qm : ptr -> epred),
       this |-> structR kernel_cls qs$m **
       p1 |-> primR Tbool 1$m (Vbool b) ** P **
       (Forall rp : ptr,
          p1 |-> primR Tbool 1$m (Vbool b) -*
          Qpost -*
          rp |-> primR Tvoid 1$m Vvoid -*
          Qm rp)
       |-- wp_method tu m [this; p1] Qm) ->
    this |-> structR kernel_cls qs$m ** P ** (Qpost -* wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Emember_call true
            (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tbool])))
            (Ethis (Tptr (Tnamed kernel_cls)))
            [Ebool b]) :: ss) K.
  Proof.
    intros Hth Hsym Hty Hbdy Hmwp.
    iIntros "(Hst & HP & Hnext)".
    iApply (wp_block_expr_m tu ρ _ ss K Vvoid
              (this |-> structR kernel_cls qs$m ** P) Qpost
              with "[$Hst $HP Hnext]");
      [reflexivity | reflexivity | | iExact "Hnext"].
    intros Ke. iIntros "[[Hst HP] HKe]".
    iApply wp_operand_models; iIntros "Hmod".
    iApply (wp_op_mcall1_ft tu ρ kernel_cls fn m (AKBool b) RKVoid _ this qs P Qpost
              with "[$Hmod $Hst $HP HKe]");
      [exact cadical_tu_cpp17 | exact Hth | exact Hsym | exact Hty | exact Hbdy | reflexivity |
       intros K1; apply wp_op_bool_ft | exact Hmwp |
       iIntros (ft Hft) "HQ"; iApply ("HKe" with "[%] HQ"); exact Hft].
  Qed.

  Lemma wp_expr_mcall2_locals (ρ : region) (a1_nm a2_nm : ident)
      (fn : obj_name) (m : Method) (ss : list Stmt) (K : Kpred)
      (this p1_loc p2_loc : ptr) (qs q1 q2 : Qp) (z1 z2 : Z) (P Qpost : mpred) :
    _this ρ = this -> _local ρ a1_nm = p1_loc -> _local ρ a2_nm = p2_loc ->
    tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed kernel_cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint; Tint]))) ->
    is_Some m.(m_body) ->
    (forall (pa1 pa2 : ptr) (Qm : ptr -> epred),
       this |-> structR kernel_cls qs$m **
       pa1 |-> primR Tint 1$m (Vint z1) **
       pa2 |-> primR Tint 1$m (Vint z2) ** P **
       (Forall rp : ptr,
          pa1 |-> primR Tint 1$m (Vint z1) -*
          pa2 |-> primR Tint 1$m (Vint z2) -*
          Qpost -*
          rp |-> primR Tvoid 1$m Vvoid -*
          Qm rp)
       |-- wp_method tu m [this; pa1; pa2] Qm) ->
    this |-> structR kernel_cls qs$m **
    p1_loc |-> primR Tint q1$m (Vint z1) **
    p2_loc |-> primR Tint q2$m (Vint z2) ** P **
    (Qpost -*
     p1_loc |-> primR Tint q1$m (Vint z1) -*
     p2_loc |-> primR Tint q2$m (Vint z2) -*
     wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Emember_call true
            (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint; Tint])))
            (Ethis (Tptr (Tnamed kernel_cls)))
            [Ecast Cl2r (Evar a1_nm Tint); Ecast Cl2r (Evar a2_nm Tint)]) :: ss) K.
  Proof.
    intros Hth Hl1 Hl2 Hsym Hty Hbdy Hmwp.
    iIntros "(Hst & Ha1 & Ha2 & HP & Hnext)".
    iApply (wp_block_expr_m tu ρ _ ss K Vvoid
              (this |-> structR kernel_cls qs$m **
               p1_loc |-> primR Tint q1$m (Vint z1) **
               p2_loc |-> primR Tint q2$m (Vint z2) ** P)
              (Qpost ** p1_loc |-> primR Tint q1$m (Vint z1) ** p2_loc |-> primR Tint q2$m (Vint z2))
              with "[$Hst $Ha1 $Ha2 $HP Hnext]");
      [reflexivity | reflexivity | |
       iIntros "(HQ & Ha1 & Ha2)"; iApply ("Hnext" with "HQ Ha1 Ha2")].
    intros Ke. iIntros "[(Hst & Ha1 & Ha2 & HP) HKe]".
    iApply wp_operand_models; iIntros "Hmod".
    iApply (wp_op_mcall2 tu ρ kernel_cls fn m (AKInt z1) (AKInt z2) RKVoid _ _ this qs
              (p1_loc |-> primR Tint q1$m (Vint z1) ** p2_loc |-> primR Tint q2$m (Vint z2) ** P)
              (Qpost ** p1_loc |-> primR Tint q1$m (Vint z1) ** p2_loc |-> primR Tint q2$m (Vint z2))
              with "[$Hmod $Hst $Ha1 $Ha2 $HP HKe]");
      [exact cadical_tu_cpp17 | exact Hth | exact Hsym | exact Hty | exact Hbdy |
       reflexivity | reflexivity |
       intros K1; apply (wp_op_local_int_ft _ _ a1_nm p1_loc q1 z1 _); exact Hl1 | | |
       iIntros (ft Hft) "HQ"; iApply ("HKe" with "[%] HQ"); exact Hft].
    - intros K2. iIntros "[(Ha1 & Ha2 & HP) HK2]".
      iApply (wp_op_local_int with "[$Ha2 Ha1 HP HK2]"); [exact Hl2|].
      iIntros "Ha2". iApply ("HK2" with "[%] [$Ha1 $Ha2 $HP]"); exact (ft_nop_id tu).
    - intros pa1 pa2 Qm. iIntros "(Hst & Hpa1 & Hpa2 & (Ha1 & Ha2 & HP) & HQm)".
      iApply (Hmwp pa1 pa2 with "[$Hst $Hpa1 $Hpa2 $HP Ha1 Ha2 HQm]").
      iIntros (rp) "Hpa1 Hpa2 HQpost Hrp".
      iApply ("HQm" with "Hpa1 Hpa2 [$HQpost $Ha1 $Ha2] Hrp").
  Qed.

  Lemma wp_expr_mcall2_local_neg_const (ρ : region) (a1_nm : ident)
      (fn : obj_name) (m : Method) (ss : list Stmt) (K : Kpred)
      (this p1_loc : ptr) (qs q1 : Qp) (z1 c : Z) (P Qpost : mpred) :
    _this ρ = this -> _local ρ a1_nm = p1_loc ->
    int_bound c -> int_bound (-c) ->
    tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed kernel_cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint; Tint]))) ->
    is_Some m.(m_body) ->
    (forall (pa1 pa2 : ptr) (Qm : ptr -> epred),
       this |-> structR kernel_cls qs$m **
       pa1 |-> primR Tint 1$m (Vint z1) **
       pa2 |-> primR Tint 1$m (Vint (-c)) ** P **
       (Forall rp : ptr,
          pa1 |-> primR Tint 1$m (Vint z1) -*
          pa2 |-> primR Tint 1$m (Vint (-c)) -*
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
            [Ecast Cl2r (Evar a1_nm Tint); Eunop Uminus (Eint c Tint) Tint]) :: ss) K.
  Proof.
    intros Hth Hl1 Hc Hnc Hsym Hty Hbdy Hmwp.
    iIntros "(Hst & Ha1 & HP & Hnext)".
    iApply (wp_block_expr_m tu ρ _ ss K Vvoid
              (this |-> structR kernel_cls qs$m ** p1_loc |-> primR Tint q1$m (Vint z1) ** P)
              (Qpost ** p1_loc |-> primR Tint q1$m (Vint z1))
              with "[$Hst $Ha1 $HP Hnext]");
      [reflexivity | reflexivity | |
       iIntros "[HQ Ha1]"; iApply ("Hnext" with "HQ Ha1")].
    intros Ke. iIntros "[(Hst & Ha1 & HP) HKe]".
    iApply wp_operand_models; iIntros "Hmod".
    iApply (wp_op_mcall2 tu ρ kernel_cls fn m (AKInt z1) (AKInt (-c)) RKVoid _ _ this qs
              (p1_loc |-> primR Tint q1$m (Vint z1) ** P)
              (Qpost ** p1_loc |-> primR Tint q1$m (Vint z1))
              with "[$Hmod $Hst $Ha1 $HP HKe]");
      [exact cadical_tu_cpp17 | exact Hth | exact Hsym | exact Hty | exact Hbdy |
       reflexivity | reflexivity |
       intros K1; apply (wp_op_local_int_ft _ _ a1_nm p1_loc q1 z1 P); exact Hl1 |
       intros K2; apply (wp_op_neg_int_ft _ _ _ c);
         [reflexivity | exact Hc | exact Hnc | intros ?; apply wp_op_int_ft; exact Hc] | |
       iIntros (ft Hft) "HQ"; iApply ("HKe" with "[%] HQ"); exact Hft].
    intros pa1 pa2 Qm. iIntros "(Hst & Hpa1 & Hpa2 & [Ha1 HP] & HQm)".
    iApply (Hmwp pa1 pa2 with "[$Hst $Hpa1 $Hpa2 $HP Ha1 HQm]").
    iIntros (rp) "Hpa1 Hpa2 HQpost Hrp".
    iApply ("HQm" with "Hpa1 Hpa2 [$HQpost $Ha1] Hrp").
  Qed.

  Lemma wp_expr_mcall3_locals (ρ : region) (a1_nm a2_nm a3_nm : ident)
      (fn : obj_name) (m : Method) (ss : list Stmt) (K : Kpred)
      (this p1_loc p2_loc p3_loc : ptr) (qs q1 q2 q3 : Qp) (z1 z2 z3 : Z) (P Qpost : mpred) :
    _this ρ = this ->
    _local ρ a1_nm = p1_loc -> _local ρ a2_nm = p2_loc -> _local ρ a3_nm = p3_loc ->
    tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed kernel_cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint; Tint; Tint]))) ->
    is_Some m.(m_body) ->
    (forall (pa1 pa2 pa3 : ptr) (Qm : ptr -> epred),
       this |-> structR kernel_cls qs$m **
       pa1 |-> primR Tint 1$m (Vint z1) **
       pa2 |-> primR Tint 1$m (Vint z2) **
       pa3 |-> primR Tint 1$m (Vint z3) ** P **
       (Forall rp : ptr,
          pa1 |-> primR Tint 1$m (Vint z1) -*
          pa2 |-> primR Tint 1$m (Vint z2) -*
          pa3 |-> primR Tint 1$m (Vint z3) -*
          Qpost -*
          rp |-> primR Tvoid 1$m Vvoid -*
          Qm rp)
       |-- wp_method tu m [this; pa1; pa2; pa3] Qm) ->
    this |-> structR kernel_cls qs$m **
    p1_loc |-> primR Tint q1$m (Vint z1) **
    p2_loc |-> primR Tint q2$m (Vint z2) **
    p3_loc |-> primR Tint q3$m (Vint z3) ** P **
    (Qpost -*
     p1_loc |-> primR Tint q1$m (Vint z1) -*
     p2_loc |-> primR Tint q2$m (Vint z2) -*
     p3_loc |-> primR Tint q3$m (Vint z3) -*
     wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sexpr (Emember_call true
            (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint; Tint; Tint])))
            (Ethis (Tptr (Tnamed kernel_cls)))
            [Ecast Cl2r (Evar a1_nm Tint); Ecast Cl2r (Evar a2_nm Tint); Ecast Cl2r (Evar a3_nm Tint)]) :: ss) K.
  Proof.
    intros Hth Hl1 Hl2 Hl3 Hsym Hty Hbdy Hmwp.
    iIntros "(Hst & Ha1 & Ha2 & Ha3 & HP & Hnext)".
    iApply (wp_block_expr_m tu ρ _ ss K Vvoid
              (this |-> structR kernel_cls qs$m **
               p1_loc |-> primR Tint q1$m (Vint z1) **
               p2_loc |-> primR Tint q2$m (Vint z2) **
               p3_loc |-> primR Tint q3$m (Vint z3) ** P)
              (Qpost ** p1_loc |-> primR Tint q1$m (Vint z1) **
               p2_loc |-> primR Tint q2$m (Vint z2) ** p3_loc |-> primR Tint q3$m (Vint z3))
              with "[$Hst $Ha1 $Ha2 $Ha3 $HP Hnext]");
      [reflexivity | reflexivity | |
       iIntros "(HQ & Ha1 & Ha2 & Ha3)"; iApply ("Hnext" with "HQ Ha1 Ha2 Ha3")].
    intros Ke. iIntros "[(Hst & Ha1 & Ha2 & Ha3 & HP) HKe]".
    iApply wp_operand_models; iIntros "Hmod".
    iApply (wp_op_mcall3 tu ρ kernel_cls fn m (AKInt z1) (AKInt z2) (AKInt z3) RKVoid _ _ _ this qs
              (p1_loc |-> primR Tint q1$m (Vint z1) **
               p2_loc |-> primR Tint q2$m (Vint z2) **
               p3_loc |-> primR Tint q3$m (Vint z3) ** P)
              (Qpost ** p1_loc |-> primR Tint q1$m (Vint z1) **
               p2_loc |-> primR Tint q2$m (Vint z2) ** p3_loc |-> primR Tint q3$m (Vint z3))
              with "[$Hmod $Hst $Ha1 $Ha2 $Ha3 $HP HKe]");
      [exact cadical_tu_cpp17 | exact Hth | exact Hsym | exact Hty | exact Hbdy |
       reflexivity | reflexivity | reflexivity |
       intros K1; apply (wp_op_local_int_ft _ _ a1_nm p1_loc q1 z1 _); exact Hl1 | | | |
       iIntros (ft Hft) "HQ"; iApply ("HKe" with "[%] HQ"); exact Hft].
    - intros K2. iIntros "[(Ha1 & Ha2 & Ha3 & HP) HK2]".
      iApply (wp_op_local_int with "[$Ha2 Ha1 Ha3 HP HK2]"); [exact Hl2|].
      iIntros "Ha2". iApply ("HK2" with "[%] [$Ha1 $Ha2 $Ha3 $HP]"); exact (ft_nop_id tu).
    - intros K3. iIntros "[(Ha1 & Ha2 & Ha3 & HP) HK3]".
      iApply (wp_op_local_int with "[$Ha3 Ha1 Ha2 HP HK3]"); [exact Hl3|].
      iIntros "Ha3". iApply ("HK3" with "[%] [$Ha1 $Ha2 $Ha3 $HP]"); exact (ft_nop_id tu).
    - intros pa1 pa2 pa3 Qm. iIntros "(Hst & Hpa1 & Hpa2 & Hpa3 & (Ha1 & Ha2 & Ha3 & HP) & HQm)".
      iApply (Hmwp pa1 pa2 pa3 with "[$Hst $Hpa1 $Hpa2 $Hpa3 $HP Ha1 Ha2 Ha3 HQm]").
      iIntros (rp) "Hpa1 Hpa2 Hpa3 HQpost Hrp".
      iApply ("HQm" with "Hpa1 Hpa2 Hpa3 [$HQpost $Ha1 $Ha2 $Ha3] Hrp").
  Qed.

  Lemma wp_decl_mcall3_locals (ρ : region) (x a1_nm a2_nm a3_nm : ident)
      (fn : obj_name) (m : Method) (ss : list Stmt) (K : Kpred)
      (this p1_loc p2_loc p3_loc : ptr) (qs q1 q2 q3 : Qp)
      (z1 z2 z3 res_z : Z) (P Qpost : mpred) :
    x <> a1_nm -> x <> a2_nm -> x <> a3_nm ->
    _this ρ = this ->
    _local ρ a1_nm = p1_loc -> _local ρ a2_nm = p2_loc -> _local ρ a3_nm = p3_loc ->
    tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed kernel_cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint; Tint; Tint]))) ->
    is_Some m.(m_body) ->
    (forall (pa1 pa2 pa3 : ptr) (Qm : ptr -> epred),
       this |-> structR kernel_cls qs$m **
       pa1 |-> primR Tint 1$m (Vint z1) **
       pa2 |-> primR Tint 1$m (Vint z2) **
       pa3 |-> primR Tint 1$m (Vint z3) ** P **
       (Forall rp : ptr,
          pa1 |-> primR Tint 1$m (Vint z1) -*
          pa2 |-> primR Tint 1$m (Vint z2) -*
          pa3 |-> primR Tint 1$m (Vint z3) -*
          Qpost -*
          rp |-> primR Tint 1$m (Vint res_z) -*
          Qm rp)
       |-- wp_method tu m [this; pa1; pa2; pa3] Qm) ->
    this |-> structR kernel_cls qs$m **
    p1_loc |-> primR Tint q1$m (Vint z1) **
    p2_loc |-> primR Tint q2$m (Vint z2) **
    p3_loc |-> primR Tint q3$m (Vint z3) ** P **
    (Forall addr : ptr,
       Qpost -*
       p1_loc |-> primR Tint q1$m (Vint z1) -*
       p2_loc |-> primR Tint q2$m (Vint z2) -*
       p3_loc |-> primR Tint q3$m (Vint z3) -*
       addr |-> primR Tint 1$m (Vint res_z) -*
       wp_block tu (Rbind x addr ρ) ss (Kdel_int addr K))
    |-- wp_block tu ρ
          (Sdecl [Dvar x Tint
            (Some (Emember_call true
              (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint; Tint; Tint])))
              (Ethis (Tptr (Tnamed kernel_cls)))
              [Ecast Cl2r (Evar a1_nm Tint); Ecast Cl2r (Evar a2_nm Tint); Ecast Cl2r (Evar a3_nm Tint)]))] :: ss) K.
  Proof.
    intros Hne1 Hne2 Hne3 Hth Hl1 Hl2 Hl3 Hsym Hty Hbdy Hmwp.
    iIntros "(Hst & Ha1 & Ha2 & Ha3 & HP & Hnext)".
    iApply (wp_block_decl_int_m tu ρ x _ ss K res_z
              (this |-> structR kernel_cls qs$m **
               p1_loc |-> primR Tint q1$m (Vint z1) **
               p2_loc |-> primR Tint q2$m (Vint z2) **
               p3_loc |-> primR Tint q3$m (Vint z3) ** P)
              (Qpost ** p1_loc |-> primR Tint q1$m (Vint z1) **
               p2_loc |-> primR Tint q2$m (Vint z2) ** p3_loc |-> primR Tint q3$m (Vint z3))
              with "[$Hst $Ha1 $Ha2 $Ha3 $HP Hnext]").
    - reflexivity.
    - intros addr Kop. iIntros "[(Hst & Ha1 & Ha2 & Ha3 & HP) HKop]".
      assert (Hl1' : _local (Rbind x addr ρ) a1_nm = p1_loc) by
        (unfold _local in *; cbn [get_location]; case_decide; [congruence | exact Hl1]).
      assert (Hl2' : _local (Rbind x addr ρ) a2_nm = p2_loc) by
        (unfold _local in *; cbn [get_location]; case_decide; [congruence | exact Hl2]).
      assert (Hl3' : _local (Rbind x addr ρ) a3_nm = p3_loc) by
        (unfold _local in *; cbn [get_location]; case_decide; [congruence | exact Hl3]).
      iApply wp_operand_models; iIntros "Hmod".
      iApply (wp_op_mcall3 tu (Rbind x addr ρ) kernel_cls fn m (AKInt z1) (AKInt z2) (AKInt z3) (RKInt res_z) _ _ _ this qs
                (p1_loc |-> primR Tint q1$m (Vint z1) **
                 p2_loc |-> primR Tint q2$m (Vint z2) **
                 p3_loc |-> primR Tint q3$m (Vint z3) ** P)
                (Qpost ** p1_loc |-> primR Tint q1$m (Vint z1) **
                 p2_loc |-> primR Tint q2$m (Vint z2) ** p3_loc |-> primR Tint q3$m (Vint z3))
                with "[$Hmod $Hst $Ha1 $Ha2 $Ha3 $HP HKop]");
        [exact cadical_tu_cpp17 | exact Hth | exact Hsym | exact Hty | exact Hbdy |
         reflexivity | reflexivity | reflexivity |
         intros K1; apply (wp_op_local_int_ft _ _ a1_nm p1_loc q1 z1 _); exact Hl1' | | | |
         iIntros (ft Hft) "HQ"; iApply ("HKop" with "[%] HQ"); exact Hft].
      + intros K2. iIntros "[(Ha1 & Ha2 & Ha3 & HP) HK2]".
        iApply (wp_op_local_int with "[$Ha2 Ha1 Ha3 HP HK2]"); [exact Hl2'|].
        iIntros "Ha2". iApply ("HK2" with "[%] [$Ha1 $Ha2 $Ha3 $HP]"); exact (ft_nop_id tu).
      + intros K3. iIntros "[(Ha1 & Ha2 & Ha3 & HP) HK3]".
        iApply (wp_op_local_int with "[$Ha3 Ha1 Ha2 HP HK3]"); [exact Hl3'|].
        iIntros "Ha3". iApply ("HK3" with "[%] [$Ha1 $Ha2 $Ha3 $HP]"); exact (ft_nop_id tu).
      + intros pa1 pa2 pa3 Qm. iIntros "(Hst & Hpa1 & Hpa2 & Hpa3 & (Ha1 & Ha2 & Ha3 & HP) & HQm)".
        iApply (Hmwp pa1 pa2 pa3 with "[$Hst $Hpa1 $Hpa2 $Hpa3 $HP Ha1 Ha2 Ha3 HQm]").
        iIntros (rp) "Hpa1 Hpa2 Hpa3 HQpost Hrp".
        iApply ("HQm" with "Hpa1 Hpa2 Hpa3 [$HQpost $Ha1 $Ha2 $Ha3] Hrp").
    - iIntros (addr) "(HQpost & Ha1 & Ha2 & Ha3) Ha". iApply ("Hnext" with "HQpost Ha1 Ha2 Ha3 Ha").
  Qed.

  Lemma Kmeth_void_direct (Q : ptr -> epred) :
    (Forall rp : ptr, rp |-> primR Tvoid 1$m Vvoid -* Q rp) |-- Kmeth Q Normal.
  Proof.
    unfold Kmeth; simpl. iIntros "HQ". iSplitR; [done|].
    iIntros (rp) "Hrp !>". iApply ("HQ" with "Hrp").
  Qed.

  Lemma Kmeth_void_ret_direct (Q : ptr -> epred) :
    (Forall rp : ptr, rp |-> primR Tvoid 1$m Vvoid -* Q rp) |-- Kmeth Q ReturnVoid.
  Proof.
    unfold Kmeth; simpl. iIntros "HQ". iSplitR; [done|].
    iIntros (rp) "Hrp !>". iApply ("HQ" with "Hrp").
  Qed.

  (** 4c. `CdclKernel::val(int)` (both minimal array footprint & `coreR` wrapper): *)
  Theorem wp_m_val_raw (this lit_p vals_p : ptr) (qs qf qa ql : Qp)
      (N lit : Z) (vals_xs : list Z) (Q : ptr -> epred) :
    0 <= N <= MAX_KERNEL_VARS ->
    Z.of_nat (length vals_xs) = 2 * N + 2 ->
    CdclModel.valid_lit_n N lit ->
    this |-> structR kernel_cls qs$m **
    this ,, _field (Field kernel_cls (field_name.Id "vals_buf")) |-> primR (Tptr Tint) qf$m (Vptr vals_p) **
    int_arrR qa vals_p vals_xs **
    lit_p |-> primR Tint ql$m (Vint lit) **
    (Forall rp : ptr,
       this |-> structR kernel_cls qs$m -*
       this ,, _field (Field kernel_cls (field_name.Id "vals_buf")) |-> primR (Tptr Tint) qf$m (Vptr vals_p) -*
       int_arrR qa vals_p vals_xs -*
       lit_p |-> primR Tint ql$m (Vint lit) -*
       rp |-> primR Tint 1$m (Vint (z_nth vals_xs (CdclModel.model_lit_index lit) 0)) -*
       Q rp)
    |-- wp_method tu m_val [this; lit_p] Q.
  Proof.
    intros HN Hlen Hvlit.
    pose proof (CdclModel.model_lit_index_bounds N lit Hvlit) as Hb_idx.
    set (s := CdclModel.model_lit_index lit) in *.
    set (res := z_nth vals_xs s 0).
    assert (Hlook : vals_xs !! Z.to_nat s = Some res) by (apply lookup_lt_z_nth; lia).
    assert (Hlit_bnd : -1073741823 <= lit <= 1073741823)
      by (unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia).
    apply (wp_method_block1 tu kernel_cls QM Tint "lit"%pstring (AKInt lit) _ this lit_p); [reflexivity|].
    unfold int_arrR.
    iIntros "(_ & Hst & Hfp & Harr & Hlit & HQ)".
    (* `int idx = lit_index(lit);` *)
    iStep (wp_decl_mcall1_local _ "idx"%pstring "lit"%pstring fn_lit_index m_lit_index _ _
              this lit_p qs ql lit s emp (this |-> structR kernel_cls qs$m)) with "Hst Hlit";
      [discriminate | reflexivity | reflexivity | exact m_lit_index_in_tu | reflexivity | done | |].
    - intros p1 Qm. iIntros "(Hst & Hp1 & _ & HQm)".
      iApply (wp_m_lit_index this p1 1 lit with "[$Hp1 Hst HQm]"); [exact Hlit_bnd|].
      iIntros (rp) "Hp1 Hrp". iApply ("HQm" with "Hp1 Hst Hrp").
    - iSplitR; [done|]. iIntros (idx_p) "Hst Hlit Hidx".
      (* `int res = vals_buf[idx];` *)
      iStep (wp_decl_int_arr tu _ "res"%pstring kernel_cls "vals_buf"%pstring "idx"%pstring false) with "Hfp Harr Hidx Hst";
        [discriminate | reflexivity | reflexivity | lia | exact Hlook |].
      iIntros (res_p) "Hfp Harr Hidx Hst Hres".
      (* `return res;` *)
      iStep (wp_block_return_int_r tu _ _ _ _ res (res_p |-> primR Tint 1$m (Vint res))) with "Hres";
        [reflexivity | reflexivity | intros ?; apply wp_op_local_int_only; reflexivity |].
      iIntros (rp) "Hres Hrp".
      iApply (Kdel_int_elim res_p res); [done|]. iFrame "Hres".
      iApply (Kdel_int_elim idx_p s); [done|]. iFrame "Hidx".
      iApply Kmeth_val_ret.
      iApply ("HQ" with "Hst Hfp Harr Hlit Hrp").
  Qed.

  Theorem wp_m_val (this lit_p : ptr) (qs qc ql : Qp)
      (num_clauses lit : Z) (c : CoreData) (Q : ptr -> epred) :
    CoreWF num_clauses c ->
    CdclModel.valid_lit_n c.(kc_max_var) lit ->
    this |-> structR kernel_cls qs$m **
    coreR this qc c **
    lit_p |-> primR Tint ql$m (Vint lit) **
    (Forall rp : ptr,
       this |-> structR kernel_cls qs$m -*
       coreR this qc c -*
       lit_p |-> primR Tint ql$m (Vint lit) -*
       rp |-> primR Tint 1$m (Vint (assign_of_core c lit)) -*
       Q rp)
    |-- wp_method tu m_val [this; lit_p] Q.
  Proof.
    intros Hwf Hvlit.
    pose proof (cwf_vars_bnd _ _ Hwf) as HN.
    pose proof (cwf_len_vals _ _ Hwf) as Hlen.
    assert (Ha_eq : z_nth c.(l_vals) (CdclModel.model_lit_index lit) 0 = assign_of_core c lit).
    { unfold assign_of_core. destruct Hvlit as [Hnz Hb].
      destruct (Z.eqb_spec lit 0); [lia|].
      replace (Z.abs lit <=? kc_max_var c) with true by lia. reflexivity. }
    unfold coreR.
    iIntros "(Hst & (Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hrest) & Hlit & HQ)".
    iApply (wp_m_val_raw this lit_p c.(p_vals) qs qc qc ql c.(kc_max_var) lit c.(l_vals)
              with "[$Hst $Hpv $Hvals $Hlit Hm Hu Hl Hts Hp He Hpl Hpt Hpr Hpp Hpe Hptr Hpc Hrest HQ]");
      [exact HN | exact Hlen | exact Hvlit |].
    iIntros (rp) "Hst Hpv Hvals Hlit Hrp".
    rewrite Ha_eq.
    iApply ("HQ" with "Hst [$Hm $Hu $Hl $Hts $Hp $He $Hpv $Hpl $Hpt $Hpr $Hpp $Hpe $Hptr $Hpc $Hvals $Hrest] Hlit Hrp").
  Qed.

  (** 4d. `CdclKernel::all_assigned()`: *)
  Theorem wp_m_all_assigned (this : ptr) (qs qc : Qp)
      (num_clauses : Z) (c : CoreData) (Q : ptr -> epred) :
    CoreWF num_clauses c ->
    this |-> structR kernel_cls qs$m **
    coreR this qc c **
    (Forall rp : ptr,
       this |-> structR kernel_cls qs$m -*
       coreR this qc c -*
       rp |-> primR Tbool 1$m
         (Vbool (bool_decide (c.(kc_trail_sz) + c.(kc_eliminated_vars) = c.(kc_max_var)))) -*
       Q rp)
    |-- wp_method tu m_all_assigned [this] Q.
  Proof.
    intros Hwf.
    pose proof (cwf_vars_bnd _ _ Hwf) as HN.
    pose proof (cwf_tsz_bnd _ _ Hwf) as Htsz.
    pose proof (cwf_elim_bnd _ _ Hwf) as Helim.
    pose proof (cwf_sum_bnd _ _ Hwf) as Hsum.
    apply (wp_method_block0 tu kernel_cls QM Tbool _ this); [reflexivity|].
    unfold coreR.
    iIntros "(_ & Hst & (Hm & Hu & Hl & Hts & Hp & He & Hrest) & HQ)".
    (* `int assigned_plus_elim = trail_sz + eliminated_vars;` *)
    iStep (wp_decl_int_op_fields tu _ "assigned_plus_elim"%pstring kernel_cls
              "trail_sz"%pstring "eliminated_vars"%pstring Badd _ _
              this qc qc qs c.(kc_trail_sz) c.(kc_eliminated_vars)
              (c.(kc_trail_sz) + c.(kc_eliminated_vars))) with "Hts Hst He";
      [reflexivity |
       unfold int_bound, MAX_KERNEL_VARS in *; lia |
       unfold int_bound, MAX_KERNEL_VARS in *; lia |
       unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
    iIntros (sum_p) "Hts Hst He Hsum".
    (* `return assigned_plus_elim == max_var;` *)
    set (b := bool_decide (c.(kc_trail_sz) + c.(kc_eliminated_vars) = c.(kc_max_var))).
    iStep (wp_block_return_bool_r tu _ _ _ _ b
              (sum_p |-> primR Tint 1$m (Vint (c.(kc_trail_sz) + c.(kc_eliminated_vars))) **
               this ,, _field (Field kernel_cls (field_name.Id "max_var")) |-> primR Tint qc$m (Vint c.(kc_max_var)) **
               this |-> structR kernel_cls qs$m)) with "Hsum Hm Hst";
      [reflexivity | reflexivity |
       intros ?; apply wp_cmp_local_field;
         [reflexivity | reflexivity |
          unfold int_bound, MAX_KERNEL_VARS in *; lia |
          unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity] |].
    iIntros (rp) "(Hsum & Hm & Hst) Hrp".
    iApply (Kdel_int_elim sum_p); [done|]. iFrame "Hsum".
    iApply Kmeth_val_ret.
    iApply ("HQ" with "Hst [$Hm $Hu $Hl $Hts $Hp $He $Hrest] Hrp").
  Qed.

  (** Layer-1 `cadical_inproc_kernelR` corollary for `all_assigned()`: *)
  Theorem wp_kernel_all_assigned (this : ptr) (q : Qp)
      (F_orig : SatModel.cnf) (S : CdclModel.SolverState)
      (stk : list (SatModel.lit * SatModel.clause))
      (elim_set : SatModel.var -> bool)
      (M_ext : SatModel.valuation)
      (Q : ptr -> epred) :
    this |-> cadical_inproc_kernelR q F_orig S stk elim_set M_ext **
    (Forall (rp : ptr) (b : bool),
       [| b = true -> InprocessingModel.active_total_assignment S elim_set |] -*
       this |-> cadical_inproc_kernelR q F_orig S stk elim_set M_ext -*
       rp |-> primR Tbool 1$m (Vbool b) -*
       Q rp)
    |-- wp_method tu m_all_assigned [this] Q.
  Proof.
    iIntros "[Hrep HQ]".
    iDestruct (cadical_inproc_kernelR_to_stateR with "Hrep")
      as (kd) "[[Hraw %Hinv] %Hm]".
    pose proof (kinv_core F_orig kd Hinv) as Hcwf.
    unfold kernel_rawR.
    iDestruct "Hraw" as "(Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext)".
    iApply (wp_m_all_assigned this q q _ kd.(kd_core)
              with "[$Hst $Hcore Hheur Hdb Hwatch Hocc Hext HQ]");
      [exact Hcwf|].
    iIntros (rp) "Hst Hcore Hrp".
    set (b := bool_decide (kc_trail_sz (kd_core kd) + kc_eliminated_vars (kd_core kd) = kc_max_var (kd_core kd))).
    assert (Htot : b = true -> InprocessingModel.active_total_assignment S elim_set).
    { intros Hb v Hv Hel.
      apply bool_decide_eq_true_1 in Hb.
      destruct Hm as (_ & Hn_eq & _ & _ & Ha_eq & _ & Hel_eq & _).
      assert (Hv' : 1 <= v <= kd.(kd_core).(kc_max_var)) by lia.
      assert (Hel' : elim_of_core kd.(kd_core) v = false)
        by (rewrite -(Hel_eq v Hv'); exact Hel).
      rewrite (Ha_eq v ltac:(unfold CdclModel.valid_lit_n; lia)).
      exact (cwf_all_assigned_total _ _ Hcwf Hb v Hv' Hel'). }
    iApply ("HQ" $! rp b with "[%] [Hst Hcore Hheur Hdb Hwatch Hocc Hext] Hrp"); [exact Htot|].
    unfold cadical_inproc_kernelR, kernel_stateR, kernel_rawR.
    rewrite _at_exists. iExists kd.
    rewrite _at_sep _at_as_Rep _at_only_provable.
    iFrame. iPureIntro. exact (conj Hinv Hm).
  Qed.

  (** 4e. `CdclKernel::model_lit(int) const`: *)
  Theorem wp_m_model_lit (this idx_p : ptr) (qs qe qi : Qp)
      (N idx : Z) (e : ExtData) (Q : ptr -> epred) :
    0 <= N <= MAX_KERNEL_VARS ->
    ExtWF N e ->
    1 <= idx <= N ->
    this |-> structR kernel_cls qs$m **
    extR this qe e **
    idx_p |-> primR Tint qi$m (Vint idx) **
    (Forall rp : ptr,
       this |-> structR kernel_cls qs$m -*
       extR this qe e -*
       idx_p |-> primR Tint qi$m (Vint idx) -*
       rp |-> primR Tint 1$m (Vint (if model_of_ext N e idx then idx else -idx)) -*
       Q rp)
    |-- wp_method tu m_model_lit [this; idx_p] Q.
  Proof.
    intros HN Hewf Hidx.
    pose proof (ewf_len_mvals _ _ Hewf) as Hlen.
    destruct (ewf_ib_mvals _ _ Hewf) as [_ Hv_pm].
    pose proof (Hv_pm idx Hidx) as Hz_or.
    set (mv := z_nth e.(l_mvals) idx 1).
    assert (Hlook : e.(l_mvals) !! Z.to_nat idx = Some mv) by (apply lookup_lt_z_nth; lia).
    assert (Hmv_ib : int_bound mv) by (unfold mv in *; unfold int_bound; lia).
    assert (Hidx_ib : int_bound idx) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    assert (Hnidx_ib : int_bound (-idx)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    assert (Hmod_eq : model_of_ext N e idx = bool_decide (mv >= 0)).
    { unfold model_of_ext, mv.
      replace ((1 <=? idx) && (idx <=? N)) with true by lia.
      destruct Hz_or as [Hm1 | Hm1]; rewrite Hm1; reflexivity. }
    apply (wp_method_block1 tu kernel_cls QC Tint "idx"%pstring (AKInt idx) _ this idx_p); [reflexivity|].
    unfold extR, int_arrR.
    iIntros "(_ & Hst & (Hne & Hec & Hnel & Hecl & Hpm & Hpew & Hpeo & Hpes & Hpel & Hmarr & Hrest) & Hidx & HQ)".
    (* `int mv = model_vals_buf[idx];` *)
    iStep (wp_decl_int_arr tu _ "mv"%pstring kernel_cls "model_vals_buf"%pstring "idx"%pstring true) with "Hpm Hmarr Hidx Hst";
      [discriminate | reflexivity | reflexivity | lia | exact Hlook |].
    iIntros (mv_p) "Hpm Hmarr Hidx Hst Hmv".
    rewrite Hmod_eq.
    (* `if (mv >= 0) { return idx; } return -idx;` *)
    iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (mv >= 0))
              (mv_p |-> primR Tint 1$m (Vint mv))) with "Hmv";
      [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hmv_ib | exact int_bound_0 | reflexivity] |].
    iSplit; iIntros (Hc) "Hmv"; rewrite Hc.
    - iStep (wp_block_return_int_r tu _ _ _ _ idx (idx_p |-> primR Tint qi$m (Vint idx))) with "Hidx";
        [reflexivity | reflexivity | intros ?; apply wp_op_local_int_only; reflexivity |].
      iIntros (rp) "Hidx Hrp". iApply Kseq_elim_ret_val.
      iApply (Kdel_int_elim mv_p mv); [done|]. iFrame "Hmv".
      iApply Kmeth_val_ret.
      iApply ("HQ" with "Hst [$Hne $Hec $Hnel $Hecl $Hpm $Hpew $Hpeo $Hpes $Hpel $Hmarr $Hrest] Hidx Hrp").
    - iStep (wp_block_return_int_r tu _ _ _ _ (-idx) (idx_p |-> primR Tint qi$m (Vint idx))) with "Hidx";
        [reflexivity | reflexivity |
         intros ?; apply (wp_op_neg_int_ft _ _ _ idx);
           [reflexivity | exact Hidx_ib | exact Hnidx_ib | intros ?; apply wp_op_local_int_only; reflexivity] |].
      iIntros (rp) "Hidx Hrp".
      iApply (Kdel_int_elim mv_p mv); [done|]. iFrame "Hmv".
      iApply Kmeth_val_ret.
      iApply ("HQ" with "Hst [$Hne $Hec $Hnel $Hecl $Hpm $Hpew $Hpeo $Hpes $Hpel $Hmarr $Hrest] Hidx Hrp").
  Qed.

  (** 4f. `CdclKernel::find_falsified_clause()`: *)
  Theorem wp_m_find_falsified_clause (this : ptr) (qs qc qd : Qp)
      (c : CoreData) (db : DbData) (Q : ptr -> epred) :
    CoreWF db.(kdb_num_clauses) c ->
    DbWF c.(kc_max_var) (elim_of_core c) db ->
    this |-> structR kernel_cls qs$m **
    coreR this qc c **
    dbR this qd db **
    (Forall (rp : ptr) (ret : Z),
       [| (ret = -1 /\
           forall cid : Z, 0 <= cid < db.(kdb_num_clauses) ->
             z_nth db.(l_cl_garb) cid 1 = 0 ->
             exists w : Z, In w (clause_of_db db cid) /\ 0 <= assign_of_core c w) \/
          (0 <= ret /\ ret < db.(kdb_num_clauses) /\
           z_nth db.(l_cl_garb) ret 1 = 0 /\
           List.Forall (fun l => assign_of_core c l = -1) (clause_of_db db ret)) |] -*
       this |-> structR kernel_cls qs$m -*
       coreR this qc c -*
       dbR this qd db -*
       rp |-> primR Tint 1$m (Vint ret) -*
       Q rp)
    |-- wp_method tu m_find_falsified_clause [this] Q.
  Proof.
    intros Hcwf Hdbwf.
    pose proof (cwf_vars_bnd _ _ Hcwf) as HN.
    pose proof (dbwf_cnt_bnd _ _ _ Hdbwf) as Hnc_bnd.
    pose proof (dbwf_ccap_bnd _ _ _ Hdbwf) as Hccap_bnd.
    pose proof (dbwf_lcnt_bnd _ _ _ Hdbwf) as Hnl_bnd.
    pose proof (dbwf_lcap_bnd _ _ _ Hdbwf) as Hlcap_bnd.
    set (NC := db.(kdb_num_clauses)) in *.
    apply (wp_method_block0 tu kernel_cls QM Tint _ this); [reflexivity|].
    iIntros "(_ & Hst & Hcore & Hdb & HQ)".
    (* `int cid = 0;` *)
    iApply wp_decl_int_const; [exact int_bound_0|].
    iIntros (cid_p) "Hcid".
    set (I_cid := fun (rem : nat) =>
      (Exists cid : Z,
         [| cid = NC - Z.of_nat rem /\ 0 <= cid <= NC /\
            forall j : Z, 0 <= j < cid ->
              z_nth db.(l_cl_garb) j 1 = 0 ->
              exists w : Z, In w (clause_of_db db j) /\ 0 <= assign_of_core c w |] **
         cid_p |-> primR Tint 1$m (Vint cid) **
         this |-> structR kernel_cls qs$m **
         coreR this qc c **
         dbR this qd db **
         (Forall (rp : ptr) (ret : Z),
            [| (ret = -1 /\
                forall cid0 : Z, 0 <= cid0 < NC ->
                  z_nth db.(l_cl_garb) cid0 1 = 0 ->
                  exists w : Z, In w (clause_of_db db cid0) /\ 0 <= assign_of_core c w) \/
               (0 <= ret /\ ret < NC /\
                z_nth db.(l_cl_garb) ret 1 = 0 /\
                List.Forall (fun l => assign_of_core c l = -1) (clause_of_db db ret)) |] -*
            this |-> structR kernel_cls qs$m -*
            coreR this qc c -*
            dbR this qd db -*
            rp |-> primR Tint 1$m (Vint ret) -*
            Q rp))%I).
    iApply (wp_block_while_fuel tu _ _ _ _ _ I_cid (Z.to_nat NC)
              with "[Hcid Hst Hcore Hdb HQ]").
    - (* Base `cid = NC`: *)
      unfold I_cid. iDestruct 1 as (cid [Hcid_eq [Hcid_bnd Hall]]) "(Hcid & Hst & Hcore & Hdb & HQ)".
      replace cid with NC in * by lia.
      unfold dbR. iDestruct "Hdb" as "[Hnc Hdb_rest]".
      iStep (wp_cmp_local_field tu _ Blt "cid"%pstring kernel_cls "num_clauses"%pstring
                cid_p this 1 qd qs NC NC false) with "Hcid Hnc Hst";
        [reflexivity | reflexivity |
         unfold int_bound, MAX_ARENA_CAP in *; lia |
         unfold int_bound, MAX_ARENA_CAP in *; lia |
         unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
      iIntros (ft Hft) "(Hcid & Hnc & Hst)".
      iSplitR; [done|].
      iApply (wp_block_return_int_r tu _ _ _ _ (-1) emp);
        [reflexivity | reflexivity |
         intros ?; apply (wp_op_neg_int_ft _ _ _ 1 emp);
           [reflexivity | exact int_bound_1 | exact int_bound_m1 | intros ?; apply wp_op_int_ft; exact int_bound_1] |].
      iSplitR; [done|]. iIntros (rp) "_ Hrp".
      iApply (Kdel_int_elim cid_p NC); [done|]. iFrame "Hcid".
      iApply Kmeth_val_ret.
      iApply ("HQ" $! rp (-1) with "[%] Hst Hcore [$Hnc $Hdb_rest] Hrp").
      left. exact (conj eq_refl Hall).
    - (* Step `0 <= cid < NC`: *)
      intros rem'. unfold I_cid.
      iDestruct 1 as (cid [Hcid_eq [Hcid_bnd Hall]]) "(Hcid & Hst & Hcore & Hdb & HQ)".
      assert (Hcid_lt : 0 <= cid < NC) by lia.
      unfold dbR, int_arrR.
      iDestruct "Hdb" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
      iStep (wp_cmp_local_field tu _ Blt "cid"%pstring kernel_cls "num_clauses"%pstring
                cid_p this 1 qd qs cid NC true) with "Hcid Hnc Hst";
        [reflexivity | reflexivity |
         unfold int_bound, MAX_ARENA_CAP in *; lia |
         unfold int_bound, MAX_ARENA_CAP in *; lia |
         unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
      iIntros (ft_c Hft_c) "(Hcid & Hnc & Hst)".
      iExists true. iSplitR; [done|].
      pose proof (dbwf_len_garb _ _ _ Hdbwf) as Hlen_garb.
      set (garb := z_nth db.(l_cl_garb) cid 1).
      assert (Hlook_garb : db.(l_cl_garb) !! Z.to_nat cid = Some garb) by (apply lookup_lt_z_nth; lia).
      assert (Hib_garb : int_bound garb)
        by (eapply Forall_z_nth; [exact (dbwf_ib_garb _ _ _ Hdbwf) | lia]).
      (* `int garb = cl_garb[cid];` *)
      iStep (wp_decl_int_arr tu _ "garb"%pstring kernel_cls "cl_garb"%pstring "cid"%pstring false) with "Hpgarb Hlgarb Hcid Hst";
        [discriminate | reflexivity | reflexivity | lia | exact Hlook_garb |].
      iIntros (garb_p) "Hpgarb Hlgarb Hcid Hst Hgarb".
      (* `if (garb == 0)` *)
      iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (garb = 0))
                (garb_p |-> primR Tint 1$m (Vint garb))) with "Hgarb";
        [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_garb | exact int_bound_0 | reflexivity] |].
      iSplit; iIntros (Hg_cond) "Hgarb".
      + (* Active clause `garb = 0`: *)
        apply bool_decide_eq_true_1 in Hg_cond.
        destruct (dbwf_active _ _ _ Hdbwf cid Hcid_lt Hg_cond)
          as [Hoff_ge [Hlen_bnd [Hoff_end Hcl_v]]].
        set (off := z_nth db.(l_cl_off) cid 0) in *.
        set (len := z_nth db.(l_cl_len) cid 0) in *.
        pose proof (dbwf_len_off _ _ _ Hdbwf) as Hlen_off_arr.
        pose proof (dbwf_len_len _ _ _ Hdbwf) as Hlen_len_arr.
        pose proof (dbwf_len_lits _ _ _ Hdbwf) as Hlen_lits_arr.
        assert (Hlook_off : db.(l_cl_off) !! Z.to_nat cid = Some off) by (apply lookup_lt_z_nth; lia).
        assert (Hlook_len : db.(l_cl_len) !! Z.to_nat cid = Some len) by (apply lookup_lt_z_nth; lia).
        iStep (wp_decl_int_arr tu _ "off"%pstring kernel_cls "cl_off"%pstring "cid"%pstring false) with "Hpoff Hloff Hcid Hst";
          [discriminate | reflexivity | reflexivity | lia | exact Hlook_off |].
        iIntros (off_p) "Hpoff Hloff Hcid Hst Hoff".
        iStep (wp_decl_int_arr tu _ "len"%pstring kernel_cls "cl_len"%pstring "cid"%pstring false) with "Hplen Hllen Hcid Hst";
          [discriminate | reflexivity | reflexivity | lia | exact Hlook_len |].
        iIntros (len_p) "Hplen Hllen Hcid Hst Hlen".
        iApply wp_decl_bool_const. iIntros (sat_p) "Hsat".
        iApply wp_decl_int_const; [exact int_bound_0|]. iIntros (k_p) "Hk".
        set (I_k := fun (krem : nat) =>
          (Exists (k : Z) (sat_b : bool),
             [| k = len - Z.of_nat krem /\ 0 <= k <= len /\
                (sat_b = true ->
                   exists w : Z, In w (clause_of_db db cid) /\ 0 <= assign_of_core c w) /\
                (sat_b = false ->
                   forall m : Z, 0 <= m < k ->
                     assign_of_core c (z_nth db.(l_db_lits) (off + m) 0) = -1) |] **
             k_p    |-> primR Tint 1$m (Vint k) **
             sat_p  |-> primR Tbool 1$m (Vbool sat_b) **
             len_p  |-> primR Tint 1$m (Vint len) **
             off_p  |-> primR Tint 1$m (Vint off) **
             garb_p |-> primR Tint 1$m (Vint garb) **
             cid_p  |-> primR Tint 1$m (Vint cid) **
             this   |-> structR kernel_cls qs$m **
             coreR this qc c **
             dbR this qd db **
             (Forall (rp : ptr) (ret : Z),
                [| (ret = -1 /\
                    forall cid0 : Z, 0 <= cid0 < NC ->
                      z_nth db.(l_cl_garb) cid0 1 = 0 ->
                      exists w : Z, In w (clause_of_db db cid0) /\ 0 <= assign_of_core c w) \/
                   (0 <= ret /\ ret < NC /\
                    z_nth db.(l_cl_garb) ret 1 = 0 /\
                    List.Forall (fun l => assign_of_core c l = -1) (clause_of_db db ret)) |] -*
                this |-> structR kernel_cls qs$m -*
                coreR this qc c -*
                dbR this qd db -*
                rp |-> primR Tint 1$m (Vint ret) -*
                Q rp))%I).
        iApply (wp_block_while_fuel tu _ _ _ _ _ I_k (Z.to_nat len)
                  with "[Hk Hsat Hlen Hoff Hgarb Hcid Hst Hcore Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits HQ]").
        * (* Base `k = len`: *)
          unfold I_k. iDestruct 1 as (k sat_b [Hk_eq [Hk_bnd [Hsat_t Hsat_f]]])
            "(Hk & Hsat & Hlen & Hoff & Hgarb & Hcid & Hst & Hcore & Hdb & HQ)".
          replace k with len in * by lia.
          iStep (wp_cmp_locals tu _ Blt "k"%pstring "len"%pstring k_p len_p 1 1 len len false) with "Hk Hlen";
            [reflexivity | reflexivity |
             unfold int_bound, MAX_KERNEL_VARS in *; lia |
             unfold int_bound, MAX_KERNEL_VARS in *; lia |
             unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
          iIntros (ft_kc Hft_kc) "[Hk Hlen]".
          iSplitR; [done|].
          iStep (wp_block_if_then_r tu _ _ _ _ _ (negb sat_b)
                    (sat_p |-> primR Tbool 1$m (Vbool sat_b))) with "Hsat";
            [intros ?; apply (wp_op_not_bool_ft _ _ _ sat_b);
               [reflexivity | intros ?; apply wp_op_local_bool_only; reflexivity] |].
          iSplit; iIntros (Hns) "Hsat".
          -- destruct sat_b; [discriminate|].
             assert (Hall_m1 : List.Forall (fun l => assign_of_core c l = -1) (clause_of_db db cid)).
             { apply Forall_forall. intros l Hl_in.
               unfold clause_of_db in Hl_in. fold off len in Hl_in.
               destruct (z_slice_in_lookup db.(l_db_lits) off len l Hoff_ge ltac:(lia) Hl_in)
                 as [m [Hm Hlook_m]].
               pose proof (Hsat_f eq_refl m Hm) as Hm1.
               rewrite (z_nth_lookup db.(l_db_lits) (off + m) 0 l ltac:(lia) Hlook_m) in Hm1. exact Hm1. }
             iStep (wp_block_return_int_r tu _ _ _ _ cid (cid_p |-> primR Tint 1$m (Vint cid))) with "Hcid";
               [reflexivity | reflexivity | intros ?; apply wp_op_local_int_only; reflexivity |].
             iIntros (rp) "Hcid Hrp".
             iApply Kseq_elim_ret_val.
             iApply (Kdel_int_elim k_p len); [done|]. iFrame "Hk".
             iApply (Kdel_bool_elim sat_p false); [done|]. iFrame "Hsat".
             iApply (Kdel_int_elim len_p len); [done|]. iFrame "Hlen".
             iApply (Kdel_int_elim off_p off); [done|]. iFrame "Hoff".
             iApply Kseq_elim_ret_val.
             iApply (Kdel_int_elim garb_p garb); [done|]. iFrame "Hgarb".
             iApply Kloop_elim_ret_val. iApply Kseq_elim_ret_val.
             iApply (Kdel_int_elim cid_p cid); [done|]. iFrame "Hcid".
             iApply Kmeth_val_ret.
             iApply ("HQ" $! rp cid with "[%] Hst Hcore Hdb Hrp").
             right. exact (conj (proj1 Hcid_lt) (conj (proj2 Hcid_lt) (conj Hg_cond Hall_m1))).
          -- destruct sat_b; [|discriminate].
             pose proof (Hsat_t eq_refl) as Hex_w.
             iApply wp_block_nil.
             iApply (Kdel_int_elim k_p len); [done|]. iFrame "Hk".
             iApply (Kdel_bool_elim sat_p true); [done|]. iFrame "Hsat".
             iApply (Kdel_int_elim len_p len); [done|]. iFrame "Hlen".
             iApply (Kdel_int_elim off_p off); [done|]. iFrame "Hoff".
             iApply Kseq_elim_normal.
             iStep (wp_stmt_op_local_const tu _ "cid"%pstring Badd _ _ cid_p cid 1 (cid + 1)) with "Hcid";
               [exact cadical_tu_cpp17 | reflexivity |
                unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
                unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
             iIntros "Hcid".
             iApply wp_block_nil.
             iApply (Kdel_int_elim garb_p garb); [done|]. iFrame "Hgarb".
             iApply Kloop_elim_normal. iNext.
             unfold I_cid. iExists (cid + 1). iFrame. iPureIntro.
             split; [lia | split; [lia|]].
             intros j Hj Hgj.
             destruct (Z.eq_dec j cid) as [-> | Hne_j];
               [exact Hex_w | exact (Hall j ltac:(lia) Hgj)].
        * (* Step `0 <= k < len`: *)
          intros krem'. unfold I_k.
          iDestruct 1 as (k sat_b [Hk_eq [Hk_bnd [Hsat_t Hsat_f]]])
            "(Hk & Hsat & Hlen & Hoff & Hgarb & Hcid & Hst & Hcore & Hdb & HQ)".
          assert (Hk_lt : 0 <= k < len) by lia.
          iStep (wp_cmp_locals tu _ Blt "k"%pstring "len"%pstring k_p len_p 1 1 k len true) with "Hk Hlen";
            [reflexivity | reflexivity |
             unfold int_bound, MAX_KERNEL_VARS in *; lia |
             unfold int_bound, MAX_KERNEL_VARS in *; lia |
             unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
          iIntros (ft_kc Hft_kc) "[Hk Hlen]".
          iExists true. iSplitR; [done|].
          set (pos_idx := off + k).
          set (lit := z_nth db.(l_db_lits) pos_idx 0).
          assert (Hlook_lit : db.(l_db_lits) !! Z.to_nat pos_idx = Some lit)
            by (apply lookup_lt_z_nth; unfold pos_idx; lia).
          assert (Hlit_in_cl : In lit (clause_of_db db cid))
            by (exact (lookup_in_z_slice db.(l_db_lits) off len k lit Hoff_ge Hk_lt Hlook_lit)).
          assert (Hvlit : CdclModel.valid_lit_n c.(kc_max_var) lit).
          { rewrite Forall_forall in Hcl_v. exact (proj1 (Hcl_v lit Hlit_in_cl)). }
          iStep (wp_decl_int_op_vars tu _ "pos_idx"%pstring "off"%pstring "k"%pstring Badd _ _
                    off_p k_p 1 1 off k pos_idx) with "Hoff Hk";
            [discriminate | discriminate | reflexivity | reflexivity |
             unfold int_bound, MAX_ARENA_CAP in *; lia |
             unfold int_bound, MAX_KERNEL_VARS in *; lia |
             unfold pos_idx, int_bound, MAX_ARENA_CAP, MAX_KERNEL_VARS in *; lia | reflexivity |].
          iIntros (pos_p) "Hoff Hk Hpos".
          unfold dbR, int_arrR.
          iDestruct "Hdb" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
          iStep (wp_decl_int_arr tu _ "lit"%pstring kernel_cls "db_lits"%pstring "pos_idx"%pstring false) with "Hplits Hllits Hpos Hst";
            [discriminate | reflexivity | reflexivity | unfold pos_idx; lia | exact Hlook_lit |].
          iIntros (lit_p) "Hplits Hllits Hpos Hst Hlit".
          set (v_val := assign_of_core c lit).
          assert (Hv_ib : int_bound v_val).
          { destruct (cwf_vals_sym _ _ Hcwf lit Hvlit) as [Htri _]. unfold v_val, int_bound; lia. }
          iStep (wp_decl_mcall1_local _ "v"%pstring "lit"%pstring fn_val m_val _ _
                    this lit_p qs 1 lit v_val
                    (coreR this qc c)
                    (this |-> structR kernel_cls qs$m ** coreR this qc c)) with "Hst Hlit Hcore";
            [discriminate | reflexivity | reflexivity | exact m_val_in_tu | reflexivity | done | |].
          -- intros p1 Qm. iIntros "(Hst & Hp1 & Hcore & HQm)".
             iApply (wp_m_val this p1 qs qc 1 _ lit c with "[$Hst $Hcore $Hp1 HQm]");
               [exact Hcwf | exact Hvlit |].
             iIntros (rp) "Hst Hcore Hp1 Hrp". iApply ("HQm" with "Hp1 [$Hst $Hcore] Hrp").
          -- iIntros (v_p) "[Hst Hcore] Hlit Hv".
             iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (v_val >= 0))
                       (v_p |-> primR Tint 1$m (Vint v_val))) with "Hv";
               [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hv_ib | exact int_bound_0 | reflexivity] |].
             iSplit; iIntros (Hv_cond) "Hv".
             ++ apply bool_decide_eq_true_1 in Hv_cond.
                iStep (wp_stmt_set_local_bool tu _ "sat_or_open"%pstring _ _ sat_p sat_b true) with "Hsat";
                  [exact cadical_tu_cpp17 | reflexivity |].
                iIntros "Hsat". iApply wp_block_nil. iApply Kseq_elim_normal.
                iStep (wp_stmt_op_local_const tu _ "k"%pstring Badd _ _ k_p k 1 (k + 1)) with "Hk";
                  [exact cadical_tu_cpp17 | reflexivity |
                   unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
                   unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
                iIntros "Hk". iApply wp_block_nil.
                iApply (Kdel_int_elim v_p v_val); [done|]. iFrame "Hv".
                iApply (Kdel_int_elim lit_p lit); [done|]. iFrame "Hlit".
                iApply (Kdel_int_elim pos_p pos_idx); [done|]. iFrame "Hpos".
                iApply Kloop_elim_normal. iNext.
                unfold I_k, dbR, int_arrR. iExists (k + 1), true. iFrame. iPureIntro.
                split; [lia | split; [lia | split; [intros _; exists lit; split; [exact Hlit_in_cl | unfold v_val in Hv_cond; lia] | intros Hbad; discriminate]]].
             ++ apply bool_decide_eq_false_1 in Hv_cond.
                assert (Hv_m1 : assign_of_core c lit = -1).
                { destruct (cwf_vals_sym _ _ Hcwf lit Hvlit) as [Htri _]. unfold v_val in Hv_cond; lia. }
                iStep (wp_stmt_op_local_const tu _ "k"%pstring Badd _ _ k_p k 1 (k + 1)) with "Hk";
                  [exact cadical_tu_cpp17 | reflexivity |
                   unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
                   unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
                iIntros "Hk". iApply wp_block_nil.
                iApply (Kdel_int_elim v_p v_val); [done|]. iFrame "Hv".
                iApply (Kdel_int_elim lit_p lit); [done|]. iFrame "Hlit".
                iApply (Kdel_int_elim pos_p pos_idx); [done|]. iFrame "Hpos".
                iApply Kloop_elim_normal. iNext.
                unfold I_k, dbR, int_arrR. iExists (k + 1), sat_b. iFrame. iPureIntro.
                split; [lia | split; [lia | split; [exact Hsat_t|]]].
                intros Hsf m Hm.
                destruct (Z.eq_dec m k) as [-> | Hne_m];
                  [exact Hv_m1 | exact (Hsat_f Hsf m ltac:(lia))].
        * (* Establish `I_k`: *)
          unfold I_k, dbR, int_arrR. iExists 0, false. iFrame. iPureIntro.
          split; [lia | split; [lia | split; [intros Hbad; discriminate | intros _ m Hm; lia]]].
      + (* Garbage clause `garb <> 0`: *)
        apply bool_decide_eq_false_1 in Hg_cond.
        iStep (wp_stmt_op_local_const tu _ "cid"%pstring Badd _ _ cid_p cid 1 (cid + 1)) with "Hcid";
          [exact cadical_tu_cpp17 | reflexivity |
           unfold int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |
           unfold int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
        iIntros "Hcid". iApply wp_block_nil.
        iApply (Kdel_int_elim garb_p garb); [done|]. iFrame "Hgarb".
        iApply Kloop_elim_normal. iNext.
        unfold I_cid, dbR, int_arrR. iExists (cid + 1). iFrame. iPureIntro.
        split; [lia | split; [lia|]].
        intros j Hj Hgj.
        destruct (Z.eq_dec j cid) as [-> | Hne_j];
          [unfold garb in Hg_cond; congruence | exact (Hall j ltac:(lia) Hgj)].
    - (* Establish `I_cid`: *)
      unfold I_cid. iExists 0. iFrame. iPureIntro.
      split; [lia | split; [lia | intros j Hj; lia]].
  Qed.

  (** 4g. `CdclKernel::bump_var(int)`: *)
  Theorem wp_m_bump_var_raw (this v_p vact_p : ptr) (qs qm qpa qv : Qp)
      (N v tick : Z) (vact_xs : list Z) (Q : ptr -> epred) :
    0 <= N <= MAX_KERNEL_VARS ->
    1 <= v <= N ->
    0 <= tick <= 1000000001 ->
    Z.of_nat (length vact_xs) = N + 1 ->
    List.Forall (fun a => 0 <= a <= 1000000001) vact_xs ->
    this |-> structR kernel_cls qs$m **
    this ,, _field (Field kernel_cls (field_name.Id "max_var"))      |-> primR Tint qm$m (Vint N) **
    this ,, _field (Field kernel_cls (field_name.Id "bump_tick"))    |-> primR Tint 1$m (Vint tick) **
    this ,, _field (Field kernel_cls (field_name.Id "var_activity")) |-> primR (Tptr Tint) qpa$m (Vptr vact_p) **
    int_arrR 1 vact_p vact_xs **
    v_p |-> primR Tint qv$m (Vint v) **
    (Forall (rp : ptr) (tick' : Z) (vact_xs' : list Z),
       [| 0 <= tick' <= 1000000001 /\
          Z.of_nat (length vact_xs') = N + 1 /\
          List.Forall (fun a => 0 <= a <= 1000000001) vact_xs' |] -*
       this |-> structR kernel_cls qs$m -*
       this ,, _field (Field kernel_cls (field_name.Id "max_var"))      |-> primR Tint qm$m (Vint N) -*
       this ,, _field (Field kernel_cls (field_name.Id "bump_tick"))    |-> primR Tint 1$m (Vint tick') -*
       this ,, _field (Field kernel_cls (field_name.Id "var_activity")) |-> primR (Tptr Tint) qpa$m (Vptr vact_p) -*
       int_arrR 1 vact_p vact_xs' -*
       v_p |-> primR Tint qv$m (Vint v) -*
       rp |-> primR Tvoid 1$m Vvoid -*
       Q rp)
    |-- wp_method tu m_bump_var [this; v_p] Q.
  Proof.
    intros HN Hv Htick Hlen Hall.
    apply (wp_method_block1 tu kernel_cls QM Tvoid "v"%pstring (AKInt v) _ this v_p); [reflexivity|].
    unfold int_arrR.
    iIntros "(_ & Hst & Hm & Hbt & Hpa & Hla & Hv & HQ)".
    assert (Htail : forall (t1 : Z) (xs1 : list Z) ρ0 (K0 : Kpred),
      _this ρ0 = this -> _local ρ0 "v"%pstring = v_p ->
      0 <= t1 <= 999999999 ->
      Z.of_nat (length xs1) = N + 1 ->
      List.Forall (fun a => 0 <= a <= 1000000001) xs1 ->
      (Forall (t2 : Z) (xs2 : list Z),
         [| 0 <= t2 <= 1000000001 /\
            Z.of_nat (length xs2) = N + 1 /\
            List.Forall (fun a => 0 <= a <= 1000000001) xs2 |] -*
         this |-> structR kernel_cls qs$m -*
         this ,, _field (Field kernel_cls (field_name.Id "max_var"))      |-> primR Tint qm$m (Vint N) -*
         this ,, _field (Field kernel_cls (field_name.Id "bump_tick"))    |-> primR Tint 1$m (Vint t2) -*
         this ,, _field (Field kernel_cls (field_name.Id "var_activity")) |-> primR (Tptr Tint) qpa$m (Vptr vact_p) -*
         vact_p |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) xs2 -*
         v_p |-> primR Tint qv$m (Vint v) -*
         K0 Normal) **
      this |-> structR kernel_cls qs$m **
      this ,, _field (Field kernel_cls (field_name.Id "max_var"))      |-> primR Tint qm$m (Vint N) **
      this ,, _field (Field kernel_cls (field_name.Id "bump_tick"))    |-> primR Tint 1$m (Vint t1) **
      this ,, _field (Field kernel_cls (field_name.Id "var_activity")) |-> primR (Tptr Tint) qpa$m (Vptr vact_p) **
      vact_p |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) xs1 **
      v_p |-> primR Tint qv$m (Vint v)
      |-- wp_block tu ρ0
            [Sexpr (Eassign
               (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "bump_tick") false Tint)
               (Ebinop Badd
                 (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "bump_tick") false Tint))
                 (Eint 1 Tint) Tint) Tint);
             Sexpr (Eassign
               (Esubscript
                 (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "var_activity") false (Tptr Tint)))
                 (Ecast Cl2r (Evar "v"%pstring Tint)) Tint)
               (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "bump_tick") false Tint))
               Tint)] K0).
    { intros t1 xs1 ρ0 K0 Hth Hlv Ht1 Hlen1 Hall1.
      iIntros "(HK0 & Hst & Hm & Hbt & Hpa & Hla & Hv)".
      iStep (wp_stmt_op_field_const tu ρ0 kernel_cls "bump_tick"%pstring Badd _ K0 this qs t1 1 (t1 + 1)) with "Hbt Hst";
        [exact cadical_tu_cpp17 | exact Hth | unfold int_bound; lia | exact int_bound_1 | unfold int_bound; lia | reflexivity |].
      iIntros "Hbt Hst".
      assert (Hlook_v : xs1 !! Z.to_nat v = Some (z_nth xs1 v 0)) by (apply lookup_lt_z_nth; lia).
      iStep (wp_stmt_set_arr_field tu ρ0 kernel_cls "var_activity"%pstring "v"%pstring "bump_tick"%pstring
                [] K0 this vact_p v_p qpa qs qv 1 xs1 v (z_nth xs1 v 0) (t1 + 1)) with "Hpa Hla Hst Hv Hbt";
        [exact cadical_tu_cpp17 | exact Hth | exact Hlv | lia | exact Hlook_v |].
      iIntros "Hpa Hla Hst Hv Hbt". iApply wp_block_nil.
      iApply ("HK0" $! (t1 + 1) (<[Z.to_nat v := t1 + 1]> xs1) with "[%] Hst Hm Hbt Hpa Hla Hv").
      split; [lia | split; [rewrite length_insert; exact Hlen1 | apply Forall_insert_Z; [exact Hall1 | lia]]]. }
    iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (tick >= 1000000000))
              (this ,, _field (Field kernel_cls (field_name.Id "bump_tick")) |-> primR Tint 1$m (Vint tick) **
               this |-> structR kernel_cls qs$m)) with "Hbt Hst";
      [intros ?; apply wp_cmp_field_const;
         [reflexivity | unfold int_bound; lia | unfold int_bound; lia | reflexivity] |].
    iSplit; iIntros (Ht_cond) "[Hbt Hst]".
    - iApply wp_decl_int_const; [exact int_bound_1|]. iIntros (i_p) "Hi".
      set (I_rescale := fun (rem : nat) =>
        (Exists (i : Z) (xs_cur : list Z),
           [| i = N + 1 - Z.of_nat rem /\ 1 <= i <= N + 1 /\
              Z.of_nat (length xs_cur) = N + 1 /\
              List.Forall (fun a => 0 <= a <= 1000000001) xs_cur |] **
           i_p |-> primR Tint 1$m (Vint i) **
           this |-> structR kernel_cls qs$m **
           this ,, _field (Field kernel_cls (field_name.Id "max_var"))      |-> primR Tint qm$m (Vint N) **
           this ,, _field (Field kernel_cls (field_name.Id "bump_tick"))    |-> primR Tint 1$m (Vint tick) **
           this ,, _field (Field kernel_cls (field_name.Id "var_activity")) |-> primR (Tptr Tint) qpa$m (Vptr vact_p) **
           vact_p |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) xs_cur **
           v_p |-> primR Tint qv$m (Vint v) **
           (Forall (rp : ptr) (tick' : Z) (vact_xs' : list Z),
              [| 0 <= tick' <= 1000000001 /\
                 Z.of_nat (length vact_xs') = N + 1 /\
                 List.Forall (fun a => 0 <= a <= 1000000001) vact_xs' |] -*
              this |-> structR kernel_cls qs$m -*
              this ,, _field (Field kernel_cls (field_name.Id "max_var"))      |-> primR Tint qm$m (Vint N) -*
              this ,, _field (Field kernel_cls (field_name.Id "bump_tick"))    |-> primR Tint 1$m (Vint tick') -*
              this ,, _field (Field kernel_cls (field_name.Id "var_activity")) |-> primR (Tptr Tint) qpa$m (Vptr vact_p) -*
              vact_p |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) vact_xs' -*
              v_p |-> primR Tint qv$m (Vint v) -*
              rp |-> primR Tvoid 1$m Vvoid -* Q rp))%I).
      iApply (wp_block_while_fuel tu _ _ _ _ _ I_rescale (Z.to_nat N)
                with "[Hi Hst Hm Hbt Hpa Hla Hv HQ]").
      + unfold I_rescale.
        iDestruct 1 as (i xs_cur [Hi_eq [Hi_bnd [Hlen_c Hall_c]]])
          "(Hi & Hst & Hm & Hbt & Hpa & Hla & Hv & HQ)".
        replace i with (N + 1) in * by lia.
        iStep (wp_cmp_local_field tu _ Ble "i"%pstring kernel_cls "max_var"%pstring
                  i_p this 1 qm qs (N + 1) N false) with "Hi Hm Hst";
          [reflexivity | reflexivity |
           unfold int_bound, MAX_KERNEL_VARS in *; lia |
           unfold int_bound, MAX_KERNEL_VARS in *; lia |
           unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
        iIntros (ft_ic Hft_ic) "(Hi & Hm & Hst)". iSplitR; [done|].
        iStep (wp_stmt_set_field_const tu _ kernel_cls "bump_tick"%pstring [] _ this qs tick 500000000) with "Hbt Hst";
          [exact cadical_tu_cpp17 | reflexivity | unfold int_bound; lia |].
        iIntros "Hbt Hst". iApply wp_block_nil.
        iApply (Kdel_int_elim i_p (N + 1)); [done|]. iFrame "Hi".
        iApply Kseq_elim_normal.
        iStep (Htail 500000000 xs_cur _ _) with "Hst Hm Hbt Hpa Hla Hv";
          [reflexivity | reflexivity | lia | exact Hlen_c | exact Hall_c |].
        iIntros (t2 xs2 Ht2) "Hst Hm Hbt Hpa Hla Hv".
        iApply Kmeth_void_direct. iIntros (rp) "Hrp".
        iApply ("HQ" $! rp t2 xs2 with "[%] Hst Hm Hbt Hpa Hla Hv Hrp"); exact Ht2.
      + intros rem'. unfold I_rescale.
        iDestruct 1 as (i xs_cur [Hi_eq [Hi_bnd [Hlen_c Hall_c]]])
          "(Hi & Hst & Hm & Hbt & Hpa & Hla & Hv & HQ)".
        assert (Hi_le : 1 <= i <= N) by lia.
        iStep (wp_cmp_local_field tu _ Ble "i"%pstring kernel_cls "max_var"%pstring
                  i_p this 1 qm qs i N true) with "Hi Hm Hst";
          [reflexivity | reflexivity |
           unfold int_bound, MAX_KERNEL_VARS in *; lia |
           unfold int_bound, MAX_KERNEL_VARS in *; lia |
           unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
        iIntros (ft_ic Hft_ic) "(Hi & Hm & Hst)". iExists true. iSplitR; [done|].
        set (old_act := z_nth xs_cur i 0).
        assert (Hlook_oa : xs_cur !! Z.to_nat i = Some old_act) by (apply lookup_lt_z_nth; lia).
        assert (Hoa_bnd : 0 <= old_act <= 1000000001)
          by (exact (Forall_z_nth _ xs_cur i 0 Hall_c ltac:(lia))).
        set (half := Z.quot old_act 2).
        assert (Hhalf_bnd : 0 <= half <= 1000000001).
        { unfold half.
          pose proof (Z.quot_pos old_act 2 ltac:(lia) ltac:(lia)).
          pose proof (Z.quot_le_upper_bound old_act 2 500000001 ltac:(lia) ltac:(lia)). lia. }
        iStep (wp_decl_int_arr tu _ "old_act"%pstring kernel_cls "var_activity"%pstring "i"%pstring false) with "Hpa Hla Hi Hst";
          [discriminate | reflexivity | reflexivity | lia | exact Hlook_oa |].
        iIntros (oa_p) "Hpa Hla Hi Hst Hoa".
        iStep (wp_decl_int_op_var_const tu _ "half"%pstring "old_act"%pstring Bdiv _ _ oa_p 1 old_act 2 half) with "Hoa";
          [discriminate | reflexivity | unfold int_bound; lia | exact int_bound_2 |
           unfold int_bound; lia | split; [lia | reflexivity] |].
        iIntros (hf_p) "Hoa Hhf".
        iStep (wp_stmt_set_arr_vars tu _ kernel_cls "var_activity"%pstring "i"%pstring "half"%pstring) with "Hpa Hla Hst Hi Hhf";
          [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlook_oa |].
        iIntros "Hpa Hla Hst Hi Hhf".
        iStep (wp_stmt_op_local_const tu _ "i"%pstring Badd _ _ i_p i 1 (i + 1)) with "Hi";
          [exact cadical_tu_cpp17 | reflexivity |
           unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
           unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
        iIntros "Hi". iApply wp_block_nil.
        iApply (Kdel_int_elim hf_p half); [done|]. iFrame "Hhf".
        iApply (Kdel_int_elim oa_p old_act); [done|]. iFrame "Hoa".
        iApply Kloop_elim_normal. iNext.
        unfold I_rescale. iExists (i + 1), (<[Z.to_nat i := half]> xs_cur).
        iFrame. iPureIntro.
        split; [lia | split; [lia | split; [rewrite length_insert; exact Hlen_c | apply Forall_insert_Z; [exact Hall_c | exact Hhalf_bnd]]]].
      + unfold I_rescale. iExists 1, vact_xs. iFrame. iPureIntro.
        split; [lia | split; [lia | exact (conj Hlen Hall)]].
    - apply bool_decide_eq_false_1 in Ht_cond.
      iStep (Htail tick vact_xs _ _) with "Hst Hm Hbt Hpa Hla Hv";
        [reflexivity | reflexivity | lia | exact Hlen | exact Hall |].
      iIntros (t2 xs2 Ht2) "Hst Hm Hbt Hpa Hla Hv".
      iApply Kmeth_void_direct. iIntros (rp) "Hrp".
      iApply ("HQ" $! rp t2 xs2 with "[%] Hst Hm Hbt Hpa Hla Hv Hrp"); exact Ht2.
  Qed.

  (** 4h. `CdclKernel::assign_lit(int, int)`: *)
  Theorem wp_m_assign_lit (this lit_p rcid_p : ptr) (qs ql qr : Qp)
      (c : CoreData) (lit reason_cid : Z) (Q : ptr -> epred) :
    0 <= c.(kc_max_var) <= MAX_KERNEL_VARS ->
    0 <= c.(kc_level) <= c.(kc_max_var) ->
    0 <= c.(kc_trail_sz) < c.(kc_max_var) ->
    Z.of_nat (length c.(l_vals))    = 2 * c.(kc_max_var) + 2 ->
    Z.of_nat (length c.(l_vlevel))  = c.(kc_max_var) + 1 ->
    Z.of_nat (length c.(l_vtrail))  = c.(kc_max_var) + 1 ->
    Z.of_nat (length c.(l_vreason)) = c.(kc_max_var) + 1 ->
    Z.of_nat (length c.(l_vphase))  = c.(kc_max_var) + 1 ->
    Z.of_nat (length c.(l_trail))   = c.(kc_max_var) + 1 ->
    CdclModel.valid_lit_n c.(kc_max_var) lit ->
    int_bound reason_cid ->
    this |-> structR kernel_cls qs$m **
    coreR this 1 c **
    lit_p  |-> primR Tint ql$m (Vint lit) **
    rcid_p |-> primR Tint qr$m (Vint reason_cid) **
    (Forall rp : ptr,
       this |-> structR kernel_cls qs$m -*
       coreR this 1 (core_assign_lit c lit reason_cid) -*
       lit_p  |-> primR Tint ql$m (Vint lit) -*
       rcid_p |-> primR Tint qr$m (Vint reason_cid) -*
       rp |-> primR Tvoid 1$m Vvoid -*
       Q rp)
    |-- wp_method tu m_assign_lit [this; lit_p; rcid_p] Q.
  Proof.
    intros HN Hlvl Htsz Hlv Hl_vl Hl_vt Hl_vr Hl_vp Hl_tr Hvlit Hrc_ib.
    set (v := Z.abs lit).
    set (pos_s := CdclModel.model_lit_index lit).
    set (neg_s := CdclModel.model_lit_index (-lit)).
    pose proof (CdclModel.valid_lit_n_var _ _ Hvlit) as Hv_bnd.
    pose proof (CdclModel.model_lit_index_bounds _ _ Hvlit) as Hpos_bnd.
    pose proof (CdclModel.model_lit_index_bounds _ _ (CdclModel.valid_lit_n_neg _ _ Hvlit)) as Hneg_bnd.
    change (SatModel.lit_var lit) with v in Hv_bnd.
    fold pos_s in Hpos_bnd. fold neg_s in Hneg_bnd.
    assert (Hlit_ib : int_bound lit) by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
    assert (Hnlit_ib : int_bound (-lit)) by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
    apply (wp_method_block2 tu kernel_cls QM Tvoid "lit"%pstring "reason_cid"%pstring
             (AKInt lit) (AKInt reason_cid) _ this lit_p rcid_p); [reflexivity|].
    unfold coreR, int_arrR.
    iIntros "(_ & Hst & (Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl) & Hlit & Hrcid & HQ)".
    (* `int v = abs_lit(lit);` *)
    iStep (wp_decl_mcall1_local _ "v"%pstring "lit"%pstring fn_abs_lit m_abs_lit _ _
              this lit_p qs ql lit v emp (this |-> structR kernel_cls qs$m)) with "Hst Hlit";
      [discriminate | reflexivity | reflexivity | exact m_abs_lit_in_tu | reflexivity | done | |].
    - intros p1 Qm. iIntros "(Hst & Hp1 & _ & HQm)".
      iApply (wp_m_abs_lit this p1 1 lit with "[$Hp1 Hst HQm]"); [unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia|].
      iIntros (rp) "Hp1 Hrp". iApply ("HQm" with "Hp1 Hst Hrp").
    - iSplitR; [done|]. iIntros (v_p) "Hst Hlit Hv".
      (* `int pos_s = lit_index(lit);` *)
      iStep (wp_decl_mcall1_local _ "pos_s"%pstring "lit"%pstring fn_lit_index m_lit_index _ _
                this lit_p qs ql lit pos_s emp (this |-> structR kernel_cls qs$m)) with "Hst Hlit";
        [discriminate | reflexivity | reflexivity | exact m_lit_index_in_tu | reflexivity | done | |].
      + intros p1 Qm. iIntros "(Hst & Hp1 & _ & HQm)".
        iApply (wp_m_lit_index this p1 1 lit with "[$Hp1 Hst HQm]"); [unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia|].
        iIntros (rp) "Hp1 Hrp". iApply ("HQm" with "Hp1 Hst Hrp").
      + iSplitR; [done|]. iIntros (poss_p) "Hst Hlit Hposs".
        (* `int neg_s = lit_index(-lit);` *)
        iStep (wp_decl_mcall1_neg_local _ "neg_s"%pstring "lit"%pstring fn_lit_index m_lit_index _ _
                  this lit_p qs ql lit neg_s emp (this |-> structR kernel_cls qs$m)) with "Hst Hlit";
          [discriminate | reflexivity | reflexivity | exact Hlit_ib | exact Hnlit_ib |
           exact m_lit_index_in_tu | reflexivity | done | |].
        * intros p1 Qm. iIntros "(Hst & Hp1 & _ & HQm)".
          iApply (wp_m_lit_index this p1 1 (-lit) with "[$Hp1 Hst HQm]"); [unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia|].
          iIntros (rp) "Hp1 Hrp". iApply ("HQm" with "Hp1 Hst Hrp").
        * iSplitR; [done|]. iIntros (negs_p) "Hst Hlit Hnegs".
          iApply wp_decl_int_const; [exact int_bound_1|]. iIntros (one_p) "Hone".
          iApply wp_decl_int_neg_const; [exact int_bound_1 | exact int_bound_m1 |]. iIntros (m1_p) "Hm1".
          (* `vals_buf[pos_s] = one; vals_buf[neg_s] = neg_one;` *)
          assert (Hlook_ps : c.(l_vals) !! Z.to_nat pos_s = Some (z_nth c.(l_vals) pos_s 0))
            by (apply lookup_lt_z_nth; lia).
          iStep (wp_stmt_set_arr_vars tu _ kernel_cls "vals_buf"%pstring "pos_s"%pstring "one"%pstring) with "Hpv Hvals Hst Hposs Hone";
            [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlook_ps |].
          iIntros "Hpv Hvals Hst Hposs Hone".
          set (vals1 := <[Z.to_nat pos_s := 1]> c.(l_vals)).
          assert (Hlook_ns : vals1 !! Z.to_nat neg_s = Some (z_nth vals1 neg_s 0))
            by (apply lookup_lt_z_nth; unfold vals1; rewrite length_insert; lia).
          iStep (wp_stmt_set_arr_vars tu _ kernel_cls "vals_buf"%pstring "neg_s"%pstring "neg_one"%pstring) with "Hpv Hvals Hst Hnegs Hm1";
            [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlook_ns |].
          iIntros "Hpv Hvals Hst Hnegs Hm1".
          (* `int cur_lvl = level; int cur_tsz = trail_sz;` *)
          iStep (wp_decl_int_field tu _ "cur_lvl"%pstring kernel_cls "level"%pstring) with "Hl Hst"; [reflexivity|].
          iIntros (clvl_p) "Hl Hst Hclvl".
          iStep (wp_decl_int_field tu _ "cur_tsz"%pstring kernel_cls "trail_sz"%pstring) with "Hts Hst"; [reflexivity|].
          iIntros (ctsz_p) "Hts Hst Hctsz".
          (* `var_level[v] = cur_lvl; var_trail[v] = cur_tsz;` *)
          assert (Hlook_vl : c.(l_vlevel) !! Z.to_nat v = Some (z_nth c.(l_vlevel) v 0)) by (apply lookup_lt_z_nth; lia).
          iStep (wp_stmt_set_arr_vars tu _ kernel_cls "var_level"%pstring "v"%pstring "cur_lvl"%pstring) with "Hpl Hvlevel Hst Hv Hclvl";
            [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlook_vl |].
          iIntros "Hpl Hvlevel Hst Hv Hclvl".
          assert (Hlook_vt : c.(l_vtrail) !! Z.to_nat v = Some (z_nth c.(l_vtrail) v 0)) by (apply lookup_lt_z_nth; lia).
          iStep (wp_stmt_set_arr_vars tu _ kernel_cls "var_trail"%pstring "v"%pstring "cur_tsz"%pstring) with "Hpt Hvtrail Hst Hv Hctsz";
            [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlook_vt |].
          iIntros "Hpt Hvtrail Hst Hv Hctsz".
          (* `int stored_reason = -1; if (cur_lvl > 0) stored_reason = reason_cid;` *)
          iApply wp_decl_int_neg_const; [exact int_bound_1 | exact int_bound_m1 |]. iIntros (sr_p) "Hsr".
          set (sr_val := if 0 <? c.(kc_level) then reason_cid else -1).
          set (ph_val := if 0 <? lit then 1 else -1).
          assert (Hlook_vr : c.(l_vreason) !! Z.to_nat v = Some (z_nth c.(l_vreason) v (-1))) by (apply lookup_lt_z_nth; lia).
          assert (Hlook_vp : c.(l_vphase) !! Z.to_nat v = Some (z_nth c.(l_vphase) v 1)) by (apply lookup_lt_z_nth; lia).
          assert (Hlook_tr : c.(l_trail) !! Z.to_nat c.(kc_trail_sz) = Some (z_nth c.(l_trail) c.(kc_trail_sz) 0)) by (apply lookup_lt_z_nth; lia).
          (* Shared tail after `if (cur_lvl > 0)` once `sr_p |-> Vint sr_val`: *)
          set (ρ_sr := Rbind "stored_reason"%pstring sr_p
                        (Rbind "cur_tsz"%pstring ctsz_p
                        (Rbind "cur_lvl"%pstring clvl_p
                        (Rbind "neg_one"%pstring m1_p
                        (Rbind "one"%pstring one_p
                        (Rbind "neg_s"%pstring negs_p
                        (Rbind "pos_s"%pstring poss_p
                        (Rbind "v"%pstring v_p
                        (Rbind "reason_cid"%pstring rcid_p
                        (Rbind "lit"%pstring lit_p
                        (Remp (Some this) None Tvoid))))))))))).
          set (K_sr := Kdel_int sr_p (Kdel_int ctsz_p (Kdel_int clvl_p (Kdel_int m1_p
                        (Kdel_int one_p (Kdel_int negs_p (Kdel_int poss_p (Kdel_int v_p (Kmeth Q))))))))).
          assert (Htail_sr : forall tail_ss,
            tail_ss =
              [Sexpr (Eassign
                 (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "var_reason") false (Tptr Tint)))
                             (Ecast Cl2r (Evar "v"%pstring Tint)) Tint)
                 (Ecast Cl2r (Evar "stored_reason"%pstring Tint)) Tint);
               Sdecl [Dvar "ph"%pstring Tint (Some (Eunop Uminus (Eint 1 Tint) Tint))];
               Sif None None (Ebinop Bgt (Ecast Cl2r (Evar "lit"%pstring Tint)) (Eint 0 Tint) Tbool)
                 (Sseq [Sexpr (Eassign (Evar "ph"%pstring Tint) (Eint 1 Tint) Tint)]) (Sseq []);
               Sexpr (Eassign
                 (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "var_phase") false (Tptr Tint)))
                             (Ecast Cl2r (Evar "v"%pstring Tint)) Tint)
                 (Ecast Cl2r (Evar "ph"%pstring Tint)) Tint);
               Sexpr (Eassign
                 (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "trail_buf") false (Tptr Tint)))
                             (Ecast Cl2r (Evar "cur_tsz"%pstring Tint)) Tint)
                 (Ecast Cl2r (Evar "lit"%pstring Tint)) Tint);
               Sexpr (Eassign
                 (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "trail_sz") false Tint)
                 (Ebinop Badd (Ecast Cl2r (Evar "cur_tsz"%pstring Tint)) (Eint 1 Tint) Tint) Tint)] ->
            sr_p |-> primR Tint 1$m (Vint sr_val) **
            ctsz_p |-> primR Tint 1$m (Vint c.(kc_trail_sz)) **
            clvl_p |-> primR Tint 1$m (Vint c.(kc_level)) **
            m1_p |-> primR Tint 1$m (Vint (-1)) **
            one_p |-> primR Tint 1$m (Vint 1) **
            negs_p |-> primR Tint 1$m (Vint neg_s) **
            poss_p |-> primR Tint 1$m (Vint pos_s) **
            v_p |-> primR Tint 1$m (Vint v) **
            lit_p |-> primR Tint ql$m (Vint lit) **
            rcid_p |-> primR Tint qr$m (Vint reason_cid) **
            this |-> structR kernel_cls qs$m **
            this ,, _field (Field kernel_cls (field_name.Id "max_var"))         |-> primR Tint 1$m (Vint c.(kc_max_var)) **
            this ,, _field (Field kernel_cls (field_name.Id "unsat"))           |-> primR Tbool 1$m (Vbool c.(kc_unsat)) **
            this ,, _field (Field kernel_cls (field_name.Id "level"))           |-> primR Tint 1$m (Vint c.(kc_level)) **
            this ,, _field (Field kernel_cls (field_name.Id "trail_sz"))        |-> primR Tint 1$m (Vint c.(kc_trail_sz)) **
            this ,, _field (Field kernel_cls (field_name.Id "propagated"))      |-> primR Tint 1$m (Vint c.(kc_propagated)) **
            this ,, _field (Field kernel_cls (field_name.Id "eliminated_vars")) |-> primR Tint 1$m (Vint c.(kc_eliminated_vars)) **
            this ,, _field (Field kernel_cls (field_name.Id "vals_buf"))        |-> primR (Tptr Tint) 1$m (Vptr c.(p_vals)) **
            this ,, _field (Field kernel_cls (field_name.Id "var_level"))       |-> primR (Tptr Tint) 1$m (Vptr c.(p_vlevel)) **
            this ,, _field (Field kernel_cls (field_name.Id "var_trail"))       |-> primR (Tptr Tint) 1$m (Vptr c.(p_vtrail)) **
            this ,, _field (Field kernel_cls (field_name.Id "var_reason"))      |-> primR (Tptr Tint) 1$m (Vptr c.(p_vreason)) **
            this ,, _field (Field kernel_cls (field_name.Id "var_phase"))       |-> primR (Tptr Tint) 1$m (Vptr c.(p_vphase)) **
            this ,, _field (Field kernel_cls (field_name.Id "var_elim_buf"))    |-> primR (Tptr Tint) 1$m (Vptr c.(p_velim)) **
            this ,, _field (Field kernel_cls (field_name.Id "trail_buf"))       |-> primR (Tptr Tint) 1$m (Vptr c.(p_trail)) **
            this ,, _field (Field kernel_cls (field_name.Id "control_buf"))     |-> primR (Tptr Tint) 1$m (Vptr c.(p_control)) **
            c.(p_vals)    |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) (<[Z.to_nat neg_s := -1]> vals1) **
            c.(p_vlevel)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) (<[Z.to_nat v := c.(kc_level)]> c.(l_vlevel)) **
            c.(p_vtrail)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) (<[Z.to_nat v := c.(kc_trail_sz)]> c.(l_vtrail)) **
            c.(p_vreason) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) c.(l_vreason) **
            c.(p_vphase)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) c.(l_vphase) **
            c.(p_velim)   |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) c.(l_velim) **
            c.(p_trail)   |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) c.(l_trail) **
            c.(p_control) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) c.(l_control) **
            (Forall rp : ptr,
               this |-> structR kernel_cls qs$m -*
               coreR this 1 (core_assign_lit c lit reason_cid) -*
               lit_p |-> primR Tint ql$m (Vint lit) -*
               rcid_p |-> primR Tint qr$m (Vint reason_cid) -*
               rp |-> primR Tvoid 1$m Vvoid -* Q rp)
            |-- wp_block tu ρ_sr tail_ss K_sr).
          { intros tail_ss ->.
            iIntros "(Hsr & Hctsz & Hclvl & Hm1 & Hone & Hnegs & Hposs & Hv & Hlit & Hrcid & Hst & Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl & HQ)".
            iStep (wp_stmt_set_arr_vars tu ρ_sr kernel_cls "var_reason"%pstring "v"%pstring "stored_reason"%pstring) with "Hpr Hvreason Hst Hv Hsr";
              [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlook_vr |].
            iIntros "Hpr Hvreason Hst Hv Hsr".
            iApply wp_decl_int_neg_const; [exact int_bound_1 | exact int_bound_m1 |]. iIntros (ph_p) "Hph".
            assert (Htail_ph :
              ph_p |-> primR Tint 1$m (Vint ph_val) **
              sr_p |-> primR Tint 1$m (Vint sr_val) **
              ctsz_p |-> primR Tint 1$m (Vint c.(kc_trail_sz)) **
              clvl_p |-> primR Tint 1$m (Vint c.(kc_level)) **
              m1_p |-> primR Tint 1$m (Vint (-1)) **
              one_p |-> primR Tint 1$m (Vint 1) **
              negs_p |-> primR Tint 1$m (Vint neg_s) **
              poss_p |-> primR Tint 1$m (Vint pos_s) **
              v_p |-> primR Tint 1$m (Vint v) **
              lit_p |-> primR Tint ql$m (Vint lit) **
              rcid_p |-> primR Tint qr$m (Vint reason_cid) **
              this |-> structR kernel_cls qs$m **
              this ,, _field (Field kernel_cls (field_name.Id "max_var"))         |-> primR Tint 1$m (Vint c.(kc_max_var)) **
              this ,, _field (Field kernel_cls (field_name.Id "unsat"))           |-> primR Tbool 1$m (Vbool c.(kc_unsat)) **
              this ,, _field (Field kernel_cls (field_name.Id "level"))           |-> primR Tint 1$m (Vint c.(kc_level)) **
              this ,, _field (Field kernel_cls (field_name.Id "trail_sz"))        |-> primR Tint 1$m (Vint c.(kc_trail_sz)) **
              this ,, _field (Field kernel_cls (field_name.Id "propagated"))      |-> primR Tint 1$m (Vint c.(kc_propagated)) **
              this ,, _field (Field kernel_cls (field_name.Id "eliminated_vars")) |-> primR Tint 1$m (Vint c.(kc_eliminated_vars)) **
              this ,, _field (Field kernel_cls (field_name.Id "vals_buf"))        |-> primR (Tptr Tint) 1$m (Vptr c.(p_vals)) **
              this ,, _field (Field kernel_cls (field_name.Id "var_level"))       |-> primR (Tptr Tint) 1$m (Vptr c.(p_vlevel)) **
              this ,, _field (Field kernel_cls (field_name.Id "var_trail"))       |-> primR (Tptr Tint) 1$m (Vptr c.(p_vtrail)) **
              this ,, _field (Field kernel_cls (field_name.Id "var_reason"))      |-> primR (Tptr Tint) 1$m (Vptr c.(p_vreason)) **
              this ,, _field (Field kernel_cls (field_name.Id "var_phase"))       |-> primR (Tptr Tint) 1$m (Vptr c.(p_vphase)) **
              this ,, _field (Field kernel_cls (field_name.Id "var_elim_buf"))    |-> primR (Tptr Tint) 1$m (Vptr c.(p_velim)) **
              this ,, _field (Field kernel_cls (field_name.Id "trail_buf"))       |-> primR (Tptr Tint) 1$m (Vptr c.(p_trail)) **
              this ,, _field (Field kernel_cls (field_name.Id "control_buf"))     |-> primR (Tptr Tint) 1$m (Vptr c.(p_control)) **
              c.(p_vals)    |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) (<[Z.to_nat neg_s := -1]> vals1) **
              c.(p_vlevel)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) (<[Z.to_nat v := c.(kc_level)]> c.(l_vlevel)) **
              c.(p_vtrail)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) (<[Z.to_nat v := c.(kc_trail_sz)]> c.(l_vtrail)) **
              c.(p_vreason) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) (<[Z.to_nat v := sr_val]> c.(l_vreason)) **
              c.(p_vphase)  |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) c.(l_vphase) **
              c.(p_velim)   |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) c.(l_velim) **
              c.(p_trail)   |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) c.(l_trail) **
              c.(p_control) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) c.(l_control) **
              (Forall rp : ptr,
                 this |-> structR kernel_cls qs$m -*
                 coreR this 1 (core_assign_lit c lit reason_cid) -*
                 lit_p |-> primR Tint ql$m (Vint lit) -*
                 rcid_p |-> primR Tint qr$m (Vint reason_cid) -*
                 rp |-> primR Tvoid 1$m Vvoid -* Q rp)
              |-- wp_block tu (Rbind "ph"%pstring ph_p ρ_sr)
                    [Sexpr (Eassign
                       (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "var_phase") false (Tptr Tint)))
                                   (Ecast Cl2r (Evar "v"%pstring Tint)) Tint)
                       (Ecast Cl2r (Evar "ph"%pstring Tint)) Tint);
                     Sexpr (Eassign
                       (Esubscript (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "trail_buf") false (Tptr Tint)))
                                   (Ecast Cl2r (Evar "cur_tsz"%pstring Tint)) Tint)
                       (Ecast Cl2r (Evar "lit"%pstring Tint)) Tint);
                     Sexpr (Eassign
                       (Emember true (Ethis (Tptr (Tnamed kernel_cls))) (field_name.Id "trail_sz") false Tint)
                       (Ebinop Badd (Ecast Cl2r (Evar "cur_tsz"%pstring Tint)) (Eint 1 Tint) Tint) Tint)]
                    (Kdel_int ph_p K_sr)).
            { iIntros "(Hph & Hsr & Hctsz & Hclvl & Hm1 & Hone & Hnegs & Hposs & Hv & Hlit & Hrcid & Hst & Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl & HQ)".
              iStep (wp_stmt_set_arr_vars tu _ kernel_cls "var_phase"%pstring "v"%pstring "ph"%pstring) with "Hpp Hvphase Hst Hv Hph";
                [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlook_vp |].
              iIntros "Hpp Hvphase Hst Hv Hph".
              iStep (wp_stmt_set_arr_vars tu _ kernel_cls "trail_buf"%pstring "cur_tsz"%pstring "lit"%pstring) with "Hptr Htrail Hst Hctsz Hlit";
                [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlook_tr |].
              iIntros "Hptr Htrail Hst Hctsz Hlit".
              iStep (wp_stmt_set_field_var_const tu _ kernel_cls "trail_sz"%pstring "cur_tsz"%pstring Badd [] _
                        this ctsz_p qs 1 c.(kc_trail_sz) c.(kc_trail_sz) 1 (c.(kc_trail_sz) + 1)) with "Hts Hst Hctsz";
                [exact cadical_tu_cpp17 | reflexivity | reflexivity |
                 unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
                 unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
              iIntros "Hts Hst Hctsz".
              iApply wp_block_nil. unfold K_sr.
              iApply (Kdel_int_elim ph_p ph_val); [done|]. iFrame "Hph".
              iApply (Kdel_int_elim sr_p sr_val); [done|]. iFrame "Hsr".
              iApply (Kdel_int_elim ctsz_p c.(kc_trail_sz)); [done|]. iFrame "Hctsz".
              iApply (Kdel_int_elim clvl_p c.(kc_level)); [done|]. iFrame "Hclvl".
              iApply (Kdel_int_elim m1_p (-1)); [done|]. iFrame "Hm1".
              iApply (Kdel_int_elim one_p 1); [done|]. iFrame "Hone".
              iApply (Kdel_int_elim negs_p neg_s); [done|]. iFrame "Hnegs".
              iApply (Kdel_int_elim poss_p pos_s); [done|]. iFrame "Hposs".
              iApply (Kdel_int_elim v_p v); [done|]. iFrame "Hv".
              iApply Kmeth_void_direct. iIntros (rp) "Hrp".
              unfold coreR, int_arrR, core_assign_lit, vals1, v, pos_s, neg_s, sr_val, ph_val.
              iApply ("HQ" with "Hst [$Hm $Hu $Hl $Hts $Hp $He $Hpv $Hpl $Hpt $Hpr $Hpp $Hpe $Hptr $Hpc $Hvals $Hvlevel $Hvtrail $Hvreason $Hvphase $Hvelim $Htrail $Hctrl] Hlit Hrcid Hrp"). }
            iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (lit > 0))
                      (lit_p |-> primR Tint ql$m (Vint lit))) with "Hlit";
              [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hlit_ib | exact int_bound_0 | reflexivity] |].
            iSplit; iIntros (Hl_cond) "Hlit".
            - apply bool_decide_eq_true_1 in Hl_cond.
              assert (Hph1 : ph_val = 1) by (unfold ph_val; replace (0 <? lit) with true by lia; reflexivity).
              iStep (wp_stmt_set_local_const tu _ "ph"%pstring [] _ ph_p (-1) 1) with "Hph";
                [exact cadical_tu_cpp17 | reflexivity | exact int_bound_1 |].
              iIntros "Hph". iEval (rewrite -Hph1) in "Hph".
              iApply wp_block_nil. iApply Kseq_elim_normal.
              iApply Htail_ph. iFrame.
            - apply bool_decide_eq_false_1 in Hl_cond.
              assert (Hph_eq : Vint (- 1) = Vint ph_val)
                by (unfold ph_val; replace (0 <? lit) with false by lia; reflexivity).
              iEval (rewrite Hph_eq) in "Hph". iApply Htail_ph. iFrame. }
          iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (c.(kc_level) > 0))
                    (clvl_p |-> primR Tint 1$m (Vint c.(kc_level)))) with "Hclvl";
            [intros ?; apply wp_cmp_local_const;
               [reflexivity | unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_0 | reflexivity] |].
          iSplit; iIntros (Hlvl_cond) "Hclvl".
          -- apply bool_decide_eq_true_1 in Hlvl_cond.
             assert (Hsr1 : sr_val = reason_cid)
               by (unfold sr_val; replace (0 <? kc_level c) with true by lia; reflexivity).
             iStep (wp_stmt_set_local_var tu _ "stored_reason"%pstring "reason_cid"%pstring [] _
                       sr_p rcid_p qr (-1) reason_cid) with "Hsr Hrcid";
               [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
             iIntros "Hsr Hrcid". iEval (rewrite -Hsr1) in "Hsr".
             iApply wp_block_nil. iApply Kseq_elim_normal.
             iApply (Htail_sr _ eq_refl). iFrame.
          -- apply bool_decide_eq_false_1 in Hlvl_cond.
             assert (Hsr_eq : Vint (- 1) = Vint sr_val)
               by (unfold sr_val; replace (0 <? kc_level c) with false by lia; reflexivity).
             iEval (rewrite Hsr_eq) in "Hsr". iApply (Htail_sr _ eq_refl). iFrame.
  Qed.

  (** 4i. `CdclKernel::unassign_lit(int)`: *)
  Theorem wp_m_unassign_lit (this lit_p vals_p vr_p : ptr) (qs qpv qpr ql : Qp)
      (N lit : Z) (vals_xs vr_xs : list Z) (Q : ptr -> epred) :
    0 <= N <= MAX_KERNEL_VARS ->
    Z.of_nat (length vals_xs) = 2 * N + 2 ->
    Z.of_nat (length vr_xs) = N + 1 ->
    CdclModel.valid_lit_n N lit ->
    this |-> structR kernel_cls qs$m **
    this ,, _field (Field kernel_cls (field_name.Id "vals_buf"))   |-> primR (Tptr Tint) qpv$m (Vptr vals_p) **
    this ,, _field (Field kernel_cls (field_name.Id "var_reason")) |-> primR (Tptr Tint) qpr$m (Vptr vr_p) **
    int_arrR 1 vals_p vals_xs **
    int_arrR 1 vr_p vr_xs **
    lit_p |-> primR Tint ql$m (Vint lit) **
    (Forall rp : ptr,
       this |-> structR kernel_cls qs$m -*
       this ,, _field (Field kernel_cls (field_name.Id "vals_buf"))   |-> primR (Tptr Tint) qpv$m (Vptr vals_p) -*
       this ,, _field (Field kernel_cls (field_name.Id "var_reason")) |-> primR (Tptr Tint) qpr$m (Vptr vr_p) -*
       int_arrR 1 vals_p
         (<[Z.to_nat (CdclModel.model_lit_index (-lit)) := 0]>
           (<[Z.to_nat (CdclModel.model_lit_index lit) := 0]> vals_xs)) -*
       int_arrR 1 vr_p (<[Z.to_nat (Z.abs lit) := -1]> vr_xs) -*
       lit_p |-> primR Tint ql$m (Vint lit) -*
       rp |-> primR Tvoid 1$m Vvoid -*
       Q rp)
    |-- wp_method tu m_unassign_lit [this; lit_p] Q.
  Proof.
    intros HN Hlv Hlvr Hvlit.
    set (v := Z.abs lit).
    set (pos_s := CdclModel.model_lit_index lit).
    set (neg_s := CdclModel.model_lit_index (-lit)).
    pose proof (CdclModel.valid_lit_n_var _ _ Hvlit) as Hv_bnd.
    pose proof (CdclModel.model_lit_index_bounds _ _ Hvlit) as Hpos_bnd.
    pose proof (CdclModel.model_lit_index_bounds _ _ (CdclModel.valid_lit_n_neg _ _ Hvlit)) as Hneg_bnd.
    change (SatModel.lit_var lit) with v in Hv_bnd.
    fold pos_s in Hpos_bnd. fold neg_s in Hneg_bnd.
    assert (Hlit_ib : int_bound lit) by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
    assert (Hnlit_ib : int_bound (-lit)) by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
    apply (wp_method_block1 tu kernel_cls QM Tvoid "lit"%pstring (AKInt lit) _ this lit_p); [reflexivity|].
    unfold int_arrR.
    iIntros "(_ & Hst & Hpv & Hpr & Hvals & Hvr & Hlit & HQ)".
    iStep (wp_decl_mcall1_local _ "v"%pstring "lit"%pstring fn_abs_lit m_abs_lit _ _
              this lit_p qs ql lit v emp (this |-> structR kernel_cls qs$m)) with "Hst Hlit";
      [discriminate | reflexivity | reflexivity | exact m_abs_lit_in_tu | reflexivity | done | |].
    - intros p1 Qm. iIntros "(Hst & Hp1 & _ & HQm)".
      iApply (wp_m_abs_lit this p1 1 lit with "[$Hp1 Hst HQm]"); [unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia|].
      iIntros (rp) "Hp1 Hrp". iApply ("HQm" with "Hp1 Hst Hrp").
    - iSplitR; [done|]. iIntros (v_p) "Hst Hlit Hv".
      iStep (wp_decl_mcall1_local _ "pos_s"%pstring "lit"%pstring fn_lit_index m_lit_index _ _
                this lit_p qs ql lit pos_s emp (this |-> structR kernel_cls qs$m)) with "Hst Hlit";
        [discriminate | reflexivity | reflexivity | exact m_lit_index_in_tu | reflexivity | done | |].
      + intros p1 Qm. iIntros "(Hst & Hp1 & _ & HQm)".
        iApply (wp_m_lit_index this p1 1 lit with "[$Hp1 Hst HQm]"); [unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia|].
        iIntros (rp) "Hp1 Hrp". iApply ("HQm" with "Hp1 Hst Hrp").
      + iSplitR; [done|]. iIntros (ps_p) "Hst Hlit Hps".
        iStep (wp_decl_mcall1_neg_local _ "neg_s"%pstring "lit"%pstring fn_lit_index m_lit_index _ _
                  this lit_p qs ql lit neg_s emp (this |-> structR kernel_cls qs$m)) with "Hst Hlit";
          [discriminate | reflexivity | reflexivity | exact Hlit_ib | exact Hnlit_ib |
           exact m_lit_index_in_tu | reflexivity | done | |].
        * intros p1 Qm. iIntros "(Hst & Hp1 & _ & HQm)".
          iApply (wp_m_lit_index this p1 1 (-lit) with "[$Hp1 Hst HQm]"); [unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia|].
          iIntros (rp) "Hp1 Hrp". iApply ("HQm" with "Hp1 Hst Hrp").
        * iSplitR; [done|]. iIntros (ns_p) "Hst Hlit Hns".
          iApply wp_decl_int_const; [exact int_bound_0|]. iIntros (z_p) "Hz".
          iApply wp_decl_int_neg_const; [exact int_bound_1 | exact int_bound_m1 |]. iIntros (m1_p) "Hm1".
          assert (Hlook_ps : vals_xs !! Z.to_nat pos_s = Some (z_nth vals_xs pos_s 0)) by (apply lookup_lt_z_nth; lia).
          iStep (wp_stmt_set_arr_vars tu _ kernel_cls "vals_buf"%pstring "pos_s"%pstring "zero"%pstring) with "Hpv Hvals Hst Hps Hz";
            [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlook_ps |].
          iIntros "Hpv Hvals Hst Hps Hz".
          set (vals1 := <[Z.to_nat pos_s := 0]> vals_xs).
          assert (Hlook_ns : vals1 !! Z.to_nat neg_s = Some (z_nth vals1 neg_s 0))
            by (apply lookup_lt_z_nth; unfold vals1; rewrite length_insert; lia).
          iStep (wp_stmt_set_arr_vars tu _ kernel_cls "vals_buf"%pstring "neg_s"%pstring "zero"%pstring) with "Hpv Hvals Hst Hns Hz";
            [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlook_ns |].
          iIntros "Hpv Hvals Hst Hns Hz".
          assert (Hlook_vr : vr_xs !! Z.to_nat v = Some (z_nth vr_xs v (-1))) by (apply lookup_lt_z_nth; lia).
          iStep (wp_stmt_set_arr_vars tu _ kernel_cls "var_reason"%pstring "v"%pstring "neg_one"%pstring) with "Hpr Hvr Hst Hv Hm1";
            [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlook_vr |].
          iIntros "Hpr Hvr Hst Hv Hm1".
          iApply wp_block_nil.
          iApply (Kdel_int_elim m1_p (-1)); [done|]. iFrame "Hm1".
          iApply (Kdel_int_elim z_p 0); [done|]. iFrame "Hz".
          iApply (Kdel_int_elim ns_p neg_s); [done|]. iFrame "Hns".
          iApply (Kdel_int_elim ps_p pos_s); [done|]. iFrame "Hps".
          iApply (Kdel_int_elim v_p v); [done|]. iFrame "Hv".
          iApply Kmeth_void_direct. iIntros (rp) "Hrp".
          iApply ("HQ" with "Hst Hpv Hpr Hvals Hvr Hlit Hrp").
  Qed.

  (** 4j. `CdclKernel::backtrack(int)`: *)
  Theorem wp_m_backtrack (this nl_p : ptr) (qs qnl : Qp)
      (num_clauses new_level : Z) (c0 : CoreData) (Q : ptr -> epred) :
    CoreWF num_clauses c0 ->
    0 <= new_level <= c0.(kc_level) ->
    this |-> structR kernel_cls qs$m **
    coreR this 1 c0 **
    nl_p |-> primR Tint qnl$m (Vint new_level) **
    (Forall (rp : ptr) (c' : CoreData),
       [| CoreWF num_clauses c' /\
          c'.(kc_max_var) = c0.(kc_max_var) /\
          c'.(kc_unsat) = c0.(kc_unsat) /\
          c'.(kc_level) = new_level /\
          c'.(kc_eliminated_vars) = c0.(kc_eliminated_vars) /\
          (forall v : Z, elim_of_core c' v = elim_of_core c0 v) /\
          (forall v : Z, vlevel_of_core c' v = vlevel_of_core c0 v) /\
          level0_trail_lits c' = level0_trail_lits c0 /\
          (forall d : nat, (d <= Z.to_nat new_level)%nat ->
             level_counts_of c' d = level_counts_of c0 d) /\
          (new_level < c0.(kc_level) ->
             c'.(kc_trail_sz) = control_of_core c0 (new_level + 1) /\
             (forall idx : Z, 0 <= idx < c'.(kc_trail_sz) ->
                z_nth c'.(l_trail) idx 0 = z_nth c0.(l_trail) idx 0 /\
                vreason_of_core c' (SatModel.lit_var (z_nth c0.(l_trail) idx 0)) =
                vreason_of_core c0 (SatModel.lit_var (z_nth c0.(l_trail) idx 0)) /\
                control_of_core c' (vlevel_of_core c0 (SatModel.lit_var (z_nth c0.(l_trail) idx 0))) =
                control_of_core c0 (vlevel_of_core c0 (SatModel.lit_var (z_nth c0.(l_trail) idx 0)))) /\
             (forall l : Z, CdclModel.valid_lit_n c0.(kc_max_var) l ->
                assign_of_core c0 l <> 0 ->
                vtrail_of_core c0 (SatModel.lit_var l) < c'.(kc_trail_sz) ->
                assign_of_core c' l = assign_of_core c0 l /\
                vtrail_of_core c' (SatModel.lit_var l) = vtrail_of_core c0 (SatModel.lit_var l))) |] -*
       this |-> structR kernel_cls qs$m -*
       coreR this 1 c' -*
       nl_p |-> primR Tint qnl$m (Vint new_level) -*
       rp |-> primR Tvoid 1$m Vvoid -*
       Q rp)
    |-- wp_method tu m_backtrack [this; nl_p] Q.
  Proof.
    intros Hwf Hnl.
    pose proof (cwf_vars_bnd _ _ Hwf) as HN.
    pose proof (cwf_lvl_bnd _ _ Hwf) as Hlvl.
    pose proof (cwf_tsz_bnd _ _ Hwf) as Htsz.
    pose proof (cwf_prop_bnd _ _ Hwf) as Hprop.
    apply (wp_method_block1 tu kernel_cls QM Tvoid "new_level"%pstring (AKInt new_level) _ this nl_p);
      [reflexivity|].
    unfold coreR, int_arrR.
    iIntros "(_ & Hst & (Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl) & Hnl & HQ)".
    (* `if (new_level >= level) { return; }` *)
    iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (new_level >= c0.(kc_level)))
              (nl_p |-> primR Tint qnl$m (Vint new_level) **
               this ,, _field (Field kernel_cls (field_name.Id "level")) |-> primR Tint 1$m (Vint c0.(kc_level)) **
               this |-> structR kernel_cls qs$m)) with "Hnl Hl Hst";
      [intros ?; apply wp_cmp_local_field;
         [reflexivity | reflexivity |
          unfold int_bound, MAX_KERNEL_VARS in *; lia |
          unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity] |].
    iSplit; iIntros (Hnl_cond) "(Hnl & Hl & Hst)".
    - apply bool_decide_eq_true_1 in Hnl_cond.
      assert (Heq_nl : new_level = c0.(kc_level)) by lia.
      iApply wp_block_return_void; [reflexivity|].
      iApply Kseq_elim_ret_void. iApply Kmeth_void_ret_direct. iIntros (rp) "Hrp".
      unfold coreR, int_arrR.
      iApply ("HQ" $! rp c0 with "[%] Hst [$Hm $Hu $Hl $Hts $Hp $He $Hpv $Hpl $Hpt $Hpr $Hpp $Hpe $Hptr $Hpc $Hvals $Hvlevel $Hvtrail $Hvreason $Hvphase $Hvelim $Htrail $Hctrl] Hnl Hrp").
      refine (conj Hwf (conj eq_refl (conj eq_refl (conj (eq_sym Heq_nl) (conj eq_refl
        (conj (fun _ => eq_refl) (conj (fun _ => eq_refl) (conj eq_refl (conj (fun _ _ => eq_refl) _)))))))));
        intros Hbad; lia.
    - apply bool_decide_eq_false_1 in Hnl_cond.
      assert (Hnl_lt : 0 <= new_level < c0.(kc_level)) by lia.
      destruct (cwf_control_levels _ _ Hwf (new_level + 1) ltac:(lia)) as [Ht_bnd _].
      set (ctrl_idx := new_level + 1) in *.
      set (target_sz := control_of_core c0 ctrl_idx) in *.
      pose proof (cwf_len_control _ _ Hwf) as Hlen_ctrl.
      assert (Hlook_ctrl : c0.(l_control) !! Z.to_nat ctrl_idx = Some target_sz)
        by (unfold target_sz, control_of_core; apply lookup_lt_z_nth; unfold ctrl_idx in *; lia).
      iStep (wp_decl_int_op_var_const tu _ "ctrl_idx"%pstring "new_level"%pstring Badd _ _
                nl_p qnl new_level 1 ctrl_idx) with "Hnl";
        [discriminate | reflexivity |
         unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
         unfold ctrl_idx, int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
      iIntros (ci_p) "Hnl Hci".
      iStep (wp_decl_int_arr tu _ "target_sz"%pstring kernel_cls "control_buf"%pstring "ctrl_idx"%pstring false) with "Hpc Hctrl Hci Hst";
        [discriminate | reflexivity | reflexivity | unfold ctrl_idx in *; lia | exact Hlook_ctrl |].
      iIntros (tsz_p) "Hpc Hctrl Hci Hst Htsz".
      set (I_pop := fun (rem : nat) =>
        (Exists c_cur : CoreData,
           [| PartialPopInv num_clauses target_sz c0 c_cur /\
              c_cur.(kc_trail_sz) = target_sz + Z.of_nat rem |] **
           tsz_p |-> primR Tint 1$m (Vint target_sz) **
           ci_p  |-> primR Tint 1$m (Vint ctrl_idx) **
           nl_p  |-> primR Tint qnl$m (Vint new_level) **
           this  |-> structR kernel_cls qs$m **
           coreR this 1 c_cur **
           (Forall (rp : ptr) (c' : CoreData),
              [| CoreWF num_clauses c' /\
                 c'.(kc_max_var) = c0.(kc_max_var) /\
                 c'.(kc_unsat) = c0.(kc_unsat) /\
                 c'.(kc_level) = new_level /\
                 c'.(kc_eliminated_vars) = c0.(kc_eliminated_vars) /\
                 (forall v : Z, elim_of_core c' v = elim_of_core c0 v) /\
                 (forall v : Z, vlevel_of_core c' v = vlevel_of_core c0 v) /\
                 level0_trail_lits c' = level0_trail_lits c0 /\
                 (forall d : nat, (d <= Z.to_nat new_level)%nat ->
                    level_counts_of c' d = level_counts_of c0 d) /\
                 (new_level < c0.(kc_level) ->
                    c'.(kc_trail_sz) = control_of_core c0 (new_level + 1) /\
                    (forall idx : Z, 0 <= idx < c'.(kc_trail_sz) ->
                       z_nth c'.(l_trail) idx 0 = z_nth c0.(l_trail) idx 0 /\
                       vreason_of_core c' (SatModel.lit_var (z_nth c0.(l_trail) idx 0)) =
                       vreason_of_core c0 (SatModel.lit_var (z_nth c0.(l_trail) idx 0)) /\
                       control_of_core c' (vlevel_of_core c0 (SatModel.lit_var (z_nth c0.(l_trail) idx 0))) =
                       control_of_core c0 (vlevel_of_core c0 (SatModel.lit_var (z_nth c0.(l_trail) idx 0)))) /\
                    (forall l : Z, CdclModel.valid_lit_n c0.(kc_max_var) l ->
                       assign_of_core c0 l <> 0 ->
                       vtrail_of_core c0 (SatModel.lit_var l) < c'.(kc_trail_sz) ->
                       assign_of_core c' l = assign_of_core c0 l /\
                       vtrail_of_core c' (SatModel.lit_var l) = vtrail_of_core c0 (SatModel.lit_var l))) |] -*
              this |-> structR kernel_cls qs$m -*
              coreR this 1 c' -*
              nl_p |-> primR Tint qnl$m (Vint new_level) -*
              rp |-> primR Tvoid 1$m Vvoid -* Q rp))%I).
      iApply (wp_block_while_fuel tu _ _ _ _ _ I_pop
                (Z.to_nat (c0.(kc_trail_sz) - target_sz))
                with "[Htsz Hci Hnl Hst Hm Hu Hl Hts Hp He Hpv Hpl Hpt Hpr Hpp Hpe Hptr Hpc Hvals Hvlevel Hvtrail Hvreason Hvphase Hvelim Htrail Hctrl HQ]").
      + (* Base `c1.(kc_trail_sz) = target_sz`: *)
        unfold I_pop.
        iDestruct 1 as (c1 [Hppi Htsz1]) "(Htsz & Hci & Hnl & Hst & Hcore & HQ)".
        assert (Htsz_eq : c1.(kc_trail_sz) = target_sz) by lia.
        unfold coreR.
        iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hp & Hc_rest)".
        rewrite Htsz_eq.
        iStep (wp_cmp_field_local tu _ Bgt kernel_cls "trail_sz"%pstring "target_sz"%pstring
                  this tsz_p 1 1 qs target_sz target_sz false) with "Hts Hst Htsz";
          [reflexivity | reflexivity |
           unfold int_bound, MAX_KERNEL_VARS in *; lia |
           unfold int_bound, MAX_KERNEL_VARS in *; lia |
           unfold cmp_op_bool; rewrite bool_decide_eq_false_2; [reflexivity | lia] |].
        iIntros (ft_tc Hft_tc) "(Hts & Hst & Htsz)". iSplitR; [done|].
        pose proof (ppi_prop _ _ _ _ Hppi) as Hp_eq.
        set (p_fin := Z.min c1.(kc_propagated) c1.(kc_trail_sz)).
        set (c_fin :=
          {| kc_max_var         := c1.(kc_max_var);
             kc_unsat           := c1.(kc_unsat);
             kc_level           := new_level;
             kc_trail_sz        := c1.(kc_trail_sz);
             kc_propagated      := p_fin;
             kc_eliminated_vars := c1.(kc_eliminated_vars);
             p_vals    := c1.(p_vals);    l_vals    := c1.(l_vals);
             p_vlevel  := c1.(p_vlevel);  l_vlevel  := c1.(l_vlevel);
             p_vtrail  := c1.(p_vtrail);  l_vtrail  := c1.(l_vtrail);
             p_vreason := c1.(p_vreason); l_vreason := c1.(l_vreason);
             p_vphase  := c1.(p_vphase);  l_vphase  := c1.(l_vphase);
             p_velim   := c1.(p_velim);   l_velim   := c1.(l_velim);
             p_trail   := c1.(p_trail);   l_trail   := c1.(l_trail);
             p_control := c1.(p_control); l_control := c1.(l_control) |}).
        assert (Hcfin_post :
          CoreWF num_clauses c_fin /\
          c_fin.(kc_max_var) = c0.(kc_max_var) /\
          c_fin.(kc_unsat) = c0.(kc_unsat) /\
          c_fin.(kc_level) = new_level /\
          c_fin.(kc_eliminated_vars) = c0.(kc_eliminated_vars) /\
          (forall v : Z, elim_of_core c_fin v = elim_of_core c0 v) /\
          (forall v : Z, vlevel_of_core c_fin v = vlevel_of_core c0 v) /\
          level0_trail_lits c_fin = level0_trail_lits c0 /\
          (forall d : nat, (d <= Z.to_nat new_level)%nat ->
             level_counts_of c_fin d = level_counts_of c0 d) /\
          (new_level < c0.(kc_level) ->
             c_fin.(kc_trail_sz) = control_of_core c0 (new_level + 1) /\
             (forall idx : Z, 0 <= idx < c_fin.(kc_trail_sz) ->
                z_nth c_fin.(l_trail) idx 0 = z_nth c0.(l_trail) idx 0 /\
                vreason_of_core c_fin (SatModel.lit_var (z_nth c0.(l_trail) idx 0)) =
                vreason_of_core c0 (SatModel.lit_var (z_nth c0.(l_trail) idx 0)) /\
                control_of_core c_fin (vlevel_of_core c0 (SatModel.lit_var (z_nth c0.(l_trail) idx 0))) =
                control_of_core c0 (vlevel_of_core c0 (SatModel.lit_var (z_nth c0.(l_trail) idx 0)))) /\
             (forall l : Z, CdclModel.valid_lit_n c0.(kc_max_var) l ->
                assign_of_core c0 l <> 0 ->
                vtrail_of_core c0 (SatModel.lit_var l) < c_fin.(kc_trail_sz) ->
                assign_of_core c_fin l = assign_of_core c0 l /\
                vtrail_of_core c_fin (SatModel.lit_var l) = vtrail_of_core c0 (SatModel.lit_var l)))).
        { destruct (partial_pop_finish_wf num_clauses new_level c0 c1 Hwf Hnl_lt Hppi Htsz_eq)
            as [Hcfin_wf [Hlvl0_eq Hcnt_eq]].
          pose proof (ppi_vars _ _ _ _ Hppi) as Hv_eq.
          destruct (ppi_arrs _ _ _ _ Hppi) as (Ha_vl & Ha_vt & Ha_vp & Ha_ve & Ha_tr & Ha_ct).
          assert (Hel_eq : forall v, elim_of_core c_fin v = elim_of_core c0 v)
            by (intros v; unfold elim_of_core; simpl; rewrite Hv_eq Ha_ve; reflexivity).
          assert (Hvl_eq : forall v, vlevel_of_core c_fin v = vlevel_of_core c0 v)
            by (intros v; unfold vlevel_of_core; simpl; rewrite Hv_eq Ha_vl; reflexivity).
          refine (conj Hcfin_wf (conj Hv_eq (conj (ppi_unsat _ _ _ _ Hppi)
            (conj eq_refl (conj (ppi_elim _ _ _ _ Hppi)
            (conj Hel_eq (conj Hvl_eq (conj Hlvl0_eq (conj Hcnt_eq _))))))))).
          intros _. split; [exact Htsz_eq|]. split.
          - intros idx Hidx. simpl in Hidx.
            destruct (cwf_trail_entries num_clauses c0 Hwf idx ltac:(lia))
              as [li [Hli [Hvli [_ [Hali [Hvti _]]]]]].
            assert (Hli_eq : z_nth c0.(l_trail) idx 0 = li) by (apply z_nth_lookup; [lia | exact Hli]).
            pose proof (CdclModel.valid_lit_n_var _ _ Hvli) as Hvar_li.
            assert (Hva_nz : assign_of_core c0 (SatModel.lit_var li) <> 0).
            { destruct (cwf_vals_sym _ _ Hwf li Hvli) as [_ Hsy].
              unfold SatModel.lit_var; destruct Hvli as [Hnz _].
              destruct (Z_lt_ge_dec 0 li);
                [replace (Z.abs li) with li by lia; lia | replace (Z.abs li) with (-li) by lia; lia]. }
            split; [simpl; rewrite Ha_tr; reflexivity|]. split.
            + rewrite Hli_eq. unfold vreason_of_core at 1; simpl.
              change (z_nth (l_vreason c1) (SatModel.lit_var li) (-1))
                with (vreason_of_core c1 (SatModel.lit_var li)).
              rewrite (ppi_reas _ _ _ _ Hppi _ Hvar_li).
              destruct (Z.eqb_spec (assign_of_core c0 (SatModel.lit_var li)) 0); [congruence|].
              rewrite Hvti Htsz_eq. replace (idx <? target_sz) with true by lia. reflexivity.
            + unfold control_of_core; simpl; rewrite Ha_ct; reflexivity.
          - intros l Hvl_l Ha_nz Hvt_lt.
            change (assign_of_core c_fin l) with (assign_of_core c1 l).
            rewrite (ppi_vals _ _ _ _ Hppi l Hvl_l).
            destruct (Z.eqb_spec (assign_of_core c0 l) 0); [congruence|].
            replace (vtrail_of_core c0 (SatModel.lit_var l) <? kc_trail_sz c1)
              with true by (simpl in Hvt_lt; lia).
            split; [reflexivity | unfold vtrail_of_core; simpl; rewrite Ha_vt; reflexivity]. }
        iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (c1.(kc_propagated) > target_sz))
                  (this ,, _field (Field kernel_cls (field_name.Id "propagated")) |-> primR Tint 1$m (Vint c1.(kc_propagated)) **
                   this |-> structR kernel_cls qs$m **
                   this ,, _field (Field kernel_cls (field_name.Id "trail_sz")) |-> primR Tint 1$m (Vint target_sz))) with "Hp Hst Hts";
          [intros ?; apply wp_cmp_fields;
             [reflexivity |
              unfold int_bound, MAX_KERNEL_VARS in *; lia |
              unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity] |].
        iSplit; iIntros (Hp_cond) "(Hp & Hst & Hts)".
        * apply bool_decide_eq_true_1 in Hp_cond.
          assert (Hpfin : p_fin = target_sz) by (unfold p_fin; lia).
          iStep (wp_stmt_set_field_same tu _ kernel_cls "propagated"%pstring "trail_sz"%pstring [] _
                    this qs 1 c1.(kc_propagated) target_sz) with "Hp Hst Hts";
            [exact cadical_tu_cpp17 | reflexivity |].
          iIntros "Hp Hst Hts".
          iEval (rewrite -Hpfin) in "Hp". iEval (rewrite -Htsz_eq) in "Hts".
          iApply wp_block_nil. iApply Kseq_elim_normal.
          iStep (wp_stmt_set_field_var tu _ kernel_cls "level"%pstring "new_level"%pstring [] _
                    this nl_p qs qnl c1.(kc_level) new_level) with "Hl Hst Hnl";
            [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
          iIntros "Hl Hst Hnl". iApply wp_block_nil.
          iApply (Kdel_int_elim tsz_p target_sz); [done|]. iFrame "Htsz".
          iApply (Kdel_int_elim ci_p ctrl_idx); [done|]. iFrame "Hci".
          iApply Kmeth_void_direct. iIntros (rp) "Hrp".
          unfold coreR, c_fin.
          iApply ("HQ" $! rp c_fin with "[%] Hst [$Hm $Hu $Hl $Hts $Hp $Hc_rest] Hnl Hrp"); exact Hcfin_post.
        * apply bool_decide_eq_false_1 in Hp_cond.
          assert (Hpfin : p_fin = c1.(kc_propagated)) by (unfold p_fin; lia).
          iEval (rewrite -Hpfin) in "Hp". iEval (rewrite -Htsz_eq) in "Hts".
          iStep (wp_stmt_set_field_var tu _ kernel_cls "level"%pstring "new_level"%pstring [] _
                    this nl_p qs qnl c1.(kc_level) new_level) with "Hl Hst Hnl";
            [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
          iIntros "Hl Hst Hnl". iApply wp_block_nil.
          iApply (Kdel_int_elim tsz_p target_sz); [done|]. iFrame "Htsz".
          iApply (Kdel_int_elim ci_p ctrl_idx); [done|]. iFrame "Hci".
          iApply Kmeth_void_direct. iIntros (rp) "Hrp".
          unfold coreR, c_fin.
          iApply ("HQ" $! rp c_fin with "[%] Hst [$Hm $Hu $Hl $Hts $Hp $Hc_rest] Hnl Hrp"); exact Hcfin_post.
      + (* Step `target_sz < c_cur.(kc_trail_sz)`: *)
        intros rem'. unfold I_pop.
        iDestruct 1 as (c_cur [Hppi Htsz_cur]) "(Htsz & Hci & Hnl & Hst & Hcore & HQ)".
        assert (Hgt : target_sz < c_cur.(kc_trail_sz)) by lia.
        pose proof (ppi_tsz _ _ _ _ Hppi) as Htsz_b.
        pose proof (partial_pop_step num_clauses target_sz c0 c_cur Hwf ltac:(lia) Hppi Hgt) as Hppi_next.
        set (next_sz := c_cur.(kc_trail_sz) - 1) in *.
        set (lit := z_nth c_cur.(l_trail) next_sz 0) in *.
        destruct (ppi_arrs _ _ _ _ Hppi) as (_ & _ & _ & _ & Htr_eq & _).
        pose proof (cwf_len_trail _ _ Hwf) as Hlen_tr0.
        assert (Hlook_lit : c_cur.(l_trail) !! Z.to_nat next_sz = Some lit)
          by (unfold lit; apply lookup_lt_z_nth; rewrite Htr_eq; unfold next_sz; lia).
        destruct (cwf_trail_entries num_clauses c0 Hwf next_sz ltac:(unfold next_sz; lia))
          as [li [Hli [Hvli _]]].
        assert (Hlit_eq : lit = li)
          by (unfold lit; rewrite Htr_eq; apply z_nth_lookup; [unfold next_sz; lia | exact Hli]).
        subst li.
        unfold coreR, int_arrR.
        iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
        iStep (wp_cmp_field_local tu _ Bgt kernel_cls "trail_sz"%pstring "target_sz"%pstring
                  this tsz_p 1 1 qs c_cur.(kc_trail_sz) target_sz true) with "Hts Hst Htsz";
          [reflexivity | reflexivity |
           unfold int_bound, MAX_KERNEL_VARS in *; lia |
           unfold int_bound, MAX_KERNEL_VARS in *; lia |
           unfold cmp_op_bool; rewrite bool_decide_eq_true_2; [reflexivity | lia] |].
        iIntros (ft_tc Hft_tc) "(Hts & Hst & Htsz)". iExists true. iSplitR; [done|].
        iStep (wp_decl_int_op_field_const tu _ "next_sz"%pstring kernel_cls "trail_sz"%pstring Bsub _ _
                  this 1 qs c_cur.(kc_trail_sz) 1 next_sz) with "Hts Hst";
          [reflexivity |
           unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
           unfold next_sz, int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
        iIntros (nsz_p) "Hts Hst Hnsz".
        iStep (wp_stmt_set_field_var tu _ kernel_cls "trail_sz"%pstring "next_sz"%pstring _ _
                  this nsz_p qs 1 c_cur.(kc_trail_sz) next_sz) with "Hts Hst Hnsz";
          [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
        iIntros "Hts Hst Hnsz".
        iStep (wp_decl_int_arr tu _ "lit"%pstring kernel_cls "trail_buf"%pstring "next_sz"%pstring false) with "Hptr Htrail Hnsz Hst";
          [discriminate | reflexivity | reflexivity | unfold next_sz; lia | exact Hlook_lit |].
        iIntros (lit_p) "Hptr Htrail Hnsz Hst Hlit".
        (* `unassign_lit(lit);` *)
        iStep (wp_block_expr_m tu _ _ [] _ Vvoid
                  (this |-> structR kernel_cls qs$m **
                   this ,, _field (Field kernel_cls (field_name.Id "vals_buf"))   |-> primR (Tptr Tint) 1$m (Vptr c_cur.(p_vals)) **
                   this ,, _field (Field kernel_cls (field_name.Id "var_reason")) |-> primR (Tptr Tint) 1$m (Vptr c_cur.(p_vreason)) **
                   c_cur.(p_vals)    |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) c_cur.(l_vals) **
                   c_cur.(p_vreason) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) c_cur.(l_vreason) **
                   lit_p |-> primR Tint 1$m (Vint lit))
                  (this |-> structR kernel_cls qs$m **
                   this ,, _field (Field kernel_cls (field_name.Id "vals_buf"))   |-> primR (Tptr Tint) 1$m (Vptr c_cur.(p_vals)) **
                   this ,, _field (Field kernel_cls (field_name.Id "var_reason")) |-> primR (Tptr Tint) 1$m (Vptr c_cur.(p_vreason)) **
                   c_cur.(p_vals)    |-> arrayR Tint (fun z => primR Tint 1$m (Vint z))
                     (<[Z.to_nat (CdclModel.model_lit_index (-lit)) := 0]>
                       (<[Z.to_nat (CdclModel.model_lit_index lit) := 0]> c_cur.(l_vals))) **
                   c_cur.(p_vreason) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z))
                     (<[Z.to_nat (Z.abs lit) := -1]> c_cur.(l_vreason)) **
                   lit_p |-> primR Tint 1$m (Vint lit))) with "Hst Hpv Hpr Hvals Hvreason Hlit";
          [reflexivity | reflexivity | |].
        * intros Ke. iIntros "[(Hst & Hpv & Hpr & Hvals & Hvreason & Hlit) HKe]".
          iApply wp_operand_models; iIntros "Hmod".
          iApply (wp_op_mcall1_ft tu _ kernel_cls fn_unassign_lit m_unassign_lit
                    (AKInt lit) RKVoid _ this qs
                    (lit_p |-> primR Tint 1$m (Vint lit) **
                     this ,, _field (Field kernel_cls (field_name.Id "vals_buf"))   |-> primR (Tptr Tint) 1$m (Vptr c_cur.(p_vals)) **
                     this ,, _field (Field kernel_cls (field_name.Id "var_reason")) |-> primR (Tptr Tint) 1$m (Vptr c_cur.(p_vreason)) **
                     c_cur.(p_vals)    |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) c_cur.(l_vals) **
                     c_cur.(p_vreason) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z)) c_cur.(l_vreason))
                    (this |-> structR kernel_cls qs$m **
                     this ,, _field (Field kernel_cls (field_name.Id "vals_buf"))   |-> primR (Tptr Tint) 1$m (Vptr c_cur.(p_vals)) **
                     this ,, _field (Field kernel_cls (field_name.Id "var_reason")) |-> primR (Tptr Tint) 1$m (Vptr c_cur.(p_vreason)) **
                     c_cur.(p_vals)    |-> arrayR Tint (fun z => primR Tint 1$m (Vint z))
                       (<[Z.to_nat (CdclModel.model_lit_index (-lit)) := 0]>
                         (<[Z.to_nat (CdclModel.model_lit_index lit) := 0]> c_cur.(l_vals))) **
                     c_cur.(p_vreason) |-> arrayR Tint (fun z => primR Tint 1$m (Vint z))
                       (<[Z.to_nat (Z.abs lit) := -1]> c_cur.(l_vreason)) **
                     lit_p |-> primR Tint 1$m (Vint lit))
                    with "[$Hmod $Hst $Hlit $Hpv $Hpr $Hvals $Hvreason HKe]");
            [exact cadical_tu_cpp17 | reflexivity | exact m_unassign_lit_in_tu | reflexivity | done | reflexivity |
             intros K1; apply (wp_op_local_int_ft _ _ "lit"%pstring lit_p 1 lit _); reflexivity | |
             iIntros (ftu Hftu) "HQpost"; iApply ("HKe" with "[%] HQpost"); exact Hftu].
          intros p1 Qm. iIntros "(Hst & Hp1 & (Hlit & Hpv & Hpr & Hvals & Hvreason) & HQm)".
          iApply (wp_m_unassign_lit this p1 c_cur.(p_vals) c_cur.(p_vreason) qs 1 1 1 c0.(kc_max_var) lit c_cur.(l_vals) c_cur.(l_vreason)
                    with "[$Hst $Hpv $Hpr $Hvals $Hvreason $Hp1 Hlit HQm]");
            [exact HN | exact (ppi_len_v _ _ _ _ Hppi) | exact (ppi_len_r _ _ _ _ Hppi) | exact Hvli |].
          iIntros (rp) "Hst Hpv Hpr Hvals Hvreason Hp1 Hrp".
          iApply ("HQm" with "Hp1 [$Hst $Hpv $Hpr $Hvals $Hvreason $Hlit] Hrp").
        * iIntros "(Hst & Hpv & Hpr & Hvals & Hvreason & Hlit)".
          iApply wp_block_nil.
          iApply (Kdel_int_elim lit_p lit); [done|]. iFrame "Hlit".
          iApply (Kdel_int_elim nsz_p next_sz); [done|]. iFrame "Hnsz".
          iApply Kloop_elim_normal. iNext.
          unfold I_pop, coreR, int_arrR.
          iExists (core_unassign_step c_cur next_sz lit).
          iFrame. iPureIntro.
          split; [exact Hppi_next | simpl; unfold next_sz; lia].
      + (* Establish `I_pop`: *)
        unfold I_pop, coreR, int_arrR.
        iExists c0. iFrame. iPureIntro.
        split; [apply partial_pop_init; [exact Hwf | lia] | lia].
  Qed.

End TrailMethodProofs.

Lemma DbWF_ext_elim (N : Z) (f1 f2 : SatModel.var -> bool) (db : DbData) :
  (forall v : Z, f1 v = f2 v) ->
  DbWF N f1 db ->
  DbWF N f2 db.
Proof.
  intros Heq Hdb.
  constructor; try exact (dbwf_cnt_bnd _ _ _ Hdb);
    try exact (dbwf_ccap_bnd _ _ _ Hdb);
    try exact (dbwf_lcnt_bnd _ _ _ Hdb);
    try exact (dbwf_lcap_bnd _ _ _ Hdb);
    try exact (dbwf_len_off _ _ _ Hdb);
    try exact (dbwf_len_len _ _ _ Hdb);
    try exact (dbwf_len_red _ _ _ Hdb);
    try exact (dbwf_len_garb _ _ _ Hdb);
    try exact (dbwf_len_glue _ _ _ Hdb);
    try exact (dbwf_len_pos _ _ _ Hdb);
    try exact (dbwf_len_rem _ _ _ Hdb);
    try exact (dbwf_len_lits _ _ _ Hdb);
    try exact (dbwf_ib_off _ _ _ Hdb);
    try exact (dbwf_ib_len _ _ _ Hdb);
    try exact (dbwf_ib_red _ _ _ Hdb);
    try exact (dbwf_ib_garb _ _ _ Hdb);
    try exact (dbwf_ib_glue _ _ _ Hdb);
    try exact (dbwf_ib_pos _ _ _ Hdb);
    try exact (dbwf_ib_rem _ _ _ Hdb);
    try exact (dbwf_ib_lits _ _ _ Hdb);
    try exact (dbwf_disjoint _ _ _ Hdb).
  intros cid Hcid Hg.
  destruct (dbwf_active _ _ _ Hdb cid Hcid Hg) as [Ho [Hl [Hnl Hall]]].
  refine (conj Ho (conj Hl (conj Hnl _))).
  eapply List.Forall_impl; [|exact Hall].
  intros l [Hvl Hel]; simpl in *; rewrite -Heq; auto.
Qed.
