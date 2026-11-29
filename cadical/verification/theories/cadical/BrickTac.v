(*
 * Layer 3 Foundation: Reusable BRiCk C++17 Proof Combinators (`BrickTac.v`)
 *
 * Provides zero-Admitted, composable separation-logic combinators for:
 *   1. Signed 32-bit `int` bounds (`int_bound`) and arithmetic/comparison
 *      evaluation (`+`, `-`, `*`, `/`, unary `-`, `!`, `==`, `!=`, `<`, `<=`, `>`, `>=`).
 *   2. Flat `int *` heap array read/write (`arrayR_read_int`, `arrayR_write_int`,
 *      `wp_op_arr_local_int`, `wp_stmt_write_arr_int`) via `arrayR_cell`.
 *   3. Direct translation-unit method linking (`denoteModule` + `method_at_ok`
 *      from `skylabs.lang.cpp.compile`) for 0-, 1-, 2-, and 3-argument member
 *      calls returning `void`, `int`, or `bool` — eliminating ALL assumed
 *      `*_spec` hypotheses!
 *   4. Block statement stepping (`Sdecl`, `Sexpr (Eassign ...)`, `Sif`, `Sreturn`)
 *      with automatic scope-exit local cleanup (`Kfree` / `FreeTemps.delete`).
 *   5. Total-correctness loop termination (`wp_while_fuel`, `wp_for_fuel`)
 *      proved by structural `nat` induction on `wp_while_unroll`/`wp_for_unroll`
 *      with ZERO `iLöb`!
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.notations.
Require Import skylabs.lang.cpp.compile.
From CaDiCaLVerif.cadical Require Import VarWatchProof.

Open Scope Z_scope.

Section BrickCombinators.
  Context `{Σ : cpp_logic} {σ : genv}.

  #[local] Abbreviation _field := (@o_field σ).

  (* ======================================================================== *)
  (** ** 1. Signed 32-Bit `int` Bounds & Arithmetic Helpers                   *)
  (* ======================================================================== *)

  Definition int_bound (z : Z) : Prop :=
    -2147483648 <= z <= 2147483647.

  Lemma int_bound_has_type (z : Z) :
    int_bound z <-> has_type_prop (Vint z) Tint.
  Proof.
    unfold int_bound.
    rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=.
    lia.
  Qed.

  Lemma int_bound_0  : int_bound 0.    Proof. unfold int_bound; lia. Qed.
  Lemma int_bound_1  : int_bound 1.    Proof. unfold int_bound; lia. Qed.
  Lemma int_bound_2  : int_bound 2.    Proof. unfold int_bound; lia. Qed.
  Lemma int_bound_m1 : int_bound (-1). Proof. unfold int_bound; lia. Qed.
  Lemma int_bound_m2 : int_bound (-2). Proof. unfold int_bound; lia. Qed.

  (* ======================================================================== *)
  (** ** 2. Block Modality & Primitive Destruction (`FreeTemps.delete`)       *)
  (* ======================================================================== *)

  Lemma wp_block_fupd_mono (tu : translation_unit) (ρ : region)
      (ss : list Stmt) (K : Kpred) :
    wp_block tu ρ ss K |-- wp_block tu ρ ss (|={top}=> K).
  Proof.
    iIntros "H".
    iApply (wp_block_frame with "[] H").
    setoid_rewrite monPred_at_fupd.
    iIntros (rt) "Hk !>". iExact "Hk".
  Qed.

  Lemma primR_destroy_val_int (tu : translation_unit) (p : ptr) (z : Z) (Q : epred) :
    p |-> primR Tint 1$m (Vint z) ** Q |-- destroy_val tu Tint p Q.
  Proof.
    rewrite destroy_val_unfold /=.
    iIntros "[Hp HQ]".
    iApply anyR_wp_destroy_prim_val; [done|].
    iFrame "HQ". iEval (rewrite primR_anyR) in "Hp". iExact "Hp".
  Qed.

  Lemma primR_destroy_val_bool (tu : translation_unit) (p : ptr) (b : bool) (Q : epred) :
    p |-> primR Tbool 1$m (Vbool b) ** Q |-- destroy_val tu Tbool p Q.
  Proof.
    rewrite destroy_val_unfold /=.
    iIntros "[Hp HQ]".
    iApply anyR_wp_destroy_prim_val; [done|].
    iFrame "HQ". iEval (rewrite primR_anyR) in "Hp". iExact "Hp".
  Qed.

  (** Normalizes `Kpred` to exclude `ReturnNRVO` (since none of our methods use
      `Sreturn_nrvo`), making `Kfree (FreeTemps.delete (Some x) ty addr) K rt`
      uniformly destroy `addr` on EVERY control-flow exit (`Normal`, `Break`,
      `Continue`, `ReturnVoid`, `ReturnVal`)! *)
  Definition not_nrvo (rt : ReturnType) : Prop :=
    match rt with
    | ReturnNRVO _ _ => False
    | _ => True
    end.

  Lemma Kfree_delete_int (tu : translation_unit) (x : ident) (addr : ptr)
      (z : Z) (K : Kpred) (rt : ReturnType) :
    not_nrvo rt ->
    addr |-> primR Tint 1$m (Vint z) ** K rt |--
    Kfree tu (FreeTemps.delete (Some x) Tint addr) K rt.
  Proof.
    intros Hno.
    destruct rt; try contradiction; simpl;
      rewrite -interp_intro_delete; apply primR_destroy_val_int.
  Qed.

  Lemma Kfree_delete_bool (tu : translation_unit) (x : ident) (addr : ptr)
      (b : bool) (K : Kpred) (rt : ReturnType) :
    not_nrvo rt ->
    addr |-> primR Tbool 1$m (Vbool b) ** K rt |--
    Kfree tu (FreeTemps.delete (Some x) Tbool addr) K rt.
  Proof.
    intros Hno.
    destruct rt; try contradiction; simpl;
      rewrite -interp_intro_delete; apply primR_destroy_val_bool.
  Qed.

  (* ======================================================================== *)
  (** ** 3. Flat `int *` Array Access (`arrayR_cell`)                         *)
  (* ======================================================================== *)

  Lemma arrayR_read_int (arr_p : ptr) (q : Qp) (xs : list Z) (idx z : Z) :
    0 <= idx ->
    xs !! Z.to_nat idx = Some z ->
    arr_p |-> arrayR Tint (fun x => primR Tint q$m (Vint x)) xs |--
    arr_p .[ Tint ! idx ] |-> primR Tint q$m (Vint z) **
    (arr_p .[ Tint ! idx ] |-> primR Tint q$m (Vint z) -*
     arr_p |-> arrayR Tint (fun x => primR Tint q$m (Vint x)) xs).
  Proof.
    intros Hge Hlook.
    assert (HiZ : idx = Z.of_nat (Z.to_nat idx)) by lia.
    rewrite (arrayR_cell (fun x => primR Tint q$m (Vint x)) Tint xs (Z.to_nat idx) z idx HiZ Hlook).
    rewrite !_at_sep !_at_offsetR.
    iIntros "(Hpre & Htp & Hcell & Hsuf)".
    iFrame "Hcell".
    iIntros "Hcell".
    iFrame.
  Qed.

  Local Lemma drop_S_insert {A : Type} (xs : list A) (i : nat) (x : A) :
    drop (S i) (<[i := x]> xs) = drop (S i) xs.
  Proof.
    revert i. induction xs as [|a xs IH]; intros [|i]; simpl; auto.
  Qed.

  Local Lemma take_eq_insert {A : Type} (xs : list A) (i : nat) (x : A) :
    take i (<[i := x]> xs) = take i xs.
  Proof.
    revert i. induction xs as [|a xs IH]; intros [|i]; simpl; auto.
    rewrite IH. reflexivity.
  Qed.

  Lemma arrayR_write_int (arr_p : ptr) (xs : list Z) (idx old_z : Z) :
    0 <= idx ->
    xs !! Z.to_nat idx = Some old_z ->
    arr_p |-> arrayR Tint (fun x => primR Tint 1$m (Vint x)) xs |--
    arr_p .[ Tint ! idx ] |-> primR Tint 1$m (Vint old_z) **
    (Forall new_z : Z,
       arr_p .[ Tint ! idx ] |-> primR Tint 1$m (Vint new_z) -*
       arr_p |-> arrayR Tint (fun x => primR Tint 1$m (Vint x))
                   (<[Z.to_nat idx := new_z]> xs)).
  Proof.
    intros Hge Hlook.
    pose proof (lookup_lt_Some _ _ _ Hlook) as Hlt.
    assert (HiZ : idx = Z.of_nat (Z.to_nat idx)) by lia.
    rewrite (arrayR_cell (fun x => primR Tint 1$m (Vint x)) Tint xs (Z.to_nat idx) old_z idx HiZ Hlook).
    rewrite !_at_sep !_at_offsetR.
    iIntros "(Hpre & Htp & Hcell & Hsuf)".
    iFrame "Hcell".
    iIntros (new_z) "Hcell".
    assert (Hlook' : <[Z.to_nat idx := new_z]> xs !! Z.to_nat idx = Some new_z)
      by (apply list_lookup_insert_eq; exact Hlt).
    rewrite (arrayR_cell (fun x => primR Tint 1$m (Vint x)) Tint
               (<[Z.to_nat idx := new_z]> xs) (Z.to_nat idx) new_z idx HiZ Hlook').
    rewrite take_eq_insert drop_S_insert !_at_sep !_at_offsetR.
    iFrame.
  Qed.

  (* ======================================================================== *)
  (** ** 4. Pure & Read-Only Expression Evaluators (`wp_operand`)             *)
  (* ======================================================================== *)

  Lemma wp_op_int (tu : translation_unit) (ρ : region) (z : Z) K :
    int_bound z ->
    K (Vint z) FreeTemps.id |-- wp_operand tu ρ (Eint z Tint) K.
  Proof.
    intros Hb. apply int_bound_has_type in Hb.
    iIntros "HK". iApply wp_operand_int.
    iSplit; [iPureIntro; exact Hb | iExact "HK"].
  Qed.

  Lemma wp_op_bool (tu : translation_unit) (ρ : region) (b : bool) K :
    K (Vbool b) FreeTemps.id |-- wp_operand tu ρ (Ebool b) K.
  Proof.
    iIntros "HK". iApply wp_operand_bool. iExact "HK".
  Qed.

  Lemma wp_op_local_int (tu : translation_unit) (ρ : region)
      (nm : ident) (p : ptr) (q : Qp) (z : Z) K :
    _local ρ nm = p ->
    p |-> primR Tint q$m (Vint z) **
    (p |-> primR Tint q$m (Vint z) -* K (Vint z) FreeTemps.id)
    |-- wp_operand tu ρ (Ecast Cl2r (Evar nm Tint)) K.
  Proof.
    intros Hloc. iIntros "[Hp HK]".
    iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_var.
    rewrite Hloc. cbn [read_decl].
    iDestruct (observe (reference_to Tint p) with "Hp") as "#Href".
    iSplitR; [iExact "Href"|].
    iExists (Vint z). iSplit.
    - iExists (cQp.mk false q). iSplitL "Hp"; [iExact "Hp" | done].
    - iApply ("HK" with "Hp").
  Qed.

  Lemma wp_op_local_bool (tu : translation_unit) (ρ : region)
      (nm : ident) (p : ptr) (q : Qp) (b : bool) K :
    _local ρ nm = p ->
    p |-> primR Tbool q$m (Vbool b) **
    (p |-> primR Tbool q$m (Vbool b) -* K (Vbool b) FreeTemps.id)
    |-- wp_operand tu ρ (Ecast Cl2r (Evar nm Tbool)) K.
  Proof.
    intros Hloc. iIntros "[Hp HK]".
    iApply wp_operand_cast_l2r_prim.
    iApply wp_glval_lval; [reflexivity|].
    iApply wp_lval_var.
    rewrite Hloc. cbn [read_decl].
    iDestruct (observe (reference_to Tbool p) with "Hp") as "#Href".
    iSplitR; [iExact "Href"|].
    iExists (Vbool b). iSplit.
    - iExists (cQp.mk false q). iSplitL "Hp"; [iExact "Hp" | done].
    - iApply ("HK" with "Hp").
  Qed.

  (** Unified `this->` pointer evaluation for both `QM` and `QC` methods. *)
  Lemma wp_this_read_arrow (tu : translation_unit) (ρ : region)
      (cls : globname) (this : ptr) (qs : Qp) (is_const : bool) K :
    _this ρ = this ->
    this |-> structR cls qs$m **
    (this |-> structR cls qs$m -* K this FreeTemps.id)
    |-- read_arrow tu ρ true
          (Ethis (Tptr (if is_const then Tconst (Tnamed cls) else Tnamed cls))) K.
  Proof.
    intros Hthis. iIntros "[Hst HK]".
    iDestruct (observe (this |-> validR) with "Hst") as "#Hv".
    iEval (rewrite _at_validR) in "Hv".
    iDestruct (structR_reference_to with "Hst") as "#Href_st".
    destruct is_const; cbn [read_arrow]; iApply wp_operand_this; rewrite ?Hthis;
      repeat (iSplitR; [first [done | iExact "Hv" | iExact "Href_st"]|]);
      iApply ("HK" with "Hst").
  Qed.

  Lemma wp_op_field_int (tu : translation_unit) (ρ : region)
      (cls : globname) (fnm : PrimString.string) (is_const : bool)
      (this : ptr) (qf qs : Qp) (z : Z) K :
    _this ρ = this ->
    this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint z) **
    this |-> structR cls qs$m **
    (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint qf$m (Vint z) -*
     this |-> structR cls qs$m -* K (Vint z) FreeTemps.id)
    |-- wp_operand tu ρ
          (Ecast Cl2r
            (Emember true
              (Ethis (Tptr (if is_const then Tconst (Tnamed cls) else Tnamed cls)))
              (field_name.Id fnm) false Tint)) K.
  Proof.
    intros Hthis. iIntros "(Hf & Hst & HK)".
    destruct is_const;
      (iApply wp_operand_cast_l2r_prim;
       iApply wp_glval_lval; [reflexivity|];
       iApply wp_lval_member; [reflexivity|]).
    - iApply (wp_this_read_arrow _ _ _ _ _ true with "[$Hst Hf HK]"); [exact Hthis|].
      iIntros "Hst". cbn [read_decl erase_qualifiers].
      iDestruct (observe (reference_to Tint (this ,, _field (Field cls (field_name.Id fnm)))) with "Hf") as "#Href".
      iSplitR; [iExact "Href"|].
      iExists (Vint z). iSplit; [iExists (cQp.mk false qf); iSplitL "Hf"; [iExact "Hf" | done] | iApply ("HK" with "Hf Hst")].
    - iApply (wp_this_read_arrow _ _ _ _ _ false with "[$Hst Hf HK]"); [exact Hthis|].
      iIntros "Hst". cbn [read_decl erase_qualifiers].
      iDestruct (observe (reference_to Tint (this ,, _field (Field cls (field_name.Id fnm)))) with "Hf") as "#Href".
      iSplitR; [iExact "Href"|].
      iExists (Vint z). iSplit; [iExists (cQp.mk false qf); iSplitL "Hf"; [iExact "Hf" | done] | iApply ("HK" with "Hf Hst")].
  Qed.

  Lemma wp_op_field_bool (tu : translation_unit) (ρ : region)
      (cls : globname) (fnm : PrimString.string) (is_const : bool)
      (this : ptr) (qf qs : Qp) (b : bool) K :
    _this ρ = this ->
    this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tbool qf$m (Vbool b) **
    this |-> structR cls qs$m **
    (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tbool qf$m (Vbool b) -*
     this |-> structR cls qs$m -* K (Vbool b) FreeTemps.id)
    |-- wp_operand tu ρ
          (Ecast Cl2r
            (Emember true
              (Ethis (Tptr (if is_const then Tconst (Tnamed cls) else Tnamed cls)))
              (field_name.Id fnm) false Tbool)) K.
  Proof.
    intros Hthis. iIntros "(Hf & Hst & HK)".
    destruct is_const;
      (iApply wp_operand_cast_l2r_prim;
       iApply wp_glval_lval; [reflexivity|];
       iApply wp_lval_member; [reflexivity|]).
    - iApply (wp_this_read_arrow _ _ _ _ _ true with "[$Hst Hf HK]"); [exact Hthis|].
      iIntros "Hst". cbn [read_decl erase_qualifiers].
      iDestruct (observe (reference_to Tbool (this ,, _field (Field cls (field_name.Id fnm)))) with "Hf") as "#Href".
      iSplitR; [iExact "Href"|].
      iExists (Vbool b). iSplit; [iExists (cQp.mk false qf); iSplitL "Hf"; [iExact "Hf" | done] | iApply ("HK" with "Hf Hst")].
    - iApply (wp_this_read_arrow _ _ _ _ _ false with "[$Hst Hf HK]"); [exact Hthis|].
      iIntros "Hst". cbn [read_decl erase_qualifiers].
      iDestruct (observe (reference_to Tbool (this ,, _field (Field cls (field_name.Id fnm)))) with "Hf") as "#Href".
      iSplitR; [iExact "Href"|].
      iExists (Vbool b). iSplit; [iExists (cQp.mk false qf); iSplitL "Hf"; [iExact "Hf" | done] | iApply ("HK" with "Hf Hst")].
  Qed.

  Lemma wp_op_field_ptr (tu : translation_unit) (ρ : region)
      (cls : globname) (fnm : PrimString.string) (is_const : bool)
      (this p : ptr) (qf qs : Qp) K :
    _this ρ = this ->
    this ,, _field (Field cls (field_name.Id fnm)) |-> primR (Tptr Tint) qf$m (Vptr p) **
    this |-> structR cls qs$m **
    (this ,, _field (Field cls (field_name.Id fnm)) |-> primR (Tptr Tint) qf$m (Vptr p) -*
     this |-> structR cls qs$m -* K (Vptr p) FreeTemps.id)
    |-- wp_operand tu ρ
          (Ecast Cl2r
            (Emember true
              (Ethis (Tptr (if is_const then Tconst (Tnamed cls) else Tnamed cls)))
              (field_name.Id fnm) false (Tptr Tint))) K.
  Proof.
    intros Hthis. iIntros "(Hf & Hst & HK)".
    destruct is_const;
      (iApply wp_operand_cast_l2r_prim;
       iApply wp_glval_lval; [reflexivity|];
       iApply wp_lval_member; [reflexivity|]).
    - iApply (wp_this_read_arrow _ _ _ _ _ true with "[$Hst Hf HK]"); [exact Hthis|].
      iIntros "Hst". cbn [read_decl erase_qualifiers].
      iDestruct (observe (reference_to (Tptr Tint) (this ,, _field (Field cls (field_name.Id fnm)))) with "Hf") as "#Href".
      iSplitR; [iExact "Href"|].
      iExists (Vptr p). iSplit; [iExists (cQp.mk false qf); iSplitL "Hf"; [iExact "Hf" | done] | iApply ("HK" with "Hf Hst")].
    - iApply (wp_this_read_arrow _ _ _ _ _ false with "[$Hst Hf HK]"); [exact Hthis|].
      iIntros "Hst". cbn [read_decl erase_qualifiers].
      iDestruct (observe (reference_to (Tptr Tint) (this ,, _field (Field cls (field_name.Id fnm)))) with "Hf") as "#Href".
      iSplitR; [iExact "Href"|].
      iExists (Vptr p). iSplit; [iExists (cQp.mk false qf); iSplitL "Hf"; [iExact "Hf" | done] | iApply ("HK" with "Hf Hst")].
  Qed.

  (** Reading `this->arr_fld[idx_var]` where `idx_var` is a local `int` variable. *)
  Lemma wp_op_arr_local_int (tu : translation_unit) (ρ : region)
      (cls : globname) (arr_nm : PrimString.string) (idx_nm : ident)
      (is_const : bool) (this arr_p idx_p : ptr)
      (qf qa qi qs : Qp) (xs : list Z) (idx z : Z) K :
    _this ρ = this ->
    _local ρ idx_nm = idx_p ->
    0 <= idx ->
    xs !! Z.to_nat idx = Some z ->
    this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
    arr_p |-> arrayR Tint (fun x => primR Tint qa$m (Vint x)) xs **
    idx_p |-> primR Tint qi$m (Vint idx) **
    this |-> structR cls qs$m **
    (this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) -*
     arr_p |-> arrayR Tint (fun x => primR Tint qa$m (Vint x)) xs -*
     idx_p |-> primR Tint qi$m (Vint idx) -*
     this |-> structR cls qs$m -*
     K (Vint z) (FreeTemps.id >*> FreeTemps.id)%free)
    |-- wp_operand tu ρ
          (Ecast Cl2r
            (Esubscript
              (Ecast Cl2r
                (Emember true
                  (Ethis (Tptr (if is_const then Tconst (Tnamed cls) else Tnamed cls)))
                  (field_name.Id arr_nm) false (Tptr Tint)))
              (Ecast Cl2r (Evar idx_nm Tint)) Tint)) K.
  Proof.
    intros Hthis Hloc Hge Hlook.
    iIntros "(Hfp & Harr & Hidx & Hst & HK)".
    iDestruct (arrayR_read_int arr_p qa xs idx z Hge Hlook with "Harr") as "[Hcell Hclose]".
    iDestruct (observe (reference_to Tint (arr_p .[ Tint ! idx ])) with "Hcell") as "#Href_cell".
    destruct is_const.
    - iApply wp_operand_cast_l2r_prim.
      iApply wp_glval_lval; [reflexivity|].
      iApply (wp_lval_subscript _ _ _ true Prvalue _ Tint); [reflexivity|].
      iApply eval2_intro.
      iSplit.
      + unfold wp_ptr, wp_int.
        iApply (wp_op_field_ptr _ _ _ _ true with "[$Hfp $Hst Hcell Hclose Hidx HK]"); [exact Hthis|].
        iIntros "Hfp Hst". iExists arr_p. iSplitR; [done|].
        iApply (wp_op_local_int with "[$Hidx Hfp Hst Hcell Hclose HK]"); [exact Hloc|].
        iIntros "Hidx". iExists idx. iSplitR; [done|].
        cbn [erase_qualifiers]. iSplitR; [iExact "Href_cell"|].
        iExists (Vint z). iSplit; [iExists (cQp.mk false qa); iSplitL "Hcell"; [iExact "Hcell" | done] | iDestruct ("Hclose" with "Hcell") as "Harr"; iApply ("HK" with "Hfp Harr Hidx Hst")].
      + unfold wp_ptr, wp_int.
        iApply (wp_op_local_int with "[$Hidx Hfp Hst Hcell Hclose HK]"); [exact Hloc|].
        iIntros "Hidx". iExists idx. iSplitR; [done|].
        iApply (wp_op_field_ptr _ _ _ _ true with "[$Hfp $Hst Hcell Hclose Hidx HK]"); [exact Hthis|].
        iIntros "Hfp Hst". iExists arr_p. iSplitR; [done|].
        cbn [erase_qualifiers]. iSplitR; [iExact "Href_cell"|].
        iExists (Vint z). iSplit; [iExists (cQp.mk false qa); iSplitL "Hcell"; [iExact "Hcell" | done] | iDestruct ("Hclose" with "Hcell") as "Harr"; iApply ("HK" with "Hfp Harr Hidx Hst")].
    - iApply wp_operand_cast_l2r_prim.
      iApply wp_glval_lval; [reflexivity|].
      iApply (wp_lval_subscript _ _ _ true Prvalue _ Tint); [reflexivity|].
      iApply eval2_intro.
      iSplit.
      + unfold wp_ptr, wp_int.
        iApply (wp_op_field_ptr _ _ _ _ false with "[$Hfp $Hst Hcell Hclose Hidx HK]"); [exact Hthis|].
        iIntros "Hfp Hst". iExists arr_p. iSplitR; [done|].
        iApply (wp_op_local_int with "[$Hidx Hfp Hst Hcell Hclose HK]"); [exact Hloc|].
        iIntros "Hidx". iExists idx. iSplitR; [done|].
        cbn [erase_qualifiers]. iSplitR; [iExact "Href_cell"|].
        iExists (Vint z). iSplit; [iExists (cQp.mk false qa); iSplitL "Hcell"; [iExact "Hcell" | done] | iDestruct ("Hclose" with "Hcell") as "Harr"; iApply ("HK" with "Hfp Harr Hidx Hst")].
      + unfold wp_ptr, wp_int.
        iApply (wp_op_local_int with "[$Hidx Hfp Hst Hcell Hclose HK]"); [exact Hloc|].
        iIntros "Hidx". iExists idx. iSplitR; [done|].
        iApply (wp_op_field_ptr _ _ _ _ false with "[$Hfp $Hst Hcell Hclose Hidx HK]"); [exact Hthis|].
        iIntros "Hfp Hst". iExists arr_p. iSplitR; [done|].
        cbn [erase_qualifiers]. iSplitR; [iExact "Href_cell"|].
        iExists (Vint z). iSplit; [iExists (cQp.mk false qa); iSplitL "Hcell"; [iExact "Hcell" | done] | iDestruct ("Hclose" with "Hcell") as "Harr"; iApply ("HK" with "Hfp Harr Hidx Hst")].
  Qed.

  (** Unary `-e` and `!e` combinators: *)
  Lemma wp_op_neg_int (tu : translation_unit) (ρ : region) (e : Expr) (z : Z)
      (ft : FreeTemps.t) (P Qpost : mpred) K :
    type_of e = Tint ->
    int_bound z ->
    int_bound (-z) ->
    (forall K', P ** (Qpost -* K' (Vint z) ft) |-- wp_operand tu ρ e K') ->
    P ** (Qpost -* K (Vint (-z)) ft)
    |-- wp_operand tu ρ (Eunop Uminus e Tint) K.
  Proof.
    intros Hty Hz Hnz He.
    apply int_bound_has_type in Hz.
    assert (Hnz' : has_type_prop (Vint (0 - z)) Tint) by
      (apply int_bound_has_type; unfold int_bound in *; lia).
    iIntros "[HP HK]".
    iApply wp_operand_unop.
    iApply (He with "[$HP HK]").
    iIntros "HQ". rewrite Hty /=.
    iExists (Vint (0 - z)).
    iSplitR; [iPureIntro; eapply eval_minus_int; [exact Hz | reflexivity | exact Hnz']|].
    replace (0 - z) with (-z) by lia.
    iApply ("HK" with "HQ").
  Qed.

  Lemma wp_op_not_bool (tu : translation_unit) (ρ : region) (e : Expr) (b : bool)
      (ft : FreeTemps.t) (P Qpost : mpred) K :
    type_of e = Tbool ->
    (forall K', P ** (Qpost -* K' (Vbool b) ft) |-- wp_operand tu ρ e K') ->
    P ** (Qpost -* K (Vbool (negb b)) ft)
    |-- wp_operand tu ρ (Eunop Unot e Tbool) K.
  Proof.
    intros Hty He. iIntros "[HP HK]".
    iApply wp_operand_unop.
    iApply (He with "[$HP HK]").
    iIntros "HQ". rewrite Hty /=.
    iExists (Vbool (negb b)).
    iSplitR; [iPureIntro; apply eval_not_bool | iApply ("HK" with "HQ")].
  Qed.

  (** Generic binary arithmetic & comparison evaluators: *)
  Lemma eval_int_binop_sound (tu : translation_unit) (op : BinOp) (z1 z2 res : Z) :
    int_bound z1 ->
    int_bound z2 ->
    int_bound res ->
    match op with
    | Badd => res = z1 + z2
    | Bsub => res = z1 - z2
    | Bmul => res = z1 * z2
    | Bdiv => z2 <> 0 /\ res = Z.quot z1 z2
    | _ => False
    end ->
    |-- eval_binop tu op Tint Tint Tint (Vint z1) (Vint z2) (Vint res).
  Proof.
    intros H1 H2 Hr Hop.
    apply int_bound_has_type in H1.
    apply int_bound_has_type in H2.
    apply int_bound_has_type in Hr.
    destruct op; try contradiction.
    - subst res. iLeft. iPureIntro. eapply eval_add; [exact H1 | exact H2 | reflexivity | exact Hr].
    - destruct Hop as [Hnz ->]. iLeft. iPureIntro. exact (eval_div tu (ty:=Tint) z1 z2 Hnz H1 H2 Hr).
    - subst res. iLeft. iPureIntro. eapply eval_mul; [exact H1 | exact H2 | reflexivity | exact Hr].
    - subst res. iLeft. iPureIntro. eapply eval_sub; [exact H1 | exact H2 | reflexivity | exact Hr].
  Qed.

  Definition cmp_op_bool (op : BinOp) (z1 z2 : Z) : option bool :=
    match op with
    | Beq  => Some (bool_decide (z1 = z2))
    | Bneq => Some (bool_decide (z1 <> z2))
    | Blt  => Some (bool_decide (z1 < z2))
    | Ble  => Some (bool_decide (z1 <= z2))
    | Bgt  => Some (bool_decide (z1 > z2))
    | Bge  => Some (bool_decide (z1 >= z2))
    | _    => None
    end.

  Lemma eval_int_cmp_sound (tu : translation_unit) (op : BinOp) (z1 z2 : Z) (b : bool) :
    int_bound z1 ->
    int_bound z2 ->
    cmp_op_bool op z1 z2 = Some b ->
    |-- eval_binop tu op Tint Tint Tbool (Vint z1) (Vint z2) (Vbool b).
  Proof.
    intros H1 H2 Hop.
    apply int_bound_has_type in H1.
    apply int_bound_has_type in H2.
    destruct op; simpl in Hop; try discriminate; inversion Hop; subst b;
      iLeft; iPureIntro.
    - eapply eval_eq;  [apply _ | exact I | exact H1 | exact H2].
    - eapply eval_ge;  [apply _ | exact I | exact H1 | exact H2].
    - eapply eval_gt;  [apply _ | exact I | exact H1 | exact H2].
    - eapply eval_le;  [apply _ | exact I | exact H1 | exact H2].
    - eapply eval_lt;  [apply _ | exact I | exact H1 | exact H2].
    - eapply eval_neq; [apply _ | exact I | exact H1 | exact H2].
  Qed.

  (* ======================================================================== *)
  (** ** 5. Module-Linked Member Calls (`denoteModule` + `method_at_ok`)      *)
  (* ======================================================================== *)

  (** Helper linking `denoteModule tu` + `wp_method tu m` to `wp_mfptr`. *)
  Lemma denoteModule_wp_mfptr (tu : translation_unit) (fn : obj_name)
      (m : Method) (cls : globname) (rty : type) (ptys : list type)
      (args : list ptr) (Q : ptr -> epred) :
    tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite rty ptys))) ->
    is_Some m.(m_body) ->
    denoteModule tu ** wp_method tu m args Q
    |-- wp_mfptr (Tnamed cls)
          (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite rty ptys)))
          (_global fn) args Q.
  Proof.
    intros Hsym Hty_eq [bdy Hbdy].
    iIntros "[#Hmod Hwp]".
    iDestruct (observe [| tu ⊧ σ |] with "Hmod") as %Htu.
    iDestruct (denoteModule_denoteSymbol fn tu (Omethod m) Hsym with "Hmod") as "#Hm".
    unfold denoteSymbol. rewrite Hbdy _at_as_Rep.
    iDestruct (method_at_ok tu Htu m (_global fn) with "Hm") as "Hok".
    unfold wp_mfptr.
    rewrite -Hty_eq.
    iApply ("Hok" with "Hwp").
  Qed.

  Inductive RetKind : Set :=
  | RKVoid
  | RKInt (z : Z)
  | RKBool (b : bool).

  Definition rk_type (rk : RetKind) : type :=
    match rk with
    | RKVoid    => Tvoid
    | RKInt _   => Tint
    | RKBool _  => Tbool
    end.

  Definition rk_val (rk : RetKind) : val :=
    match rk with
    | RKVoid    => Vvoid
    | RKInt z   => Vint z
    | RKBool b  => Vbool b
    end.

  Inductive ArgKind : Set :=
  | AKInt (z : Z)
  | AKBool (b : bool).

  Definition ak_type (ak : ArgKind) : type :=
    match ak with
    | AKInt _  => Tint
    | AKBool _ => Tbool
    end.

  Definition ak_val (ak : ArgKind) : val :=
    match ak with
    | AKInt z  => Vint z
    | AKBool b => Vbool b
    end.

  Lemma ak_destroy_val (tu : translation_unit) (ak : ArgKind) (p : ptr) (Q : epred) :
    p |-> primR (ak_type ak) 1$m (ak_val ak) ** Q |--
    destroy_val tu (ak_type ak) p Q.
  Proof.
    destruct ak as [z | b]; simpl;
      [apply primR_destroy_val_int | apply primR_destroy_val_bool].
  Qed.

  Lemma rk_primR_fuzzy (rk : RetKind) (rp : ptr) :
    rp |-> primR (rk_type rk) 1$m (rk_val rk) |--
    rp |-> tptsto_fuzzyR (rk_type rk) 1$m (rk_val rk).
  Proof.
    destruct rk as [| z | b]; simpl.
    - rewrite tptsto_fuzzyR_Vvoid_primR. done.
    - rewrite tptsto_fuzzyR_Vxxx_primR //.
    - rewrite tptsto_fuzzyR_Vxxx_primR //.
  Qed.

  (** 5a. Zero-argument `this->fn()` returning `rk_type rk` (`void`, `int`, or `bool`): *)
  Lemma wp_op_mcall0 (tu : translation_unit) (ρ : region)
      (cls : globname) (fn : obj_name) (m : Method) (rk : RetKind)
      (this : ptr) (qs : Qp)
      (P Qpost : mpred) K :
    language_version tu = lang_version.Cpp17 ->
    _this ρ = this ->
    tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite (rk_type rk) []))) ->
    is_Some m.(m_body) ->
    (forall Qm : ptr -> epred,
       this |-> structR cls qs$m ** P **
       (Forall rp : ptr,
          Qpost -*
          rp |-> primR (rk_type rk) 1$m (rk_val rk) -*
          Qm rp)
       |-- wp_method tu m [this] Qm) ->
    denoteModule tu **
    this |-> structR cls qs$m ** P **
    (Forall ft : FreeTemps.t,
       (Forall Q0 : epred, Q0 -* interp tu ft Q0) -*
       Qpost -* K (rk_val rk) ft)
    |-- wp_operand tu ρ
          (Emember_call true
            (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite (rk_type rk) [])))
            (Ethis (Tptr (Tnamed cls))) []) K.
  Proof.
    intros Hver Hthis Hsym Hty_eq Hbdy Hmwp.
    iIntros "(#Hmod & Hst & HP & HK)".
    iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall. rewrite Hver. iIntros "_". simpl.
    iApply (wp_this_read_arrow _ _ _ _ _ false with "[$Hst HP HK]"); [exact Hthis|].
    iIntros "Hst". simpl.
    iNext.
    iApply (denoteModule_wp_mfptr tu fn m cls (rk_type rk) [] [this]
              with "[$Hmod Hst HP HK]");
      [exact Hsym | exact Hty_eq | exact Hbdy |].
    iApply (Hmwp with "[$Hst $HP HK]").
    iIntros (rp) "HQpost Hrp".
    iApply interp_intro_id.
    rewrite operand_receive.unlock.
    iExists (rk_val rk).
    iDestruct (rk_primR_fuzzy rk rp with "Hrp") as "Hrp".
    destruct rk as [| z | b]; simpl;
      (iSplitL "Hrp";
       [iExact "Hrp" |
        iApply ("HK" with "[] HQpost");
        iIntros (Q0) "HQ0"; rewrite !interp_unfold; by repeat iModIntro]).
  Qed.

  (* Note: 1-, 2-, and 3-argument member call combinators (`wp_op_mcall1_ft`,
     `wp_op_mcall2`, `wp_op_mcall3`) are provided in Section 8 below using
     `ft_nop`. *)

  (* ======================================================================== *)
  (** ** 6. Finite-Fuel Loop Termination (`wp_while_fuel`, `wp_for_fuel`)     *)
  (* ======================================================================== *)

  Theorem wp_while_fuel (tu : translation_unit) (ρ : region)
      (decl : option VarDecl) (test : Expr) (body : Stmt)
      (I : nat -> mpred) (Q : Kpred) :
    (I 0%nat |-- while_unroll tu ρ decl test body (Kloop False%I Q)) ->
    (forall n : nat,
       I (S n) |-- while_unroll tu ρ decl test body (Kloop (|> I n) Q)) ->
    forall fuel : nat,
      I fuel |-- wp tu ρ (Swhile decl test body) Q.
  Proof.
    intros H0 Hstep fuel.
    induction fuel as [|fuel IH].
    - rewrite -wp_while_unroll.
      rewrite H0.
      unfold while_unroll.
      iApply wp_frame; [reflexivity|].
      iIntros (rt); destruct rt; simpl; auto; iIntros "[]".
    - rewrite -wp_while_unroll.
      rewrite Hstep.
      unfold while_unroll.
      iApply wp_frame; [reflexivity|].
      iIntros (rt); destruct rt; simpl; auto; iIntros "HI"; iNext; iApply (IH with "HI").
  Qed.

  Theorem wp_for_fuel (tu : translation_unit) (ρ : region)
      (decl : option VarDecl) (test incr : option Expr) (body : Stmt)
      (I : nat -> mpred) (Q : Kpred) :
    (I 0%nat |-- for_unroll tu ρ decl test incr body (Kloop False%I Q)) ->
    (forall n : nat,
       I (S n) |-- for_unroll tu ρ decl test incr body (Kloop (|> I n) Q)) ->
    forall fuel : nat,
      I fuel |-- wp tu ρ (Sfor None decl test incr body) Q.
  Proof.
    intros H0 Hstep fuel.
    induction fuel as [|fuel IH].
    - rewrite -wp_for_unroll.
      rewrite H0.
      iApply for_unroll_frame.
      iIntros (rt); destruct rt; simpl; auto; iIntros "[]".
    - rewrite -wp_for_unroll.
      rewrite Hstep.
      iApply for_unroll_frame.
      iIntros (rt); destruct rt; simpl; auto; iIntros "HI"; iNext; iApply (IH with "HI").
  Qed.

  (* ======================================================================== *)
  (** ** 7. Pure Temporary-Free Cleanup (`ft_nop`) & `tptstoR` Conversions    *)
  (* ======================================================================== *)

  Definition ft_nop (tu : translation_unit) (ft : FreeTemps.t) : Prop :=
    forall Q0 : epred, Q0 |-- interp tu ft Q0.

  Lemma ft_nop_id (tu : translation_unit) :
    ft_nop tu FreeTemps.id.
  Proof.
    intros Q0. apply interp_intro_id.
  Qed.

  Lemma ft_nop_seq (tu : translation_unit) (ft1 ft2 : FreeTemps.t) :
    ft_nop tu ft1 ->
    ft_nop tu ft2 ->
    ft_nop tu (ft1 >*> ft2)%free.
  Proof.
    intros H1 H2 Q0.
    rewrite -interp_intro_seq.
    rewrite <- H1.
    apply H2.
  Qed.

  Lemma tptstoR_primR_int (p : ptr) (q : cQp.t) (z : Z) :
    p |-> tptstoR Tint q (Vint z) |-- p |-> primR Tint q (Vint z).
  Proof.
    rewrite tptsto_fuzzyR_intro tptsto_fuzzyR_Vxxx_primR //.
  Qed.

  Lemma tptstoR_primR_bool (p : ptr) (q : cQp.t) (b : bool) :
    p |-> tptstoR Tbool q (Vbool b) |-- p |-> primR Tbool q (Vbool b).
  Proof.
    rewrite tptsto_fuzzyR_intro tptsto_fuzzyR_Vxxx_primR //.
  Qed.

  (* ======================================================================== *)
  (** ** 8. Generalized Array, Binary Op, Comparison, & 2/3-Arg Call Lemmas   *)
  (* ======================================================================== *)

  (** Reading `this->arr_nm[idx_e]` for ANY pure/read-only `int` expression `idx_e`: *)
  Lemma wp_op_arr_int (tu : translation_unit) (ρ : region)
      (cls : globname) (arr_nm : PrimString.string) (idx_e : Expr)
      (is_const : bool) (this arr_p : ptr)
      (qf qa qs : Qp) (xs : list Z) (idx z : Z)
      (P : mpred) K :
    _this ρ = this ->
    decltype.of_expr idx_e = Some Tint ->
    0 <= idx ->
    xs !! Z.to_nat idx = Some z ->
    (forall K_i,
       P ** (Forall ft_i : FreeTemps.t, [| ft_nop tu ft_i |] -* P -* K_i (Vint idx) ft_i)
       |-- wp_operand tu ρ idx_e K_i) ->
    this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
    arr_p |-> arrayR Tint (fun x => primR Tint qa$m (Vint x)) xs **
    this |-> structR cls qs$m **
    P **
    (Forall ft : FreeTemps.t,
       [| ft_nop tu ft |] -*
       this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) -*
       arr_p |-> arrayR Tint (fun x => primR Tint qa$m (Vint x)) xs -*
       this |-> structR cls qs$m -*
       P -*
       K (Vint z) ft)
    |-- wp_operand tu ρ
          (Ecast Cl2r
            (Esubscript
              (Ecast Cl2r
                (Emember true
                  (Ethis (Tptr (if is_const then Tconst (Tnamed cls) else Tnamed cls)))
                  (field_name.Id arr_nm) false (Tptr Tint)))
              idx_e Tint)) K.
  Proof.
    intros Hthis Hty_i Hge Hlook Hidx_e.
    iIntros "(Hfp & Harr & Hst & HP & HK)".
    iDestruct (arrayR_read_int arr_p qa xs idx z Hge Hlook with "Harr") as "[Hcell Hclose]".
    iDestruct (observe (reference_to Tint (arr_p .[ Tint ! idx ])) with "Hcell") as "#Href_cell".
    assert (Hsc :
      subscript_scheme
        (Ecast Cl2r
          (Emember true
            (Ethis (Tptr (if is_const then Tconst (Tnamed cls) else Tnamed cls)))
            (field_name.Id arr_nm) false (Tptr Tint)))
        idx_e = Some (true, Prvalue, Tint)).
    { unfold subscript_scheme, decltype_of_expr; destruct is_const; cbn; rewrite Hty_i; reflexivity. }
    assert (Hsub_dt :
      decltype.of_expr
        (Esubscript
          (Ecast Cl2r
            (Emember true
              (Ethis (Tptr (if is_const then Tconst (Tnamed cls) else Tnamed cls)))
              (field_name.Id arr_nm) false (Tptr Tint)))
          idx_e Tint) = Some (Tref Tint)).
    { destruct is_const;
      change (decltype.of_expr (Esubscript ?a ?b ?t)) with
        (decltype.internal.of_subscript decltype.of_expr a b t);
      unfold decltype.internal.of_subscript; rewrite Hty_i; reflexivity. }
    assert (Hsub_ty :
      type_of
        (Esubscript
          (Ecast Cl2r
            (Emember true
              (Ethis (Tptr (if is_const then Tconst (Tnamed cls) else Tnamed cls)))
              (field_name.Id arr_nm) false (Tptr Tint)))
          idx_e Tint) = Tint).
    { unfold type_of, exprtype_of_expr, decltype_of_expr; rewrite Hsub_dt; reflexivity. }
    iApply wp_operand_cast_l2r_prim.
    rewrite Hsub_ty.
    iApply wp_glval_lval;
      [unfold valcat_of, exprtype_of_expr, decltype_of_expr; rewrite Hsub_dt; reflexivity|].
    iApply (wp_lval_subscript _ _ _ true Prvalue _ Tint); [exact Hsc|].
    iApply eval2_intro.
    iSplit.
    - unfold wp_ptr, wp_int.
      iApply (wp_op_field_ptr _ _ _ _ is_const with "[$Hfp $Hst Hcell Hclose HP HK]"); [exact Hthis|].
      iIntros "Hfp Hst". iExists arr_p. iSplitR; [done|].
      iApply (Hidx_e with "[$HP Hfp Hst Hcell Hclose HK]").
      iIntros (ft_i Hft_i) "HP". iExists idx. iSplitR; [done|].
      cbn [erase_qualifiers]. iSplitR; [iExact "Href_cell"|].
      iExists (Vint z). iSplit; [iExists (cQp.mk false qa); iSplitL "Hcell"; [iExact "Hcell" | done]|].
      iDestruct ("Hclose" with "Hcell") as "Harr".
      iApply ("HK" with "[%] Hfp Harr Hst HP").
      exact (ft_nop_seq tu _ _ Hft_i (ft_nop_id tu)).
    - unfold wp_ptr, wp_int.
      iApply (Hidx_e with "[$HP Hfp Hst Hcell Hclose HK]").
      iIntros (ft_i Hft_i) "HP". iExists idx. iSplitR; [done|].
      iApply (wp_op_field_ptr _ _ _ _ is_const with "[$Hfp $Hst Hcell Hclose HP HK]"); [exact Hthis|].
      iIntros "Hfp Hst". iExists arr_p. iSplitR; [done|].
      cbn [erase_qualifiers]. iSplitR; [iExact "Href_cell"|].
      iExists (Vint z). iSplit; [iExists (cQp.mk false qa); iSplitL "Hcell"; [iExact "Hcell" | done]|].
      iDestruct ("Hclose" with "Hcell") as "Harr".
      iApply ("HK" with "[%] Hfp Harr Hst HP").
      exact (ft_nop_seq tu _ _ (ft_nop_id tu) Hft_i).
  Qed.

  (** Binary arithmetic (`+`, `-`, `*`, `/`) on read-only `int` operands: *)
  Lemma wp_op_bin_int (tu : translation_unit) (ρ : region)
      (op : BinOp) (e1 e2 : Expr) (z1 z2 res : Z)
      (P : mpred) K :
    type_of e1 = Tint ->
    type_of e2 = Tint ->
    int_bound z1 ->
    int_bound z2 ->
    int_bound res ->
    match op with
    | Badd => res = z1 + z2
    | Bsub => res = z1 - z2
    | Bmul => res = z1 * z2
    | Bdiv => z2 <> 0 /\ res = Z.quot z1 z2
    | _ => False
    end ->
    (forall K1,
       P ** (Forall ft1 : FreeTemps.t, [| ft_nop tu ft1 |] -* P -* K1 (Vint z1) ft1)
       |-- wp_operand tu ρ e1 K1) ->
    (forall K2,
       P ** (Forall ft2 : FreeTemps.t, [| ft_nop tu ft2 |] -* P -* K2 (Vint z2) ft2)
       |-- wp_operand tu ρ e2 K2) ->
    P ** (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* P -* K (Vint res) ft)
    |-- wp_operand tu ρ (Ebinop op e1 e2 Tint) K.
  Proof.
    intros Ht1 Ht2 Hb1 Hb2 Hbr Hop He1 He2.
    destruct op; try contradiction;
      (iIntros "[HP HK]";
       iApply wp_operand_binop; [reflexivity|];
       iApply eval2_intro;
       iSplit;
         [ iApply (He1 with "[$HP HK]"); iIntros (ft1 Hft1) "HP";
           iApply (He2 with "[$HP HK]"); iIntros (ft2 Hft2) "HP";
           rewrite Ht1 Ht2 /=;
           iExists (Vint res); iSplit;
             [ iSplit; [iApply eval_int_binop_sound; assumption | done]
             | iApply ("HK" with "[%] HP"); exact (ft_nop_seq tu _ _ Hft2 Hft1) ]
         | iApply (He2 with "[$HP HK]"); iIntros (ft2 Hft2) "HP";
           iApply (He1 with "[$HP HK]"); iIntros (ft1 Hft1) "HP";
           rewrite Ht1 Ht2 /=;
           iExists (Vint res); iSplit;
             [ iSplit; [iApply eval_int_binop_sound; assumption | done]
             | iApply ("HK" with "[%] HP"); exact (ft_nop_seq tu _ _ Hft1 Hft2) ] ]).
  Qed.

  (** Binary comparison (`==`, `!=`, `<`, `<=`, `>`, `>=`) on read-only `int` operands: *)
  Lemma wp_op_cmp_int (tu : translation_unit) (ρ : region)
      (op : BinOp) (e1 e2 : Expr) (z1 z2 : Z) (b : bool)
      (P : mpred) K :
    type_of e1 = Tint ->
    type_of e2 = Tint ->
    int_bound z1 ->
    int_bound z2 ->
    cmp_op_bool op z1 z2 = Some b ->
    (forall K1,
       P ** (Forall ft1 : FreeTemps.t, [| ft_nop tu ft1 |] -* P -* K1 (Vint z1) ft1)
       |-- wp_operand tu ρ e1 K1) ->
    (forall K2,
       P ** (Forall ft2 : FreeTemps.t, [| ft_nop tu ft2 |] -* P -* K2 (Vint z2) ft2)
       |-- wp_operand tu ρ e2 K2) ->
    P ** (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* P -* K (Vbool b) ft)
    |-- wp_operand tu ρ (Ebinop op e1 e2 Tbool) K.
  Proof.
    intros Ht1 Ht2 Hb1 Hb2 Hcmp He1 He2.
    destruct op; simpl in Hcmp; try discriminate;
      (iIntros "[HP HK]";
       iApply wp_operand_binop; [reflexivity|];
       iApply eval2_intro;
       iSplit;
         [ iApply (He1 with "[$HP HK]"); iIntros (ft1 Hft1) "HP";
           iApply (He2 with "[$HP HK]"); iIntros (ft2 Hft2) "HP";
           rewrite Ht1 Ht2 /=;
           iExists (Vbool b); iSplit;
             [ iSplit; [iApply eval_int_cmp_sound; assumption | done]
             | iApply ("HK" with "[%] HP"); exact (ft_nop_seq tu _ _ Hft2 Hft1) ]
         | iApply (He2 with "[$HP HK]"); iIntros (ft2 Hft2) "HP";
           iApply (He1 with "[$HP HK]"); iIntros (ft1 Hft1) "HP";
           rewrite Ht1 Ht2 /=;
           iExists (Vbool b); iSplit;
             [ iSplit; [iApply eval_int_cmp_sound; assumption | done]
             | iApply ("HK" with "[%] HP"); exact (ft_nop_seq tu _ _ Hft1 Hft2) ] ]).
  Qed.

  (** Helper evaluating a single read-only call argument (matching `call.wp_arg`): *)
  Local Definition my_wp_arg (tu : translation_unit) (ρ : region)
      (ty : decltype) (e : Expr) (K : ptr -> FreeTemps.t -> epred) : mpred :=
    Forall p : ptr,
      wp_initialize tu ρ ty p e (fun free =>
        K p (if is_trivially_destructible tu ty
             then free
             else FreeTemps.delete None ty p >*> free)%free).
  #[local] Arguments my_wp_arg _ _ _ _ _ /.

  Local Lemma wp_arg_read_single (tu : translation_unit) (ρ : region)
      (ak : ArgKind) (e : Expr) (P : mpred)
      (K : ptr -> FreeTemps.t -> epred) :
    type_of e = ak_type ak ->
    (forall Ke,
       P ** (Forall fte : FreeTemps.t, [| ft_nop tu fte |] -* P -* Ke (ak_val ak) fte)
       |-- wp_operand tu ρ e Ke) ->
    P **
    (Forall (p : ptr) (ft : FreeTemps.t),
       [| ft_nop tu ft |] -*
       p |-> primR (ak_type ak) 1$m (ak_val ak) -*
       P -* K p ft)
    |-- (Forall p : ptr,
           wp_initialize tu ρ (ak_type ak) p e (fun free =>
             K p (if is_trivially_destructible tu (ak_type ak)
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
       iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hfuzz";
       simpl;
       iApply ("HK" with "[%] Hfuzz HP");
       exact Hfte).
  Qed.

  (** Helper evaluating `nd_seqs' 2 [m1; m2]` for two read-only arguments: *)
  Local Lemma nd_seqs_2_read (tu : translation_unit) (ρ : region)
      (ak1 ak2 : ArgKind) (e1 e2 : Expr) (P : mpred)
      (Q : list ptr -> FreeTemps.t -> epred) :
    type_of e1 = ak_type ak1 ->
    type_of e2 = ak_type ak2 ->
    (forall K1,
       P ** (Forall ft1 : FreeTemps.t, [| ft_nop tu ft1 |] -* P -* K1 (ak_val ak1) ft1)
       |-- wp_operand tu ρ e1 K1) ->
    (forall K2,
       P ** (Forall ft2 : FreeTemps.t, [| ft_nop tu ft2 |] -* P -* K2 (ak_val ak2) ft2)
       |-- wp_operand tu ρ e2 K2) ->
    P **
    (Forall (p1 p2 : ptr) (ft : FreeTemps.t),
       [| ft_nop tu ft |] -*
       p1 |-> primR (ak_type ak1) 1$m (ak_val ak1) -*
       p2 |-> primR (ak_type ak2) 1$m (ak_val ak2) -*
       P -* Q [p1; p2] ft)
    |-- WPE.nd_seqs' 2 [my_wp_arg tu ρ (ak_type ak1) e1; my_wp_arg tu ρ (ak_type ak2) e2] Q.
  Proof.
    intros Ht1 Ht2 He1 He2.
    iIntros "[HP HQ]". simpl.
    iIntros (pre post q Heq).
    destruct pre as [|x0 [|x1 [|x2 ?]]]; inversion Heq; subst.
    - simpl.
      iApply (wp_arg_read_single tu ρ ak1 e1 P with "[$HP HQ]"); [exact Ht1 | exact He1 |].
      iIntros (p1 ft1 Hft1) "Hp1 HP".
      iIntros (pre2 post2 q2 Heq2).
      destruct pre2 as [|y0 [|y1 ?]]; inversion Heq2; subst; simpl.
      iApply (wp_arg_read_single tu ρ ak2 e2 P with "[$HP Hp1 HQ]"); [exact Ht2 | exact He2 |].
      iIntros (p2 ft2 Hft2) "Hp2 HP". simpl.
      iApply ("HQ" with "[%] Hp1 Hp2 HP").
      exact (ft_nop_seq tu _ _ (ft_nop_seq tu _ _ (ft_nop_id tu) Hft2) Hft1).
    - simpl.
      iApply (wp_arg_read_single tu ρ ak2 e2 P with "[$HP HQ]"); [exact Ht2 | exact He2 |].
      iIntros (p2 ft2 Hft2) "Hp2 HP".
      iIntros (pre2 post2 q2 Heq2).
      destruct pre2 as [|y0 [|y1 ?]]; inversion Heq2; subst; simpl.
      iApply (wp_arg_read_single tu ρ ak1 e1 P with "[$HP Hp2 HQ]"); [exact Ht1 | exact He1 |].
      iIntros (p1 ft1 Hft1) "Hp1 HP". simpl.
      iApply ("HQ" with "[%] Hp1 Hp2 HP").
      exact (ft_nop_seq tu _ _ (ft_nop_seq tu _ _ (ft_nop_id tu) Hft1) Hft2).
  Qed.

  Local Lemma as_func_norm_1 (rk : RetKind) (ak1 : ArgKind) :
    args_for <$>
      as_function (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite (rk_type rk) [ak_type ak1]))) =
    Some ([ak_type ak1], Ar_Definite).
  Proof. destruct rk, ak1; reflexivity. Qed.

  Local Lemma as_func_norm_2 (rk : RetKind) (ak1 ak2 : ArgKind) :
    args_for <$>
      as_function (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite (rk_type rk) [ak_type ak1; ak_type ak2]))) =
    Some ([ak_type ak1; ak_type ak2], Ar_Definite).
  Proof. destruct rk, ak1, ak2; reflexivity. Qed.

  Local Lemma as_func_norm_3 (rk : RetKind) (ak1 ak2 ak3 : ArgKind) :
    args_for <$>
      as_function (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite (rk_type rk) [ak_type ak1; ak_type ak2; ak_type ak3]))) =
    Some ([ak_type ak1; ak_type ak2; ak_type ak3], Ar_Definite).
  Proof. destruct rk, ak1, ak2, ak3; reflexivity. Qed.

  (** 2-argument member call `this->fn(e1, e2)` linked via `denoteModule tu`: *)
  Lemma wp_op_mcall2 (tu : translation_unit) (ρ : region)
      (cls : globname) (fn : obj_name) (m : Method)
      (ak1 ak2 : ArgKind) (rk : RetKind) (e1 e2 : Expr)
      (this : ptr) (qs : Qp)
      (P Qpost : mpred) K :
    language_version tu = lang_version.Cpp17 ->
    _this ρ = this ->
    tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite (rk_type rk) [ak_type ak1; ak_type ak2]))) ->
    is_Some m.(m_body) ->
    type_of e1 = ak_type ak1 ->
    type_of e2 = ak_type ak2 ->
    (forall K1,
       P ** (Forall ft1 : FreeTemps.t, [| ft_nop tu ft1 |] -* P -* K1 (ak_val ak1) ft1)
       |-- wp_operand tu ρ e1 K1) ->
    (forall K2,
       P ** (Forall ft2 : FreeTemps.t, [| ft_nop tu ft2 |] -* P -* K2 (ak_val ak2) ft2)
       |-- wp_operand tu ρ e2 K2) ->
    (forall (p1 p2 : ptr) (Qm : ptr -> epred),
       this |-> structR cls qs$m **
       p1 |-> primR (ak_type ak1) 1$m (ak_val ak1) **
       p2 |-> primR (ak_type ak2) 1$m (ak_val ak2) **
       P **
       (Forall rp : ptr,
          p1 |-> primR (ak_type ak1) 1$m (ak_val ak1) -*
          p2 |-> primR (ak_type ak2) 1$m (ak_val ak2) -*
          Qpost -*
          rp |-> primR (rk_type rk) 1$m (rk_val rk) -*
          Qm rp)
       |-- wp_method tu m [this; p1; p2] Qm) ->
    denoteModule tu **
    this |-> structR cls qs$m ** P **
    (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* Qpost -* K (rk_val rk) ft)
    |-- wp_operand tu ρ
          (Emember_call true
            (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite (rk_type rk) [ak_type ak1; ak_type ak2])))
            (Ethis (Tptr (Tnamed cls))) [e1; e2]) K.
  Proof.
    intros Hver Hthis Hsym Hty_eq Hbdy Ht1 Ht2 He1 He2 Hmwp.
    iIntros "(#Hmod & Hst & HP & HK)".
    iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall. rewrite Hver. iIntros "_".
    rewrite (as_func_norm_2 rk ak1 ak2).
    unfold wp_args. cbn [check_arity setup_args split_at length combine map app eval evaluation_order.order_of evaluation_order.since_cpp17].
    iApply (wp_this_read_arrow _ _ _ _ _ false with "[$Hst HP HK]"); [exact Hthis|].
    iIntros "Hst". unfold WPE.nd_seqs. cbn [length WPE.nd_seqs'].
    assert (Hed : forall (p1 p2 : ptr),
      FreeTemps.seqs_rev (early_destroy tu
        (zip_with (fun '(ty, _) p => (ty, p)) [(ak_type ak1, e1); (ak_type ak2, e2)] [p1; p2])) =
      (FreeTemps.delete None (ak_type ak2) p2 >*>
       (FreeTemps.delete None (ak_type ak1) p1 >*> FreeTemps.id))%free).
    { intros. destruct ak1, ak2; reflexivity. }
    assert (Hcont2 : forall (p1 p2 : ptr) ft_args,
      ft_nop tu ft_args ->
      denoteModule tu **
      this |-> structR cls qs$m **
      p1 |-> primR (ak_type ak1) 1$m (ak_val ak1) **
      p2 |-> primR (ak_type ak2) 1$m (ak_val ak2) **
      P **
      (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* Qpost -* K (rk_val rk) ft)
      |-- (fun ps fs =>
             let '(pre0, ps0) := split_at 1 ps in
             let ed := FreeTemps.seqs_rev (early_destroy tu
               (zip_with (fun '(ty, _) p => (ty, p))
                  [(ak_type ak1, e1); (ak_type ak2, e2)] ps0)) in
             |> wp_mfptr (Tnamed cls)
                  (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite (rk_type rk) [ak_type ak1; ak_type ak2])))
                  (_global fn) (pre0 ++ ps0)
                  (fun res => interp tu ed
                    (operand_receive (type_of (Emember_call true
                      (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite (rk_type rk) [ak_type ak1; ak_type ak2])))
                      (Ethis (Tptr (Tnamed cls))) [e1; e2])) res
                      (fun v => K v fs))))
            (this :: [p1; p2]) (ft_args >*> FreeTemps.id)%free).
    { intros p1 p2 ft_args Hft_args.
      iIntros "(#Hmod & Hst & Hp1 & Hp2 & HP & HK)".
      cbn [split_at app]; cbv beta iota zeta.
      iNext.
      iApply (denoteModule_wp_mfptr tu fn m cls (rk_type rk) [ak_type ak1; ak_type ak2] [this; p1; p2]
                with "[$Hmod Hst Hp1 Hp2 HP HK]");
        [exact Hsym | exact Hty_eq | exact Hbdy |].
      iApply (Hmwp p1 p2 with "[$Hst $Hp1 $Hp2 $HP HK]").
      iIntros (rp) "Hp1 Hp2 HQpost Hrp".
      rewrite (Hed p1 p2).
      iApply interp_intro_seq.
      iApply interp_intro_delete.
      iApply (ak_destroy_val tu ak2 p2). iFrame "Hp2".
      iApply interp_intro_seq.
      iApply interp_intro_delete.
      iApply (ak_destroy_val tu ak1 p1). iFrame "Hp1".
      iApply interp_intro_id.
      rewrite operand_receive.unlock.
      iExists (rk_val rk).
      iDestruct (rk_primR_fuzzy rk rp with "Hrp") as "Hrp".
      destruct rk as [| zr | br]; simpl;
        (iSplitL "Hrp";
         [iExact "Hrp" |
          iApply ("HK" with "[%] HQpost");
          exact (ft_nop_seq tu _ _ Hft_args (ft_nop_id tu))]). }
    iIntros (pre post q Heq).
    destruct pre as [|x0 [|x1 [|x2 ?]]]; inversion Heq; subst; simpl.
    - iApply (wp_arg_read_single tu ρ ak1 e1 P with "[$HP Hst HK]"); [exact Ht1 | exact He1 |].
      iIntros (p1 ft1 Hft1) "Hp1 HP".
      iIntros (pre2 post2 q2 Heq2).
      destruct pre2 as [|y0 [|y1 ?]]; inversion Heq2; subst; simpl.
      iApply (wp_arg_read_single tu ρ ak2 e2 P with "[$HP Hst Hp1 HK]"); [exact Ht2 | exact He2 |].
      iIntros (p2 ft2 Hft2) "Hp2 HP".
      iApply (Hcont2 p1 p2 ((FreeTemps.id >*> ft2) >*> ft1)%free
                (ft_nop_seq tu _ _ (ft_nop_seq tu _ _ (ft_nop_id tu) Hft2) Hft1)
                with "[$Hmod $Hst $Hp1 $Hp2 $HP $HK]").
    - iApply (wp_arg_read_single tu ρ ak2 e2 P with "[$HP Hst HK]"); [exact Ht2 | exact He2 |].
      iIntros (p2 ft2 Hft2) "Hp2 HP".
      iIntros (pre2 post2 q2 Heq2).
      destruct pre2 as [|y0 [|y1 ?]]; inversion Heq2; subst; simpl.
      iApply (wp_arg_read_single tu ρ ak1 e1 P with "[$HP Hst Hp2 HK]"); [exact Ht1 | exact He1 |].
      iIntros (p1 ft1 Hft1) "Hp1 HP".
      iApply (Hcont2 p1 p2 ((FreeTemps.id >*> ft1) >*> ft2)%free
                (ft_nop_seq tu _ _ (ft_nop_seq tu _ _ (ft_nop_id tu) Hft1) Hft2)
                with "[$Hmod $Hst $Hp1 $Hp2 $HP $HK]").
  Qed.

  (** 3-argument member call `this->fn(e1, e2, e3)` linked via `denoteModule tu`: *)
  Lemma wp_op_mcall3 (tu : translation_unit) (ρ : region)
      (cls : globname) (fn : obj_name) (m : Method)
      (ak1 ak2 ak3 : ArgKind) (rk : RetKind) (e1 e2 e3 : Expr)
      (this : ptr) (qs : Qp)
      (P Qpost : mpred) K :
    language_version tu = lang_version.Cpp17 ->
    _this ρ = this ->
    tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite (rk_type rk) [ak_type ak1; ak_type ak2; ak_type ak3]))) ->
    is_Some m.(m_body) ->
    type_of e1 = ak_type ak1 ->
    type_of e2 = ak_type ak2 ->
    type_of e3 = ak_type ak3 ->
    (forall K1,
       P ** (Forall ft1 : FreeTemps.t, [| ft_nop tu ft1 |] -* P -* K1 (ak_val ak1) ft1)
       |-- wp_operand tu ρ e1 K1) ->
    (forall K2,
       P ** (Forall ft2 : FreeTemps.t, [| ft_nop tu ft2 |] -* P -* K2 (ak_val ak2) ft2)
       |-- wp_operand tu ρ e2 K2) ->
    (forall K3,
       P ** (Forall ft3 : FreeTemps.t, [| ft_nop tu ft3 |] -* P -* K3 (ak_val ak3) ft3)
       |-- wp_operand tu ρ e3 K3) ->
    (forall (p1 p2 p3 : ptr) (Qm : ptr -> epred),
       this |-> structR cls qs$m **
       p1 |-> primR (ak_type ak1) 1$m (ak_val ak1) **
       p2 |-> primR (ak_type ak2) 1$m (ak_val ak2) **
       p3 |-> primR (ak_type ak3) 1$m (ak_val ak3) **
       P **
       (Forall rp : ptr,
          p1 |-> primR (ak_type ak1) 1$m (ak_val ak1) -*
          p2 |-> primR (ak_type ak2) 1$m (ak_val ak2) -*
          p3 |-> primR (ak_type ak3) 1$m (ak_val ak3) -*
          Qpost -*
          rp |-> primR (rk_type rk) 1$m (rk_val rk) -*
          Qm rp)
       |-- wp_method tu m [this; p1; p2; p3] Qm) ->
    denoteModule tu **
    this |-> structR cls qs$m ** P **
    (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* Qpost -* K (rk_val rk) ft)
    |-- wp_operand tu ρ
          (Emember_call true
            (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite (rk_type rk) [ak_type ak1; ak_type ak2; ak_type ak3])))
            (Ethis (Tptr (Tnamed cls))) [e1; e2; e3]) K.
  Proof.
    intros Hver Hthis Hsym Hty_eq Hbdy Ht1 Ht2 Ht3 He1 He2 He3 Hmwp.
    iIntros "(#Hmod & Hst & HP & HK)".
    iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall. rewrite Hver. iIntros "_".
    rewrite (as_func_norm_3 rk ak1 ak2 ak3).
    unfold wp_args. cbn [check_arity setup_args split_at length combine map app eval evaluation_order.order_of evaluation_order.since_cpp17].
    iApply (wp_this_read_arrow _ _ _ _ _ false with "[$Hst HP HK]"); [exact Hthis|].
    iIntros "Hst". unfold WPE.nd_seqs. cbn [length].
    assert (Hed : forall (p1 p2 p3 : ptr),
      FreeTemps.seqs_rev (early_destroy tu
        (zip_with (fun '(ty, _) p => (ty, p))
           [(ak_type ak1, e1); (ak_type ak2, e2); (ak_type ak3, e3)] [p1; p2; p3])) =
      (FreeTemps.delete None (ak_type ak3) p3 >*>
       (FreeTemps.delete None (ak_type ak2) p2 >*>
        (FreeTemps.delete None (ak_type ak1) p1 >*> FreeTemps.id)))%free).
    { intros. destruct ak1, ak2, ak3; reflexivity. }
    assert (Hcont : forall (p1 p2 p3 : ptr) ft_args,
      ft_nop tu ft_args ->
      denoteModule tu **
      this |-> structR cls qs$m **
      p1 |-> primR (ak_type ak1) 1$m (ak_val ak1) **
      p2 |-> primR (ak_type ak2) 1$m (ak_val ak2) **
      p3 |-> primR (ak_type ak3) 1$m (ak_val ak3) **
      P **
      (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* Qpost -* K (rk_val rk) ft)
      |-- (fun ps fs =>
             let '(pre0, ps0) := split_at 1 ps in
             let ed := FreeTemps.seqs_rev (early_destroy tu
               (zip_with (fun '(ty, _) p => (ty, p))
                  [(ak_type ak1, e1); (ak_type ak2, e2); (ak_type ak3, e3)] ps0)) in
             |> wp_mfptr (Tnamed cls)
                  (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite (rk_type rk) [ak_type ak1; ak_type ak2; ak_type ak3])))
                  (_global fn) (pre0 ++ ps0)
                  (fun res => interp tu ed
                    (operand_receive (type_of (Emember_call true
                      (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite (rk_type rk) [ak_type ak1; ak_type ak2; ak_type ak3])))
                      (Ethis (Tptr (Tnamed cls))) [e1; e2; e3])) res
                      (fun v => K v fs))))
            (this :: [p1; p2; p3]) (ft_args >*> FreeTemps.id)%free).
    { intros p1 p2 p3 ft_args Hft_args.
      iIntros "(#Hmod & Hst & Hp1 & Hp2 & Hp3 & HP & HK)".
      cbn [split_at app]; cbv beta iota zeta.
      iNext.
      iApply (denoteModule_wp_mfptr tu fn m cls (rk_type rk) [ak_type ak1; ak_type ak2; ak_type ak3] [this; p1; p2; p3]
                with "[$Hmod Hst Hp1 Hp2 Hp3 HP HK]");
        [exact Hsym | exact Hty_eq | exact Hbdy |].
      iApply (Hmwp p1 p2 p3 with "[$Hst $Hp1 $Hp2 $Hp3 $HP HK]").
      iIntros (rp) "Hp1 Hp2 Hp3 HQpost Hrp".
      rewrite (Hed p1 p2 p3).
      iApply interp_intro_seq.
      iApply interp_intro_delete.
      iApply (ak_destroy_val tu ak3 p3). iFrame "Hp3".
      iApply interp_intro_seq.
      iApply interp_intro_delete.
      iApply (ak_destroy_val tu ak2 p2). iFrame "Hp2".
      iApply interp_intro_seq.
      iApply interp_intro_delete.
      iApply (ak_destroy_val tu ak1 p1). iFrame "Hp1".
      iApply interp_intro_id.
      rewrite operand_receive.unlock.
      iExists (rk_val rk).
      iDestruct (rk_primR_fuzzy rk rp with "Hrp") as "Hrp".
      destruct rk as [| zr | br]; simpl;
        (iSplitL "Hrp";
         [iExact "Hrp" |
          iApply ("HK" with "[%] HQpost");
          exact (ft_nop_seq tu _ _ Hft_args (ft_nop_id tu))]). }
    cbn [WPE.nd_seqs'].
    iIntros (pre post q Heq).
    destruct pre as [|x0 [|x1 [|x2 [|x3 ?]]]]; inversion Heq; subst; simpl.
    - iApply (wp_arg_read_single tu ρ ak1 e1 P with "[$HP Hst HK]"); [exact Ht1 | exact He1 |].
      iIntros (p1 ft1 Hft1) "Hp1 HP".
      iIntros (pre2 post2 q2 Heq2).
      destruct pre2 as [|y0 [|y1 [|y2 ?]]]; inversion Heq2; subst; simpl.
      + iApply (wp_arg_read_single tu ρ ak2 e2 P with "[$HP Hst Hp1 HK]"); [exact Ht2 | exact He2 |].
        iIntros (p2 ft2 Hft2) "Hp2 HP".
        iIntros (pre3 post3 q3 Heq3).
        destruct pre3 as [|z0 [|z1 ?]]; inversion Heq3; subst; simpl.
        iApply (wp_arg_read_single tu ρ ak3 e3 P with "[$HP Hst Hp1 Hp2 HK]"); [exact Ht3 | exact He3 |].
        iIntros (p3 ft3 Hft3) "Hp3 HP".
        iApply (Hcont p1 p2 p3 (((FreeTemps.id >*> ft3) >*> ft2) >*> ft1)%free
                  (ft_nop_seq tu _ _ (ft_nop_seq tu _ _ (ft_nop_seq tu _ _ (ft_nop_id tu) Hft3) Hft2) Hft1)
                  with "[$Hmod $Hst $Hp1 $Hp2 $Hp3 $HP $HK]").
      + iApply (wp_arg_read_single tu ρ ak3 e3 P with "[$HP Hst Hp1 HK]"); [exact Ht3 | exact He3 |].
        iIntros (p3 ft3 Hft3) "Hp3 HP".
        iIntros (pre3 post3 q3 Heq3).
        destruct pre3 as [|z0 [|z1 ?]]; inversion Heq3; subst; simpl.
        iApply (wp_arg_read_single tu ρ ak2 e2 P with "[$HP Hst Hp1 Hp3 HK]"); [exact Ht2 | exact He2 |].
        iIntros (p2 ft2 Hft2) "Hp2 HP".
        iApply (Hcont p1 p2 p3 (((FreeTemps.id >*> ft2) >*> ft3) >*> ft1)%free
                  (ft_nop_seq tu _ _ (ft_nop_seq tu _ _ (ft_nop_seq tu _ _ (ft_nop_id tu) Hft2) Hft3) Hft1)
                  with "[$Hmod $Hst $Hp1 $Hp2 $Hp3 $HP $HK]").
    - iApply (wp_arg_read_single tu ρ ak2 e2 P with "[$HP Hst HK]"); [exact Ht2 | exact He2 |].
      iIntros (p2 ft2 Hft2) "Hp2 HP".
      iIntros (pre2 post2 q2 Heq2).
      destruct pre2 as [|y0 [|y1 [|y2 ?]]]; inversion Heq2; subst; simpl.
      + iApply (wp_arg_read_single tu ρ ak1 e1 P with "[$HP Hst Hp2 HK]"); [exact Ht1 | exact He1 |].
        iIntros (p1 ft1 Hft1) "Hp1 HP".
        iIntros (pre3 post3 q3 Heq3).
        destruct pre3 as [|z0 [|z1 ?]]; inversion Heq3; subst; simpl.
        iApply (wp_arg_read_single tu ρ ak3 e3 P with "[$HP Hst Hp1 Hp2 HK]"); [exact Ht3 | exact He3 |].
        iIntros (p3 ft3 Hft3) "Hp3 HP".
        iApply (Hcont p1 p2 p3 (((FreeTemps.id >*> ft3) >*> ft1) >*> ft2)%free
                  (ft_nop_seq tu _ _ (ft_nop_seq tu _ _ (ft_nop_seq tu _ _ (ft_nop_id tu) Hft3) Hft1) Hft2)
                  with "[$Hmod $Hst $Hp1 $Hp2 $Hp3 $HP $HK]").
      + iApply (wp_arg_read_single tu ρ ak3 e3 P with "[$HP Hst Hp2 HK]"); [exact Ht3 | exact He3 |].
        iIntros (p3 ft3 Hft3) "Hp3 HP".
        iIntros (pre3 post3 q3 Heq3).
        destruct pre3 as [|z0 [|z1 ?]]; inversion Heq3; subst; simpl.
        iApply (wp_arg_read_single tu ρ ak1 e1 P with "[$HP Hst Hp2 Hp3 HK]"); [exact Ht1 | exact He1 |].
        iIntros (p1 ft1 Hft1) "Hp1 HP".
        iApply (Hcont p1 p2 p3 (((FreeTemps.id >*> ft1) >*> ft3) >*> ft2)%free
                  (ft_nop_seq tu _ _ (ft_nop_seq tu _ _ (ft_nop_seq tu _ _ (ft_nop_id tu) Hft1) Hft3) Hft2)
                  with "[$Hmod $Hst $Hp1 $Hp2 $Hp3 $HP $HK]").
    - iApply (wp_arg_read_single tu ρ ak3 e3 P with "[$HP Hst HK]"); [exact Ht3 | exact He3 |].
      iIntros (p3 ft3 Hft3) "Hp3 HP".
      iIntros (pre2 post2 q2 Heq2).
      destruct pre2 as [|y0 [|y1 [|y2 ?]]]; inversion Heq2; subst; simpl.
      + iApply (wp_arg_read_single tu ρ ak1 e1 P with "[$HP Hst Hp3 HK]"); [exact Ht1 | exact He1 |].
        iIntros (p1 ft1 Hft1) "Hp1 HP".
        iIntros (pre3 post3 q3 Heq3).
        destruct pre3 as [|z0 [|z1 ?]]; inversion Heq3; subst; simpl.
        iApply (wp_arg_read_single tu ρ ak2 e2 P with "[$HP Hst Hp1 Hp3 HK]"); [exact Ht2 | exact He2 |].
        iIntros (p2 ft2 Hft2) "Hp2 HP".
        iApply (Hcont p1 p2 p3 (((FreeTemps.id >*> ft2) >*> ft1) >*> ft3)%free
                  (ft_nop_seq tu _ _ (ft_nop_seq tu _ _ (ft_nop_seq tu _ _ (ft_nop_id tu) Hft2) Hft1) Hft3)
                  with "[$Hmod $Hst $Hp1 $Hp2 $Hp3 $HP $HK]").
      + iApply (wp_arg_read_single tu ρ ak2 e2 P with "[$HP Hst Hp3 HK]"); [exact Ht2 | exact He2 |].
        iIntros (p2 ft2 Hft2) "Hp2 HP".
        iIntros (pre3 post3 q3 Heq3).
        destruct pre3 as [|z0 [|z1 ?]]; inversion Heq3; subst; simpl.
        iApply (wp_arg_read_single tu ρ ak1 e1 P with "[$HP Hst Hp2 Hp3 HK]"); [exact Ht1 | exact He1 |].
        iIntros (p1 ft1 Hft1) "Hp1 HP".
        iApply (Hcont p1 p2 p3 (((FreeTemps.id >*> ft1) >*> ft2) >*> ft3)%free
                  (ft_nop_seq tu _ _ (ft_nop_seq tu _ _ (ft_nop_seq tu _ _ (ft_nop_id tu) Hft1) Hft2) Hft3)
                  with "[$Hmod $Hst $Hp1 $Hp2 $Hp3 $HP $HK]").
  Qed.

  (* ======================================================================== *)
  (** ** 9. Block Statement Stepping Combinators (`wp_block`)                 *)
  (* ======================================================================== *)

  (** Scope-exit RAII continuation wrappers: automatically destroy local `int`
      and `bool` variables on ANY exit (`Normal`, `Break`, `Continue`,
      `ReturnVoid`, `ReturnVal`), even after arbitrary in-place mutations! *)
  Definition Kdel_int (addr : ptr) (K : Kpred) : Kpred :=
    KP (fun rt =>
      [| not_nrvo rt |] **
      (Exists z : Z, addr |-> primR Tint 1$m (Vint z)) **
      K rt).

  Definition Kdel_bool (addr : ptr) (K : Kpred) : Kpred :=
    KP (fun rt =>
      [| not_nrvo rt |] **
      (Exists b : bool, addr |-> primR Tbool 1$m (Vbool b)) **
      K rt).

  Lemma Kdel_int_to_Kfree (tu : translation_unit) (x : ident) (addr : ptr)
      (K : Kpred) (rt : ReturnType) :
    Kdel_int addr K rt |--
    Kfree tu (FreeTemps.id >*> FreeTemps.delete (Some x) Tint addr)%free K rt.
  Proof.
    unfold Kdel_int; simpl.
    destruct rt; simpl;
      try (iIntros "[%Hbad _]"; contradiction);
      (iIntros "(_ & [%z Haddr] & HK)";
       rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete;
       iApply primR_destroy_val_int; iFrame).
  Qed.

  Lemma Kdel_bool_to_Kfree (tu : translation_unit) (x : ident) (addr : ptr)
      (K : Kpred) (rt : ReturnType) :
    Kdel_bool addr K rt |--
    Kfree tu (FreeTemps.id >*> FreeTemps.delete (Some x) Tbool addr)%free K rt.
  Proof.
    unfold Kdel_bool; simpl.
    destruct rt; simpl;
      try (iIntros "[%Hbad _]"; contradiction);
      (iIntros "(_ & [%b Haddr] & HK)";
       rewrite -interp_intro_seq -interp_intro_id -interp_intro_delete;
       iApply primR_destroy_val_bool; iFrame).
  Qed.

  (** 9a. End of block `[]`: *)
  Lemma wp_block_nil (tu : translation_unit) (ρ : region) (K : Kpred) :
    K Normal |-- wp_block tu ρ [] K.
  Proof.
    rewrite wp_block_unfold. iIntros "HK !> !> !>". iExact "HK".
  Qed.

  (** 9b. Local `int` declaration `int x = init; ss`: *)
  Lemma wp_block_decl_int (tu : translation_unit) (ρ : region)
      (x : ident) (init : Expr) (ss : list Stmt) (K : Kpred)
      (P : mpred) :
    type_of init = Tint ->
    (forall (addr : ptr) K_op,
       P **
       (Forall (z : Z) (ft : FreeTemps.t),
          [| ft_nop tu ft |] -*
          (addr |-> primR Tint 1$m (Vint z) -*
           wp_block tu (Rbind x addr ρ) ss (Kdel_int addr K)) -*
          K_op (Vint z) ft)
       |-- wp_operand tu (Rbind x addr ρ) init K_op) ->
    P |-- wp_block tu ρ (Sdecl [Dvar x Tint (Some init)] :: ss) K.
  Proof.
    intros Hty Hinit.
    iIntros "HP".
    rewrite wp_block_unfold.
    rewrite wp_decls_eq /=.
    iModIntro. iNext. iIntros (addr).
    iApply wp_initialize_unqualified_intro_val;
      [unfold can_init; rewrite Hty; reflexivity | reflexivity | reflexivity |].
    simpl.
    iApply (Hinit addr with "[$HP]").
    iIntros (z ft Hft) "Hnext Hfuzz".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hfuzz".
    iApply Hft.
    do 2 iModIntro. iNext. iModIntro.
    iDestruct ("Hnext" with "Hfuzz") as "Hblk".
    iApply (wp_block_frame with "[] Hblk").
    iIntros (rt). iApply Kdel_int_to_Kfree.
  Qed.

  (** 9c. Local `bool` declaration `bool x = init; ss`: *)
  Lemma wp_block_decl_bool (tu : translation_unit) (ρ : region)
      (x : ident) (init : Expr) (ss : list Stmt) (K : Kpred)
      (P : mpred) :
    type_of init = Tbool ->
    (forall (addr : ptr) K_op,
       P **
       (Forall (b : bool) (ft : FreeTemps.t),
          [| ft_nop tu ft |] -*
          (addr |-> primR Tbool 1$m (Vbool b) -*
           wp_block tu (Rbind x addr ρ) ss (Kdel_bool addr K)) -*
          K_op (Vbool b) ft)
       |-- wp_operand tu (Rbind x addr ρ) init K_op) ->
    P |-- wp_block tu ρ (Sdecl [Dvar x Tbool (Some init)] :: ss) K.
  Proof.
    intros Hty Hinit.
    iIntros "HP".
    rewrite wp_block_unfold.
    rewrite wp_decls_eq /=.
    iModIntro. iNext. iIntros (addr).
    iApply wp_initialize_unqualified_intro_val;
      [unfold can_init; rewrite Hty; reflexivity | reflexivity | reflexivity |].
    simpl.
    iApply (Hinit addr with "[$HP]").
    iIntros (b ft Hft) "Hnext Hfuzz".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hfuzz".
    iApply Hft.
    do 2 iModIntro. iNext. iModIntro.
    iDestruct ("Hnext" with "Hfuzz") as "Hblk".
    iApply (wp_block_frame with "[] Hblk").
    iIntros (rt). iApply Kdel_bool_to_Kfree.
  Qed.

  (** 9d. Local `int` assignment `x = rhs; ss`: *)
  Lemma wp_block_assign_local_int (tu : translation_unit) (ρ : region)
      (x : ident) (rhs : Expr) (ss : list Stmt) (K : Kpred)
      (addr : ptr) (old_z new_z : Z) (P Qpost : mpred) :
    language_version tu = lang_version.Cpp17 ->
    _local ρ x = addr ->
    (forall K_r,
       addr |-> primR Tint 1$m (Vint old_z) ** P **
       (Forall ft : FreeTemps.t,
          [| ft_nop tu ft |] -*
          addr |-> primR Tint 1$m (Vint old_z) -*
          Qpost -* K_r (Vint new_z) ft)
       |-- wp_operand tu ρ rhs K_r) ->
    (addr |-> primR Tint 1$m (Vint new_z) ** Qpost |-- wp_block tu ρ ss K) ->
    addr |-> primR Tint 1$m (Vint old_z) ** P
    |-- wp_block tu ρ (Sexpr (Eassign (Evar x Tint) rhs Tint) :: ss) K.
  Proof.
    intros Hver Hloc Hrhs Hss.
    iIntros "[Haddr HP]".
    rewrite wp_block_unfold.
    iModIntro. iNext. iModIntro.
    iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of is_bf_glvalue].
    iApply wp_lval_assign.
    rewrite Hver /=.
    unfold WPE.Mseq.
    iApply (Hrhs with "[$Haddr $HP]").
    iIntros (ft Hft) "Haddr HQpost".
    iApply wp_lval_var. rewrite Hloc. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tint addr) with "Haddr") as "#Href".
    iSplitR; [iExact "Href"|].
    iEval (rewrite primR_anyR) in "Haddr".
    iFrame "Haddr".
    iIntros "Hnew".
    iDestruct (tptstoR_primR_int with "Hnew") as "Hnew".
    iApply (ft_nop_seq tu _ _ (ft_nop_id tu) Hft).
    cbn [Kseq Kseq_inner].
    iApply wp_block_fupd_mono.
    iApply Hss. iFrame.
  Qed.

  (** 9e. Local `bool` assignment `x = rhs; ss`: *)
  Lemma wp_block_assign_local_bool (tu : translation_unit) (ρ : region)
      (x : ident) (rhs : Expr) (ss : list Stmt) (K : Kpred)
      (addr : ptr) (old_b new_b : bool) (P Qpost : mpred) :
    language_version tu = lang_version.Cpp17 ->
    _local ρ x = addr ->
    (forall K_r,
       addr |-> primR Tbool 1$m (Vbool old_b) ** P **
       (Forall ft : FreeTemps.t,
          [| ft_nop tu ft |] -*
          addr |-> primR Tbool 1$m (Vbool old_b) -*
          Qpost -* K_r (Vbool new_b) ft)
       |-- wp_operand tu ρ rhs K_r) ->
    (addr |-> primR Tbool 1$m (Vbool new_b) ** Qpost |-- wp_block tu ρ ss K) ->
    addr |-> primR Tbool 1$m (Vbool old_b) ** P
    |-- wp_block tu ρ (Sexpr (Eassign (Evar x Tbool) rhs Tbool) :: ss) K.
  Proof.
    intros Hver Hloc Hrhs Hss.
    iIntros "[Haddr HP]".
    rewrite wp_block_unfold.
    iModIntro. iNext. iModIntro.
    iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of is_bf_glvalue].
    iApply wp_lval_assign.
    rewrite Hver /=.
    unfold WPE.Mseq.
    iApply (Hrhs with "[$Haddr $HP]").
    iIntros (ft Hft) "Haddr HQpost".
    iApply wp_lval_var. rewrite Hloc. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tbool addr) with "Haddr") as "#Href".
    iSplitR; [iExact "Href"|].
    iEval (rewrite primR_anyR) in "Haddr".
    iFrame "Haddr".
    iIntros "Hnew".
    iDestruct (tptstoR_primR_bool with "Hnew") as "Hnew".
    iApply (ft_nop_seq tu _ _ (ft_nop_id tu) Hft).
    cbn [Kseq Kseq_inner].
    iApply wp_block_fupd_mono.
    iApply Hss. iFrame.
  Qed.

  (** 9f. Member `int` field assignment `this->fnm = rhs; ss`: *)
  Lemma wp_block_assign_field_int (tu : translation_unit) (ρ : region)
      (cls : globname) (fnm : PrimString.string) (rhs : Expr)
      (ss : list Stmt) (K : Kpred)
      (this : ptr) (qs : Qp) (old_z new_z : Z) (P Qpost : mpred) :
    language_version tu = lang_version.Cpp17 ->
    _this ρ = this ->
    (forall K_r,
       this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint 1$m (Vint old_z) **
       this |-> structR cls qs$m ** P **
       (Forall ft : FreeTemps.t,
          [| ft_nop tu ft |] -*
          this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint 1$m (Vint old_z) -*
          this |-> structR cls qs$m -*
          Qpost -* K_r (Vint new_z) ft)
       |-- wp_operand tu ρ rhs K_r) ->
    (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint 1$m (Vint new_z) **
     this |-> structR cls qs$m ** Qpost |-- wp_block tu ρ ss K) ->
    this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tint 1$m (Vint old_z) **
    this |-> structR cls qs$m ** P
    |-- wp_block tu ρ
          (Sexpr (Eassign
            (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id fnm) false Tint)
            rhs Tint) :: ss) K.
  Proof.
    intros Hver Hthis Hrhs Hss.
    iIntros "(Hf & Hst & HP)".
    rewrite wp_block_unfold.
    iModIntro. iNext. iModIntro.
    iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of is_bf_glvalue].
    iApply wp_lval_assign.
    rewrite Hver /=.
    unfold WPE.Mseq.
    iApply (Hrhs with "[$Hf $Hst $HP]").
    iIntros (ft Hft) "Hf Hst HQpost".
    iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow _ _ _ _ _ false with "[$Hst Hf HQpost]"); [exact Hthis|].
    iIntros "Hst". cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tint (this ,, _field (Field cls (field_name.Id fnm)))) with "Hf") as "#Href".
    iSplitR; [iExact "Href"|].
    iEval (rewrite primR_anyR) in "Hf".
    iFrame "Hf".
    iIntros "Hnew".
    iDestruct (tptstoR_primR_int with "Hnew") as "Hnew".
    iApply (ft_nop_seq tu _ _ (ft_nop_id tu) Hft).
    cbn [Kseq Kseq_inner].
    iApply wp_block_fupd_mono.
    iApply Hss. iFrame.
  Qed.

  (** 9g. Member `bool` field assignment `this->fnm = rhs; ss`: *)
  Lemma wp_block_assign_field_bool (tu : translation_unit) (ρ : region)
      (cls : globname) (fnm : PrimString.string) (rhs : Expr)
      (ss : list Stmt) (K : Kpred)
      (this : ptr) (qs : Qp) (old_b new_b : bool) (P Qpost : mpred) :
    language_version tu = lang_version.Cpp17 ->
    _this ρ = this ->
    (forall K_r,
       this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tbool 1$m (Vbool old_b) **
       this |-> structR cls qs$m ** P **
       (Forall ft : FreeTemps.t,
          [| ft_nop tu ft |] -*
          this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tbool 1$m (Vbool old_b) -*
          this |-> structR cls qs$m -*
          Qpost -* K_r (Vbool new_b) ft)
       |-- wp_operand tu ρ rhs K_r) ->
    (this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tbool 1$m (Vbool new_b) **
     this |-> structR cls qs$m ** Qpost |-- wp_block tu ρ ss K) ->
    this ,, _field (Field cls (field_name.Id fnm)) |-> primR Tbool 1$m (Vbool old_b) **
    this |-> structR cls qs$m ** P
    |-- wp_block tu ρ
          (Sexpr (Eassign
            (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id fnm) false Tbool)
            rhs Tbool) :: ss) K.
  Proof.
    intros Hver Hthis Hrhs Hss.
    iIntros "(Hf & Hst & HP)".
    rewrite wp_block_unfold.
    iModIntro. iNext. iModIntro.
    iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of is_bf_glvalue].
    iApply wp_lval_assign.
    rewrite Hver /=.
    unfold WPE.Mseq.
    iApply (Hrhs with "[$Hf $Hst $HP]").
    iIntros (ft Hft) "Hf Hst HQpost".
    iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow _ _ _ _ _ false with "[$Hst Hf HQpost]"); [exact Hthis|].
    iIntros "Hst". cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tbool (this ,, _field (Field cls (field_name.Id fnm)))) with "Hf") as "#Href".
    iSplitR; [iExact "Href"|].
    iEval (rewrite primR_anyR) in "Hf".
    iFrame "Hf".
    iIntros "Hnew".
    iDestruct (tptstoR_primR_bool with "Hnew") as "Hnew".
    iApply (ft_nop_seq tu _ _ (ft_nop_id tu) Hft).
    cbn [Kseq Kseq_inner].
    iApply wp_block_fupd_mono.
    iApply Hss. iFrame.
  Qed.

  (** 9h. Flat array cell assignment `this->arr_nm[idx_e] = rhs; ss`: *)
  Lemma wp_block_assign_arr_int (tu : translation_unit) (ρ : region)
      (cls : globname) (arr_nm : PrimString.string) (idx_e rhs : Expr)
      (ss : list Stmt) (K : Kpred)
      (this arr_p : ptr) (qf qs : Qp) (xs : list Z) (idx old_z new_z : Z)
      (P Qpost : mpred) :
    language_version tu = lang_version.Cpp17 ->
    _this ρ = this ->
    decltype.of_expr idx_e = Some Tint ->
    0 <= idx ->
    xs !! Z.to_nat idx = Some old_z ->
    (forall K_r,
       this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
       arr_p |-> arrayR Tint (fun x => primR Tint 1$m (Vint x)) xs **
       this |-> structR cls qs$m ** P **
       (Forall ft_r : FreeTemps.t,
          [| ft_nop tu ft_r |] -*
          this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) -*
          arr_p |-> arrayR Tint (fun x => primR Tint 1$m (Vint x)) xs -*
          this |-> structR cls qs$m -*
          Qpost -* K_r (Vint new_z) ft_r)
       |-- wp_operand tu ρ rhs K_r) ->
    (forall K_i,
       Qpost **
       (Forall ft_i : FreeTemps.t, [| ft_nop tu ft_i |] -* Qpost -* K_i (Vint idx) ft_i)
       |-- wp_operand tu ρ idx_e K_i) ->
    (this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
     arr_p |-> arrayR Tint (fun x => primR Tint 1$m (Vint x)) (<[Z.to_nat idx := new_z]> xs) **
     this |-> structR cls qs$m ** Qpost |-- wp_block tu ρ ss K) ->
    this ,, _field (Field cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
    arr_p |-> arrayR Tint (fun x => primR Tint 1$m (Vint x)) xs **
    this |-> structR cls qs$m ** P
    |-- wp_block tu ρ
          (Sexpr (Eassign
            (Esubscript
              (Ecast Cl2r
                (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id arr_nm) false (Tptr Tint)))
              idx_e Tint)
            rhs Tint) :: ss) K.
  Proof.
    intros Hver Hthis Hty_i Hge Hlook Hrhs Hidx Hss.
    iIntros "(Hfp & Harr & Hst & HP)".
    rewrite wp_block_unfold.
    iModIntro. iNext. iModIntro.
    iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of is_bf_glvalue].
    iApply wp_lval_assign.
    rewrite Hver /=.
    unfold WPE.Mseq.
    iApply (Hrhs with "[$Hfp $Harr $Hst $HP]").
    iIntros (ft_r Hft_r) "Hfp Harr Hst HQpost".
    assert (Hsc :
      subscript_scheme
        (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed cls))) (field_name.Id arr_nm) false (Tptr Tint)))
        idx_e = Some (true, Prvalue, Tint)).
    { unfold subscript_scheme, decltype_of_expr; cbn; rewrite Hty_i; reflexivity. }
    iDestruct (arrayR_write_int arr_p xs idx old_z Hge Hlook with "Harr") as "[Hcell Hclose]".
    iDestruct (observe (reference_to Tint (arr_p .[ Tint ! idx ])) with "Hcell") as "#Href_cell".
    iApply (wp_lval_subscript _ _ _ true Prvalue _ Tint); [exact Hsc|].
    rewrite Hver /=.
    unfold WPE.Mseq, wp_ptr, wp_int.
    iApply (wp_op_field_ptr _ _ _ _ false with "[$Hfp $Hst Hcell Hclose HQpost]"); [exact Hthis|].
    iIntros "Hfp Hst". iExists arr_p. iSplitR; [done|].
    iApply (Hidx with "[$HQpost Hfp Hst Hcell Hclose]").
    iIntros (ft_i Hft_i) "HQpost". iExists idx. iSplitR; [done|].
    cbn [erase_qualifiers]. iSplitR; [iExact "Href_cell"|].
    iEval (rewrite primR_anyR) in "Hcell".
    iFrame "Hcell".
    iIntros "Hnew".
    iDestruct (tptstoR_primR_int with "Hnew") as "Hnew".
    iDestruct ("Hclose" $! new_z with "Hnew") as "Harr".
    iApply (ft_nop_seq tu _ _ (ft_nop_seq tu _ _ Hft_i (ft_nop_id tu)) Hft_r).
    cbn [Kseq Kseq_inner].
    iApply wp_block_fupd_mono.
    iApply Hss. iFrame.
  Qed.

  (** 9i. Void expression statement `e; ss` (e.g., `this->foo(...); ss`): *)
  Lemma wp_block_expr_prval_val (tu : translation_unit) (ρ : region)
      (e : Expr) (ss : list Stmt) (K : Kpred)
      (v : val) (P Qpost : mpred) :
    valcat_of e = Prvalue ->
    is_value_type (type_of e) = true ->
    (forall K_e,
       P ** (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* Qpost -* K_e v ft)
       |-- wp_operand tu ρ e K_e) ->
    (Qpost |-- wp_block tu ρ ss K) ->
    P |-- wp_block tu ρ (Sexpr e :: ss) K.
  Proof.
    intros Hvc Hvt He Hss.
    iIntros "HP".
    rewrite wp_block_unfold.
    iModIntro. iNext. iModIntro.
    iApply wp_expr. iNext.
    unfold wp_discard. rewrite Hvc Hvt.
    iApply (He with "[$HP]").
    iIntros (ft Hft) "HQpost".
    iApply Hft.
    cbn [Kseq Kseq_inner].
    iApply wp_block_fupd_mono.
    iApply (Hss with "HQpost").
  Qed.

  (** 9j. Conditional statement `if (cond) thn else els; ss`: *)
  Lemma wp_block_if (tu : translation_unit) (ρ : region)
      (cond : Expr) (thn els : Stmt) (ss : list Stmt) (K : Kpred)
      (b : bool) (P Qcond : mpred) :
    (forall K_c,
       P ** (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* Qcond -* K_c (Vbool b) ft)
       |-- wp_operand tu ρ cond K_c) ->
    (b = true  -> Qcond |-- wp tu ρ thn (Kseq (wp_block tu ρ ss) K)) ->
    (b = false -> Qcond |-- wp tu ρ els (Kseq (wp_block tu ρ ss) K)) ->
    P |-- wp_block tu ρ (Sif None None cond thn els :: ss) K.
  Proof.
    intros Hcond Hthn Hels.
    iIntros "HP".
    rewrite wp_block_unfold.
    iModIntro. iNext. iModIntro.
    iApply wp_if. cbn [pre_stmt]. iNext.
    unfold wp_test.
    iApply (Hcond with "[$HP]").
    iIntros (ft Hft) "HQcond". cbn [is_true].
    iApply Hft.
    destruct b.
    - iDestruct (Hthn eq_refl with "HQcond") as "Hwp".
      iApply (wp_frame with "[] Hwp"); [reflexivity|].
      iIntros (rt); destruct rt; simpl; [iIntros "H"; iApply (wp_block_fupd_mono with "H") | by iIntros "$"..].
    - iDestruct (Hels eq_refl with "HQcond") as "Hwp".
      iApply (wp_frame with "[] Hwp"); [reflexivity|].
      iIntros (rt); destruct rt; simpl; [iIntros "H"; iApply (wp_block_fupd_mono with "H") | by iIntros "$"..].
  Qed.

  Lemma wp_skip_seq (tu : translation_unit) (ρ : region)
      (ss : list Stmt) (K : Kpred) (P : mpred) :
    (P |-- wp_block tu ρ ss K) ->
    P |-- wp tu ρ Sskip (Kseq (wp_block tu ρ ss) K).
  Proof.
    intros Hss. iIntros "HP".
    unfold Sskip. iApply wp_seq. rewrite wp_block_unfold.
    iModIntro. iNext. iModIntro. simpl.
    iApply (Hss with "HP").
  Qed.

  (** 9k. Finite-fuel `while` loop statement `while (test) (Sseq body_ss); ss`
      with ZERO `iLöb`! *)
  Lemma wp_block_while_fuel (tu : translation_unit) (ρ : region)
      (test : Expr) (body_ss ss : list Stmt) (K : Kpred)
      (I : nat -> mpred) (fuel : nat) :
    (I 0%nat |--
       wp_operand tu ρ test (fun v ft =>
         [| v = Vbool false /\ ft_nop tu ft |] ** wp_block tu ρ ss K)) ->
    (forall n : nat,
       I (S n) |--
       wp_operand tu ρ test (fun v ft =>
         Exists b : bool,
           [| v = Vbool b /\ ft_nop tu ft |] **
           if b
           then wp_block tu ρ body_ss (Kloop (|> I n) (Kseq (wp_block tu ρ ss) K))
           else wp_block tu ρ ss K)) ->
    I fuel |-- wp_block tu ρ (Swhile None test (Sseq body_ss) :: ss) K.
  Proof.
    intros H0 Hstep.
    assert (Hu0 :
      I 0%nat |-- while_unroll tu ρ None test (Sseq body_ss)
                    (Kloop False%I (Kseq (wp_block tu ρ ss) K))).
    { iIntros "HI0".
      unfold while_unroll. iApply wp_if. cbn [pre_stmt]. iNext. unfold wp_test.
      iDestruct (H0 with "HI0") as "Hop".
      iApply (wp_operand_frame with "[] Hop"); [reflexivity|].
      iIntros (v ft) "[[-> %Hft] Hss]". simpl.
      iApply Hft. iApply wp_break. iNext. simpl. iExact "Hss". }
    assert (Hus :
      forall n : nat,
        I (S n) |-- while_unroll tu ρ None test (Sseq body_ss)
                      (Kloop (|> I n) (Kseq (wp_block tu ρ ss) K))).
    { intros n. iIntros "HIn".
      unfold while_unroll. iApply wp_if. cbn [pre_stmt]. iNext. unfold wp_test.
      iDestruct (Hstep n with "HIn") as "Hop".
      iApply (wp_operand_frame with "[] Hop"); [reflexivity|].
      iIntros (v ft) "(%b & [-> %Hft] & Hbr)".
      destruct b; simpl; iApply Hft.
      - iApply wp_seq. iExact "Hbr".
      - iApply wp_break. iNext. simpl. iExact "Hbr". }
    rewrite wp_block_unfold.
    iIntros "HI !> !>".
    iDestruct (wp_while_fuel tu ρ None test (Sseq body_ss) I (Kseq (wp_block tu ρ ss) K) Hu0 Hus fuel with "HI") as "Hw".
    iApply (wp_frame with "[] Hw"); [reflexivity|].
    iIntros (rt); destruct rt; simpl; [iIntros "H"; iApply (wp_block_fupd_mono with "H") | by iIntros "$"..].
  Qed.

  (** 9l. Return statements (`return;`, `return int_e;`, `return bool_e;`): *)
  Lemma wp_block_return_void (tu : translation_unit) (ρ : region)
      (ss : list Stmt) (K : Kpred) :
    drop_qualifiers (get_return_type ρ) = Tvoid ->
    K ReturnVoid |-- wp_block tu ρ (Sreturn None :: ss) K.
  Proof.
    intros Hrty.
    rewrite wp_block_unfold.
    iIntros "HK !> !> !>".
    iApply wp_return_void; [exact Hrty|].
    iNext. cbn [Kseq Kseq_inner].
    setoid_rewrite monPred_at_fupd. iModIntro. iExact "HK".
  Qed.

  Lemma wp_block_return_int (tu : translation_unit) (ρ : region)
      (e : Expr) (ss : list Stmt) (K : Kpred)
      (z : Z) (P : mpred) :
    get_return_type ρ = Tint ->
    type_of e = Tint ->
    (forall K_e,
       P **
       (Forall ft : FreeTemps.t,
          [| ft_nop tu ft |] -*
          (Forall rp : ptr, rp |-> primR Tint 1$m (Vint z) -* K (ReturnVal rp)) -*
          K_e (Vint z) ft)
       |-- wp_operand tu ρ e K_e) ->
    P |-- wp_block tu ρ (Sreturn (Some e) :: ss) K.
  Proof.
    intros Hrty Hty He.
    iIntros "HP".
    rewrite wp_block_unfold.
    iModIntro. iNext. iModIntro.
    iApply wp_return. rewrite Hrty.
    iIntros (rp).
    iApply wp_initialize_unqualified_intro_val;
      [unfold can_init; rewrite Hty; reflexivity | reflexivity | reflexivity |].
    simpl.
    iApply (He with "[$HP]").
    iIntros (ft Hft) "HK Hfuzz".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hfuzz".
    iApply Hft. iNext. cbn [Kseq Kseq_inner].
    setoid_rewrite monPred_at_fupd. iModIntro.
    iApply ("HK" with "Hfuzz").
  Qed.

  Lemma wp_block_return_bool (tu : translation_unit) (ρ : region)
      (e : Expr) (ss : list Stmt) (K : Kpred)
      (b : bool) (P : mpred) :
    get_return_type ρ = Tbool ->
    type_of e = Tbool ->
    (forall K_e,
       P **
       (Forall ft : FreeTemps.t,
          [| ft_nop tu ft |] -*
          (Forall rp : ptr, rp |-> primR Tbool 1$m (Vbool b) -* K (ReturnVal rp)) -*
          K_e (Vbool b) ft)
       |-- wp_operand tu ρ e K_e) ->
    P |-- wp_block tu ρ (Sreturn (Some e) :: ss) K.
  Proof.
    intros Hrty Hty He.
    iIntros "HP".
    rewrite wp_block_unfold.
    iModIntro. iNext. iModIntro.
    iApply wp_return. rewrite Hrty.
    iIntros (rp).
    iApply wp_initialize_unqualified_intro_val;
      [unfold can_init; rewrite Hty; reflexivity | reflexivity | reflexivity |].
    simpl.
    iApply (He with "[$HP]").
    iIntros (ft Hft) "HK Hfuzz".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hfuzz".
    iApply Hft. iNext. cbn [Kseq Kseq_inner].
    setoid_rewrite monPred_at_fupd. iModIntro.
    iApply ("HK" with "Hfuzz").
  Qed.

  (** Also provide `ft_nop` variants of `wp_op_mcall0` and `wp_op_mcall1` for
      uniform composition with `wp_block_decl_*` and `wp_block_expr_prval_val`: *)
  Lemma wp_op_mcall0_ft (tu : translation_unit) (ρ : region)
      (cls : globname) (fn : obj_name) (m : Method) (rk : RetKind)
      (this : ptr) (qs : Qp)
      (P Qpost : mpred) K :
    language_version tu = lang_version.Cpp17 ->
    _this ρ = this ->
    tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite (rk_type rk) []))) ->
    is_Some m.(m_body) ->
    (forall Qm : ptr -> epred,
       this |-> structR cls qs$m ** P **
       (Forall rp : ptr,
          Qpost -*
          rp |-> primR (rk_type rk) 1$m (rk_val rk) -*
          Qm rp)
       |-- wp_method tu m [this] Qm) ->
    denoteModule tu **
    this |-> structR cls qs$m ** P **
    (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* Qpost -* K (rk_val rk) ft)
    |-- wp_operand tu ρ
          (Emember_call true
            (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite (rk_type rk) [])))
            (Ethis (Tptr (Tnamed cls))) []) K.
  Proof.
    intros Hver Hthis Hsym Hty_eq Hbdy Hmwp.
    iIntros "(#Hmod & Hst & HP & HK)".
    iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall. rewrite Hver. iIntros "_". simpl.
    iApply (wp_this_read_arrow _ _ _ _ _ false with "[$Hst HP HK]"); [exact Hthis|].
    iIntros "Hst". simpl.
    iNext.
    iApply (denoteModule_wp_mfptr tu fn m cls (rk_type rk) [] [this]
              with "[$Hmod Hst HP HK]");
      [exact Hsym | exact Hty_eq | exact Hbdy |].
    iApply (Hmwp with "[$Hst $HP HK]").
    iIntros (rp) "HQpost Hrp".
    iApply interp_intro_id.
    rewrite operand_receive.unlock.
    iExists (rk_val rk).
    iDestruct (rk_primR_fuzzy rk rp with "Hrp") as "Hrp".
    destruct rk as [| z | b]; simpl;
      (iSplitL "Hrp";
       [iExact "Hrp" |
        iApply ("HK" with "[%] HQpost");
        exact (ft_nop_seq tu _ _ (ft_nop_id tu) (ft_nop_id tu))]).
  Qed.

  Lemma wp_op_mcall1_ft (tu : translation_unit) (ρ : region)
      (cls : globname) (fn : obj_name) (m : Method)
      (ak1 : ArgKind) (rk : RetKind) (e1 : Expr)
      (this : ptr) (qs : Qp)
      (P Qpost : mpred) K :
    language_version tu = lang_version.Cpp17 ->
    _this ρ = this ->
    tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite (rk_type rk) [ak_type ak1]))) ->
    is_Some m.(m_body) ->
    type_of e1 = ak_type ak1 ->
    (forall K1,
       P ** (Forall ft1 : FreeTemps.t, [| ft_nop tu ft1 |] -* P -* K1 (ak_val ak1) ft1)
       |-- wp_operand tu ρ e1 K1) ->
    (forall (p1 : ptr) (Qm : ptr -> epred),
       this |-> structR cls qs$m **
       p1 |-> primR (ak_type ak1) 1$m (ak_val ak1) **
       P **
       (Forall rp : ptr,
          p1 |-> primR (ak_type ak1) 1$m (ak_val ak1) -*
          Qpost -*
          rp |-> primR (rk_type rk) 1$m (rk_val rk) -*
          Qm rp)
       |-- wp_method tu m [this; p1] Qm) ->
    denoteModule tu **
    this |-> structR cls qs$m ** P **
    (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* Qpost -* K (rk_val rk) ft)
    |-- wp_operand tu ρ
          (Emember_call true
            (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite (rk_type rk) [ak_type ak1])))
            (Ethis (Tptr (Tnamed cls))) [e1]) K.
  Proof.
    intros Hver Hthis Hsym Hty_eq Hbdy Ht1 He1 Hmwp.
    iIntros "(#Hmod & Hst & HP & HK)".
    iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall. rewrite Hver. iIntros "_".
    rewrite (as_func_norm_1 rk ak1).
    unfold wp_args. cbn [check_arity setup_args split_at length combine map app eval evaluation_order.order_of evaluation_order.since_cpp17].
    iApply (wp_this_read_arrow _ _ _ _ _ false with "[$Hst HP HK]"); [exact Hthis|].
    iIntros "Hst". unfold WPE.nd_seqs. cbn [length WPE.nd_seqs'].
    iIntros (pre post q Heq).
    destruct pre as [|x0 [|x1 ?]]; inversion Heq; subst post q; simpl.
    iApply (wp_arg_read_single tu ρ ak1 e1 P with "[$HP Hst HK]"); [exact Ht1 | exact He1 |].
    iIntros (p1 ft1 Hft1) "Hp1 HP".
    assert (Hed :
      FreeTemps.seqs_rev (early_destroy tu (zip_with (fun '(ty, _) p => (ty, p)) [(ak_type ak1, e1)] [p1])) =
      (FreeTemps.delete None (ak_type ak1) p1 >*> FreeTemps.id)%free).
    { destruct ak1; reflexivity. }
    cbn [split_at app]; cbv beta iota zeta.
    iNext.
    iApply (denoteModule_wp_mfptr tu fn m cls (rk_type rk) [ak_type ak1] [this; p1]
              with "[$Hmod Hst Hp1 HP HK]");
      [exact Hsym | exact Hty_eq | exact Hbdy |].
    iApply (Hmwp p1 with "[$Hst $Hp1 $HP HK]").
    iIntros (rp) "Hp1 HQpost Hrp".
    rewrite Hed.
    iApply interp_intro_seq.
    iApply interp_intro_delete.
    iApply (ak_destroy_val tu ak1 p1). iFrame "Hp1".
    iApply interp_intro_id.
    rewrite operand_receive.unlock.
    iExists (rk_val rk).
    iDestruct (rk_primR_fuzzy rk rp with "Hrp") as "Hrp".
    destruct rk as [| zr | br]; simpl;
      (iSplitL "Hrp";
       [iExact "Hrp" |
        iApply ("HK" with "[%] HQpost");
        exact (ft_nop_seq tu _ _ (ft_nop_seq tu _ _ (ft_nop_id tu) Hft1) (ft_nop_id tu))]).
  Qed.

  (* ======================================================================== *)
  (** ** 10. Method Body Entry Combinators (`wp_method` + `wp_models`)        *)
  (* ======================================================================== *)

  (** Standard method exit continuation wrapping `Kreturn QM (fun x => |> Q x)`
      together with `[| not_nrvo rt |]` so `Kdel_int` / `Kdel_bool` clean up
      any enclosing local variables automatically on `Normal`, `ReturnVoid`,
      and `ReturnVal` exits! *)
  Definition Kmeth (Q : ptr -> epred) : Kpred :=
    KP (fun rt =>
      [| not_nrvo rt |] **
      Kreturn_inner QM (fun x => |> Q x) rt).

  Lemma Kmeth_to_Kcleanup (tu : translation_unit) (Q : ptr -> epred) (rt : ReturnType) :
    Kmeth Q rt |-- Kcleanup tu [] (Kreturn QM (fun x => |> Q x)) rt.
  Proof.
    unfold Kmeth, Kcleanup, Kat_exit, wp_make_mutables, Kreturn; simpl.
    iIntros "[_ HK]". iExact "HK".
  Qed.

  Lemma Kmeth_void_normal (Q : ptr -> epred) (Qpost : mpred) :
    Qpost ** (Forall rp : ptr, Qpost -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- Kmeth Q Normal.
  Proof.
    unfold Kmeth; simpl.
    iIntros "[HQpost HQ]".
    iSplitR; [done|].
    iIntros (rp) "Hrp !>".
    iApply ("HQ" with "HQpost Hrp").
  Qed.

  Lemma Kmeth_void_ret (Q : ptr -> epred) (Qpost : mpred) :
    Qpost ** (Forall rp : ptr, Qpost -* rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- Kmeth Q ReturnVoid.
  Proof.
    unfold Kmeth; simpl.
    iIntros "[HQpost HQ]".
    iSplitR; [done|].
    iIntros (rp) "Hrp !>".
    iApply ("HQ" with "HQpost Hrp").
  Qed.

  Lemma Kmeth_val_ret (Q : ptr -> epred) (rp : ptr) :
    Q rp |-- Kmeth Q (ReturnVal rp).
  Proof.
    unfold Kmeth; simpl.
    iIntros "HQ". iSplitR; [done | iNext; iExact "HQ"].
  Qed.

  (** 0-argument method entry (extracts `denoteModule tu` via `wp_models`!): *)
  Lemma wp_method_block0 (tu : translation_unit) (cls : globname)
      (qual : type_qualifiers) (rty : type) (ss : list Stmt)
      (this : ptr) (P : mpred) (Q : ptr -> epred) :
    take_qualifiers rty = QM ->
    (denoteModule tu ** P |--
       wp_block tu (Remp (Some this) None rty) ss (Kmeth Q)) ->
    P |-- wp_method tu
            (Build_Method rty cls qual [] CC_C Ar_Definite exception_spec.MayThrow
               (Some (UserDefined (Sseq ss))))
            [this] Q.
  Proof.
    intros Hrq Hblk.
    iIntros "HP".
    iApply wp_method_intro. cbn [m_body m_arity m_params m_return bind_vars].
    rewrite Hrq. iNext.
    iApply wp_models. iIntros "#Hmod".
    iApply wp_seq.
    iDestruct (Hblk with "[$Hmod $HP]") as "Hb".
    iApply (wp_block_frame with "[] Hb").
    iIntros (rt). iApply Kmeth_to_Kcleanup.
  Qed.

  (** 1-argument non-const (`Tint` or `Tbool`) method entry: *)
  Lemma wp_method_block1 (tu : translation_unit) (cls : globname)
      (qual : type_qualifiers) (rty : type)
      (x1 : ident) (ak1 : ArgKind) (ss : list Stmt)
      (this p1 : ptr) (P : mpred) (Q : ptr -> epred) :
    take_qualifiers rty = QM ->
    (denoteModule tu ** P |--
       wp_block tu (Rbind x1 p1 (Remp (Some this) None rty)) ss (Kmeth Q)) ->
    P |-- wp_method tu
            (Build_Method rty cls qual [(x1, ak_type ak1)] CC_C Ar_Definite exception_spec.MayThrow
               (Some (UserDefined (Sseq ss))))
            [this; p1] Q.
  Proof.
    intros Hrq Hblk.
    iIntros "HP".
    iApply wp_method_intro.
    destruct ak1; cbn [m_body m_arity m_params m_return bind_vars ak_type decompose_type q_const];
      rewrite Hrq; iNext;
      iApply wp_models; iIntros "#Hmod";
      iApply wp_seq;
      iDestruct (Hblk with "[$Hmod $HP]") as "Hb";
      iApply (wp_block_frame with "[] Hb");
      iIntros (rt); iApply Kmeth_to_Kcleanup.
  Qed.

  (** 2-argument non-const (`Tint` or `Tbool`) method entry: *)
  Lemma wp_method_block2 (tu : translation_unit) (cls : globname)
      (qual : type_qualifiers) (rty : type)
      (x1 x2 : ident) (ak1 ak2 : ArgKind) (ss : list Stmt)
      (this p1 p2 : ptr) (P : mpred) (Q : ptr -> epred) :
    take_qualifiers rty = QM ->
    (denoteModule tu ** P |--
       wp_block tu (Rbind x2 p2 (Rbind x1 p1 (Remp (Some this) None rty))) ss (Kmeth Q)) ->
    P |-- wp_method tu
            (Build_Method rty cls qual [(x1, ak_type ak1); (x2, ak_type ak2)]
               CC_C Ar_Definite exception_spec.MayThrow
               (Some (UserDefined (Sseq ss))))
            [this; p1; p2] Q.
  Proof.
    intros Hrq Hblk.
    iIntros "HP".
    iApply wp_method_intro.
    destruct ak1, ak2; cbn [m_body m_arity m_params m_return bind_vars ak_type decompose_type q_const];
      rewrite Hrq; iNext;
      iApply wp_models; iIntros "#Hmod";
      iApply wp_seq;
      iDestruct (Hblk with "[$Hmod $HP]") as "Hb";
      iApply (wp_block_frame with "[] Hb");
      iIntros (rt); iApply Kmeth_to_Kcleanup.
  Qed.

  (** 3-argument non-const (`Tint` or `Tbool`) method entry: *)
  Lemma wp_method_block3 (tu : translation_unit) (cls : globname)
      (qual : type_qualifiers) (rty : type)
      (x1 x2 x3 : ident) (ak1 ak2 ak3 : ArgKind) (ss : list Stmt)
      (this p1 p2 p3 : ptr) (P : mpred) (Q : ptr -> epred) :
    take_qualifiers rty = QM ->
    (denoteModule tu ** P |--
       wp_block tu (Rbind x3 p3 (Rbind x2 p2 (Rbind x1 p1 (Remp (Some this) None rty)))) ss (Kmeth Q)) ->
    P |-- wp_method tu
            (Build_Method rty cls qual [(x1, ak_type ak1); (x2, ak_type ak2); (x3, ak_type ak3)]
               CC_C Ar_Definite exception_spec.MayThrow
               (Some (UserDefined (Sseq ss))))
            [this; p1; p2; p3] Q.
  Proof.
    intros Hrq Hblk.
    iIntros "HP".
    iApply wp_method_intro.
    destruct ak1, ak2, ak3; cbn [m_body m_arity m_params m_return bind_vars ak_type decompose_type q_const];
      rewrite Hrq; iNext;
      iApply wp_models; iIntros "#Hmod";
      iApply wp_seq;
      iDestruct (Hblk with "[$Hmod $HP]") as "Hb";
      iApply (wp_block_frame with "[] Hb");
      iIntros (rt); iApply Kmeth_to_Kcleanup.
  Qed.

End BrickCombinators.
