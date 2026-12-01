(*
 * Layer 2: Machine-Checked BRiCk Verification of CaDiCaL Local Search,
 *          Lucky Phases, Warmup, Rephasing, & Non-Witness Model Flipping
 *          (`SearchLocalProof.v`)
 *
 * Proves total-correctness separation-logic (`wp_method inc_tu`) specifications
 * over the C++17 AST of `src/incremental_kernel.cpp` (lines 4026–4615) for:
 *   1. `IncrementalKernel::check_candidate_phases_sat()` (`wp_inc_check_candidate_phases_sat`)
 *   2. `IncrementalKernel::check_phases_orig_sat()`      (`wp_inc_check_phases_orig_sat`)
 *   3. `IncrementalKernel::commit_phases_as_model()`     (`wp_inc_commit_phases_as_model`)
 *   4. `IncrementalKernel::lucky_phases()`               (`wp_inc_lucky_phases`)
 *   5. `IncrementalKernel::warmup_round()`               (`wp_inc_warmup_round`)
 *   6. `IncrementalKernel::walk_round()`                 (`wp_inc_walk_round`)
 *   7. `IncrementalKernel::rephase_round()`              (`wp_inc_rephase_round`)
 *   8. `IncrementalKernel::flippable_lit(int)`           (`wp_inc_flippable_lit` & `wp_inc_flippable_lit_rep`)
 *   9. `IncrementalKernel::flip_lit(int)`                (`wp_inc_flip_lit` & `wp_inc_flip_lit_rep`)
 *
 * Zero axioms, zero `Admitted`, zero `Abort`, zero `iLöb`: every C++ `while`
 * loop is proved by finite-fuel structural induction (`wp_block_while_fuel` /
 * `wp_block_while_brk`).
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
  SatModel CdclModel InprocessingModel TerminationModel
  AdvancedInprocModel IncrementalModel.
From CaDiCaLVerif.iface Require Import
  CoreIfaces KernelIface InprocessingIface IncrementalIface.
From CaDiCaLVerif.ast Require Import cadical_core_cpp cadical_inc_cpp.
From CaDiCaLVerif.cadical Require Import
  VarWatchProof BrickTac KernelArena TrailProof ArenaExtendProof
  CdclCoreProof InprocBaseProof InprocProof IncBrickTac IncArenaProof.

Section SearchLocalShim.
  Context `{Σ : cpp_logic} {σ : genv}.
  #[local] Abbreviation _field := (@o_field σ).
  Lemma sl_wp_if_r_inc (ρ : region)
      (cond : Expr) (thn els : Stmt) (K' : Kpred)
      (b : bool) (P : mpred) :
    (forall K_c,
       P ** (Forall ft : FreeTemps.t, [| ft_nop inc_tu ft |] -* P -* K_c (Vbool b) ft)
       |-- wp_operand inc_tu ρ cond K_c) ->
    P **
    bi_and ([| b = true  |] -* P -* wp inc_tu ρ thn K')
           ([| b = false |] -* P -* wp inc_tu ρ els K')
    |-- wp inc_tu ρ (Sif None None cond thn els) K'.
  Proof.
    intros Hc. iIntros "[HP Hbr]".
    iApply wp_if. cbn [pre_stmt]. iNext. unfold wp_test.
    iApply (Hc with "[$HP Hbr]").
    iIntros (ft Hft) "HP". cbn [is_true]. iApply Hft.
    destruct b.
    - iDestruct "Hbr" as "[Ht _]". iApply ("Ht" $! eq_refl with "HP").
    - iDestruct "Hbr" as "[_ He]". iApply ("He" $! eq_refl with "HP").
  Qed.

  Lemma sl_wp_if_seq_r_inc (ρ : region)
      (cond : Expr) (thn_ss els_ss ss : list Stmt) (K : Kpred)
      (b : bool) (P : mpred) :
    (forall K_c,
       P ** (Forall ft : FreeTemps.t, [| ft_nop inc_tu ft |] -* P -* K_c (Vbool b) ft)
       |-- wp_operand inc_tu ρ cond K_c) ->
    P **
    bi_and ([| b = true  |] -* P -* wp_block inc_tu ρ thn_ss (Kseq (wp_block inc_tu ρ ss) K))
           ([| b = false |] -* P -* wp_block inc_tu ρ els_ss (Kseq (wp_block inc_tu ρ ss) K))
    |-- wp inc_tu ρ (Sif None None cond (Sseq thn_ss) (Sseq els_ss)) (Kseq (wp_block inc_tu ρ ss) K).
  Proof.
    intros Hc. iIntros "[HP Hbr]".
    iApply (sl_wp_if_r_inc ρ cond (Sseq thn_ss) (Sseq els_ss) (Kseq (wp_block inc_tu ρ ss) K) b P Hc with "[$HP Hbr]").
    iSplit.
    - iDestruct "Hbr" as "[Ht _]". iIntros (Hb) "HP". iApply wp_seq. iApply ("Ht" $! Hb with "HP").
    - iDestruct "Hbr" as "[_ He]". iIntros (Hb) "HP". iApply wp_seq. iApply ("He" $! Hb with "HP").
  Qed.

  Lemma sl_wp_if_then_r_inc (ρ : region)
      (cond : Expr) (thn_ss ss : list Stmt) (K : Kpred)
      (b : bool) (P : mpred) :
    (forall K_c,
       P ** (Forall ft : FreeTemps.t, [| ft_nop inc_tu ft |] -* P -* K_c (Vbool b) ft)
       |-- wp_operand inc_tu ρ cond K_c) ->
    P **
    bi_and ([| b = true  |] -* P -* wp_block inc_tu ρ thn_ss (Kseq (wp_block inc_tu ρ ss) K))
           ([| b = false |] -* P -* wp_block inc_tu ρ ss K)
    |-- wp inc_tu ρ (Sif None None cond (Sseq thn_ss) (Sseq [])) (Kseq (wp_block inc_tu ρ ss) K).
  Proof.
    intros Hc. iIntros "[HP Hbr]".
    iApply (sl_wp_if_seq_r_inc ρ cond thn_ss [] ss K b P Hc with "[$HP Hbr]").
    iSplit.
    - iDestruct "Hbr" as "[Ht _]". iExact "Ht".
    - iDestruct "Hbr" as "[_ He]". iIntros (Hb) "HP".
      iApply wp_block_nil. iApply Kseq_elim_normal. iApply ("He" $! Hb with "HP").
  Qed.

  Lemma sl_wp_block_if_elif_r_inc (ρ : region)
      (c1 : Expr) (thn1 : list Stmt) (els : Stmt) (ss : list Stmt) (K : Kpred)
      (b1 : bool) (P1 : mpred) :
    (forall K_c,
       P1 ** (Forall ft : FreeTemps.t, [| ft_nop inc_tu ft |] -* P1 -* K_c (Vbool b1) ft)
       |-- wp_operand inc_tu ρ c1 K_c) ->
    P1 **
    bi_and ([| b1 = true  |] -* P1 -* wp_block inc_tu ρ thn1 (Kseq (wp_block inc_tu ρ ss) K))
           ([| b1 = false |] -* P1 -* wp inc_tu ρ els (Kseq (wp_block inc_tu ρ ss) K))
    |-- wp_block inc_tu ρ (Sif None None c1 (Sseq thn1) els :: ss) K.
  Proof.
    intros Hc1.
    set (B := bi_and ([| b1 = true  |] -* P1 -* wp_block inc_tu ρ thn1 (Kseq (wp_block inc_tu ρ ss) K))
                     ([| b1 = false |] -* P1 -* wp inc_tu ρ els (Kseq (wp_block inc_tu ρ ss) K))).
    apply (wp_block_if inc_tu ρ c1 (Sseq thn1) els ss K b1 (P1 ** B) (P1 ** B)).
    - intros Kc. iIntros "[[HP1 Hbr] HKc]".
      iApply (Hc1 with "[$HP1 Hbr HKc]").
      iIntros (ft Hft) "HP1". iApply ("HKc" with "[%] [$HP1 $Hbr]"); exact Hft.
    - intros Hb. unfold B. iIntros "[HP1 [Ht _]]". iApply wp_seq. iApply ("Ht" $! Hb with "HP1").
    - intros Hb. unfold B. iIntros "[HP1 [_ He]]". iApply ("He" $! Hb with "HP1").
  Qed.
  Lemma sl_wp_stmt_set_k_field_int_const (ρ : region)
      (fnm : PrimString.string) (ss : list Stmt) (K : Kpred)
      (this kp : ptr) (qfk qs qks : Qp) (old_z new_z : Z) :
    _this ρ = this ->
    int_bound new_z ->
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    kp ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tint 1$m (Vint old_z) **
    (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
     this |-> structR inc_cls qs$m -*
     kp |-> structR kernel_cls qks$m -*
     kp ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tint 1$m (Vint new_z) -*
     wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Eassign (Emember true k_expr (field_name.Id fnm) false Tint)
                          (Eint new_z Tint) Tint) :: ss) K.
  Proof.
    intros Hth Hnb. iIntros "(Hk & Hst & Hkst & Hf & Hnext)".
    iApply (wp_block_assign_k_field_int_r inc_tu ρ fnm _ ss K this kp qfk qs qks old_z new_z emp
              with "[$Hk $Hst $Hkst $Hf Hnext]");
      [exact cadical_inc_tu_cpp17 | exact Hth | intros ?; apply wp_op_int_ft; exact Hnb |].
    iSplitR; [done|].
    iIntros "Hk Hst Hkst Hf _". iApply ("Hnext" with "Hk Hst Hkst Hf").
  Qed.
  Lemma sl_wp_stmt_set_k_arr_vars_inc (ρ : region)
      (arr_nm : PrimString.string) (idx_nm rhs_nm : ident)
      (ss : list Stmt) (K : Kpred)
      (this kp arr_p idx_p rhs_p : ptr) (qfk qs qks qf qi qr : Qp)
      (xs : list Z) (idx old_z new_z : Z) :
    _this ρ = this -> _local ρ idx_nm = idx_p -> _local ρ rhs_nm = rhs_p ->
    0 <= idx -> xs !! Z.to_nat idx = Some old_z ->
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    kp ,, _field (Field kernel_cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
    int_arrR 1 arr_p xs **
    idx_p |-> primR Tint qi$m (Vint idx) **
    rhs_p |-> primR Tint qr$m (Vint new_z) **
    (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
     this |-> structR inc_cls qs$m -*
     kp |-> structR kernel_cls qks$m -*
     kp ,, _field (Field kernel_cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) -*
     int_arrR 1 arr_p (<[Z.to_nat idx := new_z]> xs) -*
     idx_p |-> primR Tint qi$m (Vint idx) -*
     rhs_p |-> primR Tint qr$m (Vint new_z) -*
     wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Eassign
            (Esubscript
              (Ecast Cl2r (Emember true k_expr (field_name.Id arr_nm) false (Tptr Tint)))
              (Ecast Cl2r (Evar idx_nm Tint)) Tint)
            (Ecast Cl2r (Evar rhs_nm Tint)) Tint) :: ss) K.
  Proof.
    intros Hth Hli Hlr Hge Hlook.
    unfold int_arrR.
    iIntros "(Hk & Hst & Hkst & Hfp & Harr & Hidx & Hrhs & Hnext)".
    iApply (wp_block_assign_k_arr_int_r inc_tu ρ arr_nm
              (Ecast Cl2r (Evar idx_nm Tint)) (Ecast Cl2r (Evar rhs_nm Tint)) ss K
              this kp arr_p qfk qs qks qf xs idx old_z new_z
              (idx_p |-> primR Tint qi$m (Vint idx) ** rhs_p |-> primR Tint qr$m (Vint new_z))
              with "[$Hk $Hst $Hkst $Hfp $Harr $Hidx $Hrhs Hnext]");
      [exact cadical_inc_tu_cpp17 | exact Hth | reflexivity | exact Hge | exact Hlook | |
       intros Ki; apply (wp_op_local_int_ft inc_tu ρ idx_nm idx_p qi idx _); exact Hli |
       iIntros "Hk Hst Hkst Hfp Harr [Hidx Hrhs]";
       iApply ("Hnext" with "Hk Hst Hkst Hfp Harr Hidx Hrhs")].
    intros Kr. iIntros "[(Hk & Hst & Hkst & Hfp & Harr & [Hidx Hrhs]) HKr]".
    iApply (wp_op_local_int with "[$Hrhs Hk Hst Hkst Hfp Harr Hidx HKr]"); [exact Hlr|].
    iIntros "Hrhs".
    iApply ("HKr" with "[%] [$Hk $Hst $Hkst $Hfp $Harr $Hidx $Hrhs]"); exact (ft_nop_id inc_tu).
  Qed.

  (** `int cur = this->k->val(lit_nm);` *)
  Lemma sl_wp_decl_k_val (ρ : region)
      (cur_nm lit_nm : ident) (ss : list Stmt) (K : Kpred)
      (this kp lit_p : ptr) (qfk qs qks qc ql : Qp)
      (num_clauses lit : Z) (c0 : CoreData) :
    cur_nm <> lit_nm ->
    _this ρ = this ->
    _local ρ lit_nm = lit_p ->
    CoreWF num_clauses c0 ->
    CdclModel.valid_lit_n c0.(kc_max_var) lit ->
    denoteModule inc_tu **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    coreR kp qc c0 **
    lit_p |-> primR Tint ql$m (Vint lit) **
    (Forall cur_p : ptr,
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       this |-> structR inc_cls qs$m -*
       kp |-> structR kernel_cls qks$m -*
       coreR kp qc c0 -*
       lit_p |-> primR Tint ql$m (Vint lit) -*
       cur_p |-> primR Tint 1$m (Vint (assign_of_core c0 lit)) -*
       wp_block inc_tu (Rbind cur_nm cur_p ρ) ss (Kdel_int cur_p K))
    |-- wp_block inc_tu ρ
          (Sdecl [Dvar cur_nm Tint
            (Some (Emember_call true
              (inl (fn_val, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint])))
              k_expr [Ecast Cl2r (Evar lit_nm Tint)]))] :: ss) K.
  Proof.
    intros Hne Hth Hll Hcwf Hvlit.
    iIntros "(#Hmod & Hk & Hst & Hkst & Hcore & Hlit & Hnext)".
    iApply (wp_block_decl_int_m inc_tu ρ cur_nm _ ss K (assign_of_core c0 lit)
              (denoteModule inc_tu **
               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
               this |-> structR inc_cls qs$m **
               kp |-> structR kernel_cls qks$m **
               coreR kp qc c0 **
               lit_p |-> primR Tint ql$m (Vint lit))
              (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
               this |-> structR inc_cls qs$m **
               kp |-> structR kernel_cls qks$m **
               coreR kp qc c0 **
               lit_p |-> primR Tint ql$m (Vint lit))
              with "[$Hmod $Hk $Hst $Hkst $Hcore $Hlit Hnext]"); [reflexivity| |].
    - intros addr Kop.
      iIntros "[(#Hmod & Hk & Hst & Hkst & Hcore & Hlit) HKop]".
      iApply (wp_op_k_core_mcall1_ft (Rbind cur_nm addr ρ) fn_val m_val
                (AKInt lit) (RKInt (assign_of_core c0 lit)) (Ecast Cl2r (Evar lit_nm Tint))
                this kp qfk qs qks
                (lit_p |-> primR Tint ql$m (Vint lit) ** coreR kp qc c0)
                (kp |-> structR kernel_cls qks$m ** coreR kp qc c0 ** lit_p |-> primR Tint ql$m (Vint lit))
                with "[$Hmod $Hk $Hst $Hkst $Hlit $Hcore HKop]");
        [exact Hth | exact m_val_in_inc_tu | reflexivity | eexists; reflexivity | reflexivity |
         intros K1; apply (wp_op_local_int_ft inc_tu _ lit_nm lit_p ql lit _);
           exact (local_Rbind_ne ρ cur_nm lit_nm addr lit_p Hne Hll) | |].
      + intros p1 Qm. iIntros "(Hkst & Hp1 & [Hlit Hcore] & HQm)".
        iApply (wp_m_val kp p1 qks qc 1 num_clauses lit c0 Qm Hcwf Hvlit
                  with "[$Hkst $Hcore $Hp1 Hlit HQm]").
        iIntros (rp) "Hkst Hcore Hp1 Hrp".
        iApply ("HQm" with "Hp1 [$Hkst $Hcore $Hlit] Hrp").
      + iIntros (ft Hft) "Hk Hst (Hkst & Hcore & Hlit)".
        iApply ("HKop" with "[%] [$Hk $Hst $Hkst $Hcore $Hlit]"); exact Hft.
    - iIntros (addr) "(Hk & Hst & Hkst & Hcore & Hlit) Ha".
      iApply ("Hnext" with "Hk Hst Hkst Hcore Hlit Ha").
  Qed.

End SearchLocalShim.
#[local] Lemma sl_ext_entries_chron_nth (e : ExtData) (ei : Z) :
  0 <= ei < e.(ke_num_ext) ->
  ext_entries_chron e !! Z.to_nat ei = Some (ext_entry_at e ei).
Proof.
  intros Hei.
  unfold ext_entries_chron.
  rewrite list_lookup_fmap list_lookup_fmap lookup_seq_lt; [|lia].
  simpl. replace (Z.of_nat (Z.to_nat ei)) with ei by lia. reflexivity.
Qed.

#[local] Lemma sl_DbWF_mono_elim_false (N : Z) (e1 e2 : SatModel.var -> bool) (db : DbData) :
  (forall v, e2 v = false \/ e2 v = e1 v) ->
  DbWF N e1 db ->
  DbWF N e2 db.
Proof.
  intros Hmono Hdb.
  pose proof (dbwf_active _ _ _ Hdb) as Hact_db.
  destruct Hdb. constructor; try assumption.
  intros cid Hcid Hg0.
  destruct (Hact_db cid Hcid Hg0) as [Ha1 [Ha2 [Ha3 Ha4]]].
  refine (conj Ha1 (conj Ha2 (conj Ha3 _))).
  eapply List.Forall_impl; [|exact Ha4].
  intros l [Hvl Hel1]. split; [exact Hvl|].
  destruct (Hmono (SatModel.lit_var l)) as [-> | ->]; [reflexivity | exact Hel1].
Qed.

#[local] Definition sl_idt_backtrack_0 (idt : IncData) (c' : CoreData) : IncData :=
  {| id_ctrl :=
       {| ic_kp              := idt.(id_ctrl).(ic_kp);
          ic_var_cap         := idt.(id_ctrl).(ic_var_cap);
          ic_perm_unsat      := idt.(id_ctrl).(ic_perm_unsat);
          ic_assump_conflict := idt.(id_ctrl).(ic_assump_conflict);
          ic_assump_level    := 0 |};
     id_orig    := idt.(id_orig);
     id_prot    := idt.(id_prot);
     id_query   := idt.(id_query);
     id_scratch := idt.(id_scratch);
     id_kd      :=
       {| kd_core  := c';
          kd_heur  := idt.(id_kd).(kd_heur);
          kd_db    := idt.(id_kd).(kd_db);
          kd_watch := idt.(id_kd).(kd_watch);
          kd_occ   := idt.(id_kd).(kd_occ);
          kd_ext   := idt.(id_kd).(kd_ext) |} |}.

#[local] Lemma sl_active_backtrack_0_preserves_inv
    (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
    (idt : IncData) (c' : CoreData) :
  IncActiveInv F_Added C_pending CB_pending idt ->
  CoreWF idt.(id_kd).(kd_db).(kdb_num_clauses) c' ->
  c'.(kc_max_var) = idt.(id_kd).(kd_core).(kc_max_var) ->
  c'.(kc_unsat)   = idt.(id_kd).(kd_core).(kc_unsat) ->
  c'.(kc_level)   = 0 ->
  c'.(kc_eliminated_vars) = idt.(id_kd).(kd_core).(kc_eliminated_vars) ->
  (forall v : Z, elim_of_core c' v = elim_of_core idt.(id_kd).(kd_core) v) ->
  level0_trail_lits c' = level0_trail_lits idt.(id_kd).(kd_core) ->
  let idt1 := sl_idt_backtrack_0 idt c' in
  IncActiveInv F_Added C_pending CB_pending idt1 /\
  F_irred_of idt1.(id_kd) = F_irred_of idt.(id_kd).
Proof.
  intros Hact Hcwf' Hmv' Hku' Hlvl' Hev' Hel' Hl0' idt1.
  pose proof (iai_kernel _ _ _ _ Hact) as Hkinv0.
  pose proof (cwf_vars_bnd _ _ Hcwf') as HN_b.
  assert (HF_irr : F_irred_of idt1.(id_kd) = F_irred_of idt.(id_kd))
    by (unfold F_irred_of, level0_unit_clauses, idt1, sl_idt_backtrack_0; simpl; rewrite Hl0'; reflexivity).
  assert (HF_ka : F_kernel_active idt1 = F_kernel_active idt)
    by reflexivity.
  assert (Hdb' : DbWF c'.(kc_max_var) (elim_of_core c') idt.(id_kd).(kd_db)).
  { rewrite Hmv'.
    apply (sl_DbWF_mono_elim_false _ (elim_of_core idt.(id_kd).(kd_core)));
      [intros v; right; exact (Hel' v) | exact (kinv_db _ _ Hkinv0)]. }
  assert (Hkinv1 : KernelInv (F_kernel_active idt1) idt1.(id_kd)).
  { rewrite HF_ka.
    constructor; simpl.
    - exact Hcwf'.
    - rewrite Hmv'; exact (kinv_heur _ _ Hkinv0).
    - exact Hdb'.
    - rewrite Hmv'; exact (kinv_watch _ _ Hkinv0).
    - rewrite Hmv'; exact (kinv_occ _ _ Hkinv0).
    - rewrite Hmv'; exact (kinv_ext _ _ Hkinv0).
    - constructor; simpl.
      + rewrite Hku'; exact (ksi_unsat _ _ (kinv_sem _ _ Hkinv0)).
      + intros Hnu'. rewrite Hku' in Hnu'.
        destruct (ksi_active _ _ (kinv_sem _ _ Hkinv0) Hnu') as [Hpre0 [Hent0 _]].
        change (level0_unit_clauses c' ++ active_irred_clauses (kd_db (id_kd idt)))
          with (F_irred_of idt1.(id_kd)).
        rewrite HF_irr.
        refine (conj Hpre0 (conj Hent0 (reason_inv_level0 idt1.(id_kd) Hcwf' Hlvl'))). }
  assert (Hic1 : IncCtrlWF c'.(kc_max_var) idt1.(id_ctrl)).
  { constructor; simpl; [exact (icwf_cap_bnd _ _ (iai_ctrl _ _ _ _ Hact)) | lia]. }
  split; [|exact HF_irr].
  constructor; simpl;
    try exact Hkinv1;
    try (rewrite Hku'; exact (iai_perm_sync _ _ _ _ Hact));
    try exact (iai_synced _ _ _ _ Hact);
    try (rewrite Hlvl'; lia);
    try exact Hic1;
    try (rewrite Hmv'; exact (iai_orig _ _ _ _ Hact));
    try (rewrite Hmv'; exact (iai_prot _ _ _ _ Hact));
    try (rewrite Hmv'; exact (iai_query _ _ _ _ Hact));
    try (rewrite Hmv'; exact (iai_scratch _ _ _ _ Hact));
    try exact (iai_added_sem _ _ _ _ Hact);
    try exact (iai_abuf_sem _ _ _ _ Hact);
    try exact (iai_cbld_sem _ _ _ _ Hact).
  - cbv zeta; simpl; rewrite Hmv' Hku'.
    destruct (iai_prot_cover _ _ _ _ Hact) as [Hp1 [Hp2 [Hp3 [Hp4 Hp5]]]].
    refine (conj Hp1 (conj _ (conj Hp3 (conj Hp4 Hp5)))).
    intros Hpu0 Hnu0 v Hv Hpv; rewrite (Hel' v); exact (Hp2 Hpu0 Hnu0 v Hv Hpv).
  - intros d Hd; lia.
  - cbv zeta; simpl; rewrite Hmv' Hku'.
    intros Hpu0 Hnu0 Hpos.
    change (level0_unit_clauses c' ++ active_irred_clauses (kd_db (id_kd idt)))
      with (F_irred_of idt1.(id_kd)).
    rewrite HF_irr.
    exact (iai_uspi_protected _ _ _ _ Hact Hpu0 Hnu0 Hpos).
  - rewrite Hku'.
    intros Hpu0 Hnu0 Hirr.
    change (level0_unit_clauses c' ++ active_irred_clauses (kd_db (id_kd idt)))
      with (F_irred_of idt1.(id_kd)).
    rewrite HF_irr.
    exact (iai_restore_sem _ _ _ _ Hact Hpu0 Hnu0 Hirr).
Qed.



Open Scope Z_scope.
#[local] Arguments conj {_ _} & _ _.
#[local] Arguments or_introl {_ _} & _.
#[local] Arguments or_intror {_ _} & _.

(* ========================================================================== *)
(** ** 1. Pure Mathematical Lemmas for Phase Evaluation, Model Commit,        *)
(**       WalkSAT / Rephase Arithmetic, & Witness-Disjoint Flipping           *)
(* ========================================================================== *)

Definition phase_val (bphs : list Z) : SatModel.valuation :=
  fun v => 0 <=? z_nth bphs v 1.

Lemma eval_lit_phase_val_pos (bphs : list Z) (lit : Z) :
  0 < lit ->
  SatModel.eval_lit (phase_val bphs) lit = (0 <=? z_nth bphs (Z.abs lit) 1).
Proof.
  intros Hpos.
  unfold SatModel.eval_lit, SatModel.lit_var, phase_val.
  replace (0 <? lit) with true by (symmetry; apply Z.ltb_lt; lia).
  reflexivity.
Qed.

Lemma eval_lit_phase_val_neg (bphs : list Z) (lit : Z) :
  lit < 0 ->
  SatModel.eval_lit (phase_val bphs) lit = (z_nth bphs (Z.abs lit) 1 <? 0).
Proof.
  intros Hneg.
  unfold SatModel.eval_lit, SatModel.lit_var, phase_val.
  replace (0 <? lit) with false by (symmetry; apply Z.ltb_ge; lia).
  destruct (Z.leb_spec 0 (z_nth bphs (Z.abs lit) 1)) as [Hge | Hlt];
    destruct (Z.ltb_spec (z_nth bphs (Z.abs lit) 1) 0) as [Hlt' | Hge'];
    simpl; lia.
Qed.

Lemma z_slice_zero_take (xs : list Z) (n : Z) :
  z_slice xs 0 n = take (Z.to_nat n) xs.
Proof.
  unfold z_slice; simpl; reflexivity.
Qed.

Lemma lookup_Forall_bphs (bphs : list Z) (idx : Z) :
  0 <= idx < Z.of_nat (length bphs) ->
  List.Forall (fun x => x = -1 \/ x = 1) bphs ->
  exists z : Z,
    bphs !! Z.to_nat idx = Some z /\
    z = z_nth bphs idx 1 /\
    (z = -1 \/ z = 1) /\
    int_bound z /\ int_bound (-z).
Proof.
  intros Hidx Hfa.
  destruct (lookup_lt_is_Some_2 bphs (Z.to_nat idx)) as [z Hz]; [lia|].
  pose proof (Forall_lookup_Z _ _ _ _ Hfa Hz) as Hpm.
  exists z. split; [exact Hz|].
  split; [symmetry; exact (z_nth_lookup bphs idx 1 z (proj1 Hidx) Hz)|].
  split; [exact Hpm|].
  unfold int_bound; destruct Hpm as [-> | ->]; lia.
Qed.

Lemma lookup_Forall_int_bound (xs : list Z) (idx d : Z) :
  0 <= idx < Z.of_nat (length xs) ->
  List.Forall int_bound xs ->
  exists z : Z,
    xs !! Z.to_nat idx = Some z /\
    z = z_nth xs idx d /\
    int_bound z.
Proof.
  intros Hidx Hfa.
  destruct (lookup_lt_is_Some_2 xs (Z.to_nat idx)) as [z Hz]; [lia|].
  pose proof (Forall_lookup_Z _ _ _ _ Hfa Hz) as Hib.
  exists z. split; [exact Hz|].
  split; [symmetry; exact (z_nth_lookup xs idx d z (proj1 Hidx) Hz) | exact Hib].
Qed.

Lemma lookup_Forall_01 (xs : list Z) (idx d : Z) :
  0 <= idx < Z.of_nat (length xs) ->
  List.Forall (fun x => x = 0 \/ x = 1) xs ->
  exists z : Z,
    xs !! Z.to_nat idx = Some z /\
    z = z_nth xs idx d /\
    (z = 0 \/ z = 1) /\
    int_bound z.
Proof.
  intros Hidx Hfa.
  destruct (lookup_lt_is_Some_2 xs (Z.to_nat idx)) as [z Hz]; [lia|].
  pose proof (Forall_lookup_Z _ _ _ _ Hfa Hz) as H01.
  exists z. split; [exact Hz|].
  split; [symmetry; exact (z_nth_lookup xs idx d z (proj1 Hidx) Hz)|].
  split; [exact H01 | unfold int_bound; destruct H01 as [-> | ->]; lia].
Qed.

(** Candidate phase satisfaction predicate produced by `check_candidate_phases_sat()`: *)
Definition cand_phases_sat (kd : KernelData) (iq : IncQueryData) (bphs : list Z) : Prop :=
  let V := phase_val bphs in
  (forall idx : Z, 0 <= idx < kd.(kd_core).(kc_trail_sz) ->
     SatModel.eval_lit V (z_nth kd.(kd_core).(l_trail) idx 0) = true) /\
  SatModel.sat_cnf V (F_irred_of kd) /\
  (forall a : Z, In a (assump_list_of iq) -> SatModel.eval_lit V a = true) /\
  (match opt_constraint_of iq with
   | None    => True
   | Some cl => SatModel.sat_clause V cl
   end).

Lemma trail_sat_implies_level0_units_sat (c : CoreData) (V : SatModel.valuation) :
  (forall idx : Z, 0 <= idx < c.(kc_trail_sz) ->
     SatModel.eval_lit V (z_nth c.(l_trail) idx 0) = true) ->
  Z.of_nat (length c.(l_trail)) = c.(kc_max_var) + 1 ->
  0 <= c.(kc_trail_sz) <= c.(kc_max_var) ->
  SatModel.sat_cnf V (level0_unit_clauses c).
Proof.
  intros Htr Hlen Htsz.
  unfold SatModel.sat_cnf, level0_unit_clauses.
  rewrite List.Forall_map. apply List.Forall_forall.
  intros u Hu; cbv beta.
  unfold level0_trail_lits, trail_list in Hu.
  apply filter_In in Hu as [Hu_tr _].
  apply In_iff_lookup in Hu_tr as [i Hi].
  apply lookup_take_Some in Hi as [Hi_lk Hi_lt].
  assert (Hidx : 0 <= Z.of_nat i < c.(kc_trail_sz)) by lia.
  pose proof (Htr (Z.of_nat i) Hidx) as Hev.
  rewrite (z_nth_lookup c.(l_trail) (Z.of_nat i) 0 u ltac:(lia)) in Hev;
    [|rewrite Nat2Z.id; exact Hi_lk].
  unfold SatModel.sat_clause; apply List.Exists_exists.
  exists u; exact (conj (or_introl eq_refl) Hev).
Qed.

Lemma irred_prefix_to_active_irred_sat (db : DbData) (V : SatModel.valuation) :
  0 <= db.(kdb_num_clauses) ->
  (forall cid : Z,
     0 <= cid < db.(kdb_num_clauses) ->
     z_nth db.(l_cl_garb) cid 1 = 0 ->
     z_nth db.(l_cl_red)  cid 1 = 0 ->
     SatModel.sat_clause V (clause_of_db db cid)) ->
  SatModel.sat_cnf V (active_irred_clauses db).
Proof.
  intros Hnc Hpref.
  unfold SatModel.sat_cnf, active_irred_clauses.
  rewrite List.Forall_map. apply List.Forall_forall.
  intros cid Hcid; cbv beta.
  unfold active_irred_cids in Hcid.
  apply filter_In in Hcid as [Hin Hirr].
  unfold clause_irred_b, clause_active_b in Hirr.
  apply andb_true_iff in Hirr as [Hact Hr0].
  apply andb_true_iff in Hact as [Hbnd Hg0].
  apply andb_true_iff in Hbnd as [Hge0 Hlt].
  apply Z.leb_le in Hge0; apply Z.ltb_lt in Hlt.
  apply Z.eqb_eq in Hg0; apply Z.eqb_eq in Hr0.
  exact (Hpref cid (conj Hge0 Hlt) Hg0 Hr0).
Qed.

Lemma orig_prefix_to_finalized_sat (io : IncOrigData) (V : SatModel.valuation) :
  0 <= io.(io_num_orig_clauses) ->
  (forall oc : Z, 0 <= oc < io.(io_num_orig_clauses) ->
     SatModel.sat_clause V (orig_clause_at io oc)) ->
  SatModel.sat_cnf V (F_finalized_of io).
Proof.
  intros Hno Hpref.
  unfold SatModel.sat_cnf, F_finalized_of, F_orig_up_to.
  rewrite List.Forall_map. apply List.Forall_forall.
  intros oc Hoc; cbv beta.
  apply in_map_iff in Hoc as [i [<- Hi]].
  apply in_seq in Hi.
  exact (Hpref (Z.of_nat i) ltac:(lia)).
Qed.

(** Extracting witness-stack entry preservation from `stk_of_ext e' = stk_of_ext e0`: *)
Lemma stk_of_ext_eq_entries (N : Z) (e0 e' : ExtData) :
  ExtWF N e0 ->
  ExtWF N e' ->
  stk_of_ext e' = stk_of_ext e0 ->
  e'.(ke_num_ext) = e0.(ke_num_ext) /\
  (forall ei : Z, 0 <= ei < e0.(ke_num_ext) ->
     ext_entry_at e' ei = ext_entry_at e0 ei).
Proof.
  intros Hewf0 Hewf' Hstk.
  pose proof (ewf_cnt_bnd _ _ Hewf0) as Hc0.
  pose proof (ewf_cnt_bnd _ _ Hewf') as Hc'.
  assert (Hchron : ext_entries_chron e' = ext_entries_chron e0).
  { pose proof (f_equal (@List.rev _) Hstk) as Hrev.
    unfold stk_of_ext in Hrev.
    rewrite !List.rev_involutive in Hrev.
    exact Hrev. }
  assert (Hlen : length (ext_entries_chron e') = length (ext_entries_chron e0))
    by (rewrite Hchron; reflexivity).
  unfold ext_entries_chron in Hlen; rewrite !length_map !length_seq in Hlen.
  assert (Hne : e'.(ke_num_ext) = e0.(ke_num_ext)) by lia.
  split; [exact Hne|].
  intros ei Hei.
  pose proof (sl_ext_entries_chron_nth e' ei ltac:(lia)) as Hlk'.
  pose proof (sl_ext_entries_chron_nth e0 ei Hei) as Hlk0.
  rewrite Hchron in Hlk'. congruence.
Qed.

(** `level0_trail_lits` is invariant under `core_assign_lit` at level >= 1: *)
Lemma level0_trail_lits_assign_pos_lvl (c : CoreData) (lit rcid : Z) :
  0 <= c.(kc_max_var) <= MAX_KERNEL_VARS ->
  1 <= c.(kc_level) ->
  0 <= c.(kc_trail_sz) < c.(kc_max_var) ->
  Z.of_nat (length c.(l_trail))  = c.(kc_max_var) + 1 ->
  Z.of_nat (length c.(l_vlevel)) = c.(kc_max_var) + 1 ->
  CdclModel.valid_lit_n c.(kc_max_var) lit ->
  (forall idx : Z, 0 <= idx < c.(kc_trail_sz) ->
     exists li : Z,
       c.(l_trail) !! Z.to_nat idx = Some li /\
       SatModel.lit_var li <> SatModel.lit_var lit) ->
  level0_trail_lits (core_assign_lit c lit rcid) = level0_trail_lits c.
Proof.
  intros HN Hlvl Htsz Hltr Hlvl_len Hvlit Hdisj.
  pose proof (CdclModel.valid_lit_n_var _ _ Hvlit) as Hv_bnd.
  set (c' := core_assign_lit c lit rcid).
  assert (Htr_list : trail_list c' = trail_list c ++ [lit]).
  { unfold trail_list, c', core_assign_lit; simpl.
    replace (Z.to_nat (c.(kc_trail_sz) + 1)) with (S (Z.to_nat c.(kc_trail_sz))) by lia.
    rewrite (take_S_r (<[Z.to_nat c.(kc_trail_sz) := lit]> c.(l_trail)) (Z.to_nat c.(kc_trail_sz)) lit);
      [|apply list_lookup_insert_eq; lia].
    f_equal.
    apply list_eq; intros i.
    destruct (lt_dec i (Z.to_nat c.(kc_trail_sz))) as [Hlt | Hge].
    - rewrite !lookup_take_lt; [|lia..].
      apply list_lookup_insert_ne; lia.
    - rewrite !lookup_take_ge; [reflexivity | lia..]. }
  unfold level0_trail_lits.
  rewrite Htr_list filter_app /=.
  assert (Hlit_lvl : Z.eqb (vlevel_of_core c' (SatModel.lit_var lit)) 0 = false).
  { unfold vlevel_of_core, c', core_assign_lit; simpl.
    replace ((1 <=? SatModel.lit_var lit) && (SatModel.lit_var lit <=? c.(kc_max_var))) with true by lia.
    change (Z.abs lit) with (SatModel.lit_var lit).
    rewrite z_nth_insert_eq; [|lia].
    apply Z.eqb_neq; lia. }
  rewrite Hlit_lvl app_nil_r.
  apply filter_ext_in; intros li Hli.
  unfold trail_list in Hli.
  apply In_iff_lookup in Hli as [i Hi].
  apply lookup_take_Some in Hi as [Hi_lk Hi_lt].
  destruct (Hdisj (Z.of_nat i) ltac:(lia)) as [li' [Hli' Hne]].
  rewrite Nat2Z.id in Hli'; assert (li' = li) by congruence; subst li'.
  unfold vlevel_of_core, c', core_assign_lit; simpl.
  destruct ((1 <=? SatModel.lit_var li) && (SatModel.lit_var li <=? c.(kc_max_var))) eqn:Hb; [|reflexivity].
  apply andb_true_iff in Hb as [Hb1 Hb2]; apply Z.leb_le in Hb1; apply Z.leb_le in Hb2.
  change (Z.abs lit) with (SatModel.lit_var lit).
  rewrite z_nth_insert_ne; [reflexivity | lia..].
Qed.

Lemma trail_vars_ne_unassigned (nc : Z) (c : CoreData) (lit : Z) :
  CoreWF nc c ->
  CdclModel.valid_lit_n c.(kc_max_var) lit ->
  assign_of_core c lit = 0 ->
  forall idx : Z, 0 <= idx < c.(kc_trail_sz) ->
    exists li : Z,
      c.(l_trail) !! Z.to_nat idx = Some li /\
      SatModel.lit_var li <> SatModel.lit_var lit.
Proof.
  intros Hcwf Hvlit Ha0 idx Hidx.
  destruct (cwf_trail_entries _ _ Hcwf idx Hidx) as [li [Hli [Hvli [_ [Hali _]]]]].
  exists li; split; [exact Hli|].
  intros Heq.
  destruct (cwf_vals_sym _ _ Hcwf lit Hvlit) as [_ Hsym_lit].
  destruct (cwf_vals_sym _ _ Hcwf li Hvli) as [_ Hsym_li].
  assert (Hav : assign_of_core c (SatModel.lit_var lit) = 0).
  { unfold SatModel.lit_var; destruct Hvlit as [Hnz _].
    destruct (Z_lt_ge_dec 0 lit);
      [replace (Z.abs lit) with lit by lia; exact Ha0 |
       replace (Z.abs lit) with (-lit) by lia; rewrite Ha0 in Hsym_lit; lia]. }
  assert (Havi : assign_of_core c (SatModel.lit_var li) <> 0).
  { unfold SatModel.lit_var; destruct Hvli as [Hnzi _].
    destruct (Z_lt_ge_dec 0 li);
      [replace (Z.abs li) with li by lia; lia |
       replace (Z.abs li) with (-li) by lia; lia]. }
  congruence.
Qed.

(** Updating `core_assign_lit` preserves existing variable assignments on `< v`: *)
Lemma assign_of_core_var_update (c : CoreData) (lit rcid u : Z) :
  0 <= c.(kc_max_var) ->
  Z.of_nat (length c.(l_vals)) = 2 * c.(kc_max_var) + 2 ->
  CdclModel.valid_lit_n c.(kc_max_var) lit ->
  1 <= u <= c.(kc_max_var) ->
  assign_of_core (core_assign_lit c lit rcid) u =
    if Z.eqb u (SatModel.lit_var lit)
    then (if 0 <? lit then 1 else -1)
    else assign_of_core c u.
Proof.
  intros HN Hlv Hvlit Hu.
  assert (Hvu : CdclModel.valid_lit_n c.(kc_max_var) u) by (unfold CdclModel.valid_lit_n; lia).
  rewrite (assign_of_core_update c lit rcid u HN Hlv Hvlit Hvu).
  unfold SatModel.lit_var; destruct Hvlit as [Hnz _].
  destruct (Z.eq_dec u (Z.abs lit)) as [-> | Hne].
  - rewrite Z.eqb_refl.
    destruct (Z.ltb_spec 0 lit) as [Hpos | Hle].
    + replace (Z.abs lit) with lit by lia. rewrite Z.eqb_refl; reflexivity.
    + replace (Z.abs lit) with (-lit) by lia.
      replace (-lit =? lit) with false by (symmetry; apply Z.eqb_neq; lia).
      rewrite Z.eqb_refl; reflexivity.
  - replace (u =? Z.abs lit) with false by (symmetry; apply Z.eqb_neq; exact Hne).
    replace (u =? lit) with false by (symmetry; apply Z.eqb_neq; lia).
    replace (u =? -lit) with false by (symmetry; apply Z.eqb_neq; lia).
    reflexivity.
Qed.

(** Initial trail agreement with `phase_val bphs` implies any assigned variable
    in `c0` has `(0 <=? assign_of_core c0 u) = phase_val bphs u`: *)
Lemma assigned_on_trail_agrees_phase_val (nc : Z) (c0 : CoreData) (bphs : list Z) (u : Z) :
  CoreWF nc c0 ->
  (forall idx : Z, 0 <= idx < c0.(kc_trail_sz) ->
     SatModel.eval_lit (phase_val bphs) (z_nth c0.(l_trail) idx 0) = true) ->
  1 <= u <= c0.(kc_max_var) ->
  assign_of_core c0 u <> 0 ->
  (0 <=? assign_of_core c0 u) = phase_val bphs u.
Proof.
  intros Hcwf Htr Hu Hanz.
  assert (Hvu : CdclModel.valid_lit_n c0.(kc_max_var) u) by (unfold CdclModel.valid_lit_n; lia).
  destruct (cwf_vals_sym _ _ Hcwf u Hvu) as [Htri _].
  destruct (cwf_assigned_on_trail _ _ Hcwf u Hu Hanz) as [_ [Hvt Hlk]].
  pose proof (Htr (vtrail_of_core c0 u) Hvt) as Hev.
  rewrite (z_nth_lookup c0.(l_trail) (vtrail_of_core c0 u) 0 _ (proj1 Hvt) Hlk) in Hev.
  destruct Htri as [Ha | [Ha | Ha]]; [|congruence|].
  - rewrite Ha /= in Hev *.
    rewrite eval_lit_phase_val_neg in Hev; [|lia].
    replace (Z.abs (-u)) with u in Hev by lia.
    unfold phase_val.
    apply Z.ltb_lt in Hev.
    symmetry; apply Z.leb_gt; exact Hev.
  - rewrite Ha /= in Hev *.
    rewrite eval_lit_phase_val_pos in Hev; [|lia].
    replace (Z.abs u) with u in Hev by lia.
    symmetry; exact Hev.
Qed.

(** Pure post-state constructor and soundness theorem for `commit_phases_as_model()`: *)
Definition idt_commit_model (idt : IncData) (c' : CoreData) (e' : ExtData) : IncData :=
  {| id_ctrl    := idt.(id_ctrl);
     id_orig    := idt.(id_orig);
     id_prot    := idt.(id_prot);
     id_query   := idt.(id_query);
     id_scratch := idt.(id_scratch);
     id_kd :=
       {| kd_core  := c';
          kd_heur  := idt.(id_kd).(kd_heur);
          kd_db    := idt.(id_kd).(kd_db);
          kd_watch := idt.(id_kd).(kd_watch);
          kd_occ   := idt.(id_kd).(kd_occ);
          kd_ext   := e' |} |}.

Theorem commit_phases_active_sound
    (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
    (idt : IncData) (c_assigned c' : CoreData) (e' : ExtData) :
  IncActiveInv F_Added C_pending CB_pending idt ->
  idt.(id_kd).(kd_core).(kc_unsat) = false ->
  idt.(id_kd).(kd_core).(kc_level) = 0 ->
  idt.(id_ctrl).(ic_assump_level) = 0 ->
  cand_phases_sat idt.(id_kd) idt.(id_query) idt.(id_scratch).(l_bphs) ->
  (forall u : Z, 1 <= u <= idt.(id_kd).(kd_core).(kc_max_var) ->
     elim_of_core idt.(id_kd).(kd_core) u = false ->
     InprocessingModel.init_model_of_assign (assign_of_core c_assigned) u =
       phase_val idt.(id_scratch).(l_bphs) u) ->
  CoreWF idt.(id_kd).(kd_db).(kdb_num_clauses) c' ->
  c'.(kc_max_var) = idt.(id_kd).(kd_core).(kc_max_var) ->
  c'.(kc_unsat) = false ->
  c'.(kc_level) = 0 ->
  c'.(kc_eliminated_vars) = idt.(id_kd).(kd_core).(kc_eliminated_vars) ->
  (forall u : Z, elim_of_core c' u = elim_of_core idt.(id_kd).(kd_core) u) ->
  level0_trail_lits c' = level0_trail_lits idt.(id_kd).(kd_core) ->
  ExtWF idt.(id_kd).(kd_core).(kc_max_var) e' ->
  stk_of_ext e' = stk_of_ext idt.(id_kd).(kd_ext) ->
  (forall u : Z, 1 <= u <= idt.(id_kd).(kd_core).(kc_max_var) ->
     model_of_ext idt.(id_kd).(kd_core).(kc_max_var) e' u =
       InprocessingModel.reconstructed_model
         (stk_of_ext idt.(id_kd).(kd_ext)) (assign_of_core c_assigned) u) ->
  let idt' := idt_commit_model idt c' e' in
  let N := idt'.(id_kd).(kd_core).(kc_max_var) in
  let M_ext' := model_of_ext N idt'.(id_kd).(kd_ext) in
  IncActiveInv F_Added C_pending CB_pending idt' /\
  idt'.(id_ctrl).(ic_perm_unsat) = false /\
  inc_solve_post_state F_Added
    (assump_list_of idt'.(id_query))
    (opt_constraint_of idt'.(id_query))
    10 M_ext'
    (failed_fn_of N idt'.(id_query))
    idt'.(id_query).(iq_failed_con) /\
  (forall v : Z, 1 <= v <= N ->
     z_nth idt'.(id_kd).(kd_ext).(l_mvals) v 1 = 1 \/
     z_nth idt'.(id_kd).(kd_ext).(l_mvals) v 1 = -1).
Proof.
  intros Hact Hku0 Hlvl0 Hal0 Hcand Hag_nelim Hcwf' Hmv' Hku' Hlvl' Hev' Hel' Hl0'
         Hewf' Hstk' Hmod' idt' N M_ext'.
  assert (Hpu0 : idt.(id_ctrl).(ic_perm_unsat) = false).
  { destruct (idt.(id_ctrl).(ic_perm_unsat)) eqn:Hpu; [|reflexivity].
    pose proof (iai_perm_sync _ _ _ _ Hact Hpu); congruence. }
  pose proof (iai_kernel _ _ _ _ Hact) as Hkinv0.
  pose proof (kinv_core _ _ Hkinv0) as Hcwf0.
  pose proof (kinv_db _ _ Hkinv0) as Hdb0.
  pose proof (kinv_ext _ _ Hkinv0) as Hewf0.
  destruct (stk_of_ext_eq_entries _ _ _ Hewf0 Hewf' Hstk') as [Hne_eq Hent_eq].
  assert (HF_irr : F_irred_of idt'.(id_kd) = F_irred_of idt.(id_kd))
    by (unfold F_irred_of, level0_unit_clauses, idt', idt_commit_model; simpl; rewrite Hl0'; reflexivity).
  assert (Hdb' : DbWF c'.(kc_max_var) (elim_of_core c') idt.(id_kd).(kd_db)).
  { rewrite Hmv'.
    apply (sl_DbWF_mono_elim_false _ (elim_of_core idt.(id_kd).(kd_core)));
      [intros u; right; exact (Hel' u) | exact Hdb0]. }
  assert (Hkinv' : KernelInv (F_kernel_active idt') idt'.(id_kd)).
  { change (F_kernel_active idt') with (F_kernel_active idt).
    constructor; simpl.
    - exact Hcwf'.
    - rewrite Hmv'; exact (kinv_heur _ _ Hkinv0).
    - exact Hdb'.
    - rewrite Hmv'; exact (kinv_watch _ _ Hkinv0).
    - rewrite Hmv'; exact (kinv_occ _ _ Hkinv0).
    - rewrite Hmv'; exact Hewf'.
    - constructor; simpl.
      + intros Hbad; congruence.
      + intros _.
        destruct (ksi_active _ _ (kinv_sem _ _ Hkinv0) Hku0) as [Hpre0 [Hent0 _]].
        change (level0_unit_clauses c' ++ active_irred_clauses idt.(id_kd).(kd_db))
          with (F_irred_of idt'.(id_kd)).
        rewrite HF_irr Hstk'.
        refine (conj Hpre0 (conj Hent0 (reason_inv_level0 idt'.(id_kd) Hcwf' Hlvl'))). }
  assert (Hact' : IncActiveInv F_Added C_pending CB_pending idt').
  { unfold idt', idt_commit_model; constructor; simpl;
      try exact Hkinv';
      try (intros Hbad; rewrite Hpu0 in Hbad; discriminate);
      try exact (iai_synced _ _ _ _ Hact);
      try (rewrite Hal0 Hlvl'; lia);
      try (rewrite Hmv'; exact (iai_ctrl _ _ _ _ Hact));
      try (rewrite Hmv'; exact (iai_orig _ _ _ _ Hact));
      try (rewrite Hmv'; exact (iai_prot _ _ _ _ Hact));
      try (rewrite Hmv'; exact (iai_query _ _ _ _ Hact));
      try (rewrite Hmv'; exact (iai_scratch _ _ _ _ Hact));
      try exact (iai_added_sem _ _ _ _ Hact);
      try exact (iai_abuf_sem _ _ _ _ Hact);
      try exact (iai_cbld_sem _ _ _ _ Hact).
    - cbv zeta; simpl; rewrite Hmv'.
      destruct (iai_prot_cover _ _ _ _ Hact) as [Hp1 [Hp2 [Hp3 [Hp4 Hp5]]]].
      refine (conj Hp1 (conj _ (conj Hp3 (conj Hp4 Hp5)))).
      intros _ _ u Hu Hpu; rewrite (Hel' u); exact (Hp2 Hpu0 Hku0 u Hu Hpu).
    - intros d Hd; rewrite Hal0 in Hd; lia.
    - cbv zeta; simpl; rewrite Hmv' Hstk'.
      intros _ _ Hpos.
      change (level0_unit_clauses c' ++ active_irred_clauses idt.(id_kd).(kd_db))
        with (F_irred_of idt'.(id_kd)).
      rewrite HF_irr.
      exact (iai_uspi_protected _ _ _ _ Hact Hpu0 Hku0 Hpos).
    - intros _ _ Hirr.
      change (level0_unit_clauses c' ++ active_irred_clauses idt.(id_kd).(kd_db))
        with (F_irred_of idt'.(id_kd)).
      rewrite HF_irr Hne_eq.
      destruct (iai_restore_sem _ _ _ _ Hact Hpu0 Hku0 Hirr) as [Hr1 Hr2].
      split; [exact Hr1|].
      intros ei Hei Hcap Henz.
      change (z_slice (l_elits e') (z_nth (l_eoffs e') ei 0) (z_nth (l_eszs e') ei 0))
        with (snd (ext_entry_at e' ei)).
      rewrite (Hent_eq ei Hei); exact (Hr2 ei Hei Hcap Henz). }
  (* Now prove `V_cur := init_model_of_assign (assign_of_core c_assigned)` satisfies `F_irred_of`, `A`, `C_opt`: *)
  set (V_cur := InprocessingModel.init_model_of_assign (assign_of_core c_assigned)).
  set (V_ph := phase_val idt.(id_scratch).(l_bphs)).
  destruct Hcand as [_ [Hsat_irr [Hsat_A Hsat_C]]].
  destruct (iai_prot_cover _ _ _ _ Hact) as [_ [Hprot_nelim [HA_prot [HC_prot _]]]].
  pose proof (iai_query _ _ _ _ Hact) as Hqry.
  assert (HV_irr : SatModel.sat_cnf V_cur (F_irred_of idt'.(id_kd))).
  { rewrite HF_irr.
    unfold SatModel.sat_cnf in Hsat_irr |- *.
    rewrite List.Forall_forall in Hsat_irr; apply List.Forall_forall.
    intros cl Hcl.
    pose proof (Hsat_irr cl Hcl) as Hsat_cl.
    refine (proj2 (AdvancedInprocModel.sat_clause_agree V_cur V_ph cl _) Hsat_cl).
    intros l Hl.
    unfold F_irred_of in Hcl; apply in_app_or in Hcl as [Hu0 | Hdb_cl].
    - unfold level0_unit_clauses in Hu0; apply in_map_iff in Hu0 as [u0 [<- Hu0]].
      simpl in Hl; destruct Hl as [Heq_ul | []]; subst u0.
      unfold level0_trail_lits, trail_list in Hu0; apply filter_In in Hu0 as [Hu_tr _].
      apply In_iff_lookup in Hu_tr as [i Hi]; apply lookup_take_Some in Hi as [Hi_lk Hi_lt].
      pose proof (cwf_tsz_bnd _ _ Hcwf0).
      destruct (cwf_trail_entries _ _ Hcwf0 (Z.of_nat i) ltac:(lia)) as [li [Hli [Hvli [Heli _]]]].
      rewrite Nat2Z.id in Hli; rewrite Hi_lk in Hli; inversion Hli; subst li.
      exact (Hag_nelim (SatModel.lit_var l) (CdclModel.valid_lit_n_var _ _ Hvli) Heli).
    - unfold active_irred_clauses in Hdb_cl; apply in_map_iff in Hdb_cl as [cid [<- Hcid]].
      unfold active_irred_cids in Hcid; apply filter_In in Hcid as [_ Hirr].
      unfold clause_irred_b, clause_active_b in Hirr.
      apply andb_true_iff in Hirr as [Hact_b _]; apply andb_true_iff in Hact_b as [Hbnd Hg0].
      apply andb_true_iff in Hbnd as [Hge0 Hlt]; apply Z.leb_le in Hge0; apply Z.ltb_lt in Hlt; apply Z.eqb_eq in Hg0.
      destruct (dbwf_active _ _ _ Hdb0 cid (conj Hge0 Hlt) Hg0) as [_ [_ [_ Hcl_v]]].
      rewrite List.Forall_forall in Hcl_v.
      destruct (Hcl_v l Hl) as [Hvl Hel0].
      exact (Hag_nelim (SatModel.lit_var l) (CdclModel.valid_lit_n_var _ _ Hvl) Hel0). }
  assert (HV_A : forall a : Z, In a (assump_list_of idt'.(id_query)) -> SatModel.eval_lit V_cur a = true).
  { intros a Ha; unfold idt', idt_commit_model in Ha; simpl in Ha.
    pose proof (iqwf_assumps _ _ _ Hqry) as Hfa; rewrite List.Forall_forall in Hfa.
    destruct (Hfa a Ha) as [Hva _].
    rewrite List.Forall_forall in HA_prot; pose proof (HA_prot a Ha) as Hpa.
    pose proof (CdclModel.valid_lit_n_var _ _ Hva) as Hvb.
    pose proof (Hprot_nelim Hpu0 Hku0 _ Hvb Hpa) as Hel0.
    rewrite (AdvancedInprocModel.eval_lit_agree V_cur V_ph a (Hag_nelim _ Hvb Hel0)).
    exact (Hsat_A a Ha). }
  assert (HV_C : match opt_constraint_of idt'.(id_query) with None => True | Some cl => SatModel.sat_clause V_cur cl end).
  { unfold idt', idt_commit_model; simpl. destruct (opt_constraint_of idt.(id_query)) as [cl|] eqn:Hco; [|exact Logic.I].
    destruct HC_prot as [_ Hcl_prot].
    unfold opt_constraint_of in Hco.
    destruct (iq_has_constraint idt.(id_query)) eqn:Hhc; [|discriminate].
    destruct (iqwf_constrain _ _ _ Hqry Hhc) as [[Huc _] | [Huc [_ Hcl_v]]];
      [rewrite Huc in Hco; inversion Hco; subst cl; inversion Hsat_C | rewrite Huc in Hco; inversion Hco; subst cl].
    refine (proj2 (AdvancedInprocModel.sat_clause_agree V_cur V_ph _ _) Hsat_C).
    intros l Hl.
    rewrite List.Forall_forall in Hcl_v; rewrite List.Forall_forall in Hcl_prot.
    destruct (Hcl_v l Hl) as [Hvl _].
    pose proof (CdclModel.valid_lit_n_var _ _ Hvl) as Hvb.
    pose proof (Hprot_nelim Hpu0 Hku0 _ Hvb (Hcl_prot l Hl)) as Hel0.
    exact (Hag_nelim _ Hvb Hel0). }
  assert (HM_ag : forall v : Z, 1 <= v <= N ->
     M_ext' v = InprocessingModel.extend_stack (stk_of_ext idt'.(id_kd).(kd_ext)) V_cur v).
  { intros v Hv. unfold M_ext', N, idt', idt_commit_model in *; simpl in *.
    rewrite Hmv' in Hv *.
    rewrite Hstk' (Hmod' v Hv). reflexivity. }
  pose proof (active_sat_post_sound F_Added C_pending CB_pending idt' V_cur M_ext'
                Hact' Hpu0 Hku' HV_irr HV_A HV_C HM_ag) as Hpost.
  refine (conj Hact' (conj Hpu0 (conj Hpost _))).
  unfold N, idt', idt_commit_model; simpl; rewrite Hmv'.
  exact (proj2 (ewf_ib_mvals _ _ Hewf')).
Qed.

(** Pure update of `l_vphase` and `id_scratch` preserving `IncActiveInv` at ANY level: *)
Definition core_set_vphase (c : CoreData) (l_vp' : list Z) : CoreData :=
  {| kc_max_var         := c.(kc_max_var);
     kc_unsat           := c.(kc_unsat);
     kc_level           := c.(kc_level);
     kc_trail_sz        := c.(kc_trail_sz);
     kc_propagated      := c.(kc_propagated);
     kc_eliminated_vars := c.(kc_eliminated_vars);
     p_vals    := c.(p_vals);    l_vals    := c.(l_vals);
     p_vlevel  := c.(p_vlevel);  l_vlevel  := c.(l_vlevel);
     p_vtrail  := c.(p_vtrail);  l_vtrail  := c.(l_vtrail);
     p_vreason := c.(p_vreason); l_vreason := c.(l_vreason);
     p_vphase  := c.(p_vphase);  l_vphase  := l_vp';
     p_velim   := c.(p_velim);   l_velim   := c.(l_velim);
     p_trail   := c.(p_trail);   l_trail   := c.(l_trail);
     p_control := c.(p_control); l_control := c.(l_control) |}.

Lemma core_set_vphase_wf (nc : Z) (c : CoreData) (l_vp' : list Z) :
  CoreWF nc c ->
  Z.of_nat (length l_vp') = c.(kc_max_var) + 1 ->
  List.Forall (fun x => x = -1 \/ x = 1) l_vp' ->
  CoreWF nc (core_set_vphase c l_vp').
Proof.
  intros Hwf Hlen Hfa.
  destruct Hwf; constructor; simpl; assumption.
Qed.

Definition idt_set_vphase_scratch
    (idt : IncData) (l_vp' : list Z) (sc' : IncScratchData) : IncData :=
  {| id_ctrl    := idt.(id_ctrl);
     id_orig    := idt.(id_orig);
     id_prot    := idt.(id_prot);
     id_query   := idt.(id_query);
     id_scratch := sc';
     id_kd :=
       {| kd_core  := core_set_vphase idt.(id_kd).(kd_core) l_vp';
          kd_heur  := idt.(id_kd).(kd_heur);
          kd_db    := idt.(id_kd).(kd_db);
          kd_watch := idt.(id_kd).(kd_watch);
          kd_occ   := idt.(id_kd).(kd_occ);
          kd_ext   := idt.(id_kd).(kd_ext) |} |}.

Lemma active_set_vphase_scratch_preserves_inv
    (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
    (idt : IncData) (l_vp' : list Z) (sc' : IncScratchData) :
  IncActiveInv F_Added C_pending CB_pending idt ->
  Z.of_nat (length l_vp') = idt.(id_kd).(kd_core).(kc_max_var) + 1 ->
  List.Forall (fun x => x = -1 \/ x = 1) l_vp' ->
  IncScratchWF idt.(id_kd).(kd_core).(kc_max_var) sc' ->
  IncActiveInv F_Added C_pending CB_pending (idt_set_vphase_scratch idt l_vp' sc').
Proof.
  intros Hact Hlen Hfa Hsc'.
  pose proof (iai_kernel _ _ _ _ Hact) as Hkinv.
  assert (Hkinv' : KernelInv (F_kernel_active (idt_set_vphase_scratch idt l_vp' sc'))
                             (idt_set_vphase_scratch idt l_vp' sc').(id_kd)).
  { change (F_kernel_active (idt_set_vphase_scratch idt l_vp' sc')) with (F_kernel_active idt).
    constructor; simpl.
    - exact (core_set_vphase_wf _ _ _ (kinv_core _ _ Hkinv) Hlen Hfa).
    - exact (kinv_heur _ _ Hkinv).
    - exact (kinv_db _ _ Hkinv).
    - exact (kinv_watch _ _ Hkinv).
    - exact (kinv_occ _ _ Hkinv).
    - exact (kinv_ext _ _ Hkinv).
    - constructor; simpl.
      + exact (ksi_unsat _ _ (kinv_sem _ _ Hkinv)).
      + intros Hnu; exact (ksi_active _ _ (kinv_sem _ _ Hkinv) Hnu). }
  constructor; simpl;
    try exact Hkinv';
    try exact (iai_perm_sync _ _ _ _ Hact);
    try exact (iai_synced _ _ _ _ Hact);
    try exact (iai_al_bnd _ _ _ _ Hact);
    try exact (iai_ctrl _ _ _ _ Hact);
    try exact (iai_orig _ _ _ _ Hact);
    try exact (iai_prot _ _ _ _ Hact);
    try exact (iai_query _ _ _ _ Hact);
    try exact Hsc';
    try exact (iai_added_sem _ _ _ _ Hact);
    try exact (iai_abuf_sem _ _ _ _ Hact);
    try exact (iai_cbld_sem _ _ _ _ Hact);
    try exact (iai_prot_cover _ _ _ _ Hact);
    try exact (iai_assump_levels _ _ _ _ Hact);
    try exact (iai_above_assump _ _ _ _ Hact);
    try exact (iai_uspi_protected _ _ _ _ Hact);
    try exact (iai_restore_sem _ _ _ _ Hact).
Qed.

Definition scratch_set_bphs (sc : IncScratchData) (bphs' : list Z) : IncScratchData :=
  {| is_rephase_count := sc.(is_rephase_count);
     is_walk_rng      := sc.(is_walk_rng);
     is_next_rephase  := sc.(is_next_rephase);
     p_lmark := sc.(p_lmark); l_lmark := sc.(l_lmark);
     p_work  := sc.(p_work);  l_work  := sc.(l_work);
     p_dom   := sc.(p_dom);   l_dom   := sc.(l_dom);
     p_bphs  := sc.(p_bphs);  l_bphs  := bphs';
     p_gt    := sc.(p_gt);    l_gt    := sc.(l_gt);
     p_g1    := sc.(p_g1);    l_g1    := sc.(l_g1);
     p_g2    := sc.(p_g2);    l_g2    := sc.(l_g2);
     p_g3    := sc.(p_g3);    l_g3    := sc.(l_g3) |}.

Lemma scratch_set_bphs_wf (N : Z) (sc : IncScratchData) (bphs' : list Z) :
  IncScratchWF N sc ->
  Z.of_nat (length bphs') = N + 1 ->
  List.Forall (fun x => x = -1 \/ x = 1) bphs' ->
  IncScratchWF N (scratch_set_bphs sc bphs').
Proof.
  intros Hwf Hlen Hfa. destruct Hwf; constructor; simpl; assumption.
Qed.

Definition scratch_set_walk (sc : IncScratchData) (rng' : Z) (bphs' : list Z) : IncScratchData :=
  {| is_rephase_count := sc.(is_rephase_count);
     is_walk_rng      := rng';
     is_next_rephase  := sc.(is_next_rephase);
     p_lmark := sc.(p_lmark); l_lmark := sc.(l_lmark);
     p_work  := sc.(p_work);  l_work  := sc.(l_work);
     p_dom   := sc.(p_dom);   l_dom   := sc.(l_dom);
     p_bphs  := sc.(p_bphs);  l_bphs  := bphs';
     p_gt    := sc.(p_gt);    l_gt    := sc.(l_gt);
     p_g1    := sc.(p_g1);    l_g1    := sc.(l_g1);
     p_g2    := sc.(p_g2);    l_g2    := sc.(l_g2);
     p_g3    := sc.(p_g3);    l_g3    := sc.(l_g3) |}.

Lemma scratch_set_walk_wf (N : Z) (sc : IncScratchData) (rng' : Z) (bphs' : list Z) :
  IncScratchWF N sc ->
  int_bound rng' ->
  Z.of_nat (length bphs') = N + 1 ->
  List.Forall (fun x => x = -1 \/ x = 1) bphs' ->
  IncScratchWF N (scratch_set_walk sc rng' bphs').
Proof.
  intros Hwf Hrng Hlen Hfa. destruct Hwf; constructor; simpl; assumption.
Qed.

Definition scratch_set_rephase (sc : IncScratchData) (rc' nr' : Z) (bphs' : list Z) : IncScratchData :=
  {| is_rephase_count := rc';
     is_walk_rng      := sc.(is_walk_rng);
     is_next_rephase  := nr';
     p_lmark := sc.(p_lmark); l_lmark := sc.(l_lmark);
     p_work  := sc.(p_work);  l_work  := sc.(l_work);
     p_dom   := sc.(p_dom);   l_dom   := sc.(l_dom);
     p_bphs  := sc.(p_bphs);  l_bphs  := bphs';
     p_gt    := sc.(p_gt);    l_gt    := sc.(l_gt);
     p_g1    := sc.(p_g1);    l_g1    := sc.(l_g1);
     p_g2    := sc.(p_g2);    l_g2    := sc.(l_g2);
     p_g3    := sc.(p_g3);    l_g3    := sc.(l_g3) |}.

Lemma scratch_set_rephase_wf (N : Z) (sc : IncScratchData) (rc' nr' : Z) (bphs' : list Z) :
  IncScratchWF N sc ->
  0 <= rc' <= 100000000 ->
  0 <= nr' <= 1100000000 ->
  Z.of_nat (length bphs') = N + 1 ->
  List.Forall (fun x => x = -1 \/ x = 1) bphs' ->
  IncScratchWF N (scratch_set_rephase sc rc' nr' bphs').
Proof.
  intros Hwf Hrc Hnr Hlen Hfa. destruct Hwf; constructor; simpl; assumption.
Qed.

(** Arithmetic bounds for WalkSAT PRNG & literal selection (`walk_round`) and `rephase_round`: *)
Lemma walk_pick_idx_bounds (r len : Z) :
  0 <= r <= 1000002 ->
  2 <= len <= MAX_KERNEL_VARS + 1 ->
  let q := Z.quot r len in
  let q_mul := q * len in
  let pick := r - q_mul in
  int_bound q /\ int_bound q_mul /\ int_bound pick /\ 0 <= pick < len.
Proof.
  intros Hr Hlen q q_mul pick.
  pose proof (Z.quot_pos r len (proj1 Hr) ltac:(lia)) as Hq_ge0.
  pose proof (Z.quot_rem' r len) as Hqr.
  pose proof (Z.rem_bound_pos r len (proj1 Hr) ltac:(lia)) as Hrem.
  assert (Hqm_eq : q_mul = len * q) by (unfold q_mul; lia).
  assert (Hpick_eq : pick = Z.rem r len) by (unfold pick, q in *; lia).
  assert (Hqm_bnd : 0 <= q_mul <= r) by (unfold q_mul, q in *; lia).
  assert (Hq_le : q <= r).
  { assert (1 * q <= len * q) by (apply Z.mul_le_mono_nonneg_r; lia). lia. }
  unfold int_bound, MAX_KERNEL_VARS in *; lia.
Qed.

Lemma rephase_mode_bounds (rc : Z) :
  0 <= rc <= 100000000 ->
  let q := Z.quot rc 5 in
  let q_mul := q * 5 in
  let mode := rc - q_mul in
  int_bound rc /\ int_bound q /\ int_bound q_mul /\ int_bound mode.
Proof.
  intros Hrc q q_mul mode.
  pose proof (Z.quot_pos rc 5 (proj1 Hrc) ltac:(lia)) as Hq_ge0.
  pose proof (Z.quot_rem' rc 5) as Hqr.
  pose proof (Z.rem_bound_pos rc 5 (proj1 Hrc) ltac:(lia)) as Hrem.
  assert (Hq_le : q <= rc) by (assert (1 * q <= 5 * q) by (apply Z.mul_le_mono_nonneg_r; lia); lia).
  unfold int_bound, q_mul, mode in *; lia.
Qed.

(** Non-witness model literal flipping (`flippable_lit` & `flip_lit`) on `IncIdleInv`: *)
Definition idt_set_scratch_idle (idt : IncData) (sc' : IncScratchData) : IncData :=
  {| id_ctrl    := idt.(id_ctrl);
     id_orig    := idt.(id_orig);
     id_prot    := idt.(id_prot);
     id_query   := idt.(id_query);
     id_scratch := sc';
     id_kd      := idt.(id_kd) |}.

Lemma idle_set_scratch_preserves_inv
    (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
    (idt : IncData) (sc' : IncScratchData) :
  IncIdleInv F_Added C_pending CB_pending idt ->
  IncScratchWF idt.(id_kd).(kd_core).(kc_max_var) sc' ->
  IncIdleInv F_Added C_pending CB_pending (idt_set_scratch_idle idt sc').
Proof.
  intros Hinv Hsc'.
  destruct Hinv; constructor; simpl; assumption.
Qed.

Definition ext_flip_mval (e : ExtData) (v new_z : Z) : ExtData :=
  {| ke_num_ext      := e.(ke_num_ext);
     ke_ext_cap      := e.(ke_ext_cap);
     ke_num_ext_lits := e.(ke_num_ext_lits);
     ke_ext_lits_cap := e.(ke_ext_lits_cap);
     p_mvals := e.(p_mvals);
     l_mvals := <[Z.to_nat v := new_z]> e.(l_mvals);
     p_ewits := e.(p_ewits); l_ewits := e.(l_ewits);
     p_eoffs := e.(p_eoffs); l_eoffs := e.(l_eoffs);
     p_eszs  := e.(p_eszs);  l_eszs  := e.(l_eszs);
     p_elits := e.(p_elits); l_elits := e.(l_elits) |}.

Lemma ext_flip_mval_wf_and_model (N : Z) (e : ExtData) (v : Z) :
  ExtWF N e ->
  1 <= v <= N ->
  let cur_z := z_nth e.(l_mvals) v 1 in
  let new_z := if 0 <=? cur_z then -1 else 1 in
  let e' := ext_flip_mval e v new_z in
  ExtWF N e' /\
  stk_of_ext e' = stk_of_ext e /\
  (forall u : Z, model_of_ext N e' u = AdvancedInprocModel.flip_var (model_of_ext N e) v u).
Proof.
  intros Hewf Hv cur_z new_z e'.
  pose proof (ewf_len_mvals _ _ Hewf) as Hlmv.
  destruct (ewf_ib_mvals _ _ Hewf) as [[z0 [Hz0 Hib0]] Hm1].
  assert (Hewf' : ExtWF N e').
  { destruct Hewf; constructor; simpl; try assumption.
    - rewrite length_insert; exact Hlmv.
    - split.
      + exists z0. rewrite list_lookup_insert_ne; [exact (conj Hz0 Hib0) | lia].
      + intros u Hu.
        destruct (Z.eq_dec u v) as [-> | Hne].
        * rewrite z_nth_insert_eq; [|lia].
          unfold new_z; destruct (0 <=? cur_z); [right | left]; reflexivity.
        * rewrite z_nth_insert_ne; [exact (Hm1 u Hu) | lia..]. }
  refine (conj Hewf' (conj eq_refl _)).
  intros u. unfold model_of_ext, AdvancedInprocModel.flip_var, e', ext_flip_mval; simpl.
  destruct (Z.eq_dec u v) as [-> | Hne].
  - rewrite Z.eqb_refl.
    replace ((1 <=? v) && (v <=? N)) with true by lia.
    rewrite z_nth_insert_eq; [|lia].
    unfold new_z, cur_z.
    destruct (0 <=? z_nth e.(l_mvals) v 1); reflexivity.
  - replace (u =? v) with false by (symmetry; apply Z.eqb_neq; exact Hne).
    destruct ((1 <=? u) && (u <=? N)) eqn:Hb; [|reflexivity].
    apply andb_true_iff in Hb as [Hb1 Hb2]; apply Z.leb_le in Hb1; apply Z.leb_le in Hb2.
    rewrite z_nth_insert_ne; [reflexivity | lia..].
Qed.

Definition idt_flip_mval (idt : IncData) (v new_z : Z) : IncData :=
  {| id_ctrl    := idt.(id_ctrl);
     id_orig    := idt.(id_orig);
     id_prot    := idt.(id_prot);
     id_query   := idt.(id_query);
     id_scratch := idt.(id_scratch);
     id_kd :=
       {| kd_core  := idt.(id_kd).(kd_core);
          kd_heur  := idt.(id_kd).(kd_heur);
          kd_db    := idt.(id_kd).(kd_db);
          kd_watch := idt.(id_kd).(kd_watch);
          kd_occ   := idt.(id_kd).(kd_occ);
          kd_ext   := ext_flip_mval idt.(id_kd).(kd_ext) v new_z |} |}.

Lemma idle_flip_mval_preserves_inv
    (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
    (idt : IncData) (v : Z) :
  IncIdleInv F_Added C_pending CB_pending idt ->
  1 <= v <= idt.(id_kd).(kd_core).(kc_max_var) ->
  let cur_z := z_nth idt.(id_kd).(kd_ext).(l_mvals) v 1 in
  let new_z := if 0 <=? cur_z then -1 else 1 in
  IncIdleInv F_Added C_pending CB_pending (idt_flip_mval idt v new_z) /\
  (forall u : Z,
     model_of_ext idt.(id_kd).(kd_core).(kc_max_var)
       (idt_flip_mval idt v new_z).(id_kd).(kd_ext) u =
     AdvancedInprocModel.flip_var
       (model_of_ext idt.(id_kd).(kd_core).(kc_max_var) idt.(id_kd).(kd_ext)) v u).
Proof.
  intros Hinv Hv cur_z new_z.
  pose proof (iii_kernel _ _ _ _ Hinv) as Hkinv.
  destruct (ext_flip_mval_wf_and_model _ _ v (kinv_ext _ _ Hkinv) Hv)
    as [Hewf' [Hstk' Hmod']].
  fold cur_z new_z in Hewf', Hstk', Hmod'.
  assert (Hkinv' : KernelInv (F_kernel_idle (idt_flip_mval idt v new_z))
                             (idt_flip_mval idt v new_z).(id_kd)).
  { change (F_kernel_idle (idt_flip_mval idt v new_z)) with (F_kernel_idle idt).
    constructor; simpl;
      try exact (kinv_core _ _ Hkinv);
      try exact (kinv_heur _ _ Hkinv);
      try exact (kinv_db _ _ Hkinv);
      try exact (kinv_watch _ _ Hkinv);
      try exact (kinv_occ _ _ Hkinv);
      try exact Hewf'.
    constructor; simpl.
    - exact (ksi_unsat _ _ (kinv_sem _ _ Hkinv)).
    - intros Hnu.
      destruct (ksi_active _ _ (kinv_sem _ _ Hkinv) Hnu) as [Hp [He Hr]].
      exact (conj Hp (conj He Hr)). }
  split; [|exact Hmod'].
  destruct Hinv; constructor; simpl; assumption.
Qed.

Lemma ext_entries_disjoint_to_stk (e : ExtData) (v : Z) :
  0 <= e.(ke_num_ext) ->
  (forall ei : Z, 0 <= ei < e.(ke_num_ext) ->
     SatModel.lit_var (fst (ext_entry_at e ei)) <> v /\
     List.Forall (fun l => SatModel.lit_var l <> v) (snd (ext_entry_at e ei))) ->
  List.Forall (fun wc => SatModel.lit_var (fst wc) <> v /\
                         List.Forall (fun l => SatModel.lit_var l <> v) (snd wc))
              (stk_of_ext e).
Proof.
  intros Hne Hdisj.
  unfold stk_of_ext, ext_entries_chron.
  apply List.Forall_forall; intros wc Hwc; cbv beta.
  apply in_rev in Hwc.
  apply in_map_iff in Hwc as [ei [<- Hei]].
  apply in_map_iff in Hei as [i [<- Hi]].
  apply in_seq in Hi.
  exact (Hdisj (Z.of_nat i) ltac:(lia)).
Qed.

(** Full soundness of `flippable_lit(lit) = true` on `IncIdleInv`:
    establishes BOTH witness-stack disjointness (linking directly to
    `AdvancedInprocModel.flip_model_lit_sound`) AND `inc_solve_post_state ... 10`
    for `AdvancedInprocModel.flip_var M_ext (SatModel.lit_var lit)`! *)
Theorem flippable_lit_idle_sound
    (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
    (idt : IncData) (bphs_flipped : list Z) (lit : Z) (M_ext : SatModel.valuation) :
  IncIdleInv F_Added C_pending CB_pending idt ->
  let N := idt.(id_kd).(kd_core).(kc_max_var) in
  let v := SatModel.lit_var lit in
  lit <> 0 ->
  1 <= v <= N ->
  idt.(id_ctrl).(ic_perm_unsat) = false ->
  idt.(id_kd).(kd_core).(kc_unsat) = false ->
  elim_of_core idt.(id_kd).(kd_core) v = false ->
  assign_of_core idt.(id_kd).(kd_core) v = 0 ->
  (forall u : Z, M_ext u = model_of_ext N idt.(id_kd).(kd_ext) u) ->
  (forall u : Z, 1 <= u <= N ->
     phase_val bphs_flipped u = AdvancedInprocModel.flip_var M_ext v u) ->
  List.Forall (fun wc => SatModel.lit_var (fst wc) <> v /\
                         List.Forall (fun l => SatModel.lit_var l <> v) (snd wc))
              (stk_of_ext idt.(id_kd).(kd_ext)) ->
  cand_phases_sat idt.(id_kd) idt.(id_query) bphs_flipped ->
  SatModel.sat_cnf (phase_val bphs_flipped) (F_finalized_of idt.(id_orig)) ->
  inc_solve_post_state F_Added
    (assump_list_of idt.(id_query))
    (opt_constraint_of idt.(id_query))
    10 (AdvancedInprocModel.flip_var M_ext v)
    (failed_fn_of N idt.(id_query))
    idt.(id_query).(iq_failed_con) /\
  (forall V_cur : SatModel.valuation,
     AdvancedInprocModel.UserStrongPreInprocInv
       (uvar_fn_of N idt.(id_prot))
       (F_finalized_of idt.(id_orig))
       (F_irred_of idt.(id_kd))
       (stk_of_ext idt.(id_kd).(kd_ext)) ->
     SatModel.sat_cnf (AdvancedInprocModel.flip_var V_cur v) (F_irred_of idt.(id_kd)) ->
     SatModel.sat_cnf
       (AdvancedInprocModel.flip_var
          (InprocessingModel.extend_stack (stk_of_ext idt.(id_kd).(kd_ext)) V_cur) v)
       (F_finalized_of idt.(id_orig))).
Proof.
  intros Hinv N v Hnz Hv Hpu Hku Hel0 Ha0 HM_eq Hph_ag Hdisj Hcand Horig_sat.
  split.
  - (* `inc_solve_post_state ... 10 (flip_var M_ext v)`: *)
    set (M' := AdvancedInprocModel.flip_var M_ext v).
    pose proof (iii_orig _ _ _ _ Hinv) as Horig.
    pose proof (iii_query _ _ _ _ Hinv) as Hqry.
    pose proof (proj2 (iii_added_sem _ _ _ _ Hinv) Hpu) as Heq_add.
    destruct Hcand as [_ [_ [Hsat_A Hsat_C]]].
    assert (HM'_fin : SatModel.sat_cnf M' (F_finalized_of idt.(id_orig))).
    { unfold SatModel.sat_cnf in Horig_sat |- *.
      rewrite List.Forall_forall in Horig_sat; apply List.Forall_forall.
      intros cl Hcl.
      pose proof (Horig_sat cl Hcl) as Hsat_cl.
      unfold F_finalized_of, F_orig_up_to in Hcl.
      apply in_map_iff in Hcl as [cid [<- Hcid]].
      apply in_map_iff in Hcid as [i [<- Hi]]; apply in_seq in Hi.
      destruct (iowf_clauses _ _ _ Horig (Z.of_nat i) ltac:(lia)) as [_ [_ [_ Hcl_v]]].
      rewrite List.Forall_forall in Hcl_v.
      refine (proj2 (AdvancedInprocModel.sat_clause_agree M' (phase_val bphs_flipped) _ _) Hsat_cl).
      intros l Hl; symmetry.
      exact (Hph_ag (SatModel.lit_var l) (CdclModel.valid_lit_n_var _ _ (proj1 (Hcl_v l Hl)))). }
    assert (HM'_add : SatModel.sat_cnf M' F_Added)
      by exact (proj2 (Heq_add M') HM'_fin).
    assert (HM'_A : forall a : Z, In a (assump_list_of idt.(id_query)) -> SatModel.eval_lit M' a = true).
    { intros a Ha.
      pose proof (iqwf_assumps _ _ _ Hqry) as Hfa; rewrite List.Forall_forall in Hfa.
      pose proof (CdclModel.valid_lit_n_var _ _ (proj1 (Hfa a Ha))) as Hvb.
      rewrite (AdvancedInprocModel.eval_lit_agree M' (phase_val bphs_flipped) a (eq_sym (Hph_ag _ Hvb))).
      exact (Hsat_A a Ha). }
    assert (HM'_C : match opt_constraint_of idt.(id_query) with None => True | Some cl => SatModel.sat_clause M' cl end).
    { destruct (opt_constraint_of idt.(id_query)) as [cl|] eqn:Hco; [|exact Logic.I].
      unfold opt_constraint_of in Hco.
      destruct (iq_has_constraint idt.(id_query)) eqn:Hhc; [|discriminate].
      destruct (iqwf_constrain _ _ _ Hqry Hhc) as [[Huc _] | [Huc [_ Hcl_v]]];
        [rewrite Huc in Hco; inversion Hco; subst cl; inversion Hsat_C | rewrite Huc in Hco; inversion Hco; subst cl].
      refine (proj2 (AdvancedInprocModel.sat_clause_agree M' (phase_val bphs_flipped) _ _) Hsat_C).
      intros l Hl; rewrite List.Forall_forall in Hcl_v; symmetry.
      exact (Hph_ag _ (CdclModel.valid_lit_n_var _ _ (proj1 (Hcl_v l Hl)))). }
    left. refine (conj eq_refl (conj _ (conj HM'_add (conj HM'_A HM'_C)))).
    exists M'. unfold IncrementalModel.full_query_cnf, SatModel.sat_cnf.
    rewrite !List.Forall_app; refine (conj HM'_add (conj _ _)).
    + exact (proj2 (IncrementalModel.sat_assump_unit_cnf_iff M' _) HM'_A).
    + exact (proj2 (IncrementalModel.sat_opt_constraint_cnf_iff M' _) HM'_C).
  - (* Direct `AdvancedInprocModel.flip_model_lit_sound` witness-stack commutation bridge: *)
    intros V_cur Huspi HV_flip.
    exact (AdvancedInprocModel.flip_model_lit_sound
             (uvar_fn_of N idt.(id_prot))
             (F_finalized_of idt.(id_orig))
             (F_irred_of idt.(id_kd))
             (stk_of_ext idt.(id_kd).(kd_ext))
             V_cur v Huspi Hdisj HV_flip).
Qed.

(* ========================================================================== *)
(** ** 2. Reusable BRiCk Statement & Inner-Loop Combinators                   *)
(* ========================================================================== *)

Section SearchLocalSteppers.
  Context `{Σ : cpp_logic} {σ : genv}.

  #[local] Abbreviation _field := (@o_field σ).

  (** `bool x = this->fn();` (0-argument `bool` member call on `IncrementalKernel`): *)
  Lemma wp_decl_inc_mcall0_bool (ρ : region)
      (x : ident) (fn : obj_name) (m : Method) (ss : list Stmt) (K : Kpred)
      (this : ptr) (qs : Qp) (P : mpred) (Qpost : bool -> mpred) :
    _this ρ = this ->
    inc_tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed inc_cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tbool []))) ->
    is_Some m.(m_body) ->
    (forall Qm : ptr -> epred,
       this |-> structR inc_cls qs$m ** P **
       (Forall (rp : ptr) (res : bool),
          Qpost res -* rp |-> primR Tbool 1$m (Vbool res) -* Qm rp)
       |-- wp_method inc_tu m [this] Qm) ->
    denoteModule inc_tu **
    this |-> structR inc_cls qs$m ** P **
    (Forall (addr : ptr) (res : bool),
       Qpost res -*
       addr |-> primR Tbool 1$m (Vbool res) -*
       wp_block inc_tu (Rbind x addr ρ) ss (Kdel_bool addr K))
    |-- wp_block inc_tu ρ
          (Sdecl [Dvar x Tbool
            (Some (Emember_call true
              (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tbool [])))
              (Ethis (Tptr (Tnamed inc_cls))) []))] :: ss) K.
  Proof.
    intros Hth Hsym Hty Hbdy Hmwp.
    iIntros "(#Hmod & Hst & HP & Hnext)".
    iApply (wp_block_decl_bool inc_tu ρ x _ ss K
              (denoteModule inc_tu ** this |-> structR inc_cls qs$m ** P **
               (Forall (addr : ptr) (res : bool),
                  Qpost res -* addr |-> primR Tbool 1$m (Vbool res) -*
                  wp_block inc_tu (Rbind x addr ρ) ss (Kdel_bool addr K)))
              with "[$Hmod $Hst $HP $Hnext]"); [reflexivity|].
    intros addr Kop.
    iIntros "[(#Hmod & Hst & HP & Hnext) HKop]".
    iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall. rewrite cadical_inc_tu_cpp17. iIntros "_". simpl.
    iApply (wp_this_read_arrow _ _ _ _ _ false with "[$Hst HP Hnext HKop]"); [exact Hth|].
    iIntros "Hst". simpl. iNext.
    iApply (denoteModule_wp_mfptr inc_tu fn m inc_cls Tbool [] [this]
              with "[$Hmod Hst HP Hnext HKop]");
      [exact Hsym | exact Hty | exact Hbdy |].
    iApply (Hmwp with "[$Hst $HP Hnext HKop]").
    iIntros (rp res) "HQpost Hrp".
    iApply interp_intro_id.
    rewrite operand_receive.unlock.
    iExists (Vbool res).
    iDestruct (rk_primR_fuzzy (RKBool res) rp with "Hrp") as "Hrp"; simpl.
    iSplitL "Hrp"; [iExact "Hrp"|].
    iApply ("HKop" $! res _ (ft_nop_seq inc_tu _ _ (ft_nop_id inc_tu) (ft_nop_id inc_tu))).
    iIntros "Haddr". iApply ("Hnext" $! addr res with "HQpost Haddr").
  Qed.

  (** `bool x = this->fn(arg_nm);` (1-local-int `bool` member call on `IncrementalKernel`): *)
  Lemma wp_decl_inc_mcall1_var_bool (ρ : region)
      (x : ident) (fn : obj_name) (m : Method) (arg_nm : ident)
      (ss : list Stmt) (K : Kpred)
      (this arg_p : ptr) (qs qa : Qp) (arg_z : Z)
      (P : mpred) (Qpost : bool -> mpred) :
    x <> arg_nm ->
    _this ρ = this ->
    _local ρ arg_nm = arg_p ->
    inc_tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed inc_cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tbool [Tint]))) ->
    is_Some m.(m_body) ->
    (forall (p1 : ptr) (Qm : ptr -> epred),
       this |-> structR inc_cls qs$m **
       p1 |-> primR Tint 1$m (Vint arg_z) **
       (arg_p |-> primR Tint qa$m (Vint arg_z) ** P) **
       (Forall (rp : ptr) (res : bool),
          p1 |-> primR Tint 1$m (Vint arg_z) -*
          (arg_p |-> primR Tint qa$m (Vint arg_z) ** Qpost res) -*
          rp |-> primR Tbool 1$m (Vbool res) -* Qm rp)
       |-- wp_method inc_tu m [this; p1] Qm) ->
    denoteModule inc_tu **
    this |-> structR inc_cls qs$m **
    arg_p |-> primR Tint qa$m (Vint arg_z) ** P **
    (Forall (addr : ptr) (res : bool),
       arg_p |-> primR Tint qa$m (Vint arg_z) -*
       Qpost res -*
       addr |-> primR Tbool 1$m (Vbool res) -*
       wp_block inc_tu (Rbind x addr ρ) ss (Kdel_bool addr K))
    |-- wp_block inc_tu ρ
          (Sdecl [Dvar x Tbool
            (Some (Emember_call true
              (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tbool [Tint])))
              (Ethis (Tptr (Tnamed inc_cls))) [Ecast Cl2r (Evar arg_nm Tint)]))] :: ss) K.
  Proof.
    intros Hne Hth Hla Hsym Hty Hbdy Hmwp.
    iIntros "(#Hmod & Hst & Harg & HP & Hnext)".
    iApply (wp_block_decl_bool inc_tu ρ x _ ss K
              (denoteModule inc_tu ** this |-> structR inc_cls qs$m **
               arg_p |-> primR Tint qa$m (Vint arg_z) ** P **
               (Forall (addr : ptr) (res : bool),
                  arg_p |-> primR Tint qa$m (Vint arg_z) -* Qpost res -*
                  addr |-> primR Tbool 1$m (Vbool res) -*
                  wp_block inc_tu (Rbind x addr ρ) ss (Kdel_bool addr K)))
              with "[$Hmod $Hst $Harg $HP $Hnext]"); [reflexivity|].
    intros addr Kop.
    iIntros "[(#Hmod & Hst & Harg & HP & Hnext) HKop]".
    iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall. rewrite cadical_inc_tu_cpp17. iIntros "_".
    rewrite (as_func_norm_1 (RKBool false) (AKInt arg_z)).
    unfold wp_args. cbn [check_arity setup_args split_at length combine map app eval evaluation_order.order_of evaluation_order.since_cpp17].
    iApply (wp_this_read_arrow _ _ _ _ _ false with "[$Hst Harg HP Hnext HKop]"); [exact Hth|].
    iIntros "Hst". unfold WPE.nd_seqs. cbn [length WPE.nd_seqs'].
    iIntros (pre post q Heq).
    destruct pre as [|x0 [|x1 ?]]; inversion Heq; subst post q; simpl.
    iApply (wp_arg_read_single inc_tu (Rbind x addr ρ) (AKInt arg_z) (Ecast Cl2r (Evar arg_nm Tint))
              (arg_p |-> primR Tint qa$m (Vint arg_z) ** P)
              with "[$Harg $HP Hst Hnext HKop]");
      [reflexivity | intros K1; apply (wp_op_local_int_ft inc_tu _ arg_nm arg_p qa arg_z _);
                     exact (local_Rbind_ne ρ x arg_nm addr arg_p Hne Hla) |].
    iIntros (p1 ft1 Hft1) "Hp1 [Harg HP]".
    cbn [split_at app]; cbv beta iota zeta. iNext.
    iApply (denoteModule_wp_mfptr inc_tu fn m inc_cls Tbool [Tint] [this; p1]
              with "[$Hmod Hst Hp1 Harg HP Hnext HKop]");
      [exact Hsym | exact Hty | exact Hbdy |].
    iApply (Hmwp p1 with "[$Hst $Hp1 $Harg $HP Hnext HKop]").
    iIntros (rp res) "Hp1 [Harg HQpost] Hrp".
    cbn [early_destroy zip_with FreeTemps.seqs_rev].
    iApply interp_intro_seq. iApply interp_intro_delete.
    iApply (ak_destroy_val inc_tu (AKInt arg_z) p1). iFrame "Hp1".
    iApply interp_intro_id.
    rewrite operand_receive.unlock.
    iExists (Vbool res).
    iDestruct (rk_primR_fuzzy (RKBool res) rp with "Hrp") as "Hrp"; simpl.
    iSplitL "Hrp"; [iExact "Hrp"|].
    iApply ("HKop" $! res _
              (ft_nop_seq inc_tu _ _ (ft_nop_seq inc_tu _ _ (ft_nop_id inc_tu) Hft1) (ft_nop_id inc_tu))).
    iIntros "Haddr". iApply ("Hnext" $! addr res with "Harg HQpost Haddr").
  Qed.

  (** `this->k->extend_model();` *)
  Lemma wp_stmt_k_extend_model (ρ : region) (ss : list Stmt) (K : Kpred)
      (this kp : ptr) (qfk qs qks qc : Qp)
      (num_clauses : Z) (c : CoreData) (e0 : ExtData) :
    _this ρ = this ->
    CoreWF num_clauses c ->
    ExtWF c.(kc_max_var) e0 ->
    denoteModule inc_tu **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    coreR kp qc c **
    extR kp 1 e0 **
    (Forall e' : ExtData,
       [| ExtWF c.(kc_max_var) e' /\
          stk_of_ext e' = stk_of_ext e0 /\
          forall v : Z, 1 <= v <= c.(kc_max_var) ->
            model_of_ext c.(kc_max_var) e' v =
            InprocessingModel.reconstructed_model
              (stk_of_ext e0) (assign_of_core c) v |] -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       this |-> structR inc_cls qs$m -*
       kp |-> structR kernel_cls qks$m -*
       coreR kp qc c -*
       extR kp 1 e' -*
       wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Emember_call true
            (inl (fn_extend_model, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [])))
            k_expr []) :: ss) K.
  Proof.
    intros Hth Hcwf Hewf.
    set (Pext := fun e' : ExtData =>
      ExtWF c.(kc_max_var) e' /\
      stk_of_ext e' = stk_of_ext e0 /\
      forall v : Z, 1 <= v <= c.(kc_max_var) ->
        model_of_ext c.(kc_max_var) e' v =
        InprocessingModel.reconstructed_model (stk_of_ext e0) (assign_of_core c) v).
    iIntros "(#Hmod & Hk & Hst & Hkst & Hcore & Hext & Hnext)".
    iApply (wp_block_expr_m inc_tu ρ _ ss K Vvoid
              (denoteModule inc_tu **
               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
               this |-> structR inc_cls qs$m **
               kp |-> structR kernel_cls qks$m **
               coreR kp qc c ** extR kp 1 e0)
              (Exists e' : ExtData,
                 [| Pext e' |] **
                 this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
                 this |-> structR inc_cls qs$m **
                 kp |-> structR kernel_cls qks$m **
                 coreR kp qc c ** extR kp 1 e')
              with "[$Hmod $Hk $Hst $Hkst $Hcore $Hext Hnext]");
      [reflexivity | reflexivity | |
       iIntros "(%e' & %Hp & Hk & Hst & Hkst & Hcore & Hext')";
       iApply ("Hnext" $! e' with "[%] Hk Hst Hkst Hcore Hext'"); exact Hp].
    intros Ke. iIntros "[(#Hmod & Hk & Hst & Hkst & Hcore & Hext) HKe]".
    iApply (wp_op_k_core_mcall0_ft ρ fn_extend_model m_extend_model RKVoid
              this kp qfk qs qks
              (coreR kp qc c ** extR kp 1 e0)
              (Exists e' : ExtData,
                 [| Pext e' |] **
                 kp |-> structR kernel_cls qks$m ** coreR kp qc c ** extR kp 1 e')
              with "[$Hmod $Hk $Hst $Hkst $Hcore $Hext HKe]");
      [exact Hth | exact m_extend_model_in_inc_tu | reflexivity | eexists; reflexivity | |].
    - intros Qm. iIntros "(Hkst & [Hcore Hext] & HQm)".
      iApply (wp_m_extend_model kp qks qc num_clauses c e0 Qm Hcwf Hewf
                with "[$Hkst $Hcore $Hext HQm]").
      iIntros (rp e' Hp) "Hkst Hcore Hext' Hrp".
      iApply ("HQm" with "[$Hkst $Hcore $Hext'] Hrp").
      iPureIntro; exact Hp.
    - iIntros (ft Hft) "Hk Hst (%e' & %Hp & Hkst & Hcore & Hext')".
      iApply ("HKe" with "[%] [$Hk $Hst $Hkst $Hcore $Hext']");
        [exact Hft | iPureIntro; exact Hp].
  Qed.

  (** Raw `this->k->assign_lit(lit_nm, -1);` without requiring `CoreWF` on `core_bump_level`: *)
  Lemma wp_stmt_k_assign_lit_neg1_raw (ρ : region)
      (lit_nm : ident) (ss : list Stmt) (K : Kpred)
      (this kp lit_p : ptr) (qfk qs qks ql : Qp)
      (lit : Z) (c : CoreData) :
    _this ρ = this ->
    _local ρ lit_nm = lit_p ->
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
    denoteModule inc_tu **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    coreR kp 1 c **
    lit_p |-> primR Tint ql$m (Vint lit) **
    (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
     this |-> structR inc_cls qs$m -*
     kp |-> structR kernel_cls qks$m -*
     coreR kp 1 (core_assign_lit c lit (-1)) -*
     lit_p |-> primR Tint ql$m (Vint lit) -*
     wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Emember_call true
            (inl (fn_assign_lit, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint; Tint])))
            k_expr [Ecast Cl2r (Evar lit_nm Tint); Eunop Uminus (Eint 1 Tint) Tint]) :: ss) K.
  Proof.
    intros Hth Hll HN Hlvl Htsz Hlv Hlvl_l Hvt_l Hvr_l Hvp_l Htr_l Hvlit.
    assert (Hm1 : int_bound (-1)) by (unfold int_bound; lia).
    iIntros "(#Hmod & Hk & Hst & Hkst & Hcore & Hlit & Hnext)".
    iApply (wp_block_expr_m inc_tu ρ _ ss K Vvoid
              (denoteModule inc_tu **
               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
               this |-> structR inc_cls qs$m **
               kp |-> structR kernel_cls qks$m **
               coreR kp 1 c ** lit_p |-> primR Tint ql$m (Vint lit))
              (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
               this |-> structR inc_cls qs$m **
               kp |-> structR kernel_cls qks$m **
               coreR kp 1 (core_assign_lit c lit (-1)) ** lit_p |-> primR Tint ql$m (Vint lit))
              with "[$Hmod $Hk $Hst $Hkst $Hcore $Hlit Hnext]");
      [reflexivity | reflexivity | |
       iIntros "(Hk & Hst & Hkst & Hcore' & Hlit)";
       iApply ("Hnext" with "Hk Hst Hkst Hcore' Hlit")].
    intros Ke. iIntros "[(#Hmod & Hk & Hst & Hkst & Hcore & Hlit) HKe]".
    iApply (wp_op_k_core_mcall2 ρ fn_assign_lit m_assign_lit
              (AKInt lit) (AKInt (-1)) RKVoid
              (Ecast Cl2r (Evar lit_nm Tint)) (Eunop Uminus (Eint 1 Tint) Tint)
              this kp qfk qs qks
              (lit_p |-> primR Tint ql$m (Vint lit) ** coreR kp 1 c)
              (kp |-> structR kernel_cls qks$m ** coreR kp 1 (core_assign_lit c lit (-1)) **
               lit_p |-> primR Tint ql$m (Vint lit))
              with "[$Hmod $Hk $Hst $Hkst $Hlit $Hcore HKe]");
      [exact Hth | exact m_assign_lit_in_inc_tu | reflexivity | eexists; reflexivity |
       reflexivity | reflexivity |
       intros K1; apply (wp_op_local_int_ft inc_tu ρ lit_nm lit_p ql lit _); exact Hll |
       intros K2; apply (wp_op_neg_int_ft inc_tu ρ (Eint 1 Tint) 1 _);
         [reflexivity | exact int_bound_1 | exact Hm1 | intros ?; apply wp_op_int_ft; exact int_bound_1] | |].
    - intros p1 p2 Qm. iIntros "(Hkst & Hp1 & Hp2 & [Hlit Hcore] & HQm)".
      iApply (wp_m_assign_lit kp p1 p2 qks 1 1 c lit (-1) Qm
                HN Hlvl Htsz Hlv Hlvl_l Hvt_l Hvr_l Hvp_l Htr_l Hvlit Hm1
                with "[$Hkst $Hcore $Hp1 $Hp2 Hlit HQm]").
      iIntros (rp) "Hkst Hcore' Hp1 Hp2 Hrp".
      iApply ("HQm" with "Hp1 Hp2 [$Hkst $Hcore' $Hlit] Hrp").
    - iIntros (ft Hft) "Hk Hst (Hkst & Hcore' & Hlit)".
      iApply ("HKe" with "[%] [$Hk $Hst $Hkst $Hcore' $Hlit]"); exact Hft.
  Qed.

  (** Shared inner clause-satisfaction scan loop `while (j < len) { ... }`
      used identically in `check_candidate_phases_sat`, `warmup_round`, and `walk_round`: *)
  Definition scan_db_clause_body : list Stmt :=
    [Sdecl [Dvar "p"%pstring Tint
              (Some (Ebinop Badd (Ecast Cl2r (Evar "off"%pstring Tint))
                                 (Ecast Cl2r (Evar "j"%pstring Tint)) Tint))];
     Sdecl [Dvar "lit"%pstring Tint
              (Some (Ecast Cl2r
                (Esubscript
                  (Ecast Cl2r (Emember true k_expr (field_name.Id "db_lits"%pstring) false (Tptr Tint)))
                  (Ecast Cl2r (Evar "p"%pstring Tint)) Tint)))];
     Sdecl [Dvar "lv"%pstring Tint
              (Some (Emember_call true
                (inl (fn_abs_lit, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint])))
                k_expr [Ecast Cl2r (Evar "lit"%pstring Tint)]))];
     Sdecl [Dvar "ph"%pstring Tint
              (Some (Ecast Cl2r
                (Esubscript
                  (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                 (field_name.Id "best_phase_buf"%pstring) false (Tptr Tint)))
                  (Ecast Cl2r (Evar "lv"%pstring Tint)) Tint)))];
     Sif None None (Ebinop Bgt (Ecast Cl2r (Evar "lit"%pstring Tint)) (Eint 0 Tint) Tbool)
       (Sseq [Sif None None (Ebinop Bge (Ecast Cl2r (Evar "ph"%pstring Tint)) (Eint 0 Tint) Tbool)
                (Sseq [Sexpr (Eassign (Evar "sat"%pstring Tbool) (Ebool true) Tbool)])
                (Sseq [])])
       (Sseq [Sif None None (Ebinop Blt (Ecast Cl2r (Evar "ph"%pstring Tint)) (Eint 0 Tint) Tbool)
                (Sseq [Sexpr (Eassign (Evar "sat"%pstring Tbool) (Ebool true) Tbool)])
                (Sseq [])]);
     Sif None None (Ecast Cl2r (Evar "sat"%pstring Tbool)) (Sseq [Sbreak]) Sskip;
     Sexpr (Eassign (Evar "j"%pstring Tint)
             (Ebinop Badd (Ecast Cl2r (Evar "j"%pstring Tint)) (Eint 1 Tint) Tint) Tint)].

  Lemma wp_scan_db_clause_phases (ρ : region) (ss : list Stmt) (K : Kpred)
      (this kp db_lits_p bphs_p off_p len_p sat_p j_p : ptr)
      (qfk qs qks qdl qdla qbp qbpa qoff qlen : Qp)
      (N off len : Z) (l_db_lits bphs : list Z) :
    _this ρ = this ->
    _local ρ "off"%pstring = off_p ->
    _local ρ "len"%pstring = len_p ->
    _local ρ "sat"%pstring = sat_p ->
    _local ρ "j"%pstring   = j_p ->
    0 <= N <= MAX_KERNEL_VARS ->
    0 <= off ->
    0 <= len <= N + 1 ->
    off + len <= MAX_ARENA_CAP ->
    off + len <= Z.of_nat (length l_db_lits) ->
    Z.of_nat (length bphs) = N + 1 ->
    List.Forall (fun x => x = -1 \/ x = 1) bphs ->
    List.Forall (fun l => CdclModel.valid_lit_n N l) (z_slice l_db_lits off len) ->
    denoteModule inc_tu **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    kp ,, _field (Field kernel_cls (field_name.Id "db_lits"%pstring)) |-> primR (Tptr Tint) qdl$m (Vptr db_lits_p) **
    int_arrR qdla db_lits_p l_db_lits **
    this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) qbp$m (Vptr bphs_p) **
    int_arrR qbpa bphs_p bphs **
    off_p |-> primR Tint qoff$m (Vint off) **
    len_p |-> primR Tint qlen$m (Vint len) **
    sat_p |-> primR Tbool 1$m (Vbool false) **
    j_p   |-> primR Tint 1$m (Vint 0) **
    (Forall (sat_res : bool) (j_end : Z),
       [| sat_res = true <-> SatModel.sat_clause (phase_val bphs) (z_slice l_db_lits off len) |] -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       this |-> structR inc_cls qs$m -*
       kp |-> structR kernel_cls qks$m -*
       kp ,, _field (Field kernel_cls (field_name.Id "db_lits"%pstring)) |-> primR (Tptr Tint) qdl$m (Vptr db_lits_p) -*
       int_arrR qdla db_lits_p l_db_lits -*
       this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) qbp$m (Vptr bphs_p) -*
       int_arrR qbpa bphs_p bphs -*
       off_p |-> primR Tint qoff$m (Vint off) -*
       len_p |-> primR Tint qlen$m (Vint len) -*
       sat_p |-> primR Tbool 1$m (Vbool sat_res) -*
       j_p   |-> primR Tint 1$m (Vint j_end) -*
       wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Swhile None
            (Ebinop Blt (Ecast Cl2r (Evar "j"%pstring Tint)) (Ecast Cl2r (Evar "len"%pstring Tint)) Tbool)
            (Sseq scan_db_clause_body) :: ss) K.
  Proof.
    intros Hth Hloff Hllen Hlsat Hlj HN Hoff Hlen Hcap Hdl_len Hbphs_len Hbphs_ib Hcl_val.
    iIntros "(#Hmod & Hk & Hst & Hkst & Hpdl & Hldl & Hpbp & Hlbp & Hoff & Hlen & Hsat & Hj & Hnext)".
    set (Inv := fun rem : nat =>
      (Exists (j : Z) (sat_cur : bool),
         [| 0 <= j <= len /\
            rem = Z.to_nat (len - j) /\
            (sat_cur = true <-> SatModel.sat_clause (phase_val bphs) (z_slice l_db_lits off j)) |] **
         denoteModule inc_tu **
         this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
         this |-> structR inc_cls qs$m **
         kp |-> structR kernel_cls qks$m **
         kp ,, _field (Field kernel_cls (field_name.Id "db_lits"%pstring)) |-> primR (Tptr Tint) qdl$m (Vptr db_lits_p) **
         int_arrR qdla db_lits_p l_db_lits **
         this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) qbp$m (Vptr bphs_p) **
         int_arrR qbpa bphs_p bphs **
         off_p |-> primR Tint qoff$m (Vint off) **
         len_p |-> primR Tint qlen$m (Vint len) **
         sat_p |-> primR Tbool 1$m (Vbool sat_cur) **
         j_p   |-> primR Tint 1$m (Vint j))%I).
    set (Post :=
      (Exists (sat_res : bool) (j_end : Z),
         [| sat_res = true <-> SatModel.sat_clause (phase_val bphs) (z_slice l_db_lits off len) |] **
         this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
         this |-> structR inc_cls qs$m **
         kp |-> structR kernel_cls qks$m **
         kp ,, _field (Field kernel_cls (field_name.Id "db_lits"%pstring)) |-> primR (Tptr Tint) qdl$m (Vptr db_lits_p) **
         int_arrR qdla db_lits_p l_db_lits **
         this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) qbp$m (Vptr bphs_p) **
         int_arrR qbpa bphs_p bphs **
         off_p |-> primR Tint qoff$m (Vint off) **
         len_p |-> primR Tint qlen$m (Vint len) **
         sat_p |-> primR Tbool 1$m (Vbool sat_res) **
         j_p   |-> primR Tint 1$m (Vint j_end))%I).
    assert (Hlen_ib : int_bound len) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    assert (Hoff_ib : int_bound off) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
    iApply (wp_block_while_brk ρ _ scan_db_clause_body ss K Inv Post (Z.to_nat len)).
    - (* Fuel 0: *)
      unfold Inv, Post.
      iIntros "(%j & %sat_cur & (%Hj_b & %Hrem0 & %Hsat_iff) & #Hmod & Hk & Hst & Hkst & Hpdl & Hldl & Hpbp & Hlbp & Hoff & Hlen & Hsat & Hj)".
      assert (j = len) by lia; subst j.
      iApply (wp_cmp_locals inc_tu ρ Blt "j"%pstring "len"%pstring j_p len_p 1 qlen len len false
                with "[$Hj $Hlen Hk Hst Hkst Hpdl Hldl Hpbp Hlbp Hoff Hsat]");
        [exact Hlj | exact Hllen | exact Hlen_ib | exact Hlen_ib | solve_cmp |].
      iIntros (ft Hft) "[Hj Hlen]".
      iSplitR; [iPureIntro; exact (conj eq_refl Hft)|].
      iExists sat_cur, len; iFrame; iPureIntro; exact Hsat_iff.
    - (* Fuel S n: *)
      intros n; unfold Inv, Post.
      iIntros "(%j & %sat_cur & (%Hj_b & %HremS & %Hsat_iff) & #Hmod & Hk & Hst & Hkst & Hpdl & Hldl & Hpbp & Hlbp & Hoff & Hlen & Hsat & Hj)".
      assert (Hj_lt : j < len) by lia.
      assert (Hj_ib : int_bound j) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      iApply (wp_cmp_locals inc_tu ρ Blt "j"%pstring "len"%pstring j_p len_p 1 qlen j len true
                with "[$Hj $Hlen Hk Hst Hkst Hpdl Hldl Hpbp Hlbp Hoff Hsat]");
        [exact Hlj | exact Hllen | exact Hj_ib | exact Hlen_ib | solve_cmp |].
      iIntros (ft Hft) "[Hj Hlen]".
      iExists true; iSplitR; [iPureIntro; exact (conj eq_refl Hft)|].
      unfold scan_db_clause_body.
      (* `int p = off + j;` *)
      assert (Hp_ib : int_bound (off + j)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
      iStep (wp_decl_int_op_vars inc_tu _ "p"%pstring "off"%pstring "j"%pstring Badd)
        with "Hoff Hj";
        [discriminate | discriminate | exact Hloff | exact Hlj | exact Hoff_ib | exact Hj_ib | exact Hp_ib | reflexivity |].
      iIntros (p_p) "Hoff Hj Hp".
      (* `int lit = k->db_lits[p];` *)
      destruct (lookup_lt_is_Some_2 l_db_lits (Z.to_nat (off + j))) as [lit Hlit_lk]; [lia|].
      assert (Hlit_in : In lit (z_slice l_db_lits off len))
        by exact (lookup_in_z_slice l_db_lits off len j lit Hoff (conj (proj1 Hj_b) Hj_lt) Hlit_lk).
      pose proof Hcl_val as Hcl_fa; rewrite List.Forall_forall in Hcl_fa.
      pose proof (Hcl_fa lit Hlit_in) as Hvlit.
      pose proof (CdclModel.valid_lit_n_var _ _ Hvlit) as Hlv_bnd.
      assert (Hlit_ib : int_bound lit) by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
      assert (Hlit_abs : -2147483647 <= lit <= 2147483647) by (unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia).
      iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpdl Hldl Hp";
        [discriminate | exact Hth | reflexivity | lia | exact Hlit_lk |].
      iIntros (lit_p) "Hk Hst Hkst Hpdl Hldl Hp Hlit".
      (* `int lv = k->abs_lit(lit);` *)
      iStep wp_decl_k_abs_lit with "Hmod Hk Hst Hkst Hlit";
        [discriminate | exact Hth | reflexivity | exact Hlit_abs |].
      iIntros (lv_p) "Hk Hst Hkst Hlit Hlv".
      (* `int ph = best_phase_buf[lv];` *)
      change (SatModel.lit_var lit) with (Z.abs lit) in Hlv_bnd.
      destruct (lookup_Forall_bphs bphs (Z.abs lit) ltac:(lia) Hbphs_ib)
        as [ph [Hph_lk [Hph_eq [Hph_pm [Hph_ib _]]]]].
      iStep (wp_decl_int_arr_inc inc_tu _ "ph"%pstring inc_cls "best_phase_buf"%pstring "lv"%pstring false)
        with "Hpbp Hlbp Hlv Hst";
        [discriminate | exact Hth | reflexivity | lia | exact Hph_lk |].
      iIntros (ph_p) "Hpbp Hlbp Hlv Hst Hph".
      (* Shared continuation after `if (lit > 0) ... else ...`: *)
      set (ev_lit := SatModel.eval_lit (phase_val bphs) lit).
      set (sat_nxt := orb sat_cur ev_lit).
      assert (Hj1_ib : int_bound (j + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      iAssert (sat_p |-> primR Tbool 1$m (Vbool sat_nxt) -*
               lit_p |-> primR Tint 1$m (Vint lit) -*
               ph_p  |-> primR Tint 1$m (Vint ph) -*
               wp_block inc_tu _
                 [Sif None None (Ecast Cl2r (Evar "sat"%pstring Tbool)) (Sseq [Sbreak]) Sskip;
                  Sexpr (Eassign (Evar "j"%pstring Tint)
                          (Ebinop Badd (Ecast Cl2r (Evar "j"%pstring Tint)) (Eint 1 Tint) Tint) Tint)]
                 (Kdel_int ph_p (Kdel_int lv_p (Kdel_int lit_p (Kdel_int p_p
                    (Kloop_brk (Inv n) Post))))))
        with "[Hk Hst Hkst Hpdl Hldl Hpbp Hlbp Hoff Hlen Hj Hp Hlv]" as "Hjoin"; last first.
      + (* `if (lit > 0) { if (ph >= 0) sat = true; } else { if (ph < 0) sat = true; }` *)
        iApply (wp_block_if_seq_r inc_tu _ _ _ _ _ _ (bool_decide (lit > 0))
                  (lit_p |-> primR Tint 1$m (Vint lit))
                  with "[$Hlit Hph Hsat Hjoin]");
          [intros ?; apply (wp_cmp_local_const inc_tu _ Bgt "lit"%pstring lit_p 1 lit 0);
             [reflexivity | exact Hlit_ib | exact int_bound_0 | solve_cmp] |].
        iSplit.
        * iIntros (Hpos_b) "Hlit"; apply bool_decide_eq_true in Hpos_b.
          assert (Hev_eq : ev_lit = bool_decide (ph >= 0)).
          { unfold ev_lit; rewrite eval_lit_phase_val_pos; [|lia].
            rewrite -Hph_eq. destruct (Z.leb_spec 0 ph);
              [symmetry; apply bool_decide_eq_true_2; lia |
               symmetry; apply bool_decide_eq_false_2; lia]. }
          iApply (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (ph >= 0))
                    (ph_p |-> primR Tint 1$m (Vint ph))
                    with "[$Hph Hlit Hsat Hjoin]");
            [intros ?; apply (wp_cmp_local_const inc_tu _ Bge "ph"%pstring ph_p 1 ph 0);
               [reflexivity | exact Hph_ib | exact int_bound_0 | solve_cmp] |].
          iSplit.
          -- iIntros (Hge_b) "Hph".
             iStep (wp_stmt_set_local_bool inc_tu _ "sat"%pstring) with "Hsat";
               [exact cadical_inc_tu_cpp17 | repeat (apply local_Rbind_ne; [discriminate|]); exact Hlsat |].
             iIntros "Hsat".
             iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kseq_elim_normal.
             assert (Hsn : sat_nxt = true) by (unfold sat_nxt; rewrite Hev_eq Hge_b orb_true_r; reflexivity).
             iEval (rewrite -(f_equal Vbool Hsn)) in "Hsat".
             iApply ("Hjoin" with "Hsat Hlit Hph").
          -- iIntros (Hge_b) "Hph".
             iApply wp_block_nil. iApply Kseq_elim_normal.
             assert (Hsn : sat_nxt = sat_cur) by (unfold sat_nxt; rewrite Hev_eq Hge_b orb_false_r; reflexivity).
             iEval (rewrite -(f_equal Vbool Hsn)) in "Hsat".
             iApply ("Hjoin" with "Hsat Hlit Hph").
        * iIntros (Hpos_b) "Hlit"; apply bool_decide_eq_false in Hpos_b.
          assert (Hneg_lit : lit < 0) by (destruct Hvlit; lia).
          assert (Hev_eq : ev_lit = bool_decide (ph < 0)).
          { unfold ev_lit; rewrite eval_lit_phase_val_neg; [|lia].
            rewrite -Hph_eq. destruct (Z.ltb_spec ph 0);
              [symmetry; apply bool_decide_eq_true_2; lia |
               symmetry; apply bool_decide_eq_false_2; lia]. }
          iApply (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (ph < 0))
                    (ph_p |-> primR Tint 1$m (Vint ph))
                    with "[$Hph Hlit Hsat Hjoin]");
            [intros ?; apply (wp_cmp_local_const inc_tu _ Blt "ph"%pstring ph_p 1 ph 0);
               [reflexivity | exact Hph_ib | exact int_bound_0 | solve_cmp] |].
          iSplit.
          -- iIntros (Hlt_b) "Hph".
             iStep (wp_stmt_set_local_bool inc_tu _ "sat"%pstring) with "Hsat";
               [exact cadical_inc_tu_cpp17 | repeat (apply local_Rbind_ne; [discriminate|]); exact Hlsat |].
             iIntros "Hsat".
             iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kseq_elim_normal.
             assert (Hsn : sat_nxt = true) by (unfold sat_nxt; rewrite Hev_eq Hlt_b orb_true_r; reflexivity).
             iEval (rewrite -(f_equal Vbool Hsn)) in "Hsat".
             iApply ("Hjoin" with "Hsat Hlit Hph").
          -- iIntros (Hlt_b) "Hph".
             iApply wp_block_nil. iApply Kseq_elim_normal.
             assert (Hsn : sat_nxt = sat_cur) by (unfold sat_nxt; rewrite Hev_eq Hlt_b orb_false_r; reflexivity).
             iEval (rewrite -(f_equal Vbool Hsn)) in "Hsat".
             iApply ("Hjoin" with "Hsat Hlit Hph").
      + iIntros "Hsat Hlit Hph".
        iStep (wp_block_if_then_r inc_tu _ _ _ _ _ sat_nxt
                  (sat_p |-> primR Tbool 1$m (Vbool sat_nxt))) with "Hsat";
          [intros ?; apply wp_op_local_bool_only;
           repeat (apply local_Rbind_ne; [discriminate|]); exact Hlsat |].
        iSplit.
        * iIntros (Hsat_true) "Hsat".
          iApply wp_block_break.
          cbn [Kseq Kseq_inner].
          iApply (Kdel_int_elim ph_p ph); [exact Logic.I | iFrame "Hph"].
          iApply (Kdel_int_elim lv_p (Z.abs lit)); [exact Logic.I | iFrame "Hlv"].
          iApply (Kdel_int_elim lit_p lit); [exact Logic.I | iFrame "Hlit"].
          iApply (Kdel_int_elim p_p (off + j)); [exact Logic.I | iFrame "Hp"].
          iApply Kloop_brk_break.
          unfold Post; iExists sat_nxt, j.
          iFrame "Hk Hst Hkst Hpdl Hldl Hpbp Hlbp Hoff Hlen Hsat Hj".
          iPureIntro. split; [intros _ | intros _; exact Hsat_true].
          unfold sat_nxt in Hsat_true.
          apply orb_true_iff in Hsat_true as [Hprev | Hhit].
          -- pose proof (proj1 Hsat_iff Hprev) as Hsat_pre.
             assert (Htake : take (Z.to_nat j) (z_slice l_db_lits off len) =
                             z_slice l_db_lits off j).
             { unfold z_slice. rewrite take_take Nat.min_l; [reflexivity | lia]. }
             unfold SatModel.sat_clause in *.
             apply List.Exists_exists in Hsat_pre as [w [Hw Heval]].
             apply List.Exists_exists. exists w. split; [|exact Heval].
             rewrite -{1}(take_drop (Z.to_nat j) (z_slice l_db_lits off len)) Htake.
             apply in_or_app. left. exact Hw.
          -- unfold SatModel.sat_clause. apply List.Exists_exists.
             exists lit. exact (conj Hlit_in Hhit).
        * iIntros (_) "Hsat".
          iStep (wp_stmt_op_local_const inc_tu _ "j"%pstring Badd _ _ j_p j 1 (j + 1)) with "Hj";
            [exact cadical_inc_tu_cpp17 | repeat (apply local_Rbind_ne; [discriminate|]); exact Hlj |
             exact Hj_ib | exact int_bound_1 | exact Hj1_ib | reflexivity |].
          iIntros "Hj". iApply wp_block_nil.
          iApply (Kdel_int_elim ph_p ph);   [exact Logic.I | iFrame "Hph"].
          iApply (Kdel_int_elim lv_p (Z.abs lit)); [exact Logic.I | iFrame "Hlv"].
          iApply (Kdel_int_elim lit_p lit); [exact Logic.I | iFrame "Hlit"].
          iApply (Kdel_int_elim p_p (off + j)); [exact Logic.I | iFrame "Hp"].
          iApply Kloop_brk_normal. iNext.
          unfold Inv. iExists (j + 1), sat_nxt. iFrame "Hmod Hk Hst Hkst Hpdl Hldl Hpbp Hlbp Hoff Hlen Hsat Hj".
          iPureIntro. split; [lia | split; [lia|]].
          rewrite (z_slice_snoc l_db_lits off j lit Hoff (proj1 Hj_b) Hlit_lk).
          rewrite sat_clause_snoc_iff.
          unfold sat_nxt, ev_lit. rewrite orb_true_iff Hsat_iff. reflexivity.
    - (* Establish initial invariant + post continuation: *)
      iSplitR "Hnext".
      + unfold Inv. iExists 0, false.
        iFrame "Hmod Hk Hst Hkst Hpdl Hldl Hpbp Hlbp Hoff Hlen Hsat Hj".
        iPureIntro. split; [lia | split; [lia|]].
        rewrite z_slice_0. unfold SatModel.sat_clause; rewrite List.Exists_exists.
        split; [discriminate | intros [? [[] _]]].
      + unfold Post. iIntros "(%sat_res & %j_end & %Hsat_res & Hk & Hst & Hkst & Hpdl & Hldl & Hpbp & Hlbp & Hoff & Hlen & Hsat & Hj)".
        iApply ("Hnext" $! sat_res j_end with "[%] Hk Hst Hkst Hpdl Hldl Hpbp Hlbp Hoff Hlen Hsat Hj"); exact Hsat_res.
  Qed.

  (** Shared phase-init loop `while (v <= mv) { vv = k->val(v); if (vv > 0) ... else if (vv < 0) ... else ... }`
      used identically in `warmup_round()` and `walk_round()`: *)
  Definition init_bphs_from_val_vphase_body : list Stmt :=
    [Sdecl [Dvar "vv"%pstring Tint
              (Some (Emember_call true
                (inl (fn_val, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint])))
                k_expr [Ecast Cl2r (Evar "v"%pstring Tint)]))];
     Sif None None (Ebinop Bgt (Ecast Cl2r (Evar "vv"%pstring Tint)) (Eint 0 Tint) Tbool)
       (Sseq [Sexpr (Eassign
                (Esubscript
                  (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                 (field_name.Id "best_phase_buf"%pstring) false (Tptr Tint)))
                  (Ecast Cl2r (Evar "v"%pstring Tint)) Tint)
                (Ecast Cl2r (Evar "one"%pstring Tint)) Tint)])
       (Sif None None (Ebinop Blt (Ecast Cl2r (Evar "vv"%pstring Tint)) (Eint 0 Tint) Tbool)
          (Sseq [Sexpr (Eassign
                   (Esubscript
                     (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                    (field_name.Id "best_phase_buf"%pstring) false (Tptr Tint)))
                     (Ecast Cl2r (Evar "v"%pstring Tint)) Tint)
                   (Ecast Cl2r (Evar "neg_one"%pstring Tint)) Tint)])
          (Sseq [Sdecl [Dvar "ph"%pstring Tint
                          (Some (Ecast Cl2r
                            (Esubscript
                              (Ecast Cl2r (Emember true k_expr (field_name.Id "var_phase"%pstring) false (Tptr Tint)))
                              (Ecast Cl2r (Evar "v"%pstring Tint)) Tint)))];
                 Sif None None (Ebinop Bge (Ecast Cl2r (Evar "ph"%pstring Tint)) (Eint 0 Tint) Tbool)
                   (Sseq [Sexpr (Eassign
                            (Esubscript
                              (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                             (field_name.Id "best_phase_buf"%pstring) false (Tptr Tint)))
                              (Ecast Cl2r (Evar "v"%pstring Tint)) Tint)
                            (Ecast Cl2r (Evar "one"%pstring Tint)) Tint)])
                   (Sseq [Sexpr (Eassign
                            (Esubscript
                              (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                             (field_name.Id "best_phase_buf"%pstring) false (Tptr Tint)))
                              (Ecast Cl2r (Evar "v"%pstring Tint)) Tint)
                            (Ecast Cl2r (Evar "neg_one"%pstring Tint)) Tint)])]));
     Sexpr (Eassign (Evar "v"%pstring Tint)
             (Ebinop Badd (Ecast Cl2r (Evar "v"%pstring Tint)) (Eint 1 Tint) Tint) Tint)].

  Lemma wp_init_bphs_from_val_vphase (ρ : region) (ss : list Stmt) (K : Kpred)
      (this kp bphs_p one_p neg_one_p mv_p v_p : ptr)
      (qfk qs qks qc qbp q1 qm1 qmv : Qp)
      (nc : Z) (c0 : CoreData) (bphs0 : list Z) :
    _this ρ = this ->
    _local ρ "one"%pstring     = one_p ->
    _local ρ "neg_one"%pstring = neg_one_p ->
    _local ρ "mv"%pstring      = mv_p ->
    _local ρ "v"%pstring       = v_p ->
    CoreWF nc c0 ->
    Z.of_nat (length bphs0) = c0.(kc_max_var) + 1 ->
    List.Forall (fun x => x = -1 \/ x = 1) bphs0 ->
    denoteModule inc_tu **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    coreR kp qc c0 **
    this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) qbp$m (Vptr bphs_p) **
    int_arrR 1 bphs_p bphs0 **
    one_p     |-> primR Tint q1$m (Vint 1) **
    neg_one_p |-> primR Tint qm1$m (Vint (-1)) **
    mv_p      |-> primR Tint qmv$m (Vint c0.(kc_max_var)) **
    v_p       |-> primR Tint 1$m (Vint 1) **
    (Forall bphs' : list Z,
       [| Z.of_nat (length bphs') = c0.(kc_max_var) + 1 /\
          List.Forall (fun x => x = -1 \/ x = 1) bphs' |] -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       this |-> structR inc_cls qs$m -*
       kp |-> structR kernel_cls qks$m -*
       coreR kp qc c0 -*
       this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) qbp$m (Vptr bphs_p) -*
       int_arrR 1 bphs_p bphs' -*
       one_p     |-> primR Tint q1$m (Vint 1) -*
       neg_one_p |-> primR Tint qm1$m (Vint (-1)) -*
       mv_p      |-> primR Tint qmv$m (Vint c0.(kc_max_var)) -*
       v_p       |-> primR Tint 1$m (Vint (c0.(kc_max_var) + 1)) -*
       wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Swhile None
            (Ebinop Ble (Ecast Cl2r (Evar "v"%pstring Tint)) (Ecast Cl2r (Evar "mv"%pstring Tint)) Tbool)
            (Sseq init_bphs_from_val_vphase_body) :: ss) K.
  Proof.
    intros Hth Hlone Hlneg Hlmv Hlv Hcwf Hbphs_len Hbphs_fa.
    set (N := c0.(kc_max_var)).
    pose proof (cwf_vars_bnd _ _ Hcwf) as HN.
    pose proof (cwf_len_vphase _ _ Hcwf) as Hlvp_len.
    pose proof (cwf_ib_vphase _ _ Hcwf) as Hlvp_fa.
    assert (HN_ib : int_bound N) by (unfold int_bound, N, MAX_KERNEL_VARS in *; lia).
    iIntros "(#Hmod & Hk & Hst & Hkst & Hcore & Hpbp & Hlbp & Hone & Hneg & Hmv & Hv & Hnext)".
    set (Inv := fun rem : nat =>
      (Exists (v : Z) (bphs : list Z),
         [| 1 <= v <= N + 1 /\
            rem = Z.to_nat (N + 1 - v) /\
            Z.of_nat (length bphs) = N + 1 /\
            List.Forall (fun x => x = -1 \/ x = 1) bphs |] **
         denoteModule inc_tu **
         this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
         this |-> structR inc_cls qs$m **
         kp |-> structR kernel_cls qks$m **
         coreR kp qc c0 **
         this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) qbp$m (Vptr bphs_p) **
         int_arrR 1 bphs_p bphs **
         one_p     |-> primR Tint q1$m (Vint 1) **
         neg_one_p |-> primR Tint qm1$m (Vint (-1)) **
         mv_p      |-> primR Tint qmv$m (Vint N) **
         v_p       |-> primR Tint 1$m (Vint v))%I).
    set (Post :=
      (Exists bphs' : list Z,
         [| Z.of_nat (length bphs') = N + 1 /\
            List.Forall (fun x => x = -1 \/ x = 1) bphs' |] **
         this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
         this |-> structR inc_cls qs$m **
         kp |-> structR kernel_cls qks$m **
         coreR kp qc c0 **
         this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) qbp$m (Vptr bphs_p) **
         int_arrR 1 bphs_p bphs' **
         one_p     |-> primR Tint q1$m (Vint 1) **
         neg_one_p |-> primR Tint qm1$m (Vint (-1)) **
         mv_p      |-> primR Tint qmv$m (Vint N) **
         v_p       |-> primR Tint 1$m (Vint (N + 1)))%I).
    iApply (wp_block_while_brk ρ _ init_bphs_from_val_vphase_body ss K Inv Post (Z.to_nat N)).
    - (* Fuel 0: *)
      unfold Inv, Post.
      iIntros "(%v & %bphs & (%Hv_b & %Hrem0 & %Hlen_b & %Hfa_b) & #Hmod & Hk & Hst & Hkst & Hcore & Hpbp & Hlbp & Hone & Hneg & Hmv & Hv)".
      assert (v = N + 1) by lia; subst v.
      assert (HN1_ib : int_bound (N + 1)) by (unfold int_bound, N, MAX_KERNEL_VARS in *; lia).
      iApply (wp_cmp_locals inc_tu ρ Ble "v"%pstring "mv"%pstring v_p mv_p 1 qmv (N + 1) N false
                with "[$Hv $Hmv Hk Hst Hkst Hcore Hpbp Hlbp Hone Hneg]");
        [exact Hlv | exact Hlmv | exact HN1_ib | exact HN_ib | solve_cmp |].
      iIntros (ft Hft) "[Hv Hmv]".
      iSplitR; [iPureIntro; exact (conj eq_refl Hft)|].
      iExists bphs; iFrame; iPureIntro; exact (conj Hlen_b Hfa_b).
    - (* Fuel S n: *)
      intros n; unfold Inv, Post.
      iIntros "(%v & %bphs & (%Hv_b & %HremS & %Hlen_b & %Hfa_b) & #Hmod & Hk & Hst & Hkst & Hcore & Hpbp & Hlbp & Hone & Hneg & Hmv & Hv)".
      assert (Hv_le : v <= N) by lia.
      assert (Hv_ib : int_bound v) by (unfold int_bound, N, MAX_KERNEL_VARS in *; lia).
      assert (Hv1_ib : int_bound (v + 1)) by (unfold int_bound, N, MAX_KERNEL_VARS in *; lia).
      assert (Hvlit : CdclModel.valid_lit_n c0.(kc_max_var) v) by (unfold CdclModel.valid_lit_n; fold N; lia).
      iApply (wp_cmp_locals inc_tu ρ Ble "v"%pstring "mv"%pstring v_p mv_p 1 qmv v N true
                with "[$Hv $Hmv Hk Hst Hkst Hcore Hpbp Hlbp Hone Hneg]");
        [exact Hlv | exact Hlmv | exact Hv_ib | exact HN_ib | solve_cmp |].
      iIntros (ft Hft) "[Hv Hmv]".
      iExists true; iSplitR; [iPureIntro; exact (conj eq_refl Hft)|].
      unfold init_bphs_from_val_vphase_body.
      (* `int vv = k->val(v);` *)
      destruct (cwf_vals_sym _ _ Hcwf v Hvlit) as [Hvv_tri _].
      assert (Hvv_ib : int_bound (assign_of_core c0 v)) by (unfold int_bound; lia).
      iStep sl_wp_decl_k_val with "Hmod Hk Hst Hkst Hcore Hv";
        [discriminate | exact Hth | exact Hlv | exact Hcwf | exact Hvlit |].
      iIntros (vv_p) "Hk Hst Hkst Hcore Hv Hvv".
      destruct (lookup_lt_is_Some_2 bphs (Z.to_nat v)) as [old_bp Hold_bp]; [lia|].
      (* Continuation after setting `best_phase_buf[v]` to `new_bp` in `{-1, 1}`: *)
      iAssert (Forall bphs1 : list Z,
                 [| Z.of_nat (length bphs1) = N + 1 /\
                    List.Forall (fun x => x = -1 \/ x = 1) bphs1 |] -*
                 this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
                 this |-> structR inc_cls qs$m -*
                 kp |-> structR kernel_cls qks$m -*
                 coreR kp qc c0 -*
                 this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) qbp$m (Vptr bphs_p) -*
                 int_arrR 1 bphs_p bphs1 -*
                 one_p     |-> primR Tint q1$m (Vint 1) -*
                 neg_one_p |-> primR Tint qm1$m (Vint (-1)) -*
                 v_p       |-> primR Tint 1$m (Vint v) -*
                 vv_p      |-> primR Tint 1$m (Vint (assign_of_core c0 v)) -*
                 wp_block inc_tu _
                   [Sexpr (Eassign (Evar "v"%pstring Tint)
                            (Ebinop Badd (Ecast Cl2r (Evar "v"%pstring Tint)) (Eint 1 Tint) Tint) Tint)]
                   (Kdel_int vv_p (Kloop_brk (Inv n) Post)))
        with "[Hmv]" as "Hjoin"; last first.
      + (* `if (vv > 0) ... else if (vv < 0) ... else ...` *)
        iApply (sl_wp_block_if_elif_r_inc _ _ _ _ _ _ (bool_decide (assign_of_core c0 v > 0))
                  (vv_p |-> primR Tint 1$m (Vint (assign_of_core c0 v)))
                  with "[$Hvv Hk Hst Hkst Hcore Hpbp Hlbp Hone Hneg Hv Hjoin]");
          [intros ?; apply (wp_cmp_local_const inc_tu _ Bgt "vv"%pstring vv_p 1 _ 0);
             [reflexivity | exact Hvv_ib | exact int_bound_0 | solve_cmp] |].
        iSplit.
        * iIntros (_) "Hvv".
          iStep (wp_stmt_set_arr_vars_inc inc_tu _ inc_cls "best_phase_buf"%pstring "v"%pstring "one"%pstring)
            with "Hpbp Hlbp Hst Hv Hone";
            [exact cadical_inc_tu_cpp17 | exact Hth |
             apply local_Rbind_ne; [discriminate | exact Hlv] |
             apply local_Rbind_ne; [discriminate | exact Hlone] |
             lia | exact Hold_bp |].
          iIntros "Hpbp Hlbp Hst Hv Hone".
          iApply wp_block_nil. iApply Kseq_elim_normal.
          iApply ("Hjoin" $! (<[Z.to_nat v := 1]> bphs) with "[%] Hk Hst Hkst Hcore Hpbp Hlbp Hone Hneg Hv Hvv").
          split; [rewrite length_insert; exact Hlen_b | apply Forall_insert_Z; [exact Hfa_b | right; reflexivity]].
        * iIntros (_) "Hvv".
          iApply (sl_wp_if_seq_r_inc _ _ _ _ _ _ (bool_decide (assign_of_core c0 v < 0))
                    (vv_p |-> primR Tint 1$m (Vint (assign_of_core c0 v)))
                    with "[$Hvv Hk Hst Hkst Hcore Hpbp Hlbp Hone Hneg Hv Hjoin]");
            [intros ?; apply (wp_cmp_local_const inc_tu _ Blt "vv"%pstring vv_p 1 _ 0);
               [reflexivity | exact Hvv_ib | exact int_bound_0 | solve_cmp] |].
          iSplit.
          -- iIntros (_) "Hvv".
             iStep (wp_stmt_set_arr_vars_inc inc_tu _ inc_cls "best_phase_buf"%pstring "v"%pstring "neg_one"%pstring)
               with "Hpbp Hlbp Hst Hv Hneg";
               [exact cadical_inc_tu_cpp17 | exact Hth |
                apply local_Rbind_ne; [discriminate | exact Hlv] |
                apply local_Rbind_ne; [discriminate | exact Hlneg] |
                lia | exact Hold_bp |].
             iIntros "Hpbp Hlbp Hst Hv Hneg".
             iApply wp_block_nil. iApply Kseq_elim_normal.
             iApply ("Hjoin" $! (<[Z.to_nat v := -1]> bphs) with "[%] Hk Hst Hkst Hcore Hpbp Hlbp Hone Hneg Hv Hvv").
             split; [rewrite length_insert; exact Hlen_b | apply Forall_insert_Z; [exact Hfa_b | left; reflexivity]].
          -- iIntros (_) "Hvv".
             (* `int ph = k->var_phase[v];` *)
             destruct (lookup_Forall_bphs c0.(l_vphase) v ltac:(fold N in Hlvp_len; lia) Hlvp_fa)
               as [ph [Hph_lk [_ [_ [Hph_ib _]]]]].
             iEval (unfold coreR) in "Hcore".
             iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
             iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpp Hvphase Hv";
               [discriminate | exact Hth | apply local_Rbind_ne; [discriminate | exact Hlv] | lia | exact Hph_lk |].
             iIntros (ph_p) "Hk Hst Hkst Hpp Hvphase Hv Hph".
             iAssert (coreR kp qc c0)
               with "[Hm Hu Hl Hts Hp He Hpv Hpl Hpt Hpr Hpp Hpe Hptr Hpc Hvals Hvlevel Hvtrail Hvreason Hvphase Hvelim Htrail Hctrl]"
               as "Hcore"; [unfold coreR; iFrame|].
             iApply (wp_block_if_seq_r inc_tu _ _ _ _ [] _ (bool_decide (ph >= 0))
                       (ph_p |-> primR Tint 1$m (Vint ph))
                       with "[$Hph Hk Hst Hkst Hcore Hpbp Hlbp Hone Hneg Hv Hvv Hjoin]");
               [intros ?; apply (wp_cmp_local_const inc_tu _ Bge "ph"%pstring ph_p 1 ph 0);
                  [reflexivity | exact Hph_ib | exact int_bound_0 | solve_cmp] |].
             iSplit.
             ++ iIntros (_) "Hph".
                iStep (wp_stmt_set_arr_vars_inc inc_tu _ inc_cls "best_phase_buf"%pstring "v"%pstring "one"%pstring)
                  with "Hpbp Hlbp Hst Hv Hone";
                  [exact cadical_inc_tu_cpp17 | exact Hth |
                   repeat (apply local_Rbind_ne; [discriminate|]); exact Hlv |
                   repeat (apply local_Rbind_ne; [discriminate|]); exact Hlone |
                   lia | exact Hold_bp |].
                iIntros "Hpbp Hlbp Hst Hv Hone".
                iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                iApply (Kdel_int_elim ph_p ph); [exact Logic.I | iFrame "Hph"].
                iApply Kseq_elim_normal.
                iApply ("Hjoin" $! (<[Z.to_nat v := 1]> bphs) with "[%] Hk Hst Hkst Hcore Hpbp Hlbp Hone Hneg Hv Hvv").
                split; [rewrite length_insert; exact Hlen_b | apply Forall_insert_Z; [exact Hfa_b | right; reflexivity]].
             ++ iIntros (_) "Hph".
                iStep (wp_stmt_set_arr_vars_inc inc_tu _ inc_cls "best_phase_buf"%pstring "v"%pstring "neg_one"%pstring)
                  with "Hpbp Hlbp Hst Hv Hneg";
                  [exact cadical_inc_tu_cpp17 | exact Hth |
                   repeat (apply local_Rbind_ne; [discriminate|]); exact Hlv |
                   repeat (apply local_Rbind_ne; [discriminate|]); exact Hlneg |
                   lia | exact Hold_bp |].
                iIntros "Hpbp Hlbp Hst Hv Hneg".
                iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                iApply (Kdel_int_elim ph_p ph); [exact Logic.I | iFrame "Hph"].
                iApply Kseq_elim_normal.
                iApply ("Hjoin" $! (<[Z.to_nat v := -1]> bphs) with "[%] Hk Hst Hkst Hcore Hpbp Hlbp Hone Hneg Hv Hvv").
                split; [rewrite length_insert; exact Hlen_b | apply Forall_insert_Z; [exact Hfa_b | left; reflexivity]].
      + iIntros (bphs1 [Hlen1 Hfa1]) "Hk Hst Hkst Hcore Hpbp Hlbp Hone Hneg Hv Hvv".
        iStep (wp_stmt_op_local_const inc_tu _ "v"%pstring Badd _ _ v_p v 1 (v + 1)) with "Hv";
          [exact cadical_inc_tu_cpp17 | apply local_Rbind_ne; [discriminate | exact Hlv] |
           exact Hv_ib | exact int_bound_1 | exact Hv1_ib | reflexivity |].
        iIntros "Hv". iApply wp_block_nil.
        iApply (Kdel_int_elim vv_p (assign_of_core c0 v)); [exact Logic.I | iFrame "Hvv"].
        iApply Kloop_brk_normal. iNext.
        unfold Inv. iExists (v + 1), bphs1.
        iFrame "Hmod Hk Hst Hkst Hcore Hpbp Hlbp Hone Hneg Hmv Hv".
        iPureIntro; split; [lia | split; [lia | exact (conj Hlen1 Hfa1)]].
    - (* Establish initial invariant + post continuation: *)
      iSplitR "Hnext".
      + unfold Inv. iExists 1, bphs0.
        iFrame "Hmod Hk Hst Hkst Hcore Hpbp Hlbp Hone Hneg Hmv Hv".
        iPureIntro; split; [lia | split; [lia | exact (conj Hbphs_len Hbphs_fa)]].
      + unfold Post. iIntros "(%bphs' & %Hb' & Hk & Hst & Hkst & Hcore & Hpbp & Hlbp & Hone & Hneg & Hmv & Hv)".
        iApply ("Hnext" $! bphs' with "[%] Hk Hst Hkst Hcore Hpbp Hlbp Hone Hneg Hmv Hv"); exact Hb'.
  Qed.

  (** Shared assumption phase-override loop in `lucky_phases()` (Test 1 & Test 2): *)
  Definition set_lucky_assump_body : list Stmt :=
    [Sdecl [Dvar "alit"%pstring Tint
              (Some (Ecast Cl2r
                (Esubscript
                  (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                 (field_name.Id "assump_buf"%pstring) false (Tptr Tint)))
                  (Ecast Cl2r (Evar "ai"%pstring Tint)) Tint)))];
     Sdecl [Dvar "av"%pstring Tint
              (Some (Emember_call true
                (inl (fn_abs_lit, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint])))
                k_expr [Ecast Cl2r (Evar "alit"%pstring Tint)]))];
     Sif None None (Ebinop Bgt (Ecast Cl2r (Evar "alit"%pstring Tint)) (Eint 0 Tint) Tbool)
       (Sseq [Sexpr (Eassign
                (Esubscript
                  (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                 (field_name.Id "best_phase_buf"%pstring) false (Tptr Tint)))
                  (Ecast Cl2r (Evar "av"%pstring Tint)) Tint)
                (Ecast Cl2r (Evar "one"%pstring Tint)) Tint)])
       (Sseq [Sexpr (Eassign
                (Esubscript
                  (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                 (field_name.Id "best_phase_buf"%pstring) false (Tptr Tint)))
                  (Ecast Cl2r (Evar "av"%pstring Tint)) Tint)
                (Ecast Cl2r (Evar "neg_one"%pstring Tint)) Tint)]);
     Sexpr (Eassign (Evar "ai"%pstring Tint)
             (Ebinop Badd (Ecast Cl2r (Evar "ai"%pstring Tint)) (Eint 1 Tint) Tint) Tint)].

  Lemma wp_set_lucky_assump_phases (ρ : region) (ss : list Stmt) (K : Kpred)
      (this kp bphs_p one_p neg_one_p ai_p : ptr)
      (qfk qs qks qiq qbp q1 qm1 : Qp)
      (N : Z) (uvar_fn : SatModel.var -> bool) (iq : IncQueryData) (bphs0 : list Z) :
    _this ρ = this ->
    _local ρ "one"%pstring     = one_p ->
    _local ρ "neg_one"%pstring = neg_one_p ->
    _local ρ "ai"%pstring      = ai_p ->
    0 <= N <= MAX_KERNEL_VARS ->
    IncQueryWF N uvar_fn iq ->
    Z.of_nat (length bphs0) = N + 1 ->
    List.Forall (fun x => x = -1 \/ x = 1) bphs0 ->
    denoteModule inc_tu **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    incQueryR this qiq iq **
    this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) qbp$m (Vptr bphs_p) **
    int_arrR 1 bphs_p bphs0 **
    one_p     |-> primR Tint q1$m (Vint 1) **
    neg_one_p |-> primR Tint qm1$m (Vint (-1)) **
    ai_p      |-> primR Tint 1$m (Vint 0) **
    (Forall bphs' : list Z,
       [| Z.of_nat (length bphs') = N + 1 /\
          List.Forall (fun x => x = -1 \/ x = 1) bphs' |] -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       this |-> structR inc_cls qs$m -*
       kp |-> structR kernel_cls qks$m -*
       incQueryR this qiq iq -*
       this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) qbp$m (Vptr bphs_p) -*
       int_arrR 1 bphs_p bphs' -*
       one_p     |-> primR Tint q1$m (Vint 1) -*
       neg_one_p |-> primR Tint qm1$m (Vint (-1)) -*
       ai_p      |-> primR Tint 1$m (Vint iq.(iq_num_assumptions)) -*
       wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Swhile None
            (Ebinop Blt (Ecast Cl2r (Evar "ai"%pstring Tint))
              (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                             (field_name.Id "num_assumptions"%pstring) false Tint)) Tbool)
            (Sseq set_lucky_assump_body) :: ss) K.
  Proof.
    intros Hth Hlone Hlneg Hlai HN Hqry Hbphs_len Hbphs_fa.
    pose proof (iqwf_na_bnd _ _ _ Hqry) as Hna_bnd.
    pose proof (iqwf_acap_bnd _ _ _ Hqry) as Hacap_bnd.
    pose proof (iqwf_len_assump _ _ _ Hqry) as Hla_len.
    pose proof (iqwf_assumps _ _ _ Hqry) as Ha_val.
    assert (Hna_ib : int_bound iq.(iq_num_assumptions)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
    iIntros "(#Hmod & Hk & Hst & Hkst & Hqry & Hpbp & Hlbp & Hone & Hneg & Hai & Hnext)".
    iEval (unfold incQueryR) in "Hqry".
    iDestruct "Hqry" as "(Hna & Hacap & Hhc & Huc & Hfc & Hcbl & Hcbt & Hcsz & Hpa & Hpf & Hpcb & Hpc & Hla & Hlf & Hlcb & Hlcbuf)".
    set (Inv := fun rem : nat =>
      (Exists (ai : Z) (bphs : list Z),
         [| 0 <= ai <= iq.(iq_num_assumptions) /\
            rem = Z.to_nat (iq.(iq_num_assumptions) - ai) /\
            Z.of_nat (length bphs) = N + 1 /\
            List.Forall (fun x => x = -1 \/ x = 1) bphs |] **
         denoteModule inc_tu **
         this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
         this |-> structR inc_cls qs$m **
         kp |-> structR kernel_cls qks$m **
         this ,, _field (Field inc_cls (field_name.Id "num_assumptions"%pstring)) |-> primR Tint qiq$m (Vint iq.(iq_num_assumptions)) **
         this ,, _field (Field inc_cls (field_name.Id "assump_buf"%pstring)) |-> primR (Tptr Tint) qiq$m (Vptr iq.(p_assump)) **
         int_arrR qiq iq.(p_assump) iq.(l_assump) **
         this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) qbp$m (Vptr bphs_p) **
         int_arrR 1 bphs_p bphs **
         one_p     |-> primR Tint q1$m (Vint 1) **
         neg_one_p |-> primR Tint qm1$m (Vint (-1)) **
         ai_p      |-> primR Tint 1$m (Vint ai))%I).
    set (Post :=
      (Exists bphs' : list Z,
         [| Z.of_nat (length bphs') = N + 1 /\
            List.Forall (fun x => x = -1 \/ x = 1) bphs' |] **
         this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
         this |-> structR inc_cls qs$m **
         kp |-> structR kernel_cls qks$m **
         this ,, _field (Field inc_cls (field_name.Id "num_assumptions"%pstring)) |-> primR Tint qiq$m (Vint iq.(iq_num_assumptions)) **
         this ,, _field (Field inc_cls (field_name.Id "assump_buf"%pstring)) |-> primR (Tptr Tint) qiq$m (Vptr iq.(p_assump)) **
         int_arrR qiq iq.(p_assump) iq.(l_assump) **
         this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) qbp$m (Vptr bphs_p) **
         int_arrR 1 bphs_p bphs' **
         one_p     |-> primR Tint q1$m (Vint 1) **
         neg_one_p |-> primR Tint qm1$m (Vint (-1)) **
         ai_p      |-> primR Tint 1$m (Vint iq.(iq_num_assumptions)))%I).
    iApply (wp_block_while_brk ρ _ set_lucky_assump_body ss K Inv Post (Z.to_nat iq.(iq_num_assumptions))).
    - (* Fuel 0: *)
      unfold Inv, Post.
      iIntros "(%ai & %bphs & (%Hai_b & %Hrem0 & %Hlen_b & %Hfa_b) & #Hmod & Hk & Hst & Hkst & Hna & Hpa & Hla & Hpbp & Hlbp & Hone & Hneg & Hai)".
      assert (ai = iq.(iq_num_assumptions)) by lia; subst ai.
      iApply (wp_cmp_local_field inc_tu ρ Blt "ai"%pstring inc_cls "num_assumptions"%pstring
                ai_p this 1 qiq qs iq.(iq_num_assumptions) iq.(iq_num_assumptions) false
                with "[$Hai $Hna $Hst Hk Hkst Hpa Hla Hpbp Hlbp Hone Hneg]");
        [exact Hlai | exact Hth | exact Hna_ib | exact Hna_ib | solve_cmp |].
      iIntros (ft Hft) "(Hai & Hna & Hst)".
      iSplitR; [iPureIntro; exact (conj eq_refl Hft)|].
      iExists bphs; iFrame; iPureIntro; exact (conj Hlen_b Hfa_b).
    - (* Fuel S n: *)
      intros n; unfold Inv, Post.
      iIntros "(%ai & %bphs & (%Hai_b & %HremS & %Hlen_b & %Hfa_b) & #Hmod & Hk & Hst & Hkst & Hna & Hpa & Hla & Hpbp & Hlbp & Hone & Hneg & Hai)".
      assert (Hai_lt : ai < iq.(iq_num_assumptions)) by lia.
      assert (Hai_ib : int_bound ai) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
      assert (Hai1_ib : int_bound (ai + 1)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
      iApply (wp_cmp_local_field inc_tu ρ Blt "ai"%pstring inc_cls "num_assumptions"%pstring
                ai_p this 1 qiq qs ai iq.(iq_num_assumptions) true
                with "[$Hai $Hna $Hst Hk Hkst Hpa Hla Hpbp Hlbp Hone Hneg]");
        [exact Hlai | exact Hth | exact Hai_ib | exact Hna_ib | solve_cmp |].
      iIntros (ft Hft) "(Hai & Hna & Hst)".
      iExists true; iSplitR; [iPureIntro; exact (conj eq_refl Hft)|].
      unfold set_lucky_assump_body.
      destruct (lookup_lt_is_Some_2 iq.(l_assump) (Z.to_nat ai)) as [alit Halit_lk]; [lia|].
      assert (Halit_in : In alit (assump_list_of iq)).
      { unfold assump_list_of. apply In_iff_lookup. exists (Z.to_nat ai).
        rewrite lookup_take_lt; [exact Halit_lk | lia]. }
      pose proof Ha_val as Ha_fa; rewrite List.Forall_forall in Ha_fa.
      pose proof (proj1 (Ha_fa alit Halit_in)) as Hvalit.
      pose proof (CdclModel.valid_lit_n_var _ _ Hvalit) as Hav_bnd.
      change (SatModel.lit_var alit) with (Z.abs alit) in Hav_bnd.
      assert (Halit_ib : int_bound alit) by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
      assert (Halit_abs : -2147483647 <= alit <= 2147483647) by (unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia).
      (* `int alit = assump_buf[ai];` *)
      iStep (wp_decl_int_arr_inc inc_tu _ "alit"%pstring inc_cls "assump_buf"%pstring "ai"%pstring false)
        with "Hpa Hla Hai Hst";
        [discriminate | exact Hth | exact Hlai | lia | exact Halit_lk |].
      iIntros (alit_p) "Hpa Hla Hai Hst Halit".
      (* `int av = k->abs_lit(alit);` *)
      iStep wp_decl_k_abs_lit with "Hmod Hk Hst Hkst Halit";
        [discriminate | exact Hth | reflexivity | exact Halit_abs |].
      iIntros (av_p) "Hk Hst Hkst Halit Hav".
      destruct (lookup_lt_is_Some_2 bphs (Z.to_nat (Z.abs alit))) as [old_bp Hold_bp]; [lia|].
      iApply (wp_block_if_seq_r inc_tu _ _ _ _ _ _ (bool_decide (alit > 0))
                (alit_p |-> primR Tint 1$m (Vint alit))
                with "[$Halit Hk Hst Hkst Hna Hpa Hla Hpbp Hlbp Hone Hneg Hai Hav]");
        [intros ?; apply (wp_cmp_local_const inc_tu _ Bgt "alit"%pstring alit_p 1 alit 0);
           [reflexivity | exact Halit_ib | exact int_bound_0 | solve_cmp] |].
      iSplit.
      + iIntros (_) "Halit".
        iStep (wp_stmt_set_arr_vars_inc inc_tu _ inc_cls "best_phase_buf"%pstring "av"%pstring "one"%pstring)
          with "Hpbp Hlbp Hst Hav Hone";
          [exact cadical_inc_tu_cpp17 | exact Hth | reflexivity |
           repeat (apply local_Rbind_ne; [discriminate|]); exact Hlone |
           lia | exact Hold_bp |].
        iIntros "Hpbp Hlbp Hst Hav Hone".
        iApply wp_block_nil. iApply Kseq_elim_normal.
        iStep (wp_stmt_op_local_const inc_tu _ "ai"%pstring Badd _ _ ai_p ai 1 (ai + 1)) with "Hai";
          [exact cadical_inc_tu_cpp17 | repeat (apply local_Rbind_ne; [discriminate|]); exact Hlai |
           exact Hai_ib | exact int_bound_1 | exact Hai1_ib | reflexivity |].
        iIntros "Hai". iApply wp_block_nil.
        iApply (Kdel_int_elim av_p (Z.abs alit)); [exact Logic.I | iFrame "Hav"].
        iApply (Kdel_int_elim alit_p alit); [exact Logic.I | iFrame "Halit"].
        iApply Kloop_brk_normal. iNext.
        unfold Inv. iExists (ai + 1), (<[Z.to_nat (Z.abs alit) := 1]> bphs).
        iFrame "Hmod Hk Hst Hkst Hna Hpa Hla Hpbp Hlbp Hone Hneg Hai".
        iPureIntro; split; [lia | split; [lia | split; [rewrite length_insert; exact Hlen_b |
          apply Forall_insert_Z; [exact Hfa_b | right; reflexivity]]]].
      + iIntros (_) "Halit".
        iStep (wp_stmt_set_arr_vars_inc inc_tu _ inc_cls "best_phase_buf"%pstring "av"%pstring "neg_one"%pstring)
          with "Hpbp Hlbp Hst Hav Hneg";
          [exact cadical_inc_tu_cpp17 | exact Hth | reflexivity |
           repeat (apply local_Rbind_ne; [discriminate|]); exact Hlneg |
           lia | exact Hold_bp |].
        iIntros "Hpbp Hlbp Hst Hav Hneg".
        iApply wp_block_nil. iApply Kseq_elim_normal.
        iStep (wp_stmt_op_local_const inc_tu _ "ai"%pstring Badd _ _ ai_p ai 1 (ai + 1)) with "Hai";
          [exact cadical_inc_tu_cpp17 | repeat (apply local_Rbind_ne; [discriminate|]); exact Hlai |
           exact Hai_ib | exact int_bound_1 | exact Hai1_ib | reflexivity |].
        iIntros "Hai". iApply wp_block_nil.
        iApply (Kdel_int_elim av_p (Z.abs alit)); [exact Logic.I | iFrame "Hav"].
        iApply (Kdel_int_elim alit_p alit); [exact Logic.I | iFrame "Halit"].
        iApply Kloop_brk_normal. iNext.
        unfold Inv. iExists (ai + 1), (<[Z.to_nat (Z.abs alit) := -1]> bphs).
        iFrame "Hmod Hk Hst Hkst Hna Hpa Hla Hpbp Hlbp Hone Hneg Hai".
        iPureIntro; split; [lia | split; [lia | split; [rewrite length_insert; exact Hlen_b |
          apply Forall_insert_Z; [exact Hfa_b | left; reflexivity]]]].
    - (* Establish initial invariant + post continuation: *)
      iSplitR "Hacap Hhc Huc Hfc Hcbl Hcbt Hcsz Hpf Hpcb Hpc Hlf Hlcb Hlcbuf Hnext".
      + unfold Inv. iExists 0, bphs0.
        iFrame "Hmod Hk Hst Hkst Hna Hpa Hla Hpbp Hlbp Hone Hneg Hai".
        iPureIntro; split; [lia | split; [lia | exact (conj Hbphs_len Hbphs_fa)]].
      + unfold Post. iIntros "(%bphs' & %Hb' & Hk & Hst & Hkst & Hna & Hpa & Hla & Hpbp & Hlbp & Hone & Hneg & Hai)".
        iApply ("Hnext" $! bphs' with "[%] Hk Hst Hkst [$Hna $Hacap $Hhc $Huc $Hfc $Hcbl $Hcbt $Hcsz $Hpa $Hpf $Hpcb $Hpc $Hla $Hlf $Hlcb $Hlcbuf] Hpbp Hlbp Hone Hneg Hai");
          exact Hb'.
  Qed.

(* ========================================================================== *)
(** ** 3. `check_candidate_phases_sat` & `check_phases_orig_sat`              *)
(* ========================================================================== *)

  (** Shared raw specification of `IncrementalKernel::check_candidate_phases_sat()`
      (usable under BOTH `IncActiveInv` and `IncIdleInv`): *)
  Theorem wp_inc_check_candidate_phases_sat_raw
      (this kp : ptr) (qs qfk qks qc qdb qiq qsc : Qp)
      (uvar_fn : SatModel.var -> bool)
      (kd : KernelData) (iq : IncQueryData) (sc : IncScratchData)
      (Q : ptr -> epred) :
    CoreWF kd.(kd_db).(kdb_num_clauses) kd.(kd_core) ->
    DbWF kd.(kd_core).(kc_max_var) (elim_of_core kd.(kd_core)) kd.(kd_db) ->
    IncQueryWF kd.(kd_core).(kc_max_var) uvar_fn iq ->
    IncScratchWF kd.(kd_core).(kc_max_var) sc ->
    this |-> structR inc_cls qs$m **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    kp |-> structR kernel_cls qks$m **
    coreR kp qc kd.(kd_core) **
    dbR kp qdb kd.(kd_db) **
    incQueryR this qiq iq **
    incScratchR this qsc sc **
    (Forall (rp : ptr) (res : bool),
       [| res = true -> cand_phases_sat kd iq sc.(l_bphs) |] -*
       this |-> structR inc_cls qs$m -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       kp |-> structR kernel_cls qks$m -*
       coreR kp qc kd.(kd_core) -*
       dbR kp qdb kd.(kd_db) -*
       incQueryR this qiq iq -*
       incScratchR this qsc sc -*
       rp |-> primR Tbool 1$m (Vbool res) -*
       Q rp)
    |-- wp_method inc_tu m_inc_check_cand_sat [this] Q.
  Proof.
    intros Hcwf Hdbwf Hqry Hscwf.
    set (c  := kd.(kd_core)) in *.
    set (db := kd.(kd_db)) in *.
    set (N  := c.(kc_max_var)) in *.
    pose proof (cwf_vars_bnd _ _ Hcwf) as HN; fold c N in HN.
    pose proof (cwf_tsz_bnd  _ _ Hcwf) as Htsz_bnd; fold c N in Htsz_bnd.
    pose proof (cwf_len_trail _ _ Hcwf) as Hltr_len; fold c N in Hltr_len.
    pose proof (iswf_len_bphs _ _ Hscwf) as Hbphs_len; fold N in Hbphs_len.
    pose proof (iswf_ib_bphs  _ _ Hscwf) as Hbphs_fa.
    pose proof (iqwf_na_bnd   _ _ _ Hqry) as Hna_bnd.
    pose proof (iqwf_acap_bnd _ _ _ Hqry) as Hacap_bnd.
    pose proof (iqwf_len_assump _ _ _ Hqry) as Hla_len.
    pose proof (iqwf_assumps  _ _ _ Hqry) as Ha_val; fold N in Ha_val.
    pose proof (iqwf_csz_bnd  _ _ _ Hqry) as Hcsz_bnd; fold N in Hcsz_bnd.
    pose proof (iqwf_len_cbuf _ _ _ Hqry) as Hlcbuf_len; fold N in Hlcbuf_len.
    pose proof (dbwf_cnt_bnd   _ _ _ Hdbwf) as Hnc_bnd; fold db in Hnc_bnd.
    pose proof (dbwf_ccap_bnd _ _ _ Hdbwf) as Hccap_bnd; fold db in Hccap_bnd.
    pose proof (dbwf_lcnt_bnd _ _ _ Hdbwf) as Hnl_bnd; fold db in Hnl_bnd.
    pose proof (dbwf_lcap_bnd _ _ _ Hdbwf) as Hlcap_bnd; fold db in Hlcap_bnd.
    pose proof (dbwf_len_off  _ _ _ Hdbwf) as Hloff_len; fold db in Hloff_len.
    pose proof (dbwf_len_len  _ _ _ Hdbwf) as Hllen_len; fold db in Hllen_len.
    pose proof (dbwf_len_red  _ _ _ Hdbwf) as Hlred_len; fold db in Hlred_len.
    pose proof (dbwf_len_garb _ _ _ Hdbwf) as Hlgarb_len; fold db in Hlgarb_len.
    pose proof (dbwf_len_lits _ _ _ Hdbwf) as Hllits_len; fold db in Hllits_len.
    assert (Htsz_ib : int_bound c.(kc_trail_sz)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    assert (Hna_ib  : int_bound iq.(iq_num_assumptions)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
    assert (Hcsz_ib : int_bound iq.(iq_csz)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    assert (Hnc_ib  : int_bound db.(kdb_num_clauses)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
    unfold m_inc_check_cand_sat.
    apply wp_method_block0; [reflexivity|].
    iIntros "(#Hmod & Hst & Hk & Hkst & Hcore & Hdb & Hqry & Hsc & HQ)".
    iEval (unfold coreR) in "Hcore".
    iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
    iEval (unfold incScratchR) in "Hsc".
    iDestruct "Hsc" as "(Hrc & Hrng & Hnr & Hplm & Hpwk & Hpdm & Hpbp & Hpgt & Hpg1 & Hpg2 & Hpg3 & Hllm & Hlwk & Hldm & Hlbp & Hlgt & Hlg1 & Hlg2 & Hlg3)".
    (* `int tsz = k->trail_sz; int ti = 0;` *)
    iStep wp_decl_k_field_int with "Hk Hst Hkst Hts"; [reflexivity|].
    iIntros (tsz_p) "Hk Hst Hkst Hts Htsz".
    iApply (wp_decl_int_const inc_tu _ "ti"%pstring); [exact int_bound_0|].
    iIntros (ti_p) "Hti".
    (* Loop 1: `while (ti < tsz)` *)
    (* Re-pack untouched parts of coreR and incScratchR into named mpreds so Inv stays tiny! *)
    set (CoreRest :=
      (kp ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring)) |-> primR Tint qc$m (Vint c.(kc_max_var)) **
       kp ,, _field (Field kernel_cls (field_name.Id "unsat"%pstring)) |-> primR Tbool qc$m (Vbool c.(kc_unsat)) **
       kp ,, _field (Field kernel_cls (field_name.Id "level"%pstring)) |-> primR Tint qc$m (Vint c.(kc_level)) **
       kp ,, _field (Field kernel_cls (field_name.Id "trail_sz"%pstring)) |-> primR Tint qc$m (Vint c.(kc_trail_sz)) **
       kp ,, _field (Field kernel_cls (field_name.Id "propagated"%pstring)) |-> primR Tint qc$m (Vint c.(kc_propagated)) **
       kp ,, _field (Field kernel_cls (field_name.Id "eliminated_vars"%pstring)) |-> primR Tint qc$m (Vint c.(kc_eliminated_vars)) **
       kp ,, _field (Field kernel_cls (field_name.Id "vals_buf"%pstring)) |-> primR (Tptr Tint) qc$m (Vptr c.(p_vals)) **
       kp ,, _field (Field kernel_cls (field_name.Id "var_level"%pstring)) |-> primR (Tptr Tint) qc$m (Vptr c.(p_vlevel)) **
       kp ,, _field (Field kernel_cls (field_name.Id "var_trail"%pstring)) |-> primR (Tptr Tint) qc$m (Vptr c.(p_vtrail)) **
       kp ,, _field (Field kernel_cls (field_name.Id "var_reason"%pstring)) |-> primR (Tptr Tint) qc$m (Vptr c.(p_vreason)) **
       kp ,, _field (Field kernel_cls (field_name.Id "var_phase"%pstring)) |-> primR (Tptr Tint) qc$m (Vptr c.(p_vphase)) **
       kp ,, _field (Field kernel_cls (field_name.Id "var_elim_buf"%pstring)) |-> primR (Tptr Tint) qc$m (Vptr c.(p_velim)) **
       kp ,, _field (Field kernel_cls (field_name.Id "control_buf"%pstring)) |-> primR (Tptr Tint) qc$m (Vptr c.(p_control)) **
       int_arrR qc c.(p_vals) c.(l_vals) **
       int_arrR qc c.(p_vlevel) c.(l_vlevel) **
       int_arrR qc c.(p_vtrail) c.(l_vtrail) **
       int_arrR qc c.(p_vreason) c.(l_vreason) **
       int_arrR qc c.(p_vphase) c.(l_vphase) **
       int_arrR qc c.(p_velim) c.(l_velim) **
       int_arrR qc c.(p_control) c.(l_control))%I).
    set (ScRest :=
      (this ,, _field (Field inc_cls (field_name.Id "rephase_count"%pstring)) |-> primR Tint qsc$m (Vint sc.(is_rephase_count)) **
       this ,, _field (Field inc_cls (field_name.Id "walk_rng"%pstring)) |-> primR Tint qsc$m (Vint sc.(is_walk_rng)) **
       this ,, _field (Field inc_cls (field_name.Id "next_rephase"%pstring)) |-> primR Tint qsc$m (Vint sc.(is_next_rephase)) **
       this ,, _field (Field inc_cls (field_name.Id "lit_mark_buf"%pstring)) |-> primR (Tptr Tint) qsc$m (Vptr sc.(p_lmark)) **
       this ,, _field (Field inc_cls (field_name.Id "work_buf"%pstring)) |-> primR (Tptr Tint) qsc$m (Vptr sc.(p_work)) **
       this ,, _field (Field inc_cls (field_name.Id "dom_buf"%pstring)) |-> primR (Tptr Tint) qsc$m (Vptr sc.(p_dom)) **
       this ,, _field (Field inc_cls (field_name.Id "gate_type_buf"%pstring)) |-> primR (Tptr Tint) qsc$m (Vptr sc.(p_gt)) **
       this ,, _field (Field inc_cls (field_name.Id "gate_in1_buf"%pstring)) |-> primR (Tptr Tint) qsc$m (Vptr sc.(p_g1)) **
       this ,, _field (Field inc_cls (field_name.Id "gate_in2_buf"%pstring)) |-> primR (Tptr Tint) qsc$m (Vptr sc.(p_g2)) **
       this ,, _field (Field inc_cls (field_name.Id "gate_in3_buf"%pstring)) |-> primR (Tptr Tint) qsc$m (Vptr sc.(p_g3)) **
       int_arrR qsc sc.(p_lmark) sc.(l_lmark) **
       int_arrR qsc sc.(p_work) sc.(l_work) **
       int_arrR qsc sc.(p_dom) sc.(l_dom) **
       int_arrR qsc sc.(p_gt) sc.(l_gt) **
       int_arrR qsc sc.(p_g1) sc.(l_g1) **
       int_arrR qsc sc.(p_g2) sc.(l_g2) **
       int_arrR qsc sc.(p_g3) sc.(l_g3))%I).
    iAssert CoreRest
      with "[Hm Hu Hl Hts Hp He Hpv Hpl Hpt Hpr Hpp Hpe Hpc Hvals Hvlevel Hvtrail Hvreason Hvphase Hvelim Hctrl]"
      as "Hcr"; [unfold CoreRest; iFrame|].
    iAssert ScRest
      with "[Hrc Hrng Hnr Hplm Hpwk Hpdm Hpgt Hpg1 Hpg2 Hpg3 Hllm Hlwk Hldm Hlgt Hlg1 Hlg2 Hlg3]"
      as "Hscr"; [unfold ScRest; iFrame|].
    set (Inv1 := fun rem : nat =>
      (Exists ti : Z,
         [| 0 <= ti <= c.(kc_trail_sz) /\
            rem = Z.to_nat (c.(kc_trail_sz) - ti) /\
            forall idx : Z, 0 <= idx < ti ->
              SatModel.eval_lit (phase_val sc.(l_bphs)) (z_nth c.(l_trail) idx 0) = true |] **
         denoteModule inc_tu **
         this |-> structR inc_cls qs$m **
         this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
         kp |-> structR kernel_cls qks$m **
         kp ,, _field (Field kernel_cls (field_name.Id "trail_buf"%pstring)) |-> primR (Tptr Tint) qc$m (Vptr c.(p_trail)) **
         int_arrR qc c.(p_trail) c.(l_trail) **
         CoreRest **
         dbR kp qdb db **
         incQueryR this qiq iq **
         this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) qsc$m (Vptr sc.(p_bphs)) **
         int_arrR qsc sc.(p_bphs) sc.(l_bphs) **
         ScRest **
         tsz_p |-> primR Tint 1$m (Vint c.(kc_trail_sz)) **
         ti_p  |-> primR Tint 1$m (Vint ti) **
         (Forall (rp : ptr) (res : bool),
            [| res = true -> cand_phases_sat kd iq sc.(l_bphs) |] -*
            this |-> structR inc_cls qs$m -*
            this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
            kp |-> structR kernel_cls qks$m -*
            coreR kp qc c -*
            dbR kp qdb db -*
            incQueryR this qiq iq -*
            incScratchR this qsc sc -*
            rp |-> primR Tbool 1$m (Vbool res) -* Q rp))%I).
    iAssert (Inv1 (Z.to_nat c.(kc_trail_sz)))
      with "[Hst Hk Hkst Hptr Htrail Hcr Hdb Hqry Hpbp Hlbp Hscr Htsz Hti HQ]" as "Hinv1".
    { unfold Inv1; iExists 0; iFrame "Hmod Hst Hk Hkst Hptr Htrail Hcr Hdb Hqry Hpbp Hlbp Hscr Htsz Hti HQ".
      iPureIntro; split; [lia | split; [lia | intros idx Hbad; lia]]. }
    iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv1 (Z.to_nat c.(kc_trail_sz)) with "Hinv1"); last first.
    - (* Step S n of Loop 1 (`while (ti < tsz)`): *)
      intros n1; unfold Inv1.
      iIntros "(%ti & (%Hti_b & %Hrem1 & %Htr_pref) & #Hmod & Hst & Hk & Hkst & Hptr & Htrail & Hcr & Hdb & Hqry & Hpbp & Hlbp & Hscr & Htsz & Hti & HQ)".
      assert (Hti_lt : ti < c.(kc_trail_sz)) by lia.
      assert (Hti_ib : int_bound ti) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      assert (Hti1_ib : int_bound (ti + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      iApply (wp_cmp_locals inc_tu _ Blt "ti"%pstring "tsz"%pstring ti_p tsz_p 1 1 ti c.(kc_trail_sz) true
                with "[$Hti $Htsz Hst Hk Hkst Hptr Htrail Hcr Hdb Hqry Hpbp Hlbp Hscr HQ]");
        [reflexivity | reflexivity | exact Hti_ib | exact Htsz_ib | solve_cmp |].
      iIntros (ft Hft) "[Hti Htsz]".
      iExists true; iSplitR; [iPureIntro; exact (conj eq_refl Hft)|].
      destruct (cwf_trail_entries _ _ Hcwf ti (conj (proj1 Hti_b) Hti_lt))
        as [tlit [Htlit_lk [Hvtlit _]]].
      pose proof (CdclModel.valid_lit_n_var _ _ Hvtlit) as Htv_bnd.
      change (SatModel.lit_var tlit) with (Z.abs tlit) in Htv_bnd.
      assert (Htlit_ib : int_bound tlit) by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
      assert (Htlit_abs : -2147483647 <= tlit <= 2147483647) by (unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia).
      (* `int tlit = k->trail_buf[ti];` *)
      iStep wp_decl_k_arr_var with "Hk Hst Hkst Hptr Htrail Hti";
        [discriminate | reflexivity | reflexivity | lia | exact Htlit_lk |].
      iIntros (tlit_p) "Hk Hst Hkst Hptr Htrail Hti Htlit".
      (* `int tv = k->abs_lit(tlit);` *)
      iStep wp_decl_k_abs_lit with "Hmod Hk Hst Hkst Htlit";
        [discriminate | reflexivity | reflexivity | exact Htlit_abs |].
      iIntros (tv_p) "Hk Hst Hkst Htlit Htv".
      (* `int ph = best_phase_buf[tv];` *)
      destruct (lookup_Forall_bphs sc.(l_bphs) (Z.abs tlit) ltac:(lia) Hbphs_fa)
        as [ph [Hph_lk [Hph_eq [_ [Hph_ib _]]]]].
      iStep (wp_decl_int_arr_inc inc_tu _ "ph"%pstring inc_cls "best_phase_buf"%pstring "tv"%pstring false)
        with "Hpbp Hlbp Htv Hst";
        [discriminate | reflexivity | reflexivity | lia | exact Hph_lk |].
      iIntros (ph_p) "Hpbp Hlbp Htv Hst Hph".
      (* Continuation when `tlit` evaluates to `true`: *)
      iAssert ([| SatModel.eval_lit (phase_val sc.(l_bphs)) tlit = true |] -*
               this |-> structR inc_cls qs$m -*
               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
               kp |-> structR kernel_cls qks$m -*
               kp ,, _field (Field kernel_cls (field_name.Id "trail_buf"%pstring)) |-> primR (Tptr Tint) qc$m (Vptr c.(p_trail)) -*
               int_arrR qc c.(p_trail) c.(l_trail) -*
               CoreRest -* dbR kp qdb db -* incQueryR this qiq iq -*
               this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) qsc$m (Vptr sc.(p_bphs)) -*
               int_arrR qsc sc.(p_bphs) sc.(l_bphs) -* ScRest -*
               tsz_p  |-> primR Tint 1$m (Vint c.(kc_trail_sz)) -*
               ti_p   |-> primR Tint 1$m (Vint ti) -*
               tlit_p |-> primR Tint 1$m (Vint tlit) -*
               tv_p   |-> primR Tint 1$m (Vint (Z.abs tlit)) -*
               ph_p   |-> primR Tint 1$m (Vint ph) -*
               (Forall (rp : ptr) (res : bool),
                  [| res = true -> cand_phases_sat kd iq sc.(l_bphs) |] -*
                  this |-> structR inc_cls qs$m -*
                  this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
                  kp |-> structR kernel_cls qks$m -* coreR kp qc c -* dbR kp qdb db -*
                  incQueryR this qiq iq -* incScratchR this qsc sc -*
                  rp |-> primR Tbool 1$m (Vbool res) -* Q rp) -*
               wp_block inc_tu _
                 [Sexpr (Eassign (Evar "ti"%pstring Tint)
                          (Ebinop Badd (Ecast Cl2r (Evar "ti"%pstring Tint)) (Eint 1 Tint) Tint) Tint)]
                 (Kdel_int ph_p (Kdel_int tv_p (Kdel_int tlit_p
                    (Kloop (|> Inv1 n1) _)))))
        with "[]" as "Hstep1"; last first.
      + (* `if (tlit > 0) { if (ph < 0) return false; } else { if (ph >= 0) return false; }` *)
        iApply (wp_block_if_seq_r inc_tu _ _ _ _ _ _ (bool_decide (tlit > 0))
                  (tlit_p |-> primR Tint 1$m (Vint tlit))
                  with "[$Htlit Hst Hk Hkst Hptr Htrail Hcr Hdb Hqry Hpbp Hlbp Hscr Htsz Hti Htv Hph HQ Hstep1]");
          [intros ?; apply (wp_cmp_local_const inc_tu _ Bgt "tlit"%pstring tlit_p 1 tlit 0);
             [reflexivity | exact Htlit_ib | exact int_bound_0 | solve_cmp] |].
        iSplit.
        * iIntros (Hpos_b) "Htlit"; apply bool_decide_eq_true in Hpos_b.
          iApply (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (ph < 0))
                    (ph_p |-> primR Tint 1$m (Vint ph))
                    with "[$Hph Hst Hk Hkst Hptr Htrail Hcr Hdb Hqry Hpbp Hlbp Hscr Htsz Hti Htlit Htv HQ Hstep1]");
            [intros ?; apply (wp_cmp_local_const inc_tu _ Blt "ph"%pstring ph_p 1 ph 0);
               [reflexivity | exact Hph_ib | exact int_bound_0 | solve_cmp] |].
          iSplit.
          -- iIntros (_) "Hph".
             iApply (wp_block_return_bool_r inc_tu _ _ _ _ false emp);
               [reflexivity | reflexivity | intros ?; apply wp_op_bool_ft | iSplitR; [done|]].
             iIntros (rp) "_ Hrp".
             do 2 iApply Kseq_elim_ret_val.
             iApply (Kdel_int_elim ph_p ph); [exact Logic.I | iFrame "Hph"].
             iApply (Kdel_int_elim tv_p (Z.abs tlit)); [exact Logic.I | iFrame "Htv"].
             iApply (Kdel_int_elim tlit_p tlit); [exact Logic.I | iFrame "Htlit"].
             iApply Kloop_elim_ret_val. iApply Kseq_elim_ret_val.
             iApply (Kdel_int_elim ti_p ti); [exact Logic.I | iFrame "Hti"].
             iApply (Kdel_int_elim tsz_p c.(kc_trail_sz)); [exact Logic.I | iFrame "Htsz"].
             iApply Kmeth_val_ret.
             iDestruct "Hcr" as "(Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Hctrl)".
             iDestruct "Hscr" as "(Hrc & Hrng & Hnr & Hplm & Hpwk & Hpdm & Hpgt & Hpg1 & Hpg2 & Hpg3 & Hllm & Hlwk & Hldm & Hlgt & Hlg1 & Hlg2 & Hlg3)".
             iApply ("HQ" $! rp false with "[%] Hst Hk Hkst [$Hm $Hu $Hl $Hts $Hp $He $Hpv $Hpl $Hpt $Hpr $Hpp $Hpe $Hptr $Hpc $Hvals $Hvlevel $Hvtrail $Hvreason $Hvphase $Hvelim $Htrail $Hctrl] Hdb Hqry [$Hrc $Hrng $Hnr $Hplm $Hpwk $Hpdm $Hpbp $Hpgt $Hpg1 $Hpg2 $Hpg3 $Hllm $Hlwk $Hldm $Hlbp $Hlgt $Hlg1 $Hlg2 $Hlg3] Hrp");
               intros Hbad; discriminate.
          -- iIntros (Hge_b) "Hph"; apply bool_decide_eq_false in Hge_b.
             iApply wp_block_nil. iApply Kseq_elim_normal.
             iApply ("Hstep1" with "[%] Hst Hk Hkst Hptr Htrail Hcr Hdb Hqry Hpbp Hlbp Hscr Htsz Hti Htlit Htv Hph HQ").
             rewrite eval_lit_phase_val_pos; [|lia]; rewrite -Hph_eq; apply Z.leb_le; lia.
        * iIntros (Hpos_b) "Htlit"; apply bool_decide_eq_false in Hpos_b.
          assert (Hneg_t : tlit < 0) by (destruct Hvtlit; lia).
          iApply (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (ph >= 0))
                    (ph_p |-> primR Tint 1$m (Vint ph))
                    with "[$Hph Hst Hk Hkst Hptr Htrail Hcr Hdb Hqry Hpbp Hlbp Hscr Htsz Hti Htlit Htv HQ Hstep1]");
            [intros ?; apply (wp_cmp_local_const inc_tu _ Bge "ph"%pstring ph_p 1 ph 0);
               [reflexivity | exact Hph_ib | exact int_bound_0 | solve_cmp] |].
          iSplit.
          -- iIntros (_) "Hph".
             iApply (wp_block_return_bool_r inc_tu _ _ _ _ false emp);
               [reflexivity | reflexivity | intros ?; apply wp_op_bool_ft | iSplitR; [done|]].
             iIntros (rp) "_ Hrp".
             do 2 iApply Kseq_elim_ret_val.
             iApply (Kdel_int_elim ph_p ph); [exact Logic.I | iFrame "Hph"].
             iApply (Kdel_int_elim tv_p (Z.abs tlit)); [exact Logic.I | iFrame "Htv"].
             iApply (Kdel_int_elim tlit_p tlit); [exact Logic.I | iFrame "Htlit"].
             iApply Kloop_elim_ret_val. iApply Kseq_elim_ret_val.
             iApply (Kdel_int_elim ti_p ti); [exact Logic.I | iFrame "Hti"].
             iApply (Kdel_int_elim tsz_p c.(kc_trail_sz)); [exact Logic.I | iFrame "Htsz"].
             iApply Kmeth_val_ret.
             iDestruct "Hcr" as "(Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Hctrl)".
             iDestruct "Hscr" as "(Hrc & Hrng & Hnr & Hplm & Hpwk & Hpdm & Hpgt & Hpg1 & Hpg2 & Hpg3 & Hllm & Hlwk & Hldm & Hlgt & Hlg1 & Hlg2 & Hlg3)".
             iApply ("HQ" $! rp false with "[%] Hst Hk Hkst [$Hm $Hu $Hl $Hts $Hp $He $Hpv $Hpl $Hpt $Hpr $Hpp $Hpe $Hptr $Hpc $Hvals $Hvlevel $Hvtrail $Hvreason $Hvphase $Hvelim $Htrail $Hctrl] Hdb Hqry [$Hrc $Hrng $Hnr $Hplm $Hpwk $Hpdm $Hpbp $Hpgt $Hpg1 $Hpg2 $Hpg3 $Hllm $Hlwk $Hldm $Hlbp $Hlgt $Hlg1 $Hlg2 $Hlg3] Hrp");
               intros Hbad; discriminate.
          -- iIntros (Hlt_b) "Hph"; apply bool_decide_eq_false in Hlt_b.
             iApply wp_block_nil. iApply Kseq_elim_normal.
             iApply ("Hstep1" with "[%] Hst Hk Hkst Hptr Htrail Hcr Hdb Hqry Hpbp Hlbp Hscr Htsz Hti Htlit Htv Hph HQ").
             rewrite eval_lit_phase_val_neg; [|lia]; rewrite -Hph_eq; apply Z.ltb_lt; lia.
      + iIntros "%Hev_t Hst Hk Hkst Hptr Htrail Hcr Hdb Hqry Hpbp Hlbp Hscr Htsz Hti Htlit Htv Hph HQ".
        iStep (wp_stmt_op_local_const inc_tu _ "ti"%pstring Badd _ _ ti_p ti 1 (ti + 1)) with "Hti";
          [exact cadical_inc_tu_cpp17 | reflexivity | exact Hti_ib | exact int_bound_1 | exact Hti1_ib | reflexivity |].
        iIntros "Hti". iApply wp_block_nil.
        iApply (Kdel_int_elim ph_p ph); [exact Logic.I | iFrame "Hph"].
        iApply (Kdel_int_elim tv_p (Z.abs tlit)); [exact Logic.I | iFrame "Htv"].
        iApply (Kdel_int_elim tlit_p tlit); [exact Logic.I | iFrame "Htlit"].
        iApply Kloop_elim_normal. iNext.
        unfold Inv1; iExists (ti + 1); iFrame "Hmod Hst Hk Hkst Hptr Htrail Hcr Hdb Hqry Hpbp Hlbp Hscr Htsz Hti HQ".
        iPureIntro; split; [lia | split; [lia|]].
        intros idx Hidx.
        destruct (Z.eq_dec idx ti) as [-> | Hne];
          [rewrite (z_nth_lookup c.(l_trail) ti 0 tlit (proj1 Hti_b) Htlit_lk); exact Hev_t |
           exact (Htr_pref idx ltac:(lia))].
    - (* Base 0 of Loop 1 -> proceed to Loop 2 (`while (ai < num_assumptions)`): *)
      unfold Inv1.
      iIntros "(%ti & (%Hti_b & %Hrem1 & %Htr_all) & #Hmod & Hst & Hk & Hkst & Hptr & Htrail & Hcr & Hdb & Hqry & Hpbp & Hlbp & Hscr & Htsz & Hti & HQ)".
      assert (ti = c.(kc_trail_sz)) by lia; subst ti.
      iApply (wp_cmp_locals inc_tu _ Blt "ti"%pstring "tsz"%pstring ti_p tsz_p 1 1 c.(kc_trail_sz) c.(kc_trail_sz) false
                with "[$Hti $Htsz Hst Hk Hkst Hptr Htrail Hcr Hdb Hqry Hpbp Hlbp Hscr HQ]");
        [reflexivity | reflexivity | exact Htsz_ib | exact Htsz_ib | solve_cmp |].
      iIntros (ft1 Hft1) "[Hti Htsz]".
      iSplitR; [iPureIntro; exact (conj eq_refl Hft1)|].
      (* Re-bundle `coreR` completely since `trail_buf` is no longer needed! *)
      iDestruct "Hcr" as "(Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Hctrl)".
      iAssert (coreR kp qc c)
        with "[Hm Hu Hl Hts Hp He Hpv Hpl Hpt Hpr Hpp Hpe Hptr Hpc Hvals Hvlevel Hvtrail Hvreason Hvphase Hvelim Htrail Hctrl]"
        as "Hcore"; [unfold coreR; iFrame|].
      (* `int ai = 0;` *)
      iApply (wp_decl_int_const inc_tu _ "ai"%pstring); [exact int_bound_0|].
      iIntros (ai_p) "Hai".
      iEval (unfold incQueryR) in "Hqry".
      iDestruct "Hqry" as "(Hna & Hacap & Hhc & Huc & Hfc & Hcbl & Hcbt & Hcsz & Hpa & Hpf & Hpcb & Hpc_q & Hla & Hlf & Hlcb & Hlcbuf)".
      set (QryRest :=
        (this ,, _field (Field inc_cls (field_name.Id "assump_cap"%pstring)) |-> primR Tint qiq$m (Vint iq.(iq_assump_cap)) **
         this ,, _field (Field inc_cls (field_name.Id "unsat_constraint"%pstring)) |-> primR Tbool qiq$m (Vbool iq.(iq_unsat_constraint)) **
         this ,, _field (Field inc_cls (field_name.Id "failed_con_flag"%pstring)) |-> primR Tbool qiq$m (Vbool iq.(iq_failed_con)) **
         this ,, _field (Field inc_cls (field_name.Id "constrain_build_len"%pstring)) |-> primR Tint qiq$m (Vint iq.(iq_cbld_len)) **
         this ,, _field (Field inc_cls (field_name.Id "constrain_build_taut"%pstring)) |-> primR Tbool qiq$m (Vbool iq.(iq_cbld_taut)) **
         this ,, _field (Field inc_cls (field_name.Id "failed_buf"%pstring)) |-> primR (Tptr Tint) qiq$m (Vptr iq.(p_failed)) **
         this ,, _field (Field inc_cls (field_name.Id "constrain_build_buf"%pstring)) |-> primR (Tptr Tint) qiq$m (Vptr iq.(p_cbld)) **
         int_arrR qiq iq.(p_failed) iq.(l_failed) **
         int_arrR qiq iq.(p_cbld) iq.(l_cbld))%I).
      iAssert QryRest with "[Hacap Huc Hfc Hcbl Hcbt Hpf Hpcb Hlf Hlcb]" as "Hqry_r"; [unfold QryRest; iFrame|].
      set (Inv2 := fun rem : nat =>
        (Exists ai : Z,
           [| 0 <= ai <= iq.(iq_num_assumptions) /\
              rem = Z.to_nat (iq.(iq_num_assumptions) - ai) /\
              forall idx : Z, 0 <= idx < ai ->
                SatModel.eval_lit (phase_val sc.(l_bphs)) (z_nth iq.(l_assump) idx 0) = true |] **
           denoteModule inc_tu **
           this |-> structR inc_cls qs$m **
           this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
           kp |-> structR kernel_cls qks$m **
           coreR kp qc c **
           dbR kp qdb db **
           this ,, _field (Field inc_cls (field_name.Id "num_assumptions"%pstring)) |-> primR Tint qiq$m (Vint iq.(iq_num_assumptions)) **
           this ,, _field (Field inc_cls (field_name.Id "has_constraint"%pstring)) |-> primR Tbool qiq$m (Vbool iq.(iq_has_constraint)) **
           this ,, _field (Field inc_cls (field_name.Id "constrain_sz"%pstring)) |-> primR Tint qiq$m (Vint iq.(iq_csz)) **
           this ,, _field (Field inc_cls (field_name.Id "assump_buf"%pstring)) |-> primR (Tptr Tint) qiq$m (Vptr iq.(p_assump)) **
           this ,, _field (Field inc_cls (field_name.Id "constrain_buf"%pstring)) |-> primR (Tptr Tint) qiq$m (Vptr iq.(p_cbuf)) **
           int_arrR qiq iq.(p_assump) iq.(l_assump) **
           int_arrR qiq iq.(p_cbuf) iq.(l_cbuf) **
           QryRest **
           this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) qsc$m (Vptr sc.(p_bphs)) **
           int_arrR qsc sc.(p_bphs) sc.(l_bphs) **
           ScRest **
           tsz_p |-> primR Tint 1$m (Vint c.(kc_trail_sz)) **
           ti_p  |-> primR Tint 1$m (Vint c.(kc_trail_sz)) **
           ai_p  |-> primR Tint 1$m (Vint ai) **
           (Forall (rp : ptr) (res : bool),
              [| res = true -> cand_phases_sat kd iq sc.(l_bphs) |] -*
              this |-> structR inc_cls qs$m -*
              this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
              kp |-> structR kernel_cls qks$m -* coreR kp qc c -* dbR kp qdb db -*
              incQueryR this qiq iq -* incScratchR this qsc sc -*
              rp |-> primR Tbool 1$m (Vbool res) -* Q rp))%I).
      iAssert (Inv2 (Z.to_nat iq.(iq_num_assumptions)))
        with "[Hst Hk Hkst Hcore Hdb Hna Hhc Hcsz Hpa Hpc_q Hla Hlcbuf Hqry_r Hpbp Hlbp Hscr Htsz Hti Hai HQ]"
        as "Hinv2".
      { unfold Inv2; iExists 0; iFrame "Hmod Hst Hk Hkst Hcore Hdb Hna Hhc Hcsz Hpa Hpc_q Hla Hlcbuf Hqry_r Hpbp Hlbp Hscr Htsz Hti Hai HQ".
        iPureIntro; split; [lia | split; [lia | intros idx Hbad; lia]]. }
      iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv2 (Z.to_nat iq.(iq_num_assumptions)) with "Hinv2"); last first.
      + (* Step S n2 of Loop 2 (`while (ai < num_assumptions)`): *)
        intros n2; unfold Inv2.
        iIntros "(%ai & (%Hai_b & %Hrem2 & %Ha_pref) & #Hmod & Hst & Hk & Hkst & Hcore & Hdb & Hna & Hhc & Hcsz & Hpa & Hpc_q & Hla & Hlcbuf & Hqry_r & Hpbp & Hlbp & Hscr & Htsz & Hti & Hai & HQ)".
        assert (Hai_lt : ai < iq.(iq_num_assumptions)) by lia.
        assert (Hai_ib : int_bound ai) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
        assert (Hai1_ib : int_bound (ai + 1)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
        iApply (wp_cmp_local_field inc_tu _ Blt "ai"%pstring inc_cls "num_assumptions"%pstring
                  ai_p this 1 qiq qs ai iq.(iq_num_assumptions) true
                  with "[$Hai $Hna $Hst Hk Hkst Hcore Hdb Hhc Hcsz Hpa Hpc_q Hla Hlcbuf Hqry_r Hpbp Hlbp Hscr Htsz Hti HQ]");
          [reflexivity | reflexivity | exact Hai_ib | exact Hna_ib | solve_cmp |].
        iIntros (ft2 Hft2) "(Hai & Hna & Hst)".
        iExists true; iSplitR; [iPureIntro; exact (conj eq_refl Hft2)|].
        destruct (lookup_lt_is_Some_2 iq.(l_assump) (Z.to_nat ai)) as [alit Halit_lk]; [lia|].
        assert (Halit_in : In alit (assump_list_of iq)).
        { unfold assump_list_of; apply In_iff_lookup; exists (Z.to_nat ai).
          rewrite lookup_take_lt; [exact Halit_lk | lia]. }
        pose proof Ha_val as Ha_fa; rewrite List.Forall_forall in Ha_fa.
        pose proof (proj1 (Ha_fa alit Halit_in)) as Hvalit.
        pose proof (CdclModel.valid_lit_n_var _ _ Hvalit) as Hav_bnd.
        change (SatModel.lit_var alit) with (Z.abs alit) in Hav_bnd.
        assert (Halit_ib : int_bound alit) by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
        assert (Halit_abs : -2147483647 <= alit <= 2147483647) by (unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia).
        (* `int alit = assump_buf[ai];` *)
        iStep (wp_decl_int_arr_inc inc_tu _ "alit"%pstring inc_cls "assump_buf"%pstring "ai"%pstring false)
          with "Hpa Hla Hai Hst";
          [discriminate | reflexivity | reflexivity | lia | exact Halit_lk |].
        iIntros (alit_p) "Hpa Hla Hai Hst Halit".
        (* `int av = k->abs_lit(alit);` *)
        iStep wp_decl_k_abs_lit with "Hmod Hk Hst Hkst Halit";
          [discriminate | reflexivity | reflexivity | exact Halit_abs |].
        iIntros (av_p) "Hk Hst Hkst Halit Hav".
        (* `int ph = best_phase_buf[av];` *)
        destruct (lookup_Forall_bphs sc.(l_bphs) (Z.abs alit) ltac:(lia) Hbphs_fa)
          as [ph [Hph_lk [Hph_eq [_ [Hph_ib _]]]]].
        iStep (wp_decl_int_arr_inc inc_tu _ "ph"%pstring inc_cls "best_phase_buf"%pstring "av"%pstring false)
          with "Hpbp Hlbp Hav Hst";
          [discriminate | reflexivity | reflexivity | lia | exact Hph_lk |].
        iIntros (ph_p) "Hpbp Hlbp Hav Hst Hph".
        iAssert ([| SatModel.eval_lit (phase_val sc.(l_bphs)) alit = true |] -*
                 this |-> structR inc_cls qs$m -*
                 this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
                 kp |-> structR kernel_cls qks$m -* coreR kp qc c -* dbR kp qdb db -*
                 this ,, _field (Field inc_cls (field_name.Id "num_assumptions"%pstring)) |-> primR Tint qiq$m (Vint iq.(iq_num_assumptions)) -*
                 this ,, _field (Field inc_cls (field_name.Id "has_constraint"%pstring)) |-> primR Tbool qiq$m (Vbool iq.(iq_has_constraint)) -*
                 this ,, _field (Field inc_cls (field_name.Id "constrain_sz"%pstring)) |-> primR Tint qiq$m (Vint iq.(iq_csz)) -*
                 this ,, _field (Field inc_cls (field_name.Id "assump_buf"%pstring)) |-> primR (Tptr Tint) qiq$m (Vptr iq.(p_assump)) -*
                 this ,, _field (Field inc_cls (field_name.Id "constrain_buf"%pstring)) |-> primR (Tptr Tint) qiq$m (Vptr iq.(p_cbuf)) -*
                 int_arrR qiq iq.(p_assump) iq.(l_assump) -*
                 int_arrR qiq iq.(p_cbuf) iq.(l_cbuf) -* QryRest -*
                 this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) qsc$m (Vptr sc.(p_bphs)) -*
                 int_arrR qsc sc.(p_bphs) sc.(l_bphs) -* ScRest -*
                 tsz_p  |-> primR Tint 1$m (Vint c.(kc_trail_sz)) -*
                 ti_p   |-> primR Tint 1$m (Vint c.(kc_trail_sz)) -*
                 ai_p   |-> primR Tint 1$m (Vint ai) -*
                 alit_p |-> primR Tint 1$m (Vint alit) -*
                 av_p   |-> primR Tint 1$m (Vint (Z.abs alit)) -*
                 ph_p   |-> primR Tint 1$m (Vint ph) -*
                 (Forall (rp : ptr) (res : bool),
                    [| res = true -> cand_phases_sat kd iq sc.(l_bphs) |] -*
                    this |-> structR inc_cls qs$m -*
                    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
                    kp |-> structR kernel_cls qks$m -* coreR kp qc c -* dbR kp qdb db -*
                    incQueryR this qiq iq -* incScratchR this qsc sc -*
                    rp |-> primR Tbool 1$m (Vbool res) -* Q rp) -*
                 wp_block inc_tu _
                   [Sexpr (Eassign (Evar "ai"%pstring Tint)
                            (Ebinop Badd (Ecast Cl2r (Evar "ai"%pstring Tint)) (Eint 1 Tint) Tint) Tint)]
                   (Kdel_int ph_p (Kdel_int av_p (Kdel_int alit_p
                      (Kloop (|> Inv2 n2) _)))))
          with "[]" as "Hstep2"; last first.
        * iApply (wp_block_if_seq_r inc_tu _ _ _ _ _ _ (bool_decide (alit > 0))
                    (alit_p |-> primR Tint 1$m (Vint alit))
                    with "[$Halit Hst Hk Hkst Hcore Hdb Hna Hhc Hcsz Hpa Hpc_q Hla Hlcbuf Hqry_r Hpbp Hlbp Hscr Htsz Hti Hai Hav Hph HQ Hstep2]");
            [intros ?; apply (wp_cmp_local_const inc_tu _ Bgt "alit"%pstring alit_p 1 alit 0);
               [reflexivity | exact Halit_ib | exact int_bound_0 | solve_cmp] |].
          iSplit.
          -- iIntros (Hpos_b) "Halit"; apply bool_decide_eq_true in Hpos_b.
             iApply (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (ph < 0))
                       (ph_p |-> primR Tint 1$m (Vint ph))
                       with "[$Hph Hst Hk Hkst Hcore Hdb Hna Hhc Hcsz Hpa Hpc_q Hla Hlcbuf Hqry_r Hpbp Hlbp Hscr Htsz Hti Hai Halit Hav HQ Hstep2]");
               [intros ?; apply (wp_cmp_local_const inc_tu _ Blt "ph"%pstring ph_p 1 ph 0);
                  [reflexivity | exact Hph_ib | exact int_bound_0 | solve_cmp] |].
             iSplit.
             ++ iIntros (_) "Hph".
                iApply (wp_block_return_bool_r inc_tu _ _ _ _ false emp);
                  [reflexivity | reflexivity | intros ?; apply wp_op_bool_ft | iSplitR; [done|]].
                iIntros (rp) "_ Hrp".
                do 2 iApply Kseq_elim_ret_val.
                iApply (Kdel_int_elim ph_p ph); [exact Logic.I | iFrame "Hph"].
                iApply (Kdel_int_elim av_p (Z.abs alit)); [exact Logic.I | iFrame "Hav"].
                iApply (Kdel_int_elim alit_p alit); [exact Logic.I | iFrame "Halit"].
                iApply Kloop_elim_ret_val. iApply Kseq_elim_ret_val.
                iApply (Kdel_int_elim ai_p ai); [exact Logic.I | iFrame "Hai"].
                iApply (Kdel_int_elim ti_p c.(kc_trail_sz)); [exact Logic.I | iFrame "Hti"].
                iApply (Kdel_int_elim tsz_p c.(kc_trail_sz)); [exact Logic.I | iFrame "Htsz"].
                iApply Kmeth_val_ret.
                iDestruct "Hqry_r" as "(Hacap & Huc & Hfc & Hcbl & Hcbt & Hpf & Hpcb & Hlf & Hlcb)".
                iDestruct "Hscr" as "(Hrc & Hrng & Hnr & Hplm & Hpwk & Hpdm & Hpgt & Hpg1 & Hpg2 & Hpg3 & Hllm & Hlwk & Hldm & Hlgt & Hlg1 & Hlg2 & Hlg3)".
                iApply ("HQ" $! rp false with "[%] Hst Hk Hkst Hcore Hdb [$Hna $Hacap $Hhc $Huc $Hfc $Hcbl $Hcbt $Hcsz $Hpa $Hpf $Hpcb $Hpc_q $Hla $Hlf $Hlcb $Hlcbuf] [$Hrc $Hrng $Hnr $Hplm $Hpwk $Hpdm $Hpbp $Hpgt $Hpg1 $Hpg2 $Hpg3 $Hllm $Hlwk $Hldm $Hlbp $Hlgt $Hlg1 $Hlg2 $Hlg3] Hrp");
                  intros Hbad; discriminate.
             ++ iIntros (Hge_b) "Hph"; apply bool_decide_eq_false in Hge_b.
                iApply wp_block_nil. iApply Kseq_elim_normal.
                iApply ("Hstep2" with "[%] Hst Hk Hkst Hcore Hdb Hna Hhc Hcsz Hpa Hpc_q Hla Hlcbuf Hqry_r Hpbp Hlbp Hscr Htsz Hti Hai Halit Hav Hph HQ").
                rewrite eval_lit_phase_val_pos; [|lia]; rewrite -Hph_eq; apply Z.leb_le; lia.
          -- iIntros (Hpos_b) "Halit"; apply bool_decide_eq_false in Hpos_b.
             assert (Hneg_a : alit < 0) by (destruct Hvalit; lia).
             iApply (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (ph >= 0))
                       (ph_p |-> primR Tint 1$m (Vint ph))
                       with "[$Hph Hst Hk Hkst Hcore Hdb Hna Hhc Hcsz Hpa Hpc_q Hla Hlcbuf Hqry_r Hpbp Hlbp Hscr Htsz Hti Hai Halit Hav HQ Hstep2]");
               [intros ?; apply (wp_cmp_local_const inc_tu _ Bge "ph"%pstring ph_p 1 ph 0);
                  [reflexivity | exact Hph_ib | exact int_bound_0 | solve_cmp] |].
             iSplit.
             ++ iIntros (_) "Hph".
                iApply (wp_block_return_bool_r inc_tu _ _ _ _ false emp);
                  [reflexivity | reflexivity | intros ?; apply wp_op_bool_ft | iSplitR; [done|]].
                iIntros (rp) "_ Hrp".
                do 2 iApply Kseq_elim_ret_val.
                iApply (Kdel_int_elim ph_p ph); [exact Logic.I | iFrame "Hph"].
                iApply (Kdel_int_elim av_p (Z.abs alit)); [exact Logic.I | iFrame "Hav"].
                iApply (Kdel_int_elim alit_p alit); [exact Logic.I | iFrame "Halit"].
                iApply Kloop_elim_ret_val. iApply Kseq_elim_ret_val.
                iApply (Kdel_int_elim ai_p ai); [exact Logic.I | iFrame "Hai"].
                iApply (Kdel_int_elim ti_p c.(kc_trail_sz)); [exact Logic.I | iFrame "Hti"].
                iApply (Kdel_int_elim tsz_p c.(kc_trail_sz)); [exact Logic.I | iFrame "Htsz"].
                iApply Kmeth_val_ret.
                iDestruct "Hqry_r" as "(Hacap & Huc & Hfc & Hcbl & Hcbt & Hpf & Hpcb & Hlf & Hlcb)".
                iDestruct "Hscr" as "(Hrc & Hrng & Hnr & Hplm & Hpwk & Hpdm & Hpgt & Hpg1 & Hpg2 & Hpg3 & Hllm & Hlwk & Hldm & Hlgt & Hlg1 & Hlg2 & Hlg3)".
                iApply ("HQ" $! rp false with "[%] Hst Hk Hkst Hcore Hdb [$Hna $Hacap $Hhc $Huc $Hfc $Hcbl $Hcbt $Hcsz $Hpa $Hpf $Hpcb $Hpc_q $Hla $Hlf $Hlcb $Hlcbuf] [$Hrc $Hrng $Hnr $Hplm $Hpwk $Hpdm $Hpbp $Hpgt $Hpg1 $Hpg2 $Hpg3 $Hllm $Hlwk $Hldm $Hlbp $Hlgt $Hlg1 $Hlg2 $Hlg3] Hrp");
                  intros Hbad; discriminate.
             ++ iIntros (Hlt_b) "Hph"; apply bool_decide_eq_false in Hlt_b.
                iApply wp_block_nil. iApply Kseq_elim_normal.
                iApply ("Hstep2" with "[%] Hst Hk Hkst Hcore Hdb Hna Hhc Hcsz Hpa Hpc_q Hla Hlcbuf Hqry_r Hpbp Hlbp Hscr Htsz Hti Hai Halit Hav Hph HQ").
                rewrite eval_lit_phase_val_neg; [|lia]; rewrite -Hph_eq; apply Z.ltb_lt; lia.
        * iIntros "%Hev_a Hst Hk Hkst Hcore Hdb Hna Hhc Hcsz Hpa Hpc_q Hla Hlcbuf Hqry_r Hpbp Hlbp Hscr Htsz Hti Hai Halit Hav Hph HQ".
          iStep (wp_stmt_op_local_const inc_tu _ "ai"%pstring Badd _ _ ai_p ai 1 (ai + 1)) with "Hai";
            [exact cadical_inc_tu_cpp17 | reflexivity | exact Hai_ib | exact int_bound_1 | exact Hai1_ib | reflexivity |].
          iIntros "Hai". iApply wp_block_nil.
          iApply (Kdel_int_elim ph_p ph); [exact Logic.I | iFrame "Hph"].
          iApply (Kdel_int_elim av_p (Z.abs alit)); [exact Logic.I | iFrame "Hav"].
          iApply (Kdel_int_elim alit_p alit); [exact Logic.I | iFrame "Halit"].
          iApply Kloop_elim_normal. iNext.
          unfold Inv2; iExists (ai + 1); iFrame "Hmod Hst Hk Hkst Hcore Hdb Hna Hhc Hcsz Hpa Hpc_q Hla Hlcbuf Hqry_r Hpbp Hlbp Hscr Htsz Hti Hai HQ".
          iPureIntro; split; [lia | split; [lia|]].
          intros idx Hidx.
          destruct (Z.eq_dec idx ai) as [-> | Hne];
            [rewrite (z_nth_lookup iq.(l_assump) ai 0 alit (proj1 Hai_b) Halit_lk); exact Hev_a |
             exact (Ha_pref idx ltac:(lia))].
      + (* Base 0 of Loop 2 -> proceed to `if (has_constraint)` and Loop 4 (`cid < nc`): *)
        unfold Inv2.
        iIntros "(%ai & (%Hai_b & %Hrem2 & %Ha_all_idx) & #Hmod & Hst & Hk & Hkst & Hcore & Hdb & Hna & Hhc & Hcsz & Hpa & Hpc_q & Hla & Hlcbuf & Hqry_r & Hpbp & Hlbp & Hscr & Htsz & Hti & Hai & HQ)".
        assert (ai = iq.(iq_num_assumptions)) by lia; subst ai.
        assert (Hsat_A : forall a : Z, In a (assump_list_of iq) -> SatModel.eval_lit (phase_val sc.(l_bphs)) a = true).
        { intros a Ha; unfold assump_list_of in Ha.
          apply In_iff_lookup in Ha as [i Hi]; apply lookup_take_Some in Hi as [Hi_lk Hi_lt].
          pose proof (Ha_all_idx (Z.of_nat i) ltac:(lia)) as Hev.
          rewrite (z_nth_lookup iq.(l_assump) (Z.of_nat i) 0 a ltac:(lia)) in Hev;
            [exact Hev | rewrite Nat2Z.id; exact Hi_lk]. }
        iApply (wp_cmp_local_field inc_tu _ Blt "ai"%pstring inc_cls "num_assumptions"%pstring
                  ai_p this 1 qiq qs iq.(iq_num_assumptions) iq.(iq_num_assumptions) false
                  with "[$Hai $Hna $Hst Hk Hkst Hcore Hdb Hhc Hcsz Hpa Hpc_q Hla Hlcbuf Hqry_r Hpbp Hlbp Hscr Htsz Hti HQ]");
          [reflexivity | reflexivity | exact Hna_ib | exact Hna_ib | solve_cmp |].
        iIntros (ft2 Hft2) "(Hai & Hna & Hst)".
        iSplitR; [iPureIntro; exact (conj eq_refl Hft2)|].
        (* Shared continuation after `if (has_constraint)` (for Loop 4 `while (cid < nc)`): *)
        iAssert ([| match opt_constraint_of iq with
                    | None    => True
                    | Some cl => SatModel.sat_clause (phase_val sc.(l_bphs)) cl
                    end |] -*
                 this |-> structR inc_cls qs$m -*
                 this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
                 kp |-> structR kernel_cls qks$m -*
                 coreR kp qc c -* dbR kp qdb db -*
                 incQueryR this qiq iq -*
                 this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) qsc$m (Vptr sc.(p_bphs)) -*
                 int_arrR qsc sc.(p_bphs) sc.(l_bphs) -* ScRest -*
                 tsz_p |-> primR Tint 1$m (Vint c.(kc_trail_sz)) -*
                 ti_p  |-> primR Tint 1$m (Vint c.(kc_trail_sz)) -*
                 ai_p  |-> primR Tint 1$m (Vint iq.(iq_num_assumptions)) -*
                 (Forall (rp : ptr) (res : bool),
                    [| res = true -> cand_phases_sat kd iq sc.(l_bphs) |] -*
                    this |-> structR inc_cls qs$m -*
                    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
                    kp |-> structR kernel_cls qks$m -* coreR kp qc c -* dbR kp qdb db -*
                    incQueryR this qiq iq -* incScratchR this qsc sc -*
                    rp |-> primR Tbool 1$m (Vbool res) -* Q rp) -*
                 wp_block inc_tu _ _ _)
          with "[]" as "Hafter_con"; last first.
        * (* `if (has_constraint) { ... }` *)
          iApply (wp_block_if_then_r inc_tu _ _ _ _ _ iq.(iq_has_constraint)
                    (this ,, _field (Field inc_cls (field_name.Id "has_constraint"%pstring)) |-> primR Tbool qiq$m (Vbool iq.(iq_has_constraint)) **
                     this |-> structR inc_cls qs$m)
                    with "[$Hhc $Hst Hk Hkst Hcore Hdb Hna Hcsz Hpa Hpc_q Hla Hlcbuf Hqry_r Hpbp Hlbp Hscr Htsz Hti Hai HQ Hafter_con]");
            [intros ?; apply (wp_op_field_bool_only inc_tu _ inc_cls "has_constraint"%pstring false); reflexivity |].
          iSplit.
          -- iIntros (Hhc_t) "[Hhc Hst]".
             (* `bool c_sat = false; int ci = 0;` *)
             iApply (wp_decl_bool_const inc_tu _ "c_sat"%pstring);
             iIntros (csat_p) "Hcsat".
             iApply (wp_decl_int_const inc_tu _ "ci"%pstring); [exact int_bound_0|].
             iIntros (ci_p) "Hci".
             (* Loop 3: `while (ci < constrain_sz)` (no early return -> `wp_block_while_brk`!) *)
             set (Inv3 := fun rem : nat =>
               (Exists (ci : Z) (csat_cur : bool),
                  [| 0 <= ci <= iq.(iq_csz) /\
                     rem = Z.to_nat (iq.(iq_csz) - ci) /\
                     (csat_cur = true <-> SatModel.sat_clause (phase_val sc.(l_bphs)) (z_slice iq.(l_cbuf) 0 ci)) |] **
                  denoteModule inc_tu **
                  this |-> structR inc_cls qs$m **
                  this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
                  kp |-> structR kernel_cls qks$m **
                  this ,, _field (Field inc_cls (field_name.Id "constrain_sz"%pstring)) |-> primR Tint qiq$m (Vint iq.(iq_csz)) **
                  this ,, _field (Field inc_cls (field_name.Id "constrain_buf"%pstring)) |-> primR (Tptr Tint) qiq$m (Vptr iq.(p_cbuf)) **
                  int_arrR qiq iq.(p_cbuf) iq.(l_cbuf) **
                  this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) qsc$m (Vptr sc.(p_bphs)) **
                  int_arrR qsc sc.(p_bphs) sc.(l_bphs) **
                  csat_p |-> primR Tbool 1$m (Vbool csat_cur) **
                  ci_p   |-> primR Tint 1$m (Vint ci))%I).
             set (Post3 :=
               (Exists csat_res : bool,
                  [| csat_res = true <-> SatModel.sat_clause (phase_val sc.(l_bphs)) (z_slice iq.(l_cbuf) 0 iq.(iq_csz)) |] **
                  this |-> structR inc_cls qs$m **
                  this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
                  kp |-> structR kernel_cls qks$m **
                  this ,, _field (Field inc_cls (field_name.Id "constrain_sz"%pstring)) |-> primR Tint qiq$m (Vint iq.(iq_csz)) **
                  this ,, _field (Field inc_cls (field_name.Id "constrain_buf"%pstring)) |-> primR (Tptr Tint) qiq$m (Vptr iq.(p_cbuf)) **
                  int_arrR qiq iq.(p_cbuf) iq.(l_cbuf) **
                  this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) qsc$m (Vptr sc.(p_bphs)) **
                  int_arrR qsc sc.(p_bphs) sc.(l_bphs) **
                  csat_p |-> primR Tbool 1$m (Vbool csat_res) **
                  ci_p   |-> primR Tint 1$m (Vint iq.(iq_csz)))%I).
             iApply (wp_block_while_brk _ _ _ _ _ Inv3 Post3 (Z.to_nat iq.(iq_csz))).
             ++ unfold Inv3, Post3.
                iIntros "(%ci & %csat_cur & (%Hci_b & %Hrem3 & %Hcs_iff) & #Hmod & Hst & Hk & Hkst & Hcsz & Hpc_q & Hlcbuf & Hpbp & Hlbp & Hcsat & Hci)".
                assert (ci = iq.(iq_csz)) by lia; subst ci.
                iApply (wp_cmp_local_field inc_tu _ Blt "ci"%pstring inc_cls "constrain_sz"%pstring
                          ci_p this 1 qiq qs iq.(iq_csz) iq.(iq_csz) false
                          with "[$Hci $Hcsz $Hst Hk Hkst Hpc_q Hlcbuf Hpbp Hlbp Hcsat]");
                  [reflexivity | reflexivity | exact Hcsz_ib | exact Hcsz_ib | solve_cmp |].
                iIntros (ft3 Hft3) "(Hci & Hcsz & Hst)".
                iSplitR; [iPureIntro; exact (conj eq_refl Hft3)|].
                iExists csat_cur; iFrame; iPureIntro; exact Hcs_iff.
             ++ intros n3; unfold Inv3, Post3.
                iIntros "(%ci & %csat_cur & (%Hci_b & %Hrem3 & %Hcs_iff) & #Hmod & Hst & Hk & Hkst & Hcsz & Hpc_q & Hlcbuf & Hpbp & Hlbp & Hcsat & Hci)".
                assert (Hci_lt : ci < iq.(iq_csz)) by lia.
                assert (Hci_ib : int_bound ci) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                assert (Hci1_ib : int_bound (ci + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                destruct (iqwf_constrain _ _ _ Hqry Hhc_t) as [[_ Hcsz0] | [Huc_f [_ Hcbuf_v]]];
                  [lia|].
                iApply (wp_cmp_local_field inc_tu _ Blt "ci"%pstring inc_cls "constrain_sz"%pstring
                          ci_p this 1 qiq qs ci iq.(iq_csz) true
                          with "[$Hci $Hcsz $Hst Hk Hkst Hpc_q Hlcbuf Hpbp Hlbp Hcsat]");
                  [reflexivity | reflexivity | exact Hci_ib | exact Hcsz_ib | solve_cmp |].
                iIntros (ft3 Hft3) "(Hci & Hcsz & Hst)".
                iExists true; iSplitR; [iPureIntro; exact (conj eq_refl Hft3)|].
                destruct (lookup_lt_is_Some_2 iq.(l_cbuf) (Z.to_nat ci)) as [clit Hclit_lk]; [lia|].
                assert (Hclit_in : In clit (take (Z.to_nat iq.(iq_csz)) iq.(l_cbuf))).
                { apply In_iff_lookup; exists (Z.to_nat ci); rewrite lookup_take_lt; [exact Hclit_lk | lia]. }
                rewrite List.Forall_forall in Hcbuf_v.
                pose proof (proj1 (Hcbuf_v clit Hclit_in)) as Hvclit.
                pose proof (CdclModel.valid_lit_n_var _ _ Hvclit) as Hcv_bnd.
                change (SatModel.lit_var clit) with (Z.abs clit) in Hcv_bnd.
                assert (Hclit_ib : int_bound clit) by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
                assert (Hclit_abs : -2147483647 <= clit <= 2147483647) by (unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia).
                (* `int clit = constrain_buf[ci];` *)
                iStep (wp_decl_int_arr_inc inc_tu _ "clit"%pstring inc_cls "constrain_buf"%pstring "ci"%pstring false)
                  with "Hpc_q Hlcbuf Hci Hst";
                  [discriminate | reflexivity | reflexivity | lia | exact Hclit_lk |].
                iIntros (clit_p) "Hpc_q Hlcbuf Hci Hst Hclit".
                (* `int cv = k->abs_lit(clit);` *)
                iStep wp_decl_k_abs_lit with "Hmod Hk Hst Hkst Hclit";
                  [discriminate | reflexivity | reflexivity | exact Hclit_abs |].
                iIntros (cv_p) "Hk Hst Hkst Hclit Hcv".
                (* `int ph = best_phase_buf[cv];` *)
                destruct (lookup_Forall_bphs sc.(l_bphs) (Z.abs clit) ltac:(lia) Hbphs_fa)
                  as [ph [Hph_lk [Hph_eq [_ [Hph_ib _]]]]].
                iStep (wp_decl_int_arr_inc inc_tu _ "ph"%pstring inc_cls "best_phase_buf"%pstring "cv"%pstring false)
                  with "Hpbp Hlbp Hcv Hst";
                  [discriminate | reflexivity | reflexivity | lia | exact Hph_lk |].
                iIntros (ph_p) "Hpbp Hlbp Hcv Hst Hph".
                set (ev_c := SatModel.eval_lit (phase_val sc.(l_bphs)) clit).
                set (csat_nxt := orb csat_cur ev_c).
                iAssert (csat_p |-> primR Tbool 1$m (Vbool csat_nxt) -*
                         clit_p |-> primR Tint 1$m (Vint clit) -*
                         ph_p   |-> primR Tint 1$m (Vint ph) -*
                         wp_block inc_tu _
                           [Sexpr (Eassign (Evar "ci"%pstring Tint)
                                    (Ebinop Badd (Ecast Cl2r (Evar "ci"%pstring Tint)) (Eint 1 Tint) Tint) Tint)]
                           (Kdel_int ph_p (Kdel_int cv_p (Kdel_int clit_p (Kloop_brk (Inv3 n3) Post3)))))
                  with "[Hst Hk Hkst Hcsz Hpc_q Hlcbuf Hpbp Hlbp Hci Hcv]" as "Hjoin3"; last first.
                ** iApply (wp_block_if_seq_r inc_tu _ _ _ _ _ _ (bool_decide (clit > 0))
                             (clit_p |-> primR Tint 1$m (Vint clit))
                             with "[$Hclit Hph Hcsat Hjoin3]");
                     [intros ?; apply (wp_cmp_local_const inc_tu _ Bgt "clit"%pstring clit_p 1 clit 0);
                        [reflexivity | exact Hclit_ib | exact int_bound_0 | solve_cmp] |].
                   iSplit.
                   --- iIntros (Hpos_b) "Hclit"; apply bool_decide_eq_true in Hpos_b.
                       assert (Hev_eq : ev_c = bool_decide (ph >= 0)).
                       { unfold ev_c; rewrite eval_lit_phase_val_pos; [|lia]; rewrite -Hph_eq.
                         destruct (Z.leb_spec 0 ph); [symmetry; apply bool_decide_eq_true_2; lia | symmetry; apply bool_decide_eq_false_2; lia]. }
                       iApply (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (ph >= 0))
                                 (ph_p |-> primR Tint 1$m (Vint ph))
                                 with "[$Hph Hclit Hcsat Hjoin3]");
                         [intros ?; apply (wp_cmp_local_const inc_tu _ Bge "ph"%pstring ph_p 1 ph 0);
                            [reflexivity | exact Hph_ib | exact int_bound_0 | solve_cmp] |].
                       iSplit.
                       +++ iIntros (Hge_b) "Hph".
                           iStep (wp_stmt_set_local_bool inc_tu _ "c_sat"%pstring) with "Hcsat";
                             [exact cadical_inc_tu_cpp17 | reflexivity |].
                           iIntros "Hcsat". iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kseq_elim_normal.
                           assert (Hsn : csat_nxt = true) by (unfold csat_nxt; rewrite Hev_eq Hge_b orb_true_r; reflexivity).
                           iEval (rewrite -(f_equal Vbool Hsn)) in "Hcsat".
                           iApply ("Hjoin3" with "Hcsat Hclit Hph").
                       +++ iIntros (Hge_b) "Hph".
                           iApply wp_block_nil. iApply Kseq_elim_normal.
                           assert (Hsn : csat_nxt = csat_cur) by (unfold csat_nxt; rewrite Hev_eq Hge_b orb_false_r; reflexivity).
                           iEval (rewrite -(f_equal Vbool Hsn)) in "Hcsat".
                           iApply ("Hjoin3" with "Hcsat Hclit Hph").
                   --- iIntros (Hpos_b) "Hclit"; apply bool_decide_eq_false in Hpos_b.
                       assert (Hneg_c : clit < 0) by (destruct Hvclit; lia).
                       assert (Hev_eq : ev_c = bool_decide (ph < 0)).
                       { unfold ev_c; rewrite eval_lit_phase_val_neg; [|lia]; rewrite -Hph_eq.
                         destruct (Z.ltb_spec ph 0); [symmetry; apply bool_decide_eq_true_2; lia | symmetry; apply bool_decide_eq_false_2; lia]. }
                       iApply (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (ph < 0))
                                 (ph_p |-> primR Tint 1$m (Vint ph))
                                 with "[$Hph Hclit Hcsat Hjoin3]");
                         [intros ?; apply (wp_cmp_local_const inc_tu _ Blt "ph"%pstring ph_p 1 ph 0);
                            [reflexivity | exact Hph_ib | exact int_bound_0 | solve_cmp] |].
                       iSplit.
                       +++ iIntros (Hlt_b) "Hph".
                           iStep (wp_stmt_set_local_bool inc_tu _ "c_sat"%pstring) with "Hcsat";
                             [exact cadical_inc_tu_cpp17 | reflexivity |].
                           iIntros "Hcsat". iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kseq_elim_normal.
                           assert (Hsn : csat_nxt = true) by (unfold csat_nxt; rewrite Hev_eq Hlt_b orb_true_r; reflexivity).
                           iEval (rewrite -(f_equal Vbool Hsn)) in "Hcsat".
                           iApply ("Hjoin3" with "Hcsat Hclit Hph").
                       +++ iIntros (Hlt_b) "Hph".
                           iApply wp_block_nil. iApply Kseq_elim_normal.
                           assert (Hsn : csat_nxt = csat_cur) by (unfold csat_nxt; rewrite Hev_eq Hlt_b orb_false_r; reflexivity).
                           iEval (rewrite -(f_equal Vbool Hsn)) in "Hcsat".
                           iApply ("Hjoin3" with "Hcsat Hclit Hph").
                ** iIntros "Hcsat Hclit Hph".
                   iStep (wp_stmt_op_local_const inc_tu _ "ci"%pstring Badd _ _ ci_p ci 1 (ci + 1)) with "Hci";
                     [exact cadical_inc_tu_cpp17 | reflexivity | exact Hci_ib | exact int_bound_1 | exact Hci1_ib | reflexivity |].
                   iIntros "Hci". iApply wp_block_nil.
                   iApply (Kdel_int_elim ph_p ph); [exact Logic.I | iFrame "Hph"].
                   iApply (Kdel_int_elim cv_p (Z.abs clit)); [exact Logic.I | iFrame "Hcv"].
                   iApply (Kdel_int_elim clit_p clit); [exact Logic.I | iFrame "Hclit"].
                   iApply Kloop_brk_normal. iNext.
                   unfold Inv3; iExists (ci + 1), csat_nxt.
                   iFrame "Hmod Hst Hk Hkst Hcsz Hpc_q Hlcbuf Hpbp Hlbp Hcsat Hci".
                   iPureIntro; split; [lia | split; [lia|]].
                   rewrite (z_slice_snoc iq.(l_cbuf) 0 ci clit ltac:(lia) (proj1 Hci_b));
                     [|simpl; exact Hclit_lk].
                   rewrite sat_clause_snoc_iff; unfold csat_nxt, ev_c; rewrite orb_true_iff Hcs_iff; reflexivity.
             ++ iSplitR "Hcore Hdb Hna Hhc Hpa Hla Hqry_r Hscr Htsz Hti Hai HQ Hafter_con".
                ** unfold Inv3; iExists 0, false; iFrame "Hmod Hst Hk Hkst Hcsz Hpc_q Hlcbuf Hpbp Hlbp Hcsat Hci".
                   iPureIntro; split; [lia | split; [lia|]].
                   rewrite z_slice_0; unfold SatModel.sat_clause; rewrite List.Exists_exists; split; [discriminate | intros [? [[] _]]].
                ** unfold Post3; iIntros "(%csat_res & %Hcs_res & Hst & Hk & Hkst & Hcsz & Hpc_q & Hlcbuf & Hpbp & Hlbp & Hcsat & Hci)".
                   (* `if (!c_sat) { return false; }` *)
                   iApply (wp_block_if_then_r inc_tu _ _ _ [] _ (negb csat_res)
                             (csat_p |-> primR Tbool 1$m (Vbool csat_res))
                             with "[$Hcsat Hst Hk Hkst Hcore Hdb Hna Hhc Hcsz Hpa Hpc_q Hla Hlcbuf Hqry_r Hpbp Hlbp Hscr Htsz Hti Hai Hci HQ Hafter_con]");
                     [intros ?; apply (wp_cmp_not_local_bool _ "c_sat"%pstring csat_p 1 csat_res); reflexivity |].
                   iSplit.
                   --- iIntros (_) "Hcsat".
                       iApply (wp_block_return_bool_r inc_tu _ _ _ _ false emp);
                         [reflexivity | reflexivity | intros ?; apply wp_op_bool_ft | iSplitR; [done|]].
                       iIntros (rp) "_ Hrp".
                       iApply Kseq_elim_ret_val.
                       iApply (Kdel_int_elim ci_p iq.(iq_csz)); [exact Logic.I | iFrame "Hci"].
                       iApply (Kdel_bool_elim csat_p csat_res); [exact Logic.I | iFrame "Hcsat"].
                       iApply Kseq_elim_ret_val.
                       iApply (Kdel_int_elim ai_p iq.(iq_num_assumptions)); [exact Logic.I | iFrame "Hai"].
                       iApply (Kdel_int_elim ti_p c.(kc_trail_sz)); [exact Logic.I | iFrame "Hti"].
                       iApply (Kdel_int_elim tsz_p c.(kc_trail_sz)); [exact Logic.I | iFrame "Htsz"].
                       iApply Kmeth_val_ret.
                       iDestruct "Hqry_r" as "(Hacap & Huc & Hfc & Hcbl & Hcbt & Hpf & Hpcb & Hlf & Hlcb)".
                       iDestruct "Hscr" as "(Hrc & Hrng & Hnr & Hplm & Hpwk & Hpdm & Hpgt & Hpg1 & Hpg2 & Hpg3 & Hllm & Hlwk & Hldm & Hlgt & Hlg1 & Hlg2 & Hlg3)".
                       iApply ("HQ" $! rp false with "[%] Hst Hk Hkst Hcore Hdb [$Hna $Hacap $Hhc $Huc $Hfc $Hcbl $Hcbt $Hcsz $Hpa $Hpf $Hpcb $Hpc_q $Hla $Hlf $Hlcb $Hlcbuf] [$Hrc $Hrng $Hnr $Hplm $Hpwk $Hpdm $Hpbp $Hpgt $Hpg1 $Hpg2 $Hpg3 $Hllm $Hlwk $Hldm $Hlbp $Hlgt $Hlg1 $Hlg2 $Hlg3] Hrp");
                         intros Hbad; discriminate.
                   --- iIntros (Hcs_t) "Hcsat".
                       assert (Hcs_true : csat_res = true) by (destruct csat_res; simpl in Hcs_t; congruence).
                       pose proof (proj1 Hcs_res Hcs_true) as Hsat_cbuf.
                       rewrite z_slice_zero_take in Hsat_cbuf.
                       iApply wp_block_nil.
                       iApply (Kdel_int_elim ci_p iq.(iq_csz)); [exact Logic.I | iFrame "Hci"].
                       iApply (Kdel_bool_elim csat_p csat_res); [exact Logic.I | iFrame "Hcsat"].
                       iApply Kseq_elim_normal.
                       iDestruct "Hqry_r" as "(Hacap & Huc & Hfc & Hcbl & Hcbt & Hpf & Hpcb & Hlf & Hlcb)".
                       iApply ("Hafter_con" with "[%] Hst Hk Hkst Hcore Hdb [$Hna $Hacap $Hhc $Huc $Hfc $Hcbl $Hcbt $Hcsz $Hpa $Hpf $Hpcb $Hpc_q $Hla $Hlf $Hlcb $Hlcbuf] Hpbp Hlbp Hscr Htsz Hti Hai HQ").
                       unfold opt_constraint_of; rewrite Hhc_t.
                       destruct (iqwf_constrain _ _ _ Hqry Hhc_t) as [[Huc_t Hcsz0] | [-> _]].
                       +++ exfalso; rewrite Hcsz0 /= in Hsat_cbuf.
                           unfold SatModel.sat_clause in Hsat_cbuf; apply List.Exists_exists in Hsat_cbuf as [? [[] _]].
                       +++ exact Hsat_cbuf.
          -- iIntros (Hhc_f) "[Hhc Hst]".
             iDestruct "Hqry_r" as "(Hacap & Huc & Hfc & Hcbl & Hcbt & Hpf & Hpcb & Hlf & Hlcb)".
             iApply ("Hafter_con" with "[%] Hst Hk Hkst Hcore Hdb [$Hna $Hacap $Hhc $Huc $Hfc $Hcbl $Hcbt $Hcsz $Hpa $Hpf $Hpcb $Hpc_q $Hla $Hlf $Hlcb $Hlcbuf] Hpbp Hlbp Hscr Htsz Hti Hai HQ").
             unfold opt_constraint_of; rewrite Hhc_f; exact Logic.I.
        * (* Loop 4: `int nc = k->num_clauses; int cid = 0; while (cid < nc) { ... } return true;` *)
          iIntros "%Hsat_C Hst Hk Hkst Hcore Hdb Hqry Hpbp Hlbp Hscr Htsz Hti Hai HQ".
          iEval (unfold dbR) in "Hdb".
          iDestruct "Hdb" as "(Hnc_f & Hccap & Hnl_f & Hlcap & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hpremap & Hpdl & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlremap & Hldl)".
          iStep wp_decl_k_field_int with "Hk Hst Hkst Hnc_f"; [reflexivity|].
          iIntros (nc_p) "Hk Hst Hkst Hnc_f Hnc".
          iApply (wp_decl_int_const inc_tu _ "cid"%pstring); [exact int_bound_0|].
          iIntros (cid_p) "Hcid".
          set (DbRest :=
            (kp ,, _field (Field kernel_cls (field_name.Id "num_clauses"%pstring)) |-> primR Tint qdb$m (Vint db.(kdb_num_clauses)) **
             kp ,, _field (Field kernel_cls (field_name.Id "clause_cap"%pstring)) |-> primR Tint qdb$m (Vint db.(kdb_clause_cap)) **
             kp ,, _field (Field kernel_cls (field_name.Id "num_lits"%pstring)) |-> primR Tint qdb$m (Vint db.(kdb_num_lits)) **
             kp ,, _field (Field kernel_cls (field_name.Id "lits_cap"%pstring)) |-> primR Tint qdb$m (Vint db.(kdb_lits_cap)) **
             kp ,, _field (Field kernel_cls (field_name.Id "cl_glue"%pstring)) |-> primR (Tptr Tint) qdb$m (Vptr db.(p_cl_glue)) **
             kp ,, _field (Field kernel_cls (field_name.Id "cl_pos"%pstring)) |-> primR (Tptr Tint) qdb$m (Vptr db.(p_cl_pos)) **
             kp ,, _field (Field kernel_cls (field_name.Id "remap_buf"%pstring)) |-> primR (Tptr Tint) qdb$m (Vptr db.(p_remap)) **
             int_arrR qdb db.(p_cl_glue) db.(l_cl_glue) **
             int_arrR qdb db.(p_cl_pos) db.(l_cl_pos) **
             int_arrR qdb db.(p_remap) db.(l_remap))%I).
          iAssert DbRest with "[Hnc_f Hccap Hnl_f Hlcap Hpglue Hppos Hpremap Hlglue Hlpos Hlremap]" as "Hdb_r"; [unfold DbRest; iFrame|].
          set (Inv4 := fun rem : nat =>
            (Exists cid : Z,
               [| 0 <= cid <= db.(kdb_num_clauses) /\
                  rem = Z.to_nat (db.(kdb_num_clauses) - cid) /\
                  forall j0 : Z, 0 <= j0 < cid ->
                    z_nth db.(l_cl_garb) j0 1 = 0 ->
                    z_nth db.(l_cl_red)  j0 1 = 0 ->
                    SatModel.sat_clause (phase_val sc.(l_bphs)) (clause_of_db db j0) |] **
               denoteModule inc_tu **
               this |-> structR inc_cls qs$m **
               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
               kp |-> structR kernel_cls qks$m **
               coreR kp qc c **
               kp ,, _field (Field kernel_cls (field_name.Id "cl_off"%pstring)) |-> primR (Tptr Tint) qdb$m (Vptr db.(p_cl_off)) **
               kp ,, _field (Field kernel_cls (field_name.Id "cl_len"%pstring)) |-> primR (Tptr Tint) qdb$m (Vptr db.(p_cl_len)) **
               kp ,, _field (Field kernel_cls (field_name.Id "cl_red"%pstring)) |-> primR (Tptr Tint) qdb$m (Vptr db.(p_cl_red)) **
               kp ,, _field (Field kernel_cls (field_name.Id "cl_garb"%pstring)) |-> primR (Tptr Tint) qdb$m (Vptr db.(p_cl_garb)) **
               kp ,, _field (Field kernel_cls (field_name.Id "db_lits"%pstring)) |-> primR (Tptr Tint) qdb$m (Vptr db.(p_db_lits)) **
               int_arrR qdb db.(p_cl_off) db.(l_cl_off) **
               int_arrR qdb db.(p_cl_len) db.(l_cl_len) **
               int_arrR qdb db.(p_cl_red) db.(l_cl_red) **
               int_arrR qdb db.(p_cl_garb) db.(l_cl_garb) **
               int_arrR qdb db.(p_db_lits) db.(l_db_lits) **
               DbRest **
               incQueryR this qiq iq **
               this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) qsc$m (Vptr sc.(p_bphs)) **
               int_arrR qsc sc.(p_bphs) sc.(l_bphs) **
               ScRest **
               tsz_p |-> primR Tint 1$m (Vint c.(kc_trail_sz)) **
               ti_p  |-> primR Tint 1$m (Vint c.(kc_trail_sz)) **
               ai_p  |-> primR Tint 1$m (Vint iq.(iq_num_assumptions)) **
               nc_p  |-> primR Tint 1$m (Vint db.(kdb_num_clauses)) **
               cid_p |-> primR Tint 1$m (Vint cid) **
               (Forall (rp : ptr) (res : bool),
                  [| res = true -> cand_phases_sat kd iq sc.(l_bphs) |] -*
                  this |-> structR inc_cls qs$m -*
                  this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
                  kp |-> structR kernel_cls qks$m -* coreR kp qc c -* dbR kp qdb db -*
                  incQueryR this qiq iq -* incScratchR this qsc sc -*
                  rp |-> primR Tbool 1$m (Vbool res) -* Q rp))%I).
          iAssert (Inv4 (Z.to_nat db.(kdb_num_clauses)))
            with "[Hst Hk Hkst Hcore Hpoff Hplen Hpred Hpgarb Hpdl Hloff Hllen Hlred Hlgarb Hldl Hdb_r Hqry Hpbp Hlbp Hscr Htsz Hti Hai Hnc Hcid HQ]"
            as "Hinv4".
          { unfold Inv4; iExists 0; iFrame "Hmod Hst Hk Hkst Hcore Hpoff Hplen Hpred Hpgarb Hpdl Hloff Hllen Hlred Hlgarb Hldl Hdb_r Hqry Hpbp Hlbp Hscr Htsz Hti Hai Hnc Hcid HQ".
            iPureIntro; split; [lia | split; [lia | intros j0 Hbad; lia]]. }
          iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv4 (Z.to_nat db.(kdb_num_clauses)) with "Hinv4"); last first.
          -- (* Step S n4 of Loop 4 (`while (cid < nc)`): *)
             intros n4; unfold Inv4.
             iIntros "(%cid & (%Hcid_b & %Hrem4 & %Hdb_pref) & #Hmod & Hst & Hk & Hkst & Hcore & Hpoff & Hplen & Hpred & Hpgarb & Hpdl & Hloff & Hllen & Hlred & Hlgarb & Hldl & Hdb_r & Hqry & Hpbp & Hlbp & Hscr & Htsz & Hti & Hai & Hnc & Hcid & HQ)".
             assert (Hcid_lt : cid < db.(kdb_num_clauses)) by lia.
             assert (Hcid_ib : int_bound cid) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
             assert (Hcid1_ib : int_bound (cid + 1)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
             iApply (wp_cmp_locals inc_tu _ Blt "cid"%pstring "nc"%pstring cid_p nc_p 1 1 cid db.(kdb_num_clauses) true
                       with "[$Hcid $Hnc Hst Hk Hkst Hcore Hpoff Hplen Hpred Hpgarb Hpdl Hloff Hllen Hlred Hlgarb Hldl Hdb_r Hqry Hpbp Hlbp Hscr Htsz Hti Hai HQ]");
               [reflexivity | reflexivity | exact Hcid_ib | exact Hnc_ib | solve_cmp |].
             iIntros (ft4 Hft4) "[Hcid Hnc]".
             iExists true; iSplitR; [iPureIntro; exact (conj eq_refl Hft4)|].
             destruct (lookup_Forall_int_bound db.(l_cl_garb) cid 1 ltac:(lia) (dbwf_ib_garb _ _ _ Hdbwf))
               as [garb [Hgarb_lk [Hgarb_eq Hgarb_ib]]].
             destruct (lookup_Forall_int_bound db.(l_cl_red) cid 1 ltac:(lia) (dbwf_ib_red _ _ _ Hdbwf))
               as [red [Hred_lk [Hred_eq Hred_ib]]].
             (* `int garb = k->cl_garb[cid]; int red = k->cl_red[cid];` *)
             iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpgarb Hlgarb Hcid";
               [discriminate | reflexivity | reflexivity | lia | exact Hgarb_lk |].
             iIntros (garb_p) "Hk Hst Hkst Hpgarb Hlgarb Hcid Hgarb".
             iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpred Hlred Hcid";
               [discriminate | reflexivity | reflexivity | lia | exact Hred_lk |].
             iIntros (red_p) "Hk Hst Hkst Hpred Hlred Hcid Hred".
             (* Continuation advancing `cid = cid + 1`: *)
             iAssert ([| z_nth db.(l_cl_garb) cid 1 = 0 ->
                         z_nth db.(l_cl_red)  cid 1 = 0 ->
                         SatModel.sat_clause (phase_val sc.(l_bphs)) (clause_of_db db cid) |] -*
                      this |-> structR inc_cls qs$m -*
                      this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
                      kp |-> structR kernel_cls qks$m -* coreR kp qc c -*
                      kp ,, _field (Field kernel_cls (field_name.Id "cl_off"%pstring)) |-> primR (Tptr Tint) qdb$m (Vptr db.(p_cl_off)) -*
                      kp ,, _field (Field kernel_cls (field_name.Id "cl_len"%pstring)) |-> primR (Tptr Tint) qdb$m (Vptr db.(p_cl_len)) -*
                      kp ,, _field (Field kernel_cls (field_name.Id "cl_red"%pstring)) |-> primR (Tptr Tint) qdb$m (Vptr db.(p_cl_red)) -*
                      kp ,, _field (Field kernel_cls (field_name.Id "cl_garb"%pstring)) |-> primR (Tptr Tint) qdb$m (Vptr db.(p_cl_garb)) -*
                      kp ,, _field (Field kernel_cls (field_name.Id "db_lits"%pstring)) |-> primR (Tptr Tint) qdb$m (Vptr db.(p_db_lits)) -*
                      int_arrR qdb db.(p_cl_off) db.(l_cl_off) -*
                      int_arrR qdb db.(p_cl_len) db.(l_cl_len) -*
                      int_arrR qdb db.(p_cl_red) db.(l_cl_red) -*
                      int_arrR qdb db.(p_cl_garb) db.(l_cl_garb) -*
                      int_arrR qdb db.(p_db_lits) db.(l_db_lits) -*
                      DbRest -* incQueryR this qiq iq -*
                      this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) qsc$m (Vptr sc.(p_bphs)) -*
                      int_arrR qsc sc.(p_bphs) sc.(l_bphs) -* ScRest -*
                      tsz_p  |-> primR Tint 1$m (Vint c.(kc_trail_sz)) -*
                      ti_p   |-> primR Tint 1$m (Vint c.(kc_trail_sz)) -*
                      ai_p   |-> primR Tint 1$m (Vint iq.(iq_num_assumptions)) -*
                      nc_p   |-> primR Tint 1$m (Vint db.(kdb_num_clauses)) -*
                      cid_p  |-> primR Tint 1$m (Vint cid) -*
                      garb_p |-> primR Tint 1$m (Vint garb) -*
                      red_p  |-> primR Tint 1$m (Vint red) -*
                      (Forall (rp : ptr) (res : bool),
                         [| res = true -> cand_phases_sat kd iq sc.(l_bphs) |] -*
                         this |-> structR inc_cls qs$m -*
                         this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
                         kp |-> structR kernel_cls qks$m -* coreR kp qc c -* dbR kp qdb db -*
                         incQueryR this qiq iq -* incScratchR this qsc sc -*
                         rp |-> primR Tbool 1$m (Vbool res) -* Q rp) -*
                      wp_block inc_tu _
                        [Sexpr (Eassign (Evar "cid"%pstring Tint)
                                 (Ebinop Badd (Ecast Cl2r (Evar "cid"%pstring Tint)) (Eint 1 Tint) Tint) Tint)]
                        (Kdel_int red_p (Kdel_int garb_p (Kloop (|> Inv4 n4) _))))
               with "[]" as "Hstep4"; last first.
             ++ (* `if (garb == 0) { if (red == 0) { ... } }` *)
                iApply (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (garb = 0))
                          (garb_p |-> primR Tint 1$m (Vint garb))
                          with "[$Hgarb Hst Hk Hkst Hcore Hpoff Hplen Hpred Hpgarb Hpdl Hloff Hllen Hlred Hlgarb Hldl Hdb_r Hqry Hpbp Hlbp Hscr Htsz Hti Hai Hnc Hcid Hred HQ Hstep4]");
                  [intros ?; apply (wp_cmp_local_const inc_tu _ Beq "garb"%pstring garb_p 1 garb 0);
                     [reflexivity | exact Hgarb_ib | exact int_bound_0 | solve_cmp] |].
                iSplit.
                ** iIntros (Hg0_b) "Hgarb"; apply bool_decide_eq_true in Hg0_b.
                   assert (Hg0 : z_nth db.(l_cl_garb) cid 1 = 0) by lia.
                   iApply (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (red = 0))
                             (red_p |-> primR Tint 1$m (Vint red))
                             with "[$Hred Hst Hk Hkst Hcore Hpoff Hplen Hpred Hpgarb Hpdl Hloff Hllen Hlred Hlgarb Hldl Hdb_r Hqry Hpbp Hlbp Hscr Htsz Hti Hai Hnc Hcid Hgarb HQ Hstep4]");
                     [intros ?; apply (wp_cmp_local_const inc_tu _ Beq "red"%pstring red_p 1 red 0);
                        [reflexivity | exact Hred_ib | exact int_bound_0 | solve_cmp] |].
                   iSplit.
                   --- iIntros (Hr0_b) "Hred"; apply bool_decide_eq_true in Hr0_b.
                       destruct (dbwf_active _ _ _ Hdbwf cid (conj (proj1 Hcid_b) Hcid_lt) Hg0)
                         as [Hoff_ge [Hlen_b [Hoff_len Hcl_v]]].
                       set (off := z_nth db.(l_cl_off) cid 0) in *.
                       set (len := z_nth db.(l_cl_len) cid 0) in *.
                       destruct (lookup_Forall_int_bound db.(l_cl_off) cid 0 ltac:(lia) (dbwf_ib_off _ _ _ Hdbwf))
                         as [off_z [Hoff_lk [Hoff_eq _]]]; fold off in Hoff_eq; subst off_z.
                       destruct (lookup_Forall_int_bound db.(l_cl_len) cid 0 ltac:(lia) (dbwf_ib_len _ _ _ Hdbwf))
                         as [len_z [Hlen_lk [Hlen_eq _]]]; fold len in Hlen_eq; subst len_z.
                       (* `int off = k->cl_off[cid]; int len = k->cl_len[cid]; bool sat = false; int j = 0;` *)
                       iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpoff Hloff Hcid";
                         [discriminate | reflexivity | reflexivity | lia | exact Hoff_lk |].
                       iIntros (off_p) "Hk Hst Hkst Hpoff Hloff Hcid Hoff".
                       iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplen Hllen Hcid";
                         [discriminate | reflexivity | reflexivity | lia | exact Hlen_lk |].
                       iIntros (len_p) "Hk Hst Hkst Hplen Hllen Hcid Hlen".
                       iApply (wp_decl_bool_const inc_tu _ "sat"%pstring);
                       iIntros (sat_p) "Hsat".
                       iApply (wp_decl_int_const inc_tu _ "j"%pstring); [exact int_bound_0|].
                       iIntros (j_p) "Hj".
                       assert (Hcl_v1 : List.Forall (CdclModel.valid_lit_n N) (z_slice db.(l_db_lits) off len)).
                       { eapply List.Forall_impl; [|exact Hcl_v]; intros l [Hvl _]; exact Hvl. }
                       (* Apply shared `wp_scan_db_clause_phases`! *)
                       iApply (wp_scan_db_clause_phases _ _ _
                                 this kp db.(p_db_lits) sc.(p_bphs) off_p len_p sat_p j_p
                                 qfk qs qks qdb qdb qsc qsc 1 1 N off len db.(l_db_lits) sc.(l_bphs)
                                 with "[$Hmod $Hk $Hst $Hkst $Hpdl $Hldl $Hpbp $Hlbp $Hoff $Hlen $Hsat $Hj Hcore Hpoff Hplen Hpred Hpgarb Hloff Hllen Hlred Hlgarb Hdb_r Hqry Hscr Htsz Hti Hai Hnc Hcid Hgarb Hred HQ Hstep4]");
                         [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity |
                          exact HN | exact Hoff_ge | lia | lia | lia | exact Hbphs_len | exact Hbphs_fa | exact Hcl_v1 |].
                       iIntros (sat_res j_end Hsat_res) "Hk Hst Hkst Hpdl Hldl Hpbp Hlbp Hoff Hlen Hsat Hj".
                       (* `if (!sat) { return false; }` *)
                       iApply (wp_block_if_then_r inc_tu _ _ _ [] _ (negb sat_res)
                                 (sat_p |-> primR Tbool 1$m (Vbool sat_res))
                                 with "[$Hsat Hst Hk Hkst Hcore Hpoff Hplen Hpred Hpgarb Hpdl Hloff Hllen Hlred Hlgarb Hldl Hdb_r Hqry Hpbp Hlbp Hscr Htsz Hti Hai Hnc Hcid Hgarb Hred Hoff Hlen Hj HQ Hstep4]");
                         [intros ?; apply (wp_cmp_not_local_bool _ "sat"%pstring sat_p 1 sat_res); reflexivity |].
                       iSplit.
                       +++ iIntros (_) "Hsat".
                           iApply (wp_block_return_bool_r inc_tu _ _ _ _ false emp);
                             [reflexivity | reflexivity | intros ?; apply wp_op_bool_ft | iSplitR; [done|]].
                           iIntros (rp) "_ Hrp".
                           iApply Kseq_elim_ret_val.
                           iApply (Kdel_int_elim j_p j_end); [exact Logic.I | iFrame "Hj"].
                           iApply (Kdel_bool_elim sat_p sat_res); [exact Logic.I | iFrame "Hsat"].
                           iApply (Kdel_int_elim len_p len); [exact Logic.I | iFrame "Hlen"].
                           iApply (Kdel_int_elim off_p off); [exact Logic.I | iFrame "Hoff"].
                           do 2 iApply Kseq_elim_ret_val.
                           iApply (Kdel_int_elim red_p red); [exact Logic.I | iFrame "Hred"].
                           iApply (Kdel_int_elim garb_p garb); [exact Logic.I | iFrame "Hgarb"].
                           iApply Kloop_elim_ret_val. iApply Kseq_elim_ret_val.
                           iApply (Kdel_int_elim cid_p cid); [exact Logic.I | iFrame "Hcid"].
                           iApply (Kdel_int_elim nc_p db.(kdb_num_clauses)); [exact Logic.I | iFrame "Hnc"].
                           iApply (Kdel_int_elim ai_p iq.(iq_num_assumptions)); [exact Logic.I | iFrame "Hai"].
                           iApply (Kdel_int_elim ti_p c.(kc_trail_sz)); [exact Logic.I | iFrame "Hti"].
                           iApply (Kdel_int_elim tsz_p c.(kc_trail_sz)); [exact Logic.I | iFrame "Htsz"].
                           iApply Kmeth_val_ret.
                           iDestruct "Hdb_r" as "(Hnc_f & Hccap & Hnl_f & Hlcap & Hpglue & Hppos & Hpremap & Hlglue & Hlpos & Hlremap)".
                           iDestruct "Hscr" as "(Hrc & Hrng & Hnr & Hplm & Hpwk & Hpdm & Hpgt & Hpg1 & Hpg2 & Hpg3 & Hllm & Hlwk & Hldm & Hlgt & Hlg1 & Hlg2 & Hlg3)".
                           iApply ("HQ" $! rp false with "[%] Hst Hk Hkst Hcore [$Hnc_f $Hccap $Hnl_f $Hlcap $Hpoff $Hplen $Hpred $Hpgarb $Hpglue $Hppos $Hpremap $Hpdl $Hloff $Hllen $Hlred $Hlgarb $Hlglue $Hlpos $Hlremap $Hldl] Hqry [$Hrc $Hrng $Hnr $Hplm $Hpwk $Hpdm $Hpbp $Hpgt $Hpg1 $Hpg2 $Hpg3 $Hllm $Hlwk $Hldm $Hlbp $Hlgt $Hlg1 $Hlg2 $Hlg3] Hrp");
                             intros Hbad; discriminate.
                       +++ iIntros (Hs_t) "Hsat".
                           assert (Hs_true : sat_res = true) by (destruct sat_res; simpl in Hs_t; congruence).
                           pose proof (proj1 Hsat_res Hs_true) as Hsat_cl.
                           iApply wp_block_nil.
                           iApply (Kdel_int_elim j_p j_end); [exact Logic.I | iFrame "Hj"].
                           iApply (Kdel_bool_elim sat_p sat_res); [exact Logic.I | iFrame "Hsat"].
                           iApply (Kdel_int_elim len_p len); [exact Logic.I | iFrame "Hlen"].
                           iApply (Kdel_int_elim off_p off); [exact Logic.I | iFrame "Hoff"].
                           iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kseq_elim_normal.
                           iApply ("Hstep4" with "[%] Hst Hk Hkst Hcore Hpoff Hplen Hpred Hpgarb Hpdl Hloff Hllen Hlred Hlgarb Hldl Hdb_r Hqry Hpbp Hlbp Hscr Htsz Hti Hai Hnc Hcid Hgarb Hred HQ").
                           intros _ _; exact Hsat_cl.
                   --- iIntros (Hr0_b) "Hred"; apply bool_decide_eq_false in Hr0_b.
                       iApply wp_block_nil. iApply Kseq_elim_normal.
                       iApply ("Hstep4" with "[%] Hst Hk Hkst Hcore Hpoff Hplen Hpred Hpgarb Hpdl Hloff Hllen Hlred Hlgarb Hldl Hdb_r Hqry Hpbp Hlbp Hscr Htsz Hti Hai Hnc Hcid Hgarb Hred HQ").
                       intros _ Hr0; lia.
                ** iIntros (Hg0_b) "Hgarb"; apply bool_decide_eq_false in Hg0_b.
                   iApply ("Hstep4" with "[%] Hst Hk Hkst Hcore Hpoff Hplen Hpred Hpgarb Hpdl Hloff Hllen Hlred Hlgarb Hldl Hdb_r Hqry Hpbp Hlbp Hscr Htsz Hti Hai Hnc Hcid Hgarb Hred HQ").
                   intros Hg0 _; lia.
             ++ iIntros "%Hcid_sat Hst Hk Hkst Hcore Hpoff Hplen Hpred Hpgarb Hpdl Hloff Hllen Hlred Hlgarb Hldl Hdb_r Hqry Hpbp Hlbp Hscr Htsz Hti Hai Hnc Hcid Hgarb Hred HQ".
                iStep (wp_stmt_op_local_const inc_tu _ "cid"%pstring Badd _ _ cid_p cid 1 (cid + 1)) with "Hcid";
                  [exact cadical_inc_tu_cpp17 | reflexivity | exact Hcid_ib | exact int_bound_1 | exact Hcid1_ib | reflexivity |].
                iIntros "Hcid". iApply wp_block_nil.
                iApply (Kdel_int_elim red_p red); [exact Logic.I | iFrame "Hred"].
                iApply (Kdel_int_elim garb_p garb); [exact Logic.I | iFrame "Hgarb"].
                iApply Kloop_elim_normal. iNext.
                unfold Inv4; iExists (cid + 1); iFrame "Hmod Hst Hk Hkst Hcore Hpoff Hplen Hpred Hpgarb Hpdl Hloff Hllen Hlred Hlgarb Hldl Hdb_r Hqry Hpbp Hlbp Hscr Htsz Hti Hai Hnc Hcid HQ".
                iPureIntro; split; [lia | split; [lia|]].
                intros j0 Hj0 Hg0 Hr0.
                destruct (Z.eq_dec j0 cid) as [-> | Hne];
                  [exact (Hcid_sat Hg0 Hr0) | exact (Hdb_pref j0 ltac:(lia) Hg0 Hr0)].
          -- (* Base 0 of Loop 4 (`cid = nc`) -> `return true;`! *)
             unfold Inv4.
             iIntros "(%cid & (%Hcid_b & %Hrem4 & %Hdb_all) & #Hmod & Hst & Hk & Hkst & Hcore & Hpoff & Hplen & Hpred & Hpgarb & Hpdl & Hloff & Hllen & Hlred & Hlgarb & Hldl & Hdb_r & Hqry & Hpbp & Hlbp & Hscr & Htsz & Hti & Hai & Hnc & Hcid & HQ)".
             assert (cid = db.(kdb_num_clauses)) by lia; subst cid.
             iApply (wp_cmp_locals inc_tu _ Blt "cid"%pstring "nc"%pstring cid_p nc_p 1 1 db.(kdb_num_clauses) db.(kdb_num_clauses) false
                       with "[$Hcid $Hnc Hst Hk Hkst Hcore Hpoff Hplen Hpred Hpgarb Hpdl Hloff Hllen Hlred Hlgarb Hldl Hdb_r Hqry Hpbp Hlbp Hscr Htsz Hti Hai HQ]");
               [reflexivity | reflexivity | exact Hnc_ib | exact Hnc_ib | solve_cmp |].
             iIntros (ft4 Hft4) "[Hcid Hnc]".
             iSplitR; [iPureIntro; exact (conj eq_refl Hft4)|].
             iApply (wp_block_return_bool_r inc_tu _ _ _ _ true emp);
               [reflexivity | reflexivity | intros ?; apply wp_op_bool_ft | iSplitR; [done|]].
             iIntros (rp) "_ Hrp".
             iApply (Kdel_int_elim cid_p db.(kdb_num_clauses)); [exact Logic.I | iFrame "Hcid"].
             iApply (Kdel_int_elim nc_p db.(kdb_num_clauses)); [exact Logic.I | iFrame "Hnc"].
             iApply (Kdel_int_elim ai_p iq.(iq_num_assumptions)); [exact Logic.I | iFrame "Hai"].
             iApply (Kdel_int_elim ti_p c.(kc_trail_sz)); [exact Logic.I | iFrame "Hti"].
             iApply (Kdel_int_elim tsz_p c.(kc_trail_sz)); [exact Logic.I | iFrame "Htsz"].
             iApply Kmeth_val_ret.
             iDestruct "Hdb_r" as "(Hnc_f & Hccap & Hnl_f & Hlcap & Hpglue & Hppos & Hpremap & Hlglue & Hlpos & Hlremap)".
             iDestruct "Hscr" as "(Hrc & Hrng & Hnr & Hplm & Hpwk & Hpdm & Hpgt & Hpg1 & Hpg2 & Hpg3 & Hllm & Hlwk & Hldm & Hlgt & Hlg1 & Hlg2 & Hlg3)".
             iApply ("HQ" $! rp true with "[%] Hst Hk Hkst Hcore [$Hnc_f $Hccap $Hnl_f $Hlcap $Hpoff $Hplen $Hpred $Hpgarb $Hpglue $Hppos $Hpremap $Hpdl $Hloff $Hllen $Hlred $Hlgarb $Hlglue $Hlpos $Hlremap $Hldl] Hqry [$Hrc $Hrng $Hnr $Hplm $Hpwk $Hpdm $Hpbp $Hpgt $Hpg1 $Hpg2 $Hpg3 $Hllm $Hlwk $Hldm $Hlbp $Hlgt $Hlg1 $Hlg2 $Hlg3] Hrp").
             intros _.
             unfold cand_phases_sat; refine (conj Htr_all (conj _ (conj Hsat_A Hsat_C))).
             unfold F_irred_of, SatModel.sat_cnf; rewrite List.Forall_app; split.
             ++ exact (trail_sat_implies_level0_units_sat c (phase_val sc.(l_bphs)) Htr_all Hltr_len Htsz_bnd).
             ++ exact (irred_prefix_to_active_irred_sat db (phase_val sc.(l_bphs)) (proj1 Hnc_bnd) Hdb_all).
  Qed.

  (** Top-level `inc_activeR` specification of `IncrementalKernel::check_candidate_phases_sat()`: *)
  Theorem wp_inc_check_candidate_phases_sat
      (this : ptr) (q : Qp)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (Q : ptr -> epred) :
    inc_activeR this q F_Added C_pending CB_pending idt **
    (Forall (rp : ptr) (res : bool),
       [| res = true -> cand_phases_sat idt.(id_kd) idt.(id_query) idt.(id_scratch).(l_bphs) |] -*
       inc_activeR this q F_Added C_pending CB_pending idt -*
       rp |-> primR Tbool 1$m (Vbool res) -*
       Q rp)
    |-- wp_method inc_tu m_inc_check_cand_sat [this] Q.
  Proof.
    iIntros "([Hraw %Hact] & HQ)".
    pose proof (iai_kernel _ _ _ _ Hact) as Hkinv.
    iEval (unfold inc_rawR, incCtrlR, kernel_rawR) in "Hraw".
    iDestruct "Hraw" as "(Hst & (Hk & Hctrl_r) & Horig & Hprot & Hqry & Hsc & (Hkst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext))".
    iApply (wp_inc_check_candidate_phases_sat_raw
              this idt.(id_ctrl).(ic_kp) q q q q q q q
              (uvar_fn_of idt.(id_kd).(kd_core).(kc_max_var) idt.(id_prot))
              idt.(id_kd) idt.(id_query) idt.(id_scratch) Q
              (kinv_core _ _ Hkinv) (kinv_db _ _ Hkinv)
              (iai_query _ _ _ _ Hact) (iai_scratch _ _ _ _ Hact)
              with "[$Hst $Hk $Hkst $Hcore $Hdb $Hqry $Hsc Hctrl_r Horig Hprot Hheur Hwatch Hocc Hext HQ]").
    iIntros (rp res Hres) "Hst Hk Hkst Hcore Hdb Hqry Hsc Hrp".
    iApply ("HQ" $! rp res with "[%] [$Hst $Hk $Hctrl_r $Horig $Hprot $Hqry $Hsc $Hkst $Hcore $Hheur $Hdb $Hwatch $Hocc $Hext] Hrp");
      [exact Hres | iPureIntro; exact Hact].
  Qed.

  (** Shared raw specification of `IncrementalKernel::check_phases_orig_sat()`: *)
  Theorem wp_inc_check_phases_orig_sat_raw
      (this kp : ptr) (qs qfk qks qio qsc : Qp)
      (N : Z) (uvar_fn : SatModel.var -> bool)
      (io : IncOrigData) (sc : IncScratchData)
      (Q : ptr -> epred) :
    0 <= N <= MAX_KERNEL_VARS ->
    IncOrigWF N uvar_fn io ->
    IncScratchWF N sc ->
    this |-> structR inc_cls qs$m **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    kp |-> structR kernel_cls qks$m **
    incOrigR this qio io **
    incScratchR this qsc sc **
    (Forall (rp : ptr) (res : bool),
       [| res = true -> SatModel.sat_cnf (phase_val sc.(l_bphs)) (F_finalized_of io) |] -*
       this |-> structR inc_cls qs$m -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       kp |-> structR kernel_cls qks$m -*
       incOrigR this qio io -*
       incScratchR this qsc sc -*
       rp |-> primR Tbool 1$m (Vbool res) -*
       Q rp)
    |-- wp_method inc_tu m_inc_check_orig_sat [this] Q.
  Proof.
    intros HN Horig Hscwf.
    pose proof (iowf_cl_bnd   _ _ _ Horig) as Hno_bnd.
    pose proof (iowf_ccap_bnd _ _ _ Horig) as Hoccap_bnd.
    pose proof (iowf_lits_bnd _ _ _ Horig) as Hnl_bnd.
    pose proof (iowf_lcap_bnd _ _ _ Horig) as Holcap_bnd.
    pose proof (iowf_len_off  _ _ _ Horig) as Hlo_off_len.
    pose proof (iowf_len_len  _ _ _ Horig) as Hlo_len_len.
    pose proof (iowf_len_lits _ _ _ Horig) as Hlo_lits_len.
    pose proof (iswf_len_bphs _ _ Hscwf) as Hbphs_len.
    pose proof (iswf_ib_bphs  _ _ Hscwf) as Hbphs_fa.
    assert (Hno_ib : int_bound io.(io_num_orig_clauses)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
    unfold m_inc_check_orig_sat.
    apply wp_method_block0; [reflexivity|].
    iIntros "(#Hmod & Hst & Hk & Hkst & Horig & Hsc & HQ)".
    iEval (unfold incOrigR) in "Horig".
    iDestruct "Horig" as "(Hno & Hoccap & Hnol & Holcap & Hablen & Habtaut & Hsync & Hpoff & Hplen & Hplits & Hpab & Hloff & Hllen & Hllits & Hlab)".
    iEval (unfold incScratchR) in "Hsc".
    iDestruct "Hsc" as "(Hrc & Hrng & Hnr & Hplm & Hpwk & Hpdm & Hpbp & Hpgt & Hpg1 & Hpg2 & Hpg3 & Hllm & Hlwk & Hldm & Hlbp & Hlgt & Hlg1 & Hlg2 & Hlg3)".
    set (OrigRest :=
      (this ,, _field (Field inc_cls (field_name.Id "orig_clause_cap"%pstring)) |-> primR Tint qio$m (Vint io.(io_orig_clause_cap)) **
       this ,, _field (Field inc_cls (field_name.Id "num_orig_lits"%pstring)) |-> primR Tint qio$m (Vint io.(io_num_orig_lits)) **
       this ,, _field (Field inc_cls (field_name.Id "orig_lits_cap"%pstring)) |-> primR Tint qio$m (Vint io.(io_orig_lits_cap)) **
       this ,, _field (Field inc_cls (field_name.Id "add_buf_len"%pstring)) |-> primR Tint qio$m (Vint io.(io_add_buf_len)) **
       this ,, _field (Field inc_cls (field_name.Id "add_buf_taut"%pstring)) |-> primR Tbool qio$m (Vbool io.(io_add_buf_taut)) **
       this ,, _field (Field inc_cls (field_name.Id "synced_orig_clauses"%pstring)) |-> primR Tint qio$m (Vint io.(io_synced_orig_clauses)) **
       this ,, _field (Field inc_cls (field_name.Id "add_buf"%pstring)) |-> primR (Tptr Tint) qio$m (Vptr io.(p_add_buf)) **
       int_arrR qio io.(p_add_buf) io.(l_add_buf))%I).
    set (ScRest :=
      (this ,, _field (Field inc_cls (field_name.Id "rephase_count"%pstring)) |-> primR Tint qsc$m (Vint sc.(is_rephase_count)) **
       this ,, _field (Field inc_cls (field_name.Id "walk_rng"%pstring)) |-> primR Tint qsc$m (Vint sc.(is_walk_rng)) **
       this ,, _field (Field inc_cls (field_name.Id "next_rephase"%pstring)) |-> primR Tint qsc$m (Vint sc.(is_next_rephase)) **
       this ,, _field (Field inc_cls (field_name.Id "lit_mark_buf"%pstring)) |-> primR (Tptr Tint) qsc$m (Vptr sc.(p_lmark)) **
       this ,, _field (Field inc_cls (field_name.Id "work_buf"%pstring)) |-> primR (Tptr Tint) qsc$m (Vptr sc.(p_work)) **
       this ,, _field (Field inc_cls (field_name.Id "dom_buf"%pstring)) |-> primR (Tptr Tint) qsc$m (Vptr sc.(p_dom)) **
       this ,, _field (Field inc_cls (field_name.Id "gate_type_buf"%pstring)) |-> primR (Tptr Tint) qsc$m (Vptr sc.(p_gt)) **
       this ,, _field (Field inc_cls (field_name.Id "gate_in1_buf"%pstring)) |-> primR (Tptr Tint) qsc$m (Vptr sc.(p_g1)) **
       this ,, _field (Field inc_cls (field_name.Id "gate_in2_buf"%pstring)) |-> primR (Tptr Tint) qsc$m (Vptr sc.(p_g2)) **
       this ,, _field (Field inc_cls (field_name.Id "gate_in3_buf"%pstring)) |-> primR (Tptr Tint) qsc$m (Vptr sc.(p_g3)) **
       int_arrR qsc sc.(p_lmark) sc.(l_lmark) **
       int_arrR qsc sc.(p_work) sc.(l_work) **
       int_arrR qsc sc.(p_dom) sc.(l_dom) **
       int_arrR qsc sc.(p_gt) sc.(l_gt) **
       int_arrR qsc sc.(p_g1) sc.(l_g1) **
       int_arrR qsc sc.(p_g2) sc.(l_g2) **
       int_arrR qsc sc.(p_g3) sc.(l_g3))%I).
    iAssert OrigRest with "[Hoccap Hnol Holcap Hablen Habtaut Hsync Hpab Hlab]" as "Hor"; [unfold OrigRest; iFrame|].
    iAssert ScRest with "[Hrc Hrng Hnr Hplm Hpwk Hpdm Hpgt Hpg1 Hpg2 Hpg3 Hllm Hlwk Hldm Hlgt Hlg1 Hlg2 Hlg3]" as "Hscr"; [unfold ScRest; iFrame|].
    (* `int oc = 0;` *)
    iApply (wp_decl_int_const inc_tu _ "oc"%pstring); [exact int_bound_0|].
    iIntros (oc_p) "Hoc".
    set (Inv_oc := fun rem : nat =>
      (Exists oc : Z,
         [| 0 <= oc <= io.(io_num_orig_clauses) /\
            rem = Z.to_nat (io.(io_num_orig_clauses) - oc) /\
            forall idx : Z, 0 <= idx < oc ->
              SatModel.sat_clause (phase_val sc.(l_bphs)) (orig_clause_at io idx) |] **
         denoteModule inc_tu **
         this |-> structR inc_cls qs$m **
         this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
         kp |-> structR kernel_cls qks$m **
         this ,, _field (Field inc_cls (field_name.Id "num_orig_clauses"%pstring)) |-> primR Tint qio$m (Vint io.(io_num_orig_clauses)) **
         this ,, _field (Field inc_cls (field_name.Id "orig_off"%pstring)) |-> primR (Tptr Tint) qio$m (Vptr io.(p_orig_off)) **
         this ,, _field (Field inc_cls (field_name.Id "orig_len"%pstring)) |-> primR (Tptr Tint) qio$m (Vptr io.(p_orig_len)) **
         this ,, _field (Field inc_cls (field_name.Id "orig_lits"%pstring)) |-> primR (Tptr Tint) qio$m (Vptr io.(p_orig_lits)) **
         int_arrR qio io.(p_orig_off) io.(l_orig_off) **
         int_arrR qio io.(p_orig_len) io.(l_orig_len) **
         int_arrR qio io.(p_orig_lits) io.(l_orig_lits) **
         OrigRest **
         this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) qsc$m (Vptr sc.(p_bphs)) **
         int_arrR qsc sc.(p_bphs) sc.(l_bphs) **
         ScRest **
         oc_p |-> primR Tint 1$m (Vint oc) **
         (Forall (rp : ptr) (res : bool),
            [| res = true -> SatModel.sat_cnf (phase_val sc.(l_bphs)) (F_finalized_of io) |] -*
            this |-> structR inc_cls qs$m -*
            this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
            kp |-> structR kernel_cls qks$m -*
            incOrigR this qio io -* incScratchR this qsc sc -*
            rp |-> primR Tbool 1$m (Vbool res) -* Q rp))%I).
    iAssert (Inv_oc (Z.to_nat io.(io_num_orig_clauses)))
      with "[Hst Hk Hkst Hno Hpoff Hplen Hplits Hloff Hllen Hllits Hor Hpbp Hlbp Hscr Hoc HQ]" as "Hinv_oc".
    { unfold Inv_oc; iExists 0; iFrame "Hmod Hst Hk Hkst Hno Hpoff Hplen Hplits Hloff Hllen Hllits Hor Hpbp Hlbp Hscr Hoc HQ".
      iPureIntro; split; [lia | split; [lia | intros idx Hbad; lia]]. }
    iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_oc (Z.to_nat io.(io_num_orig_clauses)) with "Hinv_oc"); last first.
    - (* Step S n_oc: *)
      intros n_oc; unfold Inv_oc.
      iIntros "(%oc & (%Hoc_b & %Hrem_oc & %Hoc_pref) & #Hmod & Hst & Hk & Hkst & Hno & Hpoff & Hplen & Hplits & Hloff & Hllen & Hllits & Hor & Hpbp & Hlbp & Hscr & Hoc & HQ)".
      assert (Hoc_lt : oc < io.(io_num_orig_clauses)) by lia.
      assert (Hoc_ib : int_bound oc) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
      assert (Hoc1_ib : int_bound (oc + 1)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
      iApply (wp_cmp_local_field inc_tu _ Blt "oc"%pstring inc_cls "num_orig_clauses"%pstring
                oc_p this 1 qio qs oc io.(io_num_orig_clauses) true
                with "[$Hoc $Hno $Hst Hk Hkst Hpoff Hplen Hplits Hloff Hllen Hllits Hor Hpbp Hlbp Hscr HQ]");
        [reflexivity | reflexivity | exact Hoc_ib | exact Hno_ib | solve_cmp |].
      iIntros (ft_oc Hft_oc) "(Hoc & Hno & Hst)".
      iExists true; iSplitR; [iPureIntro; exact (conj eq_refl Hft_oc)|].
      destruct (iowf_clauses _ _ _ Horig oc (conj (proj1 Hoc_b) Hoc_lt))
        as [Hoff_ge [Hlen_b [Hoff_len Hcl_v]]].
      set (off := z_nth io.(l_orig_off) oc 0) in *.
      set (len := z_nth io.(l_orig_len) oc 0) in *.
      destruct (lookup_Forall_int_bound io.(l_orig_off) oc 0 ltac:(lia) (iowf_ib_off _ _ _ Horig))
        as [off_z [Hoff_lk [Hoff_eq Hoff_ib]]]; fold off in Hoff_eq; subst off_z.
      destruct (lookup_Forall_int_bound io.(l_orig_len) oc 0 ltac:(lia) (iowf_ib_len _ _ _ Horig))
        as [len_z [Hlen_lk [Hlen_eq Hlen_ib]]]; fold len in Hlen_eq; subst len_z.
      (* `int off = orig_off[oc]; int len = orig_len[oc]; bool sat = false; int j = 0;` *)
      iStep (wp_decl_int_arr_inc inc_tu _ "off"%pstring inc_cls "orig_off"%pstring "oc"%pstring false)
        with "Hpoff Hloff Hoc Hst";
        [discriminate | reflexivity | reflexivity | lia | exact Hoff_lk |].
      iIntros (off_p) "Hpoff Hloff Hoc Hst Hoff".
      iStep (wp_decl_int_arr_inc inc_tu _ "len"%pstring inc_cls "orig_len"%pstring "oc"%pstring false)
        with "Hplen Hllen Hoc Hst";
        [discriminate | reflexivity | reflexivity | lia | exact Hlen_lk |].
      iIntros (len_p) "Hplen Hllen Hoc Hst Hlen".
      iApply (wp_decl_bool_const inc_tu _ "sat"%pstring);
      iIntros (sat_p) "Hsat".
      iApply (wp_decl_int_const inc_tu _ "j"%pstring); [exact int_bound_0|].
      iIntros (j_p) "Hj".
      (* Inner loop `while (j < len)` via `wp_block_while_brk`: *)
      set (Inv_j := fun rem : nat =>
        (Exists (j : Z) (sat_cur : bool),
           [| 0 <= j <= len /\
              rem = Z.to_nat (len - j) /\
              (sat_cur = true <-> SatModel.sat_clause (phase_val sc.(l_bphs)) (z_slice io.(l_orig_lits) off j)) |] **
           denoteModule inc_tu **
           this |-> structR inc_cls qs$m **
           this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
           kp |-> structR kernel_cls qks$m **
           this ,, _field (Field inc_cls (field_name.Id "orig_lits"%pstring)) |-> primR (Tptr Tint) qio$m (Vptr io.(p_orig_lits)) **
           int_arrR qio io.(p_orig_lits) io.(l_orig_lits) **
           this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) qsc$m (Vptr sc.(p_bphs)) **
           int_arrR qsc sc.(p_bphs) sc.(l_bphs) **
           off_p |-> primR Tint 1$m (Vint off) **
           len_p |-> primR Tint 1$m (Vint len) **
           sat_p |-> primR Tbool 1$m (Vbool sat_cur) **
           j_p   |-> primR Tint 1$m (Vint j))%I).
      set (Post_j :=
        (Exists (sat_res : bool) (j_end : Z),
           [| sat_res = true <-> SatModel.sat_clause (phase_val sc.(l_bphs)) (orig_clause_at io oc) |] **
           this |-> structR inc_cls qs$m **
           this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
           kp |-> structR kernel_cls qks$m **
           this ,, _field (Field inc_cls (field_name.Id "orig_lits"%pstring)) |-> primR (Tptr Tint) qio$m (Vptr io.(p_orig_lits)) **
           int_arrR qio io.(p_orig_lits) io.(l_orig_lits) **
           this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) qsc$m (Vptr sc.(p_bphs)) **
           int_arrR qsc sc.(p_bphs) sc.(l_bphs) **
           off_p |-> primR Tint 1$m (Vint off) **
           len_p |-> primR Tint 1$m (Vint len) **
           sat_p |-> primR Tbool 1$m (Vbool sat_res) **
           j_p   |-> primR Tint 1$m (Vint j_end))%I).
      iApply (wp_block_while_brk _ _ _ _ _ Inv_j Post_j (Z.to_nat len)).
      + unfold Inv_j, Post_j.
        iIntros "(%j & %sat_cur & (%Hj_b & %Hrem_j & %Hsat_iff) & #Hmod & Hst & Hk & Hkst & Hplits & Hllits & Hpbp & Hlbp & Hoff & Hlen & Hsat & Hj)".
        assert (j = len) by lia; subst j.
        iApply (wp_cmp_locals inc_tu _ Blt "j"%pstring "len"%pstring j_p len_p 1 1 len len false
                  with "[$Hj $Hlen Hst Hk Hkst Hplits Hllits Hpbp Hlbp Hoff Hsat]");
          [reflexivity | reflexivity | exact Hlen_ib | exact Hlen_ib | solve_cmp |].
        iIntros (ft_j Hft_j) "[Hj Hlen]".
        iSplitR; [iPureIntro; exact (conj eq_refl Hft_j)|].
        iExists sat_cur, len; iFrame; iPureIntro; exact Hsat_iff.
      + intros nj; unfold Inv_j, Post_j.
        iIntros "(%j & %sat_cur & (%Hj_b & %Hrem_j & %Hsat_iff) & #Hmod & Hst & Hk & Hkst & Hplits & Hllits & Hpbp & Hlbp & Hoff & Hlen & Hsat & Hj)".
        assert (Hj_lt : j < len) by lia.
        assert (Hj_ib : int_bound j) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
        assert (Hj1_ib : int_bound (j + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
        assert (Hp_ib : int_bound (off + j)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
        iApply (wp_cmp_locals inc_tu _ Blt "j"%pstring "len"%pstring j_p len_p 1 1 j len true
                  with "[$Hj $Hlen Hst Hk Hkst Hplits Hllits Hpbp Hlbp Hoff Hsat]");
          [reflexivity | reflexivity | exact Hj_ib | exact Hlen_ib | solve_cmp |].
        iIntros (ft_j Hft_j) "[Hj Hlen]".
        iExists true; iSplitR; [iPureIntro; exact (conj eq_refl Hft_j)|].
        (* `int p = off + j; int lit = orig_lits[p]; int lv = k->abs_lit(lit); int ph = best_phase_buf[lv];` *)
        iStep (wp_decl_int_op_vars inc_tu _ "p"%pstring "off"%pstring "j"%pstring Badd)
          with "Hoff Hj";
          [discriminate | discriminate | reflexivity | reflexivity | exact Hoff_ib | exact Hj_ib | exact Hp_ib | reflexivity |].
        iIntros (p_p) "Hoff Hj Hp".
        destruct (lookup_lt_is_Some_2 io.(l_orig_lits) (Z.to_nat (off + j))) as [lit Hlit_lk]; [lia|].
        assert (Hlit_in : In lit (orig_clause_at io oc))
          by exact (lookup_in_z_slice io.(l_orig_lits) off len j lit Hoff_ge (conj (proj1 Hj_b) Hj_lt) Hlit_lk).
        pose proof Hcl_v as Hcl_fa; rewrite List.Forall_forall in Hcl_fa.
        pose proof (proj1 (Hcl_fa lit Hlit_in)) as Hvlit.
        pose proof (CdclModel.valid_lit_n_var _ _ Hvlit) as Hlv_bnd.
        change (SatModel.lit_var lit) with (Z.abs lit) in Hlv_bnd.
        assert (Hlit_ib : int_bound lit) by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
        assert (Hlit_abs : -2147483647 <= lit <= 2147483647) by (unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia).
        iStep (wp_decl_int_arr_inc inc_tu _ "lit"%pstring inc_cls "orig_lits"%pstring "p"%pstring false)
          with "Hplits Hllits Hp Hst";
          [discriminate | reflexivity | reflexivity | lia | exact Hlit_lk |].
        iIntros (lit_p) "Hplits Hllits Hp Hst Hlit".
        iStep wp_decl_k_abs_lit with "Hmod Hk Hst Hkst Hlit";
          [discriminate | reflexivity | reflexivity | exact Hlit_abs |].
        iIntros (lv_p) "Hk Hst Hkst Hlit Hlv".
        destruct (lookup_Forall_bphs sc.(l_bphs) (Z.abs lit) ltac:(lia) Hbphs_fa)
          as [ph [Hph_lk [Hph_eq [_ [Hph_ib _]]]]].
        iStep (wp_decl_int_arr_inc inc_tu _ "ph"%pstring inc_cls "best_phase_buf"%pstring "lv"%pstring false)
          with "Hpbp Hlbp Hlv Hst";
          [discriminate | reflexivity | reflexivity | lia | exact Hph_lk |].
        iIntros (ph_p) "Hpbp Hlbp Hlv Hst Hph".
        set (ev_o := SatModel.eval_lit (phase_val sc.(l_bphs)) lit).
        set (sat_nxt := orb sat_cur ev_o).
        iAssert (sat_p |-> primR Tbool 1$m (Vbool sat_nxt) -*
                 lit_p |-> primR Tint 1$m (Vint lit) -*
                 ph_p  |-> primR Tint 1$m (Vint ph) -*
                 wp_block inc_tu _
                   [Sif None None (Ecast Cl2r (Evar "sat"%pstring Tbool)) (Sseq [Sbreak]) Sskip;
                    Sexpr (Eassign (Evar "j"%pstring Tint)
                            (Ebinop Badd (Ecast Cl2r (Evar "j"%pstring Tint)) (Eint 1 Tint) Tint) Tint)]
                   (Kdel_int ph_p (Kdel_int lv_p (Kdel_int lit_p (Kdel_int p_p (Kloop_brk (Inv_j nj) Post_j))))))
          with "[Hst Hk Hkst Hplits Hllits Hpbp Hlbp Hoff Hlen Hj Hp Hlv]" as "Hjoin_j"; last first.
        * iApply (wp_block_if_seq_r inc_tu _ _ _ _ _ _ (bool_decide (lit > 0))
                    (lit_p |-> primR Tint 1$m (Vint lit))
                    with "[$Hlit Hph Hsat Hjoin_j]");
            [intros ?; apply (wp_cmp_local_const inc_tu _ Bgt "lit"%pstring lit_p 1 lit 0);
               [reflexivity | exact Hlit_ib | exact int_bound_0 | solve_cmp] |].
          iSplit.
          -- iIntros (Hpos_b) "Hlit"; apply bool_decide_eq_true in Hpos_b.
             assert (Hev_eq : ev_o = bool_decide (ph >= 0)).
             { unfold ev_o; rewrite eval_lit_phase_val_pos; [|lia]; rewrite -Hph_eq.
               destruct (Z.leb_spec 0 ph); [symmetry; apply bool_decide_eq_true_2; lia | symmetry; apply bool_decide_eq_false_2; lia]. }
             iApply (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (ph >= 0))
                       (ph_p |-> primR Tint 1$m (Vint ph))
                       with "[$Hph Hlit Hsat Hjoin_j]");
               [intros ?; apply (wp_cmp_local_const inc_tu _ Bge "ph"%pstring ph_p 1 ph 0);
                  [reflexivity | exact Hph_ib | exact int_bound_0 | solve_cmp] |].
             iSplit.
             ++ iIntros (Hge_b) "Hph".
                iStep (wp_stmt_set_local_bool inc_tu _ "sat"%pstring) with "Hsat";
                  [exact cadical_inc_tu_cpp17 | reflexivity |].
                iIntros "Hsat". iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kseq_elim_normal.
                assert (Hsn : sat_nxt = true) by (unfold sat_nxt; rewrite Hev_eq Hge_b orb_true_r; reflexivity).
                iEval (rewrite -(f_equal Vbool Hsn)) in "Hsat".
                iApply ("Hjoin_j" with "Hsat Hlit Hph").
             ++ iIntros (Hge_b) "Hph".
                iApply wp_block_nil. iApply Kseq_elim_normal.
                assert (Hsn : sat_nxt = sat_cur) by (unfold sat_nxt; rewrite Hev_eq Hge_b orb_false_r; reflexivity).
                iEval (rewrite -(f_equal Vbool Hsn)) in "Hsat".
                iApply ("Hjoin_j" with "Hsat Hlit Hph").
          -- iIntros (Hpos_b) "Hlit"; apply bool_decide_eq_false in Hpos_b.
             assert (Hneg_o : lit < 0) by (destruct Hvlit; lia).
             assert (Hev_eq : ev_o = bool_decide (ph < 0)).
             { unfold ev_o; rewrite eval_lit_phase_val_neg; [|lia]; rewrite -Hph_eq.
               destruct (Z.ltb_spec ph 0); [symmetry; apply bool_decide_eq_true_2; lia | symmetry; apply bool_decide_eq_false_2; lia]. }
             iApply (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (ph < 0))
                       (ph_p |-> primR Tint 1$m (Vint ph))
                       with "[$Hph Hlit Hsat Hjoin_j]");
               [intros ?; apply (wp_cmp_local_const inc_tu _ Blt "ph"%pstring ph_p 1 ph 0);
                  [reflexivity | exact Hph_ib | exact int_bound_0 | solve_cmp] |].
             iSplit.
             ++ iIntros (Hlt_b) "Hph".
                iStep (wp_stmt_set_local_bool inc_tu _ "sat"%pstring) with "Hsat";
                  [exact cadical_inc_tu_cpp17 | reflexivity |].
                iIntros "Hsat". iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kseq_elim_normal.
                assert (Hsn : sat_nxt = true) by (unfold sat_nxt; rewrite Hev_eq Hlt_b orb_true_r; reflexivity).
                iEval (rewrite -(f_equal Vbool Hsn)) in "Hsat".
                iApply ("Hjoin_j" with "Hsat Hlit Hph").
             ++ iIntros (Hlt_b) "Hph".
                iApply wp_block_nil. iApply Kseq_elim_normal.
                assert (Hsn : sat_nxt = sat_cur) by (unfold sat_nxt; rewrite Hev_eq Hlt_b orb_false_r; reflexivity).
                iEval (rewrite -(f_equal Vbool Hsn)) in "Hsat".
                iApply ("Hjoin_j" with "Hsat Hlit Hph").
        * iIntros "Hsat Hlit Hph".
          iStep (wp_block_if_then_r inc_tu _ _ _ _ _ sat_nxt
                    (sat_p |-> primR Tbool 1$m (Vbool sat_nxt))) with "Hsat";
            [intros ?; apply wp_op_local_bool_only; reflexivity |].
          iSplit.
          -- iIntros (Hsat_true) "Hsat".
             iApply wp_block_break.
             cbn [Kseq Kseq_inner].
             iApply (Kdel_int_elim ph_p ph); [exact Logic.I | iFrame "Hph"].
             iApply (Kdel_int_elim lv_p (Z.abs lit)); [exact Logic.I | iFrame "Hlv"].
             iApply (Kdel_int_elim lit_p lit); [exact Logic.I | iFrame "Hlit"].
             iApply (Kdel_int_elim p_p (off + j)); [exact Logic.I | iFrame "Hp"].
             iApply Kloop_brk_break.
             unfold Post_j; iExists sat_nxt, j.
             iFrame "Hst Hk Hkst Hplits Hllits Hpbp Hlbp Hoff Hlen Hsat Hj".
             iPureIntro. split; [intros _ | intros _; exact Hsat_true].
             unfold sat_nxt in Hsat_true.
             apply orb_true_iff in Hsat_true as [Hprev | Hhit].
             ++ pose proof (proj1 Hsat_iff Hprev) as Hsat_pre.
                assert (Htake : take (Z.to_nat j) (orig_clause_at io oc) =
                                z_slice io.(l_orig_lits) off j).
                { unfold orig_clause_at, z_slice. fold off len.
                  rewrite take_take Nat.min_l; [reflexivity | lia]. }
                unfold SatModel.sat_clause in *.
                apply List.Exists_exists in Hsat_pre as [w [Hw Heval]].
                apply List.Exists_exists. exists w. split; [|exact Heval].
                rewrite -{1}(take_drop (Z.to_nat j) (orig_clause_at io oc)) Htake.
                apply in_or_app. left. exact Hw.
             ++ unfold SatModel.sat_clause. apply List.Exists_exists.
                exists lit. exact (conj Hlit_in Hhit).
          -- iIntros (_) "Hsat".
             iStep (wp_stmt_op_local_const inc_tu _ "j"%pstring Badd _ _ j_p j 1 (j + 1)) with "Hj";
               [exact cadical_inc_tu_cpp17 | reflexivity | exact Hj_ib | exact int_bound_1 | exact Hj1_ib | reflexivity |].
             iIntros "Hj". iApply wp_block_nil.
             iApply (Kdel_int_elim ph_p ph); [exact Logic.I | iFrame "Hph"].
             iApply (Kdel_int_elim lv_p (Z.abs lit)); [exact Logic.I | iFrame "Hlv"].
             iApply (Kdel_int_elim lit_p lit); [exact Logic.I | iFrame "Hlit"].
             iApply (Kdel_int_elim p_p (off + j)); [exact Logic.I | iFrame "Hp"].
             iApply Kloop_brk_normal. iNext.
             unfold Inv_j; iExists (j + 1), sat_nxt.
             iFrame "Hmod Hst Hk Hkst Hplits Hllits Hpbp Hlbp Hoff Hlen Hsat Hj".
             iPureIntro; split; [lia | split; [lia|]].
             rewrite (z_slice_snoc io.(l_orig_lits) off j lit Hoff_ge (proj1 Hj_b) Hlit_lk).
             rewrite sat_clause_snoc_iff; unfold sat_nxt, ev_o; rewrite orb_true_iff Hsat_iff; reflexivity.
      + iSplitR "Hno Hpoff Hplen Hloff Hllen Hor Hscr Hoc HQ".
        * unfold Inv_j; iExists 0, false; iFrame "Hmod Hst Hk Hkst Hplits Hllits Hpbp Hlbp Hoff Hlen Hsat Hj".
          iPureIntro; split; [lia | split; [lia|]].
          rewrite z_slice_0; unfold SatModel.sat_clause; rewrite List.Exists_exists; split; [discriminate | intros [? [[] _]]].
        * unfold Post_j; iIntros "(%sat_res & %j_end & %Hsat_res & Hst & Hk & Hkst & Hplits & Hllits & Hpbp & Hlbp & Hoff & Hlen & Hsat & Hj)".
          (* `if (!sat) { return false; } oc = oc + 1;` *)
          iApply (wp_block_if_then_r inc_tu _ _ _ _ _ (negb sat_res)
                    (sat_p |-> primR Tbool 1$m (Vbool sat_res))
                    with "[$Hsat Hst Hk Hkst Hno Hpoff Hplen Hplits Hloff Hllen Hllits Hor Hpbp Hlbp Hscr Hoc Hoff Hlen Hj HQ]");
            [intros ?; apply (wp_cmp_not_local_bool _ "sat"%pstring sat_p 1 sat_res); reflexivity |].
          iSplit.
          -- iIntros (_) "Hsat".
             iApply (wp_block_return_bool_r inc_tu _ _ _ _ false emp);
               [reflexivity | reflexivity | intros ?; apply wp_op_bool_ft | iSplitR; [done|]].
             iIntros (rp) "_ Hrp".
             iApply Kseq_elim_ret_val.
             iApply (Kdel_int_elim j_p j_end); [exact Logic.I | iFrame "Hj"].
             iApply (Kdel_bool_elim sat_p sat_res); [exact Logic.I | iFrame "Hsat"].
             iApply (Kdel_int_elim len_p len); [exact Logic.I | iFrame "Hlen"].
             iApply (Kdel_int_elim off_p off); [exact Logic.I | iFrame "Hoff"].
             iApply Kloop_elim_ret_val. iApply Kseq_elim_ret_val.
             iApply (Kdel_int_elim oc_p oc); [exact Logic.I | iFrame "Hoc"].
             iApply Kmeth_val_ret.
             iDestruct "Hor" as "(Hoccap & Hnol & Holcap & Hablen & Habtaut & Hsync & Hpab & Hlab)".
             iDestruct "Hscr" as "(Hrc & Hrng & Hnr & Hplm & Hpwk & Hpdm & Hpgt & Hpg1 & Hpg2 & Hpg3 & Hllm & Hlwk & Hldm & Hlgt & Hlg1 & Hlg2 & Hlg3)".
             iApply ("HQ" $! rp false with "[%] Hst Hk Hkst [$Hno $Hoccap $Hnol $Holcap $Hablen $Habtaut $Hsync $Hpoff $Hplen $Hplits $Hpab $Hloff $Hllen $Hllits $Hlab] [$Hrc $Hrng $Hnr $Hplm $Hpwk $Hpdm $Hpbp $Hpgt $Hpg1 $Hpg2 $Hpg3 $Hllm $Hlwk $Hldm $Hlbp $Hlgt $Hlg1 $Hlg2 $Hlg3] Hrp");
               intros Hbad; discriminate.
          -- iIntros (Hs_t) "Hsat".
             assert (Hs_true : sat_res = true) by (destruct sat_res; simpl in Hs_t; congruence).
             pose proof (proj1 Hsat_res Hs_true) as Hsat_oc.
             iStep (wp_stmt_op_local_const inc_tu _ "oc"%pstring Badd _ _ oc_p oc 1 (oc + 1)) with "Hoc";
               [exact cadical_inc_tu_cpp17 | reflexivity | exact Hoc_ib | exact int_bound_1 | exact Hoc1_ib | reflexivity |].
             iIntros "Hoc". iApply wp_block_nil.
             iApply (Kdel_int_elim j_p j_end); [exact Logic.I | iFrame "Hj"].
             iApply (Kdel_bool_elim sat_p sat_res); [exact Logic.I | iFrame "Hsat"].
             iApply (Kdel_int_elim len_p len); [exact Logic.I | iFrame "Hlen"].
             iApply (Kdel_int_elim off_p off); [exact Logic.I | iFrame "Hoff"].
             iApply Kloop_elim_normal. iNext.
             unfold Inv_oc; iExists (oc + 1); iFrame "Hmod Hst Hk Hkst Hno Hpoff Hplen Hplits Hloff Hllen Hllits Hor Hpbp Hlbp Hscr Hoc HQ".
             iPureIntro; split; [lia | split; [lia|]].
             intros idx Hidx.
             destruct (Z.eq_dec idx oc) as [-> | Hne];
               [exact Hsat_oc | exact (Hoc_pref idx ltac:(lia))].
    - (* Base 0 of `oc` loop (`oc = num_orig_clauses`) -> `return true;` *)
      unfold Inv_oc.
      iIntros "(%oc & (%Hoc_b & %Hrem_oc & %Hoc_all) & #Hmod & Hst & Hk & Hkst & Hno & Hpoff & Hplen & Hplits & Hloff & Hllen & Hllits & Hor & Hpbp & Hlbp & Hscr & Hoc & HQ)".
      assert (oc = io.(io_num_orig_clauses)) by lia; subst oc.
      iApply (wp_cmp_local_field inc_tu _ Blt "oc"%pstring inc_cls "num_orig_clauses"%pstring
                oc_p this 1 qio qs io.(io_num_orig_clauses) io.(io_num_orig_clauses) false
                with "[$Hoc $Hno $Hst Hk Hkst Hpoff Hplen Hplits Hloff Hllen Hllits Hor Hpbp Hlbp Hscr HQ]");
        [reflexivity | reflexivity | exact Hno_ib | exact Hno_ib | solve_cmp |].
      iIntros (ft_oc Hft_oc) "(Hoc & Hno & Hst)".
      iSplitR; [iPureIntro; exact (conj eq_refl Hft_oc)|].
      iApply (wp_block_return_bool_r inc_tu _ _ _ _ true emp);
        [reflexivity | reflexivity | intros ?; apply wp_op_bool_ft | iSplitR; [done|]].
      iIntros (rp) "_ Hrp".
      iApply (Kdel_int_elim oc_p io.(io_num_orig_clauses)); [exact Logic.I | iFrame "Hoc"].
      iApply Kmeth_val_ret.
      iDestruct "Hor" as "(Hoccap & Hnol & Holcap & Hablen & Habtaut & Hsync & Hpab & Hlab)".
      iDestruct "Hscr" as "(Hrc & Hrng & Hnr & Hplm & Hpwk & Hpdm & Hpgt & Hpg1 & Hpg2 & Hpg3 & Hllm & Hlwk & Hldm & Hlgt & Hlg1 & Hlg2 & Hlg3)".
      iApply ("HQ" $! rp true with "[%] Hst Hk Hkst [$Hno $Hoccap $Hnol $Holcap $Hablen $Habtaut $Hsync $Hpoff $Hplen $Hplits $Hpab $Hloff $Hllen $Hllits $Hlab] [$Hrc $Hrng $Hnr $Hplm $Hpwk $Hpdm $Hpbp $Hpgt $Hpg1 $Hpg2 $Hpg3 $Hllm $Hlwk $Hldm $Hlbp $Hlgt $Hlg1 $Hlg2 $Hlg3] Hrp").
      intros _. exact (orig_prefix_to_finalized_sat io (phase_val sc.(l_bphs)) (proj1 Hno_bnd) Hoc_all).
  Qed.

  (** Top-level `inc_idleR` specification of `IncrementalKernel::check_phases_orig_sat()`: *)
  Theorem wp_inc_check_phases_orig_sat
      (this : ptr) (q : Qp)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (Q : ptr -> epred) :
    inc_idleR this q F_Added C_pending CB_pending idt **
    (Forall (rp : ptr) (res : bool),
       [| res = true ->
          SatModel.sat_cnf (phase_val idt.(id_scratch).(l_bphs))
                           (F_finalized_of idt.(id_orig)) |] -*
       inc_idleR this q F_Added C_pending CB_pending idt -*
       rp |-> primR Tbool 1$m (Vbool res) -*
       Q rp)
    |-- wp_method inc_tu m_inc_check_orig_sat [this] Q.
  Proof.
    iIntros "([Hraw %Hinv] & HQ)".
    pose proof (iii_kernel _ _ _ _ Hinv) as Hkinv.
    pose proof (cwf_vars_bnd _ _ (kinv_core _ _ Hkinv)) as HN.
    iEval (unfold inc_rawR, incCtrlR, kernel_rawR) in "Hraw".
    iDestruct "Hraw" as "(Hst & (Hk & Hctrl_r) & Horig & Hprot & Hqry & Hsc & (Hkst & Hkd_r))".
    iApply (wp_inc_check_phases_orig_sat_raw
              this idt.(id_ctrl).(ic_kp) q q q q q
              idt.(id_kd).(kd_core).(kc_max_var)
              (uvar_fn_of idt.(id_kd).(kd_core).(kc_max_var) idt.(id_prot))
              idt.(id_orig) idt.(id_scratch) Q
              HN (iii_orig _ _ _ _ Hinv) (iii_scratch _ _ _ _ Hinv)
              with "[$Hst $Hk $Hkst $Horig $Hsc Hctrl_r Hprot Hqry Hkd_r HQ]").
    iIntros (rp res Hres) "Hst Hk Hkst Horig Hsc Hrp".
    iApply ("HQ" $! rp res with "[%] [$Hst $Hk $Hctrl_r $Horig $Hprot $Hqry $Hsc $Hkst $Hkd_r] Hrp");
      [exact Hres | iPureIntro; exact Hinv].
  Qed.

(* ========================================================================== *)
(** ** 4. `IncrementalKernel::commit_phases_as_model()`                       *)
(* ========================================================================== *)

  Theorem wp_inc_commit_phases_as_model
      (this : ptr)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (Q : ptr -> epred) :
    idt.(id_kd).(kd_core).(kc_unsat) = false ->
    idt.(id_kd).(kd_core).(kc_level) = 0 ->
    idt.(id_ctrl).(ic_assump_level) = 0 ->
    cand_phases_sat idt.(id_kd) idt.(id_query) idt.(id_scratch).(l_bphs) ->
    inc_activeR this 1 F_Added C_pending CB_pending idt **
    (Forall (rp : ptr) (idt' : IncData),
       let N := idt'.(id_kd).(kd_core).(kc_max_var) in
       let M_ext' := model_of_ext N idt'.(id_kd).(kd_ext) in
       [| idt'.(id_ctrl)    = idt.(id_ctrl) /\
          idt'.(id_orig)    = idt.(id_orig) /\
          idt'.(id_prot)    = idt.(id_prot) /\
          idt'.(id_query)   = idt.(id_query) /\
          idt'.(id_scratch) = idt.(id_scratch) /\
          idt'.(id_kd).(kd_heur) = idt.(id_kd).(kd_heur) /\
          N = idt.(id_kd).(kd_core).(kc_max_var) /\
          idt'.(id_ctrl).(ic_perm_unsat) = false /\
          idt'.(id_kd).(kd_core).(kc_unsat) = false /\
          idt'.(id_kd).(kd_core).(kc_level) = 0 /\
          idt'.(id_ctrl).(ic_assump_level) = 0 /\
          inc_solve_post_state F_Added
            (assump_list_of idt'.(id_query))
            (opt_constraint_of idt'.(id_query))
            10 M_ext'
            (failed_fn_of N idt'.(id_query))
            idt'.(id_query).(iq_failed_con) /\
          (forall v : Z, 1 <= v <= N ->
             z_nth idt'.(id_kd).(kd_ext).(l_mvals) v 1 = 1 \/
             z_nth idt'.(id_kd).(kd_ext).(l_mvals) v 1 = -1) |] -*
       inc_activeR this 1 F_Added C_pending CB_pending idt' -*
       rp |-> primR Tvoid 1$m Vvoid -*
       Q rp)
    |-- wp_method inc_tu m_inc_commit_phases [this] Q.
  Proof.
    intros Hku0 Hlvl0 Hal0 Hcand.
    unfold m_inc_commit_phases.
    apply wp_method_block0; [reflexivity|].
    iIntros "(#Hmod & [Hraw %Hact] & HQ)".
    set (c0  := idt.(id_kd).(kd_core)).
    set (e0  := idt.(id_kd).(kd_ext)).
    set (sc  := idt.(id_scratch)).
    set (nc  := idt.(id_kd).(kd_db).(kdb_num_clauses)).
    set (N   := c0.(kc_max_var)).
    fold c0 in Hku0, Hlvl0.
    pose proof (iai_kernel _ _ _ _ Hact) as Hkinv0.
    pose proof (kinv_core _ _ Hkinv0) as Hcwf0; fold nc c0 in Hcwf0.
    pose proof (kinv_ext _ _ Hkinv0)  as Hewf0; fold c0 N e0 in Hewf0.
    pose proof (iai_scratch _ _ _ _ Hact) as Hscwf; fold c0 N sc in Hscwf.
    pose proof (cwf_vars_bnd _ _ Hcwf0) as HN; fold N in HN.
    pose proof (cwf_tsz_bnd  _ _ Hcwf0) as Htsz0_bnd; fold N in Htsz0_bnd.
    pose proof (iswf_len_bphs _ _ Hscwf) as Hbphs_len.
    pose proof (iswf_ib_bphs  _ _ Hscwf) as Hbphs_fa.
    assert (HN_ib   : int_bound N) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    assert (Htsz_ib : int_bound c0.(kc_trail_sz)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    iEval (unfold inc_rawR, incCtrlR, kernel_rawR) in "Hraw".
    iDestruct "Hraw" as "(Hst & (Hk & Hctrl_r) & Horig & Hprot & Hqry & Hsc & (Hkst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext))".
    iEval (unfold incScratchR) in "Hsc".
    iDestruct "Hsc" as "(Hrc & Hrng & Hnr & Hplm & Hpwk & Hpdm & Hpbp & Hpgt & Hpg1 & Hpg2 & Hpg3 & Hllm & Hlwk & Hldm & Hlbp & Hlgt & Hlg1 & Hlg2 & Hlg3)".
    set (ScRest :=
      (this ,, _field (Field inc_cls (field_name.Id "rephase_count"%pstring)) |-> primR Tint 1$m (Vint sc.(is_rephase_count)) **
       this ,, _field (Field inc_cls (field_name.Id "walk_rng"%pstring)) |-> primR Tint 1$m (Vint sc.(is_walk_rng)) **
       this ,, _field (Field inc_cls (field_name.Id "next_rephase"%pstring)) |-> primR Tint 1$m (Vint sc.(is_next_rephase)) **
       this ,, _field (Field inc_cls (field_name.Id "lit_mark_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc.(p_lmark)) **
       this ,, _field (Field inc_cls (field_name.Id "work_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc.(p_work)) **
       this ,, _field (Field inc_cls (field_name.Id "dom_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc.(p_dom)) **
       this ,, _field (Field inc_cls (field_name.Id "gate_type_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc.(p_gt)) **
       this ,, _field (Field inc_cls (field_name.Id "gate_in1_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc.(p_g1)) **
       this ,, _field (Field inc_cls (field_name.Id "gate_in2_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc.(p_g2)) **
       this ,, _field (Field inc_cls (field_name.Id "gate_in3_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc.(p_g3)) **
       int_arrR 1 sc.(p_lmark) sc.(l_lmark) **
       int_arrR 1 sc.(p_work) sc.(l_work) **
       int_arrR 1 sc.(p_dom) sc.(l_dom) **
       int_arrR 1 sc.(p_gt) sc.(l_gt) **
       int_arrR 1 sc.(p_g1) sc.(l_g1) **
       int_arrR 1 sc.(p_g2) sc.(l_g2) **
       int_arrR 1 sc.(p_g3) sc.(l_g3))%I).
    iAssert ScRest with "[Hrc Hrng Hnr Hplm Hpwk Hpdm Hpgt Hpg1 Hpg2 Hpg3 Hllm Hlwk Hldm Hlgt Hlg1 Hlg2 Hlg3]" as "Hscr"; [unfold ScRest; iFrame|].
    (* `int mv = k->max_var; int base_tsz = k->trail_sz; int idx1 = 1; bool pushed_lvl = false; int v = 1;` *)
    iEval (unfold coreR) in "Hcore".
    iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
    iStep wp_decl_k_field_int with "Hk Hst Hkst Hm"; [reflexivity|].
    iIntros (mv_p) "Hk Hst Hkst Hm Hmv".
    iStep wp_decl_k_field_int with "Hk Hst Hkst Hts"; [reflexivity|].
    iIntros (btsz_p) "Hk Hst Hkst Hts Hbtsz".
    iAssert (coreR idt.(id_ctrl).(ic_kp) 1 c0)
      with "[Hm Hu Hl Hts Hp He Hpv Hpl Hpt Hpr Hpp Hpe Hptr Hpc Hvals Hvlevel Hvtrail Hvreason Hvphase Hvelim Htrail Hctrl]"
      as "Hcore"; [unfold coreR; iFrame|].
    iApply (wp_decl_int_const inc_tu _ "idx1"%pstring); [exact int_bound_1|].
    iIntros (idx1_p) "Hidx1".
    iApply (wp_decl_bool_const inc_tu _ "pushed_lvl"%pstring);
    iIntros (plvl_p) "Hplvl".
    iApply (wp_decl_int_const inc_tu _ "v"%pstring); [exact int_bound_1|].
    iIntros (v_p) "Hv".
    (* Loop `while (v <= mv)` via `wp_block_while_brk`: *)
    set (Inv_v := fun rem : nat =>
      (Exists (v : Z) (pushed : bool) (c_cur : CoreData),
         [| 1 <= v <= N + 1 /\
            rem = Z.to_nat (N + 1 - v) /\
            CoreWF nc c_cur /\
            c_cur.(kc_max_var) = N /\
            c_cur.(kc_unsat) = false /\
            c_cur.(kc_level) = (if pushed then 1 else 0) /\
            (pushed = false -> c_cur = c0) /\
            c_cur.(kc_eliminated_vars) = c0.(kc_eliminated_vars) /\
            (forall u : Z, elim_of_core c_cur u = elim_of_core c0 u) /\
            level0_trail_lits c_cur = level0_trail_lits c0 /\
            (forall u : Z, 1 <= u < v -> elim_of_core c0 u = false ->
               InprocessingModel.init_model_of_assign (assign_of_core c_cur) u =
               phase_val sc.(l_bphs) u) /\
            (forall u : Z, v <= u <= N ->
               assign_of_core c_cur u = assign_of_core c0 u) |] **
         denoteModule inc_tu **
         this |-> structR inc_cls 1$m **
         this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
         idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
         coreR idt.(id_ctrl).(ic_kp) 1 c_cur **
         this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc.(p_bphs)) **
         int_arrR 1 sc.(p_bphs) sc.(l_bphs) **
         mv_p   |-> primR Tint 1$m (Vint N) **
         btsz_p |-> primR Tint 1$m (Vint c0.(kc_trail_sz)) **
         idx1_p |-> primR Tint 1$m (Vint 1) **
         plvl_p |-> primR Tbool 1$m (Vbool pushed) **
         v_p    |-> primR Tint 1$m (Vint v))%I).
    set (Post_v :=
      (Exists (pushed : bool) (c_assigned : CoreData),
         [| CoreWF nc c_assigned /\
            c_assigned.(kc_max_var) = N /\
            c_assigned.(kc_unsat) = false /\
            c_assigned.(kc_level) = (if pushed then 1 else 0) /\
            (pushed = false -> c_assigned = c0) /\
            c_assigned.(kc_eliminated_vars) = c0.(kc_eliminated_vars) /\
            (forall u : Z, elim_of_core c_assigned u = elim_of_core c0 u) /\
            level0_trail_lits c_assigned = level0_trail_lits c0 /\
            (forall u : Z, 1 <= u <= N -> elim_of_core c0 u = false ->
               InprocessingModel.init_model_of_assign (assign_of_core c_assigned) u =
               phase_val sc.(l_bphs) u) |] **
         this |-> structR inc_cls 1$m **
         this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
         idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
         coreR idt.(id_ctrl).(ic_kp) 1 c_assigned **
         this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc.(p_bphs)) **
         int_arrR 1 sc.(p_bphs) sc.(l_bphs) **
         mv_p   |-> primR Tint 1$m (Vint N) **
         btsz_p |-> primR Tint 1$m (Vint c0.(kc_trail_sz)) **
         idx1_p |-> primR Tint 1$m (Vint 1) **
         plvl_p |-> primR Tbool 1$m (Vbool pushed) **
         v_p    |-> primR Tint 1$m (Vint (N + 1)))%I).
    iApply (wp_block_while_brk _ _ _ _ _ Inv_v Post_v (Z.to_nat N)).
    - (* Fuel 0: *)
      unfold Inv_v, Post_v.
      iIntros "(%v & %pushed & %c_cur & (%Hv_b & %Hrem0 & %Hcwf & %Hmv_c & %Hku_c & %Hlvl_c & %Hpf_eq & %Hev_c & %Hel_c & %Hl0_c & %Hag_lt & _) & #Hmod & Hst & Hk & Hkst & Hcore & Hpbp & Hlbp & Hmv & Hbtsz & Hidx1 & Hplvl & Hv)".
      assert (v = N + 1) by lia; subst v.
      assert (HN1_ib : int_bound (N + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      iApply (wp_cmp_locals inc_tu _ Ble "v"%pstring "mv"%pstring v_p mv_p 1 1 (N + 1) N false
                with "[$Hv $Hmv Hst Hk Hkst Hcore Hpbp Hlbp Hbtsz Hidx1 Hplvl]");
        [reflexivity | reflexivity | exact HN1_ib | exact HN_ib | solve_cmp |].
      iIntros (ft_v Hft_v) "[Hv Hmv]".
      iSplitR; [iPureIntro; exact (conj eq_refl Hft_v)|].
      iExists pushed, c_cur; iFrame.
      iPureIntro; refine (conj Hcwf (conj Hmv_c (conj Hku_c (conj Hlvl_c (conj Hpf_eq (conj Hev_c (conj Hel_c (conj Hl0_c _)))))))).
      intros u Hu; exact (Hag_lt u ltac:(lia)).
    - (* Fuel S nv: *)
      intros nv; unfold Inv_v, Post_v.
      iIntros "(%v & %pushed & %c_cur & (%Hv_b & %HremS & %Hcwf & %Hmv_c & %Hku_c & %Hlvl_c & %Hpf_eq & %Hev_c & %Hel_c & %Hl0_c & %Hag_lt & %Hag_ge) & #Hmod & Hst & Hk & Hkst & Hcore & Hpbp & Hlbp & Hmv & Hbtsz & Hidx1 & Hplvl & Hv)".
      assert (Hv_le : v <= N) by lia.
      assert (Hv_ib : int_bound v) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      assert (Hv1_ib : int_bound (v + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      assert (Hnv_ib : int_bound (-v)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      assert (Hvlit : CdclModel.valid_lit_n c_cur.(kc_max_var) v) by (unfold CdclModel.valid_lit_n; rewrite Hmv_c; lia).
      iApply (wp_cmp_locals inc_tu _ Ble "v"%pstring "mv"%pstring v_p mv_p 1 1 v N true
                with "[$Hv $Hmv Hst Hk Hkst Hcore Hpbp Hlbp Hbtsz Hidx1 Hplvl]");
        [reflexivity | reflexivity | exact Hv_ib | exact HN_ib | solve_cmp |].
      iIntros (ft_v Hft_v) "[Hv Hmv]".
      iExists true; iSplitR; [iPureIntro; exact (conj eq_refl Hft_v)|].
      (* `int el = k->var_elim_buf[v]; int vv = k->val(v);` *)
      pose proof (cwf_len_velim _ _ Hcwf) as Hlve_len.
      destruct (lookup_Forall_01 c_cur.(l_velim) v 0 ltac:(lia) (cwf_ib_velim _ _ Hcwf))
        as [el_z [Hel_lk [Hel_eq [_ Hel_ib]]]].
      iEval (unfold coreR) in "Hcore".
      iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
      iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpe Hvelim Hv";
        [discriminate | reflexivity | reflexivity | lia | exact Hel_lk |].
      iIntros (el_p) "Hk Hst Hkst Hpe Hvelim Hv Hel".
      iAssert (coreR idt.(id_ctrl).(ic_kp) 1 c_cur)
        with "[Hm Hu Hl Hts Hp He Hpv Hpl Hpt Hpr Hpp Hpe Hptr Hpc Hvals Hvlevel Hvtrail Hvreason Hvphase Hvelim Htrail Hctrl]"
        as "Hcore"; [unfold coreR; iFrame|].
      destruct (cwf_vals_sym _ _ Hcwf v Hvlit) as [Hvv_tri _].
      assert (Hvv_ib : int_bound (assign_of_core c_cur v)) by (unfold int_bound; lia).
      iStep sl_wp_decl_k_val with "Hmod Hk Hst Hkst Hcore Hv";
        [discriminate | reflexivity | reflexivity | exact Hcwf | exact Hvlit |].
      iIntros (vv_p) "Hk Hst Hkst Hcore Hv Hvv".
      (* Continuation advancing `v = v + 1`: *)
      iAssert (Forall (pushed' : bool) (c_nxt : CoreData),
                 [| CoreWF nc c_nxt /\
                    c_nxt.(kc_max_var) = N /\
                    c_nxt.(kc_unsat) = false /\
                    c_nxt.(kc_level) = (if pushed' then 1 else 0) /\
                    (pushed' = false -> c_nxt = c0) /\
                    c_nxt.(kc_eliminated_vars) = c0.(kc_eliminated_vars) /\
                    (forall u : Z, elim_of_core c_nxt u = elim_of_core c0 u) /\
                    level0_trail_lits c_nxt = level0_trail_lits c0 /\
                    (forall u : Z, 1 <= u < v + 1 -> elim_of_core c0 u = false ->
                       InprocessingModel.init_model_of_assign (assign_of_core c_nxt) u =
                       phase_val sc.(l_bphs) u) /\
                    (forall u : Z, v + 1 <= u <= N ->
                       assign_of_core c_nxt u = assign_of_core c0 u) |] -*
                 this |-> structR inc_cls 1$m -*
                 this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) -*
                 idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m -*
                 coreR idt.(id_ctrl).(ic_kp) 1 c_nxt -*
                 this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc.(p_bphs)) -*
                 int_arrR 1 sc.(p_bphs) sc.(l_bphs) -*
                 btsz_p |-> primR Tint 1$m (Vint c0.(kc_trail_sz)) -*
                 idx1_p |-> primR Tint 1$m (Vint 1) -*
                 plvl_p |-> primR Tbool 1$m (Vbool pushed') -*
                 v_p    |-> primR Tint 1$m (Vint v) -*
                 el_p   |-> primR Tint 1$m (Vint el_z) -*
                 vv_p   |-> primR Tint 1$m (Vint (assign_of_core c_cur v)) -*
                 wp_block inc_tu _
                   [Sexpr (Eassign (Evar "v"%pstring Tint)
                            (Ebinop Badd (Ecast Cl2r (Evar "v"%pstring Tint)) (Eint 1 Tint) Tint) Tint)]
                   (Kdel_int vv_p (Kdel_int el_p (Kloop_brk (Inv_v nv) Post_v))))
        with "[Hmv]" as "Hjoin_v"; last first.
      + (* `if (el == 0) { if (vv == 0) { ... } }` *)
        iApply (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (el_z = 0))
                  (el_p |-> primR Tint 1$m (Vint el_z))
                  with "[$Hel Hst Hk Hkst Hcore Hpbp Hlbp Hbtsz Hidx1 Hplvl Hv Hvv Hjoin_v]");
          [intros ?; apply (wp_cmp_local_const inc_tu _ Beq "el"%pstring el_p 1 el_z 0);
             [reflexivity | exact Hel_ib | exact int_bound_0 | solve_cmp] |].
        iSplit.
        * iIntros (Hel0_b) "Hel"; apply bool_decide_eq_true in Hel0_b.
          assert (Hel0_c : elim_of_core c_cur v = false).
          { unfold elim_of_core; rewrite Hmv_c.
            replace ((1 <=? v) && (v <=? N)) with true by lia.
            rewrite -Hel_eq Hel0_b; reflexivity. }
          assert (Hel0_0 : elim_of_core c0 v = false) by (rewrite -(Hel_c v); exact Hel0_c).
          iApply (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (assign_of_core c_cur v = 0))
                    (vv_p |-> primR Tint 1$m (Vint (assign_of_core c_cur v)))
                    with "[$Hvv Hst Hk Hkst Hcore Hpbp Hlbp Hbtsz Hidx1 Hplvl Hv Hel Hjoin_v]");
            [intros ?; apply (wp_cmp_local_const inc_tu _ Beq "vv"%pstring vv_p 1 _ 0);
               [reflexivity | exact Hvv_ib | exact int_bound_0 | solve_cmp] |].
          iSplit.
          -- (* Unassigned active variable `v`: push level 1 if needed, then `assign_lit(lit, -1)`! *)
             iIntros (Hvv0_b) "Hvv"; apply bool_decide_eq_true in Hvv0_b.
             set (c_pre := if pushed then c_cur else core_bump_level c0).
             match goal with
             | |- environments.envs_entails _ (wp_block inc_tu ?r (_ :: ?s) ?k) =>
                 set (rho_ap := r); set (ss_ap := s); set (K_ap := k)
             end.
             iAssert (this |-> structR inc_cls 1$m -*
                      this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) -*
                      idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m -*
                      coreR idt.(id_ctrl).(ic_kp) 1 c_pre -*
                      btsz_p |-> primR Tint 1$m (Vint c0.(kc_trail_sz)) -*
                      idx1_p |-> primR Tint 1$m (Vint 1) -*
                      plvl_p |-> primR Tbool 1$m (Vbool true) -*
                      wp_block inc_tu rho_ap ss_ap K_ap)
               with "[Hpbp Hlbp Hv Hel Hvv Hjoin_v]" as "Hafter_push"; last first.
             ++ (* `if (!pushed_lvl) { k->level = 1; k->control_buf[idx1] = base_tsz; pushed_lvl = true; }` *)
                iApply (wp_block_if_then_r inc_tu _ _ _ _ _ (negb pushed)
                          (plvl_p |-> primR Tbool 1$m (Vbool pushed))
                          with "[$Hplvl Hst Hk Hkst Hcore Hbtsz Hidx1 Hafter_push]");
                  [intros ?; apply (wp_cmp_not_local_bool _ "pushed_lvl"%pstring plvl_p 1 pushed); reflexivity |].
                iSplit.
                ** iIntros (Hnp_t) "Hplvl".
                   assert (Hp_f : pushed = false) by (destruct pushed; simpl in Hnp_t; congruence).
                   pose proof (Hpf_eq Hp_f) as Hc_eq0.
                   assert (Hc_pre_eq : c_pre = core_bump_level c0) by (unfold c_pre; rewrite Hp_f; reflexivity).
                   iAssert (coreR idt.(id_ctrl).(ic_kp) 1 c0) with "[Hcore]" as "Hcore";
                     [rewrite -Hc_eq0; iExact "Hcore"|].
                   iEval (unfold coreR) in "Hcore".
                   iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
                   (* `k->level = 1;` *)
                   iStep sl_wp_stmt_set_k_field_int_const with "Hk Hst Hkst Hl";
                     [reflexivity | exact int_bound_1 |].
                   iIntros "Hk Hst Hkst Hl".
                   (* `k->control_buf[idx1] = base_tsz;` *)
                   pose proof (cwf_len_control _ _ Hcwf0) as Hlctrl_len.
                   destruct (lookup_lt_is_Some_2 c0.(l_control) (Z.to_nat 1)) as [old_c1 Hold_c1]; [lia|].
                   iStep sl_wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hpc Hctrl Hidx1 Hbtsz";
                     [reflexivity | reflexivity | reflexivity | lia | exact Hold_c1 |].
                   iIntros "Hk Hst Hkst Hpc Hctrl Hidx1 Hbtsz".
                   (* `pushed_lvl = true;` *)
                   iStep (wp_stmt_set_local_bool inc_tu _ "pushed_lvl"%pstring) with "Hplvl";
                     [exact cadical_inc_tu_cpp17 | reflexivity |].
                   iIntros "Hplvl".
                   iApply wp_block_nil. iApply Kseq_elim_normal.
                   assert (Hlvl0_1 : c0.(kc_level) + 1 = 1) by lia.
                   iAssert (coreR idt.(id_ctrl).(ic_kp) 1 c_pre)
                     with "[Hm Hu Hl Hts Hp He Hpv Hpl Hpt Hpr Hpp Hpe Hptr Hpc Hvals Hvlevel Hvtrail Hvreason Hvphase Hvelim Htrail Hctrl]"
                     as "Hcore_b".
                   { rewrite Hc_pre_eq; unfold coreR, core_bump_level; simpl. rewrite Hlvl0_1. iFrame. }
                   iApply ("Hafter_push" with "Hst Hk Hkst Hcore_b Hbtsz Hidx1 Hplvl").
                ** iIntros (Hnp_f) "Hplvl".
                   assert (Hp_t : pushed = true) by (destruct pushed; simpl in Hnp_f; congruence).
                   assert (Hc_pre_eq : c_pre = c_cur) by (unfold c_pre; rewrite Hp_t; reflexivity).
                   iAssert (coreR idt.(id_ctrl).(ic_kp) 1 c_pre) with "[Hcore]" as "Hcore_b";
                     [rewrite Hc_pre_eq; iExact "Hcore"|].
                   iAssert (plvl_p |-> primR Tbool 1$m (Vbool true)) with "[Hplvl]" as "Hplvl";
                     [rewrite -(f_equal Vbool Hp_t); iExact "Hplvl"|].
                   iApply ("Hafter_push" with "Hst Hk Hkst Hcore_b Hbtsz Hidx1 Hplvl").
             ++ iIntros "Hst Hk Hkst Hcore_pre Hbtsz Hidx1 Hplvl".
                (* `int ph = best_phase_buf[v]; int lit = -v; if (ph >= 0) { lit = v; } k->assign_lit(lit, -1);` *)
                destruct (lookup_Forall_bphs sc.(l_bphs) v ltac:(lia) Hbphs_fa)
                  as [ph [Hph_lk [Hph_eq [_ [Hph_ib _]]]]].
                iStep (wp_decl_int_arr_inc inc_tu _ "ph"%pstring inc_cls "best_phase_buf"%pstring "v"%pstring false)
                  with "Hpbp Hlbp Hv Hst";
                  [discriminate | reflexivity | reflexivity | lia | exact Hph_lk |].
                iIntros (ph_p) "Hpbp Hlbp Hv Hst Hph".
                iStep wp_decl_int_neg_var with "Hv";
                  [discriminate | reflexivity | exact Hv_ib | exact Hnv_ib |].
                iIntros (lit_p) "Hv Hlit".
                set (lit_val := if 0 <=? ph then v else -v).
                iAssert (lit_p |-> primR Tint 1$m (Vint lit_val) -*
                         ph_p  |-> primR Tint 1$m (Vint ph) -*
                         v_p   |-> primR Tint 1$m (Vint v) -*
                         wp_block inc_tu _
                           [Sexpr (Emember_call true
                              (inl (fn_assign_lit, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint; Tint])))
                              k_expr [Ecast Cl2r (Evar "lit"%pstring Tint); Eunop Uminus (Eint 1 Tint) Tint])]
                           _)
                  with "[Hst Hk Hkst Hcore_pre Hpbp Hlbp Hbtsz Hidx1 Hplvl Hel Hvv Hjoin_v]" as "Hdo_assign"; last first.
                ** iApply (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (ph >= 0))
                             (ph_p |-> primR Tint 1$m (Vint ph))
                             with "[$Hph Hv Hlit Hdo_assign]");
                     [intros ?; apply (wp_cmp_local_const inc_tu _ Bge "ph"%pstring ph_p 1 ph 0);
                        [reflexivity | exact Hph_ib | exact int_bound_0 | solve_cmp] |].
                   iSplit.
                   --- iIntros (Hge_b) "Hph"; apply bool_decide_eq_true in Hge_b.
                       iStep (wp_stmt_set_local_var inc_tu _ "lit"%pstring "v"%pstring) with "Hlit Hv";
                         [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity |].
                       iIntros "Hlit Hv". iApply wp_block_nil. iApply Kseq_elim_normal.
                       assert (Hlv_eq : lit_val = v) by (unfold lit_val; replace (0 <=? ph) with true by lia; reflexivity).
                       iEval (rewrite -(f_equal Vint Hlv_eq)) in "Hlit".
                       iApply ("Hdo_assign" with "Hlit Hph Hv").
                   --- iIntros (Hge_b) "Hph"; apply bool_decide_eq_false in Hge_b.
                       assert (Hlv_eq : lit_val = -v) by (unfold lit_val; replace (0 <=? ph) with false by lia; reflexivity).
                       iEval (rewrite -(f_equal Vint Hlv_eq)) in "Hlit".
                       iApply ("Hdo_assign" with "Hlit Hph Hv").
                ** iIntros "Hlit Hph Hv".
                   assert (Hvlit_val : CdclModel.valid_lit_n c_pre.(kc_max_var) lit_val).
                   { unfold CdclModel.valid_lit_n, lit_val, c_pre.
                     destruct pushed; simpl; rewrite ?Hmv_c; destruct (0 <=? ph); lia. }
                   assert (Hlv_lit_val : SatModel.lit_var lit_val = v)
                     by (unfold SatModel.lit_var, lit_val; destruct (0 <=? ph); lia).
                   assert (Ha0_lit : assign_of_core c_cur lit_val = 0).
                   { unfold lit_val; destruct (0 <=? ph); [exact Hvv0_b|].
                     destruct (cwf_vals_sym _ _ Hcwf v Hvlit) as [_ Hsym_v]; rewrite Hvv0_b in Hsym_v; lia. }
                   assert (Hcwf_val : CdclModel.valid_lit_n c_cur.(kc_max_var) lit_val)
                     by (unfold CdclModel.valid_lit_n, lit_val; rewrite Hmv_c; destruct (0 <=? ph); lia).
                   pose proof (cwf_unassigned_room _ _ _ Hcwf Hcwf_val ltac:(rewrite Hlv_lit_val; exact Hel0_c) Ha0_lit) as Hroom.
                   assert (Hpre_props :
                     0 <= c_pre.(kc_max_var) <= MAX_KERNEL_VARS /\
                     0 <= c_pre.(kc_level) <= c_pre.(kc_max_var) /\
                     0 <= c_pre.(kc_trail_sz) < c_pre.(kc_max_var) /\
                     Z.of_nat (length c_pre.(l_vals))    = 2 * c_pre.(kc_max_var) + 2 /\
                     Z.of_nat (length c_pre.(l_vlevel))  = c_pre.(kc_max_var) + 1 /\
                     Z.of_nat (length c_pre.(l_vtrail))  = c_pre.(kc_max_var) + 1 /\
                     Z.of_nat (length c_pre.(l_vreason)) = c_pre.(kc_max_var) + 1 /\
                     Z.of_nat (length c_pre.(l_vphase))  = c_pre.(kc_max_var) + 1 /\
                     Z.of_nat (length c_pre.(l_trail))   = c_pre.(kc_max_var) + 1).
                   { unfold c_pre; destruct pushed; simpl;
                       [refine (conj _ (conj (cwf_lvl_bnd _ _ Hcwf) (conj _
                          (conj (cwf_len_vals _ _ Hcwf) (conj (cwf_len_vlevel _ _ Hcwf)
                          (conj (cwf_len_vtrail _ _ Hcwf) (conj (cwf_len_vreason _ _ Hcwf)
                          (conj (cwf_len_vphase _ _ Hcwf) (cwf_len_trail _ _ Hcwf))))))))) ;
                          pose proof (cwf_tsz_bnd _ _ Hcwf); pose proof (cwf_elim_bnd _ _ Hcwf); rewrite ?Hmv_c; lia
                       | pose proof (Hpf_eq eq_refl) as Hc_eq; subst c_cur;
                         refine (conj HN (conj _ (conj _
                           (conj (cwf_len_vals _ _ Hcwf0) (conj (cwf_len_vlevel _ _ Hcwf0)
                           (conj (cwf_len_vtrail _ _ Hcwf0) (conj (cwf_len_vreason _ _ Hcwf0)
                           (conj (cwf_len_vphase _ _ Hcwf0) (cwf_len_trail _ _ Hcwf0))))))))) ;
                         pose proof (cwf_tsz_bnd _ _ Hcwf0); pose proof (cwf_elim_bnd _ _ Hcwf0); lia]. }
                   destruct Hpre_props as (Hp_N & Hp_lvl & Hp_tsz & Hp_lv & Hp_lvl_l & Hp_vt & Hp_vr & Hp_vp & Hp_tr).
                   iStep wp_stmt_k_assign_lit_neg1_raw with "Hmod Hk Hst Hkst Hcore_pre Hlit";
                     [reflexivity | reflexivity |
                      exact Hp_N | exact Hp_lvl | exact Hp_tsz | exact Hp_lv | exact Hp_lvl_l |
                      exact Hp_vt | exact Hp_vr | exact Hp_vp | exact Hp_tr | exact Hvlit_val |].
                   iIntros "Hk Hst Hkst Hcore_nxt Hlit".
                   iApply wp_block_nil.
                   iApply (Kdel_int_elim lit_p lit_val); [exact Logic.I | iFrame "Hlit"].
                   iApply (Kdel_int_elim ph_p ph); [exact Logic.I | iFrame "Hph"].
                   iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kseq_elim_normal.
                   iApply ("Hjoin_v" $! true (core_assign_lit c_pre lit_val (-1))
                             with "[%] Hst Hk Hkst Hcore_nxt Hpbp Hlbp Hbtsz Hidx1 Hplvl Hv Hel Hvv").
                   (* Pure invariant preservation for `core_assign_lit c_pre lit_val (-1)`: *)
                   assert (Hcwf_nxt : CoreWF nc (core_assign_lit c_pre lit_val (-1))).
                   { unfold c_pre; destruct pushed.
                     - apply core_assign_lit_wf;
                         [exact Hcwf | exact Hcwf_val | rewrite Hlv_lit_val; exact Hel0_c | exact Ha0_lit | left; reflexivity].
                     - pose proof (Hpf_eq eq_refl) as Hc_eq; subst c_cur.
                       exact (core_decision_wf nc c0 lit_val Hcwf0 Hcwf_val ltac:(rewrite Hlv_lit_val; exact Hel0_c) Ha0_lit). }
                   assert (Hmv_pre : c_pre.(kc_max_var) = N)
                     by (unfold c_pre; destruct pushed; [exact Hmv_c | reflexivity]).
                   assert (Hlvl_pre : c_pre.(kc_level) = 1)
                     by (unfold c_pre; destruct pushed; [exact Hlvl_c | simpl; lia]).
                   assert (Ha_pre : forall l, assign_of_core c_pre l = assign_of_core c_cur l)
                     by (intros l; unfold c_pre; destruct pushed; [reflexivity | rewrite (Hpf_eq eq_refl); reflexivity]).
                   assert (Hl0_nxt : level0_trail_lits (core_assign_lit c_pre lit_val (-1)) = level0_trail_lits c0).
                   { rewrite (level0_trail_lits_assign_pos_lvl c_pre lit_val (-1));
                       [unfold c_pre; destruct pushed; [exact Hl0_c | reflexivity]
                       | exact Hp_N | lia | exact Hp_tsz | exact Hp_tr | exact Hp_lvl_l | exact Hvlit_val |].
                     unfold c_pre; destruct pushed.
                     - exact (trail_vars_ne_unassigned nc c_cur lit_val Hcwf Hcwf_val Ha0_lit).
                     - pose proof (Hpf_eq eq_refl) as Hc_eq; subst c_cur.
                       exact (trail_vars_ne_unassigned nc c0 lit_val Hcwf0 Hcwf_val Ha0_lit). }
                   split; [exact Hcwf_nxt|].
                   split; [exact Hmv_pre|].
                   split; [unfold c_pre; destruct pushed; [exact Hku_c | exact Hku0]|].
                   split; [exact Hlvl_pre|].
                   split; [intros Hbad; discriminate|].
                   split; [unfold c_pre; destruct pushed; [exact Hev_c | reflexivity]|].
                   split; [intros u; unfold elim_of_core, c_pre; simpl; destruct pushed; [exact (Hel_c u) | reflexivity]|].
                   split; [exact Hl0_nxt|].
                   split.
                   --- intros u Hu Helu.
                       rewrite /InprocessingModel.init_model_of_assign.
                       rewrite (assign_of_core_var_update c_pre lit_val (-1) u ltac:(lia) Hp_lv Hvlit_val ltac:(lia)).
                       rewrite Hlv_lit_val Ha_pre.
                       destruct (Z.eq_dec u v) as [-> | Hne].
                       +++ rewrite Z.eqb_refl. unfold lit_val, phase_val; rewrite -Hph_eq.
                           destruct (Z.leb_spec 0 ph);
                             [replace (0 <? v) with true by lia; reflexivity |
                              replace (0 <? -v) with false by lia; reflexivity].
                       +++ replace (u =? v) with false by (symmetry; apply Z.eqb_neq; exact Hne).
                           exact (Hag_lt u ltac:(lia) Helu).
                   --- intros u Hu.
                       rewrite (assign_of_core_var_update c_pre lit_val (-1) u ltac:(lia) Hp_lv Hvlit_val ltac:(lia)).
                       rewrite Hlv_lit_val Ha_pre.
                       replace (u =? v) with false by (symmetry; apply Z.eqb_neq; lia).
                       exact (Hag_ge u ltac:(lia)).
          -- (* Already assigned active variable `v`: `assign_of_core c_cur v = assign_of_core c0 v <> 0`! *)
             iIntros (Hvvnz_b) "Hvv"; apply bool_decide_eq_false in Hvvnz_b.
             iApply wp_block_nil. iApply Kseq_elim_normal.
             iApply ("Hjoin_v" $! pushed c_cur with "[%] Hst Hk Hkst Hcore Hpbp Hlbp Hbtsz Hidx1 Hplvl Hv Hel Hvv").
             refine (conj Hcwf (conj Hmv_c (conj Hku_c (conj Hlvl_c (conj Hpf_eq (conj Hev_c (conj Hel_c (conj Hl0_c (conj _ _))))))))).
             ++ intros u Hu Helu.
                destruct (Z.eq_dec u v) as [-> | Hne]; [|exact (Hag_lt u ltac:(lia) Helu)].
                pose proof (Hag_ge v ltac:(lia)) as Ha_eq0.
                unfold InprocessingModel.init_model_of_assign; rewrite Ha_eq0.
                apply (assigned_on_trail_agrees_phase_val nc c0 sc.(l_bphs) v Hcwf0 (proj1 Hcand) ltac:(fold N; lia)).
                congruence.
             ++ intros u Hu; exact (Hag_ge u ltac:(lia)).
        * (* Eliminated variable `v` (`el_z <> 0`): `elim_of_core c0 v = true`! *)
          iIntros (Helnz_b) "Hel"; apply bool_decide_eq_false in Helnz_b.
          assert (Hel1_0 : elim_of_core c0 v = true).
          { rewrite -(Hel_c v); unfold elim_of_core; rewrite Hmv_c.
            replace ((1 <=? v) && (v <=? N)) with true by lia.
            rewrite -Hel_eq. destruct (Z.eqb_spec el_z 0); [congruence | reflexivity]. }
          iApply ("Hjoin_v" $! pushed c_cur with "[%] Hst Hk Hkst Hcore Hpbp Hlbp Hbtsz Hidx1 Hplvl Hv Hel Hvv").
          refine (conj Hcwf (conj Hmv_c (conj Hku_c (conj Hlvl_c (conj Hpf_eq (conj Hev_c (conj Hel_c (conj Hl0_c (conj _ _))))))))).
          -- intros u Hu Helu.
             destruct (Z.eq_dec u v) as [-> | Hne]; [congruence | exact (Hag_lt u ltac:(lia) Helu)].
          -- intros u Hu; exact (Hag_ge u ltac:(lia)).
      + iIntros (pushed' c_nxt Hnxt) "Hst Hk Hkst Hcore Hpbp Hlbp Hbtsz Hidx1 Hplvl Hv Hel Hvv".
        iStep (wp_stmt_op_local_const inc_tu _ "v"%pstring Badd _ _ v_p v 1 (v + 1)) with "Hv";
          [exact cadical_inc_tu_cpp17 | reflexivity | exact Hv_ib | exact int_bound_1 | exact Hv1_ib | reflexivity |].
        iIntros "Hv". iApply wp_block_nil.
        iApply (Kdel_int_elim vv_p (assign_of_core c_cur v)); [exact Logic.I | iFrame "Hvv"].
        iApply (Kdel_int_elim el_p el_z); [exact Logic.I | iFrame "Hel"].
        iApply Kloop_brk_normal. iNext.
        unfold Inv_v; iExists (v + 1), pushed', c_nxt.
        iFrame "Hmod Hst Hk Hkst Hcore Hpbp Hlbp Hmv Hbtsz Hidx1 Hplvl Hv".
        iPureIntro; split; [lia | split; [lia | exact Hnxt]].
    - (* Establish initial invariant + post-loop `extend_model()` & `if (pushed_lvl) backtrack(0)`: *)
      iSplitR "Hctrl_r Horig Hprot Hqry Hscr Hheur Hdb Hwatch Hocc Hext HQ".
      + unfold Inv_v; iExists 1, false, c0.
        iFrame "Hmod Hst Hk Hkst Hcore Hpbp Hlbp Hmv Hbtsz Hidx1 Hplvl Hv".
        iPureIntro; refine (conj (ltac:(lia)) (conj (ltac:(lia)) (conj Hcwf0 (conj eq_refl (conj Hku0 (conj Hlvl0 (conj (fun _ => eq_refl) (conj eq_refl (conj (fun _ => eq_refl) (conj eq_refl (conj _ _)))))))))));
          [intros u Hbad; lia | intros; reflexivity].
      + unfold Post_v.
        iIntros "(%pushed & %c_assigned & (%Hcwf_a & %Hmv_a & %Hku_a & %Hlvl_a & %Hpf_a & %Hev_a & %Hel_a & %Hl0_a & %Hag_a) & Hst & Hk & Hkst & Hcore & Hpbp & Hlbp & Hmv & Hbtsz & Hidx1 & Hplvl & Hv)".
        (* `k->extend_model();` *)
        assert (Hewf_a : ExtWF c_assigned.(kc_max_var) e0) by (rewrite Hmv_a; exact Hewf0).
        iStep wp_stmt_k_extend_model with "Hmod Hk Hst Hkst Hcore Hext";
          [reflexivity | exact Hcwf_a | exact Hewf_a |].
        iIntros (e' [Hewf' [Hstk' Hmod']]) "Hk Hst Hkst Hcore Hext'".
        rewrite Hmv_a in Hewf' Hmod'.
        (* `if (pushed_lvl) { k->backtrack(0); }` *)
        iApply (wp_block_if_then_r inc_tu _ _ _ [] _ pushed
                  (plvl_p |-> primR Tbool 1$m (Vbool pushed))
                  with "[$Hplvl Hst Hk Hctrl_r Horig Hprot Hqry Hpbp Hlbp Hscr Hkst Hcore Hheur Hdb Hwatch Hocc Hext' Hmv Hbtsz Hidx1 Hv HQ]");
          [intros ?; apply wp_op_local_bool_only; reflexivity |].
        iSplit.
        * iIntros (Hp_t) "Hplvl".
          iStep wp_stmt_k_backtrack_0 with "Hmod Hk Hst Hkst Hcore";
            [reflexivity | exact Hcwf_a |].
          iIntros (c' [Hcwf' [Hmv' [Hku' [Hlvl' [Hev' [Hel' Hl0']]]]]]) "Hk Hst Hkst Hcore'".
          iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
          iApply (Kdel_int_elim v_p (N + 1)); [exact Logic.I | iFrame "Hv"].
          iApply (Kdel_bool_elim plvl_p pushed); [exact Logic.I | iFrame "Hplvl"].
          iApply (Kdel_int_elim idx1_p 1); [exact Logic.I | iFrame "Hidx1"].
          iApply (Kdel_int_elim btsz_p c0.(kc_trail_sz)); [exact Logic.I | iFrame "Hbtsz"].
          iApply (Kdel_int_elim mv_p N); [exact Logic.I | iFrame "Hmv"].
          iApply Kmeth_void_normal.
          rewrite Hmv_a in Hmv'; rewrite Hku_a in Hku'; rewrite Hev_a in Hev'; rewrite Hl0_a in Hl0'.
          assert (Hel_0 : forall u, elim_of_core c' u = elim_of_core c0 u)
            by (intros u; rewrite (Hel' u) (Hel_a u); reflexivity).
          destruct (commit_phases_active_sound F_Added C_pending CB_pending idt c_assigned c' e'
                      Hact Hku0 Hlvl0 Hal0 Hcand Hag_a
                      Hcwf' Hmv' Hku' Hlvl' Hev' Hel_0 Hl0' Hewf' Hstk' Hmod')
            as [Hact' [Hpu' [Hpost' Hmvals']]].
          iDestruct "Hscr" as "(Hrc & Hrng & Hnr & Hplm & Hpwk & Hpdm & Hpgt & Hpg1 & Hpg2 & Hpg3 & Hllm & Hlwk & Hldm & Hlgt & Hlg1 & Hlg2 & Hlg3)".
          iAssert (inc_activeR this 1 F_Added C_pending CB_pending (idt_commit_model idt c' e'))
            with "[Hst Hk Hctrl_r Horig Hprot Hqry Hrc Hrng Hnr Hplm Hpwk Hpdm Hpbp Hpgt Hpg1 Hpg2 Hpg3 Hllm Hlwk Hldm Hlbp Hlgt Hlg1 Hlg2 Hlg3 Hkst Hcore' Hheur Hdb Hwatch Hocc Hext']"
            as "Hact_out".
          { unfold inc_activeR, inc_rawR, incCtrlR, incScratchR, kernel_rawR; simpl.
            iFrame "Hst Hk Hctrl_r Horig Hprot Hqry Hrc Hrng Hnr Hplm Hpwk Hpdm Hpbp Hpgt Hpg1 Hpg2 Hpg3 Hllm Hlwk Hldm Hlbp Hlgt Hlg1 Hlg2 Hlg3 Hkst Hcore' Hheur Hdb Hwatch Hocc Hext'".
            iPureIntro; exact Hact'. }
          iSplitL "Hact_out"; [iExact "Hact_out"|].
          iIntros (rp) "Hact_out Hrp".
          iApply ("HQ" $! rp (idt_commit_model idt c' e') with "[%] Hact_out Hrp").
          exact (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                (conj eq_refl (conj Hmv' (conj Hpu' (conj Hku' (conj Hlvl' (conj Hal0
                (conj Hpost' Hmvals')))))))))))).
        * iIntros (Hp_f) "Hplvl".
          pose proof (Hpf_a Hp_f) as Hc_eq0; subst c_assigned.
          iApply wp_block_nil.
          iApply (Kdel_int_elim v_p (N + 1)); [exact Logic.I | iFrame "Hv"].
          iApply (Kdel_bool_elim plvl_p pushed); [exact Logic.I | iFrame "Hplvl"].
          iApply (Kdel_int_elim idx1_p 1); [exact Logic.I | iFrame "Hidx1"].
          iApply (Kdel_int_elim btsz_p c0.(kc_trail_sz)); [exact Logic.I | iFrame "Hbtsz"].
          iApply (Kdel_int_elim mv_p N); [exact Logic.I | iFrame "Hmv"].
          iApply Kmeth_void_normal.
          destruct (commit_phases_active_sound F_Added C_pending CB_pending idt c0 c0 e'
                      Hact Hku0 Hlvl0 Hal0 Hcand Hag_a
                      Hcwf0 eq_refl Hku0 Hlvl0 eq_refl (fun _ => eq_refl) eq_refl Hewf' Hstk' Hmod')
            as [Hact' [Hpu' [Hpost' Hmvals']]].
          iDestruct "Hscr" as "(Hrc & Hrng & Hnr & Hplm & Hpwk & Hpdm & Hpgt & Hpg1 & Hpg2 & Hpg3 & Hllm & Hlwk & Hldm & Hlgt & Hlg1 & Hlg2 & Hlg3)".
          iAssert (inc_activeR this 1 F_Added C_pending CB_pending (idt_commit_model idt c0 e'))
            with "[Hst Hk Hctrl_r Horig Hprot Hqry Hrc Hrng Hnr Hplm Hpwk Hpdm Hpbp Hpgt Hpg1 Hpg2 Hpg3 Hllm Hlwk Hldm Hlbp Hlgt Hlg1 Hlg2 Hlg3 Hkst Hcore Hheur Hdb Hwatch Hocc Hext']"
            as "Hact_out".
          { unfold inc_activeR, inc_rawR, incCtrlR, incScratchR, kernel_rawR; simpl.
            iFrame "Hst Hk Hctrl_r Horig Hprot Hqry Hrc Hrng Hnr Hplm Hpwk Hpdm Hpbp Hpgt Hpg1 Hpg2 Hpg3 Hllm Hlwk Hldm Hlbp Hlgt Hlg1 Hlg2 Hlg3 Hkst Hcore Hheur Hdb Hwatch Hocc Hext'".
            iPureIntro; exact Hact'. }
          iSplitL "Hact_out"; [iExact "Hact_out"|].
          iIntros (rp) "Hact_out Hrp".
          iApply ("HQ" $! rp (idt_commit_model idt c0 e') with "[%] Hact_out Hrp").
          exact (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                (conj eq_refl (conj eq_refl (conj Hpu' (conj Hku0 (conj Hlvl0 (conj Hal0
                (conj Hpost' Hmvals')))))))))))).
  Qed.

(* ========================================================================== *)
(** ** 5. `lucky_phases`, `warmup_round`, `walk_round`, & `rephase_round`     *)
(* ========================================================================== *)

  (** 5.1 `IncrementalKernel::lucky_phases()` (`int`, returns `0` or `10`): *)
  Theorem wp_inc_lucky_phases
      (this : ptr)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (Q : ptr -> epred) :
    (idt.(id_kd).(kd_core).(kc_unsat) = false -> idt.(id_ctrl).(ic_assump_level) = 0) ->
    inc_activeR this 1 F_Added C_pending CB_pending idt **
    (Forall (rp : ptr) (res : Z) (idt' : IncData),
       let N := idt'.(id_kd).(kd_core).(kc_max_var) in
       let M_ext' := model_of_ext N idt'.(id_kd).(kd_ext) in
       [| (res = 0 \/ res = 10) /\
          idt'.(id_orig)  = idt.(id_orig) /\
          idt'.(id_prot)  = idt.(id_prot) /\
          idt'.(id_query) = idt.(id_query) /\
          idt'.(id_kd).(kd_heur) = idt.(id_kd).(kd_heur) /\
          N = idt.(id_kd).(kd_core).(kc_max_var) /\
          idt'.(id_ctrl).(ic_perm_unsat) = idt.(id_ctrl).(ic_perm_unsat) /\
          idt'.(id_ctrl).(ic_assump_conflict) = idt.(id_ctrl).(ic_assump_conflict) /\
          idt'.(id_kd).(kd_core).(kc_unsat) = idt.(id_kd).(kd_core).(kc_unsat) /\
          (idt.(id_kd).(kd_core).(kc_unsat) = false ->
             idt'.(id_kd).(kd_core).(kc_level) = 0 /\
             idt'.(id_ctrl).(ic_assump_level) = 0) /\
          (idt.(id_kd).(kd_core).(kc_level) = 0 ->
             idt'.(id_kd).(kd_core).(kc_level) = 0 /\
             idt'.(id_ctrl).(ic_assump_level) = 0) /\
          (res = 10 ->
             idt'.(id_ctrl).(ic_perm_unsat) = false /\
             idt'.(id_kd).(kd_core).(kc_unsat) = false /\
             idt'.(id_kd).(kd_core).(kc_level) = 0 /\
             idt'.(id_ctrl).(ic_assump_level) = 0 /\
             SatModel.sat_cnf M_ext' F_Added /\
             (forall a : Z, In a (assump_list_of idt'.(id_query)) ->
                SatModel.eval_lit M_ext' a = true) /\
             (match opt_constraint_of idt'.(id_query) with
              | None    => True
              | Some cl => SatModel.sat_clause M_ext' cl
              end) /\
             inc_solve_post_state F_Added
               (assump_list_of idt'.(id_query))
               (opt_constraint_of idt'.(id_query))
               10 M_ext'
               (failed_fn_of N idt'.(id_query))
               idt'.(id_query).(iq_failed_con) /\
             (forall v : Z, 1 <= v <= N ->
                z_nth idt'.(id_kd).(kd_ext).(l_mvals) v 1 = 1 \/
                z_nth idt'.(id_kd).(kd_ext).(l_mvals) v 1 = -1)) |] -*
       inc_activeR this 1 F_Added C_pending CB_pending idt' -*
       rp |-> primR Tint 1$m (Vint res) -*
       Q rp)
    |-- wp_method inc_tu m_inc_lucky_phases [this] Q.
  Proof.
    intros Hal_pre.
    unfold m_inc_lucky_phases.
    apply wp_method_block0; [reflexivity|].
    iIntros "(#Hmod & [Hraw %Hact0] & HQ)".
    pose proof (iai_al_bnd _ _ _ _ Hact0) as Hal_bnd0.
    iEval (unfold inc_rawR, incCtrlR, kernel_rawR, coreR) in "Hraw".
    iDestruct "Hraw" as "(Hst & (Hk & Hctrl_r) & Horig & Hprot & Hqry & Hsc & (Hkst & (Hm & Hku & Hcore_r) & Hkd_r))".
    (* `bool ku0 = k->unsat; if (ku0) { return 0; }` *)
    iStep wp_decl_k_field_bool with "Hk Hst Hkst Hku"; [reflexivity|].
    iIntros (ku0_p) "Hk Hst Hkst Hku Hku0".
    iApply (wp_block_if_then_r inc_tu _ _ _ _ _ idt.(id_kd).(kd_core).(kc_unsat)
              (ku0_p |-> primR Tbool 1$m (Vbool idt.(id_kd).(kd_core).(kc_unsat)))
              with "[$Hku0 Hst Hk Hctrl_r Horig Hprot Hqry Hsc Hkst Hm Hku Hcore_r Hkd_r HQ]");
      [intros ?; apply wp_op_local_bool_only; reflexivity |].
    iSplit.
    - iIntros (Hku_t) "Hku0".
      iApply (wp_block_return_int_r inc_tu _ _ _ _ 0 emp);
        [reflexivity | reflexivity | intros ?; apply wp_op_int_ft; exact int_bound_0 | iSplitR; [done|]].
      iIntros (rp) "_ Hrp".
      iApply Kseq_elim_ret_val.
      iApply (Kdel_bool_elim ku0_p _); [exact Logic.I | iFrame "Hku0"].
      iApply Kmeth_val_ret.
      iApply ("HQ" $! rp 0 idt with "[%] [$Hst $Hk $Hctrl_r $Horig $Hprot $Hqry $Hsc $Hkst $Hm $Hku $Hcore_r $Hkd_r] Hrp");
        [|iPureIntro; exact Hact0].
      refine (conj (or_introl eq_refl) (conj eq_refl (conj eq_refl (conj eq_refl
               (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj _ (conj _ _))))))))))).
      + intros Hbad; congruence.
      + intros Hlvl0; exact (conj Hlvl0 ltac:(lia)).
      + intros Hbad; lia.
    - iIntros (Hku_f) "Hku0".
      pose proof (Hal_pre Hku_f) as Hal0.
      iAssert (coreR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd).(kd_core))
        with "[Hm Hku Hcore_r]" as "Hcore"; [unfold coreR; iFrame|].
      (* `int cur_lvl = k->level; if (cur_lvl > 0) { k->backtrack(0); }` *)
      pose proof (kinv_core _ _ (iai_kernel _ _ _ _ Hact0)) as Hcwf0.
      pose proof (cwf_lvl_bnd _ _ Hcwf0) as Hlvl0_bnd.
      pose proof (cwf_vars_bnd _ _ Hcwf0) as HN_bnd.
      assert (Hclvl_ib : int_bound idt.(id_kd).(kd_core).(kc_level)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      iEval (unfold coreR) in "Hcore"; iDestruct "Hcore" as "(Hm & Hku & Hl & Hcore_r)".
      iStep wp_decl_k_field_int with "Hk Hst Hkst Hl"; [reflexivity|].
      iIntros (clvl_p) "Hk Hst Hkst Hl Hclvl".
      iAssert (coreR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd).(kd_core))
        with "[Hm Hku Hl Hcore_r]" as "Hcore"; [unfold coreR; iFrame|].
      iAssert (Forall idt1 : IncData,
                 [| IncActiveInv F_Added C_pending CB_pending idt1 /\
                    idt1.(id_ctrl) = idt.(id_ctrl) /\
                    idt1.(id_orig) = idt.(id_orig) /\
                    idt1.(id_prot) = idt.(id_prot) /\
                    idt1.(id_query) = idt.(id_query) /\
                    idt1.(id_scratch) = idt.(id_scratch) /\
                    idt1.(id_kd).(kd_heur) = idt.(id_kd).(kd_heur) /\
                    idt1.(id_kd).(kd_core).(kc_max_var) = idt.(id_kd).(kd_core).(kc_max_var) /\
                    idt1.(id_kd).(kd_core).(kc_unsat) = false /\
                    idt1.(id_kd).(kd_core).(kc_level) = 0 |] -*
                 inc_rawR this 1 idt1 -*
                 clvl_p |-> primR Tint 1$m (Vint idt.(id_kd).(kd_core).(kc_level)) -*
                 wp_block inc_tu _ _ _)
        with "[Hku0 HQ]" as "Hafter_bt"; last first.
      + iApply (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (idt.(id_kd).(kd_core).(kc_level) > 0))
                  (clvl_p |-> primR Tint 1$m (Vint idt.(id_kd).(kd_core).(kc_level)))
                  with "[$Hclvl Hst Hk Hctrl_r Horig Hprot Hqry Hsc Hkst Hcore Hkd_r Hafter_bt]");
          [intros ?; apply (wp_cmp_local_const inc_tu _ Bgt "cur_lvl"%pstring clvl_p 1 _ 0);
             [reflexivity | exact Hclvl_ib | exact int_bound_0 | solve_cmp] |].
        iSplit.
        * iIntros (_) "Hclvl".
          iStep wp_stmt_k_backtrack_0 with "Hmod Hk Hst Hkst Hcore";
            [reflexivity | exact Hcwf0 |].
          iIntros (c1 [Hcwf1 [Hmv1 [Hku1 [Hlvl1 [Hev1 [Hel1 Hl01]]]]]]) "Hk Hst Hkst Hcore1".
          iApply wp_block_nil. iApply Kseq_elim_normal.
          destruct (sl_active_backtrack_0_preserves_inv F_Added C_pending CB_pending idt c1
                      Hact0 Hcwf1 Hmv1 Hku1 Hlvl1 Hev1 Hel1 Hl01) as [Hact1 _].
          assert (Hctrl_eq : (sl_idt_backtrack_0 idt c1).(id_ctrl) = idt.(id_ctrl)).
          { unfold sl_idt_backtrack_0; destruct idt.(id_ctrl); simpl in *; subst; reflexivity. }
          iApply ("Hafter_bt" $! (sl_idt_backtrack_0 idt c1)
                    with "[%] [$Hst $Hk Hctrl_r $Horig $Hprot $Hqry $Hsc $Hkst $Hcore1 $Hkd_r] Hclvl");
            [|rewrite Hctrl_eq; iExact "Hctrl_r"].
          rewrite Hku_f in Hku1.
          exact (conj Hact1 (conj Hctrl_eq (conj eq_refl (conj eq_refl (conj eq_refl
                  (conj eq_refl (conj eq_refl (conj Hmv1 (conj Hku1 Hlvl1))))))))).
        * iIntros (Hle0_b) "Hclvl"; apply bool_decide_eq_false in Hle0_b.
          assert (Hlvl0_eq : idt.(id_kd).(kd_core).(kc_level) = 0) by lia.
          iApply ("Hafter_bt" $! idt
                    with "[%] [$Hst $Hk $Hctrl_r $Horig $Hprot $Hqry $Hsc $Hkst $Hcore $Hkd_r] Hclvl").
          exact (conj Hact0 (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                  (conj eq_refl (conj eq_refl (conj eq_refl (conj Hku_f Hlvl0_eq))))))))).
      + iIntros (idt1 (Hact1 & Hc1_eq & Ho1_eq & Hp1_eq & Hq1_eq & Hsc1_eq & Hh1_eq & Hmv1_eq & Hku1_f & Hlvl1_0))
          "Hraw1 Hclvl".
        set (N := idt1.(id_kd).(kd_core).(kc_max_var)).
        pose proof (kinv_core _ _ (iai_kernel _ _ _ _ Hact1)) as Hcwf1.
        pose proof (iai_query _ _ _ _ Hact1) as Hqry1; fold N in Hqry1.
        pose proof (iai_scratch _ _ _ _ Hact1) as Hscwf1; fold N in Hscwf1.
        pose proof (cwf_vars_bnd _ _ Hcwf1) as HN1; fold N in HN1.
        pose proof (iswf_len_bphs _ _ Hscwf1) as Hbphs1_len.
        pose proof (iswf_ib_bphs _ _ Hscwf1) as Hbphs1_fa.
        assert (HN_ib : int_bound N) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
        assert (Hm1_ib : int_bound (-1)) by (unfold int_bound; lia).
        assert (Hal1_0 : idt1.(id_ctrl).(ic_assump_level) = 0) by (rewrite Hc1_eq; exact Hal0).
        (* `int one = 1; int neg_one = -1; int mv = k->max_var;` *)
        iApply (wp_decl_int_const inc_tu _ "one"%pstring); [exact int_bound_1|].
        iIntros (one_p) "Hone".
        iApply (wp_decl_int_neg_const inc_tu _ "neg_one"%pstring); [exact int_bound_1 | exact Hm1_ib |].
        iIntros (neg_p) "Hneg".
        iEval (unfold inc_rawR, incCtrlR, kernel_rawR, coreR) in "Hraw1".
        iDestruct "Hraw1" as "(Hst & (Hk & Hctrl_r) & Horig & Hprot & Hqry & Hsc & (Hkst & (Hm & Hcore_r) & Hheur & Hdb & Hwatch & Hocc & Hext))".
        iStep wp_decl_k_field_int with "Hk Hst Hkst Hm"; [reflexivity|].
        iIntros (mv_p) "Hk Hst Hkst Hm Hmv".
        iAssert (coreR idt1.(id_ctrl).(ic_kp) 1 idt1.(id_kd).(kd_core))
          with "[Hm Hcore_r]" as "Hcore"; [unfold coreR; iFrame|].
        iEval (unfold incScratchR) in "Hsc".
        iDestruct "Hsc" as "(Hrc & Hrng & Hnr & Hplm & Hpwk & Hpdm & Hpbp & Hpgt & Hpg1 & Hpg2 & Hpg3 & Hllm & Hlwk & Hldm & Hlbp & Hlgt & Hlg1 & Hlg2 & Hlg3)".
        set (ScRest :=
          (this ,, _field (Field inc_cls (field_name.Id "rephase_count"%pstring)) |-> primR Tint 1$m (Vint idt1.(id_scratch).(is_rephase_count)) **
           this ,, _field (Field inc_cls (field_name.Id "walk_rng"%pstring)) |-> primR Tint 1$m (Vint idt1.(id_scratch).(is_walk_rng)) **
           this ,, _field (Field inc_cls (field_name.Id "next_rephase"%pstring)) |-> primR Tint 1$m (Vint idt1.(id_scratch).(is_next_rephase)) **
           this ,, _field (Field inc_cls (field_name.Id "lit_mark_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt1.(id_scratch).(p_lmark)) **
           this ,, _field (Field inc_cls (field_name.Id "work_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt1.(id_scratch).(p_work)) **
           this ,, _field (Field inc_cls (field_name.Id "dom_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt1.(id_scratch).(p_dom)) **
           this ,, _field (Field inc_cls (field_name.Id "gate_type_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt1.(id_scratch).(p_gt)) **
           this ,, _field (Field inc_cls (field_name.Id "gate_in1_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt1.(id_scratch).(p_g1)) **
           this ,, _field (Field inc_cls (field_name.Id "gate_in2_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt1.(id_scratch).(p_g2)) **
           this ,, _field (Field inc_cls (field_name.Id "gate_in3_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt1.(id_scratch).(p_g3)) **
           int_arrR 1 idt1.(id_scratch).(p_lmark) idt1.(id_scratch).(l_lmark) **
           int_arrR 1 idt1.(id_scratch).(p_work) idt1.(id_scratch).(l_work) **
           int_arrR 1 idt1.(id_scratch).(p_dom) idt1.(id_scratch).(l_dom) **
           int_arrR 1 idt1.(id_scratch).(p_gt) idt1.(id_scratch).(l_gt) **
           int_arrR 1 idt1.(id_scratch).(p_g1) idt1.(id_scratch).(l_g1) **
           int_arrR 1 idt1.(id_scratch).(p_g2) idt1.(id_scratch).(l_g2) **
           int_arrR 1 idt1.(id_scratch).(p_g3) idt1.(id_scratch).(l_g3))%I).
        iAssert ScRest with "[Hrc Hrng Hnr Hplm Hpwk Hpdm Hpgt Hpg1 Hpg2 Hpg3 Hllm Hlwk Hldm Hlgt Hlg1 Hlg2 Hlg3]" as "Hscr"; [unfold ScRest; iFrame|].
        (* Test 1: `int v = 1; while (v <= mv) { vv = k->val(v); if (vv > 0) bphs[v] = 1 else bphs[v] = -1; v++; }` *)
        iApply (wp_decl_int_const inc_tu _ "v"%pstring); [exact int_bound_1|].
        iIntros (v_p) "Hv".
        set (Inv_t1 := fun rem : nat =>
          (Exists (v : Z) (bphs : list Z),
             [| 1 <= v <= N + 1 /\
                rem = Z.to_nat (N + 1 - v) /\
                Z.of_nat (length bphs) = N + 1 /\
                List.Forall (fun x => x = -1 \/ x = 1) bphs |] **
             denoteModule inc_tu **
             this |-> structR inc_cls 1$m **
             this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt1.(id_ctrl).(ic_kp)) **
             idt1.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
             coreR idt1.(id_ctrl).(ic_kp) 1 idt1.(id_kd).(kd_core) **
             this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt1.(id_scratch).(p_bphs)) **
             int_arrR 1 idt1.(id_scratch).(p_bphs) bphs **
             one_p |-> primR Tint 1$m (Vint 1) **
             neg_p |-> primR Tint 1$m (Vint (-1)) **
             mv_p  |-> primR Tint 1$m (Vint N) **
             v_p   |-> primR Tint 1$m (Vint v))%I).
        set (Post_t1 :=
          (Exists bphs : list Z,
             [| Z.of_nat (length bphs) = N + 1 /\
                List.Forall (fun x => x = -1 \/ x = 1) bphs |] **
             this |-> structR inc_cls 1$m **
             this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt1.(id_ctrl).(ic_kp)) **
             idt1.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
             coreR idt1.(id_ctrl).(ic_kp) 1 idt1.(id_kd).(kd_core) **
             this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt1.(id_scratch).(p_bphs)) **
             int_arrR 1 idt1.(id_scratch).(p_bphs) bphs **
             one_p |-> primR Tint 1$m (Vint 1) **
             neg_p |-> primR Tint 1$m (Vint (-1)) **
             mv_p  |-> primR Tint 1$m (Vint N) **
             v_p   |-> primR Tint 1$m (Vint (N + 1)))%I).
        iApply (wp_block_while_brk _ _ _ _ _ Inv_t1 Post_t1 (Z.to_nat N)).
        * unfold Inv_t1, Post_t1.
          iIntros "(%v & %bphs & (%Hv_b & %Hrem0 & %Hlen_b & %Hfa_b) & #Hmod & Hst & Hk & Hkst & Hcore & Hpbp & Hlbp & Hone & Hneg & Hmv & Hv)".
          assert (v = N + 1) by lia; subst v.
          assert (HN1_ib : int_bound (N + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
          iApply (wp_cmp_locals inc_tu _ Ble "v"%pstring "mv"%pstring v_p mv_p 1 1 (N + 1) N false
                    with "[$Hv $Hmv Hst Hk Hkst Hcore Hpbp Hlbp Hone Hneg]");
            [reflexivity | reflexivity | exact HN1_ib | exact HN_ib | solve_cmp |].
          iIntros (ft1 Hft1) "[Hv Hmv]"; iSplitR; [iPureIntro; exact (conj eq_refl Hft1)|].
          iExists bphs; iFrame; iPureIntro; exact (conj Hlen_b Hfa_b).
        * intros n1; unfold Inv_t1, Post_t1.
          iIntros "(%v & %bphs & (%Hv_b & %HremS & %Hlen_b & %Hfa_b) & #Hmod & Hst & Hk & Hkst & Hcore & Hpbp & Hlbp & Hone & Hneg & Hmv & Hv)".
          assert (Hv_le : v <= N) by lia.
          assert (Hv_ib : int_bound v) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
          assert (Hv1_ib : int_bound (v + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
          assert (Hvlit : CdclModel.valid_lit_n idt1.(id_kd).(kd_core).(kc_max_var) v) by (unfold CdclModel.valid_lit_n; fold N; lia).
          destruct (cwf_vals_sym _ _ Hcwf1 v Hvlit) as [Hvv_tri _].
          assert (Hvv_ib : int_bound (assign_of_core idt1.(id_kd).(kd_core) v)) by (unfold int_bound; lia).
          iApply (wp_cmp_locals inc_tu _ Ble "v"%pstring "mv"%pstring v_p mv_p 1 1 v N true
                    with "[$Hv $Hmv Hst Hk Hkst Hcore Hpbp Hlbp Hone Hneg]");
            [reflexivity | reflexivity | exact Hv_ib | exact HN_ib | solve_cmp |].
          iIntros (ft1 Hft1) "[Hv Hmv]"; iExists true; iSplitR; [iPureIntro; exact (conj eq_refl Hft1)|].
          iStep sl_wp_decl_k_val with "Hmod Hk Hst Hkst Hcore Hv";
            [discriminate | reflexivity | reflexivity | exact Hcwf1 | exact Hvlit |].
          iIntros (vv_p) "Hk Hst Hkst Hcore Hv Hvv".
          destruct (lookup_lt_is_Some_2 bphs (Z.to_nat v)) as [old_bp Hold_bp]; [lia|].
          iApply (wp_block_if_seq_r inc_tu _ _ _ _ _ _ (bool_decide (assign_of_core idt1.(id_kd).(kd_core) v > 0))
                    (vv_p |-> primR Tint 1$m (Vint (assign_of_core idt1.(id_kd).(kd_core) v)))
                    with "[$Hvv Hst Hk Hkst Hcore Hpbp Hlbp Hone Hneg Hmv Hv]");
            [intros ?; apply (wp_cmp_local_const inc_tu _ Bgt "vv"%pstring vv_p 1 _ 0);
               [reflexivity | exact Hvv_ib | exact int_bound_0 | solve_cmp] |].
          iSplit.
          -- iIntros (_) "Hvv".
             iStep (wp_stmt_set_arr_vars_inc inc_tu _ inc_cls "best_phase_buf"%pstring "v"%pstring "one"%pstring)
               with "Hpbp Hlbp Hst Hv Hone";
               [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hold_bp |].
             iIntros "Hpbp Hlbp Hst Hv Hone"; iApply wp_block_nil; iApply Kseq_elim_normal.
             iStep (wp_stmt_op_local_const inc_tu _ "v"%pstring Badd _ _ v_p v 1 (v + 1)) with "Hv";
               [exact cadical_inc_tu_cpp17 | reflexivity | exact Hv_ib | exact int_bound_1 | exact Hv1_ib | reflexivity |].
             iIntros "Hv"; iApply wp_block_nil.
             iApply (Kdel_int_elim vv_p _); [exact Logic.I | iFrame "Hvv"].
             iApply Kloop_brk_normal; iNext; unfold Inv_t1; iExists (v + 1), (<[Z.to_nat v := 1]> bphs); iFrame "Hmod Hst Hk Hkst Hcore Hpbp Hlbp Hone Hneg Hmv Hv".
             iPureIntro; split; [lia | split; [lia | split; [rewrite length_insert; exact Hlen_b | apply Forall_insert_Z; [exact Hfa_b | right; reflexivity]]]].
          -- iIntros (_) "Hvv".
             iStep (wp_stmt_set_arr_vars_inc inc_tu _ inc_cls "best_phase_buf"%pstring "v"%pstring "neg_one"%pstring)
               with "Hpbp Hlbp Hst Hv Hneg";
               [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hold_bp |].
             iIntros "Hpbp Hlbp Hst Hv Hneg"; iApply wp_block_nil; iApply Kseq_elim_normal.
             iStep (wp_stmt_op_local_const inc_tu _ "v"%pstring Badd _ _ v_p v 1 (v + 1)) with "Hv";
               [exact cadical_inc_tu_cpp17 | reflexivity | exact Hv_ib | exact int_bound_1 | exact Hv1_ib | reflexivity |].
             iIntros "Hv"; iApply wp_block_nil.
             iApply (Kdel_int_elim vv_p _); [exact Logic.I | iFrame "Hvv"].
             iApply Kloop_brk_normal; iNext; unfold Inv_t1; iExists (v + 1), (<[Z.to_nat v := -1]> bphs); iFrame "Hmod Hst Hk Hkst Hcore Hpbp Hlbp Hone Hneg Hmv Hv".
             iPureIntro; split; [lia | split; [lia | split; [rewrite length_insert; exact Hlen_b | apply Forall_insert_Z; [exact Hfa_b | left; reflexivity]]]].
        * iSplitR "Hctrl_r Horig Hprot Hqry Hscr Hheur Hdb Hwatch Hocc Hext Hku0 Hclvl HQ".
          -- unfold Inv_t1; iExists 1, idt1.(id_scratch).(l_bphs); iFrame "Hmod Hst Hk Hkst Hcore Hpbp Hlbp Hone Hneg Hmv Hv".
             iPureIntro; exact (conj (ltac:(lia)) (conj (ltac:(lia)) (conj Hbphs1_len Hbphs1_fa))).
          -- unfold Post_t1; iIntros "(%bphs1 & (%Hlen1 & %Hfa1) & Hst & Hk & Hkst & Hcore & Hpbp & Hlbp & Hone & Hneg & Hmv & Hv)".
             (* `int ai = 0; while (ai < num_assumptions) { ... }` *)
             iApply (wp_decl_int_const inc_tu _ "ai"%pstring); [exact int_bound_0|].
             iIntros (ai_p) "Hai".
             iApply (wp_set_lucky_assump_phases _ _ _ this idt1.(id_ctrl).(ic_kp) idt1.(id_scratch).(p_bphs)
                       one_p neg_p ai_p 1 1 1 1 1 1 1 N _ idt1.(id_query) bphs1
                       with "[$Hmod $Hk $Hst $Hkst $Hqry $Hpbp $Hlbp $Hone $Hneg $Hai Hctrl_r Horig Hprot Hscr Hcore Hheur Hdb Hwatch Hocc Hext Hku0 Hclvl Hmv Hv HQ]");
               [reflexivity | reflexivity | reflexivity | reflexivity | exact HN1 | exact Hqry1 | exact Hlen1 | exact Hfa1 |].
             iIntros (bphs2 [Hlen2 Hfa2]) "Hk Hst Hkst Hqry Hpbp Hlbp Hone Hneg Hai".
             (* Re-assemble `inc_activeR` with `bphs2` to call `check_candidate_phases_sat()`: *)
             set (sc2 := scratch_set_bphs idt1.(id_scratch) bphs2).
             set (idt2 := idt_set_vphase_scratch idt1 idt1.(id_kd).(kd_core).(l_vphase) sc2).
             assert (Hc2_id : core_set_vphase idt1.(id_kd).(kd_core) idt1.(id_kd).(kd_core).(l_vphase) = idt1.(id_kd).(kd_core))
               by (destruct idt1.(id_kd).(kd_core); reflexivity).
             assert (Hact2 : IncActiveInv F_Added C_pending CB_pending idt2).
             { apply active_set_vphase_scratch_preserves_inv;
                 [exact Hact1 | exact (cwf_len_vphase _ _ Hcwf1) | exact (cwf_ib_vphase _ _ Hcwf1) |
                  exact (scratch_set_bphs_wf N _ bphs2 Hscwf1 Hlen2 Hfa2)]. }
             iDestruct "Hscr" as "(Hrc & Hrng & Hnr & Hplm & Hpwk & Hpdm & Hpgt & Hpg1 & Hpg2 & Hpg3 & Hllm & Hlwk & Hldm & Hlgt & Hlg1 & Hlg2 & Hlg3)".
             iAssert (incScratchR this 1 sc2)
               with "[Hrc Hrng Hnr Hplm Hpwk Hpdm Hpbp Hpgt Hpg1 Hpg2 Hpg3 Hllm Hlwk Hldm Hlbp Hlgt Hlg1 Hlg2 Hlg3]"
               as "Hsc2"; [unfold incScratchR, sc2, scratch_set_bphs; simpl; iFrame|].
             (* `bool ok_neg = check_candidate_phases_sat();` *)
             iApply (wp_decl_inc_mcall0_bool _ "ok_neg"%pstring fn_inc_check_cand_sat m_inc_check_cand_sat _ _
                       this 1
                       (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt1.(id_ctrl).(ic_kp)) **
                        idt1.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                        coreR idt1.(id_ctrl).(ic_kp) 1 idt1.(id_kd).(kd_core) **
                        dbR idt1.(id_ctrl).(ic_kp) 1 idt1.(id_kd).(kd_db) **
                        incQueryR this 1 idt1.(id_query) **
                        incScratchR this 1 sc2)
                       (fun ok_neg =>
                          [| ok_neg = true -> cand_phases_sat idt1.(id_kd) idt1.(id_query) bphs2 |] **
                          this |-> structR inc_cls 1$m **
                          this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt1.(id_ctrl).(ic_kp)) **
                          idt1.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                          coreR idt1.(id_ctrl).(ic_kp) 1 idt1.(id_kd).(kd_core) **
                          dbR idt1.(id_ctrl).(ic_kp) 1 idt1.(id_kd).(kd_db) **
                          incQueryR this 1 idt1.(id_query) **
                          incScratchR this 1 sc2)%I
                       with "[$Hmod $Hst $Hk $Hkst $Hcore $Hdb $Hqry $Hsc2 Hctrl_r Horig Hprot Hheur Hwatch Hocc Hext Hku0 Hclvl Hone Hneg Hmv Hv Hai HQ]");
               [reflexivity | exact m_inc_check_cand_sat_in_tu | reflexivity | eexists; reflexivity | |].
             ++ intros Qm; iIntros "(Hst & (Hk & Hkst & Hcore & Hdb & Hqry & Hsc2) & HQm)".
                iApply (wp_inc_check_candidate_phases_sat_raw
                          this idt1.(id_ctrl).(ic_kp) 1 1 1 1 1 1 1
                          (uvar_fn_of N idt1.(id_prot)) idt1.(id_kd) idt1.(id_query) sc2 Qm
                          Hcwf1 (kinv_db _ _ (iai_kernel _ _ _ _ Hact1)) Hqry1
                          (scratch_set_bphs_wf N _ bphs2 Hscwf1 Hlen2 Hfa2)
                          with "[$Hst $Hk $Hkst $Hcore $Hdb $Hqry $Hsc2 HQm]").
                iIntros (rp res Hres) "Hst Hk Hkst Hcore Hdb Hqry Hsc2 Hrp".
                iApply ("HQm" $! rp res with "[$Hst $Hk $Hkst $Hcore $Hdb $Hqry $Hsc2] Hrp"); iPureIntro; exact Hres.
             ++ iIntros (okn_p ok_neg) "(%Hok_neg & Hst & Hk & Hkst & Hcore & Hdb & Hqry & Hsc2) Hokn".
                (* `if (ok_neg) { commit_phases_as_model(); return 10; }` *)
                iApply (wp_block_if_then_r inc_tu _ _ _ _ _ ok_neg
                          (okn_p |-> primR Tbool 1$m (Vbool ok_neg))
                          with "[$Hokn Hst Hk Hctrl_r Horig Hprot Hqry Hsc2 Hkst Hcore Hheur Hdb Hwatch Hocc Hext Hku0 Hclvl Hone Hneg Hmv Hv Hai HQ]");
                  [intros ?; apply wp_op_local_bool_only; reflexivity |].
                iSplit.
                ** iIntros (Hokn_t) "Hokn".
                   assert (Hkd2_eq : idt2.(id_kd) = idt1.(id_kd))
                     by (unfold idt2, idt_set_vphase_scratch; rewrite Hc2_id; destruct idt1.(id_kd); reflexivity).
                   pose proof (Hok_neg Hokn_t) as Hcand2; rewrite -Hkd2_eq in Hcand2.
                   iApply (wp_stmt_inc_mcall0_void _ fn_inc_commit_phases m_inc_commit_phases _ _ this 1
                             (incCtrlR this 1 idt2.(id_ctrl) ** incOrigR this 1 idt2.(id_orig) **
                              incProtR this 1 idt2.(id_prot) ** incQueryR this 1 idt2.(id_query) **
                              incScratchR this 1 idt2.(id_scratch) **
                              kernel_rawR idt2.(id_ctrl).(ic_kp) 1 idt2.(id_kd))
                             (Exists idt' : IncData,
                                let N' := idt'.(id_kd).(kd_core).(kc_max_var) in
                                let M_ext' := model_of_ext N' idt'.(id_kd).(kd_ext) in
                                [| idt'.(id_ctrl) = idt2.(id_ctrl) /\
                                   idt'.(id_orig) = idt2.(id_orig) /\
                                   idt'.(id_prot) = idt2.(id_prot) /\
                                   idt'.(id_query) = idt2.(id_query) /\
                                   idt'.(id_scratch) = idt2.(id_scratch) /\
                                   idt'.(id_kd).(kd_heur) = idt2.(id_kd).(kd_heur) /\
                                   N' = N /\
                                   idt'.(id_ctrl).(ic_perm_unsat) = false /\
                                   idt'.(id_kd).(kd_core).(kc_unsat) = false /\
                                   idt'.(id_kd).(kd_core).(kc_level) = 0 /\
                                   idt'.(id_ctrl).(ic_assump_level) = 0 /\
                                   inc_solve_post_state F_Added (assump_list_of idt'.(id_query))
                                     (opt_constraint_of idt'.(id_query)) 10 M_ext'
                                     (failed_fn_of N' idt'.(id_query)) idt'.(id_query).(iq_failed_con) /\
                                   (forall v, 1 <= v <= N' ->
                                      z_nth idt'.(id_kd).(kd_ext).(l_mvals) v 1 = 1 \/
                                      z_nth idt'.(id_kd).(kd_ext).(l_mvals) v 1 = -1) |] **
                                inc_activeR this 1 F_Added C_pending CB_pending idt')%I
                             with "[$Hmod $Hst Hk Hctrl_r Horig Hprot Hqry Hsc2 Hkst Hcore Hheur Hdb Hwatch Hocc Hext Hku0 Hclvl Hone Hneg Hmv Hv Hai Hokn HQ]");
                     [reflexivity | exact m_inc_commit_phases_in_tu | reflexivity | eexists; reflexivity | |].
                   --- intros Qm; iIntros "(Hst & (Hctrl & Horig & Hprot & Hqry & Hsc2 & Hkraw) & HQm)".
                       iApply (wp_inc_commit_phases_as_model this F_Added C_pending CB_pending idt2 Qm
                                 ltac:(rewrite Hkd2_eq; exact Hku1_f)
                                 ltac:(rewrite Hkd2_eq; exact Hlvl1_0)
                                 Hal1_0 Hcand2
                                 with "[$Hst $Hctrl $Horig $Hprot $Hqry $Hsc2 $Hkraw HQm]").
                         iSplitR; [iPureIntro; exact Hact2|].
                       iIntros (rp idt' Hp') "Hact' Hrp".
                       iApply ("HQm" with "[$Hact'] Hrp"); iPureIntro; rewrite Hkd2_eq in Hp'; exact Hp'.
                   --- iSplitL "Hk Hctrl_r Horig Hprot Hqry Hsc2 Hkst Hcore Hheur Hdb Hwatch Hocc Hext".
                       { unfold incCtrlR, kernel_rawR; rewrite Hkd2_eq; simpl; iFrame. }
                       iIntros "(%idt' & %Hp' & Hact')".
                       iApply (wp_block_return_int_r inc_tu _ _ _ _ 10 emp);
                         [reflexivity | reflexivity | intros ?; apply wp_op_int_ft; unfold int_bound; lia | iSplitR; [done|]].
                       iIntros (rp) "_ Hrp".
                       iApply Kseq_elim_ret_val.
                       iApply (Kdel_bool_elim okn_p ok_neg); [exact Logic.I | iFrame "Hokn"].
                       iApply (Kdel_int_elim ai_p _); [exact Logic.I | iFrame "Hai"].
                       iApply (Kdel_int_elim v_p _); [exact Logic.I | iFrame "Hv"].
                       iApply (Kdel_int_elim mv_p _); [exact Logic.I | iFrame "Hmv"].
                       iApply (Kdel_int_elim neg_p _); [exact Logic.I | iFrame "Hneg"].
                       iApply (Kdel_int_elim one_p _); [exact Logic.I | iFrame "Hone"].
                       iApply (Kdel_int_elim clvl_p _); [exact Logic.I | iFrame "Hclvl"].
                       iApply (Kdel_bool_elim ku0_p _); [exact Logic.I | iFrame "Hku0"].
                       iApply Kmeth_val_ret.
                       destruct Hp' as (Hc' & Ho' & Hp_p' & Hq' & Hsc' & Hh' & Hmv' & Hpu' & Hku' & Hlvl' & Hal' & Hpost' & Hmvals').
                       assert (Hpu0_f : idt.(id_ctrl).(ic_perm_unsat) = false) by (rewrite -Hc1_eq -Hc'; exact Hpu').
                       assert (Hac' : idt'.(id_ctrl).(ic_assump_conflict) = idt.(id_ctrl).(ic_assump_conflict))
                         by (rewrite Hc' Hc1_eq; reflexivity).
                       pose proof Hpost' as Hpost_copy.
                       destruct Hpost_copy as [[_ [_ [Hs_F [Hs_A Hs_C]]]] | [Hbad _]]; [|lia].
                       iApply ("HQ" $! rp 10 idt' with "[%] Hact' Hrp").
                       refine (conj (or_intror eq_refl) (conj (eq_trans Ho' Ho1_eq) (conj (eq_trans Hp_p' Hp1_eq)
                                (conj (eq_trans Hq' Hq1_eq) (conj (eq_trans Hh' Hh1_eq) (conj (eq_trans Hmv' Hmv1_eq)
                                (conj (eq_trans Hpu' (eq_sym Hpu0_f)) (conj Hac' (conj (eq_trans Hku' (eq_sym Hku_f))
                                (conj (fun _ => conj Hlvl' Hal') (conj (fun _ => conj Hlvl' Hal') _))))))))))).
                       intros _; exact (conj Hpu' (conj Hku' (conj Hlvl' (conj Hal' (conj Hs_F (conj Hs_A (conj Hs_C (conj Hpost' Hmvals')))))))).
                ** (* `ok_neg = false` -> Test 2: all-positive phase! *)
                   iIntros (_) "Hokn".
                   iEval (unfold incScratchR) in "Hsc2".
                   iDestruct "Hsc2" as "(Hrc & Hrng & Hnr & Hplm & Hpwk & Hpdm & Hpbp & Hpgt & Hpg1 & Hpg2 & Hpg3 & Hllm & Hlwk & Hldm & Hlbp & Hlgt & Hlg1 & Hlg2 & Hlg3)".
                   iAssert ScRest with "[Hrc Hrng Hnr Hplm Hpwk Hpdm Hpgt Hpg1 Hpg2 Hpg3 Hllm Hlwk Hldm Hlgt Hlg1 Hlg2 Hlg3]" as "Hscr"; [unfold ScRest; iFrame|].
                   (* `v = 1;` *)
                   iStep (wp_stmt_set_local_const inc_tu _ "v"%pstring) with "Hv";
                     [exact cadical_inc_tu_cpp17 | reflexivity | exact int_bound_1 |].
                   iIntros "Hv".
                   set (Inv_t2 := fun rem : nat =>
                     (Exists (v : Z) (bphs : list Z),
                        [| 1 <= v <= N + 1 /\
                           rem = Z.to_nat (N + 1 - v) /\
                           Z.of_nat (length bphs) = N + 1 /\
                           List.Forall (fun x => x = -1 \/ x = 1) bphs |] **
                        denoteModule inc_tu **
                        this |-> structR inc_cls 1$m **
                        this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt1.(id_ctrl).(ic_kp)) **
                        idt1.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                        coreR idt1.(id_ctrl).(ic_kp) 1 idt1.(id_kd).(kd_core) **
                        this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt1.(id_scratch).(p_bphs)) **
                        int_arrR 1 idt1.(id_scratch).(p_bphs) bphs **
                        one_p |-> primR Tint 1$m (Vint 1) **
                        neg_p |-> primR Tint 1$m (Vint (-1)) **
                        mv_p  |-> primR Tint 1$m (Vint N) **
                        v_p   |-> primR Tint 1$m (Vint v))%I).
                   set (Post_t2 :=
                     (Exists bphs : list Z,
                        [| Z.of_nat (length bphs) = N + 1 /\
                           List.Forall (fun x => x = -1 \/ x = 1) bphs |] **
                        this |-> structR inc_cls 1$m **
                        this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt1.(id_ctrl).(ic_kp)) **
                        idt1.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                        coreR idt1.(id_ctrl).(ic_kp) 1 idt1.(id_kd).(kd_core) **
                        this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt1.(id_scratch).(p_bphs)) **
                        int_arrR 1 idt1.(id_scratch).(p_bphs) bphs **
                        one_p |-> primR Tint 1$m (Vint 1) **
                        neg_p |-> primR Tint 1$m (Vint (-1)) **
                        mv_p  |-> primR Tint 1$m (Vint N) **
                        v_p   |-> primR Tint 1$m (Vint (N + 1)))%I).
                   iApply (wp_block_while_brk _ _ _ _ _ Inv_t2 Post_t2 (Z.to_nat N)).
                   --- unfold Inv_t2, Post_t2.
                       iIntros "(%v & %bphs & (%Hv_b & %Hrem0 & %Hlen_b & %Hfa_b) & #Hmod & Hst & Hk & Hkst & Hcore & Hpbp & Hlbp & Hone & Hneg & Hmv & Hv)".
                       assert (v = N + 1) by lia; subst v.
                       assert (HN1_ib : int_bound (N + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                       iApply (wp_cmp_locals inc_tu _ Ble "v"%pstring "mv"%pstring v_p mv_p 1 1 (N + 1) N false
                                 with "[$Hv $Hmv Hst Hk Hkst Hcore Hpbp Hlbp Hone Hneg]");
                         [reflexivity | reflexivity | exact HN1_ib | exact HN_ib | solve_cmp |].
                       iIntros (ft2 Hft2) "[Hv Hmv]"; iSplitR; [iPureIntro; exact (conj eq_refl Hft2)|].
                       iExists bphs; iFrame; iPureIntro; exact (conj Hlen_b Hfa_b).
                   --- intros n2; unfold Inv_t2, Post_t2.
                       iIntros "(%v & %bphs & (%Hv_b & %HremS & %Hlen_b & %Hfa_b) & #Hmod & Hst & Hk & Hkst & Hcore & Hpbp & Hlbp & Hone & Hneg & Hmv & Hv)".
                       assert (Hv_le : v <= N) by lia.
                       assert (Hv_ib : int_bound v) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                       assert (Hv1_ib : int_bound (v + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                       assert (Hvlit : CdclModel.valid_lit_n idt1.(id_kd).(kd_core).(kc_max_var) v) by (unfold CdclModel.valid_lit_n; fold N; lia).
                       destruct (cwf_vals_sym _ _ Hcwf1 v Hvlit) as [Hvv_tri _].
                       assert (Hvv_ib : int_bound (assign_of_core idt1.(id_kd).(kd_core) v)) by (unfold int_bound; lia).
                       iApply (wp_cmp_locals inc_tu _ Ble "v"%pstring "mv"%pstring v_p mv_p 1 1 v N true
                                 with "[$Hv $Hmv Hst Hk Hkst Hcore Hpbp Hlbp Hone Hneg]");
                         [reflexivity | reflexivity | exact Hv_ib | exact HN_ib | solve_cmp |].
                       iIntros (ft2 Hft2) "[Hv Hmv]"; iExists true; iSplitR; [iPureIntro; exact (conj eq_refl Hft2)|].
                       iStep sl_wp_decl_k_val with "Hmod Hk Hst Hkst Hcore Hv";
                         [discriminate | reflexivity | reflexivity | exact Hcwf1 | exact Hvlit |].
                       iIntros (vv_p) "Hk Hst Hkst Hcore Hv Hvv".
                       destruct (lookup_lt_is_Some_2 bphs (Z.to_nat v)) as [old_bp Hold_bp]; [lia|].
                       iApply (wp_block_if_seq_r inc_tu _ _ _ _ _ _ (bool_decide (assign_of_core idt1.(id_kd).(kd_core) v < 0))
                                 (vv_p |-> primR Tint 1$m (Vint (assign_of_core idt1.(id_kd).(kd_core) v)))
                                 with "[$Hvv Hst Hk Hkst Hcore Hpbp Hlbp Hone Hneg Hmv Hv]");
                         [intros ?; apply (wp_cmp_local_const inc_tu _ Blt "vv"%pstring vv_p 1 _ 0);
                            [reflexivity | exact Hvv_ib | exact int_bound_0 | solve_cmp] |].
                       iSplit.
                       +++ iIntros (_) "Hvv".
                           iStep (wp_stmt_set_arr_vars_inc inc_tu _ inc_cls "best_phase_buf"%pstring "v"%pstring "neg_one"%pstring)
                             with "Hpbp Hlbp Hst Hv Hneg";
                             [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hold_bp |].
                           iIntros "Hpbp Hlbp Hst Hv Hneg"; iApply wp_block_nil; iApply Kseq_elim_normal.
                           iStep (wp_stmt_op_local_const inc_tu _ "v"%pstring Badd _ _ v_p v 1 (v + 1)) with "Hv";
                             [exact cadical_inc_tu_cpp17 | reflexivity | exact Hv_ib | exact int_bound_1 | exact Hv1_ib | reflexivity |].
                           iIntros "Hv"; iApply wp_block_nil.
                           iApply (Kdel_int_elim vv_p _); [exact Logic.I | iFrame "Hvv"].
                           iApply Kloop_brk_normal; iNext; unfold Inv_t2; iExists (v + 1), (<[Z.to_nat v := -1]> bphs); iFrame "Hmod Hst Hk Hkst Hcore Hpbp Hlbp Hone Hneg Hmv Hv".
                           iPureIntro; split; [lia | split; [lia | split; [rewrite length_insert; exact Hlen_b | apply Forall_insert_Z; [exact Hfa_b | left; reflexivity]]]].
                       +++ iIntros (_) "Hvv".
                           iStep (wp_stmt_set_arr_vars_inc inc_tu _ inc_cls "best_phase_buf"%pstring "v"%pstring "one"%pstring)
                             with "Hpbp Hlbp Hst Hv Hone";
                             [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hold_bp |].
                           iIntros "Hpbp Hlbp Hst Hv Hone"; iApply wp_block_nil; iApply Kseq_elim_normal.
                           iStep (wp_stmt_op_local_const inc_tu _ "v"%pstring Badd _ _ v_p v 1 (v + 1)) with "Hv";
                             [exact cadical_inc_tu_cpp17 | reflexivity | exact Hv_ib | exact int_bound_1 | exact Hv1_ib | reflexivity |].
                           iIntros "Hv"; iApply wp_block_nil.
                           iApply (Kdel_int_elim vv_p _); [exact Logic.I | iFrame "Hvv"].
                           iApply Kloop_brk_normal; iNext; unfold Inv_t2; iExists (v + 1), (<[Z.to_nat v := 1]> bphs); iFrame "Hmod Hst Hk Hkst Hcore Hpbp Hlbp Hone Hneg Hmv Hv".
                           iPureIntro; split; [lia | split; [lia | split; [rewrite length_insert; exact Hlen_b | apply Forall_insert_Z; [exact Hfa_b | right; reflexivity]]]].
                   --- iSplitR "Hctrl_r Horig Hprot Hqry Hscr Hheur Hdb Hwatch Hocc Hext Hku0 Hclvl Hai Hokn HQ".
                       +++ unfold Inv_t2; iExists 1, bphs2; iFrame "Hmod Hst Hk Hkst Hcore Hpbp Hlbp Hone Hneg Hmv Hv".
                           iPureIntro; exact (conj (ltac:(lia)) (conj (ltac:(lia)) (conj Hlen2 Hfa2))).
                       +++ unfold Post_t2; iIntros "(%bphs3 & (%Hlen3 & %Hfa3) & Hst & Hk & Hkst & Hcore & Hpbp & Hlbp & Hone & Hneg & Hmv & Hv)".
                           (* `ai = 0; while (ai < num_assumptions) { ... }` *)
                           iStep (wp_stmt_set_local_const inc_tu _ "ai"%pstring) with "Hai";
                             [exact cadical_inc_tu_cpp17 | reflexivity | exact int_bound_0 |].
                           iIntros "Hai".
                           iApply (wp_set_lucky_assump_phases _ _ _ this idt1.(id_ctrl).(ic_kp) idt1.(id_scratch).(p_bphs)
                                     one_p neg_p ai_p 1 1 1 1 1 1 1 N _ idt1.(id_query) bphs3
                                     with "[$Hmod $Hk $Hst $Hkst $Hqry $Hpbp $Hlbp $Hone $Hneg $Hai Hctrl_r Horig Hprot Hscr Hcore Hheur Hdb Hwatch Hocc Hext Hku0 Hclvl Hmv Hv Hokn HQ]");
                             [reflexivity | reflexivity | reflexivity | reflexivity | exact HN1 | exact Hqry1 | exact Hlen3 | exact Hfa3 |].
                           iIntros (bphs4 [Hlen4 Hfa4]) "Hk Hst Hkst Hqry Hpbp Hlbp Hone Hneg Hai".
                           set (sc4 := scratch_set_bphs idt1.(id_scratch) bphs4).
                           set (idt4 := idt_set_vphase_scratch idt1 idt1.(id_kd).(kd_core).(l_vphase) sc4).
                           assert (Hact4 : IncActiveInv F_Added C_pending CB_pending idt4).
                           { apply active_set_vphase_scratch_preserves_inv;
                               [exact Hact1 | exact (cwf_len_vphase _ _ Hcwf1) | exact (cwf_ib_vphase _ _ Hcwf1) |
                                exact (scratch_set_bphs_wf N _ bphs4 Hscwf1 Hlen4 Hfa4)]. }
                           assert (Hkd4_eq : idt4.(id_kd) = idt1.(id_kd))
                             by (unfold idt4, idt_set_vphase_scratch; rewrite Hc2_id; destruct idt1.(id_kd); reflexivity).
                           iDestruct "Hscr" as "(Hrc & Hrng & Hnr & Hplm & Hpwk & Hpdm & Hpgt & Hpg1 & Hpg2 & Hpg3 & Hllm & Hlwk & Hldm & Hlgt & Hlg1 & Hlg2 & Hlg3)".
                           iAssert (incScratchR this 1 sc4)
                             with "[Hrc Hrng Hnr Hplm Hpwk Hpdm Hpbp Hpgt Hpg1 Hpg2 Hpg3 Hllm Hlwk Hldm Hlbp Hlgt Hlg1 Hlg2 Hlg3]"
                             as "Hsc4"; [unfold incScratchR, sc4, scratch_set_bphs; simpl; iFrame|].
                           (* `bool ok_pos = check_candidate_phases_sat();` *)
                           iApply (wp_decl_inc_mcall0_bool _ "ok_pos"%pstring fn_inc_check_cand_sat m_inc_check_cand_sat _ _
                                     this 1
                                     (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt1.(id_ctrl).(ic_kp)) **
                                      idt1.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                                      coreR idt1.(id_ctrl).(ic_kp) 1 idt1.(id_kd).(kd_core) **
                                      dbR idt1.(id_ctrl).(ic_kp) 1 idt1.(id_kd).(kd_db) **
                                      incQueryR this 1 idt1.(id_query) **
                                      incScratchR this 1 sc4)
                                     (fun ok_pos =>
                                        [| ok_pos = true -> cand_phases_sat idt1.(id_kd) idt1.(id_query) bphs4 |] **
                                        this |-> structR inc_cls 1$m **
                                        this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt1.(id_ctrl).(ic_kp)) **
                                        idt1.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                                        coreR idt1.(id_ctrl).(ic_kp) 1 idt1.(id_kd).(kd_core) **
                                        dbR idt1.(id_ctrl).(ic_kp) 1 idt1.(id_kd).(kd_db) **
                                        incQueryR this 1 idt1.(id_query) **
                                        incScratchR this 1 sc4)%I
                                     with "[$Hmod $Hst $Hk $Hkst $Hcore $Hdb $Hqry $Hsc4 Hctrl_r Horig Hprot Hheur Hwatch Hocc Hext Hku0 Hclvl Hone Hneg Hmv Hv Hai Hokn HQ]");
                             [reflexivity | exact m_inc_check_cand_sat_in_tu | reflexivity | eexists; reflexivity | |].
                           *** intros Qm; iIntros "(Hst & (Hk & Hkst & Hcore & Hdb & Hqry & Hsc4) & HQm)".
                               iApply (wp_inc_check_candidate_phases_sat_raw
                                         this idt1.(id_ctrl).(ic_kp) 1 1 1 1 1 1 1
                                         (uvar_fn_of N idt1.(id_prot)) idt1.(id_kd) idt1.(id_query) sc4 Qm
                                         Hcwf1 (kinv_db _ _ (iai_kernel _ _ _ _ Hact1)) Hqry1
                                         (scratch_set_bphs_wf N _ bphs4 Hscwf1 Hlen4 Hfa4)
                                         with "[$Hst $Hk $Hkst $Hcore $Hdb $Hqry $Hsc4 HQm]").
                               iIntros (rp res Hres) "Hst Hk Hkst Hcore Hdb Hqry Hsc4 Hrp".
                               iApply ("HQm" $! rp res with "[$Hst $Hk $Hkst $Hcore $Hdb $Hqry $Hsc4] Hrp"); iPureIntro; exact Hres.
                           *** iIntros (okp_p ok_pos) "(%Hok_pos & Hst & Hk & Hkst & Hcore & Hdb & Hqry & Hsc4) Hokp".
                               (* `if (ok_pos) { commit_phases_as_model(); return 10; } return 0;` *)
                               iApply (wp_block_if_then_r inc_tu _ _ _ _ _ ok_pos
                                         (okp_p |-> primR Tbool 1$m (Vbool ok_pos))
                                         with "[$Hokp Hst Hk Hctrl_r Horig Hprot Hqry Hsc4 Hkst Hcore Hheur Hdb Hwatch Hocc Hext Hku0 Hclvl Hone Hneg Hmv Hv Hai Hokn HQ]");
                                 [intros ?; apply wp_op_local_bool_only; reflexivity |].
                               iSplit.
                               ---- iIntros (Hokp_t) "Hokp".
                                    pose proof (Hok_pos Hokp_t) as Hcand4; rewrite -Hkd4_eq in Hcand4.
                                    iApply (wp_stmt_inc_mcall0_void _ fn_inc_commit_phases m_inc_commit_phases _ _ this 1
                                              (incCtrlR this 1 idt4.(id_ctrl) ** incOrigR this 1 idt4.(id_orig) **
                                               incProtR this 1 idt4.(id_prot) ** incQueryR this 1 idt4.(id_query) **
                                               incScratchR this 1 idt4.(id_scratch) **
                                               kernel_rawR idt4.(id_ctrl).(ic_kp) 1 idt4.(id_kd))
                                              (Exists idt' : IncData,
                                                 let N' := idt'.(id_kd).(kd_core).(kc_max_var) in
                                                 let M_ext' := model_of_ext N' idt'.(id_kd).(kd_ext) in
                                                 [| idt'.(id_ctrl) = idt4.(id_ctrl) /\
                                                    idt'.(id_orig) = idt4.(id_orig) /\
                                                    idt'.(id_prot) = idt4.(id_prot) /\
                                                    idt'.(id_query) = idt4.(id_query) /\
                                                    idt'.(id_scratch) = idt4.(id_scratch) /\
                                                    idt'.(id_kd).(kd_heur) = idt4.(id_kd).(kd_heur) /\
                                                    N' = N /\
                                                    idt'.(id_ctrl).(ic_perm_unsat) = false /\
                                                    idt'.(id_kd).(kd_core).(kc_unsat) = false /\
                                                    idt'.(id_kd).(kd_core).(kc_level) = 0 /\
                                                    idt'.(id_ctrl).(ic_assump_level) = 0 /\
                                                    inc_solve_post_state F_Added (assump_list_of idt'.(id_query))
                                                      (opt_constraint_of idt'.(id_query)) 10 M_ext'
                                                      (failed_fn_of N' idt'.(id_query)) idt'.(id_query).(iq_failed_con) /\
                                                    (forall v, 1 <= v <= N' ->
                                                       z_nth idt'.(id_kd).(kd_ext).(l_mvals) v 1 = 1 \/
                                                       z_nth idt'.(id_kd).(kd_ext).(l_mvals) v 1 = -1) |] **
                                                 inc_activeR this 1 F_Added C_pending CB_pending idt')%I
                                              with "[$Hmod $Hst Hk Hctrl_r Horig Hprot Hqry Hsc4 Hkst Hcore Hheur Hdb Hwatch Hocc Hext Hku0 Hclvl Hone Hneg Hmv Hv Hai Hokn Hokp HQ]");
                                      [reflexivity | exact m_inc_commit_phases_in_tu | reflexivity | eexists; reflexivity | |].
                                    ++++ intros Qm; iIntros "(Hst & (Hctrl & Horig & Hprot & Hqry & Hsc4 & Hkraw) & HQm)".
                                         iApply (wp_inc_commit_phases_as_model this F_Added C_pending CB_pending idt4 Qm
                                                   ltac:(rewrite Hkd4_eq; exact Hku1_f)
                                                   ltac:(rewrite Hkd4_eq; exact Hlvl1_0)
                                                   Hal1_0 Hcand4
                                                   with "[$Hst $Hctrl $Horig $Hprot $Hqry $Hsc4 $Hkraw HQm]").
                                           iSplitR; [iPureIntro; exact Hact4|].
                                         iIntros (rp idt' Hp') "Hact' Hrp".
                                         iApply ("HQm" with "[$Hact'] Hrp"); iPureIntro; rewrite Hkd4_eq in Hp'; exact Hp'.
                                    ++++ iSplitL "Hk Hctrl_r Horig Hprot Hqry Hsc4 Hkst Hcore Hheur Hdb Hwatch Hocc Hext".
                                         { unfold incCtrlR, kernel_rawR; rewrite Hkd4_eq; simpl; iFrame. }
                                         iIntros "(%idt' & %Hp' & Hact')".
                                         iApply (wp_block_return_int_r inc_tu _ _ _ _ 10 emp);
                                           [reflexivity | reflexivity | intros ?; apply wp_op_int_ft; unfold int_bound; lia | iSplitR; [done|]].
                                         iIntros (rp) "_ Hrp".
                                         iApply Kseq_elim_ret_val.
                                         iApply (Kdel_bool_elim okp_p ok_pos); [exact Logic.I | iFrame "Hokp"].
                                         iApply (Kdel_bool_elim okn_p ok_neg); [exact Logic.I | iFrame "Hokn"].
                                         iApply (Kdel_int_elim ai_p _); [exact Logic.I | iFrame "Hai"].
                                         iApply (Kdel_int_elim v_p _); [exact Logic.I | iFrame "Hv"].
                                         iApply (Kdel_int_elim mv_p _); [exact Logic.I | iFrame "Hmv"].
                                         iApply (Kdel_int_elim neg_p _); [exact Logic.I | iFrame "Hneg"].
                                         iApply (Kdel_int_elim one_p _); [exact Logic.I | iFrame "Hone"].
                                         iApply (Kdel_int_elim clvl_p _); [exact Logic.I | iFrame "Hclvl"].
                                         iApply (Kdel_bool_elim ku0_p _); [exact Logic.I | iFrame "Hku0"].
                                         iApply Kmeth_val_ret.
                                         destruct Hp' as (Hc' & Ho' & Hp_p' & Hq' & Hsc' & Hh' & Hmv' & Hpu' & Hku' & Hlvl' & Hal' & Hpost' & Hmvals').
                                         assert (Hpu0_f : idt.(id_ctrl).(ic_perm_unsat) = false) by (rewrite -Hc1_eq -Hc'; exact Hpu').
                                         assert (Hac' : idt'.(id_ctrl).(ic_assump_conflict) = idt.(id_ctrl).(ic_assump_conflict))
                                           by (rewrite Hc' Hc1_eq; reflexivity).
                                         pose proof Hpost' as Hpost_copy.
                                         destruct Hpost_copy as [[_ [_ [Hs_F [Hs_A Hs_C]]]] | [Hbad _]]; [|lia].
                                         iApply ("HQ" $! rp 10 idt' with "[%] Hact' Hrp").
                                         refine (conj (or_intror eq_refl) (conj (eq_trans Ho' Ho1_eq) (conj (eq_trans Hp_p' Hp1_eq)
                                                  (conj (eq_trans Hq' Hq1_eq) (conj (eq_trans Hh' Hh1_eq) (conj (eq_trans Hmv' Hmv1_eq)
                                                  (conj (eq_trans Hpu' (eq_sym Hpu0_f)) (conj Hac' (conj (eq_trans Hku' (eq_sym Hku_f))
                                                  (conj (fun _ => conj Hlvl' Hal') (conj (fun _ => conj Hlvl' Hal') _))))))))))).
                                         intros _; exact (conj Hpu' (conj Hku' (conj Hlvl' (conj Hal' (conj Hs_F (conj Hs_A (conj Hs_C (conj Hpost' Hmvals')))))))).
                               ---- (* `ok_pos = false` -> `return 0;` *)
                                    iIntros (_) "Hokp".
                                    iApply (wp_block_return_int_r inc_tu _ _ _ _ 0 emp);
                                      [reflexivity | reflexivity | intros ?; apply wp_op_int_ft; exact int_bound_0 | iSplitR; [done|]].
                                    iIntros (rp) "_ Hrp".
                                    iApply (Kdel_bool_elim okp_p ok_pos); [exact Logic.I | iFrame "Hokp"].
                                    iApply (Kdel_bool_elim okn_p ok_neg); [exact Logic.I | iFrame "Hokn"].
                                    iApply (Kdel_int_elim ai_p _); [exact Logic.I | iFrame "Hai"].
                                    iApply (Kdel_int_elim v_p _); [exact Logic.I | iFrame "Hv"].
                                    iApply (Kdel_int_elim mv_p _); [exact Logic.I | iFrame "Hmv"].
                                    iApply (Kdel_int_elim neg_p _); [exact Logic.I | iFrame "Hneg"].
                                    iApply (Kdel_int_elim one_p _); [exact Logic.I | iFrame "Hone"].
                                    iApply (Kdel_int_elim clvl_p _); [exact Logic.I | iFrame "Hclvl"].
                                    iApply (Kdel_bool_elim ku0_p _); [exact Logic.I | iFrame "Hku0"].
                                    iApply Kmeth_val_ret.
                                    iAssert (inc_activeR this 1 F_Added C_pending CB_pending idt4)
                                      with "[Hst Hk Hctrl_r Horig Hprot Hqry Hsc4 Hkst Hcore Hheur Hdb Hwatch Hocc Hext]"
                                      as "Hact4_r".
                                    { unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR; rewrite Hkd4_eq; simpl.
                                      iFrame. iPureIntro; exact Hact4. }
                                    iApply ("HQ" $! rp 0 idt4 with "[%] Hact4_r Hrp").
                                    cbv zeta; rewrite Hkd4_eq; simpl;
                                    rewrite Hc1_eq Ho1_eq Hp1_eq Hq1_eq Hh1_eq Hmv1_eq Hku1_f Hku_f Hlvl1_0.
                                    refine (conj (or_introl eq_refl) (conj eq_refl (conj eq_refl (conj eq_refl
                                             (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                                             (conj (fun _ => conj eq_refl Hal0) (conj (fun _ => conj eq_refl Hal0)
                                             (fun Hbad => _)))))))))))); lia.
  Qed.

  (** 5.2 `IncrementalKernel::warmup_round()` (`void`): *)
  Theorem wp_inc_warmup_round
      (this : ptr)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (Q : ptr -> epred) :
    inc_activeR this 1 F_Added C_pending CB_pending idt **
    (Forall (rp : ptr) (idt' : IncData),
       [| idt'.(id_ctrl)  = idt.(id_ctrl) /\
          idt'.(id_orig)  = idt.(id_orig) /\
          idt'.(id_prot)  = idt.(id_prot) /\
          idt'.(id_query) = idt.(id_query) /\
          idt'.(id_kd).(kd_heur) = idt.(id_kd).(kd_heur) /\
          idt'.(id_kd).(kd_core).(kc_max_var) = idt.(id_kd).(kd_core).(kc_max_var) /\
          idt'.(id_kd).(kd_core).(kc_unsat)   = idt.(id_kd).(kd_core).(kc_unsat) /\
          idt'.(id_kd).(kd_core).(kc_level)   = idt.(id_kd).(kd_core).(kc_level) /\
          idt'.(id_scratch).(is_rephase_count) = idt.(id_scratch).(is_rephase_count) /\
          idt'.(id_scratch).(is_next_rephase)  = idt.(id_scratch).(is_next_rephase) |] -*
       inc_activeR this 1 F_Added C_pending CB_pending idt' -*
       rp |-> primR Tvoid 1$m Vvoid -*
       Q rp)
    |-- wp_method inc_tu m_inc_warmup [this] Q.
  Proof.
    unfold m_inc_warmup.
    apply wp_method_block0; [reflexivity|].
    iIntros "(#Hmod & [Hraw %Hact] & HQ)".
    set (c0  := idt.(id_kd).(kd_core)).
    set (db  := idt.(id_kd).(kd_db)).
    set (sc0 := idt.(id_scratch)).
    set (N   := c0.(kc_max_var)).
    pose proof (iai_kernel _ _ _ _ Hact) as Hkinv.
    pose proof (kinv_core _ _ Hkinv) as Hcwf0; fold c0 db in Hcwf0.
    pose proof (kinv_db _ _ Hkinv)   as Hdbwf; fold c0 N db in Hdbwf.
    pose proof (iai_scratch _ _ _ _ Hact) as Hscwf0; fold c0 N sc0 in Hscwf0.
    pose proof (cwf_vars_bnd _ _ Hcwf0) as HN; fold N in HN.
    pose proof (cwf_len_vphase _ _ Hcwf0) as Hlvp0_len; fold N in Hlvp0_len.
    pose proof (cwf_ib_vphase _ _ Hcwf0)  as Hlvp0_fa.
    pose proof (iswf_len_bphs _ _ Hscwf0) as Hbphs0_len.
    pose proof (iswf_ib_bphs _ _ Hscwf0)  as Hbphs0_fa.
    pose proof (dbwf_cnt_bnd   _ _ _ Hdbwf) as Hnc_bnd.
    pose proof (dbwf_ccap_bnd _ _ _ Hdbwf) as Hccap_bnd.
    pose proof (dbwf_lcnt_bnd _ _ _ Hdbwf) as Hnl_bnd.
    pose proof (dbwf_lcap_bnd _ _ _ Hdbwf) as Hlcap_bnd.
    pose proof (dbwf_len_off  _ _ _ Hdbwf) as Hloff_len.
    pose proof (dbwf_len_len  _ _ _ Hdbwf) as Hllen_len.
    pose proof (dbwf_len_garb _ _ _ Hdbwf) as Hlgarb_len.
    pose proof (dbwf_len_lits _ _ _ Hdbwf) as Hllits_len.
    assert (HN_ib  : int_bound N) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    assert (Hm1_ib : int_bound (-1)) by (unfold int_bound; lia).
    assert (Hnc_ib : int_bound db.(kdb_num_clauses)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
    iEval (unfold inc_rawR, incCtrlR, kernel_rawR, coreR) in "Hraw".
    iDestruct "Hraw" as "(Hst & (Hk & Hctrl_r) & Horig & Hprot & Hqry & Hsc & (Hkst & (Hm & Hku & Hcore_r) & Hheur & Hdb & Hwatch & Hocc & Hext))".
    (* `bool ku0 = k->unsat; if (ku0) { return; }` *)
    iStep wp_decl_k_field_bool with "Hk Hst Hkst Hku"; [reflexivity|].
    iIntros (ku0_p) "Hk Hst Hkst Hku Hku0".
    iApply (wp_block_if_then_r inc_tu _ _ _ _ _ c0.(kc_unsat)
              (ku0_p |-> primR Tbool 1$m (Vbool c0.(kc_unsat)))
              with "[$Hku0 Hst Hk Hctrl_r Horig Hprot Hqry Hsc Hkst Hm Hku Hcore_r Hheur Hdb Hwatch Hocc Hext HQ]");
      [intros ?; apply wp_op_local_bool_only; reflexivity |].
    iSplit.
    - iIntros (_) "Hku0".
      iApply wp_block_return_void; [reflexivity|].
      iApply Kseq_elim_ret_void.
      iApply (Kdel_bool_elim ku0_p _); [exact Logic.I | iFrame "Hku0"].
      iApply Kmeth_void_ret_direct; iIntros (rp) "Hrp".
      iApply ("HQ" $! rp idt with "[%] [$Hst $Hk $Hctrl_r $Horig $Hprot $Hqry $Hsc $Hkst $Hm $Hku $Hcore_r $Hheur $Hdb $Hwatch $Hocc $Hext] Hrp");
        [repeat split | iPureIntro; exact Hact].
    - iIntros (_) "Hku0".
      (* `int one = 1; int neg_one = -1; int mv = k->max_var; int v = 1;` *)
      iApply (wp_decl_int_const inc_tu _ "one"%pstring); [exact int_bound_1|].
      iIntros (one_p) "Hone".
      iApply (wp_decl_int_neg_const inc_tu _ "neg_one"%pstring); [exact int_bound_1 | exact Hm1_ib |].
      iIntros (neg_p) "Hneg".
      iStep wp_decl_k_field_int with "Hk Hst Hkst Hm"; [reflexivity|].
      iIntros (mv_p) "Hk Hst Hkst Hm Hmv".
      iAssert (coreR idt.(id_ctrl).(ic_kp) 1 c0) with "[Hm Hku Hcore_r]" as "Hcore"; [unfold coreR; iFrame|].
      iApply (wp_decl_int_const inc_tu _ "v"%pstring); [exact int_bound_1|].
      iIntros (v_p) "Hv".
      iEval (unfold incScratchR) in "Hsc".
      iDestruct "Hsc" as "(Hrc & Hrng & Hnr & Hplm & Hpwk & Hpdm & Hpbp & Hpgt & Hpg1 & Hpg2 & Hpg3 & Hllm & Hlwk & Hldm & Hlbp & Hlgt & Hlg1 & Hlg2 & Hlg3)".
      set (ScRest :=
        (this ,, _field (Field inc_cls (field_name.Id "rephase_count"%pstring)) |-> primR Tint 1$m (Vint sc0.(is_rephase_count)) **
         this ,, _field (Field inc_cls (field_name.Id "walk_rng"%pstring)) |-> primR Tint 1$m (Vint sc0.(is_walk_rng)) **
         this ,, _field (Field inc_cls (field_name.Id "next_rephase"%pstring)) |-> primR Tint 1$m (Vint sc0.(is_next_rephase)) **
         this ,, _field (Field inc_cls (field_name.Id "lit_mark_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_lmark)) **
         this ,, _field (Field inc_cls (field_name.Id "work_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_work)) **
         this ,, _field (Field inc_cls (field_name.Id "dom_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_dom)) **
         this ,, _field (Field inc_cls (field_name.Id "gate_type_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_gt)) **
         this ,, _field (Field inc_cls (field_name.Id "gate_in1_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_g1)) **
         this ,, _field (Field inc_cls (field_name.Id "gate_in2_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_g2)) **
         this ,, _field (Field inc_cls (field_name.Id "gate_in3_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_g3)) **
         int_arrR 1 sc0.(p_lmark) sc0.(l_lmark) **
         int_arrR 1 sc0.(p_work) sc0.(l_work) **
         int_arrR 1 sc0.(p_dom) sc0.(l_dom) **
         int_arrR 1 sc0.(p_gt) sc0.(l_gt) **
         int_arrR 1 sc0.(p_g1) sc0.(l_g1) **
         int_arrR 1 sc0.(p_g2) sc0.(l_g2) **
         int_arrR 1 sc0.(p_g3) sc0.(l_g3))%I).
      iAssert ScRest with "[Hrc Hrng Hnr Hplm Hpwk Hpdm Hpgt Hpg1 Hpg2 Hpg3 Hllm Hlwk Hldm Hlgt Hlg1 Hlg2 Hlg3]" as "Hscr"; [unfold ScRest; iFrame|].
      (* Shared phase-init loop `while (v <= mv)`: *)
      iApply (wp_init_bphs_from_val_vphase _ _ _ this idt.(id_ctrl).(ic_kp) sc0.(p_bphs)
                one_p neg_p mv_p v_p 1 1 1 1 1 1 1 1 db.(kdb_num_clauses) c0 sc0.(l_bphs)
                with "[$Hmod $Hk $Hst $Hkst $Hcore $Hpbp $Hlbp $Hone $Hneg $Hmv $Hv Hctrl_r Horig Hprot Hqry Hscr Hheur Hdb Hwatch Hocc Hext Hku0 HQ]");
        [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity |
         exact Hcwf0 | exact Hbphs0_len | exact Hbphs0_fa |].
      iIntros (bphs1 [Hlen1 Hfa1]) "Hk Hst Hkst Hcore Hpbp Hlbp Hone Hneg Hmv Hv".
      (* `int nc = k->num_clauses; int cid = 0; while (cid < nc) { ... }` *)
      iEval (unfold dbR) in "Hdb".
      iDestruct "Hdb" as "(Hnc_f & Hccap & Hnl_f & Hlcap & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hpremap & Hpdl & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlremap & Hldl)".
      iStep wp_decl_k_field_int with "Hk Hst Hkst Hnc_f"; [reflexivity|].
      iIntros (nc_p) "Hk Hst Hkst Hnc_f Hnc".
      iApply (wp_decl_int_const inc_tu _ "cid"%pstring); [exact int_bound_0|].
      iIntros (cid_p) "Hcid".
      set (DbRest :=
        (idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "num_clauses"%pstring)) |-> primR Tint 1$m (Vint db.(kdb_num_clauses)) **
         idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "clause_cap"%pstring)) |-> primR Tint 1$m (Vint db.(kdb_clause_cap)) **
         idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "num_lits"%pstring)) |-> primR Tint 1$m (Vint db.(kdb_num_lits)) **
         idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "lits_cap"%pstring)) |-> primR Tint 1$m (Vint db.(kdb_lits_cap)) **
         idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "cl_red"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_red)) **
         idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "cl_glue"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_glue)) **
         idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "cl_pos"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_pos)) **
         idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "remap_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_remap)) **
         int_arrR 1 db.(p_cl_red) db.(l_cl_red) **
         int_arrR 1 db.(p_cl_glue) db.(l_cl_glue) **
         int_arrR 1 db.(p_cl_pos) db.(l_cl_pos) **
         int_arrR 1 db.(p_remap) db.(l_remap))%I).
      iAssert DbRest with "[Hnc_f Hccap Hnl_f Hlcap Hpred Hpglue Hppos Hpremap Hlred Hlglue Hlpos Hlremap]" as "Hdb_r"; [unfold DbRest; iFrame|].
      set (Inv_cid := fun rem : nat =>
        (Exists (cid : Z) (bphs : list Z) (l_vp : list Z),
           [| 0 <= cid <= db.(kdb_num_clauses) /\
              rem = Z.to_nat (db.(kdb_num_clauses) - cid) /\
              Z.of_nat (length bphs) = N + 1 /\
              List.Forall (fun x => x = -1 \/ x = 1) bphs /\
              Z.of_nat (length l_vp) = N + 1 /\
              List.Forall (fun x => x = -1 \/ x = 1) l_vp |] **
           denoteModule inc_tu **
           this |-> structR inc_cls 1$m **
           this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
           idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
           coreR idt.(id_ctrl).(ic_kp) 1 (core_set_vphase c0 l_vp) **
           idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "cl_off"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_off)) **
           idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "cl_len"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_len)) **
           idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "cl_garb"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_garb)) **
           idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "db_lits"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_db_lits)) **
           int_arrR 1 db.(p_cl_off) db.(l_cl_off) **
           int_arrR 1 db.(p_cl_len) db.(l_cl_len) **
           int_arrR 1 db.(p_cl_garb) db.(l_cl_garb) **
           int_arrR 1 db.(p_db_lits) db.(l_db_lits) **
           this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_bphs)) **
           int_arrR 1 sc0.(p_bphs) bphs **
           one_p |-> primR Tint 1$m (Vint 1) **
           neg_p |-> primR Tint 1$m (Vint (-1)) **
           nc_p  |-> primR Tint 1$m (Vint db.(kdb_num_clauses)) **
           cid_p |-> primR Tint 1$m (Vint cid))%I).
      set (Post_cid :=
        (Exists (bphs' : list Z) (l_vp' : list Z),
           [| Z.of_nat (length bphs') = N + 1 /\
              List.Forall (fun x => x = -1 \/ x = 1) bphs' /\
              Z.of_nat (length l_vp') = N + 1 /\
              List.Forall (fun x => x = -1 \/ x = 1) l_vp' |] **
           this |-> structR inc_cls 1$m **
           this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
           idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
           coreR idt.(id_ctrl).(ic_kp) 1 (core_set_vphase c0 l_vp') **
           idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "cl_off"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_off)) **
           idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "cl_len"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_len)) **
           idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "cl_garb"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_garb)) **
           idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "db_lits"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_db_lits)) **
           int_arrR 1 db.(p_cl_off) db.(l_cl_off) **
           int_arrR 1 db.(p_cl_len) db.(l_cl_len) **
           int_arrR 1 db.(p_cl_garb) db.(l_cl_garb) **
           int_arrR 1 db.(p_db_lits) db.(l_db_lits) **
           this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_bphs)) **
           int_arrR 1 sc0.(p_bphs) bphs' **
           one_p |-> primR Tint 1$m (Vint 1) **
           neg_p |-> primR Tint 1$m (Vint (-1)) **
           nc_p  |-> primR Tint 1$m (Vint db.(kdb_num_clauses)) **
           cid_p |-> primR Tint 1$m (Vint db.(kdb_num_clauses)))%I).
      assert (Hc0_id : c0 = core_set_vphase c0 c0.(l_vphase)) by (destruct c0; reflexivity).
      iEval (rewrite {1}Hc0_id) in "Hcore".
      iApply (wp_block_while_brk _ _ _ _ _ Inv_cid Post_cid (Z.to_nat db.(kdb_num_clauses))).
      + unfold Inv_cid, Post_cid.
        iIntros "(%cid & %bphs & %l_vp & (%Hcid_b & %Hrem0 & %Hlb & %Hfb & %Hlvp & %Hfvp) & #Hmod & Hst & Hk & Hkst & Hcore & Hpoff & Hplen & Hpgarb & Hpdl & Hloff & Hllen & Hlgarb & Hldl & Hpbp & Hlbp & Hone & Hneg & Hnc & Hcid)".
        assert (cid = db.(kdb_num_clauses)) by lia; subst cid.
        iApply (wp_cmp_locals inc_tu _ Blt "cid"%pstring "nc"%pstring cid_p nc_p 1 1 db.(kdb_num_clauses) db.(kdb_num_clauses) false
                  with "[$Hcid $Hnc Hst Hk Hkst Hcore Hpoff Hplen Hpgarb Hpdl Hloff Hllen Hlgarb Hldl Hpbp Hlbp Hone Hneg]");
          [reflexivity | reflexivity | exact Hnc_ib | exact Hnc_ib | solve_cmp |].
        iIntros (ft_c Hft_c) "[Hcid Hnc]"; iSplitR; [iPureIntro; exact (conj eq_refl Hft_c)|].
        iExists bphs, l_vp; iFrame; iPureIntro; exact (conj Hlb (conj Hfb (conj Hlvp Hfvp))).
      + intros nc_rem; unfold Inv_cid, Post_cid.
        iIntros "(%cid & %bphs & %l_vp & (%Hcid_b & %HremS & %Hlb & %Hfb & %Hlvp & %Hfvp) & #Hmod & Hst & Hk & Hkst & Hcore & Hpoff & Hplen & Hpgarb & Hpdl & Hloff & Hllen & Hlgarb & Hldl & Hpbp & Hlbp & Hone & Hneg & Hnc & Hcid)".
        assert (Hcid_lt : cid < db.(kdb_num_clauses)) by lia.
        assert (Hcid_ib : int_bound cid) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
        assert (Hcid1_ib : int_bound (cid + 1)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
        assert (Hcwf_vp : CoreWF db.(kdb_num_clauses) (core_set_vphase c0 l_vp))
          by exact (core_set_vphase_wf _ _ _ Hcwf0 Hlvp Hfvp).
        iApply (wp_cmp_locals inc_tu _ Blt "cid"%pstring "nc"%pstring cid_p nc_p 1 1 cid db.(kdb_num_clauses) true
                  with "[$Hcid $Hnc Hst Hk Hkst Hcore Hpoff Hplen Hpgarb Hpdl Hloff Hllen Hlgarb Hldl Hpbp Hlbp Hone Hneg]");
          [reflexivity | reflexivity | exact Hcid_ib | exact Hnc_ib | solve_cmp |].
        iIntros (ft_c Hft_c) "[Hcid Hnc]"; iExists true; iSplitR; [iPureIntro; exact (conj eq_refl Hft_c)|].
        destruct (lookup_Forall_int_bound db.(l_cl_garb) cid 1 ltac:(lia) (dbwf_ib_garb _ _ _ Hdbwf))
          as [garb [Hgarb_lk [Hgarb_eq Hgarb_ib]]].
        iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpgarb Hlgarb Hcid";
          [discriminate | reflexivity | reflexivity | lia | exact Hgarb_lk |].
        iIntros (garb_p) "Hk Hst Hkst Hpgarb Hlgarb Hcid Hgarb".
        iAssert (Forall (bphs_n : list Z) (l_vp_n : list Z),
                   [| Z.of_nat (length bphs_n) = N + 1 /\
                      List.Forall (fun x => x = -1 \/ x = 1) bphs_n /\
                      Z.of_nat (length l_vp_n) = N + 1 /\
                      List.Forall (fun x => x = -1 \/ x = 1) l_vp_n |] -*
                   this |-> structR inc_cls 1$m -*
                   this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) -*
                   idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m -*
                   coreR idt.(id_ctrl).(ic_kp) 1 (core_set_vphase c0 l_vp_n) -*
                   idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "cl_off"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_off)) -*
                   idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "cl_len"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_len)) -*
                   idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "cl_garb"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_garb)) -*
                   idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "db_lits"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_db_lits)) -*
                   int_arrR 1 db.(p_cl_off) db.(l_cl_off) -*
                   int_arrR 1 db.(p_cl_len) db.(l_cl_len) -*
                   int_arrR 1 db.(p_cl_garb) db.(l_cl_garb) -*
                   int_arrR 1 db.(p_db_lits) db.(l_db_lits) -*
                   this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_bphs)) -*
                   int_arrR 1 sc0.(p_bphs) bphs_n -*
                   one_p  |-> primR Tint 1$m (Vint 1) -*
                   neg_p  |-> primR Tint 1$m (Vint (-1)) -*
                   cid_p  |-> primR Tint 1$m (Vint cid) -*
                   garb_p |-> primR Tint 1$m (Vint garb) -*
                   wp_block inc_tu _
                     [Sexpr (Eassign (Evar "cid"%pstring Tint)
                              (Ebinop Badd (Ecast Cl2r (Evar "cid"%pstring Tint)) (Eint 1 Tint) Tint) Tint)]
                     (Kdel_int garb_p (Kloop_brk (Inv_cid nc_rem) Post_cid)))
          with "[Hnc]" as "Hjoin_cid"; last first.
        * iApply (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (garb = 0))
                    (garb_p |-> primR Tint 1$m (Vint garb))
                    with "[$Hgarb Hst Hk Hkst Hcore Hpoff Hplen Hpgarb Hpdl Hloff Hllen Hlgarb Hldl Hpbp Hlbp Hone Hneg Hcid Hjoin_cid]");
            [intros ?; apply (wp_cmp_local_const inc_tu _ Beq "garb"%pstring garb_p 1 garb 0);
               [reflexivity | exact Hgarb_ib | exact int_bound_0 | solve_cmp] |].
          iSplit.
          -- iIntros (Hg0_b) "Hgarb"; apply bool_decide_eq_true in Hg0_b.
             assert (Hg0 : z_nth db.(l_cl_garb) cid 1 = 0) by lia.
             destruct (dbwf_active _ _ _ Hdbwf cid (conj (proj1 Hcid_b) Hcid_lt) Hg0)
               as [Hoff_ge [Hlen_b [Hoff_len Hcl_v]]].
             set (off := z_nth db.(l_cl_off) cid 0) in *.
             set (len := z_nth db.(l_cl_len) cid 0) in *.
             destruct (lookup_Forall_int_bound db.(l_cl_off) cid 0 ltac:(lia) (dbwf_ib_off _ _ _ Hdbwf))
               as [off_z [Hoff_lk [Hoff_eq _]]]; fold off in Hoff_eq; subst off_z.
             destruct (lookup_Forall_int_bound db.(l_cl_len) cid 0 ltac:(lia) (dbwf_ib_len _ _ _ Hdbwf))
               as [len_z [Hlen_lk [Hlen_eq _]]]; fold len in Hlen_eq; subst len_z.
             destruct (lookup_lt_is_Some_2 db.(l_db_lits) (Z.to_nat off)) as [flit Hflit_lk]; [lia|].
             assert (Hflit_in : In flit (clause_of_db db cid)).
             { apply (lookup_in_z_slice db.(l_db_lits) off len 0 flit Hoff_ge ltac:(lia)).
               replace (off + 0) with off by lia; exact Hflit_lk. }
             assert (Hcl_v1 : List.Forall (CdclModel.valid_lit_n N) (z_slice db.(l_db_lits) off len))
               by (eapply List.Forall_impl; [|exact Hcl_v]; intros l [Hvl _]; exact Hvl).
             pose proof Hcl_v1 as Hcl_fa; rewrite List.Forall_forall in Hcl_fa.
             pose proof (Hcl_fa flit Hflit_in) as Hvflit.
             pose proof (CdclModel.valid_lit_n_var _ _ Hvflit) as Hfv_bnd.
             change (SatModel.lit_var flit) with (Z.abs flit) in Hfv_bnd.
             assert (Hflit_ib : int_bound flit) by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
             assert (Hflit_abs : -2147483647 <= flit <= 2147483647) by (unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia).
             (* `int off = k->cl_off[cid]; int len = k->cl_len[cid]; bool sat = false; int first_lit = k->db_lits[off]; int j = 0;` *)
             iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpoff Hloff Hcid";
               [discriminate | reflexivity | reflexivity | lia | exact Hoff_lk |].
             iIntros (off_p) "Hk Hst Hkst Hpoff Hloff Hcid Hoff".
             iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplen Hllen Hcid";
               [discriminate | reflexivity | reflexivity | lia | exact Hlen_lk |].
             iIntros (len_p) "Hk Hst Hkst Hplen Hllen Hcid Hlen".
             iApply (wp_decl_bool_const inc_tu _ "sat"%pstring);
             iIntros (sat_p) "Hsat".
             iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpdl Hldl Hoff";
               [discriminate | reflexivity | reflexivity | lia | exact Hflit_lk |].
             iIntros (flit_p) "Hk Hst Hkst Hpdl Hldl Hoff Hflit".
             iApply (wp_decl_int_const inc_tu _ "j"%pstring); [exact int_bound_0|].
             iIntros (j_p) "Hj".
             (* Shared `wp_scan_db_clause_phases`! *)
             iApply (wp_scan_db_clause_phases _ _ _
                       this idt.(id_ctrl).(ic_kp) db.(p_db_lits) sc0.(p_bphs) off_p len_p sat_p j_p
                       1 1 1 1 1 1 1 1 1 N off len db.(l_db_lits) bphs
                       with "[$Hmod $Hk $Hst $Hkst $Hpdl $Hldl $Hpbp $Hlbp $Hoff $Hlen $Hsat $Hj Hcore Hpoff Hplen Hpgarb Hloff Hllen Hlgarb Hone Hneg Hcid Hgarb Hflit Hjoin_cid]");
               [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity |
                exact HN | exact Hoff_ge | lia | lia | lia | exact Hlb | exact Hfb | exact Hcl_v1 |].
             iIntros (sat_res j_end _) "Hk Hst Hkst Hpdl Hldl Hpbp Hlbp Hoff Hlen Hsat Hj".
             (* `if (!sat) { fv = k->abs_lit(first_lit); fval = k->val(fv); if (fval == 0) { ... } }` *)
             iApply (wp_block_if_then_r inc_tu _ _ _ [] _ (negb sat_res)
                       (sat_p |-> primR Tbool 1$m (Vbool sat_res))
                       with "[$Hsat Hst Hk Hkst Hcore Hpoff Hplen Hpgarb Hpdl Hloff Hllen Hlgarb Hldl Hpbp Hlbp Hone Hneg Hcid Hgarb Hoff Hlen Hflit Hj Hjoin_cid]");
               [intros ?; apply (wp_cmp_not_local_bool _ "sat"%pstring sat_p 1 sat_res); reflexivity |].
             iSplit.
             ++ iIntros (_) "Hsat".
                iStep wp_decl_k_abs_lit with "Hmod Hk Hst Hkst Hflit";
                  [discriminate | reflexivity | reflexivity | exact Hflit_abs |].
                iIntros (fv_p) "Hk Hst Hkst Hflit Hfv".
                assert (Hv_fv : CdclModel.valid_lit_n (core_set_vphase c0 l_vp).(kc_max_var) (Z.abs flit))
                  by (unfold CdclModel.valid_lit_n; simpl; fold N; lia).
                destruct (cwf_vals_sym _ _ Hcwf_vp (Z.abs flit) Hv_fv) as [Hfval_tri _].
                assert (Hfval_ib : int_bound (assign_of_core (core_set_vphase c0 l_vp) (Z.abs flit)))
                  by (unfold int_bound; lia).
                iStep sl_wp_decl_k_val with "Hmod Hk Hst Hkst Hcore Hfv";
                  [discriminate | reflexivity | reflexivity | exact Hcwf_vp | exact Hv_fv |].
                iIntros (fval_p) "Hk Hst Hkst Hcore Hfv Hfval".
                iApply (wp_block_if_then_r inc_tu _ _ _ [] _
                          (bool_decide (assign_of_core (core_set_vphase c0 l_vp) (Z.abs flit) = 0))
                          (fval_p |-> primR Tint 1$m (Vint (assign_of_core (core_set_vphase c0 l_vp) (Z.abs flit))))
                          with "[$Hfval Hst Hk Hkst Hcore Hpoff Hplen Hpgarb Hpdl Hloff Hllen Hlgarb Hldl Hpbp Hlbp Hone Hneg Hcid Hgarb Hoff Hlen Hsat Hflit Hj Hfv Hjoin_cid]");
                  [intros ?; apply (wp_cmp_local_const inc_tu _ Beq "fval"%pstring fval_p 1 _ 0);
                     [reflexivity | exact Hfval_ib | exact int_bound_0 | solve_cmp] |].
                iSplit.
                ** iIntros (_) "Hfval".
                   destruct (lookup_lt_is_Some_2 bphs (Z.to_nat (Z.abs flit))) as [old_bp Hold_bp]; [lia|].
                   destruct (lookup_lt_is_Some_2 l_vp (Z.to_nat (Z.abs flit))) as [old_vp Hold_vp]; [lia|].
                   iEval (unfold coreR) in "Hcore".
                   iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
                   iApply (wp_block_if_seq_r inc_tu _ _ _ _ [] _ (bool_decide (flit > 0))
                             (flit_p |-> primR Tint 1$m (Vint flit))
                             with "[$Hflit Hst Hk Hkst Hm Hu Hl Hts Hp He Hpv Hpl Hpt Hpr Hpp Hpe Hptr Hpc Hvals Hvlevel Hvtrail Hvreason Hvphase Hvelim Htrail Hctrl Hpoff Hplen Hpgarb Hpdl Hloff Hllen Hlgarb Hldl Hpbp Hlbp Hone Hneg Hcid Hgarb Hoff Hlen Hsat Hj Hfv Hfval Hjoin_cid]");
                     [intros ?; apply (wp_cmp_local_const inc_tu _ Bgt "first_lit"%pstring flit_p 1 flit 0);
                        [reflexivity | exact Hflit_ib | exact int_bound_0 | solve_cmp] |].
                   iSplit.
                   --- iIntros (_) "Hflit".
                       iStep (wp_stmt_set_arr_vars_inc inc_tu _ inc_cls "best_phase_buf"%pstring "fv"%pstring "one"%pstring)
                         with "Hpbp Hlbp Hst Hfv Hone";
                         [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hold_bp |].
                       iIntros "Hpbp Hlbp Hst Hfv Hone".
                       iStep sl_wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hpp Hvphase Hfv Hone";
                         [reflexivity | reflexivity | reflexivity | lia | exact Hold_vp |].
                       iIntros "Hk Hst Hkst Hpp Hvphase Hfv Hone".
                       iApply wp_block_nil; iApply Kseq_elim_normal; iApply wp_block_nil; iApply Kseq_elim_normal; iApply wp_block_nil.
                       iApply (Kdel_int_elim fval_p _); [exact Logic.I | iFrame "Hfval"].
                       iApply (Kdel_int_elim fv_p _); [exact Logic.I | iFrame "Hfv"].
                       iApply Kseq_elim_normal; iApply wp_block_nil.
                       iApply (Kdel_int_elim j_p _); [exact Logic.I | iFrame "Hj"].
                       iApply (Kdel_int_elim flit_p _); [exact Logic.I | iFrame "Hflit"].
                       iApply (Kdel_bool_elim sat_p _); [exact Logic.I | iFrame "Hsat"].
                       iApply (Kdel_int_elim len_p _); [exact Logic.I | iFrame "Hlen"].
                       iApply (Kdel_int_elim off_p _); [exact Logic.I | iFrame "Hoff"].
                       iApply Kseq_elim_normal.
                       iApply ("Hjoin_cid" $! (<[Z.to_nat (Z.abs flit) := 1]> bphs) (<[Z.to_nat (Z.abs flit) := 1]> l_vp)
                                 with "[%] Hst Hk Hkst [$Hm $Hu $Hl $Hts $Hp $He $Hpv $Hpl $Hpt $Hpr $Hpp $Hpe $Hptr $Hpc $Hvals $Hvlevel $Hvtrail $Hvreason $Hvphase $Hvelim $Htrail $Hctrl] Hpoff Hplen Hpgarb Hpdl Hloff Hllen Hlgarb Hldl Hpbp Hlbp Hone Hneg Hcid Hgarb").
                       rewrite !length_insert; refine (conj Hlb (conj _ (conj Hlvp _)));
                         apply Forall_insert_Z; [exact Hfb | right; reflexivity | exact Hfvp | right; reflexivity].
                   --- iIntros (_) "Hflit".
                       iStep (wp_stmt_set_arr_vars_inc inc_tu _ inc_cls "best_phase_buf"%pstring "fv"%pstring "neg_one"%pstring)
                         with "Hpbp Hlbp Hst Hfv Hneg";
                         [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hold_bp |].
                       iIntros "Hpbp Hlbp Hst Hfv Hneg".
                       iStep sl_wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hpp Hvphase Hfv Hneg";
                         [reflexivity | reflexivity | reflexivity | lia | exact Hold_vp |].
                       iIntros "Hk Hst Hkst Hpp Hvphase Hfv Hneg".
                       iApply wp_block_nil; iApply Kseq_elim_normal; iApply wp_block_nil; iApply Kseq_elim_normal; iApply wp_block_nil.
                       iApply (Kdel_int_elim fval_p _); [exact Logic.I | iFrame "Hfval"].
                       iApply (Kdel_int_elim fv_p _); [exact Logic.I | iFrame "Hfv"].
                       iApply Kseq_elim_normal; iApply wp_block_nil.
                       iApply (Kdel_int_elim j_p _); [exact Logic.I | iFrame "Hj"].
                       iApply (Kdel_int_elim flit_p _); [exact Logic.I | iFrame "Hflit"].
                       iApply (Kdel_bool_elim sat_p _); [exact Logic.I | iFrame "Hsat"].
                       iApply (Kdel_int_elim len_p _); [exact Logic.I | iFrame "Hlen"].
                       iApply (Kdel_int_elim off_p _); [exact Logic.I | iFrame "Hoff"].
                       iApply Kseq_elim_normal.
                       iApply ("Hjoin_cid" $! (<[Z.to_nat (Z.abs flit) := -1]> bphs) (<[Z.to_nat (Z.abs flit) := -1]> l_vp)
                                 with "[%] Hst Hk Hkst [$Hm $Hu $Hl $Hts $Hp $He $Hpv $Hpl $Hpt $Hpr $Hpp $Hpe $Hptr $Hpc $Hvals $Hvlevel $Hvtrail $Hvreason $Hvphase $Hvelim $Htrail $Hctrl] Hpoff Hplen Hpgarb Hpdl Hloff Hllen Hlgarb Hldl Hpbp Hlbp Hone Hneg Hcid Hgarb").
                       rewrite !length_insert; refine (conj Hlb (conj _ (conj Hlvp _)));
                         apply Forall_insert_Z; [exact Hfb | left; reflexivity | exact Hfvp | left; reflexivity].
                ** iIntros (_) "Hfval".
                   iApply wp_block_nil.
                   iApply (Kdel_int_elim fval_p _); [exact Logic.I | iFrame "Hfval"].
                   iApply (Kdel_int_elim fv_p _); [exact Logic.I | iFrame "Hfv"].
                   iApply Kseq_elim_normal; iApply wp_block_nil.
                   iApply (Kdel_int_elim j_p _); [exact Logic.I | iFrame "Hj"].
                   iApply (Kdel_int_elim flit_p _); [exact Logic.I | iFrame "Hflit"].
                   iApply (Kdel_bool_elim sat_p _); [exact Logic.I | iFrame "Hsat"].
                   iApply (Kdel_int_elim len_p _); [exact Logic.I | iFrame "Hlen"].
                   iApply (Kdel_int_elim off_p _); [exact Logic.I | iFrame "Hoff"].
                   iApply Kseq_elim_normal.
                   iApply ("Hjoin_cid" $! bphs l_vp with "[%] Hst Hk Hkst Hcore Hpoff Hplen Hpgarb Hpdl Hloff Hllen Hlgarb Hldl Hpbp Hlbp Hone Hneg Hcid Hgarb");
                     exact (conj Hlb (conj Hfb (conj Hlvp Hfvp))).
             ++ iIntros (_) "Hsat".
                iApply wp_block_nil.
                iApply (Kdel_int_elim j_p _); [exact Logic.I | iFrame "Hj"].
                iApply (Kdel_int_elim flit_p _); [exact Logic.I | iFrame "Hflit"].
                iApply (Kdel_bool_elim sat_p _); [exact Logic.I | iFrame "Hsat"].
                iApply (Kdel_int_elim len_p _); [exact Logic.I | iFrame "Hlen"].
                iApply (Kdel_int_elim off_p _); [exact Logic.I | iFrame "Hoff"].
                iApply Kseq_elim_normal.
                iApply ("Hjoin_cid" $! bphs l_vp with "[%] Hst Hk Hkst Hcore Hpoff Hplen Hpgarb Hpdl Hloff Hllen Hlgarb Hldl Hpbp Hlbp Hone Hneg Hcid Hgarb");
                  exact (conj Hlb (conj Hfb (conj Hlvp Hfvp))).
          -- iIntros (_) "Hgarb".
             iApply ("Hjoin_cid" $! bphs l_vp with "[%] Hst Hk Hkst Hcore Hpoff Hplen Hpgarb Hpdl Hloff Hllen Hlgarb Hldl Hpbp Hlbp Hone Hneg Hcid Hgarb");
               exact (conj Hlb (conj Hfb (conj Hlvp Hfvp))).
        * iIntros (bphs_n l_vp_n [Hlb_n [Hfb_n [Hlvp_n Hfvp_n]]])
            "Hst Hk Hkst Hcore Hpoff Hplen Hpgarb Hpdl Hloff Hllen Hlgarb Hldl Hpbp Hlbp Hone Hneg Hcid Hgarb".
          iStep (wp_stmt_op_local_const inc_tu _ "cid"%pstring Badd _ _ cid_p cid 1 (cid + 1)) with "Hcid";
            [exact cadical_inc_tu_cpp17 | reflexivity | exact Hcid_ib | exact int_bound_1 | exact Hcid1_ib | reflexivity |].
          iIntros "Hcid"; iApply wp_block_nil.
          iApply (Kdel_int_elim garb_p garb); [exact Logic.I | iFrame "Hgarb"].
          iApply Kloop_brk_normal; iNext; unfold Inv_cid; iExists (cid + 1), bphs_n, l_vp_n.
          iFrame "Hmod Hst Hk Hkst Hcore Hpoff Hplen Hpgarb Hpdl Hloff Hllen Hlgarb Hldl Hpbp Hlbp Hone Hneg Hnc Hcid".
          iPureIntro; exact (conj (ltac:(lia)) (conj (ltac:(lia)) (conj Hlb_n (conj Hfb_n (conj Hlvp_n Hfvp_n))))).
      + iSplitR "Hctrl_r Horig Hprot Hqry Hscr Hheur Hdb_r Hwatch Hocc Hext Hku0 Hmv Hv HQ".
        * unfold Inv_cid; iExists 0, bphs1, c0.(l_vphase).
          iFrame "Hmod Hst Hk Hkst Hcore Hpoff Hplen Hpgarb Hpdl Hloff Hllen Hlgarb Hldl Hpbp Hlbp Hone Hneg Hnc Hcid".
          iPureIntro; exact (conj (ltac:(lia)) (conj (ltac:(lia)) (conj Hlen1 (conj Hfa1 (conj Hlvp0_len Hlvp0_fa))))).
        * unfold Post_cid.
          iIntros "(%bphs' & %l_vp' & (%Hlb' & %Hfb' & %Hlvp' & %Hfvp') & Hst & Hk & Hkst & Hcore & Hpoff & Hplen & Hpgarb & Hpdl & Hloff & Hllen & Hlgarb & Hldl & Hpbp & Hlbp & Hone & Hneg & Hnc & Hcid)".
          iApply wp_block_nil.
          iApply (Kdel_int_elim cid_p _); [exact Logic.I | iFrame "Hcid"].
          iApply (Kdel_int_elim nc_p _); [exact Logic.I | iFrame "Hnc"].
          iApply (Kdel_int_elim v_p _); [exact Logic.I | iFrame "Hv"].
          iApply (Kdel_int_elim mv_p _); [exact Logic.I | iFrame "Hmv"].
          iApply (Kdel_int_elim neg_p _); [exact Logic.I | iFrame "Hneg"].
          iApply (Kdel_int_elim one_p _); [exact Logic.I | iFrame "Hone"].
          iApply (Kdel_bool_elim ku0_p _); [exact Logic.I | iFrame "Hku0"].
          iApply Kmeth_void_normal.
          set (sc' := scratch_set_bphs sc0 bphs').
          set (idt' := idt_set_vphase_scratch idt l_vp' sc').
          pose proof (active_set_vphase_scratch_preserves_inv F_Added C_pending CB_pending idt l_vp' sc'
                        Hact Hlvp' Hfvp' (scratch_set_bphs_wf N sc0 bphs' Hscwf0 Hlb' Hfb')) as Hact'.
          iDestruct "Hdb_r" as "(Hnc_f & Hccap & Hnl_f & Hlcap & Hpred & Hpglue & Hppos & Hpremap & Hlred & Hlglue & Hlpos & Hlremap)".
          iDestruct "Hscr" as "(Hrc & Hrng & Hnr & Hplm & Hpwk & Hpdm & Hpgt & Hpg1 & Hpg2 & Hpg3 & Hllm & Hlwk & Hldm & Hlgt & Hlg1 & Hlg2 & Hlg3)".
          iAssert (inc_activeR this 1 F_Added C_pending CB_pending idt')
            with "[Hst Hk Hctrl_r Horig Hprot Hqry Hrc Hrng Hnr Hplm Hpwk Hpdm Hpbp Hpgt Hpg1 Hpg2 Hpg3 Hllm Hlwk Hldm Hlbp Hlgt Hlg1 Hlg2 Hlg3 Hkst Hcore Hheur Hnc_f Hccap Hnl_f Hlcap Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hpremap Hpdl Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlremap Hldl Hwatch Hocc Hext]"
            as "Hact_out".
          { unfold inc_activeR, inc_rawR, incCtrlR, incScratchR, kernel_rawR, dbR; simpl.
            iFrame; iPureIntro; exact Hact'. }
          iSplitL "Hact_out"; [iExact "Hact_out"|].
          iIntros (rp) "Hact_out Hrp".
          iApply ("HQ" $! rp idt' with "[%] Hact_out Hrp"); repeat split.
  Qed.

  (** 5.3 `IncrementalKernel::walk_round()` (`int`, returns `0` or `10`): *)
  Theorem wp_inc_walk_round
      (this : ptr)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (Q : ptr -> epred) :
    (idt.(id_kd).(kd_core).(kc_unsat) = false -> idt.(id_ctrl).(ic_assump_level) = 0) ->
    inc_activeR this 1 F_Added C_pending CB_pending idt **
    (Forall (rp : ptr) (res : Z) (idt' : IncData),
       let N := idt'.(id_kd).(kd_core).(kc_max_var) in
       let M_ext' := model_of_ext N idt'.(id_kd).(kd_ext) in
       [| (res = 0 \/ res = 10) /\
          idt'.(id_orig)  = idt.(id_orig) /\
          idt'.(id_prot)  = idt.(id_prot) /\
          idt'.(id_query) = idt.(id_query) /\
          idt'.(id_kd).(kd_heur) = idt.(id_kd).(kd_heur) /\
          N = idt.(id_kd).(kd_core).(kc_max_var) /\
          idt'.(id_ctrl).(ic_perm_unsat) = idt.(id_ctrl).(ic_perm_unsat) /\
          idt'.(id_ctrl).(ic_assump_conflict) = idt.(id_ctrl).(ic_assump_conflict) /\
          idt'.(id_kd).(kd_core).(kc_unsat) = idt.(id_kd).(kd_core).(kc_unsat) /\
          (idt.(id_kd).(kd_core).(kc_unsat) = false ->
             idt'.(id_kd).(kd_core).(kc_level) = 0 /\
             idt'.(id_ctrl).(ic_assump_level) = 0) /\
          (idt.(id_kd).(kd_core).(kc_level) = 0 ->
             idt'.(id_kd).(kd_core).(kc_level) = 0 /\
             idt'.(id_ctrl).(ic_assump_level) = 0) /\
          (res = 10 ->
             idt'.(id_ctrl).(ic_perm_unsat) = false /\
             idt'.(id_kd).(kd_core).(kc_unsat) = false /\
             idt'.(id_kd).(kd_core).(kc_level) = 0 /\
             idt'.(id_ctrl).(ic_assump_level) = 0 /\
             SatModel.sat_cnf M_ext' F_Added /\
             (forall a : Z, In a (assump_list_of idt'.(id_query)) ->
                SatModel.eval_lit M_ext' a = true) /\
             (match opt_constraint_of idt'.(id_query) with
              | None    => True
              | Some cl => SatModel.sat_clause M_ext' cl
              end) /\
             inc_solve_post_state F_Added
               (assump_list_of idt'.(id_query))
               (opt_constraint_of idt'.(id_query))
               10 M_ext'
               (failed_fn_of N idt'.(id_query))
               idt'.(id_query).(iq_failed_con) /\
             (forall v : Z, 1 <= v <= N ->
                z_nth idt'.(id_kd).(kd_ext).(l_mvals) v 1 = 1 \/
                z_nth idt'.(id_kd).(kd_ext).(l_mvals) v 1 = -1)) |] -*
       inc_activeR this 1 F_Added C_pending CB_pending idt' -*
       rp |-> primR Tint 1$m (Vint res) -*
       Q rp)
    |-- wp_method inc_tu m_inc_walk [this] Q.
  Proof.
    intros Hal_pre.
    unfold m_inc_walk.
    apply wp_method_block0; [reflexivity|].
    iIntros "(#Hmod & [Hraw %Hact0] & HQ)".
    pose proof (iai_al_bnd _ _ _ _ Hact0) as Hal_bnd0.
    iEval (unfold inc_rawR, incCtrlR, kernel_rawR, coreR) in "Hraw".
    iDestruct "Hraw" as "(Hst & (Hk & Hctrl_r) & Horig & Hprot & Hqry & Hsc & (Hkst & (Hm & Hku & Hcore_r) & Hkd_r))".
    (* `bool ku0 = k->unsat; if (ku0) { return 0; }` *)
    iStep wp_decl_k_field_bool with "Hk Hst Hkst Hku"; [reflexivity|].
    iIntros (ku0_p) "Hk Hst Hkst Hku Hku0".
    iApply (wp_block_if_then_r inc_tu _ _ _ _ _ idt.(id_kd).(kd_core).(kc_unsat)
              (ku0_p |-> primR Tbool 1$m (Vbool idt.(id_kd).(kd_core).(kc_unsat)))
              with "[$Hku0 Hst Hk Hctrl_r Horig Hprot Hqry Hsc Hkst Hm Hku Hcore_r Hkd_r HQ]");
      [intros ?; apply wp_op_local_bool_only; reflexivity |].
    iSplit.
    - iIntros (Hku_t) "Hku0".
      iApply (wp_block_return_int_r inc_tu _ _ _ _ 0 emp);
        [reflexivity | reflexivity | intros ?; apply wp_op_int_ft; exact int_bound_0 | iSplitR; [done|]].
      iIntros (rp) "_ Hrp"; iApply Kseq_elim_ret_val.
      iApply (Kdel_bool_elim ku0_p _); [exact Logic.I | iFrame "Hku0"].
      iApply Kmeth_val_ret.
      iApply ("HQ" $! rp 0 idt with "[%] [$Hst $Hk $Hctrl_r $Horig $Hprot $Hqry $Hsc $Hkst $Hm $Hku $Hcore_r $Hkd_r] Hrp");
        [|iPureIntro; exact Hact0].
      refine (conj (or_introl eq_refl) (conj eq_refl (conj eq_refl (conj eq_refl
               (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj _ (conj _ _))))))))))).
      + intros Hbad; congruence.
      + intros Hlvl0; exact (conj Hlvl0 ltac:(lia)).
      + intros Hbad; lia.
    - iIntros (Hku_f) "Hku0".
      pose proof (Hal_pre Hku_f) as Hal0.
      iAssert (coreR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd).(kd_core))
        with "[Hm Hku Hcore_r]" as "Hcore"; [unfold coreR; iFrame|].
      (* `int cur_lvl = k->level; if (cur_lvl > 0) { k->backtrack(0); }` *)
      pose proof (kinv_core _ _ (iai_kernel _ _ _ _ Hact0)) as Hcwf0.
      pose proof (cwf_lvl_bnd _ _ Hcwf0); pose proof (cwf_vars_bnd _ _ Hcwf0).
      assert (Hclvl_ib : int_bound idt.(id_kd).(kd_core).(kc_level)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
      iEval (unfold coreR) in "Hcore"; iDestruct "Hcore" as "(Hm & Hku & Hl & Hcore_r)".
      iStep wp_decl_k_field_int with "Hk Hst Hkst Hl"; [reflexivity|].
      iIntros (clvl_p) "Hk Hst Hkst Hl Hclvl".
      iAssert (coreR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd).(kd_core))
        with "[Hm Hku Hl Hcore_r]" as "Hcore"; [unfold coreR; iFrame|].
      iAssert (Forall idt1 : IncData,
                 [| IncActiveInv F_Added C_pending CB_pending idt1 /\
                    idt1.(id_ctrl) = idt.(id_ctrl) /\
                    idt1.(id_orig) = idt.(id_orig) /\
                    idt1.(id_prot) = idt.(id_prot) /\
                    idt1.(id_query) = idt.(id_query) /\
                    idt1.(id_scratch) = idt.(id_scratch) /\
                    idt1.(id_kd).(kd_heur) = idt.(id_kd).(kd_heur) /\
                    idt1.(id_kd).(kd_core).(kc_max_var) = idt.(id_kd).(kd_core).(kc_max_var) /\
                    idt1.(id_kd).(kd_core).(kc_unsat) = false /\
                    idt1.(id_kd).(kd_core).(kc_level) = 0 |] -*
                 inc_rawR this 1 idt1 -*
                 clvl_p |-> primR Tint 1$m (Vint idt.(id_kd).(kd_core).(kc_level)) -*
                 wp_block inc_tu _ _ _)
        with "[Hku0 HQ]" as "Hafter_bt"; last first.
      + iApply (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (idt.(id_kd).(kd_core).(kc_level) > 0))
                  (clvl_p |-> primR Tint 1$m (Vint idt.(id_kd).(kd_core).(kc_level)))
                  with "[$Hclvl Hst Hk Hctrl_r Horig Hprot Hqry Hsc Hkst Hcore Hkd_r Hafter_bt]");
          [intros ?; apply (wp_cmp_local_const inc_tu _ Bgt "cur_lvl"%pstring clvl_p 1 _ 0);
             [reflexivity | exact Hclvl_ib | exact int_bound_0 | solve_cmp] |].
        iSplit.
        * iIntros (_) "Hclvl".
          iStep wp_stmt_k_backtrack_0 with "Hmod Hk Hst Hkst Hcore"; [reflexivity | exact Hcwf0 |].
          iIntros (c1 [Hcwf1 [Hmv1 [Hku1 [Hlvl1 [Hev1 [Hel1 Hl01]]]]]]) "Hk Hst Hkst Hcore1".
          iApply wp_block_nil; iApply Kseq_elim_normal.
          destruct (sl_active_backtrack_0_preserves_inv F_Added C_pending CB_pending idt c1
                      Hact0 Hcwf1 Hmv1 Hku1 Hlvl1 Hev1 Hel1 Hl01) as [Hact1 _].
          assert (Hctrl_eq : (sl_idt_backtrack_0 idt c1).(id_ctrl) = idt.(id_ctrl))
            by (unfold sl_idt_backtrack_0; destruct idt.(id_ctrl); simpl in *; subst; reflexivity).
          iApply ("Hafter_bt" $! (sl_idt_backtrack_0 idt c1)
                    with "[%] [$Hst $Hk Hctrl_r $Horig $Hprot $Hqry $Hsc $Hkst $Hcore1 $Hkd_r] Hclvl");
            [|rewrite Hctrl_eq; iExact "Hctrl_r"].
          rewrite Hku_f in Hku1.
          exact (conj Hact1 (conj Hctrl_eq (conj eq_refl (conj eq_refl (conj eq_refl
                  (conj eq_refl (conj eq_refl (conj Hmv1 (conj Hku1 Hlvl1))))))))).
        * iIntros (Hle0_b) "Hclvl"; apply bool_decide_eq_false in Hle0_b.
          assert (Hlvl0_eq : idt.(id_kd).(kd_core).(kc_level) = 0) by lia.
          iApply ("Hafter_bt" $! idt
                    with "[%] [$Hst $Hk $Hctrl_r $Horig $Hprot $Hqry $Hsc $Hkst $Hcore $Hkd_r] Hclvl").
          exact (conj Hact0 (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                  (conj eq_refl (conj eq_refl (conj eq_refl (conj Hku_f Hlvl0_eq))))))))).
      + iIntros (idt1 (Hact1 & Hc1_eq & Ho1_eq & Hp1_eq & Hq1_eq & Hsc1_eq & Hh1_eq & Hmv1_eq & Hku1_f & Hlvl1_0))
          "Hraw1 Hclvl".
        set (c1  := idt1.(id_kd).(kd_core)).
        set (db  := idt1.(id_kd).(kd_db)).
        set (sc1 := idt1.(id_scratch)).
        set (ip1 := idt1.(id_prot)).
        set (iq1 := idt1.(id_query)).
        set (N   := c1.(kc_max_var)).
        pose proof (iai_kernel _ _ _ _ Hact1) as Hkinv1.
        pose proof (kinv_core _ _ Hkinv1) as Hcwf1; fold c1 db in Hcwf1.
        pose proof (kinv_db _ _ Hkinv1)   as Hdbwf1; fold c1 N db in Hdbwf1.
        pose proof (iai_prot _ _ _ _ Hact1)    as Hprot1; fold c1 N ip1 in Hprot1.
        pose proof (iai_query _ _ _ _ Hact1)   as Hqry1; fold c1 N iq1 in Hqry1.
        pose proof (iai_scratch _ _ _ _ Hact1) as Hscwf1; fold c1 N sc1 in Hscwf1.
        pose proof (cwf_vars_bnd _ _ Hcwf1) as HN1; fold N in HN1.
        pose proof (cwf_len_vphase _ _ Hcwf1) as Hlvp1_len; fold N in Hlvp1_len.
        pose proof (cwf_ib_vphase _ _ Hcwf1)  as Hlvp1_fa.
        pose proof (iswf_len_bphs _ _ Hscwf1) as Hbphs1_len.
        pose proof (iswf_ib_bphs _ _ Hscwf1)  as Hbphs1_fa.
        pose proof (iqwf_na_bnd _ _ _ Hqry1)   as Hna_bnd.
        pose proof (iqwf_acap_bnd _ _ _ Hqry1) as Hacap_bnd.
        pose proof (iqwf_len_assump _ _ _ Hqry1) as Hla_len.
        pose proof (iqwf_assumps _ _ _ Hqry1)  as Ha_val.
        pose proof (ipwf_len_prot _ _ Hprot1)  as Hlprot_len.
        pose proof (dbwf_cnt_bnd _ _ _ Hdbwf1)   as Hnc_bnd.
        pose proof (dbwf_ccap_bnd _ _ _ Hdbwf1) as Hccap_bnd.
        pose proof (dbwf_lcnt_bnd _ _ _ Hdbwf1) as Hnl_bnd.
        pose proof (dbwf_lcap_bnd _ _ _ Hdbwf1) as Hlcap_bnd.
        pose proof (dbwf_len_off _ _ _ Hdbwf1)  as Hloff_len.
        pose proof (dbwf_len_len _ _ _ Hdbwf1)  as Hllen_len.
        pose proof (dbwf_len_red _ _ _ Hdbwf1)  as Hlred_len.
        pose proof (dbwf_len_garb _ _ _ Hdbwf1) as Hlgarb_len.
        pose proof (dbwf_len_lits _ _ _ Hdbwf1) as Hllits_len.
        assert (Hal1_0 : idt1.(id_ctrl).(ic_assump_level) = 0) by (rewrite Hc1_eq; exact Hal0).
        assert (HN_ib  : int_bound N) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
        assert (Hm1_ib : int_bound (-1)) by (unfold int_bound; lia).
        assert (Hna_ib : int_bound iq1.(iq_num_assumptions)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
        assert (Hnc_ib : int_bound db.(kdb_num_clauses)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
        (* `int one = 1; int neg_one = -1; int mv = k->max_var; int v = 1;` *)
        iApply (wp_decl_int_const inc_tu _ "one"%pstring); [exact int_bound_1|].
        iIntros (one_p) "Hone".
        iApply (wp_decl_int_neg_const inc_tu _ "neg_one"%pstring); [exact int_bound_1 | exact Hm1_ib |].
        iIntros (neg_p) "Hneg".
        iEval (unfold inc_rawR, incCtrlR, kernel_rawR, coreR) in "Hraw1".
        iDestruct "Hraw1" as "(Hst & (Hk & Hctrl_r) & Horig & Hprot & Hqry & Hsc & (Hkst & (Hm & Hcore_r) & Hheur & Hdb & Hwatch & Hocc & Hext))".
        iStep wp_decl_k_field_int with "Hk Hst Hkst Hm"; [reflexivity|].
        iIntros (mv_p) "Hk Hst Hkst Hm Hmv".
        iAssert (coreR idt1.(id_ctrl).(ic_kp) 1 c1) with "[Hm Hcore_r]" as "Hcore"; [unfold coreR; iFrame|].
        iApply (wp_decl_int_const inc_tu _ "v"%pstring); [exact int_bound_1|].
        iIntros (v_p) "Hv".
        iEval (unfold incScratchR) in "Hsc".
        iDestruct "Hsc" as "(Hrc & Hrng & Hnr & Hplm & Hpwk & Hpdm & Hpbp & Hpgt & Hpg1 & Hpg2 & Hpg3 & Hllm & Hlwk & Hldm & Hlbp & Hlgt & Hlg1 & Hlg2 & Hlg3)".
        set (ScRest :=
          (this ,, _field (Field inc_cls (field_name.Id "rephase_count"%pstring)) |-> primR Tint 1$m (Vint sc1.(is_rephase_count)) **
           this ,, _field (Field inc_cls (field_name.Id "next_rephase"%pstring)) |-> primR Tint 1$m (Vint sc1.(is_next_rephase)) **
           this ,, _field (Field inc_cls (field_name.Id "lit_mark_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc1.(p_lmark)) **
           this ,, _field (Field inc_cls (field_name.Id "work_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc1.(p_work)) **
           this ,, _field (Field inc_cls (field_name.Id "dom_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc1.(p_dom)) **
           this ,, _field (Field inc_cls (field_name.Id "gate_type_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc1.(p_gt)) **
           this ,, _field (Field inc_cls (field_name.Id "gate_in1_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc1.(p_g1)) **
           this ,, _field (Field inc_cls (field_name.Id "gate_in2_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc1.(p_g2)) **
           this ,, _field (Field inc_cls (field_name.Id "gate_in3_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc1.(p_g3)) **
           int_arrR 1 sc1.(p_lmark) sc1.(l_lmark) **
           int_arrR 1 sc1.(p_work) sc1.(l_work) **
           int_arrR 1 sc1.(p_dom) sc1.(l_dom) **
           int_arrR 1 sc1.(p_gt) sc1.(l_gt) **
           int_arrR 1 sc1.(p_g1) sc1.(l_g1) **
           int_arrR 1 sc1.(p_g2) sc1.(l_g2) **
           int_arrR 1 sc1.(p_g3) sc1.(l_g3))%I).
        iAssert ScRest with "[Hrc Hnr Hplm Hpwk Hpdm Hpgt Hpg1 Hpg2 Hpg3 Hllm Hlwk Hldm Hlgt Hlg1 Hlg2 Hlg3]" as "Hscr"; [unfold ScRest; iFrame|].
        (* Shared `wp_init_bphs_from_val_vphase`: *)
        iApply (wp_init_bphs_from_val_vphase _ _ _ this idt1.(id_ctrl).(ic_kp) sc1.(p_bphs)
                  one_p neg_p mv_p v_p 1 1 1 1 1 1 1 1 db.(kdb_num_clauses) c1 sc1.(l_bphs)
                  with "[$Hmod $Hk $Hst $Hkst $Hcore $Hpbp $Hlbp $Hone $Hneg $Hmv $Hv Hctrl_r Horig Hprot Hqry Hrng Hscr Hheur Hdb Hwatch Hocc Hext Hku0 Hclvl HQ]");
          [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity |
           exact Hcwf1 | exact Hbphs1_len | exact Hbphs1_fa |].
        iIntros (bphs_i [Hleni Hfai]) "Hk Hst Hkst Hcore Hpbp Hlbp Hone Hneg Hmv Hv".
        (* Assumption loop: `int ai = 0; while (ai < num_assumptions) { ... if (aval == 0) ... }` *)
        iApply (wp_decl_int_const inc_tu _ "ai"%pstring); [exact int_bound_0|].
        iIntros (ai_p) "Hai".
        iEval (unfold incQueryR) in "Hqry".
        iDestruct "Hqry" as "(Hna & Hacap & Hhc & Huc & Hfc & Hcbl & Hcbt & Hcsz & Hpa & Hpf & Hpcb & Hpc_q & Hla & Hlf & Hlcb & Hlcbuf)".
        set (Inv_ai := fun rem : nat =>
          (Exists (ai : Z) (bphs : list Z),
             [| 0 <= ai <= iq1.(iq_num_assumptions) /\
                rem = Z.to_nat (iq1.(iq_num_assumptions) - ai) /\
                Z.of_nat (length bphs) = N + 1 /\
                List.Forall (fun x => x = -1 \/ x = 1) bphs |] **
             denoteModule inc_tu **
             this |-> structR inc_cls 1$m **
             this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt1.(id_ctrl).(ic_kp)) **
             idt1.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
             coreR idt1.(id_ctrl).(ic_kp) 1 c1 **
             this ,, _field (Field inc_cls (field_name.Id "num_assumptions"%pstring)) |-> primR Tint 1$m (Vint iq1.(iq_num_assumptions)) **
             this ,, _field (Field inc_cls (field_name.Id "assump_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr iq1.(p_assump)) **
             int_arrR 1 iq1.(p_assump) iq1.(l_assump) **
             this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc1.(p_bphs)) **
             int_arrR 1 sc1.(p_bphs) bphs **
             one_p |-> primR Tint 1$m (Vint 1) **
             neg_p |-> primR Tint 1$m (Vint (-1)) **
             ai_p  |-> primR Tint 1$m (Vint ai))%I).
        set (Post_ai :=
          (Exists bphs_a : list Z,
             [| Z.of_nat (length bphs_a) = N + 1 /\
                List.Forall (fun x => x = -1 \/ x = 1) bphs_a |] **
             this |-> structR inc_cls 1$m **
             this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt1.(id_ctrl).(ic_kp)) **
             idt1.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
             coreR idt1.(id_ctrl).(ic_kp) 1 c1 **
             this ,, _field (Field inc_cls (field_name.Id "num_assumptions"%pstring)) |-> primR Tint 1$m (Vint iq1.(iq_num_assumptions)) **
             this ,, _field (Field inc_cls (field_name.Id "assump_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr iq1.(p_assump)) **
             int_arrR 1 iq1.(p_assump) iq1.(l_assump) **
             this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc1.(p_bphs)) **
             int_arrR 1 sc1.(p_bphs) bphs_a **
             one_p |-> primR Tint 1$m (Vint 1) **
             neg_p |-> primR Tint 1$m (Vint (-1)) **
             ai_p  |-> primR Tint 1$m (Vint iq1.(iq_num_assumptions)))%I).
        iApply (wp_block_while_brk _ _ _ _ _ Inv_ai Post_ai (Z.to_nat iq1.(iq_num_assumptions))).
        * unfold Inv_ai, Post_ai.
          iIntros "(%ai & %bphs & (%Hai_b & %Hrem0 & %Hlb & %Hfb) & #Hmod & Hst & Hk & Hkst & Hcore & Hna & Hpa & Hla & Hpbp & Hlbp & Hone & Hneg & Hai)".
          assert (ai = iq1.(iq_num_assumptions)) by lia; subst ai.
          iApply (wp_cmp_local_field inc_tu _ Blt "ai"%pstring inc_cls "num_assumptions"%pstring
                    ai_p this 1 1 1 iq1.(iq_num_assumptions) iq1.(iq_num_assumptions) false
                    with "[$Hai $Hna $Hst Hk Hkst Hcore Hpa Hla Hpbp Hlbp Hone Hneg]");
            [reflexivity | reflexivity | exact Hna_ib | exact Hna_ib | solve_cmp |].
          iIntros (ft_a Hft_a) "(Hai & Hna & Hst)"; iSplitR; [iPureIntro; exact (conj eq_refl Hft_a)|].
          iExists bphs; iFrame; iPureIntro; exact (conj Hlb Hfb).
        * intros na_rem; unfold Inv_ai, Post_ai.
          iIntros "(%ai & %bphs & (%Hai_b & %HremS & %Hlb & %Hfb) & #Hmod & Hst & Hk & Hkst & Hcore & Hna & Hpa & Hla & Hpbp & Hlbp & Hone & Hneg & Hai)".
          assert (Hai_lt : ai < iq1.(iq_num_assumptions)) by lia.
          assert (Hai_ib : int_bound ai) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
          assert (Hai1_ib : int_bound (ai + 1)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
          iApply (wp_cmp_local_field inc_tu _ Blt "ai"%pstring inc_cls "num_assumptions"%pstring
                    ai_p this 1 1 1 ai iq1.(iq_num_assumptions) true
                    with "[$Hai $Hna $Hst Hk Hkst Hcore Hpa Hla Hpbp Hlbp Hone Hneg]");
            [reflexivity | reflexivity | exact Hai_ib | exact Hna_ib | solve_cmp |].
          iIntros (ft_a Hft_a) "(Hai & Hna & Hst)"; iExists true; iSplitR; [iPureIntro; exact (conj eq_refl Hft_a)|].
          destruct (lookup_lt_is_Some_2 iq1.(l_assump) (Z.to_nat ai)) as [alit Halit_lk]; [lia|].
          assert (Halit_in : In alit (assump_list_of iq1))
            by (unfold assump_list_of; apply In_iff_lookup; exists (Z.to_nat ai); rewrite lookup_take_lt; [exact Halit_lk | lia]).
          pose proof Ha_val as Ha_fa; rewrite List.Forall_forall in Ha_fa.
          pose proof (proj1 (Ha_fa alit Halit_in)) as Hvalit.
          pose proof (CdclModel.valid_lit_n_var _ _ Hvalit) as Hav_bnd.
          change (SatModel.lit_var alit) with (Z.abs alit) in Hav_bnd.
          assert (Halit_ib : int_bound alit) by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
          assert (Halit_abs : -2147483647 <= alit <= 2147483647) by (unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia).
          assert (Hv_av : CdclModel.valid_lit_n c1.(kc_max_var) (Z.abs alit)) by (unfold CdclModel.valid_lit_n; fold N; lia).
          destruct (cwf_vals_sym _ _ Hcwf1 (Z.abs alit) Hv_av) as [Haval_tri _].
          assert (Haval_ib : int_bound (assign_of_core c1 (Z.abs alit))) by (unfold int_bound; lia).
          (* `int alit = assump_buf[ai]; int av = k->abs_lit(alit); int aval = k->val(av);` *)
          iStep (wp_decl_int_arr_inc inc_tu _ "alit"%pstring inc_cls "assump_buf"%pstring "ai"%pstring false)
            with "Hpa Hla Hai Hst";
            [discriminate | reflexivity | reflexivity | lia | exact Halit_lk |].
          iIntros (alit_p) "Hpa Hla Hai Hst Halit".
          iStep wp_decl_k_abs_lit with "Hmod Hk Hst Hkst Halit";
            [discriminate | reflexivity | reflexivity | exact Halit_abs |].
          iIntros (av_p) "Hk Hst Hkst Halit Hav".
          iStep sl_wp_decl_k_val with "Hmod Hk Hst Hkst Hcore Hav";
            [discriminate | reflexivity | reflexivity | exact Hcwf1 | exact Hv_av |].
          iIntros (aval_p) "Hk Hst Hkst Hcore Hav Haval".
          destruct (lookup_lt_is_Some_2 bphs (Z.to_nat (Z.abs alit))) as [old_bp Hold_bp]; [lia|].
          iApply (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (assign_of_core c1 (Z.abs alit) = 0))
                    (aval_p |-> primR Tint 1$m (Vint (assign_of_core c1 (Z.abs alit))))
                    with "[$Haval Hst Hk Hkst Hcore Hna Hpa Hla Hpbp Hlbp Hone Hneg Hai Halit Hav]");
            [intros ?; apply (wp_cmp_local_const inc_tu _ Beq "aval"%pstring aval_p 1 _ 0);
               [reflexivity | exact Haval_ib | exact int_bound_0 | solve_cmp] |].
          iSplit.
          -- iIntros (_) "Haval".
             iApply (wp_block_if_seq_r inc_tu _ _ _ _ [] _ (bool_decide (alit > 0))
                       (alit_p |-> primR Tint 1$m (Vint alit))
                       with "[$Halit Hst Hk Hkst Hcore Hna Hpa Hla Hpbp Hlbp Hone Hneg Hai Hav Haval]");
               [intros ?; apply (wp_cmp_local_const inc_tu _ Bgt "alit"%pstring alit_p 1 alit 0);
                  [reflexivity | exact Halit_ib | exact int_bound_0 | solve_cmp] |].
             iSplit.
             ++ iIntros (_) "Halit".
                iStep (wp_stmt_set_arr_vars_inc inc_tu _ inc_cls "best_phase_buf"%pstring "av"%pstring "one"%pstring)
                  with "Hpbp Hlbp Hst Hav Hone";
                  [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hold_bp |].
                iIntros "Hpbp Hlbp Hst Hav Hone"; iApply wp_block_nil; iApply Kseq_elim_normal; iApply wp_block_nil; iApply Kseq_elim_normal.
                iStep (wp_stmt_op_local_const inc_tu _ "ai"%pstring Badd _ _ ai_p ai 1 (ai + 1)) with "Hai";
                  [exact cadical_inc_tu_cpp17 | reflexivity | exact Hai_ib | exact int_bound_1 | exact Hai1_ib | reflexivity |].
                iIntros "Hai"; iApply wp_block_nil.
                iApply (Kdel_int_elim aval_p _); [exact Logic.I | iFrame "Haval"].
                iApply (Kdel_int_elim av_p _); [exact Logic.I | iFrame "Hav"].
                iApply (Kdel_int_elim alit_p _); [exact Logic.I | iFrame "Halit"].
                iApply Kloop_brk_normal; iNext; unfold Inv_ai; iExists (ai + 1), (<[Z.to_nat (Z.abs alit) := 1]> bphs).
                iFrame "Hmod Hst Hk Hkst Hcore Hna Hpa Hla Hpbp Hlbp Hone Hneg Hai".
                iPureIntro; split; [lia | split; [lia | split; [rewrite length_insert; exact Hlb | apply Forall_insert_Z; [exact Hfb | right; reflexivity]]]].
             ++ iIntros (_) "Halit".
                iStep (wp_stmt_set_arr_vars_inc inc_tu _ inc_cls "best_phase_buf"%pstring "av"%pstring "neg_one"%pstring)
                  with "Hpbp Hlbp Hst Hav Hneg";
                  [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hold_bp |].
                iIntros "Hpbp Hlbp Hst Hav Hneg"; iApply wp_block_nil; iApply Kseq_elim_normal; iApply wp_block_nil; iApply Kseq_elim_normal.
                iStep (wp_stmt_op_local_const inc_tu _ "ai"%pstring Badd _ _ ai_p ai 1 (ai + 1)) with "Hai";
                  [exact cadical_inc_tu_cpp17 | reflexivity | exact Hai_ib | exact int_bound_1 | exact Hai1_ib | reflexivity |].
                iIntros "Hai"; iApply wp_block_nil.
                iApply (Kdel_int_elim aval_p _); [exact Logic.I | iFrame "Haval"].
                iApply (Kdel_int_elim av_p _); [exact Logic.I | iFrame "Hav"].
                iApply (Kdel_int_elim alit_p _); [exact Logic.I | iFrame "Halit"].
                iApply Kloop_brk_normal; iNext; unfold Inv_ai; iExists (ai + 1), (<[Z.to_nat (Z.abs alit) := -1]> bphs).
                iFrame "Hmod Hst Hk Hkst Hcore Hna Hpa Hla Hpbp Hlbp Hone Hneg Hai".
                iPureIntro; split; [lia | split; [lia | split; [rewrite length_insert; exact Hlb | apply Forall_insert_Z; [exact Hfb | left; reflexivity]]]].
          -- iIntros (_) "Haval".
             iStep (wp_stmt_op_local_const inc_tu _ "ai"%pstring Badd _ _ ai_p ai 1 (ai + 1)) with "Hai";
               [exact cadical_inc_tu_cpp17 | reflexivity | exact Hai_ib | exact int_bound_1 | exact Hai1_ib | reflexivity |].
             iIntros "Hai"; iApply wp_block_nil.
             iApply (Kdel_int_elim aval_p _); [exact Logic.I | iFrame "Haval"].
             iApply (Kdel_int_elim av_p _); [exact Logic.I | iFrame "Hav"].
             iApply (Kdel_int_elim alit_p _); [exact Logic.I | iFrame "Halit"].
             iApply Kloop_brk_normal; iNext; unfold Inv_ai; iExists (ai + 1), bphs.
             iFrame "Hmod Hst Hk Hkst Hcore Hna Hpa Hla Hpbp Hlbp Hone Hneg Hai".
             iPureIntro; exact (conj (ltac:(lia)) (conj (ltac:(lia)) (conj Hlb Hfb))).
        * iSplitR "Hctrl_r Horig Hprot Hacap Hhc Huc Hfc Hcbl Hcbt Hcsz Hpf Hpcb Hpc_q Hlf Hlcb Hlcbuf Hrng Hscr Hheur Hdb Hwatch Hocc Hext Hku0 Hclvl Hmv Hv HQ".
          -- unfold Inv_ai; iExists 0, bphs_i; iFrame "Hmod Hst Hk Hkst Hcore Hna Hpa Hla Hpbp Hlbp Hone Hneg Hai".
             iPureIntro; exact (conj (ltac:(lia)) (conj (ltac:(lia)) (conj Hleni Hfai))).
          -- unfold Post_ai; iIntros "(%bphs_a & (%Hlena & %Hfaa) & Hst & Hk & Hkst & Hcore & Hna & Hpa & Hla & Hpbp & Hlbp & Hone & Hneg & Hai)".
             iAssert (incQueryR this 1 iq1)
               with "[Hna Hacap Hhc Huc Hfc Hcbl Hcbt Hcsz Hpa Hpf Hpcb Hpc_q Hla Hlf Hlcb Hlcbuf]"
               as "Hqry"; [unfold incQueryR; iFrame|].
             (* `int steps = 64; int step = 0; while (step < steps) { ... } return 0;` *)
             assert (H64_ib : int_bound 64) by (unfold int_bound; lia).
             iApply (wp_decl_int_const inc_tu _ "steps"%pstring); [exact H64_ib|].
             iIntros (steps_p) "Hsteps".
             iApply (wp_decl_int_const inc_tu _ "step"%pstring); [exact int_bound_0|].
             iIntros (step_p) "Hstep".
             assert (Hc1_id : c1 = core_set_vphase c1 c1.(l_vphase)) by (destruct c1; reflexivity).
             iEval (rewrite {1}Hc1_id) in "Hcore".
             set (CtrlRest :=
               (this ,, _field (Field inc_cls (field_name.Id "var_cap"%pstring)) |-> primR Tint 1$m (Vint idt1.(id_ctrl).(ic_var_cap)) **
                this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool idt1.(id_ctrl).(ic_perm_unsat)) **
                this ,, _field (Field inc_cls (field_name.Id "assump_conflict"%pstring)) |-> primR Tbool 1$m (Vbool idt1.(id_ctrl).(ic_assump_conflict)) **
                this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint idt1.(id_ctrl).(ic_assump_level)))%I).
             iAssert CtrlRest with "[Hctrl_r]" as "Hctrl_r"; [unfold CtrlRest; iFrame|].
             set (Inv_step := fun rem : nat =>
               (Exists (step rng : Z) (bphs l_vp : list Z),
                  [| 0 <= step <= 65 /\
                     64 - step <= Z.of_nat rem /\
                     int_bound rng /\
                     Z.of_nat (length bphs) = N + 1 /\
                     List.Forall (fun x => x = -1 \/ x = 1) bphs /\
                     Z.of_nat (length l_vp) = N + 1 /\
                     List.Forall (fun x => x = -1 \/ x = 1) l_vp |] **
                  denoteModule inc_tu **
                  this |-> structR inc_cls 1$m **
                  this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt1.(id_ctrl).(ic_kp)) **
                  CtrlRest **
                  incOrigR this 1 idt1.(id_orig) **
                  incProtR this 1 ip1 **
                  incQueryR this 1 iq1 **
                  this ,, _field (Field inc_cls (field_name.Id "walk_rng"%pstring)) |-> primR Tint 1$m (Vint rng) **
                  this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc1.(p_bphs)) **
                  int_arrR 1 sc1.(p_bphs) bphs **
                  ScRest **
                  idt1.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                  coreR idt1.(id_ctrl).(ic_kp) 1 (core_set_vphase c1 l_vp) **
                  heurR idt1.(id_ctrl).(ic_kp) 1 idt1.(id_kd).(kd_heur) **
                  dbR   idt1.(id_ctrl).(ic_kp) 1 db **
                  watchR idt1.(id_ctrl).(ic_kp) 1 idt1.(id_kd).(kd_watch) **
                  occR  idt1.(id_ctrl).(ic_kp) 1 idt1.(id_kd).(kd_occ) **
                  extR  idt1.(id_ctrl).(ic_kp) 1 idt1.(id_kd).(kd_ext) **
                  ku0_p   |-> primR Tbool 1$m (Vbool false) **
                  clvl_p  |-> primR Tint 1$m (Vint idt.(id_kd).(kd_core).(kc_level)) **
                  one_p   |-> primR Tint 1$m (Vint 1) **
                  neg_p   |-> primR Tint 1$m (Vint (-1)) **
                  mv_p    |-> primR Tint 1$m (Vint N) **
                  v_p     |-> primR Tint 1$m (Vint (N + 1)) **
                  ai_p    |-> primR Tint 1$m (Vint iq1.(iq_num_assumptions)) **
                  steps_p |-> primR Tint 1$m (Vint 64) **
                  step_p  |-> primR Tint 1$m (Vint step) **
                  (Forall (rp : ptr) (res : Z) (idt' : IncData),
                     let N' := idt'.(id_kd).(kd_core).(kc_max_var) in
                     let M_ext' := model_of_ext N' idt'.(id_kd).(kd_ext) in
                     [| (res = 0 \/ res = 10) /\
                        idt'.(id_orig)  = idt.(id_orig) /\
                        idt'.(id_prot)  = idt.(id_prot) /\
                        idt'.(id_query) = idt.(id_query) /\
                        idt'.(id_kd).(kd_heur) = idt.(id_kd).(kd_heur) /\
                        N' = idt.(id_kd).(kd_core).(kc_max_var) /\
                        idt'.(id_ctrl).(ic_perm_unsat) = idt.(id_ctrl).(ic_perm_unsat) /\
                        idt'.(id_ctrl).(ic_assump_conflict) = idt.(id_ctrl).(ic_assump_conflict) /\
                        idt'.(id_kd).(kd_core).(kc_unsat) = idt.(id_kd).(kd_core).(kc_unsat) /\
                        (idt.(id_kd).(kd_core).(kc_unsat) = false ->
                           idt'.(id_kd).(kd_core).(kc_level) = 0 /\
                           idt'.(id_ctrl).(ic_assump_level) = 0) /\
                        (idt.(id_kd).(kd_core).(kc_level) = 0 ->
                           idt'.(id_kd).(kd_core).(kc_level) = 0 /\
                           idt'.(id_ctrl).(ic_assump_level) = 0) /\
                        (res = 10 ->
                           idt'.(id_ctrl).(ic_perm_unsat) = false /\
                           idt'.(id_kd).(kd_core).(kc_unsat) = false /\
                           idt'.(id_kd).(kd_core).(kc_level) = 0 /\
                           idt'.(id_ctrl).(ic_assump_level) = 0 /\
                           SatModel.sat_cnf M_ext' F_Added /\
                           (forall a : Z, In a (assump_list_of idt'.(id_query)) ->
                              SatModel.eval_lit M_ext' a = true) /\
                           (match opt_constraint_of idt'.(id_query) with
                            | None    => True
                            | Some cl => SatModel.sat_clause M_ext' cl
                            end) /\
                           inc_solve_post_state F_Added (assump_list_of idt'.(id_query))
                             (opt_constraint_of idt'.(id_query)) 10 M_ext'
                             (failed_fn_of N' idt'.(id_query)) idt'.(id_query).(iq_failed_con) /\
                           (forall v : Z, 1 <= v <= N' ->
                              z_nth idt'.(id_kd).(kd_ext).(l_mvals) v 1 = 1 \/
                              z_nth idt'.(id_kd).(kd_ext).(l_mvals) v 1 = -1)) |] -*
                     inc_activeR this 1 F_Added C_pending CB_pending idt' -*
                     rp |-> primR Tint 1$m (Vint res) -* Q rp))%I).
             iEval (rewrite Hku_f) in "Hku0".
             iAssert (Inv_step 64%nat)
               with "[Hst Hk Hctrl_r Horig Hprot Hqry Hrng Hpbp Hlbp Hscr Hkst Hcore Hheur Hdb Hwatch Hocc Hext Hku0 Hclvl Hone Hneg Hmv Hv Hai Hsteps Hstep HQ]"
               as "Hinv_step".
             { unfold Inv_step; iExists 0, sc1.(is_walk_rng), bphs_a, c1.(l_vphase).
               iFrame "Hmod Hst Hk Hctrl_r Horig Hprot Hqry Hrng Hpbp Hlbp Hscr Hkst Hcore Hheur Hdb Hwatch Hocc Hext Hku0 Hclvl Hone Hneg Hmv Hv Hai Hsteps Hstep HQ".
               iPureIntro; exact (conj (ltac:(lia)) (conj (ltac:(lia))
                 (conj (iswf_rng_bnd _ _ Hscwf1) (conj Hlena (conj Hfaa (conj Hlvp1_len Hlvp1_fa)))))). }
             iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_step 64%nat with "Hinv_step").
             ++ (* Fuel 0: `64 - step <= 0` -> `step >= 64` -> `step < steps` is `false` -> `return 0;`! *)
                unfold Inv_step.
                iIntros "(%step & %rng & %bphs & %l_vp & (%Hstep_b & %Hrem0 & %Hrng_ib & %Hlb & %Hfb & %Hlvp & %Hfvp) & #Hmod & Hst & Hk & Hctrl_r & Horig & Hprot & Hqry & Hrng & Hpbp & Hlbp & Hscr & Hkst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext & Hku0 & Hclvl & Hone & Hneg & Hmv & Hv & Hai & Hsteps & Hstep & HQ)".
                assert (Hstep_ge : step >= 64) by lia.
                assert (Hstep_ib : int_bound step) by (unfold int_bound; lia).
                iApply (wp_cmp_locals inc_tu _ Blt "step"%pstring "steps"%pstring step_p steps_p 1 1 step 64 false
                          with "[$Hstep $Hsteps Hst Hk Hctrl_r Horig Hprot Hqry Hrng Hpbp Hlbp Hscr Hkst Hcore Hheur Hdb Hwatch Hocc Hext Hku0 Hclvl Hone Hneg Hmv Hv Hai HQ]");
                  [reflexivity | reflexivity | exact Hstep_ib | exact H64_ib | solve_cmp |].
                iIntros (ft_s Hft_s) "[Hstep Hsteps]"; iSplitR; [iPureIntro; exact (conj eq_refl Hft_s)|].
                iApply (wp_block_return_int_r inc_tu _ _ _ _ 0 emp);
                  [reflexivity | reflexivity | intros ?; apply wp_op_int_ft; exact int_bound_0 | iSplitR; [done|]].
                iIntros (rp) "_ Hrp".
                iApply (Kdel_int_elim step_p _); [exact Logic.I | iFrame "Hstep"].
                iApply (Kdel_int_elim steps_p _); [exact Logic.I | iFrame "Hsteps"].
                iApply (Kdel_int_elim ai_p _); [exact Logic.I | iFrame "Hai"].
                iApply (Kdel_int_elim v_p _); [exact Logic.I | iFrame "Hv"].
                iApply (Kdel_int_elim mv_p _); [exact Logic.I | iFrame "Hmv"].
                iApply (Kdel_int_elim neg_p _); [exact Logic.I | iFrame "Hneg"].
                iApply (Kdel_int_elim one_p _); [exact Logic.I | iFrame "Hone"].
                iApply (Kdel_int_elim clvl_p _); [exact Logic.I | iFrame "Hclvl"].
                iApply (Kdel_bool_elim ku0_p _); [exact Logic.I | iFrame "Hku0"].
                iApply Kmeth_val_ret.
                set (sc_end := scratch_set_walk sc1 rng bphs).
                set (idt_end := idt_set_vphase_scratch idt1 l_vp sc_end).
                pose proof (active_set_vphase_scratch_preserves_inv F_Added C_pending CB_pending idt1 l_vp sc_end
                              Hact1 Hlvp Hfvp (scratch_set_walk_wf N sc1 rng bphs Hscwf1 Hrng_ib Hlb Hfb)) as Hact_end.
                iDestruct "Hscr" as "(Hrc & Hnr & Hplm & Hpwk & Hpdm & Hpgt & Hpg1 & Hpg2 & Hpg3 & Hllm & Hlwk & Hldm & Hlgt & Hlg1 & Hlg2 & Hlg3)".
                iAssert (inc_activeR this 1 F_Added C_pending CB_pending idt_end)
                  with "[Hst Hk Hctrl_r Horig Hprot Hqry Hrc Hrng Hnr Hplm Hpwk Hpdm Hpbp Hpgt Hpg1 Hpg2 Hpg3 Hllm Hlwk Hldm Hlbp Hlgt Hlg1 Hlg2 Hlg3 Hkst Hcore Hheur Hdb Hwatch Hocc Hext]"
                  as "Hact_out".
                { unfold inc_activeR, inc_rawR, incCtrlR, incScratchR, kernel_rawR; simpl; iFrame; iPureIntro; exact Hact_end. }
                iApply ("HQ" $! rp 0 idt_end with "[%] Hact_out Hrp").
                simpl; rewrite Hc1_eq Ho1_eq Hp1_eq Hq1_eq Hh1_eq; unfold c1; rewrite Hmv1_eq Hku1_f Hku_f Hlvl1_0.
                refine (conj (or_introl eq_refl) (conj eq_refl (conj eq_refl (conj eq_refl
                         (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                         (conj (fun _ => conj eq_refl Hal0) (conj (fun _ => conj eq_refl Hal0)
                         (fun Hbad => _)))))))))))); lia.
             ++ (* Fuel S ns: *)
                intros ns; unfold Inv_step.
                iIntros "(%step & %rng & %bphs & %l_vp & (%Hstep_b & %HremS & %Hrng_ib & %Hlb & %Hfb & %Hlvp & %Hfvp) & #Hmod & Hst & Hk & Hctrl_r & Horig & Hprot & Hqry & Hrng & Hpbp & Hlbp & Hscr & Hkst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext & Hku0 & Hclvl & Hone & Hneg & Hmv & Hv & Hai & Hsteps & Hstep & HQ)".
                assert (Hstep_ib : int_bound step) by (unfold int_bound; lia).
                destruct (Z_lt_ge_dec step 64) as [Hstep_lt | Hstep_ge]; last first.
                ** (* Early exit when `step >= 64` (after `step = steps; step = step + 1;`): *)
                   iApply (wp_cmp_locals inc_tu _ Blt "step"%pstring "steps"%pstring step_p steps_p 1 1 step 64 false
                             with "[$Hstep $Hsteps Hst Hk Hctrl_r Horig Hprot Hqry Hrng Hpbp Hlbp Hscr Hkst Hcore Hheur Hdb Hwatch Hocc Hext Hku0 Hclvl Hone Hneg Hmv Hv Hai HQ]");
                     [reflexivity | reflexivity | exact Hstep_ib | exact H64_ib | solve_cmp |].
                   iIntros (ft_s Hft_s) "[Hstep Hsteps]"; iExists false; iSplitR; [iPureIntro; exact (conj eq_refl Hft_s)|].
                   iApply (wp_block_return_int_r inc_tu _ _ _ _ 0 emp);
                     [reflexivity | reflexivity | intros ?; apply wp_op_int_ft; exact int_bound_0 | iSplitR; [done|]].
                   iIntros (rp) "_ Hrp".
                   iApply (Kdel_int_elim step_p _); [exact Logic.I | iFrame "Hstep"].
                   iApply (Kdel_int_elim steps_p _); [exact Logic.I | iFrame "Hsteps"].
                   iApply (Kdel_int_elim ai_p _); [exact Logic.I | iFrame "Hai"].
                   iApply (Kdel_int_elim v_p _); [exact Logic.I | iFrame "Hv"].
                   iApply (Kdel_int_elim mv_p _); [exact Logic.I | iFrame "Hmv"].
                   iApply (Kdel_int_elim neg_p _); [exact Logic.I | iFrame "Hneg"].
                   iApply (Kdel_int_elim one_p _); [exact Logic.I | iFrame "Hone"].
                   iApply (Kdel_int_elim clvl_p _); [exact Logic.I | iFrame "Hclvl"].
                   iApply (Kdel_bool_elim ku0_p _); [exact Logic.I | iFrame "Hku0"].
                   iApply Kmeth_val_ret.
                   set (sc_end := scratch_set_walk sc1 rng bphs).
                   set (idt_end := idt_set_vphase_scratch idt1 l_vp sc_end).
                   pose proof (active_set_vphase_scratch_preserves_inv F_Added C_pending CB_pending idt1 l_vp sc_end
                                 Hact1 Hlvp Hfvp (scratch_set_walk_wf N sc1 rng bphs Hscwf1 Hrng_ib Hlb Hfb)) as Hact_end.
                   iDestruct "Hscr" as "(Hrc & Hnr & Hplm & Hpwk & Hpdm & Hpgt & Hpg1 & Hpg2 & Hpg3 & Hllm & Hlwk & Hldm & Hlgt & Hlg1 & Hlg2 & Hlg3)".
                   iAssert (inc_activeR this 1 F_Added C_pending CB_pending idt_end)
                     with "[Hst Hk Hctrl_r Horig Hprot Hqry Hrc Hrng Hnr Hplm Hpwk Hpdm Hpbp Hpgt Hpg1 Hpg2 Hpg3 Hllm Hlwk Hldm Hlbp Hlgt Hlg1 Hlg2 Hlg3 Hkst Hcore Hheur Hdb Hwatch Hocc Hext]"
                     as "Hact_out".
                   { unfold inc_activeR, inc_rawR, incCtrlR, incScratchR, kernel_rawR; simpl; iFrame; iPureIntro; exact Hact_end. }
                   iApply ("HQ" $! rp 0 idt_end with "[%] Hact_out Hrp").
                   simpl; rewrite Hc1_eq Ho1_eq Hp1_eq Hq1_eq Hh1_eq; unfold c1; rewrite Hmv1_eq Hku1_f Hku_f Hlvl1_0.
                   refine (conj (or_introl eq_refl) (conj eq_refl (conj eq_refl (conj eq_refl
                            (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                            (conj (fun _ => conj eq_refl Hal0) (conj (fun _ => conj eq_refl Hal0)
                            (fun Hbad => _)))))))))))); lia.
                ** (* Active iteration `step < 64`: *)
                   iApply (wp_cmp_locals inc_tu _ Blt "step"%pstring "steps"%pstring step_p steps_p 1 1 step 64 true
                             with "[$Hstep $Hsteps Hst Hk Hctrl_r Horig Hprot Hqry Hrng Hpbp Hlbp Hscr Hkst Hcore Hheur Hdb Hwatch Hocc Hext Hku0 Hclvl Hone Hneg Hmv Hv Hai HQ]");
                     [reflexivity | reflexivity | exact Hstep_ib | exact H64_ib | solve_cmp |].
                   iIntros (ft_s Hft_s) "[Hstep Hsteps]"; iExists true; iSplitR; [iPureIntro; exact (conj eq_refl Hft_s)|].
                   set (sc_cur := scratch_set_walk sc1 rng bphs).
                   set (idt_cur := idt_set_vphase_scratch idt1 l_vp sc_cur).
                   pose proof (scratch_set_walk_wf N sc1 rng bphs Hscwf1 Hrng_ib Hlb Hfb) as Hscwf_cur.
                   pose proof (active_set_vphase_scratch_preserves_inv F_Added C_pending CB_pending idt1 l_vp sc_cur
                                 Hact1 Hlvp Hfvp Hscwf_cur) as Hact_cur.
                   pose proof (core_set_vphase_wf db.(kdb_num_clauses) c1 l_vp Hcwf1 Hlvp Hfvp) as Hcwf_cur.
                   pose proof (kinv_db _ _ (iai_kernel _ _ _ _ Hact_cur))   as Hdbwf_cur.
                   iDestruct "Hscr" as "(Hrc & Hnr & Hplm & Hpwk & Hpdm & Hpgt & Hpg1 & Hpg2 & Hpg3 & Hllm & Hlwk & Hldm & Hlgt & Hlg1 & Hlg2 & Hlg3)".
                   iAssert (incScratchR this 1 sc_cur)
                     with "[Hrc Hrng Hnr Hplm Hpwk Hpdm Hpbp Hpgt Hpg1 Hpg2 Hpg3 Hllm Hlwk Hldm Hlbp Hlgt Hlg1 Hlg2 Hlg3]"
                     as "Hsc_cur"; [unfold incScratchR, sc_cur, scratch_set_walk; simpl; iFrame|].
                   (* `bool sat_all = check_candidate_phases_sat();` *)
                   iApply (wp_decl_inc_mcall0_bool _ "sat_all"%pstring fn_inc_check_cand_sat m_inc_check_cand_sat _ _
                             this 1
                             (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt1.(id_ctrl).(ic_kp)) **
                              idt1.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                              coreR idt1.(id_ctrl).(ic_kp) 1 idt_cur.(id_kd).(kd_core) **
                              dbR idt1.(id_ctrl).(ic_kp) 1 db **
                              incQueryR this 1 iq1 **
                              incScratchR this 1 sc_cur)
                             (fun sat_all =>
                                [| sat_all = true -> cand_phases_sat idt_cur.(id_kd) iq1 bphs |] **
                                this |-> structR inc_cls 1$m **
                                this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt1.(id_ctrl).(ic_kp)) **
                                idt1.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                                coreR idt1.(id_ctrl).(ic_kp) 1 idt_cur.(id_kd).(kd_core) **
                                dbR idt1.(id_ctrl).(ic_kp) 1 db **
                                incQueryR this 1 iq1 **
                                incScratchR this 1 sc_cur)%I
                             with "[$Hmod $Hst $Hk $Hkst $Hcore $Hdb $Hqry $Hsc_cur Hctrl_r Horig Hprot Hheur Hwatch Hocc Hext Hku0 Hclvl Hone Hneg Hmv Hv Hai Hsteps Hstep HQ]");
                     [reflexivity | exact m_inc_check_cand_sat_in_tu | reflexivity | eexists; reflexivity | |].
                   --- intros Qm; iIntros "(Hst & (Hk & Hkst & Hcore & Hdb & Hqry & Hsc_cur) & HQm)".
                       iApply (wp_inc_check_candidate_phases_sat_raw
                                 this idt1.(id_ctrl).(ic_kp) 1 1 1 1 1 1 1
                                 (uvar_fn_of N ip1) idt_cur.(id_kd) iq1 sc_cur Qm
                                 Hcwf_cur Hdbwf_cur Hqry1 Hscwf_cur
                                 with "[$Hst $Hk $Hkst $Hcore $Hdb $Hqry $Hsc_cur HQm]").
                       iIntros (rp res Hres) "Hst Hk Hkst Hcore Hdb Hqry Hsc_cur Hrp".
                       iApply ("HQm" $! rp res with "[$Hst $Hk $Hkst $Hcore $Hdb $Hqry $Hsc_cur] Hrp"); iPureIntro; exact Hres.
                   --- iIntros (sall_p sat_all) "(%Hsat_all & Hst & Hk & Hkst & Hcore & Hdb & Hqry & Hsc_cur) Hsall".
                       (* `if (sat_all) { commit_phases_as_model(); return 10; }` *)
                       iApply (wp_block_if_then_r inc_tu _ _ _ _ _ sat_all
                                 (sall_p |-> primR Tbool 1$m (Vbool sat_all))
                                 with "[$Hsall Hst Hk Hctrl_r Horig Hprot Hqry Hsc_cur Hkst Hcore Hheur Hdb Hwatch Hocc Hext Hku0 Hclvl Hone Hneg Hmv Hv Hai Hsteps Hstep HQ]");
                         [intros ?; apply wp_op_local_bool_only; reflexivity |].
                       iSplit.
                       +++ iIntros (Hsall_t) "Hsall".
                           pose proof (Hsat_all Hsall_t) as Hcand_cur.
                           iApply (wp_stmt_inc_mcall0_void _ fn_inc_commit_phases m_inc_commit_phases _ _ this 1
                                     (incCtrlR this 1 idt_cur.(id_ctrl) ** incOrigR this 1 idt_cur.(id_orig) **
                                      incProtR this 1 idt_cur.(id_prot) ** incQueryR this 1 idt_cur.(id_query) **
                                      incScratchR this 1 idt_cur.(id_scratch) **
                                      kernel_rawR idt_cur.(id_ctrl).(ic_kp) 1 idt_cur.(id_kd))
                                     (Exists idt' : IncData,
                                        let N' := idt'.(id_kd).(kd_core).(kc_max_var) in
                                        let M_ext' := model_of_ext N' idt'.(id_kd).(kd_ext) in
                                        [| idt'.(id_ctrl) = idt_cur.(id_ctrl) /\
                                           idt'.(id_orig) = idt_cur.(id_orig) /\
                                           idt'.(id_prot) = idt_cur.(id_prot) /\
                                           idt'.(id_query) = idt_cur.(id_query) /\
                                           idt'.(id_scratch) = idt_cur.(id_scratch) /\
                                           idt'.(id_kd).(kd_heur) = idt_cur.(id_kd).(kd_heur) /\
                                           N' = N /\
                                           idt'.(id_ctrl).(ic_perm_unsat) = false /\
                                           idt'.(id_kd).(kd_core).(kc_unsat) = false /\
                                           idt'.(id_kd).(kd_core).(kc_level) = 0 /\
                                           idt'.(id_ctrl).(ic_assump_level) = 0 /\
                                           inc_solve_post_state F_Added (assump_list_of idt'.(id_query))
                                             (opt_constraint_of idt'.(id_query)) 10 M_ext'
                                             (failed_fn_of N' idt'.(id_query)) idt'.(id_query).(iq_failed_con) /\
                                           (forall v, 1 <= v <= N' ->
                                              z_nth idt'.(id_kd).(kd_ext).(l_mvals) v 1 = 1 \/
                                              z_nth idt'.(id_kd).(kd_ext).(l_mvals) v 1 = -1) |] **
                                        inc_activeR this 1 F_Added C_pending CB_pending idt')%I
                                     with "[$Hmod $Hst Hk Hctrl_r Horig Hprot Hqry Hsc_cur Hkst Hcore Hheur Hdb Hwatch Hocc Hext Hku0 Hclvl Hone Hneg Hmv Hv Hai Hsteps Hstep Hsall HQ]");
                             [reflexivity | exact m_inc_commit_phases_in_tu | reflexivity | eexists; reflexivity | |].
                           *** intros Qm; iIntros "(Hst & (Hctrl & Horig & Hprot & Hqry & Hsc_cur & Hkraw) & HQm)".
                               iApply (wp_inc_commit_phases_as_model this F_Added C_pending CB_pending idt_cur Qm
                                         Hku1_f Hlvl1_0 Hal1_0 Hcand_cur
                                         with "[$Hst $Hctrl $Horig $Hprot $Hqry $Hsc_cur $Hkraw HQm]").
                                 iSplitR; [iPureIntro; exact Hact_cur|].
                               iIntros (rp idt' Hp') "Hact' Hrp".
                               iApply ("HQm" with "[$Hact'] Hrp"); iPureIntro; exact Hp'.
                           *** iSplitL "Hk Hctrl_r Horig Hprot Hqry Hsc_cur Hkst Hcore Hheur Hdb Hwatch Hocc Hext".
                               { unfold incCtrlR, kernel_rawR; simpl; iFrame. }
                               iIntros "(%idt' & %Hp' & Hact')".
                               iApply (wp_block_return_int_r inc_tu _ _ _ _ 10 emp);
                                 [reflexivity | reflexivity | intros ?; apply wp_op_int_ft; unfold int_bound; lia | iSplitR; [done|]].
                               iIntros (rp) "_ Hrp".
                               iApply Kseq_elim_ret_val.
                               iApply (Kdel_bool_elim sall_p _); [exact Logic.I | iFrame "Hsall"].
                               iApply Kloop_elim_ret_val; iApply Kseq_elim_ret_val.
                               iApply (Kdel_int_elim step_p _); [exact Logic.I | iFrame "Hstep"].
                               iApply (Kdel_int_elim steps_p _); [exact Logic.I | iFrame "Hsteps"].
                               iApply (Kdel_int_elim ai_p _); [exact Logic.I | iFrame "Hai"].
                               iApply (Kdel_int_elim v_p _); [exact Logic.I | iFrame "Hv"].
                               iApply (Kdel_int_elim mv_p _); [exact Logic.I | iFrame "Hmv"].
                               iApply (Kdel_int_elim neg_p _); [exact Logic.I | iFrame "Hneg"].
                               iApply (Kdel_int_elim one_p _); [exact Logic.I | iFrame "Hone"].
                               iApply (Kdel_int_elim clvl_p _); [exact Logic.I | iFrame "Hclvl"].
                               iApply (Kdel_bool_elim ku0_p _); [exact Logic.I | iFrame "Hku0"].
                               iApply Kmeth_val_ret.
                               destruct Hp' as (Hc' & Ho' & Hp_p' & Hq' & Hsc' & Hh' & Hmv' & Hpu' & Hku' & Hlvl' & Hal' & Hpost' & Hmvals').
                               assert (Hpu0_f : idt.(id_ctrl).(ic_perm_unsat) = false) by (rewrite -Hc1_eq -Hc'; exact Hpu').
                               assert (Hac' : idt'.(id_ctrl).(ic_assump_conflict) = idt.(id_ctrl).(ic_assump_conflict))
                                 by (rewrite Hc' Hc1_eq; reflexivity).
                               pose proof Hpost' as Hpost_copy.
                               destruct Hpost_copy as [[_ [_ [Hs_F [Hs_A Hs_C]]]] | [Hbad _]]; [|lia].
                               iApply ("HQ" $! rp 10 idt' with "[%] Hact' Hrp").
                               refine (conj (or_intror eq_refl) (conj (eq_trans Ho' Ho1_eq) (conj (eq_trans Hp_p' Hp1_eq)
                                        (conj (eq_trans Hq' Hq1_eq) (conj (eq_trans Hh' Hh1_eq) (conj (eq_trans Hmv' Hmv1_eq)
                                        (conj (eq_trans Hpu' (eq_sym Hpu0_f)) (conj Hac' (conj (eq_trans Hku' (eq_sym Hku_f))
                                        (conj (fun _ => conj Hlvl' Hal') (conj (fun _ => conj Hlvl' Hal') _))))))))))).
                               intros _; exact (conj Hpu' (conj Hku' (conj Hlvl' (conj Hal' (conj Hs_F (conj Hs_A (conj Hs_C (conj Hpost' Hmvals')))))))).
                       +++ (* `sat_all = false` -> PRNG update + find falsified irred clause + flip non-protected var! *)
                           iIntros (_) "Hsall".
                           iEval (unfold incScratchR) in "Hsc_cur".
                           iDestruct "Hsc_cur" as "(Hrc & Hrng & Hnr & Hplm & Hpwk & Hpdm & Hpbp & Hpgt & Hpg1 & Hpg2 & Hpg3 & Hllm & Hlwk & Hldm & Hlbp & Hlgt & Hlg1 & Hlg2 & Hlg3)".
                           iAssert ScRest with "[Hrc Hnr Hplm Hpwk Hpdm Hpgt Hpg1 Hpg2 Hpg3 Hllm Hlwk Hldm Hlgt Hlg1 Hlg2 Hlg3]" as "Hscr"; [unfold ScRest; iFrame|].
                           (* `int r = walk_rng; if (r < 0) r = 0; if (r > 1000000) r = 0; r = r + 7919; if (r >= 1000003) r = r - 1000003; walk_rng = r;` *)
                           iStep (wp_decl_int_field inc_tu _ "r"%pstring inc_cls "walk_rng"%pstring)
                             with "Hrng Hst"; [reflexivity|].
                           iIntros (r_p) "Hrng Hst Hr".
                           set (r1 := if rng <? 0 then 0 else rng).
                           assert (Hr1_ib : int_bound r1) by (unfold r1, int_bound in *; destruct (rng <? 0); lia).
                           iAssert (r_p |-> primR Tint 1$m (Vint r1) -* wp_block inc_tu _ _ _)
                             with "[Hst Hk Hctrl_r Horig Hprot Hqry Hrng Hpbp Hlbp Hscr Hkst Hcore Hheur Hdb Hwatch Hocc Hext Hku0 Hclvl Hone Hneg Hmv Hv Hai Hsteps Hstep Hsall HQ]"
                             as "Hprng1"; last first.
                           { iApply (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (rng < 0))
                                       (r_p |-> primR Tint 1$m (Vint rng)) with "[$Hr Hprng1]");
                               [intros ?; apply (wp_cmp_local_const inc_tu _ Blt "r"%pstring r_p 1 rng 0);
                                  [reflexivity | exact Hrng_ib | exact int_bound_0 | solve_cmp] |].
                             iSplit.
                             - iIntros (Hlt0) "Hr"; apply bool_decide_eq_true in Hlt0.
                               iStep (wp_stmt_set_local_const inc_tu _ "r"%pstring) with "Hr";
                                 [exact cadical_inc_tu_cpp17 | reflexivity | exact int_bound_0 |].
                               iIntros "Hr"; iApply wp_block_nil; iApply Kseq_elim_normal.
                               assert (Heqr : r1 = 0) by (unfold r1; replace (rng <? 0) with true by lia; reflexivity).
                               iEval (rewrite -(f_equal Vint Heqr)) in "Hr"; iApply ("Hprng1" with "Hr").
                             - iIntros (Hge0) "Hr"; apply bool_decide_eq_false in Hge0.
                               assert (Heqr : r1 = rng) by (unfold r1; replace (rng <? 0) with false by lia; reflexivity).
                               iEval (rewrite -(f_equal Vint Heqr)) in "Hr"; iApply ("Hprng1" with "Hr"). }
                           iIntros "Hr".
                           set (r2 := if 1000000 <? r1 then 0 else r1).
                           assert (Hr2_bnd : 0 <= r2 <= 1000000)
                             by (unfold r2, r1; destruct (Z.ltb_spec rng 0); simpl; [lia | destruct (Z.ltb_spec 1000000 rng); lia]).
                           assert (Hr2_ib : int_bound r2) by (unfold int_bound; lia).
                           assert (H1m_ib : int_bound 1000000) by (unfold int_bound; lia).
                           iAssert (r_p |-> primR Tint 1$m (Vint r2) -* wp_block inc_tu _ _ _)
                             with "[Hst Hk Hctrl_r Horig Hprot Hqry Hrng Hpbp Hlbp Hscr Hkst Hcore Hheur Hdb Hwatch Hocc Hext Hku0 Hclvl Hone Hneg Hmv Hv Hai Hsteps Hstep Hsall HQ]"
                             as "Hprng2"; last first.
                           { iApply (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (r1 > 1000000))
                                       (r_p |-> primR Tint 1$m (Vint r1)) with "[$Hr Hprng2]");
                               [intros ?; apply (wp_cmp_local_const inc_tu _ Bgt "r"%pstring r_p 1 r1 1000000);
                                  [reflexivity | exact Hr1_ib | exact H1m_ib | solve_cmp] |].
                             iSplit.
                             - iIntros (Hgt1m) "Hr"; apply bool_decide_eq_true in Hgt1m.
                               iStep (wp_stmt_set_local_const inc_tu _ "r"%pstring) with "Hr";
                                 [exact cadical_inc_tu_cpp17 | reflexivity | exact int_bound_0 |].
                               iIntros "Hr"; iApply wp_block_nil; iApply Kseq_elim_normal.
                               assert (Heqr : r2 = 0) by (unfold r2; replace (1000000 <? r1) with true by lia; reflexivity).
                               iEval (rewrite -(f_equal Vint Heqr)) in "Hr"; iApply ("Hprng2" with "Hr").
                             - iIntros (Hle1m) "Hr"; apply bool_decide_eq_false in Hle1m.
                               assert (Heqr : r2 = r1) by (unfold r2; replace (1000000 <? r1) with false by lia; reflexivity).
                               iEval (rewrite -(f_equal Vint Heqr)) in "Hr"; iApply ("Hprng2" with "Hr"). }
                           iIntros "Hr".
                           assert (H7919_ib : int_bound 7919) by (unfold int_bound; lia).
                           assert (Hr3_ib : int_bound (r2 + 7919)) by (unfold int_bound; lia).
                           iStep (wp_stmt_op_local_const inc_tu _ "r"%pstring Badd _ _ r_p r2 7919 (r2 + 7919)) with "Hr";
                             [exact cadical_inc_tu_cpp17 | reflexivity | exact Hr2_ib | exact H7919_ib | exact Hr3_ib | reflexivity |].
                           iIntros "Hr".
                           set (r_fin := if 1000003 <=? r2 + 7919 then r2 + 7919 - 1000003 else r2 + 7919).
                           assert (Hr_fin_bnd : 0 <= r_fin <= 1000002)
                             by (unfold r_fin; destruct (Z.leb_spec 1000003 (r2 + 7919)); lia).
                           assert (Hr_fin_ib : int_bound r_fin) by (unfold int_bound; lia).
                           assert (H1m3_ib : int_bound 1000003) by (unfold int_bound; lia).
                           iAssert (r_p |-> primR Tint 1$m (Vint r_fin) -* wp_block inc_tu _ _ _)
                             with "[Hst Hk Hctrl_r Horig Hprot Hqry Hrng Hpbp Hlbp Hscr Hkst Hcore Hheur Hdb Hwatch Hocc Hext Hku0 Hclvl Hone Hneg Hmv Hv Hai Hsteps Hstep Hsall HQ]"
                             as "Hprng3"; last first.
                           { iApply (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (r2 + 7919 >= 1000003))
                                       (r_p |-> primR Tint 1$m (Vint (r2 + 7919))) with "[$Hr Hprng3]");
                               [intros ?; apply (wp_cmp_local_const inc_tu _ Bge "r"%pstring r_p 1 (r2 + 7919) 1000003);
                                  [reflexivity | exact Hr3_ib | exact H1m3_ib | solve_cmp] |].
                             iSplit.
                             - iIntros (Hge_m) "Hr"; apply bool_decide_eq_true in Hge_m.
                               assert (Hsub_ib : int_bound (r2 + 7919 - 1000003)) by (unfold int_bound; lia).
                               iStep (wp_stmt_op_local_const inc_tu _ "r"%pstring Bsub _ _ r_p (r2 + 7919) 1000003 (r2 + 7919 - 1000003)) with "Hr";
                                 [exact cadical_inc_tu_cpp17 | reflexivity | exact Hr3_ib | exact H1m3_ib | exact Hsub_ib | reflexivity |].
                               iIntros "Hr"; iApply wp_block_nil; iApply Kseq_elim_normal.
                               assert (Heqr : r_fin = r2 + 7919 - 1000003) by (unfold r_fin; replace (1000003 <=? r2 + 7919) with true by lia; reflexivity).
                               iEval (rewrite -(f_equal Vint Heqr)) in "Hr"; iApply ("Hprng3" with "Hr").
                             - iIntros (Hlt_m) "Hr"; apply bool_decide_eq_false in Hlt_m.
                               assert (Heqr : r_fin = r2 + 7919) by (unfold r_fin; replace (1000003 <=? r2 + 7919) with false by lia; reflexivity).
                               iEval (rewrite -(f_equal Vint Heqr)) in "Hr"; iApply ("Hprng3" with "Hr"). }
                           iIntros "Hr".
                           iStep (wp_stmt_set_field_var inc_tu _ inc_cls "walk_rng"%pstring "r"%pstring)
                             with "Hrng Hst Hr";
                             [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity |].
                           iIntros "Hrng Hst Hr".
                           (* `int nc = k->num_clauses; int target_cid = -1; int cid = 0; while (cid < nc) { ... }` *)
                           iEval (unfold dbR) in "Hdb".
                           iDestruct "Hdb" as "(Hnc_f & Hccap & Hnl_f & Hlcap & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hpremap & Hpdl & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlremap & Hldl)".
                           iStep wp_decl_k_field_int with "Hk Hst Hkst Hnc_f"; [reflexivity|].
                           iIntros (nc_p) "Hk Hst Hkst Hnc_f Hnc".
                           iApply (wp_decl_int_neg_const inc_tu _ "target_cid"%pstring); [exact int_bound_1 | exact Hm1_ib |].
                           iIntros (tcid_p) "Htcid".
                           iApply (wp_decl_int_const inc_tu _ "cid"%pstring); [exact int_bound_0|].
                           iIntros (cid_p) "Hcid".
                           set (DbRest :=
                             (idt1.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "num_clauses"%pstring)) |-> primR Tint 1$m (Vint db.(kdb_num_clauses)) **
                              idt1.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "clause_cap"%pstring)) |-> primR Tint 1$m (Vint db.(kdb_clause_cap)) **
                              idt1.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "num_lits"%pstring)) |-> primR Tint 1$m (Vint db.(kdb_num_lits)) **
                              idt1.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "lits_cap"%pstring)) |-> primR Tint 1$m (Vint db.(kdb_lits_cap)) **
                              idt1.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "cl_glue"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_glue)) **
                              idt1.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "cl_pos"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_pos)) **
                              idt1.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "remap_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_remap)) **
                              int_arrR 1 db.(p_cl_glue) db.(l_cl_glue) **
                              int_arrR 1 db.(p_cl_pos) db.(l_cl_pos) **
                              int_arrR 1 db.(p_remap) db.(l_remap))%I).
                           iAssert DbRest with "[Hnc_f Hccap Hnl_f Hlcap Hpglue Hppos Hpremap Hlglue Hlpos Hlremap]" as "Hdb_r"; [unfold DbRest; iFrame|].
                           set (Inv_find := fun rem : nat =>
                             (Exists (cid tcid : Z),
                                [| 0 <= cid <= db.(kdb_num_clauses) /\
                                   db.(kdb_num_clauses) - cid <= Z.of_nat rem /\
                                   (tcid = -1 \/ (0 <= tcid < db.(kdb_num_clauses) /\ z_nth db.(l_cl_garb) tcid 1 = 0)) |] **
                                denoteModule inc_tu **
                                this |-> structR inc_cls 1$m **
                                this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt1.(id_ctrl).(ic_kp)) **
                                idt1.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                                idt1.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "cl_off"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_off)) **
                                idt1.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "cl_len"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_len)) **
                                idt1.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "cl_red"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_red)) **
                                idt1.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "cl_garb"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_garb)) **
                                idt1.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "db_lits"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_db_lits)) **
                                int_arrR 1 db.(p_cl_off) db.(l_cl_off) **
                                int_arrR 1 db.(p_cl_len) db.(l_cl_len) **
                                int_arrR 1 db.(p_cl_red) db.(l_cl_red) **
                                int_arrR 1 db.(p_cl_garb) db.(l_cl_garb) **
                                int_arrR 1 db.(p_db_lits) db.(l_db_lits) **
                                this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc1.(p_bphs)) **
                                int_arrR 1 sc1.(p_bphs) bphs **
                                nc_p   |-> primR Tint 1$m (Vint db.(kdb_num_clauses)) **
                                tcid_p |-> primR Tint 1$m (Vint tcid) **
                                cid_p  |-> primR Tint 1$m (Vint cid))%I).
                           set (Post_find :=
                             (Exists tcid : Z,
                                [| tcid = -1 \/ (0 <= tcid < db.(kdb_num_clauses) /\ z_nth db.(l_cl_garb) tcid 1 = 0) |] **
                                this |-> structR inc_cls 1$m **
                                this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt1.(id_ctrl).(ic_kp)) **
                                idt1.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                                idt1.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "cl_off"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_off)) **
                                idt1.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "cl_len"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_len)) **
                                idt1.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "cl_red"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_red)) **
                                idt1.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "cl_garb"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_garb)) **
                                idt1.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "db_lits"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_db_lits)) **
                                int_arrR 1 db.(p_cl_off) db.(l_cl_off) **
                                int_arrR 1 db.(p_cl_len) db.(l_cl_len) **
                                int_arrR 1 db.(p_cl_red) db.(l_cl_red) **
                                int_arrR 1 db.(p_cl_garb) db.(l_cl_garb) **
                                int_arrR 1 db.(p_db_lits) db.(l_db_lits) **
                                this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc1.(p_bphs)) **
                                int_arrR 1 sc1.(p_bphs) bphs **
                                nc_p   |-> primR Tint 1$m (Vint db.(kdb_num_clauses)) **
                                tcid_p |-> primR Tint 1$m (Vint tcid) **
                                cid_p  |-> primR Tint 1$m (Vint db.(kdb_num_clauses)))%I).
                           iApply (wp_block_while_brk _ _ _ _ _ Inv_find Post_find (Z.to_nat db.(kdb_num_clauses))).
                           *** unfold Inv_find, Post_find.
                               iIntros "(%cid & %tcid & (%Hcid_b & %Hrem_f0 & %Htcid_ok) & #Hmod & Hst & Hk & Hkst & Hpoff & Hplen & Hpred & Hpgarb & Hpdl & Hloff & Hllen & Hlred & Hlgarb & Hldl & Hpbp & Hlbp & Hnc & Htcid & Hcid)".
                               assert (cid = db.(kdb_num_clauses)) by lia; subst cid.
                               iApply (wp_cmp_locals inc_tu _ Blt "cid"%pstring "nc"%pstring cid_p nc_p 1 1 db.(kdb_num_clauses) db.(kdb_num_clauses) false
                                         with "[$Hcid $Hnc Hst Hk Hkst Hpoff Hplen Hpred Hpgarb Hpdl Hloff Hllen Hlred Hlgarb Hldl Hpbp Hlbp Htcid]");
                                 [reflexivity | reflexivity | exact Hnc_ib | exact Hnc_ib | solve_cmp |].
                               iIntros (ft_f Hft_f) "[Hcid Hnc]"; iSplitR; [iPureIntro; exact (conj eq_refl Hft_f)|].
                               iExists tcid; iFrame; iPureIntro; exact Htcid_ok.
                           *** intros nf; unfold Inv_find, Post_find.
                               iIntros "(%cid & %tcid & (%Hcid_b & %Hrem_fS & %Htcid_ok) & #Hmod & Hst & Hk & Hkst & Hpoff & Hplen & Hpred & Hpgarb & Hpdl & Hloff & Hllen & Hlred & Hlgarb & Hldl & Hpbp & Hlbp & Hnc & Htcid & Hcid)".
                               assert (Hcid_ib : int_bound cid) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                               assert (Htcid_ib : int_bound tcid) by (unfold int_bound, MAX_ARENA_CAP in *; destruct Htcid_ok; lia).
                               destruct (Z_lt_ge_dec cid db.(kdb_num_clauses)) as [Hcid_lt | Hcid_ge]; last first.
                               ---- assert (cid = db.(kdb_num_clauses)) by lia; subst cid.
                                    iApply (wp_cmp_locals inc_tu _ Blt "cid"%pstring "nc"%pstring cid_p nc_p 1 1 db.(kdb_num_clauses) db.(kdb_num_clauses) false
                                              with "[$Hcid $Hnc Hst Hk Hkst Hpoff Hplen Hpred Hpgarb Hpdl Hloff Hllen Hlred Hlgarb Hldl Hpbp Hlbp Htcid]");
                                      [reflexivity | reflexivity | exact Hnc_ib | exact Hnc_ib | solve_cmp |].
                                    iIntros (ft_f Hft_f) "[Hcid Hnc]"; iExists false; iSplitR; [iPureIntro; exact (conj eq_refl Hft_f)|].
                                    iExists tcid; iFrame; iPureIntro; exact Htcid_ok.
                               ---- assert (Hcid1_ib : int_bound (cid + 1)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                                    iApply (wp_cmp_locals inc_tu _ Blt "cid"%pstring "nc"%pstring cid_p nc_p 1 1 cid db.(kdb_num_clauses) true
                                              with "[$Hcid $Hnc Hst Hk Hkst Hpoff Hplen Hpred Hpgarb Hpdl Hloff Hllen Hlred Hlgarb Hldl Hpbp Hlbp Htcid]");
                                      [reflexivity | reflexivity | exact Hcid_ib | exact Hnc_ib | solve_cmp |].
                                    iIntros (ft_f Hft_f) "[Hcid Hnc]"; iExists true; iSplitR; [iPureIntro; exact (conj eq_refl Hft_f)|].
                                    (* `if (target_cid >= 0) { cid = nc; } else { ... cid = cid + 1; }` *)
                                    iApply (wp_block_if_seq_r inc_tu _ _ _ _ [] _ (bool_decide (tcid >= 0))
                                              (tcid_p |-> primR Tint 1$m (Vint tcid))
                                              with "[$Htcid Hst Hk Hkst Hpoff Hplen Hpred Hpgarb Hpdl Hloff Hllen Hlred Hlgarb Hldl Hpbp Hlbp Hnc Hcid]");
                                      [intros ?; apply (wp_cmp_local_const inc_tu _ Bge "target_cid"%pstring tcid_p 1 tcid 0);
                                         [reflexivity | exact Htcid_ib | exact int_bound_0 | solve_cmp] |].
                                    iSplit.
                                    ++++ iIntros (_) "Htcid".
                                         iStep (wp_stmt_set_local_var inc_tu _ "cid"%pstring "nc"%pstring) with "Hcid Hnc";
                                           [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity |].
                                         iIntros "Hcid Hnc"; iApply wp_block_nil; iApply Kseq_elim_normal; iApply wp_block_nil.
                                         iApply Kloop_brk_normal; iNext; unfold Inv_find; iExists db.(kdb_num_clauses), tcid.
                                         iFrame "Hmod Hst Hk Hkst Hpoff Hplen Hpred Hpgarb Hpdl Hloff Hllen Hlred Hlgarb Hldl Hpbp Hlbp Hnc Htcid Hcid".
                                         iPureIntro; exact (conj (ltac:(lia)) (conj (ltac:(lia)) Htcid_ok)).
                                    ++++ iIntros (_) "Htcid".
                                         destruct (lookup_Forall_int_bound db.(l_cl_garb) cid 1 ltac:(lia) (dbwf_ib_garb _ _ _ Hdbwf1))
                                           as [garb [Hgarb_lk [Hgarb_eq Hgarb_ib]]].
                                         destruct (lookup_Forall_int_bound db.(l_cl_red) cid 1 ltac:(lia) (dbwf_ib_red _ _ _ Hdbwf1))
                                           as [red [Hred_lk [Hred_eq Hred_ib]]].
                                         iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpgarb Hlgarb Hcid";
                                           [discriminate | reflexivity | reflexivity | lia | exact Hgarb_lk |].
                                         iIntros (garb_p) "Hk Hst Hkst Hpgarb Hlgarb Hcid Hgarb".
                                         iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpred Hlred Hcid";
                                           [discriminate | reflexivity | reflexivity | lia | exact Hred_lk |].
                                         iIntros (red_p) "Hk Hst Hkst Hpred Hlred Hcid Hred".
                                         iAssert (Forall tcid_n : Z,
                                                    [| tcid_n = -1 \/ (0 <= tcid_n < db.(kdb_num_clauses) /\ z_nth db.(l_cl_garb) tcid_n 1 = 0) |] -*
                                                    this |-> structR inc_cls 1$m -*
                                                    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt1.(id_ctrl).(ic_kp)) -*
                                                    idt1.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m -*
                                                    idt1.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "cl_off"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_off)) -*
                                                    idt1.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "cl_len"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_len)) -*
                                                    idt1.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "cl_red"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_red)) -*
                                                    idt1.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "cl_garb"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_cl_garb)) -*
                                                    idt1.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "db_lits"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr db.(p_db_lits)) -*
                                                    int_arrR 1 db.(p_cl_off) db.(l_cl_off) -*
                                                    int_arrR 1 db.(p_cl_len) db.(l_cl_len) -*
                                                    int_arrR 1 db.(p_cl_red) db.(l_cl_red) -*
                                                    int_arrR 1 db.(p_cl_garb) db.(l_cl_garb) -*
                                                    int_arrR 1 db.(p_db_lits) db.(l_db_lits) -*
                                                    this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc1.(p_bphs)) -*
                                                    int_arrR 1 sc1.(p_bphs) bphs -*
                                                    tcid_p |-> primR Tint 1$m (Vint tcid_n) -*
                                                    cid_p  |-> primR Tint 1$m (Vint cid) -*
                                                    garb_p |-> primR Tint 1$m (Vint garb) -*
                                                    red_p  |-> primR Tint 1$m (Vint red) -*
                                                    wp_block inc_tu _
                                                      [Sexpr (Eassign (Evar "cid"%pstring Tint)
                                                               (Ebinop Badd (Ecast Cl2r (Evar "cid"%pstring Tint)) (Eint 1 Tint) Tint) Tint)]
                                                      (Kdel_int red_p (Kdel_int garb_p (Kseq (wp_block inc_tu _ []) (Kloop_brk (Inv_find nf) Post_find)))))
                                           with "[Hnc]" as "Hjoin_f"; last first.
                                         { iApply (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (garb = 0))
                                                     (garb_p |-> primR Tint 1$m (Vint garb))
                                                     with "[$Hgarb Hst Hk Hkst Hpoff Hplen Hpred Hpgarb Hpdl Hloff Hllen Hlred Hlgarb Hldl Hpbp Hlbp Htcid Hcid Hred Hjoin_f]");
                                             [intros ?; apply (wp_cmp_local_const inc_tu _ Beq "garb"%pstring garb_p 1 garb 0);
                                                [reflexivity | exact Hgarb_ib | exact int_bound_0 | solve_cmp] |].
                                           iSplit.
                                           - iIntros (Hg0_b) "Hgarb"; apply bool_decide_eq_true in Hg0_b.
                                             assert (Hg0 : z_nth db.(l_cl_garb) cid 1 = 0) by lia.
                                             iApply (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (red = 0))
                                                       (red_p |-> primR Tint 1$m (Vint red))
                                                       with "[$Hred Hst Hk Hkst Hpoff Hplen Hpred Hpgarb Hpdl Hloff Hllen Hlred Hlgarb Hldl Hpbp Hlbp Htcid Hcid Hgarb Hjoin_f]");
                                               [intros ?; apply (wp_cmp_local_const inc_tu _ Beq "red"%pstring red_p 1 red 0);
                                                  [reflexivity | exact Hred_ib | exact int_bound_0 | solve_cmp] |].
                                             iSplit.
                                             + iIntros (_) "Hred".
                                               destruct (dbwf_active _ _ _ Hdbwf1 cid (conj (proj1 Hcid_b) Hcid_lt) Hg0)
                                                 as [Hoff_ge [Hlen_b [Hoff_len Hcl_v]]].
                                               set (off := z_nth db.(l_cl_off) cid 0) in *.
                                               set (len := z_nth db.(l_cl_len) cid 0) in *.
                                               destruct (lookup_Forall_int_bound db.(l_cl_off) cid 0 ltac:(lia) (dbwf_ib_off _ _ _ Hdbwf1))
                                                 as [off_z [Hoff_lk [Hoff_eq _]]]; fold off in Hoff_eq; subst off_z.
                                               destruct (lookup_Forall_int_bound db.(l_cl_len) cid 0 ltac:(lia) (dbwf_ib_len _ _ _ Hdbwf1))
                                                 as [len_z [Hlen_lk [Hlen_eq _]]]; fold len in Hlen_eq; subst len_z.
                                               assert (Hcl_v1 : List.Forall (CdclModel.valid_lit_n N) (z_slice db.(l_db_lits) off len))
                                                 by (eapply List.Forall_impl; [|exact Hcl_v]; intros l [Hvl _]; exact Hvl).
                                               iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpoff Hloff Hcid";
                                                 [discriminate | reflexivity | reflexivity | lia | exact Hoff_lk |].
                                               iIntros (off_p) "Hk Hst Hkst Hpoff Hloff Hcid Hoff".
                                               iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplen Hllen Hcid";
                                                 [discriminate | reflexivity | reflexivity | lia | exact Hlen_lk |].
                                               iIntros (len_p) "Hk Hst Hkst Hplen Hllen Hcid Hlen".
                                               iApply (wp_decl_bool_const inc_tu _ "sat"%pstring);
                                               iIntros (sat_p) "Hsat".
                                               iApply (wp_decl_int_const inc_tu _ "j"%pstring); [exact int_bound_0|].
                                               iIntros (j_p) "Hj".
                                               iApply (wp_scan_db_clause_phases _ _ _
                                                         this idt1.(id_ctrl).(ic_kp) db.(p_db_lits) sc1.(p_bphs) off_p len_p sat_p j_p
                                                         1 1 1 1 1 1 1 1 1 N off len db.(l_db_lits) bphs
                                                         with "[$Hmod $Hk $Hst $Hkst $Hpdl $Hldl $Hpbp $Hlbp $Hoff $Hlen $Hsat $Hj Hpoff Hplen Hpred Hpgarb Hloff Hllen Hlred Hlgarb Htcid Hcid Hgarb Hred Hjoin_f]");
                                                 [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity |
                                                  exact HN1 | exact Hoff_ge | lia | lia | lia | exact Hlb | exact Hfb | exact Hcl_v1 |].
                                               iIntros (sat_res j_end _) "Hk Hst Hkst Hpdl Hldl Hpbp Hlbp Hoff Hlen Hsat Hj".
                                               iApply (wp_block_if_then_r inc_tu _ _ _ [] _ (negb sat_res)
                                                         (sat_p |-> primR Tbool 1$m (Vbool sat_res))
                                                         with "[$Hsat Hst Hk Hkst Hpoff Hplen Hpred Hpgarb Hpdl Hloff Hllen Hlred Hlgarb Hldl Hpbp Hlbp Htcid Hcid Hgarb Hred Hoff Hlen Hj Hjoin_f]");
                                                 [intros ?; apply (wp_cmp_not_local_bool _ "sat"%pstring sat_p 1 sat_res); reflexivity |].
                                               iSplit.
                                               * iIntros (_) "Hsat".
                                                 iStep (wp_stmt_set_local_var inc_tu _ "target_cid"%pstring "cid"%pstring) with "Htcid Hcid";
                                                   [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity |].
                                                 iIntros "Htcid Hcid"; iApply wp_block_nil; iApply Kseq_elim_normal; iApply wp_block_nil.
                                                 iApply (Kdel_int_elim j_p _); [exact Logic.I | iFrame "Hj"].
                                                 iApply (Kdel_bool_elim sat_p _); [exact Logic.I | iFrame "Hsat"].
                                                 iApply (Kdel_int_elim len_p _); [exact Logic.I | iFrame "Hlen"].
                                                 iApply (Kdel_int_elim off_p _); [exact Logic.I | iFrame "Hoff"].
                                                 iApply Kseq_elim_normal; iApply wp_block_nil; iApply Kseq_elim_normal.
                                                 iApply ("Hjoin_f" $! cid with "[%] Hst Hk Hkst Hpoff Hplen Hpred Hpgarb Hpdl Hloff Hllen Hlred Hlgarb Hldl Hpbp Hlbp Htcid Hcid Hgarb Hred");
                                                   right; exact (conj (conj (proj1 Hcid_b) Hcid_lt) Hg0).
                                               * iIntros (_) "Hsat"; iApply wp_block_nil.
                                                 iApply (Kdel_int_elim j_p _); [exact Logic.I | iFrame "Hj"].
                                                 iApply (Kdel_bool_elim sat_p _); [exact Logic.I | iFrame "Hsat"].
                                                 iApply (Kdel_int_elim len_p _); [exact Logic.I | iFrame "Hlen"].
                                                 iApply (Kdel_int_elim off_p _); [exact Logic.I | iFrame "Hoff"].
                                                 iApply Kseq_elim_normal; iApply wp_block_nil; iApply Kseq_elim_normal.
                                                 iApply ("Hjoin_f" $! tcid with "[%] Hst Hk Hkst Hpoff Hplen Hpred Hpgarb Hpdl Hloff Hllen Hlred Hlgarb Hldl Hpbp Hlbp Htcid Hcid Hgarb Hred"); exact Htcid_ok.
                                             + iIntros (_) "Hred"; iApply wp_block_nil; iApply Kseq_elim_normal.
                                               iApply ("Hjoin_f" $! tcid with "[%] Hst Hk Hkst Hpoff Hplen Hpred Hpgarb Hpdl Hloff Hllen Hlred Hlgarb Hldl Hpbp Hlbp Htcid Hcid Hgarb Hred"); exact Htcid_ok.
                                           - iIntros (_) "Hgarb".
                                             iApply ("Hjoin_f" $! tcid with "[%] Hst Hk Hkst Hpoff Hplen Hpred Hpgarb Hpdl Hloff Hllen Hlred Hlgarb Hldl Hpbp Hlbp Htcid Hcid Hgarb Hred"); exact Htcid_ok. }
                                         iIntros (tcid_n Htcid_n) "Hst Hk Hkst Hpoff Hplen Hpred Hpgarb Hpdl Hloff Hllen Hlred Hlgarb Hldl Hpbp Hlbp Htcid Hcid Hgarb Hred".
                                         iStep (wp_stmt_op_local_const inc_tu _ "cid"%pstring Badd _ _ cid_p cid 1 (cid + 1)) with "Hcid";
                                           [exact cadical_inc_tu_cpp17 | reflexivity | exact Hcid_ib | exact int_bound_1 | exact Hcid1_ib | reflexivity |].
                                         iIntros "Hcid"; iApply wp_block_nil.
                                         iApply (Kdel_int_elim red_p _); [exact Logic.I | iFrame "Hred"].
                                         iApply (Kdel_int_elim garb_p _); [exact Logic.I | iFrame "Hgarb"].
                                         iApply Kseq_elim_normal; iApply wp_block_nil; iApply Kloop_brk_normal; iNext.
                                         unfold Inv_find; iExists (cid + 1), tcid_n.
                                         iFrame "Hmod Hst Hk Hkst Hpoff Hplen Hpred Hpgarb Hpdl Hloff Hllen Hlred Hlgarb Hldl Hpbp Hlbp Hnc Htcid Hcid".
                                         iPureIntro; exact (conj (ltac:(lia)) (conj (ltac:(lia)) Htcid_n)).
                           *** iSplitR "Hctrl_r Horig Hprot Hqry Hrng Hscr Hcore Hheur Hdb_r Hwatch Hocc Hext Hku0 Hclvl Hone Hneg Hmv Hv Hai Hsteps Hstep Hsall Hr HQ".
                               ---- unfold Inv_find; iExists 0, (-1).
                                    iFrame "Hmod Hst Hk Hkst Hpoff Hplen Hpred Hpgarb Hpdl Hloff Hllen Hlred Hlgarb Hldl Hpbp Hlbp Hnc Htcid Hcid".
                                    iPureIntro; exact (conj (ltac:(lia)) (conj (ltac:(lia)) (or_introl eq_refl))).
                               ---- unfold Post_find; iIntros "(%tcid & %Htcid_ok & Hst & Hk & Hkst & Hpoff & Hplen & Hpred & Hpgarb & Hpdl & Hloff & Hllen & Hlred & Hlgarb & Hldl & Hpbp & Hlbp & Hnc & Htcid & Hcid)".
                                    assert (Htcid_ib : int_bound tcid) by (unfold int_bound, MAX_ARENA_CAP in *; destruct Htcid_ok; lia).
                                    (* Join continuation before `step = step + 1;`: *)
                                    iAssert (Forall (step_mid : Z) (bphs_n l_vp_n : list Z),
                                               [| 0 <= step_mid <= 64 /\
                                                  64 - (step_mid + 1) <= Z.of_nat ns /\
                                                  Z.of_nat (length bphs_n) = N + 1 /\
                                                  List.Forall (fun x => x = -1 \/ x = 1) bphs_n /\
                                                  Z.of_nat (length l_vp_n) = N + 1 /\
                                                  List.Forall (fun x => x = -1 \/ x = 1) l_vp_n |] -*
                                               this |-> structR inc_cls 1$m -*
                                               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt1.(id_ctrl).(ic_kp)) -*
                                               incProtR this 1 ip1 -*
                                               this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc1.(p_bphs)) -*
                                               int_arrR 1 sc1.(p_bphs) bphs_n -*
                                               idt1.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m -*
                                               coreR idt1.(id_ctrl).(ic_kp) 1 (core_set_vphase c1 l_vp_n) -*
                                               dbR idt1.(id_ctrl).(ic_kp) 1 db -*
                                               one_p   |-> primR Tint 1$m (Vint 1) -*
                                               neg_p   |-> primR Tint 1$m (Vint (-1)) -*
                                               steps_p |-> primR Tint 1$m (Vint 64) -*
                                               step_p  |-> primR Tint 1$m (Vint step_mid) -*
                                               r_p     |-> primR Tint 1$m (Vint r_fin) -*
                                               tcid_p  |-> primR Tint 1$m (Vint tcid) -*
                                               wp_block inc_tu _
                                                 [Sexpr (Eassign (Evar "step"%pstring Tint)
                                                          (Ebinop Badd (Ecast Cl2r (Evar "step"%pstring Tint)) (Eint 1 Tint) Tint) Tint)]
                                                 _)
                                      with "[Hctrl_r Horig Hqry Hrng Hscr Hheur Hwatch Hocc Hext Hku0 Hclvl Hmv Hv Hai Hsall Hnc Hcid HQ]"
                                      as "Hjoin_step"; last first.
                                    ++++ (* `if (target_cid >= 0) { ... } else { step = steps; }` *)
                                         iApply (wp_block_if_seq_r inc_tu _ _ _ _ _ _ (bool_decide (tcid >= 0))
                                                   (tcid_p |-> primR Tint 1$m (Vint tcid))
                                                   with "[$Htcid Hst Hk Hprot Hpbp Hlbp Hkst Hcore Hpoff Hplen Hpred Hpgarb Hpdl Hloff Hllen Hlred Hlgarb Hldl Hdb_r Hone Hneg Hsteps Hstep Hr Hjoin_step]");
                                           [intros ?; apply (wp_cmp_local_const inc_tu _ Bge "target_cid"%pstring tcid_p 1 tcid 0);
                                              [reflexivity | exact Htcid_ib | exact int_bound_0 | solve_cmp] |].
                                         iSplit.
                                         **** iIntros (Htc_ge0) "Htcid"; apply bool_decide_eq_true in Htc_ge0.
                                              destruct Htcid_ok as [Hbad | [Htc_bnd Htc_g0]]; [lia|].
                                              destruct (dbwf_active _ _ _ Hdbwf1 tcid Htc_bnd Htc_g0)
                                                as [Hoff_ge [Hlen_b [Hoff_len Hcl_v]]].
                                              set (off := z_nth db.(l_cl_off) tcid 0) in *.
                                              set (len := z_nth db.(l_cl_len) tcid 0) in *.
                                              destruct (lookup_Forall_int_bound db.(l_cl_off) tcid 0 ltac:(lia) (dbwf_ib_off _ _ _ Hdbwf1))
                                                as [off_z [Hoff_lk [Hoff_eq Hoff_ib]]]; fold off in Hoff_eq; subst off_z.
                                              destruct (lookup_Forall_int_bound db.(l_cl_len) tcid 0 ltac:(lia) (dbwf_ib_len _ _ _ Hdbwf1))
                                                as [len_z [Hlen_lk [Hlen_eq Hlen_ib]]]; fold len in Hlen_eq; subst len_z.
                                              destruct (walk_pick_idx_bounds r_fin len Hr_fin_bnd ltac:(lia))
                                                as [Hq_ib [Hqm_ib [Hpidx_ib Hpidx_bnd]]].
                                              set (q := Z.quot r_fin len) in *.
                                              set (q_mul := q * len) in *.
                                              set (pick_idx := r_fin - q_mul) in *.
                                              assert (Hp_ib : int_bound (off + pick_idx)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                                              destruct (lookup_lt_is_Some_2 db.(l_db_lits) (Z.to_nat (off + pick_idx))) as [plit Hplit_lk]; [lia|].
                                              assert (Hplit_in : In plit (clause_of_db db tcid))
                                                by exact (lookup_in_z_slice db.(l_db_lits) off len pick_idx plit Hoff_ge Hpidx_bnd Hplit_lk).
                                              pose proof Hcl_v as Hcl_fa; rewrite List.Forall_forall in Hcl_fa.
                                              pose proof (proj1 (Hcl_fa plit Hplit_in)) as Hvplit.
                                              pose proof (CdclModel.valid_lit_n_var _ _ Hvplit) as Hpv_bnd.
                                              change (SatModel.lit_var plit) with (Z.abs plit) in Hpv_bnd.
                                              assert (Hplit_ib : int_bound plit) by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
                                              assert (Hplit_abs : -2147483647 <= plit <= 2147483647) by (unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia).
                                              (* `int off = k->cl_off[target_cid]; int len = k->cl_len[target_cid]; int q = r / len; int q_mul = q * len; int pick_idx = r - q_mul; int p = off + pick_idx; int pick_lit = k->db_lits[p]; int pv = k->abs_lit(pick_lit); int pval = k->val(pv); int pprot = prot_buf[pv];` *)
                                              iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpoff Hloff Htcid";
                                                [discriminate | reflexivity | reflexivity | lia | exact Hoff_lk |].
                                              iIntros (off_p) "Hk Hst Hkst Hpoff Hloff Htcid Hoff".
                                              iStep wp_decl_k_arr_var with "Hk Hst Hkst Hplen Hllen Htcid";
                                                [discriminate | reflexivity | reflexivity | lia | exact Hlen_lk |].
                                              iIntros (len_p) "Hk Hst Hkst Hplen Hllen Htcid Hlen".
                                              iStep (wp_decl_int_op_vars inc_tu _ "q"%pstring "r"%pstring "len"%pstring Bdiv)
                                                with "Hr Hlen";
                                                [discriminate | discriminate | reflexivity | reflexivity | exact Hr_fin_ib | exact Hlen_ib | exact Hq_ib | split; [lia | reflexivity] |].
                                              iIntros (q_p) "Hr Hlen Hq".
                                              iStep (wp_decl_int_op_vars inc_tu _ "q_mul"%pstring "q"%pstring "len"%pstring Bmul)
                                                with "Hq Hlen";
                                                [discriminate | discriminate | reflexivity | reflexivity | exact Hq_ib | exact Hlen_ib | exact Hqm_ib | reflexivity |].
                                              iIntros (qm_p) "Hq Hlen Hqm".
                                              iStep (wp_decl_int_op_vars inc_tu _ "pick_idx"%pstring "r"%pstring "q_mul"%pstring Bsub)
                                                with "Hr Hqm";
                                                [discriminate | discriminate | reflexivity | reflexivity | exact Hr_fin_ib | exact Hqm_ib | exact Hpidx_ib | reflexivity |].
                                              iIntros (pidx_p) "Hr Hqm Hpidx".
                                              iStep (wp_decl_int_op_vars inc_tu _ "p"%pstring "off"%pstring "pick_idx"%pstring Badd)
                                                with "Hoff Hpidx";
                                                [discriminate | discriminate | reflexivity | reflexivity | exact Hoff_ib | exact Hpidx_ib | exact Hp_ib | reflexivity |].
                                              iIntros (p_p) "Hoff Hpidx Hp".
                                              iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpdl Hldl Hp";
                                                [discriminate | reflexivity | reflexivity | lia | exact Hplit_lk |].
                                              iIntros (plit_p) "Hk Hst Hkst Hpdl Hldl Hp Hplit".
                                              iDestruct "Hdb_r" as "(Hnc_f & Hccap & Hnl_f & Hlcap & Hpglue & Hppos & Hpremap & Hlglue & Hlpos & Hlremap)".
                                              iAssert (dbR idt1.(id_ctrl).(ic_kp) 1 db)
                                                with "[Hnc_f Hccap Hnl_f Hlcap Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hpremap Hpdl Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlremap Hldl]"
                                                as "Hdb"; [unfold dbR; iFrame|].
                                              iStep wp_decl_k_abs_lit with "Hmod Hk Hst Hkst Hplit";
                                                [discriminate | reflexivity | reflexivity | exact Hplit_abs |].
                                              iIntros (pv_p) "Hk Hst Hkst Hplit Hpv".
                                              assert (Hv_pv : CdclModel.valid_lit_n (core_set_vphase c1 l_vp).(kc_max_var) (Z.abs plit))
                                                by (unfold CdclModel.valid_lit_n; simpl; fold N; lia).
                                              destruct (cwf_vals_sym _ _ Hcwf_cur (Z.abs plit) Hv_pv) as [Hpval_tri _].
                                              assert (Hpval_ib : int_bound (assign_of_core (core_set_vphase c1 l_vp) (Z.abs plit)))
                                                by (unfold int_bound; lia).
                                              iStep sl_wp_decl_k_val with "Hmod Hk Hst Hkst Hcore Hpv";
                                                [discriminate | reflexivity | reflexivity | exact Hcwf_cur | exact Hv_pv |].
                                              iIntros (pval_p) "Hk Hst Hkst Hcore Hpv Hpval".
                                              destruct (lookup_Forall_01 ip1.(l_prot) (Z.abs plit) 0 ltac:(lia) (ipwf_ib_prot _ _ Hprot1))
                                                as [pprot [Hpprot_lk [_ [_ Hpprot_ib]]]].
                                              iEval (unfold incProtR) in "Hprot".
                                              iDestruct "Hprot" as "(Hnp_f & Hirr_f & Hecap_f & Hpuvar & Hpfroz & Hpprot & Hptaint & Hpexte & Hluvar & Hlfroz & Hlprot & Hltaint & Hlexte)".
                                              iStep (wp_decl_int_arr_inc inc_tu _ "pprot"%pstring inc_cls "prot_buf"%pstring "pv"%pstring false)
                                                with "Hpprot Hlprot Hpv Hst";
                                                [discriminate | reflexivity | reflexivity | lia | exact Hpprot_lk |].
                                              iIntros (pprot_p) "Hpprot Hlprot Hpv Hst Hpprot_l".
                                              iAssert (incProtR this 1 ip1)
                                                with "[Hnp_f Hirr_f Hecap_f Hpuvar Hpfroz Hpprot Hptaint Hpexte Hluvar Hlfroz Hlprot Hltaint Hlexte]"
                                                as "Hprot"; [unfold incProtR; iFrame|].
                                              (* Clean up the 10 locals and join into `Hjoin_step`: *)
                                              iAssert (Forall (bphs_n l_vp_n : list Z),
                                                         [| Z.of_nat (length bphs_n) = N + 1 /\
                                                            List.Forall (fun x => x = -1 \/ x = 1) bphs_n /\
                                                            Z.of_nat (length l_vp_n) = N + 1 /\
                                                            List.Forall (fun x => x = -1 \/ x = 1) l_vp_n |] -*
                                                         this |-> structR inc_cls 1$m -*
                                                         this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt1.(id_ctrl).(ic_kp)) -*
                                                         this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc1.(p_bphs)) -*
                                                         int_arrR 1 sc1.(p_bphs) bphs_n -*
                                                         idt1.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m -*
                                                         coreR idt1.(id_ctrl).(ic_kp) 1 (core_set_vphase c1 l_vp_n) -*
                                                         one_p   |-> primR Tint 1$m (Vint 1) -*
                                                         neg_p   |-> primR Tint 1$m (Vint (-1)) -*
                                                         pv_p    |-> primR Tint 1$m (Vint (Z.abs plit)) -*
                                                         pval_p  |-> primR Tint 1$m (Vint (assign_of_core (core_set_vphase c1 l_vp) (Z.abs plit))) -*
                                                         pprot_p |-> primR Tint 1$m (Vint pprot) -*
                                                         wp_block inc_tu _ [] _)
                                                with "[Hprot Hdb Hsteps Hstep Hr Htcid Hoff Hlen Hq Hqm Hpidx Hp Hplit Hjoin_step]"
                                                as "Hclean10"; last first.
                                              { iApply (wp_block_if_then_r inc_tu _ _ _ [] _
                                                          (bool_decide (assign_of_core (core_set_vphase c1 l_vp) (Z.abs plit) = 0))
                                                          (pval_p |-> primR Tint 1$m (Vint (assign_of_core (core_set_vphase c1 l_vp) (Z.abs plit))))
                                                          with "[$Hpval Hst Hk Hpbp Hlbp Hkst Hcore Hone Hneg Hpv Hpprot_l Hclean10]");
                                                  [intros ?; apply (wp_cmp_local_const inc_tu _ Beq "pval"%pstring pval_p 1 _ 0);
                                                     [reflexivity | exact Hpval_ib | exact int_bound_0 | solve_cmp] |].
                                                iSplit.
                                                - iIntros (_) "Hpval".
                                                  iApply (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (pprot = 0))
                                                            (pprot_p |-> primR Tint 1$m (Vint pprot))
                                                            with "[$Hpprot_l Hst Hk Hpbp Hlbp Hkst Hcore Hone Hneg Hpv Hpval Hclean10]");
                                                    [intros ?; apply (wp_cmp_local_const inc_tu _ Beq "pprot"%pstring pprot_p 1 pprot 0);
                                                       [reflexivity | exact Hpprot_ib | exact int_bound_0 | solve_cmp] |].
                                                  iSplit.
                                                  + iIntros (_) "Hpprot_l".
                                                    destruct (lookup_Forall_bphs bphs (Z.abs plit) ltac:(lia) Hfb)
                                                      as [old_ph [Hop_lk [_ [_ [Hop_ib Hnop_ib]]]]].
                                                    destruct (lookup_lt_is_Some_2 l_vp (Z.to_nat (Z.abs plit))) as [old_vp Hold_vp]; [lia|].
                                                    iStep (wp_decl_int_arr_inc inc_tu _ "old_ph"%pstring inc_cls "best_phase_buf"%pstring "pv"%pstring false)
                                                      with "Hpbp Hlbp Hpv Hst";
                                                      [discriminate | reflexivity | reflexivity | lia | exact Hop_lk |].
                                                    iIntros (oph_p) "Hpbp Hlbp Hpv Hst Hoph".
                                                    iStep wp_decl_int_neg_var with "Hoph";
                                                      [discriminate | reflexivity | exact Hop_ib | exact Hnop_ib |].
                                                    iIntros (nph_p) "Hoph Hnph".
                                                    iEval (unfold coreR) in "Hcore".
                                                    iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hp_c & He & Hpv_c & Hpl & Hpt & Hpr_c & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
                                                    iApply (wp_block_if_seq_r inc_tu _ _ _ _ [] _ (bool_decide (-old_ph >= 0))
                                                              (nph_p |-> primR Tint 1$m (Vint (-old_ph)))
                                                              with "[$Hnph Hst Hk Hpbp Hlbp Hkst Hm Hu Hl Hts Hp_c He Hpv_c Hpl Hpt Hpr_c Hpp Hpe Hptr Hpc Hvals Hvlevel Hvtrail Hvreason Hvphase Hvelim Htrail Hctrl Hone Hneg Hpv Hpval Hpprot_l Hoph Hclean10]");
                                                      [intros ?; apply (wp_cmp_local_const inc_tu _ Bge "new_ph"%pstring nph_p 1 (-old_ph) 0);
                                                         [reflexivity | exact Hnop_ib | exact int_bound_0 | solve_cmp] |].
                                                    iSplit.
                                                    * iIntros (_) "Hnph".
                                                      iStep (wp_stmt_set_arr_vars_inc inc_tu _ inc_cls "best_phase_buf"%pstring "pv"%pstring "one"%pstring)
                                                        with "Hpbp Hlbp Hst Hpv Hone";
                                                        [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hop_lk |].
                                                      iIntros "Hpbp Hlbp Hst Hpv Hone".
                                                      iStep sl_wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hpp Hvphase Hpv Hone";
                                                        [reflexivity | reflexivity | reflexivity | lia | exact Hold_vp |].
                                                      iIntros "Hk Hst Hkst Hpp Hvphase Hpv Hone".
                                                      iApply wp_block_nil; iApply Kseq_elim_normal; iApply wp_block_nil.
                                                      iApply (Kdel_int_elim nph_p _); [exact Logic.I | iFrame "Hnph"].
                                                      iApply (Kdel_int_elim oph_p _); [exact Logic.I | iFrame "Hoph"].
                                                      iApply Kseq_elim_normal; iApply wp_block_nil; iApply Kseq_elim_normal.
                                                      iApply ("Hclean10" $! (<[Z.to_nat (Z.abs plit) := 1]> bphs) (<[Z.to_nat (Z.abs plit) := 1]> l_vp)
                                                                with "[%] Hst Hk Hpbp Hlbp Hkst [$Hm $Hu $Hl $Hts $Hp_c $He $Hpv_c $Hpl $Hpt $Hpr_c $Hpp $Hpe $Hptr $Hpc $Hvals $Hvlevel $Hvtrail $Hvreason $Hvphase $Hvelim $Htrail $Hctrl] Hone Hneg Hpv Hpval Hpprot_l").
                                                      rewrite !length_insert; refine (conj Hlb (conj _ (conj Hlvp _)));
                                                        apply Forall_insert_Z; [exact Hfb | right; reflexivity | exact Hfvp | right; reflexivity].
                                                    * iIntros (_) "Hnph".
                                                      iStep (wp_stmt_set_arr_vars_inc inc_tu _ inc_cls "best_phase_buf"%pstring "pv"%pstring "neg_one"%pstring)
                                                        with "Hpbp Hlbp Hst Hpv Hneg";
                                                        [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hop_lk |].
                                                      iIntros "Hpbp Hlbp Hst Hpv Hneg".
                                                      iStep sl_wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hpp Hvphase Hpv Hneg";
                                                        [reflexivity | reflexivity | reflexivity | lia | exact Hold_vp |].
                                                      iIntros "Hk Hst Hkst Hpp Hvphase Hpv Hneg".
                                                      iApply wp_block_nil; iApply Kseq_elim_normal; iApply wp_block_nil.
                                                      iApply (Kdel_int_elim nph_p _); [exact Logic.I | iFrame "Hnph"].
                                                      iApply (Kdel_int_elim oph_p _); [exact Logic.I | iFrame "Hoph"].
                                                      iApply Kseq_elim_normal; iApply wp_block_nil; iApply Kseq_elim_normal.
                                                      iApply ("Hclean10" $! (<[Z.to_nat (Z.abs plit) := -1]> bphs) (<[Z.to_nat (Z.abs plit) := -1]> l_vp)
                                                                with "[%] Hst Hk Hpbp Hlbp Hkst [$Hm $Hu $Hl $Hts $Hp_c $He $Hpv_c $Hpl $Hpt $Hpr_c $Hpp $Hpe $Hptr $Hpc $Hvals $Hvlevel $Hvtrail $Hvreason $Hvphase $Hvelim $Htrail $Hctrl] Hone Hneg Hpv Hpval Hpprot_l").
                                                      rewrite !length_insert; refine (conj Hlb (conj _ (conj Hlvp _)));
                                                        apply Forall_insert_Z; [exact Hfb | left; reflexivity | exact Hfvp | left; reflexivity].
                                                  + iIntros (_) "Hpprot_l"; iApply wp_block_nil; iApply Kseq_elim_normal.
                                                    iApply ("Hclean10" $! bphs l_vp with "[%] Hst Hk Hpbp Hlbp Hkst Hcore Hone Hneg Hpv Hpval Hpprot_l");
                                                      exact (conj Hlb (conj Hfb (conj Hlvp Hfvp))).
                                                - iIntros (_) "Hpval".
                                                  iApply ("Hclean10" $! bphs l_vp with "[%] Hst Hk Hpbp Hlbp Hkst Hcore Hone Hneg Hpv Hpval Hpprot_l");
                                                    exact (conj Hlb (conj Hfb (conj Hlvp Hfvp))). }
                                              iIntros (bphs_n l_vp_n [Hlb_n [Hfb_n [Hlvp_n Hfvp_n]]])
                                                "Hst Hk Hpbp Hlbp Hkst Hcore Hone Hneg Hpv Hpval Hpprot_l".
                                              iApply wp_block_nil.
                                              iApply (Kdel_int_elim pprot_p _); [exact Logic.I | iFrame "Hpprot_l"].
                                              iApply (Kdel_int_elim pval_p _); [exact Logic.I | iFrame "Hpval"].
                                              iApply (Kdel_int_elim pv_p _); [exact Logic.I | iFrame "Hpv"].
                                              iApply (Kdel_int_elim plit_p _); [exact Logic.I | iFrame "Hplit"].
                                              iApply (Kdel_int_elim p_p _); [exact Logic.I | iFrame "Hp"].
                                              iApply (Kdel_int_elim pidx_p _); [exact Logic.I | iFrame "Hpidx"].
                                              iApply (Kdel_int_elim qm_p _); [exact Logic.I | iFrame "Hqm"].
                                              iApply (Kdel_int_elim q_p _); [exact Logic.I | iFrame "Hq"].
                                              iApply (Kdel_int_elim len_p _); [exact Logic.I | iFrame "Hlen"].
                                              iApply (Kdel_int_elim off_p _); [exact Logic.I | iFrame "Hoff"].
                                              iApply Kseq_elim_normal.
                                              iApply ("Hjoin_step" $! step bphs_n l_vp_n
                                                        with "[%] Hst Hk Hprot Hpbp Hlbp Hkst Hcore Hdb Hone Hneg Hsteps Hstep Hr Htcid").
                                              exact (conj (ltac:(lia)) (conj (ltac:(lia)) (conj Hlb_n (conj Hfb_n (conj Hlvp_n Hfvp_n))))).
                                         **** (* `else { step = steps; }` *)
                                              iIntros (_) "Htcid".
                                              iDestruct "Hdb_r" as "(Hnc_f & Hccap & Hnl_f & Hlcap & Hpglue & Hppos & Hpremap & Hlglue & Hlpos & Hlremap)".
                                              iAssert (dbR idt1.(id_ctrl).(ic_kp) 1 db)
                                                with "[Hnc_f Hccap Hnl_f Hlcap Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hpremap Hpdl Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlremap Hldl]"
                                                as "Hdb"; [unfold dbR; iFrame|].
                                              iStep (wp_stmt_set_local_var inc_tu _ "step"%pstring "steps"%pstring) with "Hstep Hsteps";
                                                [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity |].
                                              iIntros "Hstep Hsteps"; iApply wp_block_nil; iApply Kseq_elim_normal.
                                              iApply ("Hjoin_step" $! 64 bphs l_vp
                                                        with "[%] Hst Hk Hprot Hpbp Hlbp Hkst Hcore Hdb Hone Hneg Hsteps Hstep Hr Htcid").
                                              exact (conj (ltac:(lia)) (conj (ltac:(lia)) (conj Hlb (conj Hfb (conj Hlvp Hfvp))))).
                                    ++++ iIntros (step_mid bphs_n l_vp_n [Hsm_b [Hsm_rem [Hlb_n [Hfb_n [Hlvp_n Hfvp_n]]]]])
                                           "Hst Hk Hprot Hpbp Hlbp Hkst Hcore Hdb Hone Hneg Hsteps Hstep Hr Htcid".
                                         assert (Hsm_ib : int_bound step_mid) by (unfold int_bound; lia).
                                         assert (Hsm1_ib : int_bound (step_mid + 1)) by (unfold int_bound; lia).
                                         iStep (wp_stmt_op_local_const inc_tu _ "step"%pstring Badd _ _ step_p step_mid 1 (step_mid + 1)) with "Hstep";
                                           [exact cadical_inc_tu_cpp17 | reflexivity | exact Hsm_ib | exact int_bound_1 | exact Hsm1_ib | reflexivity |].
                                         iIntros "Hstep"; iApply wp_block_nil.
                                         iApply (Kdel_int_elim cid_p _); [exact Logic.I | iFrame "Hcid"].
                                         iApply (Kdel_int_elim tcid_p _); [exact Logic.I | iFrame "Htcid"].
                                         iApply (Kdel_int_elim nc_p _); [exact Logic.I | iFrame "Hnc"].
                                         iApply (Kdel_int_elim r_p _); [exact Logic.I | iFrame "Hr"].
                                         iApply (Kdel_bool_elim sall_p _); [exact Logic.I | iFrame "Hsall"].
                                         iApply Kloop_elim_normal; iNext; unfold Inv_step.
                                         iExists (step_mid + 1), r_fin, bphs_n, l_vp_n.
                                         iFrame "Hmod Hst Hk Hctrl_r Horig Hprot Hqry Hrng Hpbp Hlbp Hscr Hkst Hcore Hheur Hdb Hwatch Hocc Hext Hku0 Hclvl Hone Hneg Hmv Hv Hai Hsteps Hstep HQ".
                                         iPureIntro; exact (conj (ltac:(lia)) (conj Hsm_rem (conj Hr_fin_ib (conj Hlb_n (conj Hfb_n (conj Hlvp_n Hfvp_n)))))).
  Qed.

  (** 5.4 `IncrementalKernel::rephase_round()` (`void`): *)
  Theorem wp_inc_rephase_round
      (this : ptr)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (Q : ptr -> epred) :
    inc_activeR this 1 F_Added C_pending CB_pending idt **
    (Forall (rp : ptr) (idt' : IncData),
       [| idt'.(id_orig)  = idt.(id_orig) /\
          idt'.(id_prot)  = idt.(id_prot) /\
          idt'.(id_query) = idt.(id_query) /\
          idt'.(id_kd).(kd_heur) = idt.(id_kd).(kd_heur) /\
          idt'.(id_kd).(kd_core).(kc_max_var) = idt.(id_kd).(kd_core).(kc_max_var) /\
          idt'.(id_ctrl).(ic_perm_unsat)      = idt.(id_ctrl).(ic_perm_unsat) /\
          idt'.(id_ctrl).(ic_assump_conflict) = idt.(id_ctrl).(ic_assump_conflict) /\
          idt'.(id_kd).(kd_core).(kc_unsat)   = idt.(id_kd).(kd_core).(kc_unsat) /\
          idt'.(id_kd).(kd_core).(kc_level)   = 0 /\
          idt'.(id_ctrl).(ic_assump_level)    = 0 |] -*
       inc_activeR this 1 F_Added C_pending CB_pending idt' -*
       rp |-> primR Tvoid 1$m Vvoid -*
       Q rp)
    |-- wp_method inc_tu m_inc_rephase [this] Q.
  Proof.
    unfold m_inc_rephase.
    apply wp_method_block0; [reflexivity|].
    iIntros "(#Hmod & [Hraw %Hact0] & HQ)".
    pose proof (kinv_core _ _ (iai_kernel _ _ _ _ Hact0)) as Hcwf0.
    pose proof (cwf_lvl_bnd _ _ Hcwf0); pose proof (cwf_vars_bnd _ _ Hcwf0).
    assert (Hclvl_ib : int_bound idt.(id_kd).(kd_core).(kc_level)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    iEval (unfold inc_rawR, incCtrlR, kernel_rawR, coreR) in "Hraw".
    iDestruct "Hraw" as "(Hst & (Hk & Hvc & Hpu & Hac & Hal) & Horig & Hprot & Hqry & Hsc & (Hkst & (Hm & Hku & Hl & Hcore_r) & Hkd_r))".
    (* `int cur_lvl = k->level; if (cur_lvl > 0) { k->backtrack(0); } assump_level = 0;` *)
    iStep wp_decl_k_field_int with "Hk Hst Hkst Hl"; [reflexivity|].
    iIntros (clvl_p) "Hk Hst Hkst Hl Hclvl".
    iAssert (coreR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd).(kd_core))
      with "[Hm Hku Hl Hcore_r]" as "Hcore"; [unfold coreR; iFrame|].
    iAssert (Forall c1 : CoreData,
               [| CoreWF idt.(id_kd).(kd_db).(kdb_num_clauses) c1 /\
                  c1.(kc_max_var) = idt.(id_kd).(kd_core).(kc_max_var) /\
                  c1.(kc_unsat)   = idt.(id_kd).(kd_core).(kc_unsat) /\
                  c1.(kc_level)   = 0 /\
                  c1.(kc_eliminated_vars) = idt.(id_kd).(kd_core).(kc_eliminated_vars) /\
                  (forall v : Z, elim_of_core c1 v = elim_of_core idt.(id_kd).(kd_core) v) /\
                  level0_trail_lits c1 = level0_trail_lits idt.(id_kd).(kd_core) |] -*
               this |-> structR inc_cls 1$m -*
               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) -*
               idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m -*
               coreR idt.(id_ctrl).(ic_kp) 1 c1 -*
               clvl_p |-> primR Tint 1$m (Vint idt.(id_kd).(kd_core).(kc_level)) -*
               wp_block inc_tu _ _ _)
      with "[Hvc Hpu Hac Hal Horig Hprot Hqry Hsc Hkd_r HQ]" as "Hafter_bt"; last first.
    - iApply (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (idt.(id_kd).(kd_core).(kc_level) > 0))
                (clvl_p |-> primR Tint 1$m (Vint idt.(id_kd).(kd_core).(kc_level)))
                with "[$Hclvl Hst Hk Hkst Hcore Hafter_bt]");
        [intros ?; apply (wp_cmp_local_const inc_tu _ Bgt "cur_lvl"%pstring clvl_p 1 _ 0);
           [reflexivity | exact Hclvl_ib | exact int_bound_0 | solve_cmp] |].
      iSplit.
      + iIntros (_) "Hclvl".
        iStep wp_stmt_k_backtrack_0 with "Hmod Hk Hst Hkst Hcore"; [reflexivity | exact Hcwf0 |].
        iIntros (c1 Hc1) "Hk Hst Hkst Hcore1"; iApply wp_block_nil; iApply Kseq_elim_normal.
        iApply ("Hafter_bt" $! c1 with "[%] Hst Hk Hkst Hcore1 Hclvl"); exact Hc1.
      + iIntros (Hle0) "Hclvl"; apply bool_decide_eq_false in Hle0.
        assert (Hlvl0 : idt.(id_kd).(kd_core).(kc_level) = 0) by lia.
        iApply ("Hafter_bt" $! idt.(id_kd).(kd_core) with "[%] Hst Hk Hkst Hcore Hclvl").
        exact (conj Hcwf0 (conj eq_refl (conj eq_refl (conj Hlvl0 (conj eq_refl (conj (fun _ => eq_refl) eq_refl)))))).
    - iIntros (c1 (Hcwf1 & Hmv1 & Hku1 & Hlvl1 & Hev1 & Hel1 & Hl01)) "Hst Hk Hkst Hcore1 Hclvl".
      (* `assump_level = 0;` *)
      iStep (wp_stmt_set_field_const inc_tu _ inc_cls "assump_level"%pstring) with "Hal Hst";
        [exact cadical_inc_tu_cpp17 | reflexivity | exact int_bound_0 |].
      iIntros "Hal Hst".
      destruct (sl_active_backtrack_0_preserves_inv F_Added C_pending CB_pending idt c1
                  Hact0 Hcwf1 Hmv1 Hku1 Hlvl1 Hev1 Hel1 Hl01) as [Hact1 _].
      set (idt1 := sl_idt_backtrack_0 idt c1).
      set (sc0 := idt.(id_scratch)).
      set (N   := c1.(kc_max_var)).
      pose proof (iai_scratch _ _ _ _ Hact1) as Hscwf1; unfold idt1, sl_idt_backtrack_0 in Hscwf1; simpl in Hscwf1; fold N sc0 in Hscwf1.
      pose proof (kinv_heur _ _ (iai_kernel _ _ _ _ Hact1)) as Hhwf1; unfold idt1, sl_idt_backtrack_0 in Hhwf1; simpl in Hhwf1; fold N in Hhwf1.
      pose proof (cwf_vars_bnd _ _ Hcwf1) as HN1; fold N in HN1.
      pose proof (cwf_len_vphase _ _ Hcwf1) as Hlvp1_len; fold N in Hlvp1_len.
      pose proof (cwf_ib_vphase _ _ Hcwf1)  as Hlvp1_fa.
      pose proof (iswf_reph_bnd _ _ Hscwf1)  as Hrc_bnd.
      pose proof (iswf_nreph_bnd _ _ Hscwf1) as Hnr_bnd.
      pose proof (iswf_len_bphs _ _ Hscwf1)  as Hbphs_len.
      pose proof (iswf_ib_bphs _ _ Hscwf1)   as Hbphs_fa.
      pose proof (hwf_confl_bnd _ _ Hhwf1)   as Hcf_bnd.
      (* `if (rephase_count < 100000000) { rephase_count = rephase_count + 1; }` *)
      iEval (unfold incScratchR) in "Hsc".
      iDestruct "Hsc" as "(Hrc & Hrng & Hnr & Hplm & Hpwk & Hpdm & Hpbp & Hpgt & Hpg1 & Hpg2 & Hpg3 & Hllm & Hlwk & Hldm & Hlbp & Hlgt & Hlg1 & Hlg2 & Hlg3)".
      assert (Hrc0_ib : int_bound sc0.(is_rephase_count)) by (unfold int_bound; lia).
      assert (H100m_ib : int_bound 100000000) by (unfold int_bound; lia).
      set (rc1 := if sc0.(is_rephase_count) <? 100000000 then sc0.(is_rephase_count) + 1 else sc0.(is_rephase_count)).
      assert (Hrc1_bnd : 0 <= rc1 <= 100000000)
        by (unfold rc1; destruct (Z.ltb_spec sc0.(is_rephase_count) 100000000); lia).
      iAssert (this ,, _field (Field inc_cls (field_name.Id "rephase_count"%pstring)) |-> primR Tint 1$m (Vint rc1) -*
               this |-> structR inc_cls 1$m -* wp_block inc_tu _ _ _)
        with "[Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hrng Hnr Hplm Hpwk Hpdm Hpbp Hpgt Hpg1 Hpg2 Hpg3 Hllm Hlwk Hldm Hlbp Hlgt Hlg1 Hlg2 Hlg3 Hkst Hcore1 Hkd_r Hclvl HQ]"
        as "Hafter_rc"; last first.
      + iApply (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (sc0.(is_rephase_count) < 100000000))
                  (this ,, _field (Field inc_cls (field_name.Id "rephase_count"%pstring)) |-> primR Tint 1$m (Vint sc0.(is_rephase_count)) **
                   this |-> structR inc_cls 1$m)
                  with "[$Hrc $Hst Hafter_rc]");
          [intros ?; apply (wp_cmp_field_const inc_tu _ Blt inc_cls "rephase_count"%pstring this 1 1 _ 100000000);
             [reflexivity | exact Hrc0_ib | exact H100m_ib | solve_cmp] |].
        iSplit.
        * iIntros (Hlt_b) "[Hrc Hst]"; apply bool_decide_eq_true in Hlt_b.
          assert (Hrc1_ib' : int_bound (sc0.(is_rephase_count) + 1)) by (unfold int_bound; lia).
          iStep (wp_stmt_op_field_const inc_tu _ inc_cls "rephase_count"%pstring Badd _ _ this 1
                   sc0.(is_rephase_count) 1 (sc0.(is_rephase_count) + 1)) with "Hrc Hst";
            [exact cadical_inc_tu_cpp17 | reflexivity | exact Hrc0_ib | exact int_bound_1 | exact Hrc1_ib' | reflexivity |].
          iIntros "Hrc Hst"; iApply wp_block_nil; iApply Kseq_elim_normal.
          assert (Heq_rc : rc1 = sc0.(is_rephase_count) + 1)
            by (unfold rc1; replace (sc0.(is_rephase_count) <? 100000000) with true by lia; reflexivity).
          iEval (rewrite -(f_equal Vint Heq_rc)) in "Hrc".
          iApply ("Hafter_rc" with "Hrc Hst").
        * iIntros (Hge_b) "[Hrc Hst]"; apply bool_decide_eq_false in Hge_b.
          assert (Heq_rc : rc1 = sc0.(is_rephase_count))
            by (unfold rc1; replace (sc0.(is_rephase_count) <? 100000000) with false by lia; reflexivity).
          iEval (rewrite -(f_equal Vint Heq_rc)) in "Hrc".
          iApply ("Hafter_rc" with "Hrc Hst").
      + iIntros "Hrc Hst".
        (* `int q = rephase_count / 5; int q_mul = q * 5; int mode = rephase_count - q_mul; int one = 1; int neg_one = -1; int mv = k->max_var;` *)
        destruct (rephase_mode_bounds rc1 Hrc1_bnd) as [Hrc1_ib [Hq_ib [Hqm_ib Hmode_ib]]].
        set (q := Z.quot rc1 5) in *.
        set (q_mul := q * 5) in *.
        set (mode := rc1 - q_mul) in *.
        assert (H5_ib : int_bound 5) by (unfold int_bound; lia).
        assert (Hm1_ib : int_bound (-1)) by (unfold int_bound; lia).
        assert (HN_ib : int_bound N) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
        iStep (wp_decl_int_op_field_const inc_tu _ "q"%pstring inc_cls "rephase_count"%pstring Bdiv)
          with "Hrc Hst";
          [reflexivity | exact Hrc1_ib | exact H5_ib | exact Hq_ib | split; [lia | reflexivity] |].
        iIntros (q_p) "Hrc Hst Hq".
        iStep (wp_decl_int_op_var_const inc_tu _ "q_mul"%pstring "q"%pstring Bmul)
          with "Hq";
          [discriminate | reflexivity | exact Hq_ib | exact H5_ib | exact Hqm_ib | reflexivity |].
        iIntros (qm_p) "Hq Hqm".
        iStep (wp_decl_int_op_field_var inc_tu _ "mode"%pstring inc_cls "rephase_count"%pstring "q_mul"%pstring Bsub)
          with "Hrc Hst Hqm";
          [discriminate | reflexivity | reflexivity | exact Hrc1_ib | exact Hqm_ib | exact Hmode_ib | reflexivity |].
        iIntros (mode_p) "Hrc Hst Hqm Hmode".
        iApply (wp_decl_int_const inc_tu _ "one"%pstring); [exact int_bound_1|].
        iIntros (one_p) "Hone".
        iApply (wp_decl_int_neg_const inc_tu _ "neg_one"%pstring); [exact int_bound_1 | exact Hm1_ib |].
        iIntros (neg_p) "Hneg".
        iEval (unfold coreR) in "Hcore1"; iDestruct "Hcore1" as "(Hm & Hcore1_r)".
        iStep wp_decl_k_field_int with "Hk Hst Hkst Hm"; [reflexivity|].
        iIntros (mv_p) "Hk Hst Hkst Hm Hmv".
        iAssert (coreR idt.(id_ctrl).(ic_kp) 1 c1) with "[Hm Hcore1_r]" as "Hcore1"; [unfold coreR; iFrame|].
        set (sc_rc := scratch_set_rephase sc0 rc1 sc0.(is_next_rephase) sc0.(l_bphs)).
        pose proof (scratch_set_rephase_wf N sc0 rc1 sc0.(is_next_rephase) sc0.(l_bphs)
                      Hscwf1 Hrc1_bnd Hnr_bnd Hbphs_len Hbphs_fa) as Hscwf_rc.
        set (idt_rc := idt_set_vphase_scratch idt1 c1.(l_vphase) sc_rc).
        assert (Hc1_id : core_set_vphase c1 c1.(l_vphase) = c1) by (destruct c1; reflexivity).
        pose proof (active_set_vphase_scratch_preserves_inv F_Added C_pending CB_pending idt1 c1.(l_vphase) sc_rc
                      Hact1 Hlvp1_len Hlvp1_fa Hscwf_rc) as Hact_rc.
        iAssert (incScratchR this 1 sc_rc)
          with "[Hrc Hrng Hnr Hplm Hpwk Hpdm Hpbp Hpgt Hpg1 Hpg2 Hpg3 Hllm Hlwk Hldm Hlbp Hlgt Hlg1 Hlg2 Hlg3]"
          as "Hsc_rc"; [unfold incScratchR, sc_rc, scratch_set_rephase; simpl; iFrame|].
        (* Continuation after `if (mode == 0) ... else if ... else warmup_round()`: *)
        iAssert (Forall idt2 : IncData,
                   [| IncActiveInv F_Added C_pending CB_pending idt2 /\
                      idt2.(id_ctrl) = idt1.(id_ctrl) /\
                      idt2.(id_orig) = idt.(id_orig) /\
                      idt2.(id_prot) = idt.(id_prot) /\
                      idt2.(id_query) = idt.(id_query) /\
                      idt2.(id_kd).(kd_heur) = idt.(id_kd).(kd_heur) /\
                      idt2.(id_kd).(kd_core).(kc_max_var) = N /\
                      idt2.(id_kd).(kd_core).(kc_unsat) = idt.(id_kd).(kd_core).(kc_unsat) /\
                      idt2.(id_kd).(kd_core).(kc_level) = 0 |] -*
                   inc_rawR this 1 idt2 -*
                   mode_p |-> primR Tint 1$m (Vint mode) -*
                   one_p  |-> primR Tint 1$m (Vint 1) -*
                   neg_p  |-> primR Tint 1$m (Vint (-1)) -*
                   mv_p   |-> primR Tint 1$m (Vint N) -*
                   wp_block inc_tu _ _ _)
          with "[Hclvl Hq Hqm HQ]" as "Hafter_mode"; last first.
        * (* 5-way `if (mode == 0) ... else if (mode == 1) ... else if (mode == 2) ... else if (mode == 3) ... else warmup_round();` *)
          assert (H2_ib : int_bound 2) by (unfold int_bound; lia).
          assert (H3_ib : int_bound 3) by (unfold int_bound; lia).
          iApply (sl_wp_block_if_elif_r_inc _ _ _ _ _ _ (bool_decide (mode = 0))
                    (mode_p |-> primR Tint 1$m (Vint mode))
                    with "[$Hmode Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hsc_rc Hkst Hcore1 Hkd_r Hone Hneg Hmv Hafter_mode]");
            [intros ?; apply (wp_cmp_local_const inc_tu _ Beq "mode"%pstring mode_p 1 mode 0);
               [reflexivity | exact Hmode_ib | exact int_bound_0 | solve_cmp] |].
          iSplit.
          -- (* `mode == 0`: set `k->var_phase[1..mv] = 1` *)
             iIntros (_) "Hmode".
             iApply (wp_decl_int_const inc_tu _ "v"%pstring); [exact int_bound_1|].
             iIntros (v_p) "Hv".
             iEval (unfold coreR) in "Hcore1".
             iDestruct "Hcore1" as "(Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
             set (Inv_m0 := fun rem : nat =>
               (Exists (v : Z) (l_vp : list Z),
                  [| 1 <= v <= N + 1 /\ rem = Z.to_nat (N + 1 - v) /\
                     Z.of_nat (length l_vp) = N + 1 /\ List.Forall (fun x => x = -1 \/ x = 1) l_vp |] **
                  this |-> structR inc_cls 1$m **
                  this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
                  idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                  idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "var_phase"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c1.(p_vphase)) **
                  int_arrR 1 c1.(p_vphase) l_vp **
                  one_p |-> primR Tint 1$m (Vint 1) **
                  mv_p  |-> primR Tint 1$m (Vint N) **
                  v_p   |-> primR Tint 1$m (Vint v))%I).
             set (Post_m0 :=
               (Exists l_vp' : list Z,
                  [| Z.of_nat (length l_vp') = N + 1 /\ List.Forall (fun x => x = -1 \/ x = 1) l_vp' |] **
                  this |-> structR inc_cls 1$m **
                  this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
                  idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                  idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "var_phase"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c1.(p_vphase)) **
                  int_arrR 1 c1.(p_vphase) l_vp' **
                  one_p |-> primR Tint 1$m (Vint 1) **
                  mv_p  |-> primR Tint 1$m (Vint N) **
                  v_p   |-> primR Tint 1$m (Vint (N + 1)))%I).
             iApply (wp_block_while_brk _ _ _ [] _ Inv_m0 Post_m0 (Z.to_nat N)).
             ++ unfold Inv_m0, Post_m0; iIntros "(%v & %l_vp & (%Hv_b & %Hr0 & %Hlvp & %Hfvp) & Hst & Hk & Hkst & Hpp & Hvphase & Hone & Hmv & Hv)".
                assert (v = N + 1) by lia; subst v; assert (HN1_ib : int_bound (N + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                iApply (wp_cmp_locals inc_tu _ Ble "v"%pstring "mv"%pstring v_p mv_p 1 1 (N + 1) N false
                          with "[$Hv $Hmv Hst Hk Hkst Hpp Hvphase Hone]");
                  [reflexivity | reflexivity | exact HN1_ib | exact HN_ib | solve_cmp |].
                iIntros (ft Hft) "[Hv Hmv]"; iSplitR; [iPureIntro; exact (conj eq_refl Hft) | iExists l_vp; iFrame; iPureIntro; exact (conj Hlvp Hfvp)].
             ++ intros nm0; unfold Inv_m0, Post_m0; iIntros "(%v & %l_vp & (%Hv_b & %HrS & %Hlvp & %Hfvp) & Hst & Hk & Hkst & Hpp & Hvphase & Hone & Hmv & Hv)".
                assert (Hv_ib : int_bound v) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                assert (Hv1_ib : int_bound (v + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                destruct (lookup_lt_is_Some_2 l_vp (Z.to_nat v)) as [ovp Hovp]; [lia|].
                iApply (wp_cmp_locals inc_tu _ Ble "v"%pstring "mv"%pstring v_p mv_p 1 1 v N true
                          with "[$Hv $Hmv Hst Hk Hkst Hpp Hvphase Hone]");
                  [reflexivity | reflexivity | exact Hv_ib | exact HN_ib | solve_cmp |].
                iIntros (ft Hft) "[Hv Hmv]"; iExists true; iSplitR; [iPureIntro; exact (conj eq_refl Hft)|].
                iStep sl_wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hpp Hvphase Hv Hone";
                  [reflexivity | reflexivity | reflexivity | lia | exact Hovp |]; iIntros "Hk Hst Hkst Hpp Hvphase Hv Hone".
                iStep (wp_stmt_op_local_const inc_tu _ "v"%pstring Badd _ _ v_p v 1 (v + 1)) with "Hv";
                  [exact cadical_inc_tu_cpp17 | reflexivity | exact Hv_ib | exact int_bound_1 | exact Hv1_ib | reflexivity |]; iIntros "Hv".
                iApply wp_block_nil; iApply Kloop_brk_normal; iNext; unfold Inv_m0; iExists (v + 1), (<[Z.to_nat v := 1]> l_vp); iFrame.
                iPureIntro; split; [lia | split; [lia | split; [rewrite length_insert; exact Hlvp | apply Forall_insert_Z; [exact Hfvp | right; reflexivity]]]].
             ++ iSplitR "Hm Hu Hl Hts Hp He Hpv Hpl Hpt Hpr Hpe Hptr Hpc Hvals Hvlevel Hvtrail Hvreason Hvelim Htrail Hctrl Hvc Hpu Hac Hal Horig Hprot Hqry Hsc_rc Hkd_r Hmode Hneg Hafter_mode".
                ** unfold Inv_m0; iExists 1, c1.(l_vphase); iFrame; iPureIntro; exact (conj (ltac:(lia)) (conj (ltac:(lia)) (conj Hlvp1_len Hlvp1_fa))).
                ** unfold Post_m0; iIntros "(%l_vp' & (%Hlvp' & %Hfvp') & Hst & Hk & Hkst & Hpp & Hvphase & Hone & Hmv & Hv)".
                   iApply wp_block_nil; iApply (Kdel_int_elim v_p _); [exact Logic.I | iFrame "Hv"]; iApply Kseq_elim_normal.
                   set (idt2 := idt_set_vphase_scratch idt1 l_vp' sc_rc).
                   pose proof (active_set_vphase_scratch_preserves_inv F_Added C_pending CB_pending idt1 l_vp' sc_rc Hact1 Hlvp' Hfvp' Hscwf_rc) as Hact2.
                   iApply ("Hafter_mode" $! idt2
                             with "[%] [$Hst $Hk $Hvc $Hpu $Hac $Hal $Horig $Hprot $Hqry $Hsc_rc $Hkst $Hm $Hu $Hl $Hts $Hp $He $Hpv $Hpl $Hpt $Hpr $Hpp $Hpe $Hptr $Hpc $Hvals $Hvlevel $Hvtrail $Hvreason $Hvphase $Hvelim $Htrail $Hctrl $Hkd_r] Hmode Hone Hneg Hmv").
                   exact (conj Hact2 (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj Hku1 Hlvl1)))))))).
          -- iIntros (_) "Hmode".
             iApply (sl_wp_if_r_inc _ _ _ _ _ (bool_decide (mode = 1))
                       (mode_p |-> primR Tint 1$m (Vint mode))
                       with "[$Hmode Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hsc_rc Hkst Hcore1 Hkd_r Hone Hneg Hmv Hafter_mode]");
               [intros ?; apply (wp_cmp_local_const inc_tu _ Beq "mode"%pstring mode_p 1 mode 1);
                  [reflexivity | exact Hmode_ib | exact int_bound_1 | solve_cmp] |].
             iSplit.
             ++ (* `mode == 1`: set `k->var_phase[1..mv] = -1` *)
                iIntros (_) "Hmode"; iApply wp_seq.
                iApply (wp_decl_int_const inc_tu _ "v"%pstring); [exact int_bound_1|]; iIntros (v_p) "Hv".
                iEval (unfold coreR) in "Hcore1".
                iDestruct "Hcore1" as "(Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
                set (Inv_m1 := fun rem : nat =>
                  (Exists (v : Z) (l_vp : list Z),
                     [| 1 <= v <= N + 1 /\ rem = Z.to_nat (N + 1 - v) /\
                        Z.of_nat (length l_vp) = N + 1 /\ List.Forall (fun x => x = -1 \/ x = 1) l_vp |] **
                     this |-> structR inc_cls 1$m **
                     this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
                     idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                     idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "var_phase"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c1.(p_vphase)) **
                     int_arrR 1 c1.(p_vphase) l_vp **
                     neg_p |-> primR Tint 1$m (Vint (-1)) **
                     mv_p  |-> primR Tint 1$m (Vint N) **
                     v_p   |-> primR Tint 1$m (Vint v))%I).
                set (Post_m1 :=
                  (Exists l_vp' : list Z,
                     [| Z.of_nat (length l_vp') = N + 1 /\ List.Forall (fun x => x = -1 \/ x = 1) l_vp' |] **
                     this |-> structR inc_cls 1$m **
                     this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
                     idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                     idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "var_phase"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c1.(p_vphase)) **
                     int_arrR 1 c1.(p_vphase) l_vp' **
                     neg_p |-> primR Tint 1$m (Vint (-1)) **
                     mv_p  |-> primR Tint 1$m (Vint N) **
                     v_p   |-> primR Tint 1$m (Vint (N + 1)))%I).
                iApply (wp_block_while_brk _ _ _ [] _ Inv_m1 Post_m1 (Z.to_nat N)).
                ** unfold Inv_m1, Post_m1; iIntros "(%v & %l_vp & (%Hv_b & %Hr0 & %Hlvp & %Hfvp) & Hst & Hk & Hkst & Hpp & Hvphase & Hneg & Hmv & Hv)".
                   assert (v = N + 1) by lia; subst v; assert (HN1_ib : int_bound (N + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                   iApply (wp_cmp_locals inc_tu _ Ble "v"%pstring "mv"%pstring v_p mv_p 1 1 (N + 1) N false
                             with "[$Hv $Hmv Hst Hk Hkst Hpp Hvphase Hneg]");
                     [reflexivity | reflexivity | exact HN1_ib | exact HN_ib | solve_cmp |].
                   iIntros (ft Hft) "[Hv Hmv]"; iSplitR; [iPureIntro; exact (conj eq_refl Hft) | iExists l_vp; iFrame; iPureIntro; exact (conj Hlvp Hfvp)].
                ** intros nm1; unfold Inv_m1, Post_m1; iIntros "(%v & %l_vp & (%Hv_b & %HrS & %Hlvp & %Hfvp) & Hst & Hk & Hkst & Hpp & Hvphase & Hneg & Hmv & Hv)".
                   assert (Hv_ib : int_bound v) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                   assert (Hv1_ib : int_bound (v + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                   destruct (lookup_lt_is_Some_2 l_vp (Z.to_nat v)) as [ovp Hovp]; [lia|].
                   iApply (wp_cmp_locals inc_tu _ Ble "v"%pstring "mv"%pstring v_p mv_p 1 1 v N true
                             with "[$Hv $Hmv Hst Hk Hkst Hpp Hvphase Hneg]");
                     [reflexivity | reflexivity | exact Hv_ib | exact HN_ib | solve_cmp |].
                   iIntros (ft Hft) "[Hv Hmv]"; iExists true; iSplitR; [iPureIntro; exact (conj eq_refl Hft)|].
                   iStep sl_wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hpp Hvphase Hv Hneg";
                     [reflexivity | reflexivity | reflexivity | lia | exact Hovp |]; iIntros "Hk Hst Hkst Hpp Hvphase Hv Hneg".
                   iStep (wp_stmt_op_local_const inc_tu _ "v"%pstring Badd _ _ v_p v 1 (v + 1)) with "Hv";
                     [exact cadical_inc_tu_cpp17 | reflexivity | exact Hv_ib | exact int_bound_1 | exact Hv1_ib | reflexivity |]; iIntros "Hv".
                   iApply wp_block_nil; iApply Kloop_brk_normal; iNext; unfold Inv_m1; iExists (v + 1), (<[Z.to_nat v := -1]> l_vp); iFrame.
                   iPureIntro; split; [lia | split; [lia | split; [rewrite length_insert; exact Hlvp | apply Forall_insert_Z; [exact Hfvp | left; reflexivity]]]].
                ** iSplitR "Hm Hu Hl Hts Hp He Hpv Hpl Hpt Hpr Hpe Hptr Hpc Hvals Hvlevel Hvtrail Hvreason Hvelim Htrail Hctrl Hvc Hpu Hac Hal Horig Hprot Hqry Hsc_rc Hkd_r Hmode Hone Hafter_mode".
                   --- unfold Inv_m1; iExists 1, c1.(l_vphase); iFrame; iPureIntro; exact (conj (ltac:(lia)) (conj (ltac:(lia)) (conj Hlvp1_len Hlvp1_fa))).
                   --- unfold Post_m1; iIntros "(%l_vp' & (%Hlvp' & %Hfvp') & Hst & Hk & Hkst & Hpp & Hvphase & Hneg & Hmv & Hv)".
                       iApply wp_block_nil; iApply (Kdel_int_elim v_p _); [exact Logic.I | iFrame "Hv"]; iApply Kseq_elim_normal.
                       set (idt2 := idt_set_vphase_scratch idt1 l_vp' sc_rc).
                       pose proof (active_set_vphase_scratch_preserves_inv F_Added C_pending CB_pending idt1 l_vp' sc_rc Hact1 Hlvp' Hfvp' Hscwf_rc) as Hact2.
                       iApply ("Hafter_mode" $! idt2
                                 with "[%] [$Hst $Hk $Hvc $Hpu $Hac $Hal $Horig $Hprot $Hqry $Hsc_rc $Hkst $Hm $Hu $Hl $Hts $Hp $He $Hpv $Hpl $Hpt $Hpr $Hpp $Hpe $Hptr $Hpc $Hvals $Hvlevel $Hvtrail $Hvreason $Hvphase $Hvelim $Htrail $Hctrl $Hkd_r] Hmode Hone Hneg Hmv").
                       exact (conj Hact2 (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj Hku1 Hlvl1)))))))).
             ++ iIntros (_) "Hmode".
                iApply (sl_wp_if_r_inc _ _ _ _ _ (bool_decide (mode = 2))
                          (mode_p |-> primR Tint 1$m (Vint mode))
                          with "[$Hmode Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hsc_rc Hkst Hcore1 Hkd_r Hone Hneg Hmv Hafter_mode]");
                  [intros ?; apply (wp_cmp_local_const inc_tu _ Beq "mode"%pstring mode_p 1 mode 2);
                     [reflexivity | exact Hmode_ib | exact H2_ib | solve_cmp] |].
                iSplit.
                ** (* `mode == 2`: invert `k->var_phase[1..mv]` *)
                   iIntros (_) "Hmode"; iApply wp_seq.
                   iApply (wp_decl_int_const inc_tu _ "v"%pstring); [exact int_bound_1|]; iIntros (v_p) "Hv".
                   iEval (unfold coreR) in "Hcore1".
                   iDestruct "Hcore1" as "(Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
                   set (Inv_m2 := fun rem : nat =>
                     (Exists (v : Z) (l_vp : list Z),
                        [| 1 <= v <= N + 1 /\ rem = Z.to_nat (N + 1 - v) /\
                           Z.of_nat (length l_vp) = N + 1 /\ List.Forall (fun x => x = -1 \/ x = 1) l_vp |] **
                        this |-> structR inc_cls 1$m **
                        this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
                        idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                        idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "var_phase"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c1.(p_vphase)) **
                        int_arrR 1 c1.(p_vphase) l_vp **
                        one_p |-> primR Tint 1$m (Vint 1) **
                        neg_p |-> primR Tint 1$m (Vint (-1)) **
                        mv_p  |-> primR Tint 1$m (Vint N) **
                        v_p   |-> primR Tint 1$m (Vint v))%I).
                   set (Post_m2 :=
                     (Exists l_vp' : list Z,
                        [| Z.of_nat (length l_vp') = N + 1 /\ List.Forall (fun x => x = -1 \/ x = 1) l_vp' |] **
                        this |-> structR inc_cls 1$m **
                        this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
                        idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                        idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "var_phase"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c1.(p_vphase)) **
                        int_arrR 1 c1.(p_vphase) l_vp' **
                        one_p |-> primR Tint 1$m (Vint 1) **
                        neg_p |-> primR Tint 1$m (Vint (-1)) **
                        mv_p  |-> primR Tint 1$m (Vint N) **
                        v_p   |-> primR Tint 1$m (Vint (N + 1)))%I).
                   iApply (wp_block_while_brk _ _ _ [] _ Inv_m2 Post_m2 (Z.to_nat N)).
                   --- unfold Inv_m2, Post_m2; iIntros "(%v & %l_vp & (%Hv_b & %Hr0 & %Hlvp & %Hfvp) & Hst & Hk & Hkst & Hpp & Hvphase & Hone & Hneg & Hmv & Hv)".
                       assert (v = N + 1) by lia; subst v; assert (HN1_ib : int_bound (N + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                       iApply (wp_cmp_locals inc_tu _ Ble "v"%pstring "mv"%pstring v_p mv_p 1 1 (N + 1) N false
                                 with "[$Hv $Hmv Hst Hk Hkst Hpp Hvphase Hone Hneg]");
                         [reflexivity | reflexivity | exact HN1_ib | exact HN_ib | solve_cmp |].
                       iIntros (ft Hft) "[Hv Hmv]"; iSplitR; [iPureIntro; exact (conj eq_refl Hft) | iExists l_vp; iFrame; iPureIntro; exact (conj Hlvp Hfvp)].
                   --- intros nm2; unfold Inv_m2, Post_m2; iIntros "(%v & %l_vp & (%Hv_b & %HrS & %Hlvp & %Hfvp) & Hst & Hk & Hkst & Hpp & Hvphase & Hone & Hneg & Hmv & Hv)".
                       assert (Hv_ib : int_bound v) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                       assert (Hv1_ib : int_bound (v + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                       destruct (lookup_Forall_bphs l_vp v ltac:(lia) Hfvp) as [ph [Hph_lk [_ [_ [Hph_ib _]]]]].
                       iApply (wp_cmp_locals inc_tu _ Ble "v"%pstring "mv"%pstring v_p mv_p 1 1 v N true
                                 with "[$Hv $Hmv Hst Hk Hkst Hpp Hvphase Hone Hneg]");
                         [reflexivity | reflexivity | exact Hv_ib | exact HN_ib | solve_cmp |].
                       iIntros (ft Hft) "[Hv Hmv]"; iExists true; iSplitR; [iPureIntro; exact (conj eq_refl Hft)|].
                       iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpp Hvphase Hv";
                         [discriminate | reflexivity | reflexivity | lia | exact Hph_lk |]; iIntros (ph_p) "Hk Hst Hkst Hpp Hvphase Hv Hph".
                       iApply (wp_block_if_seq_r inc_tu _ _ _ _ _ _ (bool_decide (ph >= 0))
                                 (ph_p |-> primR Tint 1$m (Vint ph))
                                 with "[$Hph Hst Hk Hkst Hpp Hvphase Hone Hneg Hmv Hv]");
                         [intros ?; apply (wp_cmp_local_const inc_tu _ Bge "ph"%pstring ph_p 1 ph 0);
                            [reflexivity | exact Hph_ib | exact int_bound_0 | solve_cmp] |].
                       iSplit.
                       +++ iIntros (_) "Hph".
                           iStep sl_wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hpp Hvphase Hv Hneg";
                             [reflexivity | reflexivity | reflexivity | lia | exact Hph_lk |]; iIntros "Hk Hst Hkst Hpp Hvphase Hv Hneg".
                           iApply wp_block_nil; iApply Kseq_elim_normal.
                           iStep (wp_stmt_op_local_const inc_tu _ "v"%pstring Badd _ _ v_p v 1 (v + 1)) with "Hv";
                             [exact cadical_inc_tu_cpp17 | reflexivity | exact Hv_ib | exact int_bound_1 | exact Hv1_ib | reflexivity |]; iIntros "Hv".
                           iApply wp_block_nil; iApply (Kdel_int_elim ph_p _); [exact Logic.I | iFrame "Hph"]; iApply Kloop_brk_normal; iNext; unfold Inv_m2.
                           iExists (v + 1), (<[Z.to_nat v := -1]> l_vp); iFrame; iPureIntro; split; [lia | split; [lia | split; [rewrite length_insert; exact Hlvp | apply Forall_insert_Z; [exact Hfvp | left; reflexivity]]]].
                       +++ iIntros (_) "Hph".
                           iStep sl_wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hpp Hvphase Hv Hone";
                             [reflexivity | reflexivity | reflexivity | lia | exact Hph_lk |]; iIntros "Hk Hst Hkst Hpp Hvphase Hv Hone".
                           iApply wp_block_nil; iApply Kseq_elim_normal.
                           iStep (wp_stmt_op_local_const inc_tu _ "v"%pstring Badd _ _ v_p v 1 (v + 1)) with "Hv";
                             [exact cadical_inc_tu_cpp17 | reflexivity | exact Hv_ib | exact int_bound_1 | exact Hv1_ib | reflexivity |]; iIntros "Hv".
                           iApply wp_block_nil; iApply (Kdel_int_elim ph_p _); [exact Logic.I | iFrame "Hph"]; iApply Kloop_brk_normal; iNext; unfold Inv_m2.
                           iExists (v + 1), (<[Z.to_nat v := 1]> l_vp); iFrame; iPureIntro; split; [lia | split; [lia | split; [rewrite length_insert; exact Hlvp | apply Forall_insert_Z; [exact Hfvp | right; reflexivity]]]].
                   --- iSplitR "Hm Hu Hl Hts Hp He Hpv Hpl Hpt Hpr Hpe Hptr Hpc Hvals Hvlevel Hvtrail Hvreason Hvelim Htrail Hctrl Hvc Hpu Hac Hal Horig Hprot Hqry Hsc_rc Hkd_r Hmode Hafter_mode".
                       +++ unfold Inv_m2; iExists 1, c1.(l_vphase); iFrame; iPureIntro; exact (conj (ltac:(lia)) (conj (ltac:(lia)) (conj Hlvp1_len Hlvp1_fa))).
                       +++ unfold Post_m2; iIntros "(%l_vp' & (%Hlvp' & %Hfvp') & Hst & Hk & Hkst & Hpp & Hvphase & Hone & Hneg & Hmv & Hv)".
                           iApply wp_block_nil; iApply (Kdel_int_elim v_p _); [exact Logic.I | iFrame "Hv"]; iApply Kseq_elim_normal.
                           set (idt2 := idt_set_vphase_scratch idt1 l_vp' sc_rc).
                           pose proof (active_set_vphase_scratch_preserves_inv F_Added C_pending CB_pending idt1 l_vp' sc_rc Hact1 Hlvp' Hfvp' Hscwf_rc) as Hact2.
                           iApply ("Hafter_mode" $! idt2
                                     with "[%] [$Hst $Hk $Hvc $Hpu $Hac $Hal $Horig $Hprot $Hqry $Hsc_rc $Hkst $Hm $Hu $Hl $Hts $Hp $He $Hpv $Hpl $Hpt $Hpr $Hpp $Hpe $Hptr $Hpc $Hvals $Hvlevel $Hvtrail $Hvreason $Hvphase $Hvelim $Htrail $Hctrl $Hkd_r] Hmode Hone Hneg Hmv").
                           exact (conj Hact2 (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj Hku1 Hlvl1)))))))).
                ** iIntros (_) "Hmode".
                   iApply (sl_wp_if_seq_r_inc _ _ _ _ _ _ (bool_decide (mode = 3))
                             (mode_p |-> primR Tint 1$m (Vint mode))
                             with "[$Hmode Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hsc_rc Hkst Hcore1 Hkd_r Hone Hneg Hmv Hafter_mode]");
                     [intros ?; apply (wp_cmp_local_const inc_tu _ Beq "mode"%pstring mode_p 1 mode 3);
                        [reflexivity | exact Hmode_ib | exact H3_ib | solve_cmp] |].
                   iSplit.
                   --- (* `mode == 3`: copy `best_phase_buf[1..mv]` into `k->var_phase[1..mv]` *)
                       iIntros (_) "Hmode".
                       iApply (wp_decl_int_const inc_tu _ "v"%pstring); [exact int_bound_1|]; iIntros (v_p) "Hv".
                       iEval (unfold coreR) in "Hcore1".
                       iDestruct "Hcore1" as "(Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
                       iEval (unfold incScratchR) in "Hsc_rc".
                       iDestruct "Hsc_rc" as "(Hrc & Hrng & Hnr & Hplm & Hpwk & Hpdm & Hpbp & Hpgt & Hpg1 & Hpg2 & Hpg3 & Hllm & Hlwk & Hldm & Hlbp & Hlgt & Hlg1 & Hlg2 & Hlg3)".
                       set (Inv_m3 := fun rem : nat =>
                         (Exists (v : Z) (l_vp : list Z),
                            [| 1 <= v <= N + 1 /\ rem = Z.to_nat (N + 1 - v) /\
                               Z.of_nat (length l_vp) = N + 1 /\ List.Forall (fun x => x = -1 \/ x = 1) l_vp |] **
                            this |-> structR inc_cls 1$m **
                            this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
                            this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_bphs)) **
                            int_arrR 1 sc0.(p_bphs) sc0.(l_bphs) **
                            idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                            idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "var_phase"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c1.(p_vphase)) **
                            int_arrR 1 c1.(p_vphase) l_vp **
                            one_p |-> primR Tint 1$m (Vint 1) **
                            neg_p |-> primR Tint 1$m (Vint (-1)) **
                            mv_p  |-> primR Tint 1$m (Vint N) **
                            v_p   |-> primR Tint 1$m (Vint v))%I).
                       set (Post_m3 :=
                         (Exists l_vp' : list Z,
                            [| Z.of_nat (length l_vp') = N + 1 /\ List.Forall (fun x => x = -1 \/ x = 1) l_vp' |] **
                            this |-> structR inc_cls 1$m **
                            this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
                            this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc0.(p_bphs)) **
                            int_arrR 1 sc0.(p_bphs) sc0.(l_bphs) **
                            idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                            idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "var_phase"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr c1.(p_vphase)) **
                            int_arrR 1 c1.(p_vphase) l_vp' **
                            one_p |-> primR Tint 1$m (Vint 1) **
                            neg_p |-> primR Tint 1$m (Vint (-1)) **
                            mv_p  |-> primR Tint 1$m (Vint N) **
                            v_p   |-> primR Tint 1$m (Vint (N + 1)))%I).
                       iApply (wp_block_while_brk _ _ _ [] _ Inv_m3 Post_m3 (Z.to_nat N)).
                       +++ unfold Inv_m3, Post_m3; iIntros "(%v & %l_vp & (%Hv_b & %Hr0 & %Hlvp & %Hfvp) & Hst & Hk & Hpbp & Hlbp & Hkst & Hpp & Hvphase & Hone & Hneg & Hmv & Hv)".
                           assert (v = N + 1) by lia; subst v; assert (HN1_ib : int_bound (N + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                           iApply (wp_cmp_locals inc_tu _ Ble "v"%pstring "mv"%pstring v_p mv_p 1 1 (N + 1) N false
                                     with "[$Hv $Hmv Hst Hk Hpbp Hlbp Hkst Hpp Hvphase Hone Hneg]");
                             [reflexivity | reflexivity | exact HN1_ib | exact HN_ib | solve_cmp |].
                           iIntros (ft Hft) "[Hv Hmv]"; iSplitR; [iPureIntro; exact (conj eq_refl Hft) | iExists l_vp; iFrame; iPureIntro; exact (conj Hlvp Hfvp)].
                       +++ intros nm3; unfold Inv_m3, Post_m3; iIntros "(%v & %l_vp & (%Hv_b & %HrS & %Hlvp & %Hfvp) & Hst & Hk & Hpbp & Hlbp & Hkst & Hpp & Hvphase & Hone & Hneg & Hmv & Hv)".
                           assert (Hv_ib : int_bound v) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                           assert (Hv1_ib : int_bound (v + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                           destruct (lookup_Forall_bphs sc0.(l_bphs) v ltac:(lia) Hbphs_fa) as [bp [Hbp_lk [_ [_ [Hbp_ib _]]]]].
                           destruct (lookup_lt_is_Some_2 l_vp (Z.to_nat v)) as [ovp Hovp]; [lia|].
                           iApply (wp_cmp_locals inc_tu _ Ble "v"%pstring "mv"%pstring v_p mv_p 1 1 v N true
                                     with "[$Hv $Hmv Hst Hk Hpbp Hlbp Hkst Hpp Hvphase Hone Hneg]");
                             [reflexivity | reflexivity | exact Hv_ib | exact HN_ib | solve_cmp |].
                           iIntros (ft Hft) "[Hv Hmv]"; iExists true; iSplitR; [iPureIntro; exact (conj eq_refl Hft)|].
                           iStep (wp_decl_int_arr_inc inc_tu _ "bp"%pstring inc_cls "best_phase_buf"%pstring "v"%pstring false)
                             with "Hpbp Hlbp Hv Hst";
                             [discriminate | reflexivity | reflexivity | lia | exact Hbp_lk |]; iIntros (bp_p) "Hpbp Hlbp Hv Hst Hbp".
                           iApply (wp_block_if_seq_r inc_tu _ _ _ _ _ _ (bool_decide (bp >= 0))
                                     (bp_p |-> primR Tint 1$m (Vint bp))
                                     with "[$Hbp Hst Hk Hpbp Hlbp Hkst Hpp Hvphase Hone Hneg Hmv Hv]");
                             [intros ?; apply (wp_cmp_local_const inc_tu _ Bge "bp"%pstring bp_p 1 bp 0);
                                [reflexivity | exact Hbp_ib | exact int_bound_0 | solve_cmp] |].
                           iSplit.
                           *** iIntros (_) "Hbp".
                               iStep sl_wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hpp Hvphase Hv Hone";
                                 [reflexivity | reflexivity | reflexivity | lia | exact Hovp |]; iIntros "Hk Hst Hkst Hpp Hvphase Hv Hone".
                               iApply wp_block_nil; iApply Kseq_elim_normal.
                               iStep (wp_stmt_op_local_const inc_tu _ "v"%pstring Badd _ _ v_p v 1 (v + 1)) with "Hv";
                                 [exact cadical_inc_tu_cpp17 | reflexivity | exact Hv_ib | exact int_bound_1 | exact Hv1_ib | reflexivity |]; iIntros "Hv".
                               iApply wp_block_nil; iApply (Kdel_int_elim bp_p _); [exact Logic.I | iFrame "Hbp"]; iApply Kloop_brk_normal; iNext; unfold Inv_m3.
                               iExists (v + 1), (<[Z.to_nat v := 1]> l_vp); iFrame; iPureIntro; split; [lia | split; [lia | split; [rewrite length_insert; exact Hlvp | apply Forall_insert_Z; [exact Hfvp | right; reflexivity]]]].
                           *** iIntros (_) "Hbp".
                               iStep sl_wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hpp Hvphase Hv Hneg";
                                 [reflexivity | reflexivity | reflexivity | lia | exact Hovp |]; iIntros "Hk Hst Hkst Hpp Hvphase Hv Hneg".
                               iApply wp_block_nil; iApply Kseq_elim_normal.
                               iStep (wp_stmt_op_local_const inc_tu _ "v"%pstring Badd _ _ v_p v 1 (v + 1)) with "Hv";
                                 [exact cadical_inc_tu_cpp17 | reflexivity | exact Hv_ib | exact int_bound_1 | exact Hv1_ib | reflexivity |]; iIntros "Hv".
                               iApply wp_block_nil; iApply (Kdel_int_elim bp_p _); [exact Logic.I | iFrame "Hbp"]; iApply Kloop_brk_normal; iNext; unfold Inv_m3.
                               iExists (v + 1), (<[Z.to_nat v := -1]> l_vp); iFrame; iPureIntro; split; [lia | split; [lia | split; [rewrite length_insert; exact Hlvp | apply Forall_insert_Z; [exact Hfvp | left; reflexivity]]]].
                       +++ iSplitR "Hm Hu Hl Hts Hp He Hpv Hpl Hpt Hpr Hpe Hptr Hpc Hvals Hvlevel Hvtrail Hvreason Hvelim Htrail Hctrl Hvc Hpu Hac Hal Horig Hprot Hqry Hrc Hrng Hnr Hplm Hpwk Hpdm Hpgt Hpg1 Hpg2 Hpg3 Hllm Hlwk Hldm Hlgt Hlg1 Hlg2 Hlg3 Hkd_r Hmode Hafter_mode".
                           *** unfold Inv_m3; iExists 1, c1.(l_vphase); iFrame; iPureIntro; exact (conj (ltac:(lia)) (conj (ltac:(lia)) (conj Hlvp1_len Hlvp1_fa))).
                           *** unfold Post_m3; iIntros "(%l_vp' & (%Hlvp' & %Hfvp') & Hst & Hk & Hpbp & Hlbp & Hkst & Hpp & Hvphase & Hone & Hneg & Hmv & Hv)".
                               iApply wp_block_nil; iApply (Kdel_int_elim v_p _); [exact Logic.I | iFrame "Hv"]; iApply Kseq_elim_normal.
                               set (idt2 := idt_set_vphase_scratch idt1 l_vp' sc_rc).
                               pose proof (active_set_vphase_scratch_preserves_inv F_Added C_pending CB_pending idt1 l_vp' sc_rc Hact1 Hlvp' Hfvp' Hscwf_rc) as Hact2.
                               iApply ("Hafter_mode" $! idt2
                                         with "[%] [$Hst $Hk $Hvc $Hpu $Hac $Hal $Horig $Hprot $Hqry $Hrc $Hrng $Hnr $Hplm $Hpwk $Hpdm $Hpbp $Hpgt $Hpg1 $Hpg2 $Hpg3 $Hllm $Hlwk $Hldm $Hlbp $Hlgt $Hlg1 $Hlg2 $Hlg3 $Hkst $Hm $Hu $Hl $Hts $Hp $He $Hpv $Hpl $Hpt $Hpr $Hpp $Hpe $Hptr $Hpc $Hvals $Hvlevel $Hvtrail $Hvreason $Hvphase $Hvelim $Htrail $Hctrl $Hkd_r] Hmode Hone Hneg Hmv").
                               exact (conj Hact2 (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj Hku1 Hlvl1)))))))).
                   --- (* `else { warmup_round(); }` *)
                       iIntros (_) "Hmode".
                       iApply (wp_stmt_inc_mcall0_void _ fn_inc_warmup m_inc_warmup [] _ this 1
                                 (incCtrlR this 1 idt_rc.(id_ctrl) ** incOrigR this 1 idt_rc.(id_orig) **
                                  incProtR this 1 idt_rc.(id_prot) ** incQueryR this 1 idt_rc.(id_query) **
                                  incScratchR this 1 idt_rc.(id_scratch) **
                                  kernel_rawR idt_rc.(id_ctrl).(ic_kp) 1 idt_rc.(id_kd))
                                 (Exists idt2 : IncData,
                                    [| idt2.(id_ctrl)  = idt_rc.(id_ctrl) /\
                                       idt2.(id_orig)  = idt_rc.(id_orig) /\
                                       idt2.(id_prot)  = idt_rc.(id_prot) /\
                                       idt2.(id_query) = idt_rc.(id_query) /\
                                       idt2.(id_kd).(kd_heur) = idt_rc.(id_kd).(kd_heur) /\
                                       idt2.(id_kd).(kd_core).(kc_max_var) = N /\
                                       idt2.(id_kd).(kd_core).(kc_unsat) = idt.(id_kd).(kd_core).(kc_unsat) /\
                                       idt2.(id_kd).(kd_core).(kc_level) = 0 |] **
                                    inc_activeR this 1 F_Added C_pending CB_pending idt2)%I
                                 with "[$Hmod $Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hsc_rc Hkst Hcore1 Hkd_r Hmode Hone Hneg Hmv Hafter_mode]");
                         [reflexivity | exact m_inc_warmup_in_tu | reflexivity | eexists; reflexivity | |].
                       +++ intros Qm; iIntros "(Hst & (Hctrl & Horig & Hprot & Hqry & Hsc_rc & Hkraw) & HQm)".
                           iApply (wp_inc_warmup_round this F_Added C_pending CB_pending idt_rc Qm
                                     with "[$Hst $Hctrl $Horig $Hprot $Hqry $Hsc_rc $Hkraw HQm]").
                             iSplitR; [iPureIntro; exact Hact_rc|].
                           iIntros (rp idt2 Hp2) "Hact2 Hrp".
                           destruct Hp2 as (Hc2 & Ho2 & Hp2_p & Hq2 & Hh2 & Hmv2 & Hku2 & Hlvl2 & _).
                           iApply ("HQm" with "[$Hact2] Hrp"); iPureIntro.
                           simpl in *; rewrite Hku1 in Hku2; rewrite Hlvl1 in Hlvl2.
                           exact (conj Hc2 (conj Ho2 (conj Hp2_p (conj Hq2 (conj Hh2 (conj Hmv2 (conj Hku2 Hlvl2))))))).
                       +++ iSplitL "Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hsc_rc Hkst Hcore1 Hkd_r".
                           { unfold incCtrlR, kernel_rawR; simpl; rewrite Hc1_id; iFrame. }
                           iIntros "(%idt2 & %Hp2 & [Hraw2 %Hact2])".
                           iApply wp_block_nil; iApply Kseq_elim_normal.
                           iApply ("Hafter_mode" $! idt2 with "[%] Hraw2 Hmode Hone Hneg Hmv").
                           exact (conj Hact2 Hp2).
        * (* Tail of `rephase_round()`: `int cf = k->conflicts; if (cf < 1000000000) { next_rephase = cf + 2000; }` *)
          iIntros (idt2 (Hact2 & Hc2 & Ho2 & Hp2 & Hq2 & Hh2 & Hmv2 & Hku2 & Hlvl2))
            "Hraw2 Hmode Hone Hneg Hmv".
          set (cf := idt2.(id_kd).(kd_heur).(kh_conflicts)).
          pose proof (hwf_confl_bnd _ _ (kinv_heur _ _ (iai_kernel _ _ _ _ Hact2))) as Hcf2_bnd; fold cf in Hcf2_bnd.
          pose proof (iai_scratch _ _ _ _ Hact2) as Hscwf2; rewrite Hmv2 in Hscwf2.
          assert (Hcf_ib : int_bound cf) by (unfold int_bound; lia).
          assert (H1b_ib : int_bound 1000000000) by (unfold int_bound; lia).
          assert (H2k_ib : int_bound 2000) by (unfold int_bound; lia).
          iEval (unfold inc_rawR, incCtrlR, kernel_rawR, heurR) in "Hraw2".
          iDestruct "Hraw2" as "(Hst & (Hk & Hctrl_r) & Horig & Hprot & Hqry & Hsc2 & (Hkst & Hcore2 & (Hcf_f & Hheur_r) & Hkd_r))".
          iStep wp_decl_k_field_int with "Hk Hst Hkst Hcf_f"; [reflexivity|].
          iIntros (cf_p) "Hk Hst Hkst Hcf_f Hcf".
          iEval (unfold incScratchR) in "Hsc2".
          iDestruct "Hsc2" as "(Hrc2 & Hrng2 & Hnr2 & Hsc2_r)".
          iApply (wp_block_if_then_r inc_tu _ _ _ [] _ (bool_decide (cf < 1000000000))
                    (cf_p |-> primR Tint 1$m (Vint cf))
                    with "[$Hcf Hst Hk Hctrl_r Horig Hprot Hqry Hrc2 Hrng2 Hnr2 Hsc2_r Hkst Hcore2 Hcf_f Hheur_r Hkd_r Hclvl Hq Hqm Hmode Hone Hneg Hmv HQ]");
            [intros ?; apply (wp_cmp_local_const inc_tu _ Blt "cf"%pstring cf_p 1 cf 1000000000);
               [reflexivity | exact Hcf_ib | exact H1b_ib | solve_cmp] |].
          iSplit.
          -- iIntros (Hcf_lt) "Hcf"; apply bool_decide_eq_true in Hcf_lt.
             assert (Hcf2k_ib : int_bound (cf + 2000)) by (unfold int_bound; lia).
             iStep (wp_stmt_set_field_var_const inc_tu _ inc_cls "next_rephase"%pstring "cf"%pstring Badd)
               with "Hnr2 Hst Hcf";
               [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity |
                exact Hcf_ib | exact H2k_ib | exact Hcf2k_ib | reflexivity |].
             iIntros "Hnr2 Hst Hcf"; iApply wp_block_nil; iApply Kseq_elim_normal; iApply wp_block_nil.
             iApply (Kdel_int_elim cf_p _); [exact Logic.I | iFrame "Hcf"].
             iApply (Kdel_int_elim mv_p _); [exact Logic.I | iFrame "Hmv"].
             iApply (Kdel_int_elim neg_p _); [exact Logic.I | iFrame "Hneg"].
             iApply (Kdel_int_elim one_p _); [exact Logic.I | iFrame "Hone"].
             iApply (Kdel_int_elim mode_p _); [exact Logic.I | iFrame "Hmode"].
             iApply (Kdel_int_elim qm_p _); [exact Logic.I | iFrame "Hqm"].
             iApply (Kdel_int_elim q_p _); [exact Logic.I | iFrame "Hq"].
             iApply (Kdel_int_elim clvl_p _); [exact Logic.I | iFrame "Hclvl"].
             iApply Kmeth_void_normal.
             set (sc_fin := scratch_set_rephase idt2.(id_scratch) idt2.(id_scratch).(is_rephase_count) (cf + 2000) idt2.(id_scratch).(l_bphs)).
             set (idt_fin := idt_set_vphase_scratch idt2 idt2.(id_kd).(kd_core).(l_vphase) sc_fin).
             assert (Hc2_id : core_set_vphase idt2.(id_kd).(kd_core) idt2.(id_kd).(kd_core).(l_vphase) = idt2.(id_kd).(kd_core))
               by (destruct idt2.(id_kd).(kd_core); reflexivity).
             pose proof (kinv_core _ _ (iai_kernel _ _ _ _ Hact2)) as Hcwf2.
             pose proof (scratch_set_rephase_wf N idt2.(id_scratch) _ (cf + 2000) _
                           Hscwf2 (iswf_reph_bnd _ _ Hscwf2) ltac:(lia)
                           (iswf_len_bphs _ _ Hscwf2) (iswf_ib_bphs _ _ Hscwf2)) as Hscwf_fin.
             rewrite -Hmv2 in Hscwf_fin.
             pose proof (active_set_vphase_scratch_preserves_inv F_Added C_pending CB_pending idt2
                           idt2.(id_kd).(kd_core).(l_vphase) sc_fin
                           Hact2 (cwf_len_vphase _ _ Hcwf2) (cwf_ib_vphase _ _ Hcwf2) Hscwf_fin) as Hact_fin.
             iAssert (inc_activeR this 1 F_Added C_pending CB_pending idt_fin)
               with "[Hst Hk Hctrl_r Horig Hprot Hqry Hrc2 Hrng2 Hnr2 Hsc2_r Hkst Hcore2 Hcf_f Hheur_r Hkd_r]"
               as "Hact_out".
             { unfold inc_activeR, inc_rawR, incCtrlR, incScratchR, kernel_rawR, heurR; simpl; rewrite Hc2_id; iFrame; iPureIntro; exact Hact_fin. }
             iSplitL "Hact_out"; [iExact "Hact_out"|].
             iIntros (rp) "Hact_out Hrp".
             iApply ("HQ" $! rp idt_fin with "[%] Hact_out Hrp").
             simpl; rewrite Hc2 Ho2 Hp2 Hq2 Hh2 Hmv2; unfold N; rewrite Hmv1 Hku2 Hlvl2.
             exact (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                     (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl eq_refl))))))))).
          -- iIntros (_) "Hcf"; iApply wp_block_nil.
             iApply (Kdel_int_elim cf_p _); [exact Logic.I | iFrame "Hcf"].
             iApply (Kdel_int_elim mv_p _); [exact Logic.I | iFrame "Hmv"].
             iApply (Kdel_int_elim neg_p _); [exact Logic.I | iFrame "Hneg"].
             iApply (Kdel_int_elim one_p _); [exact Logic.I | iFrame "Hone"].
             iApply (Kdel_int_elim mode_p _); [exact Logic.I | iFrame "Hmode"].
             iApply (Kdel_int_elim qm_p _); [exact Logic.I | iFrame "Hqm"].
             iApply (Kdel_int_elim q_p _); [exact Logic.I | iFrame "Hq"].
             iApply (Kdel_int_elim clvl_p _); [exact Logic.I | iFrame "Hclvl"].
             iApply Kmeth_void_normal.
             iAssert (inc_activeR this 1 F_Added C_pending CB_pending idt2)
               with "[Hst Hk Hctrl_r Horig Hprot Hqry Hrc2 Hrng2 Hnr2 Hsc2_r Hkst Hcore2 Hcf_f Hheur_r Hkd_r]"
               as "Hact_out".
             { unfold inc_activeR, inc_rawR, incCtrlR, incScratchR, kernel_rawR, heurR; iFrame; iPureIntro; exact Hact2. }
             iSplitL "Hact_out"; [iExact "Hact_out"|].
             iIntros (rp) "Hact_out Hrp".
             iApply ("HQ" $! rp idt2 with "[%] Hact_out Hrp").
             rewrite Hc2 Ho2 Hp2 Hq2 Hh2 Hmv2; unfold N; rewrite Hmv1 Hku2 Hlvl2; simpl.
             exact (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                     (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl eq_refl))))))))).
  Qed.

(* ========================================================================== *)
(** ** 6. `flippable_lit(int)` & `flip_lit(int)` (Layer 2 `inc_idleR`         *)
(**       & Layer 1 `inc_solverR` Specifications)                             *)
(* ========================================================================== *)

  (** 6.1 `IncrementalKernel::flippable_lit(int lit)` on `inc_idleR`: *)
  Theorem wp_inc_flippable_lit
      (this lit_p : ptr) (ql : Qp)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (lit : Z) (Q : ptr -> epred) :
    -2147483647 <= lit <= 2147483647 ->
    inc_idleR this 1 F_Added C_pending CB_pending idt **
    lit_p |-> primR Tint ql$m (Vint lit) **
    (Forall (rp : ptr) (res : bool) (idt' : IncData),
       let N := idt.(id_kd).(kd_core).(kc_max_var) in
       let v := SatModel.lit_var lit in
       let M_old := model_of_ext N idt.(id_kd).(kd_ext) in
       [| idt'.(id_ctrl)  = idt.(id_ctrl) /\
          idt'.(id_orig)  = idt.(id_orig) /\
          idt'.(id_prot)  = idt.(id_prot) /\
          idt'.(id_query) = idt.(id_query) /\
          idt'.(id_kd)    = idt.(id_kd) /\
          (res = true ->
             lit <> 0 /\
             1 <= v <= N /\
             idt.(id_ctrl).(ic_perm_unsat) = false /\
             idt.(id_kd).(kd_core).(kc_unsat) = false /\
             elim_of_core idt.(id_kd).(kd_core) v = false /\
             assign_of_core idt.(id_kd).(kd_core) v = 0 /\
             List.Forall (fun wc => SatModel.lit_var (fst wc) <> v /\
                                    List.Forall (fun l => SatModel.lit_var l <> v) (snd wc))
                         (stk_of_ext idt.(id_kd).(kd_ext)) /\
             inc_solve_post_state F_Added
               (assump_list_of idt.(id_query))
               (opt_constraint_of idt.(id_query))
               10 (AdvancedInprocModel.flip_var M_old v)
               (failed_fn_of N idt.(id_query))
               idt.(id_query).(iq_failed_con)) |] -*
       inc_idleR this 1 F_Added C_pending CB_pending idt' -*
       lit_p |-> primR Tint ql$m (Vint lit) -*
       rp |-> primR Tbool 1$m (Vbool res) -*
       Q rp)
    |-- wp_method inc_tu m_inc_flippable_lit [this; lit_p] Q.
  Proof.
    intros Hlit_abs.
    assert (Hlit_ib : int_bound lit) by (unfold int_bound; lia).
    unfold m_inc_flippable_lit.
    apply wp_method_block1 with (ak1 := AKInt lit); [reflexivity|].
    iIntros "(#Hmod & ([Hraw %Hinv] & Hlit & HQ))".
    set (c  := idt.(id_kd).(kd_core)).
    set (e  := idt.(id_kd).(kd_ext)).
    set (sc := idt.(id_scratch)).
    set (N  := c.(kc_max_var)).
    pose proof (iii_kernel _ _ _ _ Hinv) as Hkinv.
    pose proof (kinv_core _ _ Hkinv) as Hcwf; fold c in Hcwf.
    pose proof (kinv_db _ _ Hkinv)   as Hdbwf; fold c N in Hdbwf.
    pose proof (kinv_ext _ _ Hkinv)  as Hewf; fold c N e in Hewf.
    pose proof (iii_orig _ _ _ _ Hinv)    as Horig; fold c N in Horig.
    pose proof (iii_query _ _ _ _ Hinv)   as Hqry; fold c N in Hqry.
    pose proof (iii_scratch _ _ _ _ Hinv) as Hscwf; fold c N sc in Hscwf.
    pose proof (cwf_vars_bnd _ _ Hcwf) as HN; fold N in HN.
    pose proof (ewf_cnt_bnd _ _ Hewf)   as Hne_bnd.
    pose proof (ewf_ecap_bnd _ _ Hewf)  as Hecap_bnd.
    pose proof (ewf_lcnt_bnd _ _ Hewf)  as Hnel_bnd.
    pose proof (ewf_lcap_bnd _ _ Hewf) as Helcap_bnd.
    pose proof (ewf_len_mvals _ _ Hewf) as Hlmvals_len.
    pose proof (ewf_len_ewits _ _ Hewf) as Hlewits_len.
    pose proof (ewf_len_eoffs _ _ Hewf) as Hleoffs_len.
    pose proof (ewf_len_eszs _ _ Hewf)  as Hleszs_len.
    pose proof (ewf_len_elits _ _ Hewf) as Hlelits_len.
    pose proof (iswf_len_bphs _ _ Hscwf) as Hbphs_len.
    pose proof (iswf_ib_bphs _ _ Hscwf)  as Hbphs_fa.
    assert (HN_ib  : int_bound N) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    assert (Hne_ib : int_bound e.(ke_num_ext)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
    (* 1. `if (lit == 0) return false;` *)
    iApply (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (lit = 0))
              (lit_p |-> primR Tint ql$m (Vint lit))
              with "[$Hlit Hraw HQ]");
      [intros ?; apply (wp_cmp_local_const inc_tu _ Beq "lit"%pstring lit_p ql lit 0);
         [reflexivity | exact Hlit_ib | exact int_bound_0 | solve_cmp] |].
    iSplit.
    - iIntros (_) "Hlit".
      iApply (wp_block_return_bool_r inc_tu _ _ _ _ false emp);
        [reflexivity | reflexivity | intros ?; apply wp_op_bool_ft | iSplitR; [done|]].
      iIntros (rp) "_ Hrp"; iApply Kseq_elim_ret_val; iApply Kmeth_val_ret.
      iApply ("HQ" $! rp false idt with "[%] [$Hraw] Hlit Hrp");
        [refine (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (fun Hbad => _)))))); discriminate | iPureIntro; exact Hinv].
    - iIntros (Hlnz_b) "Hlit"; apply bool_decide_eq_false in Hlnz_b.
      iEval (unfold inc_rawR, incCtrlR) in "Hraw".
      iDestruct "Hraw" as "(Hst & (Hk & Hvc & Hpu & Hac & Hal) & Horig & Hprot & Hqry & Hsc & Hkraw)".
      (* 2. `if (perm_unsat) return false;` *)
      iApply (wp_block_if_then_r inc_tu _ _ _ _ _ idt.(id_ctrl).(ic_perm_unsat)
                (this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_ctrl).(ic_perm_unsat)) **
                 this |-> structR inc_cls 1$m)
                with "[$Hpu $Hst Hk Hvc Hac Hal Horig Hprot Hqry Hsc Hkraw Hlit HQ]");
        [intros ?; apply (wp_op_field_bool_only inc_tu _ inc_cls "perm_unsat"%pstring false); reflexivity |].
      iSplit.
      + iIntros (_) "[Hpu Hst]".
        iApply (wp_block_return_bool_r inc_tu _ _ _ _ false emp);
          [reflexivity | reflexivity | intros ?; apply wp_op_bool_ft | iSplitR; [done|]].
        iIntros (rp) "_ Hrp"; iApply Kseq_elim_ret_val; iApply Kmeth_val_ret.
        iApply ("HQ" $! rp false idt with "[%] [$Hst $Hk $Hvc $Hpu $Hac $Hal $Horig $Hprot $Hqry $Hsc $Hkraw] Hlit Hrp");
          [refine (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (fun Hbad => _)))))); discriminate | iPureIntro; exact Hinv].
      + iIntros (Hpu_f) "[Hpu Hst]".
        (* 3. `bool ku0 = k->unsat; if (ku0) return false;` *)
        iEval (unfold kernel_rawR, coreR) in "Hkraw".
        iDestruct "Hkraw" as "(Hkst & (Hm & Hku & Hcore_r) & Hheur & Hdb & Hwatch & Hocc & Hext)".
        iStep wp_decl_k_field_bool with "Hk Hst Hkst Hku"; [reflexivity|].
        iIntros (ku0_p) "Hk Hst Hkst Hku Hku0".
        iApply (wp_block_if_then_r inc_tu _ _ _ _ _ c.(kc_unsat)
                  (ku0_p |-> primR Tbool 1$m (Vbool c.(kc_unsat)))
                  with "[$Hku0 Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hsc Hkst Hm Hku Hcore_r Hheur Hdb Hwatch Hocc Hext Hlit HQ]");
          [intros ?; apply wp_op_local_bool_only; reflexivity |].
        iSplit.
        * iIntros (_) "Hku0".
          iApply (wp_block_return_bool_r inc_tu _ _ _ _ false emp);
            [reflexivity | reflexivity | intros ?; apply wp_op_bool_ft | iSplitR; [done|]].
          iIntros (rp) "_ Hrp"; iApply Kseq_elim_ret_val.
          iApply (Kdel_bool_elim ku0_p _); [exact Logic.I | iFrame "Hku0"]; iApply Kmeth_val_ret.
          iApply ("HQ" $! rp false idt with "[%] [$Hst $Hk $Hvc $Hpu $Hac $Hal $Horig $Hprot $Hqry $Hsc $Hkst $Hm $Hku $Hcore_r $Hheur $Hdb $Hwatch $Hocc $Hext] Hlit Hrp");
            [refine (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (fun Hbad => _)))))); discriminate | iPureIntro; exact Hinv].
        * iIntros (Hku_f) "Hku0".
          (* 4. `int v = k->abs_lit(lit); int mv = k->max_var; if (v > mv) return false;` *)
          iStep wp_decl_k_abs_lit with "Hmod Hk Hst Hkst Hlit";
            [discriminate | reflexivity | reflexivity | exact Hlit_abs |].
          iIntros (v_p) "Hk Hst Hkst Hlit Hv".
          iStep wp_decl_k_field_int with "Hk Hst Hkst Hm"; [reflexivity|].
          iIntros (mv_p) "Hk Hst Hkst Hm Hmv".
          assert (Hv_ib : int_bound (Z.abs lit)) by (unfold int_bound; lia).
          iApply (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (Z.abs lit > N))
                    (v_p |-> primR Tint 1$m (Vint (Z.abs lit)) ** mv_p |-> primR Tint 1$m (Vint N))
                    with "[$Hv $Hmv Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hsc Hkst Hm Hku Hcore_r Hheur Hdb Hwatch Hocc Hext Hlit Hku0 HQ]");
            [intros ?; apply (wp_cmp_locals inc_tu _ Bgt "v"%pstring "mv"%pstring v_p mv_p 1 1 (Z.abs lit) N);
               [reflexivity | reflexivity | exact Hv_ib | exact HN_ib | solve_cmp] |].
          iSplit.
          -- iIntros (_) "[Hv Hmv]".
             iApply (wp_block_return_bool_r inc_tu _ _ _ _ false emp);
               [reflexivity | reflexivity | intros ?; apply wp_op_bool_ft | iSplitR; [done|]].
             iIntros (rp) "_ Hrp"; iApply Kseq_elim_ret_val.
             iApply (Kdel_int_elim mv_p _); [exact Logic.I | iFrame "Hmv"].
             iApply (Kdel_int_elim v_p _); [exact Logic.I | iFrame "Hv"].
             iApply (Kdel_bool_elim ku0_p _); [exact Logic.I | iFrame "Hku0"]; iApply Kmeth_val_ret.
             iApply ("HQ" $! rp false idt with "[%] [$Hst $Hk $Hvc $Hpu $Hac $Hal $Horig $Hprot $Hqry $Hsc $Hkst $Hm $Hku $Hcore_r $Hheur $Hdb $Hwatch $Hocc $Hext] Hlit Hrp");
               [refine (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (fun Hbad => _)))))); discriminate | iPureIntro; exact Hinv].
          -- iIntros (Hv_le_b) "[Hv Hmv]"; apply bool_decide_eq_false in Hv_le_b.
             set (v := Z.abs lit) in *.
             assert (Hv_bnd : 1 <= v <= N) by (unfold v; lia).
             assert (Hv_vlit : CdclModel.valid_lit_n N v) by (unfold CdclModel.valid_lit_n; lia).
             (* 5. `int el_v = k->var_elim_buf[v]; if (el_v != 0) return false;` *)
             pose proof (cwf_len_velim _ _ Hcwf) as Hlve_len; fold N in Hlve_len.
             destruct (lookup_Forall_01 c.(l_velim) v 0 ltac:(lia) (cwf_ib_velim _ _ Hcwf))
               as [el_v [Helv_lk [Helv_eq [_ Helv_ib]]]].
             iDestruct "Hcore_r" as "(Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
             iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpe Hvelim Hv";
               [discriminate | reflexivity | reflexivity | lia | exact Helv_lk |].
             iIntros (elv_p) "Hk Hst Hkst Hpe Hvelim Hv Helv".
             iAssert (coreR idt.(id_ctrl).(ic_kp) 1 c)
               with "[Hm Hku Hl Hts Hp He Hpv Hpl Hpt Hpr Hpp Hpe Hptr Hpc Hvals Hvlevel Hvtrail Hvreason Hvphase Hvelim Htrail Hctrl]"
               as "Hcore"; [unfold coreR; iFrame|].
             iApply (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (el_v <> 0))
                       (elv_p |-> primR Tint 1$m (Vint el_v))
                       with "[$Helv Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hsc Hkst Hcore Hheur Hdb Hwatch Hocc Hext Hlit Hku0 Hv Hmv HQ]");
               [intros ?; apply (wp_cmp_local_const inc_tu _ Bneq "el_v"%pstring elv_p 1 el_v 0);
                  [reflexivity | exact Helv_ib | exact int_bound_0 | solve_cmp] |].
             iSplit.
             ++ iIntros (_) "Helv".
                iApply (wp_block_return_bool_r inc_tu _ _ _ _ false emp);
                  [reflexivity | reflexivity | intros ?; apply wp_op_bool_ft | iSplitR; [done|]].
                iIntros (rp) "_ Hrp"; iApply Kseq_elim_ret_val.
                iApply (Kdel_int_elim elv_p _); [exact Logic.I | iFrame "Helv"].
                iApply (Kdel_int_elim mv_p _); [exact Logic.I | iFrame "Hmv"].
                iApply (Kdel_int_elim v_p _); [exact Logic.I | iFrame "Hv"].
                iApply (Kdel_bool_elim ku0_p _); [exact Logic.I | iFrame "Hku0"]; iApply Kmeth_val_ret.
                iApply ("HQ" $! rp false idt with "[%] [$Hst $Hk $Hvc $Hpu $Hac $Hal $Horig $Hprot $Hqry $Hsc $Hkst $Hcore $Hheur $Hdb $Hwatch $Hocc $Hext] Hlit Hrp");
                  [refine (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (fun Hbad => _)))))); discriminate | iPureIntro; exact Hinv].
             ++ iIntros (Helv0_b) "Helv"; apply bool_decide_eq_false in Helv0_b.
                assert (Hel0 : elim_of_core c v = false).
                { unfold elim_of_core; fold N; replace ((1 <=? v) && (v <=? N)) with true by lia.
                  rewrite -Helv_eq; replace el_v with 0 by lia; reflexivity. }
                (* 6. `int val_v = k->val(v); if (val_v != 0) return false;` *)
                destruct (cwf_vals_sym _ _ Hcwf v Hv_vlit) as [Hvalv_tri _].
                assert (Hvalv_ib : int_bound (assign_of_core c v)) by (unfold int_bound; lia).
                iStep sl_wp_decl_k_val with "Hmod Hk Hst Hkst Hcore Hv";
                  [discriminate | reflexivity | reflexivity | exact Hcwf | exact Hv_vlit |].
                iIntros (valv_p) "Hk Hst Hkst Hcore Hv Hvalv".
                iApply (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (assign_of_core c v <> 0))
                          (valv_p |-> primR Tint 1$m (Vint (assign_of_core c v)))
                          with "[$Hvalv Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hsc Hkst Hcore Hheur Hdb Hwatch Hocc Hext Hlit Hku0 Hv Hmv Helv HQ]");
                  [intros ?; apply (wp_cmp_local_const inc_tu _ Bneq "val_v"%pstring valv_p 1 _ 0);
                     [reflexivity | exact Hvalv_ib | exact int_bound_0 | solve_cmp] |].
                iSplit.
                ** iIntros (_) "Hvalv".
                   iApply (wp_block_return_bool_r inc_tu _ _ _ _ false emp);
                     [reflexivity | reflexivity | intros ?; apply wp_op_bool_ft | iSplitR; [done|]].
                   iIntros (rp) "_ Hrp"; iApply Kseq_elim_ret_val.
                   iApply (Kdel_int_elim valv_p _); [exact Logic.I | iFrame "Hvalv"].
                   iApply (Kdel_int_elim elv_p _); [exact Logic.I | iFrame "Helv"].
                   iApply (Kdel_int_elim mv_p _); [exact Logic.I | iFrame "Hmv"].
                   iApply (Kdel_int_elim v_p _); [exact Logic.I | iFrame "Hv"].
                   iApply (Kdel_bool_elim ku0_p _); [exact Logic.I | iFrame "Hku0"]; iApply Kmeth_val_ret.
                   iApply ("HQ" $! rp false idt with "[%] [$Hst $Hk $Hvc $Hpu $Hac $Hal $Horig $Hprot $Hqry $Hsc $Hkst $Hcore $Hheur $Hdb $Hwatch $Hocc $Hext] Hlit Hrp");
                     [refine (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (fun Hbad => _)))))); discriminate | iPureIntro; exact Hinv].
                ** iIntros (Hvalv0_b) "Hvalv"; apply bool_decide_eq_false in Hvalv0_b.
                   assert (Ha0 : assign_of_core c v = 0) by lia.
                   (* 7. Witness-stack scan: `int ne = k->num_ext; int ei = 0; while (ei < ne) { ... }` *)
                   iEval (unfold extR) in "Hext".
                   iDestruct "Hext" as "(Hne_f & Hecap_f & Hnel_f & Helcap_f & Hpmvals & Hpewits & Hpeoffs & Hpeszs & Hpelits & Hlmvals & Hlewits & Hleoffs & Hleszs & Hlelits)".
                   iStep wp_decl_k_field_int with "Hk Hst Hkst Hne_f"; [reflexivity|].
                   iIntros (ne_p) "Hk Hst Hkst Hne_f Hne".
                   iApply (wp_decl_int_const inc_tu _ "ei"%pstring); [exact int_bound_0|].
                   iIntros (ei_p) "Hei".
                   set (Frame_ei :=
                     (this ,, _field (Field inc_cls (field_name.Id "var_cap"%pstring)) |-> primR Tint 1$m (Vint idt.(id_ctrl).(ic_var_cap)) **
                      this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_ctrl).(ic_perm_unsat)) **
                      this ,, _field (Field inc_cls (field_name.Id "assump_conflict"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_ctrl).(ic_assump_conflict)) **
                      this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint idt.(id_ctrl).(ic_assump_level)) **
                      incOrigR this 1 idt.(id_orig) **
                      incProtR this 1 idt.(id_prot) **
                      incQueryR this 1 idt.(id_query) **
                      incScratchR this 1 sc **
                      coreR idt.(id_ctrl).(ic_kp) 1 c **
                      heurR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd).(kd_heur) **
                      dbR   idt.(id_ctrl).(ic_kp) 1 idt.(id_kd).(kd_db) **
                      watchR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd).(kd_watch) **
                      occR  idt.(id_ctrl).(ic_kp) 1 idt.(id_kd).(kd_occ) **
                      idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "num_ext"%pstring)) |-> primR Tint 1$m (Vint e.(ke_num_ext)) **
                      idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "ext_cap"%pstring)) |-> primR Tint 1$m (Vint e.(ke_ext_cap)) **
                      idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "num_ext_lits"%pstring)) |-> primR Tint 1$m (Vint e.(ke_num_ext_lits)) **
                      idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "ext_lits_cap"%pstring)) |-> primR Tint 1$m (Vint e.(ke_ext_lits_cap)) **
                      idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "model_vals_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr e.(p_mvals)) **
                      int_arrR 1 e.(p_mvals) e.(l_mvals) **
                      lit_p  |-> primR Tint ql$m (Vint lit) **
                      ku0_p  |-> primR Tbool 1$m (Vbool c.(kc_unsat)) **
                      mv_p   |-> primR Tint 1$m (Vint N) **
                      elv_p  |-> primR Tint 1$m (Vint el_v) **
                      valv_p |-> primR Tint 1$m (Vint (assign_of_core c v)))%I).
                   iAssert Frame_ei
                     with "[Hvc Hpu Hac Hal Horig Hprot Hqry Hsc Hcore Hheur Hdb Hwatch Hocc Hne_f Hecap_f Hnel_f Helcap_f Hpmvals Hlmvals Hlit Hku0 Hmv Helv Hvalv]"
                     as "Hfei"; [unfold Frame_ei; iFrame|].
                   set (Inv_ei := fun rem : nat =>
                     (Exists ei : Z,
                        [| 0 <= ei <= e.(ke_num_ext) /\
                           rem = Z.to_nat (e.(ke_num_ext) - ei) /\
                           forall k0 : Z, 0 <= k0 < ei ->
                             SatModel.lit_var (fst (ext_entry_at e k0)) <> v /\
                             List.Forall (fun l => SatModel.lit_var l <> v) (snd (ext_entry_at e k0)) |] **
                        denoteModule inc_tu **
                        this |-> structR inc_cls 1$m **
                        this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
                        idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                        idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "ext_wits"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr e.(p_ewits)) **
                        idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "ext_offsets"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr e.(p_eoffs)) **
                        idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "ext_sizes"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr e.(p_eszs)) **
                        idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "ext_lits"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr e.(p_elits)) **
                        int_arrR 1 e.(p_ewits) e.(l_ewits) **
                        int_arrR 1 e.(p_eoffs) e.(l_eoffs) **
                        int_arrR 1 e.(p_eszs) e.(l_eszs) **
                        int_arrR 1 e.(p_elits) e.(l_elits) **
                        Frame_ei **
                        v_p  |-> primR Tint 1$m (Vint v) **
                        ne_p |-> primR Tint 1$m (Vint e.(ke_num_ext)) **
                        ei_p |-> primR Tint 1$m (Vint ei) **
                        (Forall (rp : ptr) (res : bool) (idt' : IncData),
                           let M_old := model_of_ext N e in
                           [| idt'.(id_ctrl)  = idt.(id_ctrl) /\
                              idt'.(id_orig)  = idt.(id_orig) /\
                              idt'.(id_prot)  = idt.(id_prot) /\
                              idt'.(id_query) = idt.(id_query) /\
                              idt'.(id_kd)    = idt.(id_kd) /\
                              (res = true ->
                                 lit <> 0 /\ 1 <= v <= N /\
                                 idt.(id_ctrl).(ic_perm_unsat) = false /\
                                 c.(kc_unsat) = false /\
                                 elim_of_core c v = false /\
                                 assign_of_core c v = 0 /\
                                 List.Forall (fun wc => SatModel.lit_var (fst wc) <> v /\
                                                        List.Forall (fun l => SatModel.lit_var l <> v) (snd wc))
                                             (stk_of_ext e) /\
                                 inc_solve_post_state F_Added (assump_list_of idt.(id_query))
                                   (opt_constraint_of idt.(id_query)) 10 (AdvancedInprocModel.flip_var M_old v)
                                   (failed_fn_of N idt.(id_query)) idt.(id_query).(iq_failed_con)) |] -*
                           inc_idleR this 1 F_Added C_pending CB_pending idt' -*
                           lit_p |-> primR Tint ql$m (Vint lit) -*
                           rp |-> primR Tbool 1$m (Vbool res) -* Q rp))%I).
                   iAssert (Inv_ei (Z.to_nat e.(ke_num_ext)))
                     with "[Hst Hk Hkst Hpewits Hpeoffs Hpeszs Hpelits Hlewits Hleoffs Hleszs Hlelits Hfei Hv Hne Hei HQ]"
                     as "Hinv_ei".
                   { unfold Inv_ei; iExists 0; iFrame "Hmod Hst Hk Hkst Hpewits Hpeoffs Hpeszs Hpelits Hlewits Hleoffs Hleszs Hlelits Hfei Hv Hne Hei HQ".
                     iPureIntro; split; [lia | split; [lia | intros k0 Hbad; lia]]. }
                   iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_ei (Z.to_nat e.(ke_num_ext)) with "Hinv_ei"); last first.
                   --- (* Step S nei of `while (ei < ne)`: *)
                       intros nei; unfold Inv_ei.
                       iIntros "(%ei & (%Hei_b & %Hrem_ei & %Hei_pref) & #Hmod & Hst & Hk & Hkst & Hpewits & Hpeoffs & Hpeszs & Hpelits & Hlewits & Hleoffs & Hleszs & Hlelits & Hfei & Hv & Hne & Hei & HQ)".
                       assert (Hei_lt : ei < e.(ke_num_ext)) by lia.
                       assert (Hei_ib : int_bound ei) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                       assert (Hei1_ib : int_bound (ei + 1)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                       iApply (wp_cmp_locals inc_tu _ Blt "ei"%pstring "ne"%pstring ei_p ne_p 1 1 ei e.(ke_num_ext) true
                                 with "[$Hei $Hne Hst Hk Hkst Hpewits Hpeoffs Hpeszs Hpelits Hlewits Hleoffs Hleszs Hlelits Hfei Hv HQ]");
                         [reflexivity | reflexivity | exact Hei_ib | exact Hne_ib | solve_cmp |].
                       iIntros (ft_ei Hft_ei) "[Hei Hne]"; iExists true; iSplitR; [iPureIntro; exact (conj eq_refl Hft_ei)|].
                       destruct (ewf_entries _ _ Hewf ei (conj (proj1 Hei_b) Hei_lt))
                         as [Hvwit [Heoff_ge [Hesz_b [Heoff_sz Helits_v]]]].
                       set (wit := z_nth e.(l_ewits) ei 1) in *.
                       set (eoff := z_nth e.(l_eoffs) ei 0) in *.
                       set (esz := z_nth e.(l_eszs) ei 0) in *.
                       destruct (lookup_Forall_int_bound e.(l_ewits) ei 1 ltac:(lia) (ewf_ib_ewits _ _ Hewf))
                         as [wit_z [Hwit_lk [Hwit_eq Hwit_ib]]]; fold wit in Hwit_eq; subst wit_z.
                       assert (Hwit_abs : -2147483647 <= wit <= 2147483647) by (unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia).
                       assert (Hwv_ib : int_bound (Z.abs wit)) by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
                       (* `int wit = k->ext_wits[ei]; int wv = k->abs_lit(wit); if (wv == v) return false;` *)
                       iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpewits Hlewits Hei";
                         [discriminate | reflexivity | reflexivity | lia | exact Hwit_lk |].
                       iIntros (wit_p) "Hk Hst Hkst Hpewits Hlewits Hei Hwit".
                       iStep wp_decl_k_abs_lit with "Hmod Hk Hst Hkst Hwit";
                         [discriminate | reflexivity | reflexivity | exact Hwit_abs |].
                       iIntros (wv_p) "Hk Hst Hkst Hwit Hwv".
                       iApply (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (Z.abs wit = v))
                                 (wv_p |-> primR Tint 1$m (Vint (Z.abs wit)) ** v_p |-> primR Tint 1$m (Vint v))
                                 with "[$Hwv $Hv Hst Hk Hkst Hpewits Hpeoffs Hpeszs Hpelits Hlewits Hleoffs Hleszs Hlelits Hfei Hne Hei Hwit HQ]");
                         [intros ?; apply (wp_cmp_locals inc_tu _ Beq "wv"%pstring "v"%pstring wv_p v_p 1 1 (Z.abs wit) v);
                            [reflexivity | reflexivity | exact Hwv_ib | exact Hv_ib | solve_cmp] |].
                       iSplit.
                       +++ iIntros (_) "[Hwv Hv]".
                           iApply (wp_block_return_bool_r inc_tu _ _ _ _ false emp);
                             [reflexivity | reflexivity | intros ?; apply wp_op_bool_ft | iSplitR; [done|]].
                           iIntros (rp) "_ Hrp"; iApply Kseq_elim_ret_val.
                           iApply (Kdel_int_elim wv_p _); [exact Logic.I | iFrame "Hwv"].
                           iApply (Kdel_int_elim wit_p _); [exact Logic.I | iFrame "Hwit"].
                           iApply Kloop_elim_ret_val; iApply Kseq_elim_ret_val.
                           iDestruct "Hfei" as "(Hvc & Hpu & Hac & Hal & Horig & Hprot & Hqry & Hsc & Hcore & Hheur & Hdb & Hwatch & Hocc & Hne_f & Hecap_f & Hnel_f & Helcap_f & Hpmvals & Hlmvals & Hlit & Hku0 & Hmv & Helv & Hvalv)".
                           iApply (Kdel_int_elim ei_p _); [exact Logic.I | iFrame "Hei"].
                           iApply (Kdel_int_elim ne_p _); [exact Logic.I | iFrame "Hne"].
                           iApply (Kdel_int_elim valv_p _); [exact Logic.I | iFrame "Hvalv"].
                           iApply (Kdel_int_elim elv_p _); [exact Logic.I | iFrame "Helv"].
                           iApply (Kdel_int_elim mv_p _); [exact Logic.I | iFrame "Hmv"].
                           iApply (Kdel_int_elim v_p _); [exact Logic.I | iFrame "Hv"].
                           iApply (Kdel_bool_elim ku0_p _); [exact Logic.I | iFrame "Hku0"]; iApply Kmeth_val_ret.
                           iApply ("HQ" $! rp false idt with "[%] [$Hst $Hk $Hvc $Hpu $Hac $Hal $Horig $Hprot $Hqry $Hsc $Hkst $Hcore $Hheur $Hdb $Hwatch $Hocc $Hne_f $Hecap_f $Hnel_f $Helcap_f $Hpmvals $Hpewits $Hpeoffs $Hpeszs $Hpelits $Hlmvals $Hlewits $Hleoffs $Hleszs $Hlelits] Hlit Hrp");
                             [refine (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (fun Hbad => _)))))); discriminate | iPureIntro; exact Hinv].
                       +++ iIntros (Hwv_ne_b) "[Hwv Hv]"; apply bool_decide_eq_false in Hwv_ne_b.
                           (* `int eoff = k->ext_offsets[ei]; int esz = k->ext_sizes[ei]; int j = 0; while (j < esz) { ... }` *)
                           destruct (lookup_Forall_int_bound e.(l_eoffs) ei 0 ltac:(lia) (ewf_ib_eoffs _ _ Hewf))
                             as [eoff_z [Heoff_lk [Heoff_eq Heoff_ib]]]; fold eoff in Heoff_eq; subst eoff_z.
                           destruct (lookup_Forall_int_bound e.(l_eszs) ei 0 ltac:(lia) (ewf_ib_eszs _ _ Hewf))
                             as [esz_z [Hesz_lk [Hesz_eq Hesz_ib]]]; fold esz in Hesz_eq; subst esz_z.
                           iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpeoffs Hleoffs Hei";
                             [discriminate | reflexivity | reflexivity | lia | exact Heoff_lk |].
                           iIntros (eoff_p) "Hk Hst Hkst Hpeoffs Hleoffs Hei Heoff".
                           iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpeszs Hleszs Hei";
                             [discriminate | reflexivity | reflexivity | lia | exact Hesz_lk |].
                           iIntros (esz_p) "Hk Hst Hkst Hpeszs Hleszs Hei Hesz".
                           iApply (wp_decl_int_const inc_tu _ "j"%pstring); [exact int_bound_0|].
                           iIntros (j_p) "Hj".
                           set (Inv_ej := fun rem : nat =>
                             (Exists j : Z,
                                [| 0 <= j <= esz /\
                                   rem = Z.to_nat (esz - j) /\
                                   List.Forall (fun l => SatModel.lit_var l <> v) (z_slice e.(l_elits) eoff j) |] **
                                denoteModule inc_tu **
                                this |-> structR inc_cls 1$m **
                                this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
                                idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                                idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "ext_wits"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr e.(p_ewits)) **
                                idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "ext_offsets"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr e.(p_eoffs)) **
                                idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "ext_sizes"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr e.(p_eszs)) **
                                idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "ext_lits"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr e.(p_elits)) **
                                int_arrR 1 e.(p_ewits) e.(l_ewits) **
                                int_arrR 1 e.(p_eoffs) e.(l_eoffs) **
                                int_arrR 1 e.(p_eszs) e.(l_eszs) **
                                int_arrR 1 e.(p_elits) e.(l_elits) **
                                Frame_ei **
                                v_p    |-> primR Tint 1$m (Vint v) **
                                ne_p   |-> primR Tint 1$m (Vint e.(ke_num_ext)) **
                                ei_p   |-> primR Tint 1$m (Vint ei) **
                                wit_p  |-> primR Tint 1$m (Vint wit) **
                                wv_p   |-> primR Tint 1$m (Vint (Z.abs wit)) **
                                eoff_p |-> primR Tint 1$m (Vint eoff) **
                                esz_p  |-> primR Tint 1$m (Vint esz) **
                                j_p    |-> primR Tint 1$m (Vint j) **
                                (Forall (rp : ptr) (res : bool) (idt' : IncData),
                                   let M_old := model_of_ext N e in
                                   [| idt'.(id_ctrl)  = idt.(id_ctrl) /\
                                      idt'.(id_orig)  = idt.(id_orig) /\
                                      idt'.(id_prot)  = idt.(id_prot) /\
                                      idt'.(id_query) = idt.(id_query) /\
                                      idt'.(id_kd)    = idt.(id_kd) /\
                                      (res = true ->
                                         lit <> 0 /\ 1 <= v <= N /\
                                         idt.(id_ctrl).(ic_perm_unsat) = false /\
                                         c.(kc_unsat) = false /\
                                         elim_of_core c v = false /\
                                         assign_of_core c v = 0 /\
                                         List.Forall (fun wc => SatModel.lit_var (fst wc) <> v /\
                                                                List.Forall (fun l => SatModel.lit_var l <> v) (snd wc))
                                                     (stk_of_ext e) /\
                                         inc_solve_post_state F_Added (assump_list_of idt.(id_query))
                                           (opt_constraint_of idt.(id_query)) 10 (AdvancedInprocModel.flip_var M_old v)
                                           (failed_fn_of N idt.(id_query)) idt.(id_query).(iq_failed_con)) |] -*
                                   inc_idleR this 1 F_Added C_pending CB_pending idt' -*
                                   lit_p |-> primR Tint ql$m (Vint lit) -*
                                   rp |-> primR Tbool 1$m (Vbool res) -* Q rp))%I).
                           iAssert (Inv_ej (Z.to_nat esz))
                             with "[Hst Hk Hkst Hpewits Hpeoffs Hpeszs Hpelits Hlewits Hleoffs Hleszs Hlelits Hfei Hv Hne Hei Hwit Hwv Heoff Hesz Hj HQ]"
                             as "Hinv_ej".
                           { unfold Inv_ej; iExists 0; iFrame "Hmod Hst Hk Hkst Hpewits Hpeoffs Hpeszs Hpelits Hlewits Hleoffs Hleszs Hlelits Hfei Hv Hne Hei Hwit Hwv Heoff Hesz Hj HQ".
                             iPureIntro; split; [lia | split; [lia | rewrite z_slice_0; constructor]]. }
                           iApply (wp_block_while_fuel inc_tu _ _ _ _ _ Inv_ej (Z.to_nat esz) with "Hinv_ej"); last first.
                           *** intros nej; unfold Inv_ej.
                               iIntros "(%j & (%Hj_b & %Hrem_ej & %Hj_fa) & #Hmod & Hst & Hk & Hkst & Hpewits & Hpeoffs & Hpeszs & Hpelits & Hlewits & Hleoffs & Hleszs & Hlelits & Hfei & Hv & Hne & Hei & Hwit & Hwv & Heoff & Hesz & Hj & HQ)".
                               assert (Hj_lt : j < esz) by lia.
                               assert (Hj_ib : int_bound j) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                               assert (Hj1_ib : int_bound (j + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                               assert (Hp_ib : int_bound (eoff + j)) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
                               iApply (wp_cmp_locals inc_tu _ Blt "j"%pstring "esz"%pstring j_p esz_p 1 1 j esz true
                                         with "[$Hj $Hesz Hst Hk Hkst Hpewits Hpeoffs Hpeszs Hpelits Hlewits Hleoffs Hleszs Hlelits Hfei Hv Hne Hei Hwit Hwv Heoff HQ]");
                                 [reflexivity | reflexivity | exact Hj_ib | exact Hesz_ib | solve_cmp |].
                               iIntros (ft_ej Hft_ej) "[Hj Hesz]"; iExists true; iSplitR; [iPureIntro; exact (conj eq_refl Hft_ej)|].
                               destruct (lookup_lt_is_Some_2 e.(l_elits) (Z.to_nat (eoff + j))) as [el Hel_lk]; [lia|].
                               assert (Hel_in : In el (z_slice e.(l_elits) eoff esz))
                                 by exact (lookup_in_z_slice e.(l_elits) eoff esz j el Heoff_ge (conj (proj1 Hj_b) Hj_lt) Hel_lk).
                               pose proof Helits_v as Hel_fa; rewrite List.Forall_forall in Hel_fa.
                               pose proof (Hel_fa el Hel_in) as Hvel.
                               assert (Hel_abs : -2147483647 <= el <= 2147483647) by (unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia).
                               assert (Hev_ib : int_bound (Z.abs el)) by (unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia).
                               (* `int p = eoff + j; int el = k->ext_lits[p]; int ev = k->abs_lit(el); if (ev == v) return false; j = j + 1;` *)
                               iStep (wp_decl_int_op_vars inc_tu _ "p"%pstring "eoff"%pstring "j"%pstring Badd)
                                 with "Heoff Hj";
                                 [discriminate | discriminate | reflexivity | reflexivity | exact Heoff_ib | exact Hj_ib | exact Hp_ib | reflexivity |].
                               iIntros (p_p) "Heoff Hj Hp".
                               iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpelits Hlelits Hp";
                                 [discriminate | reflexivity | reflexivity | lia | exact Hel_lk |].
                               iIntros (el_p) "Hk Hst Hkst Hpelits Hlelits Hp Hel_l".
                               iStep wp_decl_k_abs_lit with "Hmod Hk Hst Hkst Hel_l";
                                 [discriminate | reflexivity | reflexivity | exact Hel_abs |].
                               iIntros (ev_p) "Hk Hst Hkst Hel_l Hev".
                               iApply (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (Z.abs el = v))
                                         (ev_p |-> primR Tint 1$m (Vint (Z.abs el)) ** v_p |-> primR Tint 1$m (Vint v))
                                         with "[$Hev $Hv Hst Hk Hkst Hpewits Hpeoffs Hpeszs Hpelits Hlewits Hleoffs Hleszs Hlelits Hfei Hne Hei Hwit Hwv Heoff Hesz Hj Hp Hel_l HQ]");
                                 [intros ?; apply (wp_cmp_locals inc_tu _ Beq "ev"%pstring "v"%pstring ev_p v_p 1 1 (Z.abs el) v);
                                    [reflexivity | reflexivity | exact Hev_ib | exact Hv_ib | solve_cmp] |].
                               iSplit.
                               ---- iIntros (_) "[Hev Hv]".
                                    iApply (wp_block_return_bool_r inc_tu _ _ _ _ false emp);
                                      [reflexivity | reflexivity | intros ?; apply wp_op_bool_ft | iSplitR; [done|]].
                                    iIntros (rp) "_ Hrp"; iApply Kseq_elim_ret_val.
                                    iApply (Kdel_int_elim ev_p _); [exact Logic.I | iFrame "Hev"].
                                    iApply (Kdel_int_elim el_p _); [exact Logic.I | iFrame "Hel_l"].
                                    iApply (Kdel_int_elim p_p _); [exact Logic.I | iFrame "Hp"].
                                    iApply Kloop_elim_ret_val; iApply Kseq_elim_ret_val.
                                    iApply (Kdel_int_elim j_p _); [exact Logic.I | iFrame "Hj"].
                                    iApply (Kdel_int_elim esz_p _); [exact Logic.I | iFrame "Hesz"].
                                    iApply (Kdel_int_elim eoff_p _); [exact Logic.I | iFrame "Heoff"].
                                    iApply (Kdel_int_elim wv_p _); [exact Logic.I | iFrame "Hwv"].
                                    iApply (Kdel_int_elim wit_p _); [exact Logic.I | iFrame "Hwit"].
                                    iApply Kloop_elim_ret_val; iApply Kseq_elim_ret_val.
                                    iDestruct "Hfei" as "(Hvc & Hpu & Hac & Hal & Horig & Hprot & Hqry & Hsc & Hcore & Hheur & Hdb & Hwatch & Hocc & Hne_f & Hecap_f & Hnel_f & Helcap_f & Hpmvals & Hlmvals & Hlit & Hku0 & Hmv & Helv & Hvalv)".
                                    iApply (Kdel_int_elim ei_p _); [exact Logic.I | iFrame "Hei"].
                                    iApply (Kdel_int_elim ne_p _); [exact Logic.I | iFrame "Hne"].
                                    iApply (Kdel_int_elim valv_p _); [exact Logic.I | iFrame "Hvalv"].
                                    iApply (Kdel_int_elim elv_p _); [exact Logic.I | iFrame "Helv"].
                                    iApply (Kdel_int_elim mv_p _); [exact Logic.I | iFrame "Hmv"].
                                    iApply (Kdel_int_elim v_p _); [exact Logic.I | iFrame "Hv"].
                                    iApply (Kdel_bool_elim ku0_p _); [exact Logic.I | iFrame "Hku0"]; iApply Kmeth_val_ret.
                                    iApply ("HQ" $! rp false idt with "[%] [$Hst $Hk $Hvc $Hpu $Hac $Hal $Horig $Hprot $Hqry $Hsc $Hkst $Hcore $Hheur $Hdb $Hwatch $Hocc $Hne_f $Hecap_f $Hnel_f $Helcap_f $Hpmvals $Hpewits $Hpeoffs $Hpeszs $Hpelits $Hlmvals $Hlewits $Hleoffs $Hleszs $Hlelits] Hlit Hrp");
                                      [refine (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (fun Hbad => _)))))); discriminate | iPureIntro; exact Hinv].
                               ---- iIntros (Hev_ne_b) "[Hev Hv]"; apply bool_decide_eq_false in Hev_ne_b.
                                    iStep (wp_stmt_op_local_const inc_tu _ "j"%pstring Badd _ _ j_p j 1 (j + 1)) with "Hj";
                                      [exact cadical_inc_tu_cpp17 | reflexivity | exact Hj_ib | exact int_bound_1 | exact Hj1_ib | reflexivity |].
                                    iIntros "Hj"; iApply wp_block_nil.
                                    iApply (Kdel_int_elim ev_p _); [exact Logic.I | iFrame "Hev"].
                                    iApply (Kdel_int_elim el_p _); [exact Logic.I | iFrame "Hel_l"].
                                    iApply (Kdel_int_elim p_p _); [exact Logic.I | iFrame "Hp"].
                                    iApply Kloop_elim_normal; iNext; unfold Inv_ej; iExists (j + 1).
                                    iFrame "Hmod Hst Hk Hkst Hpewits Hpeoffs Hpeszs Hpelits Hlewits Hleoffs Hleszs Hlelits Hfei Hv Hne Hei Hwit Hwv Heoff Hesz Hj HQ".
                                    iPureIntro; split; [lia | split; [lia|]].
                                    rewrite (z_slice_snoc e.(l_elits) eoff j el Heoff_ge (proj1 Hj_b) Hel_lk).
                                    apply List.Forall_app; split; [exact Hj_fa | constructor; [exact Hev_ne_b | constructor]].
                           *** (* Base 0 of `j < esz`: `ei = ei + 1` *)
                               unfold Inv_ej.
                               iIntros "(%j & (%Hj_b & %Hrem_ej & %Hj_all) & #Hmod & Hst & Hk & Hkst & Hpewits & Hpeoffs & Hpeszs & Hpelits & Hlewits & Hleoffs & Hleszs & Hlelits & Hfei & Hv & Hne & Hei & Hwit & Hwv & Heoff & Hesz & Hj & HQ)".
                               assert (j = esz) by lia; subst j.
                               iApply (wp_cmp_locals inc_tu _ Blt "j"%pstring "esz"%pstring j_p esz_p 1 1 esz esz false
                                         with "[$Hj $Hesz Hst Hk Hkst Hpewits Hpeoffs Hpeszs Hpelits Hlewits Hleoffs Hleszs Hlelits Hfei Hv Hne Hei Hwit Hwv Heoff HQ]");
                                 [reflexivity | reflexivity | exact Hesz_ib | exact Hesz_ib | solve_cmp |].
                               iIntros (ft_ej Hft_ej) "[Hj Hesz]"; iSplitR; [iPureIntro; exact (conj eq_refl Hft_ej)|].
                               iStep (wp_stmt_op_local_const inc_tu _ "ei"%pstring Badd _ _ ei_p ei 1 (ei + 1)) with "Hei";
                                 [exact cadical_inc_tu_cpp17 | reflexivity | exact Hei_ib | exact int_bound_1 | exact Hei1_ib | reflexivity |].
                               iIntros "Hei"; iApply wp_block_nil.
                               iApply (Kdel_int_elim j_p _); [exact Logic.I | iFrame "Hj"].
                               iApply (Kdel_int_elim esz_p _); [exact Logic.I | iFrame "Hesz"].
                               iApply (Kdel_int_elim eoff_p _); [exact Logic.I | iFrame "Heoff"].
                               iApply (Kdel_int_elim wv_p _); [exact Logic.I | iFrame "Hwv"].
                               iApply (Kdel_int_elim wit_p _); [exact Logic.I | iFrame "Hwit"].
                               iApply Kloop_elim_normal; iNext; unfold Inv_ei; iExists (ei + 1).
                               iFrame "Hmod Hst Hk Hkst Hpewits Hpeoffs Hpeszs Hpelits Hlewits Hleoffs Hleszs Hlelits Hfei Hv Hne Hei HQ".
                               iPureIntro; split; [lia | split; [lia|]].
                               intros k0 Hk0.
                               destruct (Z.eq_dec k0 ei) as [-> | Hne_k];
                                 [exact (conj Hwv_ne_b Hj_all) | exact (Hei_pref k0 ltac:(lia))].
                   --- (* Base 0 of `ei < ne`: witness stack disjoint from `v`! *)
                       unfold Inv_ei.
                       iIntros "(%ei & (%Hei_b & %Hrem_ei & %Hei_all) & #Hmod & Hst & Hk & Hkst & Hpewits & Hpeoffs & Hpeszs & Hpelits & Hlewits & Hleoffs & Hleszs & Hlelits & Hfei & Hv & Hne & Hei & HQ)".
                       assert (ei = e.(ke_num_ext)) by lia; subst ei.
                       pose proof (ext_entries_disjoint_to_stk e v (proj1 Hne_bnd) Hei_all) as Hstk_disj.
                       iApply (wp_cmp_locals inc_tu _ Blt "ei"%pstring "ne"%pstring ei_p ne_p 1 1 e.(ke_num_ext) e.(ke_num_ext) false
                                 with "[$Hei $Hne Hst Hk Hkst Hpewits Hpeoffs Hpeszs Hpelits Hlewits Hleoffs Hleszs Hlelits Hfei Hv HQ]");
                         [reflexivity | reflexivity | exact Hne_ib | exact Hne_ib | solve_cmp |].
                       iIntros (ft_ei Hft_ei) "[Hei Hne]"; iSplitR; [iPureIntro; exact (conj eq_refl Hft_ei)|].
                       iDestruct "Hfei" as "(Hvc & Hpu & Hac & Hal & Horig & Hprot & Hqry & Hsc & Hcore & Hheur & Hdb & Hwatch & Hocc & Hne_f & Hecap_f & Hnel_f & Helcap_f & Hpmvals & Hlmvals & Hlit & Hku0 & Hmv & Helv & Hvalv)".
                       (* 8. Copy `model_vals_buf[1..mv]` into `best_phase_buf[1..mv]`:
                             `int one = 1; int neg_one = -1; int u = 1; while (u <= mv) { ... }` *)
                       assert (Hm1_ib : int_bound (-1)) by (unfold int_bound; lia).
                       iApply (wp_decl_int_const inc_tu _ "one"%pstring); [exact int_bound_1|].
                       iIntros (one_p) "Hone".
                       iApply (wp_decl_int_neg_const inc_tu _ "neg_one"%pstring); [exact int_bound_1 | exact Hm1_ib |].
                       iIntros (neg_p) "Hneg".
                       iApply (wp_decl_int_const inc_tu _ "u"%pstring); [exact int_bound_1|].
                       iIntros (u_p) "Hu_l".
                       iEval (unfold incScratchR) in "Hsc".
                       iDestruct "Hsc" as "(Hrc & Hrng & Hnr & Hplm & Hpwk & Hpdm & Hpbp & Hpgt & Hpg1 & Hpg2 & Hpg3 & Hllm & Hlwk & Hldm & Hlbp & Hlgt & Hlg1 & Hlg2 & Hlg3)".
                       set (Inv_u := fun rem : nat =>
                         (Exists (u : Z) (bphs : list Z),
                            [| 1 <= u <= N + 1 /\
                               rem = Z.to_nat (N + 1 - u) /\
                               Z.of_nat (length bphs) = N + 1 /\
                               List.Forall (fun x => x = -1 \/ x = 1) bphs /\
                               forall k0 : Z, 1 <= k0 < u ->
                                 phase_val bphs k0 = model_of_ext N e k0 |] **
                            this |-> structR inc_cls 1$m **
                            this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
                            idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                            idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "model_vals_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr e.(p_mvals)) **
                            int_arrR 1 e.(p_mvals) e.(l_mvals) **
                            this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc.(p_bphs)) **
                            int_arrR 1 sc.(p_bphs) bphs **
                            one_p |-> primR Tint 1$m (Vint 1) **
                            neg_p |-> primR Tint 1$m (Vint (-1)) **
                            mv_p  |-> primR Tint 1$m (Vint N) **
                            u_p   |-> primR Tint 1$m (Vint u))%I).
                       set (Post_u :=
                         (Exists bphs1 : list Z,
                            [| Z.of_nat (length bphs1) = N + 1 /\
                               List.Forall (fun x => x = -1 \/ x = 1) bphs1 /\
                               forall k0 : Z, 1 <= k0 <= N ->
                                 phase_val bphs1 k0 = model_of_ext N e k0 |] **
                            this |-> structR inc_cls 1$m **
                            this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
                            idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                            idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "model_vals_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr e.(p_mvals)) **
                            int_arrR 1 e.(p_mvals) e.(l_mvals) **
                            this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc.(p_bphs)) **
                            int_arrR 1 sc.(p_bphs) bphs1 **
                            one_p |-> primR Tint 1$m (Vint 1) **
                            neg_p |-> primR Tint 1$m (Vint (-1)) **
                            mv_p  |-> primR Tint 1$m (Vint N) **
                            u_p   |-> primR Tint 1$m (Vint (N + 1)))%I).
                       iApply (wp_block_while_brk _ _ _ _ _ Inv_u Post_u (Z.to_nat N)).
                       *** unfold Inv_u, Post_u.
                           iIntros "(%u & %bphs & (%Hu_b & %Hr0 & %Hlb & %Hfb & %Hag_u) & Hst & Hk & Hkst & Hpmvals & Hlmvals & Hpbp & Hlbp & Hone & Hneg & Hmv & Hu_l)".
                           assert (u = N + 1) by lia; subst u; assert (HN1_ib : int_bound (N + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                           iApply (wp_cmp_locals inc_tu _ Ble "u"%pstring "mv"%pstring u_p mv_p 1 1 (N + 1) N false
                                     with "[$Hu_l $Hmv Hst Hk Hkst Hpmvals Hlmvals Hpbp Hlbp Hone Hneg]");
                             [reflexivity | reflexivity | exact HN1_ib | exact HN_ib | solve_cmp |].
                           iIntros (ft_u Hft_u) "[Hu_l Hmv]"; iSplitR; [iPureIntro; exact (conj eq_refl Hft_u)|].
                           iExists bphs; iFrame; iPureIntro; refine (conj Hlb (conj Hfb (fun k0 Hk0 => Hag_u k0 ltac:(lia)))).
                       *** intros nu; unfold Inv_u, Post_u.
                           iIntros "(%u & %bphs & (%Hu_b & %HrS & %Hlb & %Hfb & %Hag_u) & Hst & Hk & Hkst & Hpmvals & Hlmvals & Hpbp & Hlbp & Hone & Hneg & Hmv & Hu_l)".
                           assert (Hu_le : u <= N) by lia.
                           assert (Hu_ib : int_bound u) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                           assert (Hu1_ib : int_bound (u + 1)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                           destruct (lookup_lt_is_Some_2 e.(l_mvals) (Z.to_nat u)) as [mz Hmz_lk]; [lia|].
                           assert (Hmz_eq : z_nth e.(l_mvals) u 1 = mz) by exact (z_nth_lookup e.(l_mvals) u 1 mz (ltac:(lia)) Hmz_lk).
                           pose proof (proj2 (ewf_ib_mvals _ _ Hewf) u ltac:(lia)) as Hmz_pm; rewrite Hmz_eq in Hmz_pm.
                           assert (Hmz_ib : int_bound mz) by (unfold int_bound; destruct Hmz_pm as [-> | ->]; lia).
                           destruct (lookup_lt_is_Some_2 bphs (Z.to_nat u)) as [obp Hobp]; [lia|].
                           iApply (wp_cmp_locals inc_tu _ Ble "u"%pstring "mv"%pstring u_p mv_p 1 1 u N true
                                     with "[$Hu_l $Hmv Hst Hk Hkst Hpmvals Hlmvals Hpbp Hlbp Hone Hneg]");
                             [reflexivity | reflexivity | exact Hu_ib | exact HN_ib | solve_cmp |].
                           iIntros (ft_u Hft_u) "[Hu_l Hmv]"; iExists true; iSplitR; [iPureIntro; exact (conj eq_refl Hft_u)|].
                           iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpmvals Hlmvals Hu_l";
                             [discriminate | reflexivity | reflexivity | lia | exact Hmz_lk |]; iIntros (mz_p) "Hk Hst Hkst Hpmvals Hlmvals Hu_l Hmz".
                           iApply (wp_block_if_seq_r inc_tu _ _ _ _ _ _ (bool_decide (mz >= 0))
                                     (mz_p |-> primR Tint 1$m (Vint mz))
                                     with "[$Hmz Hst Hk Hkst Hpmvals Hlmvals Hpbp Hlbp Hone Hneg Hmv Hu_l]");
                             [intros ?; apply (wp_cmp_local_const inc_tu _ Bge "mz"%pstring mz_p 1 mz 0);
                                [reflexivity | exact Hmz_ib | exact int_bound_0 | solve_cmp] |].
                           iSplit.
                           ---- iIntros (Hmz_ge0) "Hmz"; apply bool_decide_eq_true in Hmz_ge0.
                                iStep (wp_stmt_set_arr_vars_inc inc_tu _ inc_cls "best_phase_buf"%pstring "u"%pstring "one"%pstring)
                                  with "Hpbp Hlbp Hst Hu_l Hone";
                                  [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hobp |]; iIntros "Hpbp Hlbp Hst Hu_l Hone".
                                iApply wp_block_nil; iApply Kseq_elim_normal.
                                iStep (wp_stmt_op_local_const inc_tu _ "u"%pstring Badd _ _ u_p u 1 (u + 1)) with "Hu_l";
                                  [exact cadical_inc_tu_cpp17 | reflexivity | exact Hu_ib | exact int_bound_1 | exact Hu1_ib | reflexivity |]; iIntros "Hu_l".
                                iApply wp_block_nil; iApply (Kdel_int_elim mz_p _); [exact Logic.I | iFrame "Hmz"]; iApply Kloop_brk_normal; iNext; unfold Inv_u.
                                iExists (u + 1), (<[Z.to_nat u := 1]> bphs); iFrame; iPureIntro.
                                split; [lia | split; [lia | split; [rewrite length_insert; exact Hlb | split; [apply Forall_insert_Z; [exact Hfb | right; reflexivity]|]]]].
                                intros k0 Hk0; unfold phase_val.
                                destruct (Z.eq_dec k0 u) as [-> | Hne_k].
                                ++++ rewrite z_nth_insert_eq; [|lia]; unfold model_of_ext; replace ((1 <=? u) && (u <=? N)) with true by lia; rewrite Hmz_eq; symmetry; apply Z.leb_le; lia.
                                ++++ rewrite z_nth_insert_ne; [exact (Hag_u k0 ltac:(lia)) | lia..].
                           ---- iIntros (Hmz_lt0) "Hmz"; apply bool_decide_eq_false in Hmz_lt0.
                                iStep (wp_stmt_set_arr_vars_inc inc_tu _ inc_cls "best_phase_buf"%pstring "u"%pstring "neg_one"%pstring)
                                  with "Hpbp Hlbp Hst Hu_l Hneg";
                                  [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hobp |]; iIntros "Hpbp Hlbp Hst Hu_l Hneg".
                                iApply wp_block_nil; iApply Kseq_elim_normal.
                                iStep (wp_stmt_op_local_const inc_tu _ "u"%pstring Badd _ _ u_p u 1 (u + 1)) with "Hu_l";
                                  [exact cadical_inc_tu_cpp17 | reflexivity | exact Hu_ib | exact int_bound_1 | exact Hu1_ib | reflexivity |]; iIntros "Hu_l".
                                iApply wp_block_nil; iApply (Kdel_int_elim mz_p _); [exact Logic.I | iFrame "Hmz"]; iApply Kloop_brk_normal; iNext; unfold Inv_u.
                                iExists (u + 1), (<[Z.to_nat u := -1]> bphs); iFrame; iPureIntro.
                                split; [lia | split; [lia | split; [rewrite length_insert; exact Hlb | split; [apply Forall_insert_Z; [exact Hfb | left; reflexivity]|]]]].
                                intros k0 Hk0; unfold phase_val.
                                destruct (Z.eq_dec k0 u) as [-> | Hne_k].
                                ++++ rewrite z_nth_insert_eq; [|lia]; unfold model_of_ext; replace ((1 <=? u) && (u <=? N)) with true by lia; rewrite Hmz_eq; symmetry; apply Z.leb_gt; lia.
                                ++++ rewrite z_nth_insert_ne; [exact (Hag_u k0 ltac:(lia)) | lia..].
                       *** iSplitR "Hvc Hpu Hac Hal Horig Hprot Hqry Hrc Hrng Hnr Hplm Hpwk Hpdm Hpgt Hpg1 Hpg2 Hpg3 Hllm Hlwk Hldm Hlgt Hlg1 Hlg2 Hlg3 Hcore Hheur Hdb Hwatch Hocc Hne_f Hecap_f Hnel_f Helcap_f Hpewits Hpeoffs Hpeszs Hpelits Hlewits Hleoffs Hleszs Hlelits Hlit Hku0 Hv Helv Hvalv Hne Hei HQ".
                           ---- unfold Inv_u; iExists 1, sc.(l_bphs); iFrame; iPureIntro.
                                refine (conj (ltac:(lia)) (conj (ltac:(lia)) (conj Hbphs_len (conj Hbphs_fa _)))); intros k0 Hbad; lia.
                           ---- unfold Post_u; iIntros "(%bphs1 & (%Hlb1 & %Hfb1 & %Hag1) & Hst & Hk & Hkst & Hpmvals & Hlmvals & Hpbp & Hlbp & Hone & Hneg & Hmv & Hu_l)".
                                (* 9. Flip `best_phase_buf[v]`: `int cur_z = best_phase_buf[v]; if (cur_z >= 0) best_phase_buf[v] = -1; else best_phase_buf[v] = 1;` *)
                                destruct (lookup_Forall_bphs bphs1 v ltac:(lia) Hfb1) as [cur_z [Hcz_lk [Hcz_eq [_ [Hcz_ib _]]]]].
                                iStep (wp_decl_int_arr_inc inc_tu _ "cur_z"%pstring inc_cls "best_phase_buf"%pstring "v"%pstring false)
                                  with "Hpbp Hlbp Hv Hst";
                                  [discriminate | reflexivity | reflexivity | lia | exact Hcz_lk |]; iIntros (cz_p) "Hpbp Hlbp Hv Hst Hcz".
                                set (new_bp := if 0 <=? cur_z then -1 else 1).
                                set (bphs2 := <[Z.to_nat v := new_bp]> bphs1).
                                assert (Hlb2 : Z.of_nat (length bphs2) = N + 1) by (unfold bphs2; rewrite length_insert; exact Hlb1).
                                assert (Hfb2 : List.Forall (fun x => x = -1 \/ x = 1) bphs2)
                                  by (unfold bphs2, new_bp; apply Forall_insert_Z; [exact Hfb1 | destruct (0 <=? cur_z); [left | right]; reflexivity]).
                                assert (Hag2 : forall k0 : Z, 1 <= k0 <= N ->
                                   phase_val bphs2 k0 = AdvancedInprocModel.flip_var (model_of_ext N e) v k0).
                                { intros k0 Hk0; unfold phase_val, AdvancedInprocModel.flip_var, bphs2.
                                  destruct (Z.eq_dec k0 v) as [-> | Hne_k].
                                  - rewrite Z.eqb_refl z_nth_insert_eq; [|lia].
                                    rewrite -(Hag1 v Hv_bnd); unfold phase_val, new_bp; rewrite -Hcz_eq.
                                    destruct (0 <=? cur_z); reflexivity.
                                  - replace (k0 =? v) with false by (symmetry; apply Z.eqb_neq; exact Hne_k).
                                    rewrite z_nth_insert_ne; [exact (Hag1 k0 Hk0) | lia..]. }
                                iAssert (this |-> structR inc_cls 1$m -*
                                         this ,, _field (Field inc_cls (field_name.Id "best_phase_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr sc.(p_bphs)) -*
                                         int_arrR 1 sc.(p_bphs) bphs2 -*
                                         v_p   |-> primR Tint 1$m (Vint v) -*
                                         one_p |-> primR Tint 1$m (Vint 1) -*
                                         neg_p |-> primR Tint 1$m (Vint (-1)) -*
                                         cz_p  |-> primR Tint 1$m (Vint cur_z) -*
                                         wp_block inc_tu _ _ _)
                                  with "[Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hrc Hrng Hnr Hplm Hpwk Hpdm Hpgt Hpg1 Hpg2 Hpg3 Hllm Hlwk Hldm Hlgt Hlg1 Hlg2 Hlg3 Hkst Hcore Hheur Hdb Hwatch Hocc Hne_f Hecap_f Hnel_f Helcap_f Hpmvals Hpewits Hpeoffs Hpeszs Hpelits Hlmvals Hlewits Hleoffs Hleszs Hlelits Hlit Hku0 Hmv Helv Hvalv Hne Hei Hu_l HQ]"
                                  as "Hafter_flip_bp"; last first.
                                { iApply (wp_block_if_seq_r inc_tu _ _ _ _ _ _ (bool_decide (cur_z >= 0))
                                            (cz_p |-> primR Tint 1$m (Vint cur_z))
                                            with "[$Hcz Hst Hpbp Hlbp Hv Hone Hneg Hafter_flip_bp]");
                                    [intros ?; apply (wp_cmp_local_const inc_tu _ Bge "cur_z"%pstring cz_p 1 cur_z 0);
                                       [reflexivity | exact Hcz_ib | exact int_bound_0 | solve_cmp] |].
                                  iSplit.
                                  - iIntros (Hcz_ge) "Hcz"; apply bool_decide_eq_true in Hcz_ge.
                                    iStep (wp_stmt_set_arr_vars_inc inc_tu _ inc_cls "best_phase_buf"%pstring "v"%pstring "neg_one"%pstring)
                                      with "Hpbp Hlbp Hst Hv Hneg";
                                      [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hcz_lk |].
                                    iIntros "Hpbp Hlbp Hst Hv Hneg"; iApply wp_block_nil; iApply Kseq_elim_normal.
                                    assert (Hnb_eq : new_bp = -1) by (unfold new_bp; replace (0 <=? cur_z) with true by lia; reflexivity).
                                    unfold bphs2; rewrite Hnb_eq.
                                    iApply ("Hafter_flip_bp" with "Hst Hpbp Hlbp Hv Hone Hneg Hcz").
                                  - iIntros (Hcz_lt) "Hcz"; apply bool_decide_eq_false in Hcz_lt.
                                    iStep (wp_stmt_set_arr_vars_inc inc_tu _ inc_cls "best_phase_buf"%pstring "v"%pstring "one"%pstring)
                                      with "Hpbp Hlbp Hst Hv Hone";
                                      [exact cadical_inc_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hcz_lk |].
                                    iIntros "Hpbp Hlbp Hst Hv Hone"; iApply wp_block_nil; iApply Kseq_elim_normal.
                                    assert (Hnb_eq : new_bp = 1) by (unfold new_bp; replace (0 <=? cur_z) with false by lia; reflexivity).
                                    unfold bphs2; rewrite Hnb_eq.
                                    iApply ("Hafter_flip_bp" with "Hst Hpbp Hlbp Hv Hone Hneg Hcz"). }
                                iIntros "Hst Hpbp Hlbp Hv Hone Hneg Hcz".
                                set (sc2 := scratch_set_bphs sc bphs2).
                                set (idt2 := idt_set_scratch_idle idt sc2).
                                pose proof (scratch_set_bphs_wf N sc bphs2 Hscwf Hlb2 Hfb2) as Hscwf2.
                                pose proof (idle_set_scratch_preserves_inv F_Added C_pending CB_pending idt sc2 Hinv Hscwf2) as Hinv2.
                                iAssert (incScratchR this 1 sc2)
                                  with "[Hrc Hrng Hnr Hplm Hpwk Hpdm Hpbp Hpgt Hpg1 Hpg2 Hpg3 Hllm Hlwk Hldm Hlbp Hlgt Hlg1 Hlg2 Hlg3]"
                                  as "Hsc2"; [unfold incScratchR, sc2, scratch_set_bphs; simpl; iFrame|].
                                iAssert (extR idt.(id_ctrl).(ic_kp) 1 e)
                                  with "[Hne_f Hecap_f Hnel_f Helcap_f Hpmvals Hpewits Hpeoffs Hpeszs Hpelits Hlmvals Hlewits Hleoffs Hleszs Hlelits]"
                                  as "Hext"; [unfold extR; iFrame|].
                                (* 10. `bool ok_cur = check_candidate_phases_sat(); if (!ok_cur) return false;` *)
                                iApply (wp_decl_inc_mcall0_bool _ "ok_cur"%pstring fn_inc_check_cand_sat m_inc_check_cand_sat _ _
                                          this 1
                                          (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
                                           idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                                           coreR idt.(id_ctrl).(ic_kp) 1 c **
                                           dbR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd).(kd_db) **
                                           incQueryR this 1 idt.(id_query) **
                                           incScratchR this 1 sc2)
                                          (fun ok_cur =>
                                             [| ok_cur = true -> cand_phases_sat idt.(id_kd) idt.(id_query) bphs2 |] **
                                             this |-> structR inc_cls 1$m **
                                             this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
                                             idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                                             coreR idt.(id_ctrl).(ic_kp) 1 c **
                                             dbR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd).(kd_db) **
                                             incQueryR this 1 idt.(id_query) **
                                             incScratchR this 1 sc2)%I
                                          with "[$Hmod $Hst $Hk $Hkst $Hcore $Hdb $Hqry $Hsc2 Hvc Hpu Hac Hal Horig Hprot Hheur Hwatch Hocc Hext Hlit Hku0 Hv Hmv Helv Hvalv Hne Hei Hone Hneg Hu_l Hcz HQ]");
                                  [reflexivity | exact m_inc_check_cand_sat_in_tu | reflexivity | eexists; reflexivity | |].
                                ++++ intros Qm; iIntros "(Hst & (Hk & Hkst & Hcore & Hdb & Hqry & Hsc2) & HQm)".
                                     iApply (wp_inc_check_candidate_phases_sat_raw
                                               this idt.(id_ctrl).(ic_kp) 1 1 1 1 1 1 1
                                               (uvar_fn_of N idt.(id_prot)) idt.(id_kd) idt.(id_query) sc2 Qm
                                               Hcwf Hdbwf Hqry Hscwf2
                                               with "[$Hst $Hk $Hkst $Hcore $Hdb $Hqry $Hsc2 HQm]").
                                     iIntros (rp res Hres) "Hst Hk Hkst Hcore Hdb Hqry Hsc2 Hrp".
                                     iApply ("HQm" $! rp res with "[$Hst $Hk $Hkst $Hcore $Hdb $Hqry $Hsc2] Hrp"); iPureIntro; exact Hres.
                                ++++ iIntros (okc_p ok_cur) "(%Hok_cur & Hst & Hk & Hkst & Hcore & Hdb & Hqry & Hsc2) Hokc".
                                     iApply (wp_block_if_then_r inc_tu _ _ _ _ _ (negb ok_cur)
                                               (okc_p |-> primR Tbool 1$m (Vbool ok_cur))
                                               with "[$Hokc Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hsc2 Hkst Hcore Hheur Hdb Hwatch Hocc Hext Hlit Hku0 Hv Hmv Helv Hvalv Hne Hei Hone Hneg Hu_l Hcz HQ]");
                                       [intros ?; apply (wp_cmp_not_local_bool _ "ok_cur"%pstring okc_p 1 ok_cur); reflexivity |].
                                     iSplit.
                                     **** iIntros (_) "Hokc".
                                          iApply (wp_block_return_bool_r inc_tu _ _ _ _ false emp);
                                            [reflexivity | reflexivity | intros ?; apply wp_op_bool_ft | iSplitR; [done|]].
                                          iIntros (rp) "_ Hrp"; iApply Kseq_elim_ret_val.
                                          iApply (Kdel_bool_elim okc_p _); [exact Logic.I | iFrame "Hokc"].
                                          iApply (Kdel_int_elim cz_p _); [exact Logic.I | iFrame "Hcz"].
                                          iApply (Kdel_int_elim u_p _); [exact Logic.I | iFrame "Hu_l"].
                                          iApply (Kdel_int_elim neg_p _); [exact Logic.I | iFrame "Hneg"].
                                          iApply (Kdel_int_elim one_p _); [exact Logic.I | iFrame "Hone"].
                                          iApply (Kdel_int_elim ei_p _); [exact Logic.I | iFrame "Hei"].
                                          iApply (Kdel_int_elim ne_p _); [exact Logic.I | iFrame "Hne"].
                                          iApply (Kdel_int_elim valv_p _); [exact Logic.I | iFrame "Hvalv"].
                                          iApply (Kdel_int_elim elv_p _); [exact Logic.I | iFrame "Helv"].
                                          iApply (Kdel_int_elim mv_p _); [exact Logic.I | iFrame "Hmv"].
                                          iApply (Kdel_int_elim v_p _); [exact Logic.I | iFrame "Hv"].
                                          iApply (Kdel_bool_elim ku0_p _); [exact Logic.I | iFrame "Hku0"]; iApply Kmeth_val_ret.
                                          iApply ("HQ" $! rp false idt2 with "[%] [$Hst $Hk $Hvc $Hpu $Hac $Hal $Horig $Hprot $Hqry $Hsc2 $Hkst $Hcore $Hheur $Hdb $Hwatch $Hocc $Hext] Hlit Hrp");
                                            [refine (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (fun Hbad => _)))))); discriminate | iPureIntro; exact Hinv2].
                                     **** iIntros (Hokc_f) "Hokc".
                                          assert (Hokc_t : ok_cur = true) by (destruct ok_cur; simpl in Hokc_f; congruence).
                                          pose proof (Hok_cur Hokc_t) as Hcand2.
                                          (* 11. `bool ok_orig = check_phases_orig_sat(); return ok_orig;` *)
                                          iApply (wp_decl_inc_mcall0_bool _ "ok_orig"%pstring fn_inc_check_orig_sat m_inc_check_orig_sat _ _
                                                    this 1
                                                    (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
                                                     idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                                                     incOrigR this 1 idt.(id_orig) **
                                                     incScratchR this 1 sc2)
                                                    (fun ok_orig =>
                                                       [| ok_orig = true -> SatModel.sat_cnf (phase_val bphs2) (F_finalized_of idt.(id_orig)) |] **
                                                       this |-> structR inc_cls 1$m **
                                                       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
                                                       idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
                                                       incOrigR this 1 idt.(id_orig) **
                                                       incScratchR this 1 sc2)%I
                                                    with "[$Hmod $Hst $Hk $Hkst $Horig $Hsc2 Hvc Hpu Hac Hal Hprot Hqry Hcore Hheur Hdb Hwatch Hocc Hext Hlit Hku0 Hv Hmv Helv Hvalv Hne Hei Hone Hneg Hu_l Hcz Hokc HQ]");
                                            [reflexivity | exact m_inc_check_orig_sat_in_tu | reflexivity | eexists; reflexivity | |].
                                          ***** intros Qm; iIntros "(Hst & (Hk & Hkst & Horig & Hsc2) & HQm)".
                                                iApply (wp_inc_check_phases_orig_sat_raw
                                                          this idt.(id_ctrl).(ic_kp) 1 1 1 1 1 N
                                                          (uvar_fn_of N idt.(id_prot)) idt.(id_orig) sc2 Qm
                                                          HN Horig Hscwf2
                                                          with "[$Hst $Hk $Hkst $Horig $Hsc2 HQm]").
                                                iIntros (rp res Hres) "Hst Hk Hkst Horig Hsc2 Hrp".
                                                iApply ("HQm" $! rp res with "[$Hst $Hk $Hkst $Horig $Hsc2] Hrp"); iPureIntro; exact Hres.
                                          ***** iIntros (oko_p ok_orig) "(%Hok_orig & Hst & Hk & Hkst & Horig & Hsc2) Hoko".
                                                iApply (wp_block_return_bool_r inc_tu _ _ _ _ ok_orig
                                                          (oko_p |-> primR Tbool 1$m (Vbool ok_orig))
                                                          with "[$Hoko Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hsc2 Hkst Hcore Hheur Hdb Hwatch Hocc Hext Hlit Hku0 Hv Hmv Helv Hvalv Hne Hei Hone Hneg Hu_l Hcz Hokc HQ]");
                                                  [reflexivity | reflexivity | intros ?; apply wp_op_local_bool_only; reflexivity |].
                                                iIntros (rp) "Hoko Hrp".
                                                iApply (Kdel_bool_elim oko_p _); [exact Logic.I | iFrame "Hoko"].
                                                iApply (Kdel_bool_elim okc_p _); [exact Logic.I | iFrame "Hokc"].
                                                iApply (Kdel_int_elim cz_p _); [exact Logic.I | iFrame "Hcz"].
                                                iApply (Kdel_int_elim u_p _); [exact Logic.I | iFrame "Hu_l"].
                                                iApply (Kdel_int_elim neg_p _); [exact Logic.I | iFrame "Hneg"].
                                                iApply (Kdel_int_elim one_p _); [exact Logic.I | iFrame "Hone"].
                                                iApply (Kdel_int_elim ei_p _); [exact Logic.I | iFrame "Hei"].
                                                iApply (Kdel_int_elim ne_p _); [exact Logic.I | iFrame "Hne"].
                                                iApply (Kdel_int_elim valv_p _); [exact Logic.I | iFrame "Hvalv"].
                                                iApply (Kdel_int_elim elv_p _); [exact Logic.I | iFrame "Helv"].
                                                iApply (Kdel_int_elim mv_p _); [exact Logic.I | iFrame "Hmv"].
                                                iApply (Kdel_int_elim v_p _); [exact Logic.I | iFrame "Hv"].
                                                iApply (Kdel_bool_elim ku0_p _); [exact Logic.I | iFrame "Hku0"]; iApply Kmeth_val_ret.
                                                iApply ("HQ" $! rp ok_orig idt2 with "[%] [$Hst $Hk $Hvc $Hpu $Hac $Hal $Horig $Hprot $Hqry $Hsc2 $Hkst $Hcore $Hheur $Hdb $Hwatch $Hocc $Hext] Hlit Hrp");
                                                  [|iPureIntro; exact Hinv2].
                                                refine (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl _))))).
                                                intros Hoko_t.
                                                pose proof (Hok_orig Hoko_t) as Horig2.
                                                pose proof (proj1 (flippable_lit_idle_sound F_Added C_pending CB_pending idt bphs2 lit
                                                                     (model_of_ext N e) Hinv Hlnz_b Hv_bnd Hpu_f Hku_f Hel0 Ha0
                                                                     (fun _ => eq_refl) Hag2 Hstk_disj Hcand2 Horig2)) as Hpost_flip.
                                                exact (conj Hlnz_b (conj Hv_bnd (conj Hpu_f (conj Hku_f (conj Hel0 (conj Ha0 (conj Hstk_disj Hpost_flip))))))).
  Qed.

  (** 6.2 `IncrementalKernel::flip_lit(int lit)` on `inc_idleR`: *)
  Theorem wp_inc_flip_lit
      (this lit_p : ptr) (ql : Qp)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (lit : Z) (Q : ptr -> epred) :
    -2147483647 <= lit <= 2147483647 ->
    inc_idleR this 1 F_Added C_pending CB_pending idt **
    lit_p |-> primR Tint ql$m (Vint lit) **
    (Forall (rp : ptr) (res : bool) (idt' : IncData),
       let N := idt.(id_kd).(kd_core).(kc_max_var) in
       let v := SatModel.lit_var lit in
       let M_old := model_of_ext N idt.(id_kd).(kd_ext) in
       let M_new := model_of_ext idt'.(id_kd).(kd_core).(kc_max_var) idt'.(id_kd).(kd_ext) in
       [| idt'.(id_ctrl)  = idt.(id_ctrl) /\
          idt'.(id_orig)  = idt.(id_orig) /\
          idt'.(id_prot)  = idt.(id_prot) /\
          idt'.(id_query) = idt.(id_query) /\
          idt'.(id_kd).(kd_core) = idt.(id_kd).(kd_core) /\
          idt'.(id_kd).(kd_heur) = idt.(id_kd).(kd_heur) /\
          idt'.(id_kd).(kd_db)   = idt.(id_kd).(kd_db) /\
          stk_of_ext idt'.(id_kd).(kd_ext) = stk_of_ext idt.(id_kd).(kd_ext) /\
          (forall u : Z,
             M_new u = (if res then AdvancedInprocModel.flip_var M_old v else M_old) u) /\
          (res = true ->
             lit <> 0 /\
             1 <= v <= N /\
             List.Forall (fun wc => SatModel.lit_var (fst wc) <> v /\
                                    List.Forall (fun l => SatModel.lit_var l <> v) (snd wc))
                         (stk_of_ext idt.(id_kd).(kd_ext)) /\
             inc_solve_post_state F_Added
               (assump_list_of idt'.(id_query))
               (opt_constraint_of idt'.(id_query))
               10 M_new
               (failed_fn_of N idt'.(id_query))
               idt'.(id_query).(iq_failed_con)) |] -*
       inc_idleR this 1 F_Added C_pending CB_pending idt' -*
       lit_p |-> primR Tint ql$m (Vint lit) -*
       rp |-> primR Tbool 1$m (Vbool res) -*
       Q rp)
    |-- wp_method inc_tu m_inc_flip_lit [this; lit_p] Q.
  Proof.
    intros Hlit_abs.
    assert (Hm1_ib : int_bound (-1)) by (unfold int_bound; lia).
    unfold m_inc_flip_lit.
    apply wp_method_block1 with (ak1 := AKInt lit); [reflexivity|].
    iIntros "(#Hmod & ([Hraw %Hinv] & Hlit & HQ))".
    iEval (unfold inc_rawR) in "Hraw".
    iDestruct "Hraw" as "(Hst & Hctrl & Horig & Hprot & Hqry & Hsc & Hkraw)".
    set (N := idt.(id_kd).(kd_core).(kc_max_var)).
    set (v := SatModel.lit_var lit).
    set (M_old := model_of_ext N idt.(id_kd).(kd_ext)).
    (* `bool ok = flippable_lit(lit);` *)
    iApply (wp_decl_inc_mcall1_var_bool _ "ok"%pstring fn_inc_flippable_lit m_inc_flippable_lit "lit"%pstring _ _
              this lit_p 1 ql lit
              (incCtrlR this 1 idt.(id_ctrl) ** incOrigR this 1 idt.(id_orig) **
               incProtR this 1 idt.(id_prot) ** incQueryR this 1 idt.(id_query) **
               incScratchR this 1 idt.(id_scratch) ** kernel_rawR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd))
              (fun ok =>
                 Exists idt1 : IncData,
                   [| idt1.(id_ctrl)  = idt.(id_ctrl) /\
                      idt1.(id_orig)  = idt.(id_orig) /\
                      idt1.(id_prot)  = idt.(id_prot) /\
                      idt1.(id_query) = idt.(id_query) /\
                      idt1.(id_kd)    = idt.(id_kd) /\
                      (ok = true ->
                         lit <> 0 /\ 1 <= v <= N /\
                         List.Forall (fun wc => SatModel.lit_var (fst wc) <> v /\
                                                List.Forall (fun l => SatModel.lit_var l <> v) (snd wc))
                                     (stk_of_ext idt.(id_kd).(kd_ext)) /\
                         inc_solve_post_state F_Added (assump_list_of idt.(id_query))
                           (opt_constraint_of idt.(id_query)) 10 (AdvancedInprocModel.flip_var M_old v)
                           (failed_fn_of N idt.(id_query)) idt.(id_query).(iq_failed_con)) |] **
                   inc_idleR this 1 F_Added C_pending CB_pending idt1)%I
              with "[$Hmod $Hst $Hlit $Hctrl $Horig $Hprot $Hqry $Hsc $Hkraw HQ]");
      [discriminate | reflexivity | reflexivity | exact m_inc_flippable_lit_in_tu | reflexivity | eexists; reflexivity | |].
    - intros p1 Qm; iIntros "(Hst & Hp1 & (Hlit & Hctrl & Horig & Hprot & Hqry & Hsc & Hkraw) & HQm)".
      iApply (wp_inc_flippable_lit this p1 1 F_Added C_pending CB_pending idt lit Qm Hlit_abs
                with "[$Hst $Hctrl $Horig $Hprot $Hqry $Hsc $Hkraw $Hp1 Hlit HQm]").
        iSplitR; [iPureIntro; exact Hinv|].
      iIntros (rp res idt1 Hp1) "Hidle1 Hp1 Hrp".
      destruct Hp1 as (Hc1 & Ho1 & Hpr1 & Hq1 & Hkd1 & Hres_t).
      iApply ("HQm" $! rp res with "Hp1 [$Hlit $Hidle1] Hrp"); iPureIntro.
      refine (conj Hc1 (conj Ho1 (conj Hpr1 (conj Hq1 (conj Hkd1 _))))).
      intros Ht; destruct (Hres_t Ht) as (Hnz & Hvb & _ & _ & _ & _ & Hdisj & Hpost).
      exact (conj Hnz (conj Hvb (conj Hdisj Hpost))).
    - iIntros (ok_p ok) "Hlit (%idt1 & (%Hc1 & %Ho1 & %Hpr1 & %Hq1 & %Hkd1 & %Hok_t) & [Hraw1 %Hinv1]) Hok".
      (* `if (ok) { int one = 1; int neg_one = -1; int v = k->abs_lit(lit); int cur_z = k->model_vals_buf[v]; ... } return ok;` *)
      iApply (wp_block_if_then_r inc_tu _ _ _ _ _ ok
                (ok_p |-> primR Tbool 1$m (Vbool ok))
                with "[$Hok Hraw1 Hlit HQ]");
        [intros ?; apply wp_op_local_bool_only; reflexivity |].
      iSplit.
      + iIntros (Hok_true) "Hok"; subst ok.
        destruct (Hok_t eq_refl) as (Hlnz & Hv_bnd & Hdisj & Hpost).
        pose proof (kinv_ext _ _ (iii_kernel _ _ _ _ Hinv1)) as Hewf1; rewrite Hkd1 in Hewf1; fold N in Hewf1.
        pose proof (ewf_len_mvals _ _ Hewf1) as Hlmvals_len.
        destruct (lookup_lt_is_Some_2 idt.(id_kd).(kd_ext).(l_mvals) (Z.to_nat v)) as [cur_z Hcz_lk]; [lia|].
        assert (Hcz_eq : z_nth idt.(id_kd).(kd_ext).(l_mvals) v 1 = cur_z)
          by exact (z_nth_lookup _ v 1 cur_z ltac:(lia) Hcz_lk).
        pose proof (proj2 (ewf_ib_mvals _ _ Hewf1) v Hv_bnd) as Hcz_pm; rewrite Hcz_eq in Hcz_pm.
        assert (Hcz_ib : int_bound cur_z) by (unfold int_bound; destruct Hcz_pm as [-> | ->]; lia).
        iAssert (inc_rawR this 1 (idt_set_scratch_idle idt idt1.(id_scratch))) with "[Hraw1]" as "Hraw1";
          [unfold inc_rawR, idt_set_scratch_idle; simpl; rewrite -Hc1 -Ho1 -Hpr1 -Hq1 -Hkd1; iExact "Hraw1"|].
        iEval (unfold inc_rawR, incCtrlR, kernel_rawR, extR, idt_set_scratch_idle; simpl) in "Hraw1".
        iDestruct "Hraw1" as "(Hst & (Hk & Hctrl_r) & Horig & Hprot & Hqry & Hsc1 & (Hkst & Hcore & Hheur & Hdb & Hwatch & Hocc & (Hne_f & Hecap_f & Hnel_f & Helcap_f & Hpmvals & Hpewits & Hpeoffs & Hpeszs & Hpelits & Hlmvals & Hlewits & Hleoffs & Hleszs & Hlelits)))".
        iApply (wp_decl_int_const inc_tu _ "one"%pstring); [exact int_bound_1|]; iIntros (one_p) "Hone".
        iApply (wp_decl_int_neg_const inc_tu _ "neg_one"%pstring); [exact int_bound_1 | exact Hm1_ib |]; iIntros (neg_p) "Hneg".
        iStep wp_decl_k_abs_lit with "Hmod Hk Hst Hkst Hlit";
          [discriminate | reflexivity | reflexivity | exact Hlit_abs |]; iIntros (v_p) "Hk Hst Hkst Hlit Hv".
        change (Z.abs lit) with v.
        iStep wp_decl_k_arr_var with "Hk Hst Hkst Hpmvals Hlmvals Hv";
          [discriminate | reflexivity | reflexivity | lia | exact Hcz_lk |]; iIntros (cz_p) "Hk Hst Hkst Hpmvals Hlmvals Hv Hcz".
        set (new_mz := if 0 <=? cur_z then -1 else 1).
        set (idt' := idt_flip_mval idt1 v new_mz).
        assert (Hinv'_mod : IncIdleInv F_Added C_pending CB_pending idt' /\
                            (forall u : Z, model_of_ext N idt'.(id_kd).(kd_ext) u =
                                           AdvancedInprocModel.flip_var M_old v u)).
        { pose proof (idle_flip_mval_preserves_inv F_Added C_pending CB_pending idt1 v Hinv1 ltac:(rewrite Hkd1; exact Hv_bnd)) as [Hi Hm_eq].
          unfold idt'; rewrite Hkd1 Hcz_eq in Hi Hm_eq.
          exact (conj Hi Hm_eq). }
        destruct Hinv'_mod as [Hinv' Hm_new_eq].
        iAssert (this |-> structR inc_cls 1$m -*
                 this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) -*
                 idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m -*
                 idt.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "model_vals_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt.(id_kd).(kd_ext).(p_mvals)) -*
                 int_arrR 1 idt.(id_kd).(kd_ext).(p_mvals) (<[Z.to_nat v := new_mz]> idt.(id_kd).(kd_ext).(l_mvals)) -*
                 one_p |-> primR Tint 1$m (Vint 1) -*
                 neg_p |-> primR Tint 1$m (Vint (-1)) -*
                 v_p   |-> primR Tint 1$m (Vint v) -*
                 cz_p  |-> primR Tint 1$m (Vint cur_z) -*
                 wp_block inc_tu _ [] _)
          with "[Hctrl_r Horig Hprot Hqry Hsc1 Hcore Hheur Hdb Hwatch Hocc Hne_f Hecap_f Hnel_f Helcap_f Hpewits Hpeoffs Hpeszs Hpelits Hlewits Hleoffs Hleszs Hlelits Hlit Hok HQ]"
          as "Hfinish_flip"; last first.
        * iApply (wp_block_if_seq_r inc_tu _ _ _ _ [] _ (bool_decide (cur_z >= 0))
                    (cz_p |-> primR Tint 1$m (Vint cur_z))
                    with "[$Hcz Hst Hk Hkst Hpmvals Hlmvals Hone Hneg Hv Hfinish_flip]");
            [intros ?; apply (wp_cmp_local_const inc_tu _ Bge "cur_z"%pstring cz_p 1 cur_z 0);
               [reflexivity | exact Hcz_ib | exact int_bound_0 | solve_cmp] |].
          iSplit.
          -- iIntros (Hcz_ge) "Hcz"; apply bool_decide_eq_true in Hcz_ge.
             iStep sl_wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hpmvals Hlmvals Hv Hneg";
               [reflexivity | reflexivity | reflexivity | lia | exact Hcz_lk |]; iIntros "Hk Hst Hkst Hpmvals Hlmvals Hv Hneg".
             iApply wp_block_nil; iApply Kseq_elim_normal.
             assert (Hnmz : new_mz = -1) by (unfold new_mz; replace (0 <=? cur_z) with true by lia; reflexivity).
             iAssert (int_arrR 1 idt.(id_kd).(kd_ext).(p_mvals) (<[Z.to_nat v := new_mz]> idt.(id_kd).(kd_ext).(l_mvals)))
               with "[Hlmvals]" as "Hlmvals"; [rewrite Hnmz; iExact "Hlmvals"|].
             iApply ("Hfinish_flip" with "Hst Hk Hkst Hpmvals Hlmvals Hone Hneg Hv Hcz").
          -- iIntros (Hcz_lt) "Hcz"; apply bool_decide_eq_false in Hcz_lt.
             iStep sl_wp_stmt_set_k_arr_vars_inc with "Hk Hst Hkst Hpmvals Hlmvals Hv Hone";
               [reflexivity | reflexivity | reflexivity | lia | exact Hcz_lk |]; iIntros "Hk Hst Hkst Hpmvals Hlmvals Hv Hone".
             iApply wp_block_nil; iApply Kseq_elim_normal.
             assert (Hnmz : new_mz = 1) by (unfold new_mz; replace (0 <=? cur_z) with false by lia; reflexivity).
             iAssert (int_arrR 1 idt.(id_kd).(kd_ext).(p_mvals) (<[Z.to_nat v := new_mz]> idt.(id_kd).(kd_ext).(l_mvals)))
               with "[Hlmvals]" as "Hlmvals"; [rewrite Hnmz; iExact "Hlmvals"|].
             iApply ("Hfinish_flip" with "Hst Hk Hkst Hpmvals Hlmvals Hone Hneg Hv Hcz").
        * iIntros "Hst Hk Hkst Hpmvals Hlmvals Hone Hneg Hv Hcz".
          iApply wp_block_nil.
          iApply (Kdel_int_elim cz_p _); [exact Logic.I | iFrame "Hcz"].
          iApply (Kdel_int_elim v_p _); [exact Logic.I | iFrame "Hv"].
          iApply (Kdel_int_elim neg_p _); [exact Logic.I | iFrame "Hneg"].
          iApply (Kdel_int_elim one_p _); [exact Logic.I | iFrame "Hone"].
          iApply Kseq_elim_normal.
          iApply (wp_block_return_bool_r inc_tu _ _ _ _ true (ok_p |-> primR Tbool 1$m (Vbool true))
                    with "[$Hok Hst Hk Hctrl_r Horig Hprot Hqry Hsc1 Hkst Hcore Hheur Hdb Hwatch Hocc Hne_f Hecap_f Hnel_f Helcap_f Hpmvals Hpewits Hpeoffs Hpeszs Hpelits Hlmvals Hlewits Hleoffs Hleszs Hlelits Hlit HQ]");
            [reflexivity | reflexivity | intros ?; apply wp_op_local_bool_only; reflexivity |].
          iIntros (rp) "Hok Hrp".
          iApply (Kdel_bool_elim ok_p _); [exact Logic.I | iFrame "Hok"]; iApply Kmeth_val_ret.
          iAssert (inc_idleR this 1 F_Added C_pending CB_pending idt')
            with "[Hst Hk Hctrl_r Horig Hprot Hqry Hsc1 Hkst Hcore Hheur Hdb Hwatch Hocc Hne_f Hecap_f Hnel_f Helcap_f Hpmvals Hpewits Hpeoffs Hpeszs Hpelits Hlmvals Hlewits Hleoffs Hleszs Hlelits]"
            as "Hidle'".
          { unfold inc_idleR; iSplitR ""; [|iPureIntro; exact Hinv'].
            unfold inc_rawR, incCtrlR, kernel_rawR, extR, idt', idt_flip_mval; simpl.
            rewrite Hc1 Ho1 Hpr1 Hq1 Hkd1; simpl.
            iFrame "Hst Hk Hctrl_r Horig Hprot Hqry Hsc1 Hkst Hcore Hheur Hdb Hwatch Hocc Hne_f Hecap_f Hnel_f Helcap_f Hpmvals Hpewits Hpeoffs Hpeszs Hpelits Hlmvals Hlewits Hleoffs Hleszs Hlelits". }
          iApply ("HQ" $! rp true idt' with "[%] Hidle' Hlit Hrp").
          unfold idt', idt_flip_mval in Hm_new_eq |- *; simpl in Hm_new_eq |- *.
          rewrite Hc1 Ho1 Hpr1 Hq1 Hkd1; rewrite Hkd1 in Hm_new_eq; simpl.
          refine (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                   (conj eq_refl (conj eq_refl (conj eq_refl (conj Hm_new_eq _))))))))).
          intros _.
          refine (conj Hlnz (conj Hv_bnd (conj Hdisj _))).
          destruct Hpost as [[_ [Hsat_full [Hs_F [Hs_A Hs_C]]]] | [Hbad _]]; [|lia].
          left; refine (conj eq_refl (conj Hsat_full (conj _ (conj _ _)))).
          -- unfold SatModel.sat_cnf in Hs_F |- *; rewrite List.Forall_forall in Hs_F; apply List.Forall_forall.
             intros cl Hcl; apply (proj2 (AdvancedInprocModel.sat_clause_agree _ _ cl (fun l _ => Hm_new_eq (SatModel.lit_var l))) (Hs_F cl Hcl)).
          -- intros a Ha; rewrite (AdvancedInprocModel.eval_lit_agree _ _ a (Hm_new_eq (SatModel.lit_var a))); exact (Hs_A a Ha).
          -- destruct (opt_constraint_of idt.(id_query)) as [cl|]; [|exact Logic.I].
             exact (proj2 (AdvancedInprocModel.sat_clause_agree _ _ cl (fun l _ => Hm_new_eq (SatModel.lit_var l))) Hs_C).
      + (* `ok = false` -> `return false;` *)
        iIntros (Hok_false) "Hok"; subst ok.
        iApply (wp_block_return_bool_r inc_tu _ _ _ _ false (ok_p |-> primR Tbool 1$m (Vbool false))
                  with "[$Hok Hraw1 Hlit HQ]");
          [reflexivity | reflexivity | intros ?; apply wp_op_local_bool_only; reflexivity |].
        iIntros (rp) "Hok Hrp".
        iApply (Kdel_bool_elim ok_p _); [exact Logic.I | iFrame "Hok"]; iApply Kmeth_val_ret.
        iApply ("HQ" $! rp false idt1 with "[%] [$Hraw1] Hlit Hrp");
          [|iPureIntro; exact Hinv1].
        rewrite Hc1 Ho1 Hpr1 Hq1 Hkd1.
        refine (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                 (conj eq_refl (conj eq_refl (conj eq_refl (conj (fun _ => eq_refl) (fun Hbad => _))))))))) ); discriminate.
  Qed.

  (** 6.3 Layer-1 `IncrementalCdclSolverRep` (`inc_solverR`) specification of `flippable_lit(int)`: *)
  Theorem wp_inc_flippable_lit_rep
      (this lit_p : ptr) (ql : Qp)
      (F_Added : SatModel.cnf) (A_cur : list SatModel.lit)
      (C_opt : option SatModel.clause) (frozen_fn : SatModel.var -> bool)
      (M_ext : SatModel.valuation) (failed_fn : SatModel.lit -> bool)
      (failed_con : bool) (lit : Z) (Q : ptr -> epred) :
    -2147483647 <= lit <= 2147483647 ->
    this |-> inc_solverR 1 F_Added A_cur C_opt frozen_fn M_ext failed_fn failed_con **
    lit_p |-> primR Tint ql$m (Vint lit) **
    (Forall (rp : ptr) (res : bool),
       [| res = true ->
          lit <> 0 /\
          inc_solve_post_state F_Added A_cur C_opt 10
            (AdvancedInprocModel.flip_var M_ext (SatModel.lit_var lit))
            failed_fn failed_con |] -*
       this |-> inc_solverR 1 F_Added A_cur C_opt frozen_fn M_ext failed_fn failed_con -*
       lit_p |-> primR Tint ql$m (Vint lit) -*
       rp |-> primR Tbool 1$m (Vbool res) -*
       Q rp)
    |-- wp_method inc_tu m_inc_flippable_lit [this; lit_p] Q.
  Proof.
    intros Hlit. iIntros "(Hrep & Hlit & HQ)".
    iDestruct (cadical_inc_kernelR_to_idleR with "Hrep") as (idt Cp CBp) "[Hidle %Hm]".
    pose proof Hm as (_ & Ha_eq & Hco_eq & Hfr_eq & Hm_eq & Hff_eq & Hfc_eq).
    iApply (wp_inc_flippable_lit this lit_p ql F_Added Cp CBp idt lit Q Hlit
              with "[$Hidle $Hlit HQ]").
    iIntros (rp res idt' (Hc' & Ho' & Hp' & Hq' & Hkd' & Hres_t)) "[Hraw' %Hinv'] Hlit Hrp".
    assert (Hm' : IncMatchesAbstract F_Added A_cur C_opt frozen_fn M_ext failed_fn failed_con Cp CBp idt').
    { unfold IncMatchesAbstract; rewrite Hkd' Hp' Hq'.
      exact (conj Hinv' (conj Ha_eq (conj Hco_eq (conj Hfr_eq (conj Hm_eq (conj Hff_eq Hfc_eq)))))). }
    iAssert (inc_idleR this 1 F_Added Cp CBp idt') with "[Hraw']" as "Hidle'";
      [iFrame "Hraw'"; iPureIntro; exact Hinv'|].
    iDestruct (idleR_to_cadical_inc_kernelR _ _ _ _ _ _ _ _ _ _ _ _ Hm' with "Hidle'") as "Hrep".
    iApply ("HQ" $! rp res with "[%] Hrep Hlit Hrp").
    intros Ht.
    destruct (Hres_t Ht) as (Hnz & Hvb & _ & _ & _ & _ & _ & Hpost0).
    split; [exact Hnz|].
    set (v := SatModel.lit_var lit) in *.
    assert (Hflip_pt : forall u : Z,
      AdvancedInprocModel.flip_var M_ext v u =
      AdvancedInprocModel.flip_var (model_of_ext idt.(id_kd).(kd_core).(kc_max_var) idt.(id_kd).(kd_ext)) v u).
    { intros u; unfold AdvancedInprocModel.flip_var; rewrite !Hm_eq; reflexivity. }
    rewrite Ha_eq Hco_eq Hfc_eq.
    destruct Hpost0 as [[_ [Hsat_full [Hs_F [Hs_A Hs_C]]]] | [Hbad _]]; [|lia].
    left; refine (conj eq_refl (conj Hsat_full (conj _ (conj _ _)))).
    - unfold SatModel.sat_cnf in Hs_F |- *; rewrite List.Forall_forall in Hs_F; apply List.Forall_forall.
      intros cl Hcl; exact (proj2 (AdvancedInprocModel.sat_clause_agree _ _ cl (fun l _ => Hflip_pt (SatModel.lit_var l))) (Hs_F cl Hcl)).
    - intros a Ha; rewrite (AdvancedInprocModel.eval_lit_agree _ _ a (Hflip_pt (SatModel.lit_var a))); exact (Hs_A a Ha).
    - destruct (opt_constraint_of idt.(id_query)) as [cl|]; [|exact Logic.I].
      exact (proj2 (AdvancedInprocModel.sat_clause_agree _ _ cl (fun l _ => Hflip_pt (SatModel.lit_var l))) Hs_C).
  Qed.

  (** 6.4 Layer-1 `IncrementalCdclSolverRep` (`inc_solverR`) specification of `flip_lit(int)`: *)
  Theorem wp_inc_flip_lit_rep
      (this lit_p : ptr) (ql : Qp)
      (F_Added : SatModel.cnf) (A_cur : list SatModel.lit)
      (C_opt : option SatModel.clause) (frozen_fn : SatModel.var -> bool)
      (M_ext : SatModel.valuation) (failed_fn : SatModel.lit -> bool)
      (failed_con : bool) (lit : Z) (Q : ptr -> epred) :
    -2147483647 <= lit <= 2147483647 ->
    this |-> inc_solverR 1 F_Added A_cur C_opt frozen_fn M_ext failed_fn failed_con **
    lit_p |-> primR Tint ql$m (Vint lit) **
    (Forall (rp : ptr) (res : bool),
       let M_ext' := if res then AdvancedInprocModel.flip_var M_ext (SatModel.lit_var lit) else M_ext in
       [| (res = true ->
             lit <> 0 /\
             inc_solve_post_state F_Added A_cur C_opt 10 M_ext' failed_fn failed_con) /\
          (inc_solve_post_state F_Added A_cur C_opt 10 M_ext failed_fn failed_con ->
             inc_solve_post_state F_Added A_cur C_opt 10 M_ext' failed_fn failed_con) |] -*
       this |-> inc_solverR 1 F_Added A_cur C_opt frozen_fn M_ext' failed_fn failed_con -*
       lit_p |-> primR Tint ql$m (Vint lit) -*
       rp |-> primR Tbool 1$m (Vbool res) -*
       Q rp)
    |-- wp_method inc_tu m_inc_flip_lit [this; lit_p] Q.
  Proof.
    intros Hlit. iIntros "(Hrep & Hlit & HQ)".
    iDestruct (cadical_inc_kernelR_to_idleR with "Hrep") as (idt Cp CBp) "[Hidle %Hm]".
    pose proof Hm as (_ & Ha_eq & Hco_eq & Hfr_eq & Hm_eq & Hff_eq & Hfc_eq).
    iApply (wp_inc_flip_lit this lit_p ql F_Added Cp CBp idt lit Q Hlit
              with "[$Hidle $Hlit HQ]").
    iIntros (rp res idt' (Hc' & Ho' & Hp' & Hq' & Hcore' & Hheur' & Hdb' & Hstk' & Hmod' & Hres_t))
      "[Hraw' %Hinv'] Hlit Hrp".
    set (v := SatModel.lit_var lit).
    set (M_ext' := if res then AdvancedInprocModel.flip_var M_ext v else M_ext).
    assert (Hm'_pt : forall u : Z,
      M_ext' u = model_of_ext idt'.(id_kd).(kd_core).(kc_max_var) idt'.(id_kd).(kd_ext) u).
    { intros u; rewrite (Hmod' u); unfold M_ext', v.
      destruct res; [unfold AdvancedInprocModel.flip_var; rewrite !Hm_eq; reflexivity | exact (Hm_eq u)]. }
    assert (Hm' : IncMatchesAbstract F_Added A_cur C_opt frozen_fn M_ext' failed_fn failed_con Cp CBp idt').
    { unfold IncMatchesAbstract.
      assert (HN' : idt'.(id_kd).(kd_core).(kc_max_var) = idt.(id_kd).(kd_core).(kc_max_var))
        by (rewrite Hcore'; reflexivity).
      rewrite HN' Hp' Hq'.
      refine (conj Hinv' (conj Ha_eq (conj Hco_eq (conj Hfr_eq (conj _ (conj Hff_eq Hfc_eq)))))).
      intros u; rewrite -HN'; exact (Hm'_pt u). }
    iAssert (inc_idleR this 1 F_Added Cp CBp idt') with "[Hraw']" as "Hidle'";
      [iFrame "Hraw'"; iPureIntro; exact Hinv'|].
    iDestruct (idleR_to_cadical_inc_kernelR _ _ _ _ _ _ _ _ _ _ _ _ Hm' with "Hidle'") as "Hrep".
    iApply ("HQ" $! rp res with "[%] Hrep Hlit Hrp").
    assert (Htrue_post : res = true ->
      lit <> 0 /\ inc_solve_post_state F_Added A_cur C_opt 10 M_ext' failed_fn failed_con).
    { intros Ht; destruct (Hres_t Ht) as (Hnz & _ & _ & Hpost0).
      rewrite Hq' in Hpost0.
      split; [exact Hnz|].
      rewrite Ha_eq Hco_eq Hfc_eq.
      destruct Hpost0 as [[_ [Hsat_full [Hs_F [Hs_A Hs_C]]]] | [Hbad _]]; [|lia].
      left; refine (conj eq_refl (conj Hsat_full (conj _ (conj _ _)))).
      - unfold SatModel.sat_cnf in Hs_F |- *; rewrite List.Forall_forall in Hs_F; apply List.Forall_forall.
        intros cl Hcl; exact (proj2 (AdvancedInprocModel.sat_clause_agree _ _ cl (fun l _ => Hm'_pt (SatModel.lit_var l))) (Hs_F cl Hcl)).
      - intros a Ha; rewrite (AdvancedInprocModel.eval_lit_agree _ _ a (Hm'_pt (SatModel.lit_var a))); exact (Hs_A a Ha).
      - destruct (opt_constraint_of idt.(id_query)) as [cl|]; [|exact Logic.I].
        exact (proj2 (AdvancedInprocModel.sat_clause_agree _ _ cl (fun l _ => Hm'_pt (SatModel.lit_var l))) Hs_C). }
    split; [exact Htrue_post|].
    intros Hpre_post.
    destruct res; [exact (proj2 (Htrue_post eq_refl)) | exact Hpre_post].
  Qed.

End SearchLocalSteppers.
