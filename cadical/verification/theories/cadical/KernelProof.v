(*
 * Layer 3: Unconditional End-to-End BRiCk Proof of CaDiCaL's C++ Solver Kernel
 *          (`KernelProof.v`)
 *
 * Verifies the top-level C++ solver entry point `CaDiCaL::CdclKernel::solve()`
 * and its scalar inline helpers (`kernel_abs`, `kernel_lit_index`,
 * `kernel_result_code`) directly against the Clang/`cpp2v`-generated C++17 AST
 * `cadical_core_cpp.source` with:
 *   - ZERO `Admitted`,
 *   - ZERO custom `Axiom` / `Parameter`,
 *   - ZERO `iLöb` (total termination of `while (!this->unsat)` proved by
 *     structural `nat` induction on `wp_block_while_fuel` using the global
 *     lexicographic fuel `kernel_solver_fuel` from `TerminationModel.v`), and
 *   - ZERO assumed `*_spec` contracts (`cdcl_preprocess_call_spec`,
 *     `cdcl_inproc_loop_body_spec`, and `InprocPassSuiteSpec` are completely
 *     eliminated — every callee is linked directly via `denoteModule`!).
 *
 * Main Exports:
 *   1. Baseline pure-CDCL Layer-1 instance (`cadical_solver_rep : CdclSolverRep`),
 *      plus full re-exports of the flat-arena 6-bundle state and Layer-1
 *      inprocessing representation (`cadical_inproc_kernelR`,
 *      `cadical_inproc_solver_rep`, `cadical_kernel_heap_model_sound` from
 *      `KernelArena.v`), `wp_kernel_all_assigned` (`TrailProof.v`), and
 *      `wp_kernel_preprocess` / `wp_kernel_inprocess` (`InprocProof.v`).
 *   2. Machine-checked `vm_compute` AST identities against
 *      `cadical_core_cpp.source` for `kernel_abs`, `kernel_lit_index`,
 *      `kernel_result_code`, `CdclKernel::all_assigned`,
 *      `CdclKernel::model_lit`, `CdclKernel::preprocess`,
 *      `CdclKernel::inprocess`, and `CdclKernel::solve`.
 *   3. Unconditional BRiCk `wp_func` / `wp_method` specifications:
 *      - `wp_kernel_result_code`        (`CaDiCaL::kernel_result_code(bool)`)
 *      - `wp_kernel_abs`                (`CaDiCaL::kernel_abs(int)`)
 *      - `wp_kernel_lit_index`          (`CaDiCaL::kernel_lit_index(int)`)
 *      - `wp_kernel_solve_already_unsat`(`CdclKernel::solve()` root UNSAT)
 *      - `wp_m_solve`                   (`CdclKernel::solve()` over `kernel_stateR`)
 *      - `wp_kernel_solve_end_to_end`   (`CdclKernel::solve()` over
 *                                        `cadical_inproc_kernelR` — 100%
 *                                        unconditional total-correctness proof!)
 *   4. Layer-1 corollaries `cadical_kernel_sat_model_sound` and
 *      `cadical_kernel_unsat_sound`.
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
  CoreIfaces VariantSoundness KernelIface InprocessingIface.
From CaDiCaLVerif.ast Require Import cadical_core_cpp.
From CaDiCaLVerif.cadical Require Import
  VarWatchProof ClauseProof QueueProof.
From CaDiCaLVerif.cadical Require Export
  BrickTac KernelArena TrailProof ArenaExtendProof CdclCoreProof InprocProof.

Open Scope Z_scope.

(* ========================================================================== *)
(** ** 1. Pure Global Invariant & Fuel Lemmas for `CdclKernel::solve()`       *)
(* ========================================================================== *)

Definition heur_inc_conflicts (h : HeurData) : HeurData :=
  {| kh_conflicts     := if h.(kh_conflicts) <? 1000000000
                         then h.(kh_conflicts) + 1
                         else h.(kh_conflicts);
     kh_restart_idx   := h.(kh_restart_idx);
     kh_next_restart  := h.(kh_next_restart);
     kh_next_reduce   := h.(kh_next_reduce);
     kh_next_inprobe  := h.(kh_next_inprobe);
     kh_restarts_rem  := h.(kh_restarts_rem);
     kh_bump_tick     := h.(kh_bump_tick);
     kh_stamp_counter := h.(kh_stamp_counter);
     p_vseen  := h.(p_vseen);  l_vseen  := h.(l_vseen);
     p_vact   := h.(p_vact);   l_vact   := h.(l_vact);
     p_lstamp := h.(p_lstamp); l_lstamp := h.(l_lstamp);
     p_learnt := h.(p_learnt); l_learnt := h.(l_learnt) |}.

Lemma heur_inc_conflict_counters_preserves_inv_and_fuel
    (F_orig : SatModel.cnf) (kd : KernelData) :
  KernelInv F_orig kd ->
  let kd' := {| kd_core  := kd.(kd_core);
                kd_heur  := heur_inc_conflicts kd.(kd_heur);
                kd_db    := kd.(kd_db);
                kd_watch := kd.(kd_watch);
                kd_occ   := kd.(kd_occ);
                kd_ext   := kd.(kd_ext) |} in
  KernelInv F_orig kd' /\ kernel_solver_fuel kd' = kernel_solver_fuel kd.
Proof.
  intros Hinv kd'.
  pose proof (kinv_heur F_orig kd Hinv) as Hhwf.
  pose proof (hwf_confl_bnd _ _ Hhwf) as Hcf_b.
  split; [|reflexivity].
  constructor; simpl;
    [exact (kinv_core F_orig kd Hinv) | |
     exact (kinv_db F_orig kd Hinv) |
     exact (kinv_watch F_orig kd Hinv) |
     exact (kinv_occ F_orig kd Hinv) |
     exact (kinv_ext F_orig kd Hinv) |
     destruct (kinv_sem F_orig kd Hinv) as [Hku Hka]; constructor; [exact Hku | exact Hka]].
  constructor; simpl;
    [destruct (Z.ltb_spec (kh_conflicts (kd_heur kd)) 1000000000); lia |
     exact (hwf_ridx_bnd _ _ Hhwf) |
     exact (hwf_nres_bnd _ _ Hhwf) |
     exact (hwf_nred_bnd _ _ Hhwf) |
     exact (hwf_ninp_bnd _ _ Hhwf) |
     exact (hwf_rrem_bnd _ _ Hhwf) |
     exact (hwf_bump_bnd _ _ Hhwf) |
     exact (hwf_stmp_bnd _ _ Hhwf) |
     exact (hwf_len_vseen _ _ Hhwf) |
     exact (hwf_len_vact _ _ Hhwf) |
     exact (hwf_len_lstamp _ _ Hhwf) |
     exact (hwf_len_learnt _ _ Hhwf) |
     exact (hwf_vseen_zero _ _ Hhwf) |
     exact (hwf_ib_vact _ _ Hhwf) |
     exact (hwf_ib_lstamp _ _ Hhwf) |
     exact (hwf_ib_learnt _ _ Hhwf)].
Qed.

Definition heur_dec_restarts_rem (h : HeurData) : HeurData :=
  {| kh_conflicts     := h.(kh_conflicts);
     kh_restart_idx   := h.(kh_restart_idx);
     kh_next_restart  := h.(kh_next_restart);
     kh_next_reduce   := h.(kh_next_reduce);
     kh_next_inprobe  := h.(kh_next_inprobe);
     kh_restarts_rem  := h.(kh_restarts_rem) - 1;
     kh_bump_tick     := h.(kh_bump_tick);
     kh_stamp_counter := h.(kh_stamp_counter);
     p_vseen  := h.(p_vseen);  l_vseen  := h.(l_vseen);
     p_vact   := h.(p_vact);   l_vact   := h.(l_vact);
     p_lstamp := h.(p_lstamp); l_lstamp := h.(l_lstamp);
     p_learnt := h.(p_learnt); l_learnt := h.(l_learnt) |}.

Lemma heur_dec_restarts_rem_preserves_inv
    (F_orig : SatModel.cnf) (kd : KernelData) :
  KernelInv F_orig kd ->
  0 < kd.(kd_heur).(kh_restarts_rem) ->
  let kd' := {| kd_core  := kd.(kd_core);
                kd_heur  := heur_dec_restarts_rem kd.(kd_heur);
                kd_db    := kd.(kd_db);
                kd_watch := kd.(kd_watch);
                kd_occ   := kd.(kd_occ);
                kd_ext   := kd.(kd_ext) |} in
  KernelInv F_orig kd'.
Proof.
  intros Hinv Hpos kd'.
  pose proof (kinv_heur F_orig kd Hinv) as Hhwf.
  pose proof (hwf_rrem_bnd _ _ Hhwf) as Hrr_b.
  constructor; simpl;
    [exact (kinv_core F_orig kd Hinv) | |
     exact (kinv_db F_orig kd Hinv) |
     exact (kinv_watch F_orig kd Hinv) |
     exact (kinv_occ F_orig kd Hinv) |
     exact (kinv_ext F_orig kd Hinv) |
     destruct (kinv_sem F_orig kd Hinv) as [Hku Hka]; constructor; [exact Hku | exact Hka]].
  constructor; simpl;
    [exact (hwf_confl_bnd _ _ Hhwf) |
     exact (hwf_ridx_bnd _ _ Hhwf) |
     exact (hwf_nres_bnd _ _ Hhwf) |
     exact (hwf_nred_bnd _ _ Hhwf) |
     exact (hwf_ninp_bnd _ _ Hhwf) |
     lia |
     exact (hwf_bump_bnd _ _ Hhwf) |
     exact (hwf_stmp_bnd _ _ Hhwf) |
     exact (hwf_len_vseen _ _ Hhwf) |
     exact (hwf_len_vact _ _ Hhwf) |
     exact (hwf_len_lstamp _ _ Hhwf) |
     exact (hwf_len_learnt _ _ Hhwf) |
     exact (hwf_vseen_zero _ _ Hhwf) |
     exact (hwf_ib_vact _ _ Hhwf) |
     exact (hwf_ib_lstamp _ _ Hhwf) |
     exact (hwf_ib_learnt _ _ Hhwf)].
Qed.

Lemma epoch_step_fuel_lt (kd0 kd' : KernelData) :
  0 < kd0.(kd_heur).(kh_restarts_rem) ->
  kd'.(kd_core).(kc_max_var) = kd0.(kd_core).(kc_max_var) ->
  kd'.(kd_heur).(kh_restarts_rem) = kd0.(kd_heur).(kh_restarts_rem) - 1 ->
  (kernel_solver_fuel kd' < kernel_solver_fuel kd0)%nat.
Proof.
  intros Hpos Hmv Hrr.
  unfold kernel_solver_fuel.
  rewrite Hmv Hrr.
  replace (Z.to_nat (kh_restarts_rem (kd_heur kd0)))
    with (S (Z.to_nat (kh_restarts_rem (kd_heur kd0) - 1))) by lia.
  apply TerminationModel.solver_fuel_epoch_lt.
Qed.

Definition core_set_unsat (c : CoreData) : CoreData :=
  {| kc_max_var         := c.(kc_max_var);
     kc_unsat           := true;
     kc_level           := c.(kc_level);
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
     p_control := c.(p_control); l_control := c.(l_control) |}.

Lemma kernel_set_unsat_preserves_inv (F_orig : SatModel.cnf) (kd : KernelData) :
  KernelInv F_orig kd ->
  SatModel.unsatisfiable F_orig ->
  let kd' := {| kd_core  := core_set_unsat kd.(kd_core);
                kd_heur  := kd.(kd_heur);
                kd_db    := kd.(kd_db);
                kd_watch := kd.(kd_watch);
                kd_occ   := kd.(kd_occ);
                kd_ext   := kd.(kd_ext) |} in
  KernelInv F_orig kd'.
Proof.
  intros Hinv Huns kd'.
  pose proof (kinv_core F_orig kd Hinv) as Hcwf.
  constructor; simpl;
    [| exact (kinv_heur F_orig kd Hinv) |
       exact (kinv_db F_orig kd Hinv) |
       exact (kinv_watch F_orig kd Hinv) |
       exact (kinv_occ F_orig kd Hinv) |
       exact (kinv_ext F_orig kd Hinv) |].
  - constructor; simpl;
      [exact (cwf_vars_bnd _ _ Hcwf) |
       exact (cwf_lvl_bnd _ _ Hcwf) |
       exact (cwf_tsz_bnd _ _ Hcwf) |
       exact (cwf_prop_bnd _ _ Hcwf) |
       exact (cwf_elim_bnd _ _ Hcwf) |
       exact (cwf_sum_bnd _ _ Hcwf) |
       exact (cwf_len_vals _ _ Hcwf) |
       exact (cwf_len_vlevel _ _ Hcwf) |
       exact (cwf_len_vtrail _ _ Hcwf) |
       exact (cwf_len_vreason _ _ Hcwf) |
       exact (cwf_len_vphase _ _ Hcwf) |
       exact (cwf_len_velim _ _ Hcwf) |
       exact (cwf_len_trail _ _ Hcwf) |
       exact (cwf_len_control _ _ Hcwf) |
       exact (cwf_ib_vals _ _ Hcwf) |
       exact (cwf_ib_vlevel _ _ Hcwf) |
       exact (cwf_ib_vtrail _ _ Hcwf) |
       exact (cwf_ib_vreason _ _ Hcwf) |
       exact (cwf_vreason_0 _ _ Hcwf) |
       exact (cwf_ib_vphase _ _ Hcwf) |
       exact (cwf_ib_velim _ _ Hcwf) |
       exact (cwf_ib_trail _ _ Hcwf) |
       exact (cwf_ib_control _ _ Hcwf) |
       exact (cwf_vals_sym _ _ Hcwf) |
       exact (cwf_elim_count _ _ Hcwf) |
       exact (cwf_trail_entries _ _ Hcwf) |
       exact (cwf_assigned_on_trail _ _ Hcwf) |
       exact (cwf_unassigned_reason _ _ Hcwf) |
       exact (cwf_control_levels _ _ Hcwf)].
  - constructor; simpl; [intros _; exact Huns | intros Hbad; discriminate].
Qed.

Lemma kernel_extend_model_preserves_inv
    (F_orig : SatModel.cnf) (kd : KernelData) (e' : ExtData) :
  KernelInv F_orig kd ->
  ExtWF kd.(kd_core).(kc_max_var) e' ->
  stk_of_ext e' = stk_of_ext kd.(kd_ext) ->
  let kd' := {| kd_core  := kd.(kd_core);
                kd_heur  := kd.(kd_heur);
                kd_db    := kd.(kd_db);
                kd_watch := kd.(kd_watch);
                kd_occ   := kd.(kd_occ);
                kd_ext   := e' |} in
  KernelInv F_orig kd'.
Proof.
  intros Hinv Hewf' Hstk kd'.
  constructor; simpl;
    [exact (kinv_core F_orig kd Hinv) |
     exact (kinv_heur F_orig kd Hinv) |
     exact (kinv_db F_orig kd Hinv) |
     exact (kinv_watch F_orig kd Hinv) |
     exact (kinv_occ F_orig kd Hinv) |
     exact Hewf' |].
  constructor; simpl.
  - exact (ksi_unsat F_orig kd (kinv_sem F_orig kd Hinv)).
  - intros Hnu.
    destruct (ksi_active F_orig kd (kinv_sem F_orig kd Hinv) Hnu)
      as [Hpre [Hdb_ent Hreas]].
    rewrite Hstk.
    exact (conj Hpre (conj Hdb_ent Hreas)).
Qed.

Lemma active_nonfalse_implies_irred_nonfalse (db : DbData) (c : CoreData) :
  (forall cid : Z, 0 <= cid < db.(kdb_num_clauses) ->
     z_nth db.(l_cl_garb) cid 1 = 0 ->
     exists w : Z, In w (clause_of_db db cid) /\ 0 <= assign_of_core c w) ->
  forall cid : Z, clause_irred_b db cid = true ->
    exists w : Z, In w (clause_of_db db cid) /\ 0 <= assign_of_core c w.
Proof.
  intros Hall cid Hirr.
  unfold clause_irred_b, clause_active_b in Hirr.
  apply andb_true_iff in Hirr as [Hact _].
  apply andb_true_iff in Hact as [Hbnd Hg].
  apply andb_true_iff in Hbnd as [Hge Hlt].
  apply Z.leb_le in Hge. apply Z.ltb_lt in Hlt. apply Z.eqb_eq in Hg.
  exact (Hall cid (conj Hge Hlt) Hg).
Qed.

(* ========================================================================== *)
(** ** 2. Baseline Pure-CDCL `CdclSolverRep`, AST Extractions & Free Helpers  *)
(* ========================================================================== *)

Definition dummy_func : Func :=
  Build_Func Tvoid [] CC_C Ar_Definite exception_spec.MayThrow None.

Definition extract_func (nm : obj_name) : Func :=
  match cadical_core_cpp.source.(symbols) !! nm with
  | Some (Ofunction f) => f
  | _ => dummy_func
  end.

Definition kernel_abs_name : obj_name :=
  "CaDiCaL::kernel_abs(int)"%cpp_name.
Definition kernel_lit_index_name : obj_name :=
  "CaDiCaL::kernel_lit_index(int)"%cpp_name.
Definition kernel_result_code_name : obj_name :=
  "CaDiCaL::kernel_result_code(bool)"%cpp_name.

Definition kernel_abs_ast : Func :=
  Eval vm_compute in extract_func kernel_abs_name.
Definition kernel_lit_index_ast : Func :=
  Eval vm_compute in extract_func kernel_lit_index_name.
Definition kernel_result_code_ast : Func :=
  Eval vm_compute in extract_func kernel_result_code_name.

Lemma kernel_abs_in_tu :
  cadical_core_cpp.source.(symbols) !! kernel_abs_name =
    Some (Ofunction kernel_abs_ast).
Proof. vm_compute. reflexivity. Qed.

Lemma kernel_lit_index_in_tu :
  cadical_core_cpp.source.(symbols) !! kernel_lit_index_name =
    Some (Ofunction kernel_lit_index_ast).
Proof. vm_compute. reflexivity. Qed.

Lemma kernel_result_code_in_tu :
  cadical_core_cpp.source.(symbols) !! kernel_result_code_name =
    Some (Ofunction kernel_result_code_ast).
Proof. vm_compute. reflexivity. Qed.

(** Backward-compatible method name/AST aliases matching `KernelArena`: *)
Definition kernel_all_assigned_name : obj_name := fn_all_assigned.
Definition kernel_all_assigned_ast  : Method   := m_all_assigned.
Lemma kernel_all_assigned_in_tu :
  cadical_core_cpp.source.(symbols) !! kernel_all_assigned_name =
    Some (Omethod kernel_all_assigned_ast).
Proof. exact m_all_assigned_in_tu. Qed.

Definition kernel_model_lit_name : obj_name := fn_model_lit.
Definition kernel_model_lit_ast  : Method   := m_model_lit.
Lemma kernel_model_lit_in_tu :
  cadical_core_cpp.source.(symbols) !! kernel_model_lit_name =
    Some (Omethod kernel_model_lit_ast).
Proof. exact m_model_lit_in_tu. Qed.

Definition kernel_preprocess_name : obj_name := fn_preprocess.
Definition kernel_preprocess_ast  : Method   := m_preprocess.
Lemma kernel_preprocess_in_tu :
  cadical_core_cpp.source.(symbols) !! kernel_preprocess_name =
    Some (Omethod kernel_preprocess_ast).
Proof. exact m_preprocess_in_tu. Qed.

Definition kernel_inprocess_name : obj_name := fn_inprocess.
Definition kernel_inprocess_ast  : Method   := m_inprocess.
Lemma kernel_inprocess_in_tu :
  cadical_core_cpp.source.(symbols) !! kernel_inprocess_name =
    Some (Omethod kernel_inprocess_ast).
Proof. exact m_inprocess_in_tu. Qed.

Definition kernel_solve_name : obj_name := fn_solve.
Definition kernel_solve_ast  : Method   := m_solve.
Lemma kernel_solve_in_tu :
  cadical_core_cpp.source.(symbols) !! kernel_solve_name =
    Some (Omethod kernel_solve_ast).
Proof. exact m_solve_in_tu. Qed.

Section CaDiCaLKernel.
  Context `{Σ : cpp_logic} {σ : genv}.

  #[local] Abbreviation _field := (@o_field σ).

  (* ======================================================================== *)
  (** *** 2a. Baseline Pure-CDCL Representation (`CdclSolverRep` Instance)    *)
  (* ======================================================================== *)

  Definition heap_kernel_inv (F_orig : SatModel.cnf) (S : CdclModel.SolverState)
      (trail_sz : Z) (vals_list : list Z) : Prop :=
    CdclModel.SolverInv F_orig S /\
    has_type_prop (Vint S.(CdclModel.st_num_vars)) Tint /\
    has_type_prop (Vint S.(CdclModel.st_level)) Tint /\
    has_type_prop (Vint trail_sz) Tint /\
    0 <= trail_sz <= S.(CdclModel.st_num_vars) /\
    (trail_sz = S.(CdclModel.st_num_vars) -> CdclModel.total_assignment S) /\
    Z.of_nat (length vals_list) = 2 * S.(CdclModel.st_num_vars) + 2 /\
    (forall l, CdclModel.valid_lit_n S.(CdclModel.st_num_vars) l ->
       vals_list !! Z.to_nat (CdclModel.model_lit_index l) =
         Some (S.(CdclModel.st_assign) l)).

  Definition cadical_kernelR (q : Qp) (F_orig : SatModel.cnf)
      (S : CdclModel.SolverState) : Rep :=
    Exists (trail_sz prop_idx : Z) (confls nred nres : Z)
           (vals_p : ptr) (vals_list : list Z),
      _field (Field kernel_cls (field_name.Id "max_var"))      |-> primR Tint q$m (Vint S.(CdclModel.st_num_vars)) **
      _field (Field kernel_cls (field_name.Id "unsat"))        |-> primR Tbool q$m (Vbool S.(CdclModel.st_unsat)) **
      _field (Field kernel_cls (field_name.Id "level"))        |-> primR Tint q$m (Vint S.(CdclModel.st_level)) **
      _field (Field kernel_cls (field_name.Id "trail_sz"))     |-> primR Tint q$m (Vint trail_sz) **
      _field (Field kernel_cls (field_name.Id "propagated"))   |-> primR Tint q$m (Vint prop_idx) **
      _field (Field kernel_cls (field_name.Id "vals_buf"))     |-> primR (Tptr Tint) q$m (Vptr vals_p) **
      _field (Field kernel_cls (field_name.Id "conflicts"))    |-> primR Tint q$m (Vint confls) **
      _field (Field kernel_cls (field_name.Id "next_reduce"))  |-> primR Tint q$m (Vint nred) **
      _field (Field kernel_cls (field_name.Id "next_restart")) |-> primR Tint q$m (Vint nres) **
      as_Rep (fun _ => vals_p |-> arrayR Tint (fun z => primR Tint q$m (Vint z)) vals_list) **
      structR kernel_cls q$m **
      [| heap_kernel_inv F_orig S trail_sz vals_list |].

  Lemma cadical_kernelR_inv (p : ptr) q F S :
    p |-> cadical_kernelR q F S |-- [| CdclModel.SolverInv F S |].
  Proof.
    unfold cadical_kernelR.
    rewrite _at_exists. iDestruct 1 as (trail_sz) "H".
    iEval (rewrite _at_exists) in "H". iDestruct "H" as (prop_idx) "H".
    iEval (rewrite _at_exists) in "H". iDestruct "H" as (confls) "H".
    iEval (rewrite _at_exists) in "H". iDestruct "H" as (nred) "H".
    iEval (rewrite _at_exists) in "H". iDestruct "H" as (nres) "H".
    iEval (rewrite _at_exists) in "H". iDestruct "H" as (vals_p) "H".
    iEval (rewrite _at_exists) in "H". iDestruct "H" as (vals_list) "H".
    iEval (rewrite !_at_sep _at_only_provable) in "H".
    iDestruct "H" as "(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & %Hinv)".
    iPureIntro. exact (proj1 Hinv).
  Qed.

  Lemma cadical_kernelR_timeless (p : ptr) q F S :
    Timeless (p |-> cadical_kernelR q F S).
  Proof.
    unfold cadical_kernelR.
    rewrite _at_exists; apply bi.exist_timeless => trail_sz.
    rewrite _at_exists; apply bi.exist_timeless => prop_idx.
    rewrite _at_exists; apply bi.exist_timeless => confls.
    rewrite _at_exists; apply bi.exist_timeless => nred.
    rewrite _at_exists; apply bi.exist_timeless => nres.
    rewrite _at_exists; apply bi.exist_timeless => vals_p.
    rewrite _at_exists; apply bi.exist_timeless => vals_list.
    rewrite !_at_sep !_at_offsetR _at_as_Rep _at_only_provable. apply _.
  Qed.

  #[global] Instance cadical_solver_rep : CdclSolverRep := {|
    solver_ty        := kernel_cls;
    solverR          := cadical_kernelR;
    solverR_inv      := cadical_kernelR_inv;
    solverR_timeless := cadical_kernelR_timeless;
  |}.

  (* ======================================================================== *)
  (** *** 2b. Free-Function Entry Combinator & Scalar Inline `wp_func` Proofs *)
  (* ======================================================================== *)

  Local Lemma wp_func_block1_int (tu : translation_unit)
      (x1 : ident) (ak1 : ArgKind) (ss : list Stmt)
      (p1 : ptr) (P : mpred) (Q : ptr -> epred) :
    (P |-- wp_block tu (Rbind x1 p1 (Remp None None Tint)) ss (Kmeth Q)) ->
    P |-- wp_func tu
            (Build_Func Tint [(x1, ak_type ak1)] CC_C Ar_Definite exception_spec.MayThrow
               (Some (Impl (Sseq ss))))
            [p1] Q.
  Proof.
    intros Hblk.
    iIntros "HP".
    iApply wp_func_intro.
    destruct ak1; simpl; iNext;
      iApply wp_seq;
      iDestruct (Hblk with "HP") as "Hb";
      iApply (wp_block_frame with "[] Hb");
      iIntros (rt); iApply Kmeth_to_Kcleanup.
  Qed.

  (** Concrete BRiCk proof of `CaDiCaL::kernel_result_code(bool is_unsat)`: *)
  Theorem wp_kernel_result_code (tu : translation_unit) (b_p : ptr) (q : Qp)
      (b : bool) (Q : ptr -> epred) :
    b_p |-> primR Tbool q$m (Vbool b) **
    (Forall p : ptr,
       b_p |-> primR Tbool q$m (Vbool b) -*
       p |-> primR Tint 1$m (Vint (if b then 20 else 10)) -*
       Q p)
    |-- wp_func tu kernel_result_code_ast [b_p] Q.
  Proof.
    apply (wp_func_block1_int tu "is_unsat"%pstring (AKBool b) _ b_p).
    iIntros "[Hb HQ]".
    iStep (wp_block_if_then_r tu _ _ _ _ _ b
              (b_p |-> primR Tbool q$m (Vbool b))) with "Hb";
      [intros ?; apply wp_op_local_bool_only; reflexivity |].
    iSplit; iIntros (Hb_eq) "Hb"; subst b.
    - iApply (wp_block_return_int_r tu _ (Eint 20 Tint) _ _ 20 emp);
        [reflexivity | reflexivity |
         intros ?; apply wp_op_int_ft; unfold int_bound; lia |].
      iSplitR; [done|]. iIntros (rp) "_ Hrp".
      iApply Kseq_elim_ret_val. iApply Kmeth_val_ret.
      iApply ("HQ" with "Hb Hrp").
    - iApply (wp_block_return_int_r tu _ (Eint 10 Tint) _ _ 10 emp);
        [reflexivity | reflexivity |
         intros ?; apply wp_op_int_ft; unfold int_bound; lia |].
      iSplitR; [done|]. iIntros (rp) "_ Hrp".
      iApply Kmeth_val_ret.
      iApply ("HQ" with "Hb Hrp").
  Qed.

  (** Concrete BRiCk proof of `CaDiCaL::kernel_abs(int lit)`: *)
  Theorem wp_kernel_abs (tu : translation_unit) (lit_p : ptr) (q : Qp) (lit : Z)
      (Q : ptr -> epred) :
    -2147483647 <= lit <= 2147483647 ->
    lit_p |-> primR Tint q$m (Vint lit) **
    (Forall p : ptr,
       lit_p |-> primR Tint q$m (Vint lit) -*
       p |-> primR Tint 1$m (Vint (SatModel.lit_var lit)) -*
       Q p)
    |-- wp_func tu kernel_abs_ast [lit_p] Q.
  Proof.
    intros Hbnd.
    assert (Hib : int_bound lit) by (unfold int_bound; lia).
    assert (Hinb : int_bound (-lit)) by (unfold int_bound; lia).
    apply (wp_func_block1_int tu "lit"%pstring (AKInt lit) _ lit_p).
    iIntros "[Hlit HQ]".
    iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (lit < 0))
              (lit_p |-> primR Tint q$m (Vint lit))) with "Hlit";
      [intros ?; apply wp_cmp_local_const;
         [reflexivity | exact Hib | exact int_bound_0 | reflexivity] |].
    iSplit; iIntros (Hlt_b) "Hlit".
    - apply bool_decide_eq_true_1 in Hlt_b.
      unfold SatModel.lit_var. replace (Z.abs lit) with (-lit) by lia.
      iStep (wp_block_return_int_r tu _ _ _ _ (-lit)
                (lit_p |-> primR Tint q$m (Vint lit))) with "Hlit";
        [reflexivity | reflexivity |
         intros ?; apply (wp_op_neg_int_ft tu _ _ lit);
           [reflexivity | exact Hib | exact Hinb |
            intros ?; apply wp_op_local_int_only; reflexivity] |].
      iIntros (rp) "Hlit Hrp".
      iApply Kseq_elim_ret_val. iApply Kmeth_val_ret.
      iApply ("HQ" with "Hlit Hrp").
    - apply bool_decide_eq_false_1 in Hlt_b.
      unfold SatModel.lit_var. replace (Z.abs lit) with lit by lia.
      iStep (wp_block_return_int_r tu _ _ _ _ lit
                (lit_p |-> primR Tint q$m (Vint lit))) with "Hlit";
        [reflexivity | reflexivity |
         intros ?; apply wp_op_local_int_only; reflexivity |].
      iIntros (rp) "Hlit Hrp".
      iApply Kmeth_val_ret.
      iApply ("HQ" with "Hlit Hrp").
  Qed.

  (** Concrete BRiCk proof of `CaDiCaL::kernel_lit_index(int lit)`: *)
  Theorem wp_kernel_lit_index (tu : translation_unit) (lit_p : ptr) (q : Qp)
      (lit : Z) (Q : ptr -> epred) :
    -1073741823 <= lit <= 1073741823 ->
    lit_p |-> primR Tint q$m (Vint lit) **
    (Forall p : ptr,
       lit_p |-> primR Tint q$m (Vint lit) -*
       p |-> primR Tint 1$m (Vint (CdclModel.model_lit_index lit)) -*
       Q p)
    |-- wp_func tu kernel_lit_index_ast [lit_p] Q.
  Proof.
    intros Hbnd.
    assert (Hib : int_bound lit) by (unfold int_bound; lia).
    apply (wp_func_block1_int tu "lit"%pstring (AKInt lit) _ lit_p).
    iIntros "[Hlit HQ]".
    iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (lit > 0))
              (lit_p |-> primR Tint q$m (Vint lit))) with "Hlit";
      [intros ?; apply wp_cmp_local_const;
         [reflexivity | exact Hib | exact int_bound_0 | reflexivity] |].
    iSplit; iIntros (Hgt_b) "Hlit".
    - apply bool_decide_eq_true_1 in Hgt_b.
      unfold CdclModel.model_lit_index. replace (0 <? lit) with true by lia.
      iStep (wp_block_return_int_r tu _ _ _ _ (2 * lit - 2)
                (lit_p |-> primR Tint q$m (Vint lit))) with "Hlit";
        [reflexivity | reflexivity | |].
      + intros Ke.
        apply (wp_op_bin_int tu _ Bsub _ _ (2 * lit) 2 (2 * lit - 2) _);
          [reflexivity | reflexivity |
           unfold int_bound; lia | exact int_bound_2 | unfold int_bound; lia |
           reflexivity | | intros ?; apply wp_op_int_ft; exact int_bound_2].
        intros K1.
        apply (wp_op_bin_int tu _ Bmul _ _ 2 lit (2 * lit) _);
          [reflexivity | reflexivity |
           exact int_bound_2 | exact Hib | unfold int_bound; lia | reflexivity |
           intros ?; apply wp_op_int_ft; exact int_bound_2 |
           intros ?; apply wp_op_local_int_only; reflexivity].
      + iIntros (rp) "Hlit Hrp".
        iApply Kseq_elim_ret_val. iApply Kmeth_val_ret.
        iApply ("HQ" with "Hlit Hrp").
    - apply bool_decide_eq_false_1 in Hgt_b.
      unfold CdclModel.model_lit_index. replace (0 <? lit) with false by lia.
      iStep (wp_block_return_int_r tu _ _ _ _ (-2 * lit - 1)
                (lit_p |-> primR Tint q$m (Vint lit))) with "Hlit";
        [reflexivity | reflexivity | |].
      + intros Ke.
        apply (wp_op_bin_int tu _ Bsub _ _ (-2 * lit) 1 (-2 * lit - 1) _);
          [reflexivity | reflexivity |
           unfold int_bound; lia | exact int_bound_1 | unfold int_bound; lia |
           reflexivity | | intros ?; apply wp_op_int_ft; exact int_bound_1].
        intros K1.
        apply (wp_op_bin_int tu _ Bmul _ _ (-2) lit (-2 * lit) _);
          [reflexivity | reflexivity |
           exact int_bound_m2 | exact Hib | unfold int_bound; lia | reflexivity | |
           intros ?; apply wp_op_local_int_only; reflexivity].
        intros Ka.
        apply (wp_op_neg_int_ft tu _ _ 2);
          [reflexivity | exact int_bound_2 | exact int_bound_m2 |
           intros ?; apply wp_op_int_ft; exact int_bound_2].
      + iIntros (rp) "Hlit Hrp".
        iApply Kmeth_val_ret.
        iApply ("HQ" with "Hlit Hrp").
  Qed.

  (* ======================================================================== *)
  (** ** 3. Root-UNSAT Fast Path & Reusable Sub-Block Helpers for `solve()`   *)
  (* ======================================================================== *)

  (** Unconditional BRiCk proof of `CdclKernel::solve()` when `st_unsat = true`
      on entry: steps directly through the leading `if (this->unsat) return 20;`
      guard without invoking any callee, returning `20` with
      `SatModel.unsatisfiable F_orig`. *)
  Theorem wp_kernel_solve_already_unsat (tu : translation_unit) (this : ptr)
      (F_orig : SatModel.cnf) (S : CdclModel.SolverState)
      (stk : list (SatModel.lit * SatModel.clause))
      (elim_set : SatModel.var -> bool)
      (M_ext : SatModel.valuation)
      (Q : ptr -> epred) :
    S.(CdclModel.st_unsat) = true ->
    this |-> cadical_inproc_kernelR 1 F_orig S stk elim_set M_ext **
    (Forall p : ptr,
       [| inproc_solve_post_state F_orig 20 S stk elim_set M_ext /\
          SatModel.unsatisfiable F_orig |] -*
       this |-> cadical_inproc_kernelR 1 F_orig S stk elim_set M_ext -*
       p |-> primR Tint 1$m (Vint 20) -*
       Q p)
    |-- wp_method tu kernel_solve_ast [this] Q.
  Proof.
    intros Huns_S.
    apply (wp_method_block0 tu kernel_cls QM Tint _ this); [reflexivity|].
    iIntros "[_ [Hrep HQ]]".
    iDestruct (cadical_inproc_kernelR_to_stateR with "Hrep")
      as (kd) "[[Hraw %Hinv] %Hm]".
    pose proof Hm as (Hesi & _ & Huns_eq & _).
    assert (Hku : kd.(kd_core).(kc_unsat) = true) by congruence.
    pose proof (InprocessingModel.inproc_cdcl_unsat_sound
                  F_orig S stk elim_set Hesi Huns_S) as Huns_F.
    unfold kernel_rawR, coreR.
    iDestruct "Hraw" as "(Hst & (Hm_f & Hu & Hcore_rest) & Hraw_rest)".
    iEval (rewrite Hku) in "Hu".
    iStep (wp_block_if_then_r tu _ _ _ _ _ true
              (this ,, _field (Field kernel_cls (field_name.Id "unsat")) |-> primR Tbool 1$m (Vbool true) **
               this |-> structR kernel_cls 1$m))
      with "Hu Hst";
      [intros ?; apply (wp_op_field_bool_only tu _ kernel_cls "unsat"%pstring false); reflexivity |].
    iSplit; [|iIntros (Hbad); discriminate].
    iIntros (_) "[Hu Hst]".
    iApply (wp_block_return_int_r tu _ (Eint 20 Tint) _ _ 20 emp);
      [reflexivity | reflexivity |
       intros ?; apply wp_op_int_ft; unfold int_bound; lia |].
    iSplitR; [done|]. iIntros (rp) "_ Hrp".
    iApply Kseq_elim_ret_val. iApply Kmeth_val_ret.
    iApply ("HQ" $! rp with "[%] [Hst Hm_f Hu Hcore_rest Hraw_rest] Hrp").
    - split; [right; exact (conj eq_refl Huns_S) | exact Huns_F].
    - unfold cadical_inproc_kernelR, kernel_stateR, kernel_rawR, coreR.
      rewrite _at_exists. iExists kd.
      rewrite _at_sep _at_as_Rep _at_only_provable.
      iEval (rewrite -Hku) in "Hu".
      iFrame. iPureIntro.
      exact (conj Hinv Hm).
  Qed.

  (** Extract `[| int_bound z |]` directly from any `primR Tint` resource: *)
  Local Lemma primR_int_bound (p : ptr) (q : cQp.t) (z : Z) :
    p |-> primR Tint q (Vint z) |--
    p |-> primR Tint q (Vint z) ** [| int_bound z |].
  Proof.
    iIntros "Hp".
    iDestruct (observe (has_type (Vint z) Tint) with "Hp") as "#Hty".
    rewrite has_type_has_type_prop. iDestruct "Hty" as %Hz.
    iFrame "Hp". iPureIntro. apply int_bound_has_type. exact Hz.
  Qed.

  (** Frame-preserving `if (cond1) { thn1 } else if (cond2) { thn2 }` combinator
      matching `cpp2v`'s `(Sif None None cond1 (Sseq thn1) (Sif None None cond2 (Sseq thn2) Sskip))`! *)
  Local Lemma wp_block_if_elsif_r (tu : translation_unit) (ρ : region)
      (cond1 cond2 : Expr) (thn1_ss thn2_ss ss : list Stmt) (K : Kpred)
      (b1 b2 : bool) (P : mpred) :
    (forall K_c1,
       P ** (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* P -* K_c1 (Vbool b1) ft)
       |-- wp_operand tu ρ cond1 K_c1) ->
    (forall K_c2,
       P ** (Forall ft : FreeTemps.t, [| ft_nop tu ft |] -* P -* K_c2 (Vbool b2) ft)
       |-- wp_operand tu ρ cond2 K_c2) ->
    P **
    bi_and ([| b1 = true |] -* P -* wp_block tu ρ thn1_ss (Kseq (wp_block tu ρ ss) K))
           (bi_and ([| b1 = false /\ b2 = true |] -* P -* wp_block tu ρ thn2_ss (Kseq (wp_block tu ρ ss) K))
                   ([| b1 = false /\ b2 = false |] -* P -* wp_block tu ρ ss K))
    |-- wp_block tu ρ
          (Sif None None cond1 (Sseq thn1_ss)
               (Sif None None cond2 (Sseq thn2_ss) Sskip) :: ss) K.
  Proof.
    intros Hc1 Hc2.
    set (B := bi_and ([| b1 = true |] -* P -* wp_block tu ρ thn1_ss (Kseq (wp_block tu ρ ss) K))
                     (bi_and ([| b1 = false /\ b2 = true |] -* P -* wp_block tu ρ thn2_ss (Kseq (wp_block tu ρ ss) K))
                             ([| b1 = false /\ b2 = false |] -* P -* wp_block tu ρ ss K))).
    apply (wp_block_if tu ρ cond1 (Sseq thn1_ss)
             (Sif None None cond2 (Sseq thn2_ss) Sskip) ss K b1 (P ** B) (P ** B)).
    - intros Kc1. iIntros "[[HP Hbr] HKc1]".
      iApply (Hc1 with "[$HP Hbr HKc1]").
      iIntros (ft Hft) "HP". iApply ("HKc1" with "[%] [$HP $Hbr]"); exact Hft.
    - intros Hb1. unfold B. iIntros "[HP [H1 _]]".
      iApply wp_seq. iApply ("H1" $! Hb1 with "HP").
    - intros Hb1. unfold B. iIntros "[HP [_ H23]]".
      iApply wp_if. cbn [pre_stmt]. iNext. unfold wp_test.
      iApply (Hc2 with "[$HP H23]").
      iIntros (ft2 Hft2) "HP". cbn [is_true]. iApply Hft2.
      destruct b2.
      + iDestruct "H23" as "[H2 _]". iApply wp_seq.
        iApply ("H2" $! (conj Hb1 eq_refl) with "HP").
      + iDestruct "H23" as "[_ H3]".
        iStopProof. apply (wp_skip_seq tu ρ ss K).
        iIntros "[H3 HP]". iApply ("H3" $! (conj Hb1 eq_refl) with "HP").
  Qed.

  (* ======================================================================== *)
  (** ** 4. Unconditional Total-Correctness Proof of `CdclKernel::solve()`    *)
  (* ======================================================================== *)

  Let tu := cadical_core_cpp.source.

  (** Sub-bundle tail definitions for zero-boilerplate O(1) framing: *)
  Local Definition core_tailR (this : ptr) (q : Qp) (c : CoreData) : mpred :=
    this ,, _field (Field kernel_cls (field_name.Id "trail_sz"))        |-> primR Tint q$m (Vint c.(kc_trail_sz)) **
    this ,, _field (Field kernel_cls (field_name.Id "propagated"))      |-> primR Tint q$m (Vint c.(kc_propagated)) **
    this ,, _field (Field kernel_cls (field_name.Id "eliminated_vars")) |-> primR Tint q$m (Vint c.(kc_eliminated_vars)) **
    this ,, _field (Field kernel_cls (field_name.Id "vals_buf"))        |-> primR (Tptr Tint) q$m (Vptr c.(p_vals)) **
    this ,, _field (Field kernel_cls (field_name.Id "var_level"))       |-> primR (Tptr Tint) q$m (Vptr c.(p_vlevel)) **
    this ,, _field (Field kernel_cls (field_name.Id "var_trail"))       |-> primR (Tptr Tint) q$m (Vptr c.(p_vtrail)) **
    this ,, _field (Field kernel_cls (field_name.Id "var_reason"))      |-> primR (Tptr Tint) q$m (Vptr c.(p_vreason)) **
    this ,, _field (Field kernel_cls (field_name.Id "var_phase"))       |-> primR (Tptr Tint) q$m (Vptr c.(p_vphase)) **
    this ,, _field (Field kernel_cls (field_name.Id "var_elim_buf"))    |-> primR (Tptr Tint) q$m (Vptr c.(p_velim)) **
    this ,, _field (Field kernel_cls (field_name.Id "trail_buf"))       |-> primR (Tptr Tint) q$m (Vptr c.(p_trail)) **
    this ,, _field (Field kernel_cls (field_name.Id "control_buf"))     |-> primR (Tptr Tint) q$m (Vptr c.(p_control)) **
    int_arrR q c.(p_vals)    c.(l_vals) **
    int_arrR q c.(p_vlevel)  c.(l_vlevel) **
    int_arrR q c.(p_vtrail)  c.(l_vtrail) **
    int_arrR q c.(p_vreason) c.(l_vreason) **
    int_arrR q c.(p_vphase)  c.(l_vphase) **
    int_arrR q c.(p_velim)   c.(l_velim) **
    int_arrR q c.(p_trail)   c.(l_trail) **
    int_arrR q c.(p_control) c.(l_control).

  Local Lemma coreR_open (this : ptr) (q : Qp) (c : CoreData) :
    coreR this q c |--
    this ,, _field (Field kernel_cls (field_name.Id "max_var")) |-> primR Tint q$m (Vint c.(kc_max_var)) **
    this ,, _field (Field kernel_cls (field_name.Id "unsat"))   |-> primR Tbool q$m (Vbool c.(kc_unsat)) **
    this ,, _field (Field kernel_cls (field_name.Id "level"))   |-> primR Tint q$m (Vint c.(kc_level)) **
    core_tailR this q c.
  Proof. unfold coreR, core_tailR; iIntros "($ & $ & $ & $)". Qed.

  Local Lemma coreR_close (this : ptr) (q : Qp) (c : CoreData) :
    this ,, _field (Field kernel_cls (field_name.Id "max_var")) |-> primR Tint q$m (Vint c.(kc_max_var)) **
    this ,, _field (Field kernel_cls (field_name.Id "unsat"))   |-> primR Tbool q$m (Vbool c.(kc_unsat)) **
    this ,, _field (Field kernel_cls (field_name.Id "level"))   |-> primR Tint q$m (Vint c.(kc_level)) **
    core_tailR this q c
    |-- coreR this q c.
  Proof. unfold coreR, core_tailR; iIntros "($ & $ & $ & $)". Qed.

  Local Definition heur_tailR (this : ptr) (q : Qp) (h : HeurData) : mpred :=
    this ,, _field (Field kernel_cls (field_name.Id "bump_tick"))     |-> primR Tint q$m (Vint h.(kh_bump_tick)) **
    this ,, _field (Field kernel_cls (field_name.Id "stamp_counter")) |-> primR Tint q$m (Vint h.(kh_stamp_counter)) **
    this ,, _field (Field kernel_cls (field_name.Id "var_seen"))      |-> primR (Tptr Tint) q$m (Vptr h.(p_vseen)) **
    this ,, _field (Field kernel_cls (field_name.Id "var_activity"))  |-> primR (Tptr Tint) q$m (Vptr h.(p_vact)) **
    this ,, _field (Field kernel_cls (field_name.Id "lvl_stamp_buf")) |-> primR (Tptr Tint) q$m (Vptr h.(p_lstamp)) **
    this ,, _field (Field kernel_cls (field_name.Id "learnt_buf"))    |-> primR (Tptr Tint) q$m (Vptr h.(p_learnt)) **
    int_arrR q h.(p_vseen)  h.(l_vseen) **
    int_arrR q h.(p_vact)   h.(l_vact) **
    int_arrR q h.(p_lstamp) h.(l_lstamp) **
    int_arrR q h.(p_learnt) h.(l_learnt).

  Local Lemma heurR_open (this : ptr) (q : Qp) (h : HeurData) :
    heurR this q h |--
    this ,, _field (Field kernel_cls (field_name.Id "conflicts"))    |-> primR Tint q$m (Vint h.(kh_conflicts)) **
    this ,, _field (Field kernel_cls (field_name.Id "restart_idx"))  |-> primR Tint q$m (Vint h.(kh_restart_idx)) **
    this ,, _field (Field kernel_cls (field_name.Id "next_restart")) |-> primR Tint q$m (Vint h.(kh_next_restart)) **
    this ,, _field (Field kernel_cls (field_name.Id "next_reduce"))  |-> primR Tint q$m (Vint h.(kh_next_reduce)) **
    this ,, _field (Field kernel_cls (field_name.Id "next_inprobe")) |-> primR Tint q$m (Vint h.(kh_next_inprobe)) **
    this ,, _field (Field kernel_cls (field_name.Id "restarts_rem")) |-> primR Tint q$m (Vint h.(kh_restarts_rem)) **
    heur_tailR this q h.
  Proof. unfold heurR, heur_tailR; iIntros "($ & $ & $ & $ & $ & $ & $)". Qed.

  Local Lemma heurR_close (this : ptr) (q : Qp) (h : HeurData) :
    this ,, _field (Field kernel_cls (field_name.Id "conflicts"))    |-> primR Tint q$m (Vint h.(kh_conflicts)) **
    this ,, _field (Field kernel_cls (field_name.Id "restart_idx"))  |-> primR Tint q$m (Vint h.(kh_restart_idx)) **
    this ,, _field (Field kernel_cls (field_name.Id "next_restart")) |-> primR Tint q$m (Vint h.(kh_next_restart)) **
    this ,, _field (Field kernel_cls (field_name.Id "next_reduce"))  |-> primR Tint q$m (Vint h.(kh_next_reduce)) **
    this ,, _field (Field kernel_cls (field_name.Id "next_inprobe")) |-> primR Tint q$m (Vint h.(kh_next_inprobe)) **
    this ,, _field (Field kernel_cls (field_name.Id "restarts_rem")) |-> primR Tint q$m (Vint h.(kh_restarts_rem)) **
    heur_tailR this q h
    |-- heurR this q h.
  Proof. unfold heurR, heur_tailR; iIntros "($ & $ & $ & $ & $ & $ & $)". Qed.

  Local Definition raw_tailR (this : ptr) (q : Qp) (kd : KernelData) : mpred :=
    heurR this q kd.(kd_heur) **
    dbR   this q kd.(kd_db) **
    watchR this q kd.(kd_watch) **
    occR  this q kd.(kd_occ) **
    extR  this q kd.(kd_ext).

  (** Unified postcondition wand for `solve()`: *)
  Definition solve_post_wand (this : ptr) (F_orig : SatModel.cnf)
      (Q : ptr -> epred) : mpred :=
    Forall (p : ptr) (ret : Z) S' stk' elim' M_ext',
      [| (ret = 10 \/ ret = 20) /\
         (ret = 10 ->
            SatModel.satisfiable F_orig /\
            SatModel.sat_cnf M_ext' F_orig /\
            SatModel.sat_cnf
              (InprocessingModel.reconstructed_model stk' S'.(CdclModel.st_assign))
              F_orig /\
            (forall v, 1 <= v <= S'.(CdclModel.st_num_vars) ->
               M_ext' v =
                 InprocessingModel.reconstructed_model stk' S'.(CdclModel.st_assign) v)) /\
         (ret = 20 ->
            SatModel.unsatisfiable F_orig) |] -*
      this |-> cadical_inproc_kernelR 1 F_orig S' stk' elim' M_ext' -*
      p |-> primR Tint 1$m (Vint ret) -*
      Q p.

  Local Lemma stateR_unsat_finish (this rp : ptr) (F_orig : SatModel.cnf)
      (kd : KernelData) (Q : ptr -> epred) :
    kd.(kd_core).(kc_unsat) = true ->
    kernel_stateR this 1 F_orig kd **
    solve_post_wand this F_orig Q **
    rp |-> primR Tint 1$m (Vint 20)
    |-- Q rp.
  Proof.
    intros Huns.
    iIntros "(Hks & HQ & Hrp)".
    iDestruct (stateR_unsat_to_inproc_kernelR this 1 F_orig kd Huns with "Hks")
      as (S' stk' elim' M_ext') "[Hrep [%Hpost %Huns_orig]]".
    iApply ("HQ" $! rp 20 S' stk' elim' M_ext' with "[%] Hrep Hrp").
    refine (conj (or_intror eq_refl) (conj _ _)); [lia | intros _; exact Huns_orig].
  Qed.

  Local Lemma stateR_sat_finish (this rp : ptr) (F_orig : SatModel.cnf)
      (kd : KernelData) (Q : ptr -> epred) :
    kd.(kd_core).(kc_unsat) = false ->
    kd.(kd_core).(kc_trail_sz) + kd.(kd_core).(kc_eliminated_vars) =
      kd.(kd_core).(kc_max_var) ->
    (forall cid : Z, clause_irred_b kd.(kd_db) cid = true ->
       exists w : Z, In w (clause_of_db kd.(kd_db) cid) /\
                     0 <= assign_of_core kd.(kd_core) w) ->
    (forall v : Z, 1 <= v <= kd.(kd_core).(kc_max_var) ->
       model_of_ext kd.(kd_core).(kc_max_var) kd.(kd_ext) v =
       InprocessingModel.reconstructed_model
         (stk_of_ext kd.(kd_ext))
         (assign_of_core kd.(kd_core)) v) ->
    kernel_stateR this 1 F_orig kd **
    solve_post_wand this F_orig Q **
    rp |-> primR Tint 1$m (Vint 10)
    |-- Q rp.
  Proof.
    intros Hnu Hsum Hnf Hext.
    iIntros "(Hks & HQ & Hrp)".
    iDestruct (stateR_sat_to_inproc_kernelR this 1 F_orig kd Hnu Hsum Hnf Hext with "Hks")
      as (S' stk' elim' M_ext') "[Hrep [%Hpost [%Hsat %HM]]]".
    iDestruct (cadical_inproc_kernelR_inv with "Hrep") as %Hesi.
    destruct Hpost as [[_ [Hnu_S [Hatot [Hag _]]]] | [Hbad _]]; [|lia].
    destruct (InprocessingModel.inproc_cdcl_sat_extend_sound
                F_orig S' stk' elim' Hesi Hnu_S Hatot)
      as [Hrec_sat _].
    iApply ("HQ" $! rp 10 S' stk' elim' M_ext' with "[%] Hrep Hrp").
    refine (conj (or_introl eq_refl) (conj _ _));
      [intros _; exact (conj Hsat (conj HM (conj Hrec_sat Hag))) | lia].
  Qed.

  (** Shared helper 1: steps through `if (this->unsat) { return 20; } ss`
      at all 6 guard sites in `m_solve`! *)
  Local Lemma wp_unsat_ret20_guard (ρ : region) (ss : list Stmt) (K : Kpred)
      (this : ptr) (F_orig : SatModel.cnf) (kd : KernelData) (Q : ptr -> epred)
      (Rframe : mpred) :
    _this ρ = this ->
    get_return_type ρ = Tint ->
    (forall rp : ptr, Rframe ** Q rp |-- K (ReturnVal rp)) ->
    kernel_stateR this 1 F_orig kd **
    solve_post_wand this F_orig Q **
    Rframe **
    ([| kd.(kd_core).(kc_unsat) = false |] -*
     kernel_stateR this 1 F_orig kd -*
     solve_post_wand this F_orig Q -*
     Rframe -*
     wp_block tu ρ ss K)
    |-- wp_block tu ρ
          (Sif None None
            (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls)))
                                 (field_name.Id "unsat") false Tbool))
            (Sseq [Sreturn (Some (Eint 20 Tint))])
            Sskip :: ss) K.
  Proof.
    intros Hthis Hrty Hret.
    unfold kernel_stateR, kernel_rawR.
    iIntros "([(Hst & Hcore & Hraw_rest) %Hinv] & HQ & HRf & Hcont)".
    iDestruct (coreR_open with "Hcore") as "(Hm & Hu & Hl & Hctail)".
    iStep (wp_block_if_then_r tu ρ _ _ ss K kd.(kd_core).(kc_unsat)
              (this ,, _field (Field kernel_cls (field_name.Id "unsat")) |-> primR Tbool 1$m (Vbool kd.(kd_core).(kc_unsat)) **
               this |-> structR kernel_cls 1$m))
      with "Hu Hst";
      [intros ?; apply (wp_op_field_bool_only tu ρ kernel_cls "unsat"%pstring false); exact Hthis |].
    iSplit; iIntros (Hu_b) "[Hu Hst]";
      iDestruct (coreR_close with "[$Hm $Hu $Hl $Hctail]") as "Hcore".
    - iApply (wp_return_int_const ρ [] _ 20);
        [exact Hrty | unfold int_bound; lia |].
      iIntros (rp) "Hrp".
      iApply Kseq_elim_ret_val.
      iApply Hret. iFrame "HRf".
      iApply (stateR_unsat_finish this rp F_orig kd Q Hu_b
                with "[Hst Hcore Hraw_rest $HQ $Hrp]").
      unfold kernel_stateR, kernel_rawR; iFrame; iPureIntro; exact Hinv.
    - iApply ("Hcont" $! Hu_b with "[Hst Hcore Hraw_rest] HQ HRf").
      unfold kernel_stateR, kernel_rawR; iFrame; iPureIntro; exact Hinv.
  Qed.

  (** Shared helper 2: steps through the 3-statement conflict resolution block
      (`if (this->level == 0) { this->unsat = true; return 20; }
        this->analyze(cid);
        if (this->unsat) { return 20; }`)
      used identically at `confl >= 0`, `bad >= 0`, and `bad2 >= 0`! *)
  Local Lemma wp_conflict_analyze_branch (ρ : region) (cid_nm : ident) (K : Kpred)
      (this cid_p : ptr) (F_orig : SatModel.cnf) (kd0 : KernelData) (cid : Z)
      (Q : ptr -> epred) (Rframe : mpred) :
    _this ρ = this ->
    _local ρ cid_nm = cid_p ->
    get_return_type ρ = Tint ->
    kd0.(kd_core).(kc_unsat) = false ->
    0 <= cid < kd0.(kd_db).(kdb_num_clauses) ->
    z_nth kd0.(kd_db).(l_cl_garb) cid 1 = 0 ->
    List.Forall (fun l => assign_of_core kd0.(kd_core) l = -1)
                (clause_of_db kd0.(kd_db) cid) ->
    (forall rp : ptr,
       cid_p |-> primR Tint 1$m (Vint cid) ** Rframe ** Q rp |-- K (ReturnVal rp)) ->
    kernel_stateR this 1 F_orig kd0 **
    cid_p |-> primR Tint 1$m (Vint cid) **
    solve_post_wand this F_orig Q **
    Rframe **
    (Forall kd' : KernelData,
       [| kd'.(kd_core).(kc_max_var) = kd0.(kd_core).(kc_max_var) /\
          kd'.(kd_core).(kc_unsat) = false /\
          (kernel_solver_fuel kd' < kernel_solver_fuel kd0)%nat |] -*
       kernel_stateR this 1 F_orig kd' -*
       cid_p |-> primR Tint 1$m (Vint cid) -*
       solve_post_wand this F_orig Q -*
       Rframe -*
       K Normal)
    |-- wp_block tu ρ
          [Sif None None
             (Ebinop Beq
               (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls)))
                                    (field_name.Id "level") false Tint))
               (Eint 0 Tint) Tbool)
             (Sseq [
               Sexpr (Eassign
                 (Emember true (Ethis (Tptr (Tnamed kernel_cls)))
                          (field_name.Id "unsat") false Tbool)
                 (Ebool true) Tbool);
               Sreturn (Some (Eint 20 Tint))])
             Sskip;
           Sexpr (Emember_call true
             (inl (fn_analyze, Direct,
                   Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint])))
             (Ethis (Tptr (Tnamed kernel_cls)))
             [Ecast Cl2r (Evar cid_nm Tint)]);
           Sif None None
             (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls)))
                                  (field_name.Id "unsat") false Tbool))
             (Sseq [Sreturn (Some (Eint 20 Tint))])
             Sskip] K.
  Proof.
    intros Hthis Hloc Hrty Hnu Hcid_b Hgarb0 Hall_m1 Hret.
    unfold kernel_stateR, kernel_rawR.
    iIntros "([(Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext) %Hinv0] & Hcid & HQ & HRf & Hnorm)".
    iDestruct (coreR_open with "Hcore") as "(Hm & Hu & Hl & Hctail)".
    pose proof (kinv_core F_orig kd0 Hinv0) as Hcwf0.
    pose proof (cwf_vars_bnd _ _ Hcwf0) as HN_b.
    pose proof (cwf_lvl_bnd _ _ Hcwf0) as Hlvl_b.
    iStep (wp_block_if_then_r tu ρ _ _ _ K
              (bool_decide (kd0.(kd_core).(kc_level) = 0))
              (this ,, _field (Field kernel_cls (field_name.Id "level")) |-> primR Tint 1$m (Vint kd0.(kd_core).(kc_level)) **
               this |-> structR kernel_cls 1$m))
      with "Hl Hst";
      [intros ?; apply wp_cmp_field_const;
         [exact Hthis |
          unfold int_bound, MAX_KERNEL_VARS in *; lia |
          exact int_bound_0 | reflexivity] |].
    iSplit; iIntros (Hlvl_cond) "[Hl Hst]".
    - (* `this->level == 0` -> root conflict -> `this->unsat = true; return 20;` *)
      apply bool_decide_eq_true_1 in Hlvl_cond.
      pose proof (level0_falsified_clause_unsat
                    F_orig kd0 cid Hinv0 Hnu Hlvl_cond Hcid_b Hgarb0 Hall_m1)
        as Huns_F.
      pose proof (kernel_set_unsat_preserves_inv F_orig kd0 Hinv0 Huns_F) as Hinv_u.
      set (kd_u := {| kd_core  := core_set_unsat kd0.(kd_core);
                      kd_heur  := kd0.(kd_heur);
                      kd_db    := kd0.(kd_db);
                      kd_watch := kd0.(kd_watch);
                      kd_occ   := kd0.(kd_occ);
                      kd_ext   := kd0.(kd_ext) |}).
      iStep (wp_stmt_set_field_bool_const tu ρ kernel_cls "unsat"%pstring _ _
                this 1 kd0.(kd_core).(kc_unsat) true)
        with "Hu Hst";
        [exact cadical_tu_cpp17 | exact Hthis |].
      iIntros "Hu Hst".
      iDestruct (coreR_close this 1 (core_set_unsat kd0.(kd_core))
                   with "[$Hm $Hu $Hl $Hctail]") as "Hcore_u".
      iApply (wp_return_int_const ρ [] _ 20);
        [exact Hrty | unfold int_bound; lia |].
      iIntros (rp) "Hrp".
      iApply Kseq_elim_ret_val.
      iApply Hret. iFrame "Hcid HRf".
      iApply (stateR_unsat_finish this rp F_orig kd_u Q eq_refl
                with "[Hst Hcore_u Hheur Hdb Hwatch Hocc Hext $HQ $Hrp]").
      unfold kernel_stateR, kernel_rawR, kd_u; simpl; iFrame.
      iPureIntro; exact Hinv_u.
    - (* `this->level != 0` -> `this->analyze(cid); if (this->unsat) return 20;` *)
      iDestruct (coreR_close with "[$Hm $Hu $Hl $Hctail]") as "Hcore".
      iStep (wp_expr_mcall1_local ρ cid_nm fn_analyze m_analyze _ K
                this cid_p 1 1 cid
                (coreR this 1 kd0.(kd_core) ** raw_tailR this 1 kd0)
                (Exists kd2 : KernelData,
                   [| kd2.(kd_core).(kc_max_var) = kd0.(kd_core).(kc_max_var) /\
                      (kd2.(kd_core).(kc_unsat) = true \/
                       (kd2.(kd_core).(kc_unsat) = false /\
                        (kernel_solver_fuel kd2 < kernel_solver_fuel kd0)%nat)) |] **
                   kernel_stateR this 1 F_orig kd2))
        with "Hst Hcid Hcore Hheur Hdb Hwatch Hocc Hext";
        [exact Hthis | exact Hloc | exact m_analyze_in_tu | reflexivity | done | |].
      + intros p1 Qm. iIntros "(Hst & Hp1 & [Hcore Hrt] & HQm)".
        iApply (wp_m_analyze this p1 1 F_orig kd0 cid
                  with "[Hst Hcore Hrt $Hp1 HQm]");
          [exact Hnu | exact Hcid_b | exact Hgarb0 | exact Hall_m1 |].
        iSplitL "Hst Hcore Hrt".
        * unfold kernel_stateR, kernel_rawR, raw_tailR; iFrame; iPureIntro; exact Hinv0.
        * iIntros (rp kd2) "[%Hmv2 %Hor2] Hks2 Hp1 Hrp".
          iApply ("HQm" with "Hp1 [Hks2] Hrp").
          iExists kd2; iFrame "Hks2"; iPureIntro; exact (conj Hmv2 Hor2).
      + iDestruct 1 as (kd2 [Hmv2 Hor2]) "Hks2".
        iIntros "Hcid".
        iApply (wp_unsat_ret20_guard ρ [] K this F_orig kd2 Q
                  (cid_p |-> primR Tint 1$m (Vint cid) ** Rframe)
                  Hthis Hrty
                  with "[$Hks2 $HQ $Hcid $HRf Hnorm]").
        * intros rp. iIntros "[[Hcid HRf] HQp]".
          iApply Hret. iFrame "Hcid HRf HQp".
        * iIntros (Hnu2) "Hks2 HQ [Hcid HRf]".
          destruct Hor2 as [Hbad | [_ Hfuel2]]; [congruence|].
          iApply wp_block_nil.
          iApply ("Hnorm" $! kd2 with "[%] Hks2 Hcid HQ HRf").
          exact (conj Hmv2 (conj Hnu2 Hfuel2)).
  Qed.

  (** Shared helper 3: steps through `this->extend_model(); return 10;`
      used identically at `bad < 0` and `bad2 < 0`! *)
  Local Lemma wp_extend_and_ret10 (ρ : region) (K : Kpred)
      (this : ptr) (F_orig : SatModel.cnf) (kd0 : KernelData)
      (Q : ptr -> epred) (Rframe : mpred) :
    _this ρ = this ->
    get_return_type ρ = Tint ->
    kd0.(kd_core).(kc_unsat) = false ->
    kd0.(kd_core).(kc_trail_sz) + kd0.(kd_core).(kc_eliminated_vars) =
      kd0.(kd_core).(kc_max_var) ->
    (forall cid : Z, 0 <= cid < kd0.(kd_db).(kdb_num_clauses) ->
       z_nth kd0.(kd_db).(l_cl_garb) cid 1 = 0 ->
       exists w : Z, In w (clause_of_db kd0.(kd_db) cid) /\
                     0 <= assign_of_core kd0.(kd_core) w) ->
    (forall rp : ptr, Rframe ** Q rp |-- K (ReturnVal rp)) ->
    kernel_stateR this 1 F_orig kd0 **
    solve_post_wand this F_orig Q **
    Rframe
    |-- wp_block tu ρ
          [Sexpr (Emember_call true
             (inl (fn_extend_model, Direct,
                   Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [])))
             (Ethis (Tptr (Tnamed kernel_cls))) []);
           Sreturn (Some (Eint 10 Tint))] K.
  Proof.
    intros Hthis Hrty Hnu Hsum Hall_act Hret.
    unfold kernel_stateR, kernel_rawR.
    iIntros "([(Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext) %Hinv0] & HQ & HRf)".
    pose proof (kinv_core F_orig kd0 Hinv0) as Hcwf0.
    pose proof (kinv_ext  F_orig kd0 Hinv0) as Hewf0.
    pose proof (active_nonfalse_implies_irred_nonfalse kd0.(kd_db) kd0.(kd_core) Hall_act)
      as Hirr_nf.
    iStep (wp_expr_mcall0 ρ fn_extend_model m_extend_model _ K this 1
              (coreR this 1 kd0.(kd_core) ** extR this 1 kd0.(kd_ext))
              (Exists e' : ExtData,
                 [| ExtWF kd0.(kd_core).(kc_max_var) e' /\
                    stk_of_ext e' = stk_of_ext kd0.(kd_ext) /\
                    forall v : Z, 1 <= v <= kd0.(kd_core).(kc_max_var) ->
                      model_of_ext kd0.(kd_core).(kc_max_var) e' v =
                      InprocessingModel.reconstructed_model
                        (stk_of_ext kd0.(kd_ext)) (assign_of_core kd0.(kd_core)) v |] **
                 this |-> structR kernel_cls 1$m **
                 coreR this 1 kd0.(kd_core) **
                 extR this 1 e'))
      with "Hst Hcore Hext";
      [exact Hthis | exact m_extend_model_in_tu | reflexivity | done | |].
    - intros Qm. iIntros "(Hst & [Hcore Hext] & HQm)".
      iApply (wp_m_extend_model this 1 1 _ kd0.(kd_core) kd0.(kd_ext)
                with "[$Hst $Hcore $Hext HQm]");
        [exact Hcwf0 | exact Hewf0 |].
      iIntros (rp e') "[%Hewf' [%Hstk' %Hmod']] Hst Hcore Hext Hrp".
      iApply ("HQm" with "[Hst Hcore Hext] Hrp").
      iExists e'; iFrame "Hst Hcore Hext"; iPureIntro;
        exact (conj Hewf' (conj Hstk' Hmod')).
    - iDestruct 1 as (e' [Hewf' [Hstk' Hmod']]) "(Hst & Hcore & Hext)".
      pose proof (kernel_extend_model_preserves_inv F_orig kd0 e' Hinv0 Hewf' Hstk')
        as Hinv'.
      set (kd' := {| kd_core  := kd0.(kd_core);
                     kd_heur  := kd0.(kd_heur);
                     kd_db    := kd0.(kd_db);
                     kd_watch := kd0.(kd_watch);
                     kd_occ   := kd0.(kd_occ);
                     kd_ext   := e' |}).
      assert (Hext_kd' :
        forall v : Z, 1 <= v <= kd'.(kd_core).(kc_max_var) ->
          model_of_ext kd'.(kd_core).(kc_max_var) kd'.(kd_ext) v =
          InprocessingModel.reconstructed_model
            (stk_of_ext kd'.(kd_ext))
            (assign_of_core kd'.(kd_core)) v).
      { intros v Hv; simpl in *; rewrite Hstk'; exact (Hmod' v Hv). }
      iApply (wp_return_int_const ρ [] K 10);
        [exact Hrty | unfold int_bound; lia |].
      iIntros (rp) "Hrp".
      iApply Hret. iFrame "HRf".
      iApply (stateR_sat_finish this rp F_orig kd' Q Hnu Hsum Hirr_nf Hext_kd'
                with "[Hst Hcore Hheur Hdb Hwatch Hocc Hext $HQ $Hrp]").
      unfold kernel_stateR, kernel_rawR, kd'; simpl; iFrame.
      iPureIntro; exact Hinv'.
  Qed.

  (** Shared helper 4: steps through `int bad = this->find_falsified_clause();
      if (bad >= 0) { ...conflict_analyze... } else { extend_model(); return 10; }`
      used identically at both `done_vars == true` (`bad`) and `d == 0` (`bad2`)! *)
  Local Lemma wp_check_sat_or_conflict (ρ : region) (bad_nm : ident) (K : Kpred)
      (this : ptr) (F_orig : SatModel.cnf) (kd0 : KernelData)
      (Q : ptr -> epred) (Rframe : mpred) :
    _this ρ = this ->
    get_return_type ρ = Tint ->
    kd0.(kd_core).(kc_unsat) = false ->
    kd0.(kd_core).(kc_trail_sz) + kd0.(kd_core).(kc_eliminated_vars) =
      kd0.(kd_core).(kc_max_var) ->
    (forall rp : ptr, Rframe ** Q rp |-- K (ReturnVal rp)) ->
    kernel_stateR this 1 F_orig kd0 **
    solve_post_wand this F_orig Q **
    Rframe **
    (Forall kd' : KernelData,
       [| kd'.(kd_core).(kc_max_var) = kd0.(kd_core).(kc_max_var) /\
          kd'.(kd_core).(kc_unsat) = false /\
          (kernel_solver_fuel kd' < kernel_solver_fuel kd0)%nat |] -*
       kernel_stateR this 1 F_orig kd' -*
       solve_post_wand this F_orig Q -*
       Rframe -*
       K Normal)
    |-- wp_block tu ρ
          [Sdecl [Dvar bad_nm Tint
             (Some (Emember_call true
               (inl (fn_find_falsified_clause, Direct,
                     Tfunction (@FunctionType type CC_C Ar_Definite Tint [])))
               (Ethis (Tptr (Tnamed kernel_cls))) []))];
           Sif None None
             (Ebinop Bge (Ecast Cl2r (Evar bad_nm Tint)) (Eint 0 Tint) Tbool)
             (Sseq [
               Sif None None
                 (Ebinop Beq
                   (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls)))
                                        (field_name.Id "level") false Tint))
                   (Eint 0 Tint) Tbool)
                 (Sseq [
                   Sexpr (Eassign
                     (Emember true (Ethis (Tptr (Tnamed kernel_cls)))
                              (field_name.Id "unsat") false Tbool)
                     (Ebool true) Tbool);
                   Sreturn (Some (Eint 20 Tint))])
                 Sskip;
               Sexpr (Emember_call true
                 (inl (fn_analyze, Direct,
                       Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint])))
                 (Ethis (Tptr (Tnamed kernel_cls)))
                 [Ecast Cl2r (Evar bad_nm Tint)]);
               Sif None None
                 (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls)))
                                      (field_name.Id "unsat") false Tbool))
                 (Sseq [Sreturn (Some (Eint 20 Tint))])
                 Sskip])
             (Sseq [
               Sexpr (Emember_call true
                 (inl (fn_extend_model, Direct,
                       Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [])))
                 (Ethis (Tptr (Tnamed kernel_cls))) []);
               Sreturn (Some (Eint 10 Tint))])] K.
  Proof.
    intros Hthis Hrty Hnu Hsum Hret.
    unfold kernel_stateR, kernel_rawR.
    iIntros "([(Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext) %Hinv0] & HQ & HRf & Hnorm)".
    pose proof (kinv_core F_orig kd0 Hinv0) as Hcwf0.
    pose proof (kinv_db   F_orig kd0 Hinv0) as Hdbwf0.
    iStep (wp_decl_mcall0_int_ex ρ bad_nm fn_find_falsified_clause m_find_falsified_clause _ K
              this 1
              (coreR this 1 kd0.(kd_core) ** dbR this 1 kd0.(kd_db))
              (fun bad =>
                 [| (bad = -1 /\
                     forall cid : Z, 0 <= cid < kd0.(kd_db).(kdb_num_clauses) ->
                       z_nth kd0.(kd_db).(l_cl_garb) cid 1 = 0 ->
                       exists w : Z, In w (clause_of_db kd0.(kd_db) cid) /\
                                     0 <= assign_of_core kd0.(kd_core) w) \/
                    (0 <= bad /\ bad < kd0.(kd_db).(kdb_num_clauses) /\
                     z_nth kd0.(kd_db).(l_cl_garb) bad 1 = 0 /\
                     List.Forall (fun l => assign_of_core kd0.(kd_core) l = -1)
                                 (clause_of_db kd0.(kd_db) bad)) |] **
                 this |-> structR kernel_cls 1$m **
                 coreR this 1 kd0.(kd_core) **
                 dbR this 1 kd0.(kd_db)))
      with "Hst Hcore Hdb";
      [exact Hthis | exact m_find_falsified_clause_in_tu | reflexivity | done | |].
    - intros Qm. iIntros "(Hst & [Hcore Hdb] & HQm)".
      iApply (wp_m_find_falsified_clause this 1 1 1 kd0.(kd_core) kd0.(kd_db)
                with "[$Hst $Hcore $Hdb HQm]");
        [exact Hcwf0 | exact Hdbwf0 |].
      iIntros (rp bad Hbad_or) "Hst Hcore Hdb Hrp".
      iApply ("HQm" $! rp bad with "[Hst Hcore Hdb] Hrp");
        [iFrame "Hst Hcore Hdb"; iPureIntro; exact Hbad_or].
    - iIntros (bad_p bad) "[%Hbad_or (Hst & Hcore & Hdb)] Hbad".
      iDestruct (primR_int_bound bad_p 1$m bad with "Hbad") as "[Hbad %Hib_bad]".
      assert (Hloc_bad : _local (Rbind bad_nm bad_p ρ) bad_nm = bad_p)
        by (unfold _local; cbn [get_location]; rewrite decide_True //).
      iStep (wp_block_if_seq_r tu (Rbind bad_nm bad_p ρ) _ _ _ [] (Kdel_int bad_p K)
                (bool_decide (bad >= 0))
                (bad_p |-> primR Tint 1$m (Vint bad)))
        with "Hbad";
        [intros ?; apply wp_cmp_local_const;
           [exact Hloc_bad | exact Hib_bad | exact int_bound_0 | reflexivity] |].
      iSplit; iIntros (Hbad_ge) "Hbad".
      + (* `bad >= 0`: falsified clause found -> conflict analyze branch! *)
        apply bool_decide_eq_true_1 in Hbad_ge.
        destruct Hbad_or as [[Hbad_m1 _] | [Hb0 [Hb_lt [Hbg0 Hbm1]]]]; [lia|].
        iApply (wp_conflict_analyze_branch
                  (Rbind bad_nm bad_p ρ) bad_nm
                  (Kseq (wp_block tu (Rbind bad_nm bad_p ρ) []) (Kdel_int bad_p K))
                  this bad_p F_orig kd0 bad Q Rframe
                  Hthis Hloc_bad Hrty Hnu (conj Hb0 Hb_lt) Hbg0 Hbm1
                  with "[Hst Hcore Hheur Hdb Hwatch Hocc Hext $Hbad $HQ $HRf Hnorm]").
        * intros rp. iIntros "(Hbad & HRf & HQp)".
          iApply Kseq_elim_ret_val.
          iApply (Kdel_int_elim bad_p bad); [done|]. iFrame "Hbad".
          iApply Hret. iFrame "HRf HQp".
        * iSplitL "Hst Hcore Hheur Hdb Hwatch Hocc Hext".
          -- unfold kernel_stateR, kernel_rawR; iFrame; iPureIntro; exact Hinv0.
          -- iIntros (kd') "%Hpost' Hks' Hbad HQ HRf".
             iApply Kseq_elim_normal. iApply wp_block_nil.
             iApply (Kdel_int_elim bad_p bad); [done|]. iFrame "Hbad".
             iApply ("Hnorm" $! kd' with "[%] Hks' HQ HRf"); exact Hpost'.
      + (* `bad < 0` (`bad = -1`): all active clauses satisfied -> `extend_model(); return 10;` *)
        apply bool_decide_eq_false_1 in Hbad_ge.
        destruct Hbad_or as [[_ Hall_act] | [Hbad_pos _]]; [|lia].
        iApply (wp_extend_and_ret10
                  (Rbind bad_nm bad_p ρ)
                  (Kseq (wp_block tu (Rbind bad_nm bad_p ρ) []) (Kdel_int bad_p K))
                  this F_orig kd0 Q
                  (bad_p |-> primR Tint 1$m (Vint bad) ** Rframe)
                  Hthis Hrty Hnu Hsum Hall_act
                  with "[Hst Hcore Hheur Hdb Hwatch Hocc Hext $HQ $Hbad $HRf]").
        * intros rp. iIntros "[[Hbad HRf] HQp]".
          iApply Kseq_elim_ret_val.
          iApply (Kdel_int_elim bad_p bad); [done|]. iFrame "Hbad".
          iApply Hret. iFrame "HRf HQp".
        * unfold kernel_stateR, kernel_rawR; iFrame; iPureIntro; exact Hinv0.
  Qed.

  (** ** Master `kernel_stateR` Total-Correctness Specification of `CdclKernel::solve()` *)
  Theorem wp_m_solve (this : ptr) (F_orig : SatModel.cnf) (kd0 : KernelData)
      (Q : ptr -> epred) :
    kernel_stateR this 1 F_orig kd0 **
    solve_post_wand this F_orig Q
    |-- wp_method tu m_solve [this] Q.
  Proof.
    apply (wp_method_block0 tu kernel_cls QM Tint _ this); [reflexivity|].
    iIntros "[_ [Hks0 HQ]]".
    (* 1. Initial `if (this->unsat) { return 20; }` *)
    iApply (wp_unsat_ret20_guard (Remp (Some this) None Tint) _ (Kmeth Q)
              this F_orig kd0 Q emp eq_refl eq_refl
              with "[$Hks0 $HQ]").
    { intros rp. iIntros "[_ HQp]". iApply Kmeth_val_ret. iExact "HQp". }
    iSplitR; [done|].
    iIntros (Hnu0) "Hks0 HQ _".
    (* 2. `this->preprocess();` *)
    unfold kernel_stateR at 1, kernel_rawR.
    iDestruct "Hks0" as "[(Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext) %Hinv0]".
    iStep (wp_expr_mcall0 (Remp (Some this) None Tint) fn_preprocess m_preprocess _ (Kmeth Q)
              this 1
              (coreR this 1 kd0.(kd_core) ** heurR this 1 kd0.(kd_heur) **
               dbR this 1 kd0.(kd_db) ** watchR this 1 kd0.(kd_watch) **
               occR this 1 kd0.(kd_occ) ** extR this 1 kd0.(kd_ext) **
               [| KernelInv F_orig kd0 |])
              (Exists kd_pre : KernelData, kernel_stateR this 1 F_orig kd_pre))
      with "Hst Hcore Hheur Hdb Hwatch Hocc Hext";
      [reflexivity | exact m_preprocess_in_tu | reflexivity | done | |].
    - intros Qm. iIntros "(Hst & (Hcore & Hheur & Hdb & Hwatch & Hocc & Hext & %Hi0) & HQm)".
      iApply (wp_m_preprocess this F_orig kd0
                with "[Hst Hcore Hheur Hdb Hwatch Hocc Hext HQm]").
      iSplitL "Hst Hcore Hheur Hdb Hwatch Hocc Hext".
      + unfold kernel_stateR, kernel_rawR; iFrame; iPureIntro; exact Hi0.
      + iIntros (rp kd_pre) "_ Hks_pre Hrp".
        iApply ("HQm" with "[Hks_pre] Hrp"); iExists kd_pre; iExact "Hks_pre".
    - iSplitR; [iPureIntro; exact Hinv0|].
      iDestruct 1 as (kd_pre) "Hks_pre".
      (* 3. Post-preprocessing `if (this->unsat) { return 20; }` *)
      iApply (wp_unsat_ret20_guard (Remp (Some this) None Tint) _ (Kmeth Q)
                this F_orig kd_pre Q emp eq_refl eq_refl
                with "[$Hks_pre $HQ]").
      { intros rp. iIntros "[_ HQp]". iApply Kmeth_val_ret. iExact "HQp". }
      iSplitR; [done|].
      iIntros (Hnu_pre) "Hks_pre HQ _".
      (* 4. Main `while (!this->unsat)` loop proved by structural fuel induction
            with `fuel := S (kernel_solver_fuel kd_pre)` and ZERO `iLöb`! *)
      set (ρ0 := Remp (Some this) None Tint).
      set (I_solve := fun (rem : nat) =>
        (Exists kd : KernelData,
           [| kd.(kd_core).(kc_unsat) = false /\
              (kernel_solver_fuel kd < rem)%nat |] **
           kernel_stateR this 1 F_orig kd **
           solve_post_wand this F_orig Q)%I).
      iApply (wp_block_while_fuel tu ρ0 _ _ _ (Kmeth Q) I_solve
                (S (kernel_solver_fuel kd_pre))
                with "[Hks_pre HQ]").
      + (* Base `rem = 0`: `kernel_solver_fuel kd < 0` is impossible (`lia`)! *)
        unfold I_solve.
        iDestruct 1 as (kd [_ Hlt0]) "_".
        exfalso; lia.
      + (* Step `rem = S rem'`: `kernel_solver_fuel kd <= rem'` and `kc_unsat = false`! *)
        intros rem'. unfold I_solve.
        iDestruct 1 as (kd [Hnu Hfuel_lt]) "[Hks HQ]".
        assert (Hfuel_le : (kernel_solver_fuel kd <= rem')%nat) by lia.
        (* Evaluate loop condition `!this->unsat` -> `Vbool true`: *)
        unfold kernel_stateR, kernel_rawR.
        iDestruct "Hks" as "[(Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext) %Hinv]".
        iDestruct (coreR_open with "Hcore") as "(Hm & Hu & Hl & Hctail)".
        iStep (wp_cmp_not_field_bool ρ0 kernel_cls "unsat"%pstring this 1 1 kd.(kd_core).(kc_unsat))
          with "Hu Hst";
          [reflexivity|].
        iIntros (ft_w Hft_w) "[Hu Hst]".
        iDestruct (coreR_close with "[$Hm $Hu $Hl $Hctail]") as "Hcore".
        rewrite Hnu /=.
        iExists true. iSplitR; [done|].
        set (K_loop := Kloop (|> I_solve rem')
                         (Kseq (wp_block tu ρ0 [Sreturn (Some (Eint 20 Tint))]) (Kmeth Q))).
        assert (Hret_loop : forall rp : ptr, Q rp |-- K_loop (ReturnVal rp)).
        { intros rp. iIntros "HQp".
          iApply Kloop_elim_ret_val. iApply Kseq_elim_ret_val.
          iApply Kmeth_val_ret. iExact "HQp". }
        (* 4a. `int confl = this->propagate();` *)
        iStep (wp_decl_mcall0_int_ex ρ0 "confl"%pstring fn_propagate m_propagate _ K_loop
                  this 1
                  (coreR this 1 kd.(kd_core) ** raw_tailR this 1 kd ** [| KernelInv F_orig kd |])
                  (fun confl =>
                     Exists kd1 : KernelData,
                       [| kd1.(kd_core).(kc_unsat) = false /\
                          (kernel_solver_fuel kd1 <= kernel_solver_fuel kd)%nat /\
                          ((confl = -1 /\
                            kd1.(kd_core).(kc_propagated) = kd1.(kd_core).(kc_trail_sz)) \/
                           (0 <= confl /\ confl < kd1.(kd_db).(kdb_num_clauses) /\
                            z_nth kd1.(kd_db).(l_cl_garb) confl 1 = 0 /\
                            List.Forall (fun l => assign_of_core kd1.(kd_core) l = -1)
                                        (clause_of_db kd1.(kd_db) confl))) |] **
                       kernel_stateR this 1 F_orig kd1))
          with "Hst Hcore Hheur Hdb Hwatch Hocc Hext";
          [reflexivity | exact m_propagate_in_tu | reflexivity | done | |].
        * intros Qm. iIntros "(Hst & (Hcore & Hrt & %Hi) & HQm)".
          iApply (wp_m_propagate this F_orig kd Qm Hnu
                    with "[Hst Hcore Hrt HQm]").
          iSplitL "Hst Hcore Hrt".
          -- unfold kernel_stateR, kernel_rawR, raw_tailR; iFrame; iPureIntro; exact Hi.
          -- iIntros (rp confl kd1)
               "(_ & %Hnu1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & %Hfu1 & %Hconfl1) Hks1 Hrp".
             iApply ("HQm" $! rp confl with "[Hks1] Hrp").
             iExists kd1; iFrame "Hks1"; iPureIntro; exact (conj Hnu1 (conj Hfu1 Hconfl1)).
        * iSplitR; [iPureIntro; exact Hinv|].
          iIntros (confl_p confl) "Hpost1 Hconfl".
          iDestruct "Hpost1" as (kd1 [Hnu1 [Hfu1 Hconfl_or]]) "Hks1".
          iDestruct (primR_int_bound confl_p 1$m confl with "Hconfl") as "[Hconfl %Hib_confl]".
          set (ρ1 := Rbind "confl"%pstring confl_p ρ0).
          (* 4b. `if (confl >= 0)` *)
          iStep (wp_block_if_seq_r tu ρ1 _ _ _ [] (Kdel_int confl_p K_loop)
                    (bool_decide (confl >= 0))
                    (confl_p |-> primR Tint 1$m (Vint confl)))
            with "Hconfl";
            [intros ?; apply wp_cmp_local_const;
               [reflexivity | exact Hib_confl | exact int_bound_0 | reflexivity] |].
          iSplit; iIntros (Hconfl_ge) "Hconfl".
          -- (* Branch A (`confl >= 0`): conflict counter increment + `wp_conflict_analyze_branch` *)
             apply bool_decide_eq_true_1 in Hconfl_ge.
             destruct Hconfl_or as [[Hbad _] | [Hc0 [Hc_lt [Hcg0 Hcm1]]]]; [lia|].
             unfold kernel_stateR, kernel_rawR, heurR.
             iDestruct "Hks1" as "[(Hst & Hcore & (Hcf & Hheur_rest) & Hdb & Hwatch & Hocc & Hext) %Hinv1]".
             pose proof (kinv_heur F_orig kd1 Hinv1) as Hhwf1.
             pose proof (hwf_confl_bnd _ _ Hhwf1) as Hcf1_b.
             destruct (heur_inc_conflict_counters_preserves_inv_and_fuel F_orig kd1 Hinv1)
               as [Hinv1_cf Hfu1_cf].
             set (kd1_cf := {| kd_core  := kd1.(kd_core);
                               kd_heur  := heur_inc_conflicts kd1.(kd_heur);
                               kd_db    := kd1.(kd_db);
                               kd_watch := kd1.(kd_watch);
                               kd_occ   := kd1.(kd_occ);
                               kd_ext   := kd1.(kd_ext) |}) in *.
             set (cf' := (heur_inc_conflicts kd1.(kd_heur)).(kh_conflicts)).
             (* Shared continuation after `if (this->conflicts < 1000000000) conflicts++;` *)
             assert (Hafter_cf :
               forall ss_cf,
                 ss_cf =
                   [Sif None None
                      (Ebinop Beq
                        (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls)))
                                             (field_name.Id "level") false Tint))
                        (Eint 0 Tint) Tbool)
                      (Sseq [
                        Sexpr (Eassign
                          (Emember true (Ethis (Tptr (Tnamed kernel_cls)))
                                   (field_name.Id "unsat") false Tbool)
                          (Ebool true) Tbool);
                        Sreturn (Some (Eint 20 Tint))])
                      Sskip;
                    Sexpr (Emember_call true
                      (inl (fn_analyze, Direct,
                            Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint])))
                      (Ethis (Tptr (Tnamed kernel_cls)))
                      [Ecast Cl2r (Evar "confl"%pstring Tint)]);
                    Sif None None
                      (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls)))
                                           (field_name.Id "unsat") false Tbool))
                      (Sseq [Sreturn (Some (Eint 20 Tint))])
                      Sskip] ->
                 kernel_stateR this 1 F_orig kd1_cf **
                 confl_p |-> primR Tint 1$m (Vint confl) **
                 solve_post_wand this F_orig Q
                 |-- wp_block tu ρ1 ss_cf
                       (Kseq (wp_block tu ρ1 []) (Kdel_int confl_p K_loop))).
             { intros ss_cf ->.
               iIntros "(Hks1_cf & Hconfl & HQ)".
               iApply (wp_conflict_analyze_branch ρ1 "confl"%pstring
                         (Kseq (wp_block tu ρ1 []) (Kdel_int confl_p K_loop))
                         this confl_p F_orig kd1_cf confl Q emp
                         eq_refl eq_refl eq_refl Hnu1 (conj Hc0 Hc_lt) Hcg0 Hcm1
                         with "[$Hks1_cf $Hconfl $HQ]").
               - intros rp. iIntros "(Hconfl & _ & HQp)".
                 iApply Kseq_elim_ret_val.
                 iApply (Kdel_int_elim confl_p confl); [done|]. iFrame "Hconfl".
                 iApply Hret_loop. iExact "HQp".
               - iSplitR; [done|].
                 iIntros (kd2 [_ [Hnu2 Hfu2]]) "Hks2 Hconfl HQ _".
                 iApply Kseq_elim_normal. iApply wp_block_nil.
                 iApply (Kdel_int_elim confl_p confl); [done|]. iFrame "Hconfl".
                 iApply Kloop_elim_normal. iNext.
                 unfold I_solve. iExists kd2. iFrame "Hks2 HQ".
                 iPureIntro; split; [exact Hnu2 | lia]. }
             iStep (wp_block_if_then_r tu ρ1 _ _ _
                       (Kseq (wp_block tu ρ1 []) (Kdel_int confl_p K_loop))
                       (bool_decide (kd1.(kd_heur).(kh_conflicts) < 1000000000))
                       (this ,, _field (Field kernel_cls (field_name.Id "conflicts")) |-> primR Tint 1$m (Vint kd1.(kd_heur).(kh_conflicts)) **
                        this |-> structR kernel_cls 1$m))
               with "Hcf Hst";
               [intros ?; apply wp_cmp_field_const;
                  [reflexivity | unfold int_bound; lia | unfold int_bound; lia | reflexivity] |].
             iSplit; iIntros (Hcf_lt) "[Hcf Hst]".
             ++ apply bool_decide_eq_true_1 in Hcf_lt.
                assert (Heq_cf : cf' = kd1.(kd_heur).(kh_conflicts) + 1)
                  by (unfold cf', heur_inc_conflicts; simpl;
                      replace (kh_conflicts (kd_heur kd1) <? 1000000000) with true by lia; reflexivity).
                iStep (wp_stmt_op_field_const tu ρ1 kernel_cls "conflicts"%pstring Badd [] _
                          this 1 kd1.(kd_heur).(kh_conflicts) 1 (kd1.(kd_heur).(kh_conflicts) + 1))
                  with "Hcf Hst";
                  [exact cadical_tu_cpp17 | reflexivity |
                   unfold int_bound; lia | exact int_bound_1 | unfold int_bound; lia | reflexivity |].
                iIntros "Hcf Hst". iEval (rewrite -Heq_cf) in "Hcf".
                iApply wp_block_nil. iApply Kseq_elim_normal.
                iApply (Hafter_cf _ eq_refl with "[Hst Hcore Hcf Hheur_rest Hdb Hwatch Hocc Hext $Hconfl $HQ]").
                unfold kernel_stateR, kernel_rawR, heurR, kd1_cf; simpl; iFrame; iPureIntro; exact Hinv1_cf.
             ++ apply bool_decide_eq_false_1 in Hcf_lt.
                assert (Heq_cf : cf' = kd1.(kd_heur).(kh_conflicts))
                  by (unfold cf', heur_inc_conflicts; simpl;
                      replace (kh_conflicts (kd_heur kd1) <? 1000000000) with false by lia; reflexivity).
                iEval (rewrite -Heq_cf) in "Hcf".
                iApply (Hafter_cf _ eq_refl with "[Hst Hcore Hcf Hheur_rest Hdb Hwatch Hocc Hext $Hconfl $HQ]").
                unfold kernel_stateR, kernel_rawR, heurR, kd1_cf; simpl; iFrame; iPureIntro; exact Hinv1_cf.
          -- (* Branch B (`confl < 0`): propagation reached fixed point! *)
             apply bool_decide_eq_false_1 in Hconfl_ge.
             unfold kernel_stateR, kernel_rawR.
             iDestruct "Hks1" as "[(Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext) %Hinv1]".
             pose proof (kinv_core F_orig kd1 Hinv1) as Hcwf1.
             set (done_b := bool_decide (kd1.(kd_core).(kc_trail_sz) + kd1.(kd_core).(kc_eliminated_vars) =
                                         kd1.(kd_core).(kc_max_var))).
             (* 4c. `bool done_vars = this->all_assigned();` *)
             iStep (wp_decl_mcall0_bool ρ1 "done_vars"%pstring fn_all_assigned m_all_assigned _
                       (Kseq (wp_block tu ρ1 []) (Kdel_int confl_p K_loop))
                       this 1 done_b
                       (coreR this 1 kd1.(kd_core))
                       (this |-> structR kernel_cls 1$m ** coreR this 1 kd1.(kd_core)))
               with "Hst Hcore";
               [reflexivity | exact m_all_assigned_in_tu | reflexivity | done | |].
             ++ intros Qm. iIntros "(Hst & Hcore & HQm)".
                iApply (wp_m_all_assigned this 1 1 _ kd1.(kd_core) Qm Hcwf1
                          with "[$Hst $Hcore HQm]").
                iIntros (rp) "Hst Hcore Hrp".
                iApply ("HQm" with "[$Hst $Hcore] Hrp").
             ++ iIntros (dv_p) "[Hst Hcore] Hdv".
                set (ρ2 := Rbind "done_vars"%pstring dv_p ρ1).
                set (K2 := Kdel_bool dv_p (Kseq (wp_block tu ρ1 []) (Kdel_int confl_p K_loop))).
                assert (Hret_K2 : forall rp : ptr,
                  dv_p |-> primR Tbool 1$m (Vbool done_b) **
                  confl_p |-> primR Tint 1$m (Vint confl) ** Q rp
                  |-- K2 (ReturnVal rp)).
                { intros rp. iIntros "(Hdv & Hconfl & HQp)".
                  iApply (Kdel_bool_elim dv_p done_b); [done|]. iFrame "Hdv".
                  iApply Kseq_elim_ret_val.
                  iApply (Kdel_int_elim confl_p confl); [done|]. iFrame "Hconfl".
                  iApply Hret_loop. iExact "HQp". }
                (* 4d. `if (done_vars)` *)
                iStep (wp_block_if_seq_r tu ρ2 _ _ _ [] K2 done_b
                          (dv_p |-> primR Tbool 1$m (Vbool done_b)))
                  with "Hdv";
                  [intros ?; apply wp_op_local_bool_only; reflexivity |].
                iSplit; iIntros (Hdv_cond) "Hdv".
                ** (* Subbranch B1 (`done_vars == true`): `wp_check_sat_or_conflict` ("bad")! *)
                   pose proof (bool_decide_eq_true_1 _ Hdv_cond) as Hsum1.
                   iApply (wp_check_sat_or_conflict ρ2 "bad"%pstring
                             (Kseq (wp_block tu ρ2 []) K2)
                             this F_orig kd1 Q
                             (dv_p |-> primR Tbool 1$m (Vbool done_b) **
                              confl_p |-> primR Tint 1$m (Vint confl))
                             eq_refl eq_refl Hnu1 Hsum1
                             with "[Hst Hcore Hheur Hdb Hwatch Hocc Hext $HQ $Hdv $Hconfl]").
                   --- intros rp. iIntros "([Hdv Hconfl] & HQp)".
                       iApply Kseq_elim_ret_val. iApply Hret_K2. iFrame "Hdv Hconfl HQp".
                   --- iSplitL "Hst Hcore Hheur Hdb Hwatch Hocc Hext".
                       +++ unfold kernel_stateR, kernel_rawR; iFrame; iPureIntro; exact Hinv1.
                       +++ iIntros (kd2 [_ [Hnu2 Hfu2]]) "Hks2 HQ [Hdv Hconfl]".
                           iApply Kseq_elim_normal. iApply wp_block_nil.
                           iApply (Kdel_bool_elim dv_p done_b); [done|]. iFrame "Hdv".
                           iApply Kseq_elim_normal. iApply wp_block_nil.
                           iApply (Kdel_int_elim confl_p confl); [done|]. iFrame "Hconfl".
                           iApply Kloop_elim_normal. iNext.
                           unfold I_solve. iExists kd2. iFrame "Hks2 HQ".
                           iPureIntro; split; [exact Hnu2 | lia].
                ** (* Subbranch B2 (`done_vars == false`): epoch check + `reduce_learned` + `decide`! *)
                   iApply (wp_decl_bool_const tu ρ2 "did_epoch"%pstring _
                             (Kseq (wp_block tu ρ2 []) K2) false).
                   iIntros (de_p) "Hde".
                   set (ρ3 := Rbind "did_epoch"%pstring de_p ρ2).
                   set (K3 := Kdel_bool de_p (Kseq (wp_block tu ρ2 []) K2)).
                   (* Join continuation for line 2123 (`if (!did_epoch) { ... }`): *)
                   assert (Hafter_epoch :
                     forall (did_b : bool) (kd_ep : KernelData) (ss_ep : list Stmt),
                       ss_ep =
                         [Sif None None
                            (Eunop Unot (Ecast Cl2r (Evar "did_epoch"%pstring Tbool)) Tbool)
                            (Sseq [
                              Sif None None
                                (Ebinop Bge
                                  (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls)))
                                                       (field_name.Id "conflicts") false Tint))
                                  (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls)))
                                                       (field_name.Id "next_reduce") false Tint)) Tbool)
                                (Sseq [
                                  Sexpr (Emember_call true
                                    (inl (fn_reduce_learned, Direct,
                                          Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [])))
                                    (Ethis (Tptr (Tnamed kernel_cls))) [])])
                                Sskip;
                              Sdecl [Dvar "d"%pstring Tint
                                (Some (Emember_call true
                                  (inl (fn_decide, Direct,
                                        Tfunction (@FunctionType type CC_C Ar_Definite Tint [])))
                                  (Ethis (Tptr (Tnamed kernel_cls))) []))];
                              Sif None None
                                (Ebinop Beq (Ecast Cl2r (Evar "d"%pstring Tint)) (Eint 0 Tint) Tbool)
                                (Sseq [
                                  Sdecl [Dvar "bad2"%pstring Tint
                                    (Some (Emember_call true
                                      (inl (fn_find_falsified_clause, Direct,
                                            Tfunction (@FunctionType type CC_C Ar_Definite Tint [])))
                                      (Ethis (Tptr (Tnamed kernel_cls))) []))];
                                  Sif None None
                                    (Ebinop Bge (Ecast Cl2r (Evar "bad2"%pstring Tint)) (Eint 0 Tint) Tbool)
                                    (Sseq [
                                      Sif None None
                                        (Ebinop Beq
                                          (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls)))
                                                               (field_name.Id "level") false Tint))
                                          (Eint 0 Tint) Tbool)
                                        (Sseq [
                                          Sexpr (Eassign
                                            (Emember true (Ethis (Tptr (Tnamed kernel_cls)))
                                                     (field_name.Id "unsat") false Tbool)
                                            (Ebool true) Tbool);
                                          Sreturn (Some (Eint 20 Tint))])
                                        Sskip;
                                      Sexpr (Emember_call true
                                        (inl (fn_analyze, Direct,
                                              Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint])))
                                        (Ethis (Tptr (Tnamed kernel_cls)))
                                        [Ecast Cl2r (Evar "bad2"%pstring Tint)]);
                                      Sif None None
                                        (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls)))
                                                             (field_name.Id "unsat") false Tbool))
                                        (Sseq [Sreturn (Some (Eint 20 Tint))])
                                        Sskip])
                                    (Sseq [
                                      Sexpr (Emember_call true
                                        (inl (fn_extend_model, Direct,
                                              Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [])))
                                        (Ethis (Tptr (Tnamed kernel_cls))) []);
                                      Sreturn (Some (Eint 10 Tint))])])
                                Sskip])
                            Sskip] ->
                       kd_ep.(kd_core).(kc_unsat) = false ->
                       (did_b = true  -> (kernel_solver_fuel kd_ep < kernel_solver_fuel kd1)%nat) ->
                       (did_b = false -> (kernel_solver_fuel kd_ep <= kernel_solver_fuel kd1)%nat) ->
                       kernel_stateR this 1 F_orig kd_ep **
                       de_p    |-> primR Tbool 1$m (Vbool did_b) **
                       dv_p    |-> primR Tbool 1$m (Vbool done_b) **
                       confl_p |-> primR Tint 1$m (Vint confl) **
                       solve_post_wand this F_orig Q
                       |-- wp_block tu ρ3 ss_ep K3).
                   { intros did_b kd_ep ss_ep -> Hnu_ep Hdid_t Hdid_f.
                     iIntros "(Hks_ep & Hde & Hdv & Hconfl & HQ)".
                     iStep (wp_block_if_then_r tu ρ3 _ _ [] K3 (negb did_b)
                               (de_p |-> primR Tbool 1$m (Vbool did_b)))
                       with "Hde";
                       [intros ?; apply wp_cmp_not_local_bool; reflexivity |].
                     iSplit; iIntros (Hndid) "Hde".
                     - (* `!did_epoch` (`did_b = false`): `reduce_learned` check + `decide()`! *)
                       destruct did_b; [discriminate|].
                       pose proof (Hdid_f eq_refl) as Hfu_ep.
                       (* Continuation after `if (conflicts >= next_reduce) reduce_learned();` *)
                       assert (Hafter_red :
                         forall (kd_red : KernelData) (ss_red : list Stmt),
                           ss_red =
                             [Sdecl [Dvar "d"%pstring Tint
                                (Some (Emember_call true
                                  (inl (fn_decide, Direct,
                                        Tfunction (@FunctionType type CC_C Ar_Definite Tint [])))
                                  (Ethis (Tptr (Tnamed kernel_cls))) []))];
                              Sif None None
                                (Ebinop Beq (Ecast Cl2r (Evar "d"%pstring Tint)) (Eint 0 Tint) Tbool)
                                (Sseq [
                                  Sdecl [Dvar "bad2"%pstring Tint
                                    (Some (Emember_call true
                                      (inl (fn_find_falsified_clause, Direct,
                                            Tfunction (@FunctionType type CC_C Ar_Definite Tint [])))
                                      (Ethis (Tptr (Tnamed kernel_cls))) []))];
                                  Sif None None
                                    (Ebinop Bge (Ecast Cl2r (Evar "bad2"%pstring Tint)) (Eint 0 Tint) Tbool)
                                    (Sseq [
                                      Sif None None
                                        (Ebinop Beq
                                          (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls)))
                                                               (field_name.Id "level") false Tint))
                                          (Eint 0 Tint) Tbool)
                                        (Sseq [
                                          Sexpr (Eassign
                                            (Emember true (Ethis (Tptr (Tnamed kernel_cls)))
                                                     (field_name.Id "unsat") false Tbool)
                                            (Ebool true) Tbool);
                                          Sreturn (Some (Eint 20 Tint))])
                                        Sskip;
                                      Sexpr (Emember_call true
                                        (inl (fn_analyze, Direct,
                                              Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint])))
                                        (Ethis (Tptr (Tnamed kernel_cls)))
                                        [Ecast Cl2r (Evar "bad2"%pstring Tint)]);
                                      Sif None None
                                        (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed kernel_cls)))
                                                             (field_name.Id "unsat") false Tbool))
                                        (Sseq [Sreturn (Some (Eint 20 Tint))])
                                        Sskip])
                                    (Sseq [
                                      Sexpr (Emember_call true
                                        (inl (fn_extend_model, Direct,
                                              Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [])))
                                        (Ethis (Tptr (Tnamed kernel_cls))) []);
                                      Sreturn (Some (Eint 10 Tint))])])
                                Sskip] ->
                           kd_red.(kd_core).(kc_unsat) = false ->
                           (kernel_solver_fuel kd_red <= kernel_solver_fuel kd_ep)%nat ->
                           kernel_stateR this 1 F_orig kd_red **
                           de_p    |-> primR Tbool 1$m (Vbool false) **
                           dv_p    |-> primR Tbool 1$m (Vbool done_b) **
                           confl_p |-> primR Tint 1$m (Vint confl) **
                           solve_post_wand this F_orig Q
                           |-- wp_block tu ρ3 ss_red (Kseq (wp_block tu ρ3 []) K3)).
                       { intros kd_red ss_red -> Hnu_red Hfu_red.
                         unfold kernel_stateR at 1, kernel_rawR.
                         iIntros "([(Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext) %Hinv_red] & Hde & Hdv & Hconfl & HQ)".
                         (* `int d = this->decide();` *)
                         iStep (wp_decl_mcall0_int_ex ρ3 "d"%pstring fn_decide m_decide _
                                   (Kseq (wp_block tu ρ3 []) K3)
                                   this 1
                                   (coreR this 1 kd_red.(kd_core) ** heurR this 1 kd_red.(kd_heur) **
                                    dbR this 1 kd_red.(kd_db) ** watchR this 1 kd_red.(kd_watch) **
                                    occR this 1 kd_red.(kd_occ) ** extR this 1 kd_red.(kd_ext) **
                                    [| KernelInv F_orig kd_red |])
                                   (fun d_val =>
                                      Exists kd_dec : KernelData,
                                        [| (d_val = 0 /\ kd_dec = kd_red /\
                                            kd_red.(kd_core).(kc_trail_sz) + kd_red.(kd_core).(kc_eliminated_vars) =
                                              kd_red.(kd_core).(kc_max_var)) \/
                                           (d_val <> 0 /\
                                            kd_dec.(kd_core).(kc_unsat) = false /\
                                            (kernel_solver_fuel kd_dec < kernel_solver_fuel kd_red)%nat) |] **
                                        kernel_stateR this 1 F_orig kd_dec))
                           with "Hst Hcore Hheur Hdb Hwatch Hocc Hext";
                           [reflexivity | exact m_decide_in_tu | reflexivity | done | |].
                         - intros Qm. iIntros "(Hst & (Hcore & Hheur & Hdb & Hwatch & Hocc & Hext & %Hi_r) & HQm)".
                           iApply (wp_m_decide this F_orig kd_red Qm Hnu_red
                                     with "[Hst Hcore Hheur Hdb Hwatch Hocc Hext HQm]").
                           iSplitL "Hst Hcore Hheur Hdb Hwatch Hocc Hext".
                           + unfold kernel_stateR, kernel_rawR; iFrame; iPureIntro; exact Hi_r.
                           + iIntros (rp d_val kd_dec) "%Hdec_or Hks_dec Hrp".
                             iApply ("HQm" $! rp d_val with "[Hks_dec] Hrp").
                             iExists kd_dec; iFrame "Hks_dec"; iPureIntro.
                             destruct Hdec_or as [Hl_d | [Hnz_d [_ [Hnu_d [_ [_ Hfu_d]]]]]];
                               [left; exact Hl_d | right; exact (conj Hnz_d (conj Hnu_d Hfu_d))].
                         - iSplitR; [iPureIntro; exact Hinv_red|].
                           iIntros (d_p d_val) "Hpost_dec Hd".
                           iDestruct "Hpost_dec" as (kd_dec Hdec_or) "Hks_dec".
                           iDestruct (primR_int_bound d_p 1$m d_val with "Hd") as "[Hd %Hib_d]".
                           set (ρ4 := Rbind "d"%pstring d_p ρ3).
                           set (K4 := Kdel_int d_p (Kseq (wp_block tu ρ3 []) K3)).
                           (* `if (d == 0)` *)
                           iStep (wp_block_if_then_r tu ρ4 _ _ [] K4
                                     (bool_decide (d_val = 0))
                                     (d_p |-> primR Tint 1$m (Vint d_val)))
                             with "Hd";
                             [intros ?; apply wp_cmp_local_const;
                                [reflexivity | exact Hib_d | exact int_bound_0 | reflexivity] |].
                           iSplit; iIntros (Hd_cond) "Hd".
                           + (* `d == 0`: `wp_check_sat_or_conflict` ("bad2")! *)
                             apply bool_decide_eq_true_1 in Hd_cond.
                             destruct Hdec_or as [[_ [-> Hsum_red]] | [Hnz_bad _]]; [|congruence].
                             iApply (wp_check_sat_or_conflict ρ4 "bad2"%pstring
                                       (Kseq (wp_block tu ρ4 []) K4)
                                       this F_orig kd_red Q
                                       (d_p     |-> primR Tint 1$m (Vint d_val) **
                                        de_p    |-> primR Tbool 1$m (Vbool false) **
                                        dv_p    |-> primR Tbool 1$m (Vbool done_b) **
                                        confl_p |-> primR Tint 1$m (Vint confl))
                                       eq_refl eq_refl Hnu_red Hsum_red
                                       with "[$Hks_dec $HQ $Hd $Hde $Hdv $Hconfl]").
                             * intros rp. iIntros "((Hd & Hde & Hdv & Hconfl) & HQp)".
                               iApply Kseq_elim_ret_val.
                               iApply (Kdel_int_elim d_p d_val); [done|]. iFrame "Hd".
                               iApply Kseq_elim_ret_val.
                               iApply (Kdel_bool_elim de_p false); [done|]. iFrame "Hde".
                               iApply Kseq_elim_ret_val.
                               iApply Hret_K2. iFrame "Hdv Hconfl HQp".
                             * iIntros (kd2 [_ [Hnu2 Hfu2]]) "Hks2 HQ (Hd & Hde & Hdv & Hconfl)".
                               iApply Kseq_elim_normal. iApply wp_block_nil.
                               iApply (Kdel_int_elim d_p d_val); [done|]. iFrame "Hd".
                               iApply Kseq_elim_normal. iApply wp_block_nil.
                               iApply (Kdel_bool_elim de_p false); [done|]. iFrame "Hde".
                               iApply Kseq_elim_normal. iApply wp_block_nil.
                               iApply (Kdel_bool_elim dv_p done_b); [done|]. iFrame "Hdv".
                               iApply Kseq_elim_normal. iApply wp_block_nil.
                               iApply (Kdel_int_elim confl_p confl); [done|]. iFrame "Hconfl".
                               iApply Kloop_elim_normal. iNext.
                               unfold I_solve. iExists kd2. iFrame "Hks2 HQ".
                               iPureIntro; split; [exact Hnu2 | lia].
                           + (* `d != 0`: strict fuel decrease `kernel_solver_fuel kd_dec < kernel_solver_fuel kd_red <= rem'`! *)
                             apply bool_decide_eq_false_1 in Hd_cond.
                             destruct Hdec_or as [[Hd0_bad _] | [_ [Hnu_dec Hfu_dec]]]; [congruence|].
                             iApply wp_block_nil.
                             iApply (Kdel_int_elim d_p d_val); [done|]. iFrame "Hd".
                             iApply Kseq_elim_normal. iApply wp_block_nil.
                             iApply (Kdel_bool_elim de_p false); [done|]. iFrame "Hde".
                             iApply Kseq_elim_normal. iApply wp_block_nil.
                             iApply (Kdel_bool_elim dv_p done_b); [done|]. iFrame "Hdv".
                             iApply Kseq_elim_normal. iApply wp_block_nil.
                             iApply (Kdel_int_elim confl_p confl); [done|]. iFrame "Hconfl".
                             iApply Kloop_elim_normal. iNext.
                             unfold I_solve. iExists kd_dec. iFrame "Hks_dec HQ".
                             iPureIntro; split; [exact Hnu_dec | lia]. }
                       (* Step through `if (this->conflicts >= this->next_reduce) { this->reduce_learned(); }` *)
                       unfold kernel_stateR, kernel_rawR.
                       iDestruct "Hks_ep" as "[(Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext) %Hinv_ep]".
                       iDestruct (heurR_open with "Hheur") as "(Hcf & Hridx & Hnres & Hnred & Hninp & Hrrem & Hhtail)".
                       pose proof (kinv_heur F_orig kd_ep Hinv_ep) as Hhwf_ep.
                       pose proof (hwf_confl_bnd _ _ Hhwf_ep) as Hcf_ep_b.
                       pose proof (hwf_nred_bnd _ _ Hhwf_ep) as Hnred_ep_b.
                       iStep (wp_block_if_then_r tu ρ3 _ _ _ (Kseq (wp_block tu ρ3 []) K3)
                                 (bool_decide (kd_ep.(kd_heur).(kh_conflicts) >= kd_ep.(kd_heur).(kh_next_reduce)))
                                 (this ,, _field (Field kernel_cls (field_name.Id "conflicts"))   |-> primR Tint 1$m (Vint kd_ep.(kd_heur).(kh_conflicts)) **
                                  this |-> structR kernel_cls 1$m **
                                  this ,, _field (Field kernel_cls (field_name.Id "next_reduce")) |-> primR Tint 1$m (Vint kd_ep.(kd_heur).(kh_next_reduce))))
                         with "Hcf Hst Hnred";
                         [intros ?; apply wp_cmp_fields;
                            [reflexivity | unfold int_bound; lia | unfold int_bound; lia | reflexivity] |].
                       iSplit; iIntros (Hred_cond) "(Hcf & Hst & Hnred)";
                         iDestruct (heurR_close with "[$Hcf $Hridx $Hnres $Hnred $Hninp $Hrrem $Hhtail]") as "Hheur".
                       + (* `conflicts >= next_reduce` -> `this->reduce_learned();` *)
                         iStep (wp_expr_mcall0 ρ3 fn_reduce_learned m_reduce_learned [] _
                                   this 1
                                   (coreR this 1 kd_ep.(kd_core) ** raw_tailR this 1 kd_ep **
                                    [| KernelInv F_orig kd_ep |])
                                   (Exists kd_red : KernelData,
                                      [| kd_red.(kd_core).(kc_unsat) = kd_ep.(kd_core).(kc_unsat) /\
                                         kernel_solver_fuel kd_red = kernel_solver_fuel kd_ep |] **
                                      kernel_stateR this 1 F_orig kd_red))
                           with "Hst Hcore Hheur Hdb Hwatch Hocc Hext";
                           [reflexivity | exact m_reduce_learned_in_tu | reflexivity | done | |].
                         * intros Qm. iIntros "(Hst & (Hcore & Hrt & %Hi_ep) & HQm)".
                           iApply (wp_m_reduce_learned this F_orig kd_ep
                                     with "[Hst Hcore Hrt HQm]").
                           iSplitL "Hst Hcore Hrt".
                           -- unfold kernel_stateR, kernel_rawR, raw_tailR; iFrame; iPureIntro; exact Hi_ep.
                           -- iIntros (rp kd_red) "(_ & %Hu_r & _ & _ & _ & _ & %Hfu_r) Hks_red Hrp".
                              iApply ("HQm" with "[Hks_red] Hrp").
                              iExists kd_red; iFrame "Hks_red"; iPureIntro; exact (conj Hu_r Hfu_r).
                         * iSplitR; [iPureIntro; exact Hinv_ep|].
                           iDestruct 1 as (kd_red [Hu_r Hfu_r]) "Hks_red".
                           rewrite Hnu_ep in Hu_r.
                           iApply wp_block_nil. iApply Kseq_elim_normal.
                           iApply (Hafter_red kd_red _ eq_refl Hu_r ltac:(lia)
                                     with "[$Hks_red $Hde $Hdv $Hconfl $HQ]").
                       + (* `conflicts < next_reduce`: skip `reduce_learned` *)
                         iApply (Hafter_red kd_ep _ eq_refl Hnu_ep (Nat.le_refl _)
                                   with "[Hst Hcore Hheur Hdb Hwatch Hocc Hext $Hde $Hdv $Hconfl $HQ]").
                         unfold kernel_stateR, kernel_rawR; iFrame; iPureIntro; exact Hinv_ep.
                     - (* `did_epoch = true` (`!did_b = false`): epoch step already strictly decreased fuel! *)
                       destruct did_b; [|discriminate].
                       pose proof (Hdid_t eq_refl) as Hfu_lt.
                       iApply wp_block_nil.
                       iApply (Kdel_bool_elim de_p true); [done|]. iFrame "Hde".
                       iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply (Kdel_bool_elim dv_p done_b); [done|]. iFrame "Hdv".
                       iApply Kseq_elim_normal. iApply wp_block_nil.
                       iApply (Kdel_int_elim confl_p confl); [done|]. iFrame "Hconfl".
                       iApply Kloop_elim_normal. iNext.
                       unfold I_solve. iExists kd_ep. iFrame "Hks_ep HQ".
                       iPureIntro; split; [exact Hnu_ep | lia]. }
                   (* 4e. `if (this->restarts_rem > 0) { ... }` *)
                   pose proof (kinv_heur F_orig kd1 Hinv1) as Hhwf1.
                   pose proof (hwf_rrem_bnd _ _ Hhwf1) as Hrrem1_b.
                   pose proof (hwf_confl_bnd _ _ Hhwf1) as Hcf1_b.
                   pose proof (hwf_ninp_bnd _ _ Hhwf1) as Hninp1_b.
                   pose proof (hwf_nres_bnd _ _ Hhwf1) as Hnres1_b.
                   pose proof (cwf_vars_bnd _ _ Hcwf1) as HN1_b.
                   pose proof (cwf_lvl_bnd _ _ Hcwf1) as Hlvl1_b.
                   iDestruct (heurR_open with "Hheur") as "(Hcf & Hridx & Hnres & Hnred & Hninp & Hrrem & Hhtail)".
                   iStep (wp_block_if_then_r tu ρ3 _ _ _ K3
                             (bool_decide (kd1.(kd_heur).(kh_restarts_rem) > 0))
                             (this ,, _field (Field kernel_cls (field_name.Id "restarts_rem")) |-> primR Tint 1$m (Vint kd1.(kd_heur).(kh_restarts_rem)) **
                              this |-> structR kernel_cls 1$m))
                     with "Hrrem Hst";
                     [intros ?; apply wp_cmp_field_const;
                        [reflexivity | unfold int_bound; lia | exact int_bound_0 | reflexivity] |].
                   iSplit; iIntros (Hrrem_gt) "[Hrrem Hst]".
                   --- (* `restarts_rem > 0`: check `if (conflicts >= next_inprobe) ... else if (level > 0) ...` *)
                       apply bool_decide_eq_true_1 in Hrrem_gt.
                       assert (Hrrem_pos : 0 < kd1.(kd_heur).(kh_restarts_rem)) by lia.
                       pose proof (heur_dec_restarts_rem_preserves_inv F_orig kd1 Hinv1 Hrrem_pos)
                         as Hinv1_dec.
                       set (kd1_dec := {| kd_core  := kd1.(kd_core);
                                          kd_heur  := heur_dec_restarts_rem kd1.(kd_heur);
                                          kd_db    := kd1.(kd_db);
                                          kd_watch := kd1.(kd_watch);
                                          kd_occ   := kd1.(kd_occ);
                                          kd_ext   := kd1.(kd_ext) |}).
                       iDestruct (coreR_open with "Hcore") as "(Hm1 & Hu1 & Hl1 & Hctail1)".
                       set (b_inp := bool_decide (kd1.(kd_heur).(kh_conflicts) >= kd1.(kd_heur).(kh_next_inprobe))).
                       set (b_lvl := bool_decide (kd1.(kd_core).(kc_level) > 0)).
                       iStep (wp_block_if_elsif_r tu ρ3 _ _ _ _ [] _ b_inp b_lvl
                                 (this ,, _field (Field kernel_cls (field_name.Id "conflicts"))    |-> primR Tint 1$m (Vint kd1.(kd_heur).(kh_conflicts)) **
                                  this |-> structR kernel_cls 1$m **
                                  this ,, _field (Field kernel_cls (field_name.Id "next_inprobe")) |-> primR Tint 1$m (Vint kd1.(kd_heur).(kh_next_inprobe)) **
                                  this ,, _field (Field kernel_cls (field_name.Id "level"))        |-> primR Tint 1$m (Vint kd1.(kd_core).(kc_level))))
                         with "Hcf Hst Hninp Hl1".
                       +++ (* `cond1`: `this->conflicts >= this->next_inprobe` *)
                           intros Kc1. iIntros "[(Hcf & Hst & Hninp & Hl1) HKc1]".
                           iApply (wp_cmp_fields tu ρ3 Bge kernel_cls "conflicts"%pstring "next_inprobe"%pstring
                                     this 1 1 1 kd1.(kd_heur).(kh_conflicts) kd1.(kd_heur).(kh_next_inprobe) b_inp
                                     with "[$Hcf $Hst $Hninp Hl1 HKc1]");
                             [reflexivity | unfold int_bound; lia | unfold int_bound; lia | reflexivity |].
                           iIntros (ft1 Hft1) "(Hcf & Hst & Hninp)".
                           iApply ("HKc1" with "[%] [$Hcf $Hst $Hninp $Hl1]"); exact Hft1.
                       +++ (* `cond2`: `this->level > 0` *)
                           intros Kc2. iIntros "[(Hcf & Hst & Hninp & Hl1) HKc2]".
                           iApply (wp_cmp_field_const tu ρ3 Bgt kernel_cls "level"%pstring
                                     this 1 1 kd1.(kd_core).(kc_level) 0 b_lvl
                                     with "[$Hl1 $Hst Hcf Hninp HKc2]");
                             [reflexivity |
                              unfold int_bound, MAX_KERNEL_VARS in *; lia |
                              exact int_bound_0 | reflexivity |].
                           iIntros (ft2 Hft2) "[Hl1 Hst]".
                           iApply ("HKc2" with "[%] [$Hcf $Hst $Hninp $Hl1]"); exact Hft2.
                       +++ iSplit; [|iSplit].
                           *** (* Epoch Branch 1 (`conflicts >= next_inprobe`):
                                  `restarts_rem--; inprocess(); if (unsat) return 20; did_epoch = true;` *)
                               iIntros (_) "(Hcf & Hst & Hninp & Hl1)".
                               iDestruct (coreR_close with "[$Hm1 $Hu1 $Hl1 $Hctail1]") as "Hcore".
                               iStep (wp_stmt_op_field_const tu ρ3 kernel_cls "restarts_rem"%pstring Bsub _ _
                                         this 1 kd1.(kd_heur).(kh_restarts_rem) 1 (kd1.(kd_heur).(kh_restarts_rem) - 1))
                                 with "Hrrem Hst";
                                 [exact cadical_tu_cpp17 | reflexivity |
                                  unfold int_bound; lia | exact int_bound_1 | unfold int_bound; lia | reflexivity |].
                               iIntros "Hrrem Hst".
                               iDestruct (heurR_close this 1 (heur_dec_restarts_rem kd1.(kd_heur))
                                            with "[$Hcf $Hridx $Hnres $Hnred $Hninp $Hrrem $Hhtail]") as "Hheur_dec".
                               iStep (wp_expr_mcall0 ρ3 fn_inprocess m_inprocess _ _ this 1
                                         (coreR this 1 kd1_dec.(kd_core) **
                                          raw_tailR this 1 kd1_dec **
                                          [| KernelInv F_orig kd1_dec |])
                                         (Exists kd_inp : KernelData,
                                            [| kd_inp.(kd_core).(kc_max_var) = kd1.(kd_core).(kc_max_var) /\
                                               kd_inp.(kd_heur).(kh_restarts_rem) = kd1.(kd_heur).(kh_restarts_rem) - 1 |] **
                                            kernel_stateR this 1 F_orig kd_inp))
                                 with "Hst Hcore Hheur_dec Hdb Hwatch Hocc Hext";
                                 [reflexivity | exact m_inprocess_in_tu | reflexivity | done | |].
                               ---- intros Qm.
                                    iIntros "(Hst & (Hcore & Hrt & %Hi_dec) & HQm)".
                                    iApply (wp_m_inprocess this F_orig kd1_dec
                                              with "[Hst Hcore Hrt HQm]").
                                    iSplitL "Hst Hcore Hrt".
                                    ++++ unfold kernel_stateR, kernel_rawR, raw_tailR; iFrame; iPureIntro; exact Hi_dec.
                                    ++++ iIntros (rp kd_inp) "(%Hmv_i & %Hrr_i & _) Hks_inp Hrp".
                                         iApply ("HQm" with "[Hks_inp] Hrp").
                                         iExists kd_inp; iFrame "Hks_inp"; iPureIntro; exact (conj Hmv_i Hrr_i).
                               ---- iSplitR; [iPureIntro; exact Hinv1_dec|].
                                    iDestruct 1 as (kd_inp [Hmv_inp Hrr_inp]) "Hks_inp".
                                    pose proof (epoch_step_fuel_lt kd1 kd_inp Hrrem_pos Hmv_inp Hrr_inp)
                                      as Hfu_inp_lt.
                                    iApply (wp_unsat_ret20_guard ρ3 _ _ this F_orig kd_inp Q
                                              (de_p    |-> primR Tbool 1$m (Vbool false) **
                                                dv_p    |-> primR Tbool 1$m (Vbool done_b) **
                                                confl_p |-> primR Tint 1$m (Vint confl))
                                              eq_refl eq_refl
                                              with "[$Hks_inp $HQ $Hde $Hdv $Hconfl]").
                                    ++++ intros rp. iIntros "((Hde & Hdv & Hconfl) & HQp)".
                                         iApply Kseq_elim_ret_val. iApply Kseq_elim_ret_val.
                                         iApply (Kdel_bool_elim de_p false); [done|]. iFrame "Hde".
                                         iApply Kseq_elim_ret_val.
                                         iApply Hret_K2. iFrame "Hdv Hconfl HQp".
                                    ++++ iIntros (Hnu_inp) "Hks_inp HQ (Hde & Hdv & Hconfl)".
                                         iStep (wp_stmt_set_local_bool tu ρ3 "did_epoch"%pstring [] _ de_p false true)
                                           with "Hde";
                                           [exact cadical_tu_cpp17 | reflexivity |].
                                         iIntros "Hde".
                                         iApply wp_block_nil. iApply Kseq_elim_normal.
                                         iApply wp_block_nil. iApply Kseq_elim_normal.
                                         iApply (Hafter_epoch true kd_inp _ eq_refl Hnu_inp
                                                   (fun _ => Hfu_inp_lt) (fun Hbad : true = false => False_ind _ (ltac:(discriminate) : False))
                                                   with "[$Hks_inp $Hde $Hdv $Hconfl $HQ]").
                           *** (* Epoch Branch 2 (`conflicts < next_inprobe /\ level > 0`):
                                  `if (conflicts >= next_restart) { restarts_rem--; restart(); did_epoch = true; }` *)
                               iIntros (_) "(Hcf & Hst & Hninp & Hl1)".
                               iDestruct (coreR_close with "[$Hm1 $Hu1 $Hl1 $Hctail1]") as "Hcore".
                               iStep (wp_block_if_then_r tu ρ3 _ _ [] _
                                         (bool_decide (kd1.(kd_heur).(kh_conflicts) >= kd1.(kd_heur).(kh_next_restart)))
                                         (this ,, _field (Field kernel_cls (field_name.Id "conflicts"))    |-> primR Tint 1$m (Vint kd1.(kd_heur).(kh_conflicts)) **
                                          this |-> structR kernel_cls 1$m **
                                          this ,, _field (Field kernel_cls (field_name.Id "next_restart")) |-> primR Tint 1$m (Vint kd1.(kd_heur).(kh_next_restart))))
                                 with "Hcf Hst Hnres";
                                 [intros ?; apply wp_cmp_fields;
                                    [reflexivity | unfold int_bound; lia | unfold int_bound; lia | reflexivity] |].
                               iSplit; iIntros (Hres_cond) "(Hcf & Hst & Hnres)".
                               ---- (* `conflicts >= next_restart`: `restarts_rem--; restart(); did_epoch = true;` *)
                                    iStep (wp_stmt_op_field_const tu ρ3 kernel_cls "restarts_rem"%pstring Bsub _ _
                                              this 1 kd1.(kd_heur).(kh_restarts_rem) 1 (kd1.(kd_heur).(kh_restarts_rem) - 1))
                                      with "Hrrem Hst";
                                      [exact cadical_tu_cpp17 | reflexivity |
                                       unfold int_bound; lia | exact int_bound_1 | unfold int_bound; lia | reflexivity |].
                                    iIntros "Hrrem Hst".
                                    iDestruct (heurR_close this 1 (heur_dec_restarts_rem kd1.(kd_heur))
                                                 with "[$Hcf $Hridx $Hnres $Hnred $Hninp $Hrrem $Hhtail]") as "Hheur_dec".
                                    iStep (wp_expr_mcall0 ρ3 fn_restart m_restart _ _ this 1
                                              (coreR this 1 kd1_dec.(kd_core) **
                                               raw_tailR this 1 kd1_dec **
                                               [| KernelInv F_orig kd1_dec |])
                                              (Exists kd_res : KernelData,
                                                 [| kd_res.(kd_core).(kc_max_var) = kd1.(kd_core).(kc_max_var) /\
                                                    kd_res.(kd_core).(kc_unsat) = kd1.(kd_core).(kc_unsat) /\
                                                    kd_res.(kd_heur).(kh_restarts_rem) = kd1.(kd_heur).(kh_restarts_rem) - 1 |] **
                                                 kernel_stateR this 1 F_orig kd_res))
                                      with "Hst Hcore Hheur_dec Hdb Hwatch Hocc Hext";
                                      [reflexivity | exact m_restart_in_tu | reflexivity | done | |].
                                    ++++ intros Qm.
                                         iIntros "(Hst & (Hcore & Hrt & %Hi_dec) & HQm)".
                                         iApply (wp_m_restart this F_orig kd1_dec
                                                   with "[Hst Hcore Hrt HQm]").
                                         iSplitL "Hst Hcore Hrt".
                                         **** unfold kernel_stateR, kernel_rawR, raw_tailR; iFrame; iPureIntro; exact Hi_dec.
                                         **** iIntros (rp kd_res) "(%Hmv_rs & %Hu_rs & _ & %Hrr_rs & _) Hks_res Hrp".
                                              iApply ("HQm" with "[Hks_res] Hrp").
                                              iExists kd_res; iFrame "Hks_res"; iPureIntro; exact (conj Hmv_rs (conj Hu_rs Hrr_rs)).
                                    ++++ iSplitR; [iPureIntro; exact Hinv1_dec|].
                                         iDestruct 1 as (kd_res [Hmv_rs [Hu_rs Hrr_rs]]) "Hks_res".
                                         rewrite Hnu1 in Hu_rs.
                                         pose proof (epoch_step_fuel_lt kd1 kd_res Hrrem_pos Hmv_rs Hrr_rs)
                                           as Hfu_rs_lt.
                                         iStep (wp_stmt_set_local_bool tu ρ3 "did_epoch"%pstring [] _ de_p false true)
                                           with "Hde";
                                           [exact cadical_tu_cpp17 | reflexivity |].
                                         iIntros "Hde".
                                         iApply wp_block_nil. iApply Kseq_elim_normal.
                                         iApply wp_block_nil. iApply Kseq_elim_normal.
                                         iApply wp_block_nil. iApply Kseq_elim_normal.
                                         iApply (Hafter_epoch true kd_res _ eq_refl Hu_rs
                                                   (fun _ => Hfu_rs_lt) (fun Hbad : true = false => False_ind _ (ltac:(discriminate) : False))
                                                   with "[$Hks_res $Hde $Hdv $Hconfl $HQ]").
                               ---- (* `conflicts < next_restart`: no restart *)
                                    iDestruct (heurR_close with "[$Hcf $Hridx $Hnres $Hnred $Hninp $Hrrem $Hhtail]") as "Hheur".
                                    iApply wp_block_nil. iApply Kseq_elim_normal.
                                    iApply wp_block_nil. iApply Kseq_elim_normal.
                                    iApply (Hafter_epoch false kd1 _ eq_refl Hnu1
                                              (fun Hbad : false = true => False_ind _ (ltac:(discriminate) : False))
                                              (fun _ => Nat.le_refl _)
                                              with "[Hst Hcore Hheur Hdb Hwatch Hocc Hext $Hde $Hdv $Hconfl $HQ]").
                                    unfold kernel_stateR, kernel_rawR; iFrame; iPureIntro; exact Hinv1.
                           *** (* Epoch Branch 3 (`conflicts < next_inprobe /\ level <= 0`): no epoch *)
                               iIntros (_) "(Hcf & Hst & Hninp & Hl1)".
                               iDestruct (coreR_close with "[$Hm1 $Hu1 $Hl1 $Hctail1]") as "Hcore".
                               iDestruct (heurR_close with "[$Hcf $Hridx $Hnres $Hnred $Hninp $Hrrem $Hhtail]") as "Hheur".
                               iApply wp_block_nil. iApply Kseq_elim_normal.
                               iApply (Hafter_epoch false kd1 _ eq_refl Hnu1
                                         (fun Hbad : false = true => False_ind _ (ltac:(discriminate) : False))
                                         (fun _ => Nat.le_refl _)
                                         with "[Hst Hcore Hheur Hdb Hwatch Hocc Hext $Hde $Hdv $Hconfl $HQ]").
                               unfold kernel_stateR, kernel_rawR; iFrame; iPureIntro; exact Hinv1.
                   --- (* `restarts_rem <= 0`: skip epoch check directly to `if (!did_epoch)` *)
                       iDestruct (heurR_close with "[$Hcf $Hridx $Hnres $Hnred $Hninp $Hrrem $Hhtail]") as "Hheur".
                       iApply (Hafter_epoch false kd1 _ eq_refl Hnu1
                                 (fun Hbad : false = true => False_ind _ (ltac:(discriminate) : False))
                                 (fun _ => Nat.le_refl _)
                                 with "[Hst Hcore Hheur Hdb Hwatch Hocc Hext $Hde $Hdv $Hconfl $HQ]").
                       unfold kernel_stateR, kernel_rawR; iFrame; iPureIntro; exact Hinv1.
      + (* Establish initial `I_solve (S (kernel_solver_fuel kd_pre))` *)
        unfold I_solve. iExists kd_pre. iFrame "Hks_pre HQ".
        iPureIntro; split; [exact Hnu_pre | lia].
  Qed.

  (** ** Unconditional End-to-End Layer-1 `cadical_inproc_kernelR` Theorem for `solve()` *)
  Theorem wp_kernel_solve_end_to_end (this : ptr)
      (F_orig : SatModel.cnf) (S0 : CdclModel.SolverState)
      (stk0 : list (SatModel.lit * SatModel.clause))
      (elim0 : SatModel.var -> bool)
      (M0 : SatModel.valuation)
      (Q : ptr -> epred) :
    this |-> cadical_inproc_kernelR 1 F_orig S0 stk0 elim0 M0 **
    (Forall (p : ptr) (ret : Z) S' stk' elim' M_ext',
       [| (ret = 10 \/ ret = 20) /\
          (ret = 10 ->
             SatModel.satisfiable F_orig /\
             SatModel.sat_cnf M_ext' F_orig /\
             SatModel.sat_cnf
               (InprocessingModel.reconstructed_model stk' S'.(CdclModel.st_assign))
               F_orig /\
             (forall v, 1 <= v <= S'.(CdclModel.st_num_vars) ->
                M_ext' v =
                  InprocessingModel.reconstructed_model stk' S'.(CdclModel.st_assign) v)) /\
          (ret = 20 ->
             SatModel.unsatisfiable F_orig) |] -*
       this |-> cadical_inproc_kernelR 1 F_orig S' stk' elim' M_ext' -*
       p |-> primR Tint 1$m (Vint ret) -*
       Q p)
    |-- wp_method cadical_core_cpp.source kernel_solve_ast [this] Q.
  Proof.
    iIntros "[Hrep HQ]".
    iDestruct (cadical_inproc_kernelR_to_stateR with "Hrep") as (kd0) "[Hks0 _]".
    iApply (wp_m_solve this F_orig kd0 Q with "[$Hks0 $HQ]").
  Qed.

  (* ======================================================================== *)
  (** ** 5. Layer-1 Soundness Corollaries for `CdclKernel`                    *)
  (* ======================================================================== *)

  Corollary cadical_kernel_sat_model_sound (this : ptr) (q : Qp)
      (F_orig : SatModel.cnf) (S' : CdclModel.SolverState)
      (stk' : list (SatModel.lit * SatModel.clause))
      (elim_set' : SatModel.var -> bool)
      (M_ext' : SatModel.valuation) :
    this |-> inproc_solverR (InprocCdclSolverRep:=cadical_inproc_solver_rep)
               q F_orig S' stk' elim_set' M_ext' **
    [| inproc_solve_post_state F_orig 10 S' stk' elim_set' M_ext' |] |--
    this |-> inproc_solverR (InprocCdclSolverRep:=cadical_inproc_solver_rep)
               q F_orig S' stk' elim_set' M_ext' **
    [| SatModel.satisfiable F_orig /\
       SatModel.sat_cnf M_ext' F_orig /\
       SatModel.sat_cnf
         (InprocessingModel.reconstructed_model stk' S'.(CdclModel.st_assign))
         F_orig |].
  Proof.
    exact (variant_inproc_solve_sat_model_sound
             (ISR:=cadical_inproc_solver_rep)
             this q F_orig S' stk' elim_set' M_ext' 10 eq_refl).
  Qed.

  Corollary cadical_kernel_unsat_sound (this : ptr) (q : Qp)
      (F_orig : SatModel.cnf) (S' : CdclModel.SolverState)
      (stk' : list (SatModel.lit * SatModel.clause))
      (elim_set' : SatModel.var -> bool)
      (M_ext' : SatModel.valuation) :
    this |-> inproc_solverR (InprocCdclSolverRep:=cadical_inproc_solver_rep)
               q F_orig S' stk' elim_set' M_ext' **
    [| inproc_solve_post_state F_orig 20 S' stk' elim_set' M_ext' |] |--
    this |-> inproc_solverR (InprocCdclSolverRep:=cadical_inproc_solver_rep)
               q F_orig S' stk' elim_set' M_ext' **
    [| SatModel.unsatisfiable F_orig |].
  Proof.
    exact (variant_inproc_solve_unsat_sound
             (ISR:=cadical_inproc_solver_rep)
             this q F_orig S' stk' elim_set' M_ext' 20 eq_refl).
  Qed.

End CaDiCaLKernel.
