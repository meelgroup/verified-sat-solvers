(** * IncrementalSolveProof: End-to-End Total-Correctness Verification of
 *    `CaDiCaL::IncrementalKernel` (`preprocess_full`, `inprocess_full`,
 *    `analyze_with_shrink`, `solve`, and Layer-1 `IncrementalCdclSolverRep`)
 *
 * Machine-checked SkyLabs BRiCk (`wp_method inc_tu`) total-correctness proofs
 * over the Clang/`cpp2v`-extracted AST of `src/incremental_kernel.cpp`
 * (lines 4630-5443) with:
 *   - ZERO `Admitted`, ZERO `Abort`, ZERO `admit`
 *   - ZERO custom `Axiom` / `Parameter` / `Conjecture`
 *   - ZERO assumed `*_spec` method contracts
 *   - ZERO `iLöb` — every C++ `while` loop verified by finite-fuel structural
 *     induction (`wp_block_while_fuel`) over explicit `nat` measures.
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
  CdclCoreProof InprocBaseProof InprocProof
  IncBrickTac IncArenaProof IncRestoreProof
  AdvBinaryPassesProof AdvEquivPassesProof AdvProbeShrinkProof AdvElimPassesProof
  SearchLocalProof IncCoreExtractProof.

From CaDiCaLVerif.cadical Require KernelProof.

Open Scope Z_scope.
#[local] Arguments conj {_ _} & _ _.
#[local] Arguments or_introl {_ _} & _.
#[local] Arguments or_intror {_ _} & _.

#[local] Ltac find_last_sep P :=
  lazymatch P with
  | (_ ** ?R)%I => find_last_sep R
  | ?R => R
  end.

#[local] Ltac solve_local_inc :=
  first [ reflexivity
        | assumption
        | unfold _local in *; cbn [get_location];
          repeat (case_decide; [first [discriminate | reflexivity] | try congruence]);
          first [reflexivity | assumption] ].

(* ========================================================================== *)
(** ** 1. Pure Orchestration, Conflict-Shrink, & Termination Bridges          *)
(* ========================================================================== *)

Section PureSolveBridges.

  (** Uniform postcondition across `preprocess_full()` and `inprocess_full()`
      (`IncPassPost` without `kh_conflicts`, since `k->preprocess()`,
      `k->inprocess()`, and `next_inprobe` may update conflict-schedule fields
      while preserving `kc_max_var` and `kh_restarts_rem`): *)
  Definition IncOrchPost (idt idt' : IncData) : Prop :=
    idt'.(id_kd).(kd_core).(kc_max_var)      = idt.(id_kd).(kd_core).(kc_max_var) /\
    idt'.(id_ctrl).(ic_kp)                   = idt.(id_ctrl).(ic_kp) /\
    idt'.(id_ctrl).(ic_var_cap)              = idt.(id_ctrl).(ic_var_cap) /\
    idt'.(id_ctrl).(ic_assump_conflict)      = idt.(id_ctrl).(ic_assump_conflict) /\
    idt'.(id_orig)                           = idt.(id_orig) /\
    idt'.(id_query)                          = idt.(id_query) /\
    idt'.(id_prot).(ip_num_protected)        = idt.(id_prot).(ip_num_protected) /\
    idt'.(id_prot).(l_uvar)                  = idt.(id_prot).(l_uvar) /\
    idt'.(id_prot).(l_frozen)                = idt.(id_prot).(l_frozen) /\
    idt'.(id_prot).(l_prot)                  = idt.(id_prot).(l_prot) /\
    idt'.(id_kd).(kd_heur).(kh_restarts_rem) = idt.(id_kd).(kd_heur).(kh_restarts_rem) /\
    (idt.(id_ctrl).(ic_perm_unsat) = true ->
     idt'.(id_ctrl).(ic_perm_unsat) = true /\ idt'.(id_kd).(kd_core).(kc_unsat) = true) /\
    (idt'.(id_kd).(kd_core).(kc_unsat) = false ->
     idt'.(id_ctrl).(ic_perm_unsat) = false /\
     idt'.(id_kd).(kd_core).(kc_level) = 0 /\
     idt'.(id_ctrl).(ic_assump_level) = 0).

  Lemma IncPassPost_to_OrchPost (idt idt' : IncData) :
    IncPassPost idt idt' ->
    IncOrchPost idt idt'.
  Proof.
    intros (Hm & Hk & Hvc & Hac & Ho & Hq & Hnp & Hu & Hf & Hp & _ & Hrr & Hpu & Hnu).
    exact (conj Hm (conj Hk (conj Hvc (conj Hac (conj Ho (conj Hq
           (conj Hnp (conj Hu (conj Hf (conj Hp (conj Hrr (conj Hpu Hnu)))))))))))).
  Qed.

  Lemma IncOrchPost_trans (idt0 idt1 idt2 : IncData) :
    IncOrchPost idt0 idt1 ->
    IncOrchPost idt1 idt2 ->
    IncOrchPost idt0 idt2.
  Proof.
    intros (Hm1 & Hk1 & Hvc1 & Hac1 & Ho1 & Hq1 & Hnp1 & Hu1 & Hf1 & Hp1 & Hrr1 & Hpu1 & _)
           (Hm2 & Hk2 & Hvc2 & Hac2 & Ho2 & Hq2 & Hnp2 & Hu2 & Hf2 & Hp2 & Hrr2 & Hpu2 & Hnu2).
    refine (conj (eq_trans Hm2 Hm1)
           (conj (eq_trans Hk2 Hk1)
           (conj (eq_trans Hvc2 Hvc1)
           (conj (eq_trans Hac2 Hac1)
           (conj (eq_trans Ho2 Ho1)
           (conj (eq_trans Hq2 Hq1)
           (conj (eq_trans Hnp2 Hnp1)
           (conj (eq_trans Hu2 Hu1)
           (conj (eq_trans Hf2 Hf1)
           (conj (eq_trans Hp2 Hp1)
           (conj (eq_trans Hrr2 Hrr1)
           (conj (fun Hp0 => Hpu2 (proj1 (Hpu1 Hp0))) Hnu2)))))))))))).
  Qed.

  Lemma IncOrchPost_set_perm_unsat (idt : IncData) :
    idt.(id_kd).(kd_core).(kc_unsat) = true ->
    IncOrchPost idt (idt_set_perm_unsat idt).
  Proof.
    intros Hku; exact (IncPassPost_to_OrchPost _ _ (IncPassPost_set_perm_unsat idt Hku)).
  Qed.

  (** Epoch step strict fuel decrease (`restarts_rem` decremented by `1`): *)
  Lemma inc_epoch_step_fuel_lt (kd0 kd' : KernelData) :
    0 < kd0.(kd_heur).(kh_restarts_rem) ->
    kd'.(kd_core).(kc_max_var) = kd0.(kd_core).(kc_max_var) ->
    kd'.(kd_heur).(kh_restarts_rem) = kd0.(kd_heur).(kh_restarts_rem) - 1 ->
    (kernel_solver_fuel kd' < kernel_solver_fuel kd0)%nat.
  Proof.
    intros Hpos Hmv Hrr.
    unfold kernel_solver_fuel; rewrite Hmv Hrr.
    replace (Z.to_nat (kh_restarts_rem (kd_heur kd0)))
      with (S (Z.to_nat (kh_restarts_rem (kd_heur kd0) - 1))) by lia.
    apply TerminationModel.solver_fuel_epoch_lt.
  Qed.

  (** Under `IncActiveInv` with `ip_num_protected = 0`, there are zero active
      assumptions (`assump_list_of = []`) and no active constraint
      (`iq_has_constraint = false`): *)
  Lemma active_zero_prot_no_assump_con
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) :
    IncActiveInv F_Added C_pending CB_pending idt ->
    idt.(id_prot).(ip_num_protected) = 0 ->
    let N := idt.(id_kd).(kd_core).(kc_max_var) in
    (forall v : Z, prot_fn_of N idt.(id_prot) v = false) /\
    assump_list_of idt.(id_query) = [] /\
    idt.(id_query).(iq_has_constraint) = false.
  Proof.
    intros Hact Hnp0 N.
    destruct (iai_prot_cover _ _ _ _ Hact) as [_ [_ [HA_prot [HC_prot Hnp_fn]]]].
    pose proof (Hnp_fn Hnp0) as Hpfalse; fold N in Hpfalse, HA_prot, HC_prot.
    pose proof (iai_query _ _ _ _ Hact) as Hqry; fold N in Hqry.
    split; [exact Hpfalse|].
    split.
    - destruct (assump_list_of idt.(id_query)) as [|a rest]; [reflexivity|].
      inversion HA_prot as [| ? ? Ha_p _]; subst.
      rewrite Hpfalse in Ha_p; discriminate.
    - destruct (idt.(id_query).(iq_has_constraint)) eqn:Hhc; [|reflexivity].
      exfalso.
      unfold opt_constraint_of in HC_prot; rewrite Hhc in HC_prot.
      destruct (iqwf_constrain _ _ _ Hqry Hhc) as [[Huc _] | [Huc [Hcsz _]]].
      + rewrite Huc in HC_prot; exact (proj1 HC_prot eq_refl).
      + rewrite Huc in HC_prot; destruct HC_prot as [Hne Hfl].
        destruct (take (Z.to_nat (iq_csz (id_query idt))) (l_cbuf (id_query idt))) as [|l0 ls];
          [exact (Hne eq_refl)|].
        inversion Hfl as [| ? ? Hl0_p _]; subst.
        rewrite Hpfalse in Hl0_p; discriminate.
  Qed.

  (** State update after `irred_entailed_flag = false; k->preprocess()` or
      `irred_entailed_flag = false; k->inprocess()` when `num_protected == 0`: *)
  Definition prot_clear_irred_entailed (ip : IncProtData) : IncProtData :=
    {| ip_num_protected  := ip.(ip_num_protected);
       ip_irred_entailed := false;
       ip_ext_ent_cap    := ip.(ip_ext_ent_cap);
       p_uvar    := ip.(p_uvar);    l_uvar    := ip.(l_uvar);
       p_frozen  := ip.(p_frozen);  l_frozen  := ip.(l_frozen);
       p_prot    := ip.(p_prot);    l_prot    := ip.(l_prot);
       p_tainted := ip.(p_tainted); l_tainted := ip.(l_tainted);
       p_ext_ent := ip.(p_ext_ent); l_ext_ent := ip.(l_ext_ent) |}.

  Definition idt_after_core_inproc (idt : IncData) (kd' : KernelData) : IncData :=
    {| id_ctrl    := idt.(id_ctrl);
       id_orig    := idt.(id_orig);
       id_prot    := prot_clear_irred_entailed idt.(id_prot);
       id_query   := idt.(id_query);
       id_scratch := idt.(id_scratch);
       id_kd      := kd' |}.

  Lemma active_zero_prot_core_pass_preserves_inv
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (kd' : KernelData) :
    IncActiveInv F_Added C_pending CB_pending idt ->
    idt.(id_ctrl).(ic_perm_unsat) = false ->
    idt.(id_kd).(kd_core).(kc_unsat) = false ->
    idt.(id_ctrl).(ic_assump_level) = 0 ->
    idt.(id_prot).(ip_num_protected) = 0 ->
    KernelInv (F_kernel_active idt) kd' ->
    kd'.(kd_core).(kc_max_var)      = idt.(id_kd).(kd_core).(kc_max_var) ->
    kd'.(kd_heur).(kh_restarts_rem) = idt.(id_kd).(kd_heur).(kh_restarts_rem) ->
    (kd'.(kd_core).(kc_unsat) = false -> SimplifiedInv kd') ->
    let idt_k := idt_after_core_inproc idt kd' in
    IncActiveInv F_Added C_pending CB_pending idt_k /\
    (kd'.(kd_core).(kc_unsat) = false -> IncOrchPost idt idt_k).
  Proof.
    intros Hact Hpu0 Hku0 Hal0 Hnp0 Hkinv' Hmv' Hrr' Hsimp' idt_k.
    destruct (active_zero_prot_no_assump_con F_Added C_pending CB_pending idt Hact Hnp0)
      as [Hpfalse [HA_nil Hhc_f]].
    pose proof (cwf_lvl_bnd _ _ (kinv_core _ _ Hkinv')) as Hlvl'_b.
    assert (Hprot' : IncProtWF kd'.(kd_core).(kc_max_var) idt_k.(id_prot)).
    { rewrite Hmv'; destruct (iai_prot _ _ _ _ Hact); constructor; simpl; assumption. }
    assert (Hact_k : IncActiveInv F_Added C_pending CB_pending idt_k).
    { constructor; simpl;
        try exact Hkinv';
        try (rewrite Hpu0; intros Hbad; discriminate);
        try exact (iai_synced _ _ _ _ Hact);
        try (rewrite Hal0; lia);
        try (rewrite Hmv'; exact (iai_ctrl _ _ _ _ Hact));
        try (rewrite Hmv'; exact (iai_orig _ _ _ _ Hact));
        try exact Hprot';
        try (rewrite Hmv'; exact (iai_query _ _ _ _ Hact));
        try (rewrite Hmv'; exact (iai_scratch _ _ _ _ Hact));
        try exact (iai_added_sem _ _ _ _ Hact);
        try exact (iai_abuf_sem _ _ _ _ Hact);
        try exact (iai_cbld_sem _ _ _ _ Hact).
      - cbv zeta; simpl; rewrite Hmv'.
        destruct (iai_prot_cover _ _ _ _ Hact) as [Hp1 [_ [Hp3 [Hp4 Hp5]]]].
        refine (conj Hp1 (conj _ (conj Hp3 (conj Hp4 Hp5)))).
        intros _ _ v _ Hpv; unfold prot_fn_of in Hpv, Hpfalse; simpl in Hpv;
          rewrite Hpfalse in Hpv; discriminate.
      - cbv zeta; simpl; intros _.
        split; [rewrite HA_nil; intros a []; contradiction | rewrite Hhc_f; intros Hbad; discriminate].
      - cbv zeta; simpl; rewrite Hnp0; intros _ _ Hbad; lia. }
    split; [exact Hact_k|].
    intros Hnu'.
    pose proof (proj1 (Hsimp' Hnu')) as Hlvl0'.
    refine (conj Hmv' (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
           (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
           (conj Hrr' (conj (fun Hbad => ltac:(congruence))
           (fun _ => conj Hpu0 (conj Hlvl0' Hal0)))))))))))))).
  Qed.

  (** Updating `kh_conflicts`, `kh_restarts_rem`, or `kh_next_inprobe` on an
      active state preserves `IncActiveInv`: *)
  Definition heur_set_conflicts (h : HeurData) (cf' : Z) : HeurData :=
    {| kh_conflicts     := cf';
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

  Definition heur_set_restarts_rem (h : HeurData) (rr' : Z) : HeurData :=
    {| kh_conflicts     := h.(kh_conflicts);
       kh_restart_idx   := h.(kh_restart_idx);
       kh_next_restart  := h.(kh_next_restart);
       kh_next_reduce   := h.(kh_next_reduce);
       kh_next_inprobe  := h.(kh_next_inprobe);
       kh_restarts_rem  := rr';
       kh_bump_tick     := h.(kh_bump_tick);
       kh_stamp_counter := h.(kh_stamp_counter);
       p_vseen  := h.(p_vseen);  l_vseen  := h.(l_vseen);
       p_vact   := h.(p_vact);   l_vact   := h.(l_vact);
       p_lstamp := h.(p_lstamp); l_lstamp := h.(l_lstamp);
       p_learnt := h.(p_learnt); l_learnt := h.(l_learnt) |}.

  Definition heur_set_next_inprobe (h : HeurData) (ninp' : Z) : HeurData :=
    {| kh_conflicts     := h.(kh_conflicts);
       kh_restart_idx   := h.(kh_restart_idx);
       kh_next_restart  := h.(kh_next_restart);
       kh_next_reduce   := h.(kh_next_reduce);
       kh_next_inprobe  := ninp';
       kh_restarts_rem  := h.(kh_restarts_rem);
       kh_bump_tick     := h.(kh_bump_tick);
       kh_stamp_counter := h.(kh_stamp_counter);
       p_vseen  := h.(p_vseen);  l_vseen  := h.(l_vseen);
       p_vact   := h.(p_vact);   l_vact   := h.(l_vact);
       p_lstamp := h.(p_lstamp); l_lstamp := h.(l_lstamp);
       p_learnt := h.(p_learnt); l_learnt := h.(l_learnt) |}.

  Definition idt_with_heur (idt : IncData) (h' : HeurData) : IncData :=
    {| id_ctrl    := idt.(id_ctrl);
       id_orig    := idt.(id_orig);
       id_prot    := idt.(id_prot);
       id_query   := idt.(id_query);
       id_scratch := idt.(id_scratch);
       id_kd      := {| kd_core  := idt.(id_kd).(kd_core);
                        kd_heur  := h';
                        kd_db    := idt.(id_kd).(kd_db);
                        kd_watch := idt.(id_kd).(kd_watch);
                        kd_occ   := idt.(id_kd).(kd_occ);
                        kd_ext   := idt.(id_kd).(kd_ext) |} |}.

  Lemma active_with_heur_preserves_inv
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (h' : HeurData) :
    IncActiveInv F_Added C_pending CB_pending idt ->
    HeurWF idt.(id_kd).(kd_core).(kc_max_var) h' ->
    IncActiveInv F_Added C_pending CB_pending (idt_with_heur idt h').
  Proof.
    intros Hact Hhwf'.
    pose proof (iai_kernel _ _ _ _ Hact) as Hkinv.
    assert (Hkinv' : KernelInv (F_kernel_active idt) (idt_with_heur idt h').(id_kd)).
    { constructor; simpl;
        [exact (kinv_core _ _ Hkinv) | exact Hhwf' | exact (kinv_db _ _ Hkinv) |
         exact (kinv_watch _ _ Hkinv) | exact (kinv_occ _ _ Hkinv) | exact (kinv_ext _ _ Hkinv) |
         destruct (kinv_sem _ _ Hkinv) as [Hs1 Hs2]; constructor; [exact Hs1 | exact Hs2]]. }
    destruct Hact; constructor; simpl in *; assumption.
  Qed.

  (** List bridge `drop 1 (take len xs) = z_slice xs 1 (len - 1)` for `shrink_learnt_len`: *)
  Lemma drop_1_take_eq_z_slice (xs : list Z) (len : Z) :
    1 <= len ->
    drop 1 (take (Z.to_nat len) xs) = z_slice xs 1 (len - 1).
  Proof.
    intros Hlen.
    unfold z_slice; change (Z.to_nat 1) with 1%nat.
    replace (Z.to_nat len) with (1 + Z.to_nat (len - 1))%nat by lia.
    destruct xs as [|x0 rest]; simpl; [rewrite !take_nil; reflexivity|].
    rewrite drop_0; reflexivity.
  Qed.

  (** Backtracking to `max_lvl` when `0 < max_lvl <= assump_level <= c0.(kc_level)`
      (final assumption conflict regime in `analyze_with_shrink`) preserves
      `IncActiveInv` with `ic_assump_level := max_lvl` and keeps `confl_cid`
      falsified: *)
  Definition idt_bt_with_al (idt : IncData) (c1 : CoreData) (new_al : Z) : IncData :=
    {| id_ctrl :=
         {| ic_kp              := idt.(id_ctrl).(ic_kp);
            ic_var_cap         := idt.(id_ctrl).(ic_var_cap);
            ic_perm_unsat      := idt.(id_ctrl).(ic_perm_unsat);
            ic_assump_conflict := idt.(id_ctrl).(ic_assump_conflict);
            ic_assump_level    := new_al |};
       id_orig    := idt.(id_orig);
       id_prot    := idt.(id_prot);
       id_query   := idt.(id_query);
       id_scratch := idt.(id_scratch);
       id_kd      :=
         {| kd_core  := c1;
            kd_heur  := idt.(id_kd).(kd_heur);
            kd_db    := idt.(id_kd).(kd_db);
            kd_watch := idt.(id_kd).(kd_watch);
            kd_occ   := idt.(id_kd).(kd_occ);
            kd_ext   := idt.(id_kd).(kd_ext) |} |}.

  Lemma active_bt_to_assump_max_lvl_preserves_inv
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (confl_cid max_lvl : Z) (c1 : CoreData) :
    IncActiveInv F_Added C_pending CB_pending idt ->
    idt.(id_ctrl).(ic_perm_unsat) = false ->
    idt.(id_kd).(kd_core).(kc_unsat) = false ->
    0 <= confl_cid < idt.(id_kd).(kd_db).(kdb_num_clauses) ->
    z_nth idt.(id_kd).(kd_db).(l_cl_garb) confl_cid 1 = 0 ->
    List.Forall (fun l : Z => assign_of_core idt.(id_kd).(kd_core) l = -1)
                (clause_of_db idt.(id_kd).(kd_db) confl_cid) ->
    1 <= max_lvl <= idt.(id_ctrl).(ic_assump_level) ->
    (forall j : Z, 0 <= j < z_nth idt.(id_kd).(kd_db).(l_cl_len) confl_cid 0 ->
       vlevel_of_core idt.(id_kd).(kd_core)
         (SatModel.lit_var (z_nth idt.(id_kd).(kd_db).(l_db_lits)
                              (z_nth idt.(id_kd).(kd_db).(l_cl_off) confl_cid 0 + j) 0)) <= max_lvl) ->
    (exists j0 : Z,
       0 <= j0 < z_nth idt.(id_kd).(kd_db).(l_cl_len) confl_cid 0 /\
       vlevel_of_core idt.(id_kd).(kd_core)
         (SatModel.lit_var (z_nth idt.(id_kd).(kd_db).(l_db_lits)
                              (z_nth idt.(id_kd).(kd_db).(l_cl_off) confl_cid 0 + j0) 0)) = max_lvl) ->
    CoreWF idt.(id_kd).(kd_db).(kdb_num_clauses) c1 ->
    c1.(kc_max_var) = idt.(id_kd).(kd_core).(kc_max_var) ->
    c1.(kc_unsat)   = idt.(id_kd).(kd_core).(kc_unsat) ->
    c1.(kc_level)   = max_lvl ->
    (forall v : Z, elim_of_core c1 v = elim_of_core idt.(id_kd).(kd_core) v) ->
    (forall v : Z, vlevel_of_core c1 v = vlevel_of_core idt.(id_kd).(kd_core) v) ->
    level0_trail_lits c1 = level0_trail_lits idt.(id_kd).(kd_core) ->
    (forall d : nat, (d <= Z.to_nat max_lvl)%nat ->
       level_counts_of c1 d = level_counts_of idt.(id_kd).(kd_core) d) ->
    (max_lvl = idt.(id_kd).(kd_core).(kc_level) -> c1 = idt.(id_kd).(kd_core)) ->
    (max_lvl < idt.(id_kd).(kd_core).(kc_level) ->
       c1.(kc_trail_sz) = control_of_core idt.(id_kd).(kd_core) (max_lvl + 1) /\
       (forall idx : Z, 0 <= idx < c1.(kc_trail_sz) ->
          z_nth c1.(l_trail) idx 0 = z_nth idt.(id_kd).(kd_core).(l_trail) idx 0 /\
          vreason_of_core c1 (SatModel.lit_var (z_nth idt.(id_kd).(kd_core).(l_trail) idx 0)) =
            vreason_of_core idt.(id_kd).(kd_core) (SatModel.lit_var (z_nth idt.(id_kd).(kd_core).(l_trail) idx 0)) /\
          control_of_core c1 (vlevel_of_core idt.(id_kd).(kd_core) (SatModel.lit_var (z_nth idt.(id_kd).(kd_core).(l_trail) idx 0))) =
            control_of_core idt.(id_kd).(kd_core) (vlevel_of_core idt.(id_kd).(kd_core) (SatModel.lit_var (z_nth idt.(id_kd).(kd_core).(l_trail) idx 0)))) /\
       (forall l : Z, CdclModel.valid_lit_n idt.(id_kd).(kd_core).(kc_max_var) l ->
          assign_of_core idt.(id_kd).(kd_core) l <> 0 ->
          vtrail_of_core idt.(id_kd).(kd_core) (SatModel.lit_var l) < c1.(kc_trail_sz) ->
          assign_of_core c1 l = assign_of_core idt.(id_kd).(kd_core) l /\
          vtrail_of_core c1 (SatModel.lit_var l) = vtrail_of_core idt.(id_kd).(kd_core) (SatModel.lit_var l))) ->
    let idt1 := idt_bt_with_al idt c1 max_lvl in
    IncActiveInv F_Added C_pending CB_pending idt1 /\
    List.Forall (fun l : Z => assign_of_core c1 l = -1)
                (clause_of_db idt.(id_kd).(kd_db) confl_cid).
  Proof.
    intros Hact Hpu0 Hnu0 Hcid Hg0 Hall_f0 Hml_al Hml_ub Hml_wit
           Hcwf1 Hmv1 Hu1 Hl1 Hel1 Hvl1 Hl0_1 Hcnt1 Heq_same Hlt_bt idt1.
    set (c0  := idt.(id_kd).(kd_core)) in *.
    set (db0 := idt.(id_kd).(kd_db)) in *.
    set (N   := c0.(kc_max_var)) in *.
    pose proof (iai_kernel _ _ _ _ Hact) as Hkinv0.
    pose proof (kinv_core _ _ Hkinv0) as Hcwf0; fold c0 db0 in Hcwf0.
    pose proof (iai_al_bnd _ _ _ _ Hact) as Hal0_b; fold c0 in Hal0_b.
    assert (Hml_c0 : 1 <= max_lvl <= c0.(kc_level)) by lia.
    destruct (analyze_init_uip_state (F_kernel_active idt) idt.(id_kd) confl_cid max_lvl c1
                Hkinv0 Hnu0 Hcid Hg0 Hall_f0 Hml_c0 Hml_ub Hml_wit
                Hcwf1 Hmv1 Hu1 Hl1 Hel1 Hvl1 Hl0_1 Hcnt1 Heq_same Hlt_bt)
      as [Hkinv1 [_ Hpre1]].
    assert (Hall_f1 : List.Forall (fun l : Z => assign_of_core c1 l = -1)
                                  (clause_of_db db0 confl_cid)).
    { destruct Hpre1 as [sk [_ Hcid_p]]; simpl in Hcid_p.
      replace (0 <=? confl_cid) with true in Hcid_p by lia.
      destruct Hcid_p as [_ [_ Hq_p]].
      destruct (dbwf_active _ _ _ (kinv_db _ _ Hkinv0) confl_cid Hcid Hg0) as [_ [_ [_ Hcl_v0]]].
      apply List.Forall_forall; intros q Hq_in.
      rewrite List.Forall_forall in Hcl_v0.
      pose proof (CdclModel.valid_lit_n_var _ _ (proj1 (Hcl_v0 q Hq_in))) as Hqv_b.
      exact (proj1 (proj2 (Hq_p q Hq_in) ltac:(lia))). }
    assert (HF_irr : F_irred_of idt1.(id_kd) = F_irred_of idt.(id_kd))
      by (unfold F_irred_of, level0_unit_clauses, idt1, idt_bt_with_al; simpl; rewrite Hl0_1; reflexivity).
    assert (Hic1 : IncCtrlWF c1.(kc_max_var) idt1.(id_ctrl)).
    { pose proof (cwf_lvl_bnd _ _ Hcwf1).
      constructor; simpl; [exact (icwf_cap_bnd _ _ (iai_ctrl _ _ _ _ Hact)) | lia]. }
    split; [|exact Hall_f1].
    constructor; simpl;
      try exact Hkinv1;
      try (rewrite Hu1; exact (iai_perm_sync _ _ _ _ Hact));
      try exact (iai_synced _ _ _ _ Hact);
      try (rewrite Hl1; lia);
      try exact Hic1;
      try (rewrite Hmv1; exact (iai_orig _ _ _ _ Hact));
      try (rewrite Hmv1; exact (iai_prot _ _ _ _ Hact));
      try (rewrite Hmv1; exact (iai_query _ _ _ _ Hact));
      try (rewrite Hmv1; exact (iai_scratch _ _ _ _ Hact));
      try exact (iai_added_sem _ _ _ _ Hact);
      try exact (iai_abuf_sem _ _ _ _ Hact);
      try exact (iai_cbld_sem _ _ _ _ Hact).
    - cbv zeta; simpl; rewrite Hmv1 Hu1.
      destruct (iai_prot_cover _ _ _ _ Hact) as [Hp1 [Hp2 [Hp3 [Hp4 Hp5]]]].
      refine (conj Hp1 (conj _ (conj Hp3 (conj Hp4 Hp5)))).
      intros Hpu Hnu v Hv Hpv; rewrite (Hel1 v); exact (Hp2 Hpu Hnu v Hv Hpv).
    - intros d Hd.
      destruct (Z.eq_dec max_lvl c0.(kc_level)) as [Heq | Hne].
      + rewrite (Heq_same Heq); apply (iai_assump_levels _ _ _ _ Hact); lia.
      + destruct (Hlt_bt ltac:(lia)) as [Htsz1 [Htr_pres _]].
        destruct (cwf_control_levels _ _ Hcwf0 d ltac:(lia)) as [Hcd0 [Hlv_cd0 _]].
        destruct (cwf_control_levels _ _ Hcwf0 (max_lvl + 1) ltac:(lia)) as [_ [_ Hiff_m1]].
        assert (Hcd_lt : 0 <= control_of_core c0 d < c1.(kc_trail_sz)).
        { split; [lia|]. rewrite Htsz1; apply (proj2 (Hiff_m1 _ Hcd0)); lia. }
        destruct (Htr_pres (control_of_core c0 d) Hcd_lt) as [Hz_tr [_ Hctrl_d]].
        rewrite Hlv_cd0 in Hctrl_d.
        rewrite Hctrl_d Hz_tr.
        apply (iai_assump_levels _ _ _ _ Hact); lia.
    - cbv zeta; simpl; rewrite Hmv1 Hu1.
      intros Hpu Hnu Hpos.
      change (level0_unit_clauses c1 ++ active_irred_clauses db0) with (F_irred_of idt1.(id_kd)).
      rewrite HF_irr; exact (iai_uspi_protected _ _ _ _ Hact Hpu Hnu Hpos).
    - rewrite Hu1; intros Hpu Hnu Hirr.
      change (level0_unit_clauses c1 ++ active_irred_clauses db0) with (F_irred_of idt1.(id_kd)).
      rewrite HF_irr; exact (iai_restore_sem _ _ _ _ Hact Hpu Hnu Hirr).
  Qed.

  (** Preserving assumption/constraint trail invariants across any backtrack to
      `target_lvl` (`0 <= target_lvl <= c0.(kc_level)`) with
      `al' := Z.min target_lvl al0`: *)
  Lemma active_bt_min_al_trail_props
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (target_lvl : Z) (c_bt : CoreData) :
    IncActiveInv F_Added C_pending CB_pending idt ->
    let c0  := idt.(id_kd).(kd_core) in
    let N   := c0.(kc_max_var) in
    let al0 := idt.(id_ctrl).(ic_assump_level) in
    let al' := Z.min target_lvl al0 in
    0 <= target_lvl <= c0.(kc_level) ->
    CoreWF idt.(id_kd).(kd_db).(kdb_num_clauses) c_bt ->
    c_bt.(kc_max_var) = N ->
    c_bt.(kc_level)   = target_lvl ->
    (forall v : Z, vlevel_of_core c_bt v = vlevel_of_core c0 v) ->
    (target_lvl = c0.(kc_level) -> c_bt = c0) ->
    (target_lvl < c0.(kc_level) ->
       c_bt.(kc_trail_sz) = control_of_core c0 (target_lvl + 1) /\
       (forall idx : Z, 0 <= idx < c_bt.(kc_trail_sz) ->
          z_nth c_bt.(l_trail) idx 0 = z_nth c0.(l_trail) idx 0 /\
          vreason_of_core c_bt (SatModel.lit_var (z_nth c0.(l_trail) idx 0)) =
            vreason_of_core c0 (SatModel.lit_var (z_nth c0.(l_trail) idx 0)) /\
          control_of_core c_bt (vlevel_of_core c0 (SatModel.lit_var (z_nth c0.(l_trail) idx 0))) =
            control_of_core c0 (vlevel_of_core c0 (SatModel.lit_var (z_nth c0.(l_trail) idx 0)))) /\
       (forall l : Z, CdclModel.valid_lit_n N l ->
          assign_of_core c0 l <> 0 ->
          vtrail_of_core c0 (SatModel.lit_var l) < c_bt.(kc_trail_sz) ->
          assign_of_core c_bt l = assign_of_core c0 l /\
          vtrail_of_core c_bt (SatModel.lit_var l) = vtrail_of_core c0 (SatModel.lit_var l))) ->
    (forall d : Z, 1 <= d <= al' ->
       In (z_nth c_bt.(l_trail) (control_of_core c_bt d) 0)
          (assump_list_of idt.(id_query))) /\
    (c_bt.(kc_level) > al' ->
       (forall a : Z, In a (assump_list_of idt.(id_query)) ->
          assign_of_core c_bt a = 1 /\ vlevel_of_core c_bt (SatModel.lit_var a) <= al') /\
       (idt.(id_query).(iq_has_constraint) = true ->
          exists cl : Z,
            In cl (take (Z.to_nat idt.(id_query).(iq_csz)) idt.(id_query).(l_cbuf)) /\
            assign_of_core c_bt cl = 1 /\
            vlevel_of_core c_bt (SatModel.lit_var cl) <= al' + 1)).
  Proof.
    intros Hact c0 N al0 al' Htgt_b Hcwf_bt Hmv_bt Hl_bt Hvl_bt Heq_same Hlt_bt.
    pose proof (kinv_core _ _ (iai_kernel _ _ _ _ Hact)) as Hcwf0; fold c0 in Hcwf0.
    pose proof (iai_al_bnd _ _ _ _ Hact) as Hal0_b; fold c0 al0 in Hal0_b.
    pose proof (iai_query _ _ _ _ Hact) as Hqry; fold c0 N in Hqry.
    assert (Hpres_lit : forall l : Z,
      target_lvl < c0.(kc_level) ->
      CdclModel.valid_lit_n N l ->
      assign_of_core c0 l = 1 ->
      vlevel_of_core c0 (SatModel.lit_var l) <= target_lvl ->
      assign_of_core c_bt l = 1).
    { intros l Hlt_t Hvl Hal1 Hlvl_le.
      destruct (Hlt_bt Hlt_t) as [Htsz_bt [_ Hass_pres]].
      destruct (cwf_assigned_vlevel_le _ c0 l Hcwf0 Hvl ltac:(lia)) as [Hvt_l _].
      pose proof (CdclModel.valid_lit_n_var _ _ Hvl) as Hlv_b.
      assert (Ha_v0 : assign_of_core c0 (SatModel.lit_var l) <> 0).
      { destruct (cwf_vals_sym _ _ Hcwf0 l Hvl) as [_ Hsy]; unfold SatModel.lit_var;
          destruct Hvl; destruct (Z_lt_ge_dec 0 l);
          [replace (Z.abs l) with l by lia; lia | replace (Z.abs l) with (-l) by lia; lia]. }
      destruct (cwf_assigned_on_trail _ _ Hcwf0 _ Hlv_b Ha_v0) as [_ [_ Htr_v0]].
      destruct (cwf_control_levels _ _ Hcwf0 (target_lvl + 1) ltac:(lia)) as [_ [_ Hiff_t1]].
      assert (Hvt_lt : vtrail_of_core c0 (SatModel.lit_var l) < c_bt.(kc_trail_sz)).
      { rewrite Htsz_bt; apply (proj2 (Hiff_t1 _ Hvt_l)).
        rewrite (z_nth_lookup _ _ 0 _ (proj1 Hvt_l) Htr_v0).
        assert (Hlv_eq : SatModel.lit_var (if assign_of_core c0 (SatModel.lit_var l) =? 1
                                           then SatModel.lit_var l else - SatModel.lit_var l) =
                         SatModel.lit_var l)
          by (destruct (assign_of_core c0 (SatModel.lit_var l) =? 1); unfold SatModel.lit_var; lia).
        rewrite Hlv_eq; lia. }
      rewrite (proj1 (Hass_pres l Hvl ltac:(lia) Hvt_lt)); exact Hal1. }
    split.
    - intros d Hd.
      destruct (Z.eq_dec target_lvl c0.(kc_level)) as [Heq | Hne].
      + rewrite (Heq_same Heq); apply (iai_assump_levels _ _ _ _ Hact); unfold al' in Hd; lia.
      + destruct (Hlt_bt ltac:(lia)) as [Htsz_bt [Htr_pres _]].
        destruct (cwf_control_levels _ _ Hcwf0 d ltac:(unfold al' in Hd; lia)) as [Hcd0 [Hlv_cd0 _]].
        destruct (cwf_control_levels _ _ Hcwf0 (target_lvl + 1) ltac:(lia)) as [_ [_ Hiff_t1]].
        assert (Hcd_lt : 0 <= control_of_core c0 d < c_bt.(kc_trail_sz)).
        { split; [lia|]. rewrite Htsz_bt; apply (proj2 (Hiff_t1 _ Hcd0)); unfold al' in Hd; lia. }
        destruct (Htr_pres (control_of_core c0 d) Hcd_lt) as [Hz_tr [_ Hctrl_d]].
        rewrite Hlv_cd0 in Hctrl_d; rewrite Hctrl_d Hz_tr.
        apply (iai_assump_levels _ _ _ _ Hact); unfold al' in Hd; lia.
    - rewrite Hl_bt; intros Hgt_al'.
      assert (Htgt_gt_al0 : target_lvl > al0) by (unfold al' in Hgt_al'; lia).
      assert (Hal'_eq : al' = al0) by (unfold al'; lia).
      rewrite Hal'_eq.
      destruct (iai_above_assump _ _ _ _ Hact ltac:(fold c0 al0; lia)) as [HA0 HC0].
      destruct (Z.eq_dec target_lvl c0.(kc_level)) as [Heq | Hne].
      + rewrite (Heq_same Heq); exact (conj HA0 HC0).
      + assert (Hlt_t : target_lvl < c0.(kc_level)) by lia.
        split.
        * intros a Ha.
          destruct (HA0 a Ha) as [Ha1 Hvl_a].
          pose proof (iqwf_assumps _ _ _ Hqry) as Hfa; rewrite List.Forall_forall in Hfa.
          pose proof (proj1 (Hfa a Ha)) as Hva.
          fold c0 al0 in Hvl_a.
          rewrite Hvl_bt; exact (conj (Hpres_lit a Hlt_t Hva Ha1 ltac:(lia)) Hvl_a).
        * intros Hhc.
          destruct (HC0 Hhc) as [cl [Hcl_in [Hcl1 Hvl_cl]]].
          destruct (iqwf_constrain _ _ _ Hqry Hhc) as [[_ Hcsz0] | [_ [_ Hfc]]].
          { rewrite Hcsz0 /= in Hcl_in; contradiction. }
          rewrite List.Forall_forall in Hfc.
          pose proof (proj1 (Hfc cl Hcl_in)) as Hvc.
          fold c0 al0 in Hvl_cl.
          exists cl; rewrite Hvl_bt.
          exact (conj Hcl_in (conj (Hpres_lit cl Hlt_t Hvc Hcl1 ltac:(lia)) Hvl_cl)).
  Qed.

  (** Assembling `IncActiveInv` at the end of `analyze_with_shrink` after UIP
      propagation (`core_assign_lit c_post uip_lit rcid`) at `bt_lvl`: *)
  Lemma active_uip_final_preserves_inv
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt0 : IncData) (c_post : CoreData) (kd_final : KernelData)
      (uip_lit rcid bt_lvl : Z) :
    IncActiveInv F_Added C_pending CB_pending idt0 ->
    idt0.(id_ctrl).(ic_perm_unsat) = false ->
    idt0.(id_kd).(kd_core).(kc_unsat) = false ->
    let N   := idt0.(id_kd).(kd_core).(kc_max_var) in
    let al0 := idt0.(id_ctrl).(ic_assump_level) in
    let al' := Z.min bt_lvl al0 in
    0 <= bt_lvl <= N ->
    CoreWF c_post.(kc_max_var) c_post \/ CoreWF kd_final.(kd_db).(kdb_num_clauses) c_post ->
    c_post.(kc_max_var) = N ->
    c_post.(kc_unsat)   = false ->
    c_post.(kc_level)   = bt_lvl ->
    0 <= c_post.(kc_trail_sz) < N ->
    CdclModel.valid_lit_n N uip_lit ->
    elim_of_core c_post (SatModel.lit_var uip_lit) = false ->
    assign_of_core c_post uip_lit = 0 ->
    (forall v : Z, elim_of_core c_post v = elim_of_core idt0.(id_kd).(kd_core) v) ->
    (forall d : Z, 1 <= d <= al' ->
       In (z_nth c_post.(l_trail) (control_of_core c_post d) 0)
          (assump_list_of idt0.(id_query))) ->
    (bt_lvl > al' ->
       (forall a : Z, In a (assump_list_of idt0.(id_query)) ->
          assign_of_core c_post a = 1 /\ vlevel_of_core c_post (SatModel.lit_var a) <= al') /\
       (idt0.(id_query).(iq_has_constraint) = true ->
          exists cl : Z,
            In cl (take (Z.to_nat idt0.(id_query).(iq_csz)) idt0.(id_query).(l_cbuf)) /\
            assign_of_core c_post cl = 1 /\
            vlevel_of_core c_post (SatModel.lit_var cl) <= al' + 1)) ->
    kd_final.(kd_core) = core_assign_lit c_post uip_lit rcid ->
    kd_final.(kd_ext)  = idt0.(id_kd).(kd_ext) ->
    InprocessingModel.equiv_cnf (F_irred_of idt0.(id_kd)) (F_irred_of kd_final) ->
    KernelInv (F_kernel_active idt0) kd_final ->
    let idt_fin :=
      {| id_ctrl :=
           {| ic_kp              := idt0.(id_ctrl).(ic_kp);
              ic_var_cap         := idt0.(id_ctrl).(ic_var_cap);
              ic_perm_unsat      := false;
              ic_assump_conflict := idt0.(id_ctrl).(ic_assump_conflict);
              ic_assump_level    := al' |};
         id_orig    := idt0.(id_orig);
         id_prot    := idt0.(id_prot);
         id_query   := idt0.(id_query);
         id_scratch := idt0.(id_scratch);
         id_kd      := kd_final |} in
    IncActiveInv F_Added C_pending CB_pending idt_fin.
  Proof.
    intros Hact0 Hpu0 Hnu0 N al0 al' Hbt_b Hcwf_or Hmv_p Hnu_p Hlvl_p Htsz_p
           Hv_u Hel_u Ha_u0 Hel_eq Hass_lvls Habove_p Hcore_f Hext_f Heq_irr Hkinv_f idt_fin.
    pose proof (iai_al_bnd _ _ _ _ Hact0) as Hal0_b.
    pose proof (kinv_core _ _ Hkinv_f) as Hcwf_f.
    pose proof (cwf_vars_bnd _ _ Hcwf_f) as HN_f.
    assert (Hmv_f : kd_final.(kd_core).(kc_max_var) = N)
      by (rewrite Hcore_f; simpl; exact Hmv_p).
    assert (Hnu_f : kd_final.(kd_core).(kc_unsat) = false)
      by (rewrite Hcore_f; simpl; exact Hnu_p).
    assert (Hlvl_f : kd_final.(kd_core).(kc_level) = bt_lvl)
      by (rewrite Hcore_f; simpl; exact Hlvl_p).
    assert (Hel_f : forall v : Z, elim_of_core kd_final.(kd_core) v = elim_of_core c_post v)
      by (intros v; rewrite Hcore_f; reflexivity).
    assert (Hal'_b : 0 <= al' <= bt_lvl) by (unfold al'; lia).
    assert (Hic_f : IncCtrlWF kd_final.(kd_core).(kc_max_var) idt_fin.(id_ctrl)).
    { rewrite Hmv_f; constructor; simpl;
        [exact (icwf_cap_bnd _ _ (iai_ctrl _ _ _ _ Hact0)) | lia]. }
    assert (HF_ka : F_kernel_active idt_fin = F_kernel_active idt0)
      by (unfold F_kernel_active; simpl; rewrite Hpu0; reflexivity).
    constructor; simpl;
      try (rewrite HF_ka; exact Hkinv_f);
      try (intros Hbad; discriminate);
      try exact (iai_synced _ _ _ _ Hact0);
      try (rewrite Hlvl_f; lia);
      try exact Hic_f;
      try (rewrite Hmv_f; exact (iai_orig _ _ _ _ Hact0));
      try (rewrite Hmv_f; exact (iai_prot _ _ _ _ Hact0));
      try (rewrite Hmv_f; exact (iai_query _ _ _ _ Hact0));
      try (rewrite Hmv_f; exact (iai_scratch _ _ _ _ Hact0));
      try (split; [intros Hbad; discriminate | intros _; exact (proj2 (iai_added_sem _ _ _ _ Hact0) Hpu0)]);
      try exact (iai_abuf_sem _ _ _ _ Hact0);
      try exact (iai_cbld_sem _ _ _ _ Hact0).
    - cbv zeta; simpl; rewrite Hmv_f Hnu_f.
      destruct (iai_prot_cover _ _ _ _ Hact0) as [Hp1 [Hp2 [Hp3 [Hp4 Hp5]]]].
      refine (conj Hp1 (conj _ (conj Hp3 (conj Hp4 Hp5)))).
      intros _ _ v Hv Hpv; rewrite (Hel_f v) (Hel_eq v); exact (Hp2 Hpu0 Hnu0 v Hv Hpv).
    - intros d Hd.
      assert (Hcd_eq : control_of_core kd_final.(kd_core) d = control_of_core c_post d)
        by (rewrite Hcore_f; reflexivity).
      assert (Hcd_lt : 0 <= control_of_core c_post d < c_post.(kc_trail_sz)).
      { destruct Hcwf_or as [Hcwf_p | Hcwf_p];
          destruct (cwf_control_levels _ _ Hcwf_p d ltac:(lia)) as [Hcd_b _]; exact Hcd_b. }
      assert (Hlen_tr_p : Z.of_nat (length c_post.(l_trail)) = N + 1).
      { destruct Hcwf_or as [Hcwf_p | Hcwf_p];
          pose proof (cwf_len_trail _ _ Hcwf_p) as Hltr; rewrite Hmv_p in Hltr; exact Hltr. }
      rewrite Hcd_eq Hcore_f /= z_nth_insert_ne;
        [exact (Hass_lvls d Hd) | lia | lia | lia].
    - cbv zeta; simpl; rewrite Hlvl_f; intros Hgt.
      destruct (Habove_p Hgt) as [HA_p HC_p].
      pose proof (iai_query _ _ _ _ Hact0) as Hqry0; fold N in Hqry0.
      assert (Hkeep : forall l : Z,
        CdclModel.valid_lit_n N l ->
        assign_of_core c_post l = 1 ->
        assign_of_core kd_final.(kd_core) l = 1 /\
        vlevel_of_core kd_final.(kd_core) (SatModel.lit_var l) =
          vlevel_of_core c_post (SatModel.lit_var l)).
      { intros l Hvl Hal1.
        assert (Hne_v : SatModel.lit_var l <> SatModel.lit_var uip_lit).
        { intros Heq_v.
          destruct Hcwf_or as [Hcwf_p | Hcwf_p];
            destruct (cwf_vals_sym _ _ Hcwf_p l (ltac:(rewrite Hmv_p; exact Hvl))) as [_ Hsy_l];
            destruct (cwf_vals_sym _ _ Hcwf_p uip_lit (ltac:(rewrite Hmv_p; exact Hv_u))) as [_ Hsy_u];
            unfold SatModel.lit_var in Heq_v;
            assert (l = uip_lit \/ l = -uip_lit) by lia;
            destruct H as [-> | ->]; lia. }
        assert (Hlen_vals_p : Z.of_nat (length c_post.(l_vals)) = 2 * N + 2).
        { destruct Hcwf_or as [Hcwf_p | Hcwf_p];
            pose proof (cwf_len_vals _ _ Hcwf_p) as Hlv; rewrite Hmv_p in Hlv; exact Hlv. }
        assert (Hlen_vlvl_p : Z.of_nat (length c_post.(l_vlevel)) = N + 1).
        { destruct Hcwf_or as [Hcwf_p | Hcwf_p];
            pose proof (cwf_len_vlevel _ _ Hcwf_p) as Hlvl; rewrite Hmv_p in Hlvl; exact Hlvl. }
        rewrite Hcore_f.
        split.
        - rewrite (assign_of_core_update c_post uip_lit rcid l);
            [| rewrite Hmv_p; pose proof (CdclModel.valid_lit_n_var _ _ Hvl); lia
             | rewrite Hmv_p; exact Hlen_vals_p
             | rewrite Hmv_p; exact Hv_u
             | rewrite Hmv_p; exact Hvl].
          replace (l =? uip_lit) with false
            by (symmetry; apply Z.eqb_neq; intros ->; contradiction).
          replace (l =? -uip_lit) with false
            by (symmetry; apply Z.eqb_neq; intros ->; unfold SatModel.lit_var in Hne_v; lia).
          exact Hal1.
        - unfold vlevel_of_core; simpl; rewrite Hmv_p.
          pose proof (CdclModel.valid_lit_n_var _ _ Hvl) as Hlv_b.
          pose proof (CdclModel.valid_lit_n_var _ _ Hv_u) as Huv_b.
          replace ((1 <=? SatModel.lit_var l) && (SatModel.lit_var l <=? N)) with true by lia.
          unfold SatModel.lit_var in *; rewrite z_nth_insert_ne; [reflexivity | lia..]. }
      split.
      + intros a Ha.
        destruct (HA_p a Ha) as [Ha1 Hvl_a].
        pose proof (iqwf_assumps _ _ _ Hqry0) as Hfa; rewrite List.Forall_forall in Hfa.
        destruct (Hkeep a (proj1 (Hfa a Ha)) Ha1) as [Ha1' Hvl_eq].
        rewrite Hvl_eq; exact (conj Ha1' Hvl_a).
      + intros Hhc.
        destruct (HC_p Hhc) as [cl [Hcl_in [Hcl1 Hvl_cl]]].
        destruct (iqwf_constrain _ _ _ Hqry0 Hhc) as [[_ Hcsz0] | [_ [_ Hfc]]].
        { rewrite Hcsz0 /= in Hcl_in; contradiction. }
        rewrite List.Forall_forall in Hfc.
        destruct (Hkeep cl (proj1 (Hfc cl Hcl_in)) Hcl1) as [Hcl1' Hvl_eq].
        exists cl; rewrite Hvl_eq; exact (conj Hcl_in (conj Hcl1' Hvl_cl)).
    - cbv zeta; simpl; rewrite Hmv_f Hnu_f Hext_f.
      intros _ _ Hpos.
      destruct (iai_uspi_protected _ _ _ _ Hact0 Hpu0 Hnu0 Hpos) as [Huspi0 Haw0].
      exact (conj (AdvancedInprocModel.uspi_equiv_cnf _ _ _ _ _ Huspi0 Heq_irr) Haw0).
    - rewrite Hnu_f Hext_f; intros _ _ Hirr.
      destruct (iai_restore_sem _ _ _ _ Hact0 Hpu0 Hnu0 Hirr) as [Hent0 Hext0].
      split; [intros V HV; exact (proj1 (Heq_irr V) (Hent0 V HV)) | exact Hext0].
  Qed.

End PureSolveBridges.

(* ========================================================================== *)
(** ** 2. Reusable Statement/Call Combinators & Full Pre/Inprocessing         *)
(**       (`wp_inc_preprocess_full` and `wp_inc_inprocess_full`)              *)
(* ========================================================================== *)

Section SolveStmtCombinators.
  Context `{Σ : cpp_logic} {σ : genv}.

  #[local] Abbreviation _field := (@o_field σ).

  (** `x = this->k->fnm;` (`Tbool`): *)
  Lemma wp_stmt_set_local_k_bool (ρ : region)
      (x : ident) (fnm : PrimString.string) (ss : list Stmt) (K : Kpred)
      (px this kp : ptr) (qfk qs qks qf : Qp) (old_b new_b : bool) :
    _local ρ x = px ->
    _this ρ = this ->
    px |-> primR Tbool 1$m (Vbool old_b) **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    kp ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tbool qf$m (Vbool new_b) **
    (px |-> primR Tbool 1$m (Vbool new_b) -*
     this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
     this |-> structR inc_cls qs$m -*
     kp |-> structR kernel_cls qks$m -*
     kp ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tbool qf$m (Vbool new_b) -*
     wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Eassign (Evar x Tbool)
            (Ecast Cl2r (Emember true k_expr (field_name.Id fnm) false Tbool))
            Tbool) :: ss) K.
  Proof.
    intros Hlx Hth.
    iIntros "(Hx & Hk & Hst & Hkst & Hf & Hnext)".
    set (R :=
      (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
       this |-> structR inc_cls qs$m **
       kp |-> structR kernel_cls qks$m **
       kp ,, _field (Field kernel_cls (field_name.Id fnm)) |-> primR Tbool qf$m (Vbool new_b))%I).
    iApply (wp_block_assign_local_bool_r inc_tu ρ x _ ss K px old_b new_b R
              with "[Hx Hk Hst Hkst Hf Hnext]");
      [exact cadical_inc_tu_cpp17 | exact Hlx | |].
    - intros Kr. unfold R.
      iIntros "[(Hx & Hk & Hst & Hkst & Hf) HKr]".
      iApply (wp_op_k_field_bool inc_tu ρ fnm this kp qfk qs qks qf new_b Kr
                with "[$Hk $Hst $Hkst $Hf Hx HKr]"); [exact Hth|].
      iIntros "Hk Hst Hkst Hf".
      iApply ("HKr" with "[%] [$Hx $Hk $Hst $Hkst $Hf]"); exact (ft_nop_id inc_tu).
    - unfold R; iFrame.
      iIntros "Hx (Hk & Hst & Hkst & Hf)".
      iApply ("Hnext" with "Hx Hk Hst Hkst Hf").
  Qed.

  (** `this->k->fn();` for a 0-arg `void` method on `kernel_stateR`
      (`k->preprocess()` and `k->inprocess()`): *)
  Lemma wp_stmt_k_core_inproc_call (ρ : region)
      (fn : obj_name) (m : Method) (ss : list Stmt) (K : Kpred)
      (this kp : ptr) (qfk qs : Qp)
      (F_orig : SatModel.cnf) (kd0 : KernelData) :
    _this ρ = this ->
    inc_tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed kernel_cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid []))) ->
    is_Some m.(m_body) ->
    KernelInv F_orig kd0 ->
    (forall Qm : ptr -> epred,
       kernel_stateR kp 1 F_orig kd0 **
       (Forall (rp : ptr) (kd' : KernelData),
          [| kd'.(kd_core).(kc_max_var)      = kd0.(kd_core).(kc_max_var) /\
             kd'.(kd_heur).(kh_restarts_rem) = kd0.(kd_heur).(kh_restarts_rem) /\
             (kd'.(kd_core).(kc_unsat) = false -> SimplifiedInv kd') |] -*
          kernel_stateR kp 1 F_orig kd' -*
          rp |-> primR Tvoid 1$m Vvoid -* Qm rp)
       |-- wp_method cadical_core_cpp.source m [kp] Qm) ->
    denoteModule inc_tu **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kernel_rawR kp 1 kd0 **
    (Forall kd' : KernelData,
       [| KernelInv F_orig kd' /\
          kd'.(kd_core).(kc_max_var)      = kd0.(kd_core).(kc_max_var) /\
          kd'.(kd_heur).(kh_restarts_rem) = kd0.(kd_heur).(kh_restarts_rem) /\
          (kd'.(kd_core).(kc_unsat) = false -> SimplifiedInv kd') |] -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       this |-> structR inc_cls qs$m -*
       kernel_rawR kp 1 kd' -*
       wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Emember_call true
            (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [])))
            k_expr []) :: ss) K.
  Proof.
    intros Hth Hsym Hty Hbdy Hinv0 Hmwp.
    set (Pinp := fun kd' : KernelData =>
      KernelInv F_orig kd' /\
      kd'.(kd_core).(kc_max_var)      = kd0.(kd_core).(kc_max_var) /\
      kd'.(kd_heur).(kh_restarts_rem) = kd0.(kd_heur).(kh_restarts_rem) /\
      (kd'.(kd_core).(kc_unsat) = false -> SimplifiedInv kd')).
    iIntros "(#Hmod & Hk & Hst & [Hkst Hkrest] & Hnext)".
    set (Qpost :=
      (Exists kd' : KernelData,
         [| Pinp kd' |] **
         this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
         this |-> structR inc_cls qs$m **
         kernel_rawR kp 1 kd')%I).
    iApply (wp_block_expr_m inc_tu ρ _ ss K Vvoid
              (denoteModule inc_tu **
               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
               this |-> structR inc_cls qs$m **
               kp |-> structR kernel_cls 1$m **
               (coreR kp 1 kd0.(kd_core) ** heurR kp 1 kd0.(kd_heur) **
                dbR kp 1 kd0.(kd_db) ** watchR kp 1 kd0.(kd_watch) **
                occR kp 1 kd0.(kd_occ) ** extR kp 1 kd0.(kd_ext)))
              Qpost
              with "[$Hmod $Hk $Hst $Hkst $Hkrest Hnext]");
      [reflexivity | reflexivity | |
       unfold Qpost; iIntros "(%kd' & %Hp & Hk & Hst & Hraw')";
       iApply ("Hnext" $! kd' with "[%] Hk Hst Hraw'"); exact Hp].
    intros Ke. iIntros "[(#Hmod & Hk & Hst & Hkst & Hkrest) HKe]".
    iApply (wp_op_k_core_mcall0_ft ρ fn m RKVoid this kp qfk qs 1
              (coreR kp 1 kd0.(kd_core) ** heurR kp 1 kd0.(kd_heur) **
               dbR kp 1 kd0.(kd_db) ** watchR kp 1 kd0.(kd_watch) **
               occR kp 1 kd0.(kd_occ) ** extR kp 1 kd0.(kd_ext))
              (Exists kd' : KernelData, [| Pinp kd' |] ** kernel_rawR kp 1 kd')
              with "[$Hmod $Hk $Hst $Hkst $Hkrest HKe]");
      [exact Hth | exact Hsym | exact Hty | exact Hbdy | |].
    - intros Qm. iIntros "(Hkst & Hkrest & HQm)".
      iApply (Hmwp Qm with "[Hkst Hkrest HQm]").
      iSplitL "Hkst Hkrest".
      + unfold kernel_stateR, kernel_rawR; iFrame; iPureIntro; exact Hinv0.
      + iIntros (rp kd' Hp) "[Hraw' %Hinv'] Hrp".
        iApply ("HQm" with "[Hraw'] Hrp").
        iExists kd'; iFrame "Hraw'"; iPureIntro; exact (conj Hinv' Hp).
    - iIntros (ft Hft) "Hk Hst (%kd' & %Hp & Hraw')".
      iApply ("HKe" with "[%] [$Hk $Hst $Hraw']"); [exact Hft | iPureIntro; exact Hp].
  Qed.

  (** Guarded pass stepper for `preprocess_full()` and `inprocess_full()`:
      `this->pass(); ku = k->unsat; if (ku) { perm_unsat = true; return; }` *)
  Lemma wp_inc_orch_pass_guard (ρ : region)
      (fn : obj_name) (m : Method)
      (ss : list Stmt) (K : Kpred)
      (this ku_p : ptr) (old_ku : bool)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt0 idt : IncData) (R_frame : mpred) :
    _this ρ = this ->
    _local ρ "ku"%pstring = ku_p ->
    get_return_type ρ = Tvoid ->
    inc_tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed inc_cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tvoid []))) ->
    is_Some m.(m_body) ->
    IncOrchPost idt0 idt ->
    (forall Qm : ptr -> epred,
       denoteModule inc_tu **
       inc_activeR this 1 F_Added C_pending CB_pending idt **
       (Forall (rp : ptr) (idt' : IncData),
          [| IncOrchPost idt idt' |] -*
          inc_activeR this 1 F_Added C_pending CB_pending idt' -*
          rp |-> primR Tvoid 1$m Vvoid -* Qm rp)
       |-- wp_method inc_tu m [this] Qm) ->
    (forall idt_u : IncData,
       IncOrchPost idt0 idt_u ->
       ku_p |-> primR Tbool 1$m (Vbool true) **
       R_frame **
       inc_activeR this 1 F_Added C_pending CB_pending idt_u
       |-- K ReturnVoid) ->
    denoteModule inc_tu **
    ku_p |-> primR Tbool 1$m (Vbool old_ku) **
    R_frame **
    inc_activeR this 1 F_Added C_pending CB_pending idt **
    (Forall idt' : IncData,
       [| IncOrchPost idt0 idt' /\
          idt'.(id_kd).(kd_core).(kc_unsat) = false /\
          idt'.(id_ctrl).(ic_perm_unsat)    = false /\
          idt'.(id_kd).(kd_core).(kc_level) = 0 /\
          idt'.(id_ctrl).(ic_assump_level)  = 0 |] -*
       ku_p |-> primR Tbool 1$m (Vbool false) -*
       R_frame -*
       inc_activeR this 1 F_Added C_pending CB_pending idt' -*
       wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Emember_call true
             (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [])))
             (Ethis (Tptr (Tnamed inc_cls))) []) ::
           Sexpr (Eassign (Evar "ku"%pstring Tbool)
             (Ecast Cl2r (Emember true k_expr (field_name.Id "unsat"%pstring) false Tbool)) Tbool) ::
           Sif None None (Ecast Cl2r (Evar "ku"%pstring Tbool))
             (Sseq [Sexpr (Eassign
                      (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                         (field_name.Id "perm_unsat"%pstring) false Tbool)
                      (Ebool true) Tbool);
                    Sreturn None])
             Sskip :: ss) K.
  Proof.
    intros Hth Hlku Hrty Hsym Hty Hbdy Hpost0 Hmwp Hret_u.
    iIntros "(#Hmod & Hku_l & HR & [(Hst & Hraw_r) %Hact] & Hnext)".
    iApply (wp_stmt_inc_mcall0_void ρ fn m _ K this 1
              (denoteModule inc_tu **
               incCtrlR this 1 idt.(id_ctrl) ** incOrigR this 1 idt.(id_orig) **
               incProtR this 1 idt.(id_prot) ** incQueryR this 1 idt.(id_query) **
               incScratchR this 1 idt.(id_scratch) **
               kernel_rawR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd))
              (Exists idt' : IncData,
                 [| IncOrchPost idt idt' |] **
                 inc_activeR this 1 F_Added C_pending CB_pending idt')
              with "[$Hmod $Hst $Hraw_r Hku_l HR Hnext]");
      [exact Hth | exact Hsym | exact Hty | exact Hbdy | |].
    - intros Qm. iIntros "(Hst & (#Hm0 & Hraw_r) & HQm)".
      iApply (Hmwp Qm with "[$Hm0 Hst Hraw_r HQm]").
      iSplitL "Hst Hraw_r"; [unfold inc_activeR, inc_rawR; iFrame; iPureIntro; exact Hact|].
      iIntros (rp idt' Hp') "Hact' Hrp".
      iApply ("HQm" with "[Hact'] Hrp"); iExists idt'; iFrame; iPureIntro; exact Hp'.
    - iIntros "(%idt' & %Hp1 & [(Hst & (Hk & Hvc & Hpu & Hac & Hal) & Horig & Hprot & Hqry & Hscr & (Hkst & (Hm & Hku_f & Hc_r) & Hkd_r)) %Hact'])".
      pose proof (IncOrchPost_trans idt0 idt idt' Hpost0 Hp1) as Hpost'.
      set (ku_v := idt'.(id_kd).(kd_core).(kc_unsat)).
      iStep (wp_stmt_set_local_k_bool ρ "ku"%pstring "unsat"%pstring _ K
                ku_p this idt'.(id_ctrl).(ic_kp) 1 1 1 1 old_ku ku_v)
        with "Hku_l Hk Hst Hkst Hku_f";
        [exact Hlku | exact Hth |].
      iIntros "Hku_l Hk Hst Hkst Hku_f".
      iStep (wp_block_if_then_r inc_tu ρ _ _ ss K ku_v
                (ku_p |-> primR Tbool 1$m (Vbool ku_v)))
        with "Hku_l";
        [intros ?; apply wp_op_local_bool_only; exact Hlku |].
      iSplit.
      + iIntros (Hku_t) "Hku_l".
        iStep (wp_stmt_set_field_bool_const inc_tu ρ inc_cls "perm_unsat"%pstring)
          with "Hpu Hst";
          [exact cadical_inc_tu_cpp17 | exact Hth |]; iIntros "Hpu Hst".
        iApply wp_block_return_void; [now rewrite Hrty|].
        iApply Kseq_elim_ret_void.
        pose proof (active_sync_perm_unsat_from_kc_unsat F_Added C_pending CB_pending idt' Hact' Hku_t) as Hact_u.
        pose proof (IncOrchPost_trans idt0 idt' (idt_set_perm_unsat idt')
                      Hpost' (IncOrchPost_set_perm_unsat idt' Hku_t)) as Hpost_u.
        iEval (rewrite Hku_t) in "Hku_l".
        iApply (Hret_u (idt_set_perm_unsat idt') Hpost_u
                  with "[$Hku_l $HR Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hku_f Hc_r Hkd_r]").
        unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; simpl; iFrame; iPureIntro; exact Hact_u.
      + iIntros (Hku_f0) "Hku_l".
        iEval (rewrite Hku_f0) in "Hku_l".
        destruct Hp1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hnu_p).
        destruct (Hnu_p Hku_f0) as (Hpu_f & Hlvl0 & Hal0).
        iApply ("Hnext" $! idt'
                  with "[%] Hku_l HR [Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hku_f Hc_r Hkd_r]").
        * exact (conj Hpost' (conj Hku_f0 (conj Hpu_f (conj Hlvl0 Hal0)))).
        * unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; iFrame; iPureIntro; exact Hact'.
  Qed.

  (** `this->k->backtrack(lvl_nm);` with full `wp_m_backtrack` postcondition: *)
  Lemma wp_stmt_k_backtrack_var (ρ : region)
      (lvl_nm : ident) (ss : list Stmt) (K : Kpred)
      (this kp lvl_p : ptr) (qfk qs qks ql : Qp)
      (num_clauses target_lvl : Z) (c0 : CoreData) :
    _this ρ = this ->
    _local ρ lvl_nm = lvl_p ->
    CoreWF num_clauses c0 ->
    0 <= target_lvl <= c0.(kc_level) ->
    denoteModule inc_tu **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    coreR kp 1 c0 **
    lvl_p |-> primR Tint ql$m (Vint target_lvl) **
    (Forall c' : CoreData,
       [| CoreWF num_clauses c' /\
          c'.(kc_max_var) = c0.(kc_max_var) /\
          c'.(kc_unsat) = c0.(kc_unsat) /\
          c'.(kc_level) = target_lvl /\
          c'.(kc_eliminated_vars) = c0.(kc_eliminated_vars) /\
          (forall v : Z, elim_of_core c' v = elim_of_core c0 v) /\
          (forall v : Z, vlevel_of_core c' v = vlevel_of_core c0 v) /\
          level0_trail_lits c' = level0_trail_lits c0 /\
          (forall d : nat, (d <= Z.to_nat target_lvl)%nat ->
             level_counts_of c' d = level_counts_of c0 d) /\
          (target_lvl < c0.(kc_level) ->
             c'.(kc_trail_sz) = control_of_core c0 (target_lvl + 1) /\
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
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       this |-> structR inc_cls qs$m -*
       kp |-> structR kernel_cls qks$m -*
       coreR kp 1 c' -*
       lvl_p |-> primR Tint ql$m (Vint target_lvl) -*
       wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Emember_call true
            (inl (fn_backtrack, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint])))
            k_expr [Ecast Cl2r (Evar lvl_nm Tint)]) :: ss) K.
  Proof.
    intros Hth Hll Hcwf Htgt.
    set (Pbt := fun c' : CoreData =>
      CoreWF num_clauses c' /\
      c'.(kc_max_var) = c0.(kc_max_var) /\
      c'.(kc_unsat) = c0.(kc_unsat) /\
      c'.(kc_level) = target_lvl /\
      c'.(kc_eliminated_vars) = c0.(kc_eliminated_vars) /\
      (forall v : Z, elim_of_core c' v = elim_of_core c0 v) /\
      (forall v : Z, vlevel_of_core c' v = vlevel_of_core c0 v) /\
      level0_trail_lits c' = level0_trail_lits c0 /\
      (forall d : nat, (d <= Z.to_nat target_lvl)%nat ->
         level_counts_of c' d = level_counts_of c0 d) /\
      (target_lvl < c0.(kc_level) ->
         c'.(kc_trail_sz) = control_of_core c0 (target_lvl + 1) /\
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
            vtrail_of_core c' (SatModel.lit_var l) = vtrail_of_core c0 (SatModel.lit_var l)))).
    iIntros "(#Hmod & Hk & Hst & Hkst & Hcore & Hlvl & Hnext)".
    iApply (wp_block_expr_m inc_tu ρ _ ss K Vvoid
              (denoteModule inc_tu **
               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
               this |-> structR inc_cls qs$m **
               kp |-> structR kernel_cls qks$m **
               coreR kp 1 c0 ** lvl_p |-> primR Tint ql$m (Vint target_lvl))
              (Exists c' : CoreData,
                 [| Pbt c' |] **
                 this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
                 this |-> structR inc_cls qs$m **
                 kp |-> structR kernel_cls qks$m **
                 coreR kp 1 c' ** lvl_p |-> primR Tint ql$m (Vint target_lvl))
              with "[$Hmod $Hk $Hst $Hkst $Hcore $Hlvl Hnext]");
      [reflexivity | reflexivity | |
       iIntros "(%c' & %Hp & Hk & Hst & Hkst & Hcore' & Hlvl)";
       iApply ("Hnext" $! c' with "[%] Hk Hst Hkst Hcore' Hlvl"); exact Hp].
    intros Ke. iIntros "[(#Hmod & Hk & Hst & Hkst & Hcore & Hlvl) HKe]".
    iApply (wp_op_k_core_mcall1_ft ρ fn_backtrack m_backtrack
              (AKInt target_lvl) RKVoid (Ecast Cl2r (Evar lvl_nm Tint))
              this kp qfk qs qks
              (lvl_p |-> primR Tint ql$m (Vint target_lvl) ** coreR kp 1 c0)
              (Exists c' : CoreData,
                 [| Pbt c' |] ** kp |-> structR kernel_cls qks$m **
                 coreR kp 1 c' ** lvl_p |-> primR Tint ql$m (Vint target_lvl))
              with "[$Hmod $Hk $Hst $Hkst $Hlvl $Hcore HKe]");
      [exact Hth | exact m_backtrack_in_inc_tu | reflexivity | eexists; reflexivity | reflexivity |
       intros K1; apply (wp_op_local_int_ft inc_tu ρ lvl_nm lvl_p ql target_lvl _); exact Hll | |].
    - intros p1 Qm. iIntros "(Hkst & Hp1 & [Hlvl Hcore] & HQm)".
      iApply (wp_m_backtrack kp p1 qks 1 num_clauses target_lvl c0 Qm Hcwf Htgt
                with "[$Hkst $Hcore $Hp1 Hlvl HQm]").
      iIntros (rp c' Hp) "Hkst Hcore' Hp1 Hrp".
      iApply ("HQm" with "Hp1 [Hkst Hcore' Hlvl] Hrp").
      iExists c'; iFrame; iPureIntro; exact Hp.
    - iIntros (ft Hft) "Hk Hst (%c' & %Hp & Hkst & Hcore' & Hlvl)".
      iApply ("HKe" with "[%] [$Hk $Hst $Hkst $Hcore' $Hlvl]");
        [exact Hft | iPureIntro; exact Hp].
  Qed.

  (** `this->k->compact_clauses(true);` *)
  Lemma wp_stmt_k_compact_clauses_true (ρ : region)
      (ss : list Stmt) (K : Kpred)
      (this kp : ptr) (qfk qs : Qp)
      (F_orig : SatModel.cnf) (kd0 : KernelData) :
    _this ρ = this ->
    KernelInv F_orig kd0 ->
    denoteModule inc_tu **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kernel_rawR kp 1 kd0 **
    (Forall kd' : KernelData,
       [| KernelInv F_orig kd' /\
          kd'.(kd_core).(kc_max_var)         = kd0.(kd_core).(kc_max_var) /\
          kd'.(kd_core).(kc_unsat)           = kd0.(kd_core).(kc_unsat) /\
          kd'.(kd_core).(kc_level)           = kd0.(kd_core).(kc_level) /\
          kd'.(kd_core).(kc_trail_sz)        = kd0.(kd_core).(kc_trail_sz) /\
          kd'.(kd_core).(kc_propagated)      = kd0.(kd_core).(kc_propagated) /\
          kd'.(kd_core).(kc_eliminated_vars) = kd0.(kd_core).(kc_eliminated_vars) /\
          (forall l : Z, assign_of_core kd'.(kd_core) l = assign_of_core kd0.(kd_core) l) /\
          (forall v : Z, elim_of_core kd'.(kd_core) v = elim_of_core kd0.(kd_core) v) /\
          (forall v : Z, vlevel_of_core kd'.(kd_core) v = vlevel_of_core kd0.(kd_core) v) /\
          kd'.(kd_heur) = kd0.(kd_heur) /\
          kd'.(kd_occ)  = kd0.(kd_occ) /\
          kd'.(kd_ext)  = kd0.(kd_ext) /\
          F_irred_of kd' = F_irred_of kd0 /\
          kernel_cdcl_rank kd'   = kernel_cdcl_rank kd0 /\
          kernel_solver_fuel kd' = kernel_solver_fuel kd0 /\
          kd'.(kd_core).(l_trail)   = kd0.(kd_core).(l_trail) /\
          kd'.(kd_core).(l_control) = kd0.(kd_core).(l_control) |] -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       this |-> structR inc_cls qs$m -*
       kernel_rawR kp 1 kd' -*
       wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Emember_call true
            (inl (fn_compact_clauses, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tbool])))
            k_expr [Ebool true]) :: ss) K.
  Proof.
    intros Hth Hinv0.
    set (Pcomp := fun kd' : KernelData =>
      KernelInv F_orig kd' /\
      kd'.(kd_core).(kc_max_var)         = kd0.(kd_core).(kc_max_var) /\
      kd'.(kd_core).(kc_unsat)           = kd0.(kd_core).(kc_unsat) /\
      kd'.(kd_core).(kc_level)           = kd0.(kd_core).(kc_level) /\
      kd'.(kd_core).(kc_trail_sz)        = kd0.(kd_core).(kc_trail_sz) /\
      kd'.(kd_core).(kc_propagated)      = kd0.(kd_core).(kc_propagated) /\
      kd'.(kd_core).(kc_eliminated_vars) = kd0.(kd_core).(kc_eliminated_vars) /\
      (forall l : Z, assign_of_core kd'.(kd_core) l = assign_of_core kd0.(kd_core) l) /\
      (forall v : Z, elim_of_core kd'.(kd_core) v = elim_of_core kd0.(kd_core) v) /\
      (forall v : Z, vlevel_of_core kd'.(kd_core) v = vlevel_of_core kd0.(kd_core) v) /\
      kd'.(kd_heur) = kd0.(kd_heur) /\
      kd'.(kd_occ)  = kd0.(kd_occ) /\
      kd'.(kd_ext)  = kd0.(kd_ext) /\
      F_irred_of kd' = F_irred_of kd0 /\
      kernel_cdcl_rank kd'   = kernel_cdcl_rank kd0 /\
      kernel_solver_fuel kd' = kernel_solver_fuel kd0 /\
      kd'.(kd_core).(l_trail)   = kd0.(kd_core).(l_trail) /\
      kd'.(kd_core).(l_control) = kd0.(kd_core).(l_control)).
    iIntros "(#Hmod & Hk & Hst & [Hkst Hkrest] & Hnext)".
    set (Qpost :=
      (Exists kd' : KernelData,
         [| Pcomp kd' |] **
         this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
         this |-> structR inc_cls qs$m **
         kernel_rawR kp 1 kd')%I).
    iApply (wp_block_expr_m inc_tu ρ _ ss K Vvoid
              (denoteModule inc_tu **
               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
               this |-> structR inc_cls qs$m **
               kp |-> structR kernel_cls 1$m **
               (coreR kp 1 kd0.(kd_core) ** heurR kp 1 kd0.(kd_heur) **
                dbR kp 1 kd0.(kd_db) ** watchR kp 1 kd0.(kd_watch) **
                occR kp 1 kd0.(kd_occ) ** extR kp 1 kd0.(kd_ext)))
              Qpost
              with "[$Hmod $Hk $Hst $Hkst $Hkrest Hnext]");
      [reflexivity | reflexivity | |
       unfold Qpost; iIntros "(%kd' & %Hp & Hk & Hst & Hraw')";
       iApply ("Hnext" $! kd' with "[%] Hk Hst Hraw'"); exact Hp].
    intros Ke. iIntros "[(#Hmod & Hk & Hst & Hkst & Hkrest) HKe]".
    iApply (wp_op_k_core_mcall1_ft ρ fn_compact_clauses m_compact_clauses
              (AKBool true) RKVoid (Ebool true)
              this kp qfk qs 1
              (coreR kp 1 kd0.(kd_core) ** heurR kp 1 kd0.(kd_heur) **
               dbR kp 1 kd0.(kd_db) ** watchR kp 1 kd0.(kd_watch) **
               occR kp 1 kd0.(kd_occ) ** extR kp 1 kd0.(kd_ext))
              (Exists kd' : KernelData, [| Pcomp kd' |] ** kernel_rawR kp 1 kd')
              with "[$Hmod $Hk $Hst $Hkst $Hkrest HKe]");
      [exact Hth | exact m_compact_clauses_in_inc_tu | reflexivity | eexists; reflexivity | reflexivity |
       intros K1; apply wp_op_bool_ft | |].
    - intros p1 Qm. iIntros "(Hkst & Hp1 & Hkrest & HQm)".
      iApply (wp_m_compact_clauses kp p1 1 F_orig kd0 true Qm
                with "[Hkst Hkrest $Hp1 HQm]").
      iSplitL "Hkst Hkrest".
      + unfold kernel_stateR, kernel_rawR; iFrame; iPureIntro; exact Hinv0.
      + iIntros (rp kd' Hp) "[Hraw' %Hinv'] Hp1 Hrp".
        destruct Hp as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & _).
        iApply ("HQm" with "Hp1 [Hraw'] Hrp").
        iExists kd'; iFrame "Hraw'"; iPureIntro.
        exact (conj Hinv' (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7
                 (conj H8 (conj H9 (conj H10 (conj H11 (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 H17))))))))))))))))).
    - iIntros (ft Hft) "Hk Hst (%kd' & %Hp & Hraw')".
      iApply ("HKe" with "[%] [$Hk $Hst $Hraw']"); [exact Hft | iPureIntro; exact Hp].
  Qed.

  (** `int cid_nm = this->k->append_learnt_buf(ll_nm, 1, glue_nm);` *)
  Lemma wp_decl_k_append_learnt_vars (ρ : region)
      (cid_nm ll_nm glue_nm : ident) (ss : list Stmt) (K : Kpred)
      (this kp ll_p glue_p learnt_p : ptr) (qfk qs qks qpl qa ql qg : Qp)
      (N len glue : Z) (elim_fn : SatModel.var -> bool)
      (l_learnt : list Z) (db0 : DbData) (w0 : WatchData) :
    cid_nm <> ll_nm ->
    cid_nm <> glue_nm ->
    _this ρ = this ->
    _local ρ ll_nm = ll_p ->
    _local ρ glue_nm = glue_p ->
    0 <= N <= MAX_KERNEL_VARS ->
    DbWF N elim_fn db0 ->
    WatchWF N db0.(kdb_num_clauses) w0 ->
    Z.of_nat (length l_learnt) = N + 2 ->
    List.Forall int_bound l_learnt ->
    db0.(kdb_num_clauses) < db0.(kdb_clause_cap) ->
    db0.(kdb_num_lits) + len <= db0.(kdb_lits_cap) ->
    2 <= len <= N + 1 ->
    int_bound glue ->
    List.Forall (fun l => CdclModel.valid_lit_n N l /\ elim_fn (SatModel.lit_var l) = false)
                (take (Z.to_nat len) l_learnt) ->
    denoteModule inc_tu **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) qpl$m (Vptr learnt_p) **
    int_arrR qa learnt_p l_learnt **
    dbR kp 1 db0 **
    watchR kp 1 w0 **
    ll_p   |-> primR Tint ql$m (Vint len) **
    glue_p |-> primR Tint qg$m (Vint glue) **
    (Forall (cid_p : ptr) (db' : DbData) (w' : WatchData),
       [| let cid := db0.(kdb_num_clauses) in
          DbWF N elim_fn db' /\
          WatchWF N db'.(kdb_num_clauses) w' /\
          db'.(kdb_num_clauses) = cid + 1 /\
          db'.(kdb_clause_cap)  = db0.(kdb_clause_cap) /\
          db'.(kdb_lits_cap)    = db0.(kdb_lits_cap) /\
          clause_of_db db' cid  = take (Z.to_nat len) l_learnt /\
          z_nth db'.(l_cl_garb) cid 1 = 0 /\
          (forall j : Z, 0 <= j < cid ->
             z_nth db'.(l_cl_garb) j 1 = z_nth db0.(l_cl_garb) j 1 /\
             (z_nth db0.(l_cl_garb) j 1 = 0 -> clause_of_db db' j = clause_of_db db0 j)) /\
          active_irred_clauses db' = active_irred_clauses db0 |] -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       this |-> structR inc_cls qs$m -*
       kp |-> structR kernel_cls qks$m -*
       kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) qpl$m (Vptr learnt_p) -*
       int_arrR qa learnt_p l_learnt -*
       dbR kp 1 db' -*
       watchR kp 1 w' -*
       ll_p   |-> primR Tint ql$m (Vint len) -*
       glue_p |-> primR Tint qg$m (Vint glue) -*
       cid_p  |-> primR Tint 1$m (Vint db0.(kdb_num_clauses)) -*
       wp_block inc_tu (Rbind cid_nm cid_p ρ) ss (Kdel_int cid_p K))
    |-- wp_block inc_tu ρ
          (Sdecl [Dvar cid_nm Tint
            (Some (Emember_call true
              (inl (fn_append_learnt_buf, Direct,
                    Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint; Tint; Tint])))
              k_expr
              [Ecast Cl2r (Evar ll_nm Tint); Eint 1 Tint; Ecast Cl2r (Evar glue_nm Tint)]))] :: ss) K.
  Proof.
    intros Hne1 Hne2 Hth Hll Hlg HN Hdb Hwwf Hllb Hiblb Hcc Hlc Hlen Hglue Hvalid.
    set (Papp := fun (db' : DbData) (w' : WatchData) =>
      let cid := db0.(kdb_num_clauses) in
      DbWF N elim_fn db' /\
      WatchWF N db'.(kdb_num_clauses) w' /\
      db'.(kdb_num_clauses) = cid + 1 /\
      db'.(kdb_clause_cap)  = db0.(kdb_clause_cap) /\
      db'.(kdb_lits_cap)    = db0.(kdb_lits_cap) /\
      clause_of_db db' cid  = take (Z.to_nat len) l_learnt /\
      z_nth db'.(l_cl_garb) cid 1 = 0 /\
      (forall j : Z, 0 <= j < cid ->
         z_nth db'.(l_cl_garb) j 1 = z_nth db0.(l_cl_garb) j 1 /\
         (z_nth db0.(l_cl_garb) j 1 = 0 -> clause_of_db db' j = clause_of_db db0 j)) /\
      active_irred_clauses db' = active_irred_clauses db0).
    apply (wp_block_decl_int inc_tu ρ cid_nm _ ss K _); [reflexivity|].
    intros cid_p Kop.
    iIntros "[(#Hmod & Hk & Hst & Hkst & Hplb & Hllb & Hdb & Hwatch & Hll_l & Hglue_l & Hnext) HKop]".
    iApply (wp_op_k_core_mcall3 (Rbind cid_nm cid_p ρ) fn_append_learnt_buf m_append_learnt_buf
              (AKInt len) (AKInt 1) (AKInt glue) (RKInt db0.(kdb_num_clauses))
              (Ecast Cl2r (Evar ll_nm Tint)) (Eint 1 Tint) (Ecast Cl2r (Evar glue_nm Tint))
              this kp qfk qs qks
              (ll_p |-> primR Tint ql$m (Vint len) **
               glue_p |-> primR Tint qg$m (Vint glue) **
               kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) qpl$m (Vptr learnt_p) **
               int_arrR qa learnt_p l_learnt ** dbR kp 1 db0 ** watchR kp 1 w0)
              (Exists (db' : DbData) (w' : WatchData),
                 [| Papp db' w' |] **
                 kp |-> structR kernel_cls qks$m **
                 kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) qpl$m (Vptr learnt_p) **
                 int_arrR qa learnt_p l_learnt ** dbR kp 1 db' ** watchR kp 1 w' **
                 ll_p |-> primR Tint ql$m (Vint len) ** glue_p |-> primR Tint qg$m (Vint glue))
              with "[$Hmod $Hk $Hst $Hkst $Hll_l $Hglue_l $Hplb $Hllb $Hdb $Hwatch Hnext HKop]");
      [exact Hth | exact m_append_learnt_buf_in_inc_tu | reflexivity | eexists; reflexivity |
       reflexivity | reflexivity | reflexivity |
       intros K1; apply (wp_op_local_int_ft inc_tu _ ll_nm ll_p ql len _);
         exact (local_Rbind_ne ρ cid_nm ll_nm cid_p ll_p Hne1 Hll) |
       intros K2; apply wp_op_int_ft; exact int_bound_1 | | |].
    - intros K3. iIntros "[(Hll_l & Hglue_l & Hrest) HK3]".
      iApply (wp_op_local_int with "[$Hglue_l Hll_l Hrest HK3]");
        [exact (local_Rbind_ne ρ cid_nm glue_nm cid_p glue_p Hne2 Hlg)|].
      iIntros "Hglue_l". iApply ("HK3" with "[%] [$Hll_l $Hglue_l $Hrest]"); exact (ft_nop_id inc_tu).
    - intros p1 p2 p3 Qm. iIntros "(Hkst & Hp1 & Hp2 & Hp3 & (Hll_l & Hglue_l & Hplb & Hllb & Hdb & Hwatch) & HQm)".
      iApply (wp_m_append_learnt_buf_inc kp p1 p2 p3 learnt_p qks qpl qa 1 1 1
                N len 1 glue elim_fn l_learnt db0 w0 Qm
                HN Hdb Hwwf Hllb Hiblb Hcc Hlc Hlen int_bound_1 Hglue Hvalid
                with "[$Hkst $Hplb $Hllb $Hdb $Hwatch $Hp1 $Hp2 $Hp3 Hll_l Hglue_l HQm]").
      iIntros (rp db' w' Hp) "Hkst Hplb Hllb Hdb' Hw' Hp1 Hp2 Hp3 Hrp".
      destruct Hp as (Hd' & Hw' & _ & _ & Hnc' & Hcc' & _ & Hlc' & Hcl' & Hg' & _ & Hj' & _ & Hir_nz & _).
      iApply ("HQm" with "Hp1 Hp2 Hp3 [Hkst Hplb Hllb Hdb' Hw' Hll_l Hglue_l] Hrp").
      iExists db', w'; iFrame; iPureIntro.
      refine (conj Hd' (conj Hw' (conj Hnc' (conj Hcc' (conj Hlc' (conj Hcl' (conj Hg'
               (conj (fun j Hj => let '(conj _ (conj _ (conj Hgj (conj _ Hcj)))) := Hj' j Hj in conj Hgj Hcj)
                     (Hir_nz ltac:(lia)))))))))).
    - iIntros (ft Hft) "Hk Hst (%db' & %w' & %Hp & Hkst & Hplb & Hllb & Hdb' & Hw' & Hll_l & Hglue_l)".
      iApply ("HKop" $! db0.(kdb_num_clauses) ft with "[%] [Hk Hst Hkst Hplb Hllb Hdb' Hw' Hll_l Hglue_l Hnext]");
        [exact Hft|].
      iIntros "Hcid".
      iApply ("Hnext" $! cid_p db' w' with "[%] Hk Hst Hkst Hplb Hllb Hdb' Hw' Hll_l Hglue_l Hcid"); exact Hp.
  Qed.

  (** `this->k->bump_var(v_nm);` *)
  Lemma wp_stmt_k_bump_var (ρ : region)
      (v_nm : ident) (ss : list Stmt) (K : Kpred)
      (this kp v_p vact_p : ptr) (qfk qs qks qm qpa qv : Qp)
      (N v tick : Z) (vact_xs : list Z) :
    _this ρ = this ->
    _local ρ v_nm = v_p ->
    0 <= N <= MAX_KERNEL_VARS ->
    1 <= v <= N ->
    0 <= tick <= 1000000001 ->
    Z.of_nat (length vact_xs) = N + 1 ->
    List.Forall (fun a => 0 <= a <= 1000000001) vact_xs ->
    denoteModule inc_tu **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    kp ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring))      |-> primR Tint qm$m (Vint N) **
    kp ,, _field (Field kernel_cls (field_name.Id "bump_tick"%pstring))    |-> primR Tint 1$m (Vint tick) **
    kp ,, _field (Field kernel_cls (field_name.Id "var_activity"%pstring)) |-> primR (Tptr Tint) qpa$m (Vptr vact_p) **
    int_arrR 1 vact_p vact_xs **
    v_p |-> primR Tint qv$m (Vint v) **
    (Forall (tick' : Z) (vact_xs' : list Z),
       [| 0 <= tick' <= 1000000001 /\
          Z.of_nat (length vact_xs') = N + 1 /\
          List.Forall (fun a => 0 <= a <= 1000000001) vact_xs' |] -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       this |-> structR inc_cls qs$m -*
       kp |-> structR kernel_cls qks$m -*
       kp ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring))      |-> primR Tint qm$m (Vint N) -*
       kp ,, _field (Field kernel_cls (field_name.Id "bump_tick"%pstring))    |-> primR Tint 1$m (Vint tick') -*
       kp ,, _field (Field kernel_cls (field_name.Id "var_activity"%pstring)) |-> primR (Tptr Tint) qpa$m (Vptr vact_p) -*
       int_arrR 1 vact_p vact_xs' -*
       v_p |-> primR Tint qv$m (Vint v) -*
       wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Emember_call true
            (inl (fn_bump_var, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint])))
            k_expr [Ecast Cl2r (Evar v_nm Tint)]) :: ss) K.
  Proof.
    intros Hth Hlv HN Hv Htk Hlen Hfa.
    iIntros "(#Hmod & Hk & Hst & Hkst & Hm & Hb & Hpa & Hla & Hv & Hnext)".
    set (Pbmp := fun (tick' : Z) (vact' : list Z) =>
      0 <= tick' <= 1000000001 /\
      Z.of_nat (length vact') = N + 1 /\
      List.Forall (fun a => 0 <= a <= 1000000001) vact').
    iApply (wp_block_expr_m inc_tu ρ _ ss K Vvoid
              (denoteModule inc_tu **
               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
               this |-> structR inc_cls qs$m **
               kp |-> structR kernel_cls qks$m **
               kp ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring))      |-> primR Tint qm$m (Vint N) **
               kp ,, _field (Field kernel_cls (field_name.Id "bump_tick"%pstring))    |-> primR Tint 1$m (Vint tick) **
               kp ,, _field (Field kernel_cls (field_name.Id "var_activity"%pstring)) |-> primR (Tptr Tint) qpa$m (Vptr vact_p) **
               int_arrR 1 vact_p vact_xs ** v_p |-> primR Tint qv$m (Vint v))
              (Exists (tick' : Z) (vact' : list Z),
                 [| Pbmp tick' vact' |] **
                 this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
                 this |-> structR inc_cls qs$m **
                 kp |-> structR kernel_cls qks$m **
                 kp ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring))      |-> primR Tint qm$m (Vint N) **
                 kp ,, _field (Field kernel_cls (field_name.Id "bump_tick"%pstring))    |-> primR Tint 1$m (Vint tick') **
                 kp ,, _field (Field kernel_cls (field_name.Id "var_activity"%pstring)) |-> primR (Tptr Tint) qpa$m (Vptr vact_p) **
                 int_arrR 1 vact_p vact' ** v_p |-> primR Tint qv$m (Vint v))
              with "[$Hmod $Hk $Hst $Hkst $Hm $Hb $Hpa $Hla $Hv Hnext]");
      [reflexivity | reflexivity | |
       iIntros "(%tk' & %va' & %Hp & Hk & Hst & Hkst & Hm & Hb & Hpa & Hla & Hv)";
       iApply ("Hnext" $! tk' va' with "[%] Hk Hst Hkst Hm Hb Hpa Hla Hv"); exact Hp].
    intros Ke. iIntros "[(#Hmod & Hk & Hst & Hkst & Hm & Hb & Hpa & Hla & Hv) HKe]".
    iApply (wp_op_k_core_mcall1_ft ρ fn_bump_var m_bump_var
              (AKInt v) RKVoid (Ecast Cl2r (Evar v_nm Tint))
              this kp qfk qs qks
              (v_p |-> primR Tint qv$m (Vint v) **
               kp ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring))      |-> primR Tint qm$m (Vint N) **
               kp ,, _field (Field kernel_cls (field_name.Id "bump_tick"%pstring))    |-> primR Tint 1$m (Vint tick) **
               kp ,, _field (Field kernel_cls (field_name.Id "var_activity"%pstring)) |-> primR (Tptr Tint) qpa$m (Vptr vact_p) **
               int_arrR 1 vact_p vact_xs)
              (Exists (tick' : Z) (vact' : list Z),
                 [| Pbmp tick' vact' |] **
                 kp |-> structR kernel_cls qks$m **
                 kp ,, _field (Field kernel_cls (field_name.Id "max_var"%pstring))      |-> primR Tint qm$m (Vint N) **
                 kp ,, _field (Field kernel_cls (field_name.Id "bump_tick"%pstring))    |-> primR Tint 1$m (Vint tick') **
                 kp ,, _field (Field kernel_cls (field_name.Id "var_activity"%pstring)) |-> primR (Tptr Tint) qpa$m (Vptr vact_p) **
                 int_arrR 1 vact_p vact' ** v_p |-> primR Tint qv$m (Vint v))
              with "[$Hmod $Hk $Hst $Hkst $Hv $Hm $Hb $Hpa $Hla HKe]");
      [exact Hth | exact m_bump_var_in_inc_tu | reflexivity | eexists; reflexivity | reflexivity |
       intros K1; apply (wp_op_local_int_ft inc_tu ρ v_nm v_p qv v _); exact Hlv | |].
    - intros p1 Qm. iIntros "(Hkst & Hp1 & (Hv & Hm & Hb & Hpa & Hla) & HQm)".
      iApply (wp_m_bump_var_raw kp p1 vact_p qks qm qpa 1 N v tick vact_xs Qm
                HN Hv Htk Hlen Hfa
                with "[$Hkst $Hm $Hb $Hpa $Hla $Hp1 Hv HQm]").
      iIntros (rp tick' vact' Hp) "Hkst Hm Hb Hpa Hla Hp1 Hrp".
      iApply ("HQm" with "Hp1 [Hkst Hm Hb Hpa Hla Hv] Hrp").
      iExists tick', vact'; iFrame; iPureIntro; exact Hp.
    - iIntros (ft Hft) "Hk Hst (%tk' & %va' & %Hp & Hkst & Hm & Hb & Hpa & Hla & Hv)".
      iApply ("HKe" with "[%] [$Hk $Hst $Hkst $Hm $Hb $Hpa $Hla $Hv]");
        [exact Hft | iPureIntro; exact Hp].
  Qed.

  (** `bool red_nm = this->k->lit_redundant(lit_nm);` *)
  Lemma wp_decl_k_lit_redundant (ρ : region)
      (red_nm lit_nm : ident) (ss : list Stmt) (K : Kpred)
      (this kp lit_p vseen_p : ptr) (qfk qs qks qc qd qps qvs ql : Qp)
      (F_orig : SatModel.cnf) (kd_base : KernelData)
      (l_vseen : list Z) (lit : Z) :
    red_nm <> lit_nm ->
    _this ρ = this ->
    _local ρ lit_nm = lit_p ->
    KernelInv F_orig kd_base ->
    kd_base.(kd_core).(kc_unsat) = false ->
    Z.of_nat (length l_vseen) = kd_base.(kd_core).(kc_max_var) + 1 ->
    List.Forall int_bound l_vseen ->
    CdclModel.valid_lit_n kd_base.(kd_core).(kc_max_var) lit ->
    denoteModule inc_tu **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    coreR kp qc kd_base.(kd_core) **
    dbR kp qd kd_base.(kd_db) **
    kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring)) |-> primR (Tptr Tint) qps$m (Vptr vseen_p) **
    int_arrR qvs vseen_p l_vseen **
    lit_p |-> primR Tint ql$m (Vint lit) **
    (Forall (red_p : ptr) (ret : bool),
       [| ret = true ->
          let c    := kd_base.(kd_core) in
          let db   := kd_base.(kd_db) in
          let rcid := vreason_of_core c (SatModel.lit_var lit) in
          0 <= rcid < db.(kdb_num_clauses) /\
          z_nth db.(l_cl_garb) rcid 1 = 0 /\
          (forall q : Z, In q (clause_of_db db rcid) -> q <> -lit ->
             vlevel_of_core c (SatModel.lit_var q) = 0 \/
             z_nth l_vseen (SatModel.lit_var q) 0 <> 0) |] -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       this |-> structR inc_cls qs$m -*
       kp |-> structR kernel_cls qks$m -*
       coreR kp qc kd_base.(kd_core) -*
       dbR kp qd kd_base.(kd_db) -*
       kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring)) |-> primR (Tptr Tint) qps$m (Vptr vseen_p) -*
       int_arrR qvs vseen_p l_vseen -*
       lit_p |-> primR Tint ql$m (Vint lit) -*
       red_p |-> primR Tbool 1$m (Vbool ret) -*
       wp_block inc_tu (Rbind red_nm red_p ρ) ss (Kdel_bool red_p K))
    |-- wp_block inc_tu ρ
          (Sdecl [Dvar red_nm Tbool
            (Some (Emember_call true
              (inl (fn_lit_redundant, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tbool [Tint])))
              k_expr [Ecast Cl2r (Evar lit_nm Tint)]))] :: ss) K.
  Proof.
    intros Hne Hth Hll Hinv Hnu Hlvs Hibvs Hvlit.
    apply (wp_block_decl_bool inc_tu ρ red_nm _ ss K _); [reflexivity|].
    intros red_p Kop.
    iIntros "[(#Hmod & Hk & Hst & Hkst & Hcore & Hdb & Hps & Hlvs & Hlit & Hnext) HKop]".
    iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall. rewrite cadical_inc_tu_cpp17. iIntros "_". simpl.
    unfold wp_args. cbn [check_arity setup_args split_at length combine map app eval evaluation_order.order_of evaluation_order.since_cpp17].
    iApply (wp_k_read_arrow inc_tu (Rbind red_nm red_p ρ) this kp qfk qs qks
              with "[$Hk $Hst $Hkst Hcore Hdb Hps Hlvs Hlit Hnext HKop]"); [exact Hth|].
    iIntros "Hk Hst Hkst". unfold WPE.nd_seqs. cbn [length WPE.nd_seqs'].
    iIntros (pre post q Heq).
    destruct pre as [|x0 [|x1 ?]]; inversion Heq; subst post q; simpl.
    iIntros (p1).
    iApply wp_initialize_unqualified_intro_val;
      [reflexivity | reflexivity | reflexivity |]; simpl.
    iApply (wp_op_local_int_only inc_tu (Rbind red_nm red_p ρ) lit_nm lit_p ql lit _
              (local_Rbind_ne ρ red_nm lit_nm red_p lit_p Hne Hll)
              with "[$Hlit Hk Hst Hkst Hcore Hdb Hps Hlvs Hnext HKop]").
    iIntros (ft1 Hft1) "Hlit Hp1".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hp1"; simpl.
    cbn [split_at app]; cbv beta iota zeta. iNext.
    iApply (denoteModule_wp_mfptr inc_tu fn_lit_redundant m_lit_redundant kernel_cls Tbool [Tint] [kp; p1]
              with "[$Hmod Hk Hst Hkst Hp1 Hcore Hdb Hps Hlvs Hlit Hnext HKop]");
      [exact m_lit_redundant_in_inc_tu | reflexivity | eexists; reflexivity |].
    iApply wp_method_lift_inc.
    iApply (wp_m_lit_redundant kp p1 vseen_p qks qc qd qps qvs 1
              F_orig kd_base l_vseen lit _ Hinv Hnu Hlvs Hibvs Hvlit
              with "[$Hkst $Hcore $Hdb $Hps $Hlvs $Hp1 Hk Hst Hlit Hnext HKop]").
    iIntros (rp ret Hret) "Hkst Hcore Hdb Hps Hlvs Hp1 Hrp".
    cbn [early_destroy zip_with FreeTemps.seqs_rev].
    iApply interp_intro_seq. iApply interp_intro_delete.
    iApply (ak_destroy_val inc_tu (AKInt lit) p1). iFrame "Hp1".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists (Vbool ret).
    iDestruct (rk_primR_fuzzy (RKBool ret) rp with "Hrp") as "Hrp". simpl.
    iSplitL "Hrp"; [iExact "Hrp"|].
    iApply ("HKop" $! ret _ with "[%] [Hk Hst Hkst Hcore Hdb Hps Hlvs Hlit Hnext]");
      [exact (ft_nop_seq inc_tu _ _ (ft_nop_seq inc_tu _ _ (ft_nop_id inc_tu) Hft1) (ft_nop_id inc_tu)) |].
    iIntros "Hred".
    iApply ("Hnext" $! red_p ret with "[%] Hk Hst Hkst Hcore Hdb Hps Hlvs Hlit Hred"); exact Hret.
  Qed.

  (** `bool dv_nm = this->k->all_assigned();` *)
  Lemma isp_wp_decl_k_all_assigned (ρ : region)
      (dv_nm : ident) (ss : list Stmt) (K : Kpred)
      (this kp : ptr) (qfk qs qks qc : Qp)
      (num_clauses : Z) (c0 : CoreData) :
    _this ρ = this ->
    CoreWF num_clauses c0 ->
    let dv := bool_decide (c0.(kc_trail_sz) + c0.(kc_eliminated_vars) = c0.(kc_max_var)) in
    denoteModule inc_tu **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    coreR kp qc c0 **
    (Forall dv_p : ptr,
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       this |-> structR inc_cls qs$m -*
       kp |-> structR kernel_cls qks$m -*
       coreR kp qc c0 -*
       dv_p |-> primR Tbool 1$m (Vbool dv) -*
       wp_block inc_tu (Rbind dv_nm dv_p ρ) ss (Kdel_bool dv_p K))
    |-- wp_block inc_tu ρ
          (Sdecl [Dvar dv_nm Tbool
            (Some (Emember_call true
              (inl (fn_all_assigned, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tbool [])))
              k_expr []))] :: ss) K.
  Proof.
    intros Hth Hcwf dv.
    apply (wp_block_decl_bool inc_tu ρ dv_nm _ ss K _); [reflexivity|].
    intros dv_p Kop.
    iIntros "[(#Hmod & Hk & Hst & Hkst & Hcore & Hnext) HKop]".
    iApply (wp_op_k_core_mcall0_ft (Rbind dv_nm dv_p ρ) fn_all_assigned m_all_assigned (RKBool dv)
              this kp qfk qs qks
              (coreR kp qc c0)
              (kp |-> structR kernel_cls qks$m ** coreR kp qc c0)
              with "[$Hmod $Hk $Hst $Hkst $Hcore Hnext HKop]");
      [exact Hth | exact m_all_assigned_in_inc_tu | reflexivity | eexists; reflexivity | |].
    - intros Qm. iIntros "(Hkst & Hcore & HQm)".
      iApply (wp_m_all_assigned kp qks qc num_clauses c0 Qm Hcwf with "[$Hkst $Hcore HQm]").
      iIntros (rp) "Hkst Hcore Hrp".
      iApply ("HQm" with "[$Hkst $Hcore] Hrp").
    - iIntros (ft Hft) "Hk Hst [Hkst Hcore]".
      iApply ("HKop" $! dv ft with "[%] [Hk Hst Hkst Hcore Hnext]"); [exact Hft|].
      iIntros "Hdv". iApply ("Hnext" with "Hk Hst Hkst Hcore Hdv").
  Qed.

  (** `int bad_nm = this->k->find_falsified_clause();` *)
  Lemma wp_decl_k_find_falsified (ρ : region)
      (bad_nm : ident) (ss : list Stmt) (K : Kpred)
      (this kp : ptr) (qfk qs qks qc qd : Qp)
      (c0 : CoreData) (db0 : DbData) :
    _this ρ = this ->
    CoreWF db0.(kdb_num_clauses) c0 ->
    DbWF c0.(kc_max_var) (elim_of_core c0) db0 ->
    denoteModule inc_tu **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    coreR kp qc c0 **
    dbR kp qd db0 **
    (Forall (bad_p : ptr) (ret : Z),
       [| (ret = -1 /\
           forall cid : Z, 0 <= cid < db0.(kdb_num_clauses) ->
             z_nth db0.(l_cl_garb) cid 1 = 0 ->
             exists w : Z, In w (clause_of_db db0 cid) /\ 0 <= assign_of_core c0 w) \/
          (0 <= ret /\ ret < db0.(kdb_num_clauses) /\
           z_nth db0.(l_cl_garb) ret 1 = 0 /\
           List.Forall (fun l => assign_of_core c0 l = -1) (clause_of_db db0 ret)) |] -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       this |-> structR inc_cls qs$m -*
       kp |-> structR kernel_cls qks$m -*
       coreR kp qc c0 -*
       dbR kp qd db0 -*
       bad_p |-> primR Tint 1$m (Vint ret) -*
       wp_block inc_tu (Rbind bad_nm bad_p ρ) ss (Kdel_int bad_p K))
    |-- wp_block inc_tu ρ
          (Sdecl [Dvar bad_nm Tint
            (Some (Emember_call true
              (inl (fn_find_falsified_clause, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [])))
              k_expr []))] :: ss) K.
  Proof.
    intros Hth Hcwf Hdbwf.
    apply (wp_block_decl_int inc_tu ρ bad_nm _ ss K _); [reflexivity|].
    intros bad_p Kop.
    iIntros "[(#Hmod & Hk & Hst & Hkst & Hcore & Hdb & Hnext) HKop]".
    iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall. rewrite cadical_inc_tu_cpp17. iIntros "_". simpl.
    iApply (wp_k_read_arrow inc_tu (Rbind bad_nm bad_p ρ) this kp qfk qs qks
              with "[$Hk $Hst $Hkst Hcore Hdb Hnext HKop]"); [exact Hth|].
    iIntros "Hk Hst Hkst". simpl. iNext.
    iApply (denoteModule_wp_mfptr inc_tu fn_find_falsified_clause m_find_falsified_clause kernel_cls Tint [] [kp]
              with "[$Hmod Hk Hst Hkst Hcore Hdb Hnext HKop]");
      [exact m_find_falsified_clause_in_inc_tu | reflexivity | eexists; reflexivity |].
    iApply wp_method_lift_inc.
    iApply (wp_m_find_falsified_clause kp qks qc qd c0 db0 _ Hcwf Hdbwf
              with "[$Hkst $Hcore $Hdb Hk Hst Hnext HKop]").
    iIntros (rp ret Hret) "Hkst Hcore Hdb Hrp".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists (Vint ret).
    iDestruct (rk_primR_fuzzy (RKInt ret) rp with "Hrp") as "Hrp". simpl.
    iSplitL "Hrp"; [iExact "Hrp"|].
    iApply ("HKop" $! ret _ with "[%] [Hk Hst Hkst Hcore Hdb Hnext]");
      [exact (ft_nop_seq inc_tu _ _ (ft_nop_id inc_tu) (ft_nop_id inc_tu)) |].
    iIntros "Hbad".
    iApply ("Hnext" $! bad_p ret with "[%] Hk Hst Hkst Hcore Hdb Hbad"); exact Hret.
  Qed.

  (** `this->k->extend_model();` *)
  Lemma isp_wp_stmt_k_extend_model (ρ : region)
      (ss : list Stmt) (K : Kpred)
      (this kp : ptr) (qfk qs qks qc : Qp)
      (num_clauses : Z) (c0 : CoreData) (e0 : ExtData) :
    _this ρ = this ->
    CoreWF num_clauses c0 ->
    ExtWF c0.(kc_max_var) e0 ->
    denoteModule inc_tu **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    coreR kp qc c0 **
    extR kp 1 e0 **
    (Forall e' : ExtData,
       [| ExtWF c0.(kc_max_var) e' /\
          stk_of_ext e' = stk_of_ext e0 /\
          forall v : Z, 1 <= v <= c0.(kc_max_var) ->
            model_of_ext c0.(kc_max_var) e' v =
            InprocessingModel.reconstructed_model
              (stk_of_ext e0) (assign_of_core c0) v |] -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
       this |-> structR inc_cls qs$m -*
       kp |-> structR kernel_cls qks$m -*
       coreR kp qc c0 -*
       extR kp 1 e' -*
       wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Emember_call true
            (inl (fn_extend_model, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [])))
            k_expr []) :: ss) K.
  Proof.
    intros Hth Hcwf Hewf.
    set (Pext := fun e' : ExtData =>
      ExtWF c0.(kc_max_var) e' /\
      stk_of_ext e' = stk_of_ext e0 /\
      forall v : Z, 1 <= v <= c0.(kc_max_var) ->
        model_of_ext c0.(kc_max_var) e' v =
        InprocessingModel.reconstructed_model (stk_of_ext e0) (assign_of_core c0) v).
    iIntros "(#Hmod & Hk & Hst & Hkst & Hcore & Hext & Hnext)".
    iApply (wp_block_expr_m inc_tu ρ _ ss K Vvoid
              (denoteModule inc_tu **
               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
               this |-> structR inc_cls qs$m **
               kp |-> structR kernel_cls qks$m **
               coreR kp qc c0 ** extR kp 1 e0)
              (Exists e' : ExtData,
                 [| Pext e' |] **
                 this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
                 this |-> structR inc_cls qs$m **
                 kp |-> structR kernel_cls qks$m **
                 coreR kp qc c0 ** extR kp 1 e')
              with "[$Hmod $Hk $Hst $Hkst $Hcore $Hext Hnext]");
      [reflexivity | reflexivity | |
       iIntros "(%e' & %Hp & Hk & Hst & Hkst & Hcore & Hext')";
       iApply ("Hnext" $! e' with "[%] Hk Hst Hkst Hcore Hext'"); exact Hp].
    intros Ke. iIntros "[(#Hmod & Hk & Hst & Hkst & Hcore & Hext) HKe]".
    iApply (wp_op_k_core_mcall0_ft ρ fn_extend_model m_extend_model RKVoid
              this kp qfk qs qks
              (coreR kp qc c0 ** extR kp 1 e0)
              (Exists e' : ExtData, [| Pext e' |] ** kp |-> structR kernel_cls qks$m **
               coreR kp qc c0 ** extR kp 1 e')
              with "[$Hmod $Hk $Hst $Hkst $Hcore $Hext HKe]");
      [exact Hth | exact m_extend_model_in_inc_tu | reflexivity | eexists; reflexivity | |].
    - intros Qm. iIntros "(Hkst & [Hcore Hext] & HQm)".
      iApply (wp_m_extend_model kp qks qc num_clauses c0 e0 Qm Hcwf Hewf
                with "[$Hkst $Hcore $Hext HQm]").
      iIntros (rp e' Hp) "Hkst Hcore Hext' Hrp".
      iApply ("HQm" with "[Hkst Hcore Hext'] Hrp").
      iExists e'; iFrame; iPureIntro; exact Hp.
    - iIntros (ft Hft) "Hk Hst (%e' & %Hp & Hkst & Hcore & Hext')".
      iApply ("HKe" with "[%] [$Hk $Hst $Hkst $Hcore $Hext']"); [exact Hft | iPureIntro; exact Hp].
  Qed.

  (** `int r_nm = this->fn();` (0-arg `int`-returning method on `inc_cls`): *)
  Lemma wp_decl_inc_mcall0_int (ρ : region)
      (r_nm : ident) (fn : obj_name) (m : Method)
      (ss : list Stmt) (K : Kpred)
      (this : ptr) (P : mpred) (Qpost : Z -> mpred) :
    _this ρ = this ->
    inc_tu.(symbols) !! fn = Some (Omethod m) ->
    type_of_value (Omethod m) =
      Tmember_func (Tnamed inc_cls)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tint []))) ->
    is_Some m.(m_body) ->
    (forall Qm : ptr -> epred,
       this |-> structR inc_cls 1$m ** P **
       (Forall (rp : ptr) (ret : Z),
          Qpost ret -*
          rp |-> primR Tint 1$m (Vint ret) -* Qm rp)
       |-- wp_method inc_tu m [this] Qm) ->
    denoteModule inc_tu **
    this |-> structR inc_cls 1$m ** P **
    (Forall (r_p : ptr) (ret : Z),
       Qpost ret -*
       r_p |-> primR Tint 1$m (Vint ret) -*
       wp_block inc_tu (Rbind r_nm r_p ρ) ss (Kdel_int r_p K))
    |-- wp_block inc_tu ρ
          (Sdecl [Dvar r_nm Tint
            (Some (Emember_call true
              (inl (fn, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [])))
              (Ethis (Tptr (Tnamed inc_cls))) []))] :: ss) K.
  Proof.
    intros Hth Hsym Hty Hbdy Hmwp.
    apply (wp_block_decl_int inc_tu ρ r_nm _ ss K _); [reflexivity|].
    intros r_p Kop.
    iIntros "[(#Hmod & Hst & HP & Hnext) HKop]".
    iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall. rewrite cadical_inc_tu_cpp17. iIntros "_". simpl.
    iApply (wp_this_read_arrow _ _ _ _ _ false with "[$Hst HP Hnext HKop]"); [exact Hth|].
    iIntros "Hst". simpl. iNext.
    iApply (denoteModule_wp_mfptr inc_tu fn m inc_cls Tint [] [this]
              with "[$Hmod Hst HP Hnext HKop]");
      [exact Hsym | exact Hty | exact Hbdy |].
    iApply (Hmwp with "[$Hst $HP Hnext HKop]").
    iIntros (rp ret) "HQp Hrp".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists (Vint ret).
    iDestruct (rk_primR_fuzzy (RKInt ret) rp with "Hrp") as "Hrp". simpl.
    iSplitL "Hrp"; [iExact "Hrp"|].
    iApply ("HKop" $! ret _ with "[%] [HQp Hnext]");
      [exact (ft_nop_seq inc_tu _ _ (ft_nop_id inc_tu) (ft_nop_id inc_tu)) |].
    iIntros "Hr".
    iApply ("Hnext" $! r_p ret with "HQp Hr").
  Qed.

  (** `x_nm = this->shrink_learnt_len(x_nm);` (same local variable on LHS and arg): *)
  Lemma wp_stmt_assign_inc_shrink_learnt (ρ : region)
      (x_nm : ident) (ss : list Stmt) (K : Kpred)
      (this x_p : ptr)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (len : Z) :
    _this ρ = this ->
    _local ρ x_nm = x_p ->
    let kd0 := idt.(id_kd) in
    let c0  := kd0.(kd_core) in
    let N   := c0.(kc_max_var) in
    let lb0 := kd0.(kd_heur).(l_learnt) in
    c0.(kc_unsat) = false ->
    1 <= len <= N + 1 ->
    CdclModel.valid_lit_n N (z_nth lb0 0 0) ->
    elim_of_core c0 (SatModel.lit_var (z_nth lb0 0 0)) = false ->
    vlevel_of_core c0 (SatModel.lit_var (z_nth lb0 0 0)) = c0.(kc_level) ->
    NoDup (List.map SatModel.lit_var (take (Z.to_nat len) lb0)) ->
    SatModel.entails (F_irred_of kd0) (take (Z.to_nat len) lb0) ->
    (forall idx : Z, 1 <= idx < len ->
       let l := z_nth lb0 idx 0 in
       CdclModel.valid_lit_n N l /\
       elim_of_core c0 (SatModel.lit_var l) = false /\
       assign_of_core c0 l = -1 /\
       vlevel_of_core c0 (SatModel.lit_var l) < c0.(kc_level)) ->
    denoteModule inc_tu **
    inc_activeR this 1 F_Added C_pending CB_pending idt **
    x_p |-> primR Tint 1$m (Vint len) **
    (Forall (new_len : Z) (idt' : IncData),
       [| let lb' := idt'.(id_kd).(kd_heur).(l_learnt) in
          1 <= new_len <= len /\
          idt'.(id_ctrl)  = idt.(id_ctrl) /\
          idt'.(id_orig)  = idt.(id_orig) /\
          idt'.(id_prot)  = idt.(id_prot) /\
          idt'.(id_query) = idt.(id_query) /\
          idt'.(id_kd).(kd_core)  = c0 /\
          idt'.(id_kd).(kd_db)    = kd0.(kd_db) /\
          idt'.(id_kd).(kd_watch) = kd0.(kd_watch) /\
          idt'.(id_kd).(kd_occ)   = kd0.(kd_occ) /\
          idt'.(id_kd).(kd_ext)   = kd0.(kd_ext) /\
          idt'.(id_kd).(kd_heur).(kh_conflicts)     = kd0.(kd_heur).(kh_conflicts) /\
          idt'.(id_kd).(kd_heur).(kh_restart_idx)   = kd0.(kd_heur).(kh_restart_idx) /\
          idt'.(id_kd).(kd_heur).(kh_next_restart)  = kd0.(kd_heur).(kh_next_restart) /\
          idt'.(id_kd).(kd_heur).(kh_next_reduce)   = kd0.(kd_heur).(kh_next_reduce) /\
          idt'.(id_kd).(kd_heur).(kh_next_inprobe)  = kd0.(kd_heur).(kh_next_inprobe) /\
          idt'.(id_kd).(kd_heur).(kh_restarts_rem)  = kd0.(kd_heur).(kh_restarts_rem) /\
          idt'.(id_kd).(kd_heur).(kh_bump_tick)     = kd0.(kd_heur).(kh_bump_tick) /\
          idt'.(id_kd).(kd_heur).(kh_stamp_counter) = kd0.(kd_heur).(kh_stamp_counter) /\
          idt'.(id_kd).(kd_heur).(l_vseen)          = kd0.(kd_heur).(l_vseen) /\
          idt'.(id_kd).(kd_heur).(l_vact)           = kd0.(kd_heur).(l_vact) /\
          idt'.(id_kd).(kd_heur).(l_lstamp)         = kd0.(kd_heur).(l_lstamp) /\
          z_nth lb' 0 0 = z_nth lb0 0 0 /\
          NoDup (List.map SatModel.lit_var (take (Z.to_nat new_len) lb')) /\
          SatModel.entails (F_irred_of kd0) (take (Z.to_nat new_len) lb') /\
          List.Forall (fun l => CdclModel.valid_lit_n N l /\ elim_of_core c0 (SatModel.lit_var l) = false)
                      (take (Z.to_nat new_len) lb') /\
          (forall idx : Z, 1 <= idx < new_len ->
             let l := z_nth lb' idx 0 in
             CdclModel.valid_lit_n N l /\
             elim_of_core c0 (SatModel.lit_var l) = false /\
             assign_of_core c0 l = -1 /\
             vlevel_of_core c0 (SatModel.lit_var l) < c0.(kc_level)) /\
          (forall d : Z,
             In d (List.map (fun l => vlevel_of_core c0 (SatModel.lit_var l))
                            (drop 1 (take (Z.to_nat new_len) lb'))) <->
             In d (List.map (fun l => vlevel_of_core c0 (SatModel.lit_var l))
                            (drop 1 (take (Z.to_nat len) lb0)))) |] -*
       inc_activeR this 1 F_Added C_pending CB_pending idt' -*
       x_p |-> primR Tint 1$m (Vint new_len) -*
       wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Eassign (Evar x_nm Tint)
            (Emember_call true
              (inl (fn_inc_shrink_learnt, Direct,
                    Tfunction (@FunctionType type CC_C Ar_Definite Tint [Tint])))
              (Ethis (Tptr (Tnamed inc_cls)))
              [Ecast Cl2r (Evar x_nm Tint)]) Tint) :: ss) K.
  Proof.
    intros Hth Hlx kd0 c0 N lb0 Hnu0 Hlen_b Hv0 Hel0 Hlvl0 Hnd0 Hent0 Hlits0.
    iIntros "(#Hmod & [(Hst & Hraw_r) %Hact] & Hx & Hnext)".
    iEval (rewrite wp_block_unfold).
    iModIntro. iNext. iModIntro.
    iApply wp_expr. iNext.
    unfold wp_discard. cbn [valcat_of is_bf_glvalue].
    iApply wp_lval_assign.
    rewrite cadical_inc_tu_cpp17 /=.
    unfold WPE.Mseq.
    iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall. rewrite cadical_inc_tu_cpp17. iIntros "_".
    rewrite (as_func_norm_1 (RKInt 0) (AKInt len)).
    unfold wp_args. cbn [check_arity setup_args split_at length combine map app eval evaluation_order.order_of evaluation_order.since_cpp17].
    iApply (wp_this_read_arrow _ _ _ _ _ false with "[$Hst Hraw_r Hx Hnext]"); [exact Hth|].
    iIntros "Hst". unfold WPE.nd_seqs. cbn [length WPE.nd_seqs'].
    iIntros (pre post q Heq).
    destruct pre as [|y0 [|y1 ?]]; inversion Heq; subst post q; simpl.
    iIntros (p1).
    iApply wp_initialize_unqualified_intro_val;
      [reflexivity | reflexivity | reflexivity |]; simpl.
    iApply (wp_op_local_int_only inc_tu ρ x_nm x_p 1 len _ Hlx
              with "[$Hx Hst Hraw_r Hnext]").
    iIntros (ft1 Hft1) "Hx Hp1".
    iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hp1"; simpl.
    cbn [split_at app]; cbv beta iota zeta. iNext.
    iApply (denoteModule_wp_mfptr inc_tu fn_inc_shrink_learnt m_inc_shrink_learnt inc_cls Tint [Tint] [this; p1]
              with "[$Hmod Hst Hraw_r Hx Hp1 Hnext]");
      [exact m_inc_shrink_learnt_in_tu | reflexivity | eexists; reflexivity |].
    iApply (wp_inc_shrink_learnt_len this p1 F_Added C_pending CB_pending idt len _
              Hnu0 Hlen_b Hv0 Hel0 Hlvl0 Hnd0 Hent0 Hlits0
              with "[$Hmod Hst Hraw_r $Hp1 Hx Hnext]").
    iSplitL "Hst Hraw_r"; [unfold inc_activeR, inc_rawR; iFrame; iPureIntro; exact Hact|].
    iIntros (rp new_len idt' Hp_sh) "Hact' Hp1 Hrp".
    cbn [early_destroy zip_with FreeTemps.seqs_rev].
    iApply interp_intro_seq. iApply interp_intro_delete.
    iApply (ak_destroy_val inc_tu (AKInt len) p1). iFrame "Hp1".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists (Vint new_len).
    iDestruct (rk_primR_fuzzy (RKInt new_len) rp with "Hrp") as "Hrp". simpl.
    iSplitL "Hrp"; [iExact "Hrp"|].
    iApply wp_lval_var. rewrite Hlx. cbn [read_decl erase_qualifiers].
    iDestruct (observe (reference_to Tint x_p) with "Hx") as "#Href_x".
    iSplitR; [iExact "Href_x"|].
    iEval (rewrite primR_anyR) in "Hx".
    iFrame "Hx".
    iIntros "Hnew_x".
    iDestruct (tptstoR_primR_int with "Hnew_x") as "Hnew_x".
    pose proof (ft_nop_seq inc_tu _ _ (ft_nop_id inc_tu)
                  (ft_nop_seq inc_tu _ _ (ft_nop_seq inc_tu _ _ (ft_nop_id inc_tu) Hft1) (ft_nop_id inc_tu))) as Hft_tot.
    iApply Hft_tot.
    cbn [Kseq Kseq_inner].
    iApply wp_block_fupd_mono.
    destruct Hp_sh as (Hs1 & _ & _ & Hs_rest).
    iApply ("Hnext" $! new_len idt' with "[%] Hact' Hnew_x"); exact (conj Hs1 Hs_rest).
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** *** 2.1 `IncrementalKernel::preprocess_full()` (`m_inc_preprocess_full`) *)
  (* ------------------------------------------------------------------------ *)

  Theorem wp_inc_preprocess_full (this : ptr)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (Q : ptr -> epred) :
    inc_activeR this 1 F_Added C_pending CB_pending idt **
    (Forall (rp : ptr) (idt' : IncData),
       [| IncOrchPost idt idt' |] -*
       inc_activeR this 1 F_Added C_pending CB_pending idt' -*
       rp |-> primR Tvoid 1$m Vvoid -*
       Q rp)
    |-- wp_method inc_tu m_inc_preprocess_full [this] Q.
  Proof.
    lazymatch goal with |- ?LHS |-- _ => let Qp := find_last_sep LHS in set (PostQ := Qp) end.
    unfold m_inc_preprocess_full.
    apply wp_method_block0; [reflexivity|].
    iIntros "(#Hmod & [(Hst & (Hk & Hvc & Hpu & Hac & Hal) & Horig & Hprot & Hqry & Hscr & (Hkst & (Hm & Hku_f & Hl_f & Hc_r) & Hkd_r)) %Hact0] & HQ)".
    (* `bool ku = k->unsat; if (ku) { perm_unsat = true; return; }` *)
    iStep wp_decl_k_field_bool with "Hk Hst Hkst Hku_f"; [reflexivity|].
    iIntros (ku_p) "Hk Hst Hkst Hku_f Hku_l".
    assert (Hret_ku : forall idt_u : IncData,
      IncOrchPost idt idt_u ->
      ku_p |-> primR Tbool 1$m (Vbool true) **
      PostQ **
      inc_activeR this 1 F_Added C_pending CB_pending idt_u
      |-- Kdel_bool ku_p (Kmeth Q) ReturnVoid).
    { intros idt_u Hpost_u.
      iIntros "(Hku_l & HQ & Hact_u)".
      iApply (Kdel_bool_elim ku_p true); [exact Logic.I | iFrame "Hku_l"].
      iApply Kmeth_void_ret_direct. iIntros (rp) "Hrp".
      unfold PostQ; iApply ("HQ" $! rp idt_u with "[%] Hact_u Hrp"); exact Hpost_u. }
    iStep (wp_block_if_then_r inc_tu _ _ _ _ _ idt.(id_kd).(kd_core).(kc_unsat)
              (ku_p |-> primR Tbool 1$m (Vbool idt.(id_kd).(kd_core).(kc_unsat))))
      with "Hku_l";
      [intros ?; apply wp_op_local_bool_only; reflexivity |].
    iSplit.
    { iIntros (Hku0_t) "Hku_l".
      iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "perm_unsat"%pstring)
        with "Hpu Hst"; [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hpu Hst".
      iApply wp_block_return_void; [reflexivity|]. iApply Kseq_elim_ret_void.
      pose proof (active_sync_perm_unsat_from_kc_unsat F_Added C_pending CB_pending idt Hact0 Hku0_t) as Hact_u0.
      iEval (rewrite Hku0_t) in "Hku_l".
      iApply (Hret_ku (idt_set_perm_unsat idt) (IncOrchPost_set_perm_unsat idt Hku0_t)
                with "[$Hku_l $HQ Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hku_f Hl_f Hc_r Hkd_r]").
      unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; simpl; iFrame; iPureIntro; exact Hact_u0. }
    iIntros (Hku0_f) "Hku_l".
    iEval (rewrite Hku0_f) in "Hku_l".
    assert (Hpu0_f : idt.(id_ctrl).(ic_perm_unsat) = false).
    { destruct (idt.(id_ctrl).(ic_perm_unsat)) eqn:Hpu; [|reflexivity].
      pose proof (iai_perm_sync _ _ _ _ Hact0 Hpu); congruence. }
    (* Pass 1: `simplify_root ();` (establishes `IncOrchPost idt idt1` from arbitrary level!) *)
    iApply (wp_stmt_inc_mcall0_void _ fn_inc_simplify_root m_inc_simplify_root _ _ this 1
              (incCtrlR this 1 idt.(id_ctrl) ** incOrigR this 1 idt.(id_orig) **
               incProtR this 1 idt.(id_prot) ** incQueryR this 1 idt.(id_query) **
               incScratchR this 1 idt.(id_scratch) **
               kernel_rawR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd))
              (Exists idt1 : IncData,
                 [| IncOrchPost idt idt1 |] **
                 inc_activeR this 1 F_Added C_pending CB_pending idt1)
              with "[$Hmod $Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hku_f Hl_f Hc_r Hkd_r Hku_l HQ]");
      [reflexivity | exact m_inc_simplify_root_in_tu | reflexivity | eexists; reflexivity | |].
    { intros Qm. iIntros "(Hst & Hraw_r & HQm)".
      iApply (wp_inc_simplify_root_pass this F_Added C_pending CB_pending idt Qm
                with "[Hst Hraw_r HQm]").
      iSplitL "Hst Hraw_r"; [unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; iFrame; iPureIntro; exact Hact0|].
      iIntros (rp idt1 Hp1) "Hact1 Hrp".
      iApply ("HQm" with "[Hact1] Hrp"); iExists idt1; iFrame; iPureIntro;
        exact (IncPassPost_to_OrchPost _ _ (proj1 Hp1)). }
    iSplitR "Hku_l HQ"; [unfold incCtrlR, kernel_rawR, coreR; iFrame|].
    iIntros "(%idt1 & %Ho1 & [(Hst & (Hk & Hvc & Hpu & Hac & Hal) & Horig & Hprot & Hqry & Hscr & (Hkst & (Hm & Hku_f & Hc_r) & Hkd_r)) %Hact1])".
    iStep (wp_stmt_set_local_k_bool _ "ku"%pstring "unsat"%pstring _ _
              ku_p this idt1.(id_ctrl).(ic_kp) 1 1 1 1 false idt1.(id_kd).(kd_core).(kc_unsat))
      with "Hku_l Hk Hst Hkst Hku_f"; [reflexivity | reflexivity |].
    iIntros "Hku_l Hk Hst Hkst Hku_f".
    iStep (wp_block_if_then_r inc_tu _ _ _ _ _ idt1.(id_kd).(kd_core).(kc_unsat)
              (ku_p |-> primR Tbool 1$m (Vbool idt1.(id_kd).(kd_core).(kc_unsat))))
      with "Hku_l"; [intros ?; apply wp_op_local_bool_only; reflexivity |].
    iSplit.
    { iIntros (Hku1_t) "Hku_l".
      iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "perm_unsat"%pstring)
        with "Hpu Hst"; [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hpu Hst".
      iApply wp_block_return_void; [reflexivity|]. iApply Kseq_elim_ret_void.
      pose proof (active_sync_perm_unsat_from_kc_unsat F_Added C_pending CB_pending idt1 Hact1 Hku1_t) as Hact_u1.
      pose proof (IncOrchPost_trans idt idt1 _ Ho1 (IncOrchPost_set_perm_unsat idt1 Hku1_t)) as Ho_u1.
      iEval (rewrite Hku1_t) in "Hku_l".
      iApply (Hret_ku _ Ho_u1 with "[$Hku_l $HQ Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hku_f Hc_r Hkd_r]").
      unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; simpl; iFrame; iPureIntro; exact Hact_u1. }
    iIntros (Hku1_f) "Hku_l". iEval (rewrite Hku1_f) in "Hku_l".
    iAssert (inc_activeR this 1 F_Added C_pending CB_pending idt1)
      with "[Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hku_f Hc_r Hkd_r]" as "Hact1".
    { unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; iFrame; iPureIntro; exact Hact1. }
    match goal with |- _ (wp_block _ ?rho _ _) => set (rho_ku := rho) end.
    (* Pass 2: `deduplicate_binaries_round ();` *)
    iApply (wp_inc_orch_pass_guard rho_ku fn_inc_deduplicate m_inc_deduplicate _ _
              this ku_p false F_Added C_pending CB_pending idt idt1 PostQ
              eq_refl eq_refl eq_refl m_inc_deduplicate_in_tu eq_refl ltac:(eexists; reflexivity) Ho1
              (fun Qm => ltac:(iIntros "(Hm0 & Ha & HQm)";
                 iApply (wp_inc_deduplicate_binaries_round this F_Added C_pending CB_pending idt1 Qm with "[$Hm0 $Ha HQm]");
                 iIntros (rp idt' Hp) "Ha' Hrp"; iApply ("HQm" $! rp idt' (IncPassPost_to_OrchPost _ _ Hp) with "Ha' Hrp")))
              Hret_ku with "[$Hmod $Hku_l $HQ $Hact1]").
    iIntros (idt2 [Ho2 _]) "Hku_l HQ Hact2".
    (* Pass 3: `transred_round ();` *)
    iApply (wp_inc_orch_pass_guard rho_ku fn_inc_transred m_inc_transred _ _
              this ku_p false F_Added C_pending CB_pending idt idt2 PostQ
              eq_refl eq_refl eq_refl m_inc_transred_in_tu eq_refl ltac:(eexists; reflexivity) Ho2
              (fun Qm => ltac:(iIntros "(Hm0 & Ha & HQm)";
                 iApply (wp_inc_transred_round this F_Added C_pending CB_pending idt2 Qm with "[$Hm0 $Ha HQm]");
                 iIntros (rp idt' Hp) "Ha' Hrp"; iApply ("HQm" $! rp idt' (IncPassPost_to_OrchPost _ _ Hp) with "Ha' Hrp")))
              Hret_ku with "[$Hmod $Hku_l $HQ $Hact2]").
    iIntros (idt3 [Ho3 _]) "Hku_l HQ Hact3".
    (* Pass 4: `congruence_round ();` *)
    iApply (wp_inc_orch_pass_guard rho_ku fn_inc_congruence m_inc_congruence _ _
              this ku_p false F_Added C_pending CB_pending idt idt3 PostQ
              eq_refl eq_refl eq_refl m_inc_congruence_in_tu eq_refl ltac:(eexists; reflexivity) Ho3
              (fun Qm => ltac:(iIntros "(Hm0 & Ha & HQm)";
                 iApply (wp_inc_congruence_round this F_Added C_pending CB_pending idt3 Qm with "[$Hm0 $Ha HQm]");
                 iIntros (rp idt' Hp) "Ha' Hrp"; iApply ("HQm" $! rp idt' (IncPassPost_to_OrchPost _ _ Hp) with "Ha' Hrp")))
              Hret_ku with "[$Hmod $Hku_l $HQ $Hact3]").
    iIntros (idt4 [Ho4 _]) "Hku_l HQ Hact4".
    (* Pass 5: `htr_round ();` *)
    iApply (wp_inc_orch_pass_guard rho_ku fn_inc_htr m_inc_htr _ _
              this ku_p false F_Added C_pending CB_pending idt idt4 PostQ
              eq_refl eq_refl eq_refl m_inc_htr_in_tu eq_refl ltac:(eexists; reflexivity) Ho4
              (fun Qm => ltac:(iIntros "(Hm0 & Ha & HQm)";
                 iApply (wp_inc_htr_round this F_Added C_pending CB_pending idt4 Qm with "[$Hm0 $Ha HQm]");
                 iIntros (rp idt' Hp) "Ha' Hrp"; iApply ("HQm" $! rp idt' (IncPassPost_to_OrchPost _ _ Hp) with "Ha' Hrp")))
              Hret_ku with "[$Hmod $Hku_l $HQ $Hact4]").
    iIntros (idt5 [Ho5 _]) "Hku_l HQ Hact5".
    (* Pass 6: `hbr_probe_round ();` *)
    iApply (wp_inc_orch_pass_guard rho_ku fn_inc_hbr_probe m_inc_hbr_probe _ _
              this ku_p false F_Added C_pending CB_pending idt idt5 PostQ
              eq_refl eq_refl eq_refl m_inc_hbr_probe_in_tu eq_refl ltac:(eexists; reflexivity) Ho5
              (fun Qm => ltac:(iIntros "(Hm0 & Ha & HQm)";
                 iApply (wp_inc_hbr_probe_round this F_Added C_pending CB_pending idt5 Qm with "[$Hm0 $Ha HQm]");
                 iIntros (rp idt' Hp) "Ha' Hrp"; iApply ("HQm" $! rp idt' (IncPassPost_to_OrchPost _ _ Hp) with "Ha' Hrp")))
              Hret_ku with "[$Hmod $Hku_l $HQ $Hact5]").
    iIntros (idt6 [Ho6 _]) "Hku_l HQ Hact6".
    (* Pass 7: `backbone_round ();` *)
    iApply (wp_inc_orch_pass_guard rho_ku fn_inc_backbone m_inc_backbone _ _
              this ku_p false F_Added C_pending CB_pending idt idt6 PostQ
              eq_refl eq_refl eq_refl m_inc_backbone_in_tu eq_refl ltac:(eexists; reflexivity) Ho6
              (fun Qm => ltac:(iIntros "(Hm0 & Ha & HQm)";
                 iApply (wp_inc_backbone_round this F_Added C_pending CB_pending idt6 Qm with "[$Hm0 $Ha HQm]");
                 iIntros (rp idt' Hp) "Ha' Hrp"; iApply ("HQm" $! rp idt' (IncPassPost_to_OrchPost _ _ Hp) with "Ha' Hrp")))
              Hret_ku with "[$Hmod $Hku_l $HQ $Hact6]").
    iIntros (idt7 [Ho7 _]) "Hku_l HQ Hact7".
    (* Pass 8: `sweep_round ();` *)
    iApply (wp_inc_orch_pass_guard rho_ku fn_inc_sweep m_inc_sweep _ _
              this ku_p false F_Added C_pending CB_pending idt idt7 PostQ
              eq_refl eq_refl eq_refl m_inc_sweep_in_tu eq_refl ltac:(eexists; reflexivity) Ho7
              (fun Qm => ltac:(iIntros "(Hm0 & Ha & HQm)";
                 iApply (wp_inc_sweep_round this F_Added C_pending CB_pending idt7 Qm with "[$Hm0 $Ha HQm]");
                 iIntros (rp idt' Hp) "Ha' Hrp"; iApply ("HQm" $! rp idt' (IncPassPost_to_OrchPost _ _ Hp) with "Ha' Hrp")))
              Hret_ku with "[$Hmod $Hku_l $HQ $Hact7]").
    iIntros (idt8 [Ho8 _]) "Hku_l HQ Hact8".
    (* Pass 9: `instantiate_round ();` *)
    iApply (wp_inc_orch_pass_guard rho_ku fn_inc_instantiate m_inc_instantiate _ _
              this ku_p false F_Added C_pending CB_pending idt idt8 PostQ
              eq_refl eq_refl eq_refl m_inc_instantiate_in_tu eq_refl ltac:(eexists; reflexivity) Ho8
              (fun Qm => ltac:(iIntros "(Hm0 & Ha & HQm)";
                 iApply (wp_inc_instantiate_round this F_Added C_pending CB_pending idt8 Qm with "[$Hm0 $Ha HQm]");
                 iIntros (rp idt' Hp) "Ha' Hrp"; iApply ("HQm" $! rp idt' (IncPassPost_to_OrchPost _ _ Hp) with "Ha' Hrp")))
              Hret_ku with "[$Hmod $Hku_l $HQ $Hact8]").
    iIntros (idt9 [Ho9 _]) "Hku_l HQ Hact9".
    (* Pass 10: `cover_round ();` *)
    iApply (wp_inc_orch_pass_guard rho_ku fn_inc_cover m_inc_cover _ _
              this ku_p false F_Added C_pending CB_pending idt idt9 PostQ
              eq_refl eq_refl eq_refl m_inc_cover_in_tu eq_refl ltac:(eexists; reflexivity) Ho9
              (fun Qm => ltac:(iIntros "(Hm0 & Ha & HQm)";
                 iApply (wp_inc_cover_round this F_Added C_pending CB_pending idt9 Qm with "[$Hm0 $Ha HQm]");
                 iIntros (rp idt' Hp) "Ha' Hrp"; iApply ("HQm" $! rp idt' (IncPassPost_to_OrchPost _ _ Hp) with "Ha' Hrp")))
              Hret_ku with "[$Hmod $Hku_l $HQ $Hact9]").
    iIntros (idt10 [Ho10 _]) "Hku_l HQ Hact10".
    (* Pass 11: `condition_round ();` *)
    iApply (wp_inc_orch_pass_guard rho_ku fn_inc_condition m_inc_condition _ _
              this ku_p false F_Added C_pending CB_pending idt idt10 PostQ
              eq_refl eq_refl eq_refl m_inc_condition_in_tu eq_refl ltac:(eexists; reflexivity) Ho10
              (fun Qm => ltac:(iIntros "(Hm0 & Ha & HQm)";
                 iApply (wp_inc_condition_round this F_Added C_pending CB_pending idt10 Qm with "[$Hm0 $Ha HQm]");
                 iIntros (rp idt' Hp) "Ha' Hrp"; iApply ("HQm" $! rp idt' (IncPassPost_to_OrchPost _ _ Hp) with "Ha' Hrp")))
              Hret_ku with "[$Hmod $Hku_l $HQ $Hact10]").
    iIntros (idt11 [Ho11 _]) "Hku_l HQ Hact11".
    (* Pass 12: `elimfast_round ();` *)
    iApply (wp_inc_orch_pass_guard rho_ku fn_inc_elimfast m_inc_elimfast _ _
              this ku_p false F_Added C_pending CB_pending idt idt11 PostQ
              eq_refl eq_refl eq_refl m_inc_elimfast_in_tu eq_refl ltac:(eexists; reflexivity) Ho11
              (fun Qm => ltac:(iIntros "(Hm0 & Ha & HQm)";
                 iApply (wp_inc_elimfast_round this F_Added C_pending CB_pending idt11 Qm with "[$Hm0 $Ha HQm]");
                 iIntros (rp idt' Hp) "Ha' Hrp"; iApply ("HQm" $! rp idt' (IncPassPost_to_OrchPost _ _ Hp) with "Ha' Hrp")))
              Hret_ku with "[$Hmod $Hku_l $HQ $Hact11]").
    iIntros (idt12 [Ho12 _]) "Hku_l HQ Hact12".
    (* Pass 13: `factor_round ();` *)
    iApply (wp_inc_orch_pass_guard rho_ku fn_inc_factor m_inc_factor _ _
              this ku_p false F_Added C_pending CB_pending idt idt12 PostQ
              eq_refl eq_refl eq_refl m_inc_factor_in_tu eq_refl ltac:(eexists; reflexivity) Ho12
              (fun Qm => ltac:(iIntros "(Hm0 & Ha & HQm)";
                 iApply (wp_inc_factor_round this F_Added C_pending CB_pending idt12 Qm with "[$Hm0 $Ha HQm]");
                 iIntros (rp idt' Hp) "Ha' Hrp"; iApply ("HQm" $! rp idt' (IncPassPost_to_OrchPost _ _ Hp) with "Ha' Hrp")))
              Hret_ku with "[$Hmod $Hku_l $HQ $Hact12]").
    iIntros (idt13 [Ho13 (Hku13_f & Hpu13_f & Hlvl13_0 & Hal13_0)])
      "Hku_l HQ [(Hst & (Hk & Hvc & Hpu & Hac & Hal) & Horig & (Hnp & Hirr & Hprot_r) & Hqry & Hscr & Hkraw) %Hact13]".
    pose proof (ipwf_np_bnd _ _ (iai_prot _ _ _ _ Hact13)) as Hnp13_b.
    pose proof (cwf_vars_bnd _ _ (kinv_core _ _ (iai_kernel _ _ _ _ Hact13))) as HN13_b.
    assert (Hib_np13 : int_bound idt13.(id_prot).(ip_num_protected))
      by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    (* `if (num_protected == 0) { irred_entailed_flag = false; k->preprocess(); ku = k->unsat; if (ku) { perm_unsat = true; return; } }` *)
    iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (idt13.(id_prot).(ip_num_protected) = 0))
              (this ,, _field (Field inc_cls (field_name.Id "num_protected"%pstring))
                 |-> primR Tint 1$m (Vint idt13.(id_prot).(ip_num_protected)) **
               this |-> structR inc_cls 1$m))
      with "Hnp Hst";
      [intros ?; apply wp_cmp_field_const;
         [reflexivity | exact Hib_np13 | exact int_bound_0 | solve_cmp] |].
    iSplit.
    - iIntros (Hnp0_b) "[Hnp Hst]". apply bool_decide_eq_true_1 in Hnp0_b.
      iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "irred_entailed_flag"%pstring)
        with "Hirr Hst"; [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hirr Hst".
      iStep (wp_stmt_k_core_inproc_call _ fn_preprocess m_preprocess _ _
                this idt13.(id_ctrl).(ic_kp) 1 1 (F_kernel_active idt13) idt13.(id_kd))
        with "Hmod Hk Hst Hkraw";
        [reflexivity | exact m_preprocess_in_inc_tu | reflexivity | eexists; reflexivity |
         exact (iai_kernel _ _ _ _ Hact13) |
         intros Qm; exact (wp_m_preprocess idt13.(id_ctrl).(ic_kp) (F_kernel_active idt13) idt13.(id_kd) Qm) |].
      iIntros (kd_p [Hkinv_p [Hmv_p [Hrr_p Hsimp_p]]]) "Hk Hst (Hkst & (Hm & Hku_f & Hc_r) & Hkd_r)".
      destruct (active_zero_prot_core_pass_preserves_inv F_Added C_pending CB_pending
                  idt13 kd_p Hact13 Hpu13_f Hku13_f Hal13_0 Hnp0_b
                  Hkinv_p Hmv_p Hrr_p Hsimp_p)
        as [Hact_p Horch_p].
      set (idt_p := idt_after_core_inproc idt13 kd_p).
      iStep (wp_stmt_set_local_k_bool _ "ku"%pstring "unsat"%pstring _ _
                ku_p this idt13.(id_ctrl).(ic_kp) 1 1 1 1 false kd_p.(kd_core).(kc_unsat))
        with "Hku_l Hk Hst Hkst Hku_f"; [reflexivity | reflexivity |].
      iIntros "Hku_l Hk Hst Hkst Hku_f".
      iStep (wp_block_if_then_r inc_tu _ _ _ _ _ kd_p.(kd_core).(kc_unsat)
                (ku_p |-> primR Tbool 1$m (Vbool kd_p.(kd_core).(kc_unsat))))
        with "Hku_l"; [intros ?; apply wp_op_local_bool_only; reflexivity |].
      iSplit.
      + iIntros (Hkup_t) "Hku_l".
        iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "perm_unsat"%pstring)
          with "Hpu Hst"; [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hpu Hst".
        iApply wp_block_return_void; [reflexivity|]. iApply Kseq_elim_ret_void. iApply Kseq_elim_ret_void.
        pose proof (active_sync_perm_unsat_from_kc_unsat F_Added C_pending CB_pending idt_p Hact_p Hkup_t) as Hact_pu.
        assert (Ho_pu : IncOrchPost idt (idt_set_perm_unsat idt_p)).
        { destruct Ho13 as (Hm13 & Hk13 & Hvc13 & Hac13 & Hor13 & Hq13 & Hnp13 & Hu13 & Hf13 & Hp13 & Hrr13 & Hpu13 & _).
          refine (conj (eq_trans Hmv_p Hm13)
                 (conj Hk13 (conj Hvc13 (conj Hac13 (conj Hor13 (conj Hq13
                 (conj Hnp13 (conj Hu13 (conj Hf13 (conj Hp13
                 (conj (eq_trans Hrr_p Hrr13)
                 (conj (fun _ => conj eq_refl Hkup_t)
                       (fun Hb => ltac:(simpl in Hb; congruence)))))))))))))). }
        iEval (rewrite Hkup_t) in "Hku_l".
        iApply (Hret_ku (idt_set_perm_unsat idt_p) Ho_pu
                  with "[$Hku_l $HQ Hst Hk Hvc Hpu Hac Hal Horig Hnp Hirr Hprot_r Hqry Hscr Hkst Hm Hku_f Hc_r Hkd_r]").
        unfold inc_activeR, inc_rawR, incCtrlR, incProtR, kernel_rawR, coreR; simpl; iFrame; iPureIntro; exact Hact_pu.
      + iIntros (Hkup_f) "Hku_l".
        pose proof (IncOrchPost_trans idt idt13 idt_p Ho13 (Horch_p Hkup_f)) as Ho_fin.
        iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
        iApply (Kdel_bool_elim ku_p _); [exact Logic.I | iFrame "Hku_l"].
        iApply Kmeth_void_direct. iIntros (rp) "Hrp".
        unfold PostQ; iApply ("HQ" $! rp idt_p
                  with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hnp Hirr Hprot_r Hqry Hscr Hkst Hm Hku_f Hc_r Hkd_r] Hrp").
        * exact Ho_fin.
        * unfold inc_activeR, inc_rawR, incCtrlR, incProtR, kernel_rawR, coreR; simpl; iFrame; iPureIntro; exact Hact_p.
    - iIntros (_) "[Hnp Hst]".
      iApply wp_block_nil.
      iApply (Kdel_bool_elim ku_p false); [exact Logic.I | iFrame "Hku_l"].
      iApply Kmeth_void_direct. iIntros (rp) "Hrp".
      unfold PostQ; iApply ("HQ" $! rp idt13
                with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hnp Hirr Hprot_r Hqry Hscr Hkraw] Hrp").
      + exact Ho13.
      + unfold inc_activeR, inc_rawR, incCtrlR, incProtR; iFrame; iPureIntro; exact Hact13.
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** *** 2.2 `IncrementalKernel::inprocess_full()` (`m_inc_inprocess_full`)   *)
  (* ------------------------------------------------------------------------ *)

  Theorem wp_inc_inprocess_full (this : ptr)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (Q : ptr -> epred) :
    inc_activeR this 1 F_Added C_pending CB_pending idt **
    (Forall (rp : ptr) (idt' : IncData),
       [| IncOrchPost idt idt' |] -*
       inc_activeR this 1 F_Added C_pending CB_pending idt' -*
       rp |-> primR Tvoid 1$m Vvoid -*
       Q rp)
    |-- wp_method inc_tu m_inc_inprocess_full [this] Q.
  Proof.
    lazymatch goal with |- ?LHS |-- _ => let Qp := find_last_sep LHS in set (PostQ := Qp) end.
    unfold m_inc_inprocess_full.
    apply wp_method_block0; [reflexivity|].
    iIntros "(#Hmod & [(Hst & (Hk & Hvc & Hpu & Hac & Hal) & Horig & Hprot & Hqry & Hscr & (Hkst & (Hm & Hku_f & Hl_f & Hc_r) & Hheur & Hdb & Hwatch & Hocc & Hext)) %Hact0] & HQ)".
    pose proof (iai_kernel _ _ _ _ Hact0) as Hkinv0.
    pose proof (kinv_core _ _ Hkinv0) as Hcwf0.
    pose proof (cwf_vars_bnd _ _ Hcwf0) as HN0_b.
    pose proof (cwf_lvl_bnd _ _ Hcwf0) as Hlvl0_b.
    (* `bool ku = k->unsat; if (ku) { perm_unsat = true; return; }` *)
    iStep wp_decl_k_field_bool with "Hk Hst Hkst Hku_f"; [reflexivity|].
    iIntros (ku_p) "Hk Hst Hkst Hku_f Hku_l".
    iStep (wp_block_if_then_r inc_tu _ _ _ _ _ idt.(id_kd).(kd_core).(kc_unsat)
              (ku_p |-> primR Tbool 1$m (Vbool idt.(id_kd).(kd_core).(kc_unsat))))
      with "Hku_l"; [intros ?; apply wp_op_local_bool_only; reflexivity |].
    iSplit.
    { iIntros (Hku0_t) "Hku_l".
      iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "perm_unsat"%pstring)
        with "Hpu Hst"; [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hpu Hst".
      iApply wp_block_return_void; [reflexivity|]. iApply Kseq_elim_ret_void.
      iApply (Kdel_bool_elim ku_p _); [exact Logic.I | iFrame "Hku_l"].
      iApply Kmeth_void_ret_direct. iIntros (rp) "Hrp".
      pose proof (active_sync_perm_unsat_from_kc_unsat F_Added C_pending CB_pending idt Hact0 Hku0_t) as Hact_u0.
      unfold PostQ; iApply ("HQ" $! rp (idt_set_perm_unsat idt)
                with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hku_f Hl_f Hc_r Hheur Hdb Hwatch Hocc Hext] Hrp");
        [exact (IncOrchPost_set_perm_unsat idt Hku0_t) |
         unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; simpl; iFrame; iPureIntro; exact Hact_u0]. }
    iIntros (Hku0_f) "Hku_l". iEval (rewrite Hku0_f) in "Hku_l".
    assert (Hpu0_f : idt.(id_ctrl).(ic_perm_unsat) = false).
    { destruct (idt.(id_ctrl).(ic_perm_unsat)) eqn:Hpu; [|reflexivity].
      pose proof (iai_perm_sync _ _ _ _ Hact0 Hpu); congruence. }
    (* `int cur_lvl = k->level; if (cur_lvl > 0) { k->backtrack(0); } assump_level = 0; k->compact_clauses(false);` *)
    assert (Hclvl_ib : int_bound idt.(id_kd).(kd_core).(kc_level))
      by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    iStep wp_decl_k_field_int with "Hk Hst Hkst Hl_f"; [reflexivity|].
    iIntros (clvl_p) "Hk Hst Hkst Hl_f Hclvl".
    iAssert (coreR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd).(kd_core))
      with "[Hm Hku_f Hl_f Hc_r]" as "Hcore0"; [unfold coreR; iFrame|].
    set (R_inproc := (clvl_p |-> primR Tint 1$m (Vint idt.(id_kd).(kd_core).(kc_level)) ** PostQ)%I).
    assert (Hret_ku : forall idt_u : IncData,
      IncOrchPost idt idt_u ->
      ku_p |-> primR Tbool 1$m (Vbool true) **
      R_inproc **
      inc_activeR this 1 F_Added C_pending CB_pending idt_u
      |-- Kdel_int clvl_p (Kdel_bool ku_p (Kmeth Q)) ReturnVoid).
    { intros idt_u Ho_u.
      unfold R_inproc; iIntros "(Hku_l & [Hclvl HQ] & Hact_u)".
      iApply (Kdel_int_elim clvl_p _); [exact Logic.I | iFrame "Hclvl"].
      iApply (Kdel_bool_elim ku_p true); [exact Logic.I | iFrame "Hku_l"].
      iApply Kmeth_void_ret_direct. iIntros (rp) "Hrp".
      unfold PostQ; iApply ("HQ" $! rp idt_u with "[%] Hact_u Hrp"); exact Ho_u. }
    lazymatch goal with |- _ (wp_block _ ?rho (_ :: ?ss) ?K) =>
      set (ρ_b := rho); set (ss_b := ss); set (K_b := K)
    end.
    assert (Hafter_bt : forall c1 : CoreData,
      CoreWF idt.(id_kd).(kd_db).(kdb_num_clauses) c1 ->
      c1.(kc_max_var) = idt.(id_kd).(kd_core).(kc_max_var) ->
      c1.(kc_unsat)   = false ->
      c1.(kc_level)   = 0 ->
      c1.(kc_eliminated_vars) = idt.(id_kd).(kd_core).(kc_eliminated_vars) ->
      (forall v : Z, elim_of_core c1 v = elim_of_core idt.(id_kd).(kd_core) v) ->
      level0_trail_lits c1 = level0_trail_lits idt.(id_kd).(kd_core) ->
      denoteModule inc_tu **
      ku_p |-> primR Tbool 1$m (Vbool false) **
      R_inproc **
      this |-> structR inc_cls 1$m **
      this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
      this ,, _field (Field inc_cls (field_name.Id "var_cap"%pstring)) |-> primR Tint 1$m (Vint idt.(id_ctrl).(ic_var_cap)) **
      this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool false) **
      this ,, _field (Field inc_cls (field_name.Id "assump_conflict"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_ctrl).(ic_assump_conflict)) **
      this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint idt.(id_ctrl).(ic_assump_level)) **
      incOrigR this 1 idt.(id_orig) **
      incProtR this 1 idt.(id_prot) **
      incQueryR this 1 idt.(id_query) **
      incScratchR this 1 idt.(id_scratch) **
      idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
      coreR idt.(id_ctrl).(ic_kp) 1 c1 **
      heurR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd).(kd_heur) **
      dbR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd).(kd_db) **
      watchR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd).(kd_watch) **
      occR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd).(kd_occ) **
      extR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd).(kd_ext)
      |-- wp_block inc_tu ρ_b ss_b K_b).
    2: {
      iEval (rewrite Hpu0_f) in "Hpu".
      iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (idt.(id_kd).(kd_core).(kc_level) > 0))
                (clvl_p |-> primR Tint 1$m (Vint idt.(id_kd).(kd_core).(kc_level))))
        with "Hclvl";
        [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hclvl_ib | exact int_bound_0 | solve_cmp] |].
      iSplit.
      - iIntros (Hgt0) "Hclvl".
        iStep wp_stmt_k_backtrack_0 with "Hmod Hk Hst Hkst Hcore0"; [reflexivity | exact Hcwf0 |].
        iIntros (c1 (Hcwf1 & Hmv1 & Hku1 & Hlvl1 & Hev1 & Hel1 & Hl01)) "Hk Hst Hkst Hcore1".
        rewrite Hku0_f in Hku1.
        iApply wp_block_nil. iApply Kseq_elim_normal.
        iApply (Hafter_bt c1 Hcwf1 Hmv1 Hku1 Hlvl1 Hev1 Hel1 Hl01).
        unfold R_inproc; iFrame "∗ #".
      - iIntros (Hle0) "Hclvl". apply bool_decide_eq_false in Hle0.
        assert (Hlvl0 : idt.(id_kd).(kd_core).(kc_level) = 0) by lia.
        iApply (Hafter_bt idt.(id_kd).(kd_core) Hcwf0 eq_refl Hku0_f Hlvl0 eq_refl (fun _ => eq_refl) eq_refl).
        unfold R_inproc; iFrame "∗ #". }
    unfold ρ_b, ss_b, K_b; clear ρ_b ss_b K_b.
    intros c1 Hcwf1 Hmv1 Hku1 Hlvl1 Hev1 Hel1 Hl01.
    iIntros "(#Hmod1 & Hku_l & HR & Hst & Hk & Hvc & Hpu & Hac & Hal & Horig & Hprot & Hqry & Hscr & Hkst & Hcore1 & Hheur & Hdb & Hwatch & Hocc & Hext)".
    iStep (wp_stmt_set_field_const inc_tu _ inc_cls "assump_level"%pstring)
      with "Hal Hst"; [exact cadical_inc_tu_cpp17 | reflexivity | exact int_bound_0 |]; iIntros "Hal Hst".
    destruct (active_backtrack_0_preserves_inv F_Added C_pending CB_pending idt c1
                Hact0 Hcwf1 Hmv1 (eq_trans Hku1 (eq_sym Hku0_f)) Hlvl1 Hev1 Hel1 Hl01)
      as [Hact_bt _].
    set (idt_bt := idt_backtrack_0 idt c1).
    iAssert (kernel_rawR idt.(id_ctrl).(ic_kp) 1 idt_bt.(id_kd))
      with "[Hkst Hcore1 Hheur Hdb Hwatch Hocc Hext]" as "Hkraw_bt";
      [unfold kernel_rawR; simpl; iFrame|].
    (* `k->compact_clauses(false);` *)
    iStep (wp_stmt_k_compact_clauses_false _ _ _ this idt.(id_ctrl).(ic_kp) 1 1
              (F_kernel_active idt_bt) idt_bt.(id_kd))
      with "Hmod1 Hk Hst Hkraw_bt";
      [reflexivity | exact (iai_kernel _ _ _ _ Hact_bt) |].
    iIntros (kd_cp (Hkinv_cp & Hmv_cp & Hku_cp & Hlvl_cp & _ & _ & _ & _ & Hel_cp & _ & Hheur_cp & _ & Hext_cp & HF_cp & _))
      "Hk Hst Hkraw_cp".
    simpl in Hmv_cp, Hku_cp, Hlvl_cp, Hheur_cp, Hext_cp.
    rewrite Hmv1 in Hmv_cp; rewrite Hku1 in Hku_cp; rewrite Hlvl1 in Hlvl_cp.
    destruct (iai_prot_cover _ _ _ _ Hact_bt) as [_ [Hp2_bt _]].
    cbn in Hp2_bt; rewrite Hmv1 in Hp2_bt.
    pose proof (active_level0_equiv_step_preserves_inv F_Added C_pending CB_pending
                  idt_bt idt.(id_scratch) kd_cp Hact_bt Hpu0_f Hku1 Hkinv_cp
                  (eq_trans Hmv_cp (eq_sym Hmv1)) Hku_cp Hlvl_cp
                  (ltac:(simpl; rewrite Hmv1; intros v Hv Hpv; rewrite (Hel_cp v); exact (Hp2_bt Hpu0_f Hku1 v Hv Hpv)))
                  Hext_cp (iai_scratch _ _ _ _ Hact_bt)
                  (fun V => ltac:(rewrite HF_cp; exact (iff_refl _))))
      as Hact_cp.
    set (idt_cp := idt_update_kd_sc idt_bt idt.(id_scratch) kd_cp).
    assert (Ho_cp : IncOrchPost idt idt_cp).
    { unfold IncOrchPost, idt_cp, idt_update_kd_sc, idt_bt, idt_backtrack_0; simpl.
      rewrite Hheur_cp.
      refine (conj Hmv_cp (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
             (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
             (conj eq_refl (conj (fun Hbad => ltac:(congruence))
             (fun _ => conj eq_refl (conj Hlvl_cp eq_refl)))))))))))))). }
    iAssert (inc_activeR this 1 F_Added C_pending CB_pending idt_cp)
      with "[Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkraw_cp]" as "Hact_cp".
    { unfold inc_activeR, inc_rawR, incCtrlR; simpl; iFrame; iPureIntro; exact Hact_cp. }
    match goal with |- _ (wp_block _ ?rho _ _) => set (rho_ku := rho) end.
    (* 7 guarded inprocessing passes: *)
    (* 1. `deduplicate_binaries_round ();` *)
    iApply (wp_inc_orch_pass_guard rho_ku fn_inc_deduplicate m_inc_deduplicate _ _
              this ku_p false F_Added C_pending CB_pending idt idt_cp R_inproc
              eq_refl eq_refl eq_refl m_inc_deduplicate_in_tu eq_refl ltac:(eexists; reflexivity) Ho_cp
              (fun Qm => ltac:(iIntros "(Hm0 & Ha & HQm)";
                 iApply (wp_inc_deduplicate_binaries_round this F_Added C_pending CB_pending idt_cp Qm with "[$Hm0 $Ha HQm]");
                 iIntros (rp idt' Hp) "Ha' Hrp"; iApply ("HQm" $! rp idt' (IncPassPost_to_OrchPost _ _ Hp) with "Ha' Hrp")))
              Hret_ku with "[$Hmod1 $Hku_l $HR $Hact_cp]").
    iIntros (idt1 [Ho1 _]) "Hku_l HR Hact1".
    (* 2. `transred_round ();` *)
    iApply (wp_inc_orch_pass_guard rho_ku fn_inc_transred m_inc_transred _ _
              this ku_p false F_Added C_pending CB_pending idt idt1 R_inproc
              eq_refl eq_refl eq_refl m_inc_transred_in_tu eq_refl ltac:(eexists; reflexivity) Ho1
              (fun Qm => ltac:(iIntros "(Hm0 & Ha & HQm)";
                 iApply (wp_inc_transred_round this F_Added C_pending CB_pending idt1 Qm with "[$Hm0 $Ha HQm]");
                 iIntros (rp idt' Hp) "Ha' Hrp"; iApply ("HQm" $! rp idt' (IncPassPost_to_OrchPost _ _ Hp) with "Ha' Hrp")))
              Hret_ku with "[$Hmod1 $Hku_l $HR $Hact1]").
    iIntros (idt2 [Ho2 _]) "Hku_l HR Hact2".
    (* 3. `congruence_round ();` *)
    iApply (wp_inc_orch_pass_guard rho_ku fn_inc_congruence m_inc_congruence _ _
              this ku_p false F_Added C_pending CB_pending idt idt2 R_inproc
              eq_refl eq_refl eq_refl m_inc_congruence_in_tu eq_refl ltac:(eexists; reflexivity) Ho2
              (fun Qm => ltac:(iIntros "(Hm0 & Ha & HQm)";
                 iApply (wp_inc_congruence_round this F_Added C_pending CB_pending idt2 Qm with "[$Hm0 $Ha HQm]");
                 iIntros (rp idt' Hp) "Ha' Hrp"; iApply ("HQm" $! rp idt' (IncPassPost_to_OrchPost _ _ Hp) with "Ha' Hrp")))
              Hret_ku with "[$Hmod1 $Hku_l $HR $Hact2]").
    iIntros (idt3 [Ho3 _]) "Hku_l HR Hact3".
    (* 4. `hbr_probe_round ();` *)
    iApply (wp_inc_orch_pass_guard rho_ku fn_inc_hbr_probe m_inc_hbr_probe _ _
              this ku_p false F_Added C_pending CB_pending idt idt3 R_inproc
              eq_refl eq_refl eq_refl m_inc_hbr_probe_in_tu eq_refl ltac:(eexists; reflexivity) Ho3
              (fun Qm => ltac:(iIntros "(Hm0 & Ha & HQm)";
                 iApply (wp_inc_hbr_probe_round this F_Added C_pending CB_pending idt3 Qm with "[$Hm0 $Ha HQm]");
                 iIntros (rp idt' Hp) "Ha' Hrp"; iApply ("HQm" $! rp idt' (IncPassPost_to_OrchPost _ _ Hp) with "Ha' Hrp")))
              Hret_ku with "[$Hmod1 $Hku_l $HR $Hact3]").
    iIntros (idt4 [Ho4 _]) "Hku_l HR Hact4".
    (* 5. `backbone_round ();` *)
    iApply (wp_inc_orch_pass_guard rho_ku fn_inc_backbone m_inc_backbone _ _
              this ku_p false F_Added C_pending CB_pending idt idt4 R_inproc
              eq_refl eq_refl eq_refl m_inc_backbone_in_tu eq_refl ltac:(eexists; reflexivity) Ho4
              (fun Qm => ltac:(iIntros "(Hm0 & Ha & HQm)";
                 iApply (wp_inc_backbone_round this F_Added C_pending CB_pending idt4 Qm with "[$Hm0 $Ha HQm]");
                 iIntros (rp idt' Hp) "Ha' Hrp"; iApply ("HQm" $! rp idt' (IncPassPost_to_OrchPost _ _ Hp) with "Ha' Hrp")))
              Hret_ku with "[$Hmod1 $Hku_l $HR $Hact4]").
    iIntros (idt5 [Ho5 _]) "Hku_l HR Hact5".
    (* 6. `instantiate_round ();` *)
    iApply (wp_inc_orch_pass_guard rho_ku fn_inc_instantiate m_inc_instantiate _ _
              this ku_p false F_Added C_pending CB_pending idt idt5 R_inproc
              eq_refl eq_refl eq_refl m_inc_instantiate_in_tu eq_refl ltac:(eexists; reflexivity) Ho5
              (fun Qm => ltac:(iIntros "(Hm0 & Ha & HQm)";
                 iApply (wp_inc_instantiate_round this F_Added C_pending CB_pending idt5 Qm with "[$Hm0 $Ha HQm]");
                 iIntros (rp idt' Hp) "Ha' Hrp"; iApply ("HQm" $! rp idt' (IncPassPost_to_OrchPost _ _ Hp) with "Ha' Hrp")))
              Hret_ku with "[$Hmod1 $Hku_l $HR $Hact5]").
    iIntros (idt6 [Ho6 _]) "Hku_l HR Hact6".
    (* 7. `elimfast_round ();` *)
    iApply (wp_inc_orch_pass_guard rho_ku fn_inc_elimfast m_inc_elimfast _ _
              this ku_p false F_Added C_pending CB_pending idt idt6 R_inproc
              eq_refl eq_refl eq_refl m_inc_elimfast_in_tu eq_refl ltac:(eexists; reflexivity) Ho6
              (fun Qm => ltac:(iIntros "(Hm0 & Ha & HQm)";
                 iApply (wp_inc_elimfast_round this F_Added C_pending CB_pending idt6 Qm with "[$Hm0 $Ha HQm]");
                 iIntros (rp idt' Hp) "Ha' Hrp"; iApply ("HQm" $! rp idt' (IncPassPost_to_OrchPost _ _ Hp) with "Ha' Hrp")))
              Hret_ku with "[$Hmod1 $Hku_l $HR $Hact6]").
    iIntros (idt7 [Ho7 (Hku7_f & Hpu7_f & Hlvl7_0 & Hal7_0)])
      "Hku_l HR [(Hst & (Hk & Hvc & Hpu & Hac & Hal) & Horig & (Hnp & Hirr & Hprot_r) & Hqry & Hscr & Hkraw) %Hact7]".
    pose proof (ipwf_np_bnd _ _ (iai_prot _ _ _ _ Hact7)) as Hnp7_b.
    pose proof (cwf_vars_bnd _ _ (kinv_core _ _ (iai_kernel _ _ _ _ Hact7))) as HN7_b.
    assert (Hib_np7 : int_bound idt7.(id_prot).(ip_num_protected))
      by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    (* `if (num_protected == 0) { ... k->inprocess(); ... } else { int cf = k->conflicts; if (cf < 1000000000) k->next_inprobe = cf + 6000; }` *)
    iStep (wp_block_if_elif_r_inc _ _ _ _ _ _ (bool_decide (idt7.(id_prot).(ip_num_protected) = 0))
              (this ,, _field (Field inc_cls (field_name.Id "num_protected"%pstring))
                 |-> primR Tint 1$m (Vint idt7.(id_prot).(ip_num_protected)) **
               this |-> structR inc_cls 1$m))
      with "Hnp Hst";
      [intros ?; apply wp_cmp_field_const;
         [reflexivity | exact Hib_np7 | exact int_bound_0 | solve_cmp] |].
    iSplit.
    - iIntros (Hnp0_b) "[Hnp Hst]". apply bool_decide_eq_true_1 in Hnp0_b.
      iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "irred_entailed_flag"%pstring)
        with "Hirr Hst"; [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hirr Hst".
      iStep (wp_stmt_k_core_inproc_call _ fn_inprocess m_inprocess _ _
                this idt7.(id_ctrl).(ic_kp) 1 1 (F_kernel_active idt7) idt7.(id_kd))
        with "Hmod1 Hk Hst Hkraw";
        [reflexivity | exact m_inprocess_in_inc_tu | reflexivity | eexists; reflexivity |
         exact (iai_kernel _ _ _ _ Hact7) |
         intros Qm; exact (wp_m_inprocess idt7.(id_ctrl).(ic_kp) (F_kernel_active idt7) idt7.(id_kd) Qm) |].
      iIntros (kd_i [Hkinv_i [Hmv_i [Hrr_i Hsimp_i]]]) "Hk Hst (Hkst & (Hm & Hku_f & Hc_r) & Hkd_r)".
      destruct (active_zero_prot_core_pass_preserves_inv F_Added C_pending CB_pending
                  idt7 kd_i Hact7 Hpu7_f Hku7_f Hal7_0 Hnp0_b
                  Hkinv_i Hmv_i Hrr_i Hsimp_i)
        as [Hact_i Horch_i].
      set (idt_i := idt_after_core_inproc idt7 kd_i).
      iStep (wp_stmt_set_local_k_bool _ "ku"%pstring "unsat"%pstring _ _
                ku_p this idt7.(id_ctrl).(ic_kp) 1 1 1 1 false kd_i.(kd_core).(kc_unsat))
        with "Hku_l Hk Hst Hkst Hku_f"; [reflexivity | reflexivity |].
      iIntros "Hku_l Hk Hst Hkst Hku_f".
      iStep (wp_block_if_then_r inc_tu _ _ _ _ _ kd_i.(kd_core).(kc_unsat)
                (ku_p |-> primR Tbool 1$m (Vbool kd_i.(kd_core).(kc_unsat))))
        with "Hku_l"; [intros ?; apply wp_op_local_bool_only; reflexivity |].
      iSplit.
      + iIntros (Hkui_t) "Hku_l".
        iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "perm_unsat"%pstring)
          with "Hpu Hst"; [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hpu Hst".
        iApply wp_block_return_void; [reflexivity|]. iApply Kseq_elim_ret_void. iApply Kseq_elim_ret_void.
        pose proof (active_sync_perm_unsat_from_kc_unsat F_Added C_pending CB_pending idt_i Hact_i Hkui_t) as Hact_iu.
        assert (Ho_iu : IncOrchPost idt (idt_set_perm_unsat idt_i)).
        { destruct Ho7 as (Hm7 & Hk7 & Hvc7 & Hac7 & Hor7 & Hq7 & Hnp7 & Hu7 & Hf7 & Hp7 & Hrr7 & _ & _).
          refine (conj (eq_trans Hmv_i Hm7)
                 (conj Hk7 (conj Hvc7 (conj Hac7 (conj Hor7 (conj Hq7
                 (conj Hnp7 (conj Hu7 (conj Hf7 (conj Hp7
                 (conj (eq_trans Hrr_i Hrr7)
                 (conj (fun _ => conj eq_refl Hkui_t)
                       (fun Hb => ltac:(simpl in Hb; congruence)))))))))))))). }
        iEval (rewrite Hkui_t) in "Hku_l".
        iApply (Hret_ku (idt_set_perm_unsat idt_i) Ho_iu
                  with "[$Hku_l $HR Hst Hk Hvc Hpu Hac Hal Horig Hnp Hirr Hprot_r Hqry Hscr Hkst Hm Hku_f Hc_r Hkd_r]").
        unfold inc_activeR, inc_rawR, incCtrlR, incProtR, kernel_rawR, coreR; simpl; iFrame; iPureIntro; exact Hact_iu.
      + iIntros (Hkui_f) "Hku_l".
        pose proof (IncOrchPost_trans idt idt7 idt_i Ho7 (Horch_i Hkui_f)) as Ho_fin.
        unfold R_inproc; iDestruct "HR" as "[Hclvl HQ]".
        iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
        iApply (Kdel_int_elim clvl_p _);   [exact Logic.I | iFrame "Hclvl"].
        iApply (Kdel_bool_elim ku_p _);    [exact Logic.I | iFrame "Hku_l"].
        iApply Kmeth_void_direct. iIntros (rp) "Hrp".
        unfold PostQ; iApply ("HQ" $! rp idt_i
                  with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hnp Hirr Hprot_r Hqry Hscr Hkst Hm Hku_f Hc_r Hkd_r] Hrp").
        * exact Ho_fin.
        * unfold inc_activeR, inc_rawR, incCtrlR, incProtR, kernel_rawR, coreR; simpl; iFrame; iPureIntro; exact Hact_i.
    - iIntros (_) "[Hnp Hst]".
      (* `else { int cf = k->conflicts; if (cf < 1000000000) { k->next_inprobe = cf + 6000; } }` *)
      iApply wp_seq.
      pose proof (kinv_heur _ _ (iai_kernel _ _ _ _ Hact7)) as Hhwf7.
      set (h7 := idt7.(id_kd).(kd_heur)).
      set (cf := h7.(kh_conflicts)).
      pose proof (hwf_confl_bnd _ _ Hhwf7) as Hcf_b; fold h7 cf in Hcf_b.
      assert (Hib_cf : int_bound cf) by (unfold int_bound; lia).
      assert (Hib_1e9 : int_bound 1000000000) by (unfold int_bound; lia).
      assert (Hib_6000 : int_bound 6000) by (unfold int_bound; lia).
      iEval (unfold kernel_rawR, heurR) in "Hkraw".
      iDestruct "Hkraw" as "(Hkst & Hcore7 & (Hcf_f & Hridx_f & Hnres_f & Hnred_f & Hninp_f & Hh_r7) & Hkd_r7)".
      iStep wp_decl_k_field_int with "Hk Hst Hkst Hcf_f"; [reflexivity|].
      iIntros (cf_p) "Hk Hst Hkst Hcf_f Hcf_l".
      iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (cf < 1000000000))
                (cf_p |-> primR Tint 1$m (Vint cf)))
        with "Hcf_l";
        [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_cf | exact Hib_1e9 | solve_cmp] |].
      iSplit.
      + iIntros (Hcf_lt) "Hcf_l". apply bool_decide_eq_true_1 in Hcf_lt.
        assert (Hib_add : int_bound (cf + 6000)) by (unfold int_bound; lia).
        iStep (wp_stmt_set_k_field_var_const _ "next_inprobe"%pstring "cf"%pstring Badd _ _
                  this idt7.(id_ctrl).(ic_kp) cf_p 1 1 1 1 h7.(kh_next_inprobe) cf 6000 (cf + 6000))
          with "Hk Hst Hkst Hninp_f Hcf_l";
          [reflexivity | reflexivity | exact Hib_cf | exact Hib_6000 | exact Hib_add | reflexivity |].
        iIntros "Hk Hst Hkst Hninp_f Hcf_l".
        assert (Hhwf7' : HeurWF idt7.(id_kd).(kd_core).(kc_max_var) (heur_set_next_inprobe h7 (cf + 6000))).
        { destruct Hhwf7; constructor; simpl; try assumption; lia. }
        pose proof (active_with_heur_preserves_inv F_Added C_pending CB_pending idt7
                      (heur_set_next_inprobe h7 (cf + 6000)) Hact7 Hhwf7') as Hact7'.
        assert (Ho7' : IncOrchPost idt (idt_with_heur idt7 (heur_set_next_inprobe h7 (cf + 6000)))).
        { destruct Ho7 as (Hm7 & Hk7 & Hvc7 & Hac7 & Hor7 & Hq7 & Hnp7 & Hu7 & Hf7 & Hp7 & Hrr7 & Hpu7 & Hnu7).
          exact (conj Hm7 (conj Hk7 (conj Hvc7 (conj Hac7 (conj Hor7 (conj Hq7
                 (conj Hnp7 (conj Hu7 (conj Hf7 (conj Hp7 (conj Hrr7 (conj Hpu7 Hnu7)))))))))))). }
        unfold R_inproc; iDestruct "HR" as "[Hclvl HQ]".
        iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
        iApply (Kdel_int_elim cf_p cf);     [exact Logic.I | iFrame "Hcf_l"].
        iApply Kseq_elim_normal. iApply wp_block_nil.
        iApply (Kdel_int_elim clvl_p _);    [exact Logic.I | iFrame "Hclvl"].
        iApply (Kdel_bool_elim ku_p false); [exact Logic.I | iFrame "Hku_l"].
        iApply Kmeth_void_direct. iIntros (rp) "Hrp".
        unfold PostQ; iApply ("HQ" $! rp (idt_with_heur idt7 (heur_set_next_inprobe h7 (cf + 6000)))
                  with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hnp Hirr Hprot_r Hqry Hscr Hkst Hcore7 Hcf_f Hridx_f Hnres_f Hnred_f Hninp_f Hh_r7 Hkd_r7] Hrp").
        * exact Ho7'.
        * unfold inc_activeR, inc_rawR, incCtrlR, incProtR, kernel_rawR, heurR; simpl; iFrame; iPureIntro; exact Hact7'.
      + iIntros (_) "Hcf_l".
        unfold R_inproc; iDestruct "HR" as "[Hclvl HQ]".
        iApply wp_block_nil.
        iApply (Kdel_int_elim cf_p cf);     [exact Logic.I | iFrame "Hcf_l"].
        iApply Kseq_elim_normal. iApply wp_block_nil.
        iApply (Kdel_int_elim clvl_p _);    [exact Logic.I | iFrame "Hclvl"].
        iApply (Kdel_bool_elim ku_p false); [exact Logic.I | iFrame "Hku_l"].
        iApply Kmeth_void_direct. iIntros (rp) "Hrp".
        unfold PostQ; iApply ("HQ" $! rp idt7
                  with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hnp Hirr Hprot_r Hqry Hscr Hkst Hcore7 Hcf_f Hridx_f Hnres_f Hnred_f Hninp_f Hh_r7 Hkd_r7] Hrp").
        * exact Ho7.
        * unfold inc_activeR, inc_rawR, incCtrlR, incProtR, kernel_rawR, heurR; iFrame; iPureIntro; exact Hact7.
  Qed.

End SolveStmtCombinators.

(* ========================================================================== *)
(** ** 3. Total-Correctness Proof of `IncrementalKernel::analyze_with_shrink` *)
(* ========================================================================== *)

Section AnalyzeWithShrinkProof.
  Context `{Σ : cpp_logic} {σ : genv}.

  #[local] Abbreviation _field := (@o_field σ).

  (** `x_nm = this->k->arr_nm[idx_nm];` (assigning `k->arr[idx]` to existing local `int`): *)
  Local Lemma isp_wp_stmt_set_local_k_arr (ρ : region)
      (x_nm : ident) (arr_nm : PrimString.string) (idx_nm : ident)
      (ss : list Stmt) (K : Kpred)
      (this kp arr_p px pidx : ptr) (qfk qs qks qf qa qi : Qp)
      (xs : list Z) (old_x idx z : Z) :
    _this ρ = this ->
    _local ρ x_nm = px ->
    _local ρ idx_nm = pidx ->
    0 <= idx ->
    xs !! Z.to_nat idx = Some z ->
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
    this |-> structR inc_cls qs$m **
    kp |-> structR kernel_cls qks$m **
    kp ,, _field (Field kernel_cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
    int_arrR qa arr_p xs **
    px   |-> primR Tint 1$m (Vint old_x) **
    pidx |-> primR Tint qi$m (Vint idx) **
    (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) -*
     this |-> structR inc_cls qs$m -*
     kp |-> structR kernel_cls qks$m -*
     kp ,, _field (Field kernel_cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) -*
     int_arrR qa arr_p xs -*
     px   |-> primR Tint 1$m (Vint z) -*
     pidx |-> primR Tint qi$m (Vint idx) -*
     wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Eassign (Evar x_nm Tint)
            (Ecast Cl2r (Esubscript
              (Ecast Cl2r (Emember true k_expr (field_name.Id arr_nm) false (Tptr Tint)))
              (Ecast Cl2r (Evar idx_nm Tint)) Tint)) Tint) :: ss) K.
  Proof.
    intros Hth Hlx Hli Hge Hlk.
    unfold int_arrR.
    iIntros "(Hk & Hst & Hkst & Hfp & Harr & Hx & Hidx & Hnext)".
    iApply (wp_block_assign_local_int_r inc_tu ρ x_nm _ ss K px old_x z
              (this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty qfk$m (Vptr kp) **
               this |-> structR inc_cls qs$m **
               kp |-> structR kernel_cls qks$m **
               kp ,, _field (Field kernel_cls (field_name.Id arr_nm)) |-> primR (Tptr Tint) qf$m (Vptr arr_p) **
               arr_p |-> arrayR Tint (fun v => primR Tint qa$m (Vint v)) xs **
               pidx |-> primR Tint qi$m (Vint idx))
              with "[$Hx $Hk $Hst $Hkst $Hfp $Harr $Hidx Hnext]");
      [exact cadical_inc_tu_cpp17 | exact Hlx | |
       iIntros "Hx (Hk & Hst & Hkst & Hfp & Harr & Hidx)";
       iApply ("Hnext" with "Hk Hst Hkst Hfp Harr Hx Hidx")].
    intros Kr. iIntros "[(Hx & Hk & Hst & Hkst & Hfp & Harr & Hidx) HKr]".
    iApply (wp_op_k_arr_local_int_ft inc_tu ρ arr_nm idx_nm this kp arr_p pidx
              qfk qs qks qf qa qi xs idx z emp Kr Hth Hli Hge Hlk
              with "[$Hk $Hst $Hkst $Hfp $Harr $Hidx Hx HKr]").
    iIntros (ft Hft) "(Hk & Hst & Hkst & Hfp & Harr & Hidx & _)".
    iApply ("HKr" with "[%] [$Hx $Hk $Hst $Hkst $Hfp $Harr $Hidx]"); exact Hft.
  Qed.

  (** `x_nm = -y_nm;` (negating local `int` into local `int`): *)
  Local Lemma isp_wp_stmt_set_local_neg_var (ρ : region)
      (x_nm y_nm : ident) (ss : list Stmt) (K : Kpred)
      (px py : ptr) (qy : Qp) (old_x zy : Z) :
    _local ρ x_nm = px ->
    _local ρ y_nm = py ->
    int_bound zy ->
    int_bound (-zy) ->
    px |-> primR Tint 1$m (Vint old_x) **
    py |-> primR Tint qy$m (Vint zy) **
    (px |-> primR Tint 1$m (Vint (-zy)) -*
     py |-> primR Tint qy$m (Vint zy) -*
     wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Eassign (Evar x_nm Tint)
            (Eunop Uminus (Ecast Cl2r (Evar y_nm Tint)) Tint) Tint) :: ss) K.
  Proof.
    intros Hlx Hly Hzy Hnzy. iIntros "(Hx & Hy & Hnext)".
    iApply (wp_block_assign_local_int_r inc_tu ρ x_nm _ ss K px old_x (-zy)
              (py |-> primR Tint qy$m (Vint zy))
              with "[$Hx $Hy Hnext]");
      [exact cadical_inc_tu_cpp17 | exact Hlx | |
       iIntros "Hx Hy"; iApply ("Hnext" with "Hx Hy")].
    intros Kr.
    apply (wp_op_neg_int_ft inc_tu ρ _ zy); [reflexivity | exact Hzy | exact Hnzy |].
    intros Ke. iIntros "[(Hx & Hy) HKe]".
    iApply (wp_op_local_int_only inc_tu ρ y_nm py qy zy _ Hly with "[$Hy Hx HKe]").
    iIntros (ft Hft) "Hy".
    iApply ("HKe" with "[%] [$Hx $Hy]"); exact Hft.
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** *** 3.1 AST Statement Projections of `m_inc_analyze_shrink`             *)
  (* ------------------------------------------------------------------------ *)

  Local Fixpoint inc_analyze_nth_stmt (n : nat) (ss : list Stmt) : Stmt :=
    match n, ss with
    | 0%nat, s :: _ => s
    | S n', _ :: ss' => inc_analyze_nth_stmt n' ss'
    | _, [] => Sskip
    end.

  Local Definition inc_analyze_body_stmts : list Stmt :=
    Eval cbv [m_inc_analyze_shrink m_body] in
    match m_inc_analyze_shrink.(m_body) with
    | Some (UserDefined (Sseq ss)) => ss
    | _ => []
    end.

  Local Definition inc_analyze_s_max_lvl : Stmt :=
    Eval cbv [inc_analyze_body_stmts inc_analyze_nth_stmt] in
    inc_analyze_nth_stmt 4 inc_analyze_body_stmts.

  Local Definition inc_analyze_s_uip : Stmt :=
    Eval cbv [inc_analyze_body_stmts inc_analyze_nth_stmt] in
    inc_analyze_nth_stmt 18 inc_analyze_body_stmts.

  Local Definition inc_analyze_uip_cl_ss : list Stmt :=
    Eval cbv [inc_analyze_s_uip] in
    match inc_analyze_s_uip with
    | Swhile _ _ (Sseq (_ :: Sif _ _ _ (Sseq cl_ss) _ :: _)) => cl_ss
    | _ => []
    end.

  Local Definition inc_analyze_uip_dec_ss : list Stmt :=
    Eval cbv [inc_analyze_s_uip] in
    match inc_analyze_s_uip with
    | Swhile _ _ (Sseq (_ :: Sif _ _ _ _ (Sseq dec_ss) :: _)) => dec_ss
    | _ => []
    end.

  Local Definition inc_analyze_s_uip_trail : Stmt :=
    Eval cbv [inc_analyze_s_uip inc_analyze_nth_stmt] in
    match inc_analyze_s_uip with
    | Swhile _ _ (Sseq uip_ss) => inc_analyze_nth_stmt 5 uip_ss
    | _ => Sskip
    end.

  Local Definition inc_analyze_s_minimize : Stmt :=
    Eval cbv [inc_analyze_body_stmts inc_analyze_nth_stmt] in
    inc_analyze_nth_stmt 21 inc_analyze_body_stmts.

  Local Definition inc_analyze_s_clear : Stmt :=
    Eval cbv [inc_analyze_body_stmts inc_analyze_nth_stmt] in
    inc_analyze_nth_stmt 24 inc_analyze_body_stmts.

  Local Definition inc_analyze_s_bt_lvl : Stmt :=
    Eval cbv [inc_analyze_body_stmts inc_analyze_nth_stmt] in
    inc_analyze_nth_stmt 27 inc_analyze_body_stmts.

  Local Definition inc_analyze_s_stamp_rst : Stmt :=
    Eval cbv [inc_analyze_body_stmts inc_analyze_nth_stmt] in
    inc_analyze_nth_stmt 30 inc_analyze_body_stmts.

  Local Definition inc_analyze_s_glue : Stmt :=
    Eval cbv [inc_analyze_body_stmts inc_analyze_nth_stmt] in
    inc_analyze_nth_stmt 35 inc_analyze_body_stmts.

  Local Definition inc_analyze_s_finish : Stmt :=
    Eval cbv [inc_analyze_body_stmts inc_analyze_nth_stmt] in
    inc_analyze_nth_stmt 38 inc_analyze_body_stmts.

  (* ------------------------------------------------------------------------ *)
  (** *** 3.2 Sub-Block 1: `while (k0 < clen0)` Computing `max_lvl`           *)
  (* ------------------------------------------------------------------------ *)

  Local Lemma isp_wp_analyze_max_lvl (ρ : region) (ss : list Stmt) (K : Kpred)
      (this kp coff0_p clen0_p ml_p k0_p : ptr)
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
    denoteModule inc_tu **
    coff0_p |-> primR Tint 1$m (Vint coff0) **
    clen0_p |-> primR Tint 1$m (Vint clen0) **
    ml_p    |-> primR Tint 1$m (Vint 0) **
    k0_p    |-> primR Tint 1$m (Vint 0) **
    this    |-> structR inc_cls 1$m **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
    kp      |-> structR kernel_cls 1$m **
    coreR kp 1 kd0.(kd_core) **
    dbR   kp 1 kd0.(kd_db) **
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
       this    |-> structR inc_cls 1$m -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
       kp      |-> structR kernel_cls 1$m -*
       coreR kp 1 kd0.(kd_core) -*
       dbR   kp 1 kd0.(kd_db) -*
       wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ (inc_analyze_s_max_lvl :: ss) K.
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
    pose proof (cwf_lvl_bnd  _ _ Hcwf0) as Hlvl_b; fold N in Hlvl_b.
    pose proof (cwf_len_vlevel _ _ Hcwf0) as Hlen_vl; fold N in Hlen_vl.
    pose proof (dbwf_lcnt_bnd _ _ _ Hdb0) as Hnl_b.
    pose proof (dbwf_lcap_bnd _ _ _ Hdb0) as Hlc_b.
    pose proof (dbwf_len_lits _ _ _ Hdb0) as Hlen_lits.
    destruct (dbwf_active _ _ _ Hdb0 confl_cid Hcid Hg0)
      as [Hoff0_b [Hclen0_b [Hend0 Hcl_v0]]]; fold coff0 clen0 in Hoff0_b, Hclen0_b, Hend0.
    iIntros "(#Hmod & Hcoff0 & Hclen0 & Hml & Hk0 & Hst & Hk & Hkst & Hcore & Hdb & Hnext)".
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
         denoteModule inc_tu **
         coff0_p |-> primR Tint 1$m (Vint coff0) **
         clen0_p |-> primR Tint 1$m (Vint clen0) **
         ml_p    |-> primR Tint 1$m (Vint max_lvl) **
         k0_p    |-> primR Tint 1$m (Vint k0) **
         this    |-> structR inc_cls 1$m **
         this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
         kp      |-> structR kernel_cls 1$m **
         coreR kp 1 c0 **
         dbR   kp 1 db0 **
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
            this    |-> structR inc_cls 1$m -*
            this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
            kp      |-> structR kernel_cls 1$m -*
            coreR kp 1 c0 -*
            dbR   kp 1 db0 -*
            wp_block inc_tu ρ ss K))%I).
    unfold inc_analyze_s_max_lvl.
    iApply (wp_block_while_fuel inc_tu _ _ _ _ _ I_ml (Z.to_nat clen0)
              with "[Hcoff0 Hclen0 Hml Hk0 Hst Hk Hkst Hcore Hdb Hnext]").
    - unfold I_ml.
      iDestruct 1 as (k0 max_lvl [Hk_eq [Hk_b [Hml_b [Hub Hwit]]]])
        "(_ & Hcoff0 & Hclen0 & Hml & Hk0 & Hst & Hk & Hkst & Hcore & Hdb & Hnext)".
      replace k0 with clen0 in * by lia.
      iStep (wp_cmp_locals inc_tu _ Blt "k0"%pstring "clen0"%pstring k0_p clen0_p 1 1 clen0 clen0 false)
        with "Hk0 Hclen0";
        [solve_local_inc | solve_local_inc |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia | solve_cmp |].
      iIntros (ft0 Hft0) "[Hk0 Hclen0]". iSplitR; [done|].
      iApply ("Hnext" $! max_lvl with "[%] Hcoff0 Hclen0 Hml Hk0 Hst Hk Hkst Hcore Hdb").
      exact (conj Hml_b (conj Hub Hwit)).
    - intros rem'. unfold I_ml.
      iDestruct 1 as (k0 max_lvl [Hk_eq [Hk_b [Hml_b [Hub Hwit]]]])
        "(#Hmod' & Hcoff0 & Hclen0 & Hml & Hk0 & Hst & Hk & Hkst & Hcore & Hdb & Hnext)".
      assert (Hk_lt : 0 <= k0 < clen0) by lia.
      iStep (wp_cmp_locals inc_tu _ Blt "k0"%pstring "clen0"%pstring k0_p clen0_p 1 1 k0 clen0 true)
        with "Hk0 Hclen0";
        [solve_local_inc | solve_local_inc |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia | solve_cmp |].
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
      pose proof (CdclModel.valid_lit_n_var _ _ Hv_l0) as Hv0_b;
        change (SatModel.lit_var l0) with v0 in Hv0_b.
      destruct (cwf_assigned_vlevel_le _ c0 l0 Hcwf0 Hv_l0 ltac:(lia)) as [_ Hlv0_b].
      change (SatModel.lit_var l0) with v0 in Hlv0_b.
      set (lv0 := z_nth c0.(l_vlevel) v0 0).
      assert (Hlk_lv0 : c0.(l_vlevel) !! Z.to_nat v0 = Some lv0) by (apply lookup_lt_z_nth; lia).
      assert (Hlv0_eq : lv0 = vlevel_of_core c0 v0)
        by (unfold vlevel_of_core; fold N lv0; replace ((1 <=? v0) && (v0 <=? N)) with true by lia; reflexivity).
      assert (Hl0_abs : -2147483647 <= l0 <= 2147483647)
        by (unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia).
      unfold coreR, dbR.
      iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
      iDestruct "Hdb" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
      iStep (wp_decl_int_op_vars inc_tu _ "p0"%pstring "coff0"%pstring "k0"%pstring Badd _ _
                coff0_p k0_p 1 1 coff0 k0 p0) with "Hcoff0 Hk0";
        [discriminate | discriminate | solve_local_inc | solve_local_inc |
         unfold int_bound, MAX_ARENA_CAP in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold p0, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
      iIntros (p0_p) "Hcoff0 Hk0 Hp0".
      iStep (wp_decl_k_arr_var _ "l0"%pstring "db_lits"%pstring "p0"%pstring)
        with "Hk Hst Hkst Hplits Hllits Hp0";
        [discriminate | solve_local_inc | solve_local_inc | unfold p0; lia | exact Hlk_l0 |].
      iIntros (l0_p) "Hk Hst Hkst Hplits Hllits Hp0 Hl0".
      iStep (wp_decl_k_abs_lit _ "v0"%pstring "l0"%pstring)
        with "Hmod' Hk Hst Hkst Hl0";
        [discriminate | solve_local_inc | solve_local_inc | exact Hl0_abs |].
      iIntros (v0_p) "Hk Hst Hkst Hl0 Hv0".
      iStep (wp_decl_k_arr_var _ "lv0"%pstring "var_level"%pstring "v0"%pstring)
        with "Hk Hst Hkst Hpl Hvlevel Hv0";
        [discriminate | solve_local_inc | solve_local_inc | lia | exact Hlk_lv0 |].
      iIntros (lv0_p) "Hk Hst Hkst Hpl Hvlevel Hv0 Hlv0".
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
          + destruct Hwit as [H0 | [j0 [Hj0_b Hj0_eq]]];
              [left; exact H0 | right; exists j0; split; [lia | exact Hj0_eq]]. }
      iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (lv0 > max_lvl))
                (lv0_p |-> primR Tint 1$m (Vint lv0) **
                 ml_p  |-> primR Tint 1$m (Vint max_lvl)))
        with "Hlv0 Hml";
        [intros ?; apply wp_cmp_locals;
           [solve_local_inc | solve_local_inc |
            unfold int_bound, MAX_KERNEL_VARS in *; lia |
            unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity] |].
      iSplit; iIntros (Hgt_b) "[Hlv0 Hml]".
      * apply bool_decide_eq_true_1 in Hgt_b.
        assert (Hml'_eq : ml' = lv0) by (unfold ml'; replace (max_lvl <? lv0) with true by lia; reflexivity).
        iStep (wp_stmt_set_local_var inc_tu _ "max_lvl"%pstring "lv0"%pstring [] _
                  ml_p lv0_p 1 max_lvl lv0) with "Hml Hlv0";
          [exact cadical_inc_tu_cpp17 | solve_local_inc | solve_local_inc |].
        iIntros "Hml Hlv0". iEval (rewrite -Hml'_eq) in "Hml".
        iApply wp_block_nil. iApply Kseq_elim_normal.
        iStep (wp_stmt_op_local_const inc_tu _ "k0"%pstring Badd [] _ k0_p k0 1 (k0 + 1)) with "Hk0";
          [exact cadical_inc_tu_cpp17 | solve_local_inc |
           unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
           unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
        iIntros "Hk0". iApply wp_block_nil.
        iApply (Kdel_int_elim lv0_p lv0); [done|]. iFrame "Hlv0".
        iApply (Kdel_int_elim v0_p v0);   [done|]. iFrame "Hv0".
        iApply (Kdel_int_elim l0_p l0);   [done|]. iFrame "Hl0".
        iApply (Kdel_int_elim p0_p p0);   [done|]. iFrame "Hp0".
        iApply Kloop_elim_normal. iNext.
        unfold I_ml, coreR, dbR. iExists (k0 + 1), ml'. iFrame "Hmod'"; iFrame.
        iPureIntro; exact (conj ltac:(lia) (conj ltac:(lia) Hml'_props)).
      * apply bool_decide_eq_false_1 in Hgt_b.
        assert (Hml'_eq : ml' = max_lvl) by (unfold ml'; replace (max_lvl <? lv0) with false by lia; reflexivity).
        iEval (rewrite -Hml'_eq) in "Hml".
        iStep (wp_stmt_op_local_const inc_tu _ "k0"%pstring Badd [] _ k0_p k0 1 (k0 + 1)) with "Hk0";
          [exact cadical_inc_tu_cpp17 | solve_local_inc |
           unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
           unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
        iIntros "Hk0". iApply wp_block_nil.
        iApply (Kdel_int_elim lv0_p lv0); [done|]. iFrame "Hlv0".
        iApply (Kdel_int_elim v0_p v0);   [done|]. iFrame "Hv0".
        iApply (Kdel_int_elim l0_p l0);   [done|]. iFrame "Hl0".
        iApply (Kdel_int_elim p0_p p0);   [done|]. iFrame "Hp0".
        iApply Kloop_elim_normal. iNext.
        unfold I_ml, coreR, dbR. iExists (k0 + 1), ml'. iFrame "Hmod'"; iFrame.
        iPureIntro; exact (conj ltac:(lia) (conj ltac:(lia) Hml'_props)).
    - unfold I_ml. iExists 0, 0. iFrame "Hmod"; iFrame. iPureIntro.
      exact (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia) (conj (fun j Hj => ltac:(lia)) (or_introl eq_refl))))).
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** *** 3.3 Sub-Blocks 2a-2d: 1-UIP Resolution Loop (`inc_analyze_s_uip`)   *)
  (* ------------------------------------------------------------------------ *)

  (** Sub-block 2a: `cur_cid >= 0` clause-scan block inside `while (!done_uip)`: *)
  Local Lemma isp_wp_analyze_uip_cl_scan (ρ : region) (K_cl : Kpred)
      (this kp one_p ll_p al_p ccid_p skv_p clvl_p vseen_p vact_p learnt_p : ptr)
      (F_orig : SatModel.cnf) (kd1 : KernelData)
      (vs0 lb0 vact0 : list Z) (tick0 ll0 al0 t_idx cur_cid skip_v : Z) :
    _this ρ = this ->
    _local ρ "one"%pstring = one_p ->
    _local ρ "learnt_len"%pstring = ll_p ->
    _local ρ "at_level"%pstring = al_p ->
    _local ρ "cur_cid"%pstring = ccid_p ->
    _local ρ "skip_v"%pstring = skv_p ->
    _local ρ "cur_lvl"%pstring = clvl_p ->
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
    denoteModule inc_tu **
    one_p  |-> primR Tint 1$m (Vint 1) **
    ll_p   |-> primR Tint 1$m (Vint ll0) **
    al_p   |-> primR Tint 1$m (Vint al0) **
    ccid_p |-> primR Tint 1$m (Vint cur_cid) **
    skv_p  |-> primR Tint 1$m (Vint skip_v) **
    clvl_p |-> primR Tint 1$m (Vint c1.(kc_level)) **
    this   |-> structR inc_cls 1$m **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
    kp     |-> structR kernel_cls 1$m **
    coreR kp 1 c1 **
    dbR   kp 1 db1 **
    kp ,, _field (Field kernel_cls (field_name.Id "bump_tick"%pstring))    |-> primR Tint 1$m (Vint tick0) **
    kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring))     |-> primR (Tptr Tint) 1$m (Vptr vseen_p) **
    kp ,, _field (Field kernel_cls (field_name.Id "var_activity"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr vact_p) **
    kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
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
       clvl_p |-> primR Tint 1$m (Vint c1.(kc_level)) -*
       this   |-> structR inc_cls 1$m -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
       kp     |-> structR kernel_cls 1$m -*
       coreR kp 1 c1 -*
       dbR   kp 1 db1 -*
       kp ,, _field (Field kernel_cls (field_name.Id "bump_tick"%pstring))    |-> primR Tint 1$m (Vint tick1) -*
       kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring))     |-> primR (Tptr Tint) 1$m (Vptr vseen_p) -*
       kp ,, _field (Field kernel_cls (field_name.Id "var_activity"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr vact_p) -*
       kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
       int_arrR 1 vseen_p  vs1 -*
       int_arrR 1 vact_p   vact1 -*
       int_arrR 1 learnt_p lb1 -*
       K_cl Normal)
    |-- wp_block inc_tu ρ inc_analyze_uip_cl_ss K_cl.
  Proof.
    intros Hth Hlone Hlll Hlal Hlcc Hlsk Hlclvl Hinv Hnu c1 db1 N Hlvl_pos Hcid_ge0 Hib_sk
           Htick0 Hlvact0 Hibvact0 Huci0 Hpre.
    pose proof (kinv_core F_orig kd1 Hinv) as Hcwf; fold c1 db1 in Hcwf.
    pose proof (kinv_db   F_orig kd1 Hinv) as Hdbwf; fold c1 db1 N in Hdbwf.
    pose proof (cwf_vars_bnd _ _ Hcwf) as HN_b; fold N in HN_b.
    pose proof (cwf_lvl_bnd  _ _ Hcwf) as Hlvl_b; fold N in Hlvl_b.
    pose proof (cwf_len_vlevel _ _ Hcwf) as Hlen_vl; fold N in Hlen_vl.
    pose proof (dbwf_len_off  _ _ _ Hdbwf) as Hlen_off.
    pose proof (dbwf_len_len  _ _ _ Hdbwf) as Hlen_len.
    pose proof (dbwf_len_lits _ _ _ Hdbwf) as Hlen_lits.
    pose proof (dbwf_lcnt_bnd _ _ _ Hdbwf) as Hnl_b.
    pose proof (dbwf_lcap_bnd _ _ _ Hdbwf) as Hlc_b.
    destruct Hpre as [skip_lit [Hsk_pre Hcid_pre]]; fold c1 db1 N in Hsk_pre, Hcid_pre.
    replace (0 <=? cur_cid) with true in Hcid_pre by lia.
    destruct Hcid_pre as [Hcid_rng [Hg0 Hcl_props]].
    destruct (dbwf_active _ _ _ Hdbwf cur_cid Hcid_rng Hg0)
      as [Hoff_b [Hlen_b [Hend_b Hcl_v]]].
    set (off := z_nth db1.(l_cl_off) cur_cid 0) in *.
    set (len := z_nth db1.(l_cl_len) cur_cid 0) in *.
    pose proof (dbwf_cnt_bnd _ _ _ Hdbwf) as Hdb_cnt.
    assert (Hlk_off : db1.(l_cl_off) !! Z.to_nat cur_cid = Some off)
      by (unfold off; apply lookup_lt_z_nth; lia).
    assert (Hlk_len : db1.(l_cl_len) !! Z.to_nat cur_cid = Some len)
      by (unfold len; apply lookup_lt_z_nth; lia).
    unfold inc_analyze_uip_cl_ss.
    iIntros "(#Hmod & Hone & Hll & Hal & Hccid & Hskv & Hclvl & Hst & Hk & Hkst & Hcore & Hdb & Hbump & Hps & Hpa & Hplr & Hlvs & Hla & Hllb & HK)".
    unfold dbR.
    iDestruct "Hdb" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
    iStep (wp_decl_k_arr_var _ "off"%pstring "cl_off"%pstring "cur_cid"%pstring)
      with "Hk Hst Hkst Hpoff Hloff Hccid";
      [discriminate | solve_local_inc | solve_local_inc | lia | exact Hlk_off |].
    iIntros (off_p) "Hk Hst Hkst Hpoff Hloff Hccid Hoff".
    iStep (wp_decl_k_arr_var _ "len"%pstring "cl_len"%pstring "cur_cid"%pstring)
      with "Hk Hst Hkst Hplen Hllen Hccid";
      [discriminate | solve_local_inc | solve_local_inc | lia | exact Hlk_len |].
    iIntros (len_p) "Hk Hst Hkst Hplen Hllen Hccid Hlen".
    iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]. iIntros (j_p) "Hj".
    set (I_j := fun (rem : nat) =>
      (Exists (j : Z) (vs_c lb_c vact_c : list Z) (tick_c ll_c al_c : Z),
         [| j = len - Z.of_nat rem /\
            0 <= j <= len /\
            0 <= tick_c <= 1000000001 /\
            Z.of_nat (length vact_c) = N + 1 /\
            List.Forall (fun a => 0 <= a <= 1000000001) vact_c /\
            al0 <= al_c /\
            UipCoreInv N c1 vs_c lb_c ll_c al_c t_idx /\
            (forall l : Z, In l (active_seen_neg_lits c1 vs0 ++ z_slice lb0 1 (ll0 - 1)) ->
               In l (active_seen_neg_lits c1 vs_c ++ z_slice lb_c 1 (ll_c - 1))) /\
            (forall i : Z, 0 <= i < j ->
               let q := z_nth db1.(l_db_lits) (off + i) 0 in
               skip_lit = Some q \/
               (CdclModel.valid_lit_n N q /\ assign_of_core c1 q = -1 /\
                vlevel_of_core c1 (SatModel.lit_var q) = 0) \/
               In q (active_seen_neg_lits c1 vs_c ++ z_slice lb_c 1 (ll_c - 1))) |] **
         denoteModule inc_tu **
         j_p    |-> primR Tint 1$m (Vint j) **
         len_p  |-> primR Tint 1$m (Vint len) **
         off_p  |-> primR Tint 1$m (Vint off) **
         one_p  |-> primR Tint 1$m (Vint 1) **
         ll_p   |-> primR Tint 1$m (Vint ll_c) **
         al_p   |-> primR Tint 1$m (Vint al_c) **
         ccid_p |-> primR Tint 1$m (Vint cur_cid) **
         skv_p  |-> primR Tint 1$m (Vint skip_v) **
         clvl_p |-> primR Tint 1$m (Vint c1.(kc_level)) **
         this   |-> structR inc_cls 1$m **
         this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
         kp     |-> structR kernel_cls 1$m **
         coreR kp 1 c1 **
         dbR   kp 1 db1 **
         kp ,, _field (Field kernel_cls (field_name.Id "bump_tick"%pstring))    |-> primR Tint 1$m (Vint tick_c) **
         kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring))     |-> primR (Tptr Tint) 1$m (Vptr vseen_p) **
         kp ,, _field (Field kernel_cls (field_name.Id "var_activity"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr vact_p) **
         kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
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
            clvl_p |-> primR Tint 1$m (Vint c1.(kc_level)) -*
            this   |-> structR inc_cls 1$m -*
            this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
            kp     |-> structR kernel_cls 1$m -*
            coreR kp 1 c1 -*
            dbR   kp 1 db1 -*
            kp ,, _field (Field kernel_cls (field_name.Id "bump_tick"%pstring))    |-> primR Tint 1$m (Vint tick1) -*
            kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring))     |-> primR (Tptr Tint) 1$m (Vptr vseen_p) -*
            kp ,, _field (Field kernel_cls (field_name.Id "var_activity"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr vact_p) -*
            kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
            int_arrR 1 vseen_p  vs1 -*
            int_arrR 1 vact_p   vact1 -*
            int_arrR 1 learnt_p lb1 -*
            K_cl Normal))%I).
    iApply (wp_block_while_fuel inc_tu _ _ _ _ _ I_j (Z.to_nat len)
              with "[Hj Hlen Hoff Hone Hll Hal Hccid Hskv Hclvl Hst Hk Hkst Hcore Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits Hbump Hps Hpa Hplr Hlvs Hla Hllb HK]").
    - unfold I_j.
      iDestruct 1 as (j vs_c lb_c vact_c tick_c ll_c al_c
        [Hj_eq [Hj_b [Htick_c [Hlva_c [Hibva_c [Hal_le [Huci_c [Hmono_c Hcov_c]]]]]]]])
        "(_ & Hj & Hlen & Hoff & Hone & Hll & Hal & Hccid & Hskv & Hclvl & Hst & Hk & Hkst & Hcore & Hdb & Hbump & Hps & Hpa & Hplr & Hlvs & Hla & Hllb & HK)".
      replace j with len in * by lia.
      iStep (wp_cmp_locals inc_tu _ Blt "j"%pstring "len"%pstring j_p len_p 1 1 len len false)
        with "Hj Hlen";
        [solve_local_inc | solve_local_inc |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia | solve_cmp |].
      iIntros (ft0 Hft0) "[Hj Hlen]". iSplitR; [done|].
      iApply wp_block_nil.
      iApply (Kdel_int_elim j_p len);   [done|]. iFrame "Hj".
      iApply (Kdel_int_elim len_p len); [done|]. iFrame "Hlen".
      iApply (Kdel_int_elim off_p off); [done|]. iFrame "Hoff".
      assert (Hsk_fin :
        match skip_lit with
        | None =>
            exists j0 : Z,
              0 <= j0 < z_nth db1.(l_cl_len) cur_cid 0 /\
              vlevel_of_core c1 (SatModel.lit_var
                (z_nth db1.(l_db_lits) (z_nth db1.(l_cl_off) cur_cid 0 + j0) 0)) = c1.(kc_level)
        | Some plit =>
            plit <> 0 /\ 1 <= al0 /\
            SatModel.entails (F_irred_of kd1)
              ((-plit) :: active_seen_neg_lits c1 vs0 ++ z_slice lb0 1 (ll0 - 1))
        end).
      { destruct skip_lit as [plit |];
          [destruct Hsk_pre as [H1 [_ [H2 H3]]]; exact (conj H1 (conj H2 H3)) |
           destruct Hsk_pre as [_ [_ Hwit]]; exact Hwit]. }
      destruct (uip_scan_clause_finish F_orig kd1 vs0 lb0 vs_c lb_c ll0 al0 ll_c al_c t_idx cur_cid skip_lit
                  Hinv Hnu Hlvl_pos Hcid_rng Hg0 Huci_c Hal_le Hmono_c Hsk_fin Hcov_c)
        as [Hal1 Hent1]; fold c1 in Hent1.
      iApply ("HK" $! vs_c lb_c vact_c tick_c ll_c al_c
                with "[%] Hone Hll Hal Hccid Hskv Hclvl Hst Hk Hkst Hcore Hdb Hbump Hps Hpa Hplr Hlvs Hla Hllb").
      exact (conj Htick_c (conj Hlva_c (conj Hibva_c (conj Hal1 (conj Huci_c Hent1))))).
    - intros rem'. unfold I_j.
      iDestruct 1 as (j vs_c lb_c vact_c tick_c ll_c al_c
        [Hj_eq [Hj_b [Htick_c [Hlva_c [Hibva_c [Hal_le [Huci_c [Hmono_c Hcov_c]]]]]]]])
        "(#Hmod' & Hj & Hlen & Hoff & Hone & Hll & Hal & Hccid & Hskv & Hclvl & Hst & Hk & Hkst & Hcore & Hdb & Hbump & Hps & Hpa & Hplr & Hlvs & Hla & Hllb & HK)".
      assert (Hj_lt : 0 <= j < len) by lia.
      iStep (wp_cmp_locals inc_tu _ Blt "j"%pstring "len"%pstring j_p len_p 1 1 j len true)
        with "Hj Hlen";
        [solve_local_inc | solve_local_inc |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia | solve_cmp |].
      iIntros (ft1 Hft1) "[Hj Hlen]". iExists true. iSplitR; [done|].
      set (jp   := off + j).
      set (qlit := z_nth db1.(l_db_lits) jp 0).
      assert (Hlk_q : db1.(l_db_lits) !! Z.to_nat jp = Some qlit)
        by (unfold qlit, jp; apply lookup_lt_z_nth; lia).
      assert (Hin_q : In qlit (clause_of_db db1 cur_cid))
        by (exact (lookup_in_z_slice db1.(l_db_lits) off len j qlit Hoff_b Hj_lt Hlk_q)).
      pose proof Hcl_v as Hcl_vf; rewrite List.Forall_forall in Hcl_vf.
      destruct (Hcl_vf qlit Hin_q) as [Hv_q Hel_q]; fold N c1 in Hv_q, Hel_q.
      destruct (Hcl_props qlit Hin_q) as [Hq_eq_sk Hq_ne_sk].
      set (qv := Z.abs qlit).
      pose proof (CdclModel.valid_lit_n_var _ _ Hv_q) as Hqv_b;
        change (SatModel.lit_var qlit) with qv in Hqv_b.
      assert (Hq_abs : -2147483647 <= qlit <= 2147483647)
        by (unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia).
      pose proof (uci_len_vs _ _ _ _ _ _ _ Huci_c) as Hlvs_c.
      pose proof (uci_ib_vs  _ _ _ _ _ _ _ Huci_c) as Hibvs_c.
      pose proof (uci_len_lb _ _ _ _ _ _ _ Huci_c) as Hllb_c.
      pose proof (uci_llen_b _ _ _ _ _ _ _ Huci_c) as Hll_b_c.
      pose proof (uci_at_bounds N c1 vs_c lb_c ll_c al_c t_idx eq_refl (proj1 HN_b) Huci_c) as Hal_b_c.
      unfold coreR, dbR.
      iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
      iDestruct "Hdb" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
      iStep (wp_decl_int_op_vars inc_tu _ "jp"%pstring "off"%pstring "j"%pstring Badd _ _
                off_p j_p 1 1 off j jp) with "Hoff Hj";
        [discriminate | discriminate | solve_local_inc | solve_local_inc |
         unfold int_bound, MAX_ARENA_CAP in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold jp, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
      iIntros (jp_p) "Hoff Hj Hjp".
      iStep (wp_decl_k_arr_var _ "qlit"%pstring "db_lits"%pstring "jp"%pstring)
        with "Hk Hst Hkst Hplits Hllits Hjp";
        [discriminate | solve_local_inc | solve_local_inc | unfold jp; lia | exact Hlk_q |].
      iIntros (qlit_p) "Hk Hst Hkst Hplits Hllits Hjp Hqlit".
      iStep (wp_decl_k_abs_lit _ "qv"%pstring "qlit"%pstring)
        with "Hmod' Hk Hst Hkst Hqlit";
        [discriminate | solve_local_inc | solve_local_inc | exact Hq_abs |].
      iIntros (qv_p) "Hk Hst Hkst Hqlit Hqv".
      match goal with |- _ (wp_block inc_tu ?ρ_s (_ :: ?ss_s) ?K_s) =>
        assert (Hstep_j : forall (vs_n lb_n vact_n : list Z) (tick_n ll_n al_n : Z),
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
          denoteModule inc_tu **
          qv_p   |-> primR Tint 1$m (Vint qv) **
          qlit_p |-> primR Tint 1$m (Vint qlit) **
          jp_p   |-> primR Tint 1$m (Vint jp) **
          j_p    |-> primR Tint 1$m (Vint j) **
          len_p  |-> primR Tint 1$m (Vint len) **
          off_p  |-> primR Tint 1$m (Vint off) **
          one_p  |-> primR Tint 1$m (Vint 1) **
          ll_p   |-> primR Tint 1$m (Vint ll_n) **
          al_p   |-> primR Tint 1$m (Vint al_n) **
          ccid_p |-> primR Tint 1$m (Vint cur_cid) **
          skv_p  |-> primR Tint 1$m (Vint skip_v) **
          clvl_p |-> primR Tint 1$m (Vint c1.(kc_level)) **
          this   |-> structR inc_cls 1$m **
          this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
          kp     |-> structR kernel_cls 1$m **
          coreR kp 1 c1 **
          dbR   kp 1 db1 **
          kp ,, _field (Field kernel_cls (field_name.Id "bump_tick"%pstring))    |-> primR Tint 1$m (Vint tick_n) **
          kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring))     |-> primR (Tptr Tint) 1$m (Vptr vseen_p) **
          kp ,, _field (Field kernel_cls (field_name.Id "var_activity"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr vact_p) **
          kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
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
             clvl_p |-> primR Tint 1$m (Vint c1.(kc_level)) -*
             this   |-> structR inc_cls 1$m -*
             this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
             kp     |-> structR kernel_cls 1$m -*
             coreR kp 1 c1 -*
             dbR   kp 1 db1 -*
             kp ,, _field (Field kernel_cls (field_name.Id "bump_tick"%pstring))    |-> primR Tint 1$m (Vint tick1) -*
             kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring))     |-> primR (Tptr Tint) 1$m (Vptr vseen_p) -*
             kp ,, _field (Field kernel_cls (field_name.Id "var_activity"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr vact_p) -*
             kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
             int_arrR 1 vseen_p  vs1 -*
             int_arrR 1 vact_p   vact1 -*
             int_arrR 1 learnt_p lb1 -*
             K_cl Normal)
          |-- wp_block inc_tu ρ_s ss_s K_s)
      end.
      { intros vs_n lb_n vact_n tick_n ll_n al_n Htn Hlvn Hibvn Hal_n Huci_n Hmn Hqn.
        iIntros "(#Hmod' & Hqv & Hqlit & Hjp & Hj & Hlen & Hoff & Hone & Hll & Hal & Hccid & Hskv & Hclvl & Hst & Hk & Hkst & Hcore & Hdb & Hbump & Hps & Hpa & Hplr & Hlvs & Hla & Hllb & HK)".
        iStep (wp_stmt_op_local_const inc_tu _ "j"%pstring Badd [] _ j_p j 1 (j + 1)) with "Hj";
          [exact cadical_inc_tu_cpp17 | solve_local_inc |
           unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
           unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
        iIntros "Hj". iApply wp_block_nil.
        iApply (Kdel_int_elim qv_p qv);     [done|]. iFrame "Hqv".
        iApply (Kdel_int_elim qlit_p qlit); [done|]. iFrame "Hqlit".
        iApply (Kdel_int_elim jp_p jp);     [done|]. iFrame "Hjp".
        iApply Kloop_elim_normal. iNext.
        unfold I_j. iExists (j + 1), vs_n, lb_n, vact_n, tick_n, ll_n, al_n.
        iFrame "Hmod'"; iFrame. iPureIntro.
        refine (conj ltac:(lia) (conj ltac:(lia) (conj Htn (conj Hlvn (conj Hibvn
                 (conj ltac:(lia) (conj Huci_n (conj (fun l Hl => Hmn l (Hmono_c l Hl)) _)))))))).
        intros i Hi; destruct (Z.eq_dec i j) as [-> | Hne]; [exact Hqn|].
        destruct (Hcov_c i ltac:(lia)) as [Hs | [Hz | Hin]];
          [left; exact Hs | right; left; exact Hz | right; right; exact (Hmn _ Hin)]. }
      iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (qv <> skip_v))
                (qv_p  |-> primR Tint 1$m (Vint qv) **
                 skv_p |-> primR Tint 1$m (Vint skip_v)))
        with "Hqv Hskv";
        [intros ?; apply wp_cmp_locals;
           [solve_local_inc | solve_local_inc |
            unfold int_bound, MAX_KERNEL_VARS in *; lia | exact Hib_sk | reflexivity] |].
      iSplit; iIntros (Hqv_ne_b) "[Hqv Hskv]".
      + apply bool_decide_eq_true_1 in Hqv_ne_b.
        assert (Hqv_ne : SatModel.lit_var qlit <> skip_v) by (change (SatModel.lit_var qlit) with qv; lia).
        destruct (Hq_ne_sk Hqv_ne) as [Ha_q Hvt_q].
        set (seen := z_nth vs_c qv 0).
        assert (Hlk_seen : vs_c !! Z.to_nat qv = Some seen) by (apply lookup_lt_z_nth; lia).
        assert (Hib_seen : int_bound seen) by (unfold seen; eapply Forall_z_nth; [exact Hibvs_c | lia]).
        iStep (wp_decl_k_arr_var _ "seen"%pstring "var_seen"%pstring "qv"%pstring)
          with "Hk Hst Hkst Hps Hlvs Hqv";
          [discriminate | solve_local_inc | solve_local_inc | lia | exact Hlk_seen |].
        iIntros (seen_p) "Hk Hst Hkst Hps Hlvs Hqv Hseen".
        iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (seen = 0))
                  (seen_p |-> primR Tint 1$m (Vint seen)))
          with "Hseen";
          [intros ?; apply wp_cmp_local_const;
             [solve_local_inc | exact Hib_seen | exact int_bound_0 | reflexivity] |].
        iSplit; iIntros (Hseen0) "Hseen".
        * apply bool_decide_eq_true_1 in Hseen0.
          set (qlvl := z_nth c1.(l_vlevel) qv 0).
          assert (Hlk_qlvl : c1.(l_vlevel) !! Z.to_nat qv = Some qlvl) by (apply lookup_lt_z_nth; lia).
          assert (Hqlvl_eq : qlvl = vlevel_of_core c1 (SatModel.lit_var qlit)).
          { change (SatModel.lit_var qlit) with qv; unfold vlevel_of_core; fold N qlvl.
            replace ((1 <=? qv) && (qv <=? N)) with true by lia; reflexivity. }
          destruct (cwf_assigned_vlevel_le _ c1 qlit Hcwf Hv_q ltac:(lia)) as [_ Hqlvl_b].
          rewrite -Hqlvl_eq in Hqlvl_b.
          iStep (wp_decl_k_arr_var _ "qlvl"%pstring "var_level"%pstring "qv"%pstring)
            with "Hk Hst Hkst Hpl Hvlevel Hqv";
            [discriminate | solve_local_inc | solve_local_inc | lia | exact Hlk_qlvl |].
          iIntros (qlvl_p) "Hk Hst Hkst Hpl Hvlevel Hqv Hqlvl".
          iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (qlvl > 0))
                    (qlvl_p |-> primR Tint 1$m (Vint qlvl)))
            with "Hqlvl";
            [intros ?; apply wp_cmp_local_const;
               [solve_local_inc | unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_0 | reflexivity] |].
          iSplit; iIntros (Hqlvl_gt) "Hqlvl".
          -- apply bool_decide_eq_true_1 in Hqlvl_gt.
             iStep (wp_stmt_set_k_arr_vars_inc _ "var_seen"%pstring "qv"%pstring "one"%pstring)
               with "Hk Hst Hkst Hps Hlvs Hqv Hone";
               [solve_local_inc | solve_local_inc | solve_local_inc | lia | exact Hlk_seen |].
             iIntros "Hk Hst Hkst Hps Hlvs Hqv Hone".
             iStep (wp_stmt_k_bump_var _ "qv"%pstring)
               with "Hmod' Hk Hst Hkst Hm Hbump Hpa Hla Hqv";
               [solve_local_inc | solve_local_inc | exact HN_b | exact Hqv_b |
                exact Htick_c | exact Hlva_c | exact Hibva_c |].
             iIntros (tick_n vact_n [Htick_n [Hlva_n Hibva_n]]) "Hk Hst Hkst Hm Hbump Hpa Hla Hqv".
             iStep (wp_block_if_seq_r inc_tu _ _ _ _ _ _ (bool_decide (qlvl >= c1.(kc_level)))
                       (qlvl_p |-> primR Tint 1$m (Vint qlvl) **
                        clvl_p |-> primR Tint 1$m (Vint c1.(kc_level))))
               with "Hqlvl Hclvl";
               [intros ?; apply wp_cmp_locals;
                  [solve_local_inc | solve_local_inc |
                   unfold int_bound, MAX_KERNEL_VARS in *; lia |
                   unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity] |].
             iSplit; iIntros (Hqlvl_ge) "[Hqlvl Hclvl]".
             ++ apply bool_decide_eq_true_1 in Hqlvl_ge.
                assert (Hqlvl_top : vlevel_of_core c1 (SatModel.lit_var qlit) = c1.(kc_level)) by lia.
                destruct (uci_step_at_level _ c1 vs_c lb_c ll_c al_c t_idx qlit
                            Hcwf Hlvl_pos Huci_c Hv_q Hel_q Ha_q Hseen0 Hqlvl_top Hvt_q)
                  as [Huci_n [Hmono_n Hin_n]].
                pose proof (uci_at_bounds N c1 (<[Z.to_nat qv := 1]> vs_c) lb_c ll_c (al_c + 1) t_idx
                              eq_refl (proj1 HN_b) Huci_n) as Hal_b_n.
                iStep (wp_stmt_op_local_const inc_tu _ "at_level"%pstring Badd [] _
                          al_p al_c 1 (al_c + 1)) with "Hal";
                  [exact cadical_inc_tu_cpp17 | solve_local_inc |
                   unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
                   unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
                iIntros "Hal".
                iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                iApply Kseq_elim_normal. iApply wp_block_nil.
                iApply (Kdel_int_elim qlvl_p qlvl); [done|]. iFrame "Hqlvl".
                iApply Kseq_elim_normal. iApply wp_block_nil.
                iApply (Kdel_int_elim seen_p seen); [done|]. iFrame "Hseen".
                iApply Kseq_elim_normal.
                iApply (Hstep_j (<[Z.to_nat qv := 1]> vs_c) lb_c vact_n tick_n ll_c (al_c + 1)
                          Htick_n Hlva_n Hibva_n ltac:(lia) Huci_n Hmono_n (or_intror (or_intror Hin_n))).
                unfold coreR, dbR; iFrame "∗ #".
             ++ apply bool_decide_eq_false_1 in Hqlvl_ge.
                assert (Hqlvl_low : 0 < vlevel_of_core c1 (SatModel.lit_var qlit) < c1.(kc_level)) by lia.
                destruct (uci_step_below_level _ c1 vs_c lb_c ll_c al_c t_idx qlit
                            Hcwf Hlvl_pos Huci_c Hv_q Hel_q Ha_q Hseen0 Hqlvl_low)
                  as [Hroom_n [Huci_n [Hmono_n Hin_n]]].
                assert (Hlk_lb : lb_c !! Z.to_nat ll_c = Some (z_nth lb_c ll_c 0))
                  by (apply lookup_lt_z_nth; lia).
                iStep (wp_stmt_set_k_arr_vars_inc _ "learnt_buf"%pstring "learnt_len"%pstring "qlit"%pstring)
                  with "Hk Hst Hkst Hplr Hllb Hll Hqlit";
                  [solve_local_inc | solve_local_inc | solve_local_inc | lia | exact Hlk_lb |].
                iIntros "Hk Hst Hkst Hplr Hllb Hll Hqlit".
                iStep (wp_stmt_op_local_const inc_tu _ "learnt_len"%pstring Badd [] _
                          ll_p ll_c 1 (ll_c + 1)) with "Hll";
                  [exact cadical_inc_tu_cpp17 | solve_local_inc |
                   unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
                   unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
                iIntros "Hll".
                iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                iApply Kseq_elim_normal. iApply wp_block_nil.
                iApply (Kdel_int_elim qlvl_p qlvl); [done|]. iFrame "Hqlvl".
                iApply Kseq_elim_normal. iApply wp_block_nil.
                iApply (Kdel_int_elim seen_p seen); [done|]. iFrame "Hseen".
                iApply Kseq_elim_normal.
                iApply (Hstep_j (<[Z.to_nat qv := 1]> vs_c) (<[Z.to_nat ll_c := qlit]> lb_c)
                          vact_n tick_n (ll_c + 1) al_c
                          Htick_n Hlva_n Hibva_n ltac:(lia) Huci_n Hmono_n (or_intror (or_intror Hin_n))).
                unfold coreR, dbR; iFrame "∗ #".
          -- apply bool_decide_eq_false_1 in Hqlvl_gt.
             assert (Hqlvl0 : vlevel_of_core c1 (SatModel.lit_var qlit) = 0) by lia.
             iApply wp_block_nil.
             iApply (Kdel_int_elim qlvl_p qlvl); [done|]. iFrame "Hqlvl".
             iApply Kseq_elim_normal. iApply wp_block_nil.
             iApply (Kdel_int_elim seen_p seen); [done|]. iFrame "Hseen".
             iApply Kseq_elim_normal.
             iApply (Hstep_j vs_c lb_c vact_c tick_c ll_c al_c
                       Htick_c Hlva_c Hibva_c ltac:(lia) Huci_c (fun _ H => H)
                       (or_intror (or_introl (conj Hv_q (conj Ha_q Hqlvl0))))).
             unfold coreR, dbR; iFrame "∗ #".
        * apply bool_decide_eq_false_1 in Hseen0.
          pose proof (uci_seen_already_in _ c1 vs_c lb_c ll_c al_c t_idx qlit
                        Hcwf Huci_c Hv_q Ha_q Hseen0) as Hin_seen.
          iApply wp_block_nil.
          iApply (Kdel_int_elim seen_p seen); [done|]. iFrame "Hseen".
          iApply Kseq_elim_normal.
          iApply (Hstep_j vs_c lb_c vact_c tick_c ll_c al_c
                    Htick_c Hlva_c Hibva_c ltac:(lia) Huci_c (fun _ H => H)
                    (or_intror (or_intror Hin_seen))).
          unfold coreR, dbR; iFrame "∗ #".
      + apply bool_decide_eq_false_1 in Hqv_ne_b.
        assert (Hqv_eq : SatModel.lit_var qlit = skip_v) by (change (SatModel.lit_var qlit) with qv; lia).
        iApply (Hstep_j vs_c lb_c vact_c tick_c ll_c al_c
                  Htick_c Hlva_c Hibva_c ltac:(lia) Huci_c (fun _ H => H)
                  (or_introl (Hq_eq_sk Hqv_eq))).
        unfold coreR, dbR; iFrame "∗ #".
    - unfold I_j, dbR. iExists 0, vs0, lb0, vact0, tick0, ll0, al0. iFrame "Hmod"; iFrame.
      iPureIntro.
      exact (conj ltac:(lia) (conj ltac:(lia) (conj Htick0 (conj Hlvact0
               (conj Hibvact0 (conj ltac:(lia) (conj Huci0
               (conj (fun _ H => H) (fun i Hi => ltac:(lia)))))))))).
  Qed.

  (** Sub-block 2b: `cur_cid < 0` decision-scan block inside `while (!done_uip)`: *)
  Local Lemma isp_wp_analyze_uip_dec_scan (ρ : region) (K_dec : Kpred)
      (this kp one_p ll_p al_p ccid_p skv_p clvl_p vseen_p vact_p learnt_p : ptr)
      (F_orig : SatModel.cnf) (kd1 : KernelData)
      (vs0 lb0 vact0 : list Z) (tick0 ll0 al0 t_idx cur_cid skip_v : Z) :
    _this ρ = this ->
    _local ρ "one"%pstring = one_p ->
    _local ρ "learnt_len"%pstring = ll_p ->
    _local ρ "at_level"%pstring = al_p ->
    _local ρ "cur_cid"%pstring = ccid_p ->
    _local ρ "skip_v"%pstring = skv_p ->
    _local ρ "cur_lvl"%pstring = clvl_p ->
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
    denoteModule inc_tu **
    one_p  |-> primR Tint 1$m (Vint 1) **
    ll_p   |-> primR Tint 1$m (Vint ll0) **
    al_p   |-> primR Tint 1$m (Vint al0) **
    ccid_p |-> primR Tint 1$m (Vint cur_cid) **
    skv_p  |-> primR Tint 1$m (Vint skip_v) **
    clvl_p |-> primR Tint 1$m (Vint c1.(kc_level)) **
    this   |-> structR inc_cls 1$m **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
    kp     |-> structR kernel_cls 1$m **
    coreR kp 1 c1 **
    dbR   kp 1 db1 **
    kp ,, _field (Field kernel_cls (field_name.Id "bump_tick"%pstring))    |-> primR Tint 1$m (Vint tick0) **
    kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring))     |-> primR (Tptr Tint) 1$m (Vptr vseen_p) **
    kp ,, _field (Field kernel_cls (field_name.Id "var_activity"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr vact_p) **
    kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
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
       clvl_p |-> primR Tint 1$m (Vint c1.(kc_level)) -*
       this   |-> structR inc_cls 1$m -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
       kp     |-> structR kernel_cls 1$m -*
       coreR kp 1 c1 -*
       dbR   kp 1 db1 -*
       kp ,, _field (Field kernel_cls (field_name.Id "bump_tick"%pstring))    |-> primR Tint 1$m (Vint tick1) -*
       kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring))     |-> primR (Tptr Tint) 1$m (Vptr vseen_p) -*
       kp ,, _field (Field kernel_cls (field_name.Id "var_activity"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr vact_p) -*
       kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
       int_arrR 1 vseen_p  vs1 -*
       int_arrR 1 vact_p   vact1 -*
       int_arrR 1 learnt_p lb1 -*
       K_dec Normal)
    |-- wp_block inc_tu ρ inc_analyze_uip_dec_ss K_dec.
  Proof.
    intros Hth Hlone Hlll Hlal Hlcc Hlsk Hlclvl Hinv Hnu c1 db1 N Hlvl_pos Hcid_lt Hib_sk
           Htick0 Hlvact0 Hibvact0 Huci0 Hpre.
    pose proof (kinv_core F_orig kd1 Hinv) as Hcwf; fold c1 db1 in Hcwf.
    pose proof (cwf_vars_bnd _ _ Hcwf) as HN_b; fold N in HN_b.
    pose proof (cwf_lvl_bnd  _ _ Hcwf) as Hlvl_b; fold N in Hlvl_b.
    pose proof (cwf_tsz_bnd  _ _ Hcwf) as Htsz_b; fold N in Htsz_b.
    pose proof (cwf_len_trail _ _ Hcwf) as Hlen_tr; fold N in Hlen_tr.
    pose proof (cwf_len_control _ _ Hcwf) as Hlen_ct; fold N in Hlen_ct.
    destruct Hpre as [skip_lit [Hsk_pre Hcid_pre]]; fold c1 db1 N in Hsk_pre, Hcid_pre.
    replace (0 <=? cur_cid) with false in Hcid_pre by lia.
    destruct Hcid_pre as [plit [-> [Hent_dec Hdec_props]]].
    destruct Hsk_pre as [Hp_nz [_ [Hal0 Hent_np]]].
    unfold inc_analyze_uip_dec_ss.
    iIntros "(#Hmod & Hone & Hll & Hal & Hccid & Hskv & Hclvl & Hst & Hk & Hkst & Hcore & Hdb & Hbump & Hps & Hpa & Hplr & Hlvs & Hla & Hllb & HK)".
    iApply (wp_decl_int_const inc_tu); [exact int_bound_1|]. iIntros (dl_p) "Hdl".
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
         denoteModule inc_tu **
         dl_p   |-> primR Tint 1$m (Vint dl) **
         one_p  |-> primR Tint 1$m (Vint 1) **
         ll_p   |-> primR Tint 1$m (Vint ll_c) **
         al_p   |-> primR Tint 1$m (Vint al_c) **
         ccid_p |-> primR Tint 1$m (Vint cur_cid) **
         skv_p  |-> primR Tint 1$m (Vint skip_v) **
         clvl_p |-> primR Tint 1$m (Vint c1.(kc_level)) **
         this   |-> structR inc_cls 1$m **
         this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
         kp     |-> structR kernel_cls 1$m **
         coreR kp 1 c1 **
         dbR   kp 1 db1 **
         kp ,, _field (Field kernel_cls (field_name.Id "bump_tick"%pstring))    |-> primR Tint 1$m (Vint tick_c) **
         kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring))     |-> primR (Tptr Tint) 1$m (Vptr vseen_p) **
         kp ,, _field (Field kernel_cls (field_name.Id "var_activity"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr vact_p) **
         kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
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
            clvl_p |-> primR Tint 1$m (Vint c1.(kc_level)) -*
            this   |-> structR inc_cls 1$m -*
            this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
            kp     |-> structR kernel_cls 1$m -*
            coreR kp 1 c1 -*
            dbR   kp 1 db1 -*
            kp ,, _field (Field kernel_cls (field_name.Id "bump_tick"%pstring))    |-> primR Tint 1$m (Vint tick1) -*
            kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring))     |-> primR (Tptr Tint) 1$m (Vptr vseen_p) -*
            kp ,, _field (Field kernel_cls (field_name.Id "var_activity"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr vact_p) -*
            kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
            int_arrR 1 vseen_p  vs1 -*
            int_arrR 1 vact_p   vact1 -*
            int_arrR 1 learnt_p lb1 -*
            K_dec Normal))%I).
    iApply (wp_block_while_fuel inc_tu _ _ _ _ _ I_dl (Z.to_nat c1.(kc_level))
              with "[Hdl Hone Hll Hal Hccid Hskv Hclvl Hst Hk Hkst Hcore Hdb Hbump Hps Hpa Hplr Hlvs Hla Hllb HK]").
    - unfold I_dl.
      iDestruct 1 as (dl vs_c lb_c vact_c tick_c ll_c al_c
        [Hdl_eq [Hdl_b [Htick_c [Hlva_c [Hibva_c [Hal_le [Huci_c [Hmono_c Hcov_c]]]]]]]])
        "(_ & Hdl & Hone & Hll & Hal & Hccid & Hskv & Hclvl & Hst & Hk & Hkst & Hcore & Hdb & Hbump & Hps & Hpa & Hplr & Hlvs & Hla & Hllb & HK)".
      replace dl with (c1.(kc_level) + 1) in * by lia.
      iStep (wp_cmp_locals inc_tu _ Ble "dl"%pstring "cur_lvl"%pstring dl_p clvl_p 1 1 (c1.(kc_level) + 1) c1.(kc_level) false)
        with "Hdl Hclvl";
        [solve_local_inc | solve_local_inc |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia | solve_cmp |].
      iIntros (ft0 Hft0) "[Hdl Hclvl]". iSplitR; [done|].
      iApply wp_block_nil.
      iApply (Kdel_int_elim dl_p (c1.(kc_level) + 1)); [done|]. iFrame "Hdl".
      destruct (uip_scan_decisions_finish F_orig kd1 vs0 lb0 vs_c lb_c ll0 al0 ll_c al_c plit
                  Hinv Hnu Hp_nz Hal0 Hal_le Hmono_c Hent_np Hent_dec
                  (fun j Hj => Hcov_c j ltac:(unfold c1 in *; lia)))
        as [Hal1 Hent1]; fold c1 in Hent1.
      iApply ("HK" $! vs_c lb_c vact_c tick_c ll_c al_c
                with "[%] Hone Hll Hal Hccid Hskv Hclvl Hst Hk Hkst Hcore Hdb Hbump Hps Hpa Hplr Hlvs Hla Hllb").
      exact (conj Htick_c (conj Hlva_c (conj Hibva_c (conj Hal1 (conj Huci_c Hent1))))).
    - intros rem'. unfold I_dl.
      iDestruct 1 as (dl vs_c lb_c vact_c tick_c ll_c al_c
        [Hdl_eq [Hdl_b [Htick_c [Hlva_c [Hibva_c [Hal_le [Huci_c [Hmono_c Hcov_c]]]]]]]])
        "(#Hmod' & Hdl & Hone & Hll & Hal & Hccid & Hskv & Hclvl & Hst & Hk & Hkst & Hcore & Hdb & Hbump & Hps & Hpa & Hplr & Hlvs & Hla & Hllb & HK)".
      assert (Hdl_le : 1 <= dl <= c1.(kc_level)) by lia.
      iStep (wp_cmp_locals inc_tu _ Ble "dl"%pstring "cur_lvl"%pstring dl_p clvl_p 1 1 dl c1.(kc_level) true)
        with "Hdl Hclvl";
        [solve_local_inc | solve_local_inc |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia | solve_cmp |].
      iIntros (ft1 Hft1) "[Hdl Hclvl]". iExists true. iSplitR; [done|].
      destruct (Hdec_props dl Hdl_le)
        as [Hdpos_lt [Hv_q [Hel_q [Ha_q [Hlvl_q Hne_sk]]]]]; fold c1 N in Hv_q, Hel_q, Ha_q, Hlvl_q.
      destruct (cwf_control_levels _ _ Hcwf dl Hdl_le) as [Hdpos_tr _].
      set (d_pos  := control_of_core c1 dl) in *.
      set (d_true := z_nth c1.(l_trail) d_pos 0) in *.
      set (qlit   := -d_true) in *.
      set (qv     := Z.abs qlit).
      pose proof (CdclModel.valid_lit_n_var _ _ Hv_q) as Hqv_b;
        change (SatModel.lit_var qlit) with qv in Hqv_b.
      assert (Hq_abs : -2147483647 <= qlit <= 2147483647)
        by (unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia).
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
      pose proof (uci_ib_vs  _ _ _ _ _ _ _ Huci_c) as Hibvs_c.
      pose proof (uci_len_lb _ _ _ _ _ _ _ Huci_c) as Hllb_c.
      pose proof (uci_llen_b _ _ _ _ _ _ _ Huci_c) as Hll_b_c.
      pose proof (uci_at_bounds N c1 vs_c lb_c ll_c al_c t_idx eq_refl (proj1 HN_b) Huci_c) as Hal_b_c.
      unfold coreR.
      iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
      iStep (wp_decl_k_arr_var _ "d_pos"%pstring "control_buf"%pstring "dl"%pstring)
        with "Hk Hst Hkst Hpc Hctrl Hdl";
        [discriminate | solve_local_inc | solve_local_inc | lia | exact Hlk_dpos |].
      iIntros (dpos_p) "Hk Hst Hkst Hpc Hctrl Hdl Hdpos".
      iStep (wp_decl_k_arr_var _ "d_true"%pstring "trail_buf"%pstring "d_pos"%pstring)
        with "Hk Hst Hkst Hptr Htrail Hdpos";
        [discriminate | solve_local_inc | solve_local_inc | lia | exact Hlk_dtrue |].
      iIntros (dt_p) "Hk Hst Hkst Hptr Htrail Hdpos Hdt".
      iStep (wp_decl_int_neg_var _ "qlit"%pstring "d_true"%pstring _ _ dt_p 1 d_true)
        with "Hdt";
        [discriminate | solve_local_inc |
         unfold qlit, CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia |
         unfold qlit, CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia |].
      iIntros (qlit_p) "Hdt Hqlit".
      iStep (wp_decl_k_abs_lit _ "qv"%pstring "qlit"%pstring)
        with "Hmod' Hk Hst Hkst Hqlit";
        [discriminate | solve_local_inc | solve_local_inc | exact Hq_abs |].
      iIntros (qv_p) "Hk Hst Hkst Hqlit Hqv".
      match goal with |- _ (wp_block inc_tu ?ρ_s (_ :: ?ss_s) ?K_s) =>
        assert (Hstep_dl : forall (vs_n lb_n vact_n : list Z) (tick_n ll_n al_n : Z),
          0 <= tick_n <= 1000000001 ->
          Z.of_nat (length vact_n) = N + 1 ->
          List.Forall (fun a => 0 <= a <= 1000000001) vact_n ->
          al_c <= al_n ->
          UipCoreInv N c1 vs_n lb_n ll_n al_n t_idx ->
          (forall l : Z, In l (active_seen_neg_lits c1 vs_c ++ z_slice lb_c 1 (ll_c - 1)) ->
             In l (active_seen_neg_lits c1 vs_n ++ z_slice lb_n 1 (ll_n - 1))) ->
          In qlit (active_seen_neg_lits c1 vs_n ++ z_slice lb_n 1 (ll_n - 1)) ->
          denoteModule inc_tu **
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
          clvl_p |-> primR Tint 1$m (Vint c1.(kc_level)) **
          this   |-> structR inc_cls 1$m **
          this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
          kp     |-> structR kernel_cls 1$m **
          coreR kp 1 c1 **
          dbR   kp 1 db1 **
          kp ,, _field (Field kernel_cls (field_name.Id "bump_tick"%pstring))    |-> primR Tint 1$m (Vint tick_n) **
          kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring))     |-> primR (Tptr Tint) 1$m (Vptr vseen_p) **
          kp ,, _field (Field kernel_cls (field_name.Id "var_activity"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr vact_p) **
          kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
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
             clvl_p |-> primR Tint 1$m (Vint c1.(kc_level)) -*
             this   |-> structR inc_cls 1$m -*
             this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
             kp     |-> structR kernel_cls 1$m -*
             coreR kp 1 c1 -*
             dbR   kp 1 db1 -*
             kp ,, _field (Field kernel_cls (field_name.Id "bump_tick"%pstring))    |-> primR Tint 1$m (Vint tick1) -*
             kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring))     |-> primR (Tptr Tint) 1$m (Vptr vseen_p) -*
             kp ,, _field (Field kernel_cls (field_name.Id "var_activity"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr vact_p) -*
             kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
             int_arrR 1 vseen_p  vs1 -*
             int_arrR 1 vact_p   vact1 -*
             int_arrR 1 learnt_p lb1 -*
             K_dec Normal)
          |-- wp_block inc_tu ρ_s ss_s K_s)
      end.
      { intros vs_n lb_n vact_n tick_n ll_n al_n Htn Hlvn Hibvn Hal_n Huci_n Hmn Hqn.
        iIntros "(#Hmod' & Hqv & Hqlit & Hdt & Hdpos & Hdl & Hone & Hll & Hal & Hccid & Hskv & Hclvl & Hst & Hk & Hkst & Hcore & Hdb & Hbump & Hps & Hpa & Hplr & Hlvs & Hla & Hllb & HK)".
        iStep (wp_stmt_op_local_const inc_tu _ "dl"%pstring Badd [] _ dl_p dl 1 (dl + 1)) with "Hdl";
          [exact cadical_inc_tu_cpp17 | solve_local_inc |
           unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
           unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
        iIntros "Hdl". iApply wp_block_nil.
        iApply (Kdel_int_elim qv_p qv);       [done|]. iFrame "Hqv".
        iApply (Kdel_int_elim qlit_p qlit);   [done|]. iFrame "Hqlit".
        iApply (Kdel_int_elim dt_p d_true);   [done|]. iFrame "Hdt".
        iApply (Kdel_int_elim dpos_p d_pos);  [done|]. iFrame "Hdpos".
        iApply Kloop_elim_normal. iNext.
        unfold I_dl. iExists (dl + 1), vs_n, lb_n, vact_n, tick_n, ll_n, al_n.
        iFrame "Hmod'"; iFrame. iPureIntro.
        refine (conj ltac:(lia) (conj ltac:(lia) (conj Htn (conj Hlvn (conj Hibvn
                 (conj ltac:(lia) (conj Huci_n (conj (fun l Hl => Hmn l (Hmono_c l Hl)) _)))))))).
        intros j Hj; destruct (Z.eq_dec j dl) as [-> | Hne];
          [exact Hqn | exact (Hmn _ (Hcov_c j ltac:(lia)))]. }
      iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (qv <> skip_v))
                (qv_p  |-> primR Tint 1$m (Vint qv) **
                 skv_p |-> primR Tint 1$m (Vint skip_v)))
        with "Hqv Hskv";
        [intros ?; apply wp_cmp_locals;
           [solve_local_inc | solve_local_inc |
            unfold int_bound, MAX_KERNEL_VARS in *; lia | exact Hib_sk | reflexivity] |].
      iSplit; iIntros (Hqv_ne_b) "[Hqv Hskv]".
      + apply bool_decide_eq_true_1 in Hqv_ne_b.
        set (seen := z_nth vs_c qv 0).
        assert (Hlk_seen : vs_c !! Z.to_nat qv = Some seen) by (apply lookup_lt_z_nth; lia).
        assert (Hib_seen : int_bound seen) by (unfold seen; eapply Forall_z_nth; [exact Hibvs_c | lia]).
        iStep (wp_decl_k_arr_var _ "seen"%pstring "var_seen"%pstring "qv"%pstring)
          with "Hk Hst Hkst Hps Hlvs Hqv";
          [discriminate | solve_local_inc | solve_local_inc | lia | exact Hlk_seen |].
        iIntros (seen_p) "Hk Hst Hkst Hps Hlvs Hqv Hseen".
        iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (seen = 0))
                  (seen_p |-> primR Tint 1$m (Vint seen)))
          with "Hseen";
          [intros ?; apply wp_cmp_local_const;
             [solve_local_inc | exact Hib_seen | exact int_bound_0 | reflexivity] |].
        iSplit; iIntros (Hseen0) "Hseen".
        * apply bool_decide_eq_true_1 in Hseen0.
          iStep (wp_stmt_set_k_arr_vars_inc _ "var_seen"%pstring "qv"%pstring "one"%pstring)
            with "Hk Hst Hkst Hps Hlvs Hqv Hone";
            [solve_local_inc | solve_local_inc | solve_local_inc | lia | exact Hlk_seen |].
          iIntros "Hk Hst Hkst Hps Hlvs Hqv Hone".
          iStep (wp_stmt_k_bump_var _ "qv"%pstring)
            with "Hmod' Hk Hst Hkst Hm Hbump Hpa Hla Hqv";
            [solve_local_inc | solve_local_inc | exact HN_b | exact Hqv_b |
             exact Htick_c | exact Hlva_c | exact Hibva_c |].
          iIntros (tick_n vact_n [Htick_n [Hlva_n Hibva_n]]) "Hk Hst Hkst Hm Hbump Hpa Hla Hqv".
          iStep (wp_block_if_seq_r inc_tu _ _ _ _ _ _ (bool_decide (dl >= c1.(kc_level)))
                    (dl_p   |-> primR Tint 1$m (Vint dl) **
                     clvl_p |-> primR Tint 1$m (Vint c1.(kc_level))))
            with "Hdl Hclvl";
            [intros ?; apply wp_cmp_locals;
               [solve_local_inc | solve_local_inc |
                unfold int_bound, MAX_KERNEL_VARS in *; lia |
                unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity] |].
          iSplit; iIntros (Hdl_ge) "[Hdl Hclvl]".
          -- apply bool_decide_eq_true_1 in Hdl_ge.
             assert (Hlvl_top : vlevel_of_core c1 (SatModel.lit_var qlit) = c1.(kc_level)) by lia.
             destruct (uci_step_at_level _ c1 vs_c lb_c ll_c al_c t_idx qlit
                         Hcwf Hlvl_pos Huci_c Hv_q Hel_q Ha_q Hseen0 Hlvl_top Hvt_q_lt)
               as [Huci_n [Hmono_n Hin_n]].
             pose proof (uci_at_bounds N c1 (<[Z.to_nat qv := 1]> vs_c) lb_c ll_c (al_c + 1) t_idx
                           eq_refl (proj1 HN_b) Huci_n) as Hal_b_n.
             iStep (wp_stmt_op_local_const inc_tu _ "at_level"%pstring Badd [] _
                       al_p al_c 1 (al_c + 1)) with "Hal";
               [exact cadical_inc_tu_cpp17 | solve_local_inc |
                unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
                unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
             iIntros "Hal".
             iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
             iApply Kseq_elim_normal. iApply wp_block_nil.
             iApply (Kdel_int_elim seen_p seen); [done|]. iFrame "Hseen".
             iApply Kseq_elim_normal.
             iApply (Hstep_dl (<[Z.to_nat qv := 1]> vs_c) lb_c vact_n tick_n ll_c (al_c + 1)
                       Htick_n Hlva_n Hibva_n ltac:(lia) Huci_n Hmono_n Hin_n).
             unfold coreR; iFrame "∗ #".
          -- apply bool_decide_eq_false_1 in Hdl_ge.
             assert (Hlvl_low : 0 < vlevel_of_core c1 (SatModel.lit_var qlit) < c1.(kc_level)) by lia.
             destruct (uci_step_below_level _ c1 vs_c lb_c ll_c al_c t_idx qlit
                         Hcwf Hlvl_pos Huci_c Hv_q Hel_q Ha_q Hseen0 Hlvl_low)
               as [Hroom_n [Huci_n [Hmono_n Hin_n]]].
             assert (Hlk_lb : lb_c !! Z.to_nat ll_c = Some (z_nth lb_c ll_c 0))
               by (apply lookup_lt_z_nth; lia).
             iStep (wp_stmt_set_k_arr_vars_inc _ "learnt_buf"%pstring "learnt_len"%pstring "qlit"%pstring)
               with "Hk Hst Hkst Hplr Hllb Hll Hqlit";
               [solve_local_inc | solve_local_inc | solve_local_inc | lia | exact Hlk_lb |].
             iIntros "Hk Hst Hkst Hplr Hllb Hll Hqlit".
             iStep (wp_stmt_op_local_const inc_tu _ "learnt_len"%pstring Badd [] _
                       ll_p ll_c 1 (ll_c + 1)) with "Hll";
               [exact cadical_inc_tu_cpp17 | solve_local_inc |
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
             unfold coreR; iFrame "∗ #".
        * apply bool_decide_eq_false_1 in Hseen0.
          pose proof (uci_seen_already_in _ c1 vs_c lb_c ll_c al_c t_idx qlit
                        Hcwf Huci_c Hv_q Ha_q Hseen0) as Hin_seen.
          iApply wp_block_nil.
          iApply (Kdel_int_elim seen_p seen); [done|]. iFrame "Hseen".
          iApply Kseq_elim_normal.
          iApply (Hstep_dl vs_c lb_c vact_c tick_c ll_c al_c
                    Htick_c Hlva_c Hibva_c ltac:(lia) Huci_c (fun _ H => H) Hin_seen).
          unfold coreR; iFrame "∗ #".
      + apply bool_decide_eq_false_1 in Hqv_ne_b.
        exfalso; apply Hne_sk; change (SatModel.lit_var qlit) with qv; lia.
    - unfold I_dl. iExists 1, vs0, lb0, vact0, tick0, ll0, al0. iFrame "Hmod"; iFrame.
      iPureIntro.
      exact (conj ltac:(lia) (conj ltac:(lia) (conj Htick0 (conj Hlvact0
               (conj Hibvact0 (conj ltac:(lia) (conj Huci0
               (conj (fun _ H => H) (fun j Hj => ltac:(lia)))))))))).
  Qed.

  (** Sub-block 2c: `while (!found_trail)` backward trail walk: *)
  Local Lemma isp_wp_analyze_uip_trail_scan (ρ : region) (ss : list Stmt) (K : Kpred)
      (this kp tidx_p ft_p plit_p pv_p clvl_p vseen_p : ptr)
      (num_clauses : Z) (c1 : CoreData) (vs1 lb1 : list Z) (ll1 al1 t_idx : Z) :
    _this ρ = this ->
    _local ρ "t_idx"%pstring = tidx_p ->
    _local ρ "found_trail"%pstring = ft_p ->
    _local ρ "pivot_lit"%pstring = plit_p ->
    _local ρ "pivot_v"%pstring = pv_p ->
    _local ρ "cur_lvl"%pstring = clvl_p ->
    CoreWF num_clauses c1 ->
    t_idx <= c1.(kc_trail_sz) ->
    1 <= al1 ->
    UipCoreInv c1.(kc_max_var) c1 vs1 lb1 ll1 al1 t_idx ->
    denoteModule inc_tu **
    tidx_p |-> primR Tint 1$m (Vint t_idx) **
    ft_p   |-> primR Tbool 1$m (Vbool false) **
    plit_p |-> primR Tint 1$m (Vint 0) **
    pv_p   |-> primR Tint 1$m (Vint 0) **
    clvl_p |-> primR Tint 1$m (Vint c1.(kc_level)) **
    this   |-> structR inc_cls 1$m **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
    kp     |-> structR kernel_cls 1$m **
    coreR kp 1 c1 **
    kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr vseen_p) **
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
       clvl_p |-> primR Tint 1$m (Vint c1.(kc_level)) -*
       this   |-> structR inc_cls 1$m -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
       kp     |-> structR kernel_cls 1$m -*
       coreR kp 1 c1 -*
       kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr vseen_p) -*
       int_arrR 1 vseen_p vs1 -*
       wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ (inc_analyze_s_uip_trail :: ss) K.
  Proof.
    intros Hth Hlti Hlft Hlpl Hlpv Hlclvl Hcwf Ht_le Hal1 Huci.
    set (N := c1.(kc_max_var)) in *.
    pose proof (cwf_vars_bnd _ _ Hcwf) as HN_b; fold N in HN_b.
    pose proof (cwf_lvl_bnd  _ _ Hcwf) as Hlvl_b; fold N in Hlvl_b.
    pose proof (cwf_tsz_bnd  _ _ Hcwf) as Htsz_b; fold N in Htsz_b.
    pose proof (cwf_len_trail _ _ Hcwf) as Hlen_tr; fold N in Hlen_tr.
    pose proof (cwf_len_vlevel _ _ Hcwf) as Hlen_vl; fold N in Hlen_vl.
    pose proof (uci_len_vs _ _ _ _ _ _ _ Huci) as Hlvs.
    pose proof (uci_ib_vs  _ _ _ _ _ _ _ Huci) as Hibvs.
    pose proof (uci_at_eq  _ _ _ _ _ _ _ Huci) as Hat_eq.
    destruct (seen_at_lvl_trail_max_exists num_clauses c1 vs1 t_idx Hcwf Ht_le ltac:(lia))
      as [p_idx [Hp_rng [Hp_nz [Hp_lvl [Hp_hi Hp_lt]]]]].
    { intros v Hv Hvz Hvl.
      destruct (uci_seen_props _ _ _ _ _ _ _ Huci v Hv Hvz) as (_ & Hav & _ & Hvt & _).
      exact (conj Hav (Hvt Hvl)). }
    set (plit := z_nth c1.(l_trail) p_idx 0) in *.
    set (pv   := SatModel.lit_var plit) in *.
    iIntros "(#Hmod & Htidx & Hft & Hplit & Hpv & Hclvl & Hst & Hk & Hkst & Hcore & Hps & Hlvs & Hnext)".
    set (I_tr := fun (rem_tr : nat) =>
      (Exists (t_c pl_c pv_c : Z) (ft_c : bool),
         [| match rem_tr with
            | 0%nat => ft_c = true /\ t_c = p_idx /\ pl_c = plit /\ pv_c = pv
            | S r'  => ft_c = false /\ t_c = p_idx + Z.of_nat (S r') /\ t_c <= t_idx
            end |] **
         denoteModule inc_tu **
         tidx_p |-> primR Tint 1$m (Vint t_c) **
         ft_p   |-> primR Tbool 1$m (Vbool ft_c) **
         plit_p |-> primR Tint 1$m (Vint pl_c) **
         pv_p   |-> primR Tint 1$m (Vint pv_c) **
         clvl_p |-> primR Tint 1$m (Vint c1.(kc_level)) **
         this   |-> structR inc_cls 1$m **
         this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
         kp     |-> structR kernel_cls 1$m **
         coreR kp 1 c1 **
         kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr vseen_p) **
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
            clvl_p |-> primR Tint 1$m (Vint c1.(kc_level)) -*
            this   |-> structR inc_cls 1$m -*
            this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
            kp     |-> structR kernel_cls 1$m -*
            coreR kp 1 c1 -*
            kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr vseen_p) -*
            int_arrR 1 vseen_p vs1 -*
            wp_block inc_tu ρ ss K))%I).
    unfold inc_analyze_s_uip_trail.
    iApply (wp_block_while_fuel inc_tu _ _ _ _ _ I_tr (Z.to_nat (t_idx - p_idx))
              with "[Htidx Hft Hplit Hpv Hclvl Hst Hk Hkst Hcore Hps Hlvs Hnext]").
    - unfold I_tr.
      iDestruct 1 as (t_c pl_c pv_c ft_c [-> [-> [-> ->]]])
        "(_ & Htidx & Hft & Hplit & Hpv & Hclvl & Hst & Hk & Hkst & Hcore & Hps & Hlvs & Hnext)".
      iStep (wp_cmp_not_local_bool _ "found_trail"%pstring ft_p 1 true) with "Hft";
        [solve_local_inc |].
      iIntros (ft0 Hft0) "Hft". iSplitR; [done|].
      iApply ("Hnext" $! p_idx with "[%] Htidx Hft Hplit Hpv Hclvl Hst Hk Hkst Hcore Hps Hlvs").
      exact (conj Hp_rng (conj Hp_nz (conj Hp_lvl Hp_lt))).
    - intros r'. unfold I_tr.
      iDestruct 1 as (t_c pl_c pv_c ft_c [-> [Ht_eq Ht_ub]])
        "(#Hmod' & Htidx & Hft & Hplit & Hpv & Hclvl & Hst & Hk & Hkst & Hcore & Hps & Hlvs & Hnext)".
      iStep (wp_cmp_not_local_bool _ "found_trail"%pstring ft_p 1 false) with "Hft";
        [solve_local_inc |].
      iIntros (ft1 Hft1) "Hft". iExists true. iSplitR; [done|].
      iStep (wp_block_if_seq_r inc_tu _ _ _ _ _ _ (bool_decide (t_c <= 0))
                (tidx_p |-> primR Tint 1$m (Vint t_c)))
        with "Htidx";
        [intros ?; apply wp_cmp_local_const;
           [solve_local_inc | unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_0 | reflexivity] |].
      iSplit; iIntros (Ht_le0) "Htidx";
        [apply bool_decide_eq_true_1 in Ht_le0; lia |].
      apply bool_decide_eq_false_1 in Ht_le0.
      set (cidx := t_c - 1).
      assert (Hcidx_tr : 0 <= cidx < c1.(kc_trail_sz)) by (unfold cidx; lia).
      destruct (cwf_trail_entries _ _ Hcwf cidx Hcidx_tr)
        as [cli [Hlk_cli [Hv_cli [_ [_ [_ _]]]]]]; fold N in Hv_cli.
      set (cand_lit := z_nth c1.(l_trail) cidx 0).
      assert (Hcl_eq : cand_lit = cli) by (unfold cand_lit; apply z_nth_lookup; [lia | exact Hlk_cli]).
      subst cli.
      assert (Hlk_cl : c1.(l_trail) !! Z.to_nat cidx = Some cand_lit) by exact Hlk_cli.
      set (cand_v := Z.abs cand_lit).
      pose proof (CdclModel.valid_lit_n_var _ _ Hv_cli) as Hcv_b;
        change (SatModel.lit_var cand_lit) with cand_v in Hcv_b.
      assert (Hcl_abs : -2147483647 <= cand_lit <= 2147483647)
        by (unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia).
      set (cseen := z_nth vs1 cand_v 0).
      assert (Hlk_cs : vs1 !! Z.to_nat cand_v = Some cseen) by (apply lookup_lt_z_nth; lia).
      assert (Hib_cs : int_bound cseen) by (unfold cseen; eapply Forall_z_nth; [exact Hibvs | lia]).
      unfold coreR.
      iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hp & He & Hpv_f & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
      iStep (wp_stmt_op_local_const inc_tu _ "t_idx"%pstring Bsub _ _ tidx_p t_c 1 cidx) with "Htidx";
        [exact cadical_inc_tu_cpp17 | solve_local_inc |
         unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
         unfold cidx, int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
      iIntros "Htidx".
      iStep (wp_decl_k_arr_var _ "cand_lit"%pstring "trail_buf"%pstring "t_idx"%pstring)
        with "Hk Hst Hkst Hptr Htrail Htidx";
        [discriminate | solve_local_inc | solve_local_inc | unfold cidx; lia | exact Hlk_cl |].
      iIntros (clit_p) "Hk Hst Hkst Hptr Htrail Htidx Hclit".
      iStep (wp_decl_k_abs_lit _ "cand_v"%pstring "cand_lit"%pstring)
        with "Hmod' Hk Hst Hkst Hclit";
        [discriminate | solve_local_inc | solve_local_inc | exact Hcl_abs |].
      iIntros (cv_p) "Hk Hst Hkst Hclit Hcv".
      iStep (wp_decl_k_arr_var _ "cseen"%pstring "var_seen"%pstring "cand_v"%pstring)
        with "Hk Hst Hkst Hps Hlvs Hcv";
        [discriminate | solve_local_inc | solve_local_inc | lia | exact Hlk_cs |].
      iIntros (cs_p) "Hk Hst Hkst Hps Hlvs Hcv Hcseen".
      iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (cseen <> 0))
                (cs_p |-> primR Tint 1$m (Vint cseen)))
        with "Hcseen";
        [intros ?; apply wp_cmp_local_const;
           [solve_local_inc | exact Hib_cs | exact int_bound_0 | reflexivity] |].
      iSplit; iIntros (Hcs_nz) "Hcseen".
      * apply bool_decide_eq_true_1 in Hcs_nz.
        set (clvl := z_nth c1.(l_vlevel) cand_v 0).
        assert (Hlk_clvl : c1.(l_vlevel) !! Z.to_nat cand_v = Some clvl) by (apply lookup_lt_z_nth; lia).
        assert (Hclvl_eq : clvl = vlevel_of_core c1 cand_v)
          by (unfold vlevel_of_core; fold N clvl; replace ((1 <=? cand_v) && (cand_v <=? N)) with true by lia; reflexivity).
        assert (Hclvl_b : 0 <= clvl <= N)
          by (unfold clvl; eapply Forall_z_nth; [exact (cwf_ib_vlevel _ _ Hcwf) | lia]).
        iStep (wp_decl_k_arr_var _ "clvl"%pstring "var_level"%pstring "cand_v"%pstring)
          with "Hk Hst Hkst Hpl Hvlevel Hcv";
          [discriminate | solve_local_inc | solve_local_inc | lia | exact Hlk_clvl |].
        iIntros (clvl_l_p) "Hk Hst Hkst Hpl Hvlevel Hcv Hclvl_l".
        iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (clvl = c1.(kc_level)))
                  (clvl_l_p |-> primR Tint 1$m (Vint clvl) **
                   clvl_p   |-> primR Tint 1$m (Vint c1.(kc_level))))
          with "Hclvl_l Hclvl";
          [intros ?; apply wp_cmp_locals;
             [solve_local_inc | solve_local_inc |
              unfold int_bound, MAX_KERNEL_VARS in *; lia |
              unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity] |].
        iSplit; iIntros (Hclvl_top) "[Hclvl_l Hclvl]".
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
           iStep (wp_stmt_set_local_var inc_tu _ "pivot_lit"%pstring "cand_lit"%pstring _ _
                     plit_p clit_p 1 pl_c cand_lit) with "Hplit Hclit";
             [exact cadical_inc_tu_cpp17 | solve_local_inc | solve_local_inc |].
           iIntros "Hplit Hclit".
           iStep (wp_stmt_set_local_var inc_tu _ "pivot_v"%pstring "cand_v"%pstring _ _
                     pv_p cv_p 1 pv_c cand_v) with "Hpv Hcv";
             [exact cadical_inc_tu_cpp17 | solve_local_inc | solve_local_inc |].
           iIntros "Hpv Hcv".
           iStep (wp_stmt_set_local_bool inc_tu _ "found_trail"%pstring [] _ ft_p false true) with "Hft";
             [exact cadical_inc_tu_cpp17 | solve_local_inc |].
           iIntros "Hft".
           iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
           iApply (Kdel_int_elim clvl_l_p clvl);   [done|]. iFrame "Hclvl_l".
           iApply Kseq_elim_normal. iApply wp_block_nil.
           iApply (Kdel_int_elim cs_p cseen);      [done|]. iFrame "Hcseen".
           iApply (Kdel_int_elim cv_p cand_v);     [done|]. iFrame "Hcv".
           iApply (Kdel_int_elim clit_p cand_lit); [done|]. iFrame "Hclit".
           iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
           unfold I_tr, coreR. iExists cidx, cand_lit, cand_v, true. iFrame "Hmod'"; iFrame.
           iPureIntro; exact (conj eq_refl (conj Hcidx_eq (conj Hclit_eq Hcv_eq))).
        -- apply bool_decide_eq_false_1 in Hclvl_top.
           destruct r' as [|r''];
             [exfalso; assert (Hcidx_eq : t_c - 1 = p_idx) by lia;
              unfold cand_v, cand_lit, cidx in Hclvl_eq; rewrite Hcidx_eq in Hclvl_eq;
              fold plit in Hclvl_eq; change (Z.abs plit) with pv in Hclvl_eq; lia |].
           iApply wp_block_nil.
           iApply (Kdel_int_elim clvl_l_p clvl);   [done|]. iFrame "Hclvl_l".
           iApply Kseq_elim_normal. iApply wp_block_nil.
           iApply (Kdel_int_elim cs_p cseen);      [done|]. iFrame "Hcseen".
           iApply (Kdel_int_elim cv_p cand_v);     [done|]. iFrame "Hcv".
           iApply (Kdel_int_elim clit_p cand_lit); [done|]. iFrame "Hclit".
           iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
           unfold I_tr, coreR. iExists cidx, pl_c, pv_c, false. iFrame "Hmod'"; iFrame.
           iPureIntro; unfold cidx; split; [reflexivity | lia].
      * apply bool_decide_eq_false_1 in Hcs_nz.
        destruct r' as [|r''];
          [exfalso; assert (Hcidx_eq : t_c - 1 = p_idx) by lia;
           unfold cseen, cand_v, cand_lit, cidx in Hcs_nz; rewrite Hcidx_eq in Hcs_nz;
           fold plit in Hcs_nz; change (Z.abs plit) with pv in Hcs_nz; lia |].
        iApply wp_block_nil.
        iApply (Kdel_int_elim cs_p cseen);      [done|]. iFrame "Hcseen".
        iApply (Kdel_int_elim cv_p cand_v);     [done|]. iFrame "Hcv".
        iApply (Kdel_int_elim clit_p cand_lit); [done|]. iFrame "Hclit".
        iApply Kseq_elim_normal. iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
        unfold I_tr, coreR. iExists cidx, pl_c, pv_c, false. iFrame "Hmod'"; iFrame.
        iPureIntro; unfold cidx; split; [reflexivity | lia].
    - unfold I_tr. iExists t_idx, 0, 0, false. iFrame "Hmod"; iFrame. iPureIntro.
      destruct (Z.to_nat (t_idx - p_idx)) as [|r0] eqn:Hrem0; [lia|].
      split; [reflexivity | lia].
  Qed.

  (** Sub-block 2d: Outer 1-UIP resolution loop `while (!done_uip)`: *)
  Local Lemma isp_wp_analyze_uip_loop (ρ : region) (ss : list Stmt) (K : Kpred)
      (this kp one_p zero_p ll_p al_p ccid_p skv_p tidx_p uip_p duip_p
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
    denoteModule inc_tu **
    one_p  |-> primR Tint 1$m (Vint 1) **
    zero_p |-> primR Tint 1$m (Vint 0) **
    ll_p   |-> primR Tint 1$m (Vint 1) **
    al_p   |-> primR Tint 1$m (Vint 0) **
    ccid_p |-> primR Tint 1$m (Vint confl_cid) **
    skv_p  |-> primR Tint 1$m (Vint 0) **
    tidx_p |-> primR Tint 1$m (Vint c1.(kc_trail_sz)) **
    uip_p  |-> primR Tint 1$m (Vint 0) **
    duip_p |-> primR Tbool 1$m (Vbool false) **
    this   |-> structR inc_cls 1$m **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
    kp     |-> structR kernel_cls 1$m **
    coreR kp 1 c1 **
    dbR   kp 1 db1 **
    kp ,, _field (Field kernel_cls (field_name.Id "bump_tick"%pstring))    |-> primR Tint 1$m (Vint h0.(kh_bump_tick)) **
    kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring))     |-> primR (Tptr Tint) 1$m (Vptr vseen_p) **
    kp ,, _field (Field kernel_cls (field_name.Id "var_activity"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr vact_p) **
    kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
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
       this   |-> structR inc_cls 1$m -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
       kp     |-> structR kernel_cls 1$m -*
       coreR kp 1 c1 -*
       dbR   kp 1 db1 -*
       kp ,, _field (Field kernel_cls (field_name.Id "bump_tick"%pstring))    |-> primR Tint 1$m (Vint tick_u) -*
       kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring))     |-> primR (Tptr Tint) 1$m (Vptr vseen_p) -*
       kp ,, _field (Field kernel_cls (field_name.Id "var_activity"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr vact_p) -*
       kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
       int_arrR 1 vseen_p  vs_u -*
       int_arrR 1 vact_p   vact_u -*
       int_arrR 1 learnt_p lb_u -*
       wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ (inc_analyze_s_uip :: ss) K.
  Proof.
    intros Hth Hlone Hlzero Hlll Hlal Hlcc Hlsk Hlti Hluip Hldu Hinv Hnu c1 db1 h0 N
           Hlvl_pos Hcid0 Huci0 Hpre0.
    pose proof (kinv_core F_orig kd1 Hinv) as Hcwf; fold c1 db1 in Hcwf.
    pose proof (kinv_heur F_orig kd1 Hinv) as Hhwf; fold c1 h0 N in Hhwf.
    pose proof (kinv_db   F_orig kd1 Hinv) as Hdbwf; fold c1 db1 N in Hdbwf.
    pose proof (cwf_vars_bnd _ _ Hcwf) as HN_b; fold N in HN_b.
    pose proof (cwf_lvl_bnd  _ _ Hcwf) as Hlvl_b; fold N in Hlvl_b.
    pose proof (cwf_tsz_bnd  _ _ Hcwf) as Htsz_b; fold N in Htsz_b.
    pose proof (cwf_len_vreason _ _ Hcwf) as Hlen_vr; fold N in Hlen_vr.
    pose proof (dbwf_cnt_bnd _ _ _ Hdbwf) as Hcnt_b.
    pose proof (dbwf_ccap_bnd _ _ _ Hdbwf) as Hcc_b.
    iIntros "(#Hmod & Hone & Hzero & Hll & Hal & Hccid & Hskv & Htidx & Huip & Hduip & Hst & Hk & Hkst & Hcore & Hdb & Hbump & Hps & Hpa & Hplr & Hlvs & Hla & Hllb & Hnext)".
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
         denoteModule inc_tu **
         one_p  |-> primR Tint 1$m (Vint 1) **
         zero_p |-> primR Tint 1$m (Vint 0) **
         ll_p   |-> primR Tint 1$m (Vint ll_c) **
         al_p   |-> primR Tint 1$m (Vint al_c) **
         ccid_p |-> primR Tint 1$m (Vint ccid_c) **
         skv_p  |-> primR Tint 1$m (Vint skv_c) **
         tidx_p |-> primR Tint 1$m (Vint tidx_c) **
         uip_p  |-> primR Tint 1$m (Vint uip_c) **
         duip_p |-> primR Tbool 1$m (Vbool duip) **
         this   |-> structR inc_cls 1$m **
         this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
         kp     |-> structR kernel_cls 1$m **
         coreR kp 1 c1 **
         dbR   kp 1 db1 **
         kp ,, _field (Field kernel_cls (field_name.Id "bump_tick"%pstring))    |-> primR Tint 1$m (Vint tick_c) **
         kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring))     |-> primR (Tptr Tint) 1$m (Vptr vseen_p) **
         kp ,, _field (Field kernel_cls (field_name.Id "var_activity"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr vact_p) **
         kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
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
            this   |-> structR inc_cls 1$m -*
            this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
            kp     |-> structR kernel_cls 1$m -*
            coreR kp 1 c1 -*
            dbR   kp 1 db1 -*
            kp ,, _field (Field kernel_cls (field_name.Id "bump_tick"%pstring))    |-> primR Tint 1$m (Vint tick_u) -*
            kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring))     |-> primR (Tptr Tint) 1$m (Vptr vseen_p) -*
            kp ,, _field (Field kernel_cls (field_name.Id "var_activity"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr vact_p) -*
            kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
            int_arrR 1 vseen_p  vs_u -*
            int_arrR 1 vact_p   vact_u -*
            int_arrR 1 learnt_p lb_u -*
            wp_block inc_tu ρ ss K))%I).
    unfold inc_analyze_s_uip.
    iApply (wp_block_while_fuel inc_tu _ _ _ _ _ I_uip (S (Z.to_nat c1.(kc_trail_sz)))
              with "[Hone Hzero Hll Hal Hccid Hskv Htidx Huip Hduip Hst Hk Hkst Hcore Hdb Hbump Hps Hpa Hplr Hlvs Hla Hllb Hnext]").
    - unfold I_uip.
      iDestruct 1 as (vs_c lb_c vact_c tick_c ll_c al_c ccid_c skv_c tidx_c uip_c duip
        [Htick_c [Hlva_c [Hibva_c [Hib_cc [Hib_sk Hdu_br]]]]])
        "(_ & Hone & Hzero & Hll & Hal & Hccid & Hskv & Htidx & Huip & Hduip & Hst & Hk & Hkst & Hcore & Hdb & Hbump & Hps & Hpa & Hplr & Hlvs & Hla & Hllb & Hnext)".
      destruct duip; [|lia].
      iStep (wp_cmp_not_local_bool _ "done_uip"%pstring duip_p 1 true) with "Hduip";
        [solve_local_inc |].
      iIntros (ft0 Hft0) "Hduip". iSplitR; [done|].
      iApply ("Hnext" $! vs_c lb_c vact_c tick_c ll_c al_c ccid_c skv_c tidx_c uip_c
                with "[%] Hone Hzero Hll Hal Hccid Hskv Htidx Huip Hduip Hst Hk Hkst Hcore Hdb Hbump Hps Hpa Hplr Hlvs Hla Hllb").
      exact (conj Htick_c (conj Hlva_c (conj Hibva_c Hdu_br))).
    - intros rem_u'. unfold I_uip.
      iDestruct 1 as (vs_c lb_c vact_c tick_c ll_c al_c ccid_c skv_c tidx_c uip_c duip
        [Htick_c [Hlva_c [Hibva_c [Hib_cc [Hib_sk Hdu_br]]]]])
        "(#Hmod' & Hone & Hzero & Hll & Hal & Hccid & Hskv & Htidx & Huip & Hduip & Hst & Hk & Hkst & Hcore & Hdb & Hbump & Hps & Hpa & Hplr & Hlvs & Hla & Hllb & Hnext)".
      iStep (wp_cmp_not_local_bool _ "done_uip"%pstring duip_p 1 duip) with "Hduip";
        [solve_local_inc |].
      iIntros (ft1 Hft1) "Hduip".
      destruct duip.
      + iExists false. iSplitR; [done|].
        iApply ("Hnext" $! vs_c lb_c vact_c tick_c ll_c al_c ccid_c skv_c tidx_c uip_c
                  with "[%] Hone Hzero Hll Hal Hccid Hskv Htidx Huip Hduip Hst Hk Hkst Hcore Hdb Hbump Hps Hpa Hplr Hlvs Hla Hllb").
        exact (conj Htick_c (conj Hlva_c (conj Hibva_c Hdu_br))).
      + destruct Hdu_br as [_ [Ht_rng [Ht_lt_rem [Huci_c Hpre_c]]]].
        iExists true. iSplitR; [done|].
        (* `int cur_lvl = k->level;` *)
        iEval (unfold coreR) in "Hcore".
        iDestruct "Hcore" as "(Hm & Hu & Hl & Hcore_rest)".
        iStep (wp_decl_k_field_int _ "cur_lvl"%pstring "level"%pstring)
          with "Hk Hst Hkst Hl"; [solve_local_inc|].
        iIntros (clvl_p) "Hk Hst Hkst Hl Hclvl".
        iAssert (coreR kp 1 c1) with "[Hm Hu Hl Hcore_rest]" as "Hcore"; [unfold coreR; iFrame|].
        match goal with
        | |- _ (wp_block inc_tu ?ρ_ub (Sif _ _ _ _ _ :: ?ss_after_scan) ?K_ubody) =>
          assert (Hafter_scan : forall (vs1 lb1 vact1 : list Z) (tick1 ll1 al1 : Z),
            0 <= tick1 <= 1000000001 ->
            Z.of_nat (length vact1) = N + 1 ->
            List.Forall (fun a => 0 <= a <= 1000000001) vact1 ->
            1 <= al1 ->
            UipCoreInv N c1 vs1 lb1 ll1 al1 tidx_c ->
            SatModel.entails (F_irred_of kd1)
              (active_seen_neg_lits c1 vs1 ++ z_slice lb1 1 (ll1 - 1)) ->
            denoteModule inc_tu **
            clvl_p |-> primR Tint 1$m (Vint c1.(kc_level)) **
            one_p  |-> primR Tint 1$m (Vint 1) **
            zero_p |-> primR Tint 1$m (Vint 0) **
            ll_p   |-> primR Tint 1$m (Vint ll1) **
            al_p   |-> primR Tint 1$m (Vint al1) **
            ccid_p |-> primR Tint 1$m (Vint ccid_c) **
            skv_p  |-> primR Tint 1$m (Vint skv_c) **
            tidx_p |-> primR Tint 1$m (Vint tidx_c) **
            uip_p  |-> primR Tint 1$m (Vint uip_c) **
            duip_p |-> primR Tbool 1$m (Vbool false) **
            this   |-> structR inc_cls 1$m **
            this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
            kp     |-> structR kernel_cls 1$m **
            coreR kp 1 c1 **
            dbR   kp 1 db1 **
            kp ,, _field (Field kernel_cls (field_name.Id "bump_tick"%pstring))    |-> primR Tint 1$m (Vint tick1) **
            kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring))     |-> primR (Tptr Tint) 1$m (Vptr vseen_p) **
            kp ,, _field (Field kernel_cls (field_name.Id "var_activity"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr vact_p) **
            kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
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
               this   |-> structR inc_cls 1$m -*
               this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
               kp     |-> structR kernel_cls 1$m -*
               coreR kp 1 c1 -*
               dbR   kp 1 db1 -*
               kp ,, _field (Field kernel_cls (field_name.Id "bump_tick"%pstring))    |-> primR Tint 1$m (Vint tick_u) -*
               kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring))     |-> primR (Tptr Tint) 1$m (Vptr vseen_p) -*
               kp ,, _field (Field kernel_cls (field_name.Id "var_activity"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr vact_p) -*
               kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
               int_arrR 1 vseen_p  vs_u -*
               int_arrR 1 vact_p   vact_u -*
               int_arrR 1 learnt_p lb_u -*
               wp_block inc_tu ρ ss K)
            |-- wp_block inc_tu ρ_ub ss_after_scan K_ubody)
        end.
        { intros vs1 lb1 vact1 tick1 ll1 al1 Htick1 Hlva1 Hibva1 Hal1 Huci1 Hent1.
          iIntros "(#Hmod' & Hclvl & Hone & Hzero & Hll & Hal & Hccid & Hskv & Htidx & Huip & Hduip & Hst & Hk & Hkst & Hcore & Hdb & Hbump & Hps & Hpa & Hplr & Hlvs & Hla & Hllb & Hnext)".
          pose proof (uci_at_bounds N c1 vs1 lb1 ll1 al1 tidx_c eq_refl (proj1 HN_b) Huci1) as Hal1_b.
          iApply (wp_decl_bool_const inc_tu); iIntros (ft_p) "Hft".
          iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]. iIntros (plit_p) "Hplit".
          iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]. iIntros (pv_p) "Hpv".
          iStep (isp_wp_analyze_uip_trail_scan _ _ _ this kp tidx_p ft_p plit_p pv_p clvl_p vseen_p
                    db1.(kdb_num_clauses) c1 vs1 lb1 ll1 al1 tidx_c)
            with "Hmod' Htidx Hft Hplit Hpv Hclvl Hst Hk Hkst Hcore Hps Hlvs";
            [solve_local_inc | solve_local_inc | solve_local_inc |
             solve_local_inc | solve_local_inc | solve_local_inc |
             exact Hcwf | exact (proj2 Ht_rng) | exact Hal1 | exact Huci1 |].
          iIntros (p_idx) "(%Hp_rng & %Hp_nz & %Hp_lvl & %Hp_lt) Htidx Hft Hplit Hpv Hclvl Hst Hk Hkst Hcore Hps Hlvs".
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
          iStep (wp_stmt_op_local_const inc_tu _ "at_level"%pstring Bsub _ _ al_p al1 1 al')
            with "Hal";
            [exact cadical_inc_tu_cpp17 | solve_local_inc |
             unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
             unfold al', int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
          iIntros "Hal".
          unfold coreR.
          iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hp & He & Hpv_f & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
          iStep (wp_stmt_k_bump_var _ "pivot_v"%pstring _ _ this kp pv_p vact_p 1 1 1 1 1 1 N pv tick1 vact1)
            with "Hmod' Hk Hst Hkst Hm Hbump Hpa Hla Hpv";
            [solve_local_inc | solve_local_inc | exact HN_b | exact Hpv_b | exact Htick1 | exact Hlva1 | exact Hibva1 |].
          iIntros (tick2 vact2) "(%Htick2 & %Hlva2 & %Hibva2) Hk Hst Hkst Hm Hbump Hpa Hla Hpv".
          assert (Hlk_vs_pv : vs1 !! Z.to_nat pv = Some (z_nth vs1 pv 0)) by (apply lookup_lt_z_nth; lia).
          iStep (wp_block_if_seq_r inc_tu _ _ _ _ _ _ (bool_decide (al' <= 0))
                    (al_p |-> primR Tint 1$m (Vint al')))
            with "Hal";
            [intros ?; apply wp_cmp_local_const;
               [solve_local_inc | unfold al', int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_0 | reflexivity] |].
          iSplit; iIntros (Hal_le0) "Hal".
          - apply bool_decide_eq_true_1 in Hal_le0.
            assert (Hal0_eq : al' = 0) by (unfold al' in *; lia).
            destruct (Hdone_br Hal0_eq) as [_ Hent_uip].
            assert (Hlk_lb0 : lb1 !! Z.to_nat 0 = Some (z_nth lb1 0 0)) by (apply lookup_lt_z_nth; lia).
            iStep (isp_wp_stmt_set_local_neg_var _ "uip_lit"%pstring "pivot_lit"%pstring _ _
                      uip_p plit_p 1 uip_c plit)
              with "Huip Hplit";
              [solve_local_inc | solve_local_inc |
               unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia |
               unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia |].
            iIntros "Huip Hplit".
            iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]. iIntros (zidx_p) "Hzidx".
            iStep (wp_stmt_set_k_arr_vars_inc _ "learnt_buf"%pstring "zidx"%pstring "uip_lit"%pstring)
              with "Hk Hst Hkst Hplr Hllb Hzidx Huip";
              [solve_local_inc | solve_local_inc | solve_local_inc | lia | exact Hlk_lb0 |].
            iIntros "Hk Hst Hkst Hplr Hllb Hzidx Huip".
            iStep (wp_stmt_set_k_arr_vars_inc _ "var_seen"%pstring "pivot_v"%pstring "zero"%pstring)
              with "Hk Hst Hkst Hps Hlvs Hpv Hzero";
              [solve_local_inc | solve_local_inc | solve_local_inc | lia | exact Hlk_vs_pv |].
            iIntros "Hk Hst Hkst Hps Hlvs Hpv Hzero".
            iStep (wp_stmt_set_local_bool inc_tu _ "done_uip"%pstring [] _ duip_p false true)
              with "Hduip";
              [exact cadical_inc_tu_cpp17 | solve_local_inc |].
            iIntros "Hduip".
            iApply wp_block_nil.
            iApply (Kdel_int_elim zidx_p 0); [done|]. iFrame "Hzidx".
            iApply Kseq_elim_normal. iApply wp_block_nil.
            iApply (Kdel_int_elim pv_p pv); [done|]. iFrame "Hpv".
            iApply (Kdel_int_elim plit_p plit); [done|]. iFrame "Hplit".
            iApply (Kdel_bool_elim ft_p true); [done|]. iFrame "Hft".
            iApply (Kdel_int_elim clvl_p c1.(kc_level)); [done|]. iFrame "Hclvl".
            iApply Kloop_elim_normal. iNext.
            unfold I_uip, coreR.
            iExists (<[Z.to_nat pv := 0]> vs1), (<[Z.to_nat 0 := -plit]> lb1), vact2,
                    tick2, ll1, al', ccid_c, skv_c, p_idx, (-plit), true.
            iFrame "Hmod'"; iFrame. iPureIntro.
            assert (Hvar_np : SatModel.lit_var (-plit) = pv) by (unfold pv, SatModel.lit_var; lia).
            rewrite Hvar_np.
            unfold al' in Hal0_eq; rewrite Hal0_eq in Huci_p.
            pose proof (uip_done_to_min_inv F_orig kd1 (<[Z.to_nat pv := 0]> vs1) lb1 ll1 p_idx (-plit)
                          Hinv Hv_np Huci_p Hent_uip) as Hmli_init.
            exact (conj Htick2 (conj Hlva2 (conj Hibva2 (conj Hib_cc (conj Hib_sk
                     (conj Hv_np (conj Hel_p (conj Hp_lvl Hmli_init)))))))).
          - apply bool_decide_eq_false_1 in Hal_le0.
            assert (Hal_ge1 : 1 <= al') by (unfold al' in *; lia).
            destruct (uip_pivot_to_scan_pre F_orig kd1 (<[Z.to_nat pv := 0]> vs1) lb1 ll1 al' p_idx plit
                        Hinv Hv_p Hal_ge1 Hent_np (Hcont_br Hal_ge1))
              as [Hib_rc Hpre_next]; fold c1 db1 pv in Hib_rc, Hpre_next.
            set (rcid := vreason_of_core c1 pv) in *.
            assert (Hlk_vr : c1.(l_vreason) !! Z.to_nat pv = Some rcid)
              by (unfold rcid, vreason_of_core; apply lookup_lt_z_nth; lia).
            iStep (wp_decl_k_arr_var _ "rcid"%pstring "var_reason"%pstring "pivot_v"%pstring)
              with "Hk Hst Hkst Hpr Hvreason Hpv";
              [discriminate | solve_local_inc | solve_local_inc | lia | exact Hlk_vr |].
            iIntros (rcid_p) "Hk Hst Hkst Hpr Hvreason Hpv Hrcid".
            iStep (wp_stmt_set_k_arr_vars_inc _ "var_seen"%pstring "pivot_v"%pstring "zero"%pstring)
              with "Hk Hst Hkst Hps Hlvs Hpv Hzero";
              [solve_local_inc | solve_local_inc | solve_local_inc | lia | exact Hlk_vs_pv |].
            iIntros "Hk Hst Hkst Hps Hlvs Hpv Hzero".
            iStep (wp_stmt_set_local_var inc_tu _ "skip_v"%pstring "pivot_v"%pstring _ _
                      skv_p pv_p 1 skv_c pv)
              with "Hskv Hpv";
              [exact cadical_inc_tu_cpp17 | solve_local_inc | solve_local_inc |].
            iIntros "Hskv Hpv".
            iStep (wp_stmt_set_local_var inc_tu _ "cur_cid"%pstring "rcid"%pstring [] _
                      ccid_p rcid_p 1 ccid_c rcid)
              with "Hccid Hrcid";
              [exact cadical_inc_tu_cpp17 | solve_local_inc | solve_local_inc |].
            iIntros "Hccid Hrcid".
            iApply wp_block_nil.
            iApply (Kdel_int_elim rcid_p rcid); [done|]. iFrame "Hrcid".
            iApply Kseq_elim_normal. iApply wp_block_nil.
            iApply (Kdel_int_elim pv_p pv); [done|]. iFrame "Hpv".
            iApply (Kdel_int_elim plit_p plit); [done|]. iFrame "Hplit".
            iApply (Kdel_bool_elim ft_p true); [done|]. iFrame "Hft".
            iApply (Kdel_int_elim clvl_p c1.(kc_level)); [done|]. iFrame "Hclvl".
            iApply Kloop_elim_normal. iNext.
            unfold I_uip, coreR.
            iExists (<[Z.to_nat pv := 0]> vs1), lb1, vact2,
                    tick2, ll1, al', rcid, pv, p_idx, uip_c, false.
            iFrame "Hmod'"; iFrame. iPureIntro.
            assert (Hib_pv : int_bound pv) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
            exact (conj Htick2 (conj Hlva2 (conj Hibva2 (conj Hib_rc (conj Hib_pv
                     (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia) (conj Huci_p Hpre_next))))))))). }
        iStep (wp_block_if_seq_r inc_tu _ _ _ _ _ _ (bool_decide (ccid_c >= 0))
                  (ccid_p |-> primR Tint 1$m (Vint ccid_c)))
          with "Hccid";
          [intros ?; apply wp_cmp_local_const;
             [solve_local_inc | exact Hib_cc | exact int_bound_0 | reflexivity] |].
        iSplit; iIntros (Hcc_ge0) "Hccid".
        * apply bool_decide_eq_true_1 in Hcc_ge0.
          iStep (isp_wp_analyze_uip_cl_scan _ _ this kp one_p ll_p al_p ccid_p skv_p clvl_p
                    vseen_p vact_p learnt_p F_orig kd1 vs_c lb_c vact_c tick_c ll_c al_c tidx_c ccid_c skv_c)
            with "Hmod' Hone Hll Hal Hccid Hskv Hclvl Hst Hk Hkst Hcore Hdb Hbump Hps Hpa Hplr Hlvs Hla Hllb";
            [solve_local_inc | solve_local_inc | solve_local_inc | solve_local_inc |
             solve_local_inc | solve_local_inc | solve_local_inc |
             exact Hinv | exact Hnu | exact Hlvl_pos | lia | exact Hib_sk |
             exact Htick_c | exact Hlva_c | exact Hibva_c | exact Huci_c | exact Hpre_c |].
          iIntros (vs1 lb1 vact1 tick1 ll1 al1) "(%Ht1 & %Hlv1 & %Hib1 & %Hal1 & %Huci1 & %Hent1) Hone Hll Hal Hccid Hskv Hclvl Hst Hk Hkst Hcore Hdb Hbump Hps Hpa Hplr Hlvs Hla Hllb".
          iApply Kseq_elim_normal.
          iApply (Hafter_scan vs1 lb1 vact1 tick1 ll1 al1 Ht1 Hlv1 Hib1 Hal1 Huci1 Hent1).
          iFrame "∗ #".
        * apply bool_decide_eq_false_1 in Hcc_ge0.
          iStep (isp_wp_analyze_uip_dec_scan _ _ this kp one_p ll_p al_p ccid_p skv_p clvl_p
                    vseen_p vact_p learnt_p F_orig kd1 vs_c lb_c vact_c tick_c ll_c al_c tidx_c ccid_c skv_c)
            with "Hmod' Hone Hll Hal Hccid Hskv Hclvl Hst Hk Hkst Hcore Hdb Hbump Hps Hpa Hplr Hlvs Hla Hllb";
            [solve_local_inc | solve_local_inc | solve_local_inc | solve_local_inc |
             solve_local_inc | solve_local_inc | solve_local_inc |
             exact Hinv | exact Hnu | exact Hlvl_pos | lia | exact Hib_sk |
             exact Htick_c | exact Hlva_c | exact Hibva_c | exact Huci_c | exact Hpre_c |].
          iIntros (vs1 lb1 vact1 tick1 ll1 al1) "(%Ht1 & %Hlv1 & %Hib1 & %Hal1 & %Huci1 & %Hent1) Hone Hll Hal Hccid Hskv Hclvl Hst Hk Hkst Hcore Hdb Hbump Hps Hpa Hplr Hlvs Hla Hllb".
          iApply Kseq_elim_normal.
          iApply (Hafter_scan vs1 lb1 vact1 tick1 ll1 al1 Ht1 Hlv1 Hib1 Hal1 Huci1 Hent1).
          iFrame "∗ #".
    - unfold I_uip.
      iExists h0.(l_vseen), h0.(l_learnt), h0.(l_vact),
              h0.(kh_bump_tick), 1, 0, confl_cid, 0, c1.(kc_trail_sz), 0, false.
      iFrame "Hmod"; iFrame. iPureIntro.
      assert (Hib_cid0 : int_bound confl_cid) by (unfold int_bound, MAX_ARENA_CAP in *; lia).
      exact (conj (hwf_bump_bnd _ _ Hhwf)
               (conj (hwf_len_vact _ _ Hhwf)
               (conj (hwf_ib_vact _ _ Hhwf)
               (conj Hib_cid0 (conj int_bound_0
                 (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia) (conj Huci0 Hpre0))))))))).
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** *** 3.4 Sub-Blocks 3-8: Minimization, Clear, `bt_lvl`, Stamp, Glue,     *)
  (**         and Learned-Clause / Unit-UIP Finish                            *)
  (* ------------------------------------------------------------------------ *)

  (** Sub-block 3: `while (read_j < learnt_len)` recursive minimization: *)
  Local Lemma isp_wp_analyze_minimize (ρ : region) (ss : list Stmt) (K : Kpred)
      (this kp zero_p ll_p wj_p rj_p vseen_p learnt_p : ptr)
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
    denoteModule inc_tu **
    zero_p |-> primR Tint 1$m (Vint 0) **
    ll_p   |-> primR Tint 1$m (Vint ll_u) **
    wj_p   |-> primR Tint 1$m (Vint 1) **
    rj_p   |-> primR Tint 1$m (Vint 1) **
    this   |-> structR inc_cls 1$m **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
    kp     |-> structR kernel_cls 1$m **
    coreR kp 1 kd1.(kd_core) **
    dbR   kp 1 kd1.(kd_db) **
    kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr vseen_p) **
    kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
    int_arrR 1 vseen_p  vs_u **
    int_arrR 1 learnt_p lb_u **
    (Forall (wj_min : Z) (vs_min lb_min : list Z),
       [| MinLoopInv F_orig kd1 uip_lit ll_u ll_u wj_min vs_min lb_min |] -*
       zero_p |-> primR Tint 1$m (Vint 0) -*
       ll_p   |-> primR Tint 1$m (Vint ll_u) -*
       wj_p   |-> primR Tint 1$m (Vint wj_min) -*
       rj_p   |-> primR Tint 1$m (Vint ll_u) -*
       this   |-> structR inc_cls 1$m -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
       kp     |-> structR kernel_cls 1$m -*
       coreR kp 1 kd1.(kd_core) -*
       dbR   kp 1 kd1.(kd_db) -*
       kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr vseen_p) -*
       kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
       int_arrR 1 vseen_p  vs_min -*
       int_arrR 1 learnt_p lb_min -*
       wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ (inc_analyze_s_minimize :: ss) K.
  Proof.
    intros Hth Hlzero Hlll Hlwj Hlrj Hinv Hnu Hmli0.
    set (c1  := kd1.(kd_core)) in *.
    set (db1 := kd1.(kd_db)) in *.
    set (N   := c1.(kc_max_var)) in *.
    pose proof (cwf_vars_bnd _ _ (kinv_core F_orig kd1 Hinv)) as HN_b; fold c1 N in HN_b.
    pose proof (mli_idx_b _ _ _ _ _ _ _ _ Hmli0) as Hll_u_b; fold c1 N in Hll_u_b.
    iIntros "(#Hmod & Hzero & Hll & Hwj & Hrj & Hst & Hk & Hkst & Hcore & Hdb & Hps & Hplr & Hlvs & Hllb & Hnext)".
    set (I_min := fun (rem_m : nat) =>
      (Exists (rj_c wj_c : Z) (vs_c lb_c : list Z),
         [| rj_c = ll_u - Z.of_nat rem_m /\
            MinLoopInv F_orig kd1 uip_lit ll_u rj_c wj_c vs_c lb_c |] **
         denoteModule inc_tu **
         zero_p |-> primR Tint 1$m (Vint 0) **
         ll_p   |-> primR Tint 1$m (Vint ll_u) **
         wj_p   |-> primR Tint 1$m (Vint wj_c) **
         rj_p   |-> primR Tint 1$m (Vint rj_c) **
         this   |-> structR inc_cls 1$m **
         this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
         kp     |-> structR kernel_cls 1$m **
         coreR kp 1 c1 **
         dbR   kp 1 db1 **
         kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr vseen_p) **
         kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
         int_arrR 1 vseen_p  vs_c **
         int_arrR 1 learnt_p lb_c **
         (Forall (wj_min : Z) (vs_min lb_min : list Z),
            [| MinLoopInv F_orig kd1 uip_lit ll_u ll_u wj_min vs_min lb_min |] -*
            zero_p |-> primR Tint 1$m (Vint 0) -*
            ll_p   |-> primR Tint 1$m (Vint ll_u) -*
            wj_p   |-> primR Tint 1$m (Vint wj_min) -*
            rj_p   |-> primR Tint 1$m (Vint ll_u) -*
            this   |-> structR inc_cls 1$m -*
            this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
            kp     |-> structR kernel_cls 1$m -*
            coreR kp 1 c1 -*
            dbR   kp 1 db1 -*
            kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr vseen_p) -*
            kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
            int_arrR 1 vseen_p  vs_min -*
            int_arrR 1 learnt_p lb_min -*
            wp_block inc_tu ρ ss K))%I).
    unfold inc_analyze_s_minimize.
    iApply (wp_block_while_fuel inc_tu _ _ _ _ _ I_min (Z.to_nat (ll_u - 1))
              with "[Hzero Hll Hwj Hrj Hst Hk Hkst Hcore Hdb Hps Hplr Hlvs Hllb Hnext]").
    - unfold I_min.
      iDestruct 1 as (rj_c wj_c vs_c lb_c [Hrj_eq Hmli_c])
        "(_ & Hzero & Hll & Hwj & Hrj & Hst & Hk & Hkst & Hcore & Hdb & Hps & Hplr & Hlvs & Hllb & Hnext)".
      replace rj_c with ll_u in * by lia.
      iStep (wp_cmp_locals inc_tu _ Blt "read_j"%pstring "learnt_len"%pstring rj_p ll_p 1 1 ll_u ll_u false)
        with "Hrj Hll";
        [solve_local_inc | solve_local_inc |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia | solve_cmp |].
      iIntros (ft0 Hft0) "[Hrj Hll]". iSplitR; [done|].
      iApply ("Hnext" $! wj_c vs_c lb_c with "[%] Hzero Hll Hwj Hrj Hst Hk Hkst Hcore Hdb Hps Hplr Hlvs Hllb").
      exact Hmli_c.
    - intros rem_m'. unfold I_min.
      iDestruct 1 as (rj_c wj_c vs_c lb_c [Hrj_eq Hmli_c])
        "(#Hmod' & Hzero & Hll & Hwj & Hrj & Hst & Hk & Hkst & Hcore & Hdb & Hps & Hplr & Hlvs & Hllb & Hnext)".
      pose proof (mli_idx_b  _ _ _ _ _ _ _ _ Hmli_c) as Hidx_c; fold c1 N in Hidx_c.
      pose proof (mli_len_vs _ _ _ _ _ _ _ _ Hmli_c) as Hlvs_c; fold c1 N in Hlvs_c.
      pose proof (mli_ib_vs  _ _ _ _ _ _ _ _ Hmli_c) as Hibvs_c.
      pose proof (mli_len_lb _ _ _ _ _ _ _ _ Hmli_c) as Hllb_c; fold c1 N in Hllb_c.
      assert (Hrj_lt : rj_c < ll_u) by lia.
      destruct (min_inv_elem_props F_orig kd1 uip_lit ll_u rj_c wj_c vs_c lb_c Hmli_c Hrj_lt)
        as [_ [Hv_lit _]]; fold c1 N in Hv_lit.
      set (lit := z_nth lb_c rj_c 0) in *.
      assert (Hlk_lit : lb_c !! Z.to_nat rj_c = Some lit) by (unfold lit; apply lookup_lt_z_nth; lia).
      iStep (wp_cmp_locals inc_tu _ Blt "read_j"%pstring "learnt_len"%pstring rj_p ll_p 1 1 rj_c ll_u true)
        with "Hrj Hll";
        [solve_local_inc | solve_local_inc |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia | solve_cmp |].
      iIntros (ft1 Hft1) "[Hrj Hll]". iExists true. iSplitR; [done|].
      iStep (wp_decl_k_arr_var _ "lit"%pstring "learnt_buf"%pstring "read_j"%pstring)
        with "Hk Hst Hkst Hplr Hllb Hrj";
        [discriminate | solve_local_inc | solve_local_inc | lia | exact Hlk_lit |].
      iIntros (lit_p) "Hk Hst Hkst Hplr Hllb Hrj Hlit".
      iStep (wp_decl_k_lit_redundant _ "red"%pstring "lit"%pstring _ _
                this kp lit_p vseen_p 1 1 1 1 1 1 1 1 F_orig kd1 vs_c lit)
        with "Hmod' Hk Hst Hkst Hcore Hdb Hps Hlvs Hlit";
        [discriminate | solve_local_inc | solve_local_inc |
         exact Hinv | exact Hnu | exact Hlvs_c | exact Hibvs_c | exact Hv_lit |].
      iIntros (red_p red_b Hred_spec) "Hk Hst Hkst Hcore Hdb Hps Hlvs Hlit Hred".
      iStep (wp_block_if_seq_r inc_tu _ _ _ _ _ _ (negb red_b)
                (red_p |-> primR Tbool 1$m (Vbool red_b)))
        with "Hred";
        [intros ?; apply wp_cmp_not_local_bool; solve_local_inc |].
      iSplit; iIntros (Hneg_red) "Hred".
      + destruct red_b; [discriminate|].
        pose proof (min_inv_keep F_orig kd1 uip_lit ll_u rj_c wj_c vs_c lb_c Hmli_c Hrj_lt) as Hmli_n.
        assert (Hlk_wj : lb_c !! Z.to_nat wj_c = Some (z_nth lb_c wj_c 0)) by (apply lookup_lt_z_nth; lia).
        iStep (wp_stmt_set_k_arr_vars_inc _ "learnt_buf"%pstring "write_j"%pstring "lit"%pstring)
          with "Hk Hst Hkst Hplr Hllb Hwj Hlit";
          [solve_local_inc | solve_local_inc | solve_local_inc | lia | exact Hlk_wj |].
        iIntros "Hk Hst Hkst Hplr Hllb Hwj Hlit".
        iStep (wp_stmt_op_local_const inc_tu _ "write_j"%pstring Badd [] _ wj_p wj_c 1 (wj_c + 1))
          with "Hwj";
          [exact cadical_inc_tu_cpp17 | solve_local_inc |
           unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
           unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
        iIntros "Hwj".
        iApply wp_block_nil. iApply Kseq_elim_normal.
        iStep (wp_stmt_op_local_const inc_tu _ "read_j"%pstring Badd [] _ rj_p rj_c 1 (rj_c + 1))
          with "Hrj";
          [exact cadical_inc_tu_cpp17 | solve_local_inc |
           unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
           unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
        iIntros "Hrj". iApply wp_block_nil.
        iApply (Kdel_bool_elim red_p false); [done|]. iFrame "Hred".
        iApply (Kdel_int_elim lit_p lit); [done|]. iFrame "Hlit".
        iApply Kloop_elim_normal. iNext.
        unfold I_min. iExists (rj_c + 1), (wj_c + 1), vs_c, (<[Z.to_nat wj_c := lit]> lb_c).
        iFrame "Hmod'"; iFrame. iPureIntro; split; [lia | exact Hmli_n].
      + destruct red_b; [|discriminate].
        destruct (Hred_spec eq_refl) as [Hrc_bnd [Hrc_g Hrc_all]].
        pose proof (min_inv_drop F_orig kd1 uip_lit ll_u rj_c wj_c vs_c lb_c
                      Hinv Hnu Hmli_c Hrj_lt Hrc_bnd Hrc_g Hrc_all) as Hmli_n.
        set (rv := Z.abs lit).
        pose proof (CdclModel.valid_lit_n_var _ _ Hv_lit) as Hrv_b;
          change (SatModel.lit_var lit) with rv in Hrv_b, Hmli_n.
        assert (Hlit_abs : -2147483647 <= lit <= 2147483647)
          by (unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia).
        assert (Hlk_rv : vs_c !! Z.to_nat rv = Some (z_nth vs_c rv 0)) by (apply lookup_lt_z_nth; lia).
        iStep (wp_decl_k_abs_lit _ "rv"%pstring "lit"%pstring)
          with "Hmod' Hk Hst Hkst Hlit";
          [discriminate | solve_local_inc | solve_local_inc | exact Hlit_abs |].
        iIntros (rv_p) "Hk Hst Hkst Hlit Hrv".
        iStep (wp_stmt_set_k_arr_vars_inc _ "var_seen"%pstring "rv"%pstring "zero"%pstring)
          with "Hk Hst Hkst Hps Hlvs Hrv Hzero";
          [solve_local_inc | solve_local_inc | solve_local_inc | lia | exact Hlk_rv |].
        iIntros "Hk Hst Hkst Hps Hlvs Hrv Hzero".
        iApply wp_block_nil.
        iApply (Kdel_int_elim rv_p rv); [done|]. iFrame "Hrv".
        iApply Kseq_elim_normal.
        iStep (wp_stmt_op_local_const inc_tu _ "read_j"%pstring Badd [] _ rj_p rj_c 1 (rj_c + 1))
          with "Hrj";
          [exact cadical_inc_tu_cpp17 | solve_local_inc |
           unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
           unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
        iIntros "Hrj". iApply wp_block_nil.
        iApply (Kdel_bool_elim red_p true); [done|]. iFrame "Hred".
        iApply (Kdel_int_elim lit_p lit); [done|]. iFrame "Hlit".
        iApply Kloop_elim_normal. iNext.
        unfold I_min. iExists (rj_c + 1), wj_c, (<[Z.to_nat rv := 0]> vs_c), lb_c.
        iFrame "Hmod'"; iFrame. iPureIntro; split; [lia | exact Hmli_n].
    - unfold I_min. iExists 1, 1, vs_u, lb_u. iFrame "Hmod"; iFrame.
      iPureIntro; split; [lia | exact Hmli0].
  Qed.

  (** Sub-block 4: `while (clr_j < learnt_len)` clearing remaining `var_seen`: *)
  Local Lemma isp_wp_analyze_clear (ρ : region) (ss : list Stmt) (K : Kpred)
      (this kp zero_p ll_p cj_p vseen_p learnt_p : ptr)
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
    denoteModule inc_tu **
    zero_p |-> primR Tint 1$m (Vint 0) **
    ll_p   |-> primR Tint 1$m (Vint ll') **
    cj_p   |-> primR Tint 1$m (Vint 1) **
    this   |-> structR inc_cls 1$m **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
    kp     |-> structR kernel_cls 1$m **
    kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr vseen_p) **
    kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
    int_arrR 1 vseen_p  vs_min **
    int_arrR 1 learnt_p lb_min **
    (Forall vs_fin : list Z,
       [| Z.of_nat (length vs_fin) = N + 1 /\
          List.Forall (eq 0) vs_fin |] -*
       zero_p |-> primR Tint 1$m (Vint 0) -*
       ll_p   |-> primR Tint 1$m (Vint ll') -*
       cj_p   |-> primR Tint 1$m (Vint ll') -*
       this   |-> structR inc_cls 1$m -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
       kp     |-> structR kernel_cls 1$m -*
       kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr vseen_p) -*
       kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
       int_arrR 1 vseen_p  vs_fin -*
       int_arrR 1 learnt_p lb_min -*
       wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ (inc_analyze_s_clear :: ss) K.
  Proof.
    intros Hth Hlzero Hlll Hlcj HN_b Hll_b Hlvs0 Hvs0 Hibvs0 Hllb0 Hval_sl Hseen_iff.
    iIntros "(#Hmod & Hzero & Hll & Hcj & Hst & Hk & Hkst & Hps & Hplr & Hlvs & Hllb & Hnext)".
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
         denoteModule inc_tu **
         zero_p |-> primR Tint 1$m (Vint 0) **
         ll_p   |-> primR Tint 1$m (Vint ll') **
         cj_p   |-> primR Tint 1$m (Vint cj) **
         this   |-> structR inc_cls 1$m **
         this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
         kp     |-> structR kernel_cls 1$m **
         kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr vseen_p) **
         kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
         int_arrR 1 vseen_p  vs_c **
         int_arrR 1 learnt_p lb_min **
         (Forall vs_fin : list Z,
            [| Z.of_nat (length vs_fin) = N + 1 /\
               List.Forall (eq 0) vs_fin |] -*
            zero_p |-> primR Tint 1$m (Vint 0) -*
            ll_p   |-> primR Tint 1$m (Vint ll') -*
            cj_p   |-> primR Tint 1$m (Vint ll') -*
            this   |-> structR inc_cls 1$m -*
            this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
            kp     |-> structR kernel_cls 1$m -*
            kp ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring))   |-> primR (Tptr Tint) 1$m (Vptr vseen_p) -*
            kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
            int_arrR 1 vseen_p  vs_fin -*
            int_arrR 1 learnt_p lb_min -*
            wp_block inc_tu ρ ss K))%I).
    unfold inc_analyze_s_clear.
    iApply (wp_block_while_fuel inc_tu _ _ _ _ _ I_clr (Z.to_nat (ll' - 1))
              with "[Hzero Hll Hcj Hst Hk Hkst Hps Hplr Hlvs Hllb Hnext]").
    - unfold I_clr.
      iDestruct 1 as (cj vs_c [Hcj_eq [Hcj_b [Hlvs_c [Hvs0_c [Hib_c [Hsub_c Hclr_c]]]]]])
        "(_ & Hzero & Hll & Hcj & Hst & Hk & Hkst & Hps & Hplr & Hlvs & Hllb & Hnext)".
      replace cj with ll' in * by lia.
      iStep (wp_cmp_locals inc_tu _ Blt "clr_j"%pstring "learnt_len"%pstring cj_p ll_p 1 1 ll' ll' false)
        with "Hcj Hll";
        [solve_local_inc | solve_local_inc |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia | solve_cmp |].
      iIntros (ft0 Hft0) "[Hcj Hll]". iSplitR; [done|].
      pose proof (clear_vseen_all_zero N ll' vs_min vs_c lb_min
                    (proj1 HN_b) Hll_b Hlvs_c Hllb0 Hvs0_c Hseen_iff Hsub_c Hclr_c) as Hall0.
      iApply ("Hnext" $! vs_c with "[%] Hzero Hll Hcj Hst Hk Hkst Hps Hplr Hlvs Hllb").
      exact (conj Hlvs_c Hall0).
    - intros rem_c'. unfold I_clr.
      iDestruct 1 as (cj vs_c [Hcj_eq [Hcj_b [Hlvs_c [Hvs0_c [Hib_c [Hsub_c Hclr_c]]]]]])
        "(#Hmod' & Hzero & Hll & Hcj & Hst & Hk & Hkst & Hps & Hplr & Hlvs & Hllb & Hnext)".
      assert (Hcj_lt : 1 <= cj < ll') by lia.
      set (clit := z_nth lb_min cj 0).
      assert (Hlk_clit : lb_min !! Z.to_nat cj = Some clit) by (unfold clit; apply lookup_lt_z_nth; lia).
      assert (Hin_clit : In clit (z_slice lb_min 1 (ll' - 1))).
      { apply (lookup_in_z_slice lb_min 1 (ll' - 1) (cj - 1) clit); [lia | lia |].
        replace (1 + (cj - 1)) with cj by lia; exact Hlk_clit. }
      pose proof Hval_sl as Hval_f; rewrite List.Forall_forall in Hval_f.
      pose proof (Hval_f clit Hin_clit) as Hv_clit.
      set (cv := Z.abs clit).
      pose proof (CdclModel.valid_lit_n_var _ _ Hv_clit) as Hcv_b;
        change (SatModel.lit_var clit) with cv in Hcv_b.
      assert (Hclit_abs : -2147483647 <= clit <= 2147483647)
        by (unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia).
      assert (Hlk_cv : vs_c !! Z.to_nat cv = Some (z_nth vs_c cv 0)) by (apply lookup_lt_z_nth; lia).
      iStep (wp_cmp_locals inc_tu _ Blt "clr_j"%pstring "learnt_len"%pstring cj_p ll_p 1 1 cj ll' true)
        with "Hcj Hll";
        [solve_local_inc | solve_local_inc |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia | solve_cmp |].
      iIntros (ft1 Hft1) "[Hcj Hll]". iExists true. iSplitR; [done|].
      iStep (wp_decl_k_arr_var _ "clit"%pstring "learnt_buf"%pstring "clr_j"%pstring)
        with "Hk Hst Hkst Hplr Hllb Hcj";
        [discriminate | solve_local_inc | solve_local_inc | lia | exact Hlk_clit |].
      iIntros (clit_p) "Hk Hst Hkst Hplr Hllb Hcj Hclit".
      iStep (wp_decl_k_abs_lit _ "cv"%pstring "clit"%pstring)
        with "Hmod' Hk Hst Hkst Hclit";
        [discriminate | solve_local_inc | solve_local_inc | exact Hclit_abs |].
      iIntros (cv_p) "Hk Hst Hkst Hclit Hcv".
      iStep (wp_stmt_set_k_arr_vars_inc _ "var_seen"%pstring "cv"%pstring "zero"%pstring)
        with "Hk Hst Hkst Hps Hlvs Hcv Hzero";
        [solve_local_inc | solve_local_inc | solve_local_inc | lia | exact Hlk_cv |].
      iIntros "Hk Hst Hkst Hps Hlvs Hcv Hzero".
      iStep (wp_stmt_op_local_const inc_tu _ "clr_j"%pstring Badd [] _ cj_p cj 1 (cj + 1))
        with "Hcj";
        [exact cadical_inc_tu_cpp17 | solve_local_inc |
         unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
         unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
      iIntros "Hcj". iApply wp_block_nil.
      iApply (Kdel_int_elim cv_p cv); [done|]. iFrame "Hcv".
      iApply (Kdel_int_elim clit_p clit); [done|]. iFrame "Hclit".
      iApply Kloop_elim_normal. iNext.
      unfold I_clr. iExists (cj + 1), (<[Z.to_nat cv := 0]> vs_c).
      iFrame "Hmod'"; iFrame. iPureIntro.
      split; [lia | split; [lia | split; [rewrite length_insert; exact Hlvs_c | split]]].
      + rewrite z_nth_insert_ne; [exact Hvs0_c | lia..].
      + split; [apply Forall_insert_Z; [exact Hib_c | exact int_bound_0] | split].
        * intros v Hv Hnz'.
          destruct (Z.eq_dec v cv) as [-> | Hne];
            [rewrite z_nth_insert_eq in Hnz'; [congruence | lia] |
             rewrite z_nth_insert_ne in Hnz'; [exact (Hsub_c v Hv Hnz') | lia..]].
        * intros j Hj.
          set (vj := SatModel.lit_var (z_nth lb_min j 0)).
          assert (Hvj_ge0 : 0 <= vj) by (unfold vj, SatModel.lit_var; lia).
          destruct (Z.eq_dec vj cv) as [-> | Hne_v].
          -- apply z_nth_insert_eq; lia.
          -- assert (Hj_ne : j <> cj)
               by (intros ->; apply Hne_v; unfold vj, cv, clit, SatModel.lit_var; reflexivity).
             rewrite z_nth_insert_ne; [exact (Hclr_c j ltac:(lia)) | lia..].
    - unfold I_clr. iExists 1, vs_min. iFrame "Hmod"; iFrame. iPureIntro.
      exact (conj ltac:(lia) (conj ltac:(lia) (conj Hlvs0 (conj Hvs0
               (conj Hibvs0 (conj (fun _ _ H => H) (fun j Hj => ltac:(lia)))))))).
  Qed.

  (** Sub-block 5: `bt_lvl` calculation & index-1 swap (`if (learnt_len >= 2)`): *)
  Local Lemma isp_wp_analyze_bt_lvl (ρ : region) (ss : list Stmt) (K : Kpred)
      (this kp ll_p btl_p learnt_p : ptr)
      (F_orig : SatModel.cnf) (kd1 : KernelData)
      (uip_lit ll' : Z) (lb_sh : list Z) :
    _this ρ = this ->
    _local ρ "learnt_len"%pstring = ll_p ->
    _local ρ "bt_lvl"%pstring = btl_p ->
    KernelInv F_orig kd1 ->
    let c1 := kd1.(kd_core) in
    let N  := c1.(kc_max_var) in
    1 <= c1.(kc_level) ->
    1 <= ll' <= N ->
    Z.of_nat (length lb_sh) = N + 2 ->
    List.Forall int_bound lb_sh ->
    z_nth lb_sh 0 0 = uip_lit ->
    List.Forall (fun l =>
      CdclModel.valid_lit_n N l /\
      elim_of_core c1 (SatModel.lit_var l) = false /\
      assign_of_core c1 l = -1 /\
      0 < vlevel_of_core c1 (SatModel.lit_var l) < c1.(kc_level))
      (z_slice lb_sh 1 (ll' - 1)) ->
    SatModel.entails (F_irred_of kd1) (uip_lit :: z_slice lb_sh 1 (ll' - 1)) ->
    denoteModule inc_tu **
    ll_p  |-> primR Tint 1$m (Vint ll') **
    btl_p |-> primR Tint 1$m (Vint 0) **
    this  |-> structR inc_cls 1$m **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
    kp    |-> structR kernel_cls 1$m **
    coreR kp 1 c1 **
    kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
    int_arrR 1 learnt_p lb_sh **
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
       this  |-> structR inc_cls 1$m -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
       kp    |-> structR kernel_cls 1$m -*
       coreR kp 1 c1 -*
       kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
       int_arrR 1 learnt_p lb_fin -*
       wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ (inc_analyze_s_bt_lvl :: ss) K.
  Proof.
    intros Hth Hlll Hlbtl Hinv c1 N Hlvl_pos Hll_b Hllb Hib_lb Hlb0 Hwf_sl Hent_sh.
    pose proof (kinv_core F_orig kd1 Hinv) as Hcwf; fold c1 in Hcwf.
    pose proof (cwf_vars_bnd _ _ Hcwf) as HN_b; fold N in HN_b.
    pose proof (cwf_lvl_bnd _ _ Hcwf) as Hlvl_b; fold N in Hlvl_b.
    pose proof (cwf_len_vlevel _ _ Hcwf) as Hlen_vl; fold N in Hlen_vl.
    assert (Hi_sl : forall i : Z, 1 <= i < ll' -> CdclModel.valid_lit_n N (z_nth lb_sh i 0)).
    { intros i Hi.
      assert (Hin_i : In (z_nth lb_sh i 0) (z_slice lb_sh 1 (ll' - 1))).
      { apply (lookup_in_z_slice lb_sh 1 (ll' - 1) (i - 1)); [lia | lia |].
        replace (1 + (i - 1)) with i by lia; apply lookup_lt_z_nth; lia. }
      pose proof Hwf_sl as Hwf_f; rewrite List.Forall_forall in Hwf_f.
      exact (proj1 (Hwf_f _ Hin_i)). }
    iIntros "(#Hmod & Hll & Hbtl & Hst & Hk & Hkst & Hcore & Hplr & Hllb & Hnext)".
    unfold inc_analyze_s_bt_lvl.
    iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (ll' >= 2))
              (ll_p |-> primR Tint 1$m (Vint ll')))
      with "Hll";
      [intros ?; apply wp_cmp_local_const;
         [solve_local_inc | unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_2 | reflexivity] |].
    iSplit; iIntros (Hge2) "Hll".
    - apply bool_decide_eq_true_1 in Hge2.
      set (flit := z_nth lb_sh 1 0).
      assert (Hlk_flit : lb_sh !! Z.to_nat 1 = Some flit) by (unfold flit; apply lookup_lt_z_nth; lia).
      pose proof (Hi_sl 1 ltac:(lia)) as Hv_flit; fold flit in Hv_flit.
      set (fv := Z.abs flit).
      pose proof (CdclModel.valid_lit_n_var _ _ Hv_flit) as Hfv_b;
        change (SatModel.lit_var flit) with fv in Hfv_b.
      assert (Hflit_abs : -2147483647 <= flit <= 2147483647)
        by (unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia).
      set (flvl := z_nth c1.(l_vlevel) fv 0).
      assert (Hlk_flvl : c1.(l_vlevel) !! Z.to_nat fv = Some flvl) by (apply lookup_lt_z_nth; lia).
      assert (Hflvl_eq : flvl = vlevel_of_core c1 (SatModel.lit_var flit)).
      { change (SatModel.lit_var flit) with fv; unfold vlevel_of_core; fold N flvl.
        replace ((1 <=? fv) && (fv <=? N)) with true by lia; reflexivity. }
      unfold coreR.
      iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
      iApply (wp_decl_int_const inc_tu); [exact int_bound_1|]. iIntros (idx1_p) "Hidx1".
      iApply (wp_decl_int_const inc_tu); [exact int_bound_1|]. iIntros (bidx_p) "Hbidx".
      iStep (wp_decl_k_arr_var _ "first_lit"%pstring "learnt_buf"%pstring "idx1"%pstring)
        with "Hk Hst Hkst Hplr Hllb Hidx1";
        [discriminate | solve_local_inc | solve_local_inc | lia | exact Hlk_flit |].
      iIntros (flit_p) "Hk Hst Hkst Hplr Hllb Hidx1 Hflit".
      iStep (wp_decl_k_abs_lit _ "first_v"%pstring "first_lit"%pstring)
        with "Hmod Hk Hst Hkst Hflit";
        [discriminate | solve_local_inc | solve_local_inc | exact Hflit_abs |].
      iIntros (fv_p) "Hk Hst Hkst Hflit Hfv".
      iStep (isp_wp_stmt_set_local_k_arr _ "bt_lvl"%pstring "var_level"%pstring "first_v"%pstring)
        with "Hk Hst Hkst Hpl Hvlevel Hbtl Hfv";
        [solve_local_inc | solve_local_inc | solve_local_inc | lia | exact Hlk_flvl |].
      iIntros "Hk Hst Hkst Hpl Hvlevel Hbtl Hfv".
      iApply (wp_decl_int_const inc_tu); [exact int_bound_2|]. iIntros (j_p) "Hj".
      set (I_bt := fun (rem_j : nat) =>
        (Exists (j best_idx bt_c : Z),
           [| j = ll' - Z.of_nat rem_j /\
              2 <= j <= ll' /\
              1 <= best_idx < j /\
              bt_c = vlevel_of_core c1 (SatModel.lit_var (z_nth lb_sh best_idx 0)) /\
              (forall i : Z, 1 <= i < j ->
                 vlevel_of_core c1 (SatModel.lit_var (z_nth lb_sh i 0)) <= bt_c) |] **
           denoteModule inc_tu **
           j_p    |-> primR Tint 1$m (Vint j) **
           fv_p   |-> primR Tint 1$m (Vint fv) **
           flit_p |-> primR Tint 1$m (Vint flit) **
           bidx_p |-> primR Tint 1$m (Vint best_idx) **
           idx1_p |-> primR Tint 1$m (Vint 1) **
           ll_p   |-> primR Tint 1$m (Vint ll') **
           btl_p  |-> primR Tint 1$m (Vint bt_c) **
           this   |-> structR inc_cls 1$m **
           this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
           kp     |-> structR kernel_cls 1$m **
           coreR kp 1 c1 **
           kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
           int_arrR 1 learnt_p lb_sh **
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
              this  |-> structR inc_cls 1$m -*
              this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
              kp    |-> structR kernel_cls 1$m -*
              coreR kp 1 c1 -*
              kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
              int_arrR 1 learnt_p lb_fin -*
              wp_block inc_tu ρ ss K))%I).
      iApply (wp_block_while_fuel inc_tu _ _ _ _ _ I_bt (Z.to_nat (ll' - 2))
                with "[Hj Hfv Hflit Hbidx Hidx1 Hll Hbtl Hst Hk Hkst Hm Hu Hl Hts Hp He Hpv Hpl Hpt Hpr Hpp Hpe Hptr Hpc Hvals Hvlevel Hvtrail Hvreason Hvphase Hvelim Htrail Hctrl Hplr Hllb Hnext]").
      + unfold I_bt.
        iDestruct 1 as (j best_idx bt_c [Hj_eq [Hj_b [Hbidx_b [Hbt_eq Hbt_max]]]])
          "(_ & Hj & Hfv & Hflit & Hbidx & Hidx1 & Hll & Hbtl & Hst & Hk & Hkst & Hcore & Hplr & Hllb & Hnext)".
        replace j with ll' in * by lia.
        iStep (wp_cmp_locals inc_tu _ Blt "j"%pstring "learnt_len"%pstring j_p ll_p 1 1 ll' ll' false)
          with "Hj Hll";
          [solve_local_inc | solve_local_inc |
           unfold int_bound, MAX_KERNEL_VARS in *; lia |
           unfold int_bound, MAX_KERNEL_VARS in *; lia | solve_cmp |].
        iIntros (ft0 Hft0) "[Hj Hll]". iSplitR; [done|].
        iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (best_idx <> 1))
                  (bidx_p |-> primR Tint 1$m (Vint best_idx)))
          with "Hbidx";
          [intros ?; apply wp_cmp_local_const;
             [solve_local_inc | unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 | reflexivity] |].
        iSplit; iIntros (Hb_ne1) "Hbidx".
        * apply bool_decide_eq_true_1 in Hb_ne1.
          set (blit := z_nth lb_sh best_idx 0).
          assert (Hlk_blit : lb_sh !! Z.to_nat best_idx = Some blit) by (unfold blit; apply lookup_lt_z_nth; lia).
          assert (Hlk_blit_post : (<[Z.to_nat 1 := blit]> lb_sh) !! Z.to_nat best_idx = Some blit)
            by (rewrite list_lookup_insert_ne; [exact Hlk_blit | lia]).
          iStep (wp_decl_k_arr_var _ "tmp"%pstring "learnt_buf"%pstring "idx1"%pstring)
            with "Hk Hst Hkst Hplr Hllb Hidx1";
            [discriminate | solve_local_inc | solve_local_inc | lia | exact Hlk_flit |].
          iIntros (tmp_p) "Hk Hst Hkst Hplr Hllb Hidx1 Htmp".
          iStep (wp_decl_k_arr_var _ "best_lit"%pstring "learnt_buf"%pstring "best_idx"%pstring)
            with "Hk Hst Hkst Hplr Hllb Hbidx";
            [discriminate | solve_local_inc | solve_local_inc | lia | exact Hlk_blit |].
          iIntros (blit_p) "Hk Hst Hkst Hplr Hllb Hbidx Hblit".
          iStep (wp_stmt_set_k_arr_vars_inc _ "learnt_buf"%pstring "idx1"%pstring "best_lit"%pstring)
            with "Hk Hst Hkst Hplr Hllb Hidx1 Hblit";
            [solve_local_inc | solve_local_inc | solve_local_inc | lia | exact Hlk_flit |].
          iIntros "Hk Hst Hkst Hplr Hllb Hidx1 Hblit".
          iStep (wp_stmt_set_k_arr_vars_inc _ "learnt_buf"%pstring "best_idx"%pstring "tmp"%pstring)
            with "Hk Hst Hkst Hplr Hllb Hbidx Htmp";
            [solve_local_inc | solve_local_inc | solve_local_inc | lia | exact Hlk_blit_post |].
          iIntros "Hk Hst Hkst Hplr Hllb Hbidx Htmp".
          iApply wp_block_nil.
          iApply (Kdel_int_elim blit_p blit); [done|]. iFrame "Hblit".
          iApply (Kdel_int_elim tmp_p flit); [done|]. iFrame "Htmp".
          iApply Kseq_elim_normal. iApply wp_block_nil.
          iApply (Kdel_int_elim j_p ll'); [done|]. iFrame "Hj".
          iApply (Kdel_int_elim fv_p fv); [done|]. iFrame "Hfv".
          iApply (Kdel_int_elim flit_p flit); [done|]. iFrame "Hflit".
          iApply (Kdel_int_elim bidx_p best_idx); [done|]. iFrame "Hbidx".
          iApply (Kdel_int_elim idx1_p 1); [done|]. iFrame "Hidx1".
          iApply Kseq_elim_normal.
          set (lb_sw := <[Z.to_nat best_idx := flit]> (<[1%nat := blit]> lb_sh)).
          pose proof (bt_lvl_swap_props F_orig kd1 uip_lit ll' bt_c lb_sh lb_sw
                        Hlvl_pos Hll_b Hllb Hib_lb Hlb0 Hwf_sl Hent_sh
                        (or_intror (conj (Z.ge_le _ _ Hge2) (ex_intro _ best_idx
                          (conj Hbidx_b (conj Hbt_eq (conj Hbt_max (or_intror eq_refl))))))))
            as Hsw_props.
          iEval (change (Z.to_nat 1) with 1%nat) in "Hllb".
          iApply ("Hnext" $! bt_c lb_sw with "[%] Hll Hbtl Hst Hk Hkst Hcore Hplr Hllb");
            exact Hsw_props.
        * iApply wp_block_nil.
          iApply (Kdel_int_elim j_p ll'); [done|]. iFrame "Hj".
          iApply (Kdel_int_elim fv_p fv); [done|]. iFrame "Hfv".
          iApply (Kdel_int_elim flit_p flit); [done|]. iFrame "Hflit".
          iApply (Kdel_int_elim bidx_p best_idx); [done|]. iFrame "Hbidx".
          iApply (Kdel_int_elim idx1_p 1); [done|]. iFrame "Hidx1".
          iApply Kseq_elim_normal.
          pose proof (bt_lvl_swap_props F_orig kd1 uip_lit ll' bt_c lb_sh lb_sh
                        Hlvl_pos Hll_b Hllb Hib_lb Hlb0 Hwf_sl Hent_sh
                        (or_intror (conj (Z.ge_le _ _ Hge2) (ex_intro _ best_idx
                          (conj Hbidx_b (conj Hbt_eq (conj Hbt_max (or_introl eq_refl))))))))
            as Hnosw_props.
          iApply ("Hnext" $! bt_c lb_sh with "[%] Hll Hbtl Hst Hk Hkst Hcore Hplr Hllb");
            exact Hnosw_props.
      + intros rem_j'. unfold I_bt.
        iDestruct 1 as (j best_idx bt_c [Hj_eq [Hj_b [Hbidx_b [Hbt_eq Hbt_max]]]])
          "(#Hmod' & Hj & Hfv & Hflit & Hbidx & Hidx1 & Hll & Hbtl & Hst & Hk & Hkst & Hcore & Hplr & Hllb & Hnext)".
        assert (Hj_lt : 2 <= j < ll') by lia.
        set (jlit := z_nth lb_sh j 0).
        assert (Hlk_jlit : lb_sh !! Z.to_nat j = Some jlit) by (unfold jlit; apply lookup_lt_z_nth; lia).
        pose proof (Hi_sl j ltac:(lia)) as Hv_jlit; fold jlit in Hv_jlit.
        set (jv := Z.abs jlit).
        pose proof (CdclModel.valid_lit_n_var _ _ Hv_jlit) as Hjv_b;
          change (SatModel.lit_var jlit) with jv in Hjv_b.
        assert (Hjlit_abs : -2147483647 <= jlit <= 2147483647)
          by (unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia).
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
          replace ((1 <=? SatModel.lit_var (z_nth lb_sh best_idx 0)) &&
                   (SatModel.lit_var (z_nth lb_sh best_idx 0) <=? N)) with true by lia.
          eapply Forall_z_nth; [exact (cwf_ib_vlevel _ _ Hcwf) | lia]. }
        iStep (wp_cmp_locals inc_tu _ Blt "j"%pstring "learnt_len"%pstring j_p ll_p 1 1 j ll' true)
          with "Hj Hll";
          [solve_local_inc | solve_local_inc |
           unfold int_bound, MAX_KERNEL_VARS in *; lia |
           unfold int_bound, MAX_KERNEL_VARS in *; lia | solve_cmp |].
        iIntros (ft1 Hft1) "[Hj Hll]". iExists true. iSplitR; [done|].
        unfold coreR.
        iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
        iStep (wp_decl_k_arr_var _ "jlit"%pstring "learnt_buf"%pstring "j"%pstring)
          with "Hk Hst Hkst Hplr Hllb Hj";
          [discriminate | solve_local_inc | solve_local_inc | lia | exact Hlk_jlit |].
        iIntros (jlit_p) "Hk Hst Hkst Hplr Hllb Hj Hjlit".
        iStep (wp_decl_k_abs_lit _ "jv"%pstring "jlit"%pstring)
          with "Hmod' Hk Hst Hkst Hjlit";
          [discriminate | solve_local_inc | solve_local_inc | exact Hjlit_abs |].
        iIntros (jv_p) "Hk Hst Hkst Hjlit Hjv".
        iStep (wp_decl_k_arr_var _ "jlvl"%pstring "var_level"%pstring "jv"%pstring)
          with "Hk Hst Hkst Hpl Hvlevel Hjv";
          [discriminate | solve_local_inc | solve_local_inc | lia | exact Hlk_jlvl |].
        iIntros (jlvl_p) "Hk Hst Hkst Hpl Hvlevel Hjv Hjlvl".
        iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (jlvl > bt_c))
                  (jlvl_p |-> primR Tint 1$m (Vint jlvl) **
                   btl_p  |-> primR Tint 1$m (Vint bt_c)))
          with "Hjlvl Hbtl";
          [intros ?; apply wp_cmp_locals;
             [solve_local_inc | solve_local_inc |
              unfold int_bound, MAX_KERNEL_VARS in *; lia |
              unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity] |].
        iSplit; iIntros (Hgt_bt) "[Hjlvl Hbtl]".
        * apply bool_decide_eq_true_1 in Hgt_bt.
          iStep (wp_stmt_set_local_var inc_tu _ "bt_lvl"%pstring "jlvl"%pstring _ _
                    btl_p jlvl_p 1 bt_c jlvl)
            with "Hbtl Hjlvl";
            [exact cadical_inc_tu_cpp17 | solve_local_inc | solve_local_inc |].
          iIntros "Hbtl Hjlvl".
          iStep (wp_stmt_set_local_var inc_tu _ "best_idx"%pstring "j"%pstring [] _
                    bidx_p j_p 1 best_idx j)
            with "Hbidx Hj";
            [exact cadical_inc_tu_cpp17 | solve_local_inc | solve_local_inc |].
          iIntros "Hbidx Hj".
          iApply wp_block_nil. iApply Kseq_elim_normal.
          iStep (wp_stmt_op_local_const inc_tu _ "j"%pstring Badd [] _ j_p j 1 (j + 1))
            with "Hj";
            [exact cadical_inc_tu_cpp17 | solve_local_inc |
             unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
             unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
          iIntros "Hj". iApply wp_block_nil.
          iApply (Kdel_int_elim jlvl_p jlvl); [done|]. iFrame "Hjlvl".
          iApply (Kdel_int_elim jv_p jv); [done|]. iFrame "Hjv".
          iApply (Kdel_int_elim jlit_p jlit); [done|]. iFrame "Hjlit".
          iApply Kloop_elim_normal. iNext.
          unfold I_bt, coreR. iExists (j + 1), j, jlvl. iFrame "Hmod'"; iFrame.
          iPureIntro; split; [lia | split; [lia | split; [lia | split; [exact Hjlvl_eq |]]]].
          intros i Hi; destruct (Z.eq_dec i j) as [-> | Hne];
            [fold jlit; lia | pose proof (Hbt_max i ltac:(lia)); lia].
        * apply bool_decide_eq_false_1 in Hgt_bt.
          iStep (wp_stmt_op_local_const inc_tu _ "j"%pstring Badd [] _ j_p j 1 (j + 1))
            with "Hj";
            [exact cadical_inc_tu_cpp17 | solve_local_inc |
             unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
             unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
          iIntros "Hj". iApply wp_block_nil.
          iApply (Kdel_int_elim jlvl_p jlvl); [done|]. iFrame "Hjlvl".
          iApply (Kdel_int_elim jv_p jv); [done|]. iFrame "Hjv".
          iApply (Kdel_int_elim jlit_p jlit); [done|]. iFrame "Hjlit".
          iApply Kloop_elim_normal. iNext.
          unfold I_bt, coreR. iExists (j + 1), best_idx, bt_c. iFrame "Hmod'"; iFrame.
          iPureIntro; split; [lia | split; [lia | split; [lia | split; [exact Hbt_eq |]]]].
          intros i Hi; destruct (Z.eq_dec i j) as [-> | Hne];
            [fold jlit; lia | exact (Hbt_max i ltac:(lia))].
      + unfold I_bt, coreR. iExists 2, 1, flvl. iFrame "Hmod"; iFrame.
        iPureIntro; split; [lia | split; [lia | split; [lia | split; [exact Hflvl_eq |]]]].
        intros i Hi; replace i with 1 by lia; fold flit; lia.
    - apply bool_decide_eq_false_1 in Hge2.
      assert (Hll1 : ll' = 1) by lia.
      pose proof (bt_lvl_swap_props F_orig kd1 uip_lit ll' 0 lb_sh lb_sh
                    Hlvl_pos Hll_b Hllb Hib_lb Hlb0 Hwf_sl Hent_sh
                    (or_introl (conj Hll1 (conj eq_refl eq_refl)))) as Hunit_props.
      iApply ("Hnext" $! 0 lb_sh with "[%] Hll Hbtl Hst Hk Hkst Hcore Hplr Hllb");
        exact Hunit_props.
  Qed.

  (** Sub-block 6: `if (st_cnt >= 1000000000)` stamp overflow guard: *)
  Local Lemma isp_wp_analyze_stamp_rst (ρ : region) (ss : list Stmt) (K : Kpred)
      (this kp zero_p mv_p stcnt_p lstamp_p : ptr)
      (N st0 : Z) (ls0 : list Z) :
    _this ρ = this ->
    _local ρ "zero"%pstring = zero_p ->
    _local ρ "mv"%pstring = mv_p ->
    _local ρ "st_cnt"%pstring = stcnt_p ->
    0 <= N <= MAX_KERNEL_VARS ->
    0 <= st0 <= 1000000001 ->
    Z.of_nat (length ls0) = N + 1 ->
    List.Forall int_bound ls0 ->
    zero_p  |-> primR Tint 1$m (Vint 0) **
    mv_p    |-> primR Tint 1$m (Vint N) **
    stcnt_p |-> primR Tint 1$m (Vint st0) **
    this    |-> structR inc_cls 1$m **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
    kp      |-> structR kernel_cls 1$m **
    kp ,, _field (Field kernel_cls (field_name.Id "stamp_counter"%pstring)) |-> primR Tint 1$m (Vint st0) **
    kp ,, _field (Field kernel_cls (field_name.Id "lvl_stamp_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr lstamp_p) **
    int_arrR 1 lstamp_p ls0 **
    (Forall (st_mid : Z) (ls_mid : list Z),
       [| 0 <= st_mid < 1000000000 /\
          Z.of_nat (length ls_mid) = N + 1 /\
          List.Forall int_bound ls_mid |] -*
       zero_p  |-> primR Tint 1$m (Vint 0) -*
       mv_p    |-> primR Tint 1$m (Vint N) -*
       stcnt_p |-> primR Tint 1$m (Vint st_mid) -*
       this    |-> structR inc_cls 1$m -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
       kp      |-> structR kernel_cls 1$m -*
       kp ,, _field (Field kernel_cls (field_name.Id "stamp_counter"%pstring)) |-> primR Tint 1$m (Vint st_mid) -*
       kp ,, _field (Field kernel_cls (field_name.Id "lvl_stamp_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr lstamp_p) -*
       int_arrR 1 lstamp_p ls_mid -*
       wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ (inc_analyze_s_stamp_rst :: ss) K.
  Proof.
    intros Hth Hlzero Hlmv Hlst HN_b Hst0_b Hlls0 Hib_ls0.
    iIntros "(Hzero & Hmv & Hstcnt & Hst & Hk & Hkst & Hstmp & Hpls & Hlls & Hnext)".
    unfold inc_analyze_s_stamp_rst.
    iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (st0 >= 1000000000))
              (stcnt_p |-> primR Tint 1$m (Vint st0)))
      with "Hstcnt";
      [intros ?; apply wp_cmp_local_const;
         [solve_local_inc | unfold int_bound; lia | unfold int_bound; lia | reflexivity] |].
    iSplit; iIntros (Hge_st) "Hstcnt".
    - iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]. iIntros (sv_p) "Hsv".
      set (I_sv := fun (rem_sv : nat) =>
        (Exists (sv : Z) (ls_c : list Z),
           [| sv = N + 1 - Z.of_nat rem_sv /\
              0 <= sv <= N + 1 /\
              Z.of_nat (length ls_c) = N + 1 /\
              List.Forall int_bound ls_c |] **
           sv_p    |-> primR Tint 1$m (Vint sv) **
           zero_p  |-> primR Tint 1$m (Vint 0) **
           mv_p    |-> primR Tint 1$m (Vint N) **
           stcnt_p |-> primR Tint 1$m (Vint st0) **
           this    |-> structR inc_cls 1$m **
           this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
           kp      |-> structR kernel_cls 1$m **
           kp ,, _field (Field kernel_cls (field_name.Id "stamp_counter"%pstring)) |-> primR Tint 1$m (Vint st0) **
           kp ,, _field (Field kernel_cls (field_name.Id "lvl_stamp_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr lstamp_p) **
           int_arrR 1 lstamp_p ls_c **
           (Forall (st_mid : Z) (ls_mid : list Z),
              [| 0 <= st_mid < 1000000000 /\
                 Z.of_nat (length ls_mid) = N + 1 /\
                 List.Forall int_bound ls_mid |] -*
              zero_p  |-> primR Tint 1$m (Vint 0) -*
              mv_p    |-> primR Tint 1$m (Vint N) -*
              stcnt_p |-> primR Tint 1$m (Vint st_mid) -*
              this    |-> structR inc_cls 1$m -*
              this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
              kp      |-> structR kernel_cls 1$m -*
              kp ,, _field (Field kernel_cls (field_name.Id "stamp_counter"%pstring)) |-> primR Tint 1$m (Vint st_mid) -*
              kp ,, _field (Field kernel_cls (field_name.Id "lvl_stamp_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr lstamp_p) -*
              int_arrR 1 lstamp_p ls_mid -*
              wp_block inc_tu ρ ss K))%I).
      iApply (wp_block_while_fuel inc_tu _ _ _ _ _ I_sv (Z.to_nat (N + 1))
                with "[Hsv Hzero Hmv Hstcnt Hst Hk Hkst Hstmp Hpls Hlls Hnext]").
      + unfold I_sv.
        iDestruct 1 as (sv ls_c [Hsv_eq [Hsv_b [Hlls_c Hib_c]]])
          "(Hsv & Hzero & Hmv & Hstcnt & Hst & Hk & Hkst & Hstmp & Hpls & Hlls & Hnext)".
        replace sv with (N + 1) in * by lia.
        iStep (wp_cmp_locals inc_tu _ Ble "sv"%pstring "mv"%pstring sv_p mv_p 1 1 (N + 1) N false)
          with "Hsv Hmv";
          [solve_local_inc | solve_local_inc |
           unfold int_bound, MAX_KERNEL_VARS in *; lia |
           unfold int_bound, MAX_KERNEL_VARS in *; lia | solve_cmp |].
        iIntros (ft0 Hft0) "[Hsv Hmv]". iSplitR; [done|].
        iStep (wp_stmt_set_local_const inc_tu _ "st_cnt"%pstring _ _ stcnt_p st0 1)
          with "Hstcnt";
          [exact cadical_inc_tu_cpp17 | solve_local_inc | exact int_bound_1 |].
        iIntros "Hstcnt".
        iStep (wp_stmt_set_k_field_int_const _ "stamp_counter"%pstring)
          with "Hk Hst Hkst Hstmp";
          [solve_local_inc | exact int_bound_1 |].
        iIntros "Hk Hst Hkst Hstmp".
        iApply wp_block_nil.
        iApply (Kdel_int_elim sv_p (N + 1)); [done|]. iFrame "Hsv".
        iApply Kseq_elim_normal.
        iApply ("Hnext" $! 1 ls_c with "[%] Hzero Hmv Hstcnt Hst Hk Hkst Hstmp Hpls Hlls").
        exact (conj ltac:(lia) (conj Hlls_c Hib_c)).
      + intros rem_sv'. unfold I_sv.
        iDestruct 1 as (sv ls_c [Hsv_eq [Hsv_b [Hlls_c Hib_c]]])
          "(Hsv & Hzero & Hmv & Hstcnt & Hst & Hk & Hkst & Hstmp & Hpls & Hlls & Hnext)".
        assert (Hsv_le : 0 <= sv <= N) by lia.
        assert (Hlk_sv : ls_c !! Z.to_nat sv = Some (z_nth ls_c sv 0)) by (apply lookup_lt_z_nth; lia).
        iStep (wp_cmp_locals inc_tu _ Ble "sv"%pstring "mv"%pstring sv_p mv_p 1 1 sv N true)
          with "Hsv Hmv";
          [solve_local_inc | solve_local_inc |
           unfold int_bound, MAX_KERNEL_VARS in *; lia |
           unfold int_bound, MAX_KERNEL_VARS in *; lia | solve_cmp |].
        iIntros (ft1 Hft1) "[Hsv Hmv]". iExists true. iSplitR; [done|].
        iStep (wp_stmt_set_k_arr_vars_inc _ "lvl_stamp_buf"%pstring "sv"%pstring "zero"%pstring)
          with "Hk Hst Hkst Hpls Hlls Hsv Hzero";
          [solve_local_inc | solve_local_inc | solve_local_inc | lia | exact Hlk_sv |].
        iIntros "Hk Hst Hkst Hpls Hlls Hsv Hzero".
        iStep (wp_stmt_op_local_const inc_tu _ "sv"%pstring Badd [] _ sv_p sv 1 (sv + 1))
          with "Hsv";
          [exact cadical_inc_tu_cpp17 | solve_local_inc |
           unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
           unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
        iIntros "Hsv". iApply wp_block_nil. iApply Kloop_elim_normal. iNext.
        unfold I_sv. iExists (sv + 1), (<[Z.to_nat sv := 0]> ls_c). iFrame.
        iPureIntro; split; [lia | split; [lia | split; [rewrite length_insert; exact Hlls_c |]]].
        apply Forall_insert_Z; [exact Hib_c | exact int_bound_0].
      + unfold I_sv. iExists 0, ls0. iFrame. iPureIntro.
        exact (conj ltac:(lia) (conj ltac:(lia) (conj Hlls0 Hib_ls0))).
    - apply bool_decide_eq_false_1 in Hge_st.
      iApply ("Hnext" $! st0 ls0 with "[%] Hzero Hmv Hstcnt Hst Hk Hkst Hstmp Hpls Hlls").
      exact (conj ltac:(lia) (conj Hlls0 Hib_ls0)).
  Qed.

  (** Sub-block 7: LBD `glue` calculation `while (gj < learnt_len)`: *)
  Local Lemma isp_wp_analyze_glue (ρ : region) (ss : list Stmt) (K : Kpred)
      (this kp ll_p cst_p glue_p gj_p lstamp_p learnt_p : ptr)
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
    denoteModule inc_tu **
    ll_p   |-> primR Tint 1$m (Vint ll') **
    cst_p  |-> primR Tint 1$m (Vint cur_stamp) **
    glue_p |-> primR Tint 1$m (Vint 1) **
    gj_p   |-> primR Tint 1$m (Vint 1) **
    this   |-> structR inc_cls 1$m **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
    kp     |-> structR kernel_cls 1$m **
    coreR kp 1 c1 **
    kp ,, _field (Field kernel_cls (field_name.Id "lvl_stamp_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr lstamp_p) **
    kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring))    |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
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
       this   |-> structR inc_cls 1$m -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
       kp     |-> structR kernel_cls 1$m -*
       coreR kp 1 c1 -*
       kp ,, _field (Field kernel_cls (field_name.Id "lvl_stamp_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr lstamp_p) -*
       kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring))    |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
       int_arrR 1 lstamp_p ls_fin -*
       int_arrR 1 learnt_p lb_fin -*
       wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ (inc_analyze_s_glue :: ss) K.
  Proof.
    intros Hth Hlll Hlcst Hlgl Hlgj Hcwf N Hll_b Hib_cst Hlls0 Hib_ls0 Hllb Hval_sl.
    pose proof (cwf_vars_bnd _ _ Hcwf) as HN_b; fold N in HN_b.
    pose proof (cwf_len_vlevel _ _ Hcwf) as Hlen_vl; fold N in Hlen_vl.
    iIntros "(#Hmod & Hll & Hcst & Hglue & Hgj & Hst & Hk & Hkst & Hcore & Hpls & Hplr & Hlls & Hllb & Hnext)".
    set (I_gl := fun (rem_g : nat) =>
      (Exists (gj glue_c : Z) (ls_c : list Z),
         [| gj = ll' - Z.of_nat rem_g /\
            1 <= gj <= ll' /\
            1 <= glue_c <= gj /\
            Z.of_nat (length ls_c) = N + 1 /\
            List.Forall int_bound ls_c |] **
         denoteModule inc_tu **
         ll_p   |-> primR Tint 1$m (Vint ll') **
         cst_p  |-> primR Tint 1$m (Vint cur_stamp) **
         glue_p |-> primR Tint 1$m (Vint glue_c) **
         gj_p   |-> primR Tint 1$m (Vint gj) **
         this   |-> structR inc_cls 1$m **
         this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
         kp     |-> structR kernel_cls 1$m **
         coreR kp 1 c1 **
         kp ,, _field (Field kernel_cls (field_name.Id "lvl_stamp_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr lstamp_p) **
         kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring))    |-> primR (Tptr Tint) 1$m (Vptr learnt_p) **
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
            this   |-> structR inc_cls 1$m -*
            this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
            kp     |-> structR kernel_cls 1$m -*
            coreR kp 1 c1 -*
            kp ,, _field (Field kernel_cls (field_name.Id "lvl_stamp_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr lstamp_p) -*
            kp ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring))    |-> primR (Tptr Tint) 1$m (Vptr learnt_p) -*
            int_arrR 1 lstamp_p ls_fin -*
            int_arrR 1 learnt_p lb_fin -*
            wp_block inc_tu ρ ss K))%I).
    unfold inc_analyze_s_glue.
    iApply (wp_block_while_fuel inc_tu _ _ _ _ _ I_gl (Z.to_nat (ll' - 1))
              with "[Hll Hcst Hglue Hgj Hst Hk Hkst Hcore Hpls Hplr Hlls Hllb Hnext]").
    - unfold I_gl.
      iDestruct 1 as (gj glue_c ls_c [Hgj_eq [Hgj_b [Hgl_b [Hlls_c Hib_c]]]])
        "(_ & Hll & Hcst & Hglue & Hgj & Hst & Hk & Hkst & Hcore & Hpls & Hplr & Hlls & Hllb & Hnext)".
      replace gj with ll' in * by lia.
      iStep (wp_cmp_locals inc_tu _ Blt "gj"%pstring "learnt_len"%pstring gj_p ll_p 1 1 ll' ll' false)
        with "Hgj Hll";
        [solve_local_inc | solve_local_inc |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia | solve_cmp |].
      iIntros (ft0 Hft0) "[Hgj Hll]". iSplitR; [done|].
      iApply ("Hnext" $! glue_c ls_c with "[%] Hll Hcst Hglue Hgj Hst Hk Hkst Hcore Hpls Hplr Hlls Hllb").
      exact (conj Hgl_b (conj Hlls_c Hib_c)).
    - intros rem_g'. unfold I_gl.
      iDestruct 1 as (gj glue_c ls_c [Hgj_eq [Hgj_b [Hgl_b [Hlls_c Hib_c]]]])
        "(#Hmod' & Hll & Hcst & Hglue & Hgj & Hst & Hk & Hkst & Hcore & Hpls & Hplr & Hlls & Hllb & Hnext)".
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
      assert (Hglit_abs : -2147483647 <= glit <= 2147483647)
        by (unfold CdclModel.valid_lit_n, MAX_KERNEL_VARS in *; lia).
      set (glvl := z_nth c1.(l_vlevel) gv 0).
      assert (Hlk_glvl : c1.(l_vlevel) !! Z.to_nat gv = Some glvl) by (apply lookup_lt_z_nth; lia).
      assert (Hglvl_b : 0 <= glvl <= N)
        by (unfold glvl; eapply Forall_z_nth; [exact (cwf_ib_vlevel _ _ Hcwf) | lia]).
      set (prev_st := z_nth ls_c glvl 0).
      assert (Hlk_pst : ls_c !! Z.to_nat glvl = Some prev_st) by (unfold prev_st; apply lookup_lt_z_nth; lia).
      assert (Hib_pst : int_bound prev_st) by (unfold prev_st; eapply Forall_z_nth; [exact Hib_c | lia]).
      iStep (wp_cmp_locals inc_tu _ Blt "gj"%pstring "learnt_len"%pstring gj_p ll_p 1 1 gj ll' true)
        with "Hgj Hll";
        [solve_local_inc | solve_local_inc |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold int_bound, MAX_KERNEL_VARS in *; lia | solve_cmp |].
      iIntros (ft1 Hft1) "[Hgj Hll]". iExists true. iSplitR; [done|].
      unfold coreR.
      iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hp & He & Hpv & Hpl & Hpt & Hpr & Hpp & Hpe & Hptr & Hpc & Hvals & Hvlevel & Hvtrail & Hvreason & Hvphase & Hvelim & Htrail & Hctrl)".
      iStep (wp_decl_k_arr_var _ "glit"%pstring "learnt_buf"%pstring "gj"%pstring)
        with "Hk Hst Hkst Hplr Hllb Hgj";
        [discriminate | solve_local_inc | solve_local_inc | lia | exact Hlk_glit |].
      iIntros (glit_p) "Hk Hst Hkst Hplr Hllb Hgj Hglit".
      iStep (wp_decl_k_abs_lit _ "gv"%pstring "glit"%pstring)
        with "Hmod' Hk Hst Hkst Hglit";
        [discriminate | solve_local_inc | solve_local_inc | exact Hglit_abs |].
      iIntros (gv_p) "Hk Hst Hkst Hglit Hgv".
      iStep (wp_decl_k_arr_var _ "glvl"%pstring "var_level"%pstring "gv"%pstring)
        with "Hk Hst Hkst Hpl Hvlevel Hgv";
        [discriminate | solve_local_inc | solve_local_inc | lia | exact Hlk_glvl |].
      iIntros (glvl_p) "Hk Hst Hkst Hpl Hvlevel Hgv Hglvl".
      iStep (wp_decl_k_arr_var _ "prev_st"%pstring "lvl_stamp_buf"%pstring "glvl"%pstring)
        with "Hk Hst Hkst Hpls Hlls Hglvl";
        [discriminate | solve_local_inc | solve_local_inc | lia | exact Hlk_pst |].
      iIntros (pst_p) "Hk Hst Hkst Hpls Hlls Hglvl Hpst".
      iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (prev_st <> cur_stamp))
                (pst_p |-> primR Tint 1$m (Vint prev_st) **
                 cst_p |-> primR Tint 1$m (Vint cur_stamp)))
        with "Hpst Hcst";
        [intros ?; apply wp_cmp_locals;
           [solve_local_inc | solve_local_inc | exact Hib_pst | exact Hib_cst | reflexivity] |].
      iSplit; iIntros (Hne_st) "[Hpst Hcst]".
      + iStep (wp_stmt_set_k_arr_vars_inc _ "lvl_stamp_buf"%pstring "glvl"%pstring "cur_stamp"%pstring)
          with "Hk Hst Hkst Hpls Hlls Hglvl Hcst";
          [solve_local_inc | solve_local_inc | solve_local_inc | lia | exact Hlk_pst |].
        iIntros "Hk Hst Hkst Hpls Hlls Hglvl Hcst".
        iStep (wp_stmt_op_local_const inc_tu _ "glue"%pstring Badd [] _ glue_p glue_c 1 (glue_c + 1))
          with "Hglue";
          [exact cadical_inc_tu_cpp17 | solve_local_inc |
           unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
           unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
        iIntros "Hglue".
        iApply wp_block_nil. iApply Kseq_elim_normal.
        iStep (wp_stmt_op_local_const inc_tu _ "gj"%pstring Badd [] _ gj_p gj 1 (gj + 1))
          with "Hgj";
          [exact cadical_inc_tu_cpp17 | solve_local_inc |
           unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
           unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
        iIntros "Hgj". iApply wp_block_nil.
        iApply (Kdel_int_elim pst_p prev_st); [done|]. iFrame "Hpst".
        iApply (Kdel_int_elim glvl_p glvl); [done|]. iFrame "Hglvl".
        iApply (Kdel_int_elim gv_p gv); [done|]. iFrame "Hgv".
        iApply (Kdel_int_elim glit_p glit); [done|]. iFrame "Hglit".
        iApply Kloop_elim_normal. iNext.
        unfold I_gl, coreR. iExists (gj + 1), (glue_c + 1), (<[Z.to_nat glvl := cur_stamp]> ls_c).
        iFrame "Hmod'"; iFrame. iPureIntro.
        split; [lia | split; [lia | split; [lia | split; [rewrite length_insert; exact Hlls_c |]]]].
        apply Forall_insert_Z; [exact Hib_c | exact Hib_cst].
      + iStep (wp_stmt_op_local_const inc_tu _ "gj"%pstring Badd [] _ gj_p gj 1 (gj + 1))
          with "Hgj";
          [exact cadical_inc_tu_cpp17 | solve_local_inc |
           unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
           unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
        iIntros "Hgj". iApply wp_block_nil.
        iApply (Kdel_int_elim pst_p prev_st); [done|]. iFrame "Hpst".
        iApply (Kdel_int_elim glvl_p glvl); [done|]. iFrame "Hglvl".
        iApply (Kdel_int_elim gv_p gv); [done|]. iFrame "Hgv".
        iApply (Kdel_int_elim glit_p glit); [done|]. iFrame "Hglit".
        iApply Kloop_elim_normal. iNext.
        unfold I_gl, coreR. iExists (gj + 1), glue_c, ls_c.
        iFrame "Hmod'"; iFrame.
        iPureIntro; exact (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia) (conj Hlls_c Hib_c)))).
    - unfold I_gl. iExists 1, 1, ls_mid. iFrame "Hmod"; iFrame.
      iPureIntro; exact (conj ltac:(lia) (conj ltac:(lia) (conj ltac:(lia) (conj Hlls0 Hib_ls0)))).
  Qed.

  (** Helper combinator `int z_nm = x_nm - y_nm;` for arena room checks: *)
  Local Lemma isp_wp_decl_int_sub_vars (ρ : region)
      (z_nm x_nm y_nm : ident) (ss : list Stmt) (K : Kpred)
      (px py : ptr) (qx qy : Qp) (zx zy res : Z) :
    z_nm <> x_nm ->
    z_nm <> y_nm ->
    _local ρ x_nm = px ->
    _local ρ y_nm = py ->
    int_bound zx ->
    int_bound zy ->
    int_bound res ->
    res = zx - zy ->
    px |-> primR Tint qx$m (Vint zx) **
    py |-> primR Tint qy$m (Vint zy) **
    (Forall pz : ptr,
       px |-> primR Tint qx$m (Vint zx) -*
       py |-> primR Tint qy$m (Vint zy) -*
       pz |-> primR Tint 1$m (Vint res) -*
       wp_block inc_tu (Rbind z_nm pz ρ) ss (Kdel_int pz K))
    |-- wp_block inc_tu ρ
          (Sdecl [Dvar z_nm Tint
            (Some (Ebinop Bsub (Ecast Cl2r (Evar x_nm Tint)) (Ecast Cl2r (Evar y_nm Tint)) Tint))] :: ss) K.
  Proof.
    intros Hnx Hny Hlx Hly Hzx Hzy Hr Heq.
    iIntros "(Hx & Hy & Hnext)".
    iApply (wp_block_decl_int_r inc_tu ρ z_nm _ ss K res
              (px |-> primR Tint qx$m (Vint zx) ** py |-> primR Tint qy$m (Vint zy))
              with "[$Hx $Hy Hnext]"); [reflexivity | |].
    - intros pz Kop.
      apply (wp_op_bin_int inc_tu (Rbind z_nm pz ρ) Bsub _ _ zx zy res _);
        [reflexivity | reflexivity | exact Hzx | exact Hzy | exact Hr | exact Heq |
         intros K1; apply (wp_op_local_int_ft inc_tu _ x_nm px qx zx _);
           exact (local_Rbind_ne ρ z_nm x_nm pz px Hnx Hlx) |].
      intros K2. iIntros "[[Hx Hy] HK2]".
      iApply (wp_op_local_int with "[$Hy Hx HK2]");
        [exact (local_Rbind_ne ρ z_nm y_nm pz py Hny Hly) |].
      iIntros "Hy". iApply ("HK2" with "[%] [$Hx $Hy]"); exact (ft_nop_id inc_tu).
    - iIntros (pz) "[Hx Hy] Hz". iApply ("Hnext" with "Hx Hy Hz").
  Qed.

  (** Helper combinator `if (x_nm < c) { b_nm = target_b; }`: *)
  Local Lemma isp_wp_stmt_if_lt_const_set_bool (ρ : region)
      (x_nm b_nm : ident) (c : Z) (ss : list Stmt) (K : Kpred)
      (px pb : ptr) (qx : Qp) (zx : Z) (old_b target_b : bool) :
    _local ρ x_nm = px ->
    _local ρ b_nm = pb ->
    int_bound zx ->
    int_bound c ->
    px |-> primR Tint qx$m (Vint zx) **
    pb |-> primR Tbool 1$m (Vbool old_b) **
    (let res_b := if bool_decide (zx < c) then target_b else old_b in
     px |-> primR Tint qx$m (Vint zx) -*
     pb |-> primR Tbool 1$m (Vbool res_b) -*
     wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sif None None
            (Ebinop Blt (Ecast Cl2r (Evar x_nm Tint)) (Eint c Tint) Tbool)
            (Sseq [Sexpr (Eassign (Evar b_nm Tbool) (Ebool target_b) Tbool)])
            Sskip :: ss) K.
  Proof.
    intros Hlx Hlb Hzx Hc.
    iIntros "(Hx & Hb & Hnext)".
    iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (zx < c))
              (px |-> primR Tint qx$m (Vint zx)))
      with "Hx";
      [intros ?; apply wp_cmp_local_const; [exact Hlx | exact Hzx | exact Hc | reflexivity] |].
    iSplit; iIntros (Hcmp) "Hx"; iEval (cbv zeta; rewrite Hcmp) in "Hnext".
    - iStep (wp_stmt_set_local_bool inc_tu _ b_nm [] _ pb old_b target_b) with "Hb";
        [exact cadical_inc_tu_cpp17 | exact Hlb |].
      iIntros "Hb". iApply wp_block_nil. iApply Kseq_elim_normal.
      iApply ("Hnext" with "Hx Hb").
    - iApply ("Hnext" with "Hx Hb").
  Qed.

  (** Helper combinator `if (x_nm > y_nm) { b_nm = target_b; }`: *)
  Local Lemma isp_wp_stmt_if_gt_vars_set_bool (ρ : region)
      (x_nm y_nm b_nm : ident) (ss : list Stmt) (K : Kpred)
      (px py pb : ptr) (qx qy : Qp) (zx zy : Z) (old_b target_b : bool) :
    _local ρ x_nm = px ->
    _local ρ y_nm = py ->
    _local ρ b_nm = pb ->
    int_bound zx ->
    int_bound zy ->
    px |-> primR Tint qx$m (Vint zx) **
    py |-> primR Tint qy$m (Vint zy) **
    pb |-> primR Tbool 1$m (Vbool old_b) **
    (let res_b := if bool_decide (zx > zy) then target_b else old_b in
     px |-> primR Tint qx$m (Vint zx) -*
     py |-> primR Tint qy$m (Vint zy) -*
     pb |-> primR Tbool 1$m (Vbool res_b) -*
     wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sif None None
            (Ebinop Bgt (Ecast Cl2r (Evar x_nm Tint)) (Ecast Cl2r (Evar y_nm Tint)) Tbool)
            (Sseq [Sexpr (Eassign (Evar b_nm Tbool) (Ebool target_b) Tbool)])
            Sskip :: ss) K.
  Proof.
    intros Hlx Hly Hlb Hzx Hzy.
    iIntros "(Hx & Hy & Hb & Hnext)".
    iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (zx > zy))
              (px |-> primR Tint qx$m (Vint zx) ** py |-> primR Tint qy$m (Vint zy)))
      with "Hx Hy";
      [intros ?; apply wp_cmp_locals; [exact Hlx | exact Hly | exact Hzx | exact Hzy | reflexivity] |].
    iSplit; iIntros (Hcmp) "[Hx Hy]"; iEval (cbv zeta; rewrite Hcmp) in "Hnext".
    - iStep (wp_stmt_set_local_bool inc_tu _ b_nm [] _ pb old_b target_b) with "Hb";
        [exact cadical_inc_tu_cpp17 | exact Hlb |].
      iIntros "Hb". iApply wp_block_nil. iApply Kseq_elim_normal.
      iApply ("Hnext" with "Hx Hy Hb").
    - iApply ("Hnext" with "Hx Hy Hb").
  Qed.

  (** Sub-block 8: `if (learnt_len == 1)` vs optional `k->compact_clauses(true)` +
      `k->append_learnt_buf(learnt_len, 1, glue)` + `k->assign_lit(uip_lit, ...)`,
      re-establishing `IncActiveInv` and strict `kernel_solver_fuel` decrease: *)
  Local Lemma isp_wp_analyze_finish (ρ : region) (K : Kpred)
      (this kp ll_p uip_p glue_p : ptr)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt0 : IncData) (kd_bt : KernelData)
      (uip_lit ll' bt_lvl glue_fin : Z) (lb_fin : list Z) :
    _this ρ = this ->
    _local ρ "learnt_len"%pstring = ll_p ->
    _local ρ "uip_lit"%pstring = uip_p ->
    _local ρ "glue"%pstring = glue_p ->
    IncActiveInv F_Added C_pending CB_pending idt0 ->
    idt0.(id_ctrl).(ic_perm_unsat) = false ->
    idt0.(id_kd).(kd_core).(kc_unsat) = false ->
    let F_orig := F_kernel_active idt0 in
    let kd0    := idt0.(id_kd) in
    let N      := kd0.(kd_core).(kc_max_var) in
    let al0    := idt0.(id_ctrl).(ic_assump_level) in
    let al'    := Z.min bt_lvl al0 in
    KernelInv F_orig kd_bt ->
    kd_bt.(kd_core).(kc_unsat) = false ->
    kd_bt.(kd_core).(kc_max_var) = N ->
    kd_bt.(kd_core).(kc_level) = bt_lvl ->
    0 <= bt_lvl <= N ->
    kd_bt.(kd_heur).(kh_restarts_rem) = kd0.(kd_heur).(kh_restarts_rem) ->
    kd_bt.(kd_heur).(l_learnt) = lb_fin ->
    kd_bt.(kd_ext) = kd0.(kd_ext) ->
    F_irred_of kd_bt = F_irred_of kd0 ->
    (forall v : Z, elim_of_core kd_bt.(kd_core) v = elim_of_core kd0.(kd_core) v) ->
    (forall d : nat, (d <= Z.to_nat bt_lvl)%nat ->
       level_counts_of kd_bt.(kd_core) d = level_counts_of kd0.(kd_core) d) ->
    (forall d : Z, 1 <= d <= al' ->
       In (z_nth kd_bt.(kd_core).(l_trail) (control_of_core kd_bt.(kd_core) d) 0)
          (assump_list_of idt0.(id_query))) ->
    (bt_lvl > al' ->
       (forall a : Z, In a (assump_list_of idt0.(id_query)) ->
          assign_of_core kd_bt.(kd_core) a = 1 /\
          vlevel_of_core kd_bt.(kd_core) (SatModel.lit_var a) <= al') /\
       (idt0.(id_query).(iq_has_constraint) = true ->
          exists cl : Z,
            In cl (take (Z.to_nat idt0.(id_query).(iq_csz)) idt0.(id_query).(l_cbuf)) /\
            assign_of_core kd_bt.(kd_core) cl = 1 /\
            vlevel_of_core kd_bt.(kd_core) (SatModel.lit_var cl) <= al' + 1)) ->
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
    denoteModule inc_tu **
    ll_p   |-> primR Tint 1$m (Vint ll') **
    uip_p  |-> primR Tint 1$m (Vint uip_lit) **
    glue_p |-> primR Tint 1$m (Vint glue_fin) **
    this   |-> structR inc_cls 1$m **
    this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
    kernel_rawR kp 1 kd_bt **
    (Forall kd_final : KernelData,
       [| let idt_fin :=
            {| id_ctrl :=
                 {| ic_kp              := kp;
                    ic_var_cap         := idt0.(id_ctrl).(ic_var_cap);
                    ic_perm_unsat      := false;
                    ic_assump_conflict := idt0.(id_ctrl).(ic_assump_conflict);
                    ic_assump_level    := al' |};
               id_orig    := idt0.(id_orig);
               id_prot    := idt0.(id_prot);
               id_query   := idt0.(id_query);
               id_scratch := idt0.(id_scratch);
               id_kd      := kd_final |} in
          idt0.(id_ctrl).(ic_kp) = kp ->
          IncActiveInv F_Added C_pending CB_pending idt_fin /\
          kd_final.(kd_core).(kc_max_var) = N /\
          kd_final.(kd_core).(kc_unsat) = false /\
          (kernel_solver_fuel kd_final < kernel_solver_fuel kd0)%nat |] -*
       ll_p   |-> primR Tint 1$m (Vint ll') -*
       uip_p  |-> primR Tint 1$m (Vint uip_lit) -*
       glue_p |-> primR Tint 1$m (Vint glue_fin) -*
       this   |-> structR inc_cls 1$m -*
       this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
       kernel_rawR kp 1 kd_final -*
       K Normal)
    |-- wp_block inc_tu ρ [inc_analyze_s_finish] K.
  Proof.
    intros Hth Hlll Hluip Hlgl Hact0 Hpu0 Hnu0 F_orig kd0 N al0 al'
           Hinv_bt Hnu_bt Hmv_bt Hlvl_bt Hbt_b Hrrem_bt Hlb_bt Hext_bt HF_bt
           Hel_bt Hcnt_bt Hass_bt Habove_bt Hll_b Hgl_b Hllb Hib_lb Hlb0
           Hv_u Hel_u Ha_u Hwf_sl Hent_bt.
    pose proof (iai_kernel _ _ _ _ Hact0) as Hinv0; fold F_orig kd0 in Hinv0.
    pose proof (cwf_vars_bnd _ _ (kinv_core F_orig kd0 Hinv0)) as HN_b; fold N in HN_b.
    iIntros "(#Hmod & Hll & Huip & Hglue & Hst & Hk & Hraw & HK)".
    unfold inc_analyze_s_finish.
    iStep (wp_block_if_seq_r inc_tu _ _ _ _ _ _ (bool_decide (ll' = 1))
              (ll_p |-> primR Tint 1$m (Vint ll')))
      with "Hll";
      [intros ?; apply wp_cmp_local_const;
         [solve_local_inc | unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 | reflexivity] |].
    iSplit; iIntros (Hll1_b) "Hll".
    - (* `ll' == 1`: `k->assign_lit(uip_lit, -1)`! *)
      assert (Hwf_tl_bt : List.Forall (fun q =>
        CdclModel.valid_lit_n kd_bt.(kd_core).(kc_max_var) q /\
        assign_of_core kd_bt.(kd_core) q = -1 /\
        vlevel_of_core kd_bt.(kd_core) (SatModel.lit_var q) <= bt_lvl)
        (z_slice lb_fin 1 (ll' - 1))).
      { rewrite Hmv_bt; eapply List.Forall_impl; [|exact Hwf_sl].
        intros q (H1 & _ & H3 & H4); exact (conj H1 (conj H3 H4)). }
      destruct (analyze_uip_assign_fuel_lt F_orig kd0 kd_bt uip_lit (-1) bt_lvl
                  (z_slice lb_fin 1 (ll' - 1))
                  Hinv0 Hinv_bt Hnu_bt Hmv_bt Hlvl_bt Hbt_b Hrrem_bt Hcnt_bt
                  (ltac:(rewrite Hmv_bt; exact Hv_u)) Hel_u Ha_u Hwf_tl_bt Hent_bt (or_introl eq_refl))
        as [Htsz_lt [Hinv_f [Hmv_f Hfuel_or]]].
      pose proof (kinv_core F_orig kd_bt Hinv_bt) as Hcwf_bt.
      set (kd_final := {| kd_core  := core_assign_lit kd_bt.(kd_core) uip_lit (-1);
                          kd_heur  := kd_bt.(kd_heur);
                          kd_db    := kd_bt.(kd_db);
                          kd_watch := kd_bt.(kd_watch);
                          kd_occ   := kd_bt.(kd_occ);
                          kd_ext   := kd_bt.(kd_ext) |}).
      assert (Hnu_f : kd_final.(kd_core).(kc_unsat) = false) by (simpl; exact Hnu_bt).
      assert (Hfuel_f : (kernel_solver_fuel kd_final < kernel_solver_fuel kd0)%nat)
        by (destruct Hfuel_or as [Hbad | [_ Hf]]; [rewrite Hnu_f in Hbad; discriminate | exact Hf]).
      assert (Heq_irr_f : InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd_final)).
      { destruct (ksi_active _ _ (kinv_sem _ _ Hinv_bt) Hnu_bt) as [Hpre_bt _].
        destruct (ksi_active _ _ (kinv_sem _ _ Hinv_f) Hnu_f) as [Hpre_f _].
        simpl in Hpre_f.
        destruct (Z.eq_dec bt_lvl 0) as [Hbt0 | Hbt_pos].
        - assert (Hent_u : SatModel.entails (F_irred_of kd_bt) [uip_lit]).
          { apply bool_decide_eq_true_1 in Hll1_b; subst ll'; simpl in Hent_bt.
            rewrite z_slice_0 in Hent_bt; exact Hent_bt. }
          destruct (level0_assign_unit_preserves_kernel_inv F_orig kd_bt uip_lit
                      Hinv_bt Hnu_bt (eq_trans Hlvl_bt Hbt0)
                      (ltac:(rewrite Hmv_bt; exact Hv_u)) Hel_u Ha_u Hent_u)
            as [_ Heq_u].
          rewrite -HF_bt; exact Heq_u.
        - assert (Hl0_same : level0_trail_lits (core_assign_lit kd_bt.(kd_core) uip_lit (-1)) =
                             level0_trail_lits kd_bt.(kd_core)).
          { unfold level0_trail_lits, trail_list; simpl.
            replace (Z.to_nat (kd_bt.(kd_core).(kc_trail_sz) + 1))
              with (S (Z.to_nat kd_bt.(kd_core).(kc_trail_sz))) by lia.
            rewrite (take_S_lookup_Z (<[Z.to_nat kd_bt.(kd_core).(kc_trail_sz) := uip_lit]> kd_bt.(kd_core).(l_trail))
                       (Z.to_nat kd_bt.(kd_core).(kc_trail_sz)) uip_lit);
              [|apply list_lookup_insert_eq; pose proof (cwf_len_trail _ _ Hcwf_bt); lia].
            rewrite take_insert_ge_Z; [|lia].
            rewrite filter_app; cbn [List.filter].
            assert (Hvl_u : vlevel_of_core (core_assign_lit kd_bt.(kd_core) uip_lit (-1)) (SatModel.lit_var uip_lit) = bt_lvl).
            { unfold vlevel_of_core; simpl; rewrite Hmv_bt.
              pose proof (CdclModel.valid_lit_n_var _ _ Hv_u).
              replace ((1 <=? SatModel.lit_var uip_lit) && (SatModel.lit_var uip_lit <=? N)) with true by lia.
              unfold SatModel.lit_var; rewrite z_nth_insert_eq; [exact Hlvl_bt | pose proof (cwf_len_vlevel _ _ Hcwf_bt); unfold SatModel.lit_var in *; lia]. }
            rewrite Hvl_u; replace (bt_lvl =? 0) with false by lia; rewrite app_nil_r.
            apply filter_ext_in; intros x Hx.
            apply In_iff_lookup in Hx as [idx Hidx]; apply lookup_take_Some in Hidx as [Hlk_x Hidx_lt].
            destruct (cwf_trail_entries _ _ Hcwf_bt (Z.of_nat idx) ltac:(lia)) as [li [Hli [Hvli _]]].
            rewrite Nat2Z.id Hlk_x in Hli; inversion Hli; subst li.
            assert (Hne_vx : SatModel.lit_var x <> SatModel.lit_var uip_lit).
            { intros Heq_v; destruct (cwf_vals_sym _ _ Hcwf_bt x Hvli);
                destruct (cwf_vals_sym _ _ Hcwf_bt uip_lit (ltac:(rewrite Hmv_bt; exact Hv_u)));
                destruct (cwf_trail_entries _ _ Hcwf_bt (Z.of_nat idx) ltac:(lia)) as [li2 [Hli2 [_ [_ [Hax _]]]]];
                rewrite Nat2Z.id Hlk_x in Hli2; inversion Hli2; subst li2;
                unfold SatModel.lit_var in Heq_v;
                assert (Hsign : x = uip_lit \/ x = -uip_lit) by lia;
                destruct Hsign as [-> | ->]; lia. }
            unfold vlevel_of_core; simpl; rewrite Hmv_bt.
            pose proof (CdclModel.valid_lit_n_var _ _ Hvli) as Hxv_b; rewrite Hmv_bt in Hxv_b.
            replace ((1 <=? SatModel.lit_var x) && (SatModel.lit_var x <=? N)) with true by lia.
            unfold SatModel.lit_var in *; rewrite z_nth_insert_ne;
              [reflexivity | lia | lia | pose proof (cwf_len_vlevel _ _ Hcwf_bt); lia]. }
          rewrite -HF_bt; unfold F_irred_of, level0_unit_clauses; simpl; rewrite Hl0_same;
            exact (InprocessingModel.equiv_cnf_refl _). }
      unfold kernel_rawR.
      iDestruct "Hraw" as "(Hkst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext)".
      iStep (wp_stmt_k_assign_lit_neg1 _ "uip_lit"%pstring [] _
                this kp uip_p 1 1 1 1 kd_bt.(kd_db).(kdb_num_clauses) uip_lit kd_bt.(kd_core))
        with "Hmod Hk Hst Hkst Hcore Huip";
        [solve_local_inc | solve_local_inc | exact Hcwf_bt |
         rewrite Hmv_bt; exact Hv_u | exact Hel_u | exact Ha_u |].
      iIntros "Hk Hst Hkst Hcore Huip".
      iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
      iApply ("HK" $! kd_final
                with "[%] Hll Huip Hglue Hst Hk [Hkst Hcore Hheur Hdb Hwatch Hocc Hext]").
      + intros Hkp_eq; subst kp.
        pose proof (active_uip_final_preserves_inv F_Added C_pending CB_pending idt0
                      kd_bt.(kd_core) kd_final uip_lit (-1) bt_lvl
                      Hact0 Hpu0 Hnu0 Hbt_b (or_intror Hcwf_bt)
                      Hmv_bt Hnu_bt Hlvl_bt
                      (ltac:(change (0 <= kc_trail_sz (kd_core kd_bt) < N);
                             rewrite <- Hmv_bt; exact Htsz_lt))
                      Hv_u Hel_u Ha_u Hel_bt Hass_bt Habove_bt
                      eq_refl Hext_bt Heq_irr_f Hinv_f) as Hact_fin.
        exact (conj Hact_fin (conj Hmv_f (conj Hnu_f Hfuel_f))).
      + unfold kernel_rawR; simpl; iFrame.
    - (* `ll' != 1` (`2 <= ll' <= N`): check room, optionally compact, append, and assign! *)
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
      set (ccap := kd_bt.(kd_db).(kdb_clause_cap)).
      set (ncl  := kd_bt.(kd_db).(kdb_num_clauses)).
      set (rem_c := ccap - ncl).
      set (lcap := kd_bt.(kd_db).(kdb_lits_cap)).
      set (nlits := kd_bt.(kd_db).(kdb_num_lits)).
      set (rem_l := lcap - nlits).
      set (wcap := kd_bt.(kd_watch).(kw_watch_cap)).
      set (nw   := kd_bt.(kd_watch).(kw_num_watches)).
      set (rem_w := wcap - nw).
      unfold kernel_rawR, dbR, watchR.
      iDestruct "Hraw" as "(Hkst & Hcore & Hheur & (Hnc & Hcc & Hnl & Hlc & Hdb_rest) & (Hnw & Hwc & Hw_rest) & Hocc & Hext)".
      iStep (wp_decl_k_field_int _ "ccap"%pstring "clause_cap"%pstring) with "Hk Hst Hkst Hcc"; [solve_local_inc|];
        iIntros (ccap_p) "Hk Hst Hkst Hcc Hccap".
      iStep (wp_decl_k_field_int _ "ncl"%pstring "num_clauses"%pstring) with "Hk Hst Hkst Hnc"; [solve_local_inc|];
        iIntros (ncl_p) "Hk Hst Hkst Hnc Hncl".
      iStep (isp_wp_decl_int_sub_vars _ "rem_c"%pstring "ccap"%pstring "ncl"%pstring _ _
                ccap_p ncl_p 1 1 ccap ncl rem_c)
        with "Hccap Hncl";
        [discriminate | discriminate | solve_local_inc | solve_local_inc |
         unfold ccap, int_bound, MAX_ARENA_CAP in *; lia |
         unfold ncl, int_bound, MAX_ARENA_CAP in *; lia |
         unfold rem_c, ccap, ncl, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |];
        iIntros (remc_p) "Hccap Hncl Hremc".
      iStep (wp_decl_k_field_int _ "lcap"%pstring "lits_cap"%pstring) with "Hk Hst Hkst Hlc"; [solve_local_inc|];
        iIntros (lcap_p) "Hk Hst Hkst Hlc Hlcap".
      iStep (wp_decl_k_field_int _ "nlits"%pstring "num_lits"%pstring) with "Hk Hst Hkst Hnl"; [solve_local_inc|];
        iIntros (nlits_p) "Hk Hst Hkst Hnl Hnlits".
      iStep (isp_wp_decl_int_sub_vars _ "rem_l"%pstring "lcap"%pstring "nlits"%pstring _ _
                lcap_p nlits_p 1 1 lcap nlits rem_l)
        with "Hlcap Hnlits";
        [discriminate | discriminate | solve_local_inc | solve_local_inc |
         unfold lcap, int_bound, MAX_ARENA_CAP in *; lia |
         unfold nlits, int_bound, MAX_ARENA_CAP in *; lia |
         unfold rem_l, lcap, nlits, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |];
        iIntros (reml_p) "Hlcap Hnlits Hreml".
      iStep (wp_decl_k_field_int _ "wcap"%pstring "watch_cap"%pstring) with "Hk Hst Hkst Hwc"; [solve_local_inc|];
        iIntros (wcap_p) "Hk Hst Hkst Hwc Hwcap".
      iStep (wp_decl_k_field_int _ "nw"%pstring "num_watches"%pstring) with "Hk Hst Hkst Hnw"; [solve_local_inc|];
        iIntros (nw_p) "Hk Hst Hkst Hnw Hnw_l".
      iStep (isp_wp_decl_int_sub_vars _ "rem_w"%pstring "wcap"%pstring "nw"%pstring _ _
                wcap_p nw_p 1 1 wcap nw rem_w)
        with "Hwcap Hnw_l";
        [discriminate | discriminate | solve_local_inc | solve_local_inc |
         unfold wcap, int_bound, MAX_ARENA_CAP in *; lia |
         unfold nw, int_bound, MAX_ARENA_CAP in *; lia |
         unfold rem_w, wcap, nw, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |];
        iIntros (remw_p) "Hwcap Hnw_l Hremw".
      iApply (wp_decl_bool_const inc_tu); iIntros (ncmp_p) "Hncmp".
      iStep (isp_wp_stmt_if_lt_const_set_bool _ "rem_c"%pstring "need_compact"%pstring 1 _ _
                remc_p ncmp_p 1 rem_c false true)
        with "Hremc Hncmp";
        [solve_local_inc | solve_local_inc |
         unfold rem_c, ccap, ncl, int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |];
        iIntros "Hremc Hncmp".
      set (nc1 := if bool_decide (rem_c < 1) then true else false).
      iStep (isp_wp_stmt_if_gt_vars_set_bool _ "learnt_len"%pstring "rem_l"%pstring "need_compact"%pstring _ _
                ll_p reml_p ncmp_p 1 1 ll' rem_l nc1 true)
        with "Hll Hreml Hncmp";
        [solve_local_inc | solve_local_inc | solve_local_inc |
         unfold int_bound, MAX_KERNEL_VARS in *; lia |
         unfold rem_l, lcap, nlits, int_bound, MAX_ARENA_CAP in *; lia |];
        iIntros "Hll Hreml Hncmp".
      set (nc2 := if bool_decide (ll' > rem_l) then true else nc1).
      iStep (isp_wp_stmt_if_lt_const_set_bool _ "rem_w"%pstring "need_compact"%pstring 2 _ _
                remw_p ncmp_p 1 rem_w nc2 true)
        with "Hremw Hncmp";
        [solve_local_inc | solve_local_inc |
         unfold rem_w, wcap, nw, int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_2 |];
        iIntros "Hremw Hncmp".
      set (nc3 := if bool_decide (rem_w < 2) then true else nc2).
      match goal with
      | |- _ (wp_block inc_tu ?ρ_nc (Sif _ _ _ _ _ :: ?ss_post_cmp) ?K_nc) =>
        assert (Hafter_cmp : forall kd_post : KernelData,
          KernelInv F_orig kd_post ->
          kd_post.(kd_core).(kc_unsat) = false ->
          kd_post.(kd_core).(kc_max_var) = N ->
          kd_post.(kd_core).(kc_level) = bt_lvl ->
          kd_post.(kd_heur) = kd_bt.(kd_heur) ->
          kd_post.(kd_ext)  = kd_bt.(kd_ext) ->
          F_irred_of kd_post = F_irred_of kd_bt ->
          kd_post.(kd_core).(l_trail)   = kd_bt.(kd_core).(l_trail) ->
          kd_post.(kd_core).(l_control) = kd_bt.(kd_core).(l_control) ->
          (forall l : Z, assign_of_core kd_post.(kd_core) l = assign_of_core kd_bt.(kd_core) l) ->
          (forall v : Z, elim_of_core kd_post.(kd_core) v = elim_of_core kd_bt.(kd_core) v) ->
          (forall v : Z, vlevel_of_core kd_post.(kd_core) v = vlevel_of_core kd_bt.(kd_core) v) ->
          (forall d : nat, (d <= Z.to_nat bt_lvl)%nat ->
             level_counts_of kd_post.(kd_core) d = level_counts_of kd0.(kd_core) d) ->
          denoteModule inc_tu **
          ncmp_p  |-> primR Tbool 1$m (Vbool nc3) **
          remw_p  |-> primR Tint 1$m (Vint rem_w) **
          nw_p    |-> primR Tint 1$m (Vint nw) **
          wcap_p  |-> primR Tint 1$m (Vint wcap) **
          reml_p  |-> primR Tint 1$m (Vint rem_l) **
          nlits_p |-> primR Tint 1$m (Vint nlits) **
          lcap_p  |-> primR Tint 1$m (Vint lcap) **
          remc_p  |-> primR Tint 1$m (Vint rem_c) **
          ncl_p   |-> primR Tint 1$m (Vint ncl) **
          ccap_p  |-> primR Tint 1$m (Vint ccap) **
          ll_p    |-> primR Tint 1$m (Vint ll') **
          uip_p   |-> primR Tint 1$m (Vint uip_lit) **
          glue_p  |-> primR Tint 1$m (Vint glue_fin) **
          this    |-> structR inc_cls 1$m **
          this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) **
          kernel_rawR kp 1 kd_post **
          (Forall kd_final : KernelData,
             [| let idt_fin :=
                  {| id_ctrl :=
                       {| ic_kp              := kp;
                          ic_var_cap         := idt0.(id_ctrl).(ic_var_cap);
                          ic_perm_unsat      := false;
                          ic_assump_conflict := idt0.(id_ctrl).(ic_assump_conflict);
                          ic_assump_level    := al' |};
                     id_orig    := idt0.(id_orig);
                     id_prot    := idt0.(id_prot);
                     id_query   := idt0.(id_query);
                     id_scratch := idt0.(id_scratch);
                     id_kd      := kd_final |} in
                idt0.(id_ctrl).(ic_kp) = kp ->
                IncActiveInv F_Added C_pending CB_pending idt_fin /\
                kd_final.(kd_core).(kc_max_var) = N /\
                kd_final.(kd_core).(kc_unsat) = false /\
                (kernel_solver_fuel kd_final < kernel_solver_fuel kd0)%nat |] -*
             ll_p   |-> primR Tint 1$m (Vint ll') -*
             uip_p  |-> primR Tint 1$m (Vint uip_lit) -*
             glue_p |-> primR Tint 1$m (Vint glue_fin) -*
             this   |-> structR inc_cls 1$m -*
             this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr kp) -*
             kernel_rawR kp 1 kd_final -*
             K Normal)
          |-- wp_block inc_tu ρ_nc ss_post_cmp K_nc)
      end.
      { intros kd_post Hinv_p Hnu_p Hmv_p Hlvl_p Hheur_p Hext_p HF_p Htr_p Hctrl_p Hass_p Hel_p Hvl_p Hcnt_p.
        pose proof (kinv_core  F_orig kd_post Hinv_p) as Hcwf_p.
        pose proof (cwf_tsz_bnd _ _ Hcwf_p) as Htsz_p_b.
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
        assert (Hel_post_0 : forall v : Z, elim_of_core kd_post.(kd_core) v = elim_of_core kd0.(kd_core) v)
          by (intros v; rewrite (Hel_p v); exact (Hel_bt v)).
        assert (Hass_post : forall d : Z, 1 <= d <= al' ->
          In (z_nth kd_post.(kd_core).(l_trail) (control_of_core kd_post.(kd_core) d) 0)
             (assump_list_of idt0.(id_query))).
        { intros d Hd; unfold control_of_core; rewrite Htr_p Hctrl_p; exact (Hass_bt d Hd). }
        assert (Habove_post : bt_lvl > al' ->
          (forall a : Z, In a (assump_list_of idt0.(id_query)) ->
             assign_of_core kd_post.(kd_core) a = 1 /\
             vlevel_of_core kd_post.(kd_core) (SatModel.lit_var a) <= al') /\
          (idt0.(id_query).(iq_has_constraint) = true ->
             exists cl : Z,
               In cl (take (Z.to_nat idt0.(id_query).(iq_csz)) idt0.(id_query).(l_cbuf)) /\
               assign_of_core kd_post.(kd_core) cl = 1 /\
               vlevel_of_core kd_post.(kd_core) (SatModel.lit_var cl) <= al' + 1)).
        { intros Hgt; destruct (Habove_bt Hgt) as [HA_b HC_b]; split.
          - intros a Ha; rewrite Hass_p Hvl_p; exact (HA_b a Ha).
          - intros Hhc; destruct (HC_b Hhc) as [cl Hcl]; exists cl; rewrite Hass_p Hvl_p; exact Hcl. }
        assert (Hwf_sl_p : List.Forall (fun q =>
          CdclModel.valid_lit_n kd_post.(kd_core).(kc_max_var) q /\
          elim_of_core kd_post.(kd_core) (SatModel.lit_var q) = false /\
          assign_of_core kd_post.(kd_core) q = -1 /\
          vlevel_of_core kd_post.(kd_core) (SatModel.lit_var q) <= kd_post.(kd_core).(kc_level))
          (z_slice lb_fin 1 (ll' - 1))).
        { rewrite Hmv_p Hlvl_p; eapply List.Forall_impl; [|exact Hwf_sl].
          intros q (H1 & H2 & H3 & H4); rewrite Hel_p Hass_p Hvl_p.
          exact (conj H1 (conj H2 (conj H3 H4))). }
        assert (Hent_p : SatModel.entails (F_irred_of kd_post) (uip_lit :: z_slice lb_fin 1 (ll' - 1)))
          by (rewrite HF_p; exact Hent_bt).
        set (ccap2  := kd_post.(kd_db).(kdb_clause_cap)).
        set (ncl2   := kd_post.(kd_db).(kdb_num_clauses)).
        set (fit_c  := ccap2 - ncl2).
        set (lcap2  := kd_post.(kd_db).(kdb_lits_cap)).
        set (nlits2 := kd_post.(kd_db).(kdb_num_lits)).
        set (fit_l  := lcap2 - nlits2).
        set (wcap2  := kd_post.(kd_watch).(kw_watch_cap)).
        set (nw2    := kd_post.(kd_watch).(kw_num_watches)).
        set (fit_w  := wcap2 - nw2).
        iIntros "(#Hmod & Hncmp & Hremw & Hnw_l & Hwcap_l & Hreml & Hnlits_l & Hlcap_l & Hremc & Hncl_l & Hccap_l & Hll & Huip & Hglue & Hst & Hk & Hraw & HK)".
        unfold kernel_rawR, dbR, watchR.
        iDestruct "Hraw" as "(Hkst & Hcore & Hheur & (Hnc & Hcc & Hnl & Hlc & Hdb_rest) & (Hnw & Hwc & Hw_rest) & Hocc & Hext)".
        iStep (wp_decl_k_field_int _ "ccap2"%pstring "clause_cap"%pstring) with "Hk Hst Hkst Hcc"; [solve_local_inc|];
          iIntros (ccap2_p) "Hk Hst Hkst Hcc Hccap2".
        iStep (wp_decl_k_field_int _ "ncl2"%pstring "num_clauses"%pstring) with "Hk Hst Hkst Hnc"; [solve_local_inc|];
          iIntros (ncl2_p) "Hk Hst Hkst Hnc Hncl2".
        iStep (isp_wp_decl_int_sub_vars _ "fit_c"%pstring "ccap2"%pstring "ncl2"%pstring _ _
                  ccap2_p ncl2_p 1 1 ccap2 ncl2 fit_c)
          with "Hccap2 Hncl2";
          [discriminate | discriminate | solve_local_inc | solve_local_inc |
           unfold ccap2, int_bound, MAX_ARENA_CAP in *; lia |
           unfold ncl2, int_bound, MAX_ARENA_CAP in *; lia |
           unfold fit_c, ccap2, ncl2, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |];
          iIntros (fitc_p) "Hccap2 Hncl2 Hfitc".
        iStep (wp_decl_k_field_int _ "lcap2"%pstring "lits_cap"%pstring) with "Hk Hst Hkst Hlc"; [solve_local_inc|];
          iIntros (lcap2_p) "Hk Hst Hkst Hlc Hlcap2".
        iStep (wp_decl_k_field_int _ "nlits2"%pstring "num_lits"%pstring) with "Hk Hst Hkst Hnl"; [solve_local_inc|];
          iIntros (nlits2_p) "Hk Hst Hkst Hnl Hnlits2".
        iStep (isp_wp_decl_int_sub_vars _ "fit_l"%pstring "lcap2"%pstring "nlits2"%pstring _ _
                  lcap2_p nlits2_p 1 1 lcap2 nlits2 fit_l)
          with "Hlcap2 Hnlits2";
          [discriminate | discriminate | solve_local_inc | solve_local_inc |
           unfold lcap2, int_bound, MAX_ARENA_CAP in *; lia |
           unfold nlits2, int_bound, MAX_ARENA_CAP in *; lia |
           unfold fit_l, lcap2, nlits2, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |];
          iIntros (fitl_p) "Hlcap2 Hnlits2 Hfitl".
        iStep (wp_decl_k_field_int _ "wcap2"%pstring "watch_cap"%pstring) with "Hk Hst Hkst Hwc"; [solve_local_inc|];
          iIntros (wcap2_p) "Hk Hst Hkst Hwc Hwcap2".
        iStep (wp_decl_k_field_int _ "nw2"%pstring "num_watches"%pstring) with "Hk Hst Hkst Hnw"; [solve_local_inc|];
          iIntros (nw2_p) "Hk Hst Hkst Hnw Hnw2".
        iStep (isp_wp_decl_int_sub_vars _ "fit_w"%pstring "wcap2"%pstring "nw2"%pstring _ _
                  wcap2_p nw2_p 1 1 wcap2 nw2 fit_w)
          with "Hwcap2 Hnw2";
          [discriminate | discriminate | solve_local_inc | solve_local_inc |
           unfold wcap2, int_bound, MAX_ARENA_CAP in *; lia |
           unfold nw2, int_bound, MAX_ARENA_CAP in *; lia |
           unfold fit_w, wcap2, nw2, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |];
          iIntros (fitw_p) "Hwcap2 Hnw2 Hfitw".
        iApply (wp_decl_bool_const inc_tu); iIntros (capp_p) "Hcapp".
        iStep (isp_wp_stmt_if_lt_const_set_bool _ "fit_c"%pstring "can_append"%pstring 1 _ _
                  fitc_p capp_p 1 fit_c true false)
          with "Hfitc Hcapp";
          [solve_local_inc | solve_local_inc |
           unfold fit_c, ccap2, ncl2, int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_1 |];
          iIntros "Hfitc Hcapp".
        set (ca1 := if bool_decide (fit_c < 1) then false else true).
        iStep (isp_wp_stmt_if_gt_vars_set_bool _ "learnt_len"%pstring "fit_l"%pstring "can_append"%pstring _ _
                  ll_p fitl_p capp_p 1 1 ll' fit_l ca1 false)
          with "Hll Hfitl Hcapp";
          [solve_local_inc | solve_local_inc | solve_local_inc |
           unfold int_bound, MAX_KERNEL_VARS in *; lia |
           unfold fit_l, lcap2, nlits2, int_bound, MAX_ARENA_CAP in *; lia |];
          iIntros "Hll Hfitl Hcapp".
        set (ca2 := if bool_decide (ll' > fit_l) then false else ca1).
        iStep (isp_wp_stmt_if_lt_const_set_bool _ "fit_w"%pstring "can_append"%pstring 2 _ _
                  fitw_p capp_p 1 fit_w ca2 false)
          with "Hfitw Hcapp";
          [solve_local_inc | solve_local_inc |
           unfold fit_w, wcap2, nw2, int_bound, MAX_ARENA_CAP in *; lia | exact int_bound_2 |];
          iIntros "Hfitw Hcapp".
        set (ca3 := if bool_decide (fit_w < 2) then false else ca2).
        iStep (wp_block_if_seq_r inc_tu _ _ _ _ _ _ ca3
                  (capp_p |-> primR Tbool 1$m (Vbool ca3)))
          with "Hcapp";
          [intros ?; apply wp_op_local_bool_only; solve_local_inc |].
        iSplit; iIntros (Hca3) "Hcapp".
        - (* `can_append = true`: `append_learnt_buf(ll', 1, glue_fin)` + `assign_lit(uip_lit, new_cid)`! *)
          assert (Hfit_ok :
            kd_post.(kd_db).(kdb_num_clauses) < kd_post.(kd_db).(kdb_clause_cap) /\
            kd_post.(kd_db).(kdb_num_lits) + ll' <= kd_post.(kd_db).(kdb_lits_cap)).
          { unfold ca3, ca2, ca1, fit_c, fit_l, fit_w, ccap2, ncl2, lcap2, nlits2, wcap2, nw2 in Hca3.
            destruct (bool_decide_reflect (kd_post.(kd_watch).(kw_watch_cap) - kd_post.(kd_watch).(kw_num_watches) < 2)); [discriminate|].
            destruct (bool_decide_reflect (ll' > kd_post.(kd_db).(kdb_lits_cap) - kd_post.(kd_db).(kdb_num_lits))); [discriminate|].
            destruct (bool_decide_reflect (kd_post.(kd_db).(kdb_clause_cap) - kd_post.(kd_db).(kdb_num_clauses) < 1)); [discriminate|].
            lia. }
          assert (Hvalid_take :
            List.Forall (fun l => CdclModel.valid_lit_n kd_post.(kd_core).(kc_max_var) l /\
                                  elim_of_core kd_post.(kd_core) (SatModel.lit_var l) = false)
                        (take (Z.to_nat ll') lb_fin)).
          { rewrite (take_learnt_buf_cons lb_fin ll' ltac:(lia)) Hlb0.
            constructor; [rewrite Hmv_p; exact (conj Hv_u Hel_u_p)|].
            eapply List.Forall_impl; [|exact Hwf_sl_p].
            intros q (H1 & H2 & _); exact (conj H1 H2). }
          unfold heurR.
          iDestruct "Hheur" as "(Hcf & Hridx & Hnres & Hnred & Hninp & Hrrem & Hbump & Hstmp & Hps & Hpa & Hpls & Hplr & Hlvs & Hla & Hlls & Hllb)".
          iEval (rewrite Hlb_p) in "Hllb".
          iAssert (dbR kp 1 kd_post.(kd_db)) with "[Hnc Hcc Hnl Hlc Hdb_rest]" as "Hdb";
            [unfold dbR; iFrame|].
          iAssert (watchR kp 1 kd_post.(kd_watch)) with "[Hnw Hwc Hw_rest]" as "Hwatch";
            [unfold watchR; iFrame|].
          set (new_cid := kd_post.(kd_db).(kdb_num_clauses)).
          iStep (wp_decl_k_append_learnt_vars _ "new_cid"%pstring "learnt_len"%pstring "glue"%pstring _ _
                    this kp ll_p glue_p kd_post.(kd_heur).(p_learnt) 1 1 1 1 1 1 1
                    kd_post.(kd_core).(kc_max_var) ll' glue_fin (elim_of_core kd_post.(kd_core))
                    lb_fin kd_post.(kd_db) kd_post.(kd_watch))
            with "Hmod Hk Hst Hkst Hplr Hllb Hdb Hwatch Hll Hglue";
            [discriminate | discriminate | solve_local_inc | solve_local_inc | solve_local_inc |
             rewrite Hmv_p; exact HN_b | exact Hdb_p | exact Hw_p |
             rewrite Hmv_p; exact Hllb | exact Hib_lb |
             exact (proj1 Hfit_ok) | exact (proj2 Hfit_ok) |
             rewrite Hmv_p; lia | unfold int_bound, MAX_KERNEL_VARS in *; lia | exact Hvalid_take |].
          iIntros (ncid_p db_app w_app) "(%Hdb_a & %Hw_a & %Hnc_a & %Hcc_a & %Hlc_a & %Hcl_a & %Hg_a & %Hold_a & %Hirr_a) Hk Hst Hkst Hplr Hllb Hdb Hwatch Hll Hglue Hncid".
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
            intros q (H1 & _ & H3 & H4); exact (conj H1 (conj H3 H4)). }
          destruct (analyze_uip_assign_fuel_lt F_orig kd0 kd_app uip_lit new_cid bt_lvl
                      (z_slice lb_fin 1 (ll' - 1))
                      Hinv0 Hinv_app Hnu_p Hmv_p Hlvl_p Hbt_b Hrrem_p Hcnt_p
                      (ltac:(simpl; rewrite Hmv_p; exact Hv_u)) Hel_u_p Ha_u_p Hwf_tl_app
                      (ltac:(rewrite HF_app; exact Hent_p)) (or_intror Hrc_app))
            as [Htsz_lt [Hinv_f [Hmv_f Hfuel_or]]].
          pose proof (kinv_core F_orig kd_app Hinv_app) as Hcwf_app; simpl in Hcwf_app.
          set (kd_final := {| kd_core  := core_assign_lit kd_post.(kd_core) uip_lit new_cid;
                              kd_heur  := kd_post.(kd_heur);
                              kd_db    := db_app;
                              kd_watch := w_app;
                              kd_occ   := kd_post.(kd_occ);
                              kd_ext   := kd_post.(kd_ext) |}).
          assert (Hnu_f : kd_final.(kd_core).(kc_unsat) = false) by (simpl; exact Hnu_p).
          assert (Hfuel_f : (kernel_solver_fuel kd_final < kernel_solver_fuel kd0)%nat)
            by (destruct Hfuel_or as [Hbad | [_ Hf]]; [rewrite Hnu_f in Hbad; discriminate | exact Hf]).
          (* Clean unified proof of `InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd_final)`
             for BOTH `bt_lvl = 0` and `bt_lvl > 0`: *)
          assert (Heq_irr_f : InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd_final)).
          { destruct (Z.eq_dec bt_lvl 0) as [Hbt0 | Hbt_pos].
            - assert (Hent_u0 : SatModel.entails (F_irred_of kd_app) [uip_lit]).
              { intros V HV.
                pose proof (falsified_clause_neg_decisions_entail F_orig kd_app uip_lit
                              (z_slice lb_fin 1 (ll' - 1))
                              Hinv_app Hnu_p (ltac:(simpl; rewrite Hlvl_p; exact Hwf_tl_app))
                              (ltac:(rewrite HF_app; exact Hent_p)) V HV) as Hsat_u.
                unfold neg_decisions_up_to in Hsat_u; simpl in Hsat_u.
                rewrite Hlvl_p Hbt0 /= in Hsat_u; exact Hsat_u. }
              destruct (level0_assign_unit_preserves_kernel_inv F_orig kd_app uip_lit
                          Hinv_app Hnu_p (eq_trans Hlvl_p Hbt0)
                          (ltac:(simpl; rewrite Hmv_p; exact Hv_u)) Hel_u_p Ha_u_p Hent_u0)
                as [_ Heq_u].
              rewrite -HF_bt -HF_p -HF_app; exact Heq_u.
            - assert (Hl0_same : level0_trail_lits (core_assign_lit kd_post.(kd_core) uip_lit new_cid) =
                                 level0_trail_lits kd_post.(kd_core)).
              { unfold level0_trail_lits, trail_list; simpl.
                replace (Z.to_nat (kd_post.(kd_core).(kc_trail_sz) + 1))
                  with (S (Z.to_nat kd_post.(kd_core).(kc_trail_sz))) by lia.
                rewrite (take_S_lookup_Z (<[Z.to_nat kd_post.(kd_core).(kc_trail_sz) := uip_lit]> kd_post.(kd_core).(l_trail))
                           (Z.to_nat kd_post.(kd_core).(kc_trail_sz)) uip_lit);
                  [|apply list_lookup_insert_eq; pose proof (cwf_len_trail _ _ Hcwf_p); lia].
                rewrite take_insert_ge_Z; [|lia].
                rewrite filter_app; cbn [List.filter].
                assert (Hvl_u : vlevel_of_core (core_assign_lit kd_post.(kd_core) uip_lit new_cid) (SatModel.lit_var uip_lit) = bt_lvl).
                { unfold vlevel_of_core; simpl; rewrite Hmv_p.
                  pose proof (CdclModel.valid_lit_n_var _ _ Hv_u).
                  replace ((1 <=? SatModel.lit_var uip_lit) && (SatModel.lit_var uip_lit <=? N)) with true by lia.
                  unfold SatModel.lit_var; rewrite z_nth_insert_eq;
                    [exact Hlvl_p | pose proof (cwf_len_vlevel _ _ Hcwf_p); unfold SatModel.lit_var in *; lia]. }
                rewrite Hvl_u; replace (bt_lvl =? 0) with false by lia; rewrite app_nil_r.
                apply filter_ext_in; intros x Hx.
                apply In_iff_lookup in Hx as [idx Hidx]; apply lookup_take_Some in Hidx as [Hlk_x Hidx_lt].
                destruct (cwf_trail_entries _ _ Hcwf_p (Z.of_nat idx) ltac:(lia)) as [li [Hli [Hvli [_ [Hax _]]]]].
                rewrite Nat2Z.id Hlk_x in Hli; inversion Hli; subst li.
                assert (Hne_vx : SatModel.lit_var x <> SatModel.lit_var uip_lit).
                { intros Heq_v; destruct (cwf_vals_sym _ _ Hcwf_p x Hvli);
                    destruct (cwf_vals_sym _ _ Hcwf_p uip_lit (ltac:(rewrite Hmv_p; exact Hv_u)));
                    unfold SatModel.lit_var in Heq_v;
                    assert (Hsign : x = uip_lit \/ x = -uip_lit) by lia;
                    destruct Hsign as [-> | ->]; lia. }
                unfold vlevel_of_core; simpl; rewrite Hmv_p.
                pose proof (CdclModel.valid_lit_n_var _ _ Hvli) as Hxv_b; rewrite Hmv_p in Hxv_b.
                replace ((1 <=? SatModel.lit_var x) && (SatModel.lit_var x <=? N)) with true by lia.
                unfold SatModel.lit_var in *; rewrite z_nth_insert_ne;
                  [reflexivity | lia | lia | pose proof (cwf_len_vlevel _ _ Hcwf_p); lia]. }
              rewrite -HF_bt -HF_p; unfold F_irred_of, level0_unit_clauses; simpl;
                rewrite Hl0_same Hirr_a; exact (InprocessingModel.equiv_cnf_refl _). }
          iStep (wp_stmt_k_assign_lit_vars _ "uip_lit"%pstring "new_cid"%pstring [] _
                    this kp uip_p ncid_p 1 1 1 1 1 db_app.(kdb_num_clauses) uip_lit new_cid kd_post.(kd_core))
            with "Hmod Hk Hst Hkst Hcore Huip Hncid";
            [solve_local_inc | solve_local_inc | solve_local_inc | exact Hcwf_app |
             rewrite Hmv_p; exact Hv_u | exact Hel_u_p | exact Ha_u_p | exact Hib_ncid |].
          iIntros "Hk Hst Hkst Hcore Huip Hncid".
          iEval (rewrite -Hlb_p) in "Hllb".
          iApply wp_block_nil.
          iApply (Kdel_int_elim ncid_p new_cid); [done|]. iFrame "Hncid".
          iApply Kseq_elim_normal. iApply wp_block_nil.
          iApply (Kdel_bool_elim capp_p ca3); [done|]. iFrame "Hcapp".
          iApply (Kdel_int_elim fitw_p fit_w); [done|]. iFrame "Hfitw".
          iApply (Kdel_int_elim nw2_p nw2); [done|]. iFrame "Hnw2".
          iApply (Kdel_int_elim wcap2_p wcap2); [done|]. iFrame "Hwcap2".
          iApply (Kdel_int_elim fitl_p fit_l); [done|]. iFrame "Hfitl".
          iApply (Kdel_int_elim nlits2_p nlits2); [done|]. iFrame "Hnlits2".
          iApply (Kdel_int_elim lcap2_p lcap2); [done|]. iFrame "Hlcap2".
          iApply (Kdel_int_elim fitc_p fit_c); [done|]. iFrame "Hfitc".
          iApply (Kdel_int_elim ncl2_p ncl2); [done|]. iFrame "Hncl2".
          iApply (Kdel_int_elim ccap2_p ccap2); [done|]. iFrame "Hccap2".
          iApply (Kdel_bool_elim ncmp_p nc3); [done|]. iFrame "Hncmp".
          iApply (Kdel_int_elim remw_p rem_w); [done|]. iFrame "Hremw".
          iApply (Kdel_int_elim nw_p nw); [done|]. iFrame "Hnw_l".
          iApply (Kdel_int_elim wcap_p wcap); [done|]. iFrame "Hwcap_l".
          iApply (Kdel_int_elim reml_p rem_l); [done|]. iFrame "Hreml".
          iApply (Kdel_int_elim nlits_p nlits); [done|]. iFrame "Hnlits_l".
          iApply (Kdel_int_elim lcap_p lcap); [done|]. iFrame "Hlcap_l".
          iApply (Kdel_int_elim remc_p rem_c); [done|]. iFrame "Hremc".
          iApply (Kdel_int_elim ncl_p ncl); [done|]. iFrame "Hncl_l".
          iApply (Kdel_int_elim ccap_p ccap); [done|]. iFrame "Hccap_l".
          iApply Kseq_elim_normal. iApply wp_block_nil.
          iApply ("HK" $! kd_final
                    with "[%] Hll Huip Hglue Hst Hk [Hkst Hcore Hcf Hridx Hnres Hnred Hninp Hrrem Hbump Hstmp Hps Hpa Hpls Hplr Hlvs Hla Hlls Hllb Hdb Hwatch Hocc Hext]").
          + intros Hkp_eq; subst kp.
            pose proof (active_uip_final_preserves_inv F_Added C_pending CB_pending idt0
                          kd_post.(kd_core) kd_final uip_lit new_cid bt_lvl
                          Hact0 Hpu0 Hnu0 Hbt_b (or_intror Hcwf_app)
                          Hmv_p Hnu_p Hlvl_p
                          (ltac:(change (0 <= kc_trail_sz (kd_core kd_post) < N);
                                 rewrite <- Hmv_p; exact Htsz_lt))
                          Hv_u Hel_u_p Ha_u_p Hel_post_0 Hass_post Habove_post
                          eq_refl (eq_trans Hext_p Hext_bt) Heq_irr_f Hinv_f) as Hact_fin.
            exact (conj Hact_fin (conj Hmv_f (conj Hnu_f Hfuel_f))).
          + unfold kernel_rawR, heurR; simpl; iFrame.
        - (* `can_append = false`: fallback `k->assign_lit(uip_lit, -1)`! *)
          assert (Hwf_tl_p : List.Forall (fun q =>
            CdclModel.valid_lit_n kd_post.(kd_core).(kc_max_var) q /\
            assign_of_core kd_post.(kd_core) q = -1 /\
            vlevel_of_core kd_post.(kd_core) (SatModel.lit_var q) <= bt_lvl)
            (z_slice lb_fin 1 (ll' - 1))).
          { rewrite -Hlvl_p; eapply List.Forall_impl; [|exact Hwf_sl_p].
            intros q (H1 & _ & H3 & H4); exact (conj H1 (conj H3 H4)). }
          destruct (analyze_uip_assign_fuel_lt F_orig kd0 kd_post uip_lit (-1) bt_lvl
                      (z_slice lb_fin 1 (ll' - 1))
                      Hinv0 Hinv_p Hnu_p Hmv_p Hlvl_p Hbt_b Hrrem_p Hcnt_p
                      (ltac:(rewrite Hmv_p; exact Hv_u)) Hel_u_p Ha_u_p Hwf_tl_p Hent_p (or_introl eq_refl))
            as [Htsz_lt [Hinv_f [Hmv_f Hfuel_or]]].
          set (kd_final := {| kd_core  := core_assign_lit kd_post.(kd_core) uip_lit (-1);
                              kd_heur  := kd_post.(kd_heur);
                              kd_db    := kd_post.(kd_db);
                              kd_watch := kd_post.(kd_watch);
                              kd_occ   := kd_post.(kd_occ);
                              kd_ext   := kd_post.(kd_ext) |}).
          assert (Hnu_f : kd_final.(kd_core).(kc_unsat) = false) by (simpl; exact Hnu_p).
          assert (Hfuel_f : (kernel_solver_fuel kd_final < kernel_solver_fuel kd0)%nat)
            by (destruct Hfuel_or as [Hbad | [_ Hf]]; [rewrite Hnu_f in Hbad; discriminate | exact Hf]).
          assert (Heq_irr_f : InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd_final)).
          { destruct (Z.eq_dec bt_lvl 0) as [Hbt0 | Hbt_pos].
            - assert (Hent_u0 : SatModel.entails (F_irred_of kd_post) [uip_lit]).
              { intros V HV.
                pose proof (falsified_clause_neg_decisions_entail F_orig kd_post uip_lit
                              (z_slice lb_fin 1 (ll' - 1))
                              Hinv_p Hnu_p (ltac:(rewrite Hlvl_p; exact Hwf_tl_p)) Hent_p V HV) as Hsat_u.
                unfold neg_decisions_up_to in Hsat_u; rewrite Hlvl_p Hbt0 /= in Hsat_u; exact Hsat_u. }
              destruct (level0_assign_unit_preserves_kernel_inv F_orig kd_post uip_lit
                          Hinv_p Hnu_p (eq_trans Hlvl_p Hbt0)
                          (ltac:(rewrite Hmv_p; exact Hv_u)) Hel_u_p Ha_u_p Hent_u0)
                as [_ Heq_u].
              rewrite -HF_bt -HF_p; exact Heq_u.
            - assert (Hl0_same : level0_trail_lits (core_assign_lit kd_post.(kd_core) uip_lit (-1)) =
                                 level0_trail_lits kd_post.(kd_core)).
              { unfold level0_trail_lits, trail_list; simpl.
                replace (Z.to_nat (kd_post.(kd_core).(kc_trail_sz) + 1))
                  with (S (Z.to_nat kd_post.(kd_core).(kc_trail_sz))) by lia.
                rewrite (take_S_lookup_Z (<[Z.to_nat kd_post.(kd_core).(kc_trail_sz) := uip_lit]> kd_post.(kd_core).(l_trail))
                           (Z.to_nat kd_post.(kd_core).(kc_trail_sz)) uip_lit);
                  [|apply list_lookup_insert_eq; pose proof (cwf_len_trail _ _ Hcwf_p); lia].
                rewrite take_insert_ge_Z; [|lia].
                rewrite filter_app; cbn [List.filter].
                assert (Hvl_u : vlevel_of_core (core_assign_lit kd_post.(kd_core) uip_lit (-1)) (SatModel.lit_var uip_lit) = bt_lvl).
                { unfold vlevel_of_core; simpl; rewrite Hmv_p.
                  pose proof (CdclModel.valid_lit_n_var _ _ Hv_u).
                  replace ((1 <=? SatModel.lit_var uip_lit) && (SatModel.lit_var uip_lit <=? N)) with true by lia.
                  unfold SatModel.lit_var; rewrite z_nth_insert_eq;
                    [exact Hlvl_p | pose proof (cwf_len_vlevel _ _ Hcwf_p); unfold SatModel.lit_var in *; lia]. }
                rewrite Hvl_u; replace (bt_lvl =? 0) with false by lia; rewrite app_nil_r.
                apply filter_ext_in; intros x Hx.
                apply In_iff_lookup in Hx as [idx Hidx]; apply lookup_take_Some in Hidx as [Hlk_x Hidx_lt].
                destruct (cwf_trail_entries _ _ Hcwf_p (Z.of_nat idx) ltac:(lia)) as [li [Hli [Hvli [_ [Hax _]]]]].
                rewrite Nat2Z.id Hlk_x in Hli; inversion Hli; subst li.
                assert (Hne_vx : SatModel.lit_var x <> SatModel.lit_var uip_lit).
                { intros Heq_v; destruct (cwf_vals_sym _ _ Hcwf_p x Hvli);
                    destruct (cwf_vals_sym _ _ Hcwf_p uip_lit (ltac:(rewrite Hmv_p; exact Hv_u)));
                    unfold SatModel.lit_var in Heq_v;
                    assert (Hsign : x = uip_lit \/ x = -uip_lit) by lia;
                    destruct Hsign as [-> | ->]; lia. }
                unfold vlevel_of_core; simpl; rewrite Hmv_p.
                pose proof (CdclModel.valid_lit_n_var _ _ Hvli) as Hxv_b; rewrite Hmv_p in Hxv_b.
                replace ((1 <=? SatModel.lit_var x) && (SatModel.lit_var x <=? N)) with true by lia.
                unfold SatModel.lit_var in *; rewrite z_nth_insert_ne;
                  [reflexivity | lia | lia | pose proof (cwf_len_vlevel _ _ Hcwf_p); lia]. }
              rewrite -HF_bt -HF_p; unfold F_irred_of, level0_unit_clauses; simpl;
                rewrite Hl0_same; exact (InprocessingModel.equiv_cnf_refl _). }
          iStep (wp_stmt_k_assign_lit_neg1 _ "uip_lit"%pstring [] _
                    this kp uip_p 1 1 1 1 kd_post.(kd_db).(kdb_num_clauses) uip_lit kd_post.(kd_core))
            with "Hmod Hk Hst Hkst Hcore Huip";
            [solve_local_inc | solve_local_inc | exact Hcwf_p |
             rewrite Hmv_p; exact Hv_u | exact Hel_u_p | exact Ha_u_p |].
          iIntros "Hk Hst Hkst Hcore Huip".
          iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
          iApply (Kdel_bool_elim capp_p ca3); [done|]. iFrame "Hcapp".
          iApply (Kdel_int_elim fitw_p fit_w); [done|]. iFrame "Hfitw".
          iApply (Kdel_int_elim nw2_p nw2); [done|]. iFrame "Hnw2".
          iApply (Kdel_int_elim wcap2_p wcap2); [done|]. iFrame "Hwcap2".
          iApply (Kdel_int_elim fitl_p fit_l); [done|]. iFrame "Hfitl".
          iApply (Kdel_int_elim nlits2_p nlits2); [done|]. iFrame "Hnlits2".
          iApply (Kdel_int_elim lcap2_p lcap2); [done|]. iFrame "Hlcap2".
          iApply (Kdel_int_elim fitc_p fit_c); [done|]. iFrame "Hfitc".
          iApply (Kdel_int_elim ncl2_p ncl2); [done|]. iFrame "Hncl2".
          iApply (Kdel_int_elim ccap2_p ccap2); [done|]. iFrame "Hccap2".
          iApply (Kdel_bool_elim ncmp_p nc3); [done|]. iFrame "Hncmp".
          iApply (Kdel_int_elim remw_p rem_w); [done|]. iFrame "Hremw".
          iApply (Kdel_int_elim nw_p nw); [done|]. iFrame "Hnw_l".
          iApply (Kdel_int_elim wcap_p wcap); [done|]. iFrame "Hwcap_l".
          iApply (Kdel_int_elim reml_p rem_l); [done|]. iFrame "Hreml".
          iApply (Kdel_int_elim nlits_p nlits); [done|]. iFrame "Hnlits_l".
          iApply (Kdel_int_elim lcap_p lcap); [done|]. iFrame "Hlcap_l".
          iApply (Kdel_int_elim remc_p rem_c); [done|]. iFrame "Hremc".
          iApply (Kdel_int_elim ncl_p ncl); [done|]. iFrame "Hncl_l".
          iApply (Kdel_int_elim ccap_p ccap); [done|]. iFrame "Hccap_l".
          iApply Kseq_elim_normal. iApply wp_block_nil.
          iApply ("HK" $! kd_final
                    with "[%] Hll Huip Hglue Hst Hk [Hkst Hcore Hheur Hnc Hcc Hnl Hlc Hdb_rest Hnw Hwc Hw_rest Hocc Hext]").
          + intros Hkp_eq; subst kp.
            pose proof (active_uip_final_preserves_inv F_Added C_pending CB_pending idt0
                          kd_post.(kd_core) kd_final uip_lit (-1) bt_lvl
                          Hact0 Hpu0 Hnu0 Hbt_b (or_intror Hcwf_p)
                          Hmv_p Hnu_p Hlvl_p
                          (ltac:(change (0 <= kc_trail_sz (kd_core kd_post) < N);
                                 rewrite <- Hmv_p; exact Htsz_lt))
                          Hv_u Hel_u_p Ha_u_p Hel_post_0 Hass_post Habove_post
                          eq_refl (eq_trans Hext_p Hext_bt) Heq_irr_f Hinv_f) as Hact_fin.
            exact (conj Hact_fin (conj Hmv_f (conj Hnu_f Hfuel_f))).
          + unfold kernel_rawR, dbR, watchR; simpl; iFrame. }
      (* Step `if (need_compact) k->compact_clauses(true);` into `Hafter_cmp`: *)
      iStep (wp_block_if_then_r inc_tu _ _ _ _ _ nc3
                (ncmp_p |-> primR Tbool 1$m (Vbool nc3)))
        with "Hncmp";
        [intros ?; apply wp_op_local_bool_only; solve_local_inc |].
      iSplit; iIntros (Hnc3) "Hncmp".
      + iAssert (kernel_rawR kp 1 kd_bt)
          with "[Hkst Hcore Hheur Hnc Hcc Hnl Hlc Hdb_rest Hnw Hwc Hw_rest Hocc Hext]" as "Hraw_bt";
          [unfold kernel_rawR, dbR, watchR; iFrame|].
        iStep (wp_stmt_k_compact_clauses_true _ [] _ this kp 1 1 F_orig kd_bt)
          with "Hmod Hk Hst Hraw_bt";
          [solve_local_inc | exact Hinv_bt |].
        iIntros (kd_cmp) "(%Hinv_cmp & %Hcmv & %Hcu & %Hclv & %Hctsz & _ & _ & %Hcass & %Hcel & %Hcvl & %Hch & _ & %Hcext & %HcF & _ & _ & %Hctr & %Hcctrl) Hk Hst Hraw_cmp".
        iApply wp_block_nil. iApply Kseq_elim_normal.
        iApply (Hafter_cmp kd_cmp Hinv_cmp
                  (ltac:(congruence)) (ltac:(congruence)) (ltac:(congruence))
                  Hch Hcext HcF Hctr Hcctrl Hcass Hcel Hcvl).
        * intros d Hd.
          rewrite (level_counts_of_ext kd_cmp.(kd_core) kd_bt.(kd_core) d Hctsz Hctr Hcvl).
          exact (Hcnt_bt d Hd).
        * iFrame "∗ #".
      + iApply (Hafter_cmp kd_bt Hinv_bt Hnu_bt Hmv_bt Hlvl_bt eq_refl eq_refl eq_refl eq_refl eq_refl
                  (fun _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl) Hcnt_bt).
        unfold kernel_rawR, dbR, watchR; iFrame "∗ #".
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** *** 3.5 Main Theorem: `IncrementalKernel::analyze_with_shrink(int)`     *)
  (* ------------------------------------------------------------------------ *)

  Theorem wp_inc_analyze_with_shrink
      (this confl_p : ptr) (qc : Qp)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt0 : IncData) (confl_cid : Z) (Q : ptr -> epred) :
    idt0.(id_ctrl).(ic_perm_unsat) = false ->
    idt0.(id_ctrl).(ic_assump_conflict) = false ->
    idt0.(id_kd).(kd_core).(kc_unsat) = false ->
    0 <= confl_cid < idt0.(id_kd).(kd_db).(kdb_num_clauses) ->
    z_nth idt0.(id_kd).(kd_db).(l_cl_garb) confl_cid 1 = 0 ->
    List.Forall (fun l : Z => assign_of_core idt0.(id_kd).(kd_core) l = -1)
                (clause_of_db idt0.(id_kd).(kd_db) confl_cid) ->
    inc_activeR this 1 F_Added C_pending CB_pending idt0 **
    confl_p |-> primR Tint qc$m (Vint confl_cid) **
    (Forall (rp : ptr) (idt' : IncData),
       [| let N := idt0.(id_kd).(kd_core).(kc_max_var) in
          let A_cur := assump_list_of idt0.(id_query) in
          idt'.(id_kd).(kd_core).(kc_max_var) = N /\
          idt'.(id_ctrl).(ic_kp) = idt0.(id_ctrl).(ic_kp) /\
          idt'.(id_ctrl).(ic_var_cap) = idt0.(id_ctrl).(ic_var_cap) /\
          idt'.(id_orig) = idt0.(id_orig) /\
          idt'.(id_prot) = idt0.(id_prot) /\
          ((idt'.(id_ctrl).(ic_perm_unsat) = true /\
            idt'.(id_kd).(kd_core).(kc_unsat) = true /\
            idt'.(id_kd).(kd_core).(kc_level) = 0 /\
            idt'.(id_ctrl).(ic_assump_level) = 0 /\
            idt'.(id_query) = idt0.(id_query) /\
            SatModel.unsatisfiable F_Added) \/
           (idt'.(id_ctrl).(ic_perm_unsat) = false /\
            idt'.(id_kd).(kd_core).(kc_unsat) = false /\
            idt'.(id_ctrl).(ic_assump_conflict) = true /\
            assump_list_of idt'.(id_query) = A_cur /\
            opt_constraint_of idt'.(id_query) = opt_constraint_of idt0.(id_query) /\
            idt'.(id_query).(iq_failed_con) = idt0.(id_query).(iq_failed_con) /\
            (forall l : Z, failed_fn_of N idt'.(id_query) l = true -> In l A_cur) /\
            (exists C_core : list SatModel.lit,
               incl C_core A_cur /\
               (forall l : Z, In l C_core -> failed_fn_of N idt'.(id_query) l = true) /\
               SatModel.unsatisfiable
                 (F_irred_of idt'.(id_kd) ++ IncrementalModel.assump_unit_cnf C_core))) \/
           (idt'.(id_ctrl).(ic_perm_unsat) = false /\
            idt'.(id_ctrl).(ic_assump_conflict) = false /\
            idt'.(id_kd).(kd_core).(kc_unsat) = false /\
            idt'.(id_query) = idt0.(id_query) /\
            (kernel_solver_fuel idt'.(id_kd) < kernel_solver_fuel idt0.(id_kd))%nat)) |] -*
       inc_activeR this 1 F_Added C_pending CB_pending idt' -*
       confl_p |-> primR Tint qc$m (Vint confl_cid) -*
       rp |-> primR Tvoid 1$m Vvoid -*
       Q rp)
    |-- wp_method inc_tu m_inc_analyze_shrink [this; confl_p] Q.
  Proof.
    intros Hpu0 Hac0 Hnu0 Hcid0 Hg0 Hall_f0.
    unfold m_inc_analyze_shrink.
    apply wp_method_block1 with (ak1 := AKInt confl_cid); [reflexivity|].
    iIntros "(#Hmod & [(Hst & Hraw_i) %Hact0] & Hconfl & HQ)".
    set (F_orig := F_kernel_active idt0) in *.
    set (kd0    := idt0.(id_kd)) in *.
    set (c0     := kd0.(kd_core)) in *.
    set (h0     := kd0.(kd_heur)) in *.
    set (db0    := kd0.(kd_db)) in *.
    set (N      := c0.(kc_max_var)) in *.
    set (al0    := idt0.(id_ctrl).(ic_assump_level)) in *.
    set (kp     := idt0.(id_ctrl).(ic_kp)) in *.
    set (coff0  := z_nth db0.(l_cl_off) confl_cid 0).
    set (clen0  := z_nth db0.(l_cl_len) confl_cid 0).
    pose proof (iai_kernel _ _ _ _ Hact0) as Hinv0; fold F_orig kd0 in Hinv0.
    pose proof (kinv_core F_orig kd0 Hinv0) as Hcwf0; fold c0 db0 in Hcwf0.
    pose proof (kinv_heur F_orig kd0 Hinv0) as Hhwf0; fold c0 h0 N in Hhwf0.
    pose proof (kinv_db   F_orig kd0 Hinv0) as Hdb0;  fold c0 db0 N in Hdb0.
    pose proof (cwf_vars_bnd _ _ Hcwf0) as HN_b; fold N in HN_b.
    pose proof (cwf_lvl_bnd  _ _ Hcwf0) as Hlvl0_b; fold c0 N in Hlvl0_b.
    pose proof (iai_al_bnd _ _ _ _ Hact0) as Hal0_b.
    change (0 <= al0 <= c0.(kc_level)) in Hal0_b.
    assert (Hib_al0 : int_bound al0) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    destruct (dbwf_active _ _ _ Hdb0 confl_cid Hcid0 Hg0)
      as [Hoff0_b [Hclen0_b _]]; fold coff0 clen0 in Hoff0_b, Hclen0_b.
    pose proof (dbwf_cnt_bnd _ _ _ Hdb0) as Hnc0_b.
    pose proof (dbwf_ccap_bnd _ _ _ Hdb0) as Hcc0_b.
    change (0 <= confl_cid < db0.(kdb_num_clauses)) in Hcid0.
    assert (Hlk_coff0 : db0.(l_cl_off) !! Z.to_nat confl_cid = Some coff0)
      by (unfold coff0; apply lookup_lt_z_nth; rewrite (dbwf_len_off _ _ _ Hdb0); lia).
    assert (Hlk_clen0 : db0.(l_cl_len) !! Z.to_nat confl_cid = Some clen0)
      by (unfold clen0; apply lookup_lt_z_nth; rewrite (dbwf_len_len _ _ _ Hdb0); lia).
    unfold inc_rawR, incCtrlR, kernel_rawR, dbR.
    iDestruct "Hraw_i" as "((Hk & Hvc & Hpu & Hac & Hal) & Horig & Hprot & Hqry & Hscr & (Hkst & Hcore & Hheur & (Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits) & Hwatch & Hocc & Hext))".
    fold kp c0 h0 db0 al0.
    iStep (wp_decl_k_arr_var _ "coff0"%pstring "cl_off"%pstring "confl_cid"%pstring)
      with "Hk Hst Hkst Hpoff Hloff Hconfl";
      [discriminate | solve_local_inc | solve_local_inc | lia | exact Hlk_coff0 |].
    iIntros (coff0_p) "Hk Hst Hkst Hpoff Hloff Hconfl Hcoff0".
    iStep (wp_decl_k_arr_var _ "clen0"%pstring "cl_len"%pstring "confl_cid"%pstring)
      with "Hk Hst Hkst Hplen Hllen Hconfl";
      [discriminate | solve_local_inc | solve_local_inc | lia | exact Hlk_clen0 |].
    iIntros (clen0_p) "Hk Hst Hkst Hplen Hllen Hconfl Hclen0".
    iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]. iIntros (ml_p) "Hml".
    iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]. iIntros (k0_p) "Hk0".
    iAssert (dbR kp 1 db0)
      with "[Hnc Hcc Hnl Hlc Hpoff Hplen Hpred Hpgarb Hpglue Hppos Hprem Hplits Hloff Hllen Hlred Hlgarb Hlglue Hlpos Hlrem Hllits]"
      as "Hdb"; [unfold dbR; iFrame|].
    iStep (isp_wp_analyze_max_lvl _ _ _ this kp coff0_p clen0_p ml_p k0_p F_orig kd0 confl_cid coff0 clen0)
      with "Hmod Hcoff0 Hclen0 Hml Hk0 Hst Hk Hkst Hcore Hdb";
      [solve_local_inc | solve_local_inc | solve_local_inc | solve_local_inc | solve_local_inc |
       exact Hinv0 | exact Hcid0 | exact Hg0 | exact Hall_f0 | reflexivity | reflexivity |].
    iIntros (max_lvl) "(%Hml_b & %Hml_ub & %Hml_wit) Hcoff0 Hclen0 Hml Hk0 Hst Hk Hkst Hcore Hdb".
    fold c0 db0 in Hml_b, Hml_ub, Hml_wit.
    (* Early exit 1: `if (max_lvl == 0) { k->backtrack(0); assump_level = 0; k->unsat = true; perm_unsat = true; return; }` *)
    iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (max_lvl = 0))
              (ml_p |-> primR Tint 1$m (Vint max_lvl)))
      with "Hml";
      [intros ?; apply wp_cmp_local_const;
         [solve_local_inc | unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_0 | reflexivity] |].
    iSplit; iIntros (Hml0_b) "Hml".
    - apply bool_decide_eq_true_1 in Hml0_b.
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
      assert (Hunsat_added : SatModel.unsatisfiable F_Added).
      { pose proof (proj2 (iai_added_sem _ _ _ _ Hact0) Hpu0) as Heq_add.
        unfold F_orig, F_kernel_active in Hunsat_orig; rewrite Hpu0 in Hunsat_orig.
        intros [V HV]; apply Hunsat_orig; exists V; exact (proj1 (Heq_add V) HV). }
      iStep (wp_stmt_k_backtrack_0 _ _ _ this kp 1 1 1 db0.(kdb_num_clauses) c0)
        with "Hmod Hk Hst Hkst Hcore";
        [solve_local_inc | exact Hcwf0 |].
      iIntros (c_bt0) "(%Hcwf_b0 & %Hmv_b0 & %Hu_b0 & %Hlv_b0 & %Hev_b0 & %Hel_b0 & %Hl0_b0) Hk Hst Hkst Hcore".
      iStep (wp_stmt_set_field_const inc_tu _ inc_cls "assump_level"%pstring _ _ this 1 al0 0)
        with "Hal Hst";
        [exact cadical_inc_tu_cpp17 | solve_local_inc | exact int_bound_0 |].
      iIntros "Hal Hst".
      unfold coreR.
      iDestruct "Hcore" as "(Hm & Hu & Hcore_rest)".
      iStep (wp_stmt_set_k_field_bool_const _ "unsat"%pstring _ _ this kp 1 1 1 c_bt0.(kc_unsat) true)
        with "Hk Hst Hkst Hu";
        [solve_local_inc |].
      iIntros "Hk Hst Hkst Hu".
      iStep (wp_stmt_set_field_bool_const inc_tu _ inc_cls "perm_unsat"%pstring _ _
                this 1 idt0.(id_ctrl).(ic_perm_unsat) true)
        with "Hpu Hst";
        [exact cadical_inc_tu_cpp17 | solve_local_inc |].
      iIntros "Hpu Hst".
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
      set (idt_uns := {| id_ctrl :=
                           {| ic_kp              := kp;
                              ic_var_cap         := idt0.(id_ctrl).(ic_var_cap);
                              ic_perm_unsat      := true;
                              ic_assump_conflict := idt0.(id_ctrl).(ic_assump_conflict);
                              ic_assump_level    := 0 |};
                         id_orig    := idt0.(id_orig);
                         id_prot    := idt0.(id_prot);
                         id_query   := idt0.(id_query);
                         id_scratch := idt0.(id_scratch);
                         id_kd      := kd_uns |}).
      assert (Hcwf_uns : CoreWF db0.(kdb_num_clauses) c_uns)
        by (destruct Hcwf_b0; constructor; simpl in *; assumption).
      assert (Hdb_uns : DbWF N (elim_of_core c_uns) db0).
      { pose proof Hdb0 as Hdb.
        pose proof (dbwf_active _ _ _ Hdb) as Hactive_db.
        destruct Hdb; constructor; try assumption.
        intros j Hj Hg; destruct (Hactive_db j Hj Hg) as (Hoff & Hlen & Hend & Hlits).
        refine (conj Hoff (conj Hlen (conj Hend _))).
        eapply List.Forall_impl; [|exact Hlits].
        intros l [Hvalid Helim]; split; [exact Hvalid|].
        change (elim_of_core c_bt0 (SatModel.lit_var l) = false).
        rewrite Hel_b0; exact Helim. }
      assert (Hkinv_uns : KernelInv [[]] kd_uns).
      { constructor; simpl;
          [exact Hcwf_uns | rewrite Hmv_b0; exact Hhwf0 | rewrite Hmv_b0; exact Hdb_uns |
           rewrite Hmv_b0; exact (kinv_watch _ _ Hinv0) | rewrite Hmv_b0; exact (kinv_occ _ _ Hinv0) |
           rewrite Hmv_b0; exact (kinv_ext _ _ Hinv0) |
           constructor; simpl; [intros _; exact unsat_singleton_nil | intros Hbad; discriminate]]. }
      assert (Hact_uns : IncActiveInv F_Added C_pending CB_pending idt_uns).
      { constructor; simpl.
        - exact Hkinv_uns.
        - intros _; reflexivity.
        - exact (iai_synced _ _ _ _ Hact0).
        - rewrite Hlv_b0; lia.
        - rewrite Hmv_b0; constructor; simpl;
            [exact (icwf_cap_bnd _ _ (iai_ctrl _ _ _ _ Hact0)) | lia].
        - rewrite Hmv_b0; exact (iai_orig _ _ _ _ Hact0).
        - rewrite Hmv_b0; exact (iai_prot _ _ _ _ Hact0).
        - rewrite Hmv_b0; exact (iai_query _ _ _ _ Hact0).
        - rewrite Hmv_b0; exact (iai_scratch _ _ _ _ Hact0).
        - split; [intros _; exact Hunsat_added | intros Hbad; discriminate].
        - exact (iai_abuf_sem _ _ _ _ Hact0).
        - exact (iai_cbld_sem _ _ _ _ Hact0).
        - cbv zeta; simpl; rewrite Hmv_b0.
          destruct (iai_prot_cover _ _ _ _ Hact0) as [Hp1 [_ [Hp3 [Hp4 Hp5]]]].
          refine (conj Hp1 (conj (fun Hbad => _) (conj Hp3 (conj Hp4 Hp5)))); discriminate.
        - intros d Hd; lia.
        - cbv zeta; simpl; rewrite Hlv_b0; intros Hbad; lia.
        - cbv zeta; simpl; intros Hbad; discriminate.
        - intros Hbad; discriminate. }
      iApply ("HQ" $! rp idt_uns
                with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hu Hcore_rest Hheur Hdb Hwatch Hocc Hext] Hconfl Hrp").
      + exact (conj Hmv_b0 (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                 (or_introl (conj eq_refl (conj eq_refl (conj Hlv_b0 (conj eq_refl
                   (conj eq_refl Hunsat_added))))))))))).
      + unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; simpl; iFrame;
          iPureIntro; exact Hact_uns.
    - (* `max_lvl >= 1`: read `int cur_lvl0 = k->level;` *)
      apply bool_decide_eq_false_1 in Hml0_b.
      assert (Hml_ge1 : 1 <= max_lvl <= c0.(kc_level)) by lia.
      assert (Hml_ex : exists j0 : Z,
        0 <= j0 < clen0 /\
        vlevel_of_core c0 (SatModel.lit_var (z_nth db0.(l_db_lits) (coff0 + j0) 0)) = max_lvl).
      { destruct Hml_wit as [Hbad | Hex]; [congruence | exact Hex]. }
      iEval (unfold coreR) in "Hcore".
      iDestruct "Hcore" as "(Hm & Hu & Hl & Hcore_rest)".
      iStep (wp_decl_k_field_int _ "cur_lvl0"%pstring "level"%pstring)
        with "Hk Hst Hkst Hl"; [solve_local_inc|].
      iIntros (clvl0_p) "Hk Hst Hkst Hl Hclvl0".
      iAssert (coreR kp 1 c0) with "[Hm Hu Hl Hcore_rest]" as "Hcore"; [unfold coreR; iFrame|].
      (* Early exit 2: `if (max_lvl <= assump_level) { if (max_lvl < cur_lvl0) k->backtrack(max_lvl); assump_level = max_lvl; analyze_final_clause(confl_cid); return; }` *)
      iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (max_lvl <= al0))
                (ml_p |-> primR Tint 1$m (Vint max_lvl) **
                 this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint al0) **
                 this |-> structR inc_cls 1$m))
        with "Hml Hal Hst";
        [intros ?; apply wp_cmp_local_field;
           [solve_local_inc | solve_local_inc |
            unfold int_bound, MAX_KERNEL_VARS in *; lia |
            exact Hib_al0 | reflexivity] |].
      iSplit; iIntros (Hml_le_al) "(Hml & Hal & Hst)".
      + apply bool_decide_eq_true_1 in Hml_le_al.
        match goal with
        | |- _ (wp_block inc_tu ?ρ_fc (Sif _ _ _ _ _ :: ?ss_fc) ?K_fc) =>
          assert (Hafter_bt_fc : forall c_fc : CoreData,
            let idt_fc := idt_bt_with_al idt0 c_fc max_lvl in
            IncActiveInv F_Added C_pending CB_pending idt_fc ->
            c_fc.(kc_max_var) = N ->
            c_fc.(kc_unsat) = false ->
            c_fc.(kc_level) = max_lvl ->
            List.Forall (fun l : Z => assign_of_core c_fc l = -1) (clause_of_db db0 confl_cid) ->
            denoteModule inc_tu **
            clvl0_p |-> primR Tint 1$m (Vint c0.(kc_level)) **
            k0_p    |-> primR Tint 1$m (Vint clen0) **
            ml_p    |-> primR Tint 1$m (Vint max_lvl) **
            clen0_p |-> primR Tint 1$m (Vint clen0) **
            coff0_p |-> primR Tint 1$m (Vint coff0) **
            confl_p |-> primR Tint qc$m (Vint confl_cid) **
            this    |-> structR inc_cls 1$m **
            this ,, _field (Field inc_cls (field_name.Id "k"%pstring))               |-> primR k_ptr_ty 1$m (Vptr kp) **
            this ,, _field (Field inc_cls (field_name.Id "var_cap"%pstring))         |-> primR Tint 1$m (Vint idt0.(id_ctrl).(ic_var_cap)) **
            this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring))      |-> primR Tbool 1$m (Vbool idt0.(id_ctrl).(ic_perm_unsat)) **
            this ,, _field (Field inc_cls (field_name.Id "assump_conflict"%pstring)) |-> primR Tbool 1$m (Vbool idt0.(id_ctrl).(ic_assump_conflict)) **
            this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring))    |-> primR Tint 1$m (Vint al0) **
            incOrigR this 1 idt0.(id_orig) **
            incProtR this 1 idt0.(id_prot) **
            incQueryR this 1 idt0.(id_query) **
            incScratchR this 1 idt0.(id_scratch) **
            kp |-> structR kernel_cls 1$m **
            coreR kp 1 c_fc **
            heurR kp 1 h0 **
            dbR kp 1 db0 **
            watchR kp 1 kd0.(kd_watch) **
            occR kp 1 kd0.(kd_occ) **
            extR kp 1 kd0.(kd_ext) **
            (Forall (rp : ptr) (idt' : IncData),
               [| idt'.(id_kd).(kd_core).(kc_max_var) = N /\
                  idt'.(id_ctrl).(ic_kp) = kp /\
                  idt'.(id_ctrl).(ic_var_cap) = idt0.(id_ctrl).(ic_var_cap) /\
                  idt'.(id_orig) = idt0.(id_orig) /\
                  idt'.(id_prot) = idt0.(id_prot) /\
                  ((idt'.(id_ctrl).(ic_perm_unsat) = true /\
                    idt'.(id_kd).(kd_core).(kc_unsat) = true /\
                    idt'.(id_kd).(kd_core).(kc_level) = 0 /\
                    idt'.(id_ctrl).(ic_assump_level) = 0 /\
                    idt'.(id_query) = idt0.(id_query) /\
                    SatModel.unsatisfiable F_Added) \/
                   (idt'.(id_ctrl).(ic_perm_unsat) = false /\
                    idt'.(id_kd).(kd_core).(kc_unsat) = false /\
                    idt'.(id_ctrl).(ic_assump_conflict) = true /\
                    assump_list_of idt'.(id_query) = assump_list_of idt0.(id_query) /\
                    opt_constraint_of idt'.(id_query) = opt_constraint_of idt0.(id_query) /\
                    idt'.(id_query).(iq_failed_con) = idt0.(id_query).(iq_failed_con) /\
                    (forall l : Z, failed_fn_of N idt'.(id_query) l = true -> In l (assump_list_of idt0.(id_query))) /\
                    (exists C_core : list SatModel.lit,
                       incl C_core (assump_list_of idt0.(id_query)) /\
                       (forall l : Z, In l C_core -> failed_fn_of N idt'.(id_query) l = true) /\
                       SatModel.unsatisfiable
                         (F_irred_of idt'.(id_kd) ++ IncrementalModel.assump_unit_cnf C_core))) \/
                   (idt'.(id_ctrl).(ic_perm_unsat) = false /\
                    idt'.(id_ctrl).(ic_assump_conflict) = false /\
                    idt'.(id_kd).(kd_core).(kc_unsat) = false /\
                    idt'.(id_query) = idt0.(id_query) /\
                    (kernel_solver_fuel idt'.(id_kd) < kernel_solver_fuel kd0)%nat)) |] -*
               inc_activeR this 1 F_Added C_pending CB_pending idt' -*
               confl_p |-> primR Tint qc$m (Vint confl_cid) -*
               rp |-> primR Tvoid 1$m Vvoid -*
               Q rp)
            |-- wp_block inc_tu ρ_fc ss_fc K_fc)
        end.
        { intros c_fc idt_fc Hact_fc Hmv_fc Hnu_fc Hlvl_fc Hall_fc.
          iIntros "(#Hmod & Hclvl0 & Hk0 & Hml & Hclen0 & Hcoff0 & Hconfl & Hst & Hk & Hvc & Hpu & Hac & Hal & Horig & Hprot & Hqry & Hscr & Hkst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext & HQ)".
          iStep (wp_stmt_set_field_var inc_tu _ inc_cls "assump_level"%pstring "max_lvl"%pstring _ _
                    this ml_p 1 1 al0 max_lvl)
            with "Hal Hst Hml";
            [exact cadical_inc_tu_cpp17 | solve_local_inc | solve_local_inc |].
          iIntros "Hal Hst Hml".
          set (P_fc :=
            (confl_p |-> primR Tint qc$m (Vint confl_cid) **
             incCtrlR this 1 idt_fc.(id_ctrl) ** incOrigR this 1 idt0.(id_orig) **
             incProtR this 1 idt0.(id_prot) ** incQueryR this 1 idt0.(id_query) **
             incScratchR this 1 idt0.(id_scratch) **
             kernel_rawR kp 1 idt_fc.(id_kd))%I).
          set (Qpost_fc :=
            (Exists idt' : IncData,
               [| idt'.(id_ctrl).(ic_kp)              = kp /\
                  idt'.(id_ctrl).(ic_var_cap)         = idt0.(id_ctrl).(ic_var_cap) /\
                  idt'.(id_ctrl).(ic_perm_unsat)      = false /\
                  idt'.(id_ctrl).(ic_assump_conflict) = true /\
                  idt'.(id_orig)                      = idt0.(id_orig) /\
                  idt'.(id_prot)                      = idt0.(id_prot) /\
                  idt'.(id_kd)                        = idt_fc.(id_kd) /\
                  assump_list_of idt'.(id_query)      = assump_list_of idt0.(id_query) /\
                  opt_constraint_of idt'.(id_query)   = opt_constraint_of idt0.(id_query) /\
                  idt'.(id_query).(iq_failed_con)     = idt0.(id_query).(iq_failed_con) /\
                  (forall l : Z, failed_fn_of N idt'.(id_query) l = true -> In l (assump_list_of idt0.(id_query))) /\
                  (exists C_core : list SatModel.lit,
                     incl C_core (assump_list_of idt0.(id_query)) /\
                     (forall l : Z, In l C_core -> failed_fn_of N idt'.(id_query) l = true) /\
                     SatModel.unsatisfiable
                       (F_irred_of idt_fc.(id_kd) ++ IncrementalModel.assump_unit_cnf C_core)) |] **
               inc_activeR this 1 F_Added C_pending CB_pending idt' **
               confl_p |-> primR Tint qc$m (Vint confl_cid))%I).
          iApply (wp_block_expr_m inc_tu _ _ _ _ Vvoid
                    (denoteModule inc_tu ** this |-> structR inc_cls 1$m ** P_fc)
                    Qpost_fc
                    with "[$Hmod $Hst Hconfl Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hcore Hheur Hdb Hwatch Hocc Hext Hclvl0 Hk0 Hml Hclen0 Hcoff0 HQ]");
            [reflexivity | reflexivity | |].
          - intros Ke. iIntros "[(#Hmod_e & Hst & Hpf) HKe]".
            iApply (wp_op_mcall1_ft inc_tu _ inc_cls fn_inc_analyze_final_cl m_inc_analyze_final_cl
                      (AKInt confl_cid) RKVoid (Ecast Cl2r (Evar "confl_cid"%pstring Tint))
                      this 1 P_fc Qpost_fc Ke
                      with "[$Hmod_e $Hst $Hpf HKe]");
              [exact cadical_inc_tu_cpp17 | solve_local_inc | exact m_inc_analyze_final_cl_in_tu |
               reflexivity | eexists; reflexivity | reflexivity |
               intros K1; unfold P_fc; apply (wp_op_local_int_ft inc_tu _ "confl_cid"%pstring confl_p qc confl_cid _);
                 solve_local_inc | | iExact "HKe"].
            intros pa1 Qm. unfold P_fc.
            iIntros "(Hst & Hpa1 & (Hconfl & Hctrl_f & Horig & Hprot & Hqry & Hscr & Hkraw_f) & HQm)".
            iApply (wp_inc_analyze_final_clause this pa1 1 F_Added C_pending CB_pending idt_fc confl_cid Qm
                      Hpu0 Hnu_fc (ltac:(simpl; lia)) Hcid0 Hg0 Hall_fc
                      with "[Hst Hctrl_f Horig Hprot Hqry Hscr Hkraw_f $Hpa1 Hconfl HQm]").
            + iSplitL "Hst Hctrl_f Horig Hprot Hqry Hscr Hkraw_f";
                [unfold inc_activeR, inc_rawR; simpl; iFrame; iPureIntro; exact Hact_fc|].
              iIntros (rp idt' Hp_fc) "Hact' Hpa1 Hrp".
              simpl in Hp_fc; rewrite Hmv_fc in Hp_fc.
              destruct Hp_fc as (H1 & H2 & H3 & H4 & _ & H6 & H7 & _ & H9 & H10 & H11 & H12 & H13 & H14).
              iApply ("HQm" with "Hpa1 [Hact' Hconfl] Hrp").
              unfold Qpost_fc; iExists idt'; iFrame; iPureIntro.
              exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H6 (conj H7 (conj H9 (conj H10 (conj H11 (conj H12 (conj H13 H14))))))))))).
          - iSplitL "Hconfl Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hcore Hheur Hdb Hwatch Hocc Hext".
            + unfold P_fc, incCtrlR, kernel_rawR; simpl; iFrame.
            + unfold Qpost_fc.
              iIntros "(%idt' & (%Hk' & %Hvc' & %Hpu' & %Hac' & %Ho' & %Hp' & %Hkd' & %Ha' & %Hc' & %Hfc' & %Hfsub & %Hcore_ex) & Hact' & Hconfl)".
              iApply wp_block_return_void; [reflexivity|].
              iApply Kseq_elim_ret_void.
              iApply (Kdel_int_elim clvl0_p c0.(kc_level)); [done|]. iFrame "Hclvl0".
              iApply (Kdel_int_elim k0_p clen0); [done|]. iFrame "Hk0".
              iApply (Kdel_int_elim ml_p max_lvl); [done|]. iFrame "Hml".
              iApply (Kdel_int_elim clen0_p clen0); [done|]. iFrame "Hclen0".
              iApply (Kdel_int_elim coff0_p coff0); [done|]. iFrame "Hcoff0".
              iApply Kmeth_void_ret_direct. iIntros (rp) "Hrp".
              iApply ("HQ" $! rp idt' with "[%] Hact' Hconfl Hrp").
              rewrite Hkd' /=.
              exact (conj Hmv_fc (conj Hk' (conj Hvc' (conj Ho' (conj Hp'
                       (or_intror (or_introl (conj Hpu' (conj Hnu_fc (conj Hac'
                         (conj Ha' (conj Hc' (conj Hfc' (conj Hfsub Hcore_ex)))))))))))))). }
        iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (max_lvl < c0.(kc_level)))
                  (ml_p    |-> primR Tint 1$m (Vint max_lvl) **
                   clvl0_p |-> primR Tint 1$m (Vint c0.(kc_level))))
          with "Hml Hclvl0";
          [intros ?; apply wp_cmp_locals;
             [solve_local_inc | solve_local_inc |
              unfold int_bound, MAX_KERNEL_VARS in *; lia |
              unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity] |].
        iSplit; iIntros (Hlt_c0) "[Hml Hclvl0]".
        * apply bool_decide_eq_true_1 in Hlt_c0.
          iStep (wp_stmt_k_backtrack_var _ "max_lvl"%pstring [] _
                    this kp ml_p 1 1 1 1 db0.(kdb_num_clauses) max_lvl c0)
            with "Hmod Hk Hst Hkst Hcore Hml";
            [solve_local_inc | solve_local_inc | exact Hcwf0 | lia |].
          iIntros (c_fc) "(%Hcwf_fc & %Hmv_fc & %Hu_fc & %Hl_fc & _ & %Hel_fc & %Hvl_fc & %Hl0_fc & %Hcnt_fc & %Hlt_spec) Hk Hst Hkst Hcore Hml".
          destruct (active_bt_to_assump_max_lvl_preserves_inv F_Added C_pending CB_pending idt0
                      confl_cid max_lvl c_fc
                      Hact0 Hpu0 Hnu0 Hcid0 Hg0 Hall_f0 (conj (proj1 Hml_ge1) Hml_le_al) Hml_ub Hml_ex
                      Hcwf_fc Hmv_fc Hu_fc Hl_fc Hel_fc Hvl_fc Hl0_fc Hcnt_fc
                      (fun Heq => False_rect _ (Z.lt_neq _ _ Hlt_c0 Heq)) Hlt_spec)
            as [Hact_fc Hall_fc].
          iApply wp_block_nil. iApply Kseq_elim_normal.
          iApply (Hafter_bt_fc c_fc Hact_fc Hmv_fc (eq_trans Hu_fc Hnu0) Hl_fc Hall_fc).
          iFrame "∗ #".
        * apply bool_decide_eq_false_1 in Hlt_c0.
          assert (Heq_c0 : max_lvl = c0.(kc_level)) by lia.
          destruct (active_bt_to_assump_max_lvl_preserves_inv F_Added C_pending CB_pending idt0
                      confl_cid max_lvl c0
                      Hact0 Hpu0 Hnu0 Hcid0 Hg0 Hall_f0 (conj (proj1 Hml_ge1) Hml_le_al) Hml_ub Hml_ex
                      Hcwf0 eq_refl eq_refl (eq_sym Heq_c0)
                      (fun _ => eq_refl) (fun _ => eq_refl) eq_refl (fun _ _ => eq_refl)
                      (fun _ => eq_refl) (ltac:(intro Hlt; change (max_lvl < kc_level c0) in Hlt; lia)))
            as [Hact_fc Hall_fc].
          iApply (Hafter_bt_fc c0 Hact_fc eq_refl Hnu0 (eq_sym Heq_c0) Hall_fc).
          iFrame "∗ #".
      + (* `max_lvl > assump_level`: 1-UIP + Recursive Minimization + Block Shrink + Backtrack + Propagate! *)
        apply bool_decide_eq_false_1 in Hml_le_al.
        assert (Hml_gt_al : al0 < max_lvl) by lia.
        match goal with
        | |- _ (wp_block inc_tu ?ρ_bt1 (Sif _ _ _ _ _ :: ?ss_uip_start) ?K_bt1) =>
          assert (Hafter_bt1 : forall c1 : CoreData,
            let idt1 := idt_bt_with_al idt0 c1 al0 in
            let kd1  := idt1.(id_kd) in
            IncActiveInv F_Added C_pending CB_pending idt1 ->
            KernelInv F_orig kd1 ->
            c1.(kc_max_var) = N ->
            c1.(kc_unsat) = false ->
            c1.(kc_level) = max_lvl ->
            (forall v : Z, elim_of_core c1 v = elim_of_core c0 v) ->
            level0_trail_lits c1 = level0_trail_lits c0 ->
            (forall d : nat, (d <= Z.to_nat max_lvl)%nat ->
               level_counts_of c1 d = level_counts_of c0 d) ->
            UipCoreInv N c1 h0.(l_vseen) h0.(l_learnt) 1 0 c1.(kc_trail_sz) ->
            UipScanPre F_orig kd1 h0.(l_vseen) h0.(l_learnt) 1 0 c1.(kc_trail_sz) confl_cid 0 ->
            denoteModule inc_tu **
            clvl0_p |-> primR Tint 1$m (Vint c0.(kc_level)) **
            k0_p    |-> primR Tint 1$m (Vint clen0) **
            ml_p    |-> primR Tint 1$m (Vint max_lvl) **
            clen0_p |-> primR Tint 1$m (Vint clen0) **
            coff0_p |-> primR Tint 1$m (Vint coff0) **
            confl_p |-> primR Tint qc$m (Vint confl_cid) **
            this    |-> structR inc_cls 1$m **
            this ,, _field (Field inc_cls (field_name.Id "k"%pstring))               |-> primR k_ptr_ty 1$m (Vptr kp) **
            this ,, _field (Field inc_cls (field_name.Id "var_cap"%pstring))         |-> primR Tint 1$m (Vint idt0.(id_ctrl).(ic_var_cap)) **
            this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring))      |-> primR Tbool 1$m (Vbool idt0.(id_ctrl).(ic_perm_unsat)) **
            this ,, _field (Field inc_cls (field_name.Id "assump_conflict"%pstring)) |-> primR Tbool 1$m (Vbool idt0.(id_ctrl).(ic_assump_conflict)) **
            this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring))    |-> primR Tint 1$m (Vint al0) **
            incOrigR this 1 idt0.(id_orig) **
            incProtR this 1 idt0.(id_prot) **
            incQueryR this 1 idt0.(id_query) **
            incScratchR this 1 idt0.(id_scratch) **
            kp |-> structR kernel_cls 1$m **
            coreR  kp 1 c1 **
            heurR  kp 1 h0 **
            dbR    kp 1 db0 **
            watchR kp 1 kd0.(kd_watch) **
            occR   kp 1 kd0.(kd_occ) **
            extR   kp 1 kd0.(kd_ext) **
            (Forall (rp : ptr) (idt' : IncData),
               [| idt'.(id_kd).(kd_core).(kc_max_var) = N /\
                  idt'.(id_ctrl).(ic_kp) = kp /\
                  idt'.(id_ctrl).(ic_var_cap) = idt0.(id_ctrl).(ic_var_cap) /\
                  idt'.(id_orig) = idt0.(id_orig) /\
                  idt'.(id_prot) = idt0.(id_prot) /\
                  ((idt'.(id_ctrl).(ic_perm_unsat) = true /\
                    idt'.(id_kd).(kd_core).(kc_unsat) = true /\
                    idt'.(id_kd).(kd_core).(kc_level) = 0 /\
                    idt'.(id_ctrl).(ic_assump_level) = 0 /\
                    idt'.(id_query) = idt0.(id_query) /\
                    SatModel.unsatisfiable F_Added) \/
                   (idt'.(id_ctrl).(ic_perm_unsat) = false /\
                    idt'.(id_kd).(kd_core).(kc_unsat) = false /\
                    idt'.(id_ctrl).(ic_assump_conflict) = true /\
                    assump_list_of idt'.(id_query) = assump_list_of idt0.(id_query) /\
                    opt_constraint_of idt'.(id_query) = opt_constraint_of idt0.(id_query) /\
                    idt'.(id_query).(iq_failed_con) = idt0.(id_query).(iq_failed_con) /\
                    (forall l : Z, failed_fn_of N idt'.(id_query) l = true -> In l (assump_list_of idt0.(id_query))) /\
                    (exists C_core : list SatModel.lit,
                       incl C_core (assump_list_of idt0.(id_query)) /\
                       (forall l : Z, In l C_core -> failed_fn_of N idt'.(id_query) l = true) /\
                       SatModel.unsatisfiable
                         (F_irred_of idt'.(id_kd) ++ IncrementalModel.assump_unit_cnf C_core))) \/
                   (idt'.(id_ctrl).(ic_perm_unsat) = false /\
                    idt'.(id_ctrl).(ic_assump_conflict) = false /\
                    idt'.(id_kd).(kd_core).(kc_unsat) = false /\
                    idt'.(id_query) = idt0.(id_query) /\
                    (kernel_solver_fuel idt'.(id_kd) < kernel_solver_fuel kd0)%nat)) |] -*
               inc_activeR this 1 F_Added C_pending CB_pending idt' -*
               confl_p |-> primR Tint qc$m (Vint confl_cid) -*
               rp |-> primR Tvoid 1$m Vvoid -*
               Q rp)
            |-- wp_block inc_tu ρ_bt1 ss_uip_start K_bt1)
        end.
        { intros c1 idt1 kd1 Hact1 Hinv1 Hmv1 Hnu1 Hlvl1 Hel1 Hl0_1 Hcnt1 Huci1 Hpre1.
          pose proof (kinv_core F_orig kd1 Hinv1) as Hcwf1; simpl in Hcwf1.
          iIntros "(#Hmod & Hclvl0 & Hk0 & Hml & Hclen0 & Hcoff0 & Hconfl & Hst & Hk & Hvc & Hpu & Hac & Hal & Horig & Hprot & Hqry & Hscr & Hkst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext & HQ)".
          (* Declare 1-UIP locals: `one`, `zero`, `learnt_len`, `at_level`, `cur_cid`, `skip_v`, `t_idx`, `uip_lit`, `done_uip` *)
          iApply (wp_decl_int_const inc_tu); [exact int_bound_1|]. iIntros (one_p) "Hone".
          iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]. iIntros (zero_p) "Hzero".
          iApply (wp_decl_int_const inc_tu); [exact int_bound_1|]. iIntros (ll_p) "Hll".
          iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]. iIntros (al_p) "Hal_l".
          iStep (wp_decl_int_var _ "cur_cid"%pstring "confl_cid"%pstring _ _ confl_p qc confl_cid)
            with "Hconfl";
            [discriminate | solve_local_inc |].
          iIntros (ccid_p) "Hconfl Hccid".
          iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]. iIntros (skv_p) "Hskv".
          iEval (unfold coreR) in "Hcore".
          iDestruct "Hcore" as "(Hm & Hu & Hl & Hts & Hcore_rest)".
          iStep (wp_decl_k_field_int _ "t_idx"%pstring "trail_sz"%pstring)
            with "Hk Hst Hkst Hts"; [solve_local_inc|].
          iIntros (tidx_p) "Hk Hst Hkst Hts Htidx".
          iAssert (coreR kp 1 c1) with "[Hm Hu Hl Hts Hcore_rest]" as "Hcore"; [unfold coreR; iFrame|].
          iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]. iIntros (uip_p) "Huip".
          iApply (wp_decl_bool_const inc_tu); iIntros (duip_p) "Hduip".
          (* 1-UIP resolution loop *)
          unfold heurR.
          iDestruct "Hheur" as "(Hcf & Hridx & Hnres & Hnred & Hninp & Hrrem & Hbump & Hstmp & Hps & Hpa & Hpls & Hplr & Hlvs & Hla & Hlls & Hllb)".
          iStep (isp_wp_analyze_uip_loop _ _ _ this kp one_p zero_p ll_p al_p ccid_p skv_p tidx_p uip_p duip_p
                    h0.(p_vseen) h0.(p_vact) h0.(p_learnt) F_orig kd1 confl_cid)
            with "Hmod Hone Hzero Hll Hal_l Hccid Hskv Htidx Huip Hduip Hst Hk Hkst Hcore Hdb Hbump Hps Hpa Hplr Hlvs Hla Hllb";
            [solve_local_inc | solve_local_inc | solve_local_inc | solve_local_inc | solve_local_inc |
             solve_local_inc | solve_local_inc | solve_local_inc | solve_local_inc | solve_local_inc |
             exact Hinv1 | exact Hnu1 | simpl; lia | exact Hcid0 |
             simpl; rewrite Hmv1; exact Huci1 | exact Hpre1 |].
          iIntros (vs_u lb_u vact_u tick_u ll_u al_u ccid_u skv_u tidx_u uip_lit)
            "(%Htick_u & %Hlva_u & %Hibva_u & %Hv_uip & %Hel_uip & %Hlvl_uip & %Hmli0) Hone Hzero Hll Hal_l Hccid Hskv Htidx Huip Hduip Hst Hk Hkst Hcore Hdb Hbump Hps Hpa Hplr Hlvs Hla Hllb".
          simpl in Htick_u, Hlva_u, Hibva_u, Hv_uip, Hel_uip, Hlvl_uip, Hmli0.
          rewrite Hmv1 in Hlva_u, Hv_uip.
          (* Recursive minimization: `int write_j = 1; int read_j = 1; while (read_j < learnt_len) ... learnt_len = write_j;` *)
          iApply (wp_decl_int_const inc_tu); [exact int_bound_1|]. iIntros (wj_p) "Hwj".
          iApply (wp_decl_int_const inc_tu); [exact int_bound_1|]. iIntros (rj_p) "Hrj".
          iStep (isp_wp_analyze_minimize _ _ _ this kp zero_p ll_p wj_p rj_p h0.(p_vseen) h0.(p_learnt)
                    F_orig kd1 vs_u lb_u uip_lit ll_u)
            with "Hmod Hzero Hll Hwj Hrj Hst Hk Hkst Hcore Hdb Hps Hplr Hlvs Hllb";
            [solve_local_inc | solve_local_inc | solve_local_inc | solve_local_inc | solve_local_inc |
             exact Hinv1 | exact Hnu1 | exact Hmli0 |].
          iIntros (ll_min vs_min lb_min Hmli_min)
            "Hzero Hll Hwj Hrj Hst Hk Hkst Hcore Hdb Hps Hplr Hlvs Hllb".
          iStep (wp_stmt_set_local_var inc_tu _ "learnt_len"%pstring "write_j"%pstring _ _
                    ll_p wj_p 1 ll_u ll_min)
            with "Hll Hwj";
            [exact cadical_inc_tu_cpp17 | solve_local_inc | solve_local_inc |].
          iIntros "Hll Hwj".
          pose proof (mli_idx_b  _ _ _ _ _ _ _ _ Hmli_min) as Hll_min_b; simpl in Hll_min_b; rewrite Hmv1 in Hll_min_b.
          pose proof (mli_len_vs _ _ _ _ _ _ _ _ Hmli_min) as Hlvs_min; simpl in Hlvs_min; rewrite Hmv1 in Hlvs_min.
          pose proof (mli_vs0    _ _ _ _ _ _ _ _ Hmli_min) as Hvs0_min.
          pose proof (mli_ib_vs  _ _ _ _ _ _ _ _ Hmli_min) as Hibvs_min.
          pose proof (mli_len_lb _ _ _ _ _ _ _ _ Hmli_min) as Hllb_min; simpl in Hllb_min; rewrite Hmv1 in Hllb_min.
          pose proof (mli_ib_lb  _ _ _ _ _ _ _ _ Hmli_min) as Hiblb_min.
          pose proof (mli_lb0    _ _ _ _ _ _ _ _ Hmli_min) as Hlb0_min.
          pose proof (mli_lits_wf  _ _ _ _ _ _ _ _ Hmli_min) as Hwf_min; cbv zeta in Hwf_min; simpl in Hwf_min; rewrite Hmv1 in Hwf_min.
          pose proof (mli_nodup    _ _ _ _ _ _ _ _ Hmli_min) as Hnd_min.
          pose proof (mli_seen_iff _ _ _ _ _ _ _ _ Hmli_min) as Hsiff_min; simpl in Hsiff_min; rewrite Hmv1 in Hsiff_min.
          pose proof (mli_entails  _ _ _ _ _ _ _ _ Hmli_min) as Hent_min.
          replace (ll_u - ll_u) with 0 in Hwf_min, Hnd_min, Hsiff_min, Hent_min by lia.
          rewrite !z_slice_0 !app_nil_r in Hwf_min, Hnd_min, Hsiff_min, Hent_min.
          assert (Hval_min : List.Forall (CdclModel.valid_lit_n N) (z_slice lb_min 1 (ll_min - 1))).
          { eapply List.Forall_impl; [|exact Hwf_min]; intros q (Hq & _); exact Hq. }
          assert (Hsiff_fwd : forall v : Z, 1 <= v <= N -> z_nth vs_min v 0 <> 0 ->
            exists r : Z, In r (z_slice lb_min 1 (ll_min - 1)) /\ SatModel.lit_var r = v)
            by (intros v Hv; exact (proj1 (Hsiff_min v Hv))).
          (* Clear remaining `var_seen`: `int clr_j = 1; while (clr_j < learnt_len) ...` *)
          iApply (wp_decl_int_const inc_tu); [exact int_bound_1|]. iIntros (cj_p) "Hcj".
          iStep (isp_wp_analyze_clear _ _ _ this kp zero_p ll_p cj_p h0.(p_vseen) h0.(p_learnt)
                    N ll_min vs_min lb_min)
            with "Hmod Hzero Hll Hcj Hst Hk Hkst Hps Hplr Hlvs Hllb";
            [solve_local_inc | solve_local_inc | solve_local_inc | solve_local_inc |
             exact HN_b | lia | exact Hlvs_min | exact Hvs0_min | exact Hibvs_min |
             exact Hllb_min | exact Hval_min | exact Hsiff_fwd |].
          iIntros (vs_clr [Hlvs_clr Hz_clr]) "Hzero Hll Hcj Hst Hk Hkst Hps Hplr Hlvs Hllb".
          (* Pack `inc_activeR` and step `learnt_len = shrink_learnt_len(learnt_len);` *)
          destruct (analyze_heur_update_inv F_orig kd1 tick_u h0.(kh_stamp_counter)
                      vs_clr vact_u h0.(l_lstamp) lb_min
                      Hinv1 Htick_u (hwf_stmp_bnd _ _ Hhwf0)
                      (ltac:(simpl; rewrite Hmv1; exact Hlvs_clr)) Hz_clr
                      (ltac:(simpl; rewrite Hmv1; exact Hlva_u)) Hibva_u
                      (ltac:(simpl; rewrite Hmv1; exact (hwf_len_lstamp _ _ Hhwf0))) (hwf_ib_lstamp _ _ Hhwf0)
                      (ltac:(simpl; rewrite Hmv1; exact Hllb_min)) Hiblb_min)
            as [_ Hinv_pre_sh].
          pose proof (kinv_heur F_orig _ Hinv_pre_sh) as Hhwf_pre_sh; simpl in Hhwf_pre_sh.
          set (idt_pre_sh := idt_with_heur idt1
            {| kh_conflicts     := h0.(kh_conflicts);
               kh_restart_idx   := h0.(kh_restart_idx);
               kh_next_restart  := h0.(kh_next_restart);
               kh_next_reduce   := h0.(kh_next_reduce);
               kh_next_inprobe  := h0.(kh_next_inprobe);
               kh_restarts_rem  := h0.(kh_restarts_rem);
               kh_bump_tick     := tick_u;
               kh_stamp_counter := h0.(kh_stamp_counter);
               p_vseen  := h0.(p_vseen);  l_vseen  := vs_clr;
               p_vact   := h0.(p_vact);   l_vact   := vact_u;
               p_lstamp := h0.(p_lstamp); l_lstamp := h0.(l_lstamp);
               p_learnt := h0.(p_learnt); l_learnt := lb_min |}).
          pose proof (active_with_heur_preserves_inv F_Added C_pending CB_pending idt1 _
                        Hact1 Hhwf_pre_sh) as Hact_pre_sh; fold idt_pre_sh in Hact_pre_sh.
          assert (Htake_min : take (Z.to_nat ll_min) lb_min = uip_lit :: z_slice lb_min 1 (ll_min - 1))
            by (rewrite (take_learnt_buf_cons lb_min ll_min ltac:(lia)) Hlb0_min; reflexivity).
          assert (Hnd_take_min : NoDup (List.map SatModel.lit_var (take (Z.to_nat ll_min) lb_min))).
          { rewrite Htake_min /=; constructor; [|exact Hnd_min].
            intros Hin; apply in_map_iff in Hin as [q [Heq_v Hq_in]].
            rewrite List.Forall_forall in Hwf_min.
            destruct (Hwf_min q Hq_in) as (_ & _ & _ & Hvl_q); rewrite Heq_v Hlvl_uip in Hvl_q; lia. }
          assert (Hidx_min : forall idx : Z, 1 <= idx < ll_min ->
            let l := z_nth lb_min idx 0 in
            CdclModel.valid_lit_n c1.(kc_max_var) l /\
            elim_of_core c1 (SatModel.lit_var l) = false /\
            assign_of_core c1 l = -1 /\
            vlevel_of_core c1 (SatModel.lit_var l) < c1.(kc_level)).
          { intros idx Hidx; simpl; rewrite Hmv1.
            assert (Hin_i : In (z_nth lb_min idx 0) (z_slice lb_min 1 (ll_min - 1))).
            { apply (lookup_in_z_slice lb_min 1 (ll_min - 1) (idx - 1)); [lia | lia |].
              replace (1 + (idx - 1)) with idx by lia; apply lookup_lt_z_nth; lia. }
            pose proof Hwf_min as Hwf_f; rewrite List.Forall_forall in Hwf_f.
            destruct (Hwf_f _ Hin_i) as (H1 & H2 & H3 & H4).
            exact (conj H1 (conj H2 (conj H3 (proj2 H4)))). }
          iAssert (inc_activeR this 1 F_Added C_pending CB_pending idt_pre_sh)
            with "[Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hcore Hcf Hridx Hnres Hnred Hninp Hrrem Hbump Hstmp Hps Hpa Hpls Hplr Hlvs Hla Hlls Hllb Hdb Hwatch Hocc Hext]"
            as "Hact_ps".
          { unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, heurR; simpl; iFrame;
              iPureIntro; exact Hact_pre_sh. }
          iStep (wp_stmt_assign_inc_shrink_learnt _ "learnt_len"%pstring _ _
                    this ll_p F_Added C_pending CB_pending idt_pre_sh ll_min)
            with "Hmod Hact_ps Hll";
            [solve_local_inc | solve_local_inc | exact Hnu1 |
             simpl; rewrite Hmv1; lia |
             simpl; rewrite Hmv1 Hlb0_min; exact Hv_uip |
             simpl; rewrite Hlb0_min; exact Hel_uip |
             simpl; rewrite Hlb0_min; exact Hlvl_uip |
             exact Hnd_take_min |
             simpl; rewrite Htake_min; exact Hent_min |
             exact Hidx_min |].
          iIntros (ll_sh idt_sh Hp_sh) "Hact_sh Hll".
          set (lb_sh := idt_sh.(id_kd).(kd_heur).(l_learnt)) in *.
          destruct Hp_sh as (Hll_sh_le & Hctrl_sh & Horig_sh & Hprot_sh & Hqry_sh &
                             Hcore_sh & Hdb_sh & Hw_sh & Hocc_sh & Hext_sh &
                             Hcf_sh & Hridx_sh & Hnres_sh & Hnred_sh & Hninp_sh & Hrrem_sh &
                             Hbump_sh & Hstmp_sh & Hvs_sh & Hva_sh & Hls_sh &
                             Hlb0_sh & Hnd_sh & Hent_sh_tk & _ & Hlits_sh & Hlvl_set_sh).
          simpl in Hcore_sh, Hdb_sh, Hw_sh, Hocc_sh, Hext_sh,
                   Hrrem_sh, Hbump_sh, Hstmp_sh, Hvs_sh, Hva_sh, Hls_sh,
                   Hlb0_sh, Hent_sh_tk, Hlits_sh, Hlvl_set_sh.
          assert (Hll_sh_b : 1 <= ll_sh <= N) by lia.
          assert (Hlb0_sh_eq : z_nth lb_sh 0 0 = uip_lit) by (rewrite Hlb0_sh; exact Hlb0_min).
          (* Unpack `Hact_sh` to expose `HeurWF` of `idt_sh.(id_kd).(kd_heur)`: *)
          iDestruct "Hact_sh" as "[Hraw_sh %Hact_sh]".
          pose proof (kinv_heur _ _ (iai_kernel _ _ _ _ Hact_sh)) as Hhwf_sh.
          rewrite Hcore_sh Hmv1 in Hhwf_sh.
          pose proof (iai_scratch _ _ _ _ Hact_sh) as Hscwf_sh.
          rewrite Hcore_sh Hmv1 in Hscwf_sh.
          pose proof (hwf_len_learnt _ _ Hhwf_sh) as Hllb_sh; fold lb_sh in Hllb_sh.
          pose proof (hwf_ib_learnt  _ _ Hhwf_sh) as Hiblb_sh; fold lb_sh in Hiblb_sh.
          assert (Htake_sh : take (Z.to_nat ll_sh) lb_sh = uip_lit :: z_slice lb_sh 1 (ll_sh - 1))
            by (rewrite (take_learnt_buf_cons lb_sh ll_sh ltac:(lia)) Hlb0_sh_eq; reflexivity).
          assert (Hent_sh : SatModel.entails (F_irred_of kd1) (uip_lit :: z_slice lb_sh 1 (ll_sh - 1)))
            by (rewrite -Htake_sh; exact Hent_sh_tk).
          assert (Hwf_sh : List.Forall (fun l =>
            CdclModel.valid_lit_n N l /\
            elim_of_core c1 (SatModel.lit_var l) = false /\
            assign_of_core c1 l = -1 /\
            0 < vlevel_of_core c1 (SatModel.lit_var l) < c1.(kc_level))
            (z_slice lb_sh 1 (ll_sh - 1))).
          { apply List.Forall_forall; intros q Hq_in.
            destruct (z_slice_in_lookup lb_sh 1 (ll_sh - 1) q ltac:(lia) ltac:(lia) Hq_in)
              as [k [Hk_b Hk_lk]].
            assert (Hq_eq : z_nth lb_sh (1 + k) 0 = q) by (apply z_nth_lookup; [lia | exact Hk_lk]).
            destruct (Hlits_sh (1 + k) ltac:(lia)) as (Hvq & Helq & Haq & Hvlq_lt).
            rewrite Hmv1 Hq_eq in Hvq; rewrite Hq_eq in Helq, Haq, Hvlq_lt.
            assert (Hin_lvl_sh : In (vlevel_of_core c1 (SatModel.lit_var q))
              (List.map (fun l => vlevel_of_core c1 (SatModel.lit_var l))
                        (drop 1 (take (Z.to_nat ll_sh) lb_sh)))).
            { rewrite (drop_1_take_eq_z_slice lb_sh ll_sh ltac:(lia)).
              exact (in_map (fun l => vlevel_of_core c1 (SatModel.lit_var l)) _ q Hq_in). }
            apply (proj1 (Hlvl_set_sh _)) in Hin_lvl_sh.
            rewrite (drop_1_take_eq_z_slice lb_min ll_min ltac:(lia)) in Hin_lvl_sh.
            apply in_map_iff in Hin_lvl_sh as [r [Heq_lvl Hr_in]].
            pose proof Hwf_min as Hwf_f; rewrite List.Forall_forall in Hwf_f.
            destruct (Hwf_f r Hr_in) as (_ & _ & _ & Hvl_r).
            exact (conj Hvq (conj Helq (conj Haq (conj ltac:(lia) Hvlq_lt)))). }
          unfold inc_rawR, incCtrlR, kernel_rawR, heurR.
          iDestruct "Hraw_sh" as "(Hst & (Hk & Hvc & Hpu & Hac & Hal) & Horig & Hprot & Hqry & Hscr & (Hkst & Hcore & (Hcf & Hridx & Hnres & Hnred & Hninp & Hrrem & Hbump & Hstmp & Hps & Hpa & Hpls & Hplr & Hlvs & Hla & Hlls & Hllb) & Hdb & Hwatch & Hocc & Hext))".
          iEval (rewrite Horig_sh) in "Horig".
          iEval (rewrite Hprot_sh) in "Hprot".
          iEval (rewrite Hqry_sh) in "Hqry".
          iEval (rewrite Hctrl_sh /=) in "Hk Hvc Hpu Hac Hal".
          iEval (rewrite Hctrl_sh /=) in "Hkst Hcore Hcf Hridx Hnres Hnred Hninp Hrrem Hbump Hstmp Hps Hpa Hpls Hplr Hdb Hwatch Hocc Hext".
          iEval (rewrite Hcore_sh) in "Hcore".
          iEval (rewrite Hdb_sh) in "Hdb".
          iEval (rewrite Hw_sh) in "Hwatch".
          iEval (rewrite Hocc_sh) in "Hocc".
          iEval (rewrite Hext_sh) in "Hext".
          iEval (rewrite Hrrem_sh) in "Hrrem".
          iEval (rewrite Hbump_sh) in "Hbump".
          iEval (rewrite Hstmp_sh) in "Hstmp".
          iEval (rewrite Hvs_sh) in "Hlvs".
          iEval (rewrite Hva_sh) in "Hla".
          iEval (rewrite Hls_sh) in "Hlls".
          iEval (fold lb_sh) in "Hllb".
          (* `int bt_lvl = 0; if (learnt_len >= 2) ...` *)
          iApply (wp_decl_int_const inc_tu); [exact int_bound_0|]. iIntros (btl_p) "Hbtl".
          iStep (isp_wp_analyze_bt_lvl _ _ _ this kp ll_p btl_p (idt_sh.(id_kd).(kd_heur).(p_learnt))
                    F_orig kd1 uip_lit ll_sh lb_sh)
            with "Hmod Hll Hbtl Hst Hk Hkst Hcore Hplr Hllb";
            [solve_local_inc | solve_local_inc | solve_local_inc | exact Hinv1 |
             simpl; lia | rewrite Hmv1; exact Hll_sh_b | rewrite Hmv1; exact Hllb_sh |
             exact Hiblb_sh | exact Hlb0_sh_eq | rewrite Hmv1; exact Hwf_sh | exact Hent_sh |].
          iIntros (bt_lvl lb_fin) "(%Hbt_b & _ & %Hllb_fin & %Hiblb_fin & %Hlb0_fin & %Hwf_fin & %Hent_fin) Hll Hbtl Hst Hk Hkst Hcore Hplr Hllb".
          simpl in Hbt_b, Hllb_fin, Hwf_fin; rewrite Hmv1 in Hllb_fin, Hwf_fin.
          assert (Hbt_N : 0 <= bt_lvl <= N).
          { pose proof (cwf_lvl_bnd _ _ Hcwf1) as Hlvl_b.
            rewrite Hmv1 in Hlvl_b; lia. }
          assert (Hval_fin : List.Forall (CdclModel.valid_lit_n c1.(kc_max_var)) (z_slice lb_fin 1 (ll_sh - 1))).
          { rewrite Hmv1; eapply List.Forall_impl; [|exact Hwf_fin]; intros q (Hq & _); exact Hq. }
          (* `int mv = k->max_var; int st_cnt = k->stamp_counter; if (st_cnt >= 1000000000) ...` *)
          iEval (unfold coreR) in "Hcore".
          iDestruct "Hcore" as "(Hm & Hcore_rest)".
          iEval (rewrite Hmv1) in "Hm".
          iStep (wp_decl_k_field_int _ "mv"%pstring "max_var"%pstring)
            with "Hk Hst Hkst Hm"; [solve_local_inc|].
          iIntros (mv_p) "Hk Hst Hkst Hm Hmv_l".
          iEval (rewrite -Hmv1) in "Hm".
          iAssert (coreR kp 1 c1) with "[Hm Hcore_rest]" as "Hcore"; [unfold coreR; iFrame|].
          iStep (wp_decl_k_field_int _ "st_cnt"%pstring "stamp_counter"%pstring)
            with "Hk Hst Hkst Hstmp"; [solve_local_inc|].
          iIntros (stcnt_p) "Hk Hst Hkst Hstmp Hstcnt".
          iStep (isp_wp_analyze_stamp_rst _ _ _ this kp zero_p mv_p stcnt_p
                    (idt_sh.(id_kd).(kd_heur).(p_lstamp)) N h0.(kh_stamp_counter) h0.(l_lstamp))
            with "Hzero Hmv_l Hstcnt Hst Hk Hkst Hstmp Hpls Hlls";
            [solve_local_inc | solve_local_inc | solve_local_inc | solve_local_inc |
             exact HN_b | exact (hwf_stmp_bnd _ _ Hhwf0) |
             exact (hwf_len_lstamp _ _ Hhwf0) | exact (hwf_ib_lstamp _ _ Hhwf0) |].
          iIntros (st_mid ls_mid [Hst_mid_b [Hlls_mid Hib_ls_mid]])
            "Hzero Hmv_l Hstcnt Hst Hk Hkst Hstmp Hpls Hlls".
          (* `int cur_stamp = st_cnt + 1; k->stamp_counter = cur_stamp; int glue = 1; int gj = 1; while (gj < learnt_len) ...` *)
          set (cur_stamp := st_mid + 1).
          assert (Hib_cst : int_bound cur_stamp) by (unfold cur_stamp, int_bound; lia).
          iStep (wp_decl_int_op_var_const inc_tu _ "cur_stamp"%pstring "st_cnt"%pstring Badd _ _
                    stcnt_p 1 st_mid 1 cur_stamp)
            with "Hstcnt";
            [discriminate | solve_local_inc | unfold int_bound; lia | exact int_bound_1 |
             exact Hib_cst | reflexivity |].
          iIntros (cst_p) "Hstcnt Hcst".
          iStep (wp_stmt_set_k_field_int_var _ "stamp_counter"%pstring "cur_stamp"%pstring)
            with "Hk Hst Hkst Hstmp Hcst";
            [solve_local_inc | solve_local_inc |].
          iIntros "Hk Hst Hkst Hstmp Hcst".
          iApply (wp_decl_int_const inc_tu); [exact int_bound_1|]. iIntros (glue_p) "Hglue".
          iApply (wp_decl_int_const inc_tu); [exact int_bound_1|]. iIntros (gj_p) "Hgj".
          iStep (isp_wp_analyze_glue _ _ _ this kp ll_p cst_p glue_p gj_p
                    (idt_sh.(id_kd).(kd_heur).(p_lstamp)) (idt_sh.(id_kd).(kd_heur).(p_learnt))
                    db0.(kdb_num_clauses) c1 ll_sh cur_stamp ls_mid lb_fin)
            with "Hmod Hll Hcst Hglue Hgj Hst Hk Hkst Hcore Hpls Hplr Hlls Hllb";
            [solve_local_inc | solve_local_inc | solve_local_inc | solve_local_inc | solve_local_inc |
             exact Hcwf1 | rewrite Hmv1; exact Hll_sh_b | exact Hib_cst |
             rewrite Hmv1; exact Hlls_mid | exact Hib_ls_mid |
             rewrite Hmv1; exact Hllb_fin | exact Hval_fin |].
          iIntros (glue_fin ls_fin [Hgl_b [Hlls_fin Hib_ls_fin]])
            "Hll Hcst Hglue Hgj Hst Hk Hkst Hcore Hpls Hplr Hlls Hllb".
          rewrite Hmv1 in Hlls_fin.
          (* Rebuild `HeurData` (`h_fin`) & `KernelInv F_orig kd_h` *)
          set (h_sh0 := idt_sh.(id_kd).(kd_heur)).
          set (h_fin :=
            {| kh_conflicts     := h_sh0.(kh_conflicts);
               kh_restart_idx   := h_sh0.(kh_restart_idx);
               kh_next_restart  := h_sh0.(kh_next_restart);
               kh_next_reduce   := h_sh0.(kh_next_reduce);
               kh_next_inprobe  := h_sh0.(kh_next_inprobe);
               kh_restarts_rem  := h0.(kh_restarts_rem);
               kh_bump_tick     := tick_u;
               kh_stamp_counter := cur_stamp;
               p_vseen  := h_sh0.(p_vseen);  l_vseen  := vs_clr;
               p_vact   := h_sh0.(p_vact);   l_vact   := vact_u;
               p_lstamp := h_sh0.(p_lstamp); l_lstamp := ls_fin;
               p_learnt := h_sh0.(p_learnt); l_learnt := lb_fin |}).
          assert (Hhwf_fin : HeurWF N h_fin).
          { constructor; simpl;
              [exact (hwf_confl_bnd _ _ Hhwf_sh) |
               exact (hwf_ridx_bnd  _ _ Hhwf_sh) |
               exact (hwf_nres_bnd  _ _ Hhwf_sh) |
               exact (hwf_nred_bnd  _ _ Hhwf_sh) |
               exact (hwf_ninp_bnd  _ _ Hhwf_sh) |
               exact (hwf_rrem_bnd  _ _ Hhwf0)   |
               exact Htick_u | unfold cur_stamp; lia |
               exact Hlvs_clr | exact Hlva_u | exact Hlls_fin | exact Hllb_fin |
               exact Hz_clr | exact Hibva_u | exact Hib_ls_fin | exact Hiblb_fin]. }
          set (kd_h := {| kd_core  := c1;
                          kd_heur  := h_fin;
                          kd_db    := db0;
                          kd_watch := kd0.(kd_watch);
                          kd_occ   := kd0.(kd_occ);
                          kd_ext   := kd0.(kd_ext) |}).
          assert (Hinv_h : KernelInv F_orig kd_h).
          { constructor; simpl;
              [exact Hcwf1 | rewrite Hmv1; exact Hhwf_fin |
               exact (kinv_db _ _ Hinv1) | exact (kinv_watch _ _ Hinv1) |
               exact (kinv_occ _ _ Hinv1) | exact (kinv_ext _ _ Hinv1) |
               destruct (kinv_sem _ _ Hinv1) as [Hs1 Hs2]; constructor; [exact Hs1 | exact Hs2]]. }
          iAssert (heurR kp 1 h_fin)
            with "[Hcf Hridx Hnres Hnred Hninp Hrrem Hbump Hstmp Hps Hpa Hpls Hplr Hlvs Hla Hlls Hllb]"
            as "Hheur_fin"; [unfold heurR; simpl; iFrame|].
          (* `k->backtrack(bt_lvl); if (bt_lvl < assump_level) { assump_level = bt_lvl; }` *)
          iStep (wp_stmt_k_backtrack_var _ "bt_lvl"%pstring _ _
                    this kp btl_p 1 1 1 1 db0.(kdb_num_clauses) bt_lvl c1)
            with "Hmod Hk Hst Hkst Hcore Hbtl";
            [solve_local_inc | solve_local_inc | exact Hcwf1 | lia |].
          iIntros (c_bt) "(%Hcwf_bt & %Hmv_bt & %Hu_bt & %Hl_bt & _ & %Hel_bt & %Hvl_bt & %Hl0_bt & %Hcnt_bt & %Hlt_bt) Hk Hst Hkst Hcore Hbtl".
          rewrite Hmv1 in Hmv_bt; rewrite Hmv1 in Hlt_bt.
          destruct (analyze_bt_post_props F_orig kd_h uip_lit ll_sh bt_lvl lb_fin c_bt
                      Hinv_h Hnu1 Hbt_b
                      (ltac:(simpl; rewrite Hmv1; exact Hv_uip))
                      Hel_uip Hlvl_uip
                      (ltac:(simpl; rewrite Hmv1; exact Hwf_fin))
                      Hent_fin Hcwf_bt
                      (ltac:(simpl; rewrite Hmv1; exact Hmv_bt))
                      Hu_bt Hl_bt Hel_bt Hvl_bt Hl0_bt
                      (ltac:(simpl; rewrite Hmv1; exact Hlt_bt)))
            as (Hinv_bt & Hnu_bt & Hel_u_bt & Ha_u_bt & Hwf_sl_bt & Hent_bt).
          simpl in Hwf_sl_bt; rewrite Hmv1 in Hwf_sl_bt.
          destruct (active_bt_min_al_trail_props F_Added C_pending CB_pending idt1 bt_lvl c_bt
                      Hact1 (ltac:(simpl; lia)) Hcwf_bt
                      (ltac:(simpl; rewrite Hmv1; exact Hmv_bt))
                      Hl_bt Hvl_bt (fun Heq => ltac:(simpl in Heq; lia))
                      (ltac:(simpl; rewrite Hmv1; exact Hlt_bt)))
            as [Hass_bt Habove_bt]; simpl in Hass_bt, Habove_bt.
          rewrite Hl_bt in Habove_bt.
          set (kd_bt := {| kd_core  := c_bt;
                           kd_heur  := h_fin;
                           kd_db    := db0;
                           kd_watch := kd0.(kd_watch);
                           kd_occ   := kd0.(kd_occ);
                           kd_ext   := kd0.(kd_ext) |}).
          assert (HF_bt_0 : F_irred_of kd_bt = F_irred_of kd0)
            by (unfold F_irred_of, level0_unit_clauses; simpl; rewrite Hl0_bt Hl0_1; reflexivity).
          assert (Hel_bt_0 : forall v : Z, elim_of_core c_bt v = elim_of_core c0 v)
            by (intros v; rewrite (Hel_bt v); exact (Hel1 v)).
          assert (Hcnt_bt_0 : forall d : nat, (d <= Z.to_nat bt_lvl)%nat ->
            level_counts_of c_bt d = level_counts_of c0 d)
            by (intros d Hd; rewrite (Hcnt_bt d Hd); exact (Hcnt1 d ltac:(lia))).
          set (al' := Z.min bt_lvl al0).
          (* Step `if (bt_lvl < assump_level) { assump_level = bt_lvl; }` *)
          match goal with
          | |- _ (wp_block inc_tu ?ρ_al (Sif _ _ _ _ _ :: ?ss_fin) ?K_al) =>
            set (rho_al := ρ_al); set (K_fin := K_al)
          end.
          iAssert (this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint al') -*
                   this  |-> structR inc_cls 1$m -*
                   btl_p |-> primR Tint 1$m (Vint bt_lvl) -*
                   wp_block inc_tu rho_al [inc_analyze_s_finish] K_fin)%I
            with "[- Hal Hst Hbtl]" as "Hjoin_al"; last first.
          { iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (bt_lvl < al0))
                      (btl_p |-> primR Tint 1$m (Vint bt_lvl) **
                       this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint al0) **
                       this |-> structR inc_cls 1$m))
              with "Hbtl Hal Hst";
              [intros ?; apply wp_cmp_local_field;
                 [solve_local_inc | solve_local_inc |
                  unfold int_bound, MAX_KERNEL_VARS in *; lia |
                  unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity] |].
            iSplit; iIntros (Hbt_lt_al) "(Hbtl & Hal & Hst)".
            - apply bool_decide_eq_true_1 in Hbt_lt_al.
              assert (Hal'_eq : al' = bt_lvl) by (unfold al'; lia).
              iStep (wp_stmt_set_field_var inc_tu _ inc_cls "assump_level"%pstring "bt_lvl"%pstring [] _
                        this btl_p 1 1 al0 bt_lvl)
                with "Hal Hst Hbtl";
                [exact cadical_inc_tu_cpp17 | solve_local_inc | solve_local_inc |].
              iIntros "Hal Hst Hbtl".
              iApply wp_block_nil. iApply Kseq_elim_normal.
              iEval (rewrite -Hal'_eq) in "Hal".
              iApply ("Hjoin_al" with "Hal Hst Hbtl").
            - apply bool_decide_eq_false_1 in Hbt_lt_al.
              assert (Hal'_eq : al' = al0) by (unfold al'; lia).
              iEval (rewrite -Hal'_eq) in "Hal".
              iApply ("Hjoin_al" with "Hal Hst Hbtl"). }
          iIntros "Hal Hst Hbtl".
          unfold rho_al, K_fin; clear rho_al K_fin.
          (* Final sub-block `inc_analyze_s_finish`: *)
          iAssert (kernel_rawR kp 1 kd_bt)
            with "[Hkst Hcore Hheur_fin Hdb Hwatch Hocc Hext]" as "Hraw_bt";
            [unfold kernel_rawR; simpl; iFrame|].
          iStep (isp_wp_analyze_finish _ _ this kp ll_p uip_p glue_p
                    F_Added C_pending CB_pending idt0 kd_bt uip_lit ll_sh bt_lvl glue_fin lb_fin)
            with "Hmod Hll Huip Hglue Hst Hk Hraw_bt";
            [solve_local_inc | solve_local_inc | solve_local_inc | solve_local_inc |
             exact Hact0 | exact Hpu0 | exact Hnu0 | exact Hinv_bt | exact Hnu_bt |
             exact Hmv_bt | exact Hl_bt | exact Hbt_N | reflexivity | reflexivity | reflexivity |
             exact HF_bt_0 | exact Hel_bt_0 | exact Hcnt_bt_0 | exact Hass_bt | exact Habove_bt |
             exact Hll_sh_b | exact Hgl_b | exact Hllb_fin | exact Hiblb_fin | exact Hlb0_fin |
             exact Hv_uip | exact Hel_u_bt | exact Ha_u_bt | exact Hwf_sl_bt | exact Hent_bt |].
          iIntros (kd_final Hfin_p) "Hll Huip Hglue Hst Hk Hraw_fin".
          destruct (Hfin_p eq_refl) as (Hact_fin & Hmv_fin & Hnu_fin & Hfuel_fin).
          (* Destroy all 19 block-scope locals in reverse declaration order! *)
          iApply (Kdel_int_elim gj_p ll_sh);         [done|]. iFrame "Hgj".
          iApply (Kdel_int_elim glue_p glue_fin);    [done|]. iFrame "Hglue".
          iApply (Kdel_int_elim cst_p cur_stamp);    [done|]. iFrame "Hcst".
          iApply (Kdel_int_elim stcnt_p st_mid);     [done|]. iFrame "Hstcnt".
          iApply (Kdel_int_elim mv_p N);             [done|]. iFrame "Hmv_l".
          iApply (Kdel_int_elim btl_p bt_lvl);       [done|]. iFrame "Hbtl".
          iApply (Kdel_int_elim cj_p ll_min);        [done|]. iFrame "Hcj".
          iApply (Kdel_int_elim rj_p ll_u);          [done|]. iFrame "Hrj".
          iApply (Kdel_int_elim wj_p ll_min);        [done|]. iFrame "Hwj".
          iApply (Kdel_bool_elim duip_p true);       [done|]. iFrame "Hduip".
          iApply (Kdel_int_elim uip_p uip_lit);      [done|]. iFrame "Huip".
          iApply (Kdel_int_elim tidx_p tidx_u);      [done|]. iFrame "Htidx".
          iApply (Kdel_int_elim skv_p skv_u);        [done|]. iFrame "Hskv".
          iApply (Kdel_int_elim ccid_p ccid_u);      [done|]. iFrame "Hccid".
          iApply (Kdel_int_elim al_p al_u);          [done|]. iFrame "Hal_l".
          iApply (Kdel_int_elim ll_p ll_sh);         [done|]. iFrame "Hll".
          iApply (Kdel_int_elim zero_p 0);           [done|]. iFrame "Hzero".
          iApply (Kdel_int_elim one_p 1);            [done|]. iFrame "Hone".
          iApply (Kdel_int_elim clvl0_p c0.(kc_level)); [done|]. iFrame "Hclvl0".
          iApply (Kdel_int_elim k0_p clen0);         [done|]. iFrame "Hk0".
          iApply (Kdel_int_elim ml_p max_lvl);       [done|]. iFrame "Hml".
          iApply (Kdel_int_elim clen0_p clen0);      [done|]. iFrame "Hclen0".
          iApply (Kdel_int_elim coff0_p coff0);      [done|]. iFrame "Hcoff0".
          iApply Kmeth_void_direct. iIntros (rp) "Hrp".
          match type of Hact_fin with IncActiveInv _ _ _ ?idf => set (idt_fin0 := idf) end.
          set (idt_fin := idt_set_scratch_idle idt_fin0 idt_sh.(id_scratch)).
          assert (Hact_fin_sh : IncActiveInv F_Added C_pending CB_pending idt_fin).
          { destruct Hact_fin; constructor; try assumption.
            change (IncScratchWF kd_final.(kd_core).(kc_max_var) idt_sh.(id_scratch)).
            rewrite Hmv_fin; exact Hscwf_sh. }
          iEval (rewrite Hpu0) in "Hpu".
          iApply ("HQ" $! rp idt_fin
                    with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hraw_fin] Hconfl Hrp").
          - exact (conj Hmv_fin (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                     (or_intror (or_intror (conj eq_refl (conj Hac0 (conj Hnu_fin
                       (conj eq_refl Hfuel_fin))))))))))).
          - unfold inc_activeR, inc_rawR, incCtrlR; simpl; iFrame; iPureIntro; exact Hact_fin_sh. }
        (* Step `if (max_lvl < cur_lvl0) { k->backtrack(max_lvl); }` into `Hafter_bt1`! *)
        iStep (wp_block_if_then_r inc_tu _ _ _ _ _ (bool_decide (max_lvl < c0.(kc_level)))
                  (ml_p    |-> primR Tint 1$m (Vint max_lvl) **
                   clvl0_p |-> primR Tint 1$m (Vint c0.(kc_level))))
          with "Hml Hclvl0";
          [intros ?; apply wp_cmp_locals;
             [solve_local_inc | solve_local_inc |
              unfold int_bound, MAX_KERNEL_VARS in *; lia |
              unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity] |].
        iSplit; iIntros (Hlt_c0) "[Hml Hclvl0]".
        * apply bool_decide_eq_true_1 in Hlt_c0.
          iStep (wp_stmt_k_backtrack_var _ "max_lvl"%pstring [] _
                    this kp ml_p 1 1 1 1 db0.(kdb_num_clauses) max_lvl c0)
            with "Hmod Hk Hst Hkst Hcore Hml";
            [solve_local_inc | solve_local_inc | exact Hcwf0 | lia |].
          iIntros (c1) "(%Hcwf1 & %Hmv1 & %Hu1 & %Hl1 & _ & %Hel1 & %Hvl1 & %Hl0_1 & %Hcnt1 & %Hlt_spec) Hk Hst Hkst Hcore Hml".
          destruct (analyze_init_uip_state F_orig kd0 confl_cid max_lvl c1
                      Hinv0 Hnu0 Hcid0 Hg0 Hall_f0 Hml_ge1 Hml_ub Hml_ex
                      Hcwf1 Hmv1 Hu1 Hl1 Hel1 Hvl1 Hl0_1 Hcnt1
                      (fun Heq => False_rect _ (Z.lt_neq _ _ Hlt_c0 Heq)) Hlt_spec)
            as [Hinv1 [Huci1 Hpre1]].
          destruct (active_bt_min_al_trail_props F_Added C_pending CB_pending idt0 max_lvl c1
                      Hact0 (conj (Z.le_trans _ _ _ (Z.le_0_1) (proj1 Hml_ge1)) (proj2 Hml_ge1))
                      Hcwf1 Hmv1 Hl1 Hvl1 (fun Heq => False_rect _ (Z.lt_neq _ _ Hlt_c0 Heq)) Hlt_spec)
            as [Hass1 Habove1].
          fold al0 in Hass1, Habove1.
          rewrite (Z.min_r _ _ (Z.lt_le_incl _ _ Hml_gt_al)) in Hass1, Habove1.
          set (idt1 := idt_bt_with_al idt0 c1 al0).
          assert (HF_irr1 : F_irred_of idt1.(id_kd) = F_irred_of kd0)
            by (unfold F_irred_of, level0_unit_clauses, idt1, idt_bt_with_al; simpl; rewrite Hl0_1; reflexivity).
          assert (Hact1 : IncActiveInv F_Added C_pending CB_pending idt1).
          { constructor; simpl.
            - exact Hinv1.
            - rewrite Hu1; exact (iai_perm_sync _ _ _ _ Hact0).
            - exact (iai_synced _ _ _ _ Hact0).
            - rewrite Hl1; lia.
            - rewrite Hmv1; constructor; simpl.
              + exact (icwf_cap_bnd _ _ (iai_ctrl _ _ _ _ Hact0)).
              + exact (icwf_al_bnd _ _ (iai_ctrl _ _ _ _ Hact0)).
            - rewrite Hmv1; exact (iai_orig _ _ _ _ Hact0).
            - rewrite Hmv1; exact (iai_prot _ _ _ _ Hact0).
            - rewrite Hmv1; exact (iai_query _ _ _ _ Hact0).
            - rewrite Hmv1; exact (iai_scratch _ _ _ _ Hact0).
            - exact (iai_added_sem _ _ _ _ Hact0).
            - exact (iai_abuf_sem _ _ _ _ Hact0).
            - exact (iai_cbld_sem _ _ _ _ Hact0).
            - cbv zeta; simpl; rewrite Hmv1 Hu1.
              destruct (iai_prot_cover _ _ _ _ Hact0) as [Hp1 [Hp2 [Hp3 [Hp4 Hp5]]]].
              refine (conj Hp1 (conj _ (conj Hp3 (conj Hp4 Hp5)))).
              intros Hpu Hnu v Hv Hpv; rewrite (Hel1 v); exact (Hp2 Hpu Hnu v Hv Hpv).
            - exact Hass1.
            - exact Habove1.
            - cbv zeta; simpl; rewrite Hmv1 Hu1; intros Hpu Hnu Hpos.
              change (level0_unit_clauses c1 ++ active_irred_clauses db0) with (F_irred_of idt1.(id_kd)).
              rewrite HF_irr1; exact (iai_uspi_protected _ _ _ _ Hact0 Hpu Hnu Hpos).
            - rewrite Hu1; intros Hpu Hnu Hirr.
              change (level0_unit_clauses c1 ++ active_irred_clauses db0) with (F_irred_of idt1.(id_kd)).
              rewrite HF_irr1; exact (iai_restore_sem _ _ _ _ Hact0 Hpu Hnu Hirr). }
          iApply wp_block_nil. iApply Kseq_elim_normal.
          iApply (Hafter_bt1 c1 Hact1 Hinv1 Hmv1 (eq_trans Hu1 Hnu0) Hl1 Hel1 Hl0_1 Hcnt1
                    (ltac:(change (UipCoreInv c0.(kc_max_var) c1 h0.(l_vseen) h0.(l_learnt)
                                     1 0 c1.(kc_trail_sz));
                           rewrite -Hmv1; exact Huci1)) Hpre1).
          iFrame "∗ #".
        * apply bool_decide_eq_false_1 in Hlt_c0.
          assert (Heq_c0 : max_lvl = c0.(kc_level)) by lia.
          destruct (analyze_init_uip_state F_orig kd0 confl_cid max_lvl c0
                      Hinv0 Hnu0 Hcid0 Hg0 Hall_f0 Hml_ge1 Hml_ub Hml_ex
                      Hcwf0 eq_refl eq_refl (eq_sym Heq_c0)
                      (fun _ => eq_refl) (fun _ => eq_refl) eq_refl (fun _ _ => eq_refl)
                      (fun _ => eq_refl) (ltac:(intro Hlt; change (max_lvl < kc_level c0) in Hlt; lia)))
            as [Hinv1 [Huci1 Hpre1]].
          assert (Hidt0_eq : idt_bt_with_al idt0 c0 al0 = idt0).
          { unfold idt_bt_with_al; destruct idt0 as [ic io ip iq sc [c h db w o e]];
              destruct ic; simpl in *; reflexivity. }
          iApply (Hafter_bt1 c0 (ltac:(rewrite Hidt0_eq; exact Hact0)) Hinv1 eq_refl Hnu0 (eq_sym Heq_c0)
                    (fun _ => eq_refl) eq_refl (fun _ _ => eq_refl) Huci1 Hpre1).
          iFrame "∗ #".
  Qed.

End AnalyzeWithShrinkProof.


(* ========================================================================== *)
(** ** 4. Active-State BCP & `IncrementalKernel::solve()` (`wp_inc_solve`)    *)
(* ========================================================================== *)

Section IncrementalPropagateActive.
  Context `{Σ : cpp_logic} {σ : genv}.

  Let tu := cadical_core_cpp.source.
  #[local] Abbreviation _field := (@o_field σ).

  Local Lemma isp_unit_prop_vlevel_keep (nc : Z) (c0 : CoreData) (l0 cid q : Z) :
    CoreWF nc c0 ->
    CdclModel.valid_lit_n c0.(kc_max_var) l0 ->
    assign_of_core c0 l0 = 0 ->
    CdclModel.valid_lit_n c0.(kc_max_var) q ->
    assign_of_core c0 q <> 0 ->
    vlevel_of_core (core_assign_lit c0 l0 cid) (SatModel.lit_var q) =
    vlevel_of_core c0 (SatModel.lit_var q).
  Proof.
    intros Hcwf Hvl0 Ha0 Hvq Hq_nz.
    pose proof (cwf_vars_bnd _ _ Hcwf).
    pose proof (cwf_len_vlevel _ _ Hcwf).
    pose proof (CdclModel.valid_lit_n_var _ _ Hvl0).
    pose proof (CdclModel.valid_lit_n_var _ _ Hvq).
    assert (Hvar_ne : SatModel.lit_var q <> SatModel.lit_var l0).
    { intros Heq.
      destruct (InprocessingModel.lit_var_eq_cases q l0 (proj1 Hvq) (proj1 Hvl0) Heq) as [-> | ->]; [congruence|].
      destruct (cwf_vals_sym _ _ Hcwf l0 Hvl0) as [_ Hsy]; lia. }
    unfold vlevel_of_core, core_assign_lit; simpl.
    replace ((1 <=? SatModel.lit_var q) && (SatModel.lit_var q <=? c0.(kc_max_var))) with true by lia.
    change (Z.abs l0) with (SatModel.lit_var l0).
    apply z_nth_insert_ne; lia.
  Qed.

  Local Lemma isp_unit_prop_trail_prefix (nc : Z) (c0 : CoreData) (l0 cid idx : Z) :
    CoreWF nc c0 ->
    CdclModel.valid_lit_n c0.(kc_max_var) l0 ->
    elim_of_core c0 (SatModel.lit_var l0) = false ->
    assign_of_core c0 l0 = 0 ->
    0 <= idx < c0.(kc_trail_sz) ->
    z_nth (core_assign_lit c0 l0 cid).(l_trail) idx 0 = z_nth c0.(l_trail) idx 0.
  Proof.
    intros Hcwf Hvl0 Hel0 Ha0 Hidx.
    pose proof (cwf_unassigned_room _ _ _ Hcwf Hvl0 Hel0 Ha0).
    pose proof (cwf_len_trail _ _ Hcwf).
    pose proof (cwf_vars_bnd _ _ Hcwf).
    simpl; apply z_nth_insert_ne; lia.
  Qed.

  Local Lemma isp_wp_prop_scan_loop (ρ : region) (bnd_nm : ident)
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
        set (kp_i := off + k).
        set (lk := z_nth db_cur.(l_db_lits) kp_i 0).
        assert (Hlk_kp : db_cur.(l_db_lits) !! Z.to_nat kp_i = Some lk) by (apply lookup_lt_z_nth; unfold kp_i; lia).
        assert (Hv_lk : CdclModel.valid_lit_n N lk).
        { rewrite List.Forall_forall in Hcl_v;
          exact (proj1 (Hcl_v lk (lookup_in_z_slice db_cur.(l_db_lits) off len k lk Hoff ltac:(lia) Hlk_kp))). }
        set (vk := assign_of_core c_cur lk).
        pose proof (proj1 (cwf_vals_sym _ _ Hcwf lk ltac:(rewrite Hmv; exact Hv_lk))) as Hvk_tri; fold vk in Hvk_tri.
        unfold dbR, int_arrR.
        iDestruct "Hdb" as "(Hnc_f & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff_a & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
        iStep (wp_decl_int_op_vars tu _ "kp"%pstring "off"%pstring "k"%pstring Badd _ _
                  off_p k_p 1 1 off k kp_i) with "Hoff Hk";
          [discriminate | discriminate | exact Hloff | exact Hlk |
           unfold int_bound, MAX_ARENA_CAP in *; lia |
           unfold int_bound, MAX_KERNEL_VARS in *; lia |
           unfold kp_i, int_bound, MAX_ARENA_CAP in *; lia | reflexivity |].
        iIntros (kp_p) "Hoff Hk Hkp".
        iStep (wp_decl_int_arr tu _ "lk"%pstring kernel_cls "db_lits"%pstring "kp"%pstring false)
          with "Hplits Hllits Hkp Hst";
          [discriminate | exact Hth | reflexivity | unfold kp_i; lia | exact Hlk_kp |].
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
             iApply (Kdel_int_elim kp_p kp_i); [done|]. iFrame "Hkp".
             iApply Kloop_elim_normal. iNext.
             unfold I_sc, dbR, int_arrR. iExists bnd_z, k. iFrame. iPureIntro.
             split; [lia | split; [intros _; reflexivity | split; [lia | right; lia]]].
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
             iApply (Kdel_int_elim kp_p kp_i); [done|]. iFrame "Hkp".
             iApply Kloop_elim_normal. iNext.
             unfold I_sc, dbR, int_arrR. iExists (k + 1), (-1). iFrame. iPureIntro.
             split; [lia | split; [intros ->; lia | split; [lia | left; split; [reflexivity|]]]].
             intros j Hj; destruct (Z.eq_dec j k) as [-> | Hne]; [exact Hvk_m1 | exact (Hall j ltac:(lia))].
      + apply bool_decide_eq_false_1 in Hk_lt.
        assert (Hk_eq : k = bnd_z) by lia; subst k.
        iExists false. iSplitR; [done|].
        iApply ("Hnext" $! bnd_z fk with "[%] Hk Hfk Hoff Hbnd Hst Hcore Hdb").
        split; [unfold int_bound, MAX_KERNEL_VARS in *; lia | exact Hfk_c].
    - unfold I_sc. iExists k0, (-1). iFrame. iPureIntro.
      split; [lia | split; [intros ?; lia | split; [lia | left; split; [reflexivity | intros j Hj; lia]]]].
  Qed.

  Local Lemma isp_wp_prop_rem_relink (ρ : region) (ss : list Stmt) (K : Kpred)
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
          unfold I_rem. iExists w_r, (-1), g2_v. iFrame. iPureIntro.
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
    - unfold I_rem. iExists w0, nwid, NW. iFrame. iPureIntro.
      refine (conj Hwwf0 (conj eq_refl (conj Hnwid (conj ltac:(lia) (conj (fun H => ltac:(lia)) (or_introl ltac:(lia))))))).
  Qed.

  (** Strengthened `CdclKernel::propagate()` exposing trail-prefix, `l_control`,
      and prior-assignment/level preservation alongside `KernelInv` and
      `kernel_solver_fuel` monotonicity: *)
  Local Theorem isp_wp_m_propagate (this : ptr) (F_orig : SatModel.cnf) (kd0 : KernelData)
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
          kd'.(kd_core).(l_control)          = kd0.(kd_core).(l_control) /\
          (forall idx : Z, 0 <= idx < kd0.(kd_core).(kc_trail_sz) ->
             z_nth kd'.(kd_core).(l_trail) idx 0 = z_nth kd0.(kd_core).(l_trail) idx 0) /\
          (forall q : Z, CdclModel.valid_lit_n kd0.(kd_core).(kc_max_var) q ->
             assign_of_core kd0.(kd_core) q <> 0 ->
             assign_of_core kd'.(kd_core) q = assign_of_core kd0.(kd_core) q /\
             vlevel_of_core kd'.(kd_core) (SatModel.lit_var q) =
               vlevel_of_core kd0.(kd_core) (SatModel.lit_var q)) /\
          kd'.(kd_heur) = kd0.(kd_heur) /\
          kd'.(kd_occ)  = kd0.(kd_occ) /\
          kd'.(kd_ext)  = kd0.(kd_ext) /\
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
    lazymatch goal with |- ?LHS |-- _ => let Qp := find_last_sep LHS in set (PostQ_ip := Qp) end.
    apply (wp_method_block0 tu kernel_cls QM Tint _ this); [reflexivity|].
    iIntros "(_ & [[Hraw0 %Hinv0] HQ])".
    set (N := kd0.(kd_core).(kc_max_var)) in *.
    pose proof (cwf_vars_bnd _ _ (kinv_core F_orig kd0 Hinv0)) as HN_b; fold N in HN_b.
    pose proof (cwf_prop_bnd _ _ (kinv_core F_orig kd0 Hinv0)) as Hp0_b.
    pose proof (cwf_tsz_bnd  _ _ (kinv_core F_orig kd0 Hinv0)) as Htsz0_b; fold N in Htsz0_b.
    iApply (wp_decl_int_neg_const tu); [exact int_bound_1 | exact int_bound_m1 |].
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
            kd.(kd_core).(l_control)          = kd0.(kd_core).(l_control) /\
            (forall idx : Z, 0 <= idx < kd0.(kd_core).(kc_trail_sz) ->
               z_nth kd.(kd_core).(l_trail) idx 0 = z_nth kd0.(kd_core).(l_trail) idx 0) /\
            (forall q : Z, CdclModel.valid_lit_n N q ->
               assign_of_core kd0.(kd_core) q <> 0 ->
               assign_of_core kd.(kd_core) q = assign_of_core kd0.(kd_core) q /\
               vlevel_of_core kd.(kd_core) (SatModel.lit_var q) =
                 vlevel_of_core kd0.(kd_core) (SatModel.lit_var q)) /\
            kd.(kd_heur) = kd0.(kd_heur) /\
            kd.(kd_occ)  = kd0.(kd_occ) /\
            kd.(kd_ext)  = kd0.(kd_ext) /\
            InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd) /\
            (kernel_solver_fuel kd <= kernel_solver_fuel kd0)%nat /\
            N - kd.(kd_core).(kc_propagated) <= Z.of_nat rem_out |] **
         m1_p |-> primR Tint 1$m (Vint (-1)) **
         kernel_rawR this 1 kd **
         PostQ_ip)%I).
    iApply (wp_block_while_fuel tu _ _ _ _ _ I_out (Z.to_nat (N - kd0.(kd_core).(kc_propagated)))
              with "[Hm1 Hraw0 HQ]").
    - unfold I_out, PostQ_ip.
      iDestruct 1 as (kd (Hinv & Hmv & Hnu & Hlv & Htsz_ge & Helim & Hel_eq & Hct & Htrp & Hkeep & Hh & Ho & He & HeqF & Hfu & Hrem0))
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
      iIntros (ft0 Hft0) "(Hp & Hst & Hts)". iSplitR; [done|].
      iApply wp_block_return_neg_const_r; [reflexivity | exact int_bound_1 | exact int_bound_m1 |].
      iIntros (rp) "Hrp".
      iApply (Kdel_int_elim m1_p (-1)); [done|]. iFrame "Hm1".
      iApply Kmeth_val_ret.
      iApply ("HQ" $! rp (-1) kd with "[%] [Hst Hm Hu Hl Hts Hp Hc_rest Hk_rest] Hrp").
      + exact (conj Hmv (conj Hnu (conj Hlv (conj Htsz_ge (conj Helim (conj Hel_eq
                (conj Hct (conj Htrp (conj Hkeep (conj Hh (conj Ho (conj He
                (conj HeqF (conj Hfu (or_introl (conj eq_refl Heq_pt)))))))))))))))).
      + unfold kernel_stateR, kernel_rawR, coreR; iFrame; iPureIntro; exact Hinv.
    - intros rem_out'. unfold I_out.
      iDestruct 1 as (kd1 (Hinv1 & Hmv1 & Hnu1 & Hlv1 & Htsz1 & Helim1 & Hel_eq1 & Hct1 & Htrp1 & Hkeep1 & Hh1 & Ho1 & He1 & HeqF1 & Hfu1 & Hrem1))
        "(Hm1 & Hraw1 & HQ)".
      pose proof (kinv_core  F_orig kd1 Hinv1) as Hcwf1.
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
        [reflexivity | unfold p_idx, int_bound, MAX_KERNEL_VARS in *; lia |
         unfold tsz1, int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
      iIntros (ft_o Hft_o) "(Hp & Hst & Hts)".
      destruct (bool_decide (p_idx < tsz1)) eqn:Hlt_pt.
      + apply bool_decide_eq_true_1 in Hlt_pt.
        iExists true. iSplitR; [done|].
        destruct (cwf_trail_entries _ _ Hcwf1 p_idx (conj (proj1 Hp1_b) Hlt_pt))
          as [tlit [Hlk_tlit [Hvtlit [_ [Ha_tlit _]]]]]; rewrite Hmv1 in Hvtlit.
        set (flit := -tlit).
        pose proof (CdclModel.valid_lit_n_neg N tlit Hvtlit) as Hvflit; fold flit in Hvflit.
        assert (Ha_flit1 : assign_of_core kd1.(kd_core) flit = -1)
          by (destruct (cwf_vals_sym _ _ Hcwf1 tlit ltac:(rewrite Hmv1; exact Hvtlit)) as [_ Hsy]; unfold flit; lia).
        set (false_s := CdclModel.model_lit_index flit).
        pose proof (CdclModel.model_lit_index_bounds N flit Hvflit) as Hfs_b; fold false_s in Hfs_b.
        destruct (kernel_inc_propagated_preserves_inv F_orig kd1 Hinv1 Hlt_pt)
          as [Hinv_inc [HF_inc [_ Hfu_inc]]].
        pose proof (wwf_cnt_bnd _ _ _ Hwwf1); pose proof (wwf_cap_bnd _ _ _ Hwwf1).
        pose proof (wwf_len_head _ _ _ Hwwf1) as Hlwh1; rewrite Hmv1 in Hlwh1.
        pose proof (wwf_head_rng _ _ _ Hwwf1 false_s ltac:(lia)) as Hwid0_b.
        set (wid0 := z_nth kd1.(kd_watch).(l_whead) false_s (-1)) in *.
        set (NW   := kd1.(kd_watch).(kw_num_watches)) in *.
        assert (Hlk_wh0 : kd1.(kd_watch).(l_whead) !! Z.to_nat false_s = Some wid0) by (apply lookup_lt_z_nth; lia).
        pose proof (watch_set_head_wf N kd1.(kd_db).(kdb_num_clauses) kd1.(kd_watch) false_s (-1)
                      HN_b ltac:(rewrite -Hmv1; exact Hwwf1) Hfs_b ltac:(lia)) as Hwwf_clr.
        iStep (wp_decl_int_field tu _ "p_idx"%pstring kernel_cls "propagated"%pstring _ _ this 1 1 p_idx) with "Hp Hst"; [reflexivity|].
        iIntros (pidx_p) "Hp Hst Hpidx".
        iStep (wp_stmt_set_field_var_const tu _ kernel_cls "propagated"%pstring "p_idx"%pstring Badd _ _
                  this pidx_p 1 1 p_idx p_idx 1 (p_idx + 1)) with "Hp Hst Hpidx";
          [exact cadical_tu_cpp17 | reflexivity | reflexivity |
           unfold p_idx, int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_1 |
           unfold p_idx, tsz1, int_bound, MAX_KERNEL_VARS in *; lia | reflexivity |].
        iIntros "Hp Hst Hpidx".
        unfold int_arrR.
        iStep (wp_decl_int_arr tu _ "true_lit"%pstring kernel_cls "trail_buf"%pstring "p_idx"%pstring false)
          with "Hptr Htrail Hpidx Hst";
          [discriminate | reflexivity | reflexivity | unfold p_idx; lia | exact Hlk_tlit |].
        iIntros (tl_p) "Hptr Htrail Hpidx Hst Htl".
        iStep (CdclCoreProof.wp_decl_int_neg_var _ "false_lit"%pstring "true_lit"%pstring _ _ tl_p 1 tlit) with "Htl";
          [discriminate | reflexivity |
           unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia |
           unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia |].
        iIntros (fl_p) "Htl Hfl".
        iStep (wp_decl_mcall1_local _ "false_s"%pstring "false_lit"%pstring fn_lit_index m_lit_index _ _
                  this fl_p 1 1 flit false_s emp (this |-> structR kernel_cls 1$m)) with "Hst Hfl";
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
          iStep (wp_decl_int_field tu _ "guard"%pstring kernel_cls "num_watches"%pstring _ _ this 1 1 NW) with "Hnw Hst"; [reflexivity|].
          iIntros (gd_p) "Hnw Hst Hgd".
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
                  kd_w.(kd_core).(l_control)          = kd0.(kd_core).(l_control) /\
                  (forall idx : Z, 0 <= idx < kd0.(kd_core).(kc_trail_sz) ->
                     z_nth kd_w.(kd_core).(l_trail) idx 0 = z_nth kd0.(kd_core).(l_trail) idx 0) /\
                  (forall q : Z, CdclModel.valid_lit_n N q ->
                     assign_of_core kd0.(kd_core) q <> 0 ->
                     assign_of_core kd_w.(kd_core) q = assign_of_core kd0.(kd_core) q /\
                     vlevel_of_core kd_w.(kd_core) (SatModel.lit_var q) =
                       vlevel_of_core kd0.(kd_core) (SatModel.lit_var q)) /\
                  assign_of_core kd_w.(kd_core) flit  = -1 /\
                  kd_w.(kd_heur) = kd0.(kd_heur) /\
                  kd_w.(kd_occ)  = kd0.(kd_occ) /\
                  kd_w.(kd_ext)  = kd0.(kd_ext) /\
                  kd_w.(kd_db).(kdb_num_clauses)   = kd1.(kd_db).(kdb_num_clauses) /\
                  kd_w.(kd_watch).(kw_num_watches) = NW /\
                  InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd_w) /\
                  (kernel_solver_fuel kd_w <= kernel_solver_fuel kd0)%nat /\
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
               kernel_rawR this 1 kd_w **
               PostQ_ip)%I).
          iApply (wp_block_while_fuel tu _ _ _ _ _ I_w (S (Z.to_nat NW))
                    with "[Hgd Hwid Hfs Hfl Htl Hpidx Hm1 Hst Hm Hu Hl Hts Hp He Hpv Hpl Hpt Hpr Hpp Hpe Hptr Hpc Hvals Hvlevel Hvtrail Hvreason Hvphase Hvelim Htrail Hctrl Hheur Hdb Hnw Hwc Hpwh Hpwb Hpwc Hpwn Hlwh Hlwb Hlwc Hlwn Hocc Hext HQ]").
          -- unfold I_w.
             iDestruct 1 as (kd_w wid guard (Hkw & Hkm & Hku & Hkl & Hkts & Hkp & Hke & Hkel & Hkct & Hktr & Hkkp & _ & Hkh & Hko & Hkext & _ & _ & HkeqF & Hkfu & Hwid_b & _ & Hw0 & _))
               "(Hgd & Hwid & Hfs & Hfl & Htl & Hpidx & Hm1 & Hraw & HQ)".
             pose proof (Hw0 eq_refl) as Hwid_neg.
             iStep (wp_cmp_local_const tu _ Bge "wid"%pstring wid_p 1 wid 0 false) with "Hwid";
               [reflexivity | unfold int_bound; lia | exact int_bound_0 |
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
             refine (conj Hkw (conj Hkm (conj Hku (conj Hkl (conj Hkts (conj Hke (conj Hkel
                      (conj Hkct (conj Hktr (conj Hkkp (conj Hkh (conj Hko (conj Hkext
                      (conj HkeqF (conj Hkfu _))))))))))))))); lia.
          -- intros rem_w'. unfold I_w.
             iDestruct 1 as (kd_w wid guard (Hkw & Hkm & Hku & Hkl & Hkts & Hkp & Hke & Hkel & Hkct & Hktr & Hkkp & Ha_fl & Hkh & Hko & Hkext & Hnc_eq & Hnw_eq & HkeqF & Hkfu & Hwid_b & Hgd_b & _ & Hwstep))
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
                   unfold I_w. iExists kd_w, (-1), guard. iFrame. iPureIntro.
                   refine (conj Hkw (conj Hkm (conj Hku (conj Hkl (conj Hkts (conj Hkp (conj Hke
                            (conj Hkel (conj Hkct (conj Hktr (conj Hkkp (conj Ha_fl (conj Hkh
                            (conj Hko (conj Hkext (conj Hnc_eq (conj Hnw_eq (conj HkeqF (conj Hkfu _))))))))))))))))))); lia.
                ** apply bool_decide_eq_false_1 in Hgd_le.
                   pose proof (kinv_core  F_orig kd_w Hkw) as Hcwf_w.
                   pose proof (kinv_db    F_orig kd_w Hkw) as Hdbwf_w.
                   pose proof (kinv_watch F_orig kd_w Hkw) as Hwwf_w.
                   rewrite !Hkm in Hdbwf_w Hwwf_w.
                   set (w_cur  := kd_w.(kd_watch)) in *.
                   set (db_cur := kd_w.(kd_db)) in *.
                   set (c_cur  := kd_w.(kd_core)) in *.
                   set (NC_cur := db_cur.(kdb_num_clauses)) in *.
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
                       iExists kd_w, nwid, (guard - 1). iFrame. iPureIntro.
                       refine (conj Hkw (conj Hkm (conj Hku (conj Hkl (conj Hkts (conj Hkp (conj Hke
                                (conj Hkel (conj Hkct (conj Hktr (conj Hkkp (conj Ha_fl (conj Hkh
                                (conj Hko (conj Hkext (conj Hnc_eq (conj Hnw_eq (conj HkeqF (conj Hkfu _))))))))))))))))))); lia.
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
                               pose proof (kernel_watch_update_preserves_inv F_orig kd_w
                                             (watch_relink_keep_blit w_cur wid false_s cur_h)
                                             Hkw ltac:(rewrite Hkm; exact Hwwf_b2)) as Hkw_b2.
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
                               iFrame. iPureIntro; simpl.
                               refine (conj Hkw_b2 (conj Hkm (conj Hku (conj Hkl (conj Hkts (conj Hkp (conj Hke
                                        (conj Hkel (conj Hkct (conj Hktr (conj Hkkp (conj Ha_fl (conj Hkh
                                        (conj Hko (conj Hkext (conj Hnc_eq (conj Hnw_eq (conj HkeqF (conj Hkfu _))))))))))))))))))); lia.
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
                               assert (Hsw_ok :
                                 KernelInv F_orig kd_sw /\
                                 InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd_sw) /\
                                 z_nth lits_sw off 0 = l0 /\ z_nth lits_sw off1 0 = l1 /\
                                 CdclModel.valid_lit_n N l0 /\ CdclModel.valid_lit_n N l1).
                               { unfold kd_sw, db_sw, lits_sw, l0, l1, do_sw.
                                 destruct (bool_decide (l0_init = flit)) eqn:Hsw_b.
                                 - apply bool_decide_eq_true_1 in Hsw_b.
                                   pose proof (dbwf_ib_pos _ _ _ Hdbwf_w) as Hib_pos_w.
                                   destruct (kernel_swap_clause_lits_preserves_inv F_orig kd_w cid 0 1
                                               db_cur.(l_cl_pos) w_cur Hkw Hcid_rng Hg0
                                               ltac:(unfold len, db_cur in *; lia) ltac:(unfold len, db_cur in *; lia)
                                               (dbwf_len_pos _ _ _ Hdbwf_w) Hib_pos_w
                                               ltac:(rewrite Hkm; exact Hwwf_w)) as [Hinv_s _].
                                   pose proof (swap_equiv_irred F_orig kd_w cid 0 1
                                                 db_cur.(l_cl_pos) w_cur Hkw Hcid_rng Hg0
                                                 ltac:(unfold len, db_cur in *; lia) ltac:(unfold len, db_cur in *; lia)
                                                 (dbwf_len_pos _ _ _ Hdbwf_w) Hib_pos_w
                                                 ltac:(rewrite Hkm; exact Hwwf_w)) as Heq_s.
                                   cbv zeta in Hinv_s, Heq_s; fold db_cur off in Hinv_s, Heq_s.
                                   replace (off + 0) with off in Hinv_s, Heq_s by lia.
                                   fold off1 l0_init l1_init in Hinv_s, Heq_s.
                                   split; [exact Hinv_s | split; [exact (InprocessingModel.equiv_cnf_trans _ _ _ HkeqF Heq_s) |]].
                                   split; [rewrite z_nth_insert_ne; [apply z_nth_insert_eq; lia | unfold off1; lia..] |].
                                   split; [rewrite z_nth_insert_eq; [congruence | rewrite ?length_insert; unfold off1; lia] | refine (conj Hvl1_i Hvflit)].
                                 - unfold c_cur, w_cur, db_cur, l0_init, l1_init;
                                   destruct kd_w as [? ? [? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ?] ? ? ?];
                                   refine (conj Hkw (conj HkeqF (conj eq_refl (conj eq_refl (conj Hvl0_i Hvl1_i))))). }
                               destruct Hsw_ok as (Hinv_sw & HeqF_sw & Hsw_l0 & Hsw_l1 & Hvl0 & Hvl1).
                               match goal with |- _ (wp_block _ ?rho_sw (_ :: ?ss_sw) ?K_sw) => set (ρ_sw0 := rho_sw); set (ss_sw0 := ss_sw); set (K_sw0 := K_sw) end.
                               assert (Hafter_sw0 :
                                 l1_p |-> primR Tint 1$m (Vint l1) ** l0_p |-> primR Tint 1$m (Vint l0) **
                                 off1_p |-> primR Tint 1$m (Vint off1) ** len_p |-> primR Tint 1$m (Vint len) **
                                 off_p |-> primR Tint 1$m (Vint off) ** bv_p |-> primR Tint 1$m (Vint bval) **
                                 gb_p |-> primR Tint 1$m (Vint garb) ** cid_p |-> primR Tint 1$m (Vint cid) **
                                 bl_p |-> primR Tint 1$m (Vint blit) ** nw_p |-> primR Tint 1$m (Vint nwid) **
                                 gd_p |-> primR Tint 1$m (Vint (guard - 1)) ** wid_p |-> primR Tint 1$m (Vint wid) **
                                 fs_p |-> primR Tint 1$m (Vint false_s) ** fl_p |-> primR Tint 1$m (Vint flit) **
                                 tl_p |-> primR Tint 1$m (Vint tlit) ** pidx_p |-> primR Tint 1$m (Vint p_idx) **
                                 m1_p |-> primR Tint 1$m (Vint (-1)) ** this |-> structR kernel_cls 1$m **
                                 coreR this 1 c_cur ** heurR this 1 kd_w.(kd_heur) **
                                 dbR this 1 db_sw ** watchR this 1 w_cur **
                                 occR this 1 kd_w.(kd_occ) ** extR this 1 kd_w.(kd_ext) ** PostQ_ip
                                 |-- wp_block tu ρ_sw0 ss_sw0 K_sw0).
                               { unfold ss_sw0; clear ss_sw0.
                                 iIntros "(Hl1 & Hl0 & Hoff1 & Hlen & Hoff & Hbval & Hgarb & Hcid & Hblit & Hnwid & Hgd & Hwid & Hfs & Hfl & Htl & Hpidx & Hm1 & Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext & HQ)".
                                 pose proof (kinv_db F_orig kd_sw Hinv_sw) as Hdbwf_sw;
                                 change (kd_core kd_sw) with c_cur in Hdbwf_sw;
                                 change (kd_db kd_sw) with db_sw in Hdbwf_sw;
                                 rewrite Hkm in Hdbwf_sw.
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
                                   pose proof (kernel_watch_update_preserves_inv F_orig kd_sw
                                                 (watch_relink_keep_blit w_cur wid false_s cur_h)
                                                 Hinv_sw ltac:(rewrite Hkm; exact Hwwf_b3)) as Hkw_b3.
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
                                              kd_watch := watch_relink_keep_blit w_cur wid false_s cur_h;
                                              kd_occ := kd_w.(kd_occ); kd_ext := kd_w.(kd_ext) |}, nwid, (guard - 1).
                                   iFrame. iPureIntro; simpl.
                                   refine (conj Hkw_b3 (conj Hkm (conj Hku (conj Hkl (conj Hkts (conj Hkp (conj Hke
                                            (conj Hkel (conj Hkct (conj Hktr (conj Hkkp (conj Ha_fl (conj Hkh
                                            (conj Hko (conj Hkext (conj Hnc_eq (conj Hnw_eq (conj HeqF_sw (conj Hkfu _))))))))))))))))))); lia.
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
                                       pose proof (kernel_watch_update_preserves_inv F_orig kd_sw
                                                     (watch_relink w_cur wid false_s l0 cur_h)
                                                     Hinv_sw ltac:(rewrite Hkm; exact Hwwf_b4)) as Hkw_b4.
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
                                       iFrame. iPureIntro; simpl.
                                       refine (conj Hkw_b4 (conj Hkm (conj Hku (conj Hkl (conj Hkts (conj Hkp (conj Hke
                                                (conj Hkel (conj Hkct (conj Hktr (conj Hkkp (conj Ha_fl (conj Hkh
                                                (conj Hko (conj Hkext (conj Hnc_eq (conj Hnw_eq (conj HeqF_sw (conj Hkfu _))))))))))))))))))); lia.
                                     * apply bool_decide_eq_false_1 in Hv0_gt.
                                       destruct (dbwf_active _ _ _ Hdbwf_sw cid Hcid_rng Hg0) as [Hoff_sw [Hlen_sw [Hend_sw Hcl_v_sw]]].
                                       change (z_nth (l_cl_off db_sw) cid 0) with off in Hoff_sw, Hend_sw, Hcl_v_sw.
                                       change (z_nth (l_cl_len db_sw) cid 0) with len in Hlen_sw, Hend_sw, Hcl_v_sw.
                                       set (sp0 := z_nth db_sw.(l_cl_pos) cid 2).
                                       assert (Hlk_sp0 : db_sw.(l_cl_pos) !! Z.to_nat cid = Some sp0)
                                         by (pose proof (dbwf_len_pos _ _ _ Hdbwf_sw); pose proof (dbwf_cnt_bnd _ _ _ Hdbwf_sw); apply lookup_lt_z_nth; unfold db_sw in *; simpl in *; lia).
                                       assert (Hib_sp0 : int_bound sp0)
                                         by (unfold sp0; pose proof (dbwf_len_pos _ _ _ Hdbwf_sw); pose proof (dbwf_cnt_bnd _ _ _ Hdbwf_sw); eapply Forall_z_nth; [exact (dbwf_ib_pos _ _ _ Hdbwf_sw) | unfold db_sw in *; simpl in *; lia]).
                                       unfold dbR, int_arrR.
                                       iDestruct "Hdb" as "(Hnc & Hcc & Hnl & Hlc & Hpoff & Hplen & Hpred & Hpgarb & Hpglue & Hppos & Hprem & Hplits & Hloff & Hllen & Hlred & Hlgarb & Hlglue & Hlpos & Hlrem & Hllits)".
                                       iStep (wp_decl_int_arr tu _ "start_pos"%pstring kernel_cls "cl_pos"%pstring "cid"%pstring false)
                                         with "Hppos Hlpos Hcid Hst"; [discriminate | reflexivity | reflexivity | lia | exact Hlk_sp0 |].
                                       iIntros (sp_p) "Hppos Hlpos Hcid Hst Hsp".
                                       set (sp1 := if sp0 <? 2 then 2 else sp0).
                                       set (sp2 := if len <? sp1 then 2 else sp1).
                                       assert (Hsp1_b : 2 <= sp1 /\ int_bound sp1) by (unfold sp1, int_bound in *; destruct (Z.ltb_spec sp0 2); lia).
                                       assert (Hsp2_b : 2 <= sp2 <= len) by (unfold sp2; destruct (Z.ltb_spec len sp1); lia).
                                       match goal with |- _ (wp_block _ ?rho_sp (_ :: _ :: ?ss_sp) ?K_sp) => set (ρ_sp2 := rho_sp); set (ss_sp2 := ss_sp); set (K_sp2 := K_sp) end.
                                       assert (Hafter_sp2 :
                                         sp_p |-> primR Tint 1$m (Vint sp2) ** v0_p |-> primR Tint 1$m (Vint v0) **
                                         l1_p |-> primR Tint 1$m (Vint l1) ** l0_p |-> primR Tint 1$m (Vint l0) **
                                         off1_p |-> primR Tint 1$m (Vint off1) ** len_p |-> primR Tint 1$m (Vint len) **
                                         off_p |-> primR Tint 1$m (Vint off) ** bv_p |-> primR Tint 1$m (Vint bval) **
                                         gb_p |-> primR Tint 1$m (Vint garb) ** cid_p |-> primR Tint 1$m (Vint cid) **
                                         bl_p |-> primR Tint 1$m (Vint blit) ** nw_p |-> primR Tint 1$m (Vint nwid) **
                                         gd_p |-> primR Tint 1$m (Vint (guard - 1)) ** wid_p |-> primR Tint 1$m (Vint wid) **
                                         fs_p |-> primR Tint 1$m (Vint false_s) ** fl_p |-> primR Tint 1$m (Vint flit) **
                                         tl_p |-> primR Tint 1$m (Vint tlit) ** pidx_p |-> primR Tint 1$m (Vint p_idx) **
                                         m1_p |-> primR Tint 1$m (Vint (-1)) ** this |-> structR kernel_cls 1$m **
                                         coreR this 1 c_cur ** heurR this 1 kd_w.(kd_heur) **
                                         dbR this 1 db_sw ** watchR this 1 w_cur **
                                         occR this 1 kd_w.(kd_occ) ** extR this 1 kd_w.(kd_ext) ** PostQ_ip
                                         |-- wp_block tu ρ_sp2 ss_sp2 K_sp2).
                                       { unfold ss_sp2; clear ss_sp2.
                                         iIntros "(Hsp & Hv0 & Hl1 & Hl0 & Hoff1 & Hlen & Hoff & Hbval & Hgarb & Hcid & Hblit & Hnwid & Hgd & Hwid & Hfs & Hfl & Htl & Hpidx & Hm1 & Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext & HQ)".
                                         iApply (wp_decl_int_neg_const tu); [exact int_bound_1 | exact int_bound_m1 |].
                                         iIntros (fk_p) "Hfk".
                                         iStep (CdclCoreProof.wp_decl_int_var _ "k"%pstring "start_pos"%pstring _ _ sp_p 1 sp2) with "Hsp";
                                           [discriminate | reflexivity |].
                                         iIntros (k_p) "Hsp Hk".
                                         iApply (isp_wp_prop_scan_loop _ "len"%pstring _ _ this k_p fk_p off_p len_p
                                                   N NC_cur off len sp2 len (elim_of_core c_cur) c_cur db_sw
                                                   with "[$Hk $Hfk $Hoff $Hlen $Hst $Hcore $Hdb Hsp Hv0 Hl1 Hl0 Hoff1 Hbval Hgarb Hcid Hblit Hnwid Hgd Hwid Hfs Hfl Htl Hpidx Hm1 Hheur Hwatch Hocc Hext HQ]");
                                           [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity |
                                            discriminate | discriminate | discriminate | discriminate | discriminate |
                                            exact Hcwf_w | exact Hkm | exact Hdbwf_sw | reflexivity |
                                            exact Hoff_sw | exact Hlen_sw | exact Hend_sw | exact Hcl_v_sw |
                                            exact Hsp2_b | lia |].
                                         iIntros (k1_fin fk1 [Hib_k1 Hfk1_c]) "Hk Hfk Hoff Hlen Hst Hcore Hdb".
                                         match goal with |- _ (wp_block _ ?rho_fk (_ :: ?ss_fk) ?K_fk) => set (ρ_fk0 := rho_fk); set (ss_fk0 := ss_fk); set (K_fk0 := K_fk) end.
                                         assert (Hafter_scans : forall (fk k_fin : Z),
                                           int_bound k_fin ->
                                           ((fk = -1 /\ forall j : Z, 2 <= j < len ->
                                               assign_of_core c_cur (z_nth lits_sw (off + j) 0) = -1) \/
                                            (2 <= fk < len)) ->
                                           k_p |-> primR Tint 1$m (Vint k_fin) ** fk_p |-> primR Tint 1$m (Vint fk) **
                                           sp_p |-> primR Tint 1$m (Vint sp2) ** v0_p |-> primR Tint 1$m (Vint v0) **
                                           l1_p |-> primR Tint 1$m (Vint l1) ** l0_p |-> primR Tint 1$m (Vint l0) **
                                           off1_p |-> primR Tint 1$m (Vint off1) ** len_p |-> primR Tint 1$m (Vint len) **
                                           off_p |-> primR Tint 1$m (Vint off) ** bv_p |-> primR Tint 1$m (Vint bval) **
                                           gb_p |-> primR Tint 1$m (Vint garb) ** cid_p |-> primR Tint 1$m (Vint cid) **
                                           bl_p |-> primR Tint 1$m (Vint blit) ** nw_p |-> primR Tint 1$m (Vint nwid) **
                                           gd_p |-> primR Tint 1$m (Vint (guard - 1)) ** wid_p |-> primR Tint 1$m (Vint wid) **
                                           fs_p |-> primR Tint 1$m (Vint false_s) ** fl_p |-> primR Tint 1$m (Vint flit) **
                                           tl_p |-> primR Tint 1$m (Vint tlit) ** pidx_p |-> primR Tint 1$m (Vint p_idx) **
                                           m1_p |-> primR Tint 1$m (Vint (-1)) ** this |-> structR kernel_cls 1$m **
                                           coreR this 1 c_cur ** heurR this 1 kd_w.(kd_heur) **
                                           dbR this 1 db_sw ** watchR this 1 w_cur **
                                           occR this 1 kd_w.(kd_occ) ** extR this 1 kd_w.(kd_ext) ** PostQ_ip
                                           |-- wp_block tu ρ_fk0 ss_fk0 K_fk0).
                                         { unfold ss_fk0; clear ss_fk0.
                                           intros fk k_fin Hib_kf Hfk_cases.
                                           iIntros "(Hk & Hfk & Hsp & Hv0 & Hl1 & Hl0 & Hoff1 & Hlen & Hoff & Hbval & Hgarb & Hcid & Hblit & Hnwid & Hgd & Hwid & Hfs & Hfl & Htl & Hpidx & Hm1 & Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext & HQ)".
                                           assert (Hib_fk : int_bound fk)
                                             by (destruct Hfk_cases as [[-> _] | ?]; unfold int_bound, MAX_KERNEL_VARS in *; lia).
                                           iStep (wp_block_if_seq_r tu _ _ _ _ _ _ (bool_decide (fk >= 2))
                                                     (fk_p |-> primR Tint 1$m (Vint fk))) with "Hfk";
                                             [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_fk | exact int_bound_2 | reflexivity] |].
                                           iSplit; iIntros (Hfk_ge2) "Hfk".
                                           - apply bool_decide_eq_true_1 in Hfk_ge2.
                                             destruct Hfk_cases as [[-> _] | Hfk_rng]; [lia|].
                                             set (fp := off + fk); set (nwlit := z_nth lits_sw fp 0).
                                             pose proof (dbwf_lcnt_bnd _ _ _ Hdbwf_sw) as Hsw_cap.
                                             pose proof (dbwf_len_lits _ _ _ Hdbwf_sw) as Hsw_len.
                                             change (Z.of_nat (length lits_sw) = db_sw.(kdb_lits_cap)) in Hsw_len.
                                             assert (Hlk_fp : lits_sw !! Z.to_nat fp = Some nwlit) by (apply lookup_lt_z_nth; unfold fp; lia).
                                             assert (Hlk_o1 : lits_sw !! Z.to_nat off1 = Some flit) by (rewrite -Hl1_eq -Hsw_l1; apply lookup_lt_z_nth; unfold off1; lia).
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
                                             destruct (kernel_swap_clause_lits_preserves_inv F_orig kd_sw cid 1 fk pos_b5 w_b5
                                                         Hinv_sw Hcid_rng Hg0
                                                         ltac:(unfold len, kd_sw, db_sw, db_cur in *; simpl in *; lia)
                                                         ltac:(unfold len, kd_sw, db_sw, db_cur in *; simpl in *; lia)
                                                         Hlpos_b5 Hibpos_b5 ltac:(rewrite Hkm; exact Hwwf_b5))
                                               as [Hinv_b5 _].
                                             pose proof (swap_equiv_irred F_orig kd_sw cid 1 fk pos_b5 w_b5
                                                           Hinv_sw Hcid_rng Hg0
                                                           ltac:(unfold len, kd_sw, db_sw, db_cur in *; simpl in *; lia)
                                                           ltac:(unfold len, kd_sw, db_sw, db_cur in *; simpl in *; lia)
                                                           Hlpos_b5 Hibpos_b5 ltac:(rewrite Hkm; exact Hwwf_b5)) as Heq_b5.
                                             cbv zeta in Hinv_b5, Heq_b5.
                                             change (kd_core kd_sw) with c_cur in Hinv_b5, Heq_b5;
                                             change (kd_db kd_sw) with db_sw in Hinv_b5, Heq_b5;
                                             change (z_nth (l_cl_off db_sw) cid 0) with off in Hinv_b5, Heq_b5;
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
                                                       this nwl_p 1 1 nwlit new_s emp (this |-> structR kernel_cls 1$m)) with "Hst Hnwl";
                                               [discriminate | reflexivity | reflexivity | exact m_lit_index_in_tu | reflexivity | done | |].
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
                                               iApply Kseq_elim_normal. iApply wp_block_nil. unfold K_fk0.
                                               iApply (Kdel_int_elim k_p k_fin); [done|]. iFrame "Hk".
                                               iApply (Kdel_int_elim fk_p fk); [done|]. iFrame "Hfk".
                                               unfold K_sp2.
                                               iApply (Kdel_int_elim sp_p sp2); [done|]. iFrame "Hsp".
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
                                               unfold I_w; iExists _, nwid, (guard - 1).
                                               iSplitR.
                                               { iPureIntro; simpl.
                                                 refine (conj Hinv_b5 (conj Hkm (conj Hku (conj Hkl (conj Hkts (conj Hkp (conj Hke
                                                          (conj Hkel (conj Hkct (conj Hktr (conj Hkkp (conj Ha_fl (conj Hkh
                                                          (conj Hko (conj Hkext (conj Hnc_eq (conj Hnw_eq
                                                          (conj (InprocessingModel.equiv_cnf_trans _ _ _ HeqF_sw Heq_b5)
                                                                (conj Hkfu _))))))))))))))))))); lia. }
                                               unfold kernel_rawR, dbR, watchR, int_arrR, pos_b5, w_b5, db_sw, watch_relink; simpl; iFrame.
                                           - apply bool_decide_eq_false_1 in Hfk_ge2.
                                             destruct Hfk_cases as [[-> Hall_ge2] | Hbad]; [|lia].
                                             set (cur_h := z_nth w_cur.(l_whead) false_s (-1)).
                                             pose proof (wwf_head_rng _ _ _ Hwwf_w false_s Hfs_b) as Hch_b; fold cur_h in Hch_b.
                                             assert (Hlk_ch : w_cur.(l_whead) !! Z.to_nat false_s = Some cur_h) by (apply lookup_lt_z_nth; lia).
                                             set (w_b6 := watch_relink w_cur wid false_s l0 cur_h).
                                             pose proof (watch_relink_wf N NC_cur w_cur wid false_s l0 cur_h HN_b Hwwf_w ltac:(lia) Hfs_b Hvl0 Hch_b) as Hwwf_b6.
                                             pose proof (kernel_watch_update_preserves_inv F_orig kd_sw w_b6
                                                           Hinv_sw ltac:(rewrite Hkm; exact Hwwf_b6)) as Hkw_b6.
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
                                             iAssert (watchR this 1 w_b6)
                                               with "[Hnw Hwc Hpwh Hpwb Hpwc Hpwn Hlwh Hlwb Hlwc Hlwn]" as "Hwatch_b6";
                                               [unfold watchR, w_b6, watch_relink, int_arrR; simpl; rewrite Hnw_eq; iFrame |].
                                             iStep (wp_block_if_seq_r tu _ _ _ _ _ _ (bool_decide (v0 < 0))
                                                       (v0_p |-> primR Tint 1$m (Vint v0))) with "Hv0";
                                               [intros ?; apply wp_cmp_local_const;
                                                  [reflexivity | destruct Hv0_tri as [-> | [-> | ->]]; unfold int_bound; lia | exact int_bound_0 | reflexivity] |].
                                             iSplit; iIntros (Hv0_lt) "Hv0".
                                             + apply bool_decide_eq_true_1 in Hv0_lt.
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
                                                 pose proof (dbwf_lcnt_bnd _ _ _ Hdbwf_sw) as Hsw_cap.
                                                 pose proof (dbwf_len_lits _ _ _ Hdbwf_sw) as Hsw_len.
                                                 change (Z.of_nat (length lits_sw) = db_sw.(kdb_lits_cap)) in Hsw_len.
                                                 rewrite (z_slice_length lits_sw off len Hoff_sw ltac:(lia) ltac:(lia)) in Hidx_lt.
                                                 unfold z_slice in Hidx; rewrite lookup_take_lt in Hidx; [|exact Hidx_lt]; rewrite lookup_drop in Hidx.
                                                 assert (Hq_znth : z_nth lits_sw (off + Z.of_nat idx) 0 = q)
                                                   by (apply z_nth_lookup; [lia | replace (Z.to_nat (off + Z.of_nat idx)) with (Z.to_nat off + idx)%nat by lia; exact Hidx]).
                                                 rewrite -Hq_znth.
                                                 destruct idx as [|[|idx']];
                                                   [replace (off + Z.of_nat 0) with off by lia; rewrite Hsw_l0; exact Hv0_m1 |
                                                    change (off + Z.of_nat 1) with off1; rewrite Hsw_l1 Hl1_eq; exact Ha_fl |
                                                    exact (Hall_ge2 (Z.of_nat (S (S idx'))) ltac:(lia))]. }
                                               iStep (CdclCoreProof.wp_decl_int_var _ "rem"%pstring "next_wid"%pstring _ _ nw_p 1 nwid) with "Hnwid";
                                                 [discriminate | reflexivity |].
                                               iIntros (rem_p) "Hnwid Hrem".
                                               iEval (unfold watchR) in "Hwatch_b6".
                                               iDestruct "Hwatch_b6" as "(Hnw & Hw_rest)".
                                               iStep (wp_decl_int_field tu _ "g2"%pstring kernel_cls "num_watches"%pstring _ _ this 1 1 w_b6.(kw_num_watches))
                                                 with "Hnw Hst"; [reflexivity|].
                                               iIntros (g2_p) "Hnw Hst Hg2".
                                               iAssert (watchR this 1 w_b6) with "[Hnw Hw_rest]" as "Hwatch_b6"; [unfold watchR; iFrame|].
                                               iApply (isp_wp_prop_rem_relink _ _ _ this rem_p g2_p fs_p N NC_cur false_s nwid w_b6
                                                         with "[$Hrem $Hg2 $Hfs $Hst $Hwatch_b6 Hcid Hch Hk Hfk Hsp Hv0 Hl1 Hl0 Hoff1 Hlen Hoff Hbval Hgarb Hblit Hnwid Hgd Hwid Hfl Htl Hpidx Hm1 Hcore Hheur Hdb Hocc Hext HQ]");
                                                 [reflexivity | reflexivity | reflexivity | reflexivity |
                                                  exact HN_b | exact Hfs_b | exact Hwwf_b6 | simpl; lia |].
                                               iIntros (w_r rem_f g2_f Hwwf_r) "Hrem Hg2 Hfs Hst Hwatch".
                                               pose proof (kernel_watch_update_preserves_inv F_orig kd_sw w_r
                                                             Hinv_sw ltac:(rewrite Hkm; exact Hwwf_r)) as Hinv_fin.
                                               iStep (wp_return_int_var _ "cid"%pstring _ _ cid_p 1 cid) with "Hcid";
                                                 [reflexivity | reflexivity |].
                                               iIntros (rp) "Hcid Hrp".
                                               iApply (Kdel_int_elim g2_p g2_f); [done|]. iFrame "Hg2".
                                               iApply (Kdel_int_elim rem_p rem_f); [done|]. iFrame "Hrem".
                                               iApply Kseq_elim_ret_val.
                                               iApply (Kdel_int_elim ch_p cur_h); [done|]. iFrame "Hch".
                                               iApply Kseq_elim_ret_val. unfold K_fk0.
                                               iApply (Kdel_int_elim k_p k_fin); [done|]. iFrame "Hk".
                                               iApply (Kdel_int_elim fk_p (-1)); [done|]. iFrame "Hfk".
                                               unfold K_sp2.
                                               iApply (Kdel_int_elim sp_p sp2); [done|]. iFrame "Hsp".
                                               iApply Kseq_elim_ret_val.
                                               iApply (Kdel_int_elim v0_p v0); [done|]. iFrame "Hv0".
                                               iApply Kseq_elim_ret_val. unfold K_sw0.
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
                                               iApply Kmeth_val_ret. unfold PostQ_ip.
                                               set (kd_fin := {| kd_core := c_cur; kd_heur := kd_w.(kd_heur); kd_db := db_sw;
                                                                 kd_watch := w_r; kd_occ := kd_w.(kd_occ); kd_ext := kd_w.(kd_ext) |}).
                                               iApply ("HQ" $! rp cid kd_fin with "[%] [Hst Hcore Hheur Hdb Hwatch Hocc Hext] Hrp").
                                               * exact (conj Hkm (conj Hku (conj Hkl (conj Hkts (conj Hke (conj Hkel
                                                         (conj Hkct (conj Hktr (conj Hkkp (conj Hkh (conj Hko (conj Hkext
                                                         (conj HeqF_sw (conj Hkfu (or_intror (conj (proj1 Hcid_rng)
                                                           (conj (proj2 Hcid_rng) (conj Hg0 Hall_cid_false)))))))))))))))))).
                                               * unfold kernel_stateR, kernel_rawR; simpl; iFrame; iPureIntro; exact Hinv_fin.
                                             + apply bool_decide_eq_false_1 in Hv0_lt.
                                               assert (Hv0_0 : assign_of_core c_cur l0 = 0) by (unfold v0 in Hv0_lt; lia).
                                               assert (Hl0_in : In l0 (clause_of_db db_sw cid)).
                                               { unfold clause_of_db;
                                                   change (z_nth (l_cl_off db_sw) cid 0) with off;
                                                   change (z_nth (l_cl_len db_sw) cid 0) with len;
                                                   change (l_db_lits db_sw) with lits_sw.
                                                 apply (lookup_in_z_slice lits_sw off len 0 l0 Hoff_sw ltac:(lia)).
                                                 pose proof (dbwf_lcnt_bnd _ _ _ Hdbwf_sw) as Hsw_cap.
                                                 pose proof (dbwf_len_lits _ _ _ Hdbwf_sw) as Hsw_len.
                                                 change (Z.of_nat (length lits_sw) = db_sw.(kdb_lits_cap)) in Hsw_len.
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
                                                 pose proof (dbwf_lcnt_bnd _ _ _ Hdbwf_sw) as Hsw_cap.
                                                 pose proof (dbwf_len_lits _ _ _ Hdbwf_sw) as Hsw_len.
                                                 change (Z.of_nat (length lits_sw) = db_sw.(kdb_lits_cap)) in Hsw_len.
                                                 rewrite (z_slice_length lits_sw off len Hoff_sw ltac:(lia) ltac:(lia)) in Hidx_lt.
                                                 unfold z_slice in Hidx; rewrite lookup_take_lt in Hidx; [|exact Hidx_lt]; rewrite lookup_drop in Hidx.
                                                 assert (Hq_znth : z_nth lits_sw (off + Z.of_nat idx) 0 = q)
                                                   by (apply z_nth_lookup; [lia | replace (Z.to_nat (off + Z.of_nat idx)) with (Z.to_nat off + idx)%nat by lia; exact Hidx]).
                                                 rewrite -!Hq_znth in Hq_ne *.
                                                 destruct idx as [|[|idx']];
                                                   [replace (off + Z.of_nat 0) with off in Hq_ne by lia; rewrite Hsw_l0 in Hq_ne; congruence |
                                                    change (off + Z.of_nat 1) with off1; rewrite Hsw_l1 Hl1_eq; exact Ha_fl |
                                                    exact (Hall_ge2 (Z.of_nat (S (S idx'))) ltac:(lia))]. }
                                               assert (Hel_l0 : elim_of_core c_cur (SatModel.lit_var l0) = false)
                                                 by (rewrite List.Forall_forall in Hcl_v_sw; exact (proj2 (Hcl_v_sw l0 Hl0_in))).
                                               destruct (kernel_unit_prop_preserves_inv F_orig kd_sw l0 cid w_b6
                                                           Hinv_sw Hku Hcid_rng Hg0 Hl0_in Hv0_0 Hoth_false
                                                           ltac:(rewrite Hkm; exact Hwwf_b6))
                                                 as [Hinv_up Hfu_up].
                                               destruct (unit_prop_preserves_extra F_orig kd_sw l0 cid w_b6
                                                           Hinv_sw Hku Hcid_rng Hg0 Hl0_in Hv0_0 Hoth_false
                                                           ltac:(rewrite Hkm; exact Hwwf_b6))
                                                 as [HeqF_up [_ Hass_up]].
                                               change (kd_core kd_sw) with c_cur in Hinv_up, Hfu_up, HeqF_up, Hass_up;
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
                                                    pose proof (cwf_tsz_bnd _ _ Hcwf_w);
                                                    pose proof (cwf_elim_bnd _ _ Hcwf_w);
                                                    pose proof (cwf_unassigned_room _ _ _ Hcwf_w ltac:(rewrite Hkm; exact Hvl0) Hel_l0 Hv0_0); lia |
                                                    exact (cwf_len_vals _ _ Hcwf_w) | exact (cwf_len_vlevel _ _ Hcwf_w) |
                                                    exact (cwf_len_vtrail _ _ Hcwf_w) | exact (cwf_len_vreason _ _ Hcwf_w) |
                                                    exact (cwf_len_vphase _ _ Hcwf_w) | exact (cwf_len_trail _ _ Hcwf_w) |
                                                    rewrite Hkm; exact Hvl0 | unfold int_bound, MAX_ARENA_CAP in *; lia |].
                                                 iIntros (rp) "Hst Hc_up Hpa1 Hpa2 Hrp".
                                                 iApply ("HQm" with "Hpa1 Hpa2 [$Hst $Hc_up] Hrp").
                                               * iIntros "[Hst Hc_up] Hl0 Hcid".
                                                 iStep (wp_stmt_set_local_var tu _ "wid"%pstring "next_wid"%pstring [] _ wid_p nw_p 1 wid nwid)
                                                   with "Hwid Hnwid"; [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
                                                 iIntros "Hwid Hnwid". iApply wp_block_nil. iApply Kseq_elim_normal. iApply wp_block_nil.
                                                 iApply (Kdel_int_elim ch_p cur_h); [done|]. iFrame "Hch".
                                                 iApply Kseq_elim_normal. iApply wp_block_nil. unfold K_fk0.
                                                 iApply (Kdel_int_elim k_p k_fin); [done|]. iFrame "Hk".
                                                 iApply (Kdel_int_elim fk_p (-1)); [done|]. iFrame "Hfk".
                                                 unfold K_sp2.
                                                 iApply (Kdel_int_elim sp_p sp2); [done|]. iFrame "Hsp".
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
                                                 unfold I_w, kernel_rawR; simpl.
                                                 iExists {| kd_core := core_assign_lit c_cur l0 cid; kd_heur := kd_w.(kd_heur);
                                                            kd_db := db_sw; kd_watch := w_b6;
                                                            kd_occ := kd_w.(kd_occ); kd_ext := kd_w.(kd_ext) |}, nwid, (guard - 1).
                                                 iEval (rewrite <- Hnw_eq) in "Hwatch_b6".
                                                 iFrame "Hgd Hwid Hfs Hfl Htl Hpidx Hm1 Hst Hc_up Hheur Hdb Hwatch_b6 Hocc Hext HQ".
                                                 iPureIntro; simpl.
                                                 refine (conj Hinv_up (conj Hkm (conj Hku (conj Hkl (conj ltac:(lia) (conj Hkp (conj Hke
                                                          (conj Hkel
                                                          (conj Hkct (conj _ (conj _ (conj (eq_trans Ha_fl_up Ha_fl) (conj Hkh (conj Hko (conj Hkext
                                                          (conj Hnc_eq (conj Hnw_eq
                                                          (conj (InprocessingModel.equiv_cnf_trans _ _ _ HeqF_sw HeqF_up)
                                                          (conj (Nat.lt_le_incl _ _ (Nat.lt_le_trans _ _ _ Hfu_up Hkfu)) _)))))))))))))))))));
                                                   [| |lia].
                                                 -- intros idx Hidx.
                                                    rewrite (isp_unit_prop_trail_prefix _ c_cur l0 cid idx Hcwf_w ltac:(rewrite Hkm; exact Hvl0) Hel_l0 Hv0_0 ltac:(lia)).
                                                    exact (Hktr idx Hidx).
                                                 -- intros q Hvq Hq_nz.
                                                    destruct (Hkkp q Hvq Hq_nz) as [Ha_q Hvl_q].
                                                    assert (Hc_nz : assign_of_core c_cur q <> 0) by congruence.
                                                    split;
                                                      [rewrite (Hass_up q ltac:(rewrite Hkm; exact Hvq) Hc_nz); exact Ha_q |
                                                       rewrite (isp_unit_prop_vlevel_keep _ c_cur l0 cid q Hcwf_w ltac:(rewrite Hkm; exact Hvl0) Hv0_0 ltac:(rewrite Hkm; exact Hvq) Hc_nz); exact Hvl_q]. }
                                         iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (fk1 < 0))
                                                   (fk_p |-> primR Tint 1$m (Vint fk1))) with "Hfk";
                                           [intros ?; apply wp_cmp_local_const;
                                              [reflexivity | destruct Hfk1_c as [[-> _] | ?]; unfold int_bound, MAX_KERNEL_VARS in *; lia | exact int_bound_0 | reflexivity] |].
                                         iSplit; iIntros (Hfk1_lt) "Hfk".
                                         * apply bool_decide_eq_true_1 in Hfk1_lt.
                                           destruct Hfk1_c as [[-> Hall1] | [? _]]; [|lia].
                                           iStep (wp_stmt_set_local_const tu _ "k"%pstring _ _ k_p k1_fin 2) with "Hk";
                                             [exact cadical_tu_cpp17 | reflexivity | exact int_bound_2 |].
                                           iIntros "Hk".
                                           iApply (isp_wp_prop_scan_loop _ "start_pos"%pstring _ _ this k_p fk_p off_p sp_p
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
                                           destruct Hfk2_c as [[-> Hall2] | [? _]]; [left; split; [reflexivity|] | right; lia].
                                           intros j Hj; destruct (Z_lt_ge_dec j sp2); [exact (Hall2 j ltac:(lia)) | exact (Hall1 j ltac:(lia))].
                                         * apply bool_decide_eq_false_1 in Hfk1_lt.
                                           destruct Hfk1_c as [[-> _] | [? _]]; [lia|].
                                           iApply (Hafter_scans fk1 k1_fin Hib_k1 (or_intror ltac:(lia))). iFrame. }
                                       (* Step the two `start_pos` clamp `if`s into `Hafter_sp2` *)
                                       match goal with |- _ (wp_block _ ?rho (_ :: ?ss) ?K) =>
                                         set (ρ_sp1 := rho); set (ss_sp1 := ss); set (K_sp1 := K)
                                       end.
                                       assert (Hafter_sp1 :
                                         sp_p |-> primR Tint 1$m (Vint sp1) ** v0_p |-> primR Tint 1$m (Vint v0) **
                                         l1_p |-> primR Tint 1$m (Vint l1) ** l0_p |-> primR Tint 1$m (Vint l0) **
                                         off1_p |-> primR Tint 1$m (Vint off1) ** len_p |-> primR Tint 1$m (Vint len) **
                                         off_p |-> primR Tint 1$m (Vint off) ** bv_p |-> primR Tint 1$m (Vint bval) **
                                         gb_p |-> primR Tint 1$m (Vint garb) ** cid_p |-> primR Tint 1$m (Vint cid) **
                                         bl_p |-> primR Tint 1$m (Vint blit) ** nw_p |-> primR Tint 1$m (Vint nwid) **
                                         gd_p |-> primR Tint 1$m (Vint (guard - 1)) ** wid_p |-> primR Tint 1$m (Vint wid) **
                                         fs_p |-> primR Tint 1$m (Vint false_s) ** fl_p |-> primR Tint 1$m (Vint flit) **
                                         tl_p |-> primR Tint 1$m (Vint tlit) ** pidx_p |-> primR Tint 1$m (Vint p_idx) **
                                         m1_p |-> primR Tint 1$m (Vint (-1)) ** this |-> structR kernel_cls 1$m **
                                         coreR this 1 c_cur ** heurR this 1 kd_w.(kd_heur) **
                                         dbR this 1 db_sw ** watchR this 1 w_cur **
                                         occR this 1 kd_w.(kd_occ) ** extR this 1 kd_w.(kd_ext) ** PostQ_ip
                                         |-- wp_block tu ρ_sp1 ss_sp1 K_sp1).
                                       { unfold ss_sp1; clear ss_sp1.
                                         iIntros "(Hsp & Hv0 & Hl1 & Hl0 & Hoff1 & Hlen & Hoff & Hbval & Hgarb & Hcid & Hblit & Hnwid & Hgd & Hwid & Hfs & Hfl & Htl & Hpidx & Hm1 & Hst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext & HQ)".
                                         iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (sp1 > len))
                                                   (sp_p |-> primR Tint 1$m (Vint sp1) ** len_p |-> primR Tint 1$m (Vint len)))
                                           with "Hsp Hlen";
                                           [intros ?; apply wp_cmp_locals; [reflexivity | reflexivity | exact (proj2 Hsp1_b) | unfold int_bound, MAX_KERNEL_VARS in *; lia | reflexivity] |].
                                         iSplit; iIntros (Hgt_sl) "[Hsp Hlen]".
                                         - apply bool_decide_eq_true_1 in Hgt_sl.
                                           iStep (wp_stmt_set_local_const tu _ "start_pos"%pstring [] _ sp_p sp1 2) with "Hsp";
                                             [exact cadical_tu_cpp17 | reflexivity | exact int_bound_2 |].
                                           iIntros "Hsp". iApply wp_block_nil. iApply Kseq_elim_normal.
                                           unfold sp2 in Hafter_sp2; replace (len <? sp1) with true in Hafter_sp2 by (symmetry; apply Z.ltb_lt; lia).
                                           iApply Hafter_sp2; iFrame.
                                         - apply bool_decide_eq_false_1 in Hgt_sl.
                                           unfold sp2 in Hafter_sp2; replace (len <? sp1) with false in Hafter_sp2 by (symmetry; apply Z.ltb_ge; lia).
                                           iApply Hafter_sp2; iFrame. }
                                       iStep (wp_block_if_then_r tu _ _ _ _ _ (bool_decide (sp0 < 2))
                                                 (sp_p |-> primR Tint 1$m (Vint sp0))) with "Hsp";
                                         [intros ?; apply wp_cmp_local_const; [reflexivity | exact Hib_sp0 | exact int_bound_2 | reflexivity] |].
                                       iSplit; iIntros (Hlt_s2) "Hsp".
                                       -- apply bool_decide_eq_true_1 in Hlt_s2.
                                          iStep (wp_stmt_set_local_const tu _ "start_pos"%pstring [] _ sp_p sp0 2) with "Hsp";
                                            [exact cadical_tu_cpp17 | reflexivity | exact int_bound_2 |].
                                          iIntros "Hsp". iApply wp_block_nil. iApply Kseq_elim_normal.
                                          unfold sp1 in Hafter_sp1; replace (sp0 <? 2) with true in Hafter_sp1 by (symmetry; apply Z.ltb_lt; lia).
                                          iApply Hafter_sp1. unfold dbR, watchR, int_arrR; iFrame.
                                       -- apply bool_decide_eq_false_1 in Hlt_s2.
                                          unfold sp1 in Hafter_sp1; replace (sp0 <? 2) with false in Hafter_sp1 by (symmetry; apply Z.ltb_ge; lia).
                                          iApply Hafter_sp1. unfold dbR, watchR, int_arrR; iFrame. }
                               iStep (wp_block_if_then_r tu _ _ _ _ _ do_sw
                                         (l0_p |-> primR Tint 1$m (Vint l0_init) ** fl_p |-> primR Tint 1$m (Vint flit)))
                                 with "Hl0 Hfl";
                                 [intros ?; apply wp_cmp_locals; [reflexivity | reflexivity |
                                    unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia |
                                    unfold CdclModel.valid_lit_n, int_bound, MAX_KERNEL_VARS in *; lia | reflexivity] |].
                               iSplit; iIntros (Hsw_c) "[Hl0 Hfl]".
                               { unfold db_sw, l0, l1 in Hafter_sw0; rewrite Hsw_c in Hafter_sw0.
                                   assert (Hlk_o1_2 : (<[Z.to_nat off := l1_init]> db_cur.(l_db_lits)) !! Z.to_nat off1 = Some l1_init)
                                     by (rewrite list_lookup_insert_ne; [exact Hlk_l1i | unfold off1; lia]).
                                   iStep (wp_stmt_set_arr_vars tu _ kernel_cls "db_lits"%pstring "off"%pstring "l1"%pstring)
                                     with "Hplits Hllits Hst Hoff Hl1";
                                     [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | lia | exact Hlk_l0i |].
                                   iIntros "Hplits Hllits Hst Hoff Hl1".
                                   iStep (wp_stmt_set_arr_vars tu _ kernel_cls "db_lits"%pstring "off1"%pstring "l0"%pstring)
                                     with "Hplits Hllits Hst Hoff1 Hl0";
                                     [exact cadical_tu_cpp17 | reflexivity | reflexivity | reflexivity | unfold off1; lia | exact Hlk_o1_2 |].
                                   iIntros "Hplits Hllits Hst Hoff1 Hl0".
                                   iStep (wp_stmt_set_local_var tu _ "l0"%pstring "l1"%pstring _ _ l0_p l1_p 1 l0_init l1_init)
                                     with "Hl0 Hl1"; [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
                                   iIntros "Hl0 Hl1".
                                   iStep (wp_stmt_set_local_var tu _ "l1"%pstring "false_lit"%pstring [] _ l1_p fl_p 1 l1_init flit)
                                     with "Hl1 Hfl"; [exact cadical_tu_cpp17 | reflexivity | reflexivity |].
                                   iIntros "Hl1 Hfl". iApply wp_block_nil. iApply Kseq_elim_normal.
                                   iApply Hafter_sw0. unfold dbR, watchR, int_arrR, lits_sw; simpl; rewrite Hsw_c; iFrame. }
                               { unfold db_sw, l0, l1 in Hafter_sw0; rewrite Hsw_c in Hafter_sw0.
                                 iApply Hafter_sw0. unfold dbR, watchR, int_arrR, lits_sw; simpl; rewrite Hsw_c; iFrame. }
             ++ apply bool_decide_eq_false_1 in Hwid_ge.
                iExists false. iSplitR; [done|].
                iApply wp_block_nil.
                iApply (Kdel_int_elim gd_p guard); [done|]. iFrame "Hgd".
                iApply (Kdel_int_elim wid_p wid); [done|]. iFrame "Hwid".
                iApply (Kdel_int_elim fs_p false_s); [done|]. iFrame "Hfs".
                iApply (Kdel_int_elim fl_p flit); [done|]. iFrame "Hfl".
                iApply (Kdel_int_elim tl_p tlit); [done|]. iFrame "Htl".
                iApply (Kdel_int_elim pidx_p p_idx); [done|]. iFrame "Hpidx".
                iApply Kloop_elim_normal. iNext.
                unfold I_out; iExists kd_w; iFrame; iPureIntro.
                refine (conj Hkw (conj Hkm (conj Hku (conj Hkl (conj Hkts (conj Hke (conj Hkel
                         (conj Hkct (conj Hktr (conj Hkkp (conj Hkh (conj Hko (conj Hkext
                         (conj HkeqF (conj Hkfu _))))))))))))))); lia.
          -- unfold I_w, kernel_rawR, coreR, watchR, int_arrR; simpl.
             iExists {| kd_core := {| kc_max_var := kd1.(kd_core).(kc_max_var); kc_unsat := kd1.(kd_core).(kc_unsat);
                                      kc_level := kd1.(kd_core).(kc_level); kc_trail_sz := kd1.(kd_core).(kc_trail_sz);
                                      kc_propagated := p_idx + 1; kc_eliminated_vars := kd1.(kd_core).(kc_eliminated_vars);
                                      p_vals := kd1.(kd_core).(p_vals); l_vals := kd1.(kd_core).(l_vals);
                                      p_vlevel := kd1.(kd_core).(p_vlevel); l_vlevel := kd1.(kd_core).(l_vlevel);
                                      p_vtrail := kd1.(kd_core).(p_vtrail); l_vtrail := kd1.(kd_core).(l_vtrail);
                                      p_vreason := kd1.(kd_core).(p_vreason); l_vreason := kd1.(kd_core).(l_vreason);
                                      p_vphase := kd1.(kd_core).(p_vphase); l_vphase := kd1.(kd_core).(l_vphase);
                                      p_velim := kd1.(kd_core).(p_velim); l_velim := kd1.(kd_core).(l_velim);
                                      p_trail := kd1.(kd_core).(p_trail); l_trail := kd1.(kd_core).(l_trail);
                                      p_control := kd1.(kd_core).(p_control); l_control := kd1.(kd_core).(l_control) |};
                        kd_heur := kd1.(kd_heur); kd_db := kd1.(kd_db);
                        kd_watch := watch_set_head kd1.(kd_watch) false_s (-1);
                        kd_occ := kd1.(kd_occ); kd_ext := kd1.(kd_ext) |}, wid0, NW.
             iFrame. iPureIntro; simpl.
             pose proof (kernel_watch_update_preserves_inv F_orig _
                           (watch_set_head kd1.(kd_watch) false_s (-1))
                           Hinv_inc ltac:(simpl; rewrite Hmv1; exact Hwwf_clr)) as Hinv_w0.
             pose proof HeqF1 as HeqF_inc; rewrite -HF_inc in HeqF_inc.
             pose proof Hfu1 as Hfu_w0; rewrite -Hfu_inc in Hfu_w0.
             refine (conj Hinv_w0 (conj Hmv1 (conj Hnu1 (conj Hlv1 (conj Htsz1 (conj eq_refl (conj Helim1
                      (conj Hel_eq1 (conj Hct1 (conj Htrp1 (conj Hkeep1 (conj Ha_flit1 (conj Hh1 (conj Ho1
                      (conj He1 (conj eq_refl (conj eq_refl
                      (conj HeqF_inc
                      (conj Hfu_w0 _)))))))))))))))))));
               split; [lia | split; [lia | split; [intros ?; lia | left; lia]]].
      + apply bool_decide_eq_false_1 in Hlt_pt.
        assert (Heq_pt1 : kd1.(kd_core).(kc_propagated) = kd1.(kd_core).(kc_trail_sz)) by (unfold p_idx, tsz1 in *; lia).
        iExists false. iSplitR; [done|].
        iApply wp_block_return_neg_const_r; [reflexivity | exact int_bound_1 | exact int_bound_m1 |].
        iIntros (rp) "Hrp".
        iApply (Kdel_int_elim m1_p (-1)); [done|]. iFrame "Hm1".
        iApply Kmeth_val_ret. unfold PostQ_ip.
        iApply ("HQ" $! rp (-1) kd1
                  with "[%] [Hst Hm Hu Hl Hts Hp He Hpv Hpl Hpt Hpr Hpp Hpe Hptr Hpc Hvals Hvlevel Hvtrail Hvreason Hvphase Hvelim Htrail Hctrl Hheur Hdb Hwatch Hocc Hext] Hrp").
        * exact (conj Hmv1 (conj Hnu1 (conj Hlv1 (conj Htsz1 (conj Helim1 (conj Hel_eq1
                  (conj Hct1 (conj Htrp1 (conj Hkeep1 (conj Hh1 (conj Ho1 (conj He1
                  (conj HeqF1 (conj Hfu1 (or_introl (conj eq_refl Heq_pt1)))))))))))))))).
        * unfold kernel_stateR, kernel_rawR, coreR, int_arrR; iFrame; iPureIntro; exact Hinv1.
    - unfold I_out; iExists kd0; iFrame. iPureIntro.
      refine (conj Hinv0 (conj eq_refl (conj Hnu0 (conj eq_refl (conj (Z.le_refl _) (conj eq_refl
               (conj (fun _ => eq_refl) (conj eq_refl (conj (fun _ _ => eq_refl)
               (conj (fun _ _ _ => conj eq_refl eq_refl) (conj eq_refl (conj eq_refl (conj eq_refl
               (conj (InprocessingModel.equiv_cnf_refl _) (conj (Nat.le_refl _) _))))))))))))))); lia.
  Qed.

  Lemma isp_active_propagate_preserves_inv
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt0 : IncData) (kd' : KernelData) :
    IncActiveInv F_Added C_pending CB_pending idt0 ->
    idt0.(id_ctrl).(ic_perm_unsat) = false ->
    idt0.(id_kd).(kd_core).(kc_unsat) = false ->
    let kd0 := idt0.(id_kd) in
    let N   := kd0.(kd_core).(kc_max_var) in
    KernelInv (F_kernel_active idt0) kd' ->
    kd'.(kd_core).(kc_max_var)         = N ->
    kd'.(kd_core).(kc_unsat)           = false ->
    kd'.(kd_core).(kc_level)           = kd0.(kd_core).(kc_level) ->
    kd'.(kd_core).(kc_eliminated_vars) = kd0.(kd_core).(kc_eliminated_vars) ->
    (forall v : Z, elim_of_core kd'.(kd_core) v = elim_of_core kd0.(kd_core) v) ->
    kd'.(kd_core).(l_control)          = kd0.(kd_core).(l_control) ->
    (forall idx : Z, 0 <= idx < kd0.(kd_core).(kc_trail_sz) ->
       z_nth kd'.(kd_core).(l_trail) idx 0 = z_nth kd0.(kd_core).(l_trail) idx 0) ->
    (forall q : Z, CdclModel.valid_lit_n N q ->
       assign_of_core kd0.(kd_core) q <> 0 ->
       assign_of_core kd'.(kd_core) q = assign_of_core kd0.(kd_core) q /\
       vlevel_of_core kd'.(kd_core) (SatModel.lit_var q) =
         vlevel_of_core kd0.(kd_core) (SatModel.lit_var q)) ->
    kd'.(kd_ext) = kd0.(kd_ext) ->
    InprocessingModel.equiv_cnf (F_irred_of kd0) (F_irred_of kd') ->
    let idt' := {| id_ctrl := idt0.(id_ctrl); id_orig := idt0.(id_orig);
                   id_prot := idt0.(id_prot); id_query := idt0.(id_query);
                   id_scratch := idt0.(id_scratch); id_kd := kd' |} in
    IncActiveInv F_Added C_pending CB_pending idt'.
  Proof.
    intros Hact0 Hpu0 Hnu0 kd0 N Hkinv' Hmv' Hnu' Hlvl' Helim' Hel' Hct' Htr' Hkeep' Hext' HeqF idt'.
    pose proof (kinv_core _ _ (iai_kernel _ _ _ _ Hact0)) as Hcwf0; fold kd0 in Hcwf0.
    pose proof (iai_query _ _ _ _ Hact0) as Hqry0; fold kd0 N in Hqry0.
    pose proof (iai_al_bnd _ _ _ _ Hact0) as Hal_b; fold kd0 in Hal_b.
    constructor; simpl.
    - exact Hkinv'.
    - intros Hbad; rewrite Hpu0 in Hbad; discriminate.
    - exact (iai_synced _ _ _ _ Hact0).
    - rewrite Hlvl'; exact Hal_b.
    - rewrite Hmv'; exact (iai_ctrl _ _ _ _ Hact0).
    - rewrite Hmv'; exact (iai_orig _ _ _ _ Hact0).
    - rewrite Hmv'; exact (iai_prot _ _ _ _ Hact0).
    - rewrite Hmv'; exact Hqry0.
    - rewrite Hmv'; exact (iai_scratch _ _ _ _ Hact0).
    - exact (iai_added_sem _ _ _ _ Hact0).
    - exact (iai_abuf_sem _ _ _ _ Hact0).
    - exact (iai_cbld_sem _ _ _ _ Hact0).
    - cbv zeta; simpl; rewrite Hmv' Hnu'.
      destruct (iai_prot_cover _ _ _ _ Hact0) as [Hp1 [Hp2 [Hp3 [Hp4 Hp5]]]].
      refine (conj Hp1 (conj _ (conj Hp3 (conj Hp4 Hp5)))).
      intros _ _ v Hv Hpv; rewrite (Hel' v); exact (Hp2 Hpu0 Hnu0 v Hv Hpv).
    - intros d Hd.
      destruct (cwf_control_levels _ _ Hcwf0 d ltac:(lia)) as [Hcd_b _].
      unfold control_of_core in Hcd_b |- *; rewrite Hct' (Htr' _ Hcd_b).
      exact (iai_assump_levels _ _ _ _ Hact0 d Hd).
    - cbv zeta; simpl; rewrite Hlvl'; intros Hgt.
      destruct (iai_above_assump _ _ _ _ Hact0 Hgt) as [HA0 HC0].
      split.
      + intros a Ha.
        destruct (HA0 a Ha) as [Haa0 Havl0].
        pose proof (iqwf_assumps _ _ _ Hqry0) as Hfa; rewrite List.Forall_forall in Hfa.
        destruct (Hkeep' a (proj1 (Hfa a Ha)) ltac:(rewrite Haa0; discriminate)) as [Haa' Havl'].
        rewrite Haa' Havl'; exact (conj Haa0 Havl0).
      + intros Hhc.
        destruct (HC0 Hhc) as [cl [Hcl_in [Hcla0 Hclvl0]]].
        destruct (iqwf_constrain _ _ _ Hqry0 Hhc) as [[_ Hcsz0] | [_ [_ Hfc]]].
        { exfalso; rewrite Hcsz0 /= in Hcl_in; exact Hcl_in. }
        rewrite List.Forall_forall in Hfc.
        destruct (Hkeep' cl (proj1 (Hfc cl Hcl_in)) ltac:(rewrite Hcla0; discriminate)) as [Hcla' Hclvl'].
        exists cl; rewrite Hcla' Hclvl'; exact (conj Hcl_in (conj Hcla0 Hclvl0)).
    - cbv zeta; simpl; rewrite Hmv' Hnu' Hext'.
      intros _ _ Hpos.
      destruct (iai_uspi_protected _ _ _ _ Hact0 Hpu0 Hnu0 Hpos) as [Huspi0 Haw0].
      exact (conj (AdvancedInprocModel.uspi_equiv_cnf _ _ _ _ _ Huspi0 HeqF) Haw0).
    - rewrite Hnu' Hext'; intros _ _ Hirr.
      destruct (iai_restore_sem _ _ _ _ Hact0 Hpu0 Hnu0 Hirr) as [Hent0 Hext0].
      split; [intros V HV; exact (proj1 (HeqF V) (Hent0 V HV)) | exact Hext0].
  Qed.

  (** `int c_nm = this->k->propagate();` directly over `inc_activeR`: *)
  Lemma isp_wp_decl_k_propagate_active (ρ : region)
      (c_nm : ident) (ss : list Stmt) (K : Kpred)
      (this : ptr)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt0 : IncData) :
    _this ρ = this ->
    idt0.(id_ctrl).(ic_perm_unsat) = false ->
    idt0.(id_kd).(kd_core).(kc_unsat) = false ->
    denoteModule inc_tu **
    inc_activeR this 1 F_Added C_pending CB_pending idt0 **
    (Forall (c_p : ptr) (ret : Z) (idt' : IncData),
       [| idt'.(id_ctrl)    = idt0.(id_ctrl) /\
          idt'.(id_orig)    = idt0.(id_orig) /\
          idt'.(id_prot)    = idt0.(id_prot) /\
          idt'.(id_query)   = idt0.(id_query) /\
          idt'.(id_scratch) = idt0.(id_scratch) /\
          idt'.(id_kd).(kd_core).(kc_max_var)         = idt0.(id_kd).(kd_core).(kc_max_var) /\
          idt'.(id_kd).(kd_core).(kc_unsat)           = false /\
          idt'.(id_kd).(kd_core).(kc_level)           = idt0.(id_kd).(kd_core).(kc_level) /\
          idt'.(id_kd).(kd_core).(kc_eliminated_vars) = idt0.(id_kd).(kd_core).(kc_eliminated_vars) /\
          (forall v : Z, elim_of_core idt'.(id_kd).(kd_core) v = elim_of_core idt0.(id_kd).(kd_core) v) /\
          idt'.(id_kd).(kd_heur) = idt0.(id_kd).(kd_heur) /\
          idt'.(id_kd).(kd_ext)  = idt0.(id_kd).(kd_ext) /\
          (kernel_solver_fuel idt'.(id_kd) <= kernel_solver_fuel idt0.(id_kd))%nat /\
          ((ret = -1 /\ idt'.(id_kd).(kd_core).(kc_propagated) = idt'.(id_kd).(kd_core).(kc_trail_sz)) \/
           (0 <= ret /\ ret < idt'.(id_kd).(kd_db).(kdb_num_clauses) /\
            z_nth idt'.(id_kd).(kd_db).(l_cl_garb) ret 1 = 0 /\
            List.Forall (fun l => assign_of_core idt'.(id_kd).(kd_core) l = -1)
                        (clause_of_db idt'.(id_kd).(kd_db) ret))) |] -*
       inc_activeR this 1 F_Added C_pending CB_pending idt' -*
       c_p |-> primR Tint 1$m (Vint ret) -*
       wp_block inc_tu (Rbind c_nm c_p ρ) ss (Kdel_int c_p K))
    |-- wp_block inc_tu ρ
          (Sdecl [Dvar c_nm Tint
            (Some (Emember_call true
              (inl (fn_propagate, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [])))
              k_expr []))] :: ss) K.
  Proof.
    intros Hth Hpu0 Hnu0.
    apply (wp_block_decl_int inc_tu ρ c_nm _ ss K _); [reflexivity|].
    intros c_p Kop.
    iIntros "[(#Hmod & [(Hst & (Hk & Hctrl_r) & Horig & Hprot & Hqry & Hscr & [Hkst Hkrest]) %Hact0] & Hnext) HKop]".
    pose proof (iai_kernel _ _ _ _ Hact0) as Hkinv0.
    set (kp := idt0.(id_ctrl).(ic_kp)).
    iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall. rewrite cadical_inc_tu_cpp17. iIntros "_". simpl.
    iApply (wp_k_read_arrow inc_tu (Rbind c_nm c_p ρ) this kp 1 1 1
              with "[$Hk $Hst $Hkst Hctrl_r Horig Hprot Hqry Hscr Hkrest Hnext HKop]"); [exact Hth|].
    iIntros "Hk Hst Hkst". simpl. iNext.
    iApply (denoteModule_wp_mfptr inc_tu fn_propagate m_propagate kernel_cls Tint [] [kp]
              with "[$Hmod Hk Hst Hkst Hctrl_r Horig Hprot Hqry Hscr Hkrest Hnext HKop]");
      [exact m_propagate_in_inc_tu | reflexivity | eexists; reflexivity |].
    iApply wp_method_lift_inc.
    iApply (isp_wp_m_propagate kp (F_kernel_active idt0) idt0.(id_kd) _ Hnu0
              with "[Hkst Hkrest Hk Hst Hctrl_r Horig Hprot Hqry Hscr Hnext HKop]").
    iSplitL "Hkst Hkrest".
    - unfold kernel_stateR, kernel_rawR; iFrame; iPureIntro; exact Hkinv0.
    - iIntros (rp ret kd' Hp) "[Hraw' %Hkinv'] Hrp".
      destruct Hp as (Hmv & Hnu & Hlv & _ & Helim & Hel & Hct & Htr & Hkeep & Hh & _ & He & HeqF & Hfu & Hres).
      pose proof (isp_active_propagate_preserves_inv F_Added C_pending CB_pending idt0 kd'
                    Hact0 Hpu0 Hnu0 Hkinv' Hmv Hnu Hlv Helim Hel Hct Htr Hkeep He HeqF) as Hact'.
      set (idt' := {| id_ctrl := idt0.(id_ctrl); id_orig := idt0.(id_orig);
                      id_prot := idt0.(id_prot); id_query := idt0.(id_query);
                      id_scratch := idt0.(id_scratch); id_kd := kd' |}).
      iApply interp_intro_id. rewrite operand_receive.unlock.
      iExists (Vint ret).
      iDestruct (rk_primR_fuzzy (RKInt ret) rp with "Hrp") as "Hrp". simpl.
      iSplitL "Hrp"; [iExact "Hrp"|].
      iApply ("HKop" $! ret _ with "[%] [Hk Hst Hctrl_r Horig Hprot Hqry Hscr Hraw' Hnext]");
        [exact (ft_nop_seq inc_tu _ _ (ft_nop_id inc_tu) (ft_nop_id inc_tu)) |].
      iIntros "Hc".
      iApply ("Hnext" $! c_p ret idt'
                with "[%] [Hk Hst Hctrl_r Horig Hprot Hqry Hscr Hraw'] Hc").
      + exact (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                (conj Hmv (conj Hnu (conj Hlv (conj Helim (conj Hel
                (conj Hh (conj He (conj Hfu Hres))))))))))))).
      + unfold inc_activeR, inc_rawR, incCtrlR; simpl; iFrame; iPureIntro; exact Hact'.
  Qed.

End IncrementalPropagateActive.


(* ========================================================================== *)
(** ** 4b. `IncrementalKernel::solve()` (`m_inc_solve`) — Finite-Fuel Proof   *)
(* ========================================================================== *)

Section IncrementalSolveMethod.
  Context `{Σ : cpp_logic} {σ : genv}.

  #[local] Abbreviation _field := (@o_field σ).

  (* ------------------------------------------------------------------------ *)
  (** *** 4b.1 Pure Query/Model/Conflict Helpers for `solve()`                *)
  (* ------------------------------------------------------------------------ *)

  Definition idt_with_query (idt : IncData) (iq' : IncQueryData) : IncData :=
    {| id_ctrl    := idt.(id_ctrl);
       id_orig    := idt.(id_orig);
       id_prot    := idt.(id_prot);
       id_query   := iq';
       id_scratch := idt.(id_scratch);
       id_kd      := idt.(id_kd) |}.

  Lemma idle_clear_con_preserves_inv
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (fc : bool) :
    IncIdleInv F_Added C_pending CB_pending idt ->
    let idt' := idt_with_query idt (query_clear_constraint idt.(id_query) fc) in
    let N := idt.(id_kd).(kd_core).(kc_max_var) in
    IncIdleInv F_Added C_pending CB_pending idt' /\
    assump_list_of idt'.(id_query) = assump_list_of idt.(id_query) /\
    opt_constraint_of idt'.(id_query) = None /\
    idt'.(id_query).(iq_failed_con) = fc /\
    (forall l : Z, failed_fn_of N idt'.(id_query) l = failed_fn_of N idt.(id_query) l) /\
    (forall v : Z, frozen_fn_of N idt'.(id_prot) v = frozen_fn_of N idt.(id_prot) v) /\
    (forall v : Z, model_of_ext N idt'.(id_kd).(kd_ext) v = model_of_ext N idt.(id_kd).(kd_ext) v).
  Proof.
    intros Hidle idt' N.
    pose proof (cwf_vars_bnd _ _ (kinv_core _ _ (iii_kernel _ _ _ _ Hidle))) as HN.
    pose proof (query_clear_constraint_wf N (uvar_fn_of N idt.(id_prot))
                  idt.(id_query) fc (proj1 HN) (iii_query _ _ _ _ Hidle)) as Hqwf'.
    split.
    - destruct Hidle; constructor; simpl in *; assumption.
    - repeat split; intros; reflexivity.
  Qed.

  Definition idt_reset_solve_flags (idt : IncData) : IncData :=
    {| id_ctrl :=
         {| ic_kp              := idt.(id_ctrl).(ic_kp);
            ic_var_cap         := idt.(id_ctrl).(ic_var_cap);
            ic_perm_unsat      := idt.(id_ctrl).(ic_perm_unsat);
            ic_assump_conflict := false;
            ic_assump_level    := idt.(id_ctrl).(ic_assump_level) |};
       id_orig    := idt.(id_orig);
       id_prot    := idt.(id_prot);
       id_query :=
         {| iq_num_assumptions  := idt.(id_query).(iq_num_assumptions);
            iq_assump_cap       := idt.(id_query).(iq_assump_cap);
            iq_has_constraint   := idt.(id_query).(iq_has_constraint);
            iq_unsat_constraint := idt.(id_query).(iq_unsat_constraint);
            iq_failed_con       := false;
            iq_cbld_len         := idt.(id_query).(iq_cbld_len);
            iq_cbld_taut        := idt.(id_query).(iq_cbld_taut);
            iq_csz              := idt.(id_query).(iq_csz);
            p_assump := idt.(id_query).(p_assump); l_assump := idt.(id_query).(l_assump);
            p_failed := idt.(id_query).(p_failed); l_failed := idt.(id_query).(l_failed);
            p_cbld   := idt.(id_query).(p_cbld);   l_cbld   := idt.(id_query).(l_cbld);
            p_cbuf   := idt.(id_query).(p_cbuf);   l_cbuf   := idt.(id_query).(l_cbuf) |};
       id_scratch := idt.(id_scratch);
       id_kd      := idt.(id_kd) |}.

  Lemma idle_reset_solve_flags_preserves_inv
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) :
    IncIdleInv F_Added C_pending CB_pending idt ->
    IncPrepared idt ->
    let idt' := idt_reset_solve_flags idt in
    IncIdleInv F_Added C_pending CB_pending idt' /\
    IncPrepared idt' /\
    assump_list_of idt'.(id_query) = assump_list_of idt.(id_query) /\
    opt_constraint_of idt'.(id_query) = opt_constraint_of idt.(id_query) /\
    idt'.(id_query).(iq_failed_con) = false /\
    idt'.(id_ctrl).(ic_assump_conflict) = false.
  Proof.
    intros Hidle Hprep idt'.
    assert (Hctrl' : IncCtrlWF idt.(id_kd).(kd_core).(kc_max_var) idt'.(id_ctrl))
      by (destruct (iii_ctrl _ _ _ _ Hidle); constructor; simpl; assumption).
    assert (Hqwf' : IncQueryWF idt.(id_kd).(kd_core).(kc_max_var)
                      (uvar_fn_of idt.(id_kd).(kd_core).(kc_max_var) idt.(id_prot)) idt'.(id_query))
      by (destruct (iii_query _ _ _ _ Hidle); constructor; simpl; assumption).
    assert (Hprep' : IncPrepared idt')
      by (destruct Hprep; constructor; simpl; assumption).
    assert (Hidle' : IncIdleInv F_Added C_pending CB_pending idt')
      by (destruct Hidle; constructor; simpl in *; assumption).
    exact (conj Hidle' (conj Hprep' (conj eq_refl (conj eq_refl (conj eq_refl eq_refl))))).
  Qed.

  Lemma isp_ext_stk_eq_entries (N : Z) (e0 e' : ExtData) :
    ExtWF N e0 ->
    ExtWF N e' ->
    stk_of_ext e' = stk_of_ext e0 ->
    e'.(ke_num_ext) = e0.(ke_num_ext) /\
    (forall ei : Z, 0 <= ei < e0.(ke_num_ext) ->
       ext_entry_at e' ei = ext_entry_at e0 ei).
  Proof.
    intros Hewf0 Hewf' Hstk.
    pose proof (ewf_cnt_bnd _ _ Hewf0) as Hne0.
    pose proof (ewf_cnt_bnd _ _ Hewf') as Hne'.
    pose proof (f_equal (@List.rev _) Hstk) as Hchron.
    unfold stk_of_ext in Hchron; rewrite !List.rev_involutive in Hchron.
    pose proof (f_equal (@length _) Hchron) as Hlen.
    unfold ext_entries_chron in Hlen; rewrite !length_map !length_seq in Hlen.
    assert (Hcnt : e'.(ke_num_ext) = e0.(ke_num_ext)) by lia.
    split; [exact Hcnt|].
    intros ei Hei.
    pose proof (ext_entries_chron_nth e0 ei Hei) as H0.
    pose proof (ext_entries_chron_nth e' ei ltac:(lia)) as H1.
    rewrite Hchron H0 in H1; congruence.
  Qed.

  Definition idt_with_ext (idt : IncData) (e' : ExtData) : IncData :=
    {| id_ctrl    := idt.(id_ctrl);
       id_orig    := idt.(id_orig);
       id_prot    := idt.(id_prot);
       id_query   := idt.(id_query);
       id_scratch := idt.(id_scratch);
       id_kd      := {| kd_core  := idt.(id_kd).(kd_core);
                        kd_heur  := idt.(id_kd).(kd_heur);
                        kd_db    := idt.(id_kd).(kd_db);
                        kd_watch := idt.(id_kd).(kd_watch);
                        kd_occ   := idt.(id_kd).(kd_occ);
                        kd_ext   := e' |} |}.

  Lemma isp_active_extend_model_preserves_inv
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt : IncData) (e' : ExtData) :
    IncActiveInv F_Added C_pending CB_pending idt ->
    ExtWF idt.(id_kd).(kd_core).(kc_max_var) e' ->
    stk_of_ext e' = stk_of_ext idt.(id_kd).(kd_ext) ->
    IncActiveInv F_Added C_pending CB_pending (idt_with_ext idt e').
  Proof.
    intros Hact Hewf' Hstk.
    pose proof (iai_kernel _ _ _ _ Hact) as Hkinv.
    pose proof (kinv_ext _ _ Hkinv) as Hewf0.
    destruct (isp_ext_stk_eq_entries _ _ _ Hewf0 Hewf' Hstk) as [Hcnt Hent_at].
    assert (Hkinv' : KernelInv (F_kernel_active idt) (idt_with_ext idt e').(id_kd)).
    { constructor; simpl;
        [exact (kinv_core _ _ Hkinv) | exact (kinv_heur _ _ Hkinv) |
         exact (kinv_db _ _ Hkinv) | exact (kinv_watch _ _ Hkinv) |
         exact (kinv_occ _ _ Hkinv) | exact Hewf' |].
      constructor; simpl.
      - exact (ksi_unsat _ _ (kinv_sem _ _ Hkinv)).
      - intros Hnu; destruct (ksi_active _ _ (kinv_sem _ _ Hkinv) Hnu) as [Hpre [Hdb Hreas]].
        rewrite Hstk; exact (conj Hpre (conj Hdb Hreas)). }
    constructor; simpl;
      try exact Hkinv';
      try exact (iai_perm_sync _ _ _ _ Hact);
      try exact (iai_synced _ _ _ _ Hact);
      try exact (iai_al_bnd _ _ _ _ Hact);
      try exact (iai_ctrl _ _ _ _ Hact);
      try exact (iai_orig _ _ _ _ Hact);
      try exact (iai_prot _ _ _ _ Hact);
      try exact (iai_query _ _ _ _ Hact);
      try exact (iai_scratch _ _ _ _ Hact);
      try exact (iai_added_sem _ _ _ _ Hact);
      try exact (iai_abuf_sem _ _ _ _ Hact);
      try exact (iai_cbld_sem _ _ _ _ Hact);
      try exact (iai_prot_cover _ _ _ _ Hact);
      try exact (iai_assump_levels _ _ _ _ Hact);
      try exact (iai_above_assump _ _ _ _ Hact).
    - cbv zeta; simpl; rewrite Hstk; exact (iai_uspi_protected _ _ _ _ Hact).
    - intros Hpu Hnu Hirr; destruct (iai_restore_sem _ _ _ _ Hact Hpu Hnu Hirr) as [Hent0 Hext0].
      split; [exact Hent0|].
      intros ei Hei Heec Hnz; rewrite Hcnt in Hei.
      change (z_slice (l_elits e') (z_nth (l_eoffs e') ei 0) (z_nth (l_eszs e') ei 0))
        with (snd (ext_entry_at e' ei)).
      rewrite (Hent_at ei Hei).
      exact (Hext0 ei Hei Heec Hnz).
  Qed.

  Definition isp_heur_inc_conflicts (h : HeurData) : HeurData :=
    heur_set_conflicts h (if h.(kh_conflicts) <? 1000000000 then h.(kh_conflicts) + 1 else h.(kh_conflicts)).

  Lemma isp_heur_inc_conflicts_wf (N : Z) (h : HeurData) :
    HeurWF N h ->
    HeurWF N (isp_heur_inc_conflicts h).
  Proof.
    intros Hwf; pose proof (hwf_confl_bnd _ _ Hwf).
    destruct Hwf; constructor; simpl; try assumption.
    destruct (Z.ltb_spec h.(kh_conflicts) 1000000000); lia.
  Qed.

  Lemma isp_heur_dec_restarts_wf (N : Z) (h : HeurData) :
    HeurWF N h ->
    0 < h.(kh_restarts_rem) ->
    HeurWF N (heur_set_restarts_rem h (h.(kh_restarts_rem) - 1)).
  Proof.
    intros Hwf Hpos; pose proof (hwf_rrem_bnd _ _ Hwf).
    destruct Hwf; constructor; simpl; try assumption; lia.
  Qed.

  Lemma isp_level0_falsified_unsat_irred
      (F_orig : SatModel.cnf) (kd : KernelData) (cid : Z) :
    KernelInv F_orig kd ->
    kd.(kd_core).(kc_unsat) = false ->
    kd.(kd_core).(kc_level) = 0 ->
    0 <= cid < kd.(kd_db).(kdb_num_clauses) ->
    z_nth kd.(kd_db).(l_cl_garb) cid 1 = 0 ->
    List.Forall (fun l : Z => assign_of_core kd.(kd_core) l = -1)
                (clause_of_db kd.(kd_db) cid) ->
    SatModel.unsatisfiable (F_irred_of kd).
  Proof. exact (inc_level0_falsified_clause_unsat F_orig kd cid). Qed.

  (* ------------------------------------------------------------------------ *)
  (** *** 4b.2 Reusable Return & Conflict Steppers for `m_inc_solve`          *)
  (* ------------------------------------------------------------------------ *)

  Lemma isp_wp_block_return_const (ρ : region)
      (c : Z) (ss : list Stmt) (K : Kpred) :
    get_return_type ρ = Tint ->
    int_bound c ->
    (Forall rp : ptr, rp |-> primR Tint 1$m (Vint c) -* K (ReturnVal rp))
    |-- wp_block inc_tu ρ (Sreturn (Some (Eint c Tint)) :: ss) K.
  Proof.
    intros Hrty Hc.
    apply (wp_block_return_int inc_tu ρ (Eint c Tint) ss K c);
      [exact Hrty | reflexivity | intros K_e; apply wp_op_int_ft; exact Hc].
  Qed.

  (** `this->analyze_with_shrink(confl_nm);` *)
  Lemma isp_wp_stmt_inc_analyze_shrink (ρ : region)
      (confl_nm : ident) (ss : list Stmt) (K : Kpred)
      (this confl_p : ptr) (qc : Qp)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt0 : IncData) (confl_cid : Z) :
    _this ρ = this ->
    _local ρ confl_nm = confl_p ->
    idt0.(id_ctrl).(ic_perm_unsat) = false ->
    idt0.(id_ctrl).(ic_assump_conflict) = false ->
    idt0.(id_kd).(kd_core).(kc_unsat) = false ->
    0 <= confl_cid < idt0.(id_kd).(kd_db).(kdb_num_clauses) ->
    z_nth idt0.(id_kd).(kd_db).(l_cl_garb) confl_cid 1 = 0 ->
    List.Forall (fun l : Z => assign_of_core idt0.(id_kd).(kd_core) l = -1)
                (clause_of_db idt0.(id_kd).(kd_db) confl_cid) ->
    denoteModule inc_tu **
    inc_activeR this 1 F_Added C_pending CB_pending idt0 **
    confl_p |-> primR Tint qc$m (Vint confl_cid) **
    (Forall idt' : IncData,
       [| let N := idt0.(id_kd).(kd_core).(kc_max_var) in
          let A_cur := assump_list_of idt0.(id_query) in
          idt'.(id_kd).(kd_core).(kc_max_var) = N /\
          idt'.(id_ctrl).(ic_kp) = idt0.(id_ctrl).(ic_kp) /\
          idt'.(id_ctrl).(ic_var_cap) = idt0.(id_ctrl).(ic_var_cap) /\
          idt'.(id_orig) = idt0.(id_orig) /\
          idt'.(id_prot) = idt0.(id_prot) /\
          ((idt'.(id_ctrl).(ic_perm_unsat) = true /\
            idt'.(id_kd).(kd_core).(kc_unsat) = true /\
            idt'.(id_kd).(kd_core).(kc_level) = 0 /\
            idt'.(id_ctrl).(ic_assump_level) = 0 /\
            idt'.(id_query) = idt0.(id_query) /\
            SatModel.unsatisfiable F_Added) \/
           (idt'.(id_ctrl).(ic_perm_unsat) = false /\
            idt'.(id_kd).(kd_core).(kc_unsat) = false /\
            idt'.(id_ctrl).(ic_assump_conflict) = true /\
            assump_list_of idt'.(id_query) = A_cur /\
            opt_constraint_of idt'.(id_query) = opt_constraint_of idt0.(id_query) /\
            idt'.(id_query).(iq_failed_con) = idt0.(id_query).(iq_failed_con) /\
            (forall l : Z, failed_fn_of N idt'.(id_query) l = true -> In l A_cur) /\
            (exists C_core : list SatModel.lit,
               incl C_core A_cur /\
               (forall l : Z, In l C_core -> failed_fn_of N idt'.(id_query) l = true) /\
               SatModel.unsatisfiable
                 (F_irred_of idt'.(id_kd) ++ IncrementalModel.assump_unit_cnf C_core))) \/
           (idt'.(id_ctrl).(ic_perm_unsat) = false /\
            idt'.(id_ctrl).(ic_assump_conflict) = false /\
            idt'.(id_kd).(kd_core).(kc_unsat) = false /\
            idt'.(id_query) = idt0.(id_query) /\
            (kernel_solver_fuel idt'.(id_kd) < kernel_solver_fuel idt0.(id_kd))%nat)) |] -*
       inc_activeR this 1 F_Added C_pending CB_pending idt' -*
       confl_p |-> primR Tint qc$m (Vint confl_cid) -*
       wp_block inc_tu ρ ss K)
    |-- wp_block inc_tu ρ
          (Sexpr (Emember_call true
            (inl (fn_inc_analyze_shrink, Direct,
                  Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint])))
            (Ethis (Tptr (Tnamed inc_cls)))
            [Ecast Cl2r (Evar confl_nm Tint)]) :: ss) K.
  Proof.
    intros Hth Hlc Hpu0 Hac0 Hnu0 Hcid0 Hg0 Hall_f0.
    set (Pan := fun idt' : IncData =>
      let N := idt0.(id_kd).(kd_core).(kc_max_var) in
      let A_cur := assump_list_of idt0.(id_query) in
      idt'.(id_kd).(kd_core).(kc_max_var) = N /\
      idt'.(id_ctrl).(ic_kp) = idt0.(id_ctrl).(ic_kp) /\
      idt'.(id_ctrl).(ic_var_cap) = idt0.(id_ctrl).(ic_var_cap) /\
      idt'.(id_orig) = idt0.(id_orig) /\
      idt'.(id_prot) = idt0.(id_prot) /\
      ((idt'.(id_ctrl).(ic_perm_unsat) = true /\
        idt'.(id_kd).(kd_core).(kc_unsat) = true /\
        idt'.(id_kd).(kd_core).(kc_level) = 0 /\
        idt'.(id_ctrl).(ic_assump_level) = 0 /\
        idt'.(id_query) = idt0.(id_query) /\
        SatModel.unsatisfiable F_Added) \/
       (idt'.(id_ctrl).(ic_perm_unsat) = false /\
        idt'.(id_kd).(kd_core).(kc_unsat) = false /\
        idt'.(id_ctrl).(ic_assump_conflict) = true /\
        assump_list_of idt'.(id_query) = A_cur /\
        opt_constraint_of idt'.(id_query) = opt_constraint_of idt0.(id_query) /\
        idt'.(id_query).(iq_failed_con) = idt0.(id_query).(iq_failed_con) /\
        (forall l : Z, failed_fn_of N idt'.(id_query) l = true -> In l A_cur) /\
        (exists C_core : list SatModel.lit,
           incl C_core A_cur /\
           (forall l : Z, In l C_core -> failed_fn_of N idt'.(id_query) l = true) /\
           SatModel.unsatisfiable
             (F_irred_of idt'.(id_kd) ++ IncrementalModel.assump_unit_cnf C_core))) \/
       (idt'.(id_ctrl).(ic_perm_unsat) = false /\
        idt'.(id_ctrl).(ic_assump_conflict) = false /\
        idt'.(id_kd).(kd_core).(kc_unsat) = false /\
        idt'.(id_query) = idt0.(id_query) /\
        (kernel_solver_fuel idt'.(id_kd) < kernel_solver_fuel idt0.(id_kd))%nat))).
    iIntros "(#Hmod & [(Hst & Hraw_r) %Hact0] & Hconfl & Hnext)".
    iApply (wp_stmt_inc_mcall1_var_void ρ fn_inc_analyze_shrink m_inc_analyze_shrink
              confl_nm ss K this confl_p 1 qc confl_cid
              (incCtrlR this 1 idt0.(id_ctrl) ** incOrigR this 1 idt0.(id_orig) **
               incProtR this 1 idt0.(id_prot) ** incQueryR this 1 idt0.(id_query) **
               incScratchR this 1 idt0.(id_scratch) **
               kernel_rawR idt0.(id_ctrl).(ic_kp) 1 idt0.(id_kd))
              (Exists idt' : IncData,
                 [| Pan idt' |] **
                 inc_activeR this 1 F_Added C_pending CB_pending idt')
              with "[$Hmod $Hst $Hconfl $Hraw_r Hnext]");
      [exact Hth | exact Hlc | exact m_inc_analyze_shrink_in_tu | reflexivity | eexists; reflexivity | |].
    - intros p1 Qm. iIntros "(Hst & Hp1 & [Hconfl Hraw_r] & HQm)".
      iApply (wp_inc_analyze_with_shrink this p1 1 F_Added C_pending CB_pending idt0 confl_cid Qm
                Hpu0 Hac0 Hnu0 Hcid0 Hg0 Hall_f0
                with "[Hst Hraw_r $Hp1 Hconfl HQm]").
      iSplitL "Hst Hraw_r"; [unfold inc_activeR, inc_rawR; iFrame; iPureIntro; exact Hact0|].
      iIntros (rp idt' Hp') "Hact' Hp1 Hrp".
      iApply ("HQm" with "Hp1 [$Hconfl Hact'] Hrp").
      iExists idt'; iFrame "Hact'"; iPureIntro; exact Hp'.
    - iIntros "Hconfl (%idt' & %Hp' & Hact')".
      iApply ("Hnext" $! idt' with "[%] Hact' Hconfl"); exact Hp'.
  Qed.

  Definition inc_solve_post_wand
      (this : ptr)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (A_cur : list SatModel.lit) (C_opt : option SatModel.clause)
      (frozen_fn : SatModel.var -> bool)
      (Q : ptr -> epred) : mpred :=
    (Forall (rp : ptr) (ret : Z) (idt' : IncData),
       let N := idt'.(id_kd).(kd_core).(kc_max_var) in
       [| (ret = 10 \/ ret = 20) /\
          assump_list_of idt'.(id_query) = A_cur /\
          opt_constraint_of idt'.(id_query) = None /\
          (forall v : Z, frozen_fn_of N idt'.(id_prot) v = frozen_fn v) /\
          inc_solve_post_state F_Added A_cur C_opt ret
            (model_of_ext N idt'.(id_kd).(kd_ext))
            (failed_fn_of N idt'.(id_query))
            idt'.(id_query).(iq_failed_con) |] -*
       inc_idleR this 1 F_Added C_pending CB_pending idt' -*
       rp |-> primR Tint 1$m (Vint ret) -*
       Q rp)%I.

  (** Helper 1: `[has_constraint = false; unsat_constraint = false; constrain_sz = 0; return ret_c;]`
      on `inc_idleR` when `inc_solve_post_state` already holds for `(idt.(id_kd), idt.(id_query).(iq_failed_con))`: *)
  Lemma isp_wp_clear_con_ret_idle (ρ : region)
      (ret_c : Z) (K : Kpred)
      (this : ptr)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (A_cur : list SatModel.lit) (C_opt : option SatModel.clause)
      (frozen_fn : SatModel.var -> bool)
      (idt : IncData) (Q : ptr -> epred) (Rframe : mpred) :
    _this ρ = this ->
    get_return_type ρ = Tint ->
    (ret_c = 10 \/ ret_c = 20) ->
    let N := idt.(id_kd).(kd_core).(kc_max_var) in
    assump_list_of idt.(id_query) = A_cur ->
    (forall v : Z, frozen_fn_of N idt.(id_prot) v = frozen_fn v) ->
    inc_solve_post_state F_Added A_cur C_opt ret_c
      (model_of_ext N idt.(id_kd).(kd_ext))
      (failed_fn_of N idt.(id_query))
      idt.(id_query).(iq_failed_con) ->
    (forall rp : ptr, Rframe ** Q rp |-- K (ReturnVal rp)) ->
    inc_idleR this 1 F_Added C_pending CB_pending idt **
    inc_solve_post_wand this F_Added C_pending CB_pending A_cur C_opt frozen_fn Q **
    Rframe
    |-- wp_block inc_tu ρ
          [Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                             (field_name.Id "has_constraint"%pstring) false Tbool)
                          (Ebool false) Tbool);
           Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                             (field_name.Id "unsat_constraint"%pstring) false Tbool)
                          (Ebool false) Tbool);
           Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                             (field_name.Id "constrain_sz"%pstring) false Tint)
                          (Eint 0 Tint) Tint);
           Sreturn (Some (Eint ret_c Tint))] K.
  Proof.
    intros Hth Hrty Hret_or N HA Hfr Hpost Hret.
    assert (Hib_rc : int_bound ret_c) by (unfold int_bound; lia).
    iIntros "([(Hst & Hctrl & Horig & Hprot & (Hna & Hacap & Hhc & Huc & Hfc & Hcbl & Hcbt & Hcsz & Hq_r) & Hscr & Hkd) %Hidle] & HQ & HRf)".
    destruct (idle_clear_con_preserves_inv F_Added C_pending CB_pending idt
                idt.(id_query).(iq_failed_con) Hidle)
      as (Hidle' & HA' & Hco' & Hfc' & Hff' & Hfr' & _).
    set (idt' := idt_with_query idt (query_clear_constraint idt.(id_query) idt.(id_query).(iq_failed_con))).
    iStep (wp_stmt_set_field_bool_const inc_tu ρ inc_cls "has_constraint"%pstring) with "Hhc Hst";
      [exact cadical_inc_tu_cpp17 | exact Hth |]; iIntros "Hhc Hst".
    iStep (wp_stmt_set_field_bool_const inc_tu ρ inc_cls "unsat_constraint"%pstring) with "Huc Hst";
      [exact cadical_inc_tu_cpp17 | exact Hth |]; iIntros "Huc Hst".
    iStep (wp_stmt_set_field_const inc_tu ρ inc_cls "constrain_sz"%pstring) with "Hcsz Hst";
      [exact cadical_inc_tu_cpp17 | exact Hth | exact int_bound_0 |]; iIntros "Hcsz Hst".
    iApply (isp_wp_block_return_const ρ ret_c [] K Hrty Hib_rc).
    iIntros (rp) "Hrp".
    iApply Hret. iFrame "HRf".
    iApply ("HQ" $! rp ret_c idt'
              with "[%] [Hst Hctrl Horig Hprot Hna Hacap Hhc Huc Hfc Hcbl Hcbt Hcsz Hq_r Hscr Hkd] Hrp").
    - simpl; fold N.
      refine (conj Hret_or (conj (eq_trans HA' HA) (conj Hco' (conj (fun v => eq_trans (Hfr' v) (Hfr v)) _)))).
      exact Hpost.
    - unfold inc_idleR, inc_rawR, incQueryR; simpl; iFrame; iPureIntro; exact Hidle'.
  Qed.

  (** Helper 2: `[perm_unsat = true; has_constraint = false; unsat_constraint = false; constrain_sz = 0; return 20;]`
      from `inc_activeR` with `kc_unsat = true`: *)
  Lemma isp_wp_perm_unsat_clear_con_ret20_active (ρ : region)
      (K : Kpred)
      (this : ptr)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (A_cur : list SatModel.lit) (C_opt : option SatModel.clause)
      (frozen_fn : SatModel.var -> bool)
      (idt : IncData) (Q : ptr -> epred) (Rframe : mpred) :
    _this ρ = this ->
    get_return_type ρ = Tint ->
    idt.(id_kd).(kd_core).(kc_unsat) = true ->
    let N := idt.(id_kd).(kd_core).(kc_max_var) in
    assump_list_of idt.(id_query) = A_cur ->
    idt.(id_query).(iq_failed_con) = false ->
    (forall l : Z, failed_fn_of N idt.(id_query) l = false) ->
    (forall v : Z, frozen_fn_of N idt.(id_prot) v = frozen_fn v) ->
    (forall rp : ptr, Rframe ** Q rp |-- K (ReturnVal rp)) ->
    inc_activeR this 1 F_Added C_pending CB_pending idt **
    inc_solve_post_wand this F_Added C_pending CB_pending A_cur C_opt frozen_fn Q **
    Rframe
    |-- wp_block inc_tu ρ
          [Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                             (field_name.Id "perm_unsat"%pstring) false Tbool)
                          (Ebool true) Tbool);
           Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                             (field_name.Id "has_constraint"%pstring) false Tbool)
                          (Ebool false) Tbool);
           Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                             (field_name.Id "unsat_constraint"%pstring) false Tbool)
                          (Ebool false) Tbool);
           Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                             (field_name.Id "constrain_sz"%pstring) false Tint)
                          (Eint 0 Tint) Tint);
           Sreturn (Some (Eint 20 Tint))] K.
  Proof.
    intros Hth Hrty Hku N HA Hfc0 Hff0 Hfr Hret.
    iIntros "([(Hst & (Hk & Hvc & Hpu & Hac & Hal) & Horig & Hprot & Hqry & Hscr & Hkd) %Hact] & HQ & HRf)".
    pose proof (active_sync_perm_unsat_from_kc_unsat F_Added C_pending CB_pending idt Hact Hku) as Hact_u.
    pose proof (active_unsat_to_idle_inv F_Added C_pending CB_pending (idt_set_perm_unsat idt) Hact_u Hku) as Hidle_u.
    pose proof (proj1 (iii_added_sem _ _ _ _ Hidle_u) eq_refl) as Huns_add.
    pose proof (permanent_unsat_post_sound F_Added A_cur C_opt
                  (model_of_ext N idt.(id_kd).(kd_ext))
                  (failed_fn_of N idt.(id_query)) Huns_add Hff0) as Hpost20.
    iStep (wp_stmt_set_field_bool_const inc_tu ρ inc_cls "perm_unsat"%pstring) with "Hpu Hst";
      [exact cadical_inc_tu_cpp17 | exact Hth |]; iIntros "Hpu Hst".
    iApply (isp_wp_clear_con_ret_idle ρ 20 K this F_Added C_pending CB_pending
              A_cur C_opt frozen_fn (idt_set_perm_unsat idt) Q Rframe
              Hth Hrty (or_intror eq_refl) HA Hfr
              (ltac:(simpl; rewrite Hfc0; exact Hpost20)) Hret
              with "[Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkd $HQ $HRf]").
    unfold inc_idleR, inc_rawR, incCtrlR; simpl; iFrame; iPureIntro; exact Hidle_u.
  Qed.

  (** Helper 3: `[k->unsat = true; perm_unsat = true; has_constraint = false; unsat_constraint = false; constrain_sz = 0; return 20;]`
      from `inc_activeR` at `kc_level = 0` with a falsified active clause `cid`: *)
  Lemma isp_wp_lvl0_conflict_ret20_active (ρ : region)
      (K : Kpred)
      (this : ptr)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (A_cur : list SatModel.lit) (C_opt : option SatModel.clause)
      (frozen_fn : SatModel.var -> bool)
      (idt : IncData) (cid : Z) (Q : ptr -> epred) (Rframe : mpred) :
    _this ρ = this ->
    get_return_type ρ = Tint ->
    idt.(id_ctrl).(ic_perm_unsat) = false ->
    idt.(id_kd).(kd_core).(kc_unsat) = false ->
    idt.(id_kd).(kd_core).(kc_level) = 0 ->
    0 <= cid < idt.(id_kd).(kd_db).(kdb_num_clauses) ->
    z_nth idt.(id_kd).(kd_db).(l_cl_garb) cid 1 = 0 ->
    List.Forall (fun l : Z => assign_of_core idt.(id_kd).(kd_core) l = -1)
                (clause_of_db idt.(id_kd).(kd_db) cid) ->
    let N := idt.(id_kd).(kd_core).(kc_max_var) in
    assump_list_of idt.(id_query) = A_cur ->
    idt.(id_query).(iq_failed_con) = false ->
    (forall l : Z, failed_fn_of N idt.(id_query) l = false) ->
    (forall v : Z, frozen_fn_of N idt.(id_prot) v = frozen_fn v) ->
    (forall rp : ptr, Rframe ** Q rp |-- K (ReturnVal rp)) ->
    inc_activeR this 1 F_Added C_pending CB_pending idt **
    inc_solve_post_wand this F_Added C_pending CB_pending A_cur C_opt frozen_fn Q **
    Rframe
    |-- wp_block inc_tu ρ
          [Sexpr (Eassign (Emember true k_expr (field_name.Id "unsat"%pstring) false Tbool)
                          (Ebool true) Tbool);
           Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                             (field_name.Id "perm_unsat"%pstring) false Tbool)
                          (Ebool true) Tbool);
           Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                             (field_name.Id "has_constraint"%pstring) false Tbool)
                          (Ebool false) Tbool);
           Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                             (field_name.Id "unsat_constraint"%pstring) false Tbool)
                          (Ebool false) Tbool);
           Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                             (field_name.Id "constrain_sz"%pstring) false Tint)
                          (Eint 0 Tint) Tint);
           Sreturn (Some (Eint 20 Tint))] K.
  Proof.
    intros Hth Hrty Hpu0 Hnu0 Hlvl0 Hcid Hg0 Hall N HA Hfc0 Hff0 Hfr Hret.
    iIntros "([(Hst & (Hk & Hvc & Hpu & Hac & Hal) & Horig & Hprot & Hqry & Hscr & (Hkst & (Hm & Hku & Hc_r) & Hkd_r)) %Hact] & HQ & HRf)".
    pose proof (iai_al_bnd _ _ _ _ Hact) as Hal_b.
    assert (Hal0 : idt.(id_ctrl).(ic_assump_level) = 0) by lia.
    pose proof (isp_level0_falsified_unsat_irred (F_kernel_active idt) idt.(id_kd) cid
                  (iai_kernel _ _ _ _ Hact) Hnu0 Hlvl0 Hcid Hg0 Hall) as Huns_irr.
    pose proof (active_level0_unsat_preserves_inv F_Added C_pending CB_pending idt
                  idt.(id_scratch) idt.(id_kd) Hact Hpu0 (iai_kernel _ _ _ _ Hact)
                  eq_refl Hnu0 Hlvl0 (iai_scratch _ _ _ _ Hact) Huns_irr) as Hact_u.
    set (idt_u := idt_set_both_unsat idt idt.(id_scratch) idt.(id_kd)).
    iStep wp_stmt_set_k_field_bool_const with "Hk Hst Hkst Hku";
      [exact Hth |]; iIntros "Hk Hst Hkst Hku".
    iEval (rewrite Hal0) in "Hal".
    iStep (wp_stmt_set_field_bool_const inc_tu ρ inc_cls "perm_unsat"%pstring) with "Hpu Hst";
      [exact cadical_inc_tu_cpp17 | exact Hth |]; iIntros "Hpu Hst".
    pose proof (active_unsat_to_idle_inv F_Added C_pending CB_pending idt_u Hact_u eq_refl) as Hidle_u.
    pose proof (proj1 (iii_added_sem _ _ _ _ Hidle_u) eq_refl) as Huns_add.
    pose proof (permanent_unsat_post_sound F_Added A_cur C_opt
                  (model_of_ext N idt.(id_kd).(kd_ext))
                  (failed_fn_of N idt.(id_query)) Huns_add Hff0) as Hpost20.
    iApply (isp_wp_clear_con_ret_idle ρ 20 K this F_Added C_pending CB_pending
              A_cur C_opt frozen_fn idt_u Q Rframe
              Hth Hrty (or_intror eq_refl) HA Hfr
              (ltac:(simpl; rewrite Hfc0; exact Hpost20)) Hret
              with "[Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hku Hc_r Hkd_r $HQ $HRf]").
    unfold inc_idleR, inc_rawR, incCtrlR, kernel_rawR, coreR; simpl; iFrame; iPureIntro; exact Hidle_u.
  Qed.

  (** Helper 4: `[k->backtrack(0); assump_level = 0; has_constraint = false; unsat_constraint = false; constrain_sz = 0; return 20;]`
      from `inc_activeR` when `inc_solve_post_state ... 20 ...` is already established: *)
  Lemma isp_wp_bt0_clear_con_ret20_core (ρ : region)
      (K : Kpred)
      (this : ptr)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (A_cur : list SatModel.lit) (C_opt : option SatModel.clause)
      (frozen_fn : SatModel.var -> bool)
      (idt : IncData) (Q : ptr -> epred) (Rframe : mpred) :
    _this ρ = this ->
    get_return_type ρ = Tint ->
    let N := idt.(id_kd).(kd_core).(kc_max_var) in
    assump_list_of idt.(id_query) = A_cur ->
    (forall v : Z, frozen_fn_of N idt.(id_prot) v = frozen_fn v) ->
    inc_solve_post_state F_Added A_cur C_opt 20
      (model_of_ext N idt.(id_kd).(kd_ext))
      (failed_fn_of N idt.(id_query))
      idt.(id_query).(iq_failed_con) ->
    (forall rp : ptr, Rframe ** Q rp |-- K (ReturnVal rp)) ->
    denoteModule inc_tu **
    inc_activeR this 1 F_Added C_pending CB_pending idt **
    inc_solve_post_wand this F_Added C_pending CB_pending A_cur C_opt frozen_fn Q **
    Rframe
    |-- wp_block inc_tu ρ
          [Sexpr (Emember_call true
             (inl (fn_backtrack, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint])))
             k_expr [Eint 0 Tint]);
           Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                             (field_name.Id "assump_level"%pstring) false Tint)
                          (Eint 0 Tint) Tint);
           Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                             (field_name.Id "has_constraint"%pstring) false Tbool)
                          (Ebool false) Tbool);
           Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                             (field_name.Id "unsat_constraint"%pstring) false Tbool)
                          (Ebool false) Tbool);
           Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                             (field_name.Id "constrain_sz"%pstring) false Tint)
                          (Eint 0 Tint) Tint);
           Sreturn (Some (Eint 20 Tint))] K.
  Proof.
    intros Hth Hrty N HA Hfr Hpost20 Hret.
    iIntros "(#Hmod & [(Hst & (Hk & Hvc & Hpu & Hac & Hal) & Horig & Hprot & Hqry & Hscr & (Hkst & Hcore & Hkd_r)) %Hact] & HQ & HRf)".
    pose proof (kinv_core _ _ (iai_kernel _ _ _ _ Hact)) as Hcwf0.
    iStep wp_stmt_k_backtrack_0 with "Hmod Hk Hst Hkst Hcore";
      [exact Hth | exact Hcwf0 |].
    iIntros (c1 (Hcwf1 & Hmv1 & Hku1 & Hlvl1 & Hev1 & Hel1 & Hl01)) "Hk Hst Hkst Hcore1".
    iStep (wp_stmt_set_field_const inc_tu ρ inc_cls "assump_level"%pstring) with "Hal Hst";
      [exact cadical_inc_tu_cpp17 | exact Hth | exact int_bound_0 |]; iIntros "Hal Hst".
    destruct (active_backtrack_0_preserves_inv F_Added C_pending CB_pending idt c1
                Hact Hcwf1 Hmv1 Hku1 Hlvl1 Hev1 Hel1 Hl01) as [Hact_bt _].
    pose proof (active_to_idle_inv F_Added C_pending CB_pending (idt_backtrack_0 idt c1)
                  Hact_bt Hlvl1 eq_refl) as Hidle_bt.
    iApply (isp_wp_clear_con_ret_idle ρ 20 K this F_Added C_pending CB_pending
              A_cur C_opt frozen_fn (idt_backtrack_0 idt c1) Q Rframe
              Hth Hrty (or_intror eq_refl) HA
              (ltac:(simpl; rewrite Hmv1; exact Hfr))
              (ltac:(simpl; rewrite Hmv1; exact Hpost20)) Hret
              with "[Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hcore1 Hkd_r $HQ $HRf]").
    unfold inc_idleR, inc_rawR, incCtrlR, kernel_rawR; simpl; iFrame; iPureIntro; exact Hidle_bt.
  Qed.

  (** Helper 5: `[k->extend_model(); int clvl_nm = k->level; if (clvl_nm > 0) { k->backtrack(0); }
                  assump_level = 0; has_constraint = false; unsat_constraint = false; constrain_sz = 0; return 10;]` *)
  Lemma isp_wp_extend_bt0_ret10 (ρ : region)
      (clvl_nm : ident) (K : Kpred)
      (this : ptr)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (A_cur : list SatModel.lit) (C_opt : option SatModel.clause)
      (frozen_fn : SatModel.var -> bool)
      (idt : IncData) (Q : ptr -> epred) (Rframe : mpred) :
    _this ρ = this ->
    get_return_type ρ = Tint ->
    idt.(id_ctrl).(ic_perm_unsat) = false ->
    idt.(id_kd).(kd_core).(kc_unsat) = false ->
    (idt.(id_query).(iq_has_constraint) = true ->
     idt.(id_query).(iq_unsat_constraint) = false) ->
    let c0 := idt.(id_kd).(kd_core) in
    let db0 := idt.(id_kd).(kd_db) in
    let N := c0.(kc_max_var) in
    c0.(kc_trail_sz) + c0.(kc_eliminated_vars) = N ->
    (forall cid : Z, 0 <= cid < db0.(kdb_num_clauses) ->
       z_nth db0.(l_cl_garb) cid 1 = 0 ->
       exists w : Z, In w (clause_of_db db0 cid) /\ 0 <= assign_of_core c0 w) ->
    (forall a : Z, In a (assump_list_of idt.(id_query)) -> assign_of_core c0 a = 1) ->
    (idt.(id_query).(iq_has_constraint) = true ->
     exists cl : Z,
       In cl (take (Z.to_nat idt.(id_query).(iq_csz)) idt.(id_query).(l_cbuf)) /\
       assign_of_core c0 cl = 1) ->
    assump_list_of idt.(id_query) = A_cur ->
    opt_constraint_of idt.(id_query) = C_opt ->
    (forall v : Z, frozen_fn_of N idt.(id_prot) v = frozen_fn v) ->
    (forall rp : ptr, Rframe ** Q rp |-- K (ReturnVal rp)) ->
    denoteModule inc_tu **
    inc_activeR this 1 F_Added C_pending CB_pending idt **
    inc_solve_post_wand this F_Added C_pending CB_pending A_cur C_opt frozen_fn Q **
    Rframe
    |-- wp_block inc_tu ρ
          [Sexpr (Emember_call true
             (inl (fn_extend_model, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [])))
             k_expr []);
           Sdecl [Dvar clvl_nm Tint
             (Some (Ecast Cl2r (Emember true k_expr (field_name.Id "level"%pstring) false Tint)))];
           Sif None None
             (Ebinop Bgt (Ecast Cl2r (Evar clvl_nm Tint)) (Eint 0 Tint) Tbool)
             (Sseq [Sexpr (Emember_call true
               (inl (fn_backtrack, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint])))
               k_expr [Eint 0 Tint])])
             Sskip;
           Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                             (field_name.Id "assump_level"%pstring) false Tint)
                          (Eint 0 Tint) Tint);
           Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                             (field_name.Id "has_constraint"%pstring) false Tbool)
                          (Ebool false) Tbool);
           Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                             (field_name.Id "unsat_constraint"%pstring) false Tbool)
                          (Ebool false) Tbool);
           Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                             (field_name.Id "constrain_sz"%pstring) false Tint)
                          (Eint 0 Tint) Tint);
           Sreturn (Some (Eint 10 Tint))] K.
  Proof.
    intros Hth Hrty Hpu0 Hnu0 Hcon_nu c0 db0 N Hsum Hnofals Hass1 Hcon1 HA Hco Hfr Hret.
    iIntros "(#Hmod & [(Hst & (Hk & Hvc & Hpu & Hac & Hal) & Horig & Hprot & Hqry & Hscr & (Hkst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext)) %Hact] & HQ & HRf)".
    pose proof (iai_kernel _ _ _ _ Hact) as Hkinv0.
    pose proof (kinv_core _ _ Hkinv0) as Hcwf0; fold c0 db0 in Hcwf0.
    pose proof (kinv_ext _ _ Hkinv0) as Hewf0; fold c0 N in Hewf0.
    pose proof (cwf_vars_bnd _ _ Hcwf0) as HN_b; fold N in HN_b.
    pose proof (cwf_lvl_bnd _ _ Hcwf0) as Hlvl_b; fold c0 N in Hlvl_b.
    assert (Hib_lvl : int_bound c0.(kc_level)) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    iStep (isp_wp_stmt_k_extend_model ρ _ K this idt.(id_ctrl).(ic_kp) 1 1 1 1
              db0.(kdb_num_clauses) c0 idt.(id_kd).(kd_ext))
      with "Hmod Hk Hst Hkst Hcore Hext";
      [exact Hth | exact Hcwf0 | exact Hewf0 |].
    iIntros (e' [Hewf' [Hstk' Hmod']]) "Hk Hst Hkst Hcore Hext'".
    pose proof (isp_active_extend_model_preserves_inv F_Added C_pending CB_pending idt e'
                  Hact Hewf' Hstk') as Hact_ext.
    set (idt_ext := idt_with_ext idt e').
    destruct (active_complete_nofals_sat_irred F_Added C_pending CB_pending idt
                (InprocessingModel.init_model_of_assign (assign_of_core c0))
                Hact Hpu0 Hnu0 Hcon_nu Hsum Hnofals Hass1 Hcon1
                (fun v _ _ => eq_refl))
      as [HV_irr [HV_A HV_C]].
    pose proof (active_sat_post_sound F_Added C_pending CB_pending idt_ext
                  (InprocessingModel.init_model_of_assign (assign_of_core c0))
                  (model_of_ext N e')
                  Hact_ext Hpu0 Hnu0 HV_irr HV_A HV_C
                  (ltac:(simpl; rewrite Hstk'; exact Hmod'))) as Hpost10.
    simpl in Hpost10; fold c0 N in Hpost10; rewrite HA Hco in Hpost10.
    iEval (unfold coreR) in "Hcore".
    iDestruct "Hcore" as "(Hm & Hku & Hl & Hcore_r)".
    iStep (wp_decl_k_field_int ρ clvl_nm "level"%pstring) with "Hk Hst Hkst Hl";
      [exact Hth |]; iIntros (clvl_p) "Hk Hst Hkst Hl Hclvl".
    iAssert (coreR idt.(id_ctrl).(ic_kp) 1 c0) with "[Hm Hku Hl Hcore_r]" as "Hcore";
      [unfold coreR; iFrame|].
    set (ρ_l := Rbind clvl_nm clvl_p ρ).
    set (K_l := Kdel_int clvl_p K).
    assert (Hloc_cl : _local ρ_l clvl_nm = clvl_p)
      by (unfold ρ_l, _local; cbn [get_location]; rewrite decide_True //).
    lazymatch goal with |- _ (wp_block inc_tu _ (_ :: ?ss_rest) _) => set (ss_bt := ss_rest) end.
    assert (Hafter_bt : forall c1 : CoreData,
      CoreWF db0.(kdb_num_clauses) c1 ->
      c1.(kc_max_var) = N ->
      c1.(kc_unsat) = c0.(kc_unsat) ->
      c1.(kc_level) = 0 ->
      c1.(kc_eliminated_vars) = c0.(kc_eliminated_vars) ->
      (forall v : Z, elim_of_core c1 v = elim_of_core c0 v) ->
      level0_trail_lits c1 = level0_trail_lits c0 ->
      denoteModule inc_tu **
      this |-> structR inc_cls 1$m **
      this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt.(id_ctrl).(ic_kp)) **
      this ,, _field (Field inc_cls (field_name.Id "var_cap"%pstring)) |-> primR Tint 1$m (Vint idt.(id_ctrl).(ic_var_cap)) **
      this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_ctrl).(ic_perm_unsat)) **
      this ,, _field (Field inc_cls (field_name.Id "assump_conflict"%pstring)) |-> primR Tbool 1$m (Vbool idt.(id_ctrl).(ic_assump_conflict)) **
      this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint idt.(id_ctrl).(ic_assump_level)) **
      incOrigR this 1 idt.(id_orig) ** incProtR this 1 idt.(id_prot) **
      incQueryR this 1 idt.(id_query) ** incScratchR this 1 idt.(id_scratch) **
      idt.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
      coreR idt.(id_ctrl).(ic_kp) 1 c1 ** heurR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd).(kd_heur) **
      dbR idt.(id_ctrl).(ic_kp) 1 db0 ** watchR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd).(kd_watch) **
      occR idt.(id_ctrl).(ic_kp) 1 idt.(id_kd).(kd_occ) ** extR idt.(id_ctrl).(ic_kp) 1 e' **
      clvl_p |-> primR Tint 1$m (Vint c0.(kc_level)) **
      inc_solve_post_wand this F_Added C_pending CB_pending A_cur C_opt frozen_fn Q **
      Rframe
      |-- wp_block inc_tu ρ_l ss_bt K_l).
    { intros c1 Hcwf1 Hmv1 Hku1 Hlvl1 Hev1 Hel1 Hl01.
      iIntros "(#Hmod1 & Hst & Hk & Hvc & Hpu & Hac & Hal & Horig & Hprot & Hqry & Hscr & Hkst & Hcore1 & Hheur & Hdb & Hwatch & Hocc & Hext' & Hclvl & HQ & HRf)".
      unfold ss_bt.
      iStep (wp_stmt_set_field_const inc_tu ρ_l inc_cls "assump_level"%pstring) with "Hal Hst";
        [exact cadical_inc_tu_cpp17 | exact Hth | exact int_bound_0 |]; iIntros "Hal Hst".
      destruct (active_backtrack_0_preserves_inv F_Added C_pending CB_pending idt_ext c1
                  Hact_ext Hcwf1 Hmv1 Hku1 Hlvl1 Hev1 Hel1 Hl01) as [Hact_bt _].
      pose proof (active_to_idle_inv F_Added C_pending CB_pending (idt_backtrack_0 idt_ext c1)
                    Hact_bt Hlvl1 eq_refl) as Hidle_bt.
      iApply (isp_wp_clear_con_ret_idle ρ_l 10 K_l this F_Added C_pending CB_pending
                A_cur C_opt frozen_fn (idt_backtrack_0 idt_ext c1) Q
                (clvl_p |-> primR Tint 1$m (Vint c0.(kc_level)) ** Rframe)
                Hth Hrty (or_introl eq_refl) HA
                (ltac:(simpl; rewrite Hmv1; exact Hfr))
                (ltac:(simpl; rewrite Hmv1; exact Hpost10))
                with "[Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hcore1 Hheur Hdb Hwatch Hocc Hext' $HQ $Hclvl $HRf]").
      - intros rp; iIntros "([Hclvl HRf] & HQp)".
        iApply (Kdel_int_elim clvl_p c0.(kc_level)); [exact Logic.I | iFrame "Hclvl"].
        iApply Hret; iFrame "HRf HQp".
      - unfold inc_idleR, inc_rawR, incCtrlR, kernel_rawR; simpl; iFrame; iPureIntro; exact Hidle_bt. }
    iStep (wp_block_if_then_r inc_tu ρ_l _ _ ss_bt K_l (bool_decide (c0.(kc_level) > 0))
              (clvl_p |-> primR Tint 1$m (Vint c0.(kc_level))))
      with "Hclvl";
      [intros ?; apply wp_cmp_local_const; [exact Hloc_cl | exact Hib_lvl | exact int_bound_0 | reflexivity] |].
    iSplit.
    - iIntros (Hgt0) "Hclvl".
      iStep wp_stmt_k_backtrack_0 with "Hmod Hk Hst Hkst Hcore";
        [exact Hth | exact Hcwf0 |].
      iIntros (c1 (Hcwf1 & Hmv1 & Hku1 & Hlvl1 & Hev1 & Hel1 & Hl01)) "Hk Hst Hkst Hcore1".
      iApply wp_block_nil. iApply Kseq_elim_normal.
      iApply (Hafter_bt c1 Hcwf1 Hmv1 Hku1 Hlvl1 Hev1 Hel1 Hl01).
      iFrame "∗ #".
    - iIntros (Hle0) "Hclvl". apply bool_decide_eq_false_1 in Hle0.
      assert (Hlvl0 : c0.(kc_level) = 0) by lia.
      iApply (Hafter_bt c0 Hcwf0 eq_refl eq_refl Hlvl0 eq_refl (fun _ => eq_refl) eq_refl).
      iFrame "∗ #".
  Qed.

  (** Helper 6: Conflict check + `analyze_with_shrink` + `assump_conflict` / `ku` guards: *)
  Lemma isp_wp_conflict_analyze_seq (ρ : region)
      (confl_nm clvl_nm ku_nm : ident) (K : Kpred)
      (this confl_p : ptr)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (A_cur : list SatModel.lit) (C_opt : option SatModel.clause)
      (frozen_fn : SatModel.var -> bool)
      (idt0 : IncData) (confl_cid : Z) (Q : ptr -> epred) (Rframe : mpred) :
    confl_nm <> clvl_nm ->
    confl_nm <> ku_nm ->
    _this ρ = this ->
    _local ρ confl_nm = confl_p ->
    get_return_type ρ = Tint ->
    idt0.(id_ctrl).(ic_perm_unsat) = false ->
    idt0.(id_ctrl).(ic_assump_conflict) = false ->
    idt0.(id_kd).(kd_core).(kc_unsat) = false ->
    0 <= confl_cid < idt0.(id_kd).(kd_db).(kdb_num_clauses) ->
    z_nth idt0.(id_kd).(kd_db).(l_cl_garb) confl_cid 1 = 0 ->
    List.Forall (fun l : Z => assign_of_core idt0.(id_kd).(kd_core) l = -1)
                (clause_of_db idt0.(id_kd).(kd_db) confl_cid) ->
    let N := idt0.(id_kd).(kd_core).(kc_max_var) in
    assump_list_of idt0.(id_query) = A_cur ->
    opt_constraint_of idt0.(id_query) = C_opt ->
    idt0.(id_query).(iq_failed_con) = false ->
    (forall l : Z, failed_fn_of N idt0.(id_query) l = false) ->
    (forall v : Z, frozen_fn_of N idt0.(id_prot) v = frozen_fn v) ->
    (forall rp : ptr,
       confl_p |-> primR Tint 1$m (Vint confl_cid) ** Rframe ** Q rp
       |-- K (ReturnVal rp)) ->
    denoteModule inc_tu **
    inc_activeR this 1 F_Added C_pending CB_pending idt0 **
    confl_p |-> primR Tint 1$m (Vint confl_cid) **
    inc_solve_post_wand this F_Added C_pending CB_pending A_cur C_opt frozen_fn Q **
    Rframe **
    (Forall idt' : IncData,
       [| idt'.(id_kd).(kd_core).(kc_max_var) = N /\
          idt'.(id_ctrl).(ic_perm_unsat) = false /\
          idt'.(id_ctrl).(ic_assump_conflict) = false /\
          idt'.(id_kd).(kd_core).(kc_unsat) = false /\
          idt'.(id_query) = idt0.(id_query) /\
          idt'.(id_prot)  = idt0.(id_prot) /\
          (kernel_solver_fuel idt'.(id_kd) < kernel_solver_fuel idt0.(id_kd))%nat |] -*
       inc_activeR this 1 F_Added C_pending CB_pending idt' -*
       confl_p |-> primR Tint 1$m (Vint confl_cid) -*
       inc_solve_post_wand this F_Added C_pending CB_pending A_cur C_opt frozen_fn Q -*
       Rframe -*
       K Normal)
    |-- wp_block inc_tu ρ
          [Sdecl [Dvar clvl_nm Tint
             (Some (Ecast Cl2r (Emember true k_expr (field_name.Id "level"%pstring) false Tint)))];
           Sif None None
             (Ebinop Beq (Ecast Cl2r (Evar clvl_nm Tint)) (Eint 0 Tint) Tbool)
             (Sseq [
               Sexpr (Eassign (Emember true k_expr (field_name.Id "unsat"%pstring) false Tbool)
                              (Ebool true) Tbool);
               Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                 (field_name.Id "perm_unsat"%pstring) false Tbool)
                              (Ebool true) Tbool);
               Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                 (field_name.Id "has_constraint"%pstring) false Tbool)
                              (Ebool false) Tbool);
               Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                 (field_name.Id "unsat_constraint"%pstring) false Tbool)
                              (Ebool false) Tbool);
               Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                 (field_name.Id "constrain_sz"%pstring) false Tint)
                              (Eint 0 Tint) Tint);
               Sreturn (Some (Eint 20 Tint))])
             Sskip;
           Sexpr (Emember_call true
             (inl (fn_inc_analyze_shrink, Direct,
                   Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint])))
             (Ethis (Tptr (Tnamed inc_cls)))
             [Ecast Cl2r (Evar confl_nm Tint)]);
           Sif None None
             (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                            (field_name.Id "assump_conflict"%pstring) false Tbool))
             (Sseq [
               Sexpr (Emember_call true
                 (inl (fn_backtrack, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint])))
                 k_expr [Eint 0 Tint]);
               Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                 (field_name.Id "assump_level"%pstring) false Tint)
                              (Eint 0 Tint) Tint);
               Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                 (field_name.Id "has_constraint"%pstring) false Tbool)
                              (Ebool false) Tbool);
               Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                 (field_name.Id "unsat_constraint"%pstring) false Tbool)
                              (Ebool false) Tbool);
               Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                 (field_name.Id "constrain_sz"%pstring) false Tint)
                              (Eint 0 Tint) Tint);
               Sreturn (Some (Eint 20 Tint))])
             Sskip;
           Sdecl [Dvar ku_nm Tbool
             (Some (Ecast Cl2r (Emember true k_expr (field_name.Id "unsat"%pstring) false Tbool)))];
           Sif None None
             (Ecast Cl2r (Evar ku_nm Tbool))
             (Sseq [
               Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                 (field_name.Id "perm_unsat"%pstring) false Tbool)
                              (Ebool true) Tbool);
               Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                 (field_name.Id "has_constraint"%pstring) false Tbool)
                              (Ebool false) Tbool);
               Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                 (field_name.Id "unsat_constraint"%pstring) false Tbool)
                              (Ebool false) Tbool);
               Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                 (field_name.Id "constrain_sz"%pstring) false Tint)
                              (Eint 0 Tint) Tint);
               Sreturn (Some (Eint 20 Tint))])
             Sskip] K.
  Proof.
    intros Hne_cl Hne_ku Hth Hlc Hrty Hpu0 Hac0 Hnu0 Hcid Hg0 Hall N HA Hco Hfc0 Hff0 Hfr Hret.
    iIntros "(#Hmod & [(Hst & (Hk & Hvc & Hpu & Hac & Hal) & Horig & Hprot & Hqry & Hscr & (Hkst & (Hm & Hku & Hl & Hc_r) & Hkd_r)) %Hact0] & Hconfl & HQ & HRf & Hnorm)".
    pose proof (kinv_core _ _ (iai_kernel _ _ _ _ Hact0)) as Hcwf0.
    pose proof (cwf_vars_bnd _ _ Hcwf0) as HN_b; fold N in HN_b.
    pose proof (cwf_lvl_bnd _ _ Hcwf0) as Hlvl_b; fold N in Hlvl_b.
    set (clvl := idt0.(id_kd).(kd_core).(kc_level)) in *.
    assert (Hib_clvl : int_bound clvl) by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
    iStep (wp_decl_k_field_int ρ clvl_nm "level"%pstring) with "Hk Hst Hkst Hl";
      [exact Hth |]; iIntros (clvl_p) "Hk Hst Hkst Hl Hclvl".
    set (ρ1 := Rbind clvl_nm clvl_p ρ).
    set (K1 := Kdel_int clvl_p K).
    assert (Hloc_cl : _local ρ1 clvl_nm = clvl_p)
      by (unfold ρ1, _local; cbn [get_location]; rewrite decide_True //).
    assert (Hloc_c1 : _local ρ1 confl_nm = confl_p)
      by (exact (local_Rbind_ne ρ clvl_nm confl_nm clvl_p confl_p (not_eq_sym Hne_cl) Hlc)).
    assert (Hret1 : forall rp : ptr,
      clvl_p |-> primR Tint 1$m (Vint clvl) **
      confl_p |-> primR Tint 1$m (Vint confl_cid) ** Rframe ** Q rp
      |-- K1 (ReturnVal rp)).
    { intros rp; iIntros "(Hclvl & Hconfl & HRf & HQp)".
      iApply (Kdel_int_elim clvl_p clvl); [exact Logic.I | iFrame "Hclvl"].
      iApply Hret; iFrame "Hconfl HRf HQp". }
    iStep (wp_block_if_then_r inc_tu ρ1 _ _ _ K1 (bool_decide (clvl = 0))
              (clvl_p |-> primR Tint 1$m (Vint clvl)))
      with "Hclvl";
      [intros ?; apply wp_cmp_local_const; [exact Hloc_cl | exact Hib_clvl | exact int_bound_0 | reflexivity] |].
    iSplit.
    - iIntros (Hlvl0_b) "Hclvl". apply bool_decide_eq_true_1 in Hlvl0_b.
      iApply (isp_wp_lvl0_conflict_ret20_active ρ1 _ this F_Added C_pending CB_pending
                A_cur C_opt frozen_fn idt0 confl_cid Q
                (clvl_p |-> primR Tint 1$m (Vint clvl) ** confl_p |-> primR Tint 1$m (Vint confl_cid) ** Rframe)
                Hth Hrty Hpu0 Hnu0 Hlvl0_b Hcid Hg0 Hall HA Hfc0 Hff0 Hfr
                with "[Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hku Hl Hc_r Hkd_r $HQ $Hclvl $Hconfl $HRf]").
      + intros rp; iIntros "((Hclvl & Hconfl & HRf) & HQp)".
        iApply Kseq_elim_ret_val; iApply Hret1; iFrame "Hclvl Hconfl HRf HQp".
      + unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; iFrame; iPureIntro; exact Hact0.
    - iIntros (_) "Hclvl".
      iAssert (inc_activeR this 1 F_Added C_pending CB_pending idt0)
        with "[Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hku Hl Hc_r Hkd_r]" as "Hact0";
        [unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; iFrame; iPureIntro; exact Hact0|].
      iStep (isp_wp_stmt_inc_analyze_shrink ρ1 confl_nm _ K1 this confl_p 1
                F_Added C_pending CB_pending idt0 confl_cid)
        with "Hmod Hact0 Hconfl";
        [exact Hth | exact Hloc_c1 | exact Hpu0 | exact Hac0 | exact Hnu0 | exact Hcid | exact Hg0 | exact Hall |].
      iIntros (idt1 (Hmv1 & Hkp1 & Hvc1 & Ho1 & Hp1 & Hcases))
        "[(Hst & (Hk & Hvc & Hpu & Hac & Hal) & Horig & Hprot & Hqry & Hscr & (Hkst & (Hm & Hku & Hc_r) & Hkd_r)) %Hact1] Hconfl".
      iStep (wp_block_if_then_r inc_tu ρ1 _ _ _ K1 idt1.(id_ctrl).(ic_assump_conflict)
                (this ,, _field (Field inc_cls (field_name.Id "assump_conflict"%pstring))
                   |-> primR Tbool 1$m (Vbool idt1.(id_ctrl).(ic_assump_conflict)) **
                 this |-> structR inc_cls 1$m))
        with "Hac Hst";
        [intros ?; apply (wp_op_field_bool_only inc_tu _ inc_cls "assump_conflict"%pstring false); exact Hth |].
      iSplit.
      + iIntros (Hac1_t) "[Hac Hst]".
        assert (Hpost20_ac :
          inc_solve_post_state F_Added A_cur C_opt 20
            (model_of_ext idt1.(id_kd).(kd_core).(kc_max_var) idt1.(id_kd).(kd_ext))
            (failed_fn_of idt1.(id_kd).(kd_core).(kc_max_var) idt1.(id_query))
            idt1.(id_query).(iq_failed_con) /\
          assump_list_of idt1.(id_query) = A_cur).
        { rewrite Hmv1.
          destruct Hcases as [(Hpu1 & _ & _ & _ & Hq1 & Huns_add) |
                             [(Hpu1 & Hnu1 & _ & HA1 & Hco1 & Hfc1 & Hf_sub & [C_core [Hincl [Hf_sup Huns_irr]]]) |
                              (_ & Hac1_f & _)]].
          - rewrite Hq1 Hfc0; split; [|exact HA].
            exact (permanent_unsat_post_sound F_Added A_cur C_opt _ _ Huns_add Hff0).
          - rewrite Hfc1 Hfc0 HA in HA1, Hf_sub, Hincl |- *; split; [|exact HA1].
            pose proof (active_assump_core_post_sound F_Added C_pending CB_pending idt1 C_core
                          (model_of_ext N idt1.(id_kd).(kd_ext))
                          (failed_fn_of N idt1.(id_query))
                          Hact1 Hpu1 Hnu1
                          (ltac:(rewrite HA1; exact Hf_sub))
                          (ltac:(rewrite HA1; exact Hincl))
                          Hf_sup
                          Huns_irr) as Hp20.
            cbv zeta in Hp20; rewrite HA1 Hco1 Hco in Hp20; exact Hp20.
          - congruence. }
        destruct Hpost20_ac as [Hp20_ac HA1_eq].
        iApply (isp_wp_bt0_clear_con_ret20_core ρ1 _ this F_Added C_pending CB_pending
                  A_cur C_opt frozen_fn idt1 Q
                  (clvl_p |-> primR Tint 1$m (Vint clvl) ** confl_p |-> primR Tint 1$m (Vint confl_cid) ** Rframe)
                  Hth Hrty HA1_eq
                  (ltac:(rewrite Hmv1 Hp1; exact Hfr))
                  Hp20_ac
                  with "[$Hmod Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hku Hc_r Hkd_r $HQ $Hclvl $Hconfl $HRf]").
        * intros rp; iIntros "((Hclvl & Hconfl & HRf) & HQp)".
          iApply Kseq_elim_ret_val; iApply Hret1; iFrame "Hclvl Hconfl HRf HQp".
        * unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; iFrame; iPureIntro; exact Hact1.
      + iIntros (Hac1_f) "[Hac Hst]".
        iStep (wp_decl_k_field_bool ρ1 ku_nm "unsat"%pstring) with "Hk Hst Hkst Hku";
          [exact Hth |]; iIntros (ku_p) "Hk Hst Hkst Hku Hku_l".
        set (ρ2 := Rbind ku_nm ku_p ρ1).
        set (K2 := Kdel_bool ku_p K1).
        assert (Hloc_ku : _local ρ2 ku_nm = ku_p)
          by (unfold ρ2, _local; cbn [get_location]; rewrite decide_True //).
        iStep (wp_block_if_then_r inc_tu ρ2 _ _ [] K2 idt1.(id_kd).(kd_core).(kc_unsat)
                  (ku_p |-> primR Tbool 1$m (Vbool idt1.(id_kd).(kd_core).(kc_unsat))))
          with "Hku_l";
          [intros ?; apply wp_op_local_bool_only; exact Hloc_ku |].
        iSplit.
        * iIntros (Hku1_t) "Hku_l".
          destruct Hcases as [(_ & _ & _ & _ & Hq1 & _) | [(_ & Hnu1 & _) | (_ & _ & Hnu1 & _)]];
            [|congruence | congruence].
          iApply (isp_wp_perm_unsat_clear_con_ret20_active ρ2 _ this F_Added C_pending CB_pending
                    A_cur C_opt frozen_fn idt1 Q
                    (ku_p |-> primR Tbool 1$m (Vbool idt1.(id_kd).(kd_core).(kc_unsat)) **
                     clvl_p |-> primR Tint 1$m (Vint clvl) **
                     confl_p |-> primR Tint 1$m (Vint confl_cid) ** Rframe)
                    Hth Hrty Hku1_t
                    (ltac:(rewrite Hq1; exact HA))
                    (ltac:(rewrite Hq1; exact Hfc0))
                    (ltac:(rewrite Hmv1 Hq1; exact Hff0))
                    (ltac:(rewrite Hmv1 Hp1; exact Hfr))
                    with "[Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hku Hc_r Hkd_r $HQ $Hku_l $Hclvl $Hconfl $HRf]").
          -- intros rp; iIntros "((Hku_l & Hclvl & Hconfl & HRf) & HQp)".
             iApply Kseq_elim_ret_val.
             iApply (Kdel_bool_elim ku_p _); [exact Logic.I | iFrame "Hku_l"].
             iApply Hret1; iFrame "Hclvl Hconfl HRf HQp".
          -- unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; iFrame; iPureIntro; exact Hact1.
        * iIntros (Hku1_f) "Hku_l".
          destruct Hcases as [(_ & Hku_bad & _) | [(_ & _ & Hac_bad & _) | (Hpu1_f & _ & _ & Hq1 & Hfuel1)]];
            [congruence | congruence |].
          iApply wp_block_nil.
          iApply (Kdel_bool_elim ku_p _); [exact Logic.I | iFrame "Hku_l"].
          iApply (Kdel_int_elim clvl_p clvl); [exact Logic.I | iFrame "Hclvl"].
          iApply ("Hnorm" $! idt1
                    with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hku Hc_r Hkd_r] Hconfl HQ HRf").
          -- exact (conj Hmv1 (conj Hpu1_f (conj Hac1_f (conj Hku1_f (conj Hq1 (conj Hp1 Hfuel1)))))).
          -- unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; iFrame; iPureIntro; exact Hact1.
  Qed.

  (** Helper 7: `[int bad_nm = k->find_falsified_clause(); if (bad_nm >= 0) { Helper 6 } else { Helper 5 }]` *)
  Lemma isp_wp_check_sat_or_conflict (ρ : region)
      (bad_nm clvl_nm ku_nm : ident) (K : Kpred)
      (this : ptr)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (A_cur : list SatModel.lit) (C_opt : option SatModel.clause)
      (frozen_fn : SatModel.var -> bool)
      (idt0 : IncData) (Q : ptr -> epred) (Rframe : mpred) :
    bad_nm <> clvl_nm ->
    bad_nm <> ku_nm ->
    _this ρ = this ->
    get_return_type ρ = Tint ->
    idt0.(id_ctrl).(ic_perm_unsat) = false ->
    idt0.(id_ctrl).(ic_assump_conflict) = false ->
    idt0.(id_kd).(kd_core).(kc_unsat) = false ->
    (idt0.(id_query).(iq_has_constraint) = true ->
     idt0.(id_query).(iq_unsat_constraint) = false) ->
    let c0 := idt0.(id_kd).(kd_core) in
    let N := c0.(kc_max_var) in
    c0.(kc_trail_sz) + c0.(kc_eliminated_vars) = N ->
    (forall a : Z, In a (assump_list_of idt0.(id_query)) -> assign_of_core c0 a = 1) ->
    (idt0.(id_query).(iq_has_constraint) = true ->
     exists cl : Z,
       In cl (take (Z.to_nat idt0.(id_query).(iq_csz)) idt0.(id_query).(l_cbuf)) /\
       assign_of_core c0 cl = 1) ->
    assump_list_of idt0.(id_query) = A_cur ->
    opt_constraint_of idt0.(id_query) = C_opt ->
    idt0.(id_query).(iq_failed_con) = false ->
    (forall l : Z, failed_fn_of N idt0.(id_query) l = false) ->
    (forall v : Z, frozen_fn_of N idt0.(id_prot) v = frozen_fn v) ->
    (forall rp : ptr, Rframe ** Q rp |-- K (ReturnVal rp)) ->
    denoteModule inc_tu **
    inc_activeR this 1 F_Added C_pending CB_pending idt0 **
    inc_solve_post_wand this F_Added C_pending CB_pending A_cur C_opt frozen_fn Q **
    Rframe **
    (Forall idt' : IncData,
       [| idt'.(id_kd).(kd_core).(kc_max_var) = N /\
          idt'.(id_ctrl).(ic_perm_unsat) = false /\
          idt'.(id_ctrl).(ic_assump_conflict) = false /\
          idt'.(id_kd).(kd_core).(kc_unsat) = false /\
          idt'.(id_query) = idt0.(id_query) /\
          idt'.(id_prot)  = idt0.(id_prot) /\
          (kernel_solver_fuel idt'.(id_kd) < kernel_solver_fuel idt0.(id_kd))%nat |] -*
       inc_activeR this 1 F_Added C_pending CB_pending idt' -*
       inc_solve_post_wand this F_Added C_pending CB_pending A_cur C_opt frozen_fn Q -*
       Rframe -*
       K Normal)
    |-- wp_block inc_tu ρ
          [Sdecl [Dvar bad_nm Tint
             (Some (Emember_call true
               (inl (fn_find_falsified_clause, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [])))
               k_expr []))];
           Sif None None
             (Ebinop Bge (Ecast Cl2r (Evar bad_nm Tint)) (Eint 0 Tint) Tbool)
             (Sseq [
               Sdecl [Dvar clvl_nm Tint
                 (Some (Ecast Cl2r (Emember true k_expr (field_name.Id "level"%pstring) false Tint)))];
               Sif None None
                 (Ebinop Beq (Ecast Cl2r (Evar clvl_nm Tint)) (Eint 0 Tint) Tbool)
                 (Sseq [
                   Sexpr (Eassign (Emember true k_expr (field_name.Id "unsat"%pstring) false Tbool)
                                  (Ebool true) Tbool);
                   Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                     (field_name.Id "perm_unsat"%pstring) false Tbool)
                                  (Ebool true) Tbool);
                   Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                     (field_name.Id "has_constraint"%pstring) false Tbool)
                                  (Ebool false) Tbool);
                   Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                     (field_name.Id "unsat_constraint"%pstring) false Tbool)
                                  (Ebool false) Tbool);
                   Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                     (field_name.Id "constrain_sz"%pstring) false Tint)
                                  (Eint 0 Tint) Tint);
                   Sreturn (Some (Eint 20 Tint))])
                 Sskip;
               Sexpr (Emember_call true
                 (inl (fn_inc_analyze_shrink, Direct,
                       Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint])))
                 (Ethis (Tptr (Tnamed inc_cls)))
                 [Ecast Cl2r (Evar bad_nm Tint)]);
               Sif None None
                 (Ecast Cl2r (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                (field_name.Id "assump_conflict"%pstring) false Tbool))
                 (Sseq [
                   Sexpr (Emember_call true
                     (inl (fn_backtrack, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint])))
                     k_expr [Eint 0 Tint]);
                   Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                     (field_name.Id "assump_level"%pstring) false Tint)
                                  (Eint 0 Tint) Tint);
                   Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                     (field_name.Id "has_constraint"%pstring) false Tbool)
                                  (Ebool false) Tbool);
                   Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                     (field_name.Id "unsat_constraint"%pstring) false Tbool)
                                  (Ebool false) Tbool);
                   Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                     (field_name.Id "constrain_sz"%pstring) false Tint)
                                  (Eint 0 Tint) Tint);
                   Sreturn (Some (Eint 20 Tint))])
                 Sskip;
               Sdecl [Dvar ku_nm Tbool
                 (Some (Ecast Cl2r (Emember true k_expr (field_name.Id "unsat"%pstring) false Tbool)))];
               Sif None None
                 (Ecast Cl2r (Evar ku_nm Tbool))
                 (Sseq [
                   Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                     (field_name.Id "perm_unsat"%pstring) false Tbool)
                                  (Ebool true) Tbool);
                   Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                     (field_name.Id "has_constraint"%pstring) false Tbool)
                                  (Ebool false) Tbool);
                   Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                     (field_name.Id "unsat_constraint"%pstring) false Tbool)
                                  (Ebool false) Tbool);
                   Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                     (field_name.Id "constrain_sz"%pstring) false Tint)
                                  (Eint 0 Tint) Tint);
                   Sreturn (Some (Eint 20 Tint))])
                 Sskip])
             (Sseq [
               Sexpr (Emember_call true
                 (inl (fn_extend_model, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [])))
                 k_expr []);
               Sdecl [Dvar clvl_nm Tint
                 (Some (Ecast Cl2r (Emember true k_expr (field_name.Id "level"%pstring) false Tint)))];
               Sif None None
                 (Ebinop Bgt (Ecast Cl2r (Evar clvl_nm Tint)) (Eint 0 Tint) Tbool)
                 (Sseq [Sexpr (Emember_call true
                   (inl (fn_backtrack, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tvoid [Tint])))
                   k_expr [Eint 0 Tint])])
                 Sskip;
               Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                 (field_name.Id "assump_level"%pstring) false Tint)
                              (Eint 0 Tint) Tint);
               Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                 (field_name.Id "has_constraint"%pstring) false Tbool)
                              (Ebool false) Tbool);
               Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                 (field_name.Id "unsat_constraint"%pstring) false Tbool)
                              (Ebool false) Tbool);
               Sexpr (Eassign (Emember true (Ethis (Tptr (Tnamed inc_cls)))
                                 (field_name.Id "constrain_sz"%pstring) false Tint)
                              (Eint 0 Tint) Tint);
               Sreturn (Some (Eint 10 Tint))])] K.
  Proof.
    intros Hne_cl Hne_ku Hth Hrty Hpu0 Hac0 Hnu0 Hcon_nu c0 N Hsum Hass1 Hcon1 HA Hco Hfc0 Hff0 Hfr Hret.
    iIntros "(#Hmod & [(Hst & (Hk & Hctrl_r) & Horig & Hprot & Hqry & Hscr & (Hkst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext)) %Hact0] & HQ & HRf & Hnorm)".
    pose proof (iai_kernel _ _ _ _ Hact0) as Hkinv0.
    pose proof (kinv_core _ _ Hkinv0) as Hcwf0.
    pose proof (kinv_db _ _ Hkinv0) as Hdbwf0.
    iStep (wp_decl_k_find_falsified ρ bad_nm _ K this idt0.(id_ctrl).(ic_kp) 1 1 1 1 1
              idt0.(id_kd).(kd_core) idt0.(id_kd).(kd_db))
      with "Hmod Hk Hst Hkst Hcore Hdb";
      [exact Hth | exact Hcwf0 | exact Hdbwf0 |].
    iIntros (bad_p bad Hbad_or) "Hk Hst Hkst Hcore Hdb Hbad".
    iDestruct (KernelProof.primR_int_bound bad_p _ bad with "Hbad") as "[Hbad %Hib_bad]".
    set (ρ_b := Rbind bad_nm bad_p ρ).
    set (K_b := Kdel_int bad_p K).
    assert (Hloc_bad : _local ρ_b bad_nm = bad_p)
      by (unfold ρ_b, _local; cbn [get_location]; rewrite decide_True //).
    iAssert (inc_activeR this 1 F_Added C_pending CB_pending idt0)
      with "[Hst Hk Hctrl_r Horig Hprot Hqry Hscr Hkst Hcore Hheur Hdb Hwatch Hocc Hext]" as "Hact0";
      [unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR; iFrame; iPureIntro; exact Hact0|].
    iStep (wp_block_if_seq_r inc_tu ρ_b _ _ _ [] K_b (bool_decide (bad >= 0))
              (bad_p |-> primR Tint 1$m (Vint bad)))
      with "Hbad";
      [intros ?; apply wp_cmp_local_const; [exact Hloc_bad | exact Hib_bad | exact int_bound_0 | reflexivity] |].
    iSplit; iIntros (Hbad_ge) "Hbad".
    - apply bool_decide_eq_true_1 in Hbad_ge.
      destruct Hbad_or as [[Hbad_m1 _] | [Hb0 [Hb_lt [Hbg0 Hbm1]]]]; [lia|].
      iApply (isp_wp_conflict_analyze_seq ρ_b bad_nm clvl_nm ku_nm
                (Kseq (wp_block inc_tu ρ_b []) K_b)
                this bad_p F_Added C_pending CB_pending A_cur C_opt frozen_fn idt0 bad Q Rframe
                Hne_cl Hne_ku Hth Hloc_bad Hrty Hpu0 Hac0 Hnu0 (conj Hb0 Hb_lt) Hbg0 Hbm1
                HA Hco Hfc0 Hff0 Hfr
                with "[$Hmod $Hact0 $Hbad $HQ $HRf Hnorm]").
      + intros rp; iIntros "(Hbad & HRf & HQp)".
        iApply Kseq_elim_ret_val.
        iApply (Kdel_int_elim bad_p bad); [exact Logic.I | iFrame "Hbad"].
        iApply Hret; iFrame "HRf HQp".
      + iIntros (idt' Hp') "Hact' Hbad HQ HRf".
        iApply Kseq_elim_normal. iApply wp_block_nil.
        iApply (Kdel_int_elim bad_p bad); [exact Logic.I | iFrame "Hbad"].
        iApply ("Hnorm" $! idt' with "[%] Hact' HQ HRf"); exact Hp'.
    - apply bool_decide_eq_false_1 in Hbad_ge.
      destruct Hbad_or as [[_ Hall_act] | [Hb_pos _]]; [|lia].
      iApply (isp_wp_extend_bt0_ret10 ρ_b clvl_nm (Kseq (wp_block inc_tu ρ_b []) K_b)
                this F_Added C_pending CB_pending A_cur C_opt frozen_fn idt0 Q
                (bad_p |-> primR Tint 1$m (Vint bad) ** Rframe)
                Hth Hrty Hpu0 Hnu0 Hcon_nu Hsum Hall_act Hass1 Hcon1 HA Hco Hfr
                with "[$Hmod $Hact0 $HQ $Hbad $HRf]").
      intros rp; iIntros "([Hbad HRf] & HQp)".
      iApply Kseq_elim_ret_val.
      iApply (Kdel_int_elim bad_p bad); [exact Logic.I | iFrame "Hbad"].
      iApply Hret; iFrame "HRf HQp".
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** *** 4b.3 Master Method Theorem: `IncrementalKernel::solve()`            *)
  (* ------------------------------------------------------------------------ *)

  Theorem wp_inc_solve
      (this : ptr)
      (F_Added : SatModel.cnf) (C_pending CB_pending : SatModel.clause)
      (idt0 : IncData) (Q : ptr -> epred) :
    IncPrepared idt0 ->
    let N0        := idt0.(id_kd).(kd_core).(kc_max_var) in
    let A_cur     := assump_list_of idt0.(id_query) in
    let C_opt     := opt_constraint_of idt0.(id_query) in
    let frozen_fn := frozen_fn_of N0 idt0.(id_prot) in
    inc_idleR this 1 F_Added C_pending CB_pending idt0 **
    inc_solve_post_wand this F_Added C_pending CB_pending A_cur C_opt frozen_fn Q
    |-- wp_method inc_tu m_inc_solve [this] Q.
  Proof.
    intros Hprep0 N0 A_cur C_opt frozen_fn.
    unfold m_inc_solve.
    apply wp_method_block0; [reflexivity|].
    iIntros "(#Hmod & [Hraw0 %Hidle0] & HQ)".
    set (ρ0 := Remp (Some this) None Tint).
    assert (Hret0 : forall rp : ptr, emp ** Q rp |-- Kmeth Q (ReturnVal rp)).
    { intros rp; iIntros "[_ HQp]"; iApply Kmeth_val_ret; iExact "HQp". }
    (* 1. `this->assump_conflict = false; this->failed_con_flag = false; this->clear_failed_flags();` *)
    destruct (idle_reset_solve_flags_preserves_inv F_Added C_pending CB_pending idt0 Hidle0 Hprep0)
      as (Hidle_r0 & Hprep_r0 & HA_r0 & Hco_r0 & Hfc_r0 & Hac_r0).
    set (idt_r0 := idt_reset_solve_flags idt0).
    unfold inc_rawR, incCtrlR, incQueryR.
    iDestruct "Hraw0" as "(Hst & (Hk & Hvc & Hpu & Hac & Hal) & Horig & Hprot & (Hna & Hacap & Hhc & Huc & Hfc & Hcbl & Hcbt & Hcsz & Hq_r) & Hscr & Hkd)".
    iStep (wp_stmt_set_field_bool_const inc_tu ρ0 inc_cls "assump_conflict"%pstring) with "Hac Hst";
      [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hac Hst".
    iStep (wp_stmt_set_field_bool_const inc_tu ρ0 inc_cls "failed_con_flag"%pstring) with "Hfc Hst";
      [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hfc Hst".
    iApply (wp_stmt_inc_mcall0_void ρ0 fn_inc_clear_failed_flags m_inc_clear_failed_flags _ (Kmeth Q)
              this 1
              (incCtrlR this 1 idt_r0.(id_ctrl) ** incOrigR this 1 idt_r0.(id_orig) **
               incProtR this 1 idt_r0.(id_prot) ** incQueryR this 1 idt_r0.(id_query) **
               incScratchR this 1 idt_r0.(id_scratch) **
               kernel_rawR idt_r0.(id_ctrl).(ic_kp) 1 idt_r0.(id_kd))
              (Exists idt1 : IncData,
                 [| idt1.(id_ctrl) = idt_r0.(id_ctrl) /\
                    idt1.(id_orig) = idt_r0.(id_orig) /\
                    idt1.(id_prot) = idt_r0.(id_prot) /\
                    idt1.(id_scratch) = idt_r0.(id_scratch) /\
                    idt1.(id_kd) = idt_r0.(id_kd) /\
                    assump_list_of idt1.(id_query) = A_cur /\
                    opt_constraint_of idt1.(id_query) = C_opt /\
                    idt1.(id_query).(iq_failed_con) = false /\
                    (forall l : Z, failed_fn_of N0 idt1.(id_query) l = false) |] **
                 inc_idleR this 1 F_Added C_pending CB_pending idt1)
              with "[$Hmod $Hst Hk Hvc Hpu Hac Hal Horig Hprot Hna Hacap Hhc Huc Hfc Hcbl Hcbt Hcsz Hq_r Hscr Hkd HQ]");
      [reflexivity | exact m_inc_clear_failed_flags_in_tu | reflexivity | eexists; reflexivity | |].
    { intros Qm; iIntros "(Hst & Hraw_r & HQm)".
      iApply (wp_inc_clear_failed_flags this F_Added C_pending CB_pending idt_r0 Qm
                with "[Hst Hraw_r HQm]").
      iSplitL "Hst Hraw_r"; [unfold inc_idleR, inc_rawR; iFrame; iPureIntro; exact Hidle_r0|].
      iIntros (rp idt1 (Hc1 & Ho1 & Hp1 & Hs1 & Hkd1 & HA1 & Hco1 & Hfc1 & Hff1)) "Hidle1 Hrp".
      iApply ("HQm" with "[Hidle1] Hrp"); iExists idt1; iFrame "Hidle1"; iPureIntro.
      rewrite HA_r0 in HA1; rewrite Hco_r0 in Hco1; rewrite Hfc_r0 in Hfc1.
      exact (conj Hc1 (conj Ho1 (conj Hp1 (conj Hs1 (conj Hkd1 (conj HA1 (conj Hco1 (conj Hfc1 Hff1)))))))). }
    iSplitR "HQ"; [unfold incCtrlR, incQueryR; simpl; iFrame|].
    iIntros "(%idt1 & (%Hc1 & %Ho1 & %Hp1 & %Hs1 & %Hkd1 & %HA1 & %Hco1 & %Hfc1 & %Hff1) & [(Hst & (Hk & Hvc & Hpu & Hac & Hal) & Horig & Hprot & Hqry & Hscr & Hkd) %Hidle1])".
    assert (Hprep1 : IncPrepared idt1)
      by (destruct Hprep_r0; constructor; rewrite ?Ho1 ?Hp1 ?Hkd1; assumption).
    assert (Hac1 : idt1.(id_ctrl).(ic_assump_conflict) = false)
      by (rewrite Hc1; exact Hac_r0).
    assert (Hmv1_0 : idt1.(id_kd).(kd_core).(kc_max_var) = N0)
      by (rewrite Hkd1; reflexivity).
    assert (Hfr1 : forall v : Z, frozen_fn_of N0 idt1.(id_prot) v = frozen_fn v)
      by (intros v; rewrite Hp1; reflexivity).
    (* 2. `if (this->perm_unsat) { has_constraint = false; ... return 20; }` *)
    iStep (wp_block_if_then_r inc_tu ρ0 _ _ _ (Kmeth Q) idt1.(id_ctrl).(ic_perm_unsat)
              (this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring))
                 |-> primR Tbool 1$m (Vbool idt1.(id_ctrl).(ic_perm_unsat)) **
               this |-> structR inc_cls 1$m))
      with "Hpu Hst";
      [intros ?; apply (wp_op_field_bool_only inc_tu _ inc_cls "perm_unsat"%pstring false); reflexivity |].
    iSplit.
    { iIntros (Hpu1_t) "[Hpu Hst]".
      pose proof (proj1 (iii_added_sem _ _ _ _ Hidle1) Hpu1_t) as Huns1.
      pose proof (permanent_unsat_post_sound F_Added A_cur C_opt
                    (model_of_ext N0 idt1.(id_kd).(kd_ext))
                    (failed_fn_of N0 idt1.(id_query)) Huns1 Hff1) as Hpost20_1.
      iApply (isp_wp_clear_con_ret_idle ρ0 20 _ this F_Added C_pending CB_pending
                A_cur C_opt frozen_fn idt1 Q emp
                eq_refl eq_refl (or_intror eq_refl) HA1
                (ltac:(rewrite Hmv1_0; exact Hfr1))
                (ltac:(rewrite Hmv1_0 Hfc1; exact Hpost20_1))
                (fun rp => ltac:(iIntros "[_ HQp]"; iApply Kseq_elim_ret_val; iApply Kmeth_val_ret; iExact "HQp"))
                with "[Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkd $HQ]").
      unfold inc_idleR, inc_rawR, incCtrlR; iFrame; iPureIntro; exact Hidle1. }
    iIntros (Hpu1_f) "[Hpu Hst]".
    (* 3. `if (this->has_constraint) { if (this->unsat_constraint) { failed_con_flag = true; ... return 20; } }` *)
    lazymatch goal with |- _ (wp_block inc_tu _ (_ :: ?ss_after_con) _) => set (ss_rs := ss_after_con) end.
    assert (Hafter_con_chk :
      (idt1.(id_query).(iq_has_constraint) = true ->
       idt1.(id_query).(iq_unsat_constraint) = false) ->
      denoteModule inc_tu **
      inc_idleR this 1 F_Added C_pending CB_pending idt1 **
      inc_solve_post_wand this F_Added C_pending CB_pending A_cur C_opt frozen_fn Q
      |-- wp_block inc_tu ρ0 ss_rs (Kmeth Q)).
    2: {
      iEval (unfold incQueryR) in "Hqry".
      iDestruct "Hqry" as "(Hna & Hacap & Hhc & Huc & Hfc & Hcbl & Hcbt & Hcsz & Hq_r)".
      iStep (wp_block_if_then_r inc_tu ρ0 _ _ ss_rs (Kmeth Q) idt1.(id_query).(iq_has_constraint)
                (this ,, _field (Field inc_cls (field_name.Id "has_constraint"%pstring))
                   |-> primR Tbool 1$m (Vbool idt1.(id_query).(iq_has_constraint)) **
                 this |-> structR inc_cls 1$m))
        with "Hhc Hst";
        [intros ?; apply (wp_op_field_bool_only inc_tu _ inc_cls "has_constraint"%pstring false); reflexivity |].
      iSplit.
      - iIntros (Hhc_t) "[Hhc Hst]".
        iStep (wp_block_if_then_r inc_tu ρ0 _ _ [] (Kseq (wp_block inc_tu ρ0 ss_rs) (Kmeth Q))
                  idt1.(id_query).(iq_unsat_constraint)
                  (this ,, _field (Field inc_cls (field_name.Id "unsat_constraint"%pstring))
                     |-> primR Tbool 1$m (Vbool idt1.(id_query).(iq_unsat_constraint)) **
                   this |-> structR inc_cls 1$m))
          with "Huc Hst";
          [intros ?; apply (wp_op_field_bool_only inc_tu _ inc_cls "unsat_constraint"%pstring false); reflexivity |].
        iSplit.
        + iIntros (Huc_t) "[Huc Hst]".
          assert (HC_empty : C_opt = Some []).
          { rewrite -Hco1; unfold opt_constraint_of; rewrite Hhc_t Huc_t; reflexivity. }
          destruct (idle_clear_con_preserves_inv F_Added C_pending CB_pending idt1 true Hidle1)
            as (Hidle_ec & HA_ec & Hco_ec & Hfc_ec & Hff_ec & Hfr_ec & _).
          set (idt_ec := idt_with_query idt1 (query_clear_constraint idt1.(id_query) true)).
          iStep (wp_stmt_set_field_bool_const inc_tu ρ0 inc_cls "failed_con_flag"%pstring) with "Hfc Hst";
            [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hfc Hst".
          iStep (wp_stmt_set_field_bool_const inc_tu ρ0 inc_cls "has_constraint"%pstring) with "Hhc Hst";
            [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Hhc Hst".
          iStep (wp_stmt_set_field_bool_const inc_tu ρ0 inc_cls "unsat_constraint"%pstring) with "Huc Hst";
            [exact cadical_inc_tu_cpp17 | reflexivity |]; iIntros "Huc Hst".
          iStep (wp_stmt_set_field_const inc_tu ρ0 inc_cls "constrain_sz"%pstring) with "Hcsz Hst";
            [exact cadical_inc_tu_cpp17 | reflexivity | exact int_bound_0 |]; iIntros "Hcsz Hst".
          iApply (isp_wp_block_return_const ρ0 20 [] _ eq_refl (ltac:(unfold int_bound; lia))).
          iIntros (rp) "Hrp".
          iApply Kseq_elim_ret_val; iApply Kseq_elim_ret_val; iApply Kmeth_val_ret.
          iApply ("HQ" $! rp 20 idt_ec
                    with "[%] [Hst Hk Hvc Hpu Hac Hal Horig Hprot Hna Hacap Hhc Huc Hfc Hcbl Hcbt Hcsz Hq_r Hscr Hkd] Hrp").
          * simpl; rewrite Hmv1_0 HC_empty.
            refine (conj (or_intror eq_refl) (conj (eq_trans HA_ec HA1) (conj Hco_ec
                     (conj Hfr1 _)))).
            apply empty_constraint_unsat_post_sound.
            intros l; rewrite -Hmv1_0 (Hff_ec l) Hmv1_0; exact (Hff1 l).
          * unfold inc_idleR, inc_rawR, incCtrlR, incQueryR; simpl; iFrame; iPureIntro; exact Hidle_ec.
        + iIntros (Huc_f) "[Huc Hst]".
          iApply wp_block_nil. iApply Kseq_elim_normal.
          iApply (Hafter_con_chk (fun _ => Huc_f)
                    with "[$Hmod Hst Hk Hvc Hpu Hac Hal Horig Hprot Hna Hacap Hhc Huc Hfc Hcbl Hcbt Hcsz Hq_r Hscr Hkd $HQ]").
          unfold inc_idleR, inc_rawR, incCtrlR, incQueryR; iFrame; iPureIntro; exact Hidle1.
      - iIntros (Hhc_f) "[Hhc Hst]".
        iApply (Hafter_con_chk (fun Hbad => ltac:(congruence))
                  with "[$Hmod Hst Hk Hvc Hpu Hac Hal Horig Hprot Hna Hacap Hhc Huc Hfc Hcbl Hcbt Hcsz Hq_r Hscr Hkd $HQ]").
        unfold inc_idleR, inc_rawR, incCtrlR, incQueryR; iFrame; iPureIntro; exact Hidle1. }
    intros Hcon_ne; unfold ss_rs; clear ss_rs.
    iIntros "(#Hmod & [(Hst & Hraw1_r) %Hidle1'] & HQ)".
    (* 4. `this->restore_and_sync();` *)
    iApply (wp_stmt_inc_mcall0_void ρ0 fn_inc_restore_and_sync m_inc_restore_and_sync _ (Kmeth Q)
              this 1
              (incCtrlR this 1 idt1.(id_ctrl) ** incOrigR this 1 idt1.(id_orig) **
               incProtR this 1 idt1.(id_prot) ** incQueryR this 1 idt1.(id_query) **
               incScratchR this 1 idt1.(id_scratch) **
               kernel_rawR idt1.(id_ctrl).(ic_kp) 1 idt1.(id_kd))
              (Exists idt2 : IncData,
                 [| idt2.(id_kd).(kd_core).(kc_max_var) = N0 /\
                    idt2.(id_kd).(kd_core).(kc_level) = 0 /\
                    idt2.(id_ctrl).(ic_assump_level) = 0 /\
                    idt2.(id_ctrl).(ic_assump_conflict) = false /\
                    idt2.(id_prot).(l_frozen) = idt1.(id_prot).(l_frozen) /\
                    idt2.(id_query) = idt1.(id_query) /\
                    ((idt2.(id_ctrl).(ic_perm_unsat) = true /\
                      idt2.(id_kd).(kd_core).(kc_unsat) = true /\
                      IncIdleInv F_Added C_pending CB_pending idt2) \/
                     (idt2.(id_ctrl).(ic_perm_unsat) = false /\
                      idt2.(id_kd).(kd_core).(kc_unsat) = false /\
                      IncActiveInv F_Added C_pending CB_pending idt2)) |] **
                 inc_rawR this 1 idt2)
              with "[$Hmod $Hst $Hraw1_r HQ]");
      [reflexivity | exact m_inc_restore_and_sync_in_tu | reflexivity | eexists; reflexivity | |].
    { intros Qm; iIntros "(Hst & Hraw1_r & HQm)".
      iApply (wp_inc_restore_and_sync this F_Added C_pending CB_pending idt1 Qm Hprep1 Hcon_ne
                with "[Hst Hraw1_r HQm]").
      iSplitL "Hst Hraw1_r"; [unfold inc_idleR, inc_rawR; iFrame; iPureIntro; exact Hidle1|].
      iIntros (rp idt2 Hp2) "Hraw2 Hrp".
      destruct Hp2 as (Hm2 & Hl2 & Hal2 & _ & _ & Hac2 & _ & _ & _ & _ & _ & _ & _ & _ & Hfz2 & Hq2 & _ & Hor2).
      iApply ("HQm" with "[Hraw2] Hrp"); iExists idt2; iFrame "Hraw2"; iPureIntro.
      exact (conj (eq_trans Hm2 Hmv1_0) (conj Hl2 (conj Hal2
               (conj (eq_trans Hac2 Hac1) (conj Hfz2 (conj Hq2 Hor2)))))). }
    iIntros "(%idt2 & (%Hmv2 & %Hlvl2 & %Hal2 & %Hac2 & %Hfz2 & %Hq2 & %Hor2) & Hraw2)".
    assert (Hfr2 : forall v : Z, frozen_fn_of N0 idt2.(id_prot) v = frozen_fn v)
      by (intros v; unfold frozen_fn_of; rewrite Hfz2; exact (Hfr1 v)).
    unfold inc_rawR, incCtrlR, kernel_rawR, coreR.
    iDestruct "Hraw2" as "(Hst & (Hk & Hvc & Hpu & Hac & Hal) & Horig & Hprot & Hqry & Hscr & (Hkst & (Hm & Hku & Hc_r) & Hkd_r))".
    (* 5. `if (this->perm_unsat) { has_constraint = false; ... return 20; }` *)
    iStep (wp_block_if_then_r inc_tu ρ0 _ _ _ (Kmeth Q) idt2.(id_ctrl).(ic_perm_unsat)
              (this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring))
                 |-> primR Tbool 1$m (Vbool idt2.(id_ctrl).(ic_perm_unsat)) **
               this |-> structR inc_cls 1$m))
      with "Hpu Hst";
      [intros ?; apply (wp_op_field_bool_only inc_tu _ inc_cls "perm_unsat"%pstring false); reflexivity |].
    iSplit.
    { iIntros (Hpu2_t) "[Hpu Hst]".
      destruct Hor2 as [(_ & _ & Hidle2) | (Hbad & _)]; [|congruence].
      pose proof (proj1 (iii_added_sem _ _ _ _ Hidle2) Hpu2_t) as Huns2.
      pose proof (permanent_unsat_post_sound F_Added A_cur C_opt
                    (model_of_ext N0 idt2.(id_kd).(kd_ext))
                    (failed_fn_of N0 idt2.(id_query)) Huns2
                    (ltac:(rewrite Hq2; exact Hff1))) as Hpost20_2.
      iApply (isp_wp_clear_con_ret_idle ρ0 20 _ this F_Added C_pending CB_pending
                A_cur C_opt frozen_fn idt2 Q emp
                eq_refl eq_refl (or_intror eq_refl)
                (ltac:(rewrite Hq2; exact HA1))
                (ltac:(rewrite Hmv2; exact Hfr2))
                (ltac:(rewrite Hmv2 Hq2 Hfc1; apply permanent_unsat_post_sound;
                       [exact Huns2 | exact Hff1]))
                (fun rp => ltac:(iIntros "[_ HQp]"; iApply Kseq_elim_ret_val; iApply Kmeth_val_ret; iExact "HQp"))
                with "[Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hku Hc_r Hkd_r $HQ]").
      unfold inc_idleR, inc_rawR, incCtrlR, kernel_rawR, coreR; iFrame; iPureIntro; exact Hidle2. }
    iIntros (Hpu2_f) "[Hpu Hst]".
    destruct Hor2 as [(Hbad & _) | (_ & Hku2_f & Hact2)]; [congruence|].
    (* 6. `bool ku0 = k->unsat; if (ku0) { ... }` (`ku0 = false`!) *)
    iStep (wp_decl_k_field_bool ρ0 "ku0"%pstring "unsat"%pstring) with "Hk Hst Hkst Hku";
      [reflexivity|]; iIntros (ku0_p) "Hk Hst Hkst Hku Hku0".
    set (ρ_k0 := Rbind "ku0"%pstring ku0_p ρ0).
    set (K_k0 := Kdel_bool ku0_p (Kmeth Q)).
    iStep (wp_block_if_then_r inc_tu ρ_k0 _ _ _ K_k0 idt2.(id_kd).(kd_core).(kc_unsat)
              (ku0_p |-> primR Tbool 1$m (Vbool idt2.(id_kd).(kd_core).(kc_unsat))))
      with "Hku0";
      [intros ?; apply wp_op_local_bool_only; reflexivity |].
    iSplit; [iIntros (Hbad); exfalso; congruence | iIntros (_) "Hku0"].
    (* 7. `this->preprocess_full();` *)
    iApply (wp_stmt_inc_mcall0_void ρ_k0 fn_inc_preprocess_full m_inc_preprocess_full _ K_k0
              this 1
              (incCtrlR this 1 idt2.(id_ctrl) ** incOrigR this 1 idt2.(id_orig) **
               incProtR this 1 idt2.(id_prot) ** incQueryR this 1 idt2.(id_query) **
               incScratchR this 1 idt2.(id_scratch) **
               kernel_rawR idt2.(id_ctrl).(ic_kp) 1 idt2.(id_kd))
              (Exists idt3 : IncData,
                 [| IncOrchPost idt2 idt3 |] **
                 inc_activeR this 1 F_Added C_pending CB_pending idt3)
              with "[$Hmod $Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hku Hc_r Hkd_r Hku0 HQ]");
      [reflexivity | exact m_inc_preprocess_full_in_tu | reflexivity | eexists; reflexivity | |].
    { intros Qm; iIntros "(Hst & Hraw2_r & HQm)".
      iApply (wp_inc_preprocess_full this F_Added C_pending CB_pending idt2 Qm
                with "[Hst Hraw2_r HQm]").
      iSplitL "Hst Hraw2_r"; [unfold inc_activeR, inc_rawR; iFrame; iPureIntro; exact Hact2|].
      iIntros (rp idt3 Ho3) "Hact3 Hrp".
      iApply ("HQm" with "[Hact3] Hrp"); iExists idt3; iFrame "Hact3"; iPureIntro; exact Ho3. }
    iSplitR "Hku0 HQ"; [unfold incCtrlR, kernel_rawR, coreR; iFrame|].
    iIntros "(%idt3 & %Ho3 & [(Hst & (Hk & Hvc & Hpu & Hac & Hal) & Horig & Hprot & Hqry & Hscr & (Hkst & (Hm & Hku & Hc_r) & Hkd_r)) %Hact3])".
    destruct Ho3 as (Hm3 & _ & _ & Hac3 & _ & Hq3 & _ & _ & Hfz3 & _ & _ & _ & Hnu3).
    assert (Hmv3 : idt3.(id_kd).(kd_core).(kc_max_var) = N0) by exact (eq_trans Hm3 Hmv2).
    assert (Hq3_1 : idt3.(id_query) = idt1.(id_query)) by exact (eq_trans Hq3 Hq2).
    assert (Hfr3 : forall v : Z, frozen_fn_of N0 idt3.(id_prot) v = frozen_fn v)
      by (intros v; unfold frozen_fn_of; rewrite Hfz3; exact (Hfr2 v)).
    (* 8. `bool ku1 = k->unsat; if (ku1) { perm_unsat = true; ... return 20; }` *)
    iStep (wp_decl_k_field_bool ρ_k0 "ku1"%pstring "unsat"%pstring) with "Hk Hst Hkst Hku";
      [reflexivity|]; iIntros (ku1_p) "Hk Hst Hkst Hku Hku1".
    set (ρ_k1 := Rbind "ku1"%pstring ku1_p ρ_k0).
    set (K_k1 := Kdel_bool ku1_p K_k0).
    iStep (wp_block_if_then_r inc_tu ρ_k1 _ _ _ K_k1 idt3.(id_kd).(kd_core).(kc_unsat)
              (ku1_p |-> primR Tbool 1$m (Vbool idt3.(id_kd).(kd_core).(kc_unsat))))
      with "Hku1";
      [intros ?; apply wp_op_local_bool_only; reflexivity |].
    iSplit.
    { iIntros (Hku3_t) "Hku1".
      iApply (isp_wp_perm_unsat_clear_con_ret20_active ρ_k1 _ this F_Added C_pending CB_pending
                A_cur C_opt frozen_fn idt3 Q
                (ku1_p |-> primR Tbool 1$m (Vbool idt3.(id_kd).(kd_core).(kc_unsat)) **
                 ku0_p |-> primR Tbool 1$m (Vbool idt2.(id_kd).(kd_core).(kc_unsat)))
                eq_refl eq_refl Hku3_t
                (ltac:(rewrite Hq3_1; exact HA1))
                (ltac:(rewrite Hq3_1; exact Hfc1))
                (ltac:(rewrite Hmv3 Hq3_1; exact Hff1))
                (ltac:(rewrite Hmv3; exact Hfr3))
                with "[Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hku Hc_r Hkd_r $HQ $Hku1 $Hku0]").
      - intros rp; iIntros "([Hku1 Hku0] & HQp)".
        iApply Kseq_elim_ret_val.
        iApply (Kdel_bool_elim ku1_p _); [exact Logic.I | iFrame "Hku1"].
        iApply (Kdel_bool_elim ku0_p _); [exact Logic.I | iFrame "Hku0"].
        iApply Kmeth_val_ret; iExact "HQp".
      - unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; iFrame; iPureIntro; exact Hact3. }
    iIntros (Hku3_f) "Hku1".
    destruct (Hnu3 Hku3_f) as (Hpu3_f & Hlvl3_0 & Hal3_0).
    assert (Hac3_f : idt3.(id_ctrl).(ic_assump_conflict) = false) by exact (eq_trans Hac3 Hac2).
    (* 9. `int lres = this->lucky_phases(); if (lres == 10) { ... return 10; }` *)
    iApply (wp_decl_inc_mcall0_int ρ_k1 "lres"%pstring fn_inc_lucky_phases m_inc_lucky_phases _ K_k1
              this
              (incCtrlR this 1 idt3.(id_ctrl) ** incOrigR this 1 idt3.(id_orig) **
               incProtR this 1 idt3.(id_prot) ** incQueryR this 1 idt3.(id_query) **
               incScratchR this 1 idt3.(id_scratch) **
               kernel_rawR idt3.(id_ctrl).(ic_kp) 1 idt3.(id_kd))
              (fun lres => Exists idt4 : IncData,
                 [| (lres = 0 \/ lres = 10) /\
                    idt4.(id_prot)  = idt3.(id_prot) /\
                    idt4.(id_query) = idt1.(id_query) /\
                    idt4.(id_kd).(kd_core).(kc_max_var) = N0 /\
                    idt4.(id_ctrl).(ic_perm_unsat) = false /\
                    idt4.(id_ctrl).(ic_assump_conflict) = false /\
                    idt4.(id_kd).(kd_core).(kc_unsat) = false /\
                    idt4.(id_kd).(kd_core).(kc_level) = 0 /\
                    idt4.(id_ctrl).(ic_assump_level) = 0 /\
                    (lres = 10 ->
                     inc_solve_post_state F_Added A_cur C_opt 10
                       (model_of_ext N0 idt4.(id_kd).(kd_ext))
                       (failed_fn_of N0 idt4.(id_query))
                       idt4.(id_query).(iq_failed_con)) |] **
                 inc_activeR this 1 F_Added C_pending CB_pending idt4)
              with "[$Hmod $Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hku Hc_r Hkd_r Hku1 Hku0 HQ]");
      [reflexivity | exact m_inc_lucky_phases_in_tu | reflexivity | eexists; reflexivity | |].
    { intros Qm; iIntros "(Hst & Hraw3_r & HQm)".
      iApply (wp_inc_lucky_phases this F_Added C_pending CB_pending idt3 Qm (fun _ => Hal3_0)
                with "[Hst Hraw3_r HQm]").
      iSplitL "Hst Hraw3_r"; [unfold inc_activeR, inc_rawR; iFrame; iPureIntro; exact Hact3|].
      iIntros (rp lres idt4 Hp4) "Hact4 Hrp".
      destruct Hp4 as (Hl_or & _ & Hp4_p & Hq4 & _ & Hmv4 & Hpu4 & Hac4 & Hku4 & Hnu4_l & _ & H10_4).
      destruct (Hnu4_l Hku3_f) as [Hlvl4 Hal4].
      iApply ("HQm" $! rp lres with "[Hact4] Hrp"); iExists idt4; iFrame "Hact4"; iPureIntro.
      refine (conj Hl_or (conj Hp4_p (conj (eq_trans Hq4 Hq3_1) (conj (eq_trans Hmv4 Hmv3)
               (conj (eq_trans Hpu4 Hpu3_f) (conj (eq_trans Hac4 Hac3_f)
               (conj (eq_trans Hku4 Hku3_f) (conj Hlvl4 (conj Hal4 _))))))))).
      intros Hl10; destruct (H10_4 Hl10) as (_ & _ & _ & _ & _ & _ & _ & Hpost4 & _).
      rewrite -(eq_trans Hq4 Hq3_1) in HA1, Hco1.
      rewrite (eq_trans Hmv4 Hmv3) HA1 Hco1 in Hpost4; exact Hpost4. }
    iSplitR "Hku1 Hku0 HQ"; [unfold incCtrlR, kernel_rawR, coreR; iFrame|].
    iIntros (lres_p lres) "(%idt4 & (%Hl_or & %Hp4 & %Hq4 & %Hmv4 & %Hpu4 & %Hac4 & %Hku4 & %Hlvl4 & %Hal4 & %H10_4) & Hact4) Hlres".
    assert (Hib_lres : int_bound lres) by (unfold int_bound; lia).
    set (ρ_lr := Rbind "lres"%pstring lres_p ρ_k1).
    set (K_lr := Kdel_int lres_p K_k1).
    iStep (wp_block_if_then_r inc_tu ρ_lr _ _ _ K_lr (bool_decide (lres = 10))
              (lres_p |-> primR Tint 1$m (Vint lres)))
      with "Hlres";
      [intros ?; apply wp_cmp_local_const;
         [reflexivity | exact Hib_lres | unfold int_bound; lia | reflexivity] |].
    iSplit.
    { iIntros (Hl10_b) "Hlres"; apply bool_decide_eq_true_1 in Hl10_b.
      iDestruct "Hact4" as "[Hraw4 %Hact4]".
      pose proof (active_to_idle_inv F_Added C_pending CB_pending idt4 Hact4 Hlvl4 Hal4) as Hidle4.
      iApply (isp_wp_clear_con_ret_idle ρ_lr 10 _ this F_Added C_pending CB_pending
                A_cur C_opt frozen_fn idt4 Q
                (lres_p |-> primR Tint 1$m (Vint lres) **
                 ku1_p  |-> primR Tbool 1$m (Vbool idt3.(id_kd).(kd_core).(kc_unsat)) **
                 ku0_p  |-> primR Tbool 1$m (Vbool idt2.(id_kd).(kd_core).(kc_unsat)))
                eq_refl eq_refl (or_introl eq_refl)
                (ltac:(rewrite Hq4; exact HA1))
                (ltac:(rewrite Hmv4 Hp4; exact Hfr3))
                (ltac:(rewrite Hmv4; exact (H10_4 Hl10_b)))
                with "[Hraw4 $HQ $Hlres $Hku1 $Hku0]").
      - intros rp; iIntros "((Hlres & Hku1 & Hku0) & HQp)".
        iApply Kseq_elim_ret_val.
        iApply (Kdel_int_elim lres_p lres); [exact Logic.I | iFrame "Hlres"].
        iApply (Kdel_bool_elim ku1_p _); [exact Logic.I | iFrame "Hku1"].
        iApply (Kdel_bool_elim ku0_p _); [exact Logic.I | iFrame "Hku0"].
        iApply Kmeth_val_ret; iExact "HQp".
      - unfold inc_idleR; iFrame "Hraw4"; iPureIntro; exact Hidle4. }
    iIntros (_) "Hlres".
    (* 10. `this->warmup_round();` *)
    iDestruct "Hact4" as "[(Hst & Hraw4_r) %Hact4]".
    iApply (wp_stmt_inc_mcall0_void ρ_lr fn_inc_warmup m_inc_warmup _ K_lr
              this 1
              (incCtrlR this 1 idt4.(id_ctrl) ** incOrigR this 1 idt4.(id_orig) **
               incProtR this 1 idt4.(id_prot) ** incQueryR this 1 idt4.(id_query) **
               incScratchR this 1 idt4.(id_scratch) **
               kernel_rawR idt4.(id_ctrl).(ic_kp) 1 idt4.(id_kd))
              (Exists idt5 : IncData,
                 [| idt5.(id_ctrl)  = idt4.(id_ctrl) /\
                    idt5.(id_prot)  = idt4.(id_prot) /\
                    idt5.(id_query) = idt1.(id_query) /\
                    idt5.(id_kd).(kd_core).(kc_max_var) = N0 /\
                    idt5.(id_kd).(kd_core).(kc_unsat)   = false /\
                    idt5.(id_kd).(kd_core).(kc_level)   = 0 |] **
                 inc_activeR this 1 F_Added C_pending CB_pending idt5)
              with "[$Hmod $Hst $Hraw4_r Hlres Hku1 Hku0 HQ]");
      [reflexivity | exact m_inc_warmup_in_tu | reflexivity | eexists; reflexivity | |].
    { intros Qm; iIntros "(Hst & Hraw4_r & HQm)".
      iApply (wp_inc_warmup_round this F_Added C_pending CB_pending idt4 Qm
                with "[Hst Hraw4_r HQm]").
      iSplitL "Hst Hraw4_r"; [unfold inc_activeR, inc_rawR; iFrame; iPureIntro; exact Hact4|].
      iIntros (rp idt5 (Hc5 & _ & Hp5 & Hq5 & _ & Hm5 & Hku5 & Hl5 & _)) "Hact5 Hrp".
      iApply ("HQm" with "[Hact5] Hrp"); iExists idt5; iFrame "Hact5"; iPureIntro.
      exact (conj Hc5 (conj Hp5 (conj (eq_trans Hq5 Hq4)
               (conj (eq_trans Hm5 Hmv4) (conj (eq_trans Hku5 Hku4) (eq_trans Hl5 Hlvl4)))))). }
    iIntros "(%idt5 & (%Hc5 & %Hp5 & %Hq5 & %Hmv5 & %Hku5 & %Hlvl5) & [(Hst & Hraw5_r) %Hact5])".
    (* 11. `int wres = this->walk_round(); if (wres == 10) { ... return 10; }` *)
    iApply (wp_decl_inc_mcall0_int ρ_lr "wres"%pstring fn_inc_walk m_inc_walk _ K_lr
              this
              (incCtrlR this 1 idt5.(id_ctrl) ** incOrigR this 1 idt5.(id_orig) **
               incProtR this 1 idt5.(id_prot) ** incQueryR this 1 idt5.(id_query) **
               incScratchR this 1 idt5.(id_scratch) **
               kernel_rawR idt5.(id_ctrl).(ic_kp) 1 idt5.(id_kd))
              (fun wres => Exists idt6 : IncData,
                 [| (wres = 0 \/ wres = 10) /\
                    idt6.(id_prot)  = idt3.(id_prot) /\
                    idt6.(id_query) = idt1.(id_query) /\
                    idt6.(id_kd).(kd_core).(kc_max_var) = N0 /\
                    idt6.(id_ctrl).(ic_perm_unsat) = false /\
                    idt6.(id_ctrl).(ic_assump_conflict) = false /\
                    idt6.(id_kd).(kd_core).(kc_unsat) = false /\
                    idt6.(id_kd).(kd_core).(kc_level) = 0 /\
                    idt6.(id_ctrl).(ic_assump_level) = 0 /\
                    (wres = 10 ->
                     inc_solve_post_state F_Added A_cur C_opt 10
                       (model_of_ext N0 idt6.(id_kd).(kd_ext))
                       (failed_fn_of N0 idt6.(id_query))
                       idt6.(id_query).(iq_failed_con)) |] **
                 inc_activeR this 1 F_Added C_pending CB_pending idt6)
              with "[$Hmod $Hst $Hraw5_r Hlres Hku1 Hku0 HQ]");
      [reflexivity | exact m_inc_walk_in_tu | reflexivity | eexists; reflexivity | |].
    { intros Qm; iIntros "(Hst & Hraw5_r & HQm)".
      iApply (wp_inc_walk_round this F_Added C_pending CB_pending idt5 Qm
                (fun _ => ltac:(rewrite Hc5; exact Hal4))
                with "[Hst Hraw5_r HQm]").
      iSplitL "Hst Hraw5_r"; [unfold inc_activeR, inc_rawR; iFrame; iPureIntro; exact Hact5|].
      iIntros (rp wres idt6 Hp6) "Hact6 Hrp".
      destruct Hp6 as (Hw_or & _ & Hp6_p & Hq6 & _ & Hmv6 & Hpu6 & Hac6 & Hku6 & Hnu6_l & _ & H10_6).
      destruct (Hnu6_l Hku5) as [Hlvl6 Hal6].
      iApply ("HQm" $! rp wres with "[Hact6] Hrp"); iExists idt6; iFrame "Hact6"; iPureIntro.
      refine (conj Hw_or (conj (eq_trans Hp6_p (eq_trans Hp5 Hp4))
               (conj (eq_trans Hq6 Hq5) (conj (eq_trans Hmv6 Hmv5)
               (conj (eq_trans Hpu6 (eq_trans (f_equal ic_perm_unsat Hc5) Hpu4))
               (conj (eq_trans Hac6 (eq_trans (f_equal ic_assump_conflict Hc5) Hac4))
               (conj (eq_trans Hku6 Hku5) (conj Hlvl6 (conj Hal6 _))))))))).
      intros Hw10; destruct (H10_6 Hw10) as (_ & _ & _ & _ & _ & _ & _ & Hpost6 & _).
      rewrite -(eq_trans Hq6 Hq5) in HA1, Hco1.
      rewrite (eq_trans Hmv6 Hmv5) HA1 Hco1 in Hpost6; exact Hpost6. }
    iIntros (wres_p wres) "(%idt6 & (%Hw_or & %Hp6 & %Hq6 & %Hmv6 & %Hpu6 & %Hac6 & %Hku6 & %Hlvl6 & %Hal6 & %H10_6) & Hact6) Hwres".
    assert (Hib_wres : int_bound wres) by (unfold int_bound; lia).
    set (ρ_wr := Rbind "wres"%pstring wres_p ρ_lr).
    set (K_wr := Kdel_int wres_p K_lr).
    iStep (wp_block_if_then_r inc_tu ρ_wr _ _ _ K_wr (bool_decide (wres = 10))
              (wres_p |-> primR Tint 1$m (Vint wres)))
      with "Hwres";
      [intros ?; apply wp_cmp_local_const;
         [reflexivity | exact Hib_wres | unfold int_bound; lia | reflexivity] |].
    iSplit.
    { iIntros (Hw10_b) "Hwres"; apply bool_decide_eq_true_1 in Hw10_b.
      iDestruct "Hact6" as "[Hraw6 %Hact6]".
      pose proof (active_to_idle_inv F_Added C_pending CB_pending idt6 Hact6 Hlvl6 Hal6) as Hidle6.
      iApply (isp_wp_clear_con_ret_idle ρ_wr 10 _ this F_Added C_pending CB_pending
                A_cur C_opt frozen_fn idt6 Q
                (wres_p |-> primR Tint 1$m (Vint wres) **
                 lres_p |-> primR Tint 1$m (Vint lres) **
                 ku1_p  |-> primR Tbool 1$m (Vbool idt3.(id_kd).(kd_core).(kc_unsat)) **
                 ku0_p  |-> primR Tbool 1$m (Vbool idt2.(id_kd).(kd_core).(kc_unsat)))
                eq_refl eq_refl (or_introl eq_refl)
                (ltac:(rewrite Hq6; exact HA1))
                (ltac:(rewrite Hmv6 Hp6; exact Hfr3))
                (ltac:(rewrite Hmv6; exact (H10_6 Hw10_b)))
                with "[Hraw6 $HQ $Hwres $Hlres $Hku1 $Hku0]").
      - intros rp; iIntros "((Hwres & Hlres & Hku1 & Hku0) & HQp)".
        iApply Kseq_elim_ret_val.
        iApply (Kdel_int_elim wres_p wres); [exact Logic.I | iFrame "Hwres"].
        iApply (Kdel_int_elim lres_p lres); [exact Logic.I | iFrame "Hlres"].
        iApply (Kdel_bool_elim ku1_p _); [exact Logic.I | iFrame "Hku1"].
        iApply (Kdel_bool_elim ku0_p _); [exact Logic.I | iFrame "Hku0"].
        iApply Kmeth_val_ret; iExact "HQp".
      - unfold inc_idleR; iFrame "Hraw6"; iPureIntro; exact Hidle6. }
    iIntros (_) "Hwres".
    (* 12. `this->assump_level = 0; bool ku_loop = k->unsat;` *)
    iDestruct "Hact6" as "[(Hst & (Hk & Hvc & Hpu & Hac & Hal) & Horig & Hprot & Hqry & Hscr & (Hkst & (Hm & Hku & Hc_r) & Hkd_r)) %Hact6]".
    iStep (wp_stmt_set_field_const inc_tu ρ_wr inc_cls "assump_level"%pstring) with "Hal Hst";
      [exact cadical_inc_tu_cpp17 | reflexivity | exact int_bound_0 |]; iIntros "Hal Hst".
    iEval (rewrite -(f_equal Vint Hal6)) in "Hal".
    iStep (wp_decl_k_field_bool ρ_wr "ku_loop"%pstring "unsat"%pstring) with "Hk Hst Hkst Hku";
      [reflexivity|]; iIntros (kul_p) "Hk Hst Hkst Hku Hkul".
    iEval (rewrite Hku6) in "Hkul".
    set (ρ_lp := Rbind "ku_loop"%pstring kul_p ρ_wr).
    set (K_lp := Kdel_bool kul_p K_wr).
    assert (Hret_lp : forall rp : ptr,
      kul_p  |-> primR Tbool 1$m (Vbool false) **
      wres_p |-> primR Tint 1$m (Vint wres) **
      lres_p |-> primR Tint 1$m (Vint lres) **
      ku1_p  |-> primR Tbool 1$m (Vbool idt3.(id_kd).(kd_core).(kc_unsat)) **
      ku0_p  |-> primR Tbool 1$m (Vbool idt2.(id_kd).(kd_core).(kc_unsat)) **
      Q rp
      |-- K_lp (ReturnVal rp)).
    { intros rp; iIntros "(Hkul & Hwres & Hlres & Hku1 & Hku0 & HQp)".
      iApply (Kdel_bool_elim kul_p false); [exact Logic.I | iFrame "Hkul"].
      iApply (Kdel_int_elim wres_p wres); [exact Logic.I | iFrame "Hwres"].
      iApply (Kdel_int_elim lres_p lres); [exact Logic.I | iFrame "Hlres"].
      iApply (Kdel_bool_elim ku1_p _); [exact Logic.I | iFrame "Hku1"].
      iApply (Kdel_bool_elim ku0_p _); [exact Logic.I | iFrame "Hku0"].
      iApply Kmeth_val_ret; iExact "HQp". }
    (* 13. Main `while (!ku_loop)` CDCL + Inprocessing + Assumptions/Constraint Loop
           proved by finite-fuel structural induction (`S (kernel_solver_fuel idt6.(id_kd))`, ZERO `iLöb`!): *)
    set (PreLocals :=
      (wres_p |-> primR Tint 1$m (Vint wres) **
       lres_p |-> primR Tint 1$m (Vint lres) **
       ku1_p  |-> primR Tbool 1$m (Vbool idt3.(id_kd).(kd_core).(kc_unsat)) **
       ku0_p  |-> primR Tbool 1$m (Vbool idt2.(id_kd).(kd_core).(kc_unsat)))%I).
    set (I_solve := fun (rem : nat) =>
      (Exists idt : IncData,
         [| idt.(id_kd).(kd_core).(kc_max_var) = N0 /\
            idt.(id_ctrl).(ic_perm_unsat) = false /\
            idt.(id_ctrl).(ic_assump_conflict) = false /\
            idt.(id_kd).(kd_core).(kc_unsat) = false /\
            idt.(id_query) = idt1.(id_query) /\
            idt.(id_prot).(l_frozen) = idt1.(id_prot).(l_frozen) /\
            (kernel_solver_fuel idt.(id_kd) < rem)%nat |] **
         denoteModule inc_tu **
         kul_p |-> primR Tbool 1$m (Vbool false) **
         PreLocals **
         inc_activeR this 1 F_Added C_pending CB_pending idt **
         inc_solve_post_wand this F_Added C_pending CB_pending A_cur C_opt frozen_fn Q)%I).
    iApply (wp_block_while_fuel inc_tu ρ_lp _ _ _ K_lp I_solve
              (S (kernel_solver_fuel idt6.(id_kd)))
              with "[Hkul Hwres Hlres Hku1 Hku0 Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hku Hc_r Hkd_r HQ]").
    - (* Base `rem = 0`: `kernel_solver_fuel idt.(id_kd) < 0` is impossible (`lia`)! *)
      unfold I_solve; iDestruct 1 as (idt (_ & _ & _ & _ & _ & _ & Hlt0)) "_"; exfalso; lia.
    - (* Step `rem = S rem'`: `kernel_solver_fuel idt.(id_kd) <= rem'`! *)
      intros rem'; unfold I_solve.
      iDestruct 1 as (idt (Hmv & Hpu_f & Hac_f & Hnu & Hq_eq & Hfz_eq & Hfuel_lt))
        "(#Hmod & Hkul & Hpre & Hact & HQ)".
      assert (Hfuel_le : (kernel_solver_fuel idt.(id_kd) <= rem')%nat) by lia.
      assert (Hfr_cur : forall v : Z, frozen_fn_of N0 idt.(id_prot) v = frozen_fn v)
        by (intros v; unfold frozen_fn_of; rewrite Hfz_eq; exact (Hfr1 v)).
      assert (Hcon_ne_cur : idt.(id_query).(iq_has_constraint) = true ->
                            idt.(id_query).(iq_unsat_constraint) = false)
        by (rewrite Hq_eq; exact Hcon_ne).
      iStep (wp_cmp_not_local_bool ρ_lp "ku_loop"%pstring kul_p 1 false) with "Hkul";
        [reflexivity|]; iIntros (ft_w Hft_w) "Hkul".
      iExists true; iSplitR; [done|].
      lazymatch goal with |- _ (wp_block inc_tu _ (_ :: ?ss_body) ?K_body) =>
        set (K_loop := K_body)
      end.
      assert (Hret_loop : forall rp : ptr,
        kul_p |-> primR Tbool 1$m (Vbool false) ** PreLocals ** Q rp
        |-- K_loop (ReturnVal rp)).
      { intros rp; unfold PreLocals; iIntros "(Hkul & (Hwres & Hlres & Hku1 & Hku0) & HQp)".
        iApply Kloop_elim_ret_val; iApply Kseq_elim_ret_val.
        iApply Hret_lp; iFrame "Hkul Hwres Hlres Hku1 Hku0 HQp". }
      (* Shared loop-end helper: steps `ku_loop = this->k->unsat;` (`false`) and closes `I_solve rem'`! *)
      assert (Hclose_iter : forall (ρ_end : region) (confl_p : ptr) (confl : Z) (idt_next : IncData),
        _this ρ_end = this ->
        _local ρ_end "ku_loop"%pstring = kul_p ->
        idt_next.(id_kd).(kd_core).(kc_max_var) = N0 ->
        idt_next.(id_ctrl).(ic_perm_unsat) = false ->
        idt_next.(id_ctrl).(ic_assump_conflict) = false ->
        idt_next.(id_kd).(kd_core).(kc_unsat) = false ->
        idt_next.(id_query) = idt1.(id_query) ->
        idt_next.(id_prot).(l_frozen) = idt1.(id_prot).(l_frozen) ->
        (kernel_solver_fuel idt_next.(id_kd) < rem')%nat ->
        denoteModule inc_tu **
        confl_p |-> primR Tint 1$m (Vint confl) **
        kul_p |-> primR Tbool 1$m (Vbool false) **
        PreLocals **
        inc_activeR this 1 F_Added C_pending CB_pending idt_next **
        inc_solve_post_wand this F_Added C_pending CB_pending A_cur C_opt frozen_fn Q
        |-- wp_block inc_tu ρ_end
              [Sexpr (Eassign (Evar "ku_loop"%pstring Tbool)
                 (Ecast Cl2r (Emember true k_expr (field_name.Id "unsat"%pstring) false Tbool)) Tbool)]
              (Kdel_int confl_p K_loop)).
      { intros ρ_end confl_p confl idt_next Hth_e Hlk_e Hm_n Hpu_n Hac_n Hnu_n Hq_n Hfz_n Hfu_n.
        iIntros "(#Hmod & Hconfl & Hkul & Hpre & [(Hst & (Hk & Hctrl_r) & Horig & Hprot & Hqry & Hscr & (Hkst & (Hm & Hku & Hc_r) & Hkd_r)) %Hact_n] & HQ)".
        iStep (wp_stmt_set_local_k_bool ρ_end "ku_loop"%pstring "unsat"%pstring [] (Kdel_int confl_p K_loop)
                  kul_p this idt_next.(id_ctrl).(ic_kp) 1 1 1 1 false idt_next.(id_kd).(kd_core).(kc_unsat))
          with "Hkul Hk Hst Hkst Hku"; [exact Hlk_e | exact Hth_e |].
        iIntros "Hkul Hk Hst Hkst Hku".
        iEval (rewrite Hnu_n) in "Hkul".
        iApply wp_block_nil.
        iApply (Kdel_int_elim confl_p confl); [exact Logic.I | iFrame "Hconfl"].
        iApply Kloop_elim_normal; iNext.
        iExists idt_next; iFrame "Hmod Hkul Hpre HQ".
        iSplitR; [iPureIntro; exact (conj Hm_n (conj Hpu_n (conj Hac_n (conj Hnu_n (conj Hq_n (conj Hfz_n Hfu_n)))))) |].
        unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; iFrame; iPureIntro; exact Hact_n. }
      (* 13a. `int confl = this->k->propagate();` *)
      iStep (isp_wp_decl_k_propagate_active ρ_lp "confl"%pstring _ K_loop
                this F_Added C_pending CB_pending idt)
        with "Hmod Hact";
        [reflexivity | exact Hpu_f | exact Hnu |].
      iIntros (confl_p confl idt_pr Hp_pr) "Hact_pr Hconfl".
      destruct Hp_pr as (Hc_pr & _ & Hp_pr_p & Hq_pr & _ & Hmv_pr & Hnu_pr & _ & _ & _ & _ & _ & Hfu_pr & Hconfl_or).
      assert (Hmv_pr0 : idt_pr.(id_kd).(kd_core).(kc_max_var) = N0) by exact (eq_trans Hmv_pr Hmv).
      assert (Hpu_pr : idt_pr.(id_ctrl).(ic_perm_unsat) = false) by (rewrite Hc_pr; exact Hpu_f).
      assert (Hac_pr : idt_pr.(id_ctrl).(ic_assump_conflict) = false) by (rewrite Hc_pr; exact Hac_f).
      assert (Hq_pr1 : idt_pr.(id_query) = idt1.(id_query)) by exact (eq_trans Hq_pr Hq_eq).
      assert (Hfz_pr : idt_pr.(id_prot).(l_frozen) = idt1.(id_prot).(l_frozen))
        by (rewrite Hp_pr_p; exact Hfz_eq).
      assert (Hfr_pr : forall v : Z, frozen_fn_of N0 idt_pr.(id_prot) v = frozen_fn v)
        by (rewrite Hp_pr_p; exact Hfr_cur).
      iDestruct (KernelProof.primR_int_bound confl_p _ confl with "Hconfl") as "[Hconfl %Hib_confl]".
      set (ρ_c := Rbind "confl"%pstring confl_p ρ_lp).
      assert (Hlookup_ku : _local ρ_c "ku_loop"%pstring = kul_p).
      { unfold ρ_c; apply local_Rbind_ne; [discriminate | reflexivity]. }
      lazymatch goal with |- _ (wp_block inc_tu _ (_ :: ?ss_end_lp) _) => set (ss_ku := ss_end_lp) end.
      (* 13b. `if (confl >= 0)` *)
      iStep (wp_block_if_seq_r inc_tu ρ_c _ _ _ ss_ku (Kdel_int confl_p K_loop)
                (bool_decide (confl >= 0))
                (confl_p |-> primR Tint 1$m (Vint confl)))
        with "Hconfl";
        [intros ?; apply wp_cmp_local_const;
           [reflexivity | exact Hib_confl | exact int_bound_0 | reflexivity] |].
      iSplit; iIntros (Hconfl_ge) "Hconfl".
      + (* ================================================================ *)
        (* Branch A (`confl >= 0`): increment `conflicts`, then Helper 6!   *)
        (* ================================================================ *)
        apply bool_decide_eq_true_1 in Hconfl_ge.
        destruct Hconfl_or as [[Hbad _] | [Hc0_ge [Hc_lt [Hcg0 Hcm1]]]]; [lia|].
        iDestruct "Hact_pr" as "[(Hst & (Hk & Hctrl_r) & Horig & Hprot & Hqry & Hscr & (Hkst & Hcore & (Hcf_f & Hh_r) & Hdb & Hwatch & Hocc & Hext)) %Hact_pr]".
        pose proof (kinv_heur _ _ (iai_kernel _ _ _ _ Hact_pr)) as Hhwf_pr.
        pose proof (hwf_confl_bnd _ _ Hhwf_pr) as Hcf_b.
        set (cf_v := idt_pr.(id_kd).(kd_heur).(kh_conflicts)) in *.
        assert (Hib_cf : int_bound cf_v) by (unfold int_bound; lia).
        iStep (wp_decl_k_field_int ρ_c "cf"%pstring "conflicts"%pstring) with "Hk Hst Hkst Hcf_f";
          [reflexivity|]; iIntros (cf_p) "Hk Hst Hkst Hcf_f Hcf_l".
        set (ρ_cf := Rbind "cf"%pstring cf_p ρ_c).
        set (h_cf := isp_heur_inc_conflicts idt_pr.(id_kd).(kd_heur)).
        set (idt_cf := idt_with_heur idt_pr h_cf).
        pose proof (active_with_heur_preserves_inv F_Added C_pending CB_pending idt_pr h_cf
                      Hact_pr (isp_heur_inc_conflicts_wf _ _ Hhwf_pr)) as Hact_cf.
        lazymatch goal with |- _ (wp_block inc_tu _ (_ :: ?ss_an) ?K_an) =>
          set (ss_after_cf := ss_an); set (K_cf := K_an)
        end.
        assert (Hafter_cf :
          denoteModule inc_tu **
          this ,, _field (Field inc_cls (field_name.Id "k"%pstring)) |-> primR k_ptr_ty 1$m (Vptr idt_pr.(id_ctrl).(ic_kp)) **
          this |-> structR inc_cls 1$m **
          idt_pr.(id_ctrl).(ic_kp) |-> structR kernel_cls 1$m **
          idt_pr.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "conflicts"%pstring))
            |-> primR Tint 1$m (Vint h_cf.(kh_conflicts)) **
          cf_p |-> primR Tint 1$m (Vint cf_v) **
          (this ,, _field (Field inc_cls (field_name.Id "var_cap"%pstring)) |-> primR Tint 1$m (Vint idt_pr.(id_ctrl).(ic_var_cap)) **
           this ,, _field (Field inc_cls (field_name.Id "perm_unsat"%pstring)) |-> primR Tbool 1$m (Vbool idt_pr.(id_ctrl).(ic_perm_unsat)) **
           this ,, _field (Field inc_cls (field_name.Id "assump_conflict"%pstring)) |-> primR Tbool 1$m (Vbool idt_pr.(id_ctrl).(ic_assump_conflict)) **
           this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring)) |-> primR Tint 1$m (Vint idt_pr.(id_ctrl).(ic_assump_level))) **
          incOrigR this 1 idt_pr.(id_orig) ** incProtR this 1 idt_pr.(id_prot) **
          incQueryR this 1 idt_pr.(id_query) ** incScratchR this 1 idt_pr.(id_scratch) **
          coreR idt_pr.(id_ctrl).(ic_kp) 1 idt_pr.(id_kd).(kd_core) **
          (idt_pr.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "restart_idx"%pstring)) |-> primR Tint 1$m (Vint idt_pr.(id_kd).(kd_heur).(kh_restart_idx)) **
           idt_pr.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "next_restart"%pstring)) |-> primR Tint 1$m (Vint idt_pr.(id_kd).(kd_heur).(kh_next_restart)) **
           idt_pr.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "next_reduce"%pstring)) |-> primR Tint 1$m (Vint idt_pr.(id_kd).(kd_heur).(kh_next_reduce)) **
           idt_pr.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "next_inprobe"%pstring)) |-> primR Tint 1$m (Vint idt_pr.(id_kd).(kd_heur).(kh_next_inprobe)) **
           idt_pr.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "restarts_rem"%pstring)) |-> primR Tint 1$m (Vint idt_pr.(id_kd).(kd_heur).(kh_restarts_rem)) **
           idt_pr.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "bump_tick"%pstring)) |-> primR Tint 1$m (Vint idt_pr.(id_kd).(kd_heur).(kh_bump_tick)) **
           idt_pr.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "stamp_counter"%pstring)) |-> primR Tint 1$m (Vint idt_pr.(id_kd).(kd_heur).(kh_stamp_counter)) **
           idt_pr.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "var_seen"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt_pr.(id_kd).(kd_heur).(p_vseen)) **
           idt_pr.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "var_activity"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt_pr.(id_kd).(kd_heur).(p_vact)) **
           idt_pr.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "lvl_stamp_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt_pr.(id_kd).(kd_heur).(p_lstamp)) **
           idt_pr.(id_ctrl).(ic_kp) ,, _field (Field kernel_cls (field_name.Id "learnt_buf"%pstring)) |-> primR (Tptr Tint) 1$m (Vptr idt_pr.(id_kd).(kd_heur).(p_learnt)) **
           int_arrR 1 idt_pr.(id_kd).(kd_heur).(p_vseen) idt_pr.(id_kd).(kd_heur).(l_vseen) **
           int_arrR 1 idt_pr.(id_kd).(kd_heur).(p_vact) idt_pr.(id_kd).(kd_heur).(l_vact) **
           int_arrR 1 idt_pr.(id_kd).(kd_heur).(p_lstamp) idt_pr.(id_kd).(kd_heur).(l_lstamp) **
           int_arrR 1 idt_pr.(id_kd).(kd_heur).(p_learnt) idt_pr.(id_kd).(kd_heur).(l_learnt)) **
          dbR idt_pr.(id_ctrl).(ic_kp) 1 idt_pr.(id_kd).(kd_db) **
          watchR idt_pr.(id_ctrl).(ic_kp) 1 idt_pr.(id_kd).(kd_watch) **
          occR idt_pr.(id_ctrl).(ic_kp) 1 idt_pr.(id_kd).(kd_occ) **
          extR idt_pr.(id_ctrl).(ic_kp) 1 idt_pr.(id_kd).(kd_ext) **
          confl_p |-> primR Tint 1$m (Vint confl) **
          kul_p   |-> primR Tbool 1$m (Vbool false) **
          PreLocals **
          inc_solve_post_wand this F_Added C_pending CB_pending A_cur C_opt frozen_fn Q
          |-- wp_block inc_tu ρ_cf ss_after_cf K_cf).
        { iIntros "(#Hmod & Hk & Hst & Hkst & Hcf_f & Hcf_l & Hctrl_r & Horig & Hprot & Hqry & Hscr & Hcore & Hh_r & Hdb & Hwatch & Hocc & Hext & Hconfl & Hkul & Hpre & HQ)".
          unfold ss_after_cf.
          iApply (isp_wp_conflict_analyze_seq ρ_cf "confl"%pstring "cur_lvl"%pstring "ku_a"%pstring K_cf
                    this confl_p F_Added C_pending CB_pending A_cur C_opt frozen_fn idt_cf confl Q
                    (cf_p |-> primR Tint 1$m (Vint cf_v) ** kul_p |-> primR Tbool 1$m (Vbool false) ** PreLocals)
                    ltac:(discriminate) ltac:(discriminate) eq_refl ltac:(solve_local_inc) eq_refl
                    Hpu_pr Hac_pr Hnu_pr (conj Hc0_ge Hc_lt) Hcg0 Hcm1
                    (ltac:(simpl; rewrite Hq_pr1; exact HA1))
                    (ltac:(simpl; rewrite Hq_pr1; exact Hco1))
                    (ltac:(simpl; rewrite Hq_pr1; exact Hfc1))
                    (ltac:(simpl; rewrite Hmv_pr0 Hq_pr1; exact Hff1))
                    (ltac:(simpl; rewrite Hmv_pr0; exact Hfr_pr))
                    with "[$Hmod Hst Hk Hctrl_r Horig Hprot Hqry Hscr Hkst Hcore Hcf_f Hh_r Hdb Hwatch Hocc Hext $Hconfl $HQ $Hcf_l $Hkul $Hpre]").
          - intros rp; iIntros "(Hconfl & (Hcf_l & Hkul & Hpre) & HQp)".
            unfold K_cf; iApply (Kdel_int_elim cf_p cf_v); [exact Logic.I | iFrame "Hcf_l"].
            iApply Kseq_elim_ret_val.
            iApply (Kdel_int_elim confl_p confl); [exact Logic.I | iFrame "Hconfl"].
            iApply Hret_loop; iFrame "Hkul Hpre HQp".
          - iSplitL "Hst Hk Hctrl_r Horig Hprot Hqry Hscr Hkst Hcore Hcf_f Hh_r Hdb Hwatch Hocc Hext".
            + unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, heurR; simpl; iFrame; iPureIntro; exact Hact_cf.
            + iIntros (idt_an (Hm_an & Hpu_an & Hac_an & Hnu_an & Hq_an & Hp_an & Hfu_an))
                "Hact_an Hconfl HQ (Hcf_l & Hkul & Hpre)".
              unfold K_cf; iApply (Kdel_int_elim cf_p cf_v); [exact Logic.I | iFrame "Hcf_l"].
              iApply Kseq_elim_normal.
              change (kernel_solver_fuel idt_an.(id_kd) < kernel_solver_fuel idt_pr.(id_kd))%nat in Hfu_an.
              unfold ss_ku; iApply (Hclose_iter ρ_c confl_p confl idt_an eq_refl Hlookup_ku
                (eq_trans Hm_an Hmv_pr0) Hpu_an Hac_an Hnu_an (eq_trans Hq_an Hq_pr1)
                (eq_trans (f_equal l_frozen Hp_an) Hfz_pr) ltac:(lia)
                with "[$Hmod $Hconfl $Hkul $Hpre $Hact_an $HQ]"). }
        iStep (wp_block_if_then_r inc_tu ρ_cf _ _ ss_after_cf K_cf
                  (bool_decide (cf_v < 1000000000))
                  (cf_p |-> primR Tint 1$m (Vint cf_v)))
          with "Hcf_l";
          [intros ?; apply wp_cmp_local_const;
             [reflexivity | exact Hib_cf | unfold int_bound; lia | reflexivity] |].
        iSplit.
        * iIntros (Hcf_lt) "Hcf_l"; apply bool_decide_eq_true_1 in Hcf_lt.
          assert (Hh_cf_eq : h_cf.(kh_conflicts) = cf_v + 1)
            by (unfold h_cf, isp_heur_inc_conflicts; simpl; fold cf_v;
                rewrite (proj2 (Z.ltb_lt _ _) Hcf_lt); reflexivity).
          iStep (wp_block_assign_k_field_int_r inc_tu ρ_cf "conflicts"%pstring
                    (Ebinop Badd (Ecast Cl2r (Evar "cf"%pstring Tint)) (Eint 1 Tint) Tint)
                    [] _ this idt_pr.(id_ctrl).(ic_kp) 1 1 1 cf_v (cf_v + 1)
                    (cf_p |-> primR Tint 1$m (Vint cf_v)))
            with "Hk Hst Hkst Hcf_f Hcf_l";
            [exact cadical_inc_tu_cpp17 | reflexivity |
             intros Kr; iIntros "[(Hk & Hst & Hkst & Hcf_f & Hcf_l) HKr]";
             iApply (wp_op_bin_int inc_tu ρ_cf Badd _ _ cf_v 1 (cf_v + 1)
                       (cf_p |-> primR Tint 1$m (Vint cf_v))
                       with "[$Hcf_l Hk Hst Hkst Hcf_f HKr]");
               [reflexivity | reflexivity | exact Hib_cf | exact int_bound_1 |
                unfold int_bound; lia | reflexivity |
                intros K1; apply wp_op_local_int_only; reflexivity |
                intros K2; apply wp_op_int_ft; exact int_bound_1 |
                iIntros (ft Hft) "Hcf_l"; iApply ("HKr" with "[%] [$Hk $Hst $Hkst $Hcf_f $Hcf_l]"); exact Hft] |].
          iIntros "Hk Hst Hkst Hcf_f Hcf_l".
          iApply wp_block_nil; iApply Kseq_elim_normal.
          iEval (rewrite -Hh_cf_eq) in "Hcf_f".
          iApply Hafter_cf; iFrame "∗ #".
        * iIntros (Hcf_ge) "Hcf_l"; apply bool_decide_eq_false_1 in Hcf_ge.
          assert (Hcf_ge' : 1000000000 <= cf_v) by lia.
          assert (Hh_cf_eq : h_cf.(kh_conflicts) = cf_v)
            by (unfold h_cf, isp_heur_inc_conflicts; simpl; fold cf_v;
                rewrite (proj2 (Z.ltb_ge _ _) Hcf_ge'); reflexivity).
          iEval (rewrite -Hh_cf_eq) in "Hcf_f".
          iApply Hafter_cf; iFrame "∗ #".
      + (* ================================================================ *)
        (* Branch B (`confl < 0`): `check_assumptions_and_constraint`,      *)
        (* `done_vars`, epoch (`inprocess`/`rephase`/`restart`), `reduce`,  *)
        (* `decide_search`!                                                 *)
        (* ================================================================ *)
        iDestruct "Hact_pr" as "[(Hst & Hraw_pr_r) %Hact_pr]".
        iApply (wp_decl_inc_mcall0_int ρ_c "ac"%pstring
                  fn_inc_check_assump_con m_inc_check_assump_con _
                  (Kseq (wp_block inc_tu ρ_c ss_ku) (Kdel_int confl_p K_loop))
                  this
                  (incCtrlR this 1 idt_pr.(id_ctrl) ** incOrigR this 1 idt_pr.(id_orig) **
                   incProtR this 1 idt_pr.(id_prot) ** incQueryR this 1 idt_pr.(id_query) **
                   incScratchR this 1 idt_pr.(id_scratch) **
                   kernel_rawR idt_pr.(id_ctrl).(ic_kp) 1 idt_pr.(id_kd))
                  (fun ac_v => Exists idt_ac : IncData,
                     [| (ac_v = 0 /\ idt_ac = idt_pr /\
                         (forall a : Z, In a (assump_list_of idt_pr.(id_query)) ->
                            assign_of_core idt_pr.(id_kd).(kd_core) a = 1 /\
                            vlevel_of_core idt_pr.(id_kd).(kd_core) (SatModel.lit_var a) <=
                              idt_pr.(id_ctrl).(ic_assump_level)) /\
                         (idt_pr.(id_query).(iq_has_constraint) = true ->
                          exists cl : Z,
                            In cl (take (Z.to_nat idt_pr.(id_query).(iq_csz)) idt_pr.(id_query).(l_cbuf)) /\
                            assign_of_core idt_pr.(id_kd).(kd_core) cl = 1 /\
                            vlevel_of_core idt_pr.(id_kd).(kd_core) (SatModel.lit_var cl) <=
                              idt_pr.(id_ctrl).(ic_assump_level) + 1)) \/
                        (ac_v = 1 /\
                         idt_ac.(id_ctrl).(ic_perm_unsat) = false /\
                         idt_ac.(id_ctrl).(ic_assump_conflict) = false /\
                         idt_ac.(id_kd).(kd_core).(kc_max_var) = N0 /\
                         idt_ac.(id_kd).(kd_core).(kc_unsat) = false /\
                         idt_ac.(id_query) = idt1.(id_query) /\
                         idt_ac.(id_prot)  = idt_pr.(id_prot) /\
                         (kernel_solver_fuel idt_ac.(id_kd) < kernel_solver_fuel idt_pr.(id_kd))%nat) \/
                        (ac_v = 20 /\
                         idt_ac.(id_kd).(kd_core).(kc_max_var) = N0 /\
                         idt_ac.(id_prot) = idt_pr.(id_prot) /\
                         assump_list_of idt_ac.(id_query) = A_cur /\
                         inc_solve_post_state F_Added A_cur C_opt 20
                           (model_of_ext N0 idt_ac.(id_kd).(kd_ext))
                           (failed_fn_of N0 idt_ac.(id_query))
                           idt_ac.(id_query).(iq_failed_con)) |] **
                     inc_activeR this 1 F_Added C_pending CB_pending idt_ac)
                  with "[$Hmod $Hst $Hraw_pr_r Hconfl Hkul Hpre HQ]");
          [reflexivity | exact m_inc_check_assump_con_in_tu | reflexivity | eexists; reflexivity | |].
        { intros Qm; iIntros "(Hst & Hraw_pr_r & HQm)".
          iApply (wp_inc_check_assumptions_and_constraint this F_Added C_pending CB_pending idt_pr Qm
                    Hpu_pr Hnu_pr (ltac:(rewrite Hq_pr1; exact Hcon_ne))
                    with "[Hst Hraw_pr_r HQm]").
          iSplitL "Hst Hraw_pr_r"; [unfold inc_activeR, inc_rawR; iFrame; iPureIntro; exact Hact_pr|].
          iIntros (rp ac_v idt_ac Hp_ac) "Hact_ac Hrp".
          iApply ("HQm" $! rp ac_v with "[Hact_ac] Hrp"); iExists idt_ac; iFrame "Hact_ac"; iPureIntro.
          destruct Hp_ac as [H0_ac | [H1_ac | H20_ac]].
          - left; exact H0_ac.
          - right; left.
            destruct H1_ac as (-> & _ & _ & Hpu_a & Hac_a & _ & Hp_a & Hq_a & _ & Hm_a & Hnu_a & _ & _ & _ & _ & _ & _ & _ & Hfu_a).
            exact (conj eq_refl (conj Hpu_a (conj (eq_trans Hac_a Hac_pr)
                     (conj (eq_trans Hm_a Hmv_pr0) (conj Hnu_a
                     (conj (eq_trans Hq_a Hq_pr1) (conj Hp_a Hfu_a))))))).
          - right; right.
            destruct H20_ac as (-> & _ & _ & _ & _ & _ & _ & Hp_a & _ & Hkd_a & HA_a & Hco_a & Hf_sub & [C_core [Hincl [Hf_sup Hor_core]]]).
            assert (Hm_a : idt_ac.(id_kd).(kd_core).(kc_max_var) = N0) by (rewrite Hkd_a; exact Hmv_pr0).
            assert (HA_a0 : assump_list_of idt_ac.(id_query) = A_cur)
              by (rewrite HA_a Hq_pr1; exact HA1).
            refine (conj eq_refl (conj Hm_a (conj Hp_a (conj HA_a0 _)))).
            destruct Hor_core as [[Hfc_a Huns_a] | [C_t [Hct_opt [Hfc_a Huns_ct]]]].
            + rewrite Hfc_a Hq_pr1 Hfc1.
              pose proof (active_assump_core_post_sound F_Added C_pending CB_pending idt_pr C_core
                            (model_of_ext N0 idt_ac.(id_kd).(kd_ext))
                            (failed_fn_of N0 idt_ac.(id_query))
                            Hact_pr Hpu_pr Hnu_pr
                            (ltac:(rewrite -Hmv_pr0; exact Hf_sub))
                            Hincl
                            (ltac:(rewrite -Hmv_pr0; exact Hf_sup))
                            Huns_a) as Hp20_a.
              cbv zeta in Hp20_a; rewrite Hq_pr1 HA1 Hco1 in Hp20_a; exact Hp20_a.
            + rewrite Hfc_a.
              assert (Hct_eq : C_opt = Some C_t) by (rewrite -Hco1 -Hq_pr1; exact Hct_opt).
              rewrite Hct_eq.
              pose proof (active_constraint_core_post_sound F_Added C_pending CB_pending idt_pr C_core C_t
                            (model_of_ext N0 idt_ac.(id_kd).(kd_ext))
                            (failed_fn_of N0 idt_ac.(id_query))
                            Hact_pr Hpu_pr Hnu_pr Hct_opt
                            (ltac:(rewrite -Hmv_pr0; exact Hf_sub))
                            Hincl
                            (ltac:(rewrite -Hmv_pr0; exact Hf_sup))
                            Huns_ct) as Hp20_ct.
              cbv zeta in Hp20_ct; rewrite Hq_pr1 HA1 in Hp20_ct; exact Hp20_ct. }
        iIntros (ac_p ac_v) "(%idt_ac & %Hp_ac & Hact_ac) Hac_l".
        assert (Hib_ac : int_bound ac_v)
          by (destruct Hp_ac as [[-> _] | [[-> _] | [-> _]]]; unfold int_bound; lia).
        set (ρ_ac := Rbind "ac"%pstring ac_p ρ_c).
        set (K_ac := Kdel_int ac_p (Kseq (wp_block inc_tu ρ_c ss_ku) (Kdel_int confl_p K_loop))).
        assert (Hret_ac : forall rp : ptr,
          ac_p |-> primR Tint 1$m (Vint ac_v) **
          confl_p |-> primR Tint 1$m (Vint confl) **
          kul_p |-> primR Tbool 1$m (Vbool false) **
          PreLocals ** Q rp
          |-- K_ac (ReturnVal rp)).
        { intros rp; iIntros "(Hac_l & Hconfl & Hkul & Hpre & HQp)".
          iApply (Kdel_int_elim ac_p ac_v); [exact Logic.I | iFrame "Hac_l"].
          iApply Kseq_elim_ret_val.
          iApply (Kdel_int_elim confl_p confl); [exact Logic.I | iFrame "Hconfl"].
          iApply Hret_loop; iFrame "Hkul Hpre HQp". }
        (* `if (ac == 20)` *)
        iStep (wp_block_if_then_r inc_tu ρ_ac _ _ _ K_ac (bool_decide (ac_v = 20))
                  (ac_p |-> primR Tint 1$m (Vint ac_v)))
          with "Hac_l";
          [intros ?; apply wp_cmp_local_const;
             [reflexivity | exact Hib_ac | unfold int_bound; lia | reflexivity] |].
        iSplit.
        * iIntros (Hac20_b) "Hac_l"; apply bool_decide_eq_true_1 in Hac20_b.
          destruct Hp_ac as [[Hbad _] | [[Hbad _] | (_ & Hm_ac & Hp_ac_p & HA_ac & Hpost20_ac)]];
            [lia | lia |].
          iApply (isp_wp_bt0_clear_con_ret20_core ρ_ac _ this F_Added C_pending CB_pending
                    A_cur C_opt frozen_fn idt_ac Q
                    (ac_p |-> primR Tint 1$m (Vint ac_v) **
                     confl_p |-> primR Tint 1$m (Vint confl) **
                     kul_p |-> primR Tbool 1$m (Vbool false) ** PreLocals)
                    eq_refl eq_refl HA_ac
                    (ltac:(rewrite Hm_ac Hp_ac_p; exact Hfr_pr))
                    (ltac:(rewrite Hm_ac; exact Hpost20_ac))
                    with "[$Hmod $Hact_ac $HQ $Hac_l $Hconfl $Hkul $Hpre]").
          intros rp; iIntros "((Hac_l & Hconfl & Hkul & Hpre) & HQp)".
          iApply Kseq_elim_ret_val; iApply Hret_ac; iFrame "Hac_l Hconfl Hkul Hpre HQp".
        * iIntros (Hac_ne20) "Hac_l"; apply bool_decide_eq_false_1 in Hac_ne20.
          (* `if (ac == 0)` *)
          iStep (wp_block_if_then_r inc_tu ρ_ac _ _ [] K_ac (bool_decide (ac_v = 0))
                    (ac_p |-> primR Tint 1$m (Vint ac_v)))
            with "Hac_l";
            [intros ?; apply wp_cmp_local_const;
               [reflexivity | exact Hib_ac | exact int_bound_0 | reflexivity] |].
          iSplit.
          -- (* ============================================================ *)
             (* `ac == 0`: all assumptions & constraint satisfied on trail!  *)
             (* ============================================================ *)
             iIntros (Hac0_b) "Hac_l"; apply bool_decide_eq_true_1 in Hac0_b.
             destruct Hp_ac as [(_ & -> & Hass_pr & Hcon_pr) | [[Hbad _] | [Hbad _]]]; [|lia | lia].
             iDestruct "Hact_ac" as "[(Hst & (Hk & Hctrl_r) & Horig & Hprot & Hqry & Hscr & (Hkst & Hcore & Hheur & Hdb & Hwatch & Hocc & Hext)) _]".
             pose proof (kinv_core _ _ (iai_kernel _ _ _ _ Hact_pr)) as Hcwf_pr.
             set (done_b := bool_decide
               (idt_pr.(id_kd).(kd_core).(kc_trail_sz) + idt_pr.(id_kd).(kd_core).(kc_eliminated_vars) =
                idt_pr.(id_kd).(kd_core).(kc_max_var))).
             iStep (isp_wp_decl_k_all_assigned ρ_ac "done_vars"%pstring _
                       (Kseq (wp_block inc_tu ρ_ac []) K_ac)
                       this idt_pr.(id_ctrl).(ic_kp) 1 1 1 1
                       idt_pr.(id_kd).(kd_db).(kdb_num_clauses) idt_pr.(id_kd).(kd_core))
               with "Hmod Hk Hst Hkst Hcore";
               [reflexivity | exact Hcwf_pr |].
             iIntros (dv_p) "Hk Hst Hkst Hcore Hdv".
             set (ρ_dv := Rbind "done_vars"%pstring dv_p ρ_ac).
             set (K_dv := Kdel_bool dv_p (Kseq (wp_block inc_tu ρ_ac []) K_ac)).
             assert (Hret_dv : forall rp : ptr,
               dv_p |-> primR Tbool 1$m (Vbool done_b) **
               ac_p |-> primR Tint 1$m (Vint ac_v) **
               confl_p |-> primR Tint 1$m (Vint confl) **
               kul_p |-> primR Tbool 1$m (Vbool false) **
               PreLocals ** Q rp
               |-- K_dv (ReturnVal rp)).
             { intros rp; iIntros "(Hdv & Hac_l & Hconfl & Hkul & Hpre & HQp)".
               iApply (Kdel_bool_elim dv_p done_b); [exact Logic.I | iFrame "Hdv"].
               iApply Kseq_elim_ret_val; iApply Hret_ac; iFrame "Hac_l Hconfl Hkul Hpre HQp". }
             iAssert (inc_activeR this 1 F_Added C_pending CB_pending idt_pr)
               with "[Hst Hk Hctrl_r Horig Hprot Hqry Hscr Hkst Hcore Hheur Hdb Hwatch Hocc Hext]" as "Hact_pr";
               [unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR; iFrame; iPureIntro; exact Hact_pr|].
             iStep (wp_block_if_seq_r inc_tu ρ_dv _ _ _ [] K_dv done_b
                       (dv_p |-> primR Tbool 1$m (Vbool done_b)))
               with "Hdv";
               [intros ?; apply wp_op_local_bool_only; reflexivity |].
             iSplit; iIntros (Hdv_b) "Hdv".
             ++ (* `done_vars == true`: Helper 7 (`"bad"`, `"cur_lvl"`, `"ku_b"`)! *)
                pose proof (bool_decide_eq_true_1 _ Hdv_b) as Hsum_pr.
                iApply (isp_wp_check_sat_or_conflict ρ_dv "bad"%pstring "cur_lvl"%pstring "ku_b"%pstring
                          (Kseq (wp_block inc_tu ρ_dv []) K_dv)
                          this F_Added C_pending CB_pending A_cur C_opt frozen_fn idt_pr Q
                          (dv_p |-> primR Tbool 1$m (Vbool done_b) **
                           ac_p |-> primR Tint 1$m (Vint ac_v) **
                           confl_p |-> primR Tint 1$m (Vint confl) **
                           kul_p |-> primR Tbool 1$m (Vbool false) ** PreLocals)
                          ltac:(discriminate) ltac:(discriminate) eq_refl eq_refl
                          Hpu_pr Hac_pr Hnu_pr (ltac:(rewrite Hq_pr1; exact Hcon_ne))
                          Hsum_pr
                          (fun a Ha => proj1 (Hass_pr a Ha))
                          (fun Hhc => let '(ex_intro _ cl (conj H1 (conj H2 _))) := Hcon_pr Hhc in
                                      ex_intro _ cl (conj H1 H2))
                          (ltac:(rewrite Hq_pr1; exact HA1))
                          (ltac:(rewrite Hq_pr1; exact Hco1))
                          (ltac:(rewrite Hq_pr1; exact Hfc1))
                          (ltac:(rewrite Hmv_pr0 Hq_pr1; exact Hff1))
                          (ltac:(rewrite Hmv_pr0; exact Hfr_pr))
                          with "[$Hmod $Hact_pr $HQ $Hdv $Hac_l $Hconfl $Hkul $Hpre]").
                ** intros rp; iIntros "((Hdv & Hac_l & Hconfl & Hkul & Hpre) & HQp)".
                   iApply Kseq_elim_ret_val; iApply Hret_dv; iFrame "Hdv Hac_l Hconfl Hkul Hpre HQp".
                ** iIntros (idt_b (Hm_b & Hpu_b & Hac_b & Hnu_b & Hq_b & Hp_b & Hfu_b))
                     "Hact_b HQ (Hdv & Hac_l & Hconfl & Hkul & Hpre)".
                   iApply Kseq_elim_normal; iApply wp_block_nil.
                   iApply (Kdel_bool_elim dv_p done_b); [exact Logic.I | iFrame "Hdv"].
                   iApply Kseq_elim_normal; iApply wp_block_nil.
                   iApply (Kdel_int_elim ac_p ac_v); [exact Logic.I | iFrame "Hac_l"].
                   iApply Kseq_elim_normal.
                   unfold ss_ku; iApply (Hclose_iter ρ_c confl_p confl idt_b eq_refl Hlookup_ku
                     (eq_trans Hm_b Hmv_pr0) Hpu_b Hac_b Hnu_b (eq_trans Hq_b Hq_pr1)
                     (eq_trans (f_equal l_frozen Hp_b) Hfz_pr) ltac:(lia)
                     with "[$Hmod $Hconfl $Hkul $Hpre $Hact_b $HQ]").
             ++ (* ========================================================= *)
                (* `done_vars == false`: epoch check (`rrem > 0`) +          *)
                (* `if (!did_epoch) { reduce_search; decide_search; ... }`!  *)
                (* ========================================================= *)
                iDestruct "Hact_pr" as "[(Hst & (Hk & Hvc & Hpu & Hac & Hal) & Horig & Hprot & Hqry & Hscr & (Hkst & (Hm & Hku & Hl & Hc_r) & (Hcf_f & Hridx_f & Hnres_f & Hnred_f & Hninp_f & Hrrem_f & Hh_r) & Hdb & Hwatch & Hocc & Hext)) _]".
                pose proof (kinv_heur _ _ (iai_kernel _ _ _ _ Hact_pr)) as Hhwf_pr.
                pose proof (cwf_vars_bnd _ _ Hcwf_pr) as HN_pr_b.
                pose proof (cwf_lvl_bnd _ _ Hcwf_pr) as Hlvl_pr_b.
                pose proof (iai_al_bnd _ _ _ _ Hact_pr) as Hal_pr_b.
                pose proof (iswf_nreph_bnd _ _ (iai_scratch _ _ _ _ Hact_pr)) as Hnrph_b.
                pose proof (hwf_rrem_bnd _ _ Hhwf_pr) as Hrrem_b.
                pose proof (hwf_confl_bnd _ _ Hhwf_pr) as Hcf_pr_b.
                pose proof (hwf_ninp_bnd _ _ Hhwf_pr) as Hninp_b.
                pose proof (hwf_nres_bnd _ _ Hhwf_pr) as Hnres_b.
                set (rrem_v := idt_pr.(id_kd).(kd_heur).(kh_restarts_rem)).
                set (cf_v   := idt_pr.(id_kd).(kd_heur).(kh_conflicts)).
                set (ninp_v := idt_pr.(id_kd).(kd_heur).(kh_next_inprobe)).
                set (nres_v := idt_pr.(id_kd).(kd_heur).(kh_next_restart)).
                set (clvl_v := idt_pr.(id_kd).(kd_core).(kc_level)).
                assert (Hib_rrem : int_bound rrem_v) by (unfold rrem_v, int_bound; lia).
                assert (Hib_cfv  : int_bound cf_v)   by (unfold cf_v, int_bound; lia).
                assert (Hib_ninp : int_bound ninp_v) by (unfold ninp_v, int_bound; lia).
                assert (Hib_nres : int_bound nres_v) by (unfold nres_v, int_bound; lia).
                assert (Hib_clvl : int_bound clvl_v) by (unfold clvl_v, int_bound, MAX_KERNEL_VARS in *; lia).
                assert (Hib_al   : int_bound idt_pr.(id_ctrl).(ic_assump_level))
                  by (unfold int_bound, MAX_KERNEL_VARS in *; lia).
                assert (Hib_nrph : int_bound idt_pr.(id_scratch).(is_next_rephase))
                  by (unfold int_bound; lia).
                iApply (wp_decl_bool_const inc_tu ρ_dv "did_epoch"%pstring _
                          (Kseq (wp_block inc_tu ρ_dv []) K_dv) false); iIntros (de_p) "Hde".
                iStep (wp_decl_k_field_int _ "rrem"%pstring "restarts_rem"%pstring) with "Hk Hst Hkst Hrrem_f";
                  [reflexivity|]; iIntros (rrem_p) "Hk Hst Hkst Hrrem_f Hrrem_l".
                iStep (wp_decl_k_field_int _ "cf"%pstring "conflicts"%pstring) with "Hk Hst Hkst Hcf_f";
                  [reflexivity|]; iIntros (cf_p) "Hk Hst Hkst Hcf_f Hcf_l".
                iStep (wp_decl_k_field_int _ "ninp"%pstring "next_inprobe"%pstring) with "Hk Hst Hkst Hninp_f";
                  [reflexivity|]; iIntros (ninp_p) "Hk Hst Hkst Hninp_f Hninp_l".
                iStep (wp_decl_k_field_int _ "nres"%pstring "next_restart"%pstring) with "Hk Hst Hkst Hnres_f";
                  [reflexivity|]; iIntros (nres_p) "Hk Hst Hkst Hnres_f Hnres_l".
                iStep (wp_decl_k_field_int _ "cur_lvl"%pstring "level"%pstring) with "Hk Hst Hkst Hl";
                  [reflexivity|]; iIntros (clvl_p) "Hk Hst Hkst Hl Hclvl_l".
                lazymatch goal with |- _ (wp_block inc_tu ?rho_ep (_ :: ?ss_ep) ?K_ep0) =>
                  set (ρ_ep := rho_ep); set (ss_after_ep := ss_ep); set (K_ep := K_ep0)
                end.
                set (EpLocals :=
                  (clvl_p  |-> primR Tint 1$m (Vint clvl_v) **
                   nres_p  |-> primR Tint 1$m (Vint nres_v) **
                   ninp_p  |-> primR Tint 1$m (Vint ninp_v) **
                   cf_p    |-> primR Tint 1$m (Vint cf_v) **
                   rrem_p  |-> primR Tint 1$m (Vint rrem_v) **
                   dv_p    |-> primR Tbool 1$m (Vbool done_b) **
                   ac_p    |-> primR Tint 1$m (Vint ac_v) **
                   confl_p |-> primR Tint 1$m (Vint confl) **
                   kul_p   |-> primR Tbool 1$m (Vbool false) **
                   PreLocals)%I).
                assert (Hdel_ep_ret : forall (did_b : bool) (rp : ptr),
                  de_p |-> primR Tbool 1$m (Vbool did_b) ** EpLocals ** Q rp
                  |-- K_ep (ReturnVal rp)).
                { intros did_b rp; unfold EpLocals, K_ep.
                  iIntros "(Hde & (Hclvl_l & Hnres_l & Hninp_l & Hcf_l & Hrrem_l & Hdv & Hac_l & Hconfl & Hkul & Hpre) & HQp)".
                  iApply (Kdel_int_elim clvl_p clvl_v); [exact Logic.I | iFrame "Hclvl_l"].
                  iApply (Kdel_int_elim nres_p nres_v); [exact Logic.I | iFrame "Hnres_l"].
                  iApply (Kdel_int_elim ninp_p ninp_v); [exact Logic.I | iFrame "Hninp_l"].
                  iApply (Kdel_int_elim cf_p cf_v);     [exact Logic.I | iFrame "Hcf_l"].
                  iApply (Kdel_int_elim rrem_p rrem_v); [exact Logic.I | iFrame "Hrrem_l"].
                  iApply (Kdel_bool_elim de_p did_b);   [exact Logic.I | iFrame "Hde"].
                  iApply Kseq_elim_ret_val; iApply Hret_dv; iFrame "Hdv Hac_l Hconfl Hkul Hpre HQp". }
                (* Join continuation `Hafter_epoch` at line `51273` (`if (!did_epoch) { ... }`): *)
                assert (Hafter_epoch : forall (did_b : bool) (idt_ep : IncData),
                  idt_ep.(id_kd).(kd_core).(kc_max_var) = N0 ->
                  idt_ep.(id_ctrl).(ic_perm_unsat) = false ->
                  idt_ep.(id_ctrl).(ic_assump_conflict) = false ->
                  idt_ep.(id_kd).(kd_core).(kc_unsat) = false ->
                  idt_ep.(id_query) = idt1.(id_query) ->
                  idt_ep.(id_prot).(l_frozen) = idt1.(id_prot).(l_frozen) ->
                  (did_b = true  -> (kernel_solver_fuel idt_ep.(id_kd) < kernel_solver_fuel idt_pr.(id_kd))%nat) ->
                  (did_b = false -> idt_ep = idt_pr) ->
                  denoteModule inc_tu **
                  de_p |-> primR Tbool 1$m (Vbool did_b) **
                  EpLocals **
                  inc_activeR this 1 F_Added C_pending CB_pending idt_ep **
                  inc_solve_post_wand this F_Added C_pending CB_pending A_cur C_opt frozen_fn Q
                  |-- wp_block inc_tu ρ_ep ss_after_ep K_ep).
                { intros did_b idt_ep Hm_ep Hpu_ep Hac_ep Hnu_ep Hq_ep Hfz_ep Hdid_t Hdid_f.
                  iIntros "(#Hmod & Hde & Hep_l & Hact_ep & HQ)".
                  unfold ss_after_ep.
                  iStep (wp_block_if_then_r inc_tu ρ_ep _ _ [] K_ep (negb did_b)
                            (de_p |-> primR Tbool 1$m (Vbool did_b)))
                    with "Hde";
                    [intros ?; apply wp_cmp_not_local_bool; solve_local_inc |].
                  iSplit.
                  - (* `!did_epoch` (`did_b = false` -> `idt_ep = idt_pr`!): `reduce_search` + `decide_search`! *)
                    iIntros (Hndid) "Hde"; destruct did_b; [discriminate|].
                    pose proof (Hdid_f eq_refl) as ->.
                    iDestruct "Hact_ep" as "[(Hst & (Hk & Hctrl_r) & Horig & Hprot & Hqry & Hscr & (Hkst & Hcore & (Hcf2_f & Hridx2_f & Hnres2_f & Hnred2_f & Hh2_r) & Hdb & Hwatch & Hocc & Hext)) %Hact_pr']".
                    pose proof (kinv_heur _ _ (iai_kernel _ _ _ _ Hact_pr')) as Hhwf_pr'.
                    pose proof (hwf_nred_bnd _ _ Hhwf_pr') as Hnred_b.
                    set (nred_v := idt_pr.(id_kd).(kd_heur).(kh_next_reduce)).
                    assert (Hib_nred : int_bound nred_v) by (unfold nred_v, int_bound; lia).
                    iStep (wp_decl_k_field_int _ "cf2"%pstring "conflicts"%pstring) with "Hk Hst Hkst Hcf2_f";
                      [reflexivity|]; iIntros (cf2_p) "Hk Hst Hkst Hcf2_f Hcf2_l".
                    iStep (wp_decl_k_field_int _ "nred"%pstring "next_reduce"%pstring) with "Hk Hst Hkst Hnred2_f";
                      [reflexivity|]; iIntros (nred_p) "Hk Hst Hkst Hnred2_f Hnred_l".
                    lazymatch goal with |- _ (wp_block inc_tu ?rho_rd (_ :: ?ss_dc) ?K_rd0) =>
                      set (ρ_rd := rho_rd); set (ss_dec := ss_dc); set (K_rd := K_rd0)
                    end.
                    assert (Hafter_red : forall idt_rd : IncData,
                      idt_rd.(id_ctrl) = idt_pr.(id_ctrl) ->
                      idt_rd.(id_prot) = idt_pr.(id_prot) ->
                      idt_rd.(id_query) = idt_pr.(id_query) ->
                      idt_rd.(id_kd).(kd_core).(kc_max_var) = N0 ->
                      idt_rd.(id_kd).(kd_core).(kc_unsat) = false ->
                      (forall l : Z, assign_of_core idt_rd.(id_kd).(kd_core) l =
                                     assign_of_core idt_pr.(id_kd).(kd_core) l) ->
                      (forall v : Z, vlevel_of_core idt_rd.(id_kd).(kd_core) v =
                                     vlevel_of_core idt_pr.(id_kd).(kd_core) v) ->
                      kernel_solver_fuel idt_rd.(id_kd) = kernel_solver_fuel idt_pr.(id_kd) ->
                      denoteModule inc_tu **
                      nred_p |-> primR Tint 1$m (Vint nred_v) **
                      cf2_p  |-> primR Tint 1$m (Vint cf_v) **
                      de_p   |-> primR Tbool 1$m (Vbool false) **
                      EpLocals **
                      inc_activeR this 1 F_Added C_pending CB_pending idt_rd **
                      inc_solve_post_wand this F_Added C_pending CB_pending A_cur C_opt frozen_fn Q
                      |-- wp_block inc_tu ρ_rd ss_dec K_rd).
                    { intros idt_rd Hc_rd Hp_rd Hq_rd Hm_rd Hnu_rd Hass_rd Hvl_rd Hfu_rd.
                      iIntros "(#Hmod & Hnred_l & Hcf2_l & Hde & Hep_l & [(Hst & Hraw_rd_r) %Hact_rd] & HQ)".
                      assert (Hpu_rd : idt_rd.(id_ctrl).(ic_perm_unsat) = false) by (rewrite Hc_rd; exact Hpu_pr).
                      assert (Hac_rd : idt_rd.(id_ctrl).(ic_assump_conflict) = false) by (rewrite Hc_rd; exact Hac_pr).
                      assert (Hass_sat_rd : forall a : Z, In a (assump_list_of idt_rd.(id_query)) ->
                        assign_of_core idt_rd.(id_kd).(kd_core) a = 1 /\
                        vlevel_of_core idt_rd.(id_kd).(kd_core) (SatModel.lit_var a) <= idt_rd.(id_ctrl).(ic_assump_level)).
                      { rewrite Hq_rd Hc_rd; intros a Ha; rewrite Hass_rd Hvl_rd; exact (Hass_pr a Ha). }
                      assert (Hcon_sat_rd : idt_rd.(id_query).(iq_has_constraint) = true ->
                        exists cl : Z,
                          In cl (take (Z.to_nat idt_rd.(id_query).(iq_csz)) idt_rd.(id_query).(l_cbuf)) /\
                          assign_of_core idt_rd.(id_kd).(kd_core) cl = 1 /\
                          vlevel_of_core idt_rd.(id_kd).(kd_core) (SatModel.lit_var cl) <=
                            idt_rd.(id_ctrl).(ic_assump_level) + 1).
                      { rewrite !Hq_rd Hc_rd; intros Hhc; destruct (Hcon_pr Hhc) as [cl Hcl];
                          exists cl; rewrite Hass_rd Hvl_rd; exact Hcl. }
                      unfold ss_dec.
                      (* `int d = this->decide_search();` *)
                      iApply (wp_decl_inc_mcall0_int ρ_rd "d"%pstring
                                fn_inc_decide_search m_inc_decide_search _ K_rd this
                                (incCtrlR this 1 idt_rd.(id_ctrl) ** incOrigR this 1 idt_rd.(id_orig) **
                                 incProtR this 1 idt_rd.(id_prot) ** incQueryR this 1 idt_rd.(id_query) **
                                 incScratchR this 1 idt_rd.(id_scratch) **
                                 kernel_rawR idt_rd.(id_ctrl).(ic_kp) 1 idt_rd.(id_kd))
                                (fun d_v => Exists idt_dc : IncData,
                                   [| (d_v = 0 /\ idt_dc = idt_rd /\
                                       idt_rd.(id_kd).(kd_core).(kc_trail_sz) +
                                         idt_rd.(id_kd).(kd_core).(kc_eliminated_vars) = N0) \/
                                      (d_v <> 0 /\
                                       idt_dc.(id_ctrl) = idt_rd.(id_ctrl) /\
                                       idt_dc.(id_prot) = idt_rd.(id_prot) /\
                                       idt_dc.(id_query) = idt_rd.(id_query) /\
                                       idt_dc.(id_kd).(kd_core).(kc_max_var) = N0 /\
                                       idt_dc.(id_kd).(kd_core).(kc_unsat) = false /\
                                       (kernel_solver_fuel idt_dc.(id_kd) < kernel_solver_fuel idt_rd.(id_kd))%nat) |] **
                                   inc_activeR this 1 F_Added C_pending CB_pending idt_dc)
                                with "[$Hmod $Hst $Hraw_rd_r Hnred_l Hcf2_l Hde Hep_l HQ]");
                        [reflexivity | exact m_inc_decide_search_in_tu | reflexivity | eexists; reflexivity | |].
                      - intros Qm; iIntros "(Hst & Hraw_rd_r & HQm)".
                        iApply (wp_inc_decide_search this F_Added C_pending CB_pending idt_rd Qm
                                  Hpu_rd Hnu_rd Hass_sat_rd Hcon_sat_rd
                                  with "[Hst Hraw_rd_r HQm]").
                        iSplitL "Hst Hraw_rd_r"; [unfold inc_activeR, inc_rawR; iFrame; iPureIntro; exact Hact_rd|].
                        iIntros (rp d_v idt_dc Hp_dc) "Hact_dc Hrp".
                        iApply ("HQm" $! rp d_v with "[Hact_dc] Hrp"); iExists idt_dc; iFrame "Hact_dc"; iPureIntro.
                        destruct Hp_dc as [(Hd0 & Heq_dc & _ & Hsum_rd) |
                                           (Hdnz & Hc_d & _ & Hp_d & Hq_d & _ & Hm_d & Hnu_d & _ & _ & _ & _ & _ & _ & _ & Hfu_d)].
                        + left; rewrite Hm_rd in Hsum_rd; exact (conj Hd0 (conj Heq_dc Hsum_rd)).
                        + right; rewrite Hm_rd in Hm_d;
                            exact (conj Hdnz (conj Hc_d (conj Hp_d (conj Hq_d (conj Hm_d (conj Hnu_d Hfu_d)))))).
                      - iIntros (d_p d_v) "(%idt_dc & %Hp_dc & Hact_dc) Hd_l".
                        iDestruct (KernelProof.primR_int_bound d_p _ d_v with "Hd_l") as "[Hd_l %Hib_d]".
                        set (ρ_d := Rbind "d"%pstring d_p ρ_rd).
                        set (K_d := Kdel_int d_p K_rd).
                        (* `if (d == 0)` *)
                        iStep (wp_block_if_then_r inc_tu ρ_d _ _ [] K_d (bool_decide (d_v = 0))
                                  (d_p |-> primR Tint 1$m (Vint d_v)))
                          with "Hd_l";
                          [intros ?; apply wp_cmp_local_const;
                             [reflexivity | exact Hib_d | exact int_bound_0 | reflexivity] |].
                        iSplit.
                        + (* `d == 0`: Helper 7 (`"bad2"`, `"cur_lvl2"`, `"ku_b2"`)! *)
                          iIntros (Hd0_b) "Hd_l"; apply bool_decide_eq_true_1 in Hd0_b.
                          destruct Hp_dc as [(_ & -> & Hsum_rd) | (Hbad & _)]; [|congruence].
                          iApply (isp_wp_check_sat_or_conflict ρ_d "bad2"%pstring "cur_lvl2"%pstring "ku_b2"%pstring
                                    (Kseq (wp_block inc_tu ρ_d []) K_d)
                                    this F_Added C_pending CB_pending A_cur C_opt frozen_fn idt_rd Q
                                    (d_p    |-> primR Tint 1$m (Vint d_v) **
                                     nred_p |-> primR Tint 1$m (Vint nred_v) **
                                     cf2_p  |-> primR Tint 1$m (Vint cf_v) **
                                     de_p   |-> primR Tbool 1$m (Vbool false) ** EpLocals)
                                    ltac:(discriminate) ltac:(discriminate) eq_refl eq_refl
                                    Hpu_rd Hac_rd Hnu_rd
                                    (ltac:(rewrite Hq_rd Hq_pr1; exact Hcon_ne))
                                    (ltac:(rewrite Hm_rd; exact Hsum_rd))
                                    (fun a Ha => proj1 (Hass_sat_rd a Ha))
                                    (fun Hhc => let '(ex_intro _ cl (conj H1 (conj H2 _))) := Hcon_sat_rd Hhc in
                                                ex_intro _ cl (conj H1 H2))
                                    (ltac:(rewrite Hq_rd Hq_pr1; exact HA1))
                                    (ltac:(rewrite Hq_rd Hq_pr1; exact Hco1))
                                    (ltac:(rewrite Hq_rd Hq_pr1; exact Hfc1))
                                    (ltac:(rewrite Hm_rd Hq_rd Hq_pr1; exact Hff1))
                                    (ltac:(rewrite Hm_rd Hp_rd; exact Hfr_pr))
                                    with "[$Hmod $Hact_dc $HQ $Hd_l $Hnred_l $Hcf2_l $Hde $Hep_l]").
                          * intros rp; iIntros "((Hd_l & Hnred_l & Hcf2_l & Hde & Hep_l) & HQp)".
                            iApply Kseq_elim_ret_val.
                            iApply (Kdel_int_elim d_p d_v); [exact Logic.I | iFrame "Hd_l"].
                            unfold K_rd; iApply (Kdel_int_elim nred_p nred_v); [exact Logic.I | iFrame "Hnred_l"].
                            iApply (Kdel_int_elim cf2_p cf_v); [exact Logic.I | iFrame "Hcf2_l"].
                            iApply Kseq_elim_ret_val.
                            iApply Hdel_ep_ret; iFrame "Hde Hep_l HQp".
                          * iIntros (idt_b2 (Hm_b2 & Hpu_b2 & Hac_b2 & Hnu_b2 & Hq_b2 & Hp_b2 & Hfu_b2))
                              "Hact_b2 HQ (Hd_l & Hnred_l & Hcf2_l & Hde & Hep_l)".
                            iApply Kseq_elim_normal; iApply wp_block_nil.
                            iApply (Kdel_int_elim d_p d_v); [exact Logic.I | iFrame "Hd_l"].
                            unfold K_rd; iApply (Kdel_int_elim nred_p nred_v); [exact Logic.I | iFrame "Hnred_l"].
                            iApply (Kdel_int_elim cf2_p cf_v); [exact Logic.I | iFrame "Hcf2_l"].
                            iApply Kseq_elim_normal; iApply wp_block_nil.
                            unfold EpLocals, K_ep.
                            iDestruct "Hep_l" as "(Hclvl_l & Hnres_l & Hninp_l & Hcf_l & Hrrem_l & Hdv & Hac_l & Hconfl & Hkul & Hpre)".
                            iApply (Kdel_int_elim clvl_p clvl_v); [exact Logic.I | iFrame "Hclvl_l"].
                            iApply (Kdel_int_elim nres_p nres_v); [exact Logic.I | iFrame "Hnres_l"].
                            iApply (Kdel_int_elim ninp_p ninp_v); [exact Logic.I | iFrame "Hninp_l"].
                            iApply (Kdel_int_elim cf_p cf_v);     [exact Logic.I | iFrame "Hcf_l"].
                            iApply (Kdel_int_elim rrem_p rrem_v); [exact Logic.I | iFrame "Hrrem_l"].
                            iApply (Kdel_bool_elim de_p false);   [exact Logic.I | iFrame "Hde"].
                            iApply Kseq_elim_normal; iApply wp_block_nil.
                            iApply (Kdel_bool_elim dv_p done_b);  [exact Logic.I | iFrame "Hdv"].
                            iApply Kseq_elim_normal; iApply wp_block_nil.
                            iApply (Kdel_int_elim ac_p ac_v);     [exact Logic.I | iFrame "Hac_l"].
                            iApply Kseq_elim_normal.
                            unfold ss_ku; iApply (Hclose_iter ρ_c confl_p confl idt_b2 eq_refl Hlookup_ku
                              (eq_trans Hm_b2 Hm_rd) Hpu_b2 Hac_b2 Hnu_b2 (eq_trans Hq_b2 (eq_trans Hq_rd Hq_pr1))
                              (eq_trans (f_equal l_frozen Hp_b2) (eq_trans (f_equal l_frozen Hp_rd) Hfz_pr)) ltac:(lia)
                              with "[$Hmod $Hconfl $Hkul $Hpre $Hact_b2 $HQ]").
                        + (* `d != 0`: strict fuel decrease! *)
                          iIntros (Hdnz_b) "Hd_l"; apply bool_decide_eq_false_1 in Hdnz_b.
                          destruct Hp_dc as [(Hbad & _) | (_ & Hc_d & Hp_d & Hq_d & Hm_d & Hnu_d & Hfu_d)]; [congruence|].
                          iApply wp_block_nil.
                          iApply (Kdel_int_elim d_p d_v); [exact Logic.I | iFrame "Hd_l"].
                          unfold K_rd; iApply (Kdel_int_elim nred_p nred_v); [exact Logic.I | iFrame "Hnred_l"].
                          iApply (Kdel_int_elim cf2_p cf_v); [exact Logic.I | iFrame "Hcf2_l"].
                          iApply Kseq_elim_normal; iApply wp_block_nil.
                          unfold EpLocals, K_ep.
                          iDestruct "Hep_l" as "(Hclvl_l & Hnres_l & Hninp_l & Hcf_l & Hrrem_l & Hdv & Hac_l & Hconfl & Hkul & Hpre)".
                          iApply (Kdel_int_elim clvl_p clvl_v); [exact Logic.I | iFrame "Hclvl_l"].
                          iApply (Kdel_int_elim nres_p nres_v); [exact Logic.I | iFrame "Hnres_l"].
                          iApply (Kdel_int_elim ninp_p ninp_v); [exact Logic.I | iFrame "Hninp_l"].
                          iApply (Kdel_int_elim cf_p cf_v);     [exact Logic.I | iFrame "Hcf_l"].
                          iApply (Kdel_int_elim rrem_p rrem_v); [exact Logic.I | iFrame "Hrrem_l"].
                          iApply (Kdel_bool_elim de_p false);   [exact Logic.I | iFrame "Hde"].
                          iApply Kseq_elim_normal; iApply wp_block_nil.
                          iApply (Kdel_bool_elim dv_p done_b);  [exact Logic.I | iFrame "Hdv"].
                          iApply Kseq_elim_normal; iApply wp_block_nil.
                          iApply (Kdel_int_elim ac_p ac_v);     [exact Logic.I | iFrame "Hac_l"].
                          iApply Kseq_elim_normal.
                          unfold ss_ku; iApply (Hclose_iter ρ_c confl_p confl idt_dc eq_refl Hlookup_ku
                            Hm_d ltac:(rewrite Hc_d; exact Hpu_rd) ltac:(rewrite Hc_d; exact Hac_rd)
                            Hnu_d (eq_trans Hq_d (eq_trans Hq_rd Hq_pr1))
                            (eq_trans (f_equal l_frozen Hp_d) (eq_trans (f_equal l_frozen Hp_rd) Hfz_pr)) ltac:(lia)
                            with "[$Hmod $Hconfl $Hkul $Hpre $Hact_dc $HQ]"). }
                    (* `if (cf2 >= nred) { this->reduce_search(); }` *)
                    iStep (wp_block_if_then_r inc_tu ρ_rd _ _ ss_dec K_rd
                              (bool_decide (cf_v >= nred_v))
                              (cf2_p  |-> primR Tint 1$m (Vint cf_v) **
                               nred_p |-> primR Tint 1$m (Vint nred_v)))
                      with "Hcf2_l Hnred_l";
                      [intros ?; apply wp_cmp_locals;
                         [solve_local_inc | solve_local_inc | exact Hib_cfv | exact Hib_nred | reflexivity] |].
                    iSplit.
                    * iIntros (_) "[Hcf2_l Hnred_l]".
                      iApply (wp_stmt_inc_mcall0_void ρ_rd fn_inc_reduce_search m_inc_reduce_search
                                [] _ this 1
                                (incCtrlR this 1 idt_pr.(id_ctrl) ** incOrigR this 1 idt_pr.(id_orig) **
                                 incProtR this 1 idt_pr.(id_prot) ** incQueryR this 1 idt_pr.(id_query) **
                                 incScratchR this 1 idt_pr.(id_scratch) **
                                 kernel_rawR idt_pr.(id_ctrl).(ic_kp) 1 idt_pr.(id_kd))
                                (Exists idt_rd : IncData,
                                   [| idt_rd.(id_ctrl) = idt_pr.(id_ctrl) /\
                                      idt_rd.(id_prot) = idt_pr.(id_prot) /\
                                      idt_rd.(id_query) = idt_pr.(id_query) /\
                                      idt_rd.(id_kd).(kd_core).(kc_max_var) = N0 /\
                                      idt_rd.(id_kd).(kd_core).(kc_unsat) = false /\
                                      (forall l : Z, assign_of_core idt_rd.(id_kd).(kd_core) l =
                                                     assign_of_core idt_pr.(id_kd).(kd_core) l) /\
                                      (forall v : Z, vlevel_of_core idt_rd.(id_kd).(kd_core) v =
                                                     vlevel_of_core idt_pr.(id_kd).(kd_core) v) /\
                                      kernel_solver_fuel idt_rd.(id_kd) = kernel_solver_fuel idt_pr.(id_kd) |] **
                                   inc_activeR this 1 F_Added C_pending CB_pending idt_rd)
                                with "[$Hmod $Hst Hk Hctrl_r Horig Hprot Hqry Hscr Hkst Hcore Hcf2_f Hridx2_f Hnres2_f Hnred2_f Hh2_r Hdb Hwatch Hocc Hext Hnred_l Hcf2_l Hde Hep_l HQ]");
                        [reflexivity | exact m_inc_reduce_search_in_tu | reflexivity | eexists; reflexivity | |].
                      -- intros Qm; iIntros "(Hst & Hraw_pr_r & HQm)".
                         iApply (wp_inc_reduce_search this F_Added C_pending CB_pending idt_pr Qm
                                   with "[Hst Hraw_pr_r HQm]").
                         iSplitL "Hst Hraw_pr_r"; [unfold inc_activeR, inc_rawR; iFrame; iPureIntro; exact Hact_pr'|].
                         iIntros (rp idt_rd Hp_rd) "Hact_rd Hrp".
                         destruct Hp_rd as (Hc_r & _ & Hp_r & Hq_r & _ & Hm_r & Hnu_r & _ & _ & _ & _ & Ha_r & _ & Hvl_r & _ & _ & _ & _ & _ & _ & _ & _ & Hfu_r).
                         iApply ("HQm" with "[Hact_rd] Hrp"); iExists idt_rd; iFrame "Hact_rd"; iPureIntro.
                         exact (conj Hc_r (conj Hp_r (conj Hq_r (conj (eq_trans Hm_r Hmv_pr0)
                                  (conj (eq_trans Hnu_r Hnu_pr) (conj Ha_r (conj Hvl_r Hfu_r))))))).
                      -- iSplitL "Hk Hctrl_r Horig Hprot Hqry Hscr Hkst Hcore Hcf2_f Hridx2_f Hnres2_f Hnred2_f Hh2_r Hdb Hwatch Hocc Hext";
                           [unfold incCtrlR, kernel_rawR, heurR; iFrame|].
                         iIntros "(%idt_rd & (%Hc_r & %Hp_r & %Hq_r & %Hm_r & %Hnu_r & %Ha_r & %Hvl_r & %Hfu_r) & Hact_rd)".
                         iApply wp_block_nil; iApply Kseq_elim_normal.
                         iApply (Hafter_red idt_rd Hc_r Hp_r Hq_r Hm_r Hnu_r Ha_r Hvl_r Hfu_r
                                   with "[$Hmod $Hnred_l $Hcf2_l $Hde $Hep_l $Hact_rd $HQ]").
                    * iIntros (_) "[Hcf2_l Hnred_l]".
                      iApply (Hafter_red idt_pr eq_refl eq_refl eq_refl Hmv_pr0 Hnu_pr
                                (fun _ => eq_refl) (fun _ => eq_refl) eq_refl
                                with "[$Hmod $Hnred_l $Hcf2_l $Hde $Hep_l Hst Hk Hctrl_r Horig Hprot Hqry Hscr Hkst Hcore Hcf2_f Hridx2_f Hnres2_f Hnred2_f Hh2_r Hdb Hwatch Hocc Hext $HQ]").
                      unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, heurR; iFrame; iPureIntro; exact Hact_pr'.
                  - (* `did_epoch == true`: epoch transition already strictly decreased fuel! *)
                    iIntros (Hdid) "Hde"; destruct did_b; [|discriminate].
                    pose proof (Hdid_t eq_refl) as Hfu_ep_lt.
                    iApply wp_block_nil.
                    unfold EpLocals, K_ep.
                    iDestruct "Hep_l" as "(Hclvl_l & Hnres_l & Hninp_l & Hcf_l & Hrrem_l & Hdv & Hac_l & Hconfl & Hkul & Hpre)".
                    iApply (Kdel_int_elim clvl_p clvl_v); [exact Logic.I | iFrame "Hclvl_l"].
                    iApply (Kdel_int_elim nres_p nres_v); [exact Logic.I | iFrame "Hnres_l"].
                    iApply (Kdel_int_elim ninp_p ninp_v); [exact Logic.I | iFrame "Hninp_l"].
                    iApply (Kdel_int_elim cf_p cf_v);     [exact Logic.I | iFrame "Hcf_l"].
                    iApply (Kdel_int_elim rrem_p rrem_v); [exact Logic.I | iFrame "Hrrem_l"].
                    iApply (Kdel_bool_elim de_p true);    [exact Logic.I | iFrame "Hde"].
                    iApply Kseq_elim_normal; iApply wp_block_nil.
                    iApply (Kdel_bool_elim dv_p done_b);  [exact Logic.I | iFrame "Hdv"].
                    iApply Kseq_elim_normal; iApply wp_block_nil.
                    iApply (Kdel_int_elim ac_p ac_v);     [exact Logic.I | iFrame "Hac_l"].
                    iApply Kseq_elim_normal.
                    unfold ss_ku; iApply (Hclose_iter ρ_c confl_p confl idt_ep eq_refl Hlookup_ku
                      Hm_ep Hpu_ep Hac_ep Hnu_ep Hq_ep Hfz_ep ltac:(lia)
                      with "[$Hmod $Hconfl $Hkul $Hpre $Hact_ep $HQ]"). }
                (* Step `if (rrem > 0) { ... }` into `Hafter_epoch`! *)
                iStep (wp_block_if_then_r inc_tu ρ_ep _ _ ss_after_ep K_ep
                          (bool_decide (rrem_v > 0))
                          (rrem_p |-> primR Tint 1$m (Vint rrem_v)))
                  with "Hrrem_l";
                  [intros ?; apply wp_cmp_local_const;
                     [solve_local_inc | exact Hib_rrem | exact int_bound_0 | reflexivity] |].
                iSplit.
                ** (* `rrem > 0`: 3-way `if (cf >= ninp) ... else if (cf >= next_rephase) ... else if (cur_lvl > assump_level) ...` *)
                   iIntros (Hrrem_gt) "Hrrem_l"; apply bool_decide_eq_true_1 in Hrrem_gt.
                   assert (Hrrem_pos : 0 < rrem_v) by lia.
                   set (h_dec := heur_set_restarts_rem idt_pr.(id_kd).(kd_heur) (rrem_v - 1)).
                   set (idt_dec := idt_with_heur idt_pr h_dec).
                   pose proof (active_with_heur_preserves_inv F_Added C_pending CB_pending idt_pr h_dec
                                 Hact_pr (isp_heur_dec_restarts_wf _ _ Hhwf_pr Hrrem_pos)) as Hact_dec.
                   (* Branch 1 vs `else`: `cf >= ninp` *)
                   iStep (wp_block_if_elif_r_inc ρ_ep _ _ _ []
                             (Kseq (wp_block inc_tu ρ_ep ss_after_ep) K_ep)
                             (bool_decide (cf_v >= ninp_v))
                             (cf_p   |-> primR Tint 1$m (Vint cf_v) **
                              ninp_p |-> primR Tint 1$m (Vint ninp_v)))
                     with "Hcf_l Hninp_l";
                     [intros ?; apply wp_cmp_locals;
                        [solve_local_inc | solve_local_inc | exact Hib_cfv | exact Hib_ninp | reflexivity] |].
                   iSplit.
                   --- (* Epoch 1 (`cf >= ninp`): `restarts_rem = rrem - 1; inprocess_full(); if (ku_inp) return 20; did_epoch = true;` *)
                       iIntros (_) "[Hcf_l Hninp_l]".
                       iStep (wp_block_assign_k_field_int_r inc_tu ρ_ep "restarts_rem"%pstring
                                 (Ebinop Bsub (Ecast Cl2r (Evar "rrem"%pstring Tint)) (Eint 1 Tint) Tint)
                                 _ _ this idt_pr.(id_ctrl).(ic_kp) 1 1 1 rrem_v (rrem_v - 1)
                                 (rrem_p |-> primR Tint 1$m (Vint rrem_v)))
                         with "Hk Hst Hkst Hrrem_f Hrrem_l";
                         [exact cadical_inc_tu_cpp17 | reflexivity |
                          intros Kr; iIntros "[(Hk & Hst & Hkst & Hrrem_f & Hrrem_l) HKr]";
                          iApply (wp_op_bin_int inc_tu ρ_ep Bsub _ _ rrem_v 1 (rrem_v - 1)
                                    (rrem_p |-> primR Tint 1$m (Vint rrem_v))
                                    with "[$Hrrem_l Hk Hst Hkst Hrrem_f HKr]");
                            [reflexivity | reflexivity | exact Hib_rrem | exact int_bound_1 |
                             unfold int_bound; lia | reflexivity |
                             intros K1; apply wp_op_local_int_only; solve_local_inc |
                             intros K2; apply wp_op_int_ft; exact int_bound_1 |
                             iIntros (ft Hft) "Hrrem_l"; iApply ("HKr" with "[%] [$Hk $Hst $Hkst $Hrrem_f $Hrrem_l]"); exact Hft] |].
                       iIntros "Hk Hst Hkst Hrrem_f Hrrem_l".
                       iApply (wp_stmt_inc_mcall0_void ρ_ep fn_inc_inprocess_full m_inc_inprocess_full
                                 _ _ this 1
                                 (incCtrlR this 1 idt_dec.(id_ctrl) ** incOrigR this 1 idt_dec.(id_orig) **
                                  incProtR this 1 idt_dec.(id_prot) ** incQueryR this 1 idt_dec.(id_query) **
                                  incScratchR this 1 idt_dec.(id_scratch) **
                                  kernel_rawR idt_dec.(id_ctrl).(ic_kp) 1 idt_dec.(id_kd))
                                 (Exists idt_inp : IncData,
                                    [| IncOrchPost idt_dec idt_inp |] **
                                    inc_activeR this 1 F_Added C_pending CB_pending idt_inp)
                                 with "[$Hmod $Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hku Hl Hc_r Hcf_f Hridx_f Hnres_f Hnred_f Hninp_f Hrrem_f Hh_r Hdb Hwatch Hocc Hext Hde Hclvl_l Hnres_l Hninp_l Hcf_l Hrrem_l Hdv Hac_l Hconfl Hkul Hpre HQ]");
                         [reflexivity | exact m_inc_inprocess_full_in_tu | reflexivity | eexists; reflexivity | |].
                       +++ intros Qm; iIntros "(Hst & Hraw_d_r & HQm)".
                           iApply (wp_inc_inprocess_full this F_Added C_pending CB_pending idt_dec Qm
                                     with "[Hst Hraw_d_r HQm]").
                           iSplitL "Hst Hraw_d_r"; [unfold inc_activeR, inc_rawR; iFrame; iPureIntro; exact Hact_dec|].
                           iIntros (rp idt_inp Ho_i) "Hact_i Hrp".
                           iApply ("HQm" with "[Hact_i] Hrp"); iExists idt_inp; iFrame "Hact_i"; iPureIntro; exact Ho_i.
                       +++ iSplitL "Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hku Hl Hc_r Hcf_f Hridx_f Hnres_f Hnred_f Hninp_f Hrrem_f Hh_r Hdb Hwatch Hocc Hext";
                             [unfold incCtrlR, kernel_rawR, coreR, heurR; simpl; iFrame|].
                           iIntros "(%idt_inp & %Ho_inp & [(Hst & (Hk & Hvc & Hpu & Hac & Hal) & Horig & Hprot & Hqry & Hscr & (Hkst & (Hm & Hku & Hc_r) & Hkd_r)) %Hact_inp])".
                           destruct Ho_inp as (Hm_i & _ & _ & Hac_i & _ & Hq_i & _ & _ & Hfz_i & _ & Hrr_i & _ & Hnu_i).
                           simpl in Hm_i, Hac_i, Hq_i, Hfz_i, Hrr_i.
                           iStep (wp_decl_k_field_bool ρ_ep "ku_inp"%pstring "unsat"%pstring)
                             with "Hk Hst Hkst Hku";
                             [reflexivity|]; iIntros (kui_p) "Hk Hst Hkst Hku Hkui".
                           set (ρ_kui := Rbind "ku_inp"%pstring kui_p ρ_ep).
                           iStep (wp_block_if_then_r inc_tu ρ_kui _ _ _ _
                                     idt_inp.(id_kd).(kd_core).(kc_unsat)
                                     (kui_p |-> primR Tbool 1$m (Vbool idt_inp.(id_kd).(kd_core).(kc_unsat))))
                             with "Hkui";
                             [intros ?; apply wp_op_local_bool_only; reflexivity |].
                           iSplit.
                           *** iIntros (Hkui_t) "Hkui".
                               iApply (isp_wp_perm_unsat_clear_con_ret20_active ρ_kui _ this
                                         F_Added C_pending CB_pending A_cur C_opt frozen_fn idt_inp Q
                                         (kui_p |-> primR Tbool 1$m (Vbool idt_inp.(id_kd).(kd_core).(kc_unsat)) **
                                          de_p  |-> primR Tbool 1$m (Vbool false) ** EpLocals)
                                         eq_refl eq_refl Hkui_t
                                         (ltac:(rewrite Hq_i Hq_pr1; exact HA1))
                                         (ltac:(rewrite Hq_i Hq_pr1; exact Hfc1))
                                         (ltac:(rewrite Hm_i Hmv_pr0 Hq_i Hq_pr1; exact Hff1))
                                         (ltac:(unfold frozen_fn_of; rewrite Hm_i Hmv_pr0 Hfz_i; exact Hfr_pr))
                                         with "[Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hku Hc_r Hkd_r $HQ Hkui Hde Hclvl_l Hnres_l Hninp_l Hcf_l Hrrem_l Hdv Hac_l Hconfl Hkul Hpre]").
                               ---- intros rp; iIntros "((Hkui & Hde & Hep_l) & HQp)".
                                    iApply Kseq_elim_ret_val.
                                    iApply (Kdel_bool_elim kui_p _); [exact Logic.I | iFrame "Hkui"].
                                    iApply Kseq_elim_ret_val; iApply Kseq_elim_ret_val.
                                    iApply (Hdel_ep_ret false rp); iFrame "Hde Hep_l HQp".
                               ---- iSplitL "Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hku Hc_r Hkd_r";
                                      [unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; iFrame; iPureIntro; exact Hact_inp |
                                       unfold EpLocals; iFrame].
                           *** iIntros (Hkui_f) "Hkui".
                               destruct (Hnu_i Hkui_f) as (Hpu_i & _ & _).
                               pose proof (inc_epoch_step_fuel_lt idt_pr.(id_kd) idt_inp.(id_kd)
                                             Hrrem_pos Hm_i Hrr_i) as Hfu_i_lt.
                               iStep (wp_stmt_set_local_bool inc_tu ρ_kui "did_epoch"%pstring [] _ de_p false true)
                                 with "Hde";
                                 [exact cadical_inc_tu_cpp17 | solve_local_inc |]; iIntros "Hde".
                               iApply wp_block_nil.
                               iApply (Kdel_bool_elim kui_p _); [exact Logic.I | iFrame "Hkui"].
                               iApply Kseq_elim_normal; iApply wp_block_nil; iApply Kseq_elim_normal.
                               iApply (Hafter_epoch true idt_inp
                                         (eq_trans Hm_i Hmv_pr0) Hpu_i (eq_trans Hac_i Hac_pr) Hkui_f
                                         (eq_trans Hq_i Hq_pr1) (eq_trans Hfz_i Hfz_pr)
                                         (fun _ => Hfu_i_lt) (fun Hbad => ltac:(discriminate))
                                         with "[$Hmod $Hde Hclvl_l Hnres_l Hninp_l Hcf_l Hrrem_l Hdv Hac_l Hconfl Hkul Hpre Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hku Hc_r Hkd_r $HQ]").
                               iSplitL "Hclvl_l Hnres_l Hninp_l Hcf_l Hrrem_l Hdv Hac_l Hconfl Hkul Hpre";
                                 [unfold EpLocals; iFrame |
                                  unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; iFrame; iPureIntro; exact Hact_inp].
                   --- (* Else of `cf >= ninp`: `if (cf >= this->next_rephase) ... else ...` *)
                       iIntros (_) "[Hcf_l Hninp_l]".
                       iEval (unfold incScratchR) in "Hscr".
                       iDestruct "Hscr" as "(Hrc_f & Hrng_f & Hnrph_f & Hscr_r)".
                       iStep (wp_if_r_inc ρ_ep _ _ _ _
                                 (bool_decide (cf_v >= idt_pr.(id_scratch).(is_next_rephase)))
                                 (cf_p |-> primR Tint 1$m (Vint cf_v) **
                                  this ,, _field (Field inc_cls (field_name.Id "next_rephase"%pstring))
                                    |-> primR Tint 1$m (Vint idt_pr.(id_scratch).(is_next_rephase)) **
                                  this |-> structR inc_cls 1$m))
                         with "Hcf_l Hnrph_f Hst";
                         [intros ?; apply (wp_cmp_local_field inc_tu ρ_ep Bge "cf"%pstring inc_cls "next_rephase"%pstring
                                             cf_p this 1 1 1 cf_v idt_pr.(id_scratch).(is_next_rephase));
                            [solve_local_inc | reflexivity | exact Hib_cfv | exact Hib_nrph | reflexivity] |].
                       iSplit.
                       +++ (* Epoch 2 (`cf >= next_rephase`): `restarts_rem = rrem - 1; rephase_round(); did_epoch = true;` *)
                           iIntros (_) "(Hcf_l & Hnrph_f & Hst)".
                           iApply wp_seq.
                           iStep (wp_block_assign_k_field_int_r inc_tu ρ_ep "restarts_rem"%pstring
                                     (Ebinop Bsub (Ecast Cl2r (Evar "rrem"%pstring Tint)) (Eint 1 Tint) Tint)
                                     _ _ this idt_pr.(id_ctrl).(ic_kp) 1 1 1 rrem_v (rrem_v - 1)
                                     (rrem_p |-> primR Tint 1$m (Vint rrem_v)))
                             with "Hk Hst Hkst Hrrem_f Hrrem_l";
                             [exact cadical_inc_tu_cpp17 | reflexivity |
                              intros Kr; iIntros "[(Hk & Hst & Hkst & Hrrem_f & Hrrem_l) HKr]";
                              iApply (wp_op_bin_int inc_tu ρ_ep Bsub _ _ rrem_v 1 (rrem_v - 1)
                                        (rrem_p |-> primR Tint 1$m (Vint rrem_v))
                                        with "[$Hrrem_l Hk Hst Hkst Hrrem_f HKr]");
                                [reflexivity | reflexivity | exact Hib_rrem | exact int_bound_1 |
                                 unfold int_bound; lia | reflexivity |
                                 intros K1; apply wp_op_local_int_only; solve_local_inc |
                                 intros K2; apply wp_op_int_ft; exact int_bound_1 |
                                 iIntros (ft Hft) "Hrrem_l"; iApply ("HKr" with "[%] [$Hk $Hst $Hkst $Hrrem_f $Hrrem_l]"); exact Hft] |].
                           iIntros "Hk Hst Hkst Hrrem_f Hrrem_l".
                           iApply (wp_stmt_inc_mcall0_void ρ_ep fn_inc_rephase m_inc_rephase
                                     _ _ this 1
                                     (incCtrlR this 1 idt_dec.(id_ctrl) ** incOrigR this 1 idt_dec.(id_orig) **
                                      incProtR this 1 idt_dec.(id_prot) ** incQueryR this 1 idt_dec.(id_query) **
                                      incScratchR this 1 idt_dec.(id_scratch) **
                                      kernel_rawR idt_dec.(id_ctrl).(ic_kp) 1 idt_dec.(id_kd))
                                     (Exists idt_rp : IncData,
                                        [| idt_rp.(id_prot)  = idt_pr.(id_prot) /\
                                           idt_rp.(id_query) = idt1.(id_query) /\
                                           idt_rp.(id_kd).(kd_heur) = h_dec /\
                                           idt_rp.(id_kd).(kd_core).(kc_max_var) = N0 /\
                                           idt_rp.(id_ctrl).(ic_perm_unsat) = false /\
                                           idt_rp.(id_ctrl).(ic_assump_conflict) = false /\
                                           idt_rp.(id_kd).(kd_core).(kc_unsat) = false |] **
                                        inc_activeR this 1 F_Added C_pending CB_pending idt_rp)
                                     with "[$Hmod $Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hrc_f Hrng_f Hnrph_f Hscr_r Hkst Hm Hku Hl Hc_r Hcf_f Hridx_f Hnres_f Hnred_f Hninp_f Hrrem_f Hh_r Hdb Hwatch Hocc Hext Hde Hclvl_l Hnres_l Hninp_l Hcf_l Hrrem_l Hdv Hac_l Hconfl Hkul Hpre HQ]");
                             [reflexivity | exact m_inc_rephase_in_tu | reflexivity | eexists; reflexivity | |].
                           *** intros Qm; iIntros "(Hst & Hraw_d_r & HQm)".
                               iApply (wp_inc_rephase_round this F_Added C_pending CB_pending idt_dec Qm
                                         with "[Hst Hraw_d_r HQm]").
                               iSplitL "Hst Hraw_d_r"; [unfold inc_activeR, inc_rawR; iFrame; iPureIntro; exact Hact_dec|].
                               iIntros (rp idt_rp (_ & Hp_r & Hq_r & Hh_r & Hm_r & Hpu_r & Hac_r & Hnu_r & _)) "Hact_r Hrp".
                               iApply ("HQm" with "[Hact_r] Hrp"); iExists idt_rp; iFrame "Hact_r"; iPureIntro.
                               exact (conj Hp_r (conj (eq_trans Hq_r Hq_pr1) (conj Hh_r
                                        (conj (eq_trans Hm_r Hmv_pr0)
                                        (conj (eq_trans Hpu_r Hpu_pr)
                                        (conj (eq_trans Hac_r Hac_pr) (eq_trans Hnu_r Hnu_pr))))))).
                           *** iSplitL "Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hrc_f Hrng_f Hnrph_f Hscr_r Hkst Hm Hku Hl Hc_r Hcf_f Hridx_f Hnres_f Hnred_f Hninp_f Hrrem_f Hh_r Hdb Hwatch Hocc Hext";
                                 [unfold incCtrlR, incScratchR, kernel_rawR, coreR, heurR; simpl; iFrame|].
                               iIntros "(%idt_rp & (%Hp_r & %Hq_r & %Hh_r & %Hm_r & %Hpu_r & %Hac_r & %Hnu_r) & Hact_rp)".
                               pose proof (inc_epoch_step_fuel_lt idt_pr.(id_kd) idt_rp.(id_kd)
                                             Hrrem_pos (eq_trans Hm_r (eq_sym Hmv_pr0))
                                             (ltac:(rewrite Hh_r; reflexivity))) as Hfu_rp_lt.
                               iStep (wp_stmt_set_local_bool inc_tu ρ_ep "did_epoch"%pstring [] _ de_p false true)
                                 with "Hde";
                                 [exact cadical_inc_tu_cpp17 | solve_local_inc |]; iIntros "Hde".
                               iApply wp_block_nil; iApply Kseq_elim_normal; iApply wp_block_nil; iApply Kseq_elim_normal.
                               iApply (Hafter_epoch true idt_rp Hm_r Hpu_r Hac_r Hnu_r Hq_r
                                         (eq_trans (f_equal l_frozen Hp_r) Hfz_pr)
                                         (fun _ => Hfu_rp_lt) (fun Hbad => ltac:(discriminate))
                                         with "[$Hmod $Hde $Hact_rp $HQ Hclvl_l Hnres_l Hninp_l Hcf_l Hrrem_l Hdv Hac_l Hconfl Hkul Hpre]").
                               unfold EpLocals; iFrame.
                       +++ (* Else of `cf >= next_rephase`: `if (cur_lvl > this->assump_level) { if (cf >= nres) { ... } }` *)
                           iIntros (_) "(Hcf_l & Hnrph_f & Hst)".
                           iStep (wp_if_then_r_inc ρ_ep _ _ [] _
                                     (bool_decide (clvl_v > idt_pr.(id_ctrl).(ic_assump_level)))
                                     (clvl_p |-> primR Tint 1$m (Vint clvl_v) **
                                      this ,, _field (Field inc_cls (field_name.Id "assump_level"%pstring))
                                        |-> primR Tint 1$m (Vint idt_pr.(id_ctrl).(ic_assump_level)) **
                                      this |-> structR inc_cls 1$m))
                             with "Hclvl_l Hal Hst";
                             [intros ?; apply (wp_cmp_local_field inc_tu ρ_ep Bgt "cur_lvl"%pstring inc_cls "assump_level"%pstring
                                                 clvl_p this 1 1 1 clvl_v idt_pr.(id_ctrl).(ic_assump_level));
                                [solve_local_inc | reflexivity | exact Hib_clvl | exact Hib_al | reflexivity] |].
                           iSplit.
                           *** iIntros (_) "(Hclvl_l & Hal & Hst)".
                               iStep (wp_block_if_then_r inc_tu ρ_ep _ _ [] _
                                         (bool_decide (cf_v >= nres_v))
                                         (cf_p   |-> primR Tint 1$m (Vint cf_v) **
                                          nres_p |-> primR Tint 1$m (Vint nres_v)))
                                 with "Hcf_l Hnres_l";
                                 [intros ?; apply wp_cmp_locals;
                                    [solve_local_inc | solve_local_inc | exact Hib_cfv | exact Hib_nres | reflexivity] |].
                               iSplit.
                               ---- (* Epoch 3 (`cf >= nres`): `restarts_rem = rrem - 1; restart_search(); did_epoch = true;` *)
                                    iIntros (_) "[Hcf_l Hnres_l]".
                                    iStep (wp_block_assign_k_field_int_r inc_tu ρ_ep "restarts_rem"%pstring
                                              (Ebinop Bsub (Ecast Cl2r (Evar "rrem"%pstring Tint)) (Eint 1 Tint) Tint)
                                              _ _ this idt_pr.(id_ctrl).(ic_kp) 1 1 1 rrem_v (rrem_v - 1)
                                              (rrem_p |-> primR Tint 1$m (Vint rrem_v)))
                                      with "Hk Hst Hkst Hrrem_f Hrrem_l";
                                      [exact cadical_inc_tu_cpp17 | reflexivity |
                                       intros Kr; iIntros "[(Hk & Hst & Hkst & Hrrem_f & Hrrem_l) HKr]";
                                       iApply (wp_op_bin_int inc_tu ρ_ep Bsub _ _ rrem_v 1 (rrem_v - 1)
                                                 (rrem_p |-> primR Tint 1$m (Vint rrem_v))
                                                 with "[$Hrrem_l Hk Hst Hkst Hrrem_f HKr]");
                                         [reflexivity | reflexivity | exact Hib_rrem | exact int_bound_1 |
                                          unfold int_bound; lia | reflexivity |
                                          intros K1; apply wp_op_local_int_only; solve_local_inc |
                                          intros K2; apply wp_op_int_ft; exact int_bound_1 |
                                          iIntros (ft Hft) "Hrrem_l"; iApply ("HKr" with "[%] [$Hk $Hst $Hkst $Hrrem_f $Hrrem_l]"); exact Hft] |].
                                    iIntros "Hk Hst Hkst Hrrem_f Hrrem_l".
                                    iApply (wp_stmt_inc_mcall0_void ρ_ep fn_inc_restart_search m_inc_restart_search
                                              _ _ this 1
                                              (incCtrlR this 1 idt_dec.(id_ctrl) ** incOrigR this 1 idt_dec.(id_orig) **
                                               incProtR this 1 idt_dec.(id_prot) ** incQueryR this 1 idt_dec.(id_query) **
                                               incScratchR this 1 idt_dec.(id_scratch) **
                                               kernel_rawR idt_dec.(id_ctrl).(ic_kp) 1 idt_dec.(id_kd))
                                              (Exists idt_rs : IncData,
                                                 [| idt_rs.(id_prot)  = idt_pr.(id_prot) /\
                                                    idt_rs.(id_query) = idt1.(id_query) /\
                                                    idt_rs.(id_kd).(kd_core).(kc_max_var) = N0 /\
                                                    idt_rs.(id_ctrl).(ic_perm_unsat) = false /\
                                                    idt_rs.(id_ctrl).(ic_assump_conflict) = false /\
                                                    idt_rs.(id_kd).(kd_core).(kc_unsat) = false /\
                                                    idt_rs.(id_kd).(kd_heur).(kh_restarts_rem) = rrem_v - 1 |] **
                                                 inc_activeR this 1 F_Added C_pending CB_pending idt_rs)
                                              with "[$Hmod $Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hrc_f Hrng_f Hnrph_f Hscr_r Hkst Hm Hku Hl Hc_r Hcf_f Hridx_f Hnres_f Hnred_f Hninp_f Hrrem_f Hh_r Hdb Hwatch Hocc Hext Hde Hclvl_l Hnres_l Hninp_l Hcf_l Hrrem_l Hdv Hac_l Hconfl Hkul Hpre HQ]");
                                      [reflexivity | exact m_inc_restart_search_in_tu | reflexivity | eexists; reflexivity | |].
                                    ++++ intros Qm; iIntros "(Hst & Hraw_d_r & HQm)".
                                         iApply (wp_inc_restart_search this F_Added C_pending CB_pending idt_dec Qm
                                                   with "[Hst Hraw_d_r HQm]").
                                         iSplitL "Hst Hraw_d_r"; [unfold inc_activeR, inc_rawR; iFrame; iPureIntro; exact Hact_dec|].
                                         iIntros (rp idt_rs (_ & _ & Hpu_s & Hac_s & _ & _ & Hp_s & Hq_s & _ & Hm_s & Hnu_s & _ & _ & _ & _ & Hrr_s & _)) "Hact_s Hrp".
                                         iApply ("HQm" with "[Hact_s] Hrp"); iExists idt_rs; iFrame "Hact_s"; iPureIntro.
                                         exact (conj Hp_s (conj (eq_trans Hq_s Hq_pr1) (conj (eq_trans Hm_s Hmv_pr0)
                                                  (conj (eq_trans Hpu_s Hpu_pr) (conj (eq_trans Hac_s Hac_pr)
                                                  (conj (eq_trans Hnu_s Hnu_pr) Hrr_s)))))).
                                    ++++ iSplitL "Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hrc_f Hrng_f Hnrph_f Hscr_r Hkst Hm Hku Hl Hc_r Hcf_f Hridx_f Hnres_f Hnred_f Hninp_f Hrrem_f Hh_r Hdb Hwatch Hocc Hext";
                                           [unfold incCtrlR, incScratchR, kernel_rawR, coreR, heurR; simpl; iFrame|].
                                         iIntros "(%idt_rs & (%Hp_s & %Hq_s & %Hm_s & %Hpu_s & %Hac_s & %Hnu_s & %Hrr_s) & Hact_rs)".
                                         pose proof (inc_epoch_step_fuel_lt idt_pr.(id_kd) idt_rs.(id_kd)
                                                       Hrrem_pos (eq_trans Hm_s (eq_sym Hmv_pr0)) Hrr_s) as Hfu_rs_lt.
                                         iStep (wp_stmt_set_local_bool inc_tu ρ_ep "did_epoch"%pstring [] _ de_p false true)
                                           with "Hde";
                                           [exact cadical_inc_tu_cpp17 | solve_local_inc |]; iIntros "Hde".
                                         iApply wp_block_nil; iApply Kseq_elim_normal; iApply wp_block_nil;
                                           iApply Kseq_elim_normal; iApply wp_block_nil; iApply Kseq_elim_normal.
                                         iApply (Hafter_epoch true idt_rs Hm_s Hpu_s Hac_s Hnu_s Hq_s
                                                   (eq_trans (f_equal l_frozen Hp_s) Hfz_pr)
                                                   (fun _ => Hfu_rs_lt) (fun Hbad => ltac:(discriminate))
                                                   with "[$Hmod $Hde $Hact_rs $HQ Hclvl_l Hnres_l Hninp_l Hcf_l Hrrem_l Hdv Hac_l Hconfl Hkul Hpre]").
                                         unfold EpLocals; iFrame.
                               ---- (* `cf < nres`: no epoch action *)
                                    iIntros (_) "[Hcf_l Hnres_l]".
                                    iApply wp_block_nil; iApply Kseq_elim_normal; iApply wp_block_nil; iApply Kseq_elim_normal.
                                    iApply (Hafter_epoch false idt_pr Hmv_pr0 Hpu_pr Hac_pr Hnu_pr Hq_pr1 Hfz_pr
                                              (fun Hbad => ltac:(discriminate)) (fun _ => eq_refl)
                                              with "[$Hmod $Hde $HQ Hclvl_l Hnres_l Hninp_l Hcf_l Hrrem_l Hdv Hac_l Hconfl Hkul Hpre Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hrc_f Hrng_f Hnrph_f Hscr_r Hkst Hm Hku Hl Hc_r Hcf_f Hridx_f Hnres_f Hnred_f Hninp_f Hrrem_f Hh_r Hdb Hwatch Hocc Hext]").
                                    iSplitL "Hclvl_l Hnres_l Hninp_l Hcf_l Hrrem_l Hdv Hac_l Hconfl Hkul Hpre";
                                      [unfold EpLocals; iFrame |
                                       unfold inc_activeR, inc_rawR, incCtrlR, incScratchR, kernel_rawR, coreR, heurR; iFrame; iPureIntro; exact Hact_pr].
                           *** (* `cur_lvl <= assump_level`: no epoch action *)
                               iIntros (_) "(Hclvl_l & Hal & Hst)".
                               iApply wp_block_nil; iApply Kseq_elim_normal.
                               iApply (Hafter_epoch false idt_pr Hmv_pr0 Hpu_pr Hac_pr Hnu_pr Hq_pr1 Hfz_pr
                                         (fun Hbad => ltac:(discriminate)) (fun _ => eq_refl)
                                         with "[$Hmod $Hde $HQ Hclvl_l Hnres_l Hninp_l Hcf_l Hrrem_l Hdv Hac_l Hconfl Hkul Hpre Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hrc_f Hrng_f Hnrph_f Hscr_r Hkst Hm Hku Hl Hc_r Hcf_f Hridx_f Hnres_f Hnred_f Hninp_f Hrrem_f Hh_r Hdb Hwatch Hocc Hext]").
                               iSplitL "Hclvl_l Hnres_l Hninp_l Hcf_l Hrrem_l Hdv Hac_l Hconfl Hkul Hpre";
                                 [unfold EpLocals; iFrame |
                                  unfold inc_activeR, inc_rawR, incCtrlR, incScratchR, kernel_rawR, coreR, heurR; iFrame; iPureIntro; exact Hact_pr].
                ** (* `rrem <= 0`: no epoch action *)
                   iIntros (_) "Hrrem_l".
                   iApply (Hafter_epoch false idt_pr Hmv_pr0 Hpu_pr Hac_pr Hnu_pr Hq_pr1 Hfz_pr
                             (fun Hbad => ltac:(discriminate)) (fun _ => eq_refl)
                             with "[$Hmod $Hde $HQ Hclvl_l Hnres_l Hninp_l Hcf_l Hrrem_l Hdv Hac_l Hconfl Hkul Hpre Hst Hk Hvc Hpu Hac Hal Horig Hprot Hqry Hscr Hkst Hm Hku Hl Hc_r Hcf_f Hridx_f Hnres_f Hnred_f Hninp_f Hrrem_f Hh_r Hdb Hwatch Hocc Hext]").
                   iSplitL "Hclvl_l Hnres_l Hninp_l Hcf_l Hrrem_l Hdv Hac_l Hconfl Hkul Hpre";
                     [unfold EpLocals; iFrame |
                      unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR, heurR; iFrame; iPureIntro; exact Hact_pr].
          -- (* ============================================================ *)
             (* `ac != 0` (and `ac != 20`): `ac == 1` — assumption/constraint*)
             (* unit/decision assigned with strict fuel decrease!            *)
             (* ============================================================ *)
             iIntros (Hac_ne0) "Hac_l"; apply bool_decide_eq_false_1 in Hac_ne0.
             destruct Hp_ac as [[Hbad _] | [(_ & Hpu_1 & Hac_1 & Hm_1 & Hnu_1 & Hq_1 & Hp_1 & Hfu_1) | [Hbad _]]];
               [congruence | | congruence].
             iApply wp_block_nil.
             iApply (Kdel_int_elim ac_p ac_v); [exact Logic.I | iFrame "Hac_l"].
             iApply Kseq_elim_normal.
             unfold ss_ku; iApply (Hclose_iter ρ_c confl_p confl idt_ac eq_refl Hlookup_ku
               Hm_1 Hpu_1 Hac_1 Hnu_1 Hq_1 (eq_trans (f_equal l_frozen Hp_1) Hfz_pr) ltac:(lia)
               with "[$Hmod $Hconfl $Hkul $Hpre $Hact_ac $HQ]").
    - (* Establish initial loop invariant `I_solve (S (kernel_solver_fuel idt6.(id_kd)))`! *)
      unfold I_solve, PreLocals.
      iExists idt6; iFrame "Hmod Hkul Hwres Hlres Hku1 Hku0 HQ".
      iSplitR.
      + iPureIntro.
        exact (conj Hmv6 (conj Hpu6 (conj Hac6 (conj Hku6
                 (conj Hq6 (conj (eq_trans (f_equal l_frozen Hp6) (eq_trans Hfz3 Hfz2))
                                 (Nat.lt_succ_diag_r _))))))).
      + unfold inc_activeR, inc_rawR, incCtrlR, kernel_rawR, coreR; iFrame; iPureIntro; exact Hact6.
  Qed.

End IncrementalSolveMethod.


(* ========================================================================== *)
(** ** 5. Layer-1 `IncrementalCdclSolverRep` End-to-End & Physical Heap Specs *)
(* ========================================================================== *)

Section IncrementalEndToEndAndRep.
  Context `{Σ : cpp_logic} {σ : genv}.

  #[local] Abbreviation _field := (@o_field σ).

  (** Prepared Layer-1 representation (`IncMatchesAbstract /\ IncPrepared idt`,
      established before `solve()` by `IncrementalKernel::host_prepare_arenas()`): *)
  Definition cadical_inc_prepared_kernelR (q : Qp)
      (F_Added : SatModel.cnf)
      (A_cur : list SatModel.lit)
      (C_opt : option SatModel.clause)
      (frozen_fn : SatModel.var -> bool)
      (M_ext : SatModel.valuation)
      (failed_fn : SatModel.lit -> bool)
      (failed_con : bool) : Rep :=
    Exists (idt : IncData) (C_pending CB_pending : SatModel.clause),
      as_Rep (fun this => inc_rawR this q idt) **
      [| IncMatchesAbstract F_Added A_cur C_opt frozen_fn M_ext failed_fn failed_con
           C_pending CB_pending idt /\
         IncPrepared idt |].

  Lemma cadical_inc_prepared_to_solverR (this : ptr) (q : Qp)
      (F_Added : SatModel.cnf) (A_cur : list SatModel.lit)
      (C_opt : option SatModel.clause) (frozen_fn : SatModel.var -> bool)
      (M_ext : SatModel.valuation) (failed_fn : SatModel.lit -> bool)
      (failed_con : bool) :
    this |-> cadical_inc_prepared_kernelR q F_Added A_cur C_opt frozen_fn M_ext failed_fn failed_con |--
    this |-> inc_solverR q F_Added A_cur C_opt frozen_fn M_ext failed_fn failed_con.
  Proof.
    unfold cadical_inc_prepared_kernelR; simpl; unfold cadical_inc_kernelR.
    rewrite _at_exists; iDestruct 1 as (idt) "H".
    rewrite _at_exists; iDestruct "H" as (Cp) "H".
    rewrite _at_exists; iDestruct "H" as (CBp) "H".
    iEval (rewrite _at_sep _at_as_Rep _at_only_provable) in "H".
    iDestruct "H" as "[Hraw [%Hm _]]".
    rewrite _at_exists; iExists idt.
    rewrite _at_exists; iExists Cp.
    rewrite _at_exists; iExists CBp.
    rewrite _at_sep _at_as_Rep _at_only_provable.
    iFrame "Hraw"; iPureIntro; exact Hm.
  Qed.

  (** ** END-TO-END LAYER-1 SPECIFICATION OF `CaDiCaL::IncrementalKernel::solve()` *)
  Theorem wp_inc_solve_end_to_end
      (this : ptr)
      (F_Added : SatModel.cnf) (A_cur : list SatModel.lit)
      (C_opt : option SatModel.clause) (frozen_fn : SatModel.var -> bool)
      (M0 : SatModel.valuation) (failed_fn0 : SatModel.lit -> bool)
      (failed_con0 : bool) (Q : ptr -> epred) :
    this |-> cadical_inc_prepared_kernelR 1 F_Added A_cur C_opt frozen_fn M0 failed_fn0 failed_con0 **
    (Forall (rp : ptr) (ret : Z)
            (M_ext' : SatModel.valuation)
            (failed_fn' : SatModel.lit -> bool)
            (failed_con' : bool),
       [| (ret = 10 \/ ret = 20) /\
          inc_solve_post_state F_Added A_cur C_opt ret M_ext' failed_fn' failed_con' |] -*
       this |-> inc_solverR 1 F_Added A_cur None frozen_fn M_ext' failed_fn' failed_con' -*
       rp |-> primR Tint 1$m (Vint ret) -*
       Q rp)
    |-- wp_method inc_tu m_inc_solve [this] Q.
  Proof.
    unfold cadical_inc_prepared_kernelR.
    rewrite _at_exists; iIntros "[(%idt0 & H) HQ]".
    rewrite _at_exists; iDestruct "H" as (Cp) "H".
    rewrite _at_exists; iDestruct "H" as (CBp) "H".
    iEval (rewrite _at_sep _at_as_Rep _at_only_provable) in "H".
    iDestruct "H" as "[Hraw0 [%Hm0 %Hprep0]]".
    destruct Hm0 as (Hidle0 & HA0 & Hco0 & Hfr0 & _).
    iApply (wp_inc_solve this F_Added Cp CBp idt0 Q Hprep0 with "[Hraw0 HQ]").
    iSplitL "Hraw0"; [unfold inc_idleR; iFrame "Hraw0"; iPureIntro; exact Hidle0|].
    iIntros (rp ret idt' (Hret_or & HA' & Hco' & Hfr' & Hpost')) "[Hraw' %Hidle'] Hrp".
    set (N' := idt'.(id_kd).(kd_core).(kc_max_var)) in *.
    set (M_ext'     := model_of_ext N' idt'.(id_kd).(kd_ext)).
    set (failed_fn' := failed_fn_of N' idt'.(id_query)).
    set (failed_con':= idt'.(id_query).(iq_failed_con)).
    rewrite -HA0 -Hco0 in Hpost'.
    assert (Hpost_fr : inc_solve_post_state F_Added A_cur C_opt ret M_ext' failed_fn' failed_con')
      by exact Hpost'.
    assert (Hm' : IncMatchesAbstract F_Added A_cur None frozen_fn M_ext' failed_fn' failed_con'
                    Cp CBp idt').
    { unfold IncMatchesAbstract; fold N'.
      refine (conj Hidle' (conj (eq_trans HA0 (eq_sym HA')) (conj (eq_sym Hco')
               (conj (fun v => eq_trans (Hfr0 v) (eq_sym (Hfr' v)))
               (conj (fun _ => eq_refl) (conj (fun _ => eq_refl) eq_refl)))))). }
    iAssert (inc_idleR this 1 F_Added Cp CBp idt') with "[Hraw']" as "Hidle'";
      [iFrame "Hraw'"; iPureIntro; exact Hidle'|].
    iDestruct (idleR_to_cadical_inc_kernelR _ _ _ _ _ _ _ _ _ _ _ _ Hm' with "Hidle'") as "Hrep'".
    iApply ("HQ" $! rp ret M_ext' failed_fn' failed_con'
              with "[%] Hrep' Hrp");
      exact (conj Hret_or Hpost_fr).
  Qed.

  (** ** PHYSICAL C++ HEAP SAT WITNESS THEOREM (`model_vals_buf[v]` for `ret = 10`): *)
  Theorem cadical_inc_heap_sat_model_sound
      (this : ptr) (q : Qp)
      (F_Added : SatModel.cnf) (A_cur : list SatModel.lit)
      (C_opt : option SatModel.clause) (frozen_fn : SatModel.var -> bool)
      (M_ext' : SatModel.valuation) (failed_fn' : SatModel.lit -> bool)
      (failed_con' : bool) :
    this |-> inc_solverR q F_Added A_cur C_opt frozen_fn M_ext' failed_fn' failed_con' **
    [| inc_solve_post_state F_Added A_cur C_opt 10 M_ext' failed_fn' failed_con' |] |--
    Exists (idt : IncData),
      inc_rawR this q idt **
      [| let N := idt.(id_kd).(kd_core).(kc_max_var) in
         SatModel.satisfiable (IncrementalModel.full_query_cnf F_Added A_cur C_opt) /\
         SatModel.sat_cnf M_ext' F_Added /\
         (forall a : Z, In a A_cur -> SatModel.eval_lit M_ext' a = true) /\
         (match C_opt with None => True | Some C_t => SatModel.sat_clause M_ext' C_t end) /\
         forall v : Z, 1 <= v <= N ->
           exists z : Z,
             idt.(id_kd).(kd_ext).(l_mvals) !! Z.to_nat v = Some z /\
             (z = 1 \/ z = -1) /\
             (z = 1 <-> M_ext' v = true) /\
             SatModel.eval_lit M_ext' (if 0 <=? z then v else -v) = true |].
  Proof.
    iIntros "[Hrep %Hpost]".
    iDestruct (cadical_inc_kernelR_to_idleR with "Hrep") as (idt Cp CBp) "[[Hraw %Hidle] %Hm]".
    destruct Hm as (_ & _ & _ & _ & Hm_eq & _).
    destruct Hpost as [[_ [Hsat_full [Hs_F [Hs_A Hs_C]]]] | [Hbad _]]; [|lia].
    pose proof (kinv_ext _ _ (iii_kernel _ _ _ _ Hidle)) as Hewf.
    pose proof (ewf_len_mvals _ _ Hewf) as Hlen_mv.
    pose proof (ewf_ib_mvals _ _ Hewf) as Hib_mv.
    iExists idt; iFrame "Hraw"; iPureIntro.
    set (N := idt.(id_kd).(kd_core).(kc_max_var)) in *.
    refine (conj Hsat_full (conj Hs_F (conj Hs_A (conj Hs_C _)))).
    intros v Hv.
    destruct (lookup_lt_is_Some_2 idt.(id_kd).(kd_ext).(l_mvals) (Z.to_nat v) ltac:(lia))
      as [z Hlk].
    assert (Hz_nth : z_nth idt.(id_kd).(kd_ext).(l_mvals) v 1 = z)
      by (apply z_nth_lookup; [lia | exact Hlk]).
    pose proof (proj2 Hib_mv v Hv) as Hz_pm.
    rewrite Hz_nth in Hz_pm.
    assert (Hm_v : M_ext' v = (0 <=? z)).
    { rewrite (Hm_eq v); unfold model_of_ext.
      replace ((1 <=? v) && (v <=? N)) with true by lia.
      rewrite Hz_nth; reflexivity. }
    exists z; split; [exact Hlk|].
    split; [exact Hz_pm |].
    split.
    - rewrite Hm_v; destruct Hz_pm as [-> | ->]; split; intros H; try reflexivity; try discriminate; lia.
    - unfold SatModel.eval_lit, SatModel.lit_var.
      destruct Hz_pm as [-> | ->]; simpl.
      + replace (0 <? v) with true by lia; replace (Z.abs v) with v by lia.
        rewrite Hm_v /=; reflexivity.
      + replace (0 <? -v) with false by lia; replace (Z.abs (-v)) with v by lia.
        rewrite Hm_v /=; reflexivity.
  Qed.

  (** ** PHYSICAL C++ HEAP UNSAT CORE THEOREM (`failed_buf` & `failed_con_flag` for `ret = 20`): *)
  Theorem cadical_inc_heap_unsat_core_sound
      (this : ptr) (q : Qp)
      (F_Added : SatModel.cnf) (A_cur : list SatModel.lit)
      (C_opt : option SatModel.clause) (frozen_fn : SatModel.var -> bool)
      (M_ext' : SatModel.valuation) (failed_fn' : SatModel.lit -> bool)
      (failed_con' : bool) :
    this |-> inc_solverR q F_Added A_cur C_opt frozen_fn M_ext' failed_fn' failed_con' **
    [| inc_solve_post_state F_Added A_cur C_opt 20 M_ext' failed_fn' failed_con' |] |--
    Exists (idt : IncData),
      inc_rawR this q idt **
      [| let N := idt.(id_kd).(kd_core).(kc_max_var) in
         SatModel.unsatisfiable (IncrementalModel.full_query_cnf F_Added A_cur C_opt) /\
         idt.(id_query).(iq_failed_con) = failed_con' /\
         (failed_con' = false ->
          SatModel.unsatisfiable
            (F_Added ++ IncrementalModel.assump_unit_cnf (filter failed_fn' A_cur))) /\
         (forall a : Z, failed_fn' a = true ->
            In a A_cur /\
            CdclModel.valid_lit_n N a /\
            exists z : Z,
              idt.(id_query).(l_failed) !! Z.to_nat (CdclModel.model_lit_index a) = Some z /\
              z <> 0) |].
  Proof.
    iIntros "[Hrep %Hpost]".
    iDestruct (variant_inc_solve_unsat_core_sound this q F_Added A_cur C_opt frozen_fn
                  M_ext' failed_fn' failed_con' with "[$Hrep]") as "[Hrep [%Huns_full %Huns_core]]";
      [iPureIntro; exact Hpost|].
    iDestruct (cadical_inc_kernelR_to_idleR with "Hrep") as (idt Cp CBp) "[[Hraw %Hidle] %Hm]".
    destruct Hm as (_ & HA_eq & _ & _ & _ & Hff_eq & Hfc_eq).
    destruct Hpost as [[Hbad _] | [_ [Hf_sub _]]]; [lia|].
    pose proof (cwf_vars_bnd _ _ (kinv_core _ _ (iii_kernel _ _ _ _ Hidle))) as HN_b.
    pose proof (iii_query _ _ _ _ Hidle) as Hqwf.
    pose proof (iqwf_len_failed _ _ _ Hqwf) as Hlf.
    pose proof (iqwf_assumps _ _ _ Hqwf) as Hfa.
    iExists idt; iFrame "Hraw"; iPureIntro.
    set (N := idt.(id_kd).(kd_core).(kc_max_var)) in *.
    refine (conj Huns_full (conj (eq_sym Hfc_eq) (conj Huns_core _))).
    intros a Hfa_t.
    pose proof (Hf_sub a Hfa_t) as Ha_in.
    rewrite HA_eq in Ha_in; rewrite List.Forall_forall in Hfa.
    pose proof (proj1 (Hfa a Ha_in)) as Hva.
    pose proof (CdclModel.model_lit_index_bounds N a Hva) as Hs_b.
    destruct (lookup_lt_is_Some_2 idt.(id_query).(l_failed)
                (Z.to_nat (CdclModel.model_lit_index a)) ltac:(lia)) as [z Hlk].
    assert (Hz_nth : z_nth idt.(id_query).(l_failed) (CdclModel.model_lit_index a) 0 = z)
      by (apply z_nth_lookup; [lia | exact Hlk]).
    assert (Hz_nz : z <> 0).
    { rewrite (Hff_eq a) in Hfa_t; unfold failed_fn_of in Hfa_t.
      destruct Hva as [Hanz Hab]; replace (a =? 0) with false in Hfa_t by lia.
      replace (Z.abs a <=? N) with true in Hfa_t by lia; simpl in Hfa_t.
      rewrite Hz_nth in Hfa_t; destruct (Z.eqb_spec z 0); [discriminate | assumption]. }
    rewrite -HA_eq in Ha_in.
    exact (conj Ha_in (conj Hva (ex_intro _ z (conj Hlk Hz_nz)))).
  Qed.

  (** Layer-1 `inc_solverR` Freeze/Melt Characterization: *)
  Lemma prot_melt_lit_frozen_other (N lit : Z) (ip : IncProtData) (u : Z) :
    0 <= N ->
    IncProtWF N ip ->
    u <> SatModel.lit_var lit ->
    frozen_fn_of N (prot_melt_lit N lit ip) u = frozen_fn_of N ip u.
  Proof.
    intros HN Hpwf Hne.
    unfold prot_melt_lit.
    destruct (negb (lit =? 0) && (1 <=? Z.abs lit) && (Z.abs lit <=? N)) eqn:Hb; [|reflexivity].
    destruct (0 <? z_nth ip.(l_frozen) (Z.abs lit) 0); [|reflexivity].
    unfold frozen_fn_of; simpl.
    destruct ((1 <=? u) && (u <=? N)) eqn:Hu; [|reflexivity].
    pose proof (ipwf_len_frozen _ _ Hpwf).
    unfold SatModel.lit_var in Hne.
    rewrite z_nth_insert_ne; [reflexivity | lia..].
  Qed.

  Theorem wp_inc_melt_lit_rep (this lit_p : ptr) (ql : Qp)
      (F_Added : SatModel.cnf) (A_cur : list SatModel.lit)
      (C_opt : option SatModel.clause) (frozen_fn : SatModel.var -> bool)
      (M_ext : SatModel.valuation) (failed_fn : SatModel.lit -> bool)
      (failed_con : bool) (lit : Z) (Q : ptr -> epred) :
    -2147483647 <= lit <= 2147483647 ->
    this |-> inc_solverR 1 F_Added A_cur C_opt frozen_fn M_ext failed_fn failed_con **
    lit_p |-> primR Tint ql$m (Vint lit) **
    (Forall (rp : ptr) (frozen_fn' : SatModel.var -> bool),
       [| (forall u : Z, u <> SatModel.lit_var lit -> frozen_fn' u = frozen_fn u) /\
          (lit = 0 -> forall u : Z, frozen_fn' u = frozen_fn u) |] -*
       this |-> inc_solverR 1 F_Added A_cur C_opt frozen_fn' M_ext failed_fn failed_con -*
       lit_p |-> primR Tint ql$m (Vint lit) -*
       rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method inc_tu m_inc_melt_lit [this; lit_p] Q.
  Proof.
    intros Hlit. iIntros "(Hrep & Hlit & HQ)".
    iDestruct (cadical_inc_kernelR_to_idleR with "Hrep") as (idt Cp CBp) "[Hidle %Hm]".
    pose proof Hm as (Hinv0 & Ha_eq & Hco_eq & Hfr_eq & Hm_eq & Hff_eq & Hfc_eq).
    pose proof (cwf_vars_bnd _ _ (kinv_core _ _ (iii_kernel _ _ _ _ Hinv0))) as HN_b.
    pose proof (iii_prot _ _ _ _ Hinv0) as Hpwf0.
    iApply (wp_inc_melt_lit this lit_p ql F_Added Cp CBp idt lit Q Hlit with "[$Hidle $Hlit HQ]").
    iIntros (rp idt' (Hc' & Ho' & Hq' & Hs' & Hkd' & Hp')) "[Hraw' %Hinv'] Hlit Hrp".
    set (N := idt.(id_kd).(kd_core).(kc_max_var)) in *.
    set (frozen_fn' := frozen_fn_of N idt'.(id_prot)).
    assert (Hm' : IncMatchesAbstract F_Added A_cur C_opt frozen_fn' M_ext failed_fn failed_con Cp CBp idt').
    { unfold IncMatchesAbstract; rewrite Hkd' Hq'.
      exact (conj Hinv' (conj Ha_eq (conj Hco_eq (conj (fun _ => eq_refl) (conj Hm_eq (conj Hff_eq Hfc_eq)))))). }
    iAssert (inc_idleR this 1 F_Added Cp CBp idt') with "[Hraw']" as "Hidle'";
      [iFrame "Hraw'"; iPureIntro; exact Hinv'|].
    iDestruct (idleR_to_cadical_inc_kernelR _ _ _ _ _ _ _ _ _ _ _ _ Hm' with "Hidle'") as "Hrep'".
    iApply ("HQ" $! rp frozen_fn' with "[%] Hrep' Hlit Hrp").
    split.
    - intros u Hne; unfold frozen_fn'; rewrite Hp' (prot_melt_lit_frozen_other N lit idt.(id_prot) u (proj1 HN_b) Hpwf0 Hne).
      symmetry; exact (Hfr_eq u).
    - intros -> u; unfold frozen_fn'; rewrite Hp'; unfold prot_melt_lit; simpl; symmetry; exact (Hfr_eq u).
  Qed.

  Theorem wp_inc_freeze_lit_rep (this lit_p : ptr) (ql : Qp)
      (F_Added : SatModel.cnf) (A_cur : list SatModel.lit)
      (C_opt : option SatModel.clause) (frozen_fn : SatModel.var -> bool)
      (M_ext : SatModel.valuation) (failed_fn : SatModel.lit -> bool)
      (failed_con : bool) (lit : Z) (Q : ptr -> epred) :
    -2147483647 <= lit <= 2147483647 ->
    this |-> inc_solverR 1 F_Added A_cur C_opt frozen_fn M_ext failed_fn failed_con **
    lit_p |-> primR Tint ql$m (Vint lit) **
    (Forall (rp : ptr) (frozen_fn' : SatModel.var -> bool),
       [| (forall u : Z, u <> SatModel.lit_var lit -> frozen_fn' u = frozen_fn u) /\
          (lit = 0 -> forall u : Z, frozen_fn' u = frozen_fn u) |] -*
       this |-> inc_solverR 1 F_Added A_cur C_opt frozen_fn' M_ext failed_fn failed_con -*
       lit_p |-> primR Tint ql$m (Vint lit) -*
       rp |-> primR Tvoid 1$m Vvoid -* Q rp)
    |-- wp_method inc_tu m_inc_freeze_lit [this; lit_p] Q.
  Proof.
    intros Hlit. iIntros "(Hrep & Hlit & HQ)".
    iDestruct (cadical_inc_kernelR_to_idleR with "Hrep") as (idt Cp CBp) "[Hidle %Hm]".
    pose proof Hm as (Hinv0 & Ha_eq & Hco_eq & Hfr_eq & Hm_eq & Hff_eq & Hfc_eq).
    pose proof (cwf_vars_bnd _ _ (kinv_core _ _ (iii_kernel _ _ _ _ Hinv0))) as HN_b.
    pose proof (iii_prot _ _ _ _ Hinv0) as Hpwf0.
    iApply (wp_inc_freeze_lit this lit_p ql F_Added Cp CBp idt lit Q Hlit with "[$Hidle $Hlit HQ]").
    iIntros (rp idt' (Hc' & Ho' & Hq' & Hs' & Hkd' & Hp')) "[Hraw' %Hinv'] Hlit Hrp".
    set (N := idt.(id_kd).(kd_core).(kc_max_var)) in *.
    set (frozen_fn' := frozen_fn_of N idt'.(id_prot)).
    assert (Hm' : IncMatchesAbstract F_Added A_cur C_opt frozen_fn' M_ext failed_fn failed_con Cp CBp idt').
    { unfold IncMatchesAbstract; rewrite Hkd' Hq'.
      exact (conj Hinv' (conj Ha_eq (conj Hco_eq (conj (fun _ => eq_refl) (conj Hm_eq (conj Hff_eq Hfc_eq)))))). }
    iAssert (inc_idleR this 1 F_Added Cp CBp idt') with "[Hraw']" as "Hidle'";
      [iFrame "Hraw'"; iPureIntro; exact Hinv'|].
    iDestruct (idleR_to_cadical_inc_kernelR _ _ _ _ _ _ _ _ _ _ _ _ Hm' with "Hidle'") as "Hrep'".
    destruct (prot_freeze_lit_props N lit idt.(id_prot) (proj1 HN_b) Hpwf0)
      as (_ & _ & _ & Hfr_oth & _).
    iApply ("HQ" $! rp frozen_fn' with "[%] Hrep' Hlit Hrp").
    split.
    - intros u Hne; unfold frozen_fn'; rewrite Hp' (Hfr_oth u Hne); symmetry; exact (Hfr_eq u).
    - intros -> u; unfold frozen_fn'; rewrite Hp'; unfold prot_freeze_lit; simpl; symmetry; exact (Hfr_eq u).
  Qed.

End IncrementalEndToEndAndRep.

